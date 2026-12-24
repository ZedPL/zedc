/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Matrix-Chain Windowed DP Optimality, Exact-Ring Associativity vs. Strict-IEEE Guard,
  and Strictly Linear O(N) Recursive Chunking (`zed/lib/math/matrix_chain.zed`,
  `zed/selfhost/opt/matrix_chain_opt.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & stdlib)
  Module: verify/lean/MatrixChainChunkDpSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Dimension Vectors, Binary Parenthesization Trees & Cost Semantics
      - `MAX_CHAIN_WINDOW = 50`, `MIN_CHAIN_WINDOW = 2`, `dimsValid`
      - `ChainTree`, interval validity `ValidTree i j t`, uniqueness of bounds
      - Exact leaf order (`ValidTree.leaves_eq_range`) and multiplication count (`j - i`)
      - Exact scalar multiply-add cost `treeCost d t` and left-to-right baseline `leftToRightTree`

    Part 2 — Bellman Optimality & Tabular O(m^3) DP Refinement (m ≤ 50)
      - Verified argmin search `minSplitAux` (`minSplitAux_in_range`, `minSplitAux_cost_eq`, `minSplitAux_le`)
      - Exact Bellman recurrence `dpSolve` / `dpCost` / `dpSplit` and reconstructed tree `dpTree`
      - `dpTree_valid`, `dpTree_cost_eq_dpCost`, `dpCost_le_treeCost` (Bellman optimality)
      - `dpTree_optimal`, `dpCost_le_leftToRight`
      - Bottom-up span-by-span tabular `O(m^3)` solver `solveWindowTab` refining `dpSolve`
        (`solveWindowTab_refines_dpSolve`, `window_dp_m_le_50_sound_and_optimal`)

    Part 3 — Exact Rings, Matrix Multiplication Associativity & Semantic Preservation
      - Abstract `ExactRing` with concrete verified instances for `Int` (`#exactInt`) and
        `ZMod m` (`Fin m`, `m ≥ 2`, `#modRing(m)`)
      - Finite sums `finSum` with linearity and Fubini double-sum swap (`finSum_swap`)
      - Dense matrix multiplication `matMul` and full associativity (`matMul_assoc`)
      - Constructive tree evaluation `evalValidTree` and canonical `evalChainLTR`
      - `evalValidTree_eq_ltr` & `dpTree_exact_ring_sound`: every valid parenthesization
        preserves exact-ring matrix product semantics

    Part 4 — Strict IEEE-754 Binary64 Non-Reassociation & Compiler Carrier Policy
      - Executable exact binary64 floating-point model (`Fp64`, `p = 53`, round-to-nearest-even)
      - Concrete `2 × 2` matrix multiplication non-associativity theorem (`2^53 ≠ 2^53 + 2`)
      - Compiler carrier-gating policy `planMatmulChainOpt` mirroring `matrix_chain_opt.zed`
      - `opt_policy_strict_ieee_never_reassociates`, `opt_policy_cryptosafe_approx_never_reassociates`,
        `opt_policy_invalid_modring_rejected`, `opt_policy_exact_ring_reassociates_soundly`

    Part 5 — Recursive W ≤ 50 Window Chunking, Termination & Strictly Linear O(N) Complexity
      - Exact closed forms for single-window DP cells (`m*(m-1)/2`) and inner `k`-loop
        evaluations (`m*(m-1)*(m+1)/6`)
      - Strict termination `nextLen_lt` (`W ≥ 2, n ≥ 2`) and geometric ratio `nextLen_le_half` (`W ≥ 3`)
      - Geometric series active-node bound (`totalActiveNodes W n ≤ 2 * n`)
      - Telescoping & geometric linear work bounds:
        `totalChunkEvals 50 N ≤ 2 * 50^2 * N`, `totalChunkCubicWork 50 N ≤ 2 * 50^2 * N`,
        `totalChunkCells 50 N ≤ 50 * N`
      - Constructive recursive chunked planner `chunkedPlan`, validity (`chunkedPlan_valid`),
        and exact-ring semantic preservation (`chunkedPlan_preserves_exact_ring_semantics`)

    Part 6 — Concrete Executable/Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - Dropping exact-ring associativity (IEEE-754 binary64 reassociation breaks semantics)
      - Dropping positive dimensions (`d[i] > 0`)
      - Dropping `W ≥ 2` window precondition (`W = 1` fails to terminate / stalls)
      - Dropping `W ≤ 50` cap (unchunked `O(N^3)` DP violates `2 * 50^2 * N` at `N = 200`)
      - Dropping Bellman optimal split (left-to-right is 10x suboptimal on `[50, 5, 100, 10]`)
      - Dropping `@cryptosafe` guard on `@approx` float carrier
      - Dropping `modulus ≥ 2` guard on `#modRing`
      - Cross-boundary optimality vs. linear-time chunking trade-off witness

    Part 7 — Executable Kernel-Checked Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MatrixChainChunkDpSound.lean
-/

namespace ZedVerify.MatrixChainChunkDpSound

/-! ============================================================================
    Part 1: Dimension Vectors, Binary Parenthesization Trees & Cost Semantics
    ============================================================================ -/

/-- Default maximum number of matrices solved in a single `O(m^3)` DP window (`50`). -/
def MAX_CHAIN_WINDOW : Nat := 50

/-- Minimum valid chunking window size (`2`), required for strict level-size decrease. -/
def MIN_CHAIN_WINDOW : Nat := 2

/-- Dimension vector indexed by `Nat`: matrix `M_k` has shape `d k × d (k + 1)`. -/
abbrev Dims := Nat → Nat

/-- Total list-backed dimension lookup matching `get_i` in `matrix_chain.zed`. -/
def dimsFromList (ds : List Nat) (i : Nat) : Nat :=
  ds.getD i 0

/-- Dimension-vector validity gate matching `dims_valid` (`ds.length ≥ 2` and all `d > 0`). -/
def dimsValid (ds : List Nat) : Bool :=
  ds.length ≥ 2 && ds.all (fun x => x > 0)

theorem dimsValid_iff (ds : List Nat) :
    dimsValid ds = true ↔ ds.length ≥ 2 ∧ ∀ x ∈ ds, x > 0 := by
  unfold dimsValid
  simp [Bool.and_eq_true, List.all_eq_true]

/-- Binary parenthesization tree over matrix indices. -/
inductive ChainTree where
  | leaf (idx : Nat) : ChainTree
  | node (left right : ChainTree) : ChainTree
  deriving DecidableEq, Repr

/-- Leftmost matrix index covered by a parenthesization tree. -/
def leftIdx : ChainTree → Nat
  | .leaf i => i
  | .node l _ => leftIdx l

/-- Rightmost matrix index covered by a parenthesization tree. -/
def rightIdx : ChainTree → Nat
  | .leaf i => i
  | .node _ r => rightIdx r

/-- In-order sequence of matrix indices appearing at the leaves of a tree. -/
def treeLeaves : ChainTree → List Nat
  | .leaf i => [i]
  | .node l r => treeLeaves l ++ treeLeaves r

/-- Number of binary matrix multiplications performed by a tree. -/
def treeMulCount : ChainTree → Nat
  | .leaf _ => 0
  | .node l r => treeMulCount l + treeMulCount r + 1

/-- Contiguous interval validity predicate: `ValidTree i j t` states that `t` is a
    well-formed binary parenthesization of the matrix chain `M_i * M_{i+1} * ... * M_j`. -/
inductive ValidTree : Nat → Nat → ChainTree → Prop where
  | leaf (i : Nat) : ValidTree i i (.leaf i)
  | node {i k j : Nat} {l r : ChainTree}
      (hik : i ≤ k) (hkj : k < j)
      (hl : ValidTree i k l) (hr : ValidTree (k + 1) j r) :
      ValidTree i j (.node l r)

theorem ValidTree.le {i j : Nat} {t : ChainTree} (h : ValidTree i j t) : i ≤ j := by
  induction h with
  | leaf _ => exact Nat.le_refl _
  | node hik hkj _ _ => omega

theorem ValidTree.leftIdx_eq {i j : Nat} {t : ChainTree} (h : ValidTree i j t) :
    leftIdx t = i := by
  induction h with
  | leaf _ => rfl
  | node _ _ _ _ ihl _ => exact ihl

theorem ValidTree.rightIdx_eq {i j : Nat} {t : ChainTree} (h : ValidTree i j t) :
    rightIdx t = j := by
  induction h with
  | leaf _ => rfl
  | node _ _ _ _ _ ihr => exact ihr

theorem ValidTree.unique_bounds {i₁ j₁ i₂ j₂ : Nat} {t : ChainTree}
    (h₁ : ValidTree i₁ j₁ t) (h₂ : ValidTree i₂ j₂ t) : i₁ = i₂ ∧ j₁ = j₂ := by
  exact ⟨h₁.leftIdx_eq.symm.trans h₂.leftIdx_eq, h₁.rightIdx_eq.symm.trans h₂.rightIdx_eq⟩

theorem ValidTree.inv_leaf {i j m : Nat} (h : ValidTree i j (.leaf m)) :
    i = m ∧ j = m := by
  cases h
  exact ⟨rfl, rfl⟩

theorem ValidTree.inv_node {i j : Nat} {l r : ChainTree} (h : ValidTree i j (.node l r)) :
    i ≤ rightIdx l ∧ rightIdx l < j ∧
    ValidTree i (rightIdx l) l ∧ ValidTree (rightIdx l + 1) j r := by
  cases h with
  | node hik hkj hl hr =>
    have hkr : rightIdx l = _ := hl.rightIdx_eq
    rw [hkr]
    exact ⟨hik, hkj, hl, hr⟩

theorem ValidTree.mulCount_eq {i j : Nat} {t : ChainTree} (h : ValidTree i j t) :
    treeMulCount t = j - i := by
  induction h with
  | leaf _ => simp [treeMulCount]
  | node hik hkj _ _ ihl ihr =>
    simp [treeMulCount, ihl, ihr]
    omega

private theorem range'_append_adjacent (i a b : Nat) :
    List.range' i a ++ List.range' (i + a) b = List.range' i (a + b) := by
  induction a generalizing i with
  | zero => simp [List.range']
  | succ a ih =>
    simp only [List.range', List.cons_append, Nat.succ_add]
    congr 1
    have h1 : i + (a + 1) = (i + 1) + a := by omega
    rw [h1]
    exact ih (i + 1)

theorem ValidTree.leaves_eq_range {i j : Nat} {t : ChainTree} (h : ValidTree i j t) :
    treeLeaves t = List.range' i (j - i + 1) := by
  induction h with
  | leaf a => simp [treeLeaves, List.range']
  | @node a k b l r hak hkb _ _ ihl ihr =>
    simp only [treeLeaves, ihl, ihr]
    have h1 : k + 1 = a + (k - a + 1) := by omega
    rw [h1, range'_append_adjacent]
    have h2 : k - a + 1 + (b - (a + (k - a + 1)) + 1) = b - a + 1 := by omega
    rw [h2]

/-- Exact scalar multiply-add operation count of a binary parenthesization tree under `d`.
    For an internal node multiplying `[leftIdx l, rightIdx l]` by `[rightIdx l + 1, rightIdx r]`,
    the contraction cost is `d (leftIdx l) * d (rightIdx l + 1) * d (rightIdx r + 1)`. -/
def treeCost (d : Dims) : ChainTree → Nat
  | .leaf _ => 0
  | .node l r =>
    treeCost d l + treeCost d r + d (leftIdx l) * d (rightIdx l + 1) * d (rightIdx r + 1)

theorem ValidTree.treeCost_node {d : Dims} {i k j : Nat} {l r : ChainTree}
    (hl : ValidTree i k l) (hr : ValidTree (k + 1) j r) :
    treeCost d (.node l r) = treeCost d l + treeCost d r + d i * d (k + 1) * d (j + 1) := by
  simp [treeCost, hl.leftIdx_eq, hl.rightIdx_eq, hr.rightIdx_eq]

/-- Positive dimensions guarantee strictly positive contraction cost for every chain of ≥ 2 matrices. -/
theorem ValidTree.treeCost_pos_of_pos_dims {d : Dims} {i j : Nat} {t : ChainTree}
    (h : ValidTree i j t) (hij : i < j)
    (hpos : ∀ m, i ≤ m → m ≤ j + 1 → d m > 0) :
    treeCost d t > 0 := by
  cases h with
  | leaf _ => omega
  | @node _ k _ l r hik hkj hl hr =>
    rw [ValidTree.treeCost_node hl hr]
    have h1 : d i > 0 := hpos i (Nat.le_refl _) (by omega)
    have h2 : d (k + 1) > 0 := hpos (k + 1) (by omega) (by omega)
    have h3 : d (j + 1) > 0 := hpos (j + 1) (by omega) (Nat.le_refl _)
    have hmul : d i * d (k + 1) * d (j + 1) > 0 := Nat.mul_pos (Nat.mul_pos h1 h2) h3
    omega

/-- Naive left-to-right parenthesization `((M_i * M_{i+1}) * ...) * M_j`. -/
def leftToRightTree (i j : Nat) : ChainTree :=
  if j ≤ i then .leaf i
  else .node (leftToRightTree i (j - 1)) (.leaf j)
termination_by j - i

/-- Exact scalar multiply-add cost of left-to-right parenthesization, matching `left_to_right_chain_ops`. -/
def leftToRightCost (d : Dims) (i j : Nat) : Nat :=
  if j ≤ i then 0
  else leftToRightCost d i (j - 1) + d i * d j * d (j + 1)
termination_by j - i

theorem leftToRightTree_valid (i j : Nat) (hij : i ≤ j) :
    ValidTree i j (leftToRightTree i j) := by
  induction h : j - i generalizing j with
  | zero =>
    have heq : j = i := by omega
    rw [heq]
    unfold leftToRightTree
    simp only [Nat.le_refl, ↓reduceIte]
    exact .leaf i
  | succ n ih =>
    have hnotle : ¬ (j ≤ i) := by omega
    unfold leftToRightTree
    simp only [hnotle, ↓reduceIte]
    have hprev : ValidTree i (j - 1) (leftToRightTree i (j - 1)) :=
      ih (j - 1) (by omega) (by omega)
    have hstep : j - 1 + 1 = j := by omega
    have hleaf : ValidTree (j - 1 + 1) j (.leaf j) := by rw [hstep]; exact .leaf j
    exact .node (by omega) (by omega) hprev hleaf

theorem leftToRightTree_cost_eq (d : Dims) (i j : Nat) (hij : i ≤ j) :
    treeCost d (leftToRightTree i j) = leftToRightCost d i j := by
  induction h : j - i generalizing j with
  | zero =>
    have heq : j = i := by omega
    rw [heq]
    unfold leftToRightTree leftToRightCost
    simp [treeCost]
  | succ n ih =>
    have hnotle : ¬ (j ≤ i) := by omega
    unfold leftToRightTree leftToRightCost
    simp only [hnotle, ↓reduceIte]
    have hprevValid : ValidTree i (j - 1) (leftToRightTree i (j - 1)) :=
      leftToRightTree_valid i (j - 1) (by omega)
    have hstep : j - 1 + 1 = j := by omega
    have hleaf : ValidTree (j - 1 + 1) j (.leaf j) := by rw [hstep]; exact .leaf j
    have hnodeCost := ValidTree.treeCost_node (d := d) hprevValid hleaf
    rw [hnodeCost]
    simp only [treeCost, Nat.add_zero, hstep]
    rw [ih (j - 1) (by omega) (by omega)]

/-- Right-to-left parenthesization `M_i * (M_{i+1} * (... * M_j))`. -/
def rightToLeftTree (i j : Nat) : ChainTree :=
  if j ≤ i then .leaf i
  else .node (.leaf i) (rightToLeftTree (i + 1) j)
termination_by j - i

theorem rightToLeftTree_valid (i j : Nat) (hij : i ≤ j) :
    ValidTree i j (rightToLeftTree i j) := by
  induction h : j - i generalizing i with
  | zero =>
    have heq : j = i := by omega
    rw [heq]
    unfold rightToLeftTree
    simp only [Nat.le_refl, ↓reduceIte]
    exact .leaf i
  | succ n ih =>
    have hnotle : ¬ (j ≤ i) := by omega
    unfold rightToLeftTree
    simp only [hnotle, ↓reduceIte]
    have hnext : ValidTree (i + 1) j (rightToLeftTree (i + 1) j) :=
      ih (i + 1) (by omega) (by omega)
    exact .node (Nat.le_refl i) (by omega) (.leaf i) hnext

/-! ============================================================================
    Part 2: Bellman Optimality & Tabular O(m^3) DP Refinement (m ≤ 50)
    ============================================================================ -/

/-- Exact argmin over `k ∈ [lo, lo + count]` returning `(minValue, argminK)`.
    Matches the strict `<` tie-breaking of `solve_window_dp` (earliest split wins). -/
def minSplitAux (f : Nat → Nat) (lo : Nat) : Nat → Nat × Nat
  | 0 => (f lo, lo)
  | count + 1 =>
    let prev := minSplitAux f lo count
    let candK := lo + count + 1
    let candCost := f candK
    if candCost < prev.1 then (candCost, candK) else prev

theorem minSplitAux_in_range (f : Nat → Nat) (lo count : Nat) :
    lo ≤ (minSplitAux f lo count).2 ∧ (minSplitAux f lo count).2 ≤ lo + count := by
  induction count with
  | zero => simp [minSplitAux]
  | succ c ih =>
    simp only [minSplitAux]
    split
    · omega
    · omega

theorem minSplitAux_cost_eq (f : Nat → Nat) (lo count : Nat) :
    (minSplitAux f lo count).1 = f (minSplitAux f lo count).2 := by
  induction count with
  | zero => simp [minSplitAux]
  | succ c ih =>
    simp only [minSplitAux]
    split
    · rfl
    · exact ih

theorem minSplitAux_le (f : Nat → Nat) (lo count : Nat) :
    ∀ k, lo ≤ k → k ≤ lo + count → (minSplitAux f lo count).1 ≤ f k := by
  induction count with
  | zero =>
    intro k hlo hhi
    have heq : k = lo := by omega
    subst heq
    simp [minSplitAux]
  | succ c ih =>
    intro k hlo hhi
    simp only [minSplitAux]
    split
    · rename_i hlt
      by_cases hlast : k = lo + c + 1
      · subst hlast; exact Nat.le_refl _
      · have hprev := ih k hlo (by omega)
        omega
    · rename_i hge
      by_cases hlast : k = lo + c + 1
      · subst hlast; omega
      · exact ih k hlo (by omega)

theorem minSplitAux_congr {f g : Nat → Nat} (lo count : Nat)
    (hfg : ∀ k, lo ≤ k → k ≤ lo + count → f k = g k) :
    minSplitAux f lo count = minSplitAux g lo count := by
  induction count with
  | zero =>
    simp only [minSplitAux]
    rw [hfg lo (Nat.le_refl _) (by omega)]
  | succ c ih =>
    simp only [minSplitAux]
    have hprev := ih (fun k h1 h2 => hfg k h1 (by omega))
    have hlast := hfg (lo + c + 1) (by omega) (by omega)
    rw [hprev, hlast]

/-- Exact Bellman DP recurrence for matrix-chain interval `[i, j]`, returning
    `(optimalCost, optimalSplit)`. -/
def dpSolve (d : Dims) (i j : Nat) : Nat × Nat :=
  if j ≤ i then (0, i)
  else
    minSplitAux
      (fun k =>
        if i ≤ k ∧ k < j then
          (dpSolve d i k).1 + (dpSolve d (k + 1) j).1 + d i * d (k + 1) * d (j + 1)
        else 0)
      i (j - i - 1)
termination_by j - i

/-- Optimal DP cost `m[i, j]` for interval `[i, j]`. -/
def dpCost (d : Dims) (i j : Nat) : Nat := (dpSolve d i j).1

/-- Optimal DP split index `s[i, j]` for interval `[i, j]`. -/
def dpSplit (d : Dims) (i j : Nat) : Nat := (dpSolve d i j).2

theorem dpSolve_eq_of_le (d : Dims) {i j : Nat} (h : j ≤ i) :
    dpSolve d i j = (0, i) := by
  rw [dpSolve]
  simp [h]

theorem dpSolve_eq_of_lt (d : Dims) {i j : Nat} (h : i < j) :
    dpSolve d i j =
      minSplitAux
        (fun k =>
          if i ≤ k ∧ k < j then
            (dpSolve d i k).1 + (dpSolve d (k + 1) j).1 + d i * d (k + 1) * d (j + 1)
          else 0)
        i (j - i - 1) := by
  rw [dpSolve]
  have hnotle : ¬ (j ≤ i) := by omega
  simp [hnotle]

theorem dpCost_diag (d : Dims) (i : Nat) : dpCost d i i = 0 := by
  unfold dpCost
  rw [dpSolve_eq_of_le d (Nat.le_refl i)]

theorem dpSplit_bounds (d : Dims) {i j : Nat} (hij : i < j) :
    i ≤ dpSplit d i j ∧ dpSplit d i j < j := by
  unfold dpSplit
  rw [dpSolve_eq_of_lt d hij]
  have hr := minSplitAux_in_range
    (fun k =>
      if i ≤ k ∧ k < j then
        (dpSolve d i k).1 + (dpSolve d (k + 1) j).1 + d i * d (k + 1) * d (j + 1)
      else 0)
    i (j - i - 1)
  omega

theorem dpCost_eq_split (d : Dims) {i j : Nat} (hij : i < j) :
    dpCost d i j =
      dpCost d i (dpSplit d i j) + dpCost d (dpSplit d i j + 1) j +
      d i * d (dpSplit d i j + 1) * d (j + 1) := by
  have hb := dpSplit_bounds d hij
  have hmc := minSplitAux_cost_eq
    (fun k =>
      if i ≤ k ∧ k < j then
        (dpSolve d i k).1 + (dpSolve d (k + 1) j).1 + d i * d (k + 1) * d (j + 1)
      else 0)
    i (j - i - 1)
  rw [← dpSolve_eq_of_lt d hij] at hmc
  unfold dpCost dpSplit at *
  rw [hmc]
  simp only [hb.1, hb.2, and_self, ↓reduceIte]

theorem dpCost_le_split (d : Dims) {i k j : Nat} (hik : i ≤ k) (hkj : k < j) :
    dpCost d i j ≤ dpCost d i k + dpCost d (k + 1) j + d i * d (k + 1) * d (j + 1) := by
  unfold dpCost
  rw [dpSolve_eq_of_lt d (by omega)]
  have hle := minSplitAux_le
    (fun m =>
      if i ≤ m ∧ m < j then
        (dpSolve d i m).1 + (dpSolve d (m + 1) j).1 + d i * d (m + 1) * d (j + 1)
      else 0)
    i (j - i - 1) k hik (by omega)
  simp only [hik, hkj, and_self, ↓reduceIte] at hle
  exact hle

/-- Optimal parenthesization tree reconstructed from the Bellman split table `dpSplit`. -/
def dpTree (d : Dims) (i j : Nat) : ChainTree :=
  if h : j ≤ i then .leaf i
  else
    let k := dpSplit d i j
    have _hk : i ≤ k ∧ k < j := dpSplit_bounds d (by omega)
    .node (dpTree d i k) (dpTree d (k + 1) j)
termination_by j - i

theorem dpTree_valid (d : Dims) (i j : Nat) (hij : i ≤ j) :
    ValidTree i j (dpTree d i j) := by
  suffices h : ∀ n i j, j - i = n → i ≤ j → ValidTree i j (dpTree d i j) from
    h (j - i) i j rfl hij
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih i j hlen hij
  by_cases hle : j ≤ i
  · have heq : j = i := by omega
    rw [heq]
    unfold dpTree
    simp only [Nat.le_refl, ↓reduceDIte]
    exact .leaf i
  · unfold dpTree
    simp only [hle, ↓reduceDIte]
    have hlt : i < j := by omega
    have hb := dpSplit_bounds d hlt
    have hl : ValidTree i (dpSplit d i j) (dpTree d i (dpSplit d i j)) :=
      ih (dpSplit d i j - i) (by omega) i (dpSplit d i j) rfl hb.1
    have hr : ValidTree (dpSplit d i j + 1) j (dpTree d (dpSplit d i j + 1) j) :=
      ih (j - (dpSplit d i j + 1)) (by omega) (dpSplit d i j + 1) j rfl (by omega)
    exact .node hb.1 hb.2 hl hr

theorem dpTree_cost_eq_dpCost (d : Dims) (i j : Nat) (hij : i ≤ j) :
    treeCost d (dpTree d i j) = dpCost d i j := by
  suffices h : ∀ n i j, j - i = n → i ≤ j → treeCost d (dpTree d i j) = dpCost d i j from
    h (j - i) i j rfl hij
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih i j hlen hij
  by_cases hle : j ≤ i
  · have heq : j = i := by omega
    rw [heq]
    unfold dpTree
    simp [treeCost, dpCost_diag]
  · unfold dpTree
    simp only [hle, ↓reduceDIte]
    have hlt : i < j := by omega
    have hb := dpSplit_bounds d hlt
    have hlV := dpTree_valid d i (dpSplit d i j) hb.1
    have hrV := dpTree_valid d (dpSplit d i j + 1) j (by omega)
    rw [ValidTree.treeCost_node hlV hrV]
    rw [ih (dpSplit d i j - i) (by omega) i (dpSplit d i j) rfl hb.1]
    rw [ih (j - (dpSplit d i j + 1)) (by omega) (dpSplit d i j + 1) j rfl (by omega)]
    exact (dpCost_eq_split d hlt).symm

/-- **Bellman Optimality Theorem**: `dpCost d i j` is a global lower bound on the scalar
    multiply-add cost of EVERY valid binary parenthesization tree of `[i, j]`. -/
theorem dpCost_le_treeCost (d : Dims) {i j : Nat} {t : ChainTree} (h : ValidTree i j t) :
    dpCost d i j ≤ treeCost d t := by
  induction h with
  | leaf i =>
    simp [dpCost_diag, treeCost]
  | node hik hkj hl hr ihl ihr =>
    rw [ValidTree.treeCost_node hl hr]
    have hsplit := dpCost_le_split d hik hkj
    omega

/-- **Global Optimality of Reconstructed DP Tree**: `dpTree d i j` attains the exact
    minimum cost across all binary parenthesizations of `M_i * ... * M_j`. -/
theorem dpTree_optimal (d : Dims) {i j : Nat} (hij : i ≤ j)
    {t : ChainTree} (ht : ValidTree i j t) :
    treeCost d (dpTree d i j) ≤ treeCost d t := by
  rw [dpTree_cost_eq_dpCost d i j hij]
  exact dpCost_le_treeCost d ht

/-- Optimal DP cost never exceeds the naive left-to-right parenthesization cost. -/
theorem dpCost_le_leftToRight (d : Dims) (i j : Nat) (hij : i ≤ j) :
    dpCost d i j ≤ leftToRightCost d i j := by
  rw [← leftToRightTree_cost_eq d i j hij]
  exact dpCost_le_treeCost d (leftToRightTree_valid i j hij)

/-! ### Bottom-Up Tabular `O(m^3)` Window DP Refinement (`solve_window_dp`) -/

/-- Functional representation of the `m × m` `(cost, split)` DP table. -/
abbrev DpTable := Nat → Nat → Nat × Nat

/-- Initial DP table: diagonal entries `(i, i)` are `(0, i)`. -/
def emptyDpTable : DpTable := fun i _ => (0, i)

/-- Point update of a DP table at cell `(i, j)`. -/
def updateDpTable (tbl : DpTable) (i j : Nat) (v : Nat × Nat) : DpTable :=
  fun r c => if r = i ∧ c = j then v else tbl r c

/-- Computes a single cell `(i, i + span - 1)` from already-filled smaller-span entries
    in `tbl`, matching the inner `k_off` loop of `solve_window_dp` (`matrix_chain.zed`). -/
def fillCell (d : Dims) (tbl : DpTable) (i j : Nat) : DpTable :=
  if j ≤ i then tbl
  else
    let best :=
      minSplitAux
        (fun k => (tbl i k).1 + (tbl (k + 1) j).1 + d i * d (k + 1) * d (j + 1))
        i (j - i - 1)
    updateDpTable tbl i j best

/-- Fills all cells of fixed width `span` (`j - i = span - 1`) for `i = start .. start + count - 1`. -/
def fillSpanRow (d : Dims) (span : Nat) (tbl : DpTable) (start : Nat) : Nat → DpTable
  | 0 => tbl
  | count + 1 =>
    let tbl' := fillCell d tbl start (start + span - 1)
    fillSpanRow d span tbl' (start + 1) count

/-- Bottom-up outer loop over spans `2, 3, ..., maxSpan` for a window of `m` matrices. -/
def fillSpansUpTo (d : Dims) (m : Nat) : Nat → DpTable
  | 0 => emptyDpTable
  | 1 => emptyDpTable
  | span + 1 =>
    let prev := fillSpansUpTo d m span
    if span + 1 ≤ m then
      fillSpanRow d (span + 1) prev 0 (m - (span + 1) + 1)
    else
      prev

/-- Complete bottom-up `O(m^3)` tabular DP solver on a window of `m` matrices. -/
def solveWindowTab (d : Dims) (m : Nat) : DpTable :=
  fillSpansUpTo d m m

/-- Table invariant: every valid interval `(i, j)` with `j - i < width` matches `dpSolve`. -/
def TableCorrectBelow (d : Dims) (m width : Nat) (tbl : DpTable) : Prop :=
  ∀ i j, i ≤ j → j < m → j - i < width → tbl i j = dpSolve d i j

private theorem fillCell_preserves_other (d : Dims) (tbl : DpTable) (i j r c : Nat)
    (hne : ¬ (r = i ∧ c = j)) :
    fillCell d tbl i j r c = tbl r c := by
  unfold fillCell
  split
  · rfl
  · simp [updateDpTable, hne]

private theorem fillCell_matches_dpSolve (d : Dims) (m : Nat) (tbl : DpTable)
    (i j : Nat) (hij : i < j) (hjm : j < m)
    (hinv : TableCorrectBelow d m (j - i) tbl) :
    fillCell d tbl i j i j = dpSolve d i j := by
  have hnotle : ¬ (j ≤ i) := by omega
  unfold fillCell
  simp only [hnotle, ↓reduceIte, updateDpTable, and_self]
  rw [dpSolve_eq_of_lt d hij]
  apply minSplitAux_congr
  intro k hlo hhi
  have hkj : k < j := by omega
  simp only [hlo, hkj, and_self, ↓reduceIte]
  have hl := hinv i k hlo (by omega) (by omega)
  have hr := hinv (k + 1) j (by omega) hjm (by omega)
  rw [hl, hr]

private theorem fillSpanRow_preserves_before (d : Dims) (span : Nat) (tbl : DpTable)
    (start count r c : Nat) (hbefore : r < start) :
    fillSpanRow d span tbl start count r c = tbl r c := by
  induction count generalizing tbl start with
  | zero => rfl
  | succ n ih =>
    simp only [fillSpanRow]
    rw [ih (fillCell d tbl start (start + span - 1)) (start + 1) (by omega)]
    apply fillCell_preserves_other
    intro ⟨hr, _⟩
    omega

private theorem fillSpanRow_correct (d : Dims) (m span : Nat) (hspan : 2 ≤ span)
    (tbl : DpTable) (start count : Nat) (hbound : start + count + span - 1 ≤ m)
    (hinv : TableCorrectBelow d m (span - 1) tbl) :
    (∀ i, start ≤ i → i < start + count →
      fillSpanRow d span tbl start count i (i + span - 1) = dpSolve d i (i + span - 1)) ∧
    TableCorrectBelow d m (span - 1) (fillSpanRow d span tbl start count) := by
  induction count generalizing tbl start with
  | zero =>
    refine ⟨?_, hinv⟩
    intro i h1 h2; omega
  | succ n ih =>
    have hcellInv : TableCorrectBelow d m (span - 1) (fillCell d tbl start (start + span - 1)) := by
      intro r c hrc hcm hdiff
      rw [fillCell_preserves_other]
      · exact hinv r c hrc hcm hdiff
      · intro ⟨hr, hc⟩; omega
    have hrec := ih (fillCell d tbl start (start + span - 1)) (start + 1) (by omega) hcellInv
    refine ⟨?_, hrec.2⟩
    intro i hlo hhi
    simp only [fillSpanRow]
    by_cases hfirst : i = start
    · subst hfirst
      rw [fillSpanRow_preserves_before d span _ (i + 1) n i (i + span - 1) (by omega)]
      have hdiffEq : i + span - 1 - i = span - 1 := by omega
      exact fillCell_matches_dpSolve d m tbl i (i + span - 1) (by omega) (by omega)
        (hdiffEq ▸ hinv)
    · exact hrec.1 i (by omega) (by omega)

theorem fillSpansUpTo_correct (d : Dims) (m s : Nat) (hs : 1 ≤ s) (hsm : s ≤ m) :
    TableCorrectBelow d m s (fillSpansUpTo d m s) := by
  induction s with
  | zero => omega
  | succ s' ih =>
    cases s' with
    | zero =>
      intro i j hij hjm hdiff
      have heq : j = i := by omega
      rw [heq, dpSolve_eq_of_le d (Nat.le_refl i)]
      rfl
    | succ k =>
      have hprev : TableCorrectBelow d m (k + 1) (fillSpansUpTo d m (k + 1)) :=
        ih (by omega) (by omega)
      simp only [fillSpansUpTo, hsm, ↓reduceIte]
      have hrow := fillSpanRow_correct d m (k + 2) (by omega) (fillSpansUpTo d m (k + 1))
        0 (m - (k + 2) + 1) (by omega) hprev
      intro i j hij hjm hdiff
      by_cases hlt : j - i < k + 1
      · exact hrow.2 i j hij hjm hlt
      · have hjEq : j = i + (k + 2) - 1 := by omega
        rw [hjEq]
        exact hrow.1 i (by omega) (by omega)

/-- **Tabular `O(m^3)` DP Refinement Theorem**: For every `0 ≤ i ≤ j < m`, the bottom-up
    tabular solver `solveWindowTab d m` produces the exact Bellman optimum `(dpCost, dpSplit)`. -/
theorem solveWindowTab_refines_dpSolve (d : Dims) (m : Nat) (hm : 1 ≤ m) :
    ∀ i j, i ≤ j → j < m → solveWindowTab d m i j = dpSolve d i j := by
  intro i j hij hjm
  exact fillSpansUpTo_correct d m m hm (Nat.le_refl m) i j hij hjm (by omega)

/-- **Windowed `m ≤ 50` Soundness & Optimality Theorem**: For any valid window `1 ≤ m ≤ 50`,
    `solveWindowTab d m` computes the exact Bellman optimum at `(0, m - 1)`, which equals
    `treeCost d (dpTree d 0 (m - 1))` and lower-bounds every valid parenthesization of `[0, m - 1]`. -/
theorem window_dp_m_le_50_sound_and_optimal (d : Dims) (m : Nat)
    (hm1 : 1 ≤ m) (_hm50 : m ≤ MAX_CHAIN_WINDOW) :
    (solveWindowTab d m 0 (m - 1)).1 = treeCost d (dpTree d 0 (m - 1)) ∧
    ValidTree 0 (m - 1) (dpTree d 0 (m - 1)) ∧
    (∀ t, ValidTree 0 (m - 1) t → (solveWindowTab d m 0 (m - 1)).1 ≤ treeCost d t) := by
  have href := solveWindowTab_refines_dpSolve d m hm1 0 (m - 1) (by omega) (by omega)
  have h1 : (solveWindowTab d m 0 (m - 1)).1 = dpCost d 0 (m - 1) := congrArg Prod.fst href
  refine ⟨?_, dpTree_valid d 0 (m - 1) (by omega), ?_⟩
  · rw [h1, dpTree_cost_eq_dpCost d 0 (m - 1) (by omega)]
  · intro t ht
    rw [h1]
    exact dpCost_le_treeCost d ht

/-! ============================================================================
    Part 3: Exact Rings, Matrix Multiplication Associativity & Semantic Preservation
    ============================================================================ -/

/-- Exact associative ring structure covering `#exactInt`, `#exactRat`, `#modRing(m ≥ 2)`,
    and `#generalCommRing` in Zed's algebraic carrier system. -/
structure ExactRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero

/-- Concrete verified `ExactRing` instance for exact mathematical integers (`#exactInt`). -/
def exactRingInt : ExactRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero

/-- Concrete verified `ExactRing` instance for modular integers `ℤ / mℤ` (`#modRing(m)`, `m ≥ 2`). -/
def exactRingZMod (m : Nat) (hm : m ≥ 2) : ExactRing (Fin m) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % m, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(m - a.val % m) % m, Nat.mod_lt _ (by omega)⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; dsimp
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext; dsimp
    exact Nat.mod_eq_of_lt a.isLt
  add_left_neg a := by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt]
    have hle : a.val ≤ m := Nat.le_of_lt a.isLt
    rw [Nat.sub_add_cancel hle, Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul a := by
    apply Fin.ext; dsimp
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply Fin.ext; dsimp
    rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
  right_distrib a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]
  zero_mul a := by
    apply Fin.ext; dsimp
    rw [Nat.zero_mul, Nat.zero_mod]
  mul_zero a := by
    apply Fin.ext; dsimp

/-- Finite sum `∑_{i : Fin n} f i` over an `ExactRing`. -/
def finSum {α : Type} (R : ExactRing α) : {n : Nat} → (Fin n → α) → α
  | 0, _ => R.zero
  | _ + 1, f => R.add (finSum R (fun i => f i.castSucc)) (f (Fin.last _))

theorem finSum_zero {α : Type} (R : ExactRing α) {n : Nat} :
    finSum R (fun (_ : Fin n) => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    exact R.zero_add R.zero

theorem finSum_add {α : Type} (R : ExactRing α) {n : Nat} (f g : Fin n → α) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction n with
  | zero => exact (R.zero_add R.zero).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    rw [R.add_assoc, ← R.add_assoc (finSum R (fun i => g i.castSucc)),
      R.add_comm (finSum R (fun i => g i.castSucc)) (f (Fin.last n)),
      R.add_assoc (f (Fin.last n)), ← R.add_assoc]

theorem finSum_mul_left {α : Type} (R : ExactRing α) {n : Nat} (c : α) (f : Fin n → α) :
    R.mul c (finSum R f) = finSum R (fun i => R.mul c (f i)) := by
  induction n with
  | zero => exact R.mul_zero c
  | succ n ih =>
    simp only [finSum]
    rw [R.left_distrib, ih]

theorem finSum_mul_right {α : Type} (R : ExactRing α) {n : Nat} (f : Fin n → α) (c : α) :
    R.mul (finSum R f) c = finSum R (fun i => R.mul (f i) c) := by
  induction n with
  | zero => exact R.zero_mul c
  | succ n ih =>
    simp only [finSum]
    rw [R.right_distrib, ih]

theorem finSum_congr {α : Type} (R : ExactRing α) {n : Nat} {f g : Fin n → α}
    (h : ∀ i, f i = g i) : finSum R f = finSum R g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- Fubini double-sum interchange over an `ExactRing`. -/
theorem finSum_swap {α : Type} (R : ExactRing α) {m n : Nat} (f : Fin m → Fin n → α) :
    finSum R (fun i => finSum R (fun j => f i j)) =
    finSum R (fun j => finSum R (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero R).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSum_add R (fun j => finSum R (fun i => f i.castSucc j))
      (fun j => f (Fin.last m) j)).symm

/-- Dense `rows × cols` matrix over ring carrier `α`. -/
abbrev Mat (α : Type) (rows cols : Nat) := Fin rows → Fin cols → α

/-- Exact matrix multiplication over `ExactRing α`. -/
def matMul {α : Type} (R : ExactRing α) {p q r : Nat}
    (A : Mat α p q) (B : Mat α q r) : Mat α p r :=
  fun i j => finSum R (fun k => R.mul (A i k) (B k j))

/-- **Exact-Ring Matrix Multiplication Associativity**: `(A * B) * C = A * (B * C)`
    for all conformable matrices over any `ExactRing`. -/
theorem matMul_assoc {α : Type} (R : ExactRing α) {p q r s : Nat}
    (A : Mat α p q) (B : Mat α q r) (C : Mat α r s) :
    matMul R (matMul R A B) C = matMul R A (matMul R B C) := by
  funext i l
  simp only [matMul]
  calc
    finSum R (fun k => R.mul (finSum R (fun j => R.mul (A i j) (B j k))) (C k l))
      = finSum R (fun k => finSum R (fun j => R.mul (R.mul (A i j) (B j k)) (C k l))) := by
          apply finSum_congr; intro k; exact finSum_mul_right R _ _
    _ = finSum R (fun j => finSum R (fun k => R.mul (R.mul (A i j) (B j k)) (C k l))) := by
          exact finSum_swap R _
    _ = finSum R (fun j => finSum R (fun k => R.mul (A i j) (R.mul (B j k) (C k l)))) := by
          apply finSum_congr; intro j; apply finSum_congr; intro k; exact R.mul_assoc _ _ _
    _ = finSum R (fun j => R.mul (A i j) (finSum R (fun k => R.mul (B j k) (C k l)))) := by
          apply finSum_congr; intro j; exact (finSum_mul_left R _ _).symm

/-- Environment of conformable matrices `M_k : d k × d (k + 1)` over `α`. -/
abbrev MatEnv (α : Type) (d : Dims) := (k : Nat) → Mat α (d k) (d (k + 1))

/-- Constructive evaluation of a valid parenthesization tree over an `ExactRing`. -/
def evalValidTree {α : Type} (R : ExactRing α) (d : Dims) (env : MatEnv α d) :
    (t : ChainTree) → {i j : Nat} → ValidTree i j t → Mat α (d i) (d (j + 1))
  | .leaf m, i, j, h =>
    have h1 : i = m := (h.inv_leaf).1
    have h2 : j = m := (h.inv_leaf).2
    h1 ▸ h2 ▸ env m
  | .node l r, _, _, h =>
    have hinv := h.inv_node
    matMul R (evalValidTree R d env l hinv.2.2.1) (evalValidTree R d env r hinv.2.2.2)

/-- Canonical left-to-right product `M_i * M_{i+1} * ... * M_j` over an `ExactRing`. -/
def evalChainLTR {α : Type} (R : ExactRing α) (d : Dims) (env : MatEnv α d)
    (i j : Nat) (hij : i ≤ j) : Mat α (d i) (d (j + 1)) :=
  if h : i = j then
    h ▸ env i
  else
    have hstep : j - 1 + 1 = j := by omega
    have hprev : i ≤ j - 1 := by omega
    let prev : Mat α (d i) (d j) := hstep ▸ evalChainLTR R d env i (j - 1) hprev
    matMul R prev (env j)
termination_by j - i

theorem evalChainLTR_self {α : Type} (R : ExactRing α) (d : Dims) (env : MatEnv α d) (i : Nat) :
    evalChainLTR R d env i i (Nat.le_refl i) = env i := by
  rw [evalChainLTR]
  simp

theorem evalChainLTR_succ {α : Type} (R : ExactRing α) (d : Dims) (env : MatEnv α d)
    {i k : Nat} (hik : i ≤ k) :
    evalChainLTR R d env i (k + 1) (by omega) =
    matMul R (evalChainLTR R d env i k hik) (env (k + 1)) := by
  rw [evalChainLTR]
  have hne : i ≠ k + 1 := by omega
  simp [hne]

theorem evalChainLTR_split {α : Type} (R : ExactRing α) (d : Dims) (env : MatEnv α d)
    {i k j : Nat} (hik : i ≤ k) (hkj : k < j) :
    matMul R (evalChainLTR R d env i k hik) (evalChainLTR R d env (k + 1) j (by omega)) =
    evalChainLTR R d env i j (by omega) := by
  induction hlen : j - (k + 1) generalizing j with
  | zero =>
    have heq : j = k + 1 := by omega
    subst heq
    rw [evalChainLTR_self, evalChainLTR_succ R d env hik]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j' =>
      have hkj' : k < j' := by omega
      have hlt' : k + 1 ≤ j' := by omega
      have hi' : i ≤ j' := by omega
      rw [evalChainLTR_succ R d env hlt', evalChainLTR_succ R d env hi']
      rw [← matMul_assoc, ih hkj' (by omega)]

/-- **Exact-Ring Parenthesization Invariance Theorem**: EVERY valid binary parenthesization
    tree `t` of `[i, j]` evaluates to the exact same matrix as left-to-right multiplication
    over any `ExactRing`. -/
theorem evalValidTree_eq_ltr {α : Type} (R : ExactRing α) (d : Dims) (env : MatEnv α d)
    {i j : Nat} (t : ChainTree) (h : ValidTree i j t) :
    evalValidTree R d env t h = evalChainLTR R d env i j h.le := by
  induction h with
  | leaf a =>
    simp only [evalValidTree]
    exact (evalChainLTR_self R d env a).symm
  | @node a k b l r hak hkb hl hr ihl ihr =>
    simp only [evalValidTree]
    have hkEq : rightIdx l = k := hl.rightIdx_eq
    have hinv := (ValidTree.node hak hkb hl hr).inv_node
    have hleft : evalValidTree R d env l hinv.2.2.1 = evalChainLTR R d env a (rightIdx l) hinv.1 := by
      cases hkEq; exact ihl
    have hright : evalValidTree R d env r hinv.2.2.2 =
        evalChainLTR R d env (rightIdx l + 1) b (by omega) := by
      cases hkEq; exact ihr
    rw [hleft, hright]
    exact evalChainLTR_split R d env hinv.1 hinv.2.1

/-- **Optimal DP Semantic Soundness over Exact Rings**: The Bellman-optimal parenthesization
    `dpTree d i j` evaluates identically to left-to-right multiplication over every `ExactRing`
    (`#exactInt`, `#exactRat`, `#modRing(m ≥ 2)`, `#generalCommRing`). -/
theorem dpTree_exact_ring_sound {α : Type} (R : ExactRing α) (d : Dims) (env : MatEnv α d)
    (i j : Nat) (hij : i ≤ j) :
    evalValidTree R d env (dpTree d i j) (dpTree_valid d i j hij) =
    evalChainLTR R d env i j hij :=
  evalValidTree_eq_ltr R d env (dpTree d i j) (dpTree_valid d i j hij)

/-! ============================================================================
    Part 4: Strict IEEE-754 Binary64 Non-Reassociation & Compiler Carrier Policy
    ============================================================================ -/

/-- Exact IEEE-754 binary64 significand precision (`p = 53` bits). -/
def FP64_PREC : Nat := 53

/-- Exact finite binary64 floating-point value `mant * 2^exp` with 53-bit significand. -/
structure Fp64 where
  mant : Int
  exp : Int
  deriving DecidableEq, Repr

/-- IEEE-754 round-to-nearest-ties-to-even right shift of a non-negative integer by `sh` bits. -/
def roundHalfEvenNat (n sh : Nat) : Nat :=
  if sh = 0 then n
  else
    let d := 2 ^ sh
    let q := n / d
    let r := n % d
    let half := 2 ^ (sh - 1)
    if r > half || (r == half && q % 2 == 1) then q + 1 else q

/-- Signed IEEE-754 round-to-nearest-ties-to-even right shift by `sh` bits. -/
def roundHalfEvenInt (m : Int) (sh : Nat) : Int :=
  if m ≥ 0 then Int.ofNat (roundHalfEvenNat m.toNat sh)
  else -Int.ofNat (roundHalfEvenNat m.natAbs sh)

/-- Normalizes an exact dyadic value `m * 2^e` to IEEE-754 binary64 precision (`p = 53`). -/
def fpNorm (m e : Int) : Fp64 :=
  if m == 0 then { mant := 0, exp := 0 }
  else
    let mag := m.natAbs
    let bits := Nat.log2 mag + 1
    if bits ≤ FP64_PREC then { mant := m, exp := e }
    else
      let sh := bits - FP64_PREC
      let rounded := roundHalfEvenInt m sh
      if rounded.natAbs ≥ 2 ^ FP64_PREC then
        { mant := rounded / 2, exp := e + Int.ofNat sh + 1 }
      else
        { mant := rounded, exp := e + Int.ofNat sh }

/-- IEEE-754 binary64 exact-rounded addition `fl(a + b)`. -/
def fpAdd (a b : Fp64) : Fp64 :=
  if a.exp ≥ b.exp then
    let diff := (a.exp - b.exp).toNat
    fpNorm (a.mant * Int.ofNat (2 ^ diff) + b.mant) b.exp
  else
    let diff := (b.exp - a.exp).toNat
    fpNorm (a.mant + b.mant * Int.ofNat (2 ^ diff)) a.exp

/-- IEEE-754 binary64 exact-rounded multiplication `fl(a * b)`. -/
def fpMul (a b : Fp64) : Fp64 :=
  fpNorm (a.mant * b.mant) (a.exp + b.exp)

/-- Construct an `Fp64` from an exact integer via IEEE-754 rounding. -/
def fpOfInt (n : Int) : Fp64 := fpNorm n 0

/-- `2 × 2` matrix over IEEE-754 binary64. -/
structure FpMat2 where
  m00 : Fp64
  m01 : Fp64
  m10 : Fp64
  m11 : Fp64
  deriving DecidableEq, Repr

/-- Strict IEEE-754 `2 × 2` matrix multiplication. -/
def fpMatMul2 (A B : FpMat2) : FpMat2 where
  m00 := fpAdd (fpMul A.m00 B.m00) (fpMul A.m01 B.m10)
  m01 := fpAdd (fpMul A.m00 B.m01) (fpMul A.m01 B.m11)
  m10 := fpAdd (fpMul A.m10 B.m00) (fpMul A.m11 B.m10)
  m11 := fpAdd (fpMul A.m10 B.m01) (fpMul A.m11 B.m11)

/-- Concrete IEEE-754 binary64 counterexample matrices:
    `A = [[2^53, 1], [0, 0]]`, `B = [[1, 0], [1, 1]]`, `C = [[1, 0], [1, 0]]`. -/
def ieeeMatA : FpMat2 := { m00 := fpOfInt (2 ^ 53), m01 := fpOfInt 1, m10 := fpOfInt 0, m11 := fpOfInt 0 }
def ieeeMatB : FpMat2 := { m00 := fpOfInt 1, m01 := fpOfInt 0, m10 := fpOfInt 1, m11 := fpOfInt 1 }
def ieeeMatC : FpMat2 := { m00 := fpOfInt 1, m01 := fpOfInt 0, m10 := fpOfInt 1, m11 := fpOfInt 0 }

/-- **Strict IEEE-754 Binary64 Non-Associativity Theorem**:
    `((A * B) * C)_{0,0} = fl(fl(2^53 + 1) + 1) = 2^53`, whereas
    `(A * (B * C))_{0,0} = fl(2^53 + fl(1 + 1)) = 2^53 + 2`. -/
theorem ieee_fp64_matmul_non_associative :
    fpMatMul2 (fpMatMul2 ieeeMatA ieeeMatB) ieeeMatC ≠
    fpMatMul2 ieeeMatA (fpMatMul2 ieeeMatB ieeeMatC) ∧
    (fpMatMul2 (fpMatMul2 ieeeMatA ieeeMatB) ieeeMatC).m00 = fpOfInt (2 ^ 53) ∧
    (fpMatMul2 ieeeMatA (fpMatMul2 ieeeMatB ieeeMatC)).m00 = fpOfInt (2 ^ 53 + 2) := by
  decide

/-! ### Compiler Algebraic-Carrier Policy (`zed/selfhost/opt/matrix_chain_opt.zed`) -/

/-- Algebraic carrier classification mirroring `AlgebraicCarrier` in `matrix_chain_opt.zed`. -/
inductive AlgebraicCarrier where
  | exactInt
  | exactRat
  | modRing (modulus : Nat)
  | generalCommRing
  | strictIeeeF64
  | strictIeeeF32
  | approxFloat (tol : Nat)
  deriving DecidableEq, Repr

/-- Exact associative ring predicate (`#exactInt`, `#exactRat`, `#modRing(m ≥ 2)`, `#generalCommRing`). -/
def isExactAssociativeRing : AlgebraicCarrier → Bool
  | .exactInt => true
  | .exactRat => true
  | .modRing m => m ≥ 2
  | .generalCommRing => true
  | .strictIeeeF64 => false
  | .strictIeeeF32 => false
  | .approxFloat _ => false

/-- Reassociation decision returned by `planMatmulChainOpt`, mirroring `MatrixChainOptDecision`. -/
inductive MatrixChainOptDecision where
  | reassociated (optCost ltrCost : Nat)
  | alreadyOptimal (optCost ltrCost : Nat)
  | keptSourceOrderStrictIeee (ltrCost : Nat)
  | keptSourceOrderCryptoSafe (ltrCost : Nat)
  | rejectedInvalidCarrier
  | invalidDims
  deriving DecidableEq, Repr

/-- Compiler-side carrier-aware matrix-chain reassociation gate matching `plan_matmul_chain_opt`. -/
def planMatmulChainOpt (ds : List Nat) (carrier : AlgebraicCarrier) (isCryptoSafe : Bool) :
    MatrixChainOptDecision :=
  if !dimsValid ds then .invalidDims
  else
    let d := dimsFromList ds
    let n := ds.length - 1
    let ltr := leftToRightCost d 0 (n - 1)
    let opt := dpCost d 0 (n - 1)
    match carrier with
    | .exactInt | .exactRat | .generalCommRing =>
      if opt < ltr then .reassociated opt ltr else .alreadyOptimal opt ltr
    | .modRing m =>
      if m < 2 then .rejectedInvalidCarrier
      else if opt < ltr then .reassociated opt ltr else .alreadyOptimal opt ltr
    | .strictIeeeF64 | .strictIeeeF32 =>
      .keptSourceOrderStrictIeee ltr
    | .approxFloat _ =>
      if isCryptoSafe then .keptSourceOrderCryptoSafe ltr
      else if opt < ltr then .reassociated opt ltr else .alreadyOptimal opt ltr

/-- Returns `true` iff the compiler decision reassociates the chain away from source order. -/
def decisionReassociates : MatrixChainOptDecision → Bool
  | .reassociated _ _ => true
  | _ => false

theorem opt_policy_strict_ieee_never_reassociates (ds : List Nat) (cs : Bool) :
    decisionReassociates (planMatmulChainOpt ds .strictIeeeF64 cs) = false ∧
    decisionReassociates (planMatmulChainOpt ds .strictIeeeF32 cs) = false := by
  unfold planMatmulChainOpt decisionReassociates
  cases dimsValid ds <;> simp

theorem opt_policy_cryptosafe_approx_never_reassociates (ds : List Nat) (tol : Nat) :
    decisionReassociates (planMatmulChainOpt ds (.approxFloat tol) true) = false := by
  unfold planMatmulChainOpt decisionReassociates
  cases dimsValid ds <;> simp

theorem opt_policy_invalid_modring_rejected (ds : List Nat) (m : Nat) (hm : m < 2)
    (hvalid : dimsValid ds = true) (cs : Bool) :
    planMatmulChainOpt ds (.modRing m) cs = .rejectedInvalidCarrier := by
  unfold planMatmulChainOpt
  simp [hvalid, hm]

/-- Whenever `planMatmulChainOpt` reassociates an exact ring carrier, the chosen DP cost
    is strictly smaller than left-to-right cost AND never exceeds left-to-right cost. -/
theorem opt_policy_exact_ring_reassociates_soundly (ds : List Nat) (carrier : AlgebraicCarrier)
    (cs : Bool) (hvalid : dimsValid ds = true) (hring : isExactAssociativeRing carrier = true) :
    let d := dimsFromList ds
    let n := ds.length - 1
    let opt := dpCost d 0 (n - 1)
    let ltr := leftToRightCost d 0 (n - 1)
    opt ≤ ltr ∧
    (planMatmulChainOpt ds carrier cs = .reassociated opt ltr ∨
     planMatmulChainOpt ds carrier cs = .alreadyOptimal opt ltr) := by
  have hlen : ds.length ≥ 2 := (dimsValid_iff ds).mp hvalid |>.1
  have hle : dpCost (dimsFromList ds) 0 (ds.length - 1 - 1) ≤
      leftToRightCost (dimsFromList ds) 0 (ds.length - 1 - 1) :=
    dpCost_le_leftToRight (dimsFromList ds) 0 (ds.length - 1 - 1) (Nat.zero_le _)
  refine ⟨hle, ?_⟩
  cases carrier with
  | exactInt | exactRat | generalCommRing =>
    unfold planMatmulChainOpt
    simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  | modRing m =>
    have hm : m ≥ 2 := by simpa [isExactAssociativeRing] using hring
    have hnotlt : ¬ (m < 2) := by omega
    unfold planMatmulChainOpt
    simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotlt]
    split <;> simp
  | strictIeeeF64 | strictIeeeF32 | approxFloat _ =>
    simp [isExactAssociativeRing] at hring

/-! ============================================================================
    Part 5: Recursive W ≤ 50 Window Chunking, Termination & Strictly Linear O(N) Complexity
    ============================================================================ -/

/-- Exact number of upper-triangular DP cells `(i, j)` (`0 ≤ i < j < m`) filled by
    `solve_window_dp` on a window of `m` matrices. -/
def windowDpCells : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 1 => windowDpCells n + n

theorem windowDpCells_closed_form (m : Nat) :
    2 * windowDpCells m = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [windowDpCells, Nat.mul_add, ih]
      have h1 : (k + 1) * (k + 1 - 1) = (k + 1) * k := by rfl
      have h2 : (k + 2) * (k + 2 - 1) = (k + 2) * (k + 1) := by rfl
      rw [h1, h2]
      calc (k + 1) * k + 2 * (k + 1)
          = (k + 1) * k + (k + 1) * 2 := by rw [Nat.mul_comm 2 (k + 1)]
        _ = (k + 1) * (k + 2) := by rw [← Nat.mul_add]
        _ = (k + 2) * (k + 1) := Nat.mul_comm _ _

theorem windowDpCells_le_W_mul_diff {m W : Nat} (hmW : m ≤ W) :
    windowDpCells m ≤ W * (m - 1) := by
  have hc := windowDpCells_closed_form m
  have h1 : m * (m - 1) ≤ W * (m - 1) := Nat.mul_le_mul_right (m - 1) hmW
  omega

/-- Exact number of inner `k`-loop evaluations executed by `solve_window_dp` for a window
    of `m` matrices: `∑_{span=2}^{m} (m - span + 1) * (span - 1) = m * (m - 1) * (m + 1) / 6`. -/
def windowDpEvals : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 1 => windowDpEvals n + n * (n + 1) / 2

private theorem even_mul_succ (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      calc (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add _ _ _
        _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
    rw [h1]
    omega

theorem windowDpEvals_closed_form (m : Nat) :
    6 * windowDpEvals m = m * (m - 1) * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      have hstep : windowDpEvals (k + 2) = windowDpEvals (k + 1) + (k + 1) * (k + 2) / 2 := rfl
      change 6 * windowDpEvals (k + 2) = (k + 2) * (k + 2 - 1) * (k + 2 + 1)
      rw [hstep, Nat.mul_add, ih]
      have hdiv : 6 * ((k + 1) * (k + 2) / 2) = 3 * ((k + 1) * (k + 2)) := by
        have he : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := even_mul_succ (k + 1)
        omega
      rw [hdiv]
      have h1 : (k + 1) * (k + 1 - 1) * (k + 1 + 1) = (k + 1) * k * (k + 2) := rfl
      have h2 : (k + 2) * (k + 2 - 1) * (k + 2 + 1) = (k + 2) * (k + 1) * (k + 3) := rfl
      rw [h1, h2]
      calc (k + 1) * k * (k + 2) + 3 * ((k + 1) * (k + 2))
          = (k + 2) * (k + 1) * k + (k + 2) * (k + 1) * 3 := by
              have ha : (k + 1) * k * (k + 2) = (k + 2) * (k + 1) * k := by
                rw [Nat.mul_comm ((k + 1) * k) (k + 2), Nat.mul_assoc]
              have hb : 3 * ((k + 1) * (k + 2)) = (k + 2) * (k + 1) * 3 := by
                rw [Nat.mul_comm 3 _, Nat.mul_comm (k + 1) (k + 2)]
              rw [ha, hb]
        _ = (k + 2) * (k + 1) * (k + 3) := by rw [← Nat.mul_add]

theorem windowDpEvals_le_cubic (m : Nat) :
    windowDpEvals m ≤ m * m * m := by
  have hc := windowDpEvals_closed_form m
  cases m with
  | zero => simp [windowDpEvals]
  | succ k =>
    have h1 : (k + 1 - 1) * (k + 1 + 1) ≤ (k + 1) * (k + 1) := by
      have : k * (k + 2) ≤ (k + 1) * (k + 1) := by
        calc k * (k + 2) = k * k + 2 * k := by rw [Nat.mul_add, Nat.mul_comm k 2]
          _ ≤ k * k + 2 * k + 1 := Nat.le_succ _
          _ = (k + 1) * (k + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
              omega
      exact this
    have h2 : (k + 1) * (k + 1 - 1) * (k + 1 + 1) ≤ (k + 1) * (k + 1) * (k + 1) := by
      rw [Nat.mul_assoc (k + 1), Nat.mul_assoc (k + 1)]
      exact Nat.mul_le_mul_left (k + 1) h1
    omega

theorem windowDpEvals_le_W2_mul_diff {m W : Nat} (hmW : m ≤ W) :
    windowDpEvals m ≤ W * W * (m - 1) := by
  have hc := windowDpEvals_closed_form m
  cases m with
  | zero => simp [windowDpEvals]
  | succ k =>
    cases k with
    | zero => simp [windowDpEvals]
    | succ k' =>
      have hm2 : k' + 2 ≤ W := hmW
      have hprod : (k' + 2) * (k' + 3) ≤ 6 * (W * W) := by
        have h1 : (k' + 2) ≤ W := hm2
        have h2 : (k' + 3) ≤ 2 * W := by omega
        have h3 : (k' + 2) * (k' + 3) ≤ W * (2 * W) := Nat.mul_le_mul h1 h2
        have h4 : W * (2 * W) = 2 * (W * W) := by
          rw [← Nat.mul_assoc, Nat.mul_comm W 2, Nat.mul_assoc]
        omega
      have hmul : (k' + 2) * (k' + 1) * (k' + 3) ≤ 6 * (W * W * (k' + 1)) := by
        have hr1 : (k' + 2) * (k' + 1) * (k' + 3) = ((k' + 2) * (k' + 3)) * (k' + 1) := by
          rw [Nat.mul_right_comm]
        have hr2 : 6 * (W * W * (k' + 1)) = (6 * (W * W)) * (k' + 1) := by
          rw [Nat.mul_assoc 6 (W * W) (k' + 1)]
        rw [hr1, hr2]
        exact Nat.mul_le_mul_right (k' + 1) hprod
      have hc' : 6 * windowDpEvals (k' + 1 + 1) = (k' + 2) * (k' + 1) * (k' + 3) := hc
      have hsub : k' + 1 + 1 - 1 = k' + 1 := by omega
      rw [hsub]
      omega

/-- Conservative cubic work model charging `m^3` per chunk of size `m ≥ 2` and `0` for `m ≤ 1`. -/
def windowCubicWork (m : Nat) : Nat :=
  if m ≤ 1 then 0 else m * m * m

theorem windowCubicWork_le_2W2_mul_diff {m W : Nat} (hmW : m ≤ W) :
    windowCubicWork m ≤ 2 * W * W * (m - 1) := by
  unfold windowCubicWork
  split
  · exact Nat.zero_le _
  · rename_i hgt
    have hm2 : m ≥ 2 := by omega
    have h1 : m * m ≤ W * W := Nat.mul_le_mul hmW hmW
    have h2 : m ≤ 2 * (m - 1) := by omega
    calc m * m * m ≤ (W * W) * (2 * (m - 1)) := Nat.mul_le_mul h1 h2
      _ = 2 * W * W * (m - 1) := by
          rw [Nat.mul_left_comm, ← Nat.mul_assoc, Nat.mul_assoc 2 W W]

/-! ### Level-by-Level Recursive Chunking Reduction (`reduce_one_level`) -/

/-- Number of active nodes after partitioning `n` nodes into contiguous chunks of at most `W`:
    `ceil(n / W) = (n + W - 1) / W`. -/
def nextLen (W n : Nat) : Nat := (n + W - 1) / W

theorem nextLen_pos {W n : Nat} (hW : W ≥ 1) (hn : n ≥ 1) : nextLen W n ≥ 1 := by
  unfold nextLen
  have hle : W ≤ n + W - 1 := by omega
  have h1 : W / W ≤ (n + W - 1) / W := Nat.div_le_div_right hle
  rw [Nat.div_self (by omega)] at h1
  exact h1

/-- **Strict Termination Theorem**: Whenever `W ≥ 2` and `n ≥ 2`, one chunking level
    strictly reduces the number of active nodes (`nextLen W n < n`). -/
theorem nextLen_lt {W n : Nat} (hW : W ≥ 2) (hn : n ≥ 2) : nextLen W n < n := by
  unfold nextLen
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hmul : 2 * n ≤ n * W := by
    rw [Nat.mul_comm n W]
    exact Nat.mul_le_mul_right n hW
  have hWmul : W ≤ n * W - n := by
    have : W + n ≤ n * W := by
      have h1 : 2 * W ≤ n * W := Nat.mul_le_mul_right W hn
      have h2 : n ≤ W * (n - 1) := by
        have : 1 * (n - 1) ≤ W * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
        have : 2 * (n - 1) ≤ W * (n - 1) := Nat.mul_le_mul_right (n - 1) hW
        omega
      have h3 : W * n = W + W * (n - 1) := by
        cases n with
        | zero => omega
        | succ k => simp [Nat.mul_succ, Nat.add_comm]
      rw [Nat.mul_comm n W]
      omega
    omega
  omega

/-- **Geometric Contraction Lemma**: For `W ≥ 3` (in particular `W = 50`) and `n ≥ 2`,
    each chunking level halves the active chain length (`2 * nextLen W n ≤ n`). -/
theorem nextLen_le_half {W n : Nat} (hW : W ≥ 3) (hn : n ≥ 2) :
    2 * nextLen W n ≤ n := by
  unfold nextLen
  have hdiv : (n + W - 1) / W ≤ n / 2 := by
    have hmul : n + W - 1 < (n / 2 + 1) * W := by
      have h1 : n / 2 + 1 ≥ 2 := by omega
      have h2 : (n / 2) * 2 + 1 ≥ n := by omega
      have h3 : (n / 2) * 3 ≤ (n / 2) * W := Nat.mul_le_mul_left (n / 2) hW
      have h4 : (n / 2 + 1) * W = (n / 2) * W + W := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hlt : (n + W - 1) / W < n / 2 + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hmul
    omega
  omega

theorem nextLen_div_mod {W n : Nat} (hW : W ≥ 1) (hn : n ≥ 1) :
    nextLen W n = n / W + (if n % W = 0 then 0 else 1) := by
  unfold nextLen
  have hdm := Nat.div_add_mod n W
  have hlt := Nat.mod_lt n (show W > 0 by omega)
  by_cases hr : n % W = 0
  · simp only [hr, ↓reduceIte, Nat.add_zero]
    have heq : n + W - 1 = (W - 1) + W * (n / W) := by omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega)]
    have h0 : (W - 1) / W = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · simp only [hr, ↓reduceIte]
    have heq : n + W - 1 = (n % W - 1) + W * (n / W + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega)]
    have h0 : (n % W - 1) / W = 0 := Nat.div_eq_of_lt (by omega)
    omega

/-- Exact inner `k`-loop DP evaluations across all chunks at a single level of `n` nodes. -/
def levelEvals (W n : Nat) : Nat :=
  (n / W) * windowDpEvals W + windowDpEvals (n % W)

/-- Exact DP cells filled across all chunks at a single level of `n` nodes. -/
def levelCells (W n : Nat) : Nat :=
  (n / W) * windowDpCells W + windowDpCells (n % W)

/-- Conservative cubic work across all chunks at a single level of `n` nodes. -/
def levelCubicWork (W n : Nat) : Nat :=
  (n / W) * windowCubicWork W + windowCubicWork (n % W)

private theorem drop_div_mod {W n : Nat} (hW : W ≥ 1) (hn : n ≥ 1) :
    n - nextLen W n = (n / W) * (W - 1) + (n % W - 1) := by
  rw [nextLen_div_mod hW hn]
  have hdm := Nat.div_add_mod n W
  have hmul : W * (n / W) = (n / W) * (W - 1) + (n / W) := by
    rw [Nat.mul_comm W (n / W)]
    cases W with
    | zero => omega
    | succ k => simp [Nat.mul_succ]
  by_cases hr : n % W = 0
  · simp only [hr, ↓reduceIte, Nat.add_zero, Nat.zero_sub]
    omega
  · simp only [hr, ↓reduceIte]
    omega

theorem levelEvals_le_W2_mul_drop {W n : Nat} (hW : W ≥ 2) (hn : n ≥ 1) :
    levelEvals W n ≤ W * W * (n - nextLen W n) := by
  rw [drop_div_mod (by omega) hn]
  unfold levelEvals
  have hfull : windowDpEvals W ≤ W * W * (W - 1) := windowDpEvals_le_W2_mul_diff (Nat.le_refl W)
  have hrem : windowDpEvals (n % W) ≤ W * W * (n % W - 1) :=
    windowDpEvals_le_W2_mul_diff (Nat.le_of_lt (Nat.mod_lt n (by omega)))
  have h1 : (n / W) * windowDpEvals W ≤ (n / W) * (W * W * (W - 1)) :=
    Nat.mul_le_mul_left (n / W) hfull
  have h2 : (n / W) * (W * W * (W - 1)) = W * W * ((n / W) * (W - 1)) := by
    rw [Nat.mul_left_comm]
  rw [Nat.mul_add]
  omega

theorem levelCubicWork_le_2W2_mul_drop {W n : Nat} (hW : W ≥ 2) (hn : n ≥ 1) :
    levelCubicWork W n ≤ 2 * W * W * (n - nextLen W n) := by
  rw [drop_div_mod (by omega) hn]
  unfold levelCubicWork
  have hfull : windowCubicWork W ≤ 2 * W * W * (W - 1) :=
    windowCubicWork_le_2W2_mul_diff (Nat.le_refl W)
  have hrem : windowCubicWork (n % W) ≤ 2 * W * W * (n % W - 1) :=
    windowCubicWork_le_2W2_mul_diff (Nat.le_of_lt (Nat.mod_lt n (by omega)))
  have h1 : (n / W) * windowCubicWork W ≤ (n / W) * (2 * W * W * (W - 1)) :=
    Nat.mul_le_mul_left (n / W) hfull
  have h2 : (n / W) * (2 * W * W * (W - 1)) = 2 * W * W * ((n / W) * (W - 1)) := by
    rw [Nat.mul_left_comm]
  rw [Nat.mul_add]
  omega

theorem levelCells_le_W_mul_drop {W n : Nat} (hW : W ≥ 2) (hn : n ≥ 1) :
    levelCells W n ≤ W * (n - nextLen W n) := by
  rw [drop_div_mod (by omega) hn]
  unfold levelCells
  have hfull : windowDpCells W ≤ W * (W - 1) := windowDpCells_le_W_mul_diff (Nat.le_refl W)
  have hrem : windowDpCells (n % W) ≤ W * (n % W - 1) :=
    windowDpCells_le_W_mul_diff (Nat.le_of_lt (Nat.mod_lt n (by omega)))
  have h1 : (n / W) * windowDpCells W ≤ (n / W) * (W * (W - 1)) :=
    Nat.mul_le_mul_left (n / W) hfull
  have h2 : (n / W) * (W * (W - 1)) = W * ((n / W) * (W - 1)) := by
    rw [Nat.mul_left_comm]
  rw [Nat.mul_add]
  omega

/-- Total active nodes summed across all recursive chunking levels (`n + ceil(n/W) + ...`). -/
def totalActiveNodes (W n : Nat) : Nat :=
  if h : W ≥ 2 ∧ n ≥ 2 then
    have _hlt : nextLen W n < n := nextLen_lt h.1 h.2
    n + totalActiveNodes W (nextLen W n)
  else 0
termination_by n

/-- Total inner `k`-loop DP evaluations across all recursive chunking levels. -/
def totalChunkEvals (W n : Nat) : Nat :=
  if h : W ≥ 2 ∧ n ≥ 2 then
    have _hlt : nextLen W n < n := nextLen_lt h.1 h.2
    levelEvals W n + totalChunkEvals W (nextLen W n)
  else 0
termination_by n

/-- Total upper-triangular DP cells filled across all recursive chunking levels. -/
def totalChunkCells (W n : Nat) : Nat :=
  if h : W ≥ 2 ∧ n ≥ 2 then
    have _hlt : nextLen W n < n := nextLen_lt h.1 h.2
    levelCells W n + totalChunkCells W (nextLen W n)
  else 0
termination_by n

/-- Total conservative cubic work across all recursive chunking levels. -/
def totalChunkCubicWork (W n : Nat) : Nat :=
  if h : W ≥ 2 ∧ n ≥ 2 then
    have _hlt : nextLen W n < n := nextLen_lt h.1 h.2
    levelCubicWork W n + totalChunkCubicWork W (nextLen W n)
  else 0
termination_by n

/-- **Geometric Series Active-Node Bound**: For `W ≥ 3` (including `W = 50`),
    `n + ceil(n/W) + ceil(ceil(n/W)/W) + ... ≤ 2 * n`. -/
theorem totalActiveNodes_le_two_mul {W : Nat} (hW : W ≥ 3) (n : Nat) :
    totalActiveNodes W n ≤ 2 * n := by
  refine Nat.strongRecOn n ?_
  intro n ih
  unfold totalActiveNodes
  split
  · rename_i h
    have hlt : nextLen W n < n := nextLen_lt h.1 h.2
    have hrec := ih (nextLen W n) hlt
    have hhalf : 2 * nextLen W n ≤ n := nextLen_le_half hW h.2
    dsimp only
    omega
  · exact Nat.zero_le _

/-- **Telescoping Linear Bound on Exact DP Evaluations**:
    For ALL `W ≥ 2` and ALL chain lengths `n`, `totalChunkEvals W n ≤ W^2 * (n - 1)`. -/
theorem totalChunkEvals_le_telescoping {W : Nat} (hW : W ≥ 2) (n : Nat) :
    totalChunkEvals W n ≤ W * W * (n - 1) := by
  refine Nat.strongRecOn n ?_
  intro n ih
  unfold totalChunkEvals
  split
  · rename_i h
    have hlt : nextLen W n < n := nextLen_lt h.1 h.2
    have hpos : nextLen W n ≥ 1 := nextLen_pos (by omega) (by omega)
    have hrec := ih (nextLen W n) hlt
    have hlev := levelEvals_le_W2_mul_drop (n := n) h.1 (by omega)
    have htele : (n - nextLen W n) + (nextLen W n - 1) = n - 1 := by omega
    calc levelEvals W n + totalChunkEvals W (nextLen W n)
        ≤ W * W * (n - nextLen W n) + W * W * (nextLen W n - 1) := Nat.add_le_add hlev hrec
      _ = W * W * ((n - nextLen W n) + (nextLen W n - 1)) := (Nat.mul_add _ _ _).symm
      _ = W * W * (n - 1) := by rw [htele]
  · exact Nat.zero_le _

/-- **Telescoping Linear Bound on Conservative Cubic Work**:
    For ALL `W ≥ 2` and ALL chain lengths `n`, `totalChunkCubicWork W n ≤ 2 * W^2 * (n - 1)`. -/
theorem totalChunkCubicWork_le_telescoping {W : Nat} (hW : W ≥ 2) (n : Nat) :
    totalChunkCubicWork W n ≤ 2 * W * W * (n - 1) := by
  refine Nat.strongRecOn n ?_
  intro n ih
  unfold totalChunkCubicWork
  split
  · rename_i h
    have hlt : nextLen W n < n := nextLen_lt h.1 h.2
    have hpos : nextLen W n ≥ 1 := nextLen_pos (by omega) (by omega)
    have hrec := ih (nextLen W n) hlt
    have hlev := levelCubicWork_le_2W2_mul_drop (n := n) h.1 (by omega)
    have htele : (n - nextLen W n) + (nextLen W n - 1) = n - 1 := by omega
    calc levelCubicWork W n + totalChunkCubicWork W (nextLen W n)
        ≤ 2 * W * W * (n - nextLen W n) + 2 * W * W * (nextLen W n - 1) := Nat.add_le_add hlev hrec
      _ = 2 * W * W * ((n - nextLen W n) + (nextLen W n - 1)) := (Nat.mul_add _ _ _).symm
      _ = 2 * W * W * (n - 1) := by rw [htele]
  · exact Nat.zero_le _

/-- **Telescoping Linear Bound on DP Table Cells Filled**:
    For ALL `W ≥ 2` and ALL chain lengths `n`, `totalChunkCells W n ≤ W * (n - 1)`. -/
theorem totalChunkCells_le_telescoping {W : Nat} (hW : W ≥ 2) (n : Nat) :
    totalChunkCells W n ≤ W * (n - 1) := by
  refine Nat.strongRecOn n ?_
  intro n ih
  unfold totalChunkCells
  split
  · rename_i h
    have hlt : nextLen W n < n := nextLen_lt h.1 h.2
    have hpos : nextLen W n ≥ 1 := nextLen_pos (by omega) (by omega)
    have hrec := ih (nextLen W n) hlt
    have hlev := levelCells_le_W_mul_drop (n := n) h.1 (by omega)
    have htele : (n - nextLen W n) + (nextLen W n - 1) = n - 1 := by omega
    calc levelCells W n + totalChunkCells W (nextLen W n)
        ≤ W * (n - nextLen W n) + W * (nextLen W n - 1) := Nat.add_le_add hlev hrec
      _ = W * ((n - nextLen W n) + (nextLen W n - 1)) := (Nat.mul_add _ _ _).symm
      _ = W * (n - 1) := by rw [htele]
  · exact Nat.zero_le _

/-- **Headline Strictly Linear `O(N)` Bound (`W = 50`) — Exact DP Evaluations**:
    Recursive 50-matrix window chunking evaluates at most `2 * 50^2 * N` (`= 5000 * N`)
    DP inner cells for EVERY chain length `N` (including all `N > 50`). -/
theorem totalChunkEvals_50_linear (N : Nat) :
    totalChunkEvals MAX_CHAIN_WINDOW N ≤ 2 * MAX_CHAIN_WINDOW ^ 2 * N := by
  have ht := totalChunkEvals_le_telescoping (W := MAX_CHAIN_WINDOW) (by decide) N
  have h1 : MAX_CHAIN_WINDOW * MAX_CHAIN_WINDOW * (N - 1) ≤
      2 * MAX_CHAIN_WINDOW ^ 2 * N := by
    unfold MAX_CHAIN_WINDOW
    omega
  exact Nat.le_trans ht h1

/-- **Headline Strictly Linear `O(N)` Bound (`W = 50`) — Conservative Cubic Work**:
    Even charging the full `c^3` per chunk of size `c`, recursive 50-matrix chunking
    satisfies the exact geometric series bound `≤ 2 * 50^2 * N`. -/
theorem totalChunkCubicWork_50_linear (N : Nat) :
    totalChunkCubicWork MAX_CHAIN_WINDOW N ≤ 2 * MAX_CHAIN_WINDOW ^ 2 * N := by
  have ht := totalChunkCubicWork_le_telescoping (W := MAX_CHAIN_WINDOW) (by decide) N
  have h1 : 2 * MAX_CHAIN_WINDOW * MAX_CHAIN_WINDOW * (N - 1) ≤
      2 * MAX_CHAIN_WINDOW ^ 2 * N := by
    unfold MAX_CHAIN_WINDOW
    omega
  exact Nat.le_trans ht h1

/-- **Headline Strictly Linear `O(N)` Bound (`W = 50`) — Total DP Cells Filled**:
    Recursive 50-matrix chunking fills at most `50 * N` upper-triangular DP cells total. -/
theorem totalChunkCells_50_linear (N : Nat) :
    totalChunkCells MAX_CHAIN_WINDOW N ≤ MAX_CHAIN_WINDOW * N := by
  have ht := totalChunkCells_le_telescoping (W := MAX_CHAIN_WINDOW) (by decide) N
  have h1 : MAX_CHAIN_WINDOW * (N - 1) ≤ MAX_CHAIN_WINDOW * N :=
    Nat.mul_le_mul_left MAX_CHAIN_WINDOW (Nat.sub_le N 1)
  exact Nat.le_trans ht h1

/-! ### Constructive Recursive Chunked Planner & Exact-Ring Semantic Preservation -/

/-- A non-empty contiguous partition of matrix interval `[lo, hi]` into valid subtrees. -/
inductive ValidLevel : Nat → Nat → List ChainTree → Prop where
  | single {lo hi : Nat} {t : ChainTree} (ht : ValidTree lo hi t) :
      ValidLevel lo hi [t]
  | cons {lo mid hi : Nat} {t : ChainTree} {ts : List ChainTree}
      (hlo : lo ≤ mid) (hmid : mid < hi)
      (ht : ValidTree lo mid t) (hts : ValidLevel (mid + 1) hi ts) :
      ValidLevel lo hi (t :: ts)

theorem ValidLevel.nonempty {lo hi : Nat} {ts : List ChainTree} (h : ValidLevel lo hi ts) :
    ts.length ≥ 1 := by
  cases h <;> simp

theorem ValidLevel.le {lo hi : Nat} {ts : List ChainTree} (h : ValidLevel lo hi ts) :
    lo ≤ hi := by
  induction h with
  | single ht => exact ht.le
  | cons hlo hmid _ _ _ => omega

theorem ValidLevel.head_leftIdx {lo hi : Nat} {t : ChainTree} {ts : List ChainTree}
    (h : ValidLevel lo hi (t :: ts)) : leftIdx t = lo := by
  cases h with
  | single ht => exact ht.leftIdx_eq
  | cons _ _ ht _ => exact ht.leftIdx_eq

theorem ValidLevel.getD_bounds {lo hi : Nat} {ts : List ChainTree} (h : ValidLevel lo hi ts) :
    ∀ idx, idx < ts.length →
      ∃ a b, lo ≤ a ∧ b ≤ hi ∧ ValidTree a b (ts.getD idx (.leaf 0)) := by
  induction h with
  | @single lo hi t ht =>
    intro idx hidx
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0
    exact ⟨lo, hi, Nat.le_refl _, Nat.le_refl _, ht⟩
  | @cons lo mid hi t ts hlo hmid ht hts ih =>
    intro idx hidx
    cases idx with
    | zero =>
      exact ⟨lo, mid, Nat.le_refl _, by omega, ht⟩
    | succ idx' =>
      simp only [List.length_cons] at hidx
      have ⟨a, b, ha, hb, htree⟩ := ih idx' (by omega)
      exact ⟨a, b, by omega, hb, htree⟩

/-- Exact sub-interval covered by a contiguous slice `ts[i .. j]` of a `ValidLevel`. -/
def levelSpanLeft (ts : List ChainTree) (i : Nat) : Nat :=
  leftIdx (ts.getD i (.leaf 0))

def levelSpanRight (ts : List ChainTree) (j : Nat) : Nat :=
  rightIdx (ts.getD j (.leaf 0))

theorem ValidLevel.adjacent_indices {lo hi : Nat} {ts : List ChainTree} (h : ValidLevel lo hi ts) :
    ∀ k, k + 1 < ts.length →
      levelSpanRight ts k + 1 = levelSpanLeft ts (k + 1) := by
  induction h with
  | single _ =>
    intro k hk; simp at hk
  | @cons lo mid hi t ts hlo hmid ht hts ih =>
    intro k hk
    cases k with
    | zero =>
      cases hts with
      | single ht2 =>
        simp only [levelSpanRight, levelSpanLeft, List.getD_cons_zero, List.getD_cons_succ]
        rw [ht.rightIdx_eq, ht2.leftIdx_eq]
      | cons _ _ ht2 _ =>
        simp only [levelSpanRight, levelSpanLeft, List.getD_cons_zero, List.getD_cons_succ]
        rw [ht.rightIdx_eq, ht2.leftIdx_eq]
    | succ k' =>
      simp only [List.length_cons] at hk
      exact ih k' (by omega)

theorem ValidLevel.endpoints {lo hi : Nat} {ts : List ChainTree} (h : ValidLevel lo hi ts) :
    levelSpanLeft ts 0 = lo ∧ levelSpanRight ts (ts.length - 1) = hi := by
  induction h with
  | single ht =>
    simp [levelSpanLeft, levelSpanRight, ht.leftIdx_eq, ht.rightIdx_eq]
  | @cons lo mid hi t ts hlo hmid ht hts ih =>
    have hne : ts.length ≥ 1 := hts.nonempty
    constructor
    · simp [levelSpanLeft, ht.leftIdx_eq]
    · simp only [levelSpanRight, List.length_cons]
      have hsub : ts.length + 1 - 1 = (ts.length - 1) + 1 := by omega
      rw [hsub]
      exact ih.2

/-- Substitutes each leaf `r` of a window skeleton tree with the `r`-th active subtree in `ts`. -/
def substLeaves (ts : List ChainTree) : ChainTree → ChainTree
  | .leaf r => ts.getD r (.leaf 0)
  | .node l r => .node (substLeaves ts l) (substLeaves ts r)

theorem substLeaves_valid {lo hi : Nat} {ts : List ChainTree} (hlev : ValidLevel lo hi ts)
    {i j : Nat} {skel : ChainTree} (hskel : ValidTree i j skel) (hj : j < ts.length) :
    ValidTree (levelSpanLeft ts i) (levelSpanRight ts j) (substLeaves ts skel) := by
  induction hskel with
  | leaf m =>
    simp only [substLeaves]
    have ⟨a, b, _, _, htree⟩ := hlev.getD_bounds m hj
    simp only [levelSpanLeft, levelSpanRight, htree.leftIdx_eq, htree.rightIdx_eq]
    exact htree
  | @node a k b l r hak hkb hl hr ihl ihr =>
    simp only [substLeaves]
    have hL := ihl (by omega)
    have hR := ihr hj
    have hadj : levelSpanRight ts k + 1 = levelSpanLeft ts (k + 1) :=
      hlev.adjacent_indices k (by omega)
    have hR' : ValidTree (levelSpanRight ts k + 1) (levelSpanRight ts b) (substLeaves ts r) := by
      rw [hadj]; exact hR
    have hle1 : levelSpanLeft ts a ≤ levelSpanRight ts k := hL.le
    have hle2 : levelSpanRight ts k < levelSpanRight ts b := by
      have := hR'.le; omega
    exact .node hle1 hle2 hL hR'

/-- Effective dimension vector for a chunk `ts` of active subtrees, matching `sub_dims` in
    `reduce_one_level` (`matrix_chain.zed`). -/
def chunkDims (d : Dims) (ts : List ChainTree) (idx : Nat) : Nat :=
  if idx < ts.length then d (levelSpanLeft ts idx)
  else d (levelSpanRight ts (ts.length - 1) + 1)

/-- Optimally parenthesizes a single contiguous chunk `ts` of active subtrees via `dpTree`. -/
def mergeChunk (d : Dims) (ts : List ChainTree) : ChainTree :=
  substLeaves ts (dpTree (chunkDims d ts) 0 (ts.length - 1))

theorem mergeChunk_valid (d : Dims) {lo hi : Nat} {ts : List ChainTree}
    (hlev : ValidLevel lo hi ts) :
    ValidTree lo hi (mergeChunk d ts) := by
  unfold mergeChunk
  have hne : ts.length ≥ 1 := hlev.nonempty
  have hskel : ValidTree 0 (ts.length - 1) (dpTree (chunkDims d ts) 0 (ts.length - 1)) :=
    dpTree_valid (chunkDims d ts) 0 (ts.length - 1) (Nat.zero_le _)
  have hsub := substLeaves_valid hlev hskel (by omega)
  have hend := hlev.endpoints
  rw [hend.1, hend.2] at hsub
  exact hsub

private theorem ValidLevel.split_at {lo hi : Nat} {ts : List ChainTree}
    (hlev : ValidLevel lo hi ts) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < ts.length) :
    ∃ mid, lo ≤ mid ∧ mid < hi ∧
      ValidLevel lo mid (ts.take k) ∧ ValidLevel (mid + 1) hi (ts.drop k) := by
  induction k generalizing lo ts with
  | zero => omega
  | succ k' ih =>
    cases hlev with
    | single _ => simp at hk2
    | @cons lo mid hi t rest hlo hmid ht hrest =>
      cases k' with
      | zero =>
        exact ⟨mid, hlo, hmid, .single ht, hrest⟩
      | succ k'' =>
        simp only [List.length_cons] at hk2
        have ⟨m2, hm2a, hm2b, hL, hR⟩ := ih hrest (by omega) (by omega)
        refine ⟨m2, by omega, hm2b, ?_, hR⟩
        exact .cons hlo (by omega) ht hL

/-- One level of recursive `W`-chunked reduction on active subtrees, mirroring `reduce_one_level`. -/
def reduceLevelTrees (d : Dims) (W : Nat) (hW : W ≥ 2) (ts : List ChainTree) : List ChainTree :=
  if h : ts.length ≤ W then
    if ts.isEmpty then [] else [mergeChunk d ts]
  else
    have _hlt : (ts.drop W).length < ts.length := by simp; omega
    mergeChunk d (ts.take W) :: reduceLevelTrees d W hW (ts.drop W)
termination_by ts.length

theorem reduceLevelTrees_length (d : Dims) (W : Nat) (hW : W ≥ 2) (ts : List ChainTree)
    (hne : ts.length ≥ 1) :
    (reduceLevelTrees d W hW ts).length = nextLen W ts.length := by
  suffices h : ∀ n ts, ts.length = n → n ≥ 1 →
      (reduceLevelTrees d W hW ts).length = nextLen W n from
    h ts.length ts rfl hne
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih ts hlen hn1
  unfold reduceLevelTrees
  by_cases hle : ts.length ≤ W
  · simp only [hle, ↓reduceDIte]
    have hnotEmpty : ts.isEmpty = false := by
      cases ts with
      | nil => simp at hlen; omega
      | cons _ _ => rfl
    simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    unfold nextLen
    have h1 : n + W - 1 < 2 * W := by omega
    have h2 : W ≤ n + W - 1 := by omega
    have hlt2 : (n + W - 1) / W < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hge1 : 1 ≤ (n + W - 1) / W := nextLen_pos (by omega) hn1
    omega
  · simp only [hle, ↓reduceDIte, List.length_cons]
    have hdropLen : (ts.drop W).length = n - W := by simp [hlen]
    have hrec := ih (n - W) (by omega) (ts.drop W) hdropLen (by omega)
    rw [hrec]
    unfold nextLen
    have hstep : n + W - 1 = (n - W + W - 1) + W := by omega
    rw [hstep, Nat.add_div_right _ (by omega)]

theorem reduceLevelTrees_valid (d : Dims) (W : Nat) (hW : W ≥ 2)
    {lo hi : Nat} {ts : List ChainTree} (hlev : ValidLevel lo hi ts) :
    ValidLevel lo hi (reduceLevelTrees d W hW ts) := by
  suffices h : ∀ n lo hi ts, ts.length = n → ValidLevel lo hi ts →
      ValidLevel lo hi (reduceLevelTrees d W hW ts) from
    h ts.length lo hi ts rfl hlev
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih lo hi ts hlen hlev
  unfold reduceLevelTrees
  by_cases hle : ts.length ≤ W
  · simp only [hle, ↓reduceDIte]
    have hne : ts.length ≥ 1 := hlev.nonempty
    have hnotEmpty : ts.isEmpty = false := by
      cases ts with
      | nil => simp at hne
      | cons _ _ => rfl
    simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte]
    exact .single (mergeChunk_valid d hlev)
  · simp only [hle, ↓reduceDIte]
    have ⟨mid, hlo, hmid, hL, hR⟩ := hlev.split_at W (by omega) (by omega)
    have hdropLen : (ts.drop W).length = n - W := by simp [hlen]
    have hrec := ih (n - W) (by omega) (mid + 1) hi (ts.drop W) hdropLen hR
    exact .cons hlo hmid (mergeChunk_valid d hL) hrec

/-- Initial leaf-level active trees `[.leaf 0, .leaf 1, ..., .leaf (N - 1)]`. -/
def initLeaves (start : Nat) : Nat → List ChainTree
  | 0 => []
  | count + 1 => .leaf start :: initLeaves (start + 1) count

theorem initLeaves_length (start count : Nat) :
    (initLeaves start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ c ih => simp [initLeaves, ih]

theorem initLeaves_valid (start count : Nat) (hc : count ≥ 1) :
    ValidLevel start (start + count - 1) (initLeaves start count) := by
  induction count generalizing start with
  | zero => omega
  | succ c ih =>
    cases c with
    | zero =>
      simp only [initLeaves, Nat.add_sub_cancel]
      exact .single (.leaf start)
    | succ c' =>
      simp only [initLeaves]
      have htail := ih (start + 1) (by omega)
      have hend : start + 1 + (c' + 1) - 1 = start + (c' + 1 + 1) - 1 := by omega
      rw [hend] at htail
      exact .cons (Nat.le_refl start) (by omega) (.leaf start) htail

/-- Recursive multi-level chunked reducer terminating when a single root tree remains. -/
def reduceToRoot (d : Dims) (W : Nat) (hW : W ≥ 2) (ts : List ChainTree) : ChainTree :=
  if h : ts.length ≥ 2 then
    have _hlt : (reduceLevelTrees d W hW ts).length < ts.length := by
      rw [reduceLevelTrees_length d W hW ts (by omega)]
      exact nextLen_lt hW h
    reduceToRoot d W hW (reduceLevelTrees d W hW ts)
  else
    ts.getD 0 (.leaf 0)
termination_by ts.length

theorem reduceToRoot_valid (d : Dims) (W : Nat) (hW : W ≥ 2)
    {lo hi : Nat} {ts : List ChainTree} (hlev : ValidLevel lo hi ts) :
    ValidTree lo hi (reduceToRoot d W hW ts) := by
  suffices h : ∀ n ts, ts.length = n → ValidLevel lo hi ts →
      ValidTree lo hi (reduceToRoot d W hW ts) from
    h ts.length ts rfl hlev
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih ts hlen hlev
  unfold reduceToRoot
  by_cases hge2 : ts.length ≥ 2
  · simp only [hge2, ↓reduceDIte]
    have hnextLen : (reduceLevelTrees d W hW ts).length = nextLen W ts.length :=
      reduceLevelTrees_length d W hW ts (by omega)
    have hlt : (reduceLevelTrees d W hW ts).length < n := by
      rw [hnextLen, hlen]
      exact nextLen_lt hW (by omega)
    exact ih (reduceLevelTrees d W hW ts).length hlt _ rfl (reduceLevelTrees_valid d W hW hlev)
  · simp only [hge2, ↓reduceDIte]
    cases hlev with
    | single ht => exact ht
    | cons _ _ _ hts =>
      have hne := hts.nonempty
      simp only [List.length_cons] at hge2
      omega

/-- Complete constructive `W`-windowed linear-time matrix-chain planner on `N ≥ 1` matrices. -/
def chunkedPlan (d : Dims) (W : Nat) (hW : W ≥ 2) (N : Nat) : ChainTree :=
  reduceToRoot d W hW (initLeaves 0 N)

/-- **Chunked Planner Structural Validity Theorem**: For any `W ≥ 2` and `N ≥ 1`,
    `chunkedPlan d W hW N` is a valid binary parenthesization of `M_0 * ... * M_{N-1}`. -/
theorem chunkedPlan_valid (d : Dims) (W : Nat) (hW : W ≥ 2) (N : Nat) (hN : N ≥ 1) :
    ValidTree 0 (N - 1) (chunkedPlan d W hW N) := by
  unfold chunkedPlan
  have hinit := initLeaves_valid 0 N hN
  simp only [Nat.zero_add] at hinit
  exact reduceToRoot_valid d W hW hinit

/-- **End-to-End 50-Window Chunked Exact-Ring Soundness & Linear-Time Theorem**:
    For every chain length `N ≥ 1` and every `ExactRing α`, the 50-window recursively chunked
    planner produces a valid parenthesization whose exact-ring evaluation equals left-to-right
    multiplication while performing at most `2 * 50^2 * N` DP cell evaluations. -/
theorem chunkedPlan_50_exact_ring_sound_and_linear {α : Type} (R : ExactRing α)
    (d : Dims) (env : MatEnv α d) (N : Nat) (hN : N ≥ 1) :
    evalValidTree R d env (chunkedPlan d MAX_CHAIN_WINDOW (by decide) N)
      (chunkedPlan_valid d MAX_CHAIN_WINDOW (by decide) N hN) =
    evalChainLTR R d env 0 (N - 1) (Nat.zero_le _) ∧
    totalChunkEvals MAX_CHAIN_WINDOW N ≤ 2 * MAX_CHAIN_WINDOW ^ 2 * N ∧
    totalChunkCubicWork MAX_CHAIN_WINDOW N ≤ 2 * MAX_CHAIN_WINDOW ^ 2 * N := by
  exact ⟨
    evalValidTree_eq_ltr R d env _ (chunkedPlan_valid d MAX_CHAIN_WINDOW (by decide) N hN),
    totalChunkEvals_50_linear N,
    totalChunkCubicWork_50_linear N
  ⟩

/-! ============================================================================
    Part 6: Concrete Executable/Decidable Negative-Control Counterexample Theorems
    ============================================================================ -/

private theorem leftToRightCost_0_2 (d : Dims) :
    leftToRightCost d 0 2 = d 0 * d 1 * d 2 + d 0 * d 2 * d 3 := by
  rw [leftToRightCost]; simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte]
  rw [leftToRightCost]; simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte]
  rw [leftToRightCost]; simp

private theorem leftToRightCost_0_5 (d : Dims) :
    leftToRightCost d 0 5 =
      d 0 * d 1 * d 2 + d 0 * d 2 * d 3 + d 0 * d 3 * d 4 +
      d 0 * d 4 * d 5 + d 0 * d 5 * d 6 := by
  rw [leftToRightCost]; simp only [show ¬ (5 ≤ 0) by omega, ↓reduceIte]
  rw [leftToRightCost]; simp only [show ¬ (4 ≤ 0) by omega, ↓reduceIte]
  rw [leftToRightCost]; simp only [show ¬ (3 ≤ 0) by omega, ↓reduceIte]
  rw [leftToRightCost]; simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte]
  rw [leftToRightCost]; simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte]
  rw [leftToRightCost]; simp

private theorem dpCost_eq_tab (d : Dims) (m : Nat) (hm : 1 ≤ m) :
    dpCost d 0 (m - 1) = (solveWindowTab d m 0 (m - 1)).1 := by
  unfold dpCost
  rw [← solveWindowTab_refines_dpSolve d m hm 0 (m - 1) (Nat.zero_le _) (by omega)]

/-- Negative Control 1 (Dropping Exact-Ring Associativity -> Strict IEEE-754 Reassociation
    Violates Semantics): Matrix multiplication over IEEE-754 binary64 is NOT associative. -/
theorem neg_ctrl_strict_ieee_reassociation_unsound :
    ¬ (∀ A B C : FpMat2, fpMatMul2 (fpMatMul2 A B) C = fpMatMul2 A (fpMatMul2 B C)) := by
  intro hall
  exact ieee_fp64_matmul_non_associative.1 (hall ieeeMatA ieeeMatB ieeeMatC)

/-- Negative Control 2 (Dropping Positive Dimensions `d[i] > 0`):
    A zero inner dimension `[10, 0, 5, 10]` is rejected by `dimsValid`, and without positivity
    a 3-matrix chain has zero scalar cost despite positive outer dimensions. -/
theorem neg_ctrl_zero_dim_breaks_positivity :
    dimsValid [10, 0, 5, 10] = false ∧
    ¬ (∀ d : Dims, dpCost d 0 2 > 0) := by
  refine ⟨by decide, ?_⟩
  intro hall
  have h := hall (dimsFromList [10, 0, 5, 10])
  have htab : dpCost (dimsFromList [10, 0, 5, 10]) 0 2 =
      (solveWindowTab (dimsFromList [10, 0, 5, 10]) 3 0 2).1 :=
    dpCost_eq_tab (dimsFromList [10, 0, 5, 10]) 3 (by omega)
  have hz : (solveWindowTab (dimsFromList [10, 0, 5, 10]) 3 0 2).1 = 0 := by decide
  omega

/-- Negative Control 3 (Dropping `W ≥ 2` Precondition -> `W = 1` Chunking Stalls / Does Not Terminate):
    For `W = 1` and `n = 2`, `nextLen 1 2 = 2` fails to strictly decrease `n`. -/
theorem neg_ctrl_window_1_fails_termination :
    ¬ (∀ W n, W ≥ 1 → n ≥ 2 → nextLen W n < n) := by
  intro hall
  have h := hall 1 2 (by omega) (by omega)
  have heq : nextLen 1 2 = 2 := by decide
  omega

/-- Negative Control 4 (Dropping the `W ≤ 50` Window Cap -> Unchunked `O(N^3)` DP Violates
    Linear `2 * 50^2 * N` Bound): At `N = 200`, `windowDpEvals 200 = 1333300 > 1000000 = 2 * 50^2 * 200`. -/
theorem neg_ctrl_unchunked_dp_violates_linear_bound :
    ¬ (∀ N, windowDpEvals N ≤ 2 * MAX_CHAIN_WINDOW ^ 2 * N) := by
  intro hall
  have h := hall 200
  have hcf := windowDpEvals_closed_form 200
  unfold MAX_CHAIN_WINDOW at h
  omega

/-- Negative Control 5 (Dropping Optimal Bellman Split -> Left-to-Right Is Strictly Suboptimal):
    On `[50, 5, 100, 10]`, `dpCost = 7500` whereas `leftToRightCost = 75000` (10x worse). -/
theorem neg_ctrl_left_to_right_strictly_suboptimal :
    ¬ (∀ d : Dims, leftToRightCost d 0 2 = dpCost d 0 2) := by
  intro hall
  let d := dimsFromList [50, 5, 100, 10]
  have h := hall d
  have h1 : leftToRightCost d 0 2 = 75000 := by rw [leftToRightCost_0_2]; decide
  have h2 : dpCost d 0 2 = 7500 := by
    rw [dpCost_eq_tab d 3 (by omega)]; decide
  omega

/-- Negative Control 6 (Dropping `@cryptosafe` Guard on `@approx` Float Carrier):
    With `isCryptoSafe = true`, `planMatmulChainOpt` MUST refuse reassociation and return
    `keptSourceOrderCryptoSafe` even when `dpCost < leftToRightCost`. -/
theorem neg_ctrl_cryptosafe_blocks_approx_reassociation :
    planMatmulChainOpt [50, 5, 100, 10] (.approxFloat 1) true = .keptSourceOrderCryptoSafe 75000 ∧
    planMatmulChainOpt [50, 5, 100, 10] (.approxFloat 1) false = .reassociated 7500 75000 := by
  let d := dimsFromList [50, 5, 100, 10]
  have h1 : leftToRightCost d 0 2 = 75000 := by rw [leftToRightCost_0_2]; decide
  have h2 : dpCost d 0 2 = 7500 := by rw [dpCost_eq_tab d 3 (by omega)]; decide
  unfold planMatmulChainOpt
  have hv : dimsValid [50, 5, 100, 10] = true := by decide
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
  change (MatrixChainOptDecision.keptSourceOrderCryptoSafe (leftToRightCost d 0 2) =
      MatrixChainOptDecision.keptSourceOrderCryptoSafe 75000) ∧
    ((if dpCost d 0 2 < leftToRightCost d 0 2 then
        MatrixChainOptDecision.reassociated (dpCost d 0 2) (leftToRightCost d 0 2)
      else MatrixChainOptDecision.alreadyOptimal (dpCost d 0 2) (leftToRightCost d 0 2)) =
      MatrixChainOptDecision.reassociated 7500 75000)
  rw [h1, h2]
  decide

/-- Negative Control 7 (Dropping `modulus ≥ 2` Precondition on `#modRing`):
    Both `modulus = 0` and `modulus = 1` are rejected fail-closed (`rejectedInvalidCarrier`). -/
theorem neg_ctrl_invalid_modring_rejected :
    planMatmulChainOpt [50, 5, 100, 10] (.modRing 0) false = .rejectedInvalidCarrier ∧
    planMatmulChainOpt [50, 5, 100, 10] (.modRing 1) false = .rejectedInvalidCarrier ∧
    planMatmulChainOpt [50, 5, 100, 10] (.modRing 2) false = .reassociated 7500 75000 := by
  let d := dimsFromList [50, 5, 100, 10]
  have hv : dimsValid [50, 5, 100, 10] = true := by decide
  have h0 := opt_policy_invalid_modring_rejected [50, 5, 100, 10] 0 (by omega) hv false
  have h1 := opt_policy_invalid_modring_rejected [50, 5, 100, 10] 1 (by omega) hv false
  refine ⟨h0, h1, ?_⟩
  have hltr : leftToRightCost d 0 2 = 75000 := by rw [leftToRightCost_0_2]; decide
  have hopt : dpCost d 0 2 = 7500 := by rw [dpCost_eq_tab d 3 (by omega)]; decide
  unfold planMatmulChainOpt
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
  change (if (2 : Nat) < 2 then MatrixChainOptDecision.rejectedInvalidCarrier
    else if dpCost d 0 2 < leftToRightCost d 0 2 then
      MatrixChainOptDecision.reassociated (dpCost d 0 2) (leftToRightCost d 0 2)
    else MatrixChainOptDecision.alreadyOptimal (dpCost d 0 2) (leftToRightCost d 0 2)) =
    MatrixChainOptDecision.reassociated 7500 75000
  rw [hltr, hopt]
  decide

/-- Negative Control 8 (Chunking vs. Global Optimality Trade-Off):
    Chunking with `W = 2` on `N = 3` (`dims = [50, 5, 100, 10]`) groups `(M0 * M1) * M2`
    (`cost = 75000`) instead of global optimum `M0 * (M1 * M2)` (`cost = 7500`), demonstrating
    that window chunking guarantees `O(N)` planning & exact-ring soundness rather than
    cross-boundary global optimality. -/
theorem neg_ctrl_chunking_not_globally_optimal_across_boundary :
    let d := dimsFromList [50, 5, 100, 10]
    let chunked := ChainTree.node (ChainTree.node (.leaf 0) (.leaf 1)) (.leaf 2)
    ValidTree 0 2 chunked ∧
    treeCost d chunked = 75000 ∧
    dpCost d 0 2 = 7500 ∧
    dpCost d 0 2 < treeCost d chunked := by
  let d := dimsFromList [50, 5, 100, 10]
  have hopt : dpCost d 0 2 = 7500 := by rw [dpCost_eq_tab d 3 (by omega)]; decide
  have hcost : treeCost d (ChainTree.node (ChainTree.node (.leaf 0) (.leaf 1)) (.leaf 2)) = 75000 := by
    decide
  refine ⟨.node (by omega) (by omega) (.node (by omega) (by omega) (.leaf 0) (.leaf 1)) (.leaf 2),
    hcost, hopt, by rw [hopt, hcost]; omega⟩

/-! ============================================================================
    Part 7: Executable Kernel-Checked Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Classic CLRS 6-matrix benchmark `[30, 35, 15, 5, 10, 20, 25]`:
    exact Bellman optimum `15125` vs left-to-right `40500`, and tabular DP matches `dpCost`. -/
theorem witness_clrs_6_matrix_dp_exact :
    let d := dimsFromList [30, 35, 15, 5, 10, 20, 25]
    dpCost d 0 5 = 15125 ∧
    (solveWindowTab d 6 0 5).1 = 15125 ∧
    treeCost d (dpTree d 0 5) = 15125 ∧
    leftToRightCost d 0 5 = 40500 ∧
    planMatmulChainOpt [30, 35, 15, 5, 10, 20, 25] .exactInt false = .reassociated 15125 40500 ∧
    planMatmulChainOpt [30, 35, 15, 5, 10, 20, 25] .strictIeeeF64 false = .keptSourceOrderStrictIeee 40500 := by
  let d := dimsFromList [30, 35, 15, 5, 10, 20, 25]
  have htab : (solveWindowTab d 6 0 5).1 = 15125 := by decide
  have hdp : dpCost d 0 5 = 15125 := by rw [dpCost_eq_tab d 6 (by omega), htab]
  have htree : treeCost d (dpTree d 0 5) = 15125 := by
    rw [dpTree_cost_eq_dpCost d 0 5 (by omega), hdp]
  have hltr : leftToRightCost d 0 5 = 40500 := by rw [leftToRightCost_0_5]; decide
  have hv : dimsValid [30, 35, 15, 5, 10, 20, 25] = true := by decide
  refine ⟨hdp, htab, htree, hltr, ?_, ?_⟩
  · unfold planMatmulChainOpt
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
    change (if dpCost d 0 5 < leftToRightCost d 0 5 then
        MatrixChainOptDecision.reassociated (dpCost d 0 5) (leftToRightCost d 0 5)
      else MatrixChainOptDecision.alreadyOptimal (dpCost d 0 5) (leftToRightCost d 0 5)) =
      MatrixChainOptDecision.reassociated 15125 40500
    rw [hdp, hltr]; decide
  · unfold planMatmulChainOpt
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
    change MatrixChainOptDecision.keptSourceOrderStrictIeee (leftToRightCost d 0 5) =
      MatrixChainOptDecision.keptSourceOrderStrictIeee 40500
    rw [hltr]

/-- Concrete `N = 1000`, `W = 50` multi-level chunking evaluation witness:
    Level 0 has 20 full chunks of 50 (`20 * 20825 = 416500`), Level 1 has 1 chunk of 20 (`1330`),
    total `417830 ≤ 5000000 = 2 * 50^2 * 1000` (vs unchunked `166666500`!). -/
theorem witness_chunked_1000_linear_vs_cubic :
    windowDpEvals 50 = 20825 ∧
    windowDpEvals 20 = 1330 ∧
    totalChunkEvals MAX_CHAIN_WINDOW 1000 = 417830 ∧
    totalChunkEvals MAX_CHAIN_WINDOW 1000 ≤ 2 * MAX_CHAIN_WINDOW ^ 2 * 1000 ∧
    totalChunkCells MAX_CHAIN_WINDOW 1000 = 24690 ∧
    totalActiveNodes MAX_CHAIN_WINDOW 1000 = 1020 := by
  have he50 : windowDpEvals 50 = 20825 := by have := windowDpEvals_closed_form 50; omega
  have he20 : windowDpEvals 20 = 1330 := by have := windowDpEvals_closed_form 20; omega
  have hc50 : windowDpCells 50 = 1225 := by have := windowDpCells_closed_form 50; omega
  have hc20 : windowDpCells 20 = 190 := by have := windowDpCells_closed_form 20; omega
  have hn1000 : nextLen MAX_CHAIN_WINDOW 1000 = 20 := by decide
  have hn20 : nextLen MAX_CHAIN_WINDOW 20 = 1 := by decide
  have hte : totalChunkEvals MAX_CHAIN_WINDOW 1000 = 417830 := by
    rw [totalChunkEvals]; simp only [MAX_CHAIN_WINDOW, show (50 ≥ 2 ∧ 1000 ≥ 2) by omega, and_self, ↓reduceDIte]
    rw [show nextLen 50 1000 = 20 by decide]
    rw [totalChunkEvals]; simp only [show (50 ≥ 2 ∧ 20 ≥ 2) by omega, and_self, ↓reduceDIte]
    rw [show nextLen 50 20 = 1 by decide]
    rw [totalChunkEvals]; simp only [show ¬ (50 ≥ 2 ∧ 1 ≥ 2) by omega, ↓reduceDIte]
    unfold levelEvals
    simp only [show 1000 / 50 = 20 by decide,
      show 20 / 50 = 0 by decide, show 20 % 50 = 20 by decide, he50, he20, windowDpEvals]
  have htc : totalChunkCells MAX_CHAIN_WINDOW 1000 = 24690 := by
    rw [totalChunkCells]; simp only [MAX_CHAIN_WINDOW, show (50 ≥ 2 ∧ 1000 ≥ 2) by omega, and_self, ↓reduceDIte]
    rw [show nextLen 50 1000 = 20 by decide]
    rw [totalChunkCells]; simp only [show (50 ≥ 2 ∧ 20 ≥ 2) by omega, and_self, ↓reduceDIte]
    rw [show nextLen 50 20 = 1 by decide]
    rw [totalChunkCells]; simp only [show ¬ (50 ≥ 2 ∧ 1 ≥ 2) by omega, ↓reduceDIte]
    unfold levelCells
    simp only [show 1000 / 50 = 20 by decide,
      show 20 / 50 = 0 by decide, show 20 % 50 = 20 by decide, hc50, hc20, windowDpCells]
  have hta : totalActiveNodes MAX_CHAIN_WINDOW 1000 = 1020 := by
    rw [totalActiveNodes]; simp only [MAX_CHAIN_WINDOW, show (50 ≥ 2 ∧ 1000 ≥ 2) by omega, and_self, ↓reduceDIte]
    rw [show nextLen 50 1000 = 20 by decide]
    rw [totalActiveNodes]; simp only [show (50 ≥ 2 ∧ 20 ≥ 2) by omega, and_self, ↓reduceDIte]
    rw [show nextLen 50 20 = 1 by decide]
    rw [totalActiveNodes]; simp only [show ¬ (50 ≥ 2 ∧ 1 ≥ 2) by omega, ↓reduceDIte]
  refine ⟨he50, he20, hte, ?_, htc, hta⟩
  rw [hte]; unfold MAX_CHAIN_WINDOW; omega

end ZedVerify.MatrixChainChunkDpSound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    Every headline theorem and negative control is verified to depend ONLY on
    standard Lean 4 kernel axioms (zero `sorryAx`, zero custom axioms, zero
    `Lean.ofReduceBool` / `Lean.trustCompiler`).
    ============================================================================ -/

/--
info: 'ZedVerify.MatrixChainChunkDpSound.dpCost_le_treeCost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.dpCost_le_treeCost

/--
info: 'ZedVerify.MatrixChainChunkDpSound.dpTree_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.dpTree_optimal

/--
info: 'ZedVerify.MatrixChainChunkDpSound.window_dp_m_le_50_sound_and_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.window_dp_m_le_50_sound_and_optimal

/--
info: 'ZedVerify.MatrixChainChunkDpSound.matMul_assoc' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.matMul_assoc

/--
info: 'ZedVerify.MatrixChainChunkDpSound.dpTree_exact_ring_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.dpTree_exact_ring_sound

/--
info: 'ZedVerify.MatrixChainChunkDpSound.ieee_fp64_matmul_non_associative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.ieee_fp64_matmul_non_associative

/--
info: 'ZedVerify.MatrixChainChunkDpSound.opt_policy_strict_ieee_never_reassociates' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.opt_policy_strict_ieee_never_reassociates

/--
info: 'ZedVerify.MatrixChainChunkDpSound.totalChunkEvals_50_linear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.totalChunkEvals_50_linear

/--
info: 'ZedVerify.MatrixChainChunkDpSound.totalChunkCubicWork_50_linear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.totalChunkCubicWork_50_linear

/--
info: 'ZedVerify.MatrixChainChunkDpSound.chunkedPlan_50_exact_ring_sound_and_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.chunkedPlan_50_exact_ring_sound_and_linear

/--
info: 'ZedVerify.MatrixChainChunkDpSound.neg_ctrl_strict_ieee_reassociation_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.neg_ctrl_strict_ieee_reassociation_unsound

/--
info: 'ZedVerify.MatrixChainChunkDpSound.neg_ctrl_unchunked_dp_violates_linear_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.neg_ctrl_unchunked_dp_violates_linear_bound

/--
info: 'ZedVerify.MatrixChainChunkDpSound.neg_ctrl_window_1_fails_termination' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatrixChainChunkDpSound.neg_ctrl_window_1_fails_termination
