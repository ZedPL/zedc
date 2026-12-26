/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  Stage1 Matrix-Chain Associative Multiplication DP Optimality & Unbounded Cost Soundness

  Mirrors:
    - `zed/lib/math/matrix_chain.zed` (`solve_window_dp`, `build_window_tree`, N13 first-split init)
    - `zed/lib/math/matmul_chain_dp.zed` (`plan_matmul_chain`, `matmul_chain_cost`)
    - `zed/selfhost/opt/matmul_chain_dp_opt.zed`

  Scope:
    1. Exact unbounded `Nat` multiplication cost over associative matrix dimension chains `d_0, ..., d_n`.
    2. First-split initialized DP fold (`k = i`, no `2^62` infinity sentinel cap) with exact minimum
       and earliest-split tie-breaking.
    3. Bellman optimal substructure (forward inequality, exact recurrence, global optimality over
       all valid parenthesization trees, optimal tree reconstruction, and converse optimality of subtrees).
    4. Unbounded cost soundness & mechanized counterexample showing why a `2^62` infinity sentinel
       corrupts both reported cost and chosen split index.
    5. Exact ring matrix multiplication associativity, dimension preservation, and valid parenthesization
       semantic equivalence culminating in the end-to-end DP soundness theorem.

  Standalone (pure Lean 4 core + `Init`, zero external imports), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true -R verify/lean -o /tmp/Stage1MatrixChainDpOptimalSplitSound.olean \
      verify/lean/Stage1MatrixChainDpOptimalSplitSound.lean
-/

namespace ZedVerify.Stage1MatrixChainDpOptimalSplitSound

/-! ## 1. Matrix Dimension Chains, Valid Parenthesizations & Unbounded `Nat` Cost -/

/-- A matrix dimension chain `d_0, d_1, ..., d_n` where matrix `i` has shape `d i × d (i + 1)`. -/
abbrev Dims := Nat → Nat

/-- Exact unbounded `Nat` scalar-multiplication cost to multiply a `(d i × d (k + 1))`
    matrix by a `(d (k + 1) × d (j + 1))` matrix. -/
def splitMulCost (d : Dims) (i k j : Nat) : Nat :=
  d i * d (k + 1) * d (j + 1)

/-- Binary parenthesization tree over a contiguous chain of matrices. -/
inductive ChainTree where
  | leaf (idx : Nat)
  | node (l r : ChainTree)
  deriving Repr, DecidableEq

/-- Exact contiguous span invariant: `Span i j t` means `t` is a valid full binary
    parenthesization of the matrix subchain `M_i, M_{i+1}, ..., M_j`. -/
inductive Span : Nat → Nat → ChainTree → Prop where
  | leaf (i : Nat) : Span i i (.leaf i)
  | node {i k j : Nat} {l r : ChainTree} :
      Span i k l → Span (k + 1) j r → Span i j (.node l r)

/-- Leftmost leaf matrix index of a parenthesization tree. -/
def treeLeft : ChainTree → Nat
  | .leaf i => i
  | .node l _ => treeLeft l

/-- Rightmost leaf matrix index of a parenthesization tree. -/
def treeRight : ChainTree → Nat
  | .leaf i => i
  | .node _ r => treeRight r

/-- Number of leaf matrices in a parenthesization tree. -/
def leafCount : ChainTree → Nat
  | .leaf _ => 1
  | .node l r => leafCount l + leafCount r

/-- Number of binary matrix multiplications (internal nodes) in a parenthesization tree. -/
def mulCount : ChainTree → Nat
  | .leaf _ => 0
  | .node l r => mulCount l + mulCount r + 1

/-- Exact unbounded `Nat` scalar multiplication cost of executing parenthesization tree `t`. -/
def treeCost (d : Dims) : ChainTree → Nat
  | .leaf _ => 0
  | .node l r =>
      treeCost d l + treeCost d r + d (treeLeft l) * d (treeRight l + 1) * d (treeRight r + 1)

theorem Span.le {i j : Nat} {t : ChainTree} (h : Span i j t) : i ≤ j := by
  induction h with
  | leaf _ => exact Nat.le_refl _
  | node _ _ ihl ihr => omega

theorem Span.treeLeft_eq {i j : Nat} {t : ChainTree} (h : Span i j t) : treeLeft t = i := by
  induction h with
  | leaf _ => rfl
  | node _ _ ihl _ => exact ihl

theorem Span.treeRight_eq {i j : Nat} {t : ChainTree} (h : Span i j t) : treeRight t = j := by
  induction h with
  | leaf _ => rfl
  | node _ _ _ ihr => exact ihr

theorem Span.leaf_inv {i j m : Nat} (h : Span i j (.leaf m)) : i = m ∧ j = m := by
  cases h
  exact ⟨rfl, rfl⟩

theorem Span.single_unique {i : Nat} {t : ChainTree} (h : Span i i t) : t = .leaf i := by
  cases h with
  | leaf _ => rfl
  | node hl hr =>
      have h1 := hl.le
      have h2 := hr.le
      omega

theorem Span.node_cost (d : Dims) {i k j : Nat} {l r : ChainTree}
    (hl : Span i k l) (hr : Span (k + 1) j r) :
    treeCost d (.node l r) = treeCost d l + treeCost d r + splitMulCost d i k j := by
  simp only [treeCost, splitMulCost, hl.treeLeft_eq, hl.treeRight_eq, hr.treeRight_eq]

theorem Span.leafCount_eq {i j : Nat} {t : ChainTree} (h : Span i j t) :
    leafCount t = j - i + 1 := by
  induction h with
  | leaf i => simp [leafCount]
  | node hl hr ihl ihr =>
      have h1 := hl.le
      have h2 := hr.le
      simp only [leafCount, ihl, ihr]
      omega

theorem Span.mulCount_eq {i j : Nat} {t : ChainTree} (h : Span i j t) :
    mulCount t = j - i := by
  induction h with
  | leaf i => simp [mulCount]
  | node hl hr ihl ihr =>
      have h1 := hl.le
      have h2 := hr.le
      simp only [mulCount, ihl, ihr]
      omega

theorem Span.mulCount_add_one {i j : Nat} {t : ChainTree} (h : Span i j t) :
    mulCount t + 1 = leafCount t := by
  rw [h.mulCount_eq, h.leafCount_eq]

theorem Span.cost_zero_of_eq (d : Dims) {i : Nat} {t : ChainTree} (h : Span i i t) :
    treeCost d t = 0 := by
  rw [h.single_unique]
  rfl

theorem Span.cost_monotone_dims {d1 d2 : Dims} (hd : ∀ m, d1 m ≤ d2 m)
    {i j : Nat} {t : ChainTree} (h : Span i j t) :
    treeCost d1 t ≤ treeCost d2 t := by
  induction h with
  | leaf _ => exact Nat.le_refl 0
  | @node i k j l r hl hr ihl ihr =>
      rw [Span.node_cost d1 hl hr, Span.node_cost d2 hl hr]
      have hm1 : d1 i * d1 (k + 1) ≤ d2 i * d2 (k + 1) :=
        Nat.mul_le_mul (hd i) (hd (k + 1))
      have hm2 : splitMulCost d1 i k j ≤ splitMulCost d2 i k j :=
        Nat.mul_le_mul hm1 (hd (j + 1))
      omega

theorem Span.cost_scale_dims (c : Nat) (d : Dims) {i j : Nat} {t : ChainTree} (h : Span i j t) :
    treeCost (fun m => c * d m) t = c * c * c * treeCost d t := by
  induction h with
  | leaf _ => simp [treeCost]
  | @node i k j l r hl hr ihl ihr =>
      rw [Span.node_cost (fun m => c * d m) hl hr, Span.node_cost d hl hr, ihl, ihr]
      have hsplit : splitMulCost (fun m => c * d m) i k j = c * c * c * splitMulCost d i k j := by
        simp only [splitMulCost]
        have h1 : c * d i * (c * d (k + 1)) = c * c * (d i * d (k + 1)) := by
          rw [Nat.mul_assoc c (d i), ← Nat.mul_assoc (d i) c, Nat.mul_comm (d i) c,
              Nat.mul_assoc c (d i), ← Nat.mul_assoc c c]
        rw [h1, Nat.mul_assoc (c * c) (d i * d (k + 1)), ← Nat.mul_assoc (d i * d (k + 1)) c,
            Nat.mul_comm (d i * d (k + 1)) c, Nat.mul_assoc c (d i * d (k + 1)),
            ← Nat.mul_assoc (c * c) c]
      rw [hsplit, ← Nat.mul_add, ← Nat.mul_add]

/-! ## 2. First-Split Initialized Argmin Fold (Zero Infinity-Sentinel Cap) -/

/-- First-split initialized argmin fold over `k ∈ [i ..= i + s]`.
    Mirrors `solve_window_dp` (`zed/lib/math/matrix_chain.zed`):
    starts with `(bc, bk) = (f i, i)` at `s = 0` and updates strictly on `f k < bc`. -/
def foldBestSplit (f : Nat → Nat) (i : Nat) : Nat → Nat × Nat
  | 0 => (f i, i)
  | s + 1 =>
      let prev := foldBestSplit f i s
      let k := i + s + 1
      let q := f k
      if q < prev.1 then (q, k) else prev

theorem foldBestSplit_congr {f g : Nat → Nat} (i s : Nat)
    (h : ∀ k, i ≤ k → k ≤ i + s → f k = g k) :
    foldBestSplit f i s = foldBestSplit g i s := by
  induction s with
  | zero =>
      simp only [foldBestSplit]
      rw [h i (Nat.le_refl _) (by omega)]
  | succ s ih =>
      simp only [foldBestSplit]
      rw [ih (fun k h1 h2 => h k h1 (by omega)), h (i + s + 1) (by omega) (by omega)]

theorem foldBestSplit_snd_bounds (f : Nat → Nat) (i s : Nat) :
    i ≤ (foldBestSplit f i s).2 ∧ (foldBestSplit f i s).2 ≤ i + s := by
  induction s with
  | zero => simp [foldBestSplit]
  | succ s ih =>
      simp only [foldBestSplit]
      split
      · omega
      · omega

theorem foldBestSplit_fst_eq (f : Nat → Nat) (i s : Nat) :
    (foldBestSplit f i s).1 = f (foldBestSplit f i s).2 := by
  induction s with
  | zero => rfl
  | succ s ih =>
      simp only [foldBestSplit]
      split
      · rfl
      · exact ih

theorem foldBestSplit_le_all (f : Nat → Nat) (i s : Nat) :
    ∀ k, i ≤ k → k ≤ i + s → (foldBestSplit f i s).1 ≤ f k := by
  induction s with
  | zero =>
      intro k hlo hhi
      have hk : k = i := by omega
      subst hk
      exact Nat.le_refl _
  | succ s ih =>
      intro k hlo hhi
      simp only [foldBestSplit]
      split
      · rename_i hlt
        by_cases heq : k = i + s + 1
        · subst heq; exact Nat.le_refl _
        · have hprev := ih k hlo (by omega)
          omega
      · rename_i hge
        by_cases heq : k = i + s + 1
        · subst heq; omega
        · exact ih k hlo (by omega)

theorem foldBestSplit_earliest_tie (f : Nat → Nat) (i s : Nat) :
    ∀ k, i ≤ k → k < (foldBestSplit f i s).2 → (foldBestSplit f i s).1 < f k := by
  induction s with
  | zero =>
      intro k hlo hlt
      simp only [foldBestSplit] at hlt
      omega
  | succ s ih =>
      intro k hlo hlt
      simp only [foldBestSplit] at hlt ⊢
      split at hlt
      · rename_i hcmp
        simp only [hcmp, ↓reduceIte]
        have hprev := foldBestSplit_le_all f i s k hlo (by omega)
        omega
      · rename_i hcmp
        simp only [hcmp, ↓reduceIte]
        exact ih k hlo hlt

theorem foldBestSplit_unbounded_exact (f : Nat → Nat) (i s M : Nat)
    (hgt : ∀ k, i ≤ k → k ≤ i + s → M < f k) :
    M < (foldBestSplit f i s).1 ∧ (foldBestSplit f i s).1 = f (foldBestSplit f i s).2 := by
  have hb := foldBestSplit_snd_bounds f i s
  have heq := foldBestSplit_fst_eq f i s
  refine ⟨?_, heq⟩
  rw [heq]
  exact hgt _ hb.1 hb.2

/-! ## 3. Exact Bellman Matrix-Chain DP & Optimal Substructure -/

/-- One bottom-up DP layer computing `(cost, split)` for subchain `[i ..= i + len]`
    from a table `prev` containing all strictly shorter subchains. -/
def dpLayer (d : Dims) (prev : Nat → Nat → Nat × Nat) (len : Nat) (i : Nat) : Nat × Nat :=
  match len with
  | 0 => (0, i)
  | m + 1 =>
      foldBestSplit
        (fun k =>
          (prev (k - i) i).1 + (prev (i + m - k) (k + 1)).1 + splitMulCost d i k (i + m + 1))
        i m

/-- Bottom-up DP table built structurally by span length `fuel` (`0, 1, ..., n`).
    Mirrors the outer `len_off` loop in `solve_window_dp` (`zed/lib/math/matrix_chain.zed`). -/
def dpTable (d : Dims) : Nat → Nat → Nat → Nat × Nat
  | 0 => fun _ i => (0, i)
  | fuel + 1 =>
      let prev := dpTable d fuel
      fun len i => if len ≤ fuel then prev len i else dpLayer d prev len i

private theorem dpTable_step_eq (d : Dims) (fuel len i : Nat) (hle : len ≤ fuel) :
    dpTable d (fuel + 1) len i = dpTable d fuel len i := by
  simp [dpTable, hle]

/-- Entries of `dpTable` are invariant once `fuel ≥ len`. -/
theorem dpTable_stabilizes (d : Dims) (len fuel i : Nat) (hle : len ≤ fuel) :
    dpTable d fuel len i = dpTable d len len i := by
  induction fuel with
  | zero =>
      have h0 : len = 0 := by omega
      subst h0; rfl
  | succ fuel ih =>
      by_cases h : len ≤ fuel
      · rw [dpTable_step_eq d fuel len i h, ih h]
      · have heq : len = fuel + 1 := by omega
        subst heq; rfl

/-- Exact DP pair `(optimalCost, optimalSplitIndex)` for subchain `[i ..= i + len]`. -/
def dpPairLen (d : Dims) (len i : Nat) : Nat × Nat :=
  dpTable d len len i

/-- Exact DP cost for subchain `[i ..= j]`. -/
def dpCost (d : Dims) (i j : Nat) : Nat :=
  (dpPairLen d (j - i) i).1

/-- Exact DP optimal split index `k` for subchain `[i ..= j]`. -/
def dpSplit (d : Dims) (i j : Nat) : Nat :=
  (dpPairLen d (j - i) i).2

/-- Candidate split cost for splitting `[i ..= j]` at `k`. -/
def dpSplitCost (d : Dims) (i j k : Nat) : Nat :=
  dpCost d i k + dpCost d (k + 1) j + splitMulCost d i k j

theorem dpCost_diag (d : Dims) (i : Nat) : dpCost d i i = 0 := by
  simp [dpCost, dpPairLen, dpTable]

/-- Exact unfolding of `dpPairLen` on any non-trivial span `m + 1` into `foldBestSplit`. -/
theorem dpPairLen_succ_eq_fold (d : Dims) (m i : Nat) :
    dpPairLen d (m + 1) i = foldBestSplit (dpSplitCost d i (i + m + 1)) i m := by
  simp only [dpPairLen, dpTable, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte, dpLayer]
  apply foldBestSplit_congr
  intro k hlo hhi
  simp only [dpSplitCost, dpCost, dpPairLen]
  have h1 : k - i ≤ m := by omega
  have h2 : i + m - k ≤ m := by omega
  have h3 : i + m + 1 - (k + 1) = i + m - k := by omega
  rw [dpTable_stabilizes d (k - i) m i h1,
      dpTable_stabilizes d (i + m - k) m (k + 1) h2, h3]

theorem dpPair_eq_fold (d : Dims) {i j : Nat} (hlt : i < j) :
    dpPairLen d (j - i) i = foldBestSplit (dpSplitCost d i j) i (j - i - 1) := by
  have hsub : (j - i - 1) + 1 = j - i := by omega
  have hj : i + (j - i - 1) + 1 = j := by omega
  have h := dpPairLen_succ_eq_fold d (j - i - 1) i
  rwa [hsub, hj] at h

theorem dpSplit_bounds (d : Dims) {i j : Nat} (hlt : i < j) :
    i ≤ dpSplit d i j ∧ dpSplit d i j < j := by
  simp only [dpSplit, dpPair_eq_fold d hlt]
  have hb := foldBestSplit_snd_bounds (dpSplitCost d i j) i (j - i - 1)
  omega

/-- **Bellman Exact Recurrence**: `dpCost d i j` equals the split cost at `dpSplit d i j`. -/
theorem dpCost_bellman_eq (d : Dims) {i j : Nat} (hlt : i < j) :
    dpCost d i j = dpSplitCost d i j (dpSplit d i j) := by
  simp only [dpCost, dpSplit, dpPair_eq_fold d hlt]
  exact foldBestSplit_fst_eq (dpSplitCost d i j) i (j - i - 1)

/-- **Bellman Optimal Substructure Inequality**: `dpCost d i j` is `≤` every split `k ∈ [i, j)`. -/
theorem dpCost_le_split (d : Dims) {i k j : Nat} (hik : i ≤ k) (hkj : k < j) :
    dpCost d i j ≤ dpCost d i k + dpCost d (k + 1) j + splitMulCost d i k j := by
  have hlt : i < j := by omega
  simp only [dpCost, dpPair_eq_fold d hlt]
  exact foldBestSplit_le_all (dpSplitCost d i j) i (j - i - 1) k hik (by omega)

/-- **Earliest-Split Tie-Breaking**: every split strictly left of `dpSplit d i j` has strictly higher cost. -/
theorem dpCost_earliest_optimal_split (d : Dims) {i k j : Nat}
    (hik : i ≤ k) (hklt : k < dpSplit d i j) :
    dpCost d i j < dpSplitCost d i j k := by
  have hlt : i < j := by
    by_cases h : i < j
    · exact h
    · have h0 : j - i = 0 := by omega
      simp only [dpSplit, h0, dpPairLen, dpTable] at hklt
      omega
  simp only [dpCost, dpSplit, dpPair_eq_fold d hlt] at hklt ⊢
  exact foldBestSplit_earliest_tie (dpSplitCost d i j) i (j - i - 1) k hik hklt

/-- **Global Optimality Theorem**: `dpCost d i j` is a lower bound on the cost of EVERY valid
    parenthesization tree spanning `[i ..= j]`. -/
theorem dpCost_le_treeCost (d : Dims) {i j : Nat} {t : ChainTree} (h : Span i j t) :
    dpCost d i j ≤ treeCost d t := by
  induction h with
  | leaf i =>
      rw [dpCost_diag]
      exact Nat.zero_le _
  | @node i k j l r hl hr ihl ihr =>
      rw [Span.node_cost d hl hr]
      have hik := hl.le
      have hkj : k < j := by have := hr.le; omega
      have hbell := dpCost_le_split d hik hkj
      omega

/-! ## 4. Optimal Tree Reconstruction & Converse Bellman Principle of Optimality -/

/-- Reconstructs the optimal parenthesization tree for `[i ..= j]` from `dpSplit`.
    Mirrors `build_window_tree` (`zed/lib/math/matrix_chain.zed`). -/
def buildOptTree (d : Dims) (i j : Nat) : ChainTree :=
  if h : i < j then
    let k := dpSplit d i j
    .node (buildOptTree d i k) (buildOptTree d (k + 1) j)
  else
    .leaf i
termination_by j - i
decreasing_by
  all_goals
    have hb := dpSplit_bounds d h
    omega

theorem buildOptTree_span (d : Dims) (i j : Nat) (hij : i ≤ j) :
    Span i j (buildOptTree d i j) := by
  suffices ∀ n i j, j - i ≤ n → i ≤ j → Span i j (buildOptTree d i j) from
    this (j - i) i j (Nat.le_refl _) hij
  intro n
  induction n with
  | zero =>
      intro i j hsub hle
      have heq : i = j := by omega
      subst heq
      unfold buildOptTree
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      exact .leaf i
  | succ n ih =>
      intro i j hsub hle
      unfold buildOptTree
      by_cases hlt : i < j
      · simp only [hlt, ↓reduceDIte]
        have hb := dpSplit_bounds d hlt
        exact .node (ih i (dpSplit d i j) (by omega) hb.1)
                    (ih (dpSplit d i j + 1) j (by omega) (by omega))
      · have heq : i = j := by omega
        subst heq
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        exact .leaf i

/-- **Attainability Theorem**: the reconstructed optimal tree has exact cost `dpCost d i j`. -/
theorem buildOptTree_cost_eq_dpCost (d : Dims) (i j : Nat) (hij : i ≤ j) :
    treeCost d (buildOptTree d i j) = dpCost d i j := by
  suffices ∀ n i j, j - i ≤ n → i ≤ j → treeCost d (buildOptTree d i j) = dpCost d i j from
    this (j - i) i j (Nat.le_refl _) hij
  intro n
  induction n with
  | zero =>
      intro i j hsub hle
      have heq : i = j := by omega
      subst heq
      unfold buildOptTree
      simp [treeCost, dpCost_diag]
  | succ n ih =>
      intro i j hsub hle
      unfold buildOptTree
      by_cases hlt : i < j
      · simp only [hlt, ↓reduceDIte]
        have hb := dpSplit_bounds d hlt
        have hl : Span i (dpSplit d i j) (buildOptTree d i (dpSplit d i j)) :=
          buildOptTree_span d i (dpSplit d i j) hb.1
        have hr : Span (dpSplit d i j + 1) j (buildOptTree d (dpSplit d i j + 1) j) :=
          buildOptTree_span d (dpSplit d i j + 1) j (by omega)
        rw [Span.node_cost d hl hr, ih i (dpSplit d i j) (by omega) hb.1,
            ih (dpSplit d i j + 1) j (by omega) (by omega), dpCost_bellman_eq d hlt]
        rfl
      · have heq : i = j := by omega
        subst heq
        simp [treeCost, dpCost_diag]

/-- **Optimal Tree Theorem**: `buildOptTree d i j` achieves cost `≤` every valid parenthesization. -/
theorem buildOptTree_optimal (d : Dims) {i j : Nat} {t : ChainTree} (h : Span i j t) :
    treeCost d (buildOptTree d i j) ≤ treeCost d t := by
  rw [buildOptTree_cost_eq_dpCost d i j h.le]
  exact dpCost_le_treeCost d h

/-- **Converse Bellman Principle of Optimality (Optimal Substructure)**:
    If a parenthesization `.node l r` spanning `[i ..= j]` achieves the global minimum cost
    `dpCost d i j`, then BOTH its left subtree `l` and right subtree `r` MUST themselves be
    globally optimal for their respective subchains `[i ..= k]` and `[k + 1 ..= j]`. -/
theorem bellman_optimal_substructure (d : Dims) {i k j : Nat} {l r : ChainTree}
    (hl : Span i k l) (hr : Span (k + 1) j r)
    (hopt : treeCost d (.node l r) = dpCost d i j) :
    treeCost d l = dpCost d i k ∧ treeCost d r = dpCost d (k + 1) j := by
  rw [Span.node_cost d hl hr] at hopt
  have hleL : dpCost d i k ≤ treeCost d l := dpCost_le_treeCost d hl
  have hleR : dpCost d (k + 1) j ≤ treeCost d r := dpCost_le_treeCost d hr
  have hbell : dpCost d i j ≤ dpCost d i k + dpCost d (k + 1) j + splitMulCost d i k j :=
    dpCost_le_split d hl.le (by have := hr.le; omega)
  omega

/-- Structurally recursive canonical left-to-right parenthesization tree over `[i ..= i + len]`. -/
def ltrTreeLen (i : Nat) : Nat → ChainTree
  | 0 => .leaf i
  | len + 1 => .node (ltrTreeLen i len) (.leaf (i + len + 1))

/-- Structurally recursive canonical right-to-left parenthesization tree over `[i ..= i + len]`. -/
def rtlTreeLen (i : Nat) : Nat → ChainTree
  | 0 => .leaf i
  | len + 1 => .node (.leaf i) (rtlTreeLen (i + 1) len)

/-- Canonical left-to-right parenthesization tree over `[i ..= j]`. -/
def ltrTree (i j : Nat) : ChainTree :=
  ltrTreeLen i (j - i)

/-- Canonical right-to-left parenthesization tree over `[i ..= j]`. -/
def rtlTree (i j : Nat) : ChainTree :=
  rtlTreeLen i (j - i)

theorem ltrTreeLen_span (i len : Nat) : Span i (i + len) (ltrTreeLen i len) := by
  induction len with
  | zero => exact .leaf i
  | succ len ih => exact .node ih (.leaf (i + len + 1))

theorem rtlTreeLen_span (len : Nat) : ∀ i, Span i (i + len) (rtlTreeLen i len) := by
  induction len with
  | zero => intro i; exact .leaf i
  | succ len ih =>
      intro i
      have h : i + 1 + len = i + (len + 1) := by omega
      have hr := ih (i + 1)
      rw [h] at hr
      exact .node (.leaf i) hr

theorem ltrTree_span (i j : Nat) (hij : i ≤ j) : Span i j (ltrTree i j) := by
  have h : i + (j - i) = j := by omega
  have hs := ltrTreeLen_span i (j - i)
  rwa [h] at hs

theorem rtlTree_span (i j : Nat) (hij : i ≤ j) : Span i j (rtlTree i j) := by
  have h : i + (j - i) = j := by omega
  have hs := rtlTreeLen_span (j - i) i
  rwa [h] at hs

/-- DP cost is never worse than left-to-right or right-to-left parenthesization. -/
theorem dpCost_le_ltr_and_rtl (d : Dims) {i j : Nat} (hij : i ≤ j) :
    dpCost d i j ≤ treeCost d (ltrTree i j) ∧ dpCost d i j ≤ treeCost d (rtlTree i j) :=
  ⟨dpCost_le_treeCost d (ltrTree_span i j hij), dpCost_le_treeCost d (rtlTree_span i j hij)⟩

/-- Scaling all matrix dimensions by `c` scales the optimal DP cost by `c^3`. -/
theorem dpCost_scale_dims (c : Nat) (d : Dims) {i j : Nat} (hij : i ≤ j) :
    dpCost (fun m => c * d m) i j = c * c * c * dpCost d i j := by
  have hle1 : dpCost (fun m => c * d m) i j ≤ c * c * c * dpCost d i j := by
    have hsp := buildOptTree_span d i j hij
    have hopt := dpCost_le_treeCost (fun m => c * d m) hsp
    rw [Span.cost_scale_dims c d hsp, buildOptTree_cost_eq_dpCost d i j hij] at hopt
    exact hopt
  have hle2 : c * c * c * dpCost d i j ≤ dpCost (fun m => c * d m) i j := by
    have hsp := buildOptTree_span (fun m => c * d m) i j hij
    have hopt := dpCost_le_treeCost d hsp
    have hmul := Nat.mul_le_mul_left (c * c * c) hopt
    rw [← Span.cost_scale_dims c d hsp,
        buildOptTree_cost_eq_dpCost (fun m => c * d m) i j hij] at hmul
    exact hmul
  omega

/-- Monotonicity of optimal DP cost with respect to pointwise dimension bounds. -/
theorem dpCost_monotone_dims {d1 d2 : Dims} (hd : ∀ m, d1 m ≤ d2 m) {i j : Nat} (hij : i ≤ j) :
    dpCost d1 i j ≤ dpCost d2 i j := by
  have hsp := buildOptTree_span d2 i j hij
  have h1 := dpCost_le_treeCost d1 hsp
  have h2 := Span.cost_monotone_dims hd hsp
  rw [buildOptTree_cost_eq_dpCost d2 i j hij] at h2
  omega

/-! ## 5. Unbounded Cost Soundness vs. `2^62` Infinity Sentinel Cap Bug -/

/-- The buggy fixed-infinity sentinel `2^62` (`4611686018427387904`). -/
def CAP_2_62 : Nat := 2 ^ 62

/-- Buggy sentinel-capped DP fold initialized at `(cap, i)` instead of `(f i, i)`. -/
def foldCappedSplit (cap : Nat) (f : Nat → Nat) (i : Nat) : Nat → Nat × Nat
  | 0 => if f i < cap then (f i, i) else (cap, i)
  | s + 1 =>
      let prev := foldCappedSplit cap f i s
      let k := i + s + 1
      let q := f k
      if q < prev.1 then (q, k) else prev

/-- If every candidate split exceeds `cap`, a sentinel-capped fold saturates at `(cap, i)` and
    never inspects which split is actually cheaper! -/
theorem foldCappedSplit_saturates_above_cap (cap : Nat) (f : Nat → Nat) (i s : Nat)
    (hge : ∀ k, i ≤ k → k ≤ i + s → cap ≤ f k) :
    foldCappedSplit cap f i s = (cap, i) := by
  induction s with
  | zero =>
      have h0 : cap ≤ f i := hge i (Nat.le_refl _) (by omega)
      simp only [foldCappedSplit]
      split
      · omega
      · rfl
  | succ s ih =>
      have hprev : foldCappedSplit cap f i s = (cap, i) :=
        ih (fun k h1 h2 => hge k h1 (by omega))
      have hlast : cap ≤ f (i + s + 1) := hge (i + s + 1) (by omega) (by omega)
      simp only [foldCappedSplit, hprev]
      split
      · omega
      · rfl

/-- Concrete 3-matrix chain `d = [2^21, 2^23, 2^21, 2^22]` whose two valid parenthesizations
    have exact costs `8 * 2^64` (split `k = 0`) and `3 * 2^64` (split `k = 1`), BOTH `> 2^62`. -/
def hugeChainDims : Dims
  | 0 => 2 ^ 21
  | 1 => 2 ^ 23
  | 2 => 2 ^ 21
  | 3 => 2 ^ 22
  | _ => 1

/-- **Unbounded Cost Exactness Beyond `2^62`**:
    Our first-split initialized DP computes the exact unbounded cost `3 * 2^64 > 2^62`
    and selects the true optimal split `k = 1`, while `buildOptTree` attains that exact cost. -/
theorem dpCost_exceeds_2_62_exact :
    CAP_2_62 < dpCost hugeChainDims 0 2 ∧
    dpCost hugeChainDims 0 2 = 3 * 2 ^ 64 ∧
    dpSplit hugeChainDims 0 2 = 1 ∧
    treeCost hugeChainDims (buildOptTree hugeChainDims 0 2) = 3 * 2 ^ 64 := by
  have hc : dpCost hugeChainDims 0 2 = 3 * 2 ^ 64 := by decide
  have hs : dpSplit hugeChainDims 0 2 = 1 := by decide
  have ht : treeCost hugeChainDims (buildOptTree hugeChainDims 0 2) = 3 * 2 ^ 64 := by
    rw [buildOptTree_cost_eq_dpCost hugeChainDims 0 2 (by omega), hc]
  refine ⟨?_, hc, hs, ht⟩
  rw [hc]
  decide

/-- **Negative Control (The `2^62` Infinity-Cap Bug)**:
    Initializing the DP split loop with `CAP_2_62` fails catastrophically on `hugeChainDims`:
    1. It returns bogus cost `2^62` instead of the true optimal cost `3 * 2^64`.
    2. It returns suboptimal split `k = 0` instead of `k = 1`, whose actual execution cost
       is `8 * 2^64` — wasting `5 * 2^64` operations compared to the optimal split! -/
theorem neg_sentinel_cap_2_62_corrupts_split_and_cost :
    let capped := foldCappedSplit CAP_2_62 (dpSplitCost hugeChainDims 0 2) 0 1
    capped = (CAP_2_62, 0) ∧
    capped.1 ≠ dpCost hugeChainDims 0 2 ∧
    capped.2 ≠ dpSplit hugeChainDims 0 2 ∧
    dpSplitCost hugeChainDims 0 2 capped.2 = 8 * 2 ^ 64 ∧
    dpCost hugeChainDims 0 2 + 5 * 2 ^ 64 = dpSplitCost hugeChainDims 0 2 capped.2 := by
  decide

/-! ## 6. Exact Ring Matrix Multiplication Associativity & Parenthesization Equivalence -/

/-- Exact integer summation `∑_{i=0}^{k-1} f i`. -/
def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

theorem sumNat_add (k : Nat) (f g : Nat → Int) :
    sumNat k (fun i => f i + g i) = sumNat k f + sumNat k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    c * sumNat k f = sumNat k (fun i => c * f i) := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, Int.mul_add, ih]

theorem sumNat_mul_right (k : Nat) (f : Nat → Int) (c : Int) :
    sumNat k f * c = sumNat k (fun i => f i * c) := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, Int.add_mul, ih]

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
      sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumNat]
      induction n with
      | zero => rfl
      | succ n ihn => simp [sumNat, ← ihn]
  | succ m ihm =>
      simp only [sumNat, ihm, ← sumNat_add]

/-- Exact integer matrix (`rows × cols`). -/
structure DynMat where
  rows : Nat
  cols : Nat
  entry : Nat → Nat → Int

/-- Exact matrix multiplication over `Int`. -/
def dynMul (A B : DynMat) : DynMat :=
  { rows := A.rows
    cols := B.cols
    entry := fun r c => sumNat A.cols (fun t => A.entry r t * B.entry t c) }

/-- **Exact Ring Matrix Multiplication Associativity**: `(A * B) * C = A * (B * C)`. -/
theorem dynMul_assoc (A B C : DynMat) :
    dynMul (dynMul A B) C = dynMul A (dynMul B C) := by
  cases A with | mk ra ca ea =>
  cases B with | mk rb cb eb =>
  cases C with | mk rc cc ec =>
  simp only [dynMul, DynMat.mk.injEq, true_and]
  funext r c
  calc sumNat cb (fun t => sumNat ca (fun u => ea r u * eb u t) * ec t c)
      = sumNat cb (fun t => sumNat ca (fun u => (ea r u * eb u t) * ec t c)) := by
          congr 1; funext t; exact sumNat_mul_right ca _ _
    _ = sumNat ca (fun u => sumNat cb (fun t => (ea r u * eb u t) * ec t c)) := sumNat_swap cb ca _
    _ = sumNat ca (fun u => sumNat cb (fun t => ea r u * (eb u t * ec t c))) := by
          congr 1; funext u; congr 1; funext t; exact Int.mul_assoc _ _ _
    _ = sumNat ca (fun u => ea r u * sumNat cb (fun t => eb u t * ec t c)) := by
          congr 1; funext u; exact (sumNat_mul_left cb _ _).symm

/-- Dimension-chain compatibility predicate: matrix `k` has shape `d k × d (k + 1)`. -/
def ChainCompatible (d : Dims) (M : Nat → DynMat) : Prop :=
  ∀ k, (M k).rows = d k ∧ (M k).cols = d (k + 1)

/-- Evaluate a parenthesization tree over a matrix family `M`. -/
def evalTree (M : Nat → DynMat) : ChainTree → DynMat
  | .leaf i => M i
  | .node l r => dynMul (evalTree M l) (evalTree M r)

/-- Canonical left-to-right product of `M_i, ..., M_{i + len}`. -/
def evalLtrLen (M : Nat → DynMat) (i : Nat) : Nat → DynMat
  | 0 => M i
  | len + 1 => dynMul (evalLtrLen M i len) (M (i + len + 1))

/-- Canonical left-to-right product of `M_i, ..., M_j`. -/
def evalLtr (M : Nat → DynMat) (i j : Nat) : DynMat :=
  evalLtrLen M i (j - i)

theorem evalLtrLen_split (M : Nat → DynMat) (i k len : Nat) (hik : i ≤ k) :
    dynMul (evalLtrLen M i (k - i)) (evalLtrLen M (k + 1) len) =
      evalLtrLen M i (k - i + len + 1) := by
  induction len with
  | zero =>
      have hidx : i + (k - i) + 1 = k + 1 := by omega
      simp [evalLtrLen, hidx]
  | succ len ih =>
      have hidx : k + 1 + len + 1 = i + (k - i + len + 1) + 1 := by omega
      have hlen : k - i + (len + 1) + 1 = (k - i + len + 1) + 1 := by omega
      rw [hlen]
      show dynMul (evalLtrLen M i (k - i))
                  (dynMul (evalLtrLen M (k + 1) len) (M (k + 1 + len + 1))) =
           dynMul (evalLtrLen M i (k - i + len + 1)) (M (i + (k - i + len + 1) + 1))
      rw [← dynMul_assoc, ih, hidx]

/-- **Dimension Preservation**: any valid parenthesization of `[i ..= j]` evaluates to a matrix
    of exact shape `d i × d (j + 1)`. -/
theorem evalTree_dims (d : Dims) (M : Nat → DynMat) (hcompat : ChainCompatible d M)
    {i j : Nat} {t : ChainTree} (h : Span i j t) :
    (evalTree M t).rows = d i ∧ (evalTree M t).cols = d (j + 1) := by
  induction h with
  | leaf i => exact hcompat i
  | node _ _ ihl ihr => exact ⟨ihl.1, ihr.2⟩

/-- **Canonical Parenthesization Equivalence**: EVERY valid parenthesization `t` spanning `[i ..= j]`
    yields the exact same matrix product as canonical left-to-right evaluation. -/
theorem evalTree_eq_evalLtr (M : Nat → DynMat) {i j : Nat} {t : ChainTree} (h : Span i j t) :
    evalTree M t = evalLtr M i j := by
  induction h with
  | leaf i => simp [evalTree, evalLtr, evalLtrLen]
  | @node i k j l r hl hr ihl ihr =>
      simp only [evalTree, ihl, ihr, evalLtr]
      have h1 := hl.le
      have h2 := hr.le
      have hspan : k - i + (j - (k + 1)) + 1 = j - i := by omega
      rw [evalLtrLen_split M i k (j - (k + 1)) h1, hspan]

/-- **Arbitrary Valid Parenthesization Equivalence**: any two valid parenthesizations `t1, t2`
    of the same matrix chain `[i ..= j]` evaluate to the exact same matrix. -/
theorem valid_parenthesization_equiv (M : Nat → DynMat) {i j : Nat} {t1 t2 : ChainTree}
    (h1 : Span i j t1) (h2 : Span i j t2) :
    evalTree M t1 = evalTree M t2 := by
  rw [evalTree_eq_evalLtr M h1, evalTree_eq_evalLtr M h2]

/-- **End-to-End Stage1 Matrix-Chain DP Soundness Theorem**:
    For any dimension chain `d`, compatible matrix family `M`, and `i ≤ j`:
    1. `buildOptTree d i j` is a valid parenthesization spanning `[i ..= j]`.
    2. Its evaluated matrix has exact dimensions `d i × d (j + 1)`.
    3. It evaluates to the exact canonical left-to-right matrix product.
    4. Against EVERY valid parenthesization `t` of `[i ..= j]`, it produces the exact same
       matrix product with exact unbounded `Nat` multiplication cost `≤ treeCost d t`. -/
theorem buildOptTree_semantic_and_cost_sound (d : Dims) (M : Nat → DynMat)
    (hcompat : ChainCompatible d M) {i j : Nat} (hij : i ≤ j) :
    let opt := buildOptTree d i j
    Span i j opt ∧
    ((evalTree M opt).rows = d i ∧ (evalTree M opt).cols = d (j + 1)) ∧
    evalTree M opt = evalLtr M i j ∧
    (∀ t, Span i j t → evalTree M opt = evalTree M t ∧ treeCost d opt ≤ treeCost d t) := by
  intro opt
  have hspan : Span i j opt := buildOptTree_span d i j hij
  refine ⟨hspan, evalTree_dims d M hcompat hspan, evalTree_eq_evalLtr M hspan, ?_⟩
  intro t ht
  exact ⟨valid_parenthesization_equiv M hspan ht, buildOptTree_optimal d ht⟩

/-- **Negative Control (Non-Associative Operator Breaks Parenthesization Equivalence)**:
    When the binary operator is non-associative (e.g. integer subtraction), two valid
    `Span 0 2` parenthesizations `(a - b) - c` and `a - (b - c)` evaluate to different results. -/
def evalTreeSub (xs : Nat → Int) : ChainTree → Int
  | .leaf i => xs i
  | .node l r => evalTreeSub xs l - evalTreeSub xs r

theorem neg_nonassoc_sub_breaks_parenthesization_equiv :
    let xs : Nat → Int := fun | 0 => 10 | 1 => 3 | _ => 1
    let tLtr := ltrTree 0 2
    let tRtl := rtlTree 0 2
    Span 0 2 tLtr ∧ Span 0 2 tRtl ∧
    evalTreeSub xs tLtr = 6 ∧ evalTreeSub xs tRtl = 8 ∧
    evalTreeSub xs tLtr ≠ evalTreeSub xs tRtl := by
  refine ⟨ltrTree_span 0 2 (by omega), rtlTree_span 0 2 (by omega), ?_, ?_, ?_⟩ <;> decide

end ZedVerify.Stage1MatrixChainDpOptimalSplitSound
