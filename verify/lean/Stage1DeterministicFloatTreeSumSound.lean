/-
  Wave 57c — Stage1 Canonical Balanced-Tree Parallel Float Summation Determinism Soundness
  (`verify/lean/Stage1DeterministicFloatTreeSumSound.lean`).

  Formalizes bit-exact determinism for Stage 1 parallel `f64` summation over a
  canonical balanced binary reduction tree indexed solely by array length `n`:
  1. Models IEEE-754 `f64` bit patterns (`UInt64`) with a general, potentially
     non-associative and non-commutative binary operator `oplus` and `zeroBits`.
  2. Defines `canonicalTree lo n`, proving leaf-count exactness, in-order index
     bijectivity (`List.range' lo n`), structural well-formedness, size and
     height balance, logarithmic height bounds, and power-of-two perfection.
  3. Models arbitrary parallel core partitions (`ExecPlan`, including depth-cutoff
     fork-join planners) and arbitrary asynchronous out-of-order worker schedules
     over a shared memoized DAG (`ScheduleExec`), proving 100% bit-identical
     output across all core counts, worker assignments, and interleavings, plus
     left-first and right-first bottom-up schedule completeness.
  4. Provides concrete non-associative `f64` negative-control witnesses showing
     that naive worker-count-dependent chunking breaks bit-level determinism,
     whereas canonical tree summation remains invariant.
-/

namespace ZedVerify.Stage1DeterministicFloatTreeSumSound

/-! ## 1. IEEE-754 `f64` Bit-Pattern Operator & Non-Associativity Witness -/

/-- Exact 64-bit IEEE-754 floating-point bit pattern. -/
abbrev F64Bits := UInt64

/-- Abstract binary floating-point addition operator on 64-bit bit patterns.
    No associativity or commutativity laws are assumed. -/
structure FloatAddOp where
  oplus    : F64Bits → F64Bits → F64Bits
  zeroBits : F64Bits

/-- Concrete non-associative `f64`-like bit-pattern addition witness modeling
    IEEE-754 catastrophic cancellation: `0` = `+0.0`, `1` = `1.0`,
    `2` = `1.0e16`, `3` = `-1.0e16`. -/
def toyOplus (a b : F64Bits) : F64Bits :=
  if a == 0 then b
  else if b == 0 then a
  else if (a == 2 && b == 3) || (a == 3 && b == 2) then 0
  else if (a == 2 && b == 1) || (a == 1 && b == 2) then 2
  else if (a == 3 && b == 1) || (a == 1 && b == 3) then 3
  else a + b

/-- Concrete non-associative `FloatAddOp` instance for negative controls. -/
def toyNonAssocOp : FloatAddOp where
  oplus    := toyOplus
  zeroBits := 0

/-- Theorem 1: `toyNonAssocOp.oplus` is provably non-associative on `F64Bits`. -/
theorem toyNonAssocOp_not_assoc :
    ∃ a b c : F64Bits,
      toyNonAssocOp.oplus (toyNonAssocOp.oplus a b) c ≠
      toyNonAssocOp.oplus a (toyNonAssocOp.oplus b c) :=
  ⟨2, 3, 1, by decide⟩

/-! ## 2. Canonical Balanced Binary Reduction Tree -/

/-- Binary reduction tree over array indices. -/
inductive SumTree where
  | empty
  | leaf (idx : Nat)
  | node (left right : SumTree)
  deriving DecidableEq, Repr

/-- Canonical balanced binary tree for contiguous slice `[lo, lo + n)`,
    indexed exclusively by slice length `n` and starting offset `lo`. -/
def canonicalTree (lo : Nat) : Nat → SumTree
  | 0     => .empty
  | 1     => .leaf lo
  | n + 2 =>
    let m    := n + 2
    let half := m / 2
    .node (canonicalTree lo half) (canonicalTree (lo + half) (m - half))
termination_by n => n
decreasing_by all_goals omega

def SumTree.leafCount : SumTree → Nat
  | .empty => 0 | .leaf _ => 1 | .node l r => l.leafCount + r.leafCount

def SumTree.height : SumTree → Nat
  | .empty => 0 | .leaf _ => 0 | .node l r => max l.height r.height + 1

def SumTree.indices : SumTree → List Nat
  | .empty => [] | .leaf i => [i] | .node l r => l.indices ++ r.indices

def SumTree.mapIdx (f : Nat → Nat) : SumTree → SumTree
  | .empty => .empty | .leaf i => .leaf (f i) | .node l r => .node (l.mapIdx f) (r.mapIdx f)

def SumTree.nonEmpty : SumTree → Prop
  | .empty => False | .leaf _ => True | .node _ _ => True

def SumTree.wellFormed : SumTree → Prop
  | .empty => True | .leaf _ => True
  | .node l r => l.nonEmpty ∧ r.nonEmpty ∧ l.wellFormed ∧ r.wellFormed

def SumTree.inBounds (lo len : Nat) : SumTree → Prop
  | .empty => True | .leaf i => lo ≤ i ∧ i < lo + len
  | .node l r => l.inBounds lo len ∧ r.inBounds lo len

def SumTree.sizeBalanced : SumTree → Prop
  | .empty => True | .leaf _ => True
  | .node l r =>
    l.leafCount ≤ r.leafCount ∧ r.leafCount ≤ l.leafCount + 1 ∧ l.sizeBalanced ∧ r.sizeBalanced

def SumTree.heightBalanced : SumTree → Prop
  | .empty => True | .leaf _ => True
  | .node l r =>
    l.height ≤ r.height ∧ r.height ≤ l.height + 1 ∧ l.heightBalanced ∧ r.heightBalanced

def SumTree.isPerfect : SumTree → Prop
  | .empty => True | .leaf _ => True
  | .node l r => l.leafCount = r.leafCount ∧ l.height = r.height ∧ l.isPerfect ∧ r.isPerfect

private theorem canonicalTree_zero (lo : Nat) : canonicalTree lo 0 = .empty := by
  simp [canonicalTree]

private theorem canonicalTree_one (lo : Nat) : canonicalTree lo 1 = .leaf lo := by
  simp [canonicalTree]

/-- Theorem 2: Canonical tree unfolding for `n ≥ 2`. -/
theorem canonicalTree_split (lo n : Nat) (hn : 2 ≤ n) :
    canonicalTree lo n =
      .node (canonicalTree lo (n / 2)) (canonicalTree (lo + n / 2) (n - n / 2)) := by
  match n with
  | 0 | 1 => omega
  | k + 2 => rw [canonicalTree]

/-- Theorem 3: `canonicalTree lo n` has exactly `n` leaves. -/
theorem canonicalTree_leafCount (lo n : Nat) : (canonicalTree lo n).leafCount = n := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    match n with
    | 0 => simp [canonicalTree_zero, SumTree.leafCount]
    | 1 => simp [canonicalTree_one, SumTree.leafCount]
    | k + 2 =>
      rw [canonicalTree_split lo (k + 2) (by omega), SumTree.leafCount]
      have h1 := ih ((k + 2) / 2) (by omega) lo
      have h2 := ih ((k + 2) - (k + 2) / 2) (by omega) (lo + (k + 2) / 2)
      omega

private theorem range'_append (lo a b : Nat) :
    List.range' lo a ++ List.range' (lo + a) b = List.range' lo (a + b) := by
  induction a generalizing lo with
  | zero => simp
  | succ a ih =>
    simp only [List.range', List.cons_append, Nat.succ_add]
    congr 1
    have h := ih (lo + 1)
    rw [show lo + 1 + a = lo + (a + 1) by omega] at h
    exact h

/-- Theorem 4: In-order leaf traversal of `canonicalTree lo n` is `List.range' lo n`. -/
theorem canonicalTree_indices (lo n : Nat) :
    (canonicalTree lo n).indices = List.range' lo n := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    match n with
    | 0 => simp [canonicalTree_zero, SumTree.indices]
    | 1 => simp [canonicalTree_one, SumTree.indices]
    | k + 2 =>
      rw [canonicalTree_split lo (k + 2) (by omega), SumTree.indices]
      rw [ih ((k + 2) / 2) (by omega) lo,
          ih ((k + 2) - (k + 2) / 2) (by omega) (lo + (k + 2) / 2), range'_append]
      congr 1; omega

private theorem canonicalTree_nonEmpty (lo n : Nat) (hn : 0 < n) :
    (canonicalTree lo n).nonEmpty := by
  match n with
  | 0 => omega
  | 1 => simp [canonicalTree_one, SumTree.nonEmpty]
  | k + 2 => rw [canonicalTree_split lo (k + 2) (by omega)]; trivial

/-- Theorem 5: Every `canonicalTree lo n` is structurally well-formed. -/
theorem canonicalTree_wellFormed (lo n : Nat) : (canonicalTree lo n).wellFormed := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    match n with
    | 0 => simp [canonicalTree_zero, SumTree.wellFormed]
    | 1 => simp [canonicalTree_one, SumTree.wellFormed]
    | k + 2 =>
      rw [canonicalTree_split lo (k + 2) (by omega), SumTree.wellFormed]
      exact ⟨canonicalTree_nonEmpty lo _ (by omega),
             canonicalTree_nonEmpty (lo + (k + 2) / 2) _ (by omega),
             ih _ (by omega) lo, ih _ (by omega) (lo + (k + 2) / 2)⟩

private theorem inBounds_mono {lo1 len1 lo2 len2 : Nat} {t : SumTree}
    (hlo : lo2 ≤ lo1) (hhi : lo1 + len1 ≤ lo2 + len2) (h : t.inBounds lo1 len1) :
    t.inBounds lo2 len2 := by
  induction t with
  | empty => trivial
  | leaf i => rcases h with ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  | node l r ihl ihr => rcases h with ⟨hl, hr⟩; exact ⟨ihl hl, ihr hr⟩

/-- Theorem 6: All leaves of `canonicalTree lo n` lie strictly within `[lo, lo + n)`. -/
theorem canonicalTree_inBounds (lo n : Nat) : (canonicalTree lo n).inBounds lo n := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    match n with
    | 0 => simp [canonicalTree_zero, SumTree.inBounds]
    | 1 => simp [canonicalTree_one, SumTree.inBounds]
    | k + 2 =>
      rw [canonicalTree_split lo (k + 2) (by omega), SumTree.inBounds]
      exact ⟨inBounds_mono (by omega) (by omega) (ih _ (by omega) lo),
             inBounds_mono (by omega) (by omega) (ih _ (by omega) (lo + (k + 2) / 2))⟩

/-- Theorem 7: `canonicalTree lo n` is size-balanced at every internal node. -/
theorem canonicalTree_sizeBalanced (lo n : Nat) : (canonicalTree lo n).sizeBalanced := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    match n with
    | 0 => simp [canonicalTree_zero, SumTree.sizeBalanced]
    | 1 => simp [canonicalTree_one, SumTree.sizeBalanced]
    | k + 2 =>
      rw [canonicalTree_split lo (k + 2) (by omega), SumTree.sizeBalanced]
      have hlc := canonicalTree_leafCount lo ((k + 2) / 2)
      have hrc := canonicalTree_leafCount (lo + (k + 2) / 2) ((k + 2) - (k + 2) / 2)
      exact ⟨by omega, by omega, ih _ (by omega) lo, ih _ (by omega) (lo + (k + 2) / 2)⟩

/-- Theorem 8: Shifting base index `lo` commutes with `canonicalTree` via `mapIdx`. -/
theorem canonicalTree_mapIdx_shift (lo k n : Nat) :
    (canonicalTree lo n).mapIdx (· + k) = canonicalTree (lo + k) n := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    match n with
    | 0 => simp [canonicalTree_zero, SumTree.mapIdx]
    | 1 => simp [canonicalTree_one, SumTree.mapIdx]
    | m + 2 =>
      rw [canonicalTree_split lo (m + 2) (by omega),
          canonicalTree_split (lo + k) (m + 2) (by omega), SumTree.mapIdx]
      congr 1
      · exact ih _ (by omega) lo
      · have h := ih ((m + 2) - (m + 2) / 2) (by omega) (lo + (m + 2) / 2)
        rw [show lo + (m + 2) / 2 + k = lo + k + (m + 2) / 2 by omega] at h
        exact h

private theorem height_mapIdx (f : Nat → Nat) (t : SumTree) :
    (t.mapIdx f).height = t.height := by
  induction t with
  | empty => rfl
  | leaf _ => rfl
  | node l r ihl ihr => simp [SumTree.mapIdx, SumTree.height, ihl, ihr]

/-- Theorem 9: Tree height depends only on length `n`, not on base offset `lo`. -/
theorem canonicalTree_height_offset_indep (lo1 lo2 n : Nat) :
    (canonicalTree lo1 n).height = (canonicalTree lo2 n).height := by
  have h1 := canonicalTree_mapIdx_shift 0 lo1 n
  have h2 := canonicalTree_mapIdx_shift 0 lo2 n
  simp only [Nat.zero_add] at h1 h2
  rw [← h1, ← h2, height_mapIdx, height_mapIdx]

/-- Theorem 10: Height of `canonicalTree` is monotonic in array length `n`. -/
theorem canonicalTree_height_mono (lo1 lo2 m n : Nat) (hmn : m ≤ n) :
    (canonicalTree lo1 m).height ≤ (canonicalTree lo2 n).height := by
  induction n using Nat.strongRecOn generalizing m lo1 lo2 with
  | ind n ih =>
    match m, n with
    | 0, _ => simp [canonicalTree_zero, SumTree.height]
    | 1, _ => simp [canonicalTree_one, SumTree.height]
    | _ + 2, 0 | _ + 2, 1 => omega
    | m' + 2, n' + 2 =>
      rw [canonicalTree_split lo1 (m' + 2) (by omega),
          canonicalTree_split lo2 (n' + 2) (by omega), SumTree.height, SumTree.height]
      have hl := ih ((n' + 2) / 2) (by omega) lo1 lo2 ((m' + 2) / 2) (by omega)
      have hr := ih ((n' + 2) - (n' + 2) / 2) (by omega)
        (lo1 + (m' + 2) / 2) (lo2 + (n' + 2) / 2) ((m' + 2) - (m' + 2) / 2) (by omega)
      omega

private theorem canonicalTree_height_step (lo n : Nat) :
    (canonicalTree lo (n + 1)).height ≤ (canonicalTree lo n).height + 1 := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    match n with
    | 0 => simp [canonicalTree_zero, canonicalTree_one, SumTree.height]
    | 1 =>
      rw [canonicalTree_split lo 2 (by omega), canonicalTree_one]
      simp [SumTree.height, canonicalTree_one]
    | k + 2 =>
      rw [canonicalTree_split lo (k + 3) (by omega),
          canonicalTree_split lo (k + 2) (by omega), SumTree.height, SumTree.height]
      have hl : (canonicalTree lo ((k + 3) / 2)).height ≤
          (canonicalTree lo ((k + 2) / 2)).height + 1 := by
        have hm := canonicalTree_height_mono lo lo ((k + 3) / 2) ((k + 2) / 2 + 1) (by omega)
        have hs := ih ((k + 2) / 2) (by omega) lo
        omega
      have hr : (canonicalTree (lo + (k + 3) / 2) ((k + 3) - (k + 3) / 2)).height ≤
          (canonicalTree (lo + (k + 2) / 2) ((k + 2) - (k + 2) / 2)).height + 1 := by
        have hm := canonicalTree_height_mono (lo + (k + 3) / 2) (lo + (k + 2) / 2)
          ((k + 3) - (k + 3) / 2) ((k + 2) - (k + 2) / 2 + 1) (by omega)
        have hs := ih ((k + 2) - (k + 2) / 2) (by omega) (lo + (k + 2) / 2)
        omega
      omega

/-- Theorem 11: `canonicalTree lo n` is height-balanced (child heights differ by at most 1). -/
theorem canonicalTree_heightBalanced (lo n : Nat) : (canonicalTree lo n).heightBalanced := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    match n with
    | 0 => simp [canonicalTree_zero, SumTree.heightBalanced]
    | 1 => simp [canonicalTree_one, SumTree.heightBalanced]
    | k + 2 =>
      rw [canonicalTree_split lo (k + 2) (by omega), SumTree.heightBalanced]
      have hle := canonicalTree_height_mono lo (lo + (k + 2) / 2)
        ((k + 2) / 2) ((k + 2) - (k + 2) / 2) (by omega)
      have hge : (canonicalTree (lo + (k + 2) / 2) ((k + 2) - (k + 2) / 2)).height ≤
          (canonicalTree lo ((k + 2) / 2)).height + 1 := by
        have hm := canonicalTree_height_mono (lo + (k + 2) / 2) lo
          ((k + 2) - (k + 2) / 2) ((k + 2) / 2 + 1) (by omega)
        have hs := canonicalTree_height_step lo ((k + 2) / 2)
        omega
      exact ⟨hle, hge, ih _ (by omega) lo, ih _ (by omega) (lo + (k + 2) / 2)⟩

/-- Theorem 12: Logarithmic depth / exponential capacity bound `n ≤ 2 ^ height`. -/
theorem canonicalTree_pow_height_ge (lo n : Nat) : n ≤ 2 ^ (canonicalTree lo n).height := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    match n with
    | 0 => simp [canonicalTree_zero, SumTree.height]
    | 1 => simp [canonicalTree_one, SumTree.height]
    | k + 2 =>
      rw [canonicalTree_split lo (k + 2) (by omega), SumTree.height]
      have hl := ih ((k + 2) / 2) (by omega) lo
      have hr := ih ((k + 2) - (k + 2) / 2) (by omega) (lo + (k + 2) / 2)
      have hml : 2 ^ (canonicalTree lo ((k + 2) / 2)).height ≤
          2 ^ max (canonicalTree lo ((k + 2) / 2)).height
            (canonicalTree (lo + (k + 2) / 2) ((k + 2) - (k + 2) / 2)).height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hmr : 2 ^ (canonicalTree (lo + (k + 2) / 2) ((k + 2) - (k + 2) / 2)).height ≤
          2 ^ max (canonicalTree lo ((k + 2) / 2)).height
            (canonicalTree (lo + (k + 2) / 2) ((k + 2) - (k + 2) / 2)).height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      rw [Nat.pow_succ]; omega

/-- Theorem 13: Power-of-two canonical split into two symmetric `2^k` subtrees. -/
theorem canonicalTree_pow2_split (lo k : Nat) :
    canonicalTree lo (2 ^ (k + 1)) =
      .node (canonicalTree lo (2 ^ k)) (canonicalTree (lo + 2 ^ k) (2 ^ k)) := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hge2 : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  rw [canonicalTree_split lo (2 ^ (k + 1)) hge2]
  have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [Nat.pow_succ]; omega
  rw [hdiv, hsub]

/-- Theorem 14: Exact height of a power-of-two canonical tree is `k`. -/
theorem canonicalTree_pow2_height (lo k : Nat) : (canonicalTree lo (2 ^ k)).height = k := by
  induction k generalizing lo with
  | zero => simp [canonicalTree_one, SumTree.height]
  | succ k ih => rw [canonicalTree_pow2_split, SumTree.height, ih lo, ih (lo + 2 ^ k)]; omega

/-- Theorem 15: Every power-of-two canonical tree is a perfect binary tree. -/
theorem canonicalTree_pow2_perfect (lo k : Nat) : (canonicalTree lo (2 ^ k)).isPerfect := by
  induction k generalizing lo with
  | zero => simp [canonicalTree_one, SumTree.isPerfect]
  | succ k ih =>
    rw [canonicalTree_pow2_split, SumTree.isPerfect]
    exact ⟨by rw [canonicalTree_leafCount, canonicalTree_leafCount],
           by rw [canonicalTree_pow2_height, canonicalTree_pow2_height],
           ih lo, ih (lo + 2 ^ k)⟩

/-! ## 3. Canonical Tree Summation Semantics -/

/-- Exact bit-pattern evaluation of a reduction tree under `op` and array `arr`. -/
def evalTree (op : FloatAddOp) (arr : Nat → F64Bits) : SumTree → F64Bits
  | .empty => op.zeroBits | .leaf i => arr i
  | .node l r => op.oplus (evalTree op arr l) (evalTree op arr r)

/-- Canonical balanced-tree float sum over slice `[lo, lo + n)`. -/
def canonicalSum (op : FloatAddOp) (arr : Nat → F64Bits) (lo n : Nat) : F64Bits :=
  evalTree op arr (canonicalTree lo n)

/-- Canonical balanced-tree float sum over a Lean `Array F64Bits`. -/
def canonicalArraySum (op : FloatAddOp) (xs : Array F64Bits) : F64Bits :=
  canonicalSum op (fun i => xs.getD i op.zeroBits) 0 xs.size

/-- Theorem 16: Tree evaluation depends only on array values at indices in `t.indices`. -/
theorem evalTree_ext_indices (op : FloatAddOp) (arr1 arr2 : Nat → F64Bits) (t : SumTree)
    (h : ∀ i, i ∈ t.indices → arr1 i = arr2 i) :
    evalTree op arr1 t = evalTree op arr2 t := by
  induction t with
  | empty => rfl
  | leaf i => exact h i (by simp [SumTree.indices])
  | node l r ihl ihr =>
    simp only [evalTree]
    rw [ihl (fun i hi => h i (by simp [SumTree.indices, hi])),
        ihr (fun i hi => h i (by simp [SumTree.indices, hi]))]

/-- Theorem 17: Tree evaluation depends only on array values within `[lo, lo + len)`. -/
theorem evalTree_ext_bounds (op : FloatAddOp) (arr1 arr2 : Nat → F64Bits)
    (lo len : Nat) (t : SumTree) (hb : t.inBounds lo len)
    (h : ∀ i, lo ≤ i → i < lo + len → arr1 i = arr2 i) :
    evalTree op arr1 t = evalTree op arr2 t := by
  induction t with
  | empty => rfl
  | leaf i => rcases hb with ⟨h1, h2⟩; exact h i h1 h2
  | node l r ihl ihr => rcases hb with ⟨hl, hr⟩; simp only [evalTree]; rw [ihl hl, ihr hr]

/-- Theorem 18: Slice extensionality for `canonicalSum`. -/
theorem canonicalSum_ext (op : FloatAddOp) (arr1 arr2 : Nat → F64Bits) (lo n : Nat)
    (h : ∀ i, lo ≤ i → i < lo + n → arr1 i = arr2 i) :
    canonicalSum op arr1 lo n = canonicalSum op arr2 lo n :=
  evalTree_ext_bounds op arr1 arr2 lo n (canonicalTree lo n) (canonicalTree_inBounds lo n) h

private theorem evalTree_mapIdx (op : FloatAddOp) (arr : Nat → F64Bits)
    (f : Nat → Nat) (t : SumTree) :
    evalTree op arr (t.mapIdx f) = evalTree op (fun i => arr (f i)) t := by
  induction t with
  | empty => rfl
  | leaf _ => rfl
  | node l r ihl ihr => simp [SumTree.mapIdx, evalTree, ihl, ihr]

/-- Theorem 19: Index-shift invariance of `canonicalSum`. -/
theorem canonicalSum_shift (op : FloatAddOp) (arr : Nat → F64Bits) (lo k n : Nat) :
    canonicalSum op arr (lo + k) n = canonicalSum op (fun i => arr (i + k)) lo n := by
  unfold canonicalSum; rw [← canonicalTree_mapIdx_shift lo k n, evalTree_mapIdx]

/-- Theorem 20: Canonical recursive split equation for `n ≥ 2`. -/
theorem canonicalSum_split (op : FloatAddOp) (arr : Nat → F64Bits) (lo n : Nat) (hn : 2 ≤ n) :
    canonicalSum op arr lo n =
      op.oplus (canonicalSum op arr lo (n / 2))
               (canonicalSum op arr (lo + n / 2) (n - n / 2)) := by
  unfold canonicalSum; rw [canonicalTree_split lo n hn, evalTree]

/-- Theorem 21: Power-of-two recursive split equation for `canonicalSum`. -/
theorem canonicalSum_pow2_split (op : FloatAddOp) (arr : Nat → F64Bits) (lo k : Nat) :
    canonicalSum op arr lo (2 ^ (k + 1)) =
      op.oplus (canonicalSum op arr lo (2 ^ k))
               (canonicalSum op arr (lo + 2 ^ k) (2 ^ k)) := by
  unfold canonicalSum; rw [canonicalTree_pow2_split, evalTree]

/-! ## 4. Arbitrary Parallel Core Partitions (`ExecPlan`) -/

/-- Parallel fork-join execution plan assigning subtrees and joins to arbitrary worker cores. -/
inductive ExecPlan where
  | seq (sub : SumTree) (workerId : Nat)
  | par (left right : ExecPlan) (joinWorker : Nat)
  deriving DecidableEq, Repr

def ExecPlan.toTree : ExecPlan → SumTree
  | .seq sub _ => sub | .par l r _ => .node l.toTree r.toTree

def ExecPlan.eval (op : FloatAddOp) (arr : Nat → F64Bits) : ExecPlan → F64Bits
  | .seq sub _ => evalTree op arr sub | .par l r _ => op.oplus (l.eval op arr) (r.eval op arr)

def ExecPlan.remapWorkers (f : Nat → Nat) : ExecPlan → ExecPlan
  | .seq sub w => .seq sub (f w) | .par l r w => .par (l.remapWorkers f) (r.remapWorkers f) (f w)

def ExecPlan.validFor (lo n : Nat) (p : ExecPlan) : Prop := p.toTree = canonicalTree lo n

/-- Stage 1 depth-cutoff fork-join planner: forks parallel tasks down to depth `cutoff`. -/
def depthCutoffPlan (cutoff : Nat) (workerOf : Nat → Nat) (slot : Nat) : SumTree → ExecPlan
  | .empty    => .seq .empty (workerOf slot)
  | .leaf i   => .seq (.leaf i) (workerOf slot)
  | .node l r =>
    match cutoff with
    | 0     => .seq (.node l r) (workerOf slot)
    | c + 1 =>
      .par (depthCutoffPlan c workerOf (2 * slot + 1) l)
           (depthCutoffPlan c workerOf (2 * slot + 2) r) (workerOf slot)

/-- Theorem 22: Any parallel `ExecPlan` evaluates to the exact bit pattern of its erased tree. -/
theorem execPlan_eval_eq_evalTree (op : FloatAddOp) (arr : Nat → F64Bits) (p : ExecPlan) :
    p.eval op arr = evalTree op arr p.toTree := by
  induction p with
  | seq _ _ => rfl
  | par l r _ ihl ihr => simp [ExecPlan.eval, ExecPlan.toTree, evalTree, ihl, ihr]

/-- Theorem 23: Core-partition determinism — ANY two parallel execution plans computing
    the canonical tree for `[lo, lo + n)` yield 100% identical `F64Bits`. -/
theorem execPlan_deterministic (op : FloatAddOp) (arr : Nat → F64Bits) (lo n : Nat)
    (p1 p2 : ExecPlan) (h1 : p1.validFor lo n) (h2 : p2.validFor lo n) :
    p1.eval op arr = p2.eval op arr := by
  rw [execPlan_eval_eq_evalTree, execPlan_eval_eq_evalTree, h1, h2]

/-- Theorem 24: Worker-ID relabeling preserves the underlying reduction tree. -/
theorem execPlan_remapWorkers_toTree (f : Nat → Nat) (p : ExecPlan) :
    (p.remapWorkers f).toTree = p.toTree := by
  induction p with
  | seq _ _ => rfl
  | par l r _ ihl ihr => simp [ExecPlan.remapWorkers, ExecPlan.toTree, ihl, ihr]

/-- Theorem 25: Worker-ID relabeling preserves the exact `F64Bits` result. -/
theorem execPlan_remapWorkers_eval (op : FloatAddOp) (arr : Nat → F64Bits)
    (f : Nat → Nat) (p : ExecPlan) :
    (p.remapWorkers f).eval op arr = p.eval op arr := by
  rw [execPlan_eval_eq_evalTree, execPlan_eval_eq_evalTree, execPlan_remapWorkers_toTree]

/-- Theorem 26: `depthCutoffPlan` faithfully implements its target reduction tree. -/
theorem depthCutoffPlan_toTree (cutoff : Nat) (workerOf : Nat → Nat) (slot : Nat) (t : SumTree) :
    (depthCutoffPlan cutoff workerOf slot t).toTree = t := by
  induction t generalizing cutoff slot with
  | empty => simp [depthCutoffPlan, ExecPlan.toTree]
  | leaf _ => simp [depthCutoffPlan, ExecPlan.toTree]
  | node l r ihl ihr =>
    cases cutoff with
    | zero => simp [depthCutoffPlan, ExecPlan.toTree]
    | succ c => simp [depthCutoffPlan, ExecPlan.toTree, ihl, ihr]

/-- Theorem 27: `depthCutoffPlan` over `canonicalTree lo n` equals `canonicalSum`. -/
theorem depthCutoffPlan_sound (op : FloatAddOp) (arr : Nat → F64Bits)
    (cutoff : Nat) (workerOf : Nat → Nat) (lo n : Nat) :
    (depthCutoffPlan cutoff workerOf 0 (canonicalTree lo n)).eval op arr =
      canonicalSum op arr lo n := by
  rw [execPlan_eval_eq_evalTree, depthCutoffPlan_toTree]; rfl

/-- Theorem 28: Changing parallel cutoff depth and worker assignment yields identical `F64Bits`. -/
theorem depthCutoffPlan_cutoff_and_worker_indep (op : FloatAddOp) (arr : Nat → F64Bits)
    (c1 c2 : Nat) (w1 w2 : Nat → Nat) (lo n : Nat) :
    (depthCutoffPlan c1 w1 0 (canonicalTree lo n)).eval op arr =
    (depthCutoffPlan c2 w2 0 (canonicalTree lo n)).eval op arr := by
  rw [depthCutoffPlan_sound, depthCutoffPlan_sound]

/-! ## 5. Asynchronous Out-of-Order Worker Schedules (Memoized DAG Model) -/

abbrev NodePath := List Bool
abbrev MemoState := NodePath → Option F64Bits

def emptyMemo : MemoState := fun _ => none

def updateMemo (st : MemoState) (p : NodePath) (v : F64Bits) : MemoState :=
  fun q => if q = p then some v else st q

def subtreeAt : NodePath → SumTree → Option SumTree
  | [], t                  => some t
  | false :: ps, .node l _ => subtreeAt ps l
  | true  :: ps, .node _ r => subtreeAt ps r
  | _ :: _, _              => none

def MemoConsistent (op : FloatAddOp) (arr : Nat → F64Bits) (t : SumTree) (st : MemoState) : Prop :=
  ∀ (p : NodePath) (v : F64Bits),
    st p = some v → ∃ sub : SumTree, subtreeAt p t = some sub ∧ v = evalTree op arr sub

/-- Single asynchronous worker step on the shared completion table. -/
inductive WorkerStep (op : FloatAddOp) (arr : Nat → F64Bits) (t : SumTree) :
    Nat → NodePath → MemoState → MemoState → Prop where
  | emptyNode (w : Nat) (p : NodePath) (st : MemoState) :
      subtreeAt p t = some .empty →
      WorkerStep op arr t w p st (updateMemo st p op.zeroBits)
  | leafNode (w : Nat) (p : NodePath) (i : Nat) (st : MemoState) :
      subtreeAt p t = some (.leaf i) →
      WorkerStep op arr t w p st (updateMemo st p (arr i))
  | joinNode (w : Nat) (p : NodePath) (l r : SumTree) (vl vr : F64Bits) (st : MemoState) :
      subtreeAt p t = some (.node l r) →
      st (p ++ [false]) = some vl →
      st (p ++ [true]) = some vr →
      WorkerStep op arr t w p st (updateMemo st p (op.oplus vl vr))

/-- Execution of an arbitrary finite asynchronous worker schedule `List (workerId × NodePath)`. -/
inductive ScheduleExec (op : FloatAddOp) (arr : Nat → F64Bits) (t : SumTree) :
    List (Nat × NodePath) → MemoState → MemoState → Prop where
  | nil (st : MemoState) : ScheduleExec op arr t [] st st
  | cons (w : Nat) (p : NodePath) (rest : List (Nat × NodePath)) (st1 st2 st3 : MemoState) :
      WorkerStep op arr t w p st1 st2 →
      ScheduleExec op arr t rest st2 st3 →
      ScheduleExec op arr t ((w, p) :: rest) st1 st3

private theorem subtreeAt_append (t sub : SumTree) (p q : NodePath)
    (h : subtreeAt p t = some sub) : subtreeAt (p ++ q) t = subtreeAt q sub := by
  induction p generalizing t with
  | nil => simp [subtreeAt] at h; subst h; rfl
  | cons b ps ih =>
    cases t with
    | empty => simp [subtreeAt] at h
    | leaf _ => simp [subtreeAt] at h
    | node l r =>
      cases b with
      | false => simp [subtreeAt] at h ⊢; exact ih l h
      | true  => simp [subtreeAt] at h ⊢; exact ih r h

/-- Theorem 29: The initial empty completion table satisfies `MemoConsistent`. -/
theorem emptyMemo_consistent (op : FloatAddOp) (arr : Nat → F64Bits) (t : SumTree) :
    MemoConsistent op arr t emptyMemo := by
  intro p v h; simp [emptyMemo] at h

/-- Theorem 30: Every valid asynchronous `WorkerStep` preserves `MemoConsistent`. -/
theorem workerStep_preserves_consistent (op : FloatAddOp) (arr : Nat → F64Bits) (t : SumTree)
    {w : Nat} {p : NodePath} {st st' : MemoState}
    (hc : MemoConsistent op arr t st) (hs : WorkerStep op arr t w p st st') :
    MemoConsistent op arr t st' := by
  cases hs with
  | emptyNode _ hsub =>
    intro q v hq; unfold updateMemo at hq
    by_cases heq : q = p
    · subst heq; simp at hq; subst hq; exact ⟨.empty, hsub, rfl⟩
    · simp [heq] at hq; exact hc q v hq
  | leafNode i _ hsub =>
    intro q v hq; unfold updateMemo at hq
    by_cases heq : q = p
    · subst heq; simp at hq; subst hq; exact ⟨.leaf i, hsub, rfl⟩
    · simp [heq] at hq; exact hc q v hq
  | joinNode l r vl vr _ hsub hl hr =>
    intro q v hq; unfold updateMemo at hq
    by_cases heq : q = p
    · subst heq; simp at hq; subst hq
      rcases hc (q ++ [false]) vl hl with ⟨subL, hsubL, hvl⟩
      rcases hc (q ++ [true]) vr hr with ⟨subR, hsubR, hvr⟩
      have hL' := subtreeAt_append t (.node l r) q [false] hsub
      have hR' := subtreeAt_append t (.node l r) q [true] hsub
      simp [subtreeAt] at hL' hR'
      rw [hL'] at hsubL; rw [hR'] at hsubR
      injection hsubL with hEqL; injection hsubR with hEqR
      subst hEqL; subst hEqR
      exact ⟨.node l r, hsub, by simp [evalTree, hvl, hvr]⟩
    · simp [heq] at hq; exact hc q v hq

/-- Theorem 31: Any finite asynchronous worker schedule preserves `MemoConsistent`. -/
theorem scheduleExec_preserves_consistent (op : FloatAddOp) (arr : Nat → F64Bits) (t : SumTree)
    {sched : List (Nat × NodePath)} {st st' : MemoState}
    (hc : MemoConsistent op arr t st) (hx : ScheduleExec op arr t sched st st') :
    MemoConsistent op arr t st' := by
  induction hx with
  | nil _ => exact hc
  | cons _ _ _ _ _ _ hstep _ ih =>
    exact ih (workerStep_preserves_consistent op arr t hc hstep)

/-- Theorem 32: Any asynchronous schedule starting from `emptyMemo` that populates
    the root `[]` MUST produce `evalTree op arr t`. -/
theorem scheduleExec_root_eq_evalTree (op : FloatAddOp) (arr : Nat → F64Bits) (t : SumTree)
    {sched : List (Nat × NodePath)} {st' : MemoState} {v : F64Bits}
    (hx : ScheduleExec op arr t sched emptyMemo st') (hroot : st' [] = some v) :
    v = evalTree op arr t := by
  have hc := scheduleExec_preserves_consistent op arr t (emptyMemo_consistent op arr t) hx
  rcases hc [] v hroot with ⟨sub, hsub, hv⟩
  simp [subtreeAt] at hsub; subst hsub; exact hv

/-- Theorem 33: Schedule-confluence determinism — ANY two asynchronous worker
    schedules completing the root yield 100% identical `F64Bits`. -/
theorem scheduleExec_confluent_determinism (op : FloatAddOp) (arr : Nat → F64Bits)
    (lo n : Nat) {s1 s2 : List (Nat × NodePath)} {st1 st2 : MemoState} {v1 v2 : F64Bits}
    (h1 : ScheduleExec op arr (canonicalTree lo n) s1 emptyMemo st1)
    (h2 : ScheduleExec op arr (canonicalTree lo n) s2 emptyMemo st2)
    (hr1 : st1 [] = some v1) (hr2 : st2 [] = some v2) : v1 = v2 := by
  rw [scheduleExec_root_eq_evalTree op arr (canonicalTree lo n) h1 hr1,
      scheduleExec_root_eq_evalTree op arr (canonicalTree lo n) h2 hr2]

/-- Theorem 34: Node-level confluence — any two asynchronous schedules that complete
    a node `p` write the exact same `F64Bits` at `p`. -/
theorem scheduleExec_subnode_unique (op : FloatAddOp) (arr : Nat → F64Bits) (t : SumTree)
    {s1 s2 : List (Nat × NodePath)} {st1 st2 : MemoState} {p : NodePath} {v1 v2 : F64Bits}
    (h1 : ScheduleExec op arr t s1 emptyMemo st1) (h2 : ScheduleExec op arr t s2 emptyMemo st2)
    (hp1 : st1 p = some v1) (hp2 : st2 p = some v2) : v1 = v2 := by
  have hc1 := scheduleExec_preserves_consistent op arr t (emptyMemo_consistent op arr t) h1
  have hc2 := scheduleExec_preserves_consistent op arr t (emptyMemo_consistent op arr t) h2
  rcases hc1 p v1 hp1 with ⟨sub1, hs1, hv1⟩
  rcases hc2 p v2 hp2 with ⟨sub2, hs2, hv2⟩
  rw [hs1] at hs2; injection hs2 with hEq; subst hEq; rw [hv1, hv2]

/-! ## 6. Schedule Completeness (Left-First & Right-First Bottom-Up Schedules) -/

/-- Directional bottom-up post-order schedule (`rightFirst = false` left-first, `true` right-first). -/
def dirPostOrderAt (rightFirst : Bool) (w : NodePath → Nat) (pref : NodePath) :
    SumTree → List (Nat × NodePath)
  | .empty  => [(w pref, pref)]
  | .leaf _ => [(w pref, pref)]
  | .node l r =>
    let sL := dirPostOrderAt rightFirst w (pref ++ [false]) l
    let sR := dirPostOrderAt rightFirst w (pref ++ [true]) r
    (if rightFirst then sR ++ sL else sL ++ sR) ++ [(w pref, pref)]

private theorem scheduleExec_append {op : FloatAddOp} {arr : Nat → F64Bits} {t : SumTree}
    {s1 s2 : List (Nat × NodePath)} {st1 st2 st3 : MemoState}
    (h1 : ScheduleExec op arr t s1 st1 st2) (h2 : ScheduleExec op arr t s2 st2 st3) :
    ScheduleExec op arr t (s1 ++ s2) st1 st3 := by
  induction h1 with
  | nil _ => exact h2
  | cons w p rest _ _ _ hstep _ ih => exact .cons w p (rest ++ s2) _ _ _ hstep (ih h2)

private theorem not_prefix_disjoint (pref : NodePath) (b1 b2 : Bool) (hne : b1 ≠ b2) :
    ¬ (∃ suf, pref ++ [b1] = pref ++ [b2] ++ suf) := by
  rintro ⟨suf, h⟩; rw [List.append_assoc] at h
  have h' := List.append_cancel_left h
  injection h' with hb; exact hne hb

private theorem dirPostOrderAt_complete (rightFirst : Bool) (op : FloatAddOp)
    (arr : Nat → F64Bits) (w : NodePath → Nat) (t : SumTree) :
    ∀ (sub : SumTree) (pref : NodePath) (st : MemoState),
      subtreeAt pref t = some sub →
      ∃ st', ScheduleExec op arr t (dirPostOrderAt rightFirst w pref sub) st st' ∧
        st' pref = some (evalTree op arr sub) ∧
        (∀ q, (¬ ∃ suf, q = pref ++ suf) → st' q = st q) := by
  intro sub
  induction sub with
  | empty =>
    intro pref st hsub
    refine ⟨updateMemo st pref op.zeroBits,
      .cons _ _ _ _ _ _ (.emptyNode (w pref) pref st hsub) (.nil _),
      by simp [updateMemo, evalTree], ?_⟩
    intro q hq; unfold updateMemo
    have hne : q ≠ pref := fun heq => hq ⟨[], by simp [heq]⟩
    simp [hne]
  | leaf i =>
    intro pref st hsub
    refine ⟨updateMemo st pref (arr i),
      .cons _ _ _ _ _ _ (.leafNode (w pref) pref i st hsub) (.nil _),
      by simp [updateMemo, evalTree], ?_⟩
    intro q hq; unfold updateMemo
    have hne : q ≠ pref := fun heq => hq ⟨[], by simp [heq]⟩
    simp [hne]
  | node l r ihl ihr =>
    intro pref st hsub
    have hsubL : subtreeAt (pref ++ [false]) t = some l := by
      simpa [subtreeAt] using subtreeAt_append t (.node l r) pref [false] hsub
    have hsubR : subtreeAt (pref ++ [true]) t = some r := by
      simpa [subtreeAt] using subtreeAt_append t (.node l r) pref [true] hsub
    cases rightFirst with
    | false =>
      rcases ihl (pref ++ [false]) st hsubL with ⟨st1, hx1, hv1, hpres1⟩
      rcases ihr (pref ++ [true]) st1 hsubR with ⟨st2, hx2, hv2, hpres2⟩
      have hv1' : st2 (pref ++ [false]) = some (evalTree op arr l) := by
        rw [hpres2 (pref ++ [false]) (not_prefix_disjoint pref false true (by decide)), hv1]
      let st3 := updateMemo st2 pref (op.oplus (evalTree op arr l) (evalTree op arr r))
      have hjoin : WorkerStep op arr t (w pref) pref st2 st3 :=
        .joinNode (w pref) pref l r _ _ st2 hsub hv1' hv2
      refine ⟨st3,
        scheduleExec_append (scheduleExec_append hx1 hx2) (.cons _ _ _ _ _ _ hjoin (.nil _)),
        by simp [st3, updateMemo, evalTree], ?_⟩
      intro q hq
      have hne : q ≠ pref := fun heq => hq ⟨[], by simp [heq]⟩
      have hnqL : ¬ ∃ suf, q = pref ++ [false] ++ suf := by
        rintro ⟨suf, h⟩; exact hq ⟨false :: suf, by simpa [List.append_assoc] using h⟩
      have hnqR : ¬ ∃ suf, q = pref ++ [true] ++ suf := by
        rintro ⟨suf, h⟩; exact hq ⟨true :: suf, by simpa [List.append_assoc] using h⟩
      simp only [st3, updateMemo, hne, ↓reduceIte]; rw [hpres2 q hnqR, hpres1 q hnqL]
    | true =>
      rcases ihr (pref ++ [true]) st hsubR with ⟨st1, hx1, hv1, hpres1⟩
      rcases ihl (pref ++ [false]) st1 hsubL with ⟨st2, hx2, hv2, hpres2⟩
      have hv1' : st2 (pref ++ [true]) = some (evalTree op arr r) := by
        rw [hpres2 (pref ++ [true]) (not_prefix_disjoint pref true false (by decide)), hv1]
      let st3 := updateMemo st2 pref (op.oplus (evalTree op arr l) (evalTree op arr r))
      have hjoin : WorkerStep op arr t (w pref) pref st2 st3 :=
        .joinNode (w pref) pref l r _ _ st2 hsub hv2 hv1'
      refine ⟨st3,
        scheduleExec_append (scheduleExec_append hx1 hx2) (.cons _ _ _ _ _ _ hjoin (.nil _)),
        by simp [st3, updateMemo, evalTree], ?_⟩
      intro q hq
      have hne : q ≠ pref := fun heq => hq ⟨[], by simp [heq]⟩
      have hnqL : ¬ ∃ suf, q = pref ++ [false] ++ suf := by
        rintro ⟨suf, h⟩; exact hq ⟨false :: suf, by simpa [List.append_assoc] using h⟩
      have hnqR : ¬ ∃ suf, q = pref ++ [true] ++ suf := by
        rintro ⟨suf, h⟩; exact hq ⟨true :: suf, by simpa [List.append_assoc] using h⟩
      simp only [st3, updateMemo, hne, ↓reduceIte]; rw [hpres2 q hnqL, hpres1 q hnqR]

/-- Theorem 35: Schedule completeness — directional bottom-up schedules execute
    validly from `emptyMemo` and produce `canonicalSum` at the root. -/
theorem dirPostOrder_complete (rightFirst : Bool) (op : FloatAddOp) (arr : Nat → F64Bits)
    (w : NodePath → Nat) (lo n : Nat) :
    ∃ st', ScheduleExec op arr (canonicalTree lo n)
        (dirPostOrderAt rightFirst w [] (canonicalTree lo n)) emptyMemo st' ∧
      st' [] = some (canonicalSum op arr lo n) := by
  rcases dirPostOrderAt_complete rightFirst op arr w (canonicalTree lo n)
      (canonicalTree lo n) [] emptyMemo rfl with ⟨st', hx, hroot, _⟩
  exact ⟨st', hx, hroot⟩

/-- Theorem 36: Opposite execution orders (left-first vs right-first) with distinct
    worker assignments complete validly and produce identical `F64Bits`. -/
theorem leftFirst_vs_rightFirst_identical (op : FloatAddOp) (arr : Nat → F64Bits)
    (w1 w2 : NodePath → Nat) (lo n : Nat) :
    ∃ st1 st2,
      ScheduleExec op arr (canonicalTree lo n)
        (dirPostOrderAt false w1 [] (canonicalTree lo n)) emptyMemo st1 ∧
      ScheduleExec op arr (canonicalTree lo n)
        (dirPostOrderAt true w2 [] (canonicalTree lo n)) emptyMemo st2 ∧
      st1 [] = st2 [] ∧ st1 [] = some (canonicalSum op arr lo n) := by
  rcases dirPostOrder_complete false op arr w1 lo n with ⟨st1, hx1, hr1⟩
  rcases dirPostOrder_complete true op arr w2 lo n with ⟨st2, hx2, hr2⟩
  exact ⟨st1, st2, hx1, hx2, by rw [hr1, hr2], hr1⟩

/-! ## 7. Negative Controls: Why Naive Worker-Count Chunking Fails -/

def leftFoldSum (op : FloatAddOp) (xs : List F64Bits) : F64Bits :=
  xs.foldl op.oplus op.zeroBits

def naiveTwoWorkerSum (op : FloatAddOp) (xs : List F64Bits) (splitAt : Nat) : F64Bits :=
  op.oplus (leftFoldSum op (xs.take splitAt)) (leftFoldSum op (xs.drop splitAt))

def witnessList : List F64Bits := [2, 3, 1, 0]
def witnessArr (i : Nat) : F64Bits := witnessList.getD i 0

/-- Theorem 37 (Negative Control): Naive worker-count-dependent chunking is
    NON-DETERMINISTIC — 1-worker left-fold yields `1`, while 2-worker chunking yields `0`. -/
theorem naive_parallel_chunking_nondeterministic :
    leftFoldSum toyNonAssocOp witnessList ≠ naiveTwoWorkerSum toyNonAssocOp witnessList 1 := by
  decide

/-- Theorem 38 (Negative Control): Canonical balanced-tree sum differs from naive
    left-fold on `[2, 3, 1]`, proving canonical determinism does NOT rely on associativity. -/
theorem canonical_vs_leftFold_distinct :
    canonicalSum toyNonAssocOp (fun i => ([2, 3, 1] : List F64Bits).getD i 0) 0 3 ≠
      leftFoldSum toyNonAssocOp [2, 3, 1] := by
  rw [canonicalSum_split _ _ 0 3 (by omega), canonicalSum_split _ _ 1 2 (by omega)]
  unfold canonicalSum
  rw [canonicalTree_one, canonicalTree_one, canonicalTree_one]
  decide

/-- Theorem 39: On `witnessArr`, Stage 1 canonical tree summation with 1 core (`cutoff = 0`)
    and 4 cores (`cutoff = 2`) produces the exact same bit pattern. -/
theorem canonical_witness_1core_eq_4core :
    (depthCutoffPlan 0 (fun _ => 0) 0 (canonicalTree 0 4)).eval toyNonAssocOp witnessArr =
    (depthCutoffPlan 2 id 0 (canonicalTree 0 4)).eval toyNonAssocOp witnessArr :=
  depthCutoffPlan_cutoff_and_worker_indep toyNonAssocOp witnessArr 0 2 (fun _ => 0) id 0 4

/-! ## 8. End-to-End Array Master Determinism Theorem -/

/-- Theorem 40 (Master Soundness & Determinism Theorem):
    For ANY `FloatAddOp` (even non-associative / non-commutative), ANY `xs : Array F64Bits`,
    ANY valid parallel core partition `plan`, ANY depth-cutoff fork-join planner `(c, w)`,
    and ANY asynchronous worker schedule `sched` that completes the root, all parallel
    execution models produce the exact same 64-bit IEEE-754 bit pattern `canonicalArraySum op xs`. -/
theorem stage1_canonical_float_treesum_master_determinism
    (op : FloatAddOp) (xs : Array F64Bits)
    (plan : ExecPlan) (hplan : plan.validFor 0 xs.size)
    (cutoff : Nat) (workerOf : Nat → Nat)
    (sched : List (Nat × NodePath)) (st' : MemoState) (v : F64Bits)
    (hsched : ScheduleExec op (fun i => xs.getD i op.zeroBits)
                (canonicalTree 0 xs.size) sched emptyMemo st')
    (hroot : st' [] = some v) :
    plan.eval op (fun i => xs.getD i op.zeroBits) = canonicalArraySum op xs ∧
    (depthCutoffPlan cutoff workerOf 0 (canonicalTree 0 xs.size)).eval
        op (fun i => xs.getD i op.zeroBits) = canonicalArraySum op xs ∧
    v = canonicalArraySum op xs := by
  refine ⟨?_, ?_, ?_⟩
  · rw [execPlan_eval_eq_evalTree, hplan]; rfl
  · exact depthCutoffPlan_sound op (fun i => xs.getD i op.zeroBits) cutoff workerOf 0 xs.size
  · exact scheduleExec_root_eq_evalTree op (fun i => xs.getD i op.zeroBits)
      (canonicalTree 0 xs.size) hsched hroot

end ZedVerify.Stage1DeterministicFloatTreeSumSound
