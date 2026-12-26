/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Linear O(n) `else if` Chain Asymmetric-Branch & Redundant Block-Return Lint Soundness
  (CLAUDE_AUDIT S83)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ElseIfChainLinearLintSound.lean
  Mirrors:
    - zed/selfhost/syntax/warn_block_return.zed
        (`IfBranchShape`, `skip_if_tree_if_incompat`, `collect_asymmetric_if_branches`,
         `scan_redundant_block_returns`)
    - zed/selfhost/stage1_driver/tests/audit_claude_s83_s89_codex_q3_rtg_tests.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`) covering:
    Part 0 — Core Strong Induction & List Helpers (Pure `Init`)
    Part 1 — AST Arena Model, Form-2 Branch Shapes & `BranchCompat` Commutative Monoid
    Part 2 — Fuel-Bounded Recursive `if`-Tree Traversal, Fuel Independence & Structural Bounds
    Part 3 — Well-Formed `else if` Chain Forest Invariant (`WfElseIfArena`)
    Part 4 — Top-Level `if` Detection, Exact-Once Visit Guarantee & O(n) Complexity Bound
    Part 5 — Exact Skip-Set & Warning-Set Equivalence (Linear O(n) vs Quadratic O(n^2))
    Part 6 — Imperative Worklist State Machine Equivalence (`warn_block_return.zed`)
    Part 7 — Concrete Negative-Control Refutation Theorems (5 Buggy Variants Refuted)
    Part 8 — Executable Kernel-Checked `rfl` / `decide` Witnesses
-/

namespace ElseIfChainLinearLintSound

/-! ============================================================================
    PART 0 — CORE INDUCTION & LIST HELPERS (PURE `Init`)
    ============================================================================ -/

private theorem strongNat {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n := by
  have aux : ∀ k n, n < k → P n := by
    intro k
    induction k with
    | zero => intro n h; omega
    | succ k ih =>
      intro n h
      exact step n (fun m hm => ih m (by omega))
  intro n
  exact aux (n + 1) n (Nat.lt_succ_self n)

private theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      exact h.1 (List.mem_filter.mp hm).1
    · exact ih h.2

private theorem count_eq_zero_of_not_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (h : a ∉ l) : l.count a = 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.count_cons]
    have hne : (b == a) = false := beq_false_of_ne (Ne.symm h.1)
    simp [hne, ih h.2]

private theorem count_eq_one_of_nodup_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (hnd : l.Nodup) (hm : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => simp at hm
  | cons b t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hm
    simp only [List.count_cons]
    rcases hm with rfl | ht
    · simp [count_eq_zero_of_not_mem hnd.1]
    · have hne : (b == a) = false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ ht))
      simp [hne, ih hnd.2 ht]

/-! ============================================================================
    PART 1 — AST ARENA MODEL, FORM-2 BRANCH SHAPES & `BranchCompat` MONOID
    ============================================================================ -/

/-- Form-2 exposed field-shape summary of an `if` branch (mirrors `IfBranchShape`). -/
inductive IfBranchShape where
  | incompat
  | fields (fs : List Nat)
  deriving DecidableEq, Repr

/-- Expression node classification relevant to `W_REDUNDANT_BLOCK_RETURN` and `if`-chain analysis. -/
inductive ExprNode where
  | ifNode (thenBr : Nat) (elseBr : Option Nat)
  | blockNode (shape : IfBranchShape) (isRedundantReturn : Bool)
  | otherNode
  deriving DecidableEq, Repr

/-- Flat AST arena indexed by `Nat < arena.length`. -/
abbrev Arena := List ExprNode

/-- Total lookup into `Arena`, defaulting out-of-bounds indices to `.otherNode`. -/
def arenaGet (a : Arena) (nid : Nat) : ExprNode :=
  a.getD nid .otherNode

/-- Predicate: `nid` is an `#if` expression node in `a`. -/
def isIfNode (a : Arena) (nid : Nat) : Bool :=
  match arenaGet a nid with
  | .ifNode _ _ => true
  | _ => false

/-- Predicate: `nid` is a `#block` expression node eligible for `W_REDUNDANT_BLOCK_RETURN`. -/
def isRedundantBlock (a : Arena) (nid : Nat) : Bool :=
  match arenaGet a nid with
  | .blockNode _ true => true
  | _ => false

/-- Algebraic compatibility summary of a subtree of `if` branches. -/
inductive BranchCompat where
  | empty
  | uniform (fs : List Nat)
  | incompat
  deriving DecidableEq, Repr

/-- Associative, commutative merge of two branch compatibility summaries. -/
def BranchCompat.merge : BranchCompat → BranchCompat → BranchCompat
  | .incompat, _ => .incompat
  | _, .incompat => .incompat
  | .empty, y => y
  | x, .empty => x
  | .uniform fs1, .uniform fs2 => if fs1 == fs2 then .uniform fs1 else .incompat

/-- Compatibility summary of a single `IfBranchShape`. -/
def BranchCompat.ofShape : IfBranchShape → BranchCompat
  | .incompat => .incompat
  | .fields fs => .uniform fs

/-- True iff the subtree is uniformly Form-2 compatible across all branches. -/
def BranchCompat.isUniform : BranchCompat → Bool
  | .uniform _ => true
  | _ => false

theorem BranchCompat.merge_empty_left (x : BranchCompat) :
    BranchCompat.merge .empty x = x := by
  cases x <;> rfl

theorem BranchCompat.merge_empty_right (x : BranchCompat) :
    BranchCompat.merge x .empty = x := by
  cases x <;> rfl

theorem BranchCompat.merge_incompat_left (x : BranchCompat) :
    BranchCompat.merge .incompat x = .incompat := by
  cases x <;> rfl

theorem BranchCompat.merge_incompat_right (x : BranchCompat) :
    BranchCompat.merge x .incompat = .incompat := by
  cases x <;> rfl

theorem BranchCompat.merge_comm (x y : BranchCompat) :
    BranchCompat.merge x y = BranchCompat.merge y x := by
  cases x with
  | empty => cases y <;> rfl
  | incompat => cases y <;> rfl
  | uniform fs1 =>
    cases y with
    | empty => rfl
    | incompat => rfl
    | uniform fs2 =>
      simp only [BranchCompat.merge]
      by_cases h : fs1 = fs2
      · subst h; simp
      · have h1 : (fs1 == fs2) = false := beq_false_of_ne h
        have h2 : (fs2 == fs1) = false := beq_false_of_ne (Ne.symm h)
        simp [h1, h2]

theorem BranchCompat.merge_assoc (x y z : BranchCompat) :
    BranchCompat.merge (BranchCompat.merge x y) z =
    BranchCompat.merge x (BranchCompat.merge y z) := by
  cases x with
  | empty => simp [BranchCompat.merge_empty_left]
  | incompat => simp [BranchCompat.merge_incompat_left]
  | uniform fs1 =>
    cases y with
    | empty => simp [BranchCompat.merge_empty_left, BranchCompat.merge_empty_right]
    | incompat => simp [BranchCompat.merge_incompat_left, BranchCompat.merge_incompat_right]
    | uniform fs2 =>
      cases z with
      | empty => simp [BranchCompat.merge_empty_right]
      | incompat => simp [BranchCompat.merge_incompat_right]
      | uniform fs3 =>
        simp only [BranchCompat.merge]
        by_cases h12 : fs1 = fs2
        · subst h12
          by_cases h23 : fs1 = fs3
          · subst h23; simp
          · simp [beq_false_of_ne h23]
        · by_cases h23 : fs2 = fs3
          · subst h23; simp [beq_false_of_ne h12]
          · simp [beq_false_of_ne h12, beq_false_of_ne h23]

theorem BranchCompat.merge_eq_uniform_iff {x y : BranchCompat} {fs : List Nat}
    (hx : x ≠ .empty) (hy : y ≠ .empty) :
    BranchCompat.merge x y = .uniform fs ↔ x = .uniform fs ∧ y = .uniform fs := by
  cases x with
  | empty => exact absurd rfl hx
  | incompat => simp [BranchCompat.merge]
  | uniform fs1 =>
    cases y with
    | empty => exact absurd rfl hy
    | incompat => simp [BranchCompat.merge]
    | uniform fs2 =>
      simp only [BranchCompat.merge]
      by_cases h : fs1 = fs2
      · subst h; simp
      · have hf : (fs1 == fs2) = false := beq_false_of_ne h
        simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro h1 h2
        have h1' : fs1 = fs := BranchCompat.uniform.inj h1
        have h2' : fs2 = fs := BranchCompat.uniform.inj h2
        exact h (h1'.trans h2'.symm)

theorem BranchCompat.merge_uniform_left {x y : BranchCompat} {fs : List Nat}
    (hx : x ≠ .empty) (hy : y ≠ .empty) (h : BranchCompat.merge x y = .uniform fs) :
    x = .uniform fs :=
  ((BranchCompat.merge_eq_uniform_iff hx hy).mp h).1

theorem BranchCompat.merge_uniform_right {x y : BranchCompat} {fs : List Nat}
    (hx : x ≠ .empty) (hy : y ≠ .empty) (h : BranchCompat.merge x y = .uniform fs) :
    y = .uniform fs :=
  ((BranchCompat.merge_eq_uniform_iff hx hy).mp h).2

/-! ============================================================================
    PART 2 — RECURSIVE `if`-TREE TRAVERSAL, FUEL INDEPENDENCE & STRUCTURAL BOUNDS
    ============================================================================ -/

/-- Exact list of expression IDs visited when walking an `if` tree rooted at `nid`. -/
def treeVisited (a : Arena) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, nid =>
    match arenaGet a nid with
    | .ifNode t none => nid :: treeVisited a fuel t
    | .ifNode t (some e) => nid :: (treeVisited a fuel t ++ treeVisited a fuel e)
    | .blockNode _ _ => [nid]
    | .otherNode => [nid]

/-- List of `#block` leaf expression IDs in the `if` tree rooted at `nid`. -/
def treeLeaves (a : Arena) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, nid =>
    match arenaGet a nid with
    | .ifNode t none => treeLeaves a fuel t
    | .ifNode t (some e) => treeLeaves a fuel t ++ treeLeaves a fuel e
    | .blockNode _ _ => [nid]
    | .otherNode => []

/-- Form-2 branch compatibility summary of the `if` tree rooted at `nid`. -/
def treeCompat (a : Arena) : Nat → Nat → BranchCompat
  | 0, _ => .incompat
  | fuel + 1, nid =>
    match arenaGet a nid with
    | .ifNode _ none => .incompat
    | .ifNode t (some e) => BranchCompat.merge (treeCompat a fuel t) (treeCompat a fuel e)
    | .blockNode shape _ => BranchCompat.ofShape shape
    | .otherNode => .incompat

/-- Leaves to add to the asymmetric-branch skip set for an `if` tree rooted at `nid`. -/
def treeSkipLeaves (a : Arena) (fuel : Nat) (nid : Nat) : List Nat :=
  if (treeCompat a fuel nid).isUniform then [] else treeLeaves a fuel nid

/-- Bottom-up acyclicity of `if` child pointers in `a` (standard arena allocation order). -/
def AcyclicArena (a : Arena) : Prop :=
  ∀ i t oe, i < a.length → arenaGet a i = .ifNode t oe →
    t < i ∧ (∀ e, oe = some e → e < i)

theorem treeCompat_ne_empty (a : Arena) :
    ∀ fuel nid, treeCompat a fuel nid ≠ .empty
  | 0, _ => by simp [treeCompat]
  | fuel + 1, nid => by
    simp only [treeCompat]
    cases h : arenaGet a nid with
    | ifNode t oe =>
      cases oe with
      | none => simp
      | some e =>
        have ht := treeCompat_ne_empty a fuel t
        have he := treeCompat_ne_empty a fuel e
        cases hct : treeCompat a fuel t <;> cases hce : treeCompat a fuel e <;>
          simp_all [BranchCompat.merge]
        split <;> simp
    | blockNode shape _ =>
      cases shape <;> simp [BranchCompat.ofShape]
    | otherNode => simp

theorem treeVisited_self (a : Arena) (fuel : Nat) (nid : Nat) :
    nid ∈ treeVisited a (fuel + 1) nid := by
  simp only [treeVisited]
  cases arenaGet a nid with
  | ifNode t oe => cases oe <;> simp
  | blockNode _ _ => simp
  | otherNode => simp

theorem treeLeaves_subset_visited (a : Arena) :
    ∀ fuel nid x, x ∈ treeLeaves a fuel nid → x ∈ treeVisited a fuel nid
  | 0, _, _, hx => by simp [treeLeaves] at hx
  | fuel + 1, nid, x, hx => by
    simp only [treeLeaves, treeVisited] at hx ⊢
    cases h : arenaGet a nid with
    | ifNode t oe =>
      rw [h] at hx
      cases oe with
      | none =>
        exact List.mem_cons_of_mem nid (treeLeaves_subset_visited a fuel t x hx)
      | some e =>
        simp only [List.mem_append] at hx
        rcases hx with ht | he
        · exact List.mem_cons_of_mem nid
            (List.mem_append_left _ (treeLeaves_subset_visited a fuel t x ht))
        · exact List.mem_cons_of_mem nid
            (List.mem_append_right _ (treeLeaves_subset_visited a fuel e x he))
    | blockNode _ _ =>
      rw [h] at hx; exact hx
    | otherNode =>
      rw [h] at hx; simp at hx

theorem treeVisited_le_root {a : Arena} (hAc : AcyclicArena a) :
    ∀ fuel nid, nid < a.length → ∀ x ∈ treeVisited a fuel nid, x ≤ nid
  | 0, _, _, _, hx => by simp [treeVisited] at hx
  | fuel + 1, nid, hnid, x, hx => by
    simp only [treeVisited] at hx
    cases h : arenaGet a nid with
    | ifNode t oe =>
      rw [h] at hx
      have ⟨htlt, helt⟩ := hAc nid t oe hnid h
      cases oe with
      | none =>
        simp only [List.mem_cons] at hx
        rcases hx with rfl | ht
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt
            (treeVisited_le_root hAc fuel t (Nat.lt_trans htlt hnid) x ht) htlt)
      | some e =>
        have hilt := helt e rfl
        simp only [List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | ht | he
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt
            (treeVisited_le_root hAc fuel t (Nat.lt_trans htlt hnid) x ht) htlt)
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt
            (treeVisited_le_root hAc fuel e (Nat.lt_trans hilt hnid) x he) hilt)
    | blockNode _ _ =>
      rw [h] at hx; simp only [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _
    | otherNode =>
      rw [h] at hx; simp only [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _

theorem treeVisited_fuel_indep {a : Arena} (hAc : AcyclicArena a) :
    ∀ nid : Nat, nid < a.length → ∀ f1 f2, nid < f1 → nid < f2 →
      treeVisited a f1 nid = treeVisited a f2 nid := by
  apply strongNat
  intro nid ih hnid f1 f2 hf1 hf2
  cases f1 with
  | zero => omega
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [treeVisited]
      cases h : arenaGet a nid with
      | ifNode t oe =>
        have ⟨htlt, helt⟩ := hAc nid t oe hnid h
        have ht_eq := ih t htlt (Nat.lt_trans htlt hnid) f1' f2' (by omega) (by omega)
        cases oe with
        | none => simp [ht_eq]
        | some e =>
          have hilt := helt e rfl
          have he_eq := ih e hilt (Nat.lt_trans hilt hnid) f1' f2' (by omega) (by omega)
          simp [ht_eq, he_eq]
      | blockNode _ _ => rfl
      | otherNode => rfl

theorem treeLeaves_fuel_indep {a : Arena} (hAc : AcyclicArena a) :
    ∀ nid : Nat, nid < a.length → ∀ f1 f2, nid < f1 → nid < f2 →
      treeLeaves a f1 nid = treeLeaves a f2 nid := by
  apply strongNat
  intro nid ih hnid f1 f2 hf1 hf2
  cases f1 with
  | zero => omega
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [treeLeaves]
      cases h : arenaGet a nid with
      | ifNode t oe =>
        have ⟨htlt, helt⟩ := hAc nid t oe hnid h
        have ht_eq := ih t htlt (Nat.lt_trans htlt hnid) f1' f2' (by omega) (by omega)
        cases oe with
        | none => exact ht_eq
        | some e =>
          have hilt := helt e rfl
          have he_eq := ih e hilt (Nat.lt_trans hilt hnid) f1' f2' (by omega) (by omega)
          simp [ht_eq, he_eq]
      | blockNode _ _ => rfl
      | otherNode => rfl

theorem treeCompat_fuel_indep {a : Arena} (hAc : AcyclicArena a) :
    ∀ nid : Nat, nid < a.length → ∀ f1 f2, nid < f1 → nid < f2 →
      treeCompat a f1 nid = treeCompat a f2 nid := by
  apply strongNat
  intro nid ih hnid f1 f2 hf1 hf2
  cases f1 with
  | zero => omega
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      simp only [treeCompat]
      cases h : arenaGet a nid with
      | ifNode t oe =>
        have ⟨htlt, helt⟩ := hAc nid t oe hnid h
        cases oe with
        | none => rfl
        | some e =>
          have hilt := helt e rfl
          have ht_eq := ih t htlt (Nat.lt_trans htlt hnid) f1' f2' (by omega) (by omega)
          have he_eq := ih e hilt (Nat.lt_trans hilt hnid) f1' f2' (by omega) (by omega)
          simp [ht_eq, he_eq]
      | blockNode _ _ => rfl
      | otherNode => rfl

theorem treeSkipLeaves_fuel_indep {a : Arena} (hAc : AcyclicArena a) {nid f1 f2 : Nat}
    (hnid : nid < a.length) (hf1 : nid < f1) (hf2 : nid < f2) :
    treeSkipLeaves a f1 nid = treeSkipLeaves a f2 nid := by
  simp only [treeSkipLeaves, treeCompat_fuel_indep hAc nid hnid f1 f2 hf1 hf2,
    treeLeaves_fuel_indep hAc nid hnid f1 f2 hf1 hf2]

/-! ============================================================================
    PART 3 — WELL-FORMED `else if` CHAIN FOREST INVARIANT (`WfElseIfArena`)
    ============================================================================ -/

/-- No `if` node has another `if` node directly as its `then` branch (Zed wraps `then` in `#block`). -/
def ThenNotIf (a : Arena) : Prop :=
  ∀ i t oe, i < a.length → arenaGet a i = .ifNode t oe → isIfNode a t = false

/-- Forest property: every node has at most one `if`-parent edge in the arena. -/
def UniqueIfParent (a : Arena) : Prop :=
  (∀ i1 i2 t1 oe1 t2 oe2, i1 < a.length → i2 < a.length →
    arenaGet a i1 = .ifNode t1 oe1 → arenaGet a i2 = .ifNode t2 oe2 →
    t1 = t2 → i1 = i2) ∧
  (∀ i1 i2 t1 t2 e, i1 < a.length → i2 < a.length →
    arenaGet a i1 = .ifNode t1 (some e) → arenaGet a i2 = .ifNode t2 (some e) →
    i1 = i2) ∧
  (∀ i1 i2 t1 t2 oe2 e, i1 < a.length → i2 < a.length →
    arenaGet a i1 = .ifNode t1 (some e) → arenaGet a i2 = .ifNode t2 oe2 →
    e ≠ t2)

/-- Complete structural invariant of an `AstArena` produced by the Zed parser for `else if` chains. -/
structure WfElseIfArena (a : Arena) : Prop where
  acyclic : AcyclicArena a
  thenNotIf : ThenNotIf a
  uniqueParent : UniqueIfParent a

/-- For a non-`if` node `x`, `treeVisited a (f + 1) x = [x]`. -/
theorem treeVisited_non_if {a : Arena} {x : Nat} (hn : isIfNode a x = false) (f : Nat) :
    treeVisited a (f + 1) x = [x] := by
  simp only [treeVisited]
  cases h : arenaGet a x with
  | ifNode _ _ => simp [isIfNode, h] at hn
  | blockNode _ _ => rfl
  | otherNode => rfl

/-- Exact characterization of `treeVisited` on an `ifNode` under `ThenNotIf`:
    `thenBr` contributes only `[thenBr]`, and `elseBr` recurses along the `else if` chain. -/
theorem treeVisited_if_unfold {a : Arena} (hAc : AcyclicArena a) (hTn : ThenNotIf a)
    {nid t : Nat} {oe : Option Nat} (hnid : nid < a.length) (h : arenaGet a nid = .ifNode t oe) :
    treeVisited a a.length nid =
      match oe with
      | none => [nid, t]
      | some e => nid :: t :: treeVisited a a.length e := by
  have ⟨htlt, helt⟩ := hAc nid t oe hnid h
  have htn := hTn nid t oe hnid h
  have hlen : a.length = (a.length - 1) + 1 := by omega
  have htf : a.length - 1 = (a.length - 2) + 1 := by omega
  have h1 : treeVisited a a.length nid = treeVisited a ((a.length - 1) + 1) nid := by
    rw [← hlen]
  rw [h1]
  simp only [treeVisited, h]
  have htv : treeVisited a (a.length - 1) t = [t] := by
    rw [htf, treeVisited_non_if htn]
  cases oe with
  | none =>
    simp [htv]
  | some e =>
    have hilt : e < nid := helt e rfl
    have he_indep := treeVisited_fuel_indep hAc e (Nat.lt_trans hilt hnid) (a.length - 1) a.length
      (by omega) (by omega)
    simp [htv, he_indep]

/-- Every non-root node `x ∈ treeVisited a a.length r` has an `ifNode` parent inside `treeVisited a a.length r`. -/
theorem treeVisited_nonroot_has_parent {a : Arena} (hwf : WfElseIfArena a) :
    ∀ r : Nat, r < a.length → ∀ x, x ∈ treeVisited a a.length r → x ≠ r →
      ∃ p t oe, p < a.length ∧ p ∈ treeVisited a a.length r ∧
        arenaGet a p = .ifNode t oe ∧ (x = t ∨ oe = some x) := by
  apply strongNat
  intro r ih hr x hx hxr
  cases hrn : arenaGet a r with
  | ifNode tr oer =>
    have ⟨_, her⟩ := hwf.acyclic r tr oer hr hrn
    have hr_self : r ∈ treeVisited a a.length r := by
      have hlen : a.length = (a.length - 1) + 1 := by omega
      rw [hlen]; exact treeVisited_self a (a.length - 1) r
    rw [treeVisited_if_unfold hwf.acyclic hwf.thenNotIf hr hrn] at hx
    cases oer with
    | none =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hxt
      · exact absurd rfl hxr
      · exact ⟨r, tr, none, hr, hr_self, hrn, Or.inl hxt⟩
    | some er =>
      have herlt := her er rfl
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxt | hx_er
      · exact absurd rfl hxr
      · exact ⟨r, tr, some er, hr, hr_self, hrn, Or.inl hxt⟩
      · by_cases hxer : x = er
        · subst hxer
          exact ⟨r, tr, some x, hr, hr_self, hrn, Or.inr rfl⟩
        · obtain ⟨p, tp, oep, hp, hpv, hpn, hpx⟩ :=
            ih er herlt (Nat.lt_trans herlt hr) x hx_er hxer
          refine ⟨p, tp, oep, hp, ?_, hpn, hpx⟩
          rw [treeVisited_if_unfold hwf.acyclic hwf.thenNotIf hr hrn]
          exact List.mem_cons_of_mem r (List.mem_cons_of_mem tr hpv)
  | blockNode _ _ =>
    have hlen : a.length = (a.length - 1) + 1 := by omega
    rw [hlen, treeVisited_non_if (by simp [isIfNode, hrn])] at hx
    simp only [List.mem_singleton] at hx
    exact absurd hx hxr
  | otherNode =>
    have hlen : a.length = (a.length - 1) + 1 := by omega
    rw [hlen, treeVisited_non_if (by simp [isIfNode, hrn])] at hx
    simp only [List.mem_singleton] at hx
    exact absurd hx hxr

/-- Single-chain `Nodup`: walking a single `if` tree visits no node twice. -/
theorem treeVisited_nodup {a : Arena} (hwf : WfElseIfArena a) :
    ∀ nid : Nat, nid < a.length → (treeVisited a a.length nid).Nodup := by
  apply strongNat
  intro nid ih hnid
  cases h : arenaGet a nid with
  | ifNode t oe =>
    have ⟨htlt, helt⟩ := hwf.acyclic nid t oe hnid h
    rw [treeVisited_if_unfold hwf.acyclic hwf.thenNotIf hnid h]
    cases oe with
    | none =>
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      omega
    | some e =>
      have hilt := helt e rfl
      have he_nd := ih e hilt (Nat.lt_trans hilt hnid)
      have h_id_ne_t : nid ≠ t := by omega
      have h_id_notin_e : nid ∉ treeVisited a a.length e := by
        intro hmem
        have hle := treeVisited_le_root hwf.acyclic a.length e (Nat.lt_trans hilt hnid) nid hmem
        omega
      have h_t_notin_e : t ∉ treeVisited a a.length e := by
        intro hmem
        by_cases het : e = t
        · exact hwf.uniqueParent.2.2 nid nid t t (some e) e hnid hnid h h het
        · obtain ⟨p, tp, oep, hp, hpv, hpn, hpt⟩ :=
            treeVisited_nonroot_has_parent hwf e (Nat.lt_trans hilt hnid) t hmem (Ne.symm het)
          have hp_lt_id : p < nid :=
            Nat.lt_of_le_of_lt (treeVisited_le_root hwf.acyclic a.length e
              (Nat.lt_trans hilt hnid) p hpv) hilt
          rcases hpt with rfl | hoep
          · have hp_eq := hwf.uniqueParent.1 p nid t oep t (some e) hp hnid hpn h rfl
            omega
          · exact hwf.uniqueParent.2.2 p nid tp t (some e) t hp hnid (by rwa [hoep] at hpn) h rfl
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨h_id_ne_t, h_id_notin_e⟩, h_t_notin_e, he_nd⟩
  | blockNode _ _ =>
    have hlen : a.length = (a.length - 1) + 1 := by omega
    rw [hlen, treeVisited_non_if (by simp [isIfNode, h])]
    simp
  | otherNode =>
    have hlen : a.length = (a.length - 1) + 1 := by omega
    rw [hlen, treeVisited_non_if (by simp [isIfNode, h])]
    simp

/-! ============================================================================
    PART 4 — TOP-LEVEL `if` DETECTION, EXACT-ONCE VISIT & O(n) COMPLEXITY BOUND
    ============================================================================ -/

/-- Set (list) of all expression IDs that appear as an `else_branch` child of some `#if` node
    (mirrors `else_children` in `collect_asymmetric_if_branches`). -/
def collectElseChildren (a : Arena) : List Nat :=
  (List.range a.length).filterMap fun i =>
    match arenaGet a i with
    | .ifNode _ (some e) => some e
    | _ => none

/-- True iff `nid` is a top-level `#if` node (an `#if` node that is NOT an `else` child of another `#if`). -/
def isTopLevelIf (a : Arena) (nid : Nat) : Bool :=
  isIfNode a nid && !(collectElseChildren a).contains nid

/-- Exact membership characterization of `collectElseChildren`. -/
theorem mem_collectElseChildren_iff (a : Arena) (e : Nat) :
    e ∈ collectElseChildren a ↔
      ∃ p t, p < a.length ∧ arenaGet a p = .ifNode t (some e) := by
  simp only [collectElseChildren, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨p, hp, hmatch⟩
    cases h : arenaGet a p with
    | ifNode t oe =>
      rw [h] at hmatch
      cases oe with
      | none => simp at hmatch
      | some e' =>
        simp only [Option.some.injEq] at hmatch
        subst hmatch
        exact ⟨p, t, hp, h⟩
    | blockNode _ _ => rw [h] at hmatch; simp at hmatch
    | otherNode => rw [h] at hmatch; simp at hmatch
  · rintro ⟨p, t, hp, h⟩
    exact ⟨p, hp, by simp [h]⟩

/-- Linear S83 visit trace: starts `treeVisited` ONLY at top-level `#if` nodes. -/
def linearVisited (a : Arena) : List Nat :=
  ((List.range a.length).filter (isTopLevelIf a)).flatMap (treeVisited a a.length)

/-- Quadratic pre-S83 visit trace: starts `treeVisited` at EVERY `#if` node. -/
def quadVisited (a : Arena) : List Nat :=
  ((List.range a.length).filter (isIfNode a)).flatMap (treeVisited a a.length)

/-- Linear S83 asymmetric-branch skip list (mirrors `collect_asymmetric_if_branches`). -/
def collectSkipLinear (a : Arena) : List Nat :=
  ((List.range a.length).filter (isTopLevelIf a)).flatMap (treeSkipLeaves a a.length)

/-- Quadratic pre-S83 asymmetric-branch skip list (starts at every `#if` node). -/
def collectSkipQuad (a : Arena) : List Nat :=
  ((List.range a.length).filter (isIfNode a)).flatMap (treeSkipLeaves a a.length)

/-- Linear S83 `W_REDUNDANT_BLOCK_RETURN` warning list (mirrors `scan_redundant_block_returns`). -/
def lintWarningsLinear (a : Arena) : List Nat :=
  let skip := collectSkipLinear a
  (List.range a.length).filter fun nid => isRedundantBlock a nid && !skip.contains nid

/-- Quadratic pre-S83 `W_REDUNDANT_BLOCK_RETURN` warning list. -/
def lintWarningsQuad (a : Arena) : List Nat :=
  let skip := collectSkipQuad a
  (List.range a.length).filter fun nid => isRedundantBlock a nid && !skip.contains nid

/-- Every `#if` node in a well-formed arena belongs to the `treeVisited` set of some top-level `#if` node. -/
theorem exists_topLevelIf_ancestor {a : Arena} (hwf : WfElseIfArena a) :
    ∀ d i, i < a.length → a.length - i ≤ d → isIfNode a i = true →
      ∃ r, r < a.length ∧ isTopLevelIf a r = true ∧ i ∈ treeVisited a a.length r := by
  intro d
  induction d with
  | zero =>
    intro i hi hle _
    omega
  | succ d ih =>
    intro i hi hle hif
    by_cases htop : isTopLevelIf a i = true
    · refine ⟨i, hi, htop, ?_⟩
      have hlen : a.length = (a.length - 1) + 1 := by omega
      rw [hlen]
      exact treeVisited_self a (a.length - 1) i
    · have hmem_ec : i ∈ collectElseChildren a := by
        by_cases hm : i ∈ collectElseChildren a
        · exact hm
        · exfalso
          exact htop (by simp [isTopLevelIf, hif, hm])
      obtain ⟨p, tp, hp, hpn⟩ := (mem_collectElseChildren_iff a i).mp hmem_ec
      have ⟨_, helt⟩ := hwf.acyclic p tp (some i) hp hpn
      have hilt : i < p := helt i rfl
      have hp_if : isIfNode a p = true := by simp [isIfNode, hpn]
      obtain ⟨r, hr, hrtop, hpv⟩ := ih p hp (by omega) hp_if
      refine ⟨r, hr, hrtop, ?_⟩
      have trans_else : ∀ u : Nat, u < a.length → p ∈ treeVisited a a.length u →
          i ∈ treeVisited a a.length u := by
        apply strongNat
        intro u ihu hu hpu
        by_cases hup : u = p
        · subst hup
          rw [treeVisited_if_unfold hwf.acyclic hwf.thenNotIf hu hpn]
          have hlen : a.length = (a.length - 1) + 1 := by omega
          exact List.mem_cons_of_mem u (List.mem_cons_of_mem tp (by
            rw [hlen]; exact treeVisited_self a (a.length - 1) i))
        · cases hun : arenaGet a u with
          | ifNode tu oeu =>
            have ⟨_, heu⟩ := hwf.acyclic u tu oeu hu hun
            rw [treeVisited_if_unfold hwf.acyclic hwf.thenNotIf hu hun] at hpu ⊢
            cases oeu with
            | none =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpu
              rcases hpu with rfl | hptu
              · exact absurd rfl hup
              · have htn := hwf.thenNotIf u tu none hu hun
                rw [← hptu, hp_if] at htn
                exact Bool.noConfusion htn
            | some eu =>
              simp only [List.mem_cons] at hpu
              rcases hpu with rfl | hptu | hpeu
              · exact absurd rfl hup
              · have htn := hwf.thenNotIf u tu (some eu) hu hun
                rw [← hptu, hp_if] at htn
                exact Bool.noConfusion htn
              · have heult := heu eu rfl
                exact List.mem_cons_of_mem u (List.mem_cons_of_mem tu
                  (ihu eu heult (Nat.lt_trans heult hu) hpeu))
          | blockNode _ _ =>
            have hlen : a.length = (a.length - 1) + 1 := by omega
            rw [hlen, treeVisited_non_if (by simp [isIfNode, hun])] at hpu
            simp only [List.mem_singleton] at hpu
            exact absurd hpu.symm hup
          | otherNode =>
            have hlen : a.length = (a.length - 1) + 1 := by omega
            rw [hlen, treeVisited_non_if (by simp [isIfNode, hun])] at hpu
            simp only [List.mem_singleton] at hpu
            exact absurd hpu.symm hup
      exact trans_else r hr hpv

/-- Distinct top-level `#if` nodes have completely disjoint `treeVisited` sets. -/
theorem disjoint_topLevelIf_visited {a : Arena} (hwf : WfElseIfArena a)
    {r1 r2 : Nat} (hr1 : r1 < a.length) (hr2 : r2 < a.length)
    (htop1 : isTopLevelIf a r1 = true) (htop2 : isTopLevelIf a r2 = true) (hne : r1 ≠ r2) :
    ∀ x, x ∈ treeVisited a a.length r1 → x ∉ treeVisited a a.length r2 := by
  have not_top_nonroot : ∀ r u, r < a.length → u < a.length → isTopLevelIf a u = true →
      u ∈ treeVisited a a.length r → u = r := by
    intro r u hr _ hutop hur
    by_cases hEq : u = r
    · exact hEq
    · obtain ⟨p, tp, oep, hp, _, hpn, hup⟩ := treeVisited_nonroot_has_parent hwf r hr u hur hEq
      have hu_if : isIfNode a u = true := by
        simp only [isTopLevelIf, Bool.and_eq_true] at hutop; exact hutop.1
      rcases hup with rfl | hoep
      · have htn := hwf.thenNotIf p u oep hp hpn
        simp [hu_if] at htn
      · exfalso
        have hmem_ec : u ∈ collectElseChildren a :=
          (mem_collectElseChildren_iff a u).mpr ⟨p, tp, hp, by rwa [hoep] at hpn⟩
        simp [isTopLevelIf] at hutop
        exact hutop.2 hmem_ec
  have upward : ∀ d y, y < a.length → a.length - y ≤ d →
      y ∈ treeVisited a a.length r1 → y ∈ treeVisited a a.length r2 → False := by
    intro d
    induction d with
    | zero => intro y hy hle _ _; omega
    | succ d ihd =>
      intro y hy hle hy1 hy2
      have hyr1 : y ≠ r1 := by
        intro h; subst h
        exact hne (not_top_nonroot r2 y hr2 hr1 htop1 hy2)
      have hyr2 : y ≠ r2 := by
        intro h; subst h
        exact hne (not_top_nonroot r1 y hr1 hr2 htop2 hy1).symm
      obtain ⟨q1, u1, o1, hq1, hq1v, hq1n, hyq1⟩ :=
        treeVisited_nonroot_has_parent hwf r1 hr1 y hy1 hyr1
      obtain ⟨q2, u2, o2, hq2, hq2v, hq2n, hyq2⟩ :=
        treeVisited_nonroot_has_parent hwf r2 hr2 y hy2 hyr2
      have hq_eq : q1 = q2 := by
        rcases hyq1 with rfl | ho1 <;> rcases hyq2 with rfl | ho2
        · exact hwf.uniqueParent.1 q1 q2 y o1 y o2 hq1 hq2 hq1n hq2n rfl
        · exact absurd rfl (hwf.uniqueParent.2.2 q2 q1 u2 y o1 y hq2 hq1 (by rwa [ho2] at hq2n) hq1n)
        · exact absurd rfl (hwf.uniqueParent.2.2 q1 q2 u1 y o2 y hq1 hq2 (by rwa [ho1] at hq1n) hq2n)
        · exact hwf.uniqueParent.2.1 q1 q2 u1 u2 y hq1 hq2
            (by rwa [ho1] at hq1n) (by rwa [ho2] at hq2n)
      have ⟨htlt, helt⟩ := hwf.acyclic q1 u1 o1 hq1 hq1n
      have hy_lt_q1 : y < q1 := by
        rcases hyq1 with rfl | ho1
        · exact htlt
        · exact helt y ho1
      subst hq_eq
      exact ihd q1 hq1 (by omega) hq1v hq2v
  intro x hx1 hx2
  have hx_lt : x < a.length :=
    Nat.lt_of_le_of_lt (treeVisited_le_root hwf.acyclic a.length r1 hr1 x hx1) hr1
  exact upward (a.length - x) x hx_lt (Nat.le_refl _) hx1 hx2

/-- Helper: `flatMap` over a `Nodup` list of pairwise-disjoint `Nodup` lists is `Nodup`. -/
theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.nodup_append]
    rw [List.nodup_cons] at hl
    refine ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne)
    · intro z hza w hwt heq
      subst heq
      rw [List.mem_flatMap] at hwt
      obtain ⟨b, hbt, hzb⟩ := hwt
      have hab : a ≠ b := fun h => hl.1 (h ▸ hbt)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbt) hab z hza hzb

/-- MAIN COMPLEXITY THEOREM 1 (No-Duplicate Visits):
    In any well-formed `else if` arena, the linear S83 pass visits no node more than once. -/
theorem linearVisited_nodup {a : Arena} (hwf : WfElseIfArena a) :
    (linearVisited a).Nodup := by
  unfold linearVisited
  apply nodup_flatMap
  · exact nodup_filter _ List.nodup_range
  · intro r hr
    rw [List.mem_filter, List.mem_range] at hr
    exact treeVisited_nodup hwf r hr.1
  · intro r1 hr1 r2 hr2 hne
    rw [List.mem_filter, List.mem_range] at hr1 hr2
    exact disjoint_topLevelIf_visited hwf hr1.1 hr2.1 hr1.2 hr2.2 hne

/-- MAIN COMPLEXITY THEOREM 2 (Exact-Once Coverage of Every `if` Node):
    Every `#if` node `i < a.length` is visited EXACTLY ONCE by `linearVisited a`. -/
theorem linearVisited_count_if_eq_one {a : Arena} (hwf : WfElseIfArena a)
    {i : Nat} (hi : i < a.length) (hif : isIfNode a i = true) :
    (linearVisited a).count i = 1 := by
  have hmem : i ∈ linearVisited a := by
    obtain ⟨r, hr, htop, hiv⟩ := exists_topLevelIf_ancestor hwf (a.length - i) i hi (Nat.le_refl _) hif
    unfold linearVisited
    rw [List.mem_flatMap]
    exact ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr hr, htop⟩, hiv⟩
  exact count_eq_one_of_nodup_mem (linearVisited_nodup hwf) hmem

/-- Helper: a `Nodup` list whose elements are all in `l2` has length `≤ l2.length`. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have herase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- MAIN COMPLEXITY THEOREM 3 (Strict Linear O(n) Bound):
    The total number of node visits performed by the S83 linear pass is at most `a.length`. -/
theorem linearVisited_length_le_arena {a : Arena} (hwf : WfElseIfArena a) :
    (linearVisited a).length ≤ a.length := by
  have hsub : ∀ x ∈ linearVisited a, x ∈ List.range a.length := by
    intro x hx
    unfold linearVisited at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨r, hr, hxv⟩ := hx
    rw [List.mem_filter, List.mem_range] at hr
    rw [List.mem_range]
    exact Nat.lt_of_le_of_lt (treeVisited_le_root hwf.acyclic a.length r hr.1 x hxv) hr.1
  have hle := length_le_of_nodup_subset (linearVisited_nodup hwf) hsub
  simpa [List.length_range] using hle

/-! ============================================================================
    PART 5 — EXACT SKIP-SET & WARNING-SET EQUIVALENCE (LINEAR vs QUADRATIC)
    ============================================================================ -/

/-- If a node `r` is uniformly Form-2 compatible with shape `fs`, then EVERY node
    in `treeVisited a a.length r` is ALSO uniformly Form-2 compatible with the same shape `fs`. -/
theorem subtree_compat_of_ancestor_compat {a : Arena} (hwf : WfElseIfArena a) :
    ∀ r : Nat, r < a.length → ∀ i fs, i ∈ treeVisited a a.length r →
      treeCompat a a.length r = .uniform fs →
      treeCompat a a.length i = .uniform fs := by
  apply strongNat
  intro r ih hr i fs hir hcr
  by_cases hir_eq : i = r
  · subst hir_eq; exact hcr
  · cases hrn : arenaGet a r with
    | ifNode tr oer =>
      have ⟨htr, her⟩ := hwf.acyclic r tr oer hr hrn
      have hlen : a.length = (a.length - 1) + 1 := by omega
      rw [hlen] at hcr
      simp only [treeCompat, hrn] at hcr
      cases oer with
      | none => simp at hcr
      | some er =>
        have herlt := her er rfl
        have ht_ne := treeCompat_ne_empty a (a.length - 1) tr
        have he_ne := treeCompat_ne_empty a (a.length - 1) er
        have hct_u := BranchCompat.merge_uniform_left ht_ne he_ne hcr
        have hce_u := BranchCompat.merge_uniform_right ht_ne he_ne hcr
        have hct_full : treeCompat a a.length tr = .uniform fs := by
          rw [← treeCompat_fuel_indep hwf.acyclic tr (Nat.lt_trans htr hr) (a.length - 1) a.length
            (by omega) (by omega)]
          exact hct_u
        have hce_full : treeCompat a a.length er = .uniform fs := by
          rw [← treeCompat_fuel_indep hwf.acyclic er (Nat.lt_trans herlt hr) (a.length - 1) a.length
            (by omega) (by omega)]
          exact hce_u
        rw [treeVisited_if_unfold hwf.acyclic hwf.thenNotIf hr hrn] at hir
        simp only [List.mem_cons] at hir
        rcases hir with rfl | rfl | hi_er
        · exact absurd rfl hir_eq
        · exact hct_full
        · exact ih er herlt (Nat.lt_trans herlt hr) i fs hi_er hce_full
    | blockNode _ _ =>
      have hlen : a.length = (a.length - 1) + 1 := by omega
      rw [hlen, treeVisited_non_if (by simp [isIfNode, hrn])] at hir
      simp only [List.mem_singleton] at hir
      exact absurd hir hir_eq
    | otherNode =>
      have hlen : a.length = (a.length - 1) + 1 := by omega
      rw [hlen, treeVisited_non_if (by simp [isIfNode, hrn])] at hir
      simp only [List.mem_singleton] at hir
      exact absurd hir hir_eq

/-- Every leaf in `treeLeaves a a.length i` for a descendant `i ∈ treeVisited a a.length r`
    is also a leaf in `treeLeaves a a.length r`. -/
theorem subtree_leaves_subset_ancestor {a : Arena} (hwf : WfElseIfArena a) :
    ∀ r : Nat, r < a.length → ∀ i, i ∈ treeVisited a a.length r →
      ∀ x, x ∈ treeLeaves a a.length i → x ∈ treeLeaves a a.length r := by
  apply strongNat
  intro r ih hr i hir x hxi
  by_cases hir_eq : i = r
  · subst hir_eq; exact hxi
  · cases hrn : arenaGet a r with
    | ifNode tr oer =>
      have ⟨htr, her⟩ := hwf.acyclic r tr oer hr hrn
      have hlen : a.length = (a.length - 1) + 1 := by omega
      rw [treeVisited_if_unfold hwf.acyclic hwf.thenNotIf hr hrn] at hir
      cases oer with
      | none =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hir
        rcases hir with rfl | hitr
        · exact absurd rfl hir_eq
        · rw [hlen]; simp only [treeLeaves, hrn]
          rw [treeLeaves_fuel_indep hwf.acyclic tr (Nat.lt_trans htr hr) (a.length - 1) a.length
            (by omega) (by omega), ← hitr]
          exact hxi
      | some er =>
        have herlt := her er rfl
        simp only [List.mem_cons] at hir
        rcases hir with rfl | hitr | hi_er
        · exact absurd rfl hir_eq
        · rw [hlen]; simp only [treeLeaves, hrn]
          apply List.mem_append_left
          rw [treeLeaves_fuel_indep hwf.acyclic tr (Nat.lt_trans htr hr) (a.length - 1) a.length
            (by omega) (by omega), ← hitr]
          exact hxi
        · rw [hlen]; simp only [treeLeaves, hrn]
          apply List.mem_append_right
          rw [treeLeaves_fuel_indep hwf.acyclic er (Nat.lt_trans herlt hr) (a.length - 1) a.length
            (by omega) (by omega)]
          exact ih er herlt (Nat.lt_trans herlt hr) i hi_er x hxi
    | blockNode _ _ =>
      have hlen : a.length = (a.length - 1) + 1 := by omega
      rw [hlen, treeVisited_non_if (by simp [isIfNode, hrn])] at hir
      simp only [List.mem_singleton] at hir
      exact absurd hir hir_eq
    | otherNode =>
      have hlen : a.length = (a.length - 1) + 1 := by omega
      rw [hlen, treeVisited_non_if (by simp [isIfNode, hrn])] at hir
      simp only [List.mem_singleton] at hir
      exact absurd hir hir_eq

/-- MAIN SOUNDNESS THEOREM 1 (Exact Skip-Set Equivalence):
    Starting `skip_if_tree_if_incompat` only at top-level `#if` nodes produces the EXACT same
    asymmetric-branch skip set as scanning every `#if` node quadratically. -/
theorem skipLinear_mem_iff_skipQuad_mem {a : Arena} (hwf : WfElseIfArena a) (x : Nat) :
    x ∈ collectSkipLinear a ↔ x ∈ collectSkipQuad a := by
  unfold collectSkipLinear collectSkipQuad
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨r, ⟨hr, htop⟩, hxs⟩
    have hif : isIfNode a r = true := by
      simp only [isTopLevelIf, Bool.and_eq_true] at htop; exact htop.1
    exact ⟨r, ⟨hr, hif⟩, hxs⟩
  · rintro ⟨i, ⟨hi, hif⟩, hxs⟩
    obtain ⟨r, hr, htop, hir⟩ :=
      exists_topLevelIf_ancestor hwf (a.length - i) i hi (Nat.le_refl _) hif
    refine ⟨r, ⟨hr, htop⟩, ?_⟩
    unfold treeSkipLeaves at hxs ⊢
    cases hci : treeCompat a a.length i with
    | uniform fsi =>
      simp [hci, BranchCompat.isUniform] at hxs
    | empty =>
      exact absurd hci (treeCompat_ne_empty a a.length i)
    | incompat =>
      simp only [hci, BranchCompat.isUniform, Bool.false_eq_true, ↓reduceIte] at hxs
      cases hcr : treeCompat a a.length r with
      | uniform fsr =>
        have hsub_u := subtree_compat_of_ancestor_compat hwf r hr i fsr hir hcr
        rw [hci] at hsub_u
        simp at hsub_u
      | empty =>
        exact absurd hcr (treeCompat_ne_empty a a.length r)
      | incompat =>
        simp only [BranchCompat.isUniform, Bool.false_eq_true, ↓reduceIte]
        exact subtree_leaves_subset_ancestor hwf r hr i hir x hxs

/-- MAIN SOUNDNESS THEOREM 2 (Exact Warning-Set Equality):
    The linear O(n) S83 lint pass emits the EXACT same `W_REDUNDANT_BLOCK_RETURN` warning list
    (element-for-element, in identical order) as quadratic scanning. -/
theorem lintWarningsLinear_eq_lintWarningsQuad {a : Arena} (hwf : WfElseIfArena a) :
    lintWarningsLinear a = lintWarningsQuad a := by
  simp only [lintWarningsLinear, lintWarningsQuad]
  have hpred : (fun nid => isRedundantBlock a nid && !(collectSkipLinear a).contains nid) =
      (fun nid => isRedundantBlock a nid && !(collectSkipQuad a).contains nid) := by
    funext nid
    have hiff := skipLinear_mem_iff_skipQuad_mem hwf nid
    by_cases hm : nid ∈ collectSkipLinear a
    · have hm2 : nid ∈ collectSkipQuad a := hiff.mp hm
      simp [hm, hm2]
    · have hm2 : nid ∉ collectSkipQuad a := fun h => hm (hiff.mpr h)
      simp [hm, hm2]
  rw [hpred]

/-- MAIN SOUNDNESS THEOREM 3 (No `E_BRANCH_SHAPE_MISMATCH` False Positives):
    If `lintWarningsLinear a` emits a warning on block `b`, then `b` is a redundant-return block
    and NO `#if` tree in `a` containing `b` as a leaf is asymmetric. -/
theorem lintWarningsLinear_sound_no_asymmetric_branch {a : Arena} (hwf : WfElseIfArena a)
    {b : Nat} (hb : b ∈ lintWarningsLinear a) :
    isRedundantBlock a b = true ∧
      ∀ r, r < a.length → isIfNode a r = true → b ∈ treeLeaves a a.length r →
        (treeCompat a a.length r).isUniform = true := by
  rw [lintWarningsLinear_eq_lintWarningsQuad hwf] at hb
  unfold lintWarningsQuad at hb
  rw [List.mem_filter] at hb
  have ⟨_, hcond⟩ := hb
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
  refine ⟨hcond.1, ?_⟩
  intro r hr hif hbl
  cases hu : (treeCompat a a.length r).isUniform with
  | true => rfl
  | false =>
    exfalso
    have hmem_skip : b ∈ collectSkipQuad a := by
      unfold collectSkipQuad
      rw [List.mem_flatMap]
      refine ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr hr, hif⟩, ?_⟩
      simp [treeSkipLeaves, hu, hbl]
    have hcont : (collectSkipQuad a).contains b = true := List.contains_iff_mem.mpr hmem_skip
    rw [hcont] at hcond
    exact Bool.noConfusion hcond.2

/-! ============================================================================
    PART 6 — IMPERATIVE WORKLIST EQUIVALENCE (`warn_block_return.zed`)
    ============================================================================ -/

/-- Exact imperative worklist state mirroring `skip_if_tree_if_incompat` in
    `zed/selfhost/syntax/warn_block_return.zed`. -/
structure WorkState where
  wl     : List Nat
  leaves : List Nat
  refFs  : Option (List Nat)
  ok     : Bool
  deriving DecidableEq, Repr

/-- Homomorphism mapping imperative `(ok, refFs)` state to `BranchCompat`. -/
def WorkState.toCompat (st : WorkState) : BranchCompat :=
  if !st.ok then .incompat
  else match st.refFs with
    | none => .empty
    | some fs => .uniform fs

/-- One step of the imperative worklist loop in `skip_if_tree_if_incompat`. -/
def stepWorklist (a : Arena) (st : WorkState) : WorkState :=
  match st.wl with
  | [] => st
  | cur :: rest =>
    match arenaGet a cur with
    | .ifNode t none =>
      { st with wl := t :: rest, ok := false }
    | .ifNode t (some e) =>
      { st with wl := t :: e :: rest }
    | .blockNode shape _ =>
      let leaves' := cur :: st.leaves
      if !st.ok then
        { st with wl := rest, leaves := leaves' }
      else
        match shape with
        | .incompat =>
          { st with wl := rest, leaves := leaves', ok := false }
        | .fields fs =>
          match st.refFs with
          | none =>
            { st with wl := rest, leaves := leaves', refFs := some fs }
          | some rfs =>
            if rfs == fs then
              { st with wl := rest, leaves := leaves' }
            else
              { st with wl := rest, leaves := leaves', ok := false }
    | .otherNode =>
      { st with wl := rest, ok := false }

/-- Fuel-bounded execution of the imperative worklist loop. -/
def runWorklist (a : Arena) : Nat → WorkState → WorkState
  | 0, st => st
  | n + 1, st =>
    match st.wl with
    | [] => st
    | _ :: _ => runWorklist a n (stepWorklist a st)

/-- Imperative skip-leaf extraction matching `if st.ok && st.has_ref { [] } else { st.leaves }`. -/
def worklistSkipLeaves (a : Arena) (steps : Nat) (root : Nat) : List Nat :=
  let st := runWorklist a steps { wl := [root], leaves := [], refFs := none, ok := true }
  if st.ok && st.refFs.isSome then [] else st.leaves.reverse

/-- Combined `BranchCompat` of the remaining worklist items. -/
def wlCompat (a : Arena) (fuel : Nat) (wl : List Nat) : BranchCompat :=
  wl.foldl (fun acc nid => BranchCompat.merge acc (treeCompat a fuel nid)) .empty

theorem foldl_merge_shift (a : Arena) (fuel : Nat) (wl : List Nat) (init : BranchCompat) :
    wl.foldl (fun acc nid => BranchCompat.merge acc (treeCompat a fuel nid)) init =
    BranchCompat.merge init (wlCompat a fuel wl) := by
  induction wl generalizing init with
  | nil => simp [wlCompat, BranchCompat.merge_empty_right]
  | cons x xs ih =>
    simp only [wlCompat, List.foldl_cons, BranchCompat.merge_empty_left]
    rw [ih (BranchCompat.merge init (treeCompat a fuel x)),
        ih (treeCompat a fuel x), BranchCompat.merge_assoc]

theorem wlCompat_cons (a : Arena) (fuel : Nat) (x : Nat) (xs : List Nat) :
    wlCompat a fuel (x :: xs) =
    BranchCompat.merge (treeCompat a fuel x) (wlCompat a fuel xs) := by
  unfold wlCompat
  simp only [List.foldl_cons, BranchCompat.merge_empty_left]
  exact foldl_merge_shift a fuel xs (treeCompat a fuel x)

/-- Exact single-step simulation: `stepWorklist` preserves the combined `BranchCompat`
    `BranchCompat.merge st.toCompat (wlCompat a a.length st.wl)` on every in-bounds node. -/
theorem stepWorklist_preserves_compat {a : Arena} (hAc : AcyclicArena a) (st : WorkState)
    (hbounds : ∀ nid ∈ st.wl, nid < a.length) :
    BranchCompat.merge (stepWorklist a st).toCompat (wlCompat a a.length (stepWorklist a st).wl) =
    BranchCompat.merge st.toCompat (wlCompat a a.length st.wl) := by
  cases hwl : st.wl with
  | nil => simp [stepWorklist, hwl]
  | cons cur rest =>
    have hcur : cur < a.length := hbounds cur (by simp [hwl])
    have hlen : a.length = (a.length - 1) + 1 := by omega
    simp only [stepWorklist, hwl]
    cases h : arenaGet a cur with
    | ifNode t oe =>
      have ⟨htlt, helt⟩ := hAc cur t oe hcur h
      cases oe with
      | none =>
        have htc : treeCompat a a.length cur = .incompat := by
          rw [hlen]; simp [treeCompat, h]
        simp only [WorkState.toCompat, Bool.not_false, ↓reduceIte, BranchCompat.merge_incompat_left]
        rw [wlCompat, List.foldl_cons, BranchCompat.merge_empty_left, foldl_merge_shift, htc,
            BranchCompat.merge_incompat_left, BranchCompat.merge_incompat_right]
      | some e =>
        have hilt : e < cur := helt e rfl
        have ht_eq := treeCompat_fuel_indep hAc t (Nat.lt_trans htlt hcur) (a.length - 1) a.length
          (by omega) (by omega)
        have he_eq := treeCompat_fuel_indep hAc e (Nat.lt_trans hilt hcur) (a.length - 1) a.length
          (by omega) (by omega)
        have htc : treeCompat a a.length cur =
            BranchCompat.merge (treeCompat a a.length t) (treeCompat a a.length e) := by
          have h1 : treeCompat a a.length cur = treeCompat a ((a.length - 1) + 1) cur := by
            rw [← hlen]
          rw [h1]
          simp only [treeCompat, h]
          rw [ht_eq, he_eq]
        change BranchCompat.merge st.toCompat (wlCompat a a.length (t :: e :: rest)) =
          BranchCompat.merge st.toCompat (wlCompat a a.length (cur :: rest))
        congr 1
        simp only [wlCompat, List.foldl_cons, BranchCompat.merge_empty_left]
        rw [foldl_merge_shift, foldl_merge_shift, htc]
    | blockNode shape _ =>
      have htc : treeCompat a a.length cur = BranchCompat.ofShape shape := by
        have h1 : treeCompat a a.length cur = treeCompat a ((a.length - 1) + 1) cur := by
          rw [← hlen]
        rw [h1]
        simp [treeCompat, h]
      cases hok : st.ok with
      | false =>
        simp only [hok, Bool.not_false, ↓reduceIte, WorkState.toCompat,
          BranchCompat.merge_incompat_left]
      | true =>
        cases shape with
        | incompat =>
          simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, WorkState.toCompat,
            Bool.not_false, BranchCompat.merge_incompat_left]
          rw [wlCompat, List.foldl_cons, BranchCompat.merge_empty_left, foldl_merge_shift, htc]
          simp [BranchCompat.ofShape, BranchCompat.merge_incompat_left,
            BranchCompat.merge_incompat_right]
        | fields fs =>
          cases href : st.refFs with
          | none =>
            simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, href, WorkState.toCompat]
            rw [wlCompat_cons, htc]
            simp [BranchCompat.ofShape, BranchCompat.merge_empty_left]
          | some rfs =>
            by_cases heq : rfs = fs
            · subst heq
              simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, href, beq_self_eq_true,
                WorkState.toCompat]
              rw [wlCompat_cons, htc, ← BranchCompat.merge_assoc]
              simp [BranchCompat.ofShape, BranchCompat.merge]
            · have hf : (rfs == fs) = false := beq_false_of_ne heq
              simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, href, hf,
                WorkState.toCompat, Bool.not_false, BranchCompat.merge_incompat_left]
              rw [wlCompat_cons, htc, ← BranchCompat.merge_assoc]
              simp [BranchCompat.ofShape, BranchCompat.merge, hf]
    | otherNode =>
      have htc : treeCompat a a.length cur = .incompat := by
        have h1 : treeCompat a a.length cur = treeCompat a ((a.length - 1) + 1) cur := by
          rw [← hlen]
        rw [h1]
        simp [treeCompat, h]
      simp only [WorkState.toCompat, Bool.not_false, ↓reduceIte, BranchCompat.merge_incompat_left]
      rw [wlCompat, List.foldl_cons, BranchCompat.merge_empty_left, foldl_merge_shift, htc,
          BranchCompat.merge_incompat_left, BranchCompat.merge_incompat_right]

/-- Multi-step worklist simulation: when `runWorklist` drains `wl` to `[]`, its final `toCompat`
    equals `BranchCompat.merge st.toCompat (wlCompat a a.length st.wl)`. -/
theorem runWorklist_toCompat_eq_treeCompat {a : Arena} (hAc : AcyclicArena a) :
    ∀ steps st, (∀ nid ∈ st.wl, nid < a.length) → (runWorklist a steps st).wl = [] →
      (runWorklist a steps st).toCompat =
        BranchCompat.merge st.toCompat (wlCompat a a.length st.wl) := by
  intro steps
  induction steps with
  | zero =>
    intro st _ hdone
    simp only [runWorklist] at hdone ⊢
    rw [hdone]
    simp [wlCompat, BranchCompat.merge_empty_right]
  | succ n ih =>
    intro st hbounds hdone
    cases hwl : st.wl with
    | nil =>
      simp only [runWorklist, hwl]
      simp [wlCompat, BranchCompat.merge_empty_right]
    | cons cur rest =>
      simp only [runWorklist, hwl] at hdone ⊢
      have hbounds' : ∀ nid ∈ (stepWorklist a st).wl, nid < a.length := by
        intro nid hnid
        simp only [stepWorklist, hwl] at hnid
        have hcur : cur < a.length := hbounds cur (by simp [hwl])
        cases h : arenaGet a cur with
        | ifNode t oe =>
          have ⟨htlt, helt⟩ := hAc cur t oe hcur h
          rw [h] at hnid
          cases oe with
          | none =>
            simp only [List.mem_cons] at hnid
            rcases hnid with rfl | hrest
            · exact Nat.lt_trans htlt hcur
            · exact hbounds nid (by simp [hwl, hrest])
          | some e =>
            have hilt := helt e rfl
            simp only [List.mem_cons] at hnid
            rcases hnid with rfl | rfl | hrest
            · exact Nat.lt_trans htlt hcur
            · exact Nat.lt_trans hilt hcur
            · exact hbounds nid (by simp [hwl, hrest])
        | blockNode shape _ =>
          rw [h] at hnid
          have hrest : nid ∈ rest := by
            cases hok : st.ok <;> simp [hok] at hnid
            · exact hnid
            · cases shape <;> simp at hnid
              · exact hnid
              · cases href : st.refFs <;> simp [href] at hnid
                · exact hnid
                · split at hnid <;> exact hnid
          exact hbounds nid (by simp [hwl, hrest])
        | otherNode =>
          rw [h] at hnid
          exact hbounds nid (by simp [hwl, hnid])
      have hstep := stepWorklist_preserves_compat hAc st hbounds
      rw [← hwl]
      rw [ih (stepWorklist a st) hbounds' hdone, hstep]

/-- Corollary: starting the imperative worklist from `{ wl := [root], leaves := [], refFs := none, ok := true }`
    produces `st.toCompat = treeCompat a a.length root` upon draining `wl`. -/
theorem runWorklist_from_root_eq_treeCompat {a : Arena} (hAc : AcyclicArena a)
    {root steps : Nat} (hroot : root < a.length)
    (hdone : (runWorklist a steps { wl := [root], leaves := [], refFs := none, ok := true }).wl = []) :
    (runWorklist a steps { wl := [root], leaves := [], refFs := none, ok := true }).toCompat =
    treeCompat a a.length root := by
  have h := runWorklist_toCompat_eq_treeCompat hAc steps
    { wl := [root], leaves := [], refFs := none, ok := true }
    (by intro nid hn; simp only [List.mem_singleton] at hn; subst hn; exact hroot)
    hdone
  simpa [WorkState.toCompat, wlCompat, BranchCompat.merge_empty_left] using h

/-! ============================================================================
    PART 7 — CHAIN BUILDER & NEGATIVE-CONTROL REFUTATION THEOREMS
    ============================================================================ -/

/-- Builds a bottom-up `k`-arm `else if` chain arena (`k ≥ 1`) with `k` `#if` nodes and
    `k + 1` leaves. If `asymmetric = false`, all `k + 1` leaves are redundant-return blocks with
    identical Form-2 fields `[1, 2]`. If `asymmetric = true`, the final `else` leaf is `.otherNode`
    (e.g., `else { 0 }`), mirroring `build_deep_else_if_source` in
    `audit_claude_s83_s89_codex_q3_rtg_tests.zed`. -/
def mkElseIfChain (k : Nat) (asymmetric : Bool) : Arena :=
  let rec go : Nat → Arena → Arena
    | 0, acc => acc
    | n + 1, acc =>
      let elseIdx := acc.length - 1
      let thenIdx := acc.length
      let acc1 := acc ++ [.blockNode (.fields [1, 2]) true, .ifNode thenIdx (some elseIdx)]
      go n acc1
  let baseLeaf : ExprNode :=
    if asymmetric then .otherNode else .blockNode (.fields [1, 2]) true
  go k [baseLeaf]

/-- Buggy Variant 1: Starts only at tail `#if` nodes (those whose `else_branch` is NOT an `#if`),
    missing top-level heads of `else if` chains. -/
def isTailOnlyIf (a : Arena) (nid : Nat) : Bool :=
  match arenaGet a nid with
  | .ifNode _ none => true
  | .ifNode _ (some e) => !isIfNode a e
  | _ => false

def lintWarningsBuggyTailOnly (a : Arena) : List Nat :=
  let skip := ((List.range a.length).filter (isTailOnlyIf a)).flatMap (treeSkipLeaves a a.length)
  (List.range a.length).filter fun nid => isRedundantBlock a nid && !skip.contains nid

/-- Buggy Variant 2: Treats one-armed `if` (`elseBr = none`) as compatible instead of `.incompat`. -/
def treeCompatBuggyOneArmed (a : Arena) : Nat → Nat → BranchCompat
  | 0, _ => .incompat
  | fuel + 1, nid =>
    match arenaGet a nid with
    | .ifNode t none => treeCompatBuggyOneArmed a fuel t
    | .ifNode t (some e) =>
      BranchCompat.merge (treeCompatBuggyOneArmed a fuel t) (treeCompatBuggyOneArmed a fuel e)
    | .blockNode shape _ => BranchCompat.ofShape shape
    | .otherNode => .incompat

def lintWarningsBuggyOneArmed (a : Arena) : List Nat :=
  let skip := ((List.range a.length).filter (isTopLevelIf a)).flatMap fun nid =>
    if (treeCompatBuggyOneArmed a a.length nid).isUniform then [] else treeLeaves a a.length nid
  (List.range a.length).filter fun nid => isRedundantBlock a nid && !skip.contains nid

/-- Buggy Variant 3: Non-sticky `ok` in worklist (resets `ok := true` when a later leaf matches `refFs`). -/
def stepWorklistBuggyNonSticky (a : Arena) (st : WorkState) : WorkState :=
  match st.wl with
  | [] => st
  | cur :: rest =>
    match arenaGet a cur with
    | .ifNode t none => { st with wl := t :: rest, ok := false }
    | .ifNode t (some e) => { st with wl := t :: e :: rest }
    | .blockNode shape _ =>
      let leaves' := cur :: st.leaves
      match shape with
      | .incompat => { st with wl := rest, leaves := leaves', ok := false }
      | .fields fs =>
        match st.refFs with
        | none => { st with wl := rest, leaves := leaves', refFs := some fs }
        | some rfs => { st with wl := rest, leaves := leaves', ok := (rfs == fs) }
    | .otherNode => { st with wl := rest, ok := false }

def runWorklistBuggyNonSticky (a : Arena) : Nat → WorkState → WorkState
  | 0, st => st
  | n + 1, st =>
    match st.wl with
    | [] => st
    | _ :: _ => runWorklistBuggyNonSticky a n (stepWorklistBuggyNonSticky a st)

def lintWarningsBuggyNonSticky (a : Arena) : List Nat :=
  let skip := ((List.range a.length).filter (isTopLevelIf a)).flatMap fun root =>
    let st := runWorklistBuggyNonSticky a (2 * a.length + 1)
      { wl := [root], leaves := [], refFs := none, ok := true }
    if st.ok && st.refFs.isSome then [] else st.leaves
  (List.range a.length).filter fun nid => isRedundantBlock a nid && !skip.contains nid

/-- Concrete counterexample arenas for negative-control refutations. -/
def exAsym2 : Arena := mkElseIfChain 2 true

def exOneArmed : Arena :=
  [ .blockNode (.fields [1]) true,
    .ifNode 0 none ]

/-- `if c0 { {a} } else if c1 { {b} } else { {a} }` (middle branch mismatches). -/
def exMiddleMismatch : Arena :=
  [ .blockNode (.fields [1]) true,   -- 0: final else `{a}`
    .blockNode (.fields [2]) true,   -- 1: middle then `{b}`
    .ifNode 1 (some 0),              -- 2: inner `else if`
    .blockNode (.fields [1]) true,   -- 3: head then `{a}`
    .ifNode 3 (some 2) ]             -- 4: top-level `if`

/-- Arena violating `ThenNotIf`: inner `if` placed directly in `thenBr` instead of `elseBr`. -/
def exThenIfViolation : Arena :=
  [ .blockNode (.fields [1]) true,   -- 0: leaf
    .blockNode (.fields [1]) true,   -- 1: leaf
    .ifNode 0 (some 1),              -- 2: inner `if` (NOT an `else` child)
    .blockNode (.fields [1]) true,   -- 3: outer `else` leaf
    .ifNode 2 (some 3) ]             -- 4: outer `if` with `thenBr = 2` (an `ifNode`)

/-- NEGATIVE CONTROL 1: Starting only at tail `#if` nodes misses head asymmetry and emits a
    false-positive `W_REDUNDANT_BLOCK_RETURN` warning on the head branch. -/
theorem neg_buggy_tail_only_misses_head_asymmetry :
    ¬ (lintWarningsBuggyTailOnly exAsym2 = lintWarningsQuad exAsym2) := by
  decide

/-- NEGATIVE CONTROL 2: Treating one-armed `if` (`else = none`) as compatible emits a false
    positive warning on a branch that cannot be rewritten without `E_BRANCH_SHAPE_MISMATCH`. -/
theorem neg_buggy_one_armed_if_compat_false_positive :
    ¬ (lintWarningsBuggyOneArmed exOneArmed = lintWarningsQuad exOneArmed) := by
  decide

/-- NEGATIVE CONTROL 3: Non-sticky `ok` in the worklist resets `ok := true` on the final matching
    branch of `if {a} else if {b} else {a}` and falsely emits 3 warnings instead of 0. -/
theorem neg_buggy_non_sticky_ok_misses_middle_mismatch :
    ¬ (lintWarningsBuggyNonSticky exMiddleMismatch = lintWarningsQuad exMiddleMismatch) := by
  decide

/-- NEGATIVE CONTROL 4: Quadratic scanning strictly violates the single-visit O(n) bound
    (`visited.length ≤ arena.length`) already on a 3-arm `else if` chain. -/
theorem neg_quad_exceeds_linear_on_chain :
    ¬ ((quadVisited (mkElseIfChain 3 true)).length ≤ (mkElseIfChain 3 true).length) := by
  decide

/-- NEGATIVE CONTROL 5: Without the `ThenNotIf` AST invariant, filtering only `else_children`
    visits the `then`-nested `if` twice and violates `(linearVisited a).Nodup`. -/
theorem neg_then_if_violates_else_only_single_visit :
    ¬ (linearVisited exThenIfViolation).Nodup := by
  decide

/-! ============================================================================
    PART 8 — EXECUTABLE KERNEL-CHECKED `rfl` / `decide` WITNESSES
    ============================================================================ -/

/-- Witness 1: 3-arm symmetric chain emits warnings on all 4 block leaves, matching quadratic scan. -/
theorem witness_sym_3arm_all_warn :
    let a := mkElseIfChain 3 false
    collectSkipLinear a = [] ∧
    lintWarningsLinear a = [0, 1, 3, 5] ∧
    lintWarningsLinear a = lintWarningsQuad a ∧
    (linearVisited a).length = a.length := by
  decide

/-- Witness 2: 3-arm asymmetric chain (`else { 0 }`) skips all 3 block leaves and emits 0 warnings. -/
theorem witness_asym_3arm_none_warn :
    let a := mkElseIfChain 3 true
    lintWarningsLinear a = [] ∧
    lintWarningsLinear a = lintWarningsQuad a ∧
    (linearVisited a).length = a.length := by
  decide

/-- Witness 3: Middle-branch shape mismatch (`{a}` / `{b}` / `{a}`) skips all 3 blocks. -/
theorem witness_middle_mismatch_all_skipped :
    lintWarningsLinear exMiddleMismatch = [] ∧
    lintWarningsLinear exMiddleMismatch = lintWarningsQuad exMiddleMismatch ∧
    (linearVisited exMiddleMismatch).Nodup := by
  decide

/-- Witness 4: One-armed `if` (`else = none`) skips its `then` block and emits 0 warnings. -/
theorem witness_one_armed_if_skipped :
    collectSkipLinear exOneArmed = [0] ∧
    lintWarningsLinear exOneArmed = [] ∧
    lintWarningsLinear exOneArmed = lintWarningsQuad exOneArmed := by
  decide

/-- Witness 5: Imperative `worklistSkipLeaves` matches recursive `treeSkipLeaves` on both
    symmetric and asymmetric 4-arm chains. -/
theorem witness_worklist_matches_recursive :
    let aSym := mkElseIfChain 4 false
    let aAsym := mkElseIfChain 4 true
    worklistSkipLeaves aSym 20 (aSym.length - 1) = treeSkipLeaves aSym aSym.length (aSym.length - 1) ∧
    worklistSkipLeaves aAsym 20 (aAsym.length - 1) = treeSkipLeaves aAsym aAsym.length (aAsym.length - 1) := by
  decide

/-- Witness 6: 6-arm `else if` chain linear vs quadratic separation:
    symmetric emits 7 warnings (0 skips), asymmetric emits 0 warnings (6 block skips), and
    linear visit count is exact (`13 = a.length`) vs quadratic (`48` visits). -/
theorem witness_s83_6arm_chain_linear_vs_quad :
    let aSym := mkElseIfChain 6 false
    let aAsym := mkElseIfChain 6 true
    (lintWarningsLinear aSym).length = 7 ∧
    (collectSkipLinear aSym).length = 0 ∧
    (lintWarningsLinear aAsym).length = 0 ∧
    (collectSkipLinear aAsym).length = 6 ∧
    (linearVisited aAsym).length = aAsym.length ∧
    (quadVisited aAsym).length = 48 := by
  decide

end ElseIfChainLinearLintSound
