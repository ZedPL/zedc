/-
  Wave 86 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BPlusTreeSplitHeightBalanceSound.lean

  B+Tree Leaf/Internal Node Split Soundness:
  Formalizes a complete B+Tree of minimum degree `t ≥ 2` (`minKeys = t - 1`,
  `maxKeys = 2 * t - 1`) with leaf/internal node splits, parent absorption,
  root growth, and full recursive insertion, proving:
    1. Strict sortedness and half-open `[lo, hi)` separator key-range
       partitioning across all leaves and internal nodes (`NodeBounded` /
       `ChildrenBounded`), implying global sortedness of flattened leaf entries.
    2. Leaf node split (`splitLeaf`) on overfull leaves (`2 * t` entries):
       copies up the right-half minimum key as separator, preserves strict
       sortedness, `[lo, hi)` bounds, non-root occupancy `[t - 1, 2 * t - 1]`,
       uniform leaf depth `0`, and exact entry concatenation (`left ++ right`).
    3. Internal node split (`splitInternal`) on overfull internal nodes (`2 * t`
       keys, `2 * t + 1` children): moves up the pivot separator key `keys[t]`,
       preserves strict sortedness, `[lo, hi)` child bounds, non-root occupancy
       `[t - 1, 2 * t - 1]`, uniform height `h + 1`, and exact flattened entries.
    4. Parent absorption and root split: replacing a split child in its parent
       preserves all invariants (either remaining valid or becoming cleanly
       overfull for cascading split); splitting an overfull root creates a new
       root of height `h + 1` preserving uniform leaf depth across all leaves.
    5. Exact lookup semantics: `lookup k node = findEntry k (allEntries node)`
       for every bounded B+Tree, and `insert` / `insertMany` preserve all
       structural invariants while updating exactly the inserted key's mapping.
    6. Exponential minimum leaf-count and entry-count guarantees
       (`leafCount ≥ 2 * t^(h - 1)` and `entries ≥ 2 * (t - 1) * t^(h - 1)`
       for height `h ≥ 1`), certifying logarithmic height balance.
    7. Five concrete negative-control refutation theorems proving every guard
       and B+Tree invariant condition is strictly necessary.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/BPlusTreeSplitHeightBalanceSound.lean
-/

namespace ZedVerify.BPlusTreeSplitHeightBalanceSound

/-! ## Section 1: Keys, Entries, Ranges & Strictly Sorted Lists -/

/-- A key-value record stored in B+Tree leaf nodes. -/
structure Entry where
  key : Nat
  val : Nat
  deriving Repr, DecidableEq

/-- Inclusive lower bound check (`lo ≤ k` when `lo = some a`). -/
def GeLo (lo : Option Nat) (k : Nat) : Prop :=
  match lo with
  | none => True
  | some a => a ≤ k

/-- Strict lower bound check (`lo < k` when `lo = some a`). -/
def GtLo (lo : Option Nat) (k : Nat) : Prop :=
  match lo with
  | none => True
  | some a => a < k

/-- Exclusive upper bound check (`k < hi` when `hi = some b`). -/
def LtHi (hi : Option Nat) (k : Nat) : Prop :=
  match hi with
  | none => True
  | some b => k < b

/-- Half-open key interval `[lo, hi)`. -/
def InRange (lo hi : Option Nat) (k : Nat) : Prop :=
  GeLo lo k ∧ LtHi hi k

theorem gtLo_imp_geLo {lo : Option Nat} {k : Nat} (h : GtLo lo k) : GeLo lo k := by
  cases lo with
  | none => trivial
  | some a => exact Nat.le_of_lt h

theorem geLo_of_le {lo : Option Nat} {a b : Nat} (h : GeLo lo a) (hab : a ≤ b) : GeLo lo b := by
  cases lo with
  | none => trivial
  | some x => exact Nat.le_trans h hab

theorem gtLo_of_geLo_lt {lo : Option Nat} {a b : Nat} (h : GeLo lo a) (hab : a < b) : GtLo lo b := by
  cases lo with
  | none => trivial
  | some x => exact Nat.lt_of_le_of_lt h hab

theorem ltHi_of_lt {hi : Option Nat} {a b : Nat} (hab : a < b) (h : LtHi hi b) : LtHi hi a := by
  cases hi with
  | none => trivial
  | some y => exact Nat.lt_trans hab h

theorem ltHi_of_le {hi : Option Nat} {a b : Nat} (hab : a ≤ b) (h : LtHi hi b) : LtHi hi a := by
  cases hi with
  | none => trivial
  | some y => exact Nat.lt_of_le_of_lt hab h

/-- Strict ascending order on a list of keys. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlySorted (b :: rest)

theorem strictlySorted_tail {a : Nat} {xs : List Nat} (h : StrictlySorted (a :: xs)) :
    StrictlySorted xs := by
  cases xs with
  | nil => trivial
  | cons b rest => exact h.2

theorem strictlySorted_head_lt_mem {a : Nat} {xs : List Nat}
    (h : StrictlySorted (a :: xs)) : ∀ x ∈ xs, a < x := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact Nat.lt_trans h.1 (ih h.2 x hmem)

theorem strictlySorted_append_iff {xs ys : List Nat} :
    StrictlySorted (xs ++ ys) ↔
      StrictlySorted xs ∧ StrictlySorted ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, x < y := by
  induction xs with
  | nil =>
    simp [StrictlySorted]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => simp [StrictlySorted]
      | cons b bs =>
        simp only [List.cons_append, List.nil_append, StrictlySorted, true_and]
        constructor
        · intro ⟨hab, hsort⟩
          refine ⟨hsort, ?_⟩
          intro x hx y hy
          cases hx with
          | head =>
            cases hy with
            | head => exact hab
            | tail _ hmem => exact Nat.lt_trans hab (strictlySorted_head_lt_mem hsort y hmem)
          | tail _ hnil => cases hnil
        · intro ⟨hsort, hlt⟩
          exact ⟨hlt a (List.mem_cons_self ..) b (List.mem_cons_self ..), hsort⟩
    | cons b rest' =>
      simp only [List.cons_append, StrictlySorted]
      rw [← List.cons_append, ih]
      constructor
      · intro ⟨hab, hrest, hys, hcross⟩
        refine ⟨⟨hab, hrest⟩, hys, ?_⟩
        intro x hx y hy
        cases hx with
        | head => exact Nat.lt_trans hab (hcross b (List.mem_cons_self ..) y hy)
        | tail _ hmem => exact hcross x hmem y hy
      · intro ⟨⟨hab, hrest⟩, hys, hcross⟩
        refine ⟨hab, hrest, hys, ?_⟩
        intro x hx y hy
        exact hcross x (List.mem_cons_of_mem a hx) y hy

theorem strictlySorted_take {xs : List Nat} (n : Nat) (h : StrictlySorted xs) :
    StrictlySorted (xs.take n) := by
  have hsplit : xs.take n ++ xs.drop n = xs := List.take_append_drop n xs
  rw [← hsplit] at h
  exact (strictlySorted_append_iff.mp h).1

theorem strictlySorted_drop {xs : List Nat} (n : Nat) (h : StrictlySorted xs) :
    StrictlySorted (xs.drop n) := by
  have hsplit : xs.take n ++ xs.drop n = xs := List.take_append_drop n xs
  rw [← hsplit] at h
  exact (strictlySorted_append_iff.mp h).2.1

/-! ## Section 2: Entry List Lookup & Sorted Insertion -/

/-- Linear lookup by key in a list of entries. -/
def findEntry (k : Nat) : List Entry → Option Nat
  | [] => none
  | e :: es => if e.key == k then some e.val else findEntry k es

theorem findEntry_append (k : Nat) (xs ys : List Entry) :
    findEntry k (xs ++ ys) =
      match findEntry k xs with
      | some v => some v
      | none => findEntry k ys := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, findEntry]
    split
    · rfl
    · exact ih

theorem findEntry_none_of_forall_ne {k : Nat} {xs : List Entry}
    (h : ∀ e ∈ xs, e.key ≠ k) : findEntry k xs = none := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    simp only [findEntry]
    have hne : e.key ≠ k := h e (List.mem_cons_self ..)
    have hbeq : (e.key == k) = false := beq_false_of_ne hne
    rw [hbeq]
    exact ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))

theorem findEntry_some_mem {k v : Nat} {xs : List Entry}
    (h : findEntry k xs = some v) : ∃ e ∈ xs, e.key = k ∧ e.val = v := by
  induction xs with
  | nil => cases h
  | cons e es ih =>
    simp only [findEntry] at h
    split at h
    · rename_i heq
      have hk : e.key = k := beq_iff_eq.mp heq
      cases h
      exact ⟨e, List.mem_cons_self .., hk, rfl⟩
    · obtain ⟨e', he', hk, hv⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem e he', hk, hv⟩

/-- Insert or update an entry in a sorted leaf entry list. -/
def insertEntry (e : Entry) : List Entry → List Entry
  | [] => [e]
  | x :: xs =>
    if e.key < x.key then e :: x :: xs
    else if e.key == x.key then e :: xs
    else x :: insertEntry e xs

theorem insertEntry_length_bounds (e : Entry) (xs : List Entry) :
    xs.length ≤ (insertEntry e xs).length ∧ (insertEntry e xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [insertEntry]
  | cons x xs ih =>
    simp only [insertEntry]
    split
    · simp
    · split
      · simp
      · simp; omega

theorem insertEntry_mem_or (e : Entry) (xs : List Entry) (y : Entry)
    (hy : y ∈ insertEntry e xs) : y = e ∨ y ∈ xs := by
  induction xs with
  | nil =>
    simp only [insertEntry, List.mem_singleton] at hy
    exact Or.inl hy
  | cons x xs ih =>
    simp only [insertEntry] at hy
    split at hy
    · cases hy with
      | head => exact Or.inl rfl
      | tail _ hmem => exact Or.inr hmem
    · split at hy
      · cases hy with
        | head => exact Or.inl rfl
        | tail _ hmem => exact Or.inr (List.mem_cons_of_mem x hmem)
      · cases hy with
        | head => exact Or.inr (List.mem_cons_self ..)
        | tail _ hmem =>
          cases ih hmem with
          | inl he => exact Or.inl he
          | inr hxs => exact Or.inr (List.mem_cons_of_mem x hxs)

theorem insertEntry_sorted (e : Entry) (xs : List Entry)
    (hsort : StrictlySorted (xs.map Entry.key)) :
    StrictlySorted ((insertEntry e xs).map Entry.key) := by
  induction xs with
  | nil => simp [insertEntry, StrictlySorted]
  | cons x xs ih =>
    simp only [insertEntry]
    split
    · rename_i hlt
      simp only [List.map_cons, StrictlySorted]
      exact ⟨hlt, hsort⟩
    · split
      · rename_i _ heq
        have hk : e.key = x.key := beq_iff_eq.mp heq
        simp only [List.map_cons]
        rw [hk]
        exact hsort
      · rename_i hnlt hneq
        have hgt : x.key < e.key := by
          have hne : e.key ≠ x.key := fun h => hneq (beq_iff_eq.mpr h)
          omega
        have htail : StrictlySorted (xs.map Entry.key) := strictlySorted_tail hsort
        have ih_res := ih htail
        simp only [List.map_cons]
        cases hxs : insertEntry e xs with
        | nil => simp [StrictlySorted]
        | cons y ys =>
          simp only [List.map_cons, StrictlySorted]
          have hy_mem : y ∈ insertEntry e xs := by rw [hxs]; exact List.mem_cons_self ..
          have hxy : x.key < y.key := by
            cases insertEntry_mem_or e xs y hy_mem with
            | inl hye => rw [hye]; exact hgt
            | inr hyxs =>
              exact strictlySorted_head_lt_mem hsort y.key (List.mem_map_of_mem hyxs)
          rw [hxs, List.map_cons] at ih_res
          exact ⟨hxy, ih_res⟩

theorem insertEntry_inRange {lo hi : Option Nat} (e : Entry) (xs : List Entry)
    (he : InRange lo hi e.key) (hxs : ∀ x ∈ xs, InRange lo hi x.key) :
    ∀ y ∈ insertEntry e xs, InRange lo hi y.key := by
  intro y hy
  cases insertEntry_mem_or e xs y hy with
  | inl hye => rw [hye]; exact he
  | inr hyxs => exact hxs y hyxs

theorem findEntry_insertEntry_self (e : Entry) (xs : List Entry)
    (hsort : StrictlySorted (xs.map Entry.key)) :
    findEntry e.key (insertEntry e xs) = some e.val := by
  induction xs with
  | nil => simp [insertEntry, findEntry]
  | cons x xs ih =>
    simp only [insertEntry]
    split
    · simp [findEntry]
    · split
      · simp [findEntry]
      · rename_i hnlt hneq
        have hne : x.key ≠ e.key := fun h => hneq (beq_iff_eq.mpr h.symm)
        simp only [findEntry, beq_false_of_ne hne]
        exact ih (strictlySorted_tail hsort)

theorem findEntry_insertEntry_other (e : Entry) (k : Nat) (xs : List Entry)
    (hne : k ≠ e.key) :
    findEntry k (insertEntry e xs) = findEntry k xs := by
  induction xs with
  | nil =>
    simp only [insertEntry, findEntry]
    have hbeq : (e.key == k) = false := beq_false_of_ne hne.symm
    simp [hbeq]
  | cons x xs ih =>
    simp only [insertEntry]
    split
    · simp only [findEntry]
      have hbeq : (e.key == k) = false := beq_false_of_ne hne.symm
      simp [hbeq]
    · split
      · rename_i _ heq
        have hkx : e.key = x.key := beq_iff_eq.mp heq
        have hbeq1 : (e.key == k) = false := beq_false_of_ne hne.symm
        have hbeq2 : (x.key == k) = false := by rw [← hkx]; exact hbeq1
        simp [findEntry, hbeq1, hbeq2]
      · simp only [findEntry]
        split
        · rfl
        · exact ih

/-! ## Section 3: B+Tree Node Representation, Flattening & Lookup -/

/-- B+Tree node: either a leaf holding sorted key-value entries, or an internal
    routing node holding `n` separator keys and `n + 1` child subtrees. -/
inductive BNode where
  | leaf (entries : List Entry) : BNode
  | internal (keys : List Nat) (children : List BNode) : BNode
  deriving Repr

/-- Minimum keys in any non-root node for B+Tree order `t ≥ 2`. -/
def minKeys (t : Nat) : Nat := t - 1

/-- Maximum keys in any valid node for B+Tree order `t ≥ 2`. -/
def maxKeys (t : Nat) : Nat := 2 * t - 1

mutual
  /-- Flatten all leaf entries of a B+Tree in left-to-right order. -/
  def allEntries : BNode → List Entry
    | .leaf entries => entries
    | .internal _ children => allEntriesList children

  /-- Flatten all leaf entries across a list of child subtrees. -/
  def allEntriesList : List BNode → List Entry
    | [] => []
    | c :: cs => allEntries c ++ allEntriesList cs
end

theorem allEntriesList_append (cs1 cs2 : List BNode) :
    allEntriesList (cs1 ++ cs2) = allEntriesList cs1 ++ allEntriesList cs2 := by
  induction cs1 with
  | nil => rfl
  | cons c cs ih => simp [allEntriesList, ih, List.append_assoc]

mutual
  /-- Collect the depth of every leaf in a B+Tree relative to `depth`. -/
  def leafDepths (depth : Nat) : BNode → List Nat
    | .leaf _ => [depth]
    | .internal _ children => leafDepthsList (depth + 1) children

  /-- Collect leaf depths across a list of child subtrees. -/
  def leafDepthsList (depth : Nat) : List BNode → List Nat
    | [] => []
    | c :: cs => leafDepths depth c ++ leafDepthsList depth cs
end

mutual
  /-- Total number of leaf nodes in a B+Tree. -/
  def leafCount : BNode → Nat
    | .leaf _ => 1
    | .internal _ children => leafCountList children

  /-- Total number of leaf nodes across a list of child subtrees. -/
  def leafCountList : List BNode → Nat
    | [] => 0
    | c :: cs => leafCount c + leafCountList cs
end

theorem leafCountList_append (cs1 cs2 : List BNode) :
    leafCountList (cs1 ++ cs2) = leafCountList cs1 + leafCountList cs2 := by
  induction cs1 with
  | nil => simp [leafCountList]
  | cons c cs ih => simp [leafCountList, ih, Nat.add_assoc]

mutual
  /-- Route a lookup key `k` through a B+Tree node. -/
  def lookup (k : Nat) : BNode → Option Nat
    | .leaf entries => findEntry k entries
    | .internal keys children => lookupChildren k keys children

  /-- Route a lookup key `k` through separator keys and children of an internal node.
      Convention: if `k < sep`, descend into the left child; if `k ≥ sep`, continue right. -/
  def lookupChildren (k : Nat) : List Nat → List BNode → Option Nat
    | [], [c] => lookup k c
    | sep :: ks, c :: cs =>
      if k < sep then lookup k c else lookupChildren k ks cs
    | _, _ => none
end

/-! ## Section 4: Structural Invariants (Key-Range Partitioning, Uniform Height, Occupancy) -/

mutual
  /-- Key-range partitioning and strict sortedness invariant:
      - A leaf has strictly sorted keys, all within `[lo, hi)`.
      - An internal node has `children.length = keys.length + 1`, strictly sorted
        separator keys within `(lo, hi)`, and child `i` bounded by `[k_{i-1}, k_i)`. -/
  def NodeBounded (lo hi : Option Nat) : BNode → Prop
    | .leaf entries =>
      StrictlySorted (entries.map Entry.key) ∧ ∀ e ∈ entries, InRange lo hi e.key
    | .internal keys children =>
      ChildrenBounded lo hi keys children

  /-- Key-range partitioning invariant for the separator keys and children of an internal node. -/
  def ChildrenBounded (lo hi : Option Nat) : List Nat → List BNode → Prop
    | [], [c] => NodeBounded lo hi c
    | k :: ks, c :: cs =>
      GtLo lo k ∧ LtHi hi k ∧ NodeBounded lo (some k) c ∧ ChildrenBounded (some k) hi ks cs
    | _, _ => False
end

/-- Uniform leaf depth invariant: every leaf is at exact depth `h`. -/
def HasHeight : Nat → BNode → Prop
  | 0, .leaf _ => True
  | h + 1, .internal _ children => children ≠ [] ∧ ∀ c ∈ children, HasHeight h c
  | _, _ => False

/-- Occupancy bounds invariant for minimum degree `t`:
    - Non-root leaves: `t - 1 ≤ entries.length ≤ 2 * t - 1`.
    - Root leaf: `entries.length ≤ 2 * t - 1`.
    - Non-root internal: `t - 1 ≤ keys.length ≤ 2 * t - 1` and `children.length = keys.length + 1`.
    - Root internal: `1 ≤ keys.length ≤ 2 * t - 1` and `children.length = keys.length + 1`. -/
def ValidOccupancy (t : Nat) : Bool → BNode → Prop
  | true, .leaf entries =>
    entries.length ≤ maxKeys t
  | false, .leaf entries =>
    minKeys t ≤ entries.length ∧ entries.length ≤ maxKeys t
  | isRoot, .internal keys children =>
    (if isRoot then 1 else minKeys t) ≤ keys.length ∧
    keys.length ≤ maxKeys t ∧
    children.length = keys.length + 1 ∧
    ∀ c ∈ children, ValidOccupancy t false c

/-- Complete B+Tree record pairing the root node with its declared uniform height. -/
structure BPlusTree where
  root : BNode
  height : Nat
  deriving Repr

/-- The empty B+Tree (single empty root leaf at height 0). -/
def emptyTree : BPlusTree :=
  { root := .leaf [], height := 0 }

/-- Master structural validity predicate for a B+Tree of order `t ≥ 2`. -/
def ValidBPlusTree (t : Nat) (tree : BPlusTree) : Prop :=
  t ≥ 2 ∧
  NodeBounded none none tree.root ∧
  HasHeight tree.height tree.root ∧
  ValidOccupancy t true tree.root

theorem emptyTree_valid (t : Nat) (ht : t ≥ 2) : ValidBPlusTree t emptyTree := by
  refine ⟨ht, ?_, ?_, ?_⟩
  · simp [emptyTree, NodeBounded, StrictlySorted]
  · simp [emptyTree, HasHeight]
  · simp [emptyTree, ValidOccupancy, maxKeys]

/-! ## Section 5: Core Properties of `NodeBounded`, `HasHeight`, and `lookup` -/

theorem childrenBounded_length {lo hi : Option Nat} {ks : List Nat} {cs : List BNode}
    (h : ChildrenBounded lo hi ks cs) : cs.length = ks.length + 1 := by
  induction ks generalizing lo cs with
  | nil =>
    cases cs with
    | nil => cases h
    | cons c cs' =>
      cases cs' with
      | nil => rfl
      | cons _ _ => cases h
  | cons k ks ih =>
    cases cs with
    | nil => cases h
    | cons c cs' =>
      have hsub := ih h.2.2.2
      simp [hsub]

theorem childrenBounded_keys_sorted {lo hi : Option Nat} {ks : List Nat} {cs : List BNode}
    (h : ChildrenBounded lo hi ks cs) : StrictlySorted ks := by
  induction ks generalizing lo cs with
  | nil => trivial
  | cons k ks ih =>
    cases cs with
    | nil => cases h
    | cons c cs' =>
      cases ks with
      | nil => trivial
      | cons k2 ks' =>
        cases cs' with
        | nil => cases h.2.2.2
        | cons c2 cs'' =>
          exact ⟨h.2.2.2.1, ih h.2.2.2⟩

theorem childrenBounded_keys_in_range {lo hi : Option Nat} {ks : List Nat} {cs : List BNode}
    (h : ChildrenBounded lo hi ks cs) : ∀ k ∈ ks, GtLo lo k ∧ LtHi hi k := by
  induction ks generalizing lo cs with
  | nil => intro k hk; cases hk
  | cons k0 ks ih =>
    cases cs with
    | nil => cases h
    | cons c cs' =>
      intro k hk
      cases hk with
      | head => exact ⟨h.1, h.2.1⟩
      | tail _ hmem =>
        have ⟨hgt, hlt⟩ := ih h.2.2.2 k hmem
        exact ⟨gtLo_of_geLo_lt (gtLo_imp_geLo h.1) hgt, hlt⟩

/-- Every leaf in a node with `HasHeight h` lies at exact depth `depth + h`. -/
theorem hasHeight_leafDepths (h : Nat) :
    ∀ (n : BNode) (depth : Nat), HasHeight h n →
      leafDepths depth n ≠ [] ∧ ∀ d ∈ leafDepths depth n, d = depth + h := by
  induction h with
  | zero =>
    intro n depth hh
    cases n with
    | leaf entries =>
      simp [leafDepths]
    | internal keys children =>
      cases hh
  | succ h ih =>
    intro n depth hh
    cases n with
    | leaf entries => cases hh
    | internal keys children =>
      obtain ⟨hne, hall⟩ := hh
      simp only [leafDepths]
      have hlist : ∀ (cs : List BNode),
          (∀ c ∈ cs, HasHeight h c) →
          (cs ≠ [] → leafDepthsList (depth + 1) cs ≠ []) ∧
          ∀ d ∈ leafDepthsList (depth + 1) cs, d = depth + (h + 1) := by
        intro cs
        induction cs with
        | nil =>
          intro _
          exact ⟨fun h => absurd rfl h, fun d hd => by cases hd⟩
        | cons c cs' ihcs =>
          intro hcs
          have hc := ih c (depth + 1) (hcs c (List.mem_cons_self ..))
          have hrest := ihcs (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
          constructor
          · intro _
            simp only [leafDepthsList]
            intro hemp
            have := List.append_eq_nil_iff.mp hemp
            exact hc.1 this.1
          · intro d hd
            simp only [leafDepthsList] at hd
            cases List.mem_append.mp hd with
            | inl hdc =>
              have := hc.2 d hdc
              omega
            | inr hdr =>
              exact hrest.2 d hdr
      have ⟨h1, h2⟩ := hlist children hall
      exact ⟨h1 hne, h2⟩

/-- Uniform leaf depth theorem: all leaves of a valid B+Tree have exact depth `tree.height`. -/
theorem validBPlusTree_uniform_leaf_depth {t : Nat} {tree : BPlusTree}
    (hv : ValidBPlusTree t tree) :
    leafDepths 0 tree.root ≠ [] ∧ ∀ d ∈ leafDepths 0 tree.root, d = tree.height := by
  have ⟨hne, hall⟩ := hasHeight_leafDepths tree.height tree.root 0 hv.2.2.1
  exact ⟨hne, fun d hd => by have := hall d hd; omega⟩

/-- Every entry in a bounded B+Tree of height `h` lies within `[lo, hi)`, and the
    flattened leaf entry sequence is strictly sorted. -/
theorem nodeBounded_allEntries (h : Nat) :
    ∀ (n : BNode) (lo hi : Option Nat),
      HasHeight h n → NodeBounded lo hi n →
      StrictlySorted ((allEntries n).map Entry.key) ∧
      ∀ e ∈ allEntries n, InRange lo hi e.key := by
  induction h with
  | zero =>
    intro n lo hi hh hb
    cases n with
    | leaf entries => exact hb
    | internal _ _ => cases hh
  | succ h ih =>
    intro n lo hi hh hb
    cases n with
    | leaf _ => cases hh
    | internal keys children =>
      obtain ⟨_, hch⟩ := hh
      simp only [allEntries]
      have hlist : ∀ (cs : List BNode) (ks : List Nat) (lo hi : Option Nat),
          (∀ c ∈ cs, HasHeight h c) →
          ChildrenBounded lo hi ks cs →
          StrictlySorted ((allEntriesList cs).map Entry.key) ∧
          ∀ e ∈ allEntriesList cs, InRange lo hi e.key := by
        intro cs
        induction cs with
        | nil =>
          intro ks lo hi _ hcb
          cases ks <;> cases hcb
        | cons c cs' ihcs =>
          intro ks lo hi hcs hcb
          cases ks with
          | nil =>
            cases cs' with
            | nil =>
              simp only [allEntriesList, List.append_nil]
              exact ih c lo hi (hcs c (List.mem_cons_self ..)) hcb
            | cons _ _ => cases hcb
          | cons k ks' =>
            obtain ⟨hgt, hlt, hc, hrest⟩ := hcb
            have ⟨hc_sort, hc_rng⟩ := ih c lo (some k) (hcs c (List.mem_cons_self ..)) hc
            have ⟨hr_sort, hr_rng⟩ := ihcs ks' (some k) hi
              (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')) hrest
            simp only [allEntriesList, List.map_append]
            constructor
            · rw [strictlySorted_append_iff]
              refine ⟨hc_sort, hr_sort, ?_⟩
              intro x hx y hy
              obtain ⟨ex, hex, rfl⟩ := List.mem_map.mp hx
              obtain ⟨ey, hey, rfl⟩ := List.mem_map.mp hy
              have hxk : ex.key < k := (hc_rng ex hex).2
              have hky : k ≤ ey.key := (hr_rng ey hey).1
              exact Nat.lt_of_lt_of_le hxk hky
            · intro e he
              cases List.mem_append.mp he with
              | inl hec =>
                have ⟨hlo, hhi⟩ := hc_rng e hec
                exact ⟨hlo, ltHi_of_lt hhi hlt⟩
              | inr her =>
                have ⟨hlo, hhi⟩ := hr_rng e her
                exact ⟨geLo_of_le (gtLo_imp_geLo hgt) hlo, hhi⟩
      exact hlist children keys lo hi hch hb

/-- Lookup soundness: routing down internal separator keys yields the exact same
    result as searching the flattened leaf entries. -/
theorem lookup_eq_findEntry_allEntries (h : Nat) :
    ∀ (n : BNode) (lo hi : Option Nat) (k : Nat),
      HasHeight h n → NodeBounded lo hi n →
      lookup k n = findEntry k (allEntries n) := by
  induction h with
  | zero =>
    intro n lo hi k hh hb
    cases n with
    | leaf entries => rfl
    | internal _ _ => cases hh
  | succ h ih =>
    intro n lo hi k hh hb
    cases n with
    | leaf _ => cases hh
    | internal keys children =>
      obtain ⟨_, hch⟩ := hh
      simp only [lookup, allEntries]
      have hlist : ∀ (cs : List BNode) (ks : List Nat) (lo hi : Option Nat),
          (∀ c ∈ cs, HasHeight h c) →
          ChildrenBounded lo hi ks cs →
          lookupChildren k ks cs = findEntry k (allEntriesList cs) := by
        intro cs
        induction cs with
        | nil =>
          intro ks lo hi _ hcb
          cases ks <;> cases hcb
        | cons c cs' ihcs =>
          intro ks lo hi hcs hcb
          cases ks with
          | nil =>
            cases cs' with
            | nil =>
              simp only [lookupChildren, allEntriesList, List.append_nil]
              exact ih c lo hi k (hcs c (List.mem_cons_self ..)) hcb
            | cons _ _ => cases hcb
          | cons sep ks' =>
            obtain ⟨hgt, hlt, hc, hrest⟩ := hcb
            have hc_eq := ih c lo (some sep) k (hcs c (List.mem_cons_self ..)) hc
            have hr_eq := ihcs ks' (some sep) hi
              (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')) hrest
            have hc_rng := (nodeBounded_allEntries h c lo (some sep)
              (hcs c (List.mem_cons_self ..)) hc).2
            have hr_rng : ∀ e ∈ allEntriesList cs', InRange (some sep) hi e.key := by
              have hfake : NodeBounded (some sep) hi (.internal ks' cs') := hrest
              have hfakeH : HasHeight (h + 1) (.internal ks' cs') := by
                refine ⟨?_, fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')⟩
                have hlen := childrenBounded_length hrest
                intro hemp; simp [hemp] at hlen
              exact (nodeBounded_allEntries (h + 1) (.internal ks' cs') (some sep) hi hfakeH hfake).2
            simp only [lookupChildren, allEntriesList, findEntry_append]
            split
            · rename_i hlt_sep
              rw [hc_eq]
              have hr_none : findEntry k (allEntriesList cs') = none := by
                apply findEntry_none_of_forall_ne
                intro e he
                have hge : sep ≤ e.key := (hr_rng e he).1
                omega
              cases findEntry k (allEntries c) <;> simp [hr_none]
            · rename_i hnlt_sep
              have hc_none : findEntry k (allEntries c) = none := by
                apply findEntry_none_of_forall_ne
                intro e he
                have hlt_e : e.key < sep := (hc_rng e he).2
                omega
              rw [hc_none]
              exact hr_eq
      exact hlist children keys lo hi hch hb

/-! ## Section 6: Leaf Node Split (`splitLeaf`) & Soundness -/

/-- Outcome of splitting an overfull B+Tree node into two halves plus a promoted separator key. -/
structure SplitResult where
  left : BNode
  sep : Nat
  right : BNode
  deriving Repr

/-- B+Tree leaf split: partitions an overfull leaf (`2 * t` entries) into two halves
    of `t` entries each, copying up the right half's minimum key as the separator. -/
def splitLeaf (t : Nat) (entries : List Entry) : SplitResult :=
  let leftEntries := entries.take t
  let rightEntries := entries.drop t
  let sep := match rightEntries with
    | e :: _ => e.key
    | [] => 0
  { left := .leaf leftEntries, sep := sep, right := .leaf rightEntries }

theorem splitLeaf_allEntries (t : Nat) (entries : List Entry) :
    allEntries (splitLeaf t entries).left ++ allEntries (splitLeaf t entries).right = entries := by
  simp [splitLeaf, allEntries, List.take_append_drop]

theorem splitLeaf_height (t : Nat) (entries : List Entry) :
    HasHeight 0 (splitLeaf t entries).left ∧ HasHeight 0 (splitLeaf t entries).right := by
  simp [splitLeaf, HasHeight]

theorem splitLeaf_occupancy {t : Nat} {entries : List Entry}
    (ht : t ≥ 2) (hlen : entries.length = 2 * t) :
    ValidOccupancy t false (splitLeaf t entries).left ∧
    ValidOccupancy t false (splitLeaf t entries).right := by
  simp only [splitLeaf, ValidOccupancy, minKeys, maxKeys, List.length_take, List.length_drop, hlen]
  omega

theorem splitLeaf_bounded {t : Nat} {lo hi : Option Nat} {entries : List Entry}
    (ht : t ≥ 2) (hlen : entries.length = 2 * t)
    (hb : NodeBounded lo hi (.leaf entries)) :
    let res := splitLeaf t entries
    GtLo lo res.sep ∧ LtHi hi res.sep ∧
    NodeBounded lo (some res.sep) res.left ∧
    NodeBounded (some res.sep) hi res.right := by
  obtain ⟨hsort, hrng⟩ := hb
  have hsplit : entries.take t ++ entries.drop t = entries := List.take_append_drop t entries
  have htake_len : (entries.take t).length = t := by simp [hlen]; omega
  have hdrop_len : (entries.drop t).length = t := by simp [hlen]; omega
  cases hright : entries.drop t with
  | nil =>
    rw [hright] at hdrop_len
    simp at hdrop_len
    omega
  | cons r0 rs =>
    have hsort_app : StrictlySorted ((entries.take t).map Entry.key ++ (r0 :: rs).map Entry.key) := by
      rw [← List.map_append, ← hright, hsplit]
      exact hsort
    have ⟨hsort_l, hsort_r, hcross⟩ := strictlySorted_append_iff.mp hsort_app
    have hr0_mem : r0 ∈ entries := by
      rw [← hsplit, hright]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hleft_nonempty : entries.take t ≠ [] := by
      intro hemp
      rw [hemp] at htake_len
      simp at htake_len
      omega
    cases hleft : entries.take t with
    | nil => exact absurd hleft hleft_nonempty
    | cons l0 ls =>
      have hl0_mem : l0 ∈ entries := by
        rw [← hsplit, hleft]
        exact List.mem_append_left _ (List.mem_cons_self ..)
      have hl0_lt_r0 : l0.key < r0.key := by
        apply hcross l0.key
        · rw [hleft]; exact List.mem_cons_self ..
        · exact List.mem_cons_self ..
      simp only [splitLeaf, hright, NodeBounded]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact gtLo_of_geLo_lt (hrng l0 hl0_mem).1 hl0_lt_r0
      · exact (hrng r0 hr0_mem).2
      · refine ⟨hsort_l, ?_⟩
        intro e he
        have he_mem : e ∈ entries := by
          rw [← hsplit]
          exact List.mem_append_left _ he
        refine ⟨(hrng e he_mem).1, ?_⟩
        exact hcross e.key (List.mem_map_of_mem he) r0.key (List.mem_cons_self ..)
      · refine ⟨hsort_r, ?_⟩
        intro e he
        have he_mem : e ∈ entries := by
          rw [← hsplit, hright]
          exact List.mem_append_right _ he
        refine ⟨?_, (hrng e he_mem).2⟩
        cases he with
        | head => exact Nat.le_refl r0.key
        | tail _ hmem =>
          exact Nat.le_of_lt (strictlySorted_head_lt_mem hsort_r e.key (List.mem_map_of_mem hmem))

/-! ## Section 7: Internal Node Split (`splitInternal`) & Soundness -/

/-- B+Tree internal node split: partitions an overfull internal node (`2 * t` keys,
    `2 * t + 1` children) by moving up `keys[t]` as the separator, placing `t` keys /
    `t + 1` children in the left node and `t - 1` keys / `t` children in the right node. -/
def splitInternal (t : Nat) (keys : List Nat) (children : List BNode) : SplitResult :=
  let leftKeys := keys.take t
  let rightKeys := keys.drop (t + 1)
  let sep := match keys.drop t with
    | k :: _ => k
    | [] => 0
  let leftChildren := children.take (t + 1)
  let rightChildren := children.drop (t + 1)
  { left := .internal leftKeys leftChildren,
    sep := sep,
    right := .internal rightKeys rightChildren }

theorem splitInternal_allEntries (t : Nat) (keys : List Nat) (children : List BNode) :
    allEntries (splitInternal t keys children).left ++
      allEntries (splitInternal t keys children).right =
    allEntries (.internal keys children) := by
  simp only [splitInternal, allEntries, ← allEntriesList_append, List.take_append_drop]

theorem splitInternal_height {t h : Nat} {keys : List Nat} {children : List BNode}
    (ht : t ≥ 2) (hclen : children.length = 2 * t + 1)
    (hh : HasHeight (h + 1) (.internal keys children)) :
    HasHeight (h + 1) (splitInternal t keys children).left ∧
    HasHeight (h + 1) (splitInternal t keys children).right := by
  obtain ⟨_, hall⟩ := hh
  simp only [splitInternal, HasHeight]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hemp
    have hlen : (children.take (t + 1)).length = 0 := by simp [hemp]
    rw [List.length_take, hclen] at hlen
    omega
  · intro c hc
    exact hall c (List.mem_of_mem_take hc)
  · intro hemp
    have hlen : (children.drop (t + 1)).length = 0 := by simp [hemp]
    rw [List.length_drop, hclen] at hlen
    omega
  · intro c hc
    exact hall c (List.mem_of_mem_drop hc)

theorem splitInternal_occupancy {t : Nat} {keys : List Nat} {children : List BNode}
    (ht : t ≥ 2) (hklen : keys.length = 2 * t) (hclen : children.length = 2 * t + 1)
    (hch : ∀ c ∈ children, ValidOccupancy t false c) :
    ValidOccupancy t false (splitInternal t keys children).left ∧
    ValidOccupancy t false (splitInternal t keys children).right := by
  simp only [splitInternal, ValidOccupancy, minKeys, maxKeys, Bool.false_eq_true, ite_false,
    List.length_take, List.length_drop, hklen, hclen]
  refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩⟩
  · intro c hc
    exact hch c (List.mem_of_mem_take hc)
  · intro c hc
    exact hch c (List.mem_of_mem_drop hc)

/-- Core partitioning lemma for internal node splitting: splitting `ks1 ++ sep :: ks2`
    and `cs1 ++ cs2` (with `cs1.length = ks1.length + 1`) cleanly splits `ChildrenBounded`. -/
theorem childrenBounded_split {lo hi : Option Nat} {ks1 ks2 : List Nat} {sep : Nat}
    {cs1 cs2 : List BNode}
    (hlen : cs1.length = ks1.length + 1)
    (hcb : ChildrenBounded lo hi (ks1 ++ sep :: ks2) (cs1 ++ cs2)) :
    GtLo lo sep ∧ LtHi hi sep ∧
    ChildrenBounded lo (some sep) ks1 cs1 ∧
    ChildrenBounded (some sep) hi ks2 cs2 := by
  induction ks1 generalizing lo cs1 with
  | nil =>
    cases cs1 with
    | nil => simp at hlen
    | cons c cs1' =>
      cases cs1' with
      | nil =>
        simp only [List.nil_append, List.cons_append, ChildrenBounded] at hcb
        exact ⟨hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2⟩
      | cons _ _ => simp at hlen
  | cons k ks1' ih =>
    cases cs1 with
    | nil => simp at hlen
    | cons c cs1' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, ChildrenBounded] at hcb
      obtain ⟨hgt_k, hlt_k, hc, hrest⟩ := hcb
      obtain ⟨hgt_sep, hlt_sep, hleft, hright⟩ := ih hlen hrest
      refine ⟨gtLo_of_geLo_lt (gtLo_imp_geLo hgt_k) hgt_sep, hlt_sep, ?_, hright⟩
      exact ⟨hgt_k, hgt_sep, hc, hleft⟩

theorem splitInternal_bounded {t : Nat} {lo hi : Option Nat}
    {keys : List Nat} {children : List BNode}
    (ht : t ≥ 2) (hklen : keys.length = 2 * t) (hclen : children.length = 2 * t + 1)
    (hb : NodeBounded lo hi (.internal keys children)) :
    let res := splitInternal t keys children
    GtLo lo res.sep ∧ LtHi hi res.sep ∧
    NodeBounded lo (some res.sep) res.left ∧
    NodeBounded (some res.sep) hi res.right := by
  have hdrop_len : (keys.drop t).length = t := by simp [hklen]; omega
  cases hkd : keys.drop t with
  | nil =>
    rw [hkd] at hdrop_len
    simp at hdrop_len
    omega
  | cons sep ks2 =>
    have hks2_eq : keys.drop (t + 1) = ks2 := by
      have h1 : keys.drop (t + 1) = (keys.drop t).drop 1 := by
        rw [List.drop_drop, Nat.add_comm]
      rw [h1, hkd]
      rfl
    have hkeys_eq : keys.take t ++ sep :: ks2 = keys := by
      rw [← hkd, List.take_append_drop]
    have hcs_eq : children.take (t + 1) ++ children.drop (t + 1) = children :=
      List.take_append_drop (t + 1) children
    have hcs1_len : (children.take (t + 1)).length = (keys.take t).length + 1 := by
      simp only [List.length_take, hklen, hclen]; omega
    have hcb : ChildrenBounded lo hi (keys.take t ++ sep :: ks2)
        (children.take (t + 1) ++ children.drop (t + 1)) := by
      rw [hkeys_eq, hcs_eq]
      exact hb
    obtain ⟨hgt, hlt, hl, hr⟩ := childrenBounded_split hcs1_len hcb
    simp only [splitInternal, hkd, hks2_eq, NodeBounded]
    exact ⟨hgt, hlt, hl, hr⟩

/-! ## Section 8: Full Recursive Insertion, Parent Absorption, Root Split & Soundness -/

/-- Result of inserting an entry into a B+Tree subtree: either the node remains
    within occupancy bounds (`intact`) or it splits into two valid nodes plus a separator. -/
inductive InsertResult where
  | intact (node : BNode) : InsertResult
  | split (left : BNode) (sep : Nat) (right : BNode) : InsertResult
  deriving Repr

mutual
  /-- Insert an entry into a B+Tree node, splitting if it becomes overfull (`2 * t` keys). -/
  def insertNode (t : Nat) (e : Entry) : BNode → InsertResult
    | .leaf entries =>
      let entries' := insertEntry e entries
      if entries'.length ≤ maxKeys t then
        .intact (.leaf entries')
      else
        let s := splitLeaf t entries'
        .split s.left s.sep s.right
    | .internal keys children =>
      let (keys', children') := insertChildren t e keys children
      if keys'.length ≤ maxKeys t then
        .intact (.internal keys' children')
      else
        let s := splitInternal t keys' children'
        .split s.left s.sep s.right

  /-- Route an insertion into the appropriate child of an internal node and absorb any
      resulting child split into `(keys, children)`. -/
  def insertChildren (t : Nat) (e : Entry) :
      List Nat → List BNode → List Nat × List BNode
    | [], [c] =>
      match insertNode t e c with
      | .intact c' => ([], [c'])
      | .split l sep r => ([sep], [l, r])
    | k :: ks, c :: cs =>
      if e.key < k then
        match insertNode t e c with
        | .intact c' => (k :: ks, c' :: cs)
        | .split l sep r => (sep :: k :: ks, l :: r :: cs)
      else
        let (ks', cs') := insertChildren t e ks cs
        (k :: ks', c :: cs')
    | ks, cs => (ks, cs)
end

/-- Top-level B+Tree insertion: if the root splits, allocates a new root internal node
    with 1 separator key and 2 children, incrementing the tree height by 1. -/
def insert (t : Nat) (e : Entry) (tree : BPlusTree) : BPlusTree :=
  match insertNode t e tree.root with
  | .intact r => { root := r, height := tree.height }
  | .split l sep r => { root := .internal [sep] [l, r], height := tree.height + 1 }

/-- Batch insertion of a list of entries into a B+Tree. -/
def insertMany (t : Nat) (es : List Entry) (tree : BPlusTree) : BPlusTree :=
  es.foldl (fun acc e => insert t e acc) tree

/-- Predicate capturing full post-conditions of `insertNode` on a node of height `h`
    within bounds `[lo, hi)`. -/
def InsertPost (t h : Nat) (isRoot : Bool) (lo hi : Option Nat)
    (e : Entry) (orig : BNode) : InsertResult → Prop
  | .intact n' =>
    NodeBounded lo hi n' ∧
    HasHeight h n' ∧
    ValidOccupancy t isRoot n' ∧
    findEntry e.key (allEntries n') = some e.val ∧
    ∀ k, k ≠ e.key → findEntry k (allEntries n') = findEntry k (allEntries orig)
  | .split l sep r =>
    GtLo lo sep ∧ LtHi hi sep ∧
    NodeBounded lo (some sep) l ∧ NodeBounded (some sep) hi r ∧
    HasHeight h l ∧ HasHeight h r ∧
    ValidOccupancy t false l ∧ ValidOccupancy t false r ∧
    findEntry e.key (allEntries l ++ allEntries r) = some e.val ∧
    ∀ k, k ≠ e.key → findEntry k (allEntries l ++ allEntries r) = findEntry k (allEntries orig)

/-- Helper: `insertChildren` preserves `ChildrenBounded`, `HasHeight`, child occupancy,
    exact length increment (`+0` or `+1`), and exact lookup semantics. -/
theorem insertChildren_sound {t h : Nat} (e : Entry)
    (ih : ∀ (c : BNode) (lo hi : Option Nat),
      InRange lo hi e.key → NodeBounded lo hi c → HasHeight h c → ValidOccupancy t false c →
      InsertPost t h false lo hi e c (insertNode t e c)) :
    ∀ (ks : List Nat) (cs : List BNode) (lo hi : Option Nat),
      InRange lo hi e.key →
      ChildrenBounded lo hi ks cs →
      (∀ c ∈ cs, HasHeight h c) →
      (∀ c ∈ cs, ValidOccupancy t false c) →
      let (ks', cs') := insertChildren t e ks cs
      ChildrenBounded lo hi ks' cs' ∧
      (ks'.length = ks.length ∨ ks'.length = ks.length + 1) ∧
      cs'.length = ks'.length + 1 ∧
      (∀ c ∈ cs', HasHeight h c) ∧
      (∀ c ∈ cs', ValidOccupancy t false c) ∧
      findEntry e.key (allEntriesList cs') = some e.val ∧
      (∀ k, k ≠ e.key → findEntry k (allEntriesList cs') = findEntry k (allEntriesList cs)) := by
  intro ks
  induction ks with
  | nil =>
    intro cs lo hi he hcb hh hocc
    cases cs with
    | nil => cases hcb
    | cons c cs' =>
      cases cs' with
      | cons _ _ => cases hcb
      | nil =>
        have hpost := ih c lo hi he hcb
          (hh c (List.mem_cons_self ..)) (hocc c (List.mem_cons_self ..))
        simp only [insertChildren]
        cases hres : insertNode t e c with
        | intact c' =>
          rw [hres] at hpost
          obtain ⟨hb', hh', hocc', hself, hother⟩ := hpost
          refine ⟨hb', Or.inl rfl, rfl, ?_, ?_, ?_, ?_⟩
          · intro x hx; simp at hx; rw [hx]; exact hh'
          · intro x hx; simp at hx; rw [hx]; exact hocc'
          · simp [allEntriesList, hself]
          · intro k hne; simp [allEntriesList, hother k hne]
        | split l sep r =>
          rw [hres] at hpost
          obtain ⟨hgt, hlt, hbl, hbr, hhl, hhr, hoccl, hoccr, hself, hother⟩ := hpost
          refine ⟨⟨hgt, hlt, hbl, hbr⟩, Or.inr rfl, rfl, ?_, ?_, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            cases hx with
            | inl hx => rw [hx]; exact hhl
            | inr hx => rw [hx]; exact hhr
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            cases hx with
            | inl hx => rw [hx]; exact hoccl
            | inr hx => rw [hx]; exact hoccr
          · simp only [allEntriesList, List.append_nil]; exact hself
          · intro k hne; simp only [allEntriesList, List.append_nil]; exact hother k hne
  | cons k ks' ihks =>
    intro cs lo hi he hcb hh hocc
    cases cs with
    | nil => cases hcb
    | cons c cs' =>
      obtain ⟨hgt_k, hlt_k, hbc, hbrest⟩ := hcb
      have hhc : HasHeight h c := hh c (List.mem_cons_self ..)
      have hhrest : ∀ x ∈ cs', HasHeight h x := fun x hx => hh x (List.mem_cons_of_mem c hx)
      have hoccc : ValidOccupancy t false c := hocc c (List.mem_cons_self ..)
      have hoccrest : ∀ x ∈ cs', ValidOccupancy t false x :=
        fun x hx => hocc x (List.mem_cons_of_mem c hx)
      simp only [insertChildren]
      split
      · rename_i hlt_ek
        have hec : InRange lo (some k) e.key := ⟨he.1, hlt_ek⟩
        have hpost := ih c lo (some k) hec hbc hhc hoccc
        cases hres : insertNode t e c with
        | intact c' =>
          rw [hres] at hpost
          obtain ⟨hb', hh', hocc', hself, hother⟩ := hpost
          have hlen_cs' : cs'.length = ks'.length + 1 := childrenBounded_length hbrest
          refine ⟨⟨hgt_k, hlt_k, hb', hbrest⟩, Or.inl rfl, by simp [hlen_cs'], ?_, ?_, ?_, ?_⟩
          · intro x hx
            cases hx with
            | head => exact hh'
            | tail _ hm => exact hhrest x hm
          · intro x hx
            cases hx with
            | head => exact hocc'
            | tail _ hm => exact hoccrest x hm
          · simp only [allEntriesList, findEntry_append, hself]
          · intro q hne
            simp only [allEntriesList, findEntry_append, hother q hne]
        | split l sep r =>
          rw [hres] at hpost
          obtain ⟨hgt_s, hlt_s, hbl, hbr, hhl, hhr, hoccl, hoccr, hself, hother⟩ := hpost
          have hlen_cs' : cs'.length = ks'.length + 1 := childrenBounded_length hbrest
          refine ⟨⟨hgt_s, ltHi_of_lt hlt_s hlt_k, hbl, ⟨hlt_s, hlt_k, hbr, hbrest⟩⟩,
            Or.inr rfl, by simp [hlen_cs'], ?_, ?_, ?_, ?_⟩
          · intro x hx
            cases hx with
            | head => exact hhl
            | tail _ hm =>
              cases hm with
              | head => exact hhr
              | tail _ hm2 => exact hhrest x hm2
          · intro x hx
            cases hx with
            | head => exact hoccl
            | tail _ hm =>
              cases hm with
              | head => exact hoccr
              | tail _ hm2 => exact hoccrest x hm2
          · simp only [allEntriesList, ← List.append_assoc, findEntry_append, hself]
          · intro q hne
            simp only [allEntriesList, ← List.append_assoc, findEntry_append, hother q hne]
      · rename_i hnlt_ek
        have hge_ek : k ≤ e.key := Nat.le_of_not_lt hnlt_ek
        have herest : InRange (some k) hi e.key := ⟨hge_ek, he.2⟩
        have hsub := ihks cs' (some k) hi herest hbrest hhrest hoccrest
        obtain ⟨hb', hlen_ks, hlen_cs, hh', hocc', hself, hother⟩ := hsub
        have hc_none_e : findEntry e.key (allEntries c) = none := by
          apply findEntry_none_of_forall_ne
          intro x hx
          have hx_lt : x.key < k := (nodeBounded_allEntries h c lo (some k) hhc hbc).2 x hx |>.2
          omega
        refine ⟨⟨hgt_k, hlt_k, hbc, hb'⟩, ?_, by simp [hlen_cs], ?_, ?_, ?_, ?_⟩
        · cases hlen_ks with
          | inl h0 => exact Or.inl (by simp [h0])
          | inr h1 => exact Or.inr (by simp [h1])
        · intro x hx
          cases hx with
          | head => exact hhc
          | tail _ hm => exact hh' x hm
        · intro x hx
          cases hx with
          | head => exact hoccc
          | tail _ hm => exact hocc' x hm
        · simp only [allEntriesList, findEntry_append, hc_none_e, hself]
        · intro q hne
          simp only [allEntriesList, findEntry_append, hother q hne]

/-- Full recursive preservation theorem for `insertNode`: preserves sortedness,
    `[lo, hi)` bounds, uniform height `h`, occupancy bounds, and exact lookup semantics. -/
theorem insertNode_sound {t : Nat} (ht : t ≥ 2) (h : Nat) :
    ∀ (n : BNode) (isRoot : Bool) (lo hi : Option Nat) (e : Entry),
      InRange lo hi e.key →
      NodeBounded lo hi n →
      HasHeight h n →
      ValidOccupancy t isRoot n →
      InsertPost t h isRoot lo hi e n (insertNode t e n) := by
  induction h with
  | zero =>
    intro n isRoot lo hi e he hb hh hocc
    cases n with
    | internal _ _ => cases hh
    | leaf entries =>
      obtain ⟨hsort, hrng⟩ := hb
      have hsort' := insertEntry_sorted e entries hsort
      have hrng' := insertEntry_inRange e entries he hrng
      have hlen_b := insertEntry_length_bounds e entries
      have hself := findEntry_insertEntry_self e entries hsort
      have hother : ∀ k, k ≠ e.key → findEntry k (insertEntry e entries) = findEntry k entries :=
        fun k hne => findEntry_insertEntry_other e k entries hne
      simp only [insertNode]
      split
      · rename_i hle
        refine ⟨⟨hsort', hrng'⟩, trivial, ?_, hself, hother⟩
        cases isRoot with
        | true => simp only [ValidOccupancy]; exact hle
        | false =>
          simp only [ValidOccupancy] at hocc ⊢
          obtain ⟨hmin, _⟩ := hocc
          exact ⟨Nat.le_trans hmin hlen_b.1, hle⟩
      · rename_i hgt
        have hmax_orig : entries.length ≤ maxKeys t := by
          cases isRoot with
          | true => simp only [ValidOccupancy] at hocc; exact hocc
          | false => simp only [ValidOccupancy] at hocc; exact hocc.2
        have hoverfull : (insertEntry e entries).length = 2 * t := by
          simp only [maxKeys] at hgt hmax_orig
          omega
        have hsb := splitLeaf_bounded ht hoverfull ⟨hsort', hrng'⟩
        have hsh := splitLeaf_height t (insertEntry e entries)
        have hso := splitLeaf_occupancy ht hoverfull
        have hsa := splitLeaf_allEntries t (insertEntry e entries)
        refine ⟨hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2, hsh.1, hsh.2, hso.1, hso.2, ?_, ?_⟩
        · rw [hsa]; exact hself
        · intro k hne; rw [hsa]; exact hother k hne
  | succ h ih =>
    intro n isRoot lo hi e he hb hh hocc
    cases n with
    | leaf _ => cases hh
    | internal keys children =>
      obtain ⟨_, hch⟩ := hh
      simp only [ValidOccupancy] at hocc
      obtain ⟨hmin_k, hmax_k, _, hocc_c⟩ := hocc
      have hsub := insertChildren_sound e
        (fun c lo' hi' he' hb' hh' hocc' => ih c false lo' hi' e he' hb' hh' hocc')
        keys children lo hi he hb hch hocc_c
      simp only [insertNode]
      rcases hsub with ⟨hb', hlen_ks, hlen_cs, hh', hocc', hself, hother⟩
      split
      · rename_i hle
        refine ⟨hb', ⟨?_, hh'⟩, ?_, hself, hother⟩
        · intro hemp; simp [hemp] at hlen_cs
        · simp only [ValidOccupancy]
          refine ⟨?_, hle, hlen_cs, hocc'⟩
          cases hlen_ks with
          | inl h0 => omega
          | inr h1 => omega
      · rename_i hgt
        have hoverfull_k : (insertChildren t e keys children).1.length = 2 * t := by
          simp only [maxKeys] at hgt hmax_k
          cases hlen_ks with
          | inl h0 => omega
          | inr h1 => omega
        have hoverfull_c : (insertChildren t e keys children).2.length = 2 * t + 1 := by
          omega
        have hhh : HasHeight (h + 1)
            (.internal (insertChildren t e keys children).1 (insertChildren t e keys children).2) := by
          refine ⟨?_, hh'⟩
          intro hemp; simp [hemp] at hoverfull_c
        have hsb := splitInternal_bounded ht hoverfull_k hoverfull_c hb'
        have hsh := splitInternal_height ht hoverfull_c hhh
        have hso := splitInternal_occupancy ht hoverfull_k hoverfull_c hocc'
        have hsa := splitInternal_allEntries t
          (insertChildren t e keys children).1 (insertChildren t e keys children).2
        refine ⟨hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2, hsh.1, hsh.2, hso.1, hso.2, ?_, ?_⟩
        · rw [hsa]; exact hself
        · intro k hne; rw [hsa]; exact hother k hne

/-- Root split & top-level insertion preservation theorem:
    `insert t e tree` preserves `ValidBPlusTree`, increases height by at most 1 (only
    on root split), preserves uniform leaf depth, and updates exactly `e.key ↦ e.val`. -/
theorem insert_sound {t : Nat} {tree : BPlusTree} (e : Entry)
    (hv : ValidBPlusTree t tree) :
    let tree' := insert t e tree
    ValidBPlusTree t tree' ∧
    (tree'.height = tree.height ∨ tree'.height = tree.height + 1) ∧
    lookup e.key tree'.root = some e.val ∧
    ∀ k, k ≠ e.key → lookup k tree'.root = lookup k tree.root := by
  obtain ⟨ht, hb, hh, hocc⟩ := hv
  have he : InRange none none e.key := ⟨trivial, trivial⟩
  have hpost := insertNode_sound ht tree.height tree.root true none none e he hb hh hocc
  simp only [insert]
  cases hres : insertNode t e tree.root with
  | intact r =>
    rw [hres] at hpost
    obtain ⟨hb', hh', hocc', hself, hother⟩ := hpost
    have hv' : ValidBPlusTree t { root := r, height := tree.height } := ⟨ht, hb', hh', hocc'⟩
    refine ⟨hv', Or.inl rfl, ?_, ?_⟩
    · rw [lookup_eq_findEntry_allEntries tree.height r none none e.key hh' hb']
      exact hself
    · intro k hne
      rw [lookup_eq_findEntry_allEntries tree.height r none none k hh' hb',
          lookup_eq_findEntry_allEntries tree.height tree.root none none k hh hb]
      exact hother k hne
  | split l sep r =>
    rw [hres] at hpost
    obtain ⟨hgt, hlt, hbl, hbr, hhl, hhr, hoccl, hoccr, hself, hother⟩ := hpost
    have hb_new : NodeBounded none none (.internal [sep] [l, r]) :=
      ⟨trivial, trivial, hbl, hbr⟩
    have hh_new : HasHeight (tree.height + 1) (.internal [sep] [l, r]) := by
      refine ⟨by simp, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      cases hx with
      | inl hx => rw [hx]; exact hhl
      | inr hx => rw [hx]; exact hhr
    have hocc_new : ValidOccupancy t true (.internal [sep] [l, r]) := by
      simp only [ValidOccupancy]
      refine ⟨by simp, by simp [maxKeys]; omega, by simp, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      cases hx with
      | inl hx => rw [hx]; exact hoccl
      | inr hx => rw [hx]; exact hoccr
    have hv' : ValidBPlusTree t { root := .internal [sep] [l, r], height := tree.height + 1 } :=
      ⟨ht, hb_new, hh_new, hocc_new⟩
    refine ⟨hv', Or.inr rfl, ?_, ?_⟩
    · rw [lookup_eq_findEntry_allEntries (tree.height + 1) _ none none e.key hh_new hb_new]
      simp only [allEntries, allEntriesList, List.append_nil]
      exact hself
    · intro k hne
      rw [lookup_eq_findEntry_allEntries (tree.height + 1) _ none none k hh_new hb_new,
          lookup_eq_findEntry_allEntries tree.height tree.root none none k hh hb]
      simp only [allEntries, allEntriesList, List.append_nil]
      exact hother k hne

/-- Multi-step batch insertion preserves `ValidBPlusTree` across arbitrary entry streams. -/
theorem insertMany_valid {t : Nat} (es : List Entry) {tree : BPlusTree}
    (hv : ValidBPlusTree t tree) :
    ValidBPlusTree t (insertMany t es tree) := by
  induction es generalizing tree with
  | nil => exact hv
  | cons e es ih =>
    simp only [insertMany, List.foldl_cons]
    exact ih (insert_sound e hv).1

/-! ## Section 9: Exponential Leaf-Count & Entry-Count Lower Bounds (Logarithmic Height) -/

theorem leafCountList_lower_bound {cs : List BNode} {m : Nat}
    (hall : ∀ c ∈ cs, m ≤ leafCount c) :
    cs.length * m ≤ leafCountList cs := by
  induction cs with
  | nil => simp [leafCountList]
  | cons c cs' ih =>
    have hc := hall c (List.mem_cons_self ..)
    have hrest := ih (fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
    simp only [List.length_cons, leafCountList, Nat.add_mul, Nat.one_mul]
    omega

theorem allEntriesList_length_lower_bound {cs : List BNode} {m : Nat}
    (hall : ∀ c ∈ cs, m ≤ (allEntries c).length) :
    cs.length * m ≤ (allEntriesList cs).length := by
  induction cs with
  | nil => simp [allEntriesList]
  | cons c cs' ih =>
    have hc := hall c (List.mem_cons_self ..)
    have hrest := ih (fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
    simp only [List.length_cons, allEntriesList, List.length_append, Nat.add_mul, Nat.one_mul]
    omega

/-- Every non-root B+Tree subtree of order `t ≥ 2` and height `h` has at least `t^h` leaves. -/
theorem leafCount_nonroot_lower_bound {t : Nat} (ht : t ≥ 2) (h : Nat) :
    ∀ (n : BNode), HasHeight h n → ValidOccupancy t false n → t ^ h ≤ leafCount n := by
  induction h with
  | zero =>
    intro n hh _
    cases n with
    | leaf _ => simp [leafCount]
    | internal _ _ => cases hh
  | succ h ih =>
    intro n hh hocc
    cases n with
    | leaf _ => cases hh
    | internal keys children =>
      obtain ⟨_, hch⟩ := hh
      simp only [ValidOccupancy, Bool.false_eq_true, ite_false, minKeys] at hocc
      obtain ⟨hmin, _, hclen, hocc_c⟩ := hocc
      have hsub : children.length * t ^ h ≤ leafCountList children :=
        leafCountList_lower_bound (fun c hc => ih c (hch c hc) (hocc_c c hc))
      have hlen_ge : t ≤ children.length := by omega
      have hmul : t * t ^ h ≤ children.length * t ^ h := Nat.mul_le_mul_right (t ^ h) hlen_ge
      have hpow : t ^ (h + 1) = t * t ^ h := by
        rw [Nat.pow_succ, Nat.mul_comm]
      simp only [leafCount]
      omega

/-- Every non-root B+Tree subtree of order `t ≥ 2` and height `h` stores at least
    `(t - 1) * t^h` entries. -/
theorem entryCount_nonroot_lower_bound {t : Nat} (ht : t ≥ 2) (h : Nat) :
    ∀ (n : BNode), HasHeight h n → ValidOccupancy t false n →
      (t - 1) * t ^ h ≤ (allEntries n).length := by
  induction h with
  | zero =>
    intro n hh hocc
    cases n with
    | leaf entries =>
      simp only [ValidOccupancy, minKeys] at hocc
      simp only [Nat.pow_zero, Nat.mul_one, allEntries]
      exact hocc.1
    | internal _ _ => cases hh
  | succ h ih =>
    intro n hh hocc
    cases n with
    | leaf _ => cases hh
    | internal keys children =>
      obtain ⟨_, hch⟩ := hh
      simp only [ValidOccupancy, Bool.false_eq_true, ite_false, minKeys] at hocc
      obtain ⟨hmin, _, hclen, hocc_c⟩ := hocc
      have hsub : children.length * ((t - 1) * t ^ h) ≤ (allEntriesList children).length :=
        allEntriesList_length_lower_bound (fun c hc => ih c (hch c hc) (hocc_c c hc))
      have hlen_ge : t ≤ children.length := by omega
      have hmul : t * ((t - 1) * t ^ h) ≤ children.length * ((t - 1) * t ^ h) :=
        Nat.mul_le_mul_right _ hlen_ge
      have hpow : (t - 1) * t ^ (h + 1) = t * ((t - 1) * t ^ h) := by
        rw [Nat.pow_succ]
        calc
          (t - 1) * (t ^ h * t) = ((t - 1) * t ^ h) * t := by rw [Nat.mul_assoc]
          _ = t * ((t - 1) * t ^ h) := by rw [Nat.mul_comm]
      simp only [allEntries]
      omega

/-- Logarithmic height balance certificate: any valid B+Tree of order `t ≥ 2` and
    height `h ≥ 1` has at least `2 * t^(h - 1)` leaves and at least
    `2 * (t - 1) * t^(h - 1)` stored entries. -/
theorem validBPlusTree_exponential_capacity {t : Nat} {tree : BPlusTree}
    (hv : ValidBPlusTree t tree) (hpos : tree.height ≥ 1) :
    2 * t ^ (tree.height - 1) ≤ leafCount tree.root ∧
    2 * (t - 1) * t ^ (tree.height - 1) ≤ (allEntries tree.root).length := by
  obtain ⟨ht, _, hh, hocc⟩ := hv
  cases h : tree.height with
  | zero => omega
  | succ h' =>
    rw [h] at hh
    cases hroot : tree.root with
    | leaf _ => rw [hroot] at hh; cases hh
    | internal keys children =>
      rw [hroot] at hh hocc
      obtain ⟨_, hch⟩ := hh
      simp only [ValidOccupancy, ite_true] at hocc
      obtain ⟨hmin, _, hclen, hocc_c⟩ := hocc
      have hlen_ge : 2 ≤ children.length := by omega
      have hlc : children.length * t ^ h' ≤ leafCountList children :=
        leafCountList_lower_bound (fun c hc => leafCount_nonroot_lower_bound ht h' c (hch c hc) (hocc_c c hc))
      have hec : children.length * ((t - 1) * t ^ h') ≤ (allEntriesList children).length :=
        allEntriesList_length_lower_bound
          (fun c hc => entryCount_nonroot_lower_bound ht h' c (hch c hc) (hocc_c c hc))
      have hlc2 : 2 * t ^ h' ≤ children.length * t ^ h' := Nat.mul_le_mul_right _ hlen_ge
      have hec2 : 2 * ((t - 1) * t ^ h') ≤ children.length * ((t - 1) * t ^ h') :=
        Nat.mul_le_mul_right _ hlen_ge
      simp only [Nat.add_sub_cancel, leafCount, allEntries]
      refine ⟨Nat.le_trans hlc2 hlc, ?_⟩
      rw [Nat.mul_assoc]
      exact Nat.le_trans hec2 hec

/-! ## Section 10: Negative-Control Counterexample & Refutation Theorems -/

/-- Negative Control 1: Promoting the last key of the left leaf (instead of the first
    key of the right leaf) as separator violates `NodeBounded` because the left leaf
    contains a key equal to `sep` (not strictly `< sep`). -/
theorem neg_control_1_wrong_leaf_separator_breaks_bounds :
    let leftLeaf := BNode.leaf [⟨10, 1⟩, ⟨20, 2⟩]
    let rightLeaf := BNode.leaf [⟨30, 3⟩, ⟨40, 4⟩]
    let badSep := 20
    ¬ NodeBounded none none (.internal [badSep] [leftLeaf, rightLeaf]) := by
  dsimp only
  intro hb
  have hleft := hb.2.2.1
  have h20 := hleft.2 ⟨20, 2⟩ (by simp)
  have hlt : 20 < 20 := h20.2
  omega

/-- Negative Control 2: An unbalanced leaf split of `2 * t = 6` entries (`t = 3`,
    `minKeys = 2`, `maxKeys = 5`) into `1` and `5` entries violates the non-root
    occupancy lower bound `minKeys 3 = 2`. -/
theorem neg_control_2_unbalanced_split_violates_occupancy :
    let badLeft := BNode.leaf [⟨10, 1⟩]
    ¬ ValidOccupancy 3 false badLeft := by
  dsimp only
  intro hocc
  simp [ValidOccupancy, minKeys] at hocc

/-- Negative Control 3: An internal node whose left child is a leaf (height 0) and
    whose right child is an internal node (height 1) cannot satisfy `HasHeight h`
    for ANY `h : Nat`, refuting uniform leaf depth. -/
theorem neg_control_3_uneven_child_depth_breaks_uniform_height :
    let uneven := BNode.internal [50]
      [BNode.leaf [⟨10, 1⟩],
       BNode.internal [70] [BNode.leaf [⟨60, 2⟩], BNode.leaf [⟨80, 3⟩]]]
    ∀ h : Nat, ¬ HasHeight h uneven := by
  dsimp only
  intro h hh
  cases h with
  | zero => cases hh
  | succ h' =>
    have h0 := hh.2 (BNode.leaf [⟨10, 1⟩]) (by simp)
    have h1 := hh.2 (BNode.internal [70] [BNode.leaf [⟨60, 2⟩], BNode.leaf [⟨80, 3⟩]]) (by simp)
    cases h' with
    | zero => cases h1
    | succ h'' => cases h0

/-- Negative Control 4: Copying up the promoted separator key into the right child of
    an internal node split (instead of moving it up) violates `ChildrenBounded` because
    the right internal node's first key is not strictly greater than `sep`. -/
theorem neg_control_4_internal_copy_up_breaks_bounds :
    let lChild := BNode.internal [10] [BNode.leaf [⟨5, 1⟩], BNode.leaf [⟨15, 2⟩]]
    let badRChild := BNode.internal [20, 30]
      [BNode.leaf [⟨20, 3⟩], BNode.leaf [⟨25, 4⟩], BNode.leaf [⟨35, 5⟩]]
    let sep := 20
    ¬ NodeBounded none none (.internal [sep] [lChild, badRChild]) := by
  dsimp only
  intro hb
  have hright := hb.2.2.2
  have hgt : 20 < 20 := hright.1
  omega

/-- Negative Control 5: A leaf with unsorted/inverted keys violates `NodeBounded`
    and causes `StrictlySorted` to fail. -/
theorem neg_control_5_unsorted_leaf_breaks_nodeBounded :
    let badLeaf := BNode.leaf [⟨30, 1⟩, ⟨10, 2⟩]
    ¬ NodeBounded none none badLeaf := by
  dsimp only
  intro hb
  have hlt : 30 < 10 := hb.1.1
  omega

/-! ## Section 11: Master Soundness Theorem & Zero-Trust Axiom Verification -/

/-- Master Soundness Theorem for B+Tree Leaf/Internal Node Split & Height Balance:
    Bundles leaf split soundness, internal split soundness, root split & recursive
    insertion soundness, uniform leaf depth preservation, exact lookup equivalence,
    batch insertion preservation, and exponential minimum leaf/entry capacity. -/
theorem bplustree_split_height_balance_master_soundness :
    -- (1) Leaf split preserves sortedness, [lo, hi) partitioning, occupancy [t-1, 2t-1],
    --     uniform depth 0, and exact entry concatenation
    (∀ (t : Nat) (lo hi : Option Nat) (entries : List Entry),
      t ≥ 2 → entries.length = 2 * t → NodeBounded lo hi (.leaf entries) →
      let res := splitLeaf t entries
      GtLo lo res.sep ∧ LtHi hi res.sep ∧
      NodeBounded lo (some res.sep) res.left ∧ NodeBounded (some res.sep) hi res.right ∧
      ValidOccupancy t false res.left ∧ ValidOccupancy t false res.right ∧
      HasHeight 0 res.left ∧ HasHeight 0 res.right ∧
      allEntries res.left ++ allEntries res.right = entries) ∧
    -- (2) Internal split preserves sortedness, [lo, hi) partitioning, occupancy [t-1, 2t-1],
    --     uniform height h+1, and exact flattened entries
    (∀ (t h : Nat) (lo hi : Option Nat) (keys : List Nat) (children : List BNode),
      t ≥ 2 → keys.length = 2 * t → children.length = 2 * t + 1 →
      NodeBounded lo hi (.internal keys children) →
      HasHeight (h + 1) (.internal keys children) →
      (∀ c ∈ children, ValidOccupancy t false c) →
      let res := splitInternal t keys children
      GtLo lo res.sep ∧ LtHi hi res.sep ∧
      NodeBounded lo (some res.sep) res.left ∧ NodeBounded (some res.sep) hi res.right ∧
      ValidOccupancy t false res.left ∧ ValidOccupancy t false res.right ∧
      HasHeight (h + 1) res.left ∧ HasHeight (h + 1) res.right ∧
      allEntries res.left ++ allEntries res.right = allEntries (.internal keys children)) ∧
    -- (3) Full recursive insertion (including cascading splits and root split) preserves
    --     ValidBPlusTree, uniform leaf depth, height monotonicity (h or h+1), and exact lookup
    (∀ (t : Nat) (tree : BPlusTree) (e : Entry),
      ValidBPlusTree t tree →
      let tree' := insert t e tree
      ValidBPlusTree t tree' ∧
      (tree'.height = tree.height ∨ tree'.height = tree.height + 1) ∧
      (∀ d ∈ leafDepths 0 tree'.root, d = tree'.height) ∧
      lookup e.key tree'.root = some e.val ∧
      ∀ k, k ≠ e.key → lookup k tree'.root = lookup k tree.root) ∧
    -- (4) Batch insertion preserves ValidBPlusTree across arbitrary entry streams
    (∀ (t : Nat) (es : List Entry) (tree : BPlusTree),
      ValidBPlusTree t tree → ValidBPlusTree t (insertMany t es tree)) ∧
    -- (5) Logarithmic height balance: height h ≥ 1 guarantees ≥ 2 * t^(h - 1) leaves
    --     and ≥ 2 * (t - 1) * t^(h - 1) entries
    (∀ (t : Nat) (tree : BPlusTree),
      ValidBPlusTree t tree → tree.height ≥ 1 →
      2 * t ^ (tree.height - 1) ≤ leafCount tree.root ∧
      2 * (t - 1) * t ^ (tree.height - 1) ≤ (allEntries tree.root).length) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t lo hi entries ht hlen hb
    have hsb := splitLeaf_bounded ht hlen hb
    have hso := splitLeaf_occupancy ht hlen
    have hsh := splitLeaf_height t entries
    have hsa := splitLeaf_allEntries t entries
    exact ⟨hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2, hso.1, hso.2, hsh.1, hsh.2, hsa⟩
  · intro t h lo hi keys children ht hklen hclen hb hh hocc
    have hsb := splitInternal_bounded ht hklen hclen hb
    have hso := splitInternal_occupancy ht hklen hclen hocc
    have hsh := splitInternal_height ht hclen hh
    have hsa := splitInternal_allEntries t keys children
    exact ⟨hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2, hso.1, hso.2, hsh.1, hsh.2, hsa⟩
  · intro t tree e hv
    have ⟨hv', hh', hself, hother⟩ := insert_sound e hv
    have hunif := (validBPlusTree_uniform_leaf_depth hv').2
    exact ⟨hv', hh', hunif, hself, hother⟩
  · intro t es tree hv
    exact insertMany_valid es hv
  · intro t tree hv hpos
    exact validBPlusTree_exponential_capacity hv hpos

#print axioms ZedVerify.BPlusTreeSplitHeightBalanceSound.bplustree_split_height_balance_master_soundness

end ZedVerify.BPlusTreeSplitHeightBalanceSound
