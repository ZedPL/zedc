/-
  Wave 90 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BplusTreeMvccSnapshotIsolationSound.lean

  B+Tree MVCC Version-Chain Snapshot Isolation Soundness:
  Formalizes an executable B+Tree index storing per-key Multi-Version
  Concurrency Control (MVCC) version chains alongside a transaction table,
  snapshot descriptor, state-transition system (`Step` / `StepStar`), range
  scans, B+Tree leaf splits, and version-chain garbage collection, proving:

    1. B+Tree structural routing soundness (`bplusLookupChain_eq_findSlot`):
       every bounded B+Tree routes point lookups to the exact slot in its
       strictly sorted flattened leaf sequence (`allSlots`), and
       `bplusPrependVersion` / `splitLeafNode` preserve `BPlusBounded` and
       exact lookup semantics.
    2. Version-chain visibility & maximality (`resolveChain_max_visible`):
       scanning a strictly descending version chain newest-first selects the
       unique maximum-txId visible committed version, masking older versions
       under both live updates and delete tombstones.
    3. Zero dirty reads (`bplusRead_no_dirty_read`, `resolveChain_no_dirty_read`):
       no read transaction can ever observe a version created by an active or
       aborted transaction.
    4. Consistent prefix of committed transaction IDs
       (`visible_txids_exact_prefix_at_snapshot`,
       `prefix_snapshot_exact_committed_prefix`):
       for any snapshot `snap := takeSnapshot S0 readerId`, across ANY future
       reachable state `S1` (`StepStar S0 S1`), a version is visible to `snap`
       if and only if its creator was committed in the prefix `< S0.nextTxId`
       at the exact instant `snap` was taken.
    5. Zero non-repeatable reads & zero phantoms (`repeatable_read_step`,
       `repeatable_read_star`, `range_scan_no_phantoms_star`):
       concurrent `beginTxn`, `writeKey`, `commitTxn`, `abortTxn`, and B+Tree
       `splitLeaf` transitions never alter `bplusRead` or `bplusRangeScan`
       results for any previously taken snapshot.
    6. Garbage collection (vacuum) soundness (`gcChain_preserves_resolve`):
       pruning versions strictly behind a committed version visible to all
       active snapshots preserves exact `resolveChain` outcomes.
    7. Six concrete negative-control refutation theorems (`¬ ...`) proving
       every guard (commit status check, active-set exclusion, watermark
       upper bound, descending chain order, safe GC barrier, and B+Tree
       separator ordering) is strictly necessary.
    8. Six executable `rfl` / `decide` witnesses exercising multi-leaf B+Tree
       MVCC reads, concurrent commits, tombstones, range scans, leaf splits,
       and vacuum pruning.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/BplusTreeMvccSnapshotIsolationSound.lean
-/

namespace ZedVerify.BplusTreeMvccSnapshotIsolationSound

/-! ## Section 1: Core MVCC Types, Transaction Table & Snapshots -/

abbrev TxId := Nat
abbrev Key := Nat
abbrev Val := Nat

/-- Lifecycle state of a transaction in the MVCC transaction table. -/
inductive TxStatus where
  | active
  | committed
  | aborted
  deriving Repr, DecidableEq

/-- Value payload stored in a version node (live value or delete tombstone). -/
inductive Payload where
  | live (val : Val)
  | tombstone
  deriving Repr, DecidableEq

/-- A single version node in a key's MVCC version chain. -/
structure Version where
  txId : TxId
  payload : Payload
  deriving Repr, DecidableEq

/-- Association-list transaction table mapping transaction IDs to statuses. -/
abbrev TxTable := List (TxId × TxStatus)

/-- Look up the most recent recorded status for `tid` in `tbl`. -/
def lookupTx : TxTable → TxId → Option TxStatus
  | [], _ => none
  | (t, st) :: rest, tid => if t == tid then some st else lookupTx rest tid

/-- Executable predicate: `tid` is committed in `tbl`. -/
def isCommitted (tbl : TxTable) (tid : TxId) : Bool :=
  lookupTx tbl tid == some .committed

/-- Executable predicate: `tid` is active (in-flight) in `tbl`. -/
def isActive (tbl : TxTable) (tid : TxId) : Bool :=
  lookupTx tbl tid == some .active

/-- Executable predicate: `tid` is aborted in `tbl`. -/
def isAborted (tbl : TxTable) (tid : TxId) : Bool :=
  lookupTx tbl tid == some .aborted

/-- Update (or prepend) the status of `tid` in `tbl`. -/
def setTxStatus (tbl : TxTable) (tid : TxId) (st : TxStatus) : TxTable :=
  (tid, st) :: tbl

/-- Collect all currently active transaction IDs from `tbl`. -/
def activeTxIdsAux : TxTable → TxTable → List TxId
  | _, [] => []
  | full, (t, _) :: rest =>
    if isActive full t && !(activeTxIdsAux full rest).contains t then
      t :: activeTxIdsAux full rest
    else
      activeTxIdsAux full rest

def activeTxIds (tbl : TxTable) : List TxId :=
  activeTxIdsAux tbl tbl

/-- A read snapshot taken at a point in time.
    - `readerId`: identifier of the reading transaction.
    - `watermark`: exclusive upper bound (`nextTxId` at snapshot creation).
    - `activeSet`: all transactions `< watermark` that were active at snapshot creation. -/
structure Snapshot where
  readerId : TxId
  watermark : TxId
  activeSet : List TxId
  deriving Repr, DecidableEq

/-- MVCC snapshot visibility predicate for a version `v`. -/
def isVisible (tbl : TxTable) (snap : Snapshot) (v : Version) : Bool :=
  decide (v.txId < snap.watermark) && !(snap.activeSet.contains v.txId) && isCommitted tbl v.txId

/-- Walk a newest-first version chain and return the first visible version. -/
def resolveChain (tbl : TxTable) (snap : Snapshot) : List Version → Option Version
  | [] => none
  | v :: rest =>
    if isVisible tbl snap v then some v else resolveChain tbl snap rest

/-- Extract the visible live value (if any) from a version chain. -/
def visibleValue (tbl : TxTable) (snap : Snapshot) (chain : List Version) : Option Val :=
  match resolveChain tbl snap chain with
  | some v =>
    match v.payload with
    | .live val => some val
    | .tombstone => none
  | none => none

/-! ## Section 2: B+Tree Index Storing Per-Key MVCC Version Chains -/

/-- A B+Tree leaf slot binding a key to its newest-first MVCC version chain. -/
structure LeafSlot where
  key : Key
  chain : List Version
  deriving Repr, DecidableEq

/-- A B+Tree node: either a leaf of sorted `LeafSlot`s or an internal router node. -/
inductive BPlusNode where
  | leaf (slots : List LeafSlot)
  | internal (seps : List Key) (children : List BPlusNode)
  deriving Repr

/-- Find a key's version chain in a list of leaf slots. -/
def findSlot (k : Key) : List LeafSlot → Option (List Version)
  | [] => none
  | s :: rest => if s.key == k then some s.chain else findSlot k rest

/- Point lookup of a key's MVCC version chain in a B+Tree (structurally recursive). -/
mutual
  def bplusLookupChain (k : Key) : BPlusNode → Option (List Version)
    | .leaf slots => findSlot k slots
    | .internal seps children => bplusLookupChildren k seps children

  def bplusLookupChildren (k : Key) : List Key → List BPlusNode → Option (List Version)
    | [], [c] => bplusLookupChain k c
    | s :: seps, c :: cs =>
      if k < s then bplusLookupChain k c else bplusLookupChildren k seps cs
    | _, _ => none
end

/- In-order flattening of all leaf slots in a B+Tree. -/
mutual
  def allSlots : BPlusNode → List LeafSlot
    | .leaf slots => slots
    | .internal _ children => allSlotsList children

  def allSlotsList : List BPlusNode → List LeafSlot
    | [] => []
    | c :: cs => allSlots c ++ allSlotsList cs
end

/-- Prepend a version `v` to key `k`'s slot in a sorted leaf slot list (inserting in order if absent). -/
def prependInSlots (k : Key) (v : Version) : List LeafSlot → List LeafSlot
  | [] => [⟨k, [v]⟩]
  | s :: rest =>
    if k < s.key then
      ⟨k, [v]⟩ :: s :: rest
    else if k == s.key then
      ⟨s.key, v :: s.chain⟩ :: rest
    else
      s :: prependInSlots k v rest

/- Route and prepend version `v` for key `k` inside a B+Tree. -/
mutual
  def bplusPrependVersion (k : Key) (v : Version) : BPlusNode → BPlusNode
    | .leaf slots => .leaf (prependInSlots k v slots)
    | .internal seps children => .internal seps (prependInChildren k v seps children)

  def prependInChildren (k : Key) (v : Version) : List Key → List BPlusNode → List BPlusNode
    | [], [c] => [bplusPrependVersion k v c]
    | s :: seps, c :: cs =>
      if k < s then
        bplusPrependVersion k v c :: cs
      else
        c :: prependInChildren k v seps cs
    | _, cs => cs
end

/-- Split a leaf node at index `mid` into an internal node with separator `rightHead.key`. -/
def splitLeafNode (mid : Nat) : BPlusNode → BPlusNode
  | .leaf slots =>
    let left := slots.take mid
    let right := slots.drop mid
    match right with
    | [] => .leaf slots
    | r0 :: _ => .internal [r0.key] [.leaf left, .leaf right]
  | node => node

/-- MVCC snapshot point read on a B+Tree. -/
def bplusRead (tree : BPlusNode) (tbl : TxTable) (snap : Snapshot) (k : Key) : Option Val :=
  match bplusLookupChain k tree with
  | some chain => visibleValue tbl snap chain
  | none => none

/-- MVCC snapshot range scan over `[lo, hi]` returning live `(Key, Val)` pairs in key order. -/
def filterRangeVisible (tbl : TxTable) (snap : Snapshot) (lo hi : Key) :
    List LeafSlot → List (Key × Val)
  | [] => []
  | s :: rest =>
    let tail := filterRangeVisible tbl snap lo hi rest
    if lo ≤ s.key && s.key ≤ hi then
      match visibleValue tbl snap s.chain with
      | some val => (s.key, val) :: tail
      | none => tail
    else
      tail

def bplusRangeScan (tree : BPlusNode) (tbl : TxTable) (snap : Snapshot)
    (lo hi : Key) : List (Key × Val) :=
  filterRangeVisible tbl snap lo hi (allSlots tree)

/-! ## Section 3: B+Tree Ordering, Bounds & Routing Soundness -/

/-- Inclusive lower bound on keys. -/
def GeLo (lo : Option Key) (k : Key) : Prop :=
  match lo with
  | none => True
  | some a => a ≤ k

/-- Exclusive upper bound on keys. -/
def LtHi (hi : Option Key) (k : Key) : Prop :=
  match hi with
  | none => True
  | some b => k < b

/-- Strictly increasing list of separator keys. -/
inductive StrictlySortedKeys : List Key → Prop where
  | nil : StrictlySortedKeys []
  | single (k : Key) : StrictlySortedKeys [k]
  | cons {k1 k2 : Key} {ks : List Key} :
      k1 < k2 → StrictlySortedKeys (k2 :: ks) → StrictlySortedKeys (k1 :: k2 :: ks)

/-- Strictly increasing leaf slots by key. -/
inductive SlotsSorted : List LeafSlot → Prop where
  | nil : SlotsSorted []
  | single (s : LeafSlot) : SlotsSorted [s]
  | cons {s1 s2 : LeafSlot} {ss : List LeafSlot} :
      s1.key < s2.key → SlotsSorted (s2 :: ss) → SlotsSorted (s1 :: s2 :: ss)

/-- Every slot in `slots` falls inside `[lo, hi)`. -/
def SlotsBounded (lo hi : Option Key) (slots : List LeafSlot) : Prop :=
  ∀ s ∈ slots, GeLo lo s.key ∧ LtHi hi s.key

/- Mutual structural invariant: every leaf and internal router respects `[lo, hi)` bounds. -/
mutual
  inductive BPlusBounded : Option Key → Option Key → BPlusNode → Prop where
    | leaf {lo hi : Option Key} {slots : List LeafSlot} :
        SlotsSorted slots →
        SlotsBounded lo hi slots →
        BPlusBounded lo hi (.leaf slots)
    | internal {lo hi : Option Key} {seps : List Key} {children : List BPlusNode} :
        StrictlySortedKeys seps →
        ChildrenBounded lo hi seps children →
        BPlusBounded lo hi (.internal seps children)

  inductive ChildrenBounded : Option Key → Option Key → List Key → List BPlusNode → Prop where
    | last {lo hi : Option Key} {c : BPlusNode} :
        BPlusBounded lo hi c →
        ChildrenBounded lo hi [] [c]
    | cons {lo hi : Option Key} {s : Key} {seps : List Key} {c : BPlusNode} {cs : List BPlusNode} :
        GeLo lo s →
        LtHi hi s →
        BPlusBounded lo (some s) c →
        ChildrenBounded (some s) hi seps cs →
        ChildrenBounded lo hi (s :: seps) (c :: cs)
end

/- Theorem 1: Every slot returned by `allSlots` on a bounded B+Tree lies within `[lo, hi)`. -/
mutual
  theorem allSlots_bounded {lo hi : Option Key} {node : BPlusNode}
      (h : BPlusBounded lo hi node) : SlotsBounded lo hi (allSlots node) := by
    match h with
    | .leaf _ hBnd => exact hBnd
    | .internal _ hCh => exact allSlotsList_bounded hCh

  theorem allSlotsList_bounded {lo hi : Option Key} {seps : List Key} {cs : List BPlusNode}
      (h : ChildrenBounded lo hi seps cs) : SlotsBounded lo hi (allSlotsList cs) := by
    match h with
    | .last hC =>
      intro slot hMem
      simp only [allSlotsList, List.append_nil] at hMem
      exact allSlots_bounded hC slot hMem
    | .cons hLo hHi hC hCs =>
      intro slot hMem
      simp only [allSlotsList, List.mem_append] at hMem
      cases hMem with
      | inl hL =>
        have ⟨h1, h2⟩ := allSlots_bounded hC slot hL
        refine ⟨h1, ?_⟩
        cases hi with
        | none => trivial
        | some b =>
          simp only [LtHi] at h2 hHi ⊢
          exact Nat.lt_trans h2 hHi
      | inr hR =>
        have ⟨h1, h2⟩ := allSlotsList_bounded hCs slot hR
        refine ⟨?_, h2⟩
        cases lo with
        | none => trivial
        | some a =>
          simp only [GeLo] at h1 hLo ⊢
          exact Nat.le_trans hLo h1
end

/-- Lemma: `findSlot` over appended lists splits cleanly. -/
theorem findSlot_append (k : Key) (l1 l2 : List LeafSlot) :
    findSlot k (l1 ++ l2) =
      match findSlot k l1 with
      | some ch => some ch
      | none => findSlot k l2 := by
  induction l1 with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, findSlot]
    by_cases h : (s.key == k) = true
    · simp [h]
    · simp [h, ih]

/-- Lemma: If `findSlot k slots = some ch`, then `⟨k, ch⟩ ∈ slots`. -/
theorem findSlot_some_mem {k : Key} {slots : List LeafSlot} {ch : List Version}
    (h : findSlot k slots = some ch) : ⟨k, ch⟩ ∈ slots := by
  induction slots with
  | nil => simp [findSlot] at h
  | cons s rest ih =>
    simp only [findSlot] at h
    by_cases hEq : s.key = k
    · subst hEq
      simp at h
      cases s
      simp at h
      subst h
      exact List.Mem.head _
    · have hBeq : (s.key == k) = false := beq_false_of_ne hEq
      simp [hBeq] at h
      exact List.Mem.tail _ (ih h)

/-- Lemma: If every slot in `slots` has key `< b` and `b ≤ k`, `findSlot k slots = none`. -/
theorem findSlot_none_of_ge_hi {lo : Option Key} {k b : Key} {slots : List LeafSlot}
    (hBnd : SlotsBounded lo (some b) slots) (hGe : b ≤ k) :
    findSlot k slots = none := by
  cases hRes : findSlot k slots with
  | none => rfl
  | some ch =>
    have hMem := findSlot_some_mem hRes
    have ⟨_, hLt⟩ := hBnd ⟨k, ch⟩ hMem
    simp only [LtHi] at hLt
    exact absurd hLt (Nat.not_lt.mpr hGe)

/-- Lemma: If every slot in `slots` has key `≥ a` and `k < a`, `findSlot k slots = none`. -/
theorem findSlot_none_of_lt_lo {hi : Option Key} {k a : Key} {slots : List LeafSlot}
    (hBnd : SlotsBounded (some a) hi slots) (hLt : k < a) :
    findSlot k slots = none := by
  cases hRes : findSlot k slots with
  | none => rfl
  | some ch =>
    have hMem := findSlot_some_mem hRes
    have ⟨hGe, _⟩ := hBnd ⟨k, ch⟩ hMem
    simp only [GeLo] at hGe
    exact absurd hLt (Nat.not_lt.mpr hGe)

/- Theorem 2 (B+Tree Routing Soundness):
   In any bounded B+Tree, `bplusLookupChain k node` agrees identically with
   searching the flattened leaf slots `findSlot k (allSlots node)`. -/
mutual
  theorem bplusLookupChain_eq_findSlot {lo hi : Option Key} {node : BPlusNode} (k : Key)
      (h : BPlusBounded lo hi node) :
      bplusLookupChain k node = findSlot k (allSlots node) := by
    match h with
    | .leaf _ _ => rfl
    | .internal _ hCh => exact bplusLookupChildren_eq_findSlot k hCh

  theorem bplusLookupChildren_eq_findSlot {lo hi : Option Key} {seps : List Key}
      {cs : List BPlusNode} (k : Key) (h : ChildrenBounded lo hi seps cs) :
      bplusLookupChildren k seps cs = findSlot k (allSlotsList cs) := by
    match h with
    | .last hC =>
      simp only [bplusLookupChildren, allSlotsList, List.append_nil]
      exact bplusLookupChain_eq_findSlot k hC
    | @ChildrenBounded.cons _ _ s seps' c cs' _ _ hC hCs =>
      simp only [bplusLookupChildren, allSlotsList, findSlot_append]
      by_cases hLt : k < s
      · simp only [hLt, ↓reduceIte]
        rw [bplusLookupChain_eq_findSlot k hC]
        have hNone : findSlot k (allSlotsList cs') = none :=
          findSlot_none_of_lt_lo (allSlotsList_bounded hCs) hLt
        cases findSlot k (allSlots c) with
        | some ch => rfl
        | none => exact hNone.symm
      · simp only [hLt, ↓reduceIte]
        have hGe : s ≤ k := Nat.le_of_not_lt hLt
        have hNoneL : findSlot k (allSlots c) = none :=
          findSlot_none_of_ge_hi (allSlots_bounded hC) hGe
        rw [hNoneL]
        exact bplusLookupChildren_eq_findSlot k hCs
end

/-- Helper: `prependInSlots` preserves `SlotsSorted`. -/
theorem prependInSlots_sorted (k : Key) (v : Version) {slots : List LeafSlot}
    (hSort : SlotsSorted slots) : SlotsSorted (prependInSlots k v slots) := by
  induction hSort with
  | nil => exact .single _
  | single s =>
    simp only [prependInSlots]
    by_cases hLt : k < s.key
    · simp only [hLt, ↓reduceIte]
      exact .cons hLt (.single s)
    · by_cases hEq : k = s.key
      · subst hEq
        simp only [hLt, beq_self_eq_true, ↓reduceIte]
        exact .single _
      · have hBeq : (k == s.key) = false := beq_false_of_ne hEq
        have hGt : s.key < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (Ne.symm hEq)
        simp only [hLt, hBeq, ↓reduceIte, Bool.false_eq_true]
        exact .cons hGt (.single _)
  | cons h12 hRest ih =>
    rename_i s1 s2 ss
    simp only [prependInSlots]
    by_cases hLt1 : k < s1.key
    · simp only [hLt1, ↓reduceIte]
      exact .cons hLt1 (.cons h12 hRest)
    · by_cases hEq1 : k = s1.key
      · subst hEq1
        simp only [hLt1, beq_self_eq_true, ↓reduceIte]
        exact .cons h12 hRest
      · have hBeq1 : (k == s1.key) = false := beq_false_of_ne hEq1
        have hGt1 : s1.key < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt1) (Ne.symm hEq1)
        simp only [hLt1, hBeq1, ↓reduceIte, Bool.false_eq_true]
        simp only [prependInSlots] at ih ⊢
        by_cases hLt2 : k < s2.key
        · simp only [hLt2, ↓reduceIte] at ih ⊢
          exact .cons hGt1 ih
        · by_cases hEq2 : k = s2.key
          · subst hEq2
            simp only [hLt2, beq_self_eq_true, ↓reduceIte] at ih ⊢
            exact .cons h12 ih
          · have hBeq2 : (k == s2.key) = false := beq_false_of_ne hEq2
            simp only [hLt2, hBeq2, ↓reduceIte, Bool.false_eq_true] at ih ⊢
            exact .cons h12 ih

/-- Helper: `prependInSlots` preserves `SlotsBounded lo hi` when `k ∈ [lo, hi)`. -/
theorem prependInSlots_bounded {lo hi : Option Key} {k : Key} (v : Version)
    {slots : List LeafSlot}
    (hBnd : SlotsBounded lo hi slots) (hLo : GeLo lo k) (hHi : LtHi hi k) :
    SlotsBounded lo hi (prependInSlots k v slots) := by
  induction slots with
  | nil =>
    intro s hs
    simp [prependInSlots] at hs
    subst hs
    exact ⟨hLo, hHi⟩
  | cons s rest ih =>
    simp only [prependInSlots]
    by_cases hLt : k < s.key
    · simp only [hLt, ↓reduceIte]
      intro x hx
      cases hx with
      | head => exact ⟨hLo, hHi⟩
      | tail _ hMem => exact hBnd x hMem
    · by_cases hEq : k = s.key
      · subst hEq
        simp only [hLt, beq_self_eq_true, ↓reduceIte]
        intro x hx
        cases hx with
        | head => exact ⟨hLo, hHi⟩
        | tail _ hMem => exact hBnd x (List.Mem.tail _ hMem)
      · have hBeq : (k == s.key) = false := beq_false_of_ne hEq
        simp only [hLt, hBeq, ↓reduceIte, Bool.false_eq_true]
        intro x hx
        cases hx with
        | head => exact hBnd s (List.Mem.head _)
        | tail _ hMem =>
          exact ih (fun y hy => hBnd y (List.Mem.tail _ hy)) x hMem

/- Theorem 3: `bplusPrependVersion` preserves `BPlusBounded lo hi` when `k ∈ [lo, hi)`. -/
mutual
  theorem bplusPrependVersion_bounded {lo hi : Option Key} {node : BPlusNode}
      (k : Key) (v : Version) (h : BPlusBounded lo hi node)
      (hLo : GeLo lo k) (hHi : LtHi hi k) :
      BPlusBounded lo hi (bplusPrependVersion k v node) := by
    match h with
    | .leaf hSort hBnd =>
      exact .leaf (prependInSlots_sorted k v hSort) (prependInSlots_bounded v hBnd hLo hHi)
    | .internal hSep hCh =>
      exact .internal hSep (prependInChildren_bounded k v hCh hLo hHi)

  theorem prependInChildren_bounded {lo hi : Option Key} {seps : List Key}
      {cs : List BPlusNode} (k : Key) (v : Version)
      (h : ChildrenBounded lo hi seps cs) (hLo : GeLo lo k) (hHi : LtHi hi k) :
      ChildrenBounded lo hi seps (prependInChildren k v seps cs) := by
    match h with
    | .last hC =>
      exact .last (bplusPrependVersion_bounded k v hC hLo hHi)
    | .cons hSLo hSHi hC hCs =>
      rename_i s seps' c cs'
      simp only [prependInChildren]
      by_cases hLt : k < s
      · simp only [hLt, ↓reduceIte]
        exact .cons hSLo hSHi (bplusPrependVersion_bounded k v hC hLo hLt) hCs
      · simp only [hLt, ↓reduceIte]
        have hGe : s ≤ k := Nat.le_of_not_lt hLt
        exact .cons hSLo hSHi hC (prependInChildren_bounded k v hCs hGe hHi)
end

/-- Helper: Every slot after the head in a `SlotsSorted` list has a strictly larger key. -/
theorem slotsSorted_head_lt_mem :
    ∀ {a : LeafSlot} {l : List LeafSlot}, SlotsSorted (a :: l) → ∀ x ∈ l, a.key < x.key
  | _, [], .single _ => fun _ hx => by cases hx
  | _, _ :: _, .cons hxy hTail => fun x hx =>
    match hx with
    | .head _ => hxy
    | .tail _ hM => Nat.lt_trans hxy (slotsSorted_head_lt_mem hTail x hM)

/-- Lemma: `findSlot` after `prependInSlots` on the same key prepends `v`. -/
theorem findSlot_prependInSlots_self (k : Key) (v : Version) {slots : List LeafSlot}
    (hSort : SlotsSorted slots) :
    findSlot k (prependInSlots k v slots) = some (v :: (findSlot k slots).getD []) := by
  induction hSort with
  | nil => simp [prependInSlots, findSlot]
  | single s =>
    simp only [prependInSlots]
    by_cases hLt : k < s.key
    · have hNe : (s.key == k) = false := beq_false_of_ne (Nat.ne_of_gt hLt)
      simp [hLt, findSlot, hNe]
    · by_cases hEq : k = s.key
      · subst hEq
        simp [hLt, findSlot]
      · have hBeq1 : (k == s.key) = false := beq_false_of_ne hEq
        have hBeq2 : (s.key == k) = false := beq_false_of_ne (Ne.symm hEq)
        simp [hLt, hBeq1, findSlot, hBeq2]
  | cons h12 hRest ih =>
    rename_i s1 s2 ss
    simp only [prependInSlots]
    by_cases hLt : k < s1.key
    · have hBnd : SlotsBounded (some s1.key) none (s1 :: s2 :: ss) := by
        intro x hx
        refine ⟨?_, trivial⟩
        cases hx with
        | head => exact Nat.le_refl _
        | tail _ hM => exact Nat.le_of_lt (slotsSorted_head_lt_mem (.cons h12 hRest) x hM)
      have hNone : findSlot k (s1 :: s2 :: ss) = none :=
        findSlot_none_of_lt_lo hBnd hLt
      rw [hNone]
      simp only [hLt, ↓reduceIte, findSlot, beq_self_eq_true, Option.getD_none]
    · by_cases hEq : k = s1.key
      · subst hEq
        simp only [hLt, beq_self_eq_true, ↓reduceIte, findSlot, Option.getD_some]
      · have hBeq1 : (k == s1.key) = false := beq_false_of_ne hEq
        have hBeq2 : (s1.key == k) = false := beq_false_of_ne (Ne.symm hEq)
        simp only [hLt, hBeq1, ↓reduceIte, Bool.false_eq_true, findSlot, hBeq2]
        exact ih

/-- Lemma: `findSlot` after `prependInSlots` on a distinct key `k' ≠ k` is unchanged. -/
theorem findSlot_prependInSlots_other {k k' : Key} (hNe : k' ≠ k) (v : Version)
    (slots : List LeafSlot) :
    findSlot k' (prependInSlots k v slots) = findSlot k' slots := by
  induction slots with
  | nil =>
    have hBeq : (k == k') = false := beq_false_of_ne (Ne.symm hNe)
    simp [prependInSlots, findSlot, hBeq]
  | cons s rest ih =>
    simp only [prependInSlots]
    by_cases hLt : k < s.key
    · have hBeq : (k == k') = false := beq_false_of_ne (Ne.symm hNe)
      simp [hLt, findSlot, hBeq]
    · by_cases hEq : k = s.key
      · subst hEq
        have hBeq : (s.key == k') = false := beq_false_of_ne (Ne.symm hNe)
        simp [hLt, findSlot, hBeq]
      · have hBeq1 : (k == s.key) = false := beq_false_of_ne hEq
        simp only [hLt, hBeq1, ↓reduceIte, Bool.false_eq_true, findSlot]
        by_cases hS : (s.key == k') = true
        · simp [hS]
        · simp [hS, ih]

/- Theorem 4 (B+Tree Prepend Update Semantics — Target Key):
   Prepending `v` at `k` prepends `v` to `k`'s chain in `bplusLookupChain`. -/
mutual
  theorem bplusLookupChain_prepend_self {lo hi : Option Key} {node : BPlusNode}
      (k : Key) (v : Version) (h : BPlusBounded lo hi node)
      (hLo : GeLo lo k) (hHi : LtHi hi k) :
      bplusLookupChain k (bplusPrependVersion k v node) =
        some (v :: (bplusLookupChain k node).getD []) := by
    match h with
    | .leaf hSort _ => exact findSlot_prependInSlots_self k v hSort
    | .internal _ hCh => exact bplusLookupChildren_prepend_self k v hCh hLo hHi

  theorem bplusLookupChildren_prepend_self {lo hi : Option Key} {seps : List Key}
      {cs : List BPlusNode} (k : Key) (v : Version)
      (h : ChildrenBounded lo hi seps cs) (hLo : GeLo lo k) (hHi : LtHi hi k) :
      bplusLookupChildren k seps (prependInChildren k v seps cs) =
        some (v :: (bplusLookupChildren k seps cs).getD []) := by
    match h with
    | .last hC =>
      simp only [prependInChildren, bplusLookupChildren]
      exact bplusLookupChain_prepend_self k v hC hLo hHi
    | @ChildrenBounded.cons _ _ s seps' c cs' _ _ hC hCs =>
      simp only [prependInChildren]
      by_cases hLt : k < s
      · simp only [hLt, ↓reduceIte, bplusLookupChildren]
        exact bplusLookupChain_prepend_self k v hC hLo hLt
      · simp only [hLt, ↓reduceIte, bplusLookupChildren]
        have hGe : s ≤ k := Nat.le_of_not_lt hLt
        exact bplusLookupChildren_prepend_self k v hCs hGe hHi
end

/- Theorem 5 (B+Tree Prepend Update Semantics — Frame Property):
   Prepending `v` at `k` leaves `bplusLookupChain k'` untouched for every `k' ≠ k`. -/
mutual
  theorem bplusLookupChain_prepend_other {lo hi : Option Key} {node : BPlusNode}
      {k k' : Key} (v : Version) (h : BPlusBounded lo hi node) (hNe : k' ≠ k) :
      bplusLookupChain k' (bplusPrependVersion k v node) = bplusLookupChain k' node := by
    match h with
    | .leaf _ _ => exact findSlot_prependInSlots_other hNe v _
    | .internal _ hCh => exact bplusLookupChildren_prepend_other v hCh hNe

  theorem bplusLookupChildren_prepend_other {lo hi : Option Key} {seps : List Key}
      {cs : List BPlusNode} {k k' : Key} (v : Version)
      (h : ChildrenBounded lo hi seps cs) (hNe : k' ≠ k) :
      bplusLookupChildren k' seps (prependInChildren k v seps cs) =
        bplusLookupChildren k' seps cs := by
    match h with
    | .last hC =>
      simp only [prependInChildren, bplusLookupChildren]
      exact bplusLookupChain_prepend_other v hC hNe
    | @ChildrenBounded.cons _ _ s seps' c cs' _ _ hC hCs =>
      simp only [prependInChildren]
      by_cases hLtK : k < s
      · simp only [hLtK, ↓reduceIte, bplusLookupChildren]
        by_cases hLtK' : k' < s
        · simp only [hLtK', ↓reduceIte]; exact bplusLookupChain_prepend_other v hC hNe
        · simp only [hLtK', ↓reduceIte]
      · simp only [hLtK, ↓reduceIte, bplusLookupChildren]
        by_cases hLtK' : k' < s
        · simp only [hLtK', ↓reduceIte]
        · simp only [hLtK', ↓reduceIte]; exact bplusLookupChildren_prepend_other v hCs hNe
end

/-- Theorem 6 (Leaf Split Flattening Invariance):
    `splitLeafNode` preserves the exact flattened slot list `allSlots`. -/
theorem splitLeafNode_allSlots (mid : Nat) (node : BPlusNode) :
    allSlots (splitLeafNode mid node) = allSlots node := by
  cases node with
  | internal seps cs => rfl
  | leaf slots =>
    simp only [splitLeafNode]
    cases hDrop : slots.drop mid with
    | nil => rfl
    | cons r0 rs =>
      simp only [allSlots, allSlotsList, List.append_nil]
      rw [← hDrop, List.take_append_drop]

/-- Helper: `SlotsSorted` is preserved by `take` and `drop`. -/
theorem slotsSorted_take {slots : List LeafSlot} (h : SlotsSorted slots) :
    ∀ n, SlotsSorted (slots.take n) := by
  induction h with
  | nil => intro n; simp; exact .nil
  | single s =>
    intro n
    cases n with
    | zero => exact .nil
    | succ _ => simp; exact .single s
  | cons h12 hRest ih =>
    intro n
    cases n with
    | zero => exact .nil
    | succ m =>
      cases m with
      | zero => exact .single _
      | succ m' =>
        simp only [List.take_succ_cons]
        exact .cons h12 (ih (m' + 1))

theorem slotsSorted_drop {slots : List LeafSlot} (h : SlotsSorted slots) :
    ∀ n, SlotsSorted (slots.drop n) := by
  induction h with
  | nil => intro n; simp; exact .nil
  | single s =>
    intro n
    cases n with
    | zero => exact .single s
    | succ _ => simp; exact .nil
  | cons h12 hRest ih =>
    intro n
    cases n with
    | zero => exact .cons h12 hRest
    | succ m =>
      simp only [List.drop_succ_cons]
      exact ih m

theorem slotsSorted_take_lt_drop_head {slots : List LeafSlot} (h : SlotsSorted slots) :
    ∀ mid r0 rs, slots.drop mid = r0 :: rs → ∀ x ∈ slots.take mid, x.key < r0.key := by
  induction h with
  | nil => intro mid r0 rs hD; simp at hD
  | single s =>
    intro mid r0 rs hD x hx
    cases mid with
    | zero => simp at hx
    | succ _ => simp at hD
  | cons h12 hRest ih =>
    rename_i s1 s2 ss
    intro mid r0 rs hD x hx
    cases mid with
    | zero => simp at hx
    | succ m =>
      simp only [List.drop_succ_cons] at hD
      simp only [List.take_succ_cons, List.mem_cons] at hx
      cases hx with
      | inl hEq =>
        subst hEq
        have hMemR0 : r0 ∈ s2 :: ss := by
          have : r0 ∈ (s2 :: ss).drop m := by rw [hD]; exact List.Mem.head _
          exact List.mem_of_mem_drop this
        exact slotsSorted_head_lt_mem (.cons h12 hRest) r0 hMemR0
      | inr hTail =>
        exact ih m r0 rs hD x hTail

/-- Theorem 7 (Leaf Split Structural Soundness):
    Splitting a bounded leaf preserves `BPlusBounded lo hi`. -/
theorem splitLeafNode_bounded {lo hi : Option Key} {node : BPlusNode} (mid : Nat)
    (h : BPlusBounded lo hi node) : BPlusBounded lo hi (splitLeafNode mid node) := by
  cases h with
  | internal hSep hCh => exact .internal hSep hCh
  | leaf hSort hBnd =>
    rename_i slots
    simp only [splitLeafNode]
    cases hDrop : slots.drop mid with
    | nil => exact .leaf hSort hBnd
    | cons r0 rs =>
      have hR0Mem : r0 ∈ slots := by
        have : r0 ∈ slots.drop mid := by rw [hDrop]; exact List.Mem.head _
        exact List.mem_of_mem_drop this
      have ⟨hR0Lo, hR0Hi⟩ := hBnd r0 hR0Mem
      have hLeftSort : SlotsSorted (slots.take mid) := slotsSorted_take hSort mid
      have hRightSort : SlotsSorted (r0 :: rs) := by
        rw [← hDrop]; exact slotsSorted_drop hSort mid
      have hLeftBnd : SlotsBounded lo (some r0.key) (slots.take mid) := by
        intro x hx
        have hXMem : x ∈ slots := List.mem_of_mem_take hx
        exact ⟨(hBnd x hXMem).1, slotsSorted_take_lt_drop_head hSort mid r0 rs hDrop x hx⟩
      have hRightBnd : SlotsBounded (some r0.key) hi (r0 :: rs) := by
        intro x hx
        have hXMem : x ∈ slots := by
          have : x ∈ slots.drop mid := by rw [hDrop]; exact hx
          exact List.mem_of_mem_drop this
        have hGe : r0.key ≤ x.key := by
          cases hx with
          | head => exact Nat.le_refl _
          | tail _ hM => exact Nat.le_of_lt (slotsSorted_head_lt_mem hRightSort x hM)
        exact ⟨hGe, (hBnd x hXMem).2⟩
      exact .internal (.single r0.key)
        (.cons hR0Lo hR0Hi (.leaf hLeftSort hLeftBnd) (.last (.leaf hRightSort hRightBnd)))

/-- Theorem 8 (Leaf Split MVCC Read Invariance):
    Splitting a bounded leaf preserves `bplusRead` for every key, transaction table, and snapshot. -/
theorem splitLeafNode_preserves_bplusRead {lo hi : Option Key} {node : BPlusNode}
    (mid : Nat) (h : BPlusBounded lo hi node) (tbl : TxTable) (snap : Snapshot) (k : Key) :
    bplusRead (splitLeafNode mid node) tbl snap k = bplusRead node tbl snap k := by
  simp only [bplusRead]
  rw [bplusLookupChain_eq_findSlot k (splitLeafNode_bounded mid h)]
  rw [bplusLookupChain_eq_findSlot k h]
  rw [splitLeafNode_allSlots]

/-! ## Section 4: Version-Chain Visibility, Maximality & Zero Dirty Reads -/

/-- Strictly descending version chain (newest transaction ID at the head). -/
inductive ChainDesc : List Version → Prop where
  | nil : ChainDesc []
  | single (v : Version) : ChainDesc [v]
  | cons {v1 v2 : Version} {vs : List Version} :
      v2.txId < v1.txId → ChainDesc (v2 :: vs) → ChainDesc (v1 :: v2 :: vs)

/-- Lemma: In a strictly descending chain, the head has strictly greater `txId` than any tail element. -/
theorem chainDesc_head_gt_mem :
    ∀ {v : Version} {vs : List Version}, ChainDesc (v :: vs) → ∀ w ∈ vs, w.txId < v.txId
  | _, [], .single _ => fun _ hw => by cases hw
  | _, _ :: _, .cons hGt hTail => fun w hw =>
    match hw with
    | .head _ => hGt
    | .tail _ hM => Nat.lt_trans (chainDesc_head_gt_mem hTail w hM) hGt

/-- Theorem 9 (`resolveChain` Soundness):
    If `resolveChain tbl snap chain = some v`, then `v ∈ chain` and `isVisible tbl snap v = true`. -/
theorem resolveChain_sound {tbl : TxTable} {snap : Snapshot} {chain : List Version} {v : Version}
    (h : resolveChain tbl snap chain = some v) :
    v ∈ chain ∧ isVisible tbl snap v = true := by
  induction chain with
  | nil => simp [resolveChain] at h
  | cons u rest ih =>
    simp only [resolveChain] at h
    by_cases hVis : isVisible tbl snap u = true
    · simp [hVis] at h
      subst h
      exact ⟨List.Mem.head _, hVis⟩
    · simp [hVis] at h
      have ⟨hMem, hV⟩ := ih h
      exact ⟨List.Mem.tail _ hMem, hV⟩

/-- Theorem 10 (Zero Dirty Reads at Version-Chain Level):
    Any version returned by `resolveChain` was created by a committed transaction
    strictly below `snap.watermark` and excluded from `snap.activeSet`. -/
theorem resolveChain_no_dirty_read {tbl : TxTable} {snap : Snapshot}
    {chain : List Version} {v : Version}
    (h : resolveChain tbl snap chain = some v) :
    isCommitted tbl v.txId = true ∧
    isActive tbl v.txId = false ∧
    isAborted tbl v.txId = false ∧
    v.txId < snap.watermark ∧
    snap.activeSet.contains v.txId = false := by
  have ⟨_, hVis⟩ := resolveChain_sound h
  simp only [isVisible, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hVis
  rcases hVis with ⟨⟨hLt, hNotAct⟩, hComm⟩
  simp only [isCommitted, beq_iff_eq] at hComm
  refine ⟨?_, ?_, ?_, hLt, hNotAct⟩
  · simp [isCommitted, hComm]
  · simp [isActive, hComm]
  · simp [isAborted, hComm]

/-- Theorem 11 (Zero Dirty Reads at B+Tree Read Level):
    If `bplusRead tree tbl snap k = some val`, there exists a committed version
    `⟨tid, .live val⟩` in `k`'s chain with `tid < snap.watermark` and `tid ∉ snap.activeSet`. -/
theorem bplusRead_no_dirty_read {tree : BPlusNode} {tbl : TxTable} {snap : Snapshot}
    {k : Key} {val : Val}
    (h : bplusRead tree tbl snap k = some val) :
    ∃ chain tid,
      bplusLookupChain k tree = some chain ∧
      ⟨tid, .live val⟩ ∈ chain ∧
      isCommitted tbl tid = true ∧
      isActive tbl tid = false ∧
      isAborted tbl tid = false ∧
      tid < snap.watermark ∧
      snap.activeSet.contains tid = false := by
  simp only [bplusRead] at h
  cases hLook : bplusLookupChain k tree with
  | none => simp [hLook] at h
  | some chain =>
    simp only [hLook, visibleValue] at h
    cases hRes : resolveChain tbl snap chain with
    | none => simp [hRes] at h
    | some v =>
      simp only [hRes] at h
      cases hPay : v.payload with
      | tombstone => simp [hPay] at h
      | live x =>
        simp only [hPay, Option.some.injEq] at h
        subst h
        have ⟨hMem, _⟩ := resolveChain_sound hRes
        have ⟨hC, hA, hAb, hLt, hNA⟩ := resolveChain_no_dirty_read hRes
        cases v with
        | mk tid pay =>
          simp only at hPay
          subst hPay
          exact ⟨chain, tid, rfl, hMem, hC, hA, hAb, hLt, hNA⟩

/-- Theorem 12 (Version-Chain Maximality):
    On any strictly descending version chain, `resolveChain` returns the visible
    version with the strictly largest `txId` among all visible versions in the chain. -/
theorem resolveChain_max_visible {tbl : TxTable} {snap : Snapshot}
    {chain : List Version} {v : Version}
    (hDesc : ChainDesc chain) (hRes : resolveChain tbl snap chain = some v) :
    ∀ w ∈ chain, isVisible tbl snap w = true → w.txId ≤ v.txId := by
  induction hDesc with
  | nil => simp [resolveChain] at hRes
  | single u =>
    simp only [resolveChain] at hRes
    by_cases hVis : isVisible tbl snap u = true
    · simp [hVis] at hRes
      subst hRes
      intro w hw _
      simp at hw
      subst hw
      exact Nat.le_refl _
    · simp [hVis] at hRes
  | cons hGt hTail ih =>
    rename_i v1 v2 vs
    simp only [resolveChain] at hRes
    by_cases hVis : isVisible tbl snap v1 = true
    · simp [hVis] at hRes
      subst hRes
      intro w hw _
      cases hw with
      | head => exact Nat.le_refl _
      | tail _ hM => exact Nat.le_of_lt (chainDesc_head_gt_mem (.cons hGt hTail) w hM)
    · simp [hVis] at hRes
      intro w hw hWVis
      cases hw with
      | head => exact absurd hWVis hVis
      | tail _ hM => exact ih hRes w hM hWVis

/-- Theorem 13 (`resolveChain` Completeness):
    If a chain contains at least one visible version, `resolveChain` returns `some v`. -/
theorem resolveChain_complete {tbl : TxTable} {snap : Snapshot}
    {chain : List Version} {w : Version}
    (hMem : w ∈ chain) (hVis : isVisible tbl snap w = true) :
    ∃ v, resolveChain tbl snap chain = some v := by
  induction chain with
  | nil => cases hMem
  | cons u rest ih =>
    simp only [resolveChain]
    by_cases hU : isVisible tbl snap u = true
    · exact ⟨u, by simp [hU]⟩
    · cases hMem with
      | head => exact absurd hVis hU
      | tail _ hM =>
        simp only [hU, ↓reduceIte, Bool.false_eq_true]
        exact ih hM

/-- Theorem 14 (Prefix Snapshot Exact Characterization):
    When a snapshot has an empty active set (clean prefix snapshot), visibility
    is equivalent to `v.txId < snap.watermark ∧ isCommitted tbl v.txId = true`. -/
theorem prefix_snapshot_exact_committed_prefix {tbl : TxTable} {snap : Snapshot}
    (hEmpty : snap.activeSet = []) (v : Version) :
    isVisible tbl snap v = true ↔
      (v.txId < snap.watermark ∧ isCommitted tbl v.txId = true) := by
  simp [isVisible, hEmpty]

/-- Theorem 15 (Tombstone Masking):
    If the first visible version in a chain is a tombstone, `visibleValue` returns
    `none`, completely masking all older live versions. -/
theorem tombstone_masks_older_versions {tbl : TxTable} {snap : Snapshot}
    {tid : TxId} {rest : List Version}
    (hVis : isVisible tbl snap ⟨tid, .tombstone⟩ = true) :
    visibleValue tbl snap (⟨tid, .tombstone⟩ :: rest) = none := by
  simp [visibleValue, resolveChain, hVis]

/-- Theorem 16 (Invisible Head Skipping):
    Prepending an invisible version to a chain leaves `resolveChain` and
    `visibleValue` completely unchanged. -/
theorem resolveChain_prepend_invisible {tbl : TxTable} {snap : Snapshot}
    {v : Version} {chain : List Version}
    (hInvis : isVisible tbl snap v = false) :
    resolveChain tbl snap (v :: chain) = resolveChain tbl snap chain := by
  simp [resolveChain, hInvis]

theorem visibleValue_prepend_invisible {tbl : TxTable} {snap : Snapshot}
    {v : Version} {chain : List Version}
    (hInvis : isVisible tbl snap v = false) :
    visibleValue tbl snap (v :: chain) = visibleValue tbl snap chain := by
  simp [visibleValue, resolveChain, hInvis]

/-! ## Section 5: MVCC Database State Machine & Transition Soundness -/

/-- Full MVCC + B+Tree database state. -/
structure DbState where
  nextTxId : TxId
  txTable : TxTable
  tree : BPlusNode
  deriving Repr

/-- Initial empty database state. -/
def DbState.init : DbState :=
  { nextTxId := 1, txTable := [], tree := .leaf [] }

/-- Take a read snapshot from the current database state. -/
def takeSnapshot (S : DbState) (readerId : TxId) : Snapshot :=
  { readerId := readerId
  , watermark := S.nextTxId
  , activeSet := activeTxIds S.txTable }

/-- Helper: `lookupTx` on `setTxStatus` for self and other. -/
theorem lookupTx_set_self (tbl : TxTable) (tid : TxId) (st : TxStatus) :
    lookupTx (setTxStatus tbl tid st) tid = some st := by
  simp [setTxStatus, lookupTx]

theorem lookupTx_set_other (tbl : TxTable) {t1 t2 : TxId} (hNe : t1 ≠ t2) (st : TxStatus) :
    lookupTx (setTxStatus tbl t1 st) t2 = lookupTx tbl t2 := by
  have hBeq : (t1 == t2) = false := beq_false_of_ne hNe
  simp [setTxStatus, lookupTx, hBeq]

/-- Helper: Every active transaction in `tbl` appears in `activeTxIds tbl`. -/
theorem activeTxIdsAux_complete (full sub : TxTable) (tid : TxId)
    (hAct : isActive full tid = true)
    (hMem : ∃ st, (tid, st) ∈ sub) :
    (activeTxIdsAux full sub).contains tid = true := by
  induction sub with
  | nil =>
    rcases hMem with ⟨_, h⟩
    cases h
  | cons entry rest ih =>
    rcases entry with ⟨t, _⟩
    simp only [activeTxIdsAux]
    rcases hMem with ⟨st, hM⟩
    cases hM with
    | head =>
      cases hIn : (activeTxIdsAux full rest).contains tid with
      | true => simp only [hAct, hIn, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      | false => simp only [hAct, hIn, Bool.not_false, Bool.and_true, ↓reduceIte,
          List.contains_cons, beq_self_eq_true, Bool.true_or]
    | tail _ hTail =>
      have hRest := ih ⟨st, hTail⟩
      by_cases hCond : (isActive full t && !(activeTxIdsAux full rest).contains t) = true
      · simp only [hCond, ↓reduceIte, List.contains_cons, Bool.or_eq_true]
        exact Or.inr hRest
      · simp only [hCond, ↓reduceIte, Bool.false_eq_true]
        exact hRest

theorem lookupTx_some_mem {tbl : TxTable} {tid : TxId} {st : TxStatus}
    (h : lookupTx tbl tid = some st) : ∃ st', (tid, st') ∈ tbl := by
  induction tbl with
  | nil => simp [lookupTx] at h
  | cons entry rest ih =>
    rcases entry with ⟨t, s⟩
    simp only [lookupTx] at h
    by_cases hEq : t = tid
    · subst hEq
      exact ⟨s, List.Mem.head _⟩
    · have hBeq : (t == tid) = false := beq_false_of_ne hEq
      simp [hBeq] at h
      rcases ih h with ⟨st', hM⟩
      exact ⟨st', List.Mem.tail _ hM⟩

theorem activeTxIds_contains_of_active {tbl : TxTable} {tid : TxId}
    (hAct : isActive tbl tid = true) :
    (activeTxIds tbl).contains tid = true := by
  have hLook : lookupTx tbl tid = some .active := by
    simpa [isActive, beq_iff_eq] using hAct
  exact activeTxIdsAux_complete tbl tbl tid hAct (lookupTx_some_mem hLook)

/-- Helper: Every transaction in `activeTxIds tbl` is indeed active in `tbl`. -/
theorem activeTxIdsAux_sound (full sub : TxTable) (tid : TxId)
    (hIn : (activeTxIdsAux full sub).contains tid = true) :
    isActive full tid = true := by
  induction sub with
  | nil => simp [activeTxIdsAux] at hIn
  | cons entry rest ih =>
    rcases entry with ⟨t, _⟩
    simp only [activeTxIdsAux] at hIn
    by_cases hCond : (isActive full t && !(activeTxIdsAux full rest).contains t) = true
    · simp only [hCond, ↓reduceIte, List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hIn
      cases hIn with
      | inl hEq =>
        subst hEq
        simp only [Bool.and_eq_true] at hCond
        exact hCond.1
      | inr hTail => exact ih hTail
    · simp only [hCond, ↓reduceIte, Bool.false_eq_true] at hIn
      exact ih hIn

theorem activeTxIds_sound {tbl : TxTable} {tid : TxId}
    (hIn : (activeTxIds tbl).contains tid = true) :
    isActive tbl tid = true :=
  activeTxIdsAux_sound tbl tbl tid hIn

/-- Database well-formedness invariant:
    1. The B+Tree is globally bounded (`BPlusBounded none none`).
    2. Every transaction recorded in `txTable` has `tid < nextTxId`. -/
structure WellFormed (S : DbState) : Prop where
  treeBounded : BPlusBounded none none S.tree
  txIdBound : ∀ tid st, lookupTx S.txTable tid = some st → tid < S.nextTxId

/-- Snapshot consistency invariant linking a snapshot `snap` to a current state `S`
    and its origin transaction table `tbl0`:
    1. `snap.watermark ≤ S.nextTxId`
    2. For every `tid < snap.watermark`:
       - If `tid` is currently active in `S`, then `tid ∈ snap.activeSet`.
       - If `tid ∉ snap.activeSet`, then `isCommitted S.txTable tid = isCommitted tbl0 tid`. -/
structure SnapConsistent (tbl0 : TxTable) (S : DbState) (snap : Snapshot) : Prop where
  watermarkLe : snap.watermark ≤ S.nextTxId
  activeCovered : ∀ tid, tid < snap.watermark → isActive S.txTable tid = true →
      snap.activeSet.contains tid = true
  committedStable : ∀ tid, tid < snap.watermark → snap.activeSet.contains tid = false →
      isCommitted S.txTable tid = isCommitted tbl0 tid

/-- Single-step MVCC + B+Tree database state transitions. -/
inductive Step : DbState → DbState → Prop where
  | beginTxn (S : DbState) :
      Step S
        { nextTxId := S.nextTxId + 1
        , txTable := setTxStatus S.txTable S.nextTxId .active
        , tree := S.tree }
  | writeKey (S : DbState) (tid : TxId) (k : Key) (payload : Payload)
      (hAct : isActive S.txTable tid = true) :
      Step S
        { nextTxId := S.nextTxId
        , txTable := S.txTable
        , tree := bplusPrependVersion k ⟨tid, payload⟩ S.tree }
  | commitTxn (S : DbState) (tid : TxId)
      (hAct : isActive S.txTable tid = true) :
      Step S
        { nextTxId := S.nextTxId
        , txTable := setTxStatus S.txTable tid .committed
        , tree := S.tree }
  | abortTxn (S : DbState) (tid : TxId)
      (hAct : isActive S.txTable tid = true) :
      Step S
        { nextTxId := S.nextTxId
        , txTable := setTxStatus S.txTable tid .aborted
        , tree := S.tree }
  | splitLeaf (S : DbState) (mid : Nat) :
      Step S
        { nextTxId := S.nextTxId
        , txTable := S.txTable
        , tree := splitLeafNode mid S.tree }

/-- Reflexive-transitive closure of `Step` (arbitrary concurrent schedules). -/
inductive StepStar : DbState → DbState → Prop where
  | refl (S : DbState) : StepStar S S
  | tail {S0 S1 S2 : DbState} : StepStar S0 S1 → Step S1 S2 → StepStar S0 S2

/-- Theorem 17: The initial empty database state is `WellFormed`. -/
theorem wellFormed_init : WellFormed DbState.init := by
  refine ⟨.leaf .nil (fun _ h => by cases h), ?_⟩
  intro tid st hLook
  simp [DbState.init, lookupTx] at hLook

/-- Theorem 18 (`takeSnapshot` Establishes `SnapConsistent`):
    A snapshot taken from any state `S0` immediately satisfies `SnapConsistent S0.txTable S0`. -/
theorem takeSnapshot_consistent (S0 : DbState) (readerId : TxId) :
    SnapConsistent S0.txTable S0 (takeSnapshot S0 readerId) := by
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · intro tid _ hAct
    exact activeTxIds_contains_of_active hAct
  · intro _ _ _
    rfl

/-- Theorem 19 (`Step` Preserves `WellFormed`):
    Every MVCC + B+Tree transition preserves `WellFormed`. -/
theorem step_preserves_wellFormed {S0 S1 : DbState}
    (hWf : WellFormed S0) (hStep : Step S0 S1) : WellFormed S1 := by
  cases hStep with
  | beginTxn =>
    refine ⟨hWf.treeBounded, ?_⟩
    intro tid st hLook
    dsimp only at hLook ⊢
    by_cases hEq : S0.nextTxId = tid
    · subst hEq; exact Nat.lt_succ_self _
    · rw [lookupTx_set_other S0.txTable hEq] at hLook
      exact Nat.lt_trans (hWf.txIdBound tid st hLook) (Nat.lt_succ_self _)
  | writeKey tid k payload _ =>
    exact ⟨bplusPrependVersion_bounded k ⟨tid, payload⟩ hWf.treeBounded trivial trivial,
      hWf.txIdBound⟩
  | commitTxn tid hAct =>
    refine ⟨hWf.treeBounded, ?_⟩
    intro t st hLook
    dsimp only at hLook ⊢
    by_cases hEq : tid = t
    · subst hEq
      have hA : lookupTx S0.txTable tid = some .active := by
        simpa [isActive, beq_iff_eq] using hAct
      exact hWf.txIdBound tid .active hA
    · rw [lookupTx_set_other S0.txTable hEq] at hLook
      exact hWf.txIdBound t st hLook
  | abortTxn tid hAct =>
    refine ⟨hWf.treeBounded, ?_⟩
    intro t st hLook
    dsimp only at hLook ⊢
    by_cases hEq : tid = t
    · subst hEq
      have hA : lookupTx S0.txTable tid = some .active := by
        simpa [isActive, beq_iff_eq] using hAct
      exact hWf.txIdBound tid .active hA
    · rw [lookupTx_set_other S0.txTable hEq] at hLook
      exact hWf.txIdBound t st hLook
  | splitLeaf mid =>
    exact ⟨splitLeafNode_bounded mid hWf.treeBounded, hWf.txIdBound⟩

/-- Theorem 20 (`Step` Preserves `SnapConsistent`):
    No concurrent transaction begin, write, commit, abort, or B+Tree split can
    invalidate an existing snapshot's consistency invariant. -/
theorem step_preserves_snapConsistent {tbl0 : TxTable} {S0 S1 : DbState} {snap : Snapshot}
    (hSc : SnapConsistent tbl0 S0 snap) (hStep : Step S0 S1) :
    SnapConsistent tbl0 S1 snap := by
  cases hStep with
  | beginTxn =>
    refine ⟨Nat.le_trans hSc.watermarkLe (Nat.le_succ _), ?_, ?_⟩
    · intro tid hLt hAct
      have hNe : S0.nextTxId ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hLt hSc.watermarkLe)
      simp only [isActive, lookupTx_set_other S0.txTable hNe] at hAct
      exact hSc.activeCovered tid hLt hAct
    · intro tid hLt hNotIn
      have hNe : S0.nextTxId ≠ tid := Nat.ne_of_gt (Nat.lt_of_lt_of_le hLt hSc.watermarkLe)
      simp only [isCommitted, lookupTx_set_other S0.txTable hNe]
      exact hSc.committedStable tid hLt hNotIn
  | writeKey _ _ _ _ =>
    exact ⟨hSc.watermarkLe, hSc.activeCovered, hSc.committedStable⟩
  | commitTxn tid hAct =>
    refine ⟨hSc.watermarkLe, ?_, ?_⟩
    · intro t hLt hAct'
      by_cases hEq : tid = t
      · subst hEq
        simp [isActive, lookupTx_set_self] at hAct'
      · simp only [isActive, lookupTx_set_other S0.txTable hEq] at hAct'
        exact hSc.activeCovered t hLt hAct'
    · intro t hLt hNotIn
      by_cases hEq : tid = t
      · subst hEq
        have hIn := hSc.activeCovered tid hLt hAct
        rw [hIn] at hNotIn
        cases hNotIn
      · simp only [isCommitted, lookupTx_set_other S0.txTable hEq]
        exact hSc.committedStable t hLt hNotIn
  | abortTxn tid hAct =>
    refine ⟨hSc.watermarkLe, ?_, ?_⟩
    · intro t hLt hAct'
      by_cases hEq : tid = t
      · subst hEq
        simp [isActive, lookupTx_set_self] at hAct'
      · simp only [isActive, lookupTx_set_other S0.txTable hEq] at hAct'
        exact hSc.activeCovered t hLt hAct'
    · intro t hLt hNotIn
      by_cases hEq : tid = t
      · subst hEq
        have hIn := hSc.activeCovered tid hLt hAct
        rw [hIn] at hNotIn
        cases hNotIn
      · simp only [isCommitted, lookupTx_set_other S0.txTable hEq]
        exact hSc.committedStable t hLt hNotIn
  | splitLeaf _ =>
    exact ⟨hSc.watermarkLe, hSc.activeCovered, hSc.committedStable⟩

/-- Theorem 21 (Visibility Invariance Across Any Reachable Future State):
    Under `SnapConsistent tbl0 S snap`, `isVisible S.txTable snap v` is identical
    to `isVisible tbl0 snap v` for every version `v`. -/
theorem isVisible_eq_origin {tbl0 : TxTable} {S : DbState} {snap : Snapshot}
    (hSc : SnapConsistent tbl0 S snap) (v : Version) :
    isVisible S.txTable snap v = isVisible tbl0 snap v := by
  simp only [isVisible]
  by_cases hLt : v.txId < snap.watermark
  · simp only [hLt, decide_true, Bool.true_and]
    cases hAct : snap.activeSet.contains v.txId with
    | true => simp
    | false =>
      simp only [Bool.not_false, Bool.true_and]
      exact hSc.committedStable v.txId hLt hAct
  · simp [hLt]

/-- Theorem 22 (Consistent Prefix of Committed Transaction IDs — Multi-Step):
    For `snap := takeSnapshot S0 readerId` and ANY future state `S1` reachable
    via `StepStar S0 S1`, a version `v` is visible to `snap` in `S1` if and only
    if `v.txId < S0.nextTxId` AND `v.txId` was already committed in `S0`! -/
theorem visible_txids_exact_prefix_at_snapshot {S0 S1 : DbState}
    (readerId : TxId) (hSteps : StepStar S0 S1) (v : Version) :
    isVisible S1.txTable (takeSnapshot S0 readerId) v = true ↔
      (v.txId < S0.nextTxId ∧ isCommitted S0.txTable v.txId = true) := by
  have hSc : SnapConsistent S0.txTable S1 (takeSnapshot S0 readerId) := by
    induction hSteps with
    | refl => exact takeSnapshot_consistent S0 readerId
    | tail _ hStep ih => exact step_preserves_snapConsistent ih hStep
  rw [isVisible_eq_origin hSc v]
  simp only [isVisible, takeSnapshot, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro ⟨⟨hLtDec, _⟩, hComm⟩
    exact ⟨of_decide_eq_true hLtDec, hComm⟩
  · intro ⟨hLt, hComm⟩
    refine ⟨⟨decide_eq_true hLt, ?_⟩, hComm⟩
    cases hIn : (activeTxIds S0.txTable).contains v.txId with
    | false => rfl
    | true =>
      have hAct := activeTxIds_sound hIn
      simp only [isCommitted, beq_iff_eq] at hComm
      simp [isActive, hComm] at hAct

/-- Lemma: Active transactions in `S` are never visible to a consistent snapshot. -/
theorem active_tx_invisible_to_snap {tbl0 : TxTable} {S : DbState} {snap : Snapshot}
    (hSc : SnapConsistent tbl0 S snap) {tid : TxId} (hAct : isActive S.txTable tid = true)
    (payload : Payload) :
    isVisible S.txTable snap ⟨tid, payload⟩ = false := by
  simp only [isVisible]
  by_cases hLt : tid < snap.watermark
  · have hIn := hSc.activeCovered tid hLt hAct
    rw [hIn]
    simp [hLt]
  · simp [hLt]

/-- Lemma: `resolveChain` and `visibleValue` depend only on `isVisible`. -/
theorem resolveChain_congr {tbl1 tbl2 : TxTable} {snap : Snapshot}
    (hEq : ∀ v, isVisible tbl1 snap v = isVisible tbl2 snap v) (chain : List Version) :
    resolveChain tbl1 snap chain = resolveChain tbl2 snap chain := by
  induction chain with
  | nil => rfl
  | cons v rest ih =>
    simp only [resolveChain, hEq v, ih]

theorem visibleValue_congr {tbl1 tbl2 : TxTable} {snap : Snapshot}
    (hEq : ∀ v, isVisible tbl1 snap v = isVisible tbl2 snap v) (chain : List Version) :
    visibleValue tbl1 snap chain = visibleValue tbl2 snap chain := by
  simp only [visibleValue, resolveChain_congr hEq chain]

/-- Theorem 23 (Zero Non-Repeatable Reads — Single Step):
    Every single database transition preserves `bplusRead` for every key `k`
    under any consistent snapshot. -/
theorem repeatable_read_step {tbl0 : TxTable} {S0 S1 : DbState} {snap : Snapshot}
    (hWf : WellFormed S0) (hSc : SnapConsistent tbl0 S0 snap) (hStep : Step S0 S1)
    (k : Key) :
    bplusRead S1.tree S1.txTable snap k = bplusRead S0.tree S0.txTable snap k := by
  have hSc1 : SnapConsistent tbl0 S1 snap := step_preserves_snapConsistent hSc hStep
  have hVisEq : ∀ v, isVisible S1.txTable snap v = isVisible S0.txTable snap v := by
    intro v
    rw [isVisible_eq_origin hSc1 v, isVisible_eq_origin hSc v]
  cases hStep with
  | beginTxn =>
    simp only [bplusRead]
    cases bplusLookupChain k S0.tree with
    | none => rfl
    | some ch => exact visibleValue_congr hVisEq ch
  | commitTxn _ _ =>
    simp only [bplusRead]
    cases bplusLookupChain k S0.tree with
    | none => rfl
    | some ch => exact visibleValue_congr hVisEq ch
  | abortTxn _ _ =>
    simp only [bplusRead]
    cases bplusLookupChain k S0.tree with
    | none => rfl
    | some ch => exact visibleValue_congr hVisEq ch
  | splitLeaf mid =>
    exact splitLeafNode_preserves_bplusRead mid hWf.treeBounded S0.txTable snap k
  | writeKey tid kw payload hAct =>
    simp only [bplusRead]
    by_cases hEq : k = kw
    · subst hEq
      rw [bplusLookupChain_prepend_self k ⟨tid, payload⟩ hWf.treeBounded trivial trivial]
      dsimp only
      have hInvis := active_tx_invisible_to_snap hSc hAct payload
      rw [visibleValue_prepend_invisible hInvis]
      cases bplusLookupChain k S0.tree with
      | none => rfl
      | some _ => rfl
    · rw [bplusLookupChain_prepend_other ⟨tid, payload⟩ hWf.treeBounded hEq]

/-- Theorem 24 (Zero Non-Repeatable Reads — Arbitrary Concurrent Schedule):
    For `snap := takeSnapshot S0 readerId` and ANY sequence of concurrent
    transactions and B+Tree splits `StepStar S0 S1`, every key `k` reads the
    exact same value in `S1` as in `S0`. -/
theorem repeatable_read_star {S0 S1 : DbState} (readerId : TxId)
    (hWf : WellFormed S0) (hSteps : StepStar S0 S1) (k : Key) :
    bplusRead S1.tree S1.txTable (takeSnapshot S0 readerId) k =
      bplusRead S0.tree S0.txTable (takeSnapshot S0 readerId) k := by
  have hInv : ∀ {S : DbState}, StepStar S0 S →
      WellFormed S ∧
      SnapConsistent S0.txTable S (takeSnapshot S0 readerId) ∧
      bplusRead S.tree S.txTable (takeSnapshot S0 readerId) k =
        bplusRead S0.tree S0.txTable (takeSnapshot S0 readerId) k := by
    intro S hSt
    induction hSt with
    | refl => exact ⟨hWf, takeSnapshot_consistent S0 readerId, rfl⟩
    | tail _ hStep ih =>
      rcases ih with ⟨hWf', hSc', hRead'⟩
      refine ⟨step_preserves_wellFormed hWf' hStep,
              step_preserves_snapConsistent hSc' hStep, ?_⟩
      rw [repeatable_read_step hWf' hSc' hStep k, hRead']
  exact (hInv hSteps).2.2

/-! ## Section 6: Range Scan Stability (Zero Phantom Reads) -/

/-- Helper: `filterRangeVisible` depends only on `isVisible`. -/
theorem filterRangeVisible_congr {tbl1 tbl2 : TxTable} {snap : Snapshot} (lo hi : Key)
    (hEq : ∀ v, isVisible tbl1 snap v = isVisible tbl2 snap v) (slots : List LeafSlot) :
    filterRangeVisible tbl1 snap lo hi slots = filterRangeVisible tbl2 snap lo hi slots := by
  induction slots with
  | nil => rfl
  | cons s rest ih =>
    simp only [filterRangeVisible, visibleValue_congr hEq s.chain, ih]

/-- Helper: `filterRangeVisible` distributes over list append. -/
theorem filterRangeVisible_append (tbl : TxTable) (snap : Snapshot) (lo hi : Key)
    (l1 l2 : List LeafSlot) :
    filterRangeVisible tbl snap lo hi (l1 ++ l2) =
      filterRangeVisible tbl snap lo hi l1 ++ filterRangeVisible tbl snap lo hi l2 := by
  induction l1 with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, filterRangeVisible, ih]
    by_cases hR : (lo ≤ s.key && s.key ≤ hi) = true
    · simp only [hR, ↓reduceIte]
      cases visibleValue tbl snap s.chain <;> simp
    · simp only [hR, ↓reduceIte, Bool.false_eq_true]

/-- Helper: Prepending an invisible version in leaf slots preserves `filterRangeVisible`. -/
theorem filterRangeVisible_prependInSlots_invisible (tbl : TxTable) (snap : Snapshot)
    (lo hi k : Key) {v : Version} (hInvis : isVisible tbl snap v = false)
    (slots : List LeafSlot) :
    filterRangeVisible tbl snap lo hi (prependInSlots k v slots) =
      filterRangeVisible tbl snap lo hi slots := by
  induction slots with
  | nil =>
    simp [prependInSlots, filterRangeVisible, visibleValue, resolveChain, hInvis]
  | cons s rest ih =>
    simp only [prependInSlots]
    by_cases hLt : k < s.key
    · simp [hLt, filterRangeVisible, visibleValue, resolveChain, hInvis]
    · by_cases hEq : k = s.key
      · subst hEq
        simp only [hLt, beq_self_eq_true, ↓reduceIte, filterRangeVisible,
          visibleValue_prepend_invisible hInvis]
      · have hBeq : (k == s.key) = false := beq_false_of_ne hEq
        simp only [hLt, hBeq, ↓reduceIte, Bool.false_eq_true, filterRangeVisible, ih]

/- Helper: Prepending an invisible version anywhere in a B+Tree preserves `bplusRangeScan`. -/
mutual
  theorem bplusRangeScan_prepend_invisible {lo hi : Option Key} {node : BPlusNode}
      (tbl : TxTable) (snap : Snapshot) (rlo rhi k : Key) {v : Version}
      (hBnd : BPlusBounded lo hi node) (hInvis : isVisible tbl snap v = false) :
      bplusRangeScan (bplusPrependVersion k v node) tbl snap rlo rhi =
        bplusRangeScan node tbl snap rlo rhi := by
    match hBnd with
    | .leaf _ _ =>
      exact filterRangeVisible_prependInSlots_invisible tbl snap rlo rhi k hInvis _
    | .internal _ hCh =>
      exact filterRangeVisible_prependInChildren_invisible tbl snap rlo rhi k hCh hInvis

  theorem filterRangeVisible_prependInChildren_invisible {lo hi : Option Key}
      {seps : List Key} {cs : List BPlusNode}
      (tbl : TxTable) (snap : Snapshot) (rlo rhi k : Key) {v : Version}
      (hCh : ChildrenBounded lo hi seps cs) (hInvis : isVisible tbl snap v = false) :
      filterRangeVisible tbl snap rlo rhi (allSlotsList (prependInChildren k v seps cs)) =
        filterRangeVisible tbl snap rlo rhi (allSlotsList cs) := by
    match hCh with
    | .last hC =>
      simp only [prependInChildren, allSlotsList, List.append_nil]
      exact bplusRangeScan_prepend_invisible tbl snap rlo rhi k hC hInvis
    | @ChildrenBounded.cons _ _ s seps' c cs' _ _ hC hCs =>
      simp only [prependInChildren]
      by_cases hLt : k < s
      · simp only [hLt, ↓reduceIte, allSlotsList, filterRangeVisible_append]
        rw [show filterRangeVisible tbl snap rlo rhi (allSlots (bplusPrependVersion k v c)) =
            filterRangeVisible tbl snap rlo rhi (allSlots c) from
            bplusRangeScan_prepend_invisible tbl snap rlo rhi k hC hInvis]
      · simp only [hLt, ↓reduceIte, allSlotsList, filterRangeVisible_append]
        rw [filterRangeVisible_prependInChildren_invisible tbl snap rlo rhi k hCs hInvis]
end

/-- Theorem 25 (Zero Phantom Reads — Single Step):
    Every database transition preserves exact range scan output `[rlo, rhi]` for
    any consistent snapshot. -/
theorem range_scan_no_phantoms_step {tbl0 : TxTable} {S0 S1 : DbState} {snap : Snapshot}
    (hWf : WellFormed S0) (hSc : SnapConsistent tbl0 S0 snap) (hStep : Step S0 S1)
    (rlo rhi : Key) :
    bplusRangeScan S1.tree S1.txTable snap rlo rhi =
      bplusRangeScan S0.tree S0.txTable snap rlo rhi := by
  have hSc1 := step_preserves_snapConsistent hSc hStep
  have hVisEq : ∀ v, isVisible S1.txTable snap v = isVisible S0.txTable snap v := by
    intro v
    rw [isVisible_eq_origin hSc1 v, isVisible_eq_origin hSc v]
  cases hStep with
  | beginTxn => exact filterRangeVisible_congr rlo rhi hVisEq (allSlots S0.tree)
  | commitTxn _ _ => exact filterRangeVisible_congr rlo rhi hVisEq (allSlots S0.tree)
  | abortTxn _ _ => exact filterRangeVisible_congr rlo rhi hVisEq (allSlots S0.tree)
  | splitLeaf mid =>
    simp only [bplusRangeScan, splitLeafNode_allSlots]
  | writeKey tid kw payload hAct =>
    have hInvis := active_tx_invisible_to_snap hSc hAct payload
    exact bplusRangeScan_prepend_invisible S0.txTable snap rlo rhi kw hWf.treeBounded hInvis

/-- Theorem 26 (Zero Phantom Reads — Arbitrary Concurrent Schedule):
    Under any sequence of concurrent transactions and splits `StepStar S0 S1`,
    `bplusRangeScan` for `takeSnapshot S0 readerId` returns the exact same sorted
    key-value list in `S1` as in `S0`. -/
theorem range_scan_no_phantoms_star {S0 S1 : DbState} (readerId : TxId)
    (hWf : WellFormed S0) (hSteps : StepStar S0 S1) (rlo rhi : Key) :
    bplusRangeScan S1.tree S1.txTable (takeSnapshot S0 readerId) rlo rhi =
      bplusRangeScan S0.tree S0.txTable (takeSnapshot S0 readerId) rlo rhi := by
  have hInv : ∀ {S : DbState}, StepStar S0 S →
      WellFormed S ∧
      SnapConsistent S0.txTable S (takeSnapshot S0 readerId) ∧
      bplusRangeScan S.tree S.txTable (takeSnapshot S0 readerId) rlo rhi =
        bplusRangeScan S0.tree S0.txTable (takeSnapshot S0 readerId) rlo rhi := by
    intro S hSt
    induction hSt with
    | refl => exact ⟨hWf, takeSnapshot_consistent S0 readerId, rfl⟩
    | tail _ hStep ih =>
      rcases ih with ⟨hWf', hSc', hScan'⟩
      refine ⟨step_preserves_wellFormed hWf' hStep,
              step_preserves_snapConsistent hSc' hStep, ?_⟩
      rw [range_scan_no_phantoms_step hWf' hSc' hStep rlo rhi, hScan']
  exact (hInv hSteps).2.2

/-! ## Section 7: Garbage Collection (Vacuum) Soundness -/

/-- Vacuum / garbage-collect a version chain given a safe low-water horizon `horizon`:
    once a committed version with `v.txId < horizon` is reached, all older versions
    behind it are pruned (since every snapshot with `watermark ≥ horizon` and no
    active txId `< horizon` will stop at or before `v`). -/
def gcChain (horizon : TxId) (tbl : TxTable) : List Version → List Version
  | [] => []
  | v :: rest =>
    if decide (v.txId < horizon) && isCommitted tbl v.txId then
      [v]
    else
      v :: gcChain horizon tbl rest

/-- Theorem 27 (Garbage Collection Visibility Soundness):
    For any snapshot whose watermark is `≥ horizon` and whose `activeSet` contains
    no transaction `< horizon`, `gcChain horizon tbl` preserves exact `resolveChain`
    semantics. -/
theorem gcChain_preserves_resolve {horizon : TxId} {tbl : TxTable} {snap : Snapshot}
    (hWm : horizon ≤ snap.watermark)
    (hNoAct : ∀ tid, tid < horizon → snap.activeSet.contains tid = false)
    (chain : List Version) :
    resolveChain tbl snap (gcChain horizon tbl chain) = resolveChain tbl snap chain := by
  induction chain with
  | nil => rfl
  | cons v rest ih =>
    simp only [gcChain]
    by_cases hCut : (decide (v.txId < horizon) && isCommitted tbl v.txId) = true
    · simp only [hCut, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCut
      rcases hCut with ⟨hLtH, hComm⟩
      have hLtW : v.txId < snap.watermark := Nat.lt_of_lt_of_le hLtH hWm
      have hNotAct : snap.activeSet.contains v.txId = false := hNoAct v.txId hLtH
      have hVis : isVisible tbl snap v = true := by
        simp only [isVisible, decide_eq_true hLtW, hNotAct, hComm, Bool.not_false, Bool.and_true]
      simp [resolveChain, hVis]
    · simp only [hCut, ↓reduceIte, Bool.false_eq_true, resolveChain]
      by_cases hVis : isVisible tbl snap v = true
      · simp [hVis]
      · simp [hVis, ih]

/-- Theorem 28 (Garbage Collection Preserves `visibleValue`): -/
theorem gcChain_preserves_visibleValue {horizon : TxId} {tbl : TxTable} {snap : Snapshot}
    (hWm : horizon ≤ snap.watermark)
    (hNoAct : ∀ tid, tid < horizon → snap.activeSet.contains tid = false)
    (chain : List Version) :
    visibleValue tbl snap (gcChain horizon tbl chain) = visibleValue tbl snap chain := by
  simp only [visibleValue, gcChain_preserves_resolve hWm hNoAct chain]

/-! ## Section 8: Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy visibility #1: forgets to check `isCommitted` (only checks watermark & activeSet). -/
def buggyVisibleNoCommitCheck (snap : Snapshot) (v : Version) : Bool :=
  decide (v.txId < snap.watermark) && !(snap.activeSet.contains v.txId)

/-- Negative Control 1 (Dirty Read Refutation):
    Omitting the `isCommitted` check allows reading an aborted transaction's write. -/
theorem neg_ctrl_dirty_read_ignores_status :
    ¬ (∀ (tbl : TxTable) (snap : Snapshot) (v : Version),
        buggyVisibleNoCommitCheck snap v = true → isCommitted tbl v.txId = true) := by
  intro hAll
  have hBad := hAll [(1, .aborted)] ⟨10, 5, []⟩ ⟨1, .live 999⟩ (by decide)
  exact absurd hBad (by decide)

/-- Buggy visibility #2: forgets `snap.activeSet` (only checks watermark & committed). -/
def buggyVisibleNoActiveSet (tbl : TxTable) (snap : Snapshot) (v : Version) : Bool :=
  decide (v.txId < snap.watermark) && isCommitted tbl v.txId

def buggyResolveNoActiveSet (tbl : TxTable) (snap : Snapshot) : List Version → Option Version
  | [] => none
  | v :: rest =>
    if buggyVisibleNoActiveSet tbl snap v then some v else buggyResolveNoActiveSet tbl snap rest

/-- Negative Control 2 (Non-Repeatable Read from Missing `activeSet`):
    Ignoring `snap.activeSet` causes a snapshot taken while tx 2 is active to see
    tx 2's write once tx 2 commits, breaking repeatable reads. -/
theorem neg_ctrl_non_repeatable_read_missing_active_set :
    ¬ (∀ (S0 S1 : DbState) (readerId : TxId) (chain : List Version),
        Step S0 S1 →
        buggyResolveNoActiveSet S1.txTable (takeSnapshot S0 readerId) chain =
          buggyResolveNoActiveSet S0.txTable (takeSnapshot S0 readerId) chain) := by
  intro hAll
  let S0 : DbState := { nextTxId := 3, txTable := [(2, .active), (1, .committed)], tree := .leaf [] }
  let S1 : DbState := { nextTxId := 3, txTable := setTxStatus S0.txTable 2 .committed, tree := .leaf [] }
  have hStep : Step S0 S1 := Step.commitTxn S0 2 (by decide)
  have hEq := hAll S0 S1 10 [⟨2, .live 200⟩, ⟨1, .live 100⟩] hStep
  have hNe : buggyResolveNoActiveSet S1.txTable (takeSnapshot S0 10) [⟨2, .live 200⟩, ⟨1, .live 100⟩] ≠
             buggyResolveNoActiveSet S0.txTable (takeSnapshot S0 10) [⟨2, .live 200⟩, ⟨1, .live 100⟩] := by
    decide
  exact hNe hEq

/-- Buggy visibility #3: forgets `v.txId < snap.watermark` (reads any committed txId). -/
def buggyVisibleNoWatermark (tbl : TxTable) (snap : Snapshot) (v : Version) : Bool :=
  !(snap.activeSet.contains v.txId) && isCommitted tbl v.txId

/-- Negative Control 3 (Future Commit Leak from Missing Watermark):
    Omitting the watermark bound allows a snapshot with `watermark = 3` to see
    a committed write from future transaction `txId = 5`. -/
theorem neg_ctrl_non_repeatable_read_unbounded_watermark :
    ¬ (∀ (tbl : TxTable) (snap : Snapshot) (v : Version),
        buggyVisibleNoWatermark tbl snap v = true → v.txId < snap.watermark) := by
  intro hAll
  have hLt : 5 < 3 := hAll [(5, .committed)] ⟨10, 3, []⟩ ⟨5, .live 500⟩ (by decide)
  exact absurd hLt (by decide)

/-- Negative Control 4 (Unsorted Version Chain Returns Stale Version):
    If `ChainDesc` is violated (older committed version placed ahead of newer
    committed version), `resolveChain` returns the stale older version rather
    than the maximum visible `txId`. -/
theorem neg_ctrl_unsorted_chain_misses_latest :
    ¬ (∀ (tbl : TxTable) (snap : Snapshot) (chain : List Version) (v w : Version),
        resolveChain tbl snap chain = some v →
        w ∈ chain → isVisible tbl snap w = true → w.txId ≤ v.txId) := by
  intro hAll
  let tbl : TxTable := [(2, .committed), (1, .committed)]
  let snap : Snapshot := ⟨10, 5, []⟩
  let badChain : List Version := [⟨1, .live 100⟩, ⟨2, .live 200⟩]
  have hLe : 2 ≤ 1 := hAll tbl snap badChain ⟨1, .live 100⟩ ⟨2, .live 200⟩
    (by decide) (List.Mem.tail _ (List.Mem.head _)) (by decide)
  exact absurd hLe (by decide)

/-- Buggy GC: unconditionally drops all versions after the chain head. -/
def buggyGcKeepHeadOnly : List Version → List Version
  | [] => []
  | v :: _ => [v]

/-- Negative Control 5 (Unsafe GC Loses Snapshot Visibility):
    Aggressively pruning everything behind an uncommitted or post-watermark head
    destroys the version needed by an active older snapshot. -/
theorem neg_ctrl_unsafe_gc_drops_visible_version :
    ¬ (∀ (tbl : TxTable) (snap : Snapshot) (chain : List Version),
        resolveChain tbl snap (buggyGcKeepHeadOnly chain) = resolveChain tbl snap chain) := by
  intro hAll
  let tbl : TxTable := [(5, .committed), (1, .committed)]
  let snap : Snapshot := ⟨10, 3, []⟩
  let chain : List Version := [⟨5, .live 500⟩, ⟨1, .live 100⟩]
  have hEq := hAll tbl snap chain
  have hNe : resolveChain tbl snap (buggyGcKeepHeadOnly chain) ≠ resolveChain tbl snap chain := by
    decide
  exact hNe hEq

/-- Negative Control 6 (Misrouted B+Tree Separator Breaks Lookup Soundness):
    When a B+Tree internal node has an invalid separator violating `BPlusBounded`,
    `bplusLookupChain` fails to find a key that exists in `allSlots`. -/
theorem neg_ctrl_bplus_misrouted_separator :
    ¬ (∀ (node : BPlusNode) (k : Key),
        bplusLookupChain k node = findSlot k (allSlots node)) := by
  intro hAll
  let badTree : BPlusNode :=
    .internal [10]
      [ .leaf [⟨5, [⟨1, .live 50⟩]⟩, ⟨15, [⟨1, .live 150⟩]⟩]
      , .leaf [⟨20, [⟨1, .live 200⟩]⟩] ]
  have hEq := hAll badTree 15
  have hNe : bplusLookupChain 15 badTree ≠ findSlot 15 (allSlots badTree) := by decide
  exact hNe hEq

/-! ## Section 9: Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: Active and aborted writes are skipped; reader sees committed version. -/
theorem witness_dirty_read_blocked :
    let tbl : TxTable := [(4, .active), (3, .aborted), (2, .committed), (1, .committed)]
    let snap : Snapshot := ⟨99, 5, [4]⟩
    let tree : BPlusNode :=
      .internal [50]
        [ .leaf [⟨10, [⟨4, .live 400⟩, ⟨3, .live 300⟩, ⟨2, .live 200⟩, ⟨1, .live 100⟩]⟩]
        , .leaf [⟨60, [⟨3, .live 600⟩]⟩] ]
    bplusRead tree tbl snap 10 = some 200 ∧ bplusRead tree tbl snap 60 = none := by
  decide

/-- Witness 2: Repeatable read across concurrent commit of an active tx and a new tx. -/
theorem witness_repeatable_read_across_concurrent_commit :
    let s0Tree : BPlusNode :=
      .leaf [⟨7, [⟨2, .live 222⟩, ⟨1, .live 111⟩]⟩]
    let s0 : DbState :=
      { nextTxId := 3, txTable := [(2, .active), (1, .committed)], tree := s0Tree }
    let snap := takeSnapshot s0 100
    let s1Tree := bplusPrependVersion 7 ⟨3, .live 333⟩ s0Tree
    let s1Tbl := setTxStatus (setTxStatus (setTxStatus s0.txTable 2 .committed) 3 .active) 3 .committed
    bplusRead s0Tree s0.txTable snap 7 = some 111 ∧
    bplusRead s1Tree s1Tbl snap 7 = some 111 ∧
    bplusRead s1Tree s1Tbl ⟨101, 4, []⟩ 7 = some 333 := by
  decide

/-- Witness 3: Delete tombstone hides key from newer snapshots while older snapshot still reads it. -/
theorem witness_tombstone_delete_isolation :
    let tbl : TxTable := [(3, .committed), (1, .committed)]
    let tree : BPlusNode := .leaf [⟨42, [⟨3, .tombstone⟩, ⟨1, .live 777⟩]⟩]
    let oldSnap : Snapshot := ⟨50, 3, []⟩
    let newSnap : Snapshot := ⟨51, 4, []⟩
    bplusRead tree tbl oldSnap 42 = some 777 ∧
    bplusRead tree tbl newSnap 42 = none :=
  ⟨rfl, rfl⟩

/-- Witness 4: Range scan has zero phantom reads when a new key is inserted after snapshot. -/
theorem witness_range_scan_no_phantoms :
    let s0Tree : BPlusNode :=
      .leaf [⟨10, [⟨1, .live 10⟩]⟩, ⟨30, [⟨1, .live 30⟩]⟩]
    let s0 : DbState := { nextTxId := 2, txTable := [(1, .committed)], tree := s0Tree }
    let snap := takeSnapshot s0 80
    let s1Tree := bplusPrependVersion 20 ⟨2, .live 20⟩ s0Tree
    let s1Tbl := setTxStatus (setTxStatus s0.txTable 2 .active) 2 .committed
    bplusRangeScan s0Tree s0.txTable snap 10 30 = [(10, 10), (30, 30)] ∧
    bplusRangeScan s1Tree s1Tbl snap 10 30 = [(10, 10), (30, 30)] ∧
    bplusRangeScan s1Tree s1Tbl ⟨81, 3, []⟩ 10 30 = [(10, 10), (20, 20), (30, 30)] :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 5: B+Tree leaf split preserves MVCC reads across every key. -/
theorem witness_bplus_leaf_split_preserves_mvcc_read :
    let tbl : TxTable := [(2, .committed), (1, .committed)]
    let snap : Snapshot := ⟨90, 3, []⟩
    let leaf : BPlusNode :=
      .leaf [ ⟨5, [⟨1, .live 50⟩]⟩
            , ⟨15, [⟨2, .live 152⟩, ⟨1, .live 151⟩]⟩
            , ⟨25, [⟨1, .live 250⟩]⟩
            , ⟨35, [⟨2, .tombstone⟩, ⟨1, .live 350⟩]⟩ ]
    let split := splitLeafNode 2 leaf
    bplusRead split tbl snap 5 = bplusRead leaf tbl snap 5 ∧
    bplusRead split tbl snap 15 = bplusRead leaf tbl snap 15 ∧
    bplusRead split tbl snap 25 = bplusRead leaf tbl snap 25 ∧
    bplusRead split tbl snap 35 = bplusRead leaf tbl snap 35 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Witness 6: Safe GC vacuum prunes obsolete versions while preserving snapshot resolution. -/
theorem witness_gc_preserves_snapshot_visibility :
    let tbl : TxTable := [(5, .active), (4, .committed), (2, .committed), (1, .committed)]
    let chain : List Version := [⟨5, .live 500⟩, ⟨4, .live 400⟩, ⟨2, .live 200⟩, ⟨1, .live 100⟩]
    let pruned := gcChain 3 tbl chain
    let snap3 : Snapshot := ⟨70, 3, []⟩
    let snap5 : Snapshot := ⟨71, 5, []⟩
    pruned = [⟨5, .live 500⟩, ⟨4, .live 400⟩, ⟨2, .live 200⟩] ∧
    visibleValue tbl snap3 pruned = visibleValue tbl snap3 chain ∧
    visibleValue tbl snap5 pruned = visibleValue tbl snap5 chain :=
  ⟨rfl, rfl, rfl⟩

end ZedVerify.BplusTreeMvccSnapshotIsolationSound
