/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Perceus Size-Class Slab & Frameless Single-Chain Drop Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PerceusSlabReuseSound.lean

  Complete zero-trust, zero-import formal proofs modeling the exact Perceus
  runtime heap in `zed/selfhost/stage1_driver/rt_shim.c`:
    - Size-class node freelists (`g_s1_node_slab[cls]`, classes 1..32, cap 1024)
    - Size-class flat buffer freelists (`g_s1_buf_slab[bi]`, caps 4..512, limits 256/64)
    - Live object counter (`g_s1_live_objects`)
    - Hardened audit bypass (`ZED_RT_STRICT=1` -> quarantine & slab bypass)
    - Frameless leaf-first / single-chain drop (`s1_rc_drop_slow`) including:
        * box 0-dead, 1-dead tail-restart, 1-dead slab-full `h0->meta` restoration
          fallback, and 2-dead `h0->meta` restoration fallback
        * pair 0-dead, 1-dead tail-restart, 1-dead slab-full `h0->meta` restoration
          fallback (including aliased `ws[0] = ws[1]`), and 2-dead fallback
        * flat non-RC array `buf_slab` recycling & slab-full fallback
        * leaf string fast free & strict/bigint bypass to `s1_rc_drop_iter`

  Main Theorems:
    Part 1 — Runtime Heap, Size-Class Slabs, Refcount & Zero-UAF Invariants
      - `bufSlabIdx_lt`, `nodeSlabCls_lt`, `nodeSlabCls_box_mask_indep`, `nodeSlabCls_pair_indep`
      - `slabWf_root_not_in_nodeSlab`, `slabWf_child_not_in_nodeSlab`, `slabWf_arrBuf_not_in_bufSlab`

    Part 2 — Size-Class Slab Alloc/Free, `ZED_RT_STRICT` Bypass & Conservation
      - `allocNode_leaf_preserves_wf`
      - `freeNodeCls_leaf_preserves_wf`
      - `strict_allocNode_bypasses_slab`, `strict_freeNodeCls_bypasses_slab`
      - `strict_allocBuf_bypasses_slab`, `strict_freeBuf_bypasses_slab`
      - `drainSlabs_preserves_wf`
      - `alloc_drop_leaf_conserves_liveObjects`

    Part 3 — Iterative Worklist Drop (`s1_rc_drop_iter`): Zero-UAF & Conservation
      - `dropRoot_enters_dropWf`
      - `dropIterStep_preserves_dropWf`
      - `dropIterLoop_preserves_wf`
      - `dropIter_zero_uaf_and_conservation`

    Part 4 — Frameless `s1_rc_drop_slow` Exact Equivalence to `s1_rc_drop_iter`
      - `dropSlow_eq_dropIter` (exact state equality across all branches & fallbacks)
      - `dropSlow_zero_uaf_and_conservation`

    Part 5 — Fail-Closed Negative Controls & Kernel-Checked Executable Witnesses
      - `neg_two_dead_without_meta_restore_double_decrements`
      - `neg_slab_full_without_rc_restore_leaks_child`
      - `neg_strict_push_violates_strict_invariant`
      - `neg_push_live_node_violates_zero_uaf`
      - Executable `decide` witnesses for single-chain, 2-dead, slab-full, aliased-pair,
        flat-array `buf_slab`, and `ZED_RT_STRICT` bypass

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusSlabReuseSound.lean
-/

namespace ZedVerify.PerceusSlabReuseSound

/-! ============================================================================
    Part 1: Runtime Heap, Size-Class Slabs, Refcount & Zero-UAF Invariants
    ============================================================================ -/

/-- Exact slab constants from `zed/selfhost/stage1_driver/rt_shim.c`. -/
def nodeSlabClasses : Nat := 33
def nodeSlabCap : Nat := 1024
def bufSlabClasses : Nat := 8
def bufSlabCap : Nat := 256
def bufSlabBigCap : Nat := 64
def pairSlabCls : Nat := 2
def arrSlabCls : Nat := 3

/-- Per-bucket capacity limit for `g_s1_buf_slab[bi]`: 64 for `bi >= 6` (256/512), else 256. -/
def bufSlabCapLimit (bi : Nat) : Nat :=
  if bi >= 6 then bufSlabBigCap else bufSlabCap

/-- Exact `s1_buf_slab_idx(cap)` mapping power-of-two flat capacities 4..512 to 0..7. -/
def bufSlabIdx (cap : Nat) : Option Nat :=
  match cap with
  | 4   => some 0
  | 8   => some 1
  | 16  => some 2
  | 32  => some 3
  | 64  => some 4
  | 128 => some 5
  | 256 => some 6
  | 512 => some 7
  | _   => none

theorem bufSlabIdx_lt (cap bi : Nat) (h : bufSlabIdx cap = some bi) : bi < bufSlabClasses := by
  unfold bufSlabIdx at h
  split at h <;> cases h <;> decide

/-- Runtime object kind and header metadata matching `S1RcHdr.meta`. -/
inductive NodeKind where
  | box (nw : Nat) (rcIndices : List Nat)
  | pair (w0Rc : Bool) (w1Rc : Bool)
  | flatArr (isRc : Bool) (bufPtr : Option Nat) (bufCap : Nat)
  | strLeaf (scls : Nat)
  | other (cls : Nat) (childPtrs : List Nat)
  deriving DecidableEq, Repr

/-- Exact `s1_node_slab_cls(meta)` size-class classifier. -/
def nodeSlabCls : NodeKind → Nat
  | .box nw _      => if 1 ≤ nw ∧ nw < nodeSlabClasses then nw else 0
  | .pair _ _      => pairSlabCls
  | .flatArr _ _ _ => arrSlabCls
  | .strLeaf scls  => if 1 ≤ scls ∧ scls < nodeSlabClasses then scls else 0
  | .other cls _   => if 1 ≤ cls ∧ cls < nodeSlabClasses then cls else 0

theorem nodeSlabCls_lt (k : NodeKind) : nodeSlabCls k < nodeSlabClasses := by
  cases k with
  | box nw _ =>
    simp only [nodeSlabCls]
    split
    · omega
    · decide
  | pair _ _ => simp [nodeSlabCls, pairSlabCls, nodeSlabClasses]
  | flatArr _ _ _ => simp [nodeSlabCls, arrSlabCls, nodeSlabClasses]
  | strLeaf scls =>
    simp only [nodeSlabCls]
    split
    · omega
    · decide
  | other cls _ =>
    simp only [nodeSlabCls]
    split
    · omega
    · decide

theorem nodeSlabCls_box_mask_indep (nw : Nat) (m1 m2 : List Nat) :
    nodeSlabCls (.box nw m1) = nodeSlabCls (.box nw m2) := rfl

theorem nodeSlabCls_pair_indep (a1 b1 a2 b2 : Bool) :
    nodeSlabCls (.pair a1 b1) = nodeSlabCls (.pair a2 b2) := rfl

/-- A Perceus runtime heap cell with refcount, immortality flag, DAG allocation
    rank (strictly decreasing along child edges even across slab address reuse),
    header metadata `kind`, and payload word slots. -/
structure Cell where
  rc : Nat
  immortal : Bool
  rank : Nat
  kind : NodeKind
  slots : List (Option Nat)
  deriving DecidableEq, Repr

/-- Look up payload slot `k` (returning `none` for null/out-of-bounds). -/
def listGetOpt : List (Option Nat) → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Extract non-null RC child pointers from a `box` according to its RC bitmask indices. -/
def boxChildren (slots : List (Option Nat)) : List Nat → List Nat
  | [] => []
  | k :: ks =>
    match listGetOpt slots k with
    | some q => q :: boxChildren slots ks
    | none => boxChildren slots ks

/-- Extract non-null RC child pointers from a `pair` according to `(w0Rc, w1Rc)`. -/
def pairChildren (slots : List (Option Nat)) (w0Rc w1Rc : Bool) : List Nat :=
  let c0 := if w0Rc then match listGetOpt slots 0 with | some q => [q] | none => [] else []
  let c1 := if w1Rc then match listGetOpt slots 1 with | some q => [q] | none => [] else []
  c0 ++ c1

/-- Extract all RC-tracked child pointers of a heap cell in exact traversal order. -/
def cellChildren (c : Cell) : List Nat :=
  match c.kind with
  | .box _ rcIdx => boxChildren c.slots rcIdx
  | .pair w0 w1 => pairChildren c.slots w0 w1
  | .flatArr true _ _ => c.slots.filterMap id
  | .flatArr false _ _ => []
  | .strLeaf _ => []
  | .other _ cs => cs

/-- Complete Perceus runtime heap state with size-class node and buffer slabs,
    live object counter, strict audit bypass flag, and quarantine log. -/
structure HeapState where
  cells : Nat → Option Cell
  bufs : Nat → Option Nat
  nodeSlab : Nat → List Nat
  bufSlab : Nat → List Nat
  liveObjects : Nat
  nextNodeId : Nat
  nextBufId : Nat
  nextRank : Nat
  strict : Bool
  bigintActive : Bool
  quarantine : List Nat

/-- Pointwise map update helper. -/
def mapUpdate {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem mapUpdate_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    mapUpdate f k v k = v := by
  simp [mapUpdate]

@[simp] theorem mapUpdate_ne {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    mapUpdate f k v x = f x := by
  simp [mapUpdate, h]

theorem mapUpdate_overwrite {α : Type} (f : Nat → α) (k : Nat) (v1 v2 : α) :
    mapUpdate (mapUpdate f k v1) k v2 = mapUpdate f k v2 := by
  funext x
  by_cases h : x = k <;> simp [mapUpdate, h]

theorem mapUpdate_comm {α : Type} (f : Nat → α) (k1 k2 : Nat) (v1 v2 : α) (h : k1 ≠ k2) :
    mapUpdate (mapUpdate f k1 v1) k2 v2 = mapUpdate (mapUpdate f k2 v2) k1 v1 := by
  funext x
  by_cases h1 : x = k1 <;> by_cases h2 : x = k2
  · exact absurd (h1.symm.trans h2) h
  · subst h1; simp [mapUpdate, h]
  · subst h2; simp [mapUpdate, Ne.symm h]
  · simp [mapUpdate, h1, h2]

theorem mapUpdate_id {α : Type} (f : Nat → α) (k : Nat) :
    mapUpdate f k (f k) = f := by
  funext x
  by_cases h : x = k <;> simp [mapUpdate, h]

/-- Set the refcount of cell `p` (no-op if `p` is not live). -/
def setCellRc (st : HeapState) (p : Nat) (newRc : Nat) : HeapState :=
  match st.cells p with
  | none => st
  | some c => { st with cells := mapUpdate st.cells p (some { c with rc := newRc }) }

/-- Set the header `kind` (`h0->meta`) of cell `p` (no-op if `p` is not live). -/
def setCellKind (st : HeapState) (p : Nat) (newKind : NodeKind) : HeapState :=
  match st.cells p with
  | none => st
  | some c => { st with cells := mapUpdate st.cells p (some { c with kind := newKind }) }

/-- Count live cells in `[0, bound)`. -/
def countLiveCells (cells : Nat → Option Cell) : Nat → Nat
  | 0 => 0
  | n + 1 => countLiveCells cells n + (if (cells n).isSome then 1 else 0)

/-- Count occurrences of pointer `p` in a pointer list. -/
def countPtr : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, p => (if x = p then 1 else 0) + countPtr xs p

theorem countPtr_append (xs ys : List Nat) (p : Nat) :
    countPtr (xs ++ ys) p = countPtr xs p + countPtr ys p := by
  induction xs with
  | nil => simp [countPtr]
  | cons x xs ih => simp [countPtr, ih, Nat.add_assoc]

theorem countPtr_pos_iff (xs : List Nat) (p : Nat) :
    0 < countPtr xs p ↔ p ∈ xs := by
  induction xs with
  | nil => simp [countPtr]
  | cons x xs ih =>
    simp only [countPtr, List.mem_cons]
    by_cases h : x = p
    · subst h; simp only [↓reduceIte, true_or, iff_true]; omega
    · simp [h, ih, Ne.symm h]

theorem countPtr_eq_zero_iff (xs : List Nat) (p : Nat) :
    countPtr xs p = 0 ↔ p ∉ xs := by
  constructor
  · intro h hmem
    have hpos := (countPtr_pos_iff xs p).mpr hmem
    omega
  · intro hnot
    by_cases h0 : countPtr xs p = 0
    · exact h0
    · exact absurd ((countPtr_pos_iff xs p).mp (Nat.pos_of_ne_zero h0)) hnot

/-- Number of references to `p` held by cell `q`. -/
def cellRefsTo (cells : Nat → Option Cell) (q p : Nat) : Nat :=
  match cells q with
  | none => 0
  | some c => countPtr (cellChildren c) p

/-- Total heap references to `p` from all cells `q < bound`. -/
def heapRefsTo (cells : Nat → Option Cell) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p => heapRefsTo cells n p + cellRefsTo cells n p

/-- Total references to `p` from all cells `q < bound` EXCEPT cell `skip`. -/
def heapRefsToExcept (cells : Nat → Option Cell) (skip : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p =>
    heapRefsToExcept cells skip n p + (if n = skip then 0 else cellRefsTo cells n p)

/-- Total references (roots + heap) to pointer `p`. -/
def totalRefs (cells : Nat → Option Cell) (bound : Nat) (roots : List Nat) (p : Nat) : Nat :=
  countPtr roots p + heapRefsTo cells bound p

/-! ### Core Counting Lemmas -/

theorem countLiveCells_congr (c1 c2 : Nat → Option Cell) (bound : Nat)
    (h : ∀ i, i < bound → (c1 i).isSome = (c2 i).isSome) :
    countLiveCells c1 bound = countLiveCells c2 bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    simp only [countLiveCells]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem countLiveCells_update_none_to_some (cells : Nat → Option Cell) (bound p : Nat) (c : Cell)
    (hbound : p < bound) (hnone : cells p = none) :
    countLiveCells (mapUpdate cells p (some c)) bound = countLiveCells cells bound + 1 := by
  induction bound with
  | zero => omega
  | succ n ih =>
    simp only [countLiveCells]
    by_cases hp : p = n
    · subst hp
      have hcongr : countLiveCells (mapUpdate cells p (some c)) p = countLiveCells cells p :=
        countLiveCells_congr _ _ p (fun i hi => by rw [mapUpdate_ne _ _ _ _ (Nat.ne_of_lt hi)])
      rw [hcongr, mapUpdate_same, hnone]
      simp
    · have hlt : p < n := by omega
      rw [ih hlt, mapUpdate_ne _ _ _ _ (Ne.symm hp)]
      omega

theorem countLiveCells_update_some_to_none (cells : Nat → Option Cell) (bound p : Nat) (c : Cell)
    (hbound : p < bound) (hsome : cells p = some c) :
    countLiveCells (mapUpdate cells p none) bound + 1 = countLiveCells cells bound := by
  induction bound with
  | zero => omega
  | succ n ih =>
    simp only [countLiveCells]
    by_cases hp : p = n
    · subst hp
      have hcongr : countLiveCells (mapUpdate cells p none) p = countLiveCells cells p :=
        countLiveCells_congr _ _ p (fun i hi => by rw [mapUpdate_ne _ _ _ _ (Nat.ne_of_lt hi)])
      rw [hcongr, mapUpdate_same, hsome]
      simp
    · have hlt : p < n := by omega
      have ih' := ih hlt
      rw [mapUpdate_ne _ _ _ _ (Ne.symm hp)]
      omega

theorem countLiveCells_update_some_to_some (cells : Nat → Option Cell) (bound p : Nat) (c c' : Cell)
    (hsome : cells p = some c) :
    countLiveCells (mapUpdate cells p (some c')) bound = countLiveCells cells bound := by
  apply countLiveCells_congr
  intro i _
  by_cases hp : i = p
  · subst hp; simp [mapUpdate, hsome]
  · simp [mapUpdate, hp]

theorem countLiveCells_update_at_bound (cells : Nat → Option Cell) (bound : Nat) (c : Cell) :
    countLiveCells (mapUpdate cells bound (some c)) (bound + 1) = countLiveCells cells bound + 1 := by
  simp only [countLiveCells, mapUpdate_same, Option.isSome_some, ↓reduceIte]
  have hcongr : countLiveCells (mapUpdate cells bound (some c)) bound = countLiveCells cells bound :=
    countLiveCells_congr _ _ bound (fun i hi => by rw [mapUpdate_ne _ _ _ _ (Nat.ne_of_lt hi)])
  rw [hcongr]

theorem heapRefsTo_congr (c1 c2 : Nat → Option Cell) (bound p : Nat)
    (h : ∀ i, i < bound → cellRefsTo c1 i p = cellRefsTo c2 i p) :
    heapRefsTo c1 bound p = heapRefsTo c2 bound p := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    simp only [heapRefsTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem heapRefsToExcept_congr (c1 c2 : Nat → Option Cell) (skip bound p : Nat)
    (h : ∀ i, i < bound → i ≠ skip → cellRefsTo c1 i p = cellRefsTo c2 i p) :
    heapRefsToExcept c1 skip bound p = heapRefsToExcept c2 skip bound p := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    simp only [heapRefsToExcept]
    rw [ih (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne)]
    by_cases hne : n = skip
    · simp [hne]
    · simp [hne, h n (Nat.lt_succ_self n) hne]

theorem heapRefsToExcept_eq_full_of_le (cells : Nat → Option Cell) (skip bound p : Nat)
    (hle : bound ≤ skip) :
    heapRefsToExcept cells skip bound p = heapRefsTo cells bound p := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    simp only [heapRefsToExcept, heapRefsTo]
    have hne : n ≠ skip := by omega
    simp [hne, ih (by omega)]

theorem heapRefsTo_split (cells : Nat → Option Cell) (bound skip p : Nat)
    (hskip : skip < bound) :
    heapRefsTo cells bound p = heapRefsToExcept cells skip bound p + cellRefsTo cells skip p := by
  induction bound with
  | zero => omega
  | succ n ih =>
    simp only [heapRefsTo, heapRefsToExcept]
    by_cases h : n = skip
    · subst h
      rw [heapRefsToExcept_eq_full_of_le cells n n p (Nat.le_refl n)]
      simp
    · have hlt : skip < n := by omega
      rw [ih hlt]
      simp [h]
      omega

theorem heapRefsTo_update_same_children (cells : Nat → Option Cell) (bound q p : Nat)
    (c c' : Cell) (hq : cells q = some c) (hch : cellChildren c' = cellChildren c) :
    heapRefsTo (mapUpdate cells q (some c')) bound p = heapRefsTo cells bound p := by
  apply heapRefsTo_congr
  intro i _
  by_cases hi : i = q
  · subst hi; simp [cellRefsTo, mapUpdate, hq, hch]
  · simp [cellRefsTo, mapUpdate, hi]

theorem heapRefsTo_update_none (cells : Nat → Option Cell) (bound q p : Nat)
    (hq : q < bound) :
    heapRefsTo (mapUpdate cells q none) bound p = heapRefsToExcept cells q bound p := by
  rw [heapRefsTo_split (mapUpdate cells q none) bound q p hq]
  have h0 : cellRefsTo (mapUpdate cells q none) q p = 0 := by simp [cellRefsTo, mapUpdate]
  rw [h0, Nat.add_zero]
  apply heapRefsToExcept_congr
  intro i _ hne
  simp [cellRefsTo, mapUpdate, hne]

theorem heapRefsTo_update_zero_children (cells : Nat → Option Cell) (bound q p : Nat)
    (c : Cell) (hnone : cells q = none) (hch : cellChildren c = []) :
    heapRefsTo (mapUpdate cells q (some c)) bound p = heapRefsTo cells bound p := by
  apply heapRefsTo_congr
  intro i _
  by_cases hi : i = q
  · subst hi; simp [cellRefsTo, mapUpdate, hnone, hch, countPtr]
  · simp [cellRefsTo, mapUpdate, hi]

theorem heapRefsTo_extend_zero_children (cells : Nat → Option Cell) (bound p : Nat)
    (c : Cell) (hch : cellChildren c = []) :
    heapRefsTo (mapUpdate cells bound (some c)) (bound + 1) p = heapRefsTo cells bound p := by
  simp only [heapRefsTo]
  have hlast : cellRefsTo (mapUpdate cells bound (some c)) bound p = 0 := by
    simp [cellRefsTo, mapUpdate, hch, countPtr]
  rw [hlast, Nat.add_zero]
  apply heapRefsTo_congr
  intro i hi
  simp [cellRefsTo, mapUpdate, Nat.ne_of_lt hi]

theorem heapRefsTo_zero_of_all_children_live (cells : Nat → Option Cell) (bound p : Nat)
    (hnone : cells p = none)
    (hclosed : ∀ i c q, i < bound → cells i = some c → q ∈ cellChildren c → (cells q).isSome) :
    heapRefsTo cells bound p = 0 := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    simp only [heapRefsTo]
    rw [ih (fun i c q hi => hclosed i c q (Nat.lt_succ_of_lt hi))]
    simp only [Nat.zero_add, cellRefsTo]
    cases hcn : cells n with
    | none => rfl
    | some c =>
      rw [countPtr_eq_zero_iff]
      intro hmem
      have hlive := hclosed n c p (Nat.lt_succ_self n) hcn hmem
      simp [hnone] at hlive

/-! ### Well-Formedness Invariant (`SlabWf`) -/

/-- Full well-formedness invariant for the Perceus size-class slab runtime heap. -/
structure SlabWf (st : HeapState) (roots : List Nat) : Prop where
  nodeBound : ∀ p, st.nextNodeId ≤ p → st.cells p = none
  nodeSlabBound : ∀ c p, p ∈ st.nodeSlab c → p < st.nextNodeId
  nodeZeroUaf : ∀ c p, p ∈ st.nodeSlab c → st.cells p = none
  nodeSlabNodup : ∀ c, (st.nodeSlab c).Nodup
  nodeSlabDisjoint : ∀ c1 c2 p, c1 ≠ c2 → p ∈ st.nodeSlab c1 → p ∉ st.nodeSlab c2
  nodeSlabCapOk : ∀ c, (st.nodeSlab c).length ≤ nodeSlabCap
  bufBound : ∀ b, st.nextBufId ≤ b → st.bufs b = none
  bufSlabBound : ∀ bi b, b ∈ st.bufSlab bi → b < st.nextBufId
  bufZeroUaf : ∀ bi b, b ∈ st.bufSlab bi → st.bufs b = none
  bufSlabNodup : ∀ bi, (st.bufSlab bi).Nodup
  bufSlabDisjoint : ∀ bi1 bi2 b, bi1 ≠ bi2 → b ∈ st.bufSlab bi1 → b ∉ st.bufSlab bi2
  bufSlabCapOk : ∀ bi, (st.bufSlab bi).length ≤ bufSlabCapLimit bi
  strictSlabsEmpty : st.strict = true → (∀ c, st.nodeSlab c = []) ∧ (∀ bi, st.bufSlab bi = [])
  liveObjectsExact : st.liveObjects = countLiveCells st.cells st.nextNodeId
  rootsLive : ∀ p, p ∈ roots → (st.cells p).isSome
  childrenLive : ∀ p c q, st.cells p = some c → q ∈ cellChildren c → (st.cells q).isSome
  dagRank : ∀ p c, st.cells p = some c →
    c.rank < st.nextRank ∧ (∀ q cq, q ∈ cellChildren c → st.cells q = some cq → cq.rank < c.rank)
  rcExact : ∀ p c, st.cells p = some c → c.immortal = false →
    c.rc = totalRefs st.cells st.nextNodeId roots p ∧ 1 ≤ c.rc
  bufOwnedLive : ∀ p c isRc b cap, st.cells p = some c →
    c.kind = .flatArr isRc (some b) cap → st.bufs b = some cap
  bufUniqueOwner : ∀ p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2,
    st.cells p1 = some c1 → st.cells p2 = some c2 →
    c1.kind = .flatArr isRc1 (some b) cap1 →
    c2.kind = .flatArr isRc2 (some b) cap2 → p1 = p2
  pairNonRcSlotsNone : ∀ p c w0 w1, st.cells p = some c → c.kind = .pair w0 w1 →
    (w0 = false → listGetOpt c.slots 0 = none) ∧ (w1 = false → listGetOpt c.slots 1 = none)

/-- Zero-UAF corollary 1: no live root pointer aliases any node in any size-class freelist. -/
theorem slabWf_root_not_in_nodeSlab (st : HeapState) (roots : List Nat) (p c : Nat)
    (hwf : SlabWf st roots) (hroot : p ∈ roots) : p ∉ st.nodeSlab c := by
  intro hmem
  have hlive := hwf.rootsLive p hroot
  have hnone := hwf.nodeZeroUaf c p hmem
  simp [hnone] at hlive

/-- Zero-UAF corollary 2: no child pointer of any live cell aliases any freelist node. -/
theorem slabWf_child_not_in_nodeSlab (st : HeapState) (roots : List Nat) (p q cls : Nat)
    (cell : Cell) (hwf : SlabWf st roots) (hp : st.cells p = some cell)
    (hq : q ∈ cellChildren cell) : q ∉ st.nodeSlab cls := by
  intro hmem
  have hlive := hwf.childrenLive p cell q hp hq
  have hnone := hwf.nodeZeroUaf cls q hmem
  simp [hnone] at hlive

/-- Zero-UAF corollary 3: no live flat-array buffer aliases any buffer freelist entry. -/
theorem slabWf_arrBuf_not_in_bufSlab (st : HeapState) (roots : List Nat)
    (p b cap bi : Nat) (isRc : Bool) (cell : Cell)
    (hwf : SlabWf st roots) (hp : st.cells p = some cell)
    (hk : cell.kind = .flatArr isRc (some b) cap) : b ∉ st.bufSlab bi := by
  intro hmem
  have hlive := hwf.bufOwnedLive p cell isRc b cap hp hk
  have hnone := hwf.bufZeroUaf bi b hmem
  rw [hnone] at hlive
  cases hlive

/-! ============================================================================
    Part 2: Size-Class Slab Alloc/Free, `ZED_RT_STRICT` Bypass & Conservation
    ============================================================================ -/

/-- Exact model of `s1_slab_alloc_cls` / `s1_rc_alloc_raw`:
    pops from `nodeSlab[cls]` when `!strict && cls >= 1` and slab is non-empty,
    otherwise allocates a fresh node ID (`malloc` / strict header). -/
def allocNode (st : HeapState) (kind : NodeKind) (slots : List (Option Nat))
    (immortal : Bool) : HeapState × Nat :=
  let cls := nodeSlabCls kind
  let cell : Cell := { rc := 1, immortal := immortal, rank := st.nextRank, kind := kind, slots := slots }
  if st.strict == false && 1 ≤ cls then
    match st.nodeSlab cls with
    | p :: rest =>
      ({ st with
          cells := mapUpdate st.cells p (some cell)
          nodeSlab := mapUpdate st.nodeSlab cls rest
          liveObjects := st.liveObjects + 1
          nextRank := st.nextRank + 1 }, p)
    | [] =>
      let p := st.nextNodeId
      ({ st with
          cells := mapUpdate st.cells p (some cell)
          liveObjects := st.liveObjects + 1
          nextNodeId := st.nextNodeId + 1
          nextRank := st.nextRank + 1 }, p)
  else
    let p := st.nextNodeId
    ({ st with
        cells := mapUpdate st.cells p (some cell)
        liveObjects := st.liveObjects + 1
        nextNodeId := st.nextNodeId + 1
        nextRank := st.nextRank + 1 }, p)

/-- Exact model of `s1_rc_free_node_cls(p, cls)`:
    decrements `liveObjects`, clears `cells p := none`, and pushes `p` onto
    `nodeSlab[cls]` if `!strict && 1 ≤ cls < 33 && len < cap`; under `strict`,
    quarantines `p` and bypasses `nodeSlab`. -/
def freeNodeCls (st : HeapState) (p : Nat) (cls : Nat) : HeapState :=
  let base := { st with
    cells := mapUpdate st.cells p none
    liveObjects := st.liveObjects - 1 }
  if st.strict == false && 1 ≤ cls && cls < nodeSlabClasses && (st.nodeSlab cls).length < nodeSlabCap then
    { base with nodeSlab := mapUpdate st.nodeSlab cls (p :: st.nodeSlab cls) }
  else if st.strict then
    { base with quarantine := p :: st.quarantine }
  else
    base

/-- Exact model of `s1_rc_free_node(p)`: classifies `p` via `nodeSlabCls` and calls `freeNodeCls`. -/
def freeNode (st : HeapState) (p : Nat) : HeapState :=
  let cls := match st.cells p with
    | some c => nodeSlabCls c.kind
    | none => 0
  freeNodeCls st p cls

/-- Exact model of `s1_flat_buf_alloc(cap)`. -/
def allocBuf (st : HeapState) (cap : Nat) : HeapState × Nat :=
  if st.strict == false then
    match bufSlabIdx cap with
    | some bi =>
      match st.bufSlab bi with
      | b :: rest =>
        ({ st with
            bufs := mapUpdate st.bufs b (some cap)
            bufSlab := mapUpdate st.bufSlab bi rest }, b)
      | [] =>
        let b := st.nextBufId
        ({ st with
            bufs := mapUpdate st.bufs b (some cap)
            nextBufId := st.nextBufId + 1 }, b)
    | none =>
      let b := st.nextBufId
      ({ st with
          bufs := mapUpdate st.bufs b (some cap)
          nextBufId := st.nextBufId + 1 }, b)
  else
    let b := st.nextBufId
    ({ st with
        bufs := mapUpdate st.bufs b (some cap)
        nextBufId := st.nextBufId + 1 }, b)

/-- Exact model of `s1_flat_buf_free(b, cap)`. -/
def freeBuf (st : HeapState) (b : Nat) (cap : Nat) : HeapState :=
  let base := { st with bufs := mapUpdate st.bufs b none }
  if st.strict == false then
    match bufSlabIdx cap with
    | some bi =>
      if (st.bufSlab bi).length < bufSlabCapLimit bi then
        { base with bufSlab := mapUpdate st.bufSlab bi (b :: st.bufSlab bi) }
      else
        base
    | none => base
  else
    base

/-- Exact model of `s1_rc_atexit` slab drain. -/
def drainSlabs (st : HeapState) : HeapState :=
  { st with
      nodeSlab := fun _ => []
      bufSlab := fun _ => []
      quarantine := [] }

/-! ### `ZED_RT_STRICT` Bypass Theorems -/

theorem strict_allocNode_bypasses_slab (st : HeapState) (kind : NodeKind)
    (slots : List (Option Nat)) (imm : Bool) (hstrict : st.strict = true) :
    (allocNode st kind slots imm).1.nodeSlab = st.nodeSlab ∧
    (allocNode st kind slots imm).2 = st.nextNodeId := by
  simp [allocNode, hstrict]

theorem strict_freeNodeCls_bypasses_slab (st : HeapState) (p cls : Nat)
    (hstrict : st.strict = true) :
    (freeNodeCls st p cls).nodeSlab = st.nodeSlab ∧
    (freeNodeCls st p cls).quarantine = p :: st.quarantine := by
  simp [freeNodeCls, hstrict]

theorem strict_allocBuf_bypasses_slab (st : HeapState) (cap : Nat)
    (hstrict : st.strict = true) :
    (allocBuf st cap).1.bufSlab = st.bufSlab ∧
    (allocBuf st cap).2 = st.nextBufId := by
  simp [allocBuf, hstrict]

theorem strict_freeBuf_bypasses_slab (st : HeapState) (b cap : Nat)
    (hstrict : st.strict = true) :
    (freeBuf st b cap).bufSlab = st.bufSlab := by
  simp [freeBuf, hstrict]

/-! ### Slab Alloc / Free / Drain Preservation Theorems -/

/-- Helper predicate: a newly allocated leaf node has no RC children, no owned flat buffer,
    and respects the pair non-RC slot invariant. -/
def IsLeafNodeSpec (kind : NodeKind) (slots : List (Option Nat)) : Prop :=
  cellChildren { rc := 1, immortal := false, rank := 0, kind := kind, slots := slots } = [] ∧
  (∀ isRc b cap, kind ≠ .flatArr isRc (some b) cap) ∧
  (∀ w0 w1, kind = .pair w0 w1 →
    (w0 = false → listGetOpt slots 0 = none) ∧ (w1 = false → listGetOpt slots 1 = none))

/-- Helper: fresh allocation at `st.nextNodeId` for a leaf node preserves `SlabWf`. -/
private theorem allocFresh_leaf_preserves_wf (st : HeapState) (roots : List Nat)
    (kind : NodeKind) (slots : List (Option Nat)) (imm : Bool)
    (hwf : SlabWf st roots) (hleaf : IsLeafNodeSpec kind slots) :
    let cell : Cell := { rc := 1, immortal := imm, rank := st.nextRank, kind := kind, slots := slots }
    let st' : HeapState :=
      { st with
          cells := mapUpdate st.cells st.nextNodeId (some cell)
          liveObjects := st.liveObjects + 1
          nextNodeId := st.nextNodeId + 1
          nextRank := st.nextRank + 1 }
    SlabWf st' (st.nextNodeId :: roots) ∧
    st'.liveObjects = st.liveObjects + 1 ∧
    (∀ c, st.nextNodeId ∉ st'.nodeSlab c) := by
  rcases hleaf with ⟨hch, hnobuf, hpair⟩
  have hch' : ∀ r, cellChildren { rc := 1, immortal := imm, rank := r, kind := kind, slots := slots } = [] := by
    intro r; simpa [cellChildren] using hch
  dsimp only
  have hp_none : st.cells st.nextNodeId = none := hwf.nodeBound st.nextNodeId (Nat.le_refl _)
  have hp_not_roots : st.nextNodeId ∉ roots := by
    intro hr; have hl := hwf.rootsLive _ hr; simp [hp_none] at hl
  have hp_not_slab : ∀ c, st.nextNodeId ∉ st.nodeSlab c := by
    intro c hmem; have hlt := hwf.nodeSlabBound c _ hmem; omega
  refine ⟨?_, rfl, hp_not_slab⟩
  constructor <;> try dsimp only
  · intro q hq
    have hne : q ≠ st.nextNodeId := by omega
    rw [mapUpdate_ne _ _ _ _ hne]
    exact hwf.nodeBound q (by omega)
  · intro c q hq; exact Nat.lt_succ_of_lt (hwf.nodeSlabBound c q hq)
  · intro c q hq
    have hne : q ≠ st.nextNodeId := Nat.ne_of_lt (hwf.nodeSlabBound c q hq)
    rw [mapUpdate_ne _ _ _ _ hne]
    exact hwf.nodeZeroUaf c q hq
  · exact hwf.nodeSlabNodup
  · exact hwf.nodeSlabDisjoint
  · exact hwf.nodeSlabCapOk
  · exact hwf.bufBound
  · exact hwf.bufSlabBound
  · exact hwf.bufZeroUaf
  · exact hwf.bufSlabNodup
  · exact hwf.bufSlabDisjoint
  · exact hwf.bufSlabCapOk
  · exact hwf.strictSlabsEmpty
  · rw [countLiveCells_update_at_bound st.cells st.nextNodeId _, hwf.liveObjectsExact]
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp [mapUpdate]
    · by_cases hqp : q = st.nextNodeId
      · subst hqp; simp [mapUpdate]
      · rw [mapUpdate_ne _ _ _ _ hqp]; exact hwf.rootsLive q hq
  · intro q cell r hq hr
    by_cases hqp : q = st.nextNodeId
    · subst hqp; rw [mapUpdate_same] at hq; cases hq
      rw [hch' st.nextRank] at hr; cases hr
    · rw [mapUpdate_ne _ _ _ _ hqp] at hq
      by_cases hrp : r = st.nextNodeId
      · subst hrp; simp [mapUpdate]
      · rw [mapUpdate_ne _ _ _ _ hrp]; exact hwf.childrenLive q cell r hq hr
  · intro q cell hq
    by_cases hqp : q = st.nextNodeId
    · subst hqp; rw [mapUpdate_same] at hq; cases hq
      refine ⟨Nat.lt_succ_self _, ?_⟩
      intro r cr hr; rw [hch' st.nextRank] at hr; cases hr
    · rw [mapUpdate_ne _ _ _ _ hqp] at hq
      have ⟨hrank, hchrank⟩ := hwf.dagRank q cell hq
      refine ⟨Nat.lt_succ_of_lt hrank, ?_⟩
      intro r cr hr hrcell
      by_cases hrp : r = st.nextNodeId
      · subst hrp
        have hlive := hwf.childrenLive q cell _ hq hr
        simp [hp_none] at hlive
      · rw [mapUpdate_ne _ _ _ _ hrp] at hrcell
        exact hchrank r cr hr hrcell
  · intro q cell hq himm
    by_cases hqp : q = st.nextNodeId
    · subst hqp; rw [mapUpdate_same] at hq; cases hq
      refine ⟨?_, Nat.le_refl 1⟩
      unfold totalRefs
      simp only [countPtr, ↓reduceIte]
      have hr0 : countPtr roots st.nextNodeId = 0 :=
        (countPtr_eq_zero_iff roots st.nextNodeId).mpr hp_not_roots
      have hh0 : heapRefsTo (mapUpdate st.cells st.nextNodeId (some { rc := 1, immortal := imm, rank := st.nextRank, kind := kind, slots := slots })) (st.nextNodeId + 1) st.nextNodeId = 0 := by
        rw [heapRefsTo_extend_zero_children st.cells st.nextNodeId st.nextNodeId _ (hch' st.nextRank)]
        exact heapRefsTo_zero_of_all_children_live st.cells st.nextNodeId st.nextNodeId hp_none
          (fun i c r _ => hwf.childrenLive i c r)
      omega
    · rw [mapUpdate_ne _ _ _ _ hqp] at hq
      have ⟨hrc, hge⟩ := hwf.rcExact q cell hq himm
      refine ⟨?_, hge⟩
      unfold totalRefs at hrc ⊢
      simp only [countPtr, Ne.symm hqp, ↓reduceIte, Nat.zero_add]
      rw [heapRefsTo_extend_zero_children st.cells st.nextNodeId q _ (hch' st.nextRank)]
      exact hrc
  · intro q cell isRc b cap hq hk
    by_cases hqp : q = st.nextNodeId
    · subst hqp; rw [mapUpdate_same] at hq; cases hq
      exact absurd hk (hnobuf isRc b cap)
    · rw [mapUpdate_ne _ _ _ _ hqp] at hq
      exact hwf.bufOwnedLive q cell isRc b cap hq hk
  · intro p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
    by_cases hp1 : p1 = st.nextNodeId
    · subst hp1; rw [mapUpdate_same] at h1; cases h1
      exact absurd hk1 (hnobuf isRc1 b cap1)
    · by_cases hp2 : p2 = st.nextNodeId
      · subst hp2; rw [mapUpdate_same] at h2; cases h2
        exact absurd hk2 (hnobuf isRc2 b cap2)
      · rw [mapUpdate_ne _ _ _ _ hp1] at h1
        rw [mapUpdate_ne _ _ _ _ hp2] at h2
        exact hwf.bufUniqueOwner p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
  · intro q cell w0 w1 hq hk
    by_cases hqp : q = st.nextNodeId
    · subst hqp; rw [mapUpdate_same] at hq; cases hq
      exact hpair w0 w1 hk
    · rw [mapUpdate_ne _ _ _ _ hqp] at hq
      exact hwf.pairNonRcSlotsNone q cell w0 w1 hq hk

/-- Allocating a leaf node (whether popped from `nodeSlab[cls]` or freshly allocated)
    preserves `SlabWf`, increments `liveObjects` by 1, and guarantees zero-UAF. -/
theorem allocNode_leaf_preserves_wf (st : HeapState) (roots : List Nat)
    (kind : NodeKind) (slots : List (Option Nat)) (imm : Bool)
    (hwf : SlabWf st roots) (hleaf : IsLeafNodeSpec kind slots) :
    let res := allocNode st kind slots imm
    SlabWf res.1 (res.2 :: roots) ∧
    res.1.liveObjects = st.liveObjects + 1 ∧
    (∀ c, res.2 ∉ res.1.nodeSlab c) := by
  rcases hleaf with ⟨hch, hnobuf, hpair⟩
  have hleaf' : IsLeafNodeSpec kind slots := ⟨hch, hnobuf, hpair⟩
  have hch' : ∀ r, cellChildren { rc := 1, immortal := imm, rank := r, kind := kind, slots := slots } = [] := by
    intro r; simpa [cellChildren] using hch
  unfold allocNode
  dsimp only
  split
  · rename_i hcond
    cases hslab : st.nodeSlab (nodeSlabCls kind) with
    | cons p rest =>
      dsimp only
      have hp_mem : p ∈ st.nodeSlab (nodeSlabCls kind) := by rw [hslab]; exact List.mem_cons_self
      have hp_lt : p < st.nextNodeId := hwf.nodeSlabBound _ _ hp_mem
      have hp_none : st.cells p = none := hwf.nodeZeroUaf _ _ hp_mem
      have hnodup_cls : p ∉ rest ∧ rest.Nodup := by
        have hnd := hwf.nodeSlabNodup (nodeSlabCls kind)
        rw [hslab] at hnd
        exact List.nodup_cons.mp hnd
      have hp_not_roots : p ∉ roots := by
        intro hr; have hl := hwf.rootsLive p hr; simp [hp_none] at hl
      have hp_not_slab' : ∀ c, p ∉ mapUpdate st.nodeSlab (nodeSlabCls kind) rest c := by
        intro c
        by_cases hc : c = nodeSlabCls kind
        · subst hc; rw [mapUpdate_same]; exact hnodup_cls.1
        · rw [mapUpdate_ne _ _ _ _ hc]
          exact hwf.nodeSlabDisjoint (nodeSlabCls kind) c p (Ne.symm hc) hp_mem
      refine ⟨?_, rfl, hp_not_slab'⟩
      constructor <;> try dsimp only
      · intro q hq
        have hne : q ≠ p := by omega
        rw [mapUpdate_ne _ _ _ _ hne]
        exact hwf.nodeBound q hq
      · intro c q hq
        by_cases hc : c = nodeSlabCls kind
        · subst hc; rw [mapUpdate_same] at hq
          exact hwf.nodeSlabBound _ q (by rw [hslab]; exact List.mem_cons_of_mem p hq)
        · rw [mapUpdate_ne _ _ _ _ hc] at hq
          exact hwf.nodeSlabBound c q hq
      · intro c q hq
        have hne : q ≠ p := fun heq => hp_not_slab' c (heq ▸ hq)
        rw [mapUpdate_ne _ _ _ _ hne]
        by_cases hc : c = nodeSlabCls kind
        · subst hc; rw [mapUpdate_same] at hq
          exact hwf.nodeZeroUaf _ q (by rw [hslab]; exact List.mem_cons_of_mem p hq)
        · rw [mapUpdate_ne _ _ _ _ hc] at hq
          exact hwf.nodeZeroUaf c q hq
      · intro c
        by_cases hc : c = nodeSlabCls kind
        · subst hc; rw [mapUpdate_same]; exact hnodup_cls.2
        · rw [mapUpdate_ne _ _ _ _ hc]; exact hwf.nodeSlabNodup c
      · intro c1 c2 q hne h1 h2
        have h1' : q ∈ st.nodeSlab c1 := by
          by_cases hc : c1 = nodeSlabCls kind
          · subst hc; rw [mapUpdate_same] at h1; rw [hslab]; exact List.mem_cons_of_mem p h1
          · rw [mapUpdate_ne _ _ _ _ hc] at h1; exact h1
        have h2' : q ∈ st.nodeSlab c2 := by
          by_cases hc : c2 = nodeSlabCls kind
          · subst hc; rw [mapUpdate_same] at h2; rw [hslab]; exact List.mem_cons_of_mem p h2
          · rw [mapUpdate_ne _ _ _ _ hc] at h2; exact h2
        exact hwf.nodeSlabDisjoint c1 c2 q hne h1' h2'
      · intro c
        by_cases hc : c = nodeSlabCls kind
        · subst hc; rw [mapUpdate_same]
          have hcap := hwf.nodeSlabCapOk (nodeSlabCls kind)
          rw [hslab] at hcap
          simp only [List.length_cons] at hcap
          omega
        · rw [mapUpdate_ne _ _ _ _ hc]; exact hwf.nodeSlabCapOk c
      · exact hwf.bufBound
      · exact hwf.bufSlabBound
      · exact hwf.bufZeroUaf
      · exact hwf.bufSlabNodup
      · exact hwf.bufSlabDisjoint
      · exact hwf.bufSlabCapOk
      · intro hstr
        rw [hstr] at hcond
        simp at hcond
      · rw [countLiveCells_update_none_to_some st.cells st.nextNodeId p _ hp_lt hp_none,
            hwf.liveObjectsExact]
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · simp [mapUpdate]
        · by_cases hqp : q = p
          · subst hqp; simp [mapUpdate]
          · rw [mapUpdate_ne _ _ _ _ hqp]; exact hwf.rootsLive q hq
      · intro q cell r hq hr
        by_cases hqp : q = p
        · subst hqp
          rw [mapUpdate_same] at hq; cases hq
          rw [hch' st.nextRank] at hr; cases hr
        · rw [mapUpdate_ne _ _ _ _ hqp] at hq
          by_cases hrp : r = p
          · subst hrp; simp [mapUpdate]
          · rw [mapUpdate_ne _ _ _ _ hrp]; exact hwf.childrenLive q cell r hq hr
      · intro q cell hq
        by_cases hqp : q = p
        · subst hqp
          rw [mapUpdate_same] at hq; cases hq
          refine ⟨Nat.lt_succ_self _, ?_⟩
          intro r cr hr
          rw [hch' st.nextRank] at hr; cases hr
        · rw [mapUpdate_ne _ _ _ _ hqp] at hq
          have ⟨hrank, hchrank⟩ := hwf.dagRank q cell hq
          refine ⟨Nat.lt_succ_of_lt hrank, ?_⟩
          intro r cr hr hrcell
          by_cases hrp : r = p
          · subst hrp
            have hlive := hwf.childrenLive q cell r hq hr
            simp [hp_none] at hlive
          · rw [mapUpdate_ne _ _ _ _ hrp] at hrcell
            exact hchrank r cr hr hrcell
      · intro q cell hq himm
        by_cases hqp : q = p
        · subst hqp
          rw [mapUpdate_same] at hq; cases hq
          refine ⟨?_, Nat.le_refl 1⟩
          unfold totalRefs
          simp only [countPtr, ↓reduceIte]
          have hr0 : countPtr roots q = 0 := (countPtr_eq_zero_iff roots q).mpr hp_not_roots
          have hh0 : heapRefsTo (mapUpdate st.cells q (some { rc := 1, immortal := imm, rank := st.nextRank, kind := kind, slots := slots })) st.nextNodeId q = 0 := by
            rw [heapRefsTo_update_zero_children st.cells st.nextNodeId q q _ hp_none (hch' st.nextRank)]
            exact heapRefsTo_zero_of_all_children_live st.cells st.nextNodeId q hp_none
              (fun i c r _ => hwf.childrenLive i c r)
          omega
        · rw [mapUpdate_ne _ _ _ _ hqp] at hq
          have ⟨hrc, hge⟩ := hwf.rcExact q cell hq himm
          refine ⟨?_, hge⟩
          unfold totalRefs at hrc ⊢
          simp only [countPtr, Ne.symm hqp, ↓reduceIte, Nat.zero_add]
          rw [heapRefsTo_update_zero_children st.cells st.nextNodeId p q _ hp_none (hch' st.nextRank)]
          exact hrc
      · intro q cell isRc b cap hq hk
        by_cases hqp : q = p
        · subst hqp; rw [mapUpdate_same] at hq; cases hq
          exact absurd hk (hnobuf isRc b cap)
        · rw [mapUpdate_ne _ _ _ _ hqp] at hq
          exact hwf.bufOwnedLive q cell isRc b cap hq hk
      · intro p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
        by_cases hp1 : p1 = p
        · subst hp1; rw [mapUpdate_same] at h1; cases h1
          exact absurd hk1 (hnobuf isRc1 b cap1)
        · by_cases hp2 : p2 = p
          · subst hp2; rw [mapUpdate_same] at h2; cases h2
            exact absurd hk2 (hnobuf isRc2 b cap2)
          · rw [mapUpdate_ne _ _ _ _ hp1] at h1
            rw [mapUpdate_ne _ _ _ _ hp2] at h2
            exact hwf.bufUniqueOwner p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
      · intro q cell w0 w1 hq hk
        by_cases hqp : q = p
        · subst hqp; rw [mapUpdate_same] at hq; cases hq
          exact hpair w0 w1 hk
        · rw [mapUpdate_ne _ _ _ _ hqp] at hq
          exact hwf.pairNonRcSlotsNone q cell w0 w1 hq hk
    | nil =>
      dsimp only
      exact allocFresh_leaf_preserves_wf st roots kind slots imm hwf hleaf'
  · exact allocFresh_leaf_preserves_wf st roots kind slots imm hwf hleaf'

/-- Draining all slabs at process exit (`s1_rc_atexit`) preserves `SlabWf` and `liveObjects`. -/
theorem drainSlabs_preserves_wf (st : HeapState) (roots : List Nat) (hwf : SlabWf st roots) :
    SlabWf (drainSlabs st) roots ∧ (drainSlabs st).liveObjects = st.liveObjects := by
  refine ⟨?_, rfl⟩
  exact {
    nodeBound := hwf.nodeBound
    nodeSlabBound := fun _ _ h => by cases h
    nodeZeroUaf := fun _ _ h => by cases h
    nodeSlabNodup := fun _ => List.nodup_nil
    nodeSlabDisjoint := fun _ _ _ _ h => by cases h
    nodeSlabCapOk := fun _ => by simp [drainSlabs, nodeSlabCap]
    bufBound := hwf.bufBound
    bufSlabBound := fun _ _ h => by cases h
    bufZeroUaf := fun _ _ h => by cases h
    bufSlabNodup := fun _ => List.nodup_nil
    bufSlabDisjoint := fun _ _ _ _ h => by cases h
    bufSlabCapOk := fun _ => by simp [drainSlabs, bufSlabCapLimit, bufSlabCap, bufSlabBigCap]
    strictSlabsEmpty := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
    liveObjectsExact := hwf.liveObjectsExact
    rootsLive := hwf.rootsLive
    childrenLive := hwf.childrenLive
    dagRank := hwf.dagRank
    rcExact := hwf.rcExact
    bufOwnedLive := hwf.bufOwnedLive
    bufUniqueOwner := hwf.bufUniqueOwner
    pairNonRcSlotsNone := hwf.pairNonRcSlotsNone
  }

/-- Freeing a dead leaf node (with `rc = 1` and last reference at the head of `roots`)
    via `freeNodeCls` preserves `SlabWf`, decrements `liveObjects` by 1, and preserves zero-UAF. -/
theorem freeNodeCls_leaf_preserves_wf (st : HeapState) (roots : List Nat) (p cls : Nat)
    (cell : Cell) (hwf : SlabWf st (p :: roots))
    (hp : st.cells p = some cell) (himm : cell.immortal = false) (hrc : cell.rc = 1)
    (hch : cellChildren cell = []) (_hnobuf : ∀ isRc b cap, cell.kind ≠ .flatArr isRc (some b) cap) :
    SlabWf (freeNodeCls st p cls) roots ∧
    (freeNodeCls st p cls).liveObjects + 1 = st.liveObjects ∧
    (∀ q, q ∈ roots → q ≠ p) := by
  have hp_lt : p < st.nextNodeId :=
    (Nat.lt_or_ge p st.nextNodeId).resolve_right fun hge => by
      have hnone := hwf.nodeBound p hge; rw [hnone] at hp; cases hp
  have hrc_eq := (hwf.rcExact p cell hp himm).1
  rw [hrc] at hrc_eq
  unfold totalRefs at hrc_eq
  simp only [countPtr, ↓reduceIte] at hrc_eq
  have hp_not_roots : p ∉ roots := by
    rw [← countPtr_eq_zero_iff]; omega
  have hp_heap_zero : heapRefsTo st.cells st.nextNodeId p = 0 := by omega
  have hp_not_child : ∀ q cq, st.cells q = some cq → p ∉ cellChildren cq := by
    intro q cq hq hmem
    have hq_lt : q < st.nextNodeId :=
      (Nat.lt_or_ge q st.nextNodeId).resolve_right fun hge => by
        have hnone := hwf.nodeBound q hge; rw [hnone] at hq; cases hq
    have hsplit := heapRefsTo_split st.cells st.nextNodeId q p hq_lt
    have hpos : 0 < cellRefsTo st.cells q p := by
      simp only [cellRefsTo, hq]
      exact (countPtr_pos_iff (cellChildren cq) p).mpr hmem
    omega
  have hp_not_slab : ∀ c, p ∉ st.nodeSlab c := by
    intro c hmem; have hnone := hwf.nodeZeroUaf c p hmem; rw [hnone] at hp; cases hp
  have hlive_pos : 1 ≤ st.liveObjects := by
    have hsub := countLiveCells_update_some_to_none st.cells st.nextNodeId p cell hp_lt hp
    rw [hwf.liveObjectsExact]; omega
  have hlive_eq : st.liveObjects - 1 + 1 = st.liveObjects := by omega
  have hlive_cnt : st.liveObjects - 1 = countLiveCells (mapUpdate st.cells p none) st.nextNodeId := by
    have hsub := countLiveCells_update_some_to_none st.cells st.nextNodeId p cell hp_lt hp
    rw [hwf.liveObjectsExact]; omega
  have hroots_ne : ∀ q, q ∈ roots → q ≠ p := fun q hq heq => hp_not_roots (heq ▸ hq)
  have hbase_wf : ∀ (ns : Nat → List Nat) (quar : List Nat),
      (∀ c q, q ∈ ns c → q < st.nextNodeId) →
      (∀ c q, q ∈ ns c → mapUpdate st.cells p none q = none) →
      (∀ c, (ns c).Nodup) →
      (∀ c1 c2 q, c1 ≠ c2 → q ∈ ns c1 → q ∉ ns c2) →
      (∀ c, (ns c).length ≤ nodeSlabCap) →
      (st.strict = true → (∀ c, ns c = []) ∧ (∀ bi, st.bufSlab bi = [])) →
      SlabWf { st with cells := mapUpdate st.cells p none, liveObjects := st.liveObjects - 1,
                       nodeSlab := ns, quarantine := quar } roots := by
    intro ns quar hsb hzu hnd hdj hcap hstr
    constructor <;> try dsimp only
    · intro q hq
      have hne : q ≠ p := by omega
      rw [mapUpdate_ne _ _ _ _ hne]; exact hwf.nodeBound q hq
    · exact hsb
    · exact hzu
    · exact hnd
    · exact hdj
    · exact hcap
    · exact hwf.bufBound
    · exact hwf.bufSlabBound
    · exact hwf.bufZeroUaf
    · exact hwf.bufSlabNodup
    · exact hwf.bufSlabDisjoint
    · exact hwf.bufSlabCapOk
    · exact hstr
    · exact hlive_cnt
    · intro q hq
      rw [mapUpdate_ne _ _ _ _ (hroots_ne q hq)]
      exact hwf.rootsLive q (List.mem_cons_of_mem p hq)
    · intro q cq r hq hr
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp] at hq
        have hrne : r ≠ p := fun heq => hp_not_child q cq hq (heq ▸ hr)
        rw [mapUpdate_ne _ _ _ _ hrne]
        exact hwf.childrenLive q cq r hq hr
    · intro q cq hq
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp] at hq
        have ⟨hrank, hchrank⟩ := hwf.dagRank q cq hq
        refine ⟨hrank, ?_⟩
        intro r cr hr hrcell
        by_cases hrp : r = p
        · subst hrp; rw [mapUpdate_same] at hrcell; cases hrcell
        · rw [mapUpdate_ne _ _ _ _ hrp] at hrcell
          exact hchrank r cr hr hrcell
    · intro q cq hq hqimm
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp] at hq
        have ⟨hqrc, hqge⟩ := hwf.rcExact q cq hq hqimm
        refine ⟨?_, hqge⟩
        unfold totalRefs at hqrc ⊢
        simp only [countPtr, Ne.symm hqp, ↓reduceIte, Nat.zero_add] at hqrc
        rw [heapRefsTo_update_none st.cells st.nextNodeId p q hp_lt]
        have hsplit := heapRefsTo_split st.cells st.nextNodeId p q hp_lt
        have hp0 : cellRefsTo st.cells p q = 0 := by simp [cellRefsTo, hp, hch, countPtr]
        omega
    · intro q cq isRc b cap hq hk
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp] at hq
        exact hwf.bufOwnedLive q cq isRc b cap hq hk
    · intro p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
      by_cases hp1 : p1 = p
      · subst hp1; rw [mapUpdate_same] at h1; cases h1
      · by_cases hp2 : p2 = p
        · subst hp2; rw [mapUpdate_same] at h2; cases h2
        · rw [mapUpdate_ne _ _ _ _ hp1] at h1
          rw [mapUpdate_ne _ _ _ _ hp2] at h2
          exact hwf.bufUniqueOwner p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
    · intro q cq w0 w1 hq hk
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp] at hq
        exact hwf.pairNonRcSlotsNone q cq w0 w1 hq hk
  unfold freeNodeCls
  dsimp only
  split
  · rename_i hcond
    refine ⟨?_, hlive_eq, hroots_ne⟩
    apply hbase_wf
    · intro c q hq
      by_cases hc : c = cls
      · subst hc; rw [mapUpdate_same] at hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hp_lt
        · exact hwf.nodeSlabBound c q hq
      · rw [mapUpdate_ne _ _ _ _ hc] at hq; exact hwf.nodeSlabBound c q hq
    · intro c q hq
      by_cases hqp : q = p
      · subst hqp; exact mapUpdate_same _ _ _
      · rw [mapUpdate_ne _ _ _ _ hqp]
        by_cases hc : c = cls
        · subst hc; rw [mapUpdate_same] at hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact absurd rfl hqp
          · exact hwf.nodeZeroUaf c q hq
        · rw [mapUpdate_ne _ _ _ _ hc] at hq; exact hwf.nodeZeroUaf c q hq
    · intro c
      by_cases hc : c = cls
      · subst hc; rw [mapUpdate_same]
        exact List.nodup_cons.mpr ⟨hp_not_slab c, hwf.nodeSlabNodup c⟩
      · rw [mapUpdate_ne _ _ _ _ hc]; exact hwf.nodeSlabNodup c
    · intro c1 c2 q hne h1 h2
      by_cases hc1 : c1 = cls
      · subst hc1; rw [mapUpdate_same] at h1; rw [mapUpdate_ne _ _ _ _ (Ne.symm hne)] at h2
        simp only [List.mem_cons] at h1
        rcases h1 with rfl | h1
        · exact hp_not_slab c2 h2
        · exact hwf.nodeSlabDisjoint c1 c2 q hne h1 h2
      · rw [mapUpdate_ne _ _ _ _ hc1] at h1
        by_cases hc2 : c2 = cls
        · subst hc2; rw [mapUpdate_same] at h2
          simp only [List.mem_cons] at h2
          rcases h2 with rfl | h2
          · exact hp_not_slab c1 h1
          · exact hwf.nodeSlabDisjoint c1 c2 q hne h1 h2
        · rw [mapUpdate_ne _ _ _ _ hc2] at h2
          exact hwf.nodeSlabDisjoint c1 c2 q hne h1 h2
    · intro c
      by_cases hc : c = cls
      · subst hc; rw [mapUpdate_same]; simp only [List.length_cons]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        omega
      · rw [mapUpdate_ne _ _ _ _ hc]; exact hwf.nodeSlabCapOk c
    · intro hstr
      rw [hstr] at hcond; simp at hcond
  · split
    · refine ⟨?_, hlive_eq, hroots_ne⟩
      apply hbase_wf st.nodeSlab (p :: st.quarantine) hwf.nodeSlabBound
      · intro c q hq
        by_cases hqp : q = p
        · subst hqp; exact mapUpdate_same _ _ _
        · rw [mapUpdate_ne _ _ _ _ hqp]; exact hwf.nodeZeroUaf c q hq
      · exact hwf.nodeSlabNodup
      · exact hwf.nodeSlabDisjoint
      · exact hwf.nodeSlabCapOk
      · exact hwf.strictSlabsEmpty
    · refine ⟨?_, hlive_eq, hroots_ne⟩
      apply hbase_wf st.nodeSlab st.quarantine hwf.nodeSlabBound
      · intro c q hq
        by_cases hqp : q = p
        · subst hqp; exact mapUpdate_same _ _ _
        · rw [mapUpdate_ne _ _ _ _ hqp]; exact hwf.nodeZeroUaf c q hq
      · exact hwf.nodeSlabNodup
      · exact hwf.nodeSlabDisjoint
      · exact hwf.nodeSlabCapOk
      · exact hwf.strictSlabsEmpty

/-- Exact `liveObjects` conservation across allocating and immediately dropping a leaf node
    (whether served from `nodeSlab[cls]` or freshly allocated, in normal or `ZED_RT_STRICT` mode). -/
theorem alloc_drop_leaf_conserves_liveObjects (st : HeapState) (roots : List Nat)
    (kind : NodeKind) (slots : List (Option Nat))
    (hwf : SlabWf st roots) (hleaf : IsLeafNodeSpec kind slots) :
    let res := allocNode st kind slots false
    let st2 := freeNode res.1 res.2
    SlabWf st2 roots ∧ st2.liveObjects = st.liveObjects := by
  have ⟨hwf1, hlive1, _⟩ := allocNode_leaf_preserves_wf st roots kind slots false hwf hleaf
  rcases hleaf with ⟨hch, hnobuf, _⟩
  have hp_cell : (allocNode st kind slots false).1.cells (allocNode st kind slots false).2 =
      some { rc := 1, immortal := false, rank := st.nextRank, kind := kind, slots := slots } := by
    unfold allocNode
    dsimp only
    split
    · cases st.nodeSlab (nodeSlabCls kind) with
      | nil => simp [mapUpdate]
      | cons p rest => simp [mapUpdate]
    · simp [mapUpdate]
  have hch' : cellChildren { rc := 1, immortal := false, rank := st.nextRank, kind := kind, slots := slots } = [] := by
    simpa [cellChildren] using hch
  dsimp only
  unfold freeNode
  rw [hp_cell]
  dsimp only
  have ⟨hwf2, hlive2, _⟩ := freeNodeCls_leaf_preserves_wf
    (allocNode st kind slots false).1 roots (allocNode st kind slots false).2 (nodeSlabCls kind)
    { rc := 1, immortal := false, rank := st.nextRank, kind := kind, slots := slots }
    hwf1 hp_cell rfl rfl hch' hnobuf
  exact ⟨hwf2, by omega⟩

/-! ============================================================================
    Part 3: Iterative Worklist Drop (`s1_rc_drop_iter`): Zero-UAF & Conservation
    ============================================================================ -/

/-- Decrement one child pointer `q` during iterative drop (`s1_drop_push_child`):
    immortal children are untouched, shared children (`rc > 1`) have `rc` decremented,
    and uniquely-owned children (`rc = 1`) transition to `rc = 0` and are pushed onto `wl`. -/
def decChild (st : HeapState) (wl : List Nat) (q : Nat) : HeapState × List Nat :=
  match st.cells q with
  | none => (st, wl)
  | some c =>
    if c.immortal then (st, wl)
    else if c.rc > 1 then (setCellRc st q (c.rc - 1), wl)
    else (setCellRc st q 0, q :: wl)

/-- Scan a list of child pointers in order, decrementing each and pushing dead children to `wl`. -/
def pushChildren (st : HeapState) (wl : List Nat) : List Nat → HeapState × List Nat
  | [] => (st, wl)
  | q :: qs =>
    let (st1, wl1) := decChild st wl q
    pushChildren st1 wl1 qs

/-- Release the owned flat buffer of a `flatArr` node `p` (if any) via `freeBuf`. -/
def freeNodeBuf (st : HeapState) (p : Nat) : HeapState :=
  match st.cells p with
  | some c =>
    match c.kind with
    | .flatArr _ (some b) cap => freeBuf st b cap
    | _ => st
  | none => st

/-- One iteration of `s1_rc_drop_iter`: scan children of `p`, free owned buffer, free node `p`. -/
def dropIterStep (st : HeapState) (p : Nat) (wl : List Nat) : HeapState × List Nat :=
  match st.cells p with
  | none => (st, wl)
  | some c =>
    let (st1, wl1) := pushChildren st wl (cellChildren c)
    let st2 := freeNodeBuf st1 p
    let st3 := freeNode st2 p
    (st3, wl1)

/-- Fuel-bounded iterative worklist drop loop (`s1_rc_drop_iter`). -/
def dropIterLoop : Nat → HeapState → List Nat → HeapState
  | 0, st, _ => st
  | _ + 1, st, [] => st
  | fuel + 1, st, p :: wl =>
    let (st', wl') := dropIterStep st p wl
    dropIterLoop fuel st' wl'

/-- Entry point for `s1_rc_drop_iter(rootP)`. -/
def dropIter (fuel : Nat) (st : HeapState) (rootP : Nat) : HeapState :=
  dropIterLoop fuel st [rootP]

/-- Well-formedness invariant during `s1_rc_drop_iter`: every node on `wl` is a live
    non-immortal cell with `rc = 0` and zero remaining references; all other live
    non-immortal cells have exact refcount `≥ 1`. -/
structure DropWf (st : HeapState) (roots wl : List Nat) : Prop where
  nodeBound : ∀ p, st.nextNodeId ≤ p → st.cells p = none
  nodeSlabBound : ∀ c p, p ∈ st.nodeSlab c → p < st.nextNodeId
  nodeZeroUaf : ∀ c p, p ∈ st.nodeSlab c → st.cells p = none
  nodeSlabNodup : ∀ c, (st.nodeSlab c).Nodup
  nodeSlabDisjoint : ∀ c1 c2 p, c1 ≠ c2 → p ∈ st.nodeSlab c1 → p ∉ st.nodeSlab c2
  nodeSlabCapOk : ∀ c, (st.nodeSlab c).length ≤ nodeSlabCap
  bufBound : ∀ b, st.nextBufId ≤ b → st.bufs b = none
  bufSlabBound : ∀ bi b, b ∈ st.bufSlab bi → b < st.nextBufId
  bufZeroUaf : ∀ bi b, b ∈ st.bufSlab bi → st.bufs b = none
  bufSlabNodup : ∀ bi, (st.bufSlab bi).Nodup
  bufSlabDisjoint : ∀ bi1 bi2 b, bi1 ≠ bi2 → b ∈ st.bufSlab bi1 → b ∉ st.bufSlab bi2
  bufSlabCapOk : ∀ bi, (st.bufSlab bi).length ≤ bufSlabCapLimit bi
  strictSlabsEmpty : st.strict = true → (∀ c, st.nodeSlab c = []) ∧ (∀ bi, st.bufSlab bi = [])
  liveObjectsExact : st.liveObjects = countLiveCells st.cells st.nextNodeId
  rootsLive : ∀ p, p ∈ roots → (st.cells p).isSome
  childrenLive : ∀ p c q, st.cells p = some c → q ∈ cellChildren c → (st.cells q).isSome
  dagRank : ∀ p c, st.cells p = some c →
    c.rank < st.nextRank ∧ (∀ q cq, q ∈ cellChildren c → st.cells q = some cq → cq.rank < c.rank)
  wlNodup : wl.Nodup
  wlLive : ∀ p, p ∈ wl → ∃ c, st.cells p = some c ∧ c.immortal = false ∧ c.rc = 0
  rcExact : ∀ p c, st.cells p = some c → c.immortal = false →
    (p ∈ wl → c.rc = 0 ∧ totalRefs st.cells st.nextNodeId roots p = 0) ∧
    (p ∉ wl → c.rc = totalRefs st.cells st.nextNodeId roots p ∧ 1 ≤ c.rc)
  bufOwnedLive : ∀ p c isRc b cap, st.cells p = some c →
    c.kind = .flatArr isRc (some b) cap → st.bufs b = some cap
  bufUniqueOwner : ∀ p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2,
    st.cells p1 = some c1 → st.cells p2 = some c2 →
    c1.kind = .flatArr isRc1 (some b) cap1 →
    c2.kind = .flatArr isRc2 (some b) cap2 → p1 = p2
  pairNonRcSlotsNone : ∀ p c w0 w1, st.cells p = some c → c.kind = .pair w0 w1 →
    (w0 = false → listGetOpt c.slots 0 = none) ∧ (w1 = false → listGetOpt c.slots 1 = none)

/-- When the worklist is empty, `DropWf` immediately yields full `SlabWf`. -/
theorem dropWf_nil_to_slabWf (st : HeapState) (roots : List Nat) (hwf : DropWf st roots []) :
    SlabWf st roots := {
  nodeBound := hwf.nodeBound
  nodeSlabBound := hwf.nodeSlabBound
  nodeZeroUaf := hwf.nodeZeroUaf
  nodeSlabNodup := hwf.nodeSlabNodup
  nodeSlabDisjoint := hwf.nodeSlabDisjoint
  nodeSlabCapOk := hwf.nodeSlabCapOk
  bufBound := hwf.bufBound
  bufSlabBound := hwf.bufSlabBound
  bufZeroUaf := hwf.bufZeroUaf
  bufSlabNodup := hwf.bufSlabNodup
  bufSlabDisjoint := hwf.bufSlabDisjoint
  bufSlabCapOk := hwf.bufSlabCapOk
  strictSlabsEmpty := hwf.strictSlabsEmpty
  liveObjectsExact := hwf.liveObjectsExact
  rootsLive := hwf.rootsLive
  childrenLive := hwf.childrenLive
  dagRank := hwf.dagRank
  rcExact := fun p c hp himm => (hwf.rcExact p c hp himm).2 (by simp)
  bufOwnedLive := hwf.bufOwnedLive
  bufUniqueOwner := hwf.bufUniqueOwner
  pairNonRcSlotsNone := hwf.pairNonRcSlotsNone
}

/-- Dropping a root pointer `rootP` with `rc = 1` from `rootP :: roots` (matching
    `s1_rc_dec` decrementing `1 -> 0` before calling `s1_rc_drop_slow`) enters `DropWf`. -/
theorem dropRoot_enters_dropWf (st : HeapState) (roots : List Nat) (rootP : Nat) (c : Cell)
    (hwf : SlabWf st (rootP :: roots))
    (hp : st.cells rootP = some c) (himm : c.immortal = false) (hrc : c.rc = 1) :
    DropWf (setCellRc st rootP 0) roots [rootP] ∧
    (setCellRc st rootP 0).liveObjects = st.liveObjects := by
  have hrc_eq := (hwf.rcExact rootP c hp himm).1
  rw [hrc] at hrc_eq
  unfold totalRefs at hrc_eq
  simp only [countPtr, ↓reduceIte] at hrc_eq
  have hroot_not_in : rootP ∉ roots := by rw [← countPtr_eq_zero_iff]; omega
  have hroot_heap0 : heapRefsTo st.cells st.nextNodeId rootP = 0 := by omega
  have hch_eq : cellChildren { c with rc := 0 } = cellChildren c := by
    simp [cellChildren]
  have hheap_eq : ∀ q, heapRefsTo (mapUpdate st.cells rootP (some { c with rc := 0 })) st.nextNodeId q =
      heapRefsTo st.cells st.nextNodeId q := fun q =>
    heapRefsTo_update_same_children st.cells st.nextNodeId rootP q c { c with rc := 0 } hp hch_eq
  unfold setCellRc
  rw [hp]
  refine ⟨?_, rfl⟩
  constructor <;> try dsimp only
  · intro q hq
    have hne : q ≠ rootP := by
      intro heq; subst heq; have hnone := hwf.nodeBound q hq; rw [hnone] at hp; cases hp
    rw [mapUpdate_ne _ _ _ _ hne]; exact hwf.nodeBound q hq
  · exact hwf.nodeSlabBound
  · intro cls q hq
    have hne : q ≠ rootP := by
      intro heq; subst heq; have hnone := hwf.nodeZeroUaf cls q hq; rw [hnone] at hp; cases hp
    rw [mapUpdate_ne _ _ _ _ hne]; exact hwf.nodeZeroUaf cls q hq
  · exact hwf.nodeSlabNodup
  · exact hwf.nodeSlabDisjoint
  · exact hwf.nodeSlabCapOk
  · exact hwf.bufBound
  · exact hwf.bufSlabBound
  · exact hwf.bufZeroUaf
  · exact hwf.bufSlabNodup
  · exact hwf.bufSlabDisjoint
  · exact hwf.bufSlabCapOk
  · exact hwf.strictSlabsEmpty
  · rw [countLiveCells_update_some_to_some st.cells st.nextNodeId rootP c _ hp, hwf.liveObjectsExact]
  · intro q hq
    by_cases hqr : q = rootP
    · subst hqr; simp [mapUpdate]
    · rw [mapUpdate_ne _ _ _ _ hqr]; exact hwf.rootsLive q (List.mem_cons_of_mem rootP hq)
  · intro q cq r hq hr
    by_cases hqr : q = rootP
    · subst hqr; rw [mapUpdate_same] at hq; cases hq
      rw [hch_eq] at hr
      by_cases hrr : r = q
      · subst hrr; simp [mapUpdate]
      · rw [mapUpdate_ne _ _ _ _ hrr]; exact hwf.childrenLive q c r hp hr
    · rw [mapUpdate_ne _ _ _ _ hqr] at hq
      by_cases hrr : r = rootP
      · subst hrr; simp [mapUpdate]
      · rw [mapUpdate_ne _ _ _ _ hrr]; exact hwf.childrenLive q cq r hq hr
  · intro q cq hq
    by_cases hqr : q = rootP
    · subst hqr; rw [mapUpdate_same] at hq; cases hq
      have ⟨hrank, hchrank⟩ := hwf.dagRank q c hp
      refine ⟨hrank, ?_⟩
      intro r cr hr hrcell
      rw [hch_eq] at hr
      by_cases hrr : r = q
      · subst hrr; rw [mapUpdate_same] at hrcell; cases hrcell
        exact hchrank r c hr hp
      · rw [mapUpdate_ne _ _ _ _ hrr] at hrcell
        exact hchrank r cr hr hrcell
    · rw [mapUpdate_ne _ _ _ _ hqr] at hq
      have ⟨hrank, hchrank⟩ := hwf.dagRank q cq hq
      refine ⟨hrank, ?_⟩
      intro r cr hr hrcell
      by_cases hrr : r = rootP
      · subst hrr; rw [mapUpdate_same] at hrcell; cases hrcell
        exact hchrank r c hr hp
      · rw [mapUpdate_ne _ _ _ _ hrr] at hrcell
        exact hchrank r cr hr hrcell
  · simp
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨{ c with rc := 0 }, mapUpdate_same _ _ _, himm, rfl⟩
  · intro q cq hq hqimm
    constructor
    · intro hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      rw [mapUpdate_same] at hq; cases hq
      refine ⟨rfl, ?_⟩
      unfold totalRefs
      rw [hheap_eq q, (countPtr_eq_zero_iff roots q).mpr hroot_not_in, hroot_heap0]
    · intro hnot
      have hne : q ≠ rootP := fun heq => hnot (by simp [heq])
      rw [mapUpdate_ne _ _ _ _ hne] at hq
      have ⟨hqrc, hqge⟩ := hwf.rcExact q cq hq hqimm
      refine ⟨?_, hqge⟩
      unfold totalRefs at hqrc ⊢
      simp only [countPtr, Ne.symm hne, ↓reduceIte, Nat.zero_add] at hqrc
      rw [hheap_eq q]
      exact hqrc
  · intro q cq isRc b cap hq hk
    by_cases hqr : q = rootP
    · subst hqr; rw [mapUpdate_same] at hq; cases hq
      exact hwf.bufOwnedLive q c isRc b cap hp hk
    · rw [mapUpdate_ne _ _ _ _ hqr] at hq
      exact hwf.bufOwnedLive q cq isRc b cap hq hk
  · intro p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
    by_cases hp1 : p1 = rootP
    · subst hp1; rw [mapUpdate_same] at h1; cases h1
      by_cases hp2 : p2 = p1
      · exact hp2.symm
      · rw [mapUpdate_ne _ _ _ _ hp2] at h2
        exact hwf.bufUniqueOwner p1 p2 c c2 isRc1 isRc2 b cap1 cap2 hp h2 hk1 hk2
    · rw [mapUpdate_ne _ _ _ _ hp1] at h1
      by_cases hp2 : p2 = rootP
      · subst hp2; rw [mapUpdate_same] at h2; cases h2
        exact hwf.bufUniqueOwner p1 p2 c1 c isRc1 isRc2 b cap1 cap2 h1 hp hk1 hk2
      · rw [mapUpdate_ne _ _ _ _ hp2] at h2
        exact hwf.bufUniqueOwner p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
  · intro q cq w0 w1 hq hk
    by_cases hqr : q = rootP
    · subst hqr; rw [mapUpdate_same] at hq; cases hq
      exact hwf.pairNonRcSlotsNone q c w0 w1 hp hk
    · rw [mapUpdate_ne _ _ _ _ hqr] at hq
      exact hwf.pairNonRcSlotsNone q cq w0 w1 hq hk

/-- Reference count to `q` during scanning of remaining children `rem` of dying node `p`. -/
def scanRefs (cells : Nat → Option Cell) (bound : Nat) (roots : List Nat) (p : Nat)
    (rem : List Nat) (q : Nat) : Nat :=
  countPtr roots q + heapRefsToExcept cells p bound q + countPtr rem q

/-- Intermediate invariant while `pushChildren` scans the remaining children `rem`
    of a dead node `p` that has been popped from the worklist. -/
structure DropScanWf (st : HeapState) (roots wl : List Nat) (p : Nat) (rem : List Nat) : Prop where
  nodeBound : ∀ q, st.nextNodeId ≤ q → st.cells q = none
  nodeSlabBound : ∀ c q, q ∈ st.nodeSlab c → q < st.nextNodeId
  nodeZeroUaf : ∀ c q, q ∈ st.nodeSlab c → st.cells q = none
  nodeSlabNodup : ∀ c, (st.nodeSlab c).Nodup
  nodeSlabDisjoint : ∀ c1 c2 q, c1 ≠ c2 → q ∈ st.nodeSlab c1 → q ∉ st.nodeSlab c2
  nodeSlabCapOk : ∀ c, (st.nodeSlab c).length ≤ nodeSlabCap
  bufBound : ∀ b, st.nextBufId ≤ b → st.bufs b = none
  bufSlabBound : ∀ bi b, b ∈ st.bufSlab bi → b < st.nextBufId
  bufZeroUaf : ∀ bi b, b ∈ st.bufSlab bi → st.bufs b = none
  bufSlabNodup : ∀ bi, (st.bufSlab bi).Nodup
  bufSlabDisjoint : ∀ bi1 bi2 b, bi1 ≠ bi2 → b ∈ st.bufSlab bi1 → b ∉ st.bufSlab bi2
  bufSlabCapOk : ∀ bi, (st.bufSlab bi).length ≤ bufSlabCapLimit bi
  strictSlabsEmpty : st.strict = true → (∀ c, st.nodeSlab c = []) ∧ (∀ bi, st.bufSlab bi = [])
  liveObjectsExact : st.liveObjects = countLiveCells st.cells st.nextNodeId
  rootsLive : ∀ q, q ∈ roots → (st.cells q).isSome
  childrenLive : ∀ q c r, st.cells q = some c → r ∈ cellChildren c → (st.cells r).isSome
  dagRank : ∀ q c, st.cells q = some c →
    c.rank < st.nextRank ∧ (∀ r cr, r ∈ cellChildren c → st.cells r = some cr → cr.rank < c.rank)
  pLive : ∃ cp, st.cells p = some cp ∧ cp.immortal = false ∧ cp.rc = 0
  pNotInWl : p ∉ wl
  pZeroRefs : totalRefs st.cells st.nextNodeId roots p = 0
  remLive : ∀ r, r ∈ rem → (st.cells r).isSome ∧ r ≠ p
  wlNodup : wl.Nodup
  wlLive : ∀ q, q ∈ wl → ∃ c, st.cells q = some c ∧ c.immortal = false ∧ c.rc = 0
  rcExact : ∀ q c, q ≠ p → st.cells q = some c → c.immortal = false →
    (q ∈ wl → c.rc = 0 ∧ scanRefs st.cells st.nextNodeId roots p rem q = 0) ∧
    (q ∉ wl → c.rc = scanRefs st.cells st.nextNodeId roots p rem q ∧ 1 ≤ c.rc)
  bufOwnedLive : ∀ q c isRc b cap, st.cells q = some c →
    c.kind = .flatArr isRc (some b) cap → st.bufs b = some cap
  bufUniqueOwner : ∀ p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2,
    st.cells p1 = some c1 → st.cells p2 = some c2 →
    c1.kind = .flatArr isRc1 (some b) cap1 →
    c2.kind = .flatArr isRc2 (some b) cap2 → p1 = p2
  pairNonRcSlotsNone : ∀ q c w0 w1, st.cells q = some c → c.kind = .pair w0 w1 →
    (w0 = false → listGetOpt c.slots 0 = none) ∧ (w1 = false → listGetOpt c.slots 1 = none)

/-- Helper: `decChild` preserves `DropScanWf` when stepping from `q :: qs` to `qs`,
    and does not alter `cells p`, `liveObjects`, `nextNodeId`, `nodeSlab`, or `bufs`. -/
theorem decChild_preserves_dropScanWf (st : HeapState) (roots wl : List Nat) (p q : Nat)
    (qs : List Nat) (hwf : DropScanWf st roots wl p (q :: qs)) :
    let (st1, wl1) := decChild st wl q
    DropScanWf st1 roots wl1 p qs ∧
    st1.cells p = st.cells p ∧
    st1.liveObjects = st.liveObjects ∧
    st1.nextNodeId = st.nextNodeId ∧
    st1.nodeSlab = st.nodeSlab ∧
    st1.bufs = st.bufs ∧
    st1.bufSlab = st.bufSlab ∧
    st1.strict = st.strict := by
  have ⟨hq_live, hq_ne_p⟩ := hwf.remLive q List.mem_cons_self
  cases hcq : st.cells q with
  | none => simp [hcq] at hq_live
  | some cq =>
    unfold decChild
    rw [hcq]
    dsimp only
    split
    · rename_i himm
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact {
        nodeBound := hwf.nodeBound
        nodeSlabBound := hwf.nodeSlabBound
        nodeZeroUaf := hwf.nodeZeroUaf
        nodeSlabNodup := hwf.nodeSlabNodup
        nodeSlabDisjoint := hwf.nodeSlabDisjoint
        nodeSlabCapOk := hwf.nodeSlabCapOk
        bufBound := hwf.bufBound
        bufSlabBound := hwf.bufSlabBound
        bufZeroUaf := hwf.bufZeroUaf
        bufSlabNodup := hwf.bufSlabNodup
        bufSlabDisjoint := hwf.bufSlabDisjoint
        bufSlabCapOk := hwf.bufSlabCapOk
        strictSlabsEmpty := hwf.strictSlabsEmpty
        liveObjectsExact := hwf.liveObjectsExact
        rootsLive := hwf.rootsLive
        childrenLive := hwf.childrenLive
        dagRank := hwf.dagRank
        pLive := hwf.pLive
        pNotInWl := hwf.pNotInWl
        pZeroRefs := hwf.pZeroRefs
        remLive := fun r hr => hwf.remLive r (List.mem_cons_of_mem q hr)
        wlNodup := hwf.wlNodup
        wlLive := hwf.wlLive
        rcExact := fun r cr hrp hr hrimm => by
          have hrq : r ≠ q := by
            intro heq; subst heq; rw [hcq] at hr; cases hr; rw [himm] at hrimm; cases hrimm
          have hsr : scanRefs st.cells st.nextNodeId roots p (q :: qs) r =
              scanRefs st.cells st.nextNodeId roots p qs r := by
            simp [scanRefs, countPtr, Ne.symm hrq]
          rw [← hsr]
          exact hwf.rcExact r cr hrp hr hrimm
        bufOwnedLive := hwf.bufOwnedLive
        bufUniqueOwner := hwf.bufUniqueOwner
        pairNonRcSlotsNone := hwf.pairNonRcSlotsNone
      }
    · rename_i himm
      have himmf : cq.immortal = false := Bool.eq_false_iff.mpr himm
      have hq_not_wl : q ∉ wl := by
        intro hmem
        have h0 := ((hwf.rcExact q cq hq_ne_p hcq himmf).1 hmem).2
        simp [scanRefs, countPtr] at h0
      have ⟨hq_rc_eq, hq_rc_ge⟩ := (hwf.rcExact q cq hq_ne_p hcq himmf).2 hq_not_wl
      have hq_rc_split : cq.rc = scanRefs st.cells st.nextNodeId roots p qs q + 1 := by
        simp only [scanRefs, countPtr, ↓reduceIte] at hq_rc_eq ⊢
        omega
      -- Helper for updating only cq.rc to newRc
      have hcell_upd : ∀ (newRc : Nat) (wl' : List Nat),
          wl'.Nodup → p ∉ wl' →
          (∀ r, r ∈ wl' → ∃ c, mapUpdate st.cells q (some { cq with rc := newRc }) r = some c ∧
            c.immortal = false ∧ c.rc = 0) →
          (∀ r c, r ≠ p → mapUpdate st.cells q (some { cq with rc := newRc }) r = some c →
            c.immortal = false →
            (r ∈ wl' → c.rc = 0 ∧
              scanRefs (mapUpdate st.cells q (some { cq with rc := newRc })) st.nextNodeId roots p qs r = 0) ∧
            (r ∉ wl' → c.rc =
              scanRefs (mapUpdate st.cells q (some { cq with rc := newRc })) st.nextNodeId roots p qs r ∧ 1 ≤ c.rc)) →
          DropScanWf { st with cells := mapUpdate st.cells q (some { cq with rc := newRc }) } roots wl' p qs := by
        intro newRc wl' hnd' hpnot' hwll' hrc'
        have hch_q : cellChildren { cq with rc := newRc } = cellChildren cq := by simp [cellChildren]
        have hheap_eq : ∀ r, heapRefsTo (mapUpdate st.cells q (some { cq with rc := newRc })) st.nextNodeId r =
            heapRefsTo st.cells st.nextNodeId r := fun r =>
          heapRefsTo_update_same_children st.cells st.nextNodeId q r cq _ hcq hch_q
        constructor <;> try dsimp only
        · intro r hr
          have hne : r ≠ q := by
            intro heq; subst heq; have hnone := hwf.nodeBound r hr; rw [hnone] at hcq; cases hcq
          rw [mapUpdate_ne _ _ _ _ hne]; exact hwf.nodeBound r hr
        · exact hwf.nodeSlabBound
        · intro cls r hr
          have hne : r ≠ q := by
            intro heq; subst heq; have hnone := hwf.nodeZeroUaf cls r hr; rw [hnone] at hcq; cases hcq
          rw [mapUpdate_ne _ _ _ _ hne]; exact hwf.nodeZeroUaf cls r hr
        · exact hwf.nodeSlabNodup
        · exact hwf.nodeSlabDisjoint
        · exact hwf.nodeSlabCapOk
        · exact hwf.bufBound
        · exact hwf.bufSlabBound
        · exact hwf.bufZeroUaf
        · exact hwf.bufSlabNodup
        · exact hwf.bufSlabDisjoint
        · exact hwf.bufSlabCapOk
        · exact hwf.strictSlabsEmpty
        · rw [countLiveCells_update_some_to_some st.cells st.nextNodeId q cq _ hcq, hwf.liveObjectsExact]
        · intro r hr
          by_cases hrq : r = q
          · subst hrq; simp [mapUpdate]
          · rw [mapUpdate_ne _ _ _ _ hrq]; exact hwf.rootsLive r hr
        · intro r cr s hr hs
          by_cases hrq : r = q
          · subst hrq; rw [mapUpdate_same] at hr; cases hr
            rw [hch_q] at hs
            by_cases hsq : s = r
            · subst hsq; simp [mapUpdate]
            · rw [mapUpdate_ne _ _ _ _ hsq]; exact hwf.childrenLive r cq s hcq hs
          · rw [mapUpdate_ne _ _ _ _ hrq] at hr
            by_cases hsq : s = q
            · subst hsq; simp [mapUpdate]
            · rw [mapUpdate_ne _ _ _ _ hsq]; exact hwf.childrenLive r cr s hr hs
        · intro r cr hr
          by_cases hrq : r = q
          · subst hrq; rw [mapUpdate_same] at hr; cases hr
            have ⟨hrank, hchrank⟩ := hwf.dagRank r cq hcq
            refine ⟨hrank, ?_⟩
            intro s cs hs hscell
            rw [hch_q] at hs
            by_cases hsq : s = r
            · subst hsq; rw [mapUpdate_same] at hscell; cases hscell
              exact hchrank s cq hs hcq
            · rw [mapUpdate_ne _ _ _ _ hsq] at hscell
              exact hchrank s cs hs hscell
          · rw [mapUpdate_ne _ _ _ _ hrq] at hr
            have ⟨hrank, hchrank⟩ := hwf.dagRank r cr hr
            refine ⟨hrank, ?_⟩
            intro s cs hs hscell
            by_cases hsq : s = q
            · subst hsq; rw [mapUpdate_same] at hscell; cases hscell
              exact hchrank s cq hs hcq
            · rw [mapUpdate_ne _ _ _ _ hsq] at hscell
              exact hchrank s cs hs hscell
        · rcases hwf.pLive with ⟨cp, hcp, hcpimm, hcprc⟩
          exact ⟨cp, by rw [mapUpdate_ne _ _ _ _ (Ne.symm hq_ne_p)]; exact hcp, hcpimm, hcprc⟩
        · exact hpnot'
        · unfold totalRefs
          rw [hheap_eq p]
          exact hwf.pZeroRefs
        · intro r hr
          have ⟨hlive, hne⟩ := hwf.remLive r (List.mem_cons_of_mem q hr)
          refine ⟨?_, hne⟩
          by_cases hrq : r = q
          · subst hrq; simp [mapUpdate]
          · rw [mapUpdate_ne _ _ _ _ hrq]; exact hlive
        · exact hnd'
        · exact hwll'
        · exact hrc'
        · intro r cr isRc b cap hr hk
          by_cases hrq : r = q
          · subst hrq; rw [mapUpdate_same] at hr; cases hr
            exact hwf.bufOwnedLive r cq isRc b cap hcq hk
          · rw [mapUpdate_ne _ _ _ _ hrq] at hr
            exact hwf.bufOwnedLive r cr isRc b cap hr hk
        · intro p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
          by_cases hp1 : p1 = q
          · subst hp1; rw [mapUpdate_same] at h1; cases h1
            by_cases hp2 : p2 = p1
            · exact hp2.symm
            · rw [mapUpdate_ne _ _ _ _ hp2] at h2
              exact hwf.bufUniqueOwner p1 p2 cq c2 isRc1 isRc2 b cap1 cap2 hcq h2 hk1 hk2
          · rw [mapUpdate_ne _ _ _ _ hp1] at h1
            by_cases hp2 : p2 = q
            · subst hp2; rw [mapUpdate_same] at h2; cases h2
              exact hwf.bufUniqueOwner p1 p2 c1 cq isRc1 isRc2 b cap1 cap2 h1 hcq hk1 hk2
            · rw [mapUpdate_ne _ _ _ _ hp2] at h2
              exact hwf.bufUniqueOwner p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
        · intro r cr w0 w1 hr hk
          by_cases hrq : r = q
          · subst hrq; rw [mapUpdate_same] at hr; cases hr
            exact hwf.pairNonRcSlotsNone r cq w0 w1 hcq hk
          · rw [mapUpdate_ne _ _ _ _ hrq] at hr
            exact hwf.pairNonRcSlotsNone r cr w0 w1 hr hk
      have hsr_upd : ∀ (newRc : Nat) (r : Nat),
          scanRefs (mapUpdate st.cells q (some { cq with rc := newRc })) st.nextNodeId roots p qs r =
          scanRefs st.cells st.nextNodeId roots p qs r := by
        intro newRc r
        unfold scanRefs
        congr 1; congr 1
        apply heapRefsToExcept_congr
        intro i _ _
        by_cases hi : i = q
        · subst hi; simp [cellRefsTo, mapUpdate, hcq, cellChildren]
        · simp [cellRefsTo, mapUpdate, hi]
      split
      · rename_i hgt
        unfold setCellRc; rw [hcq]
        refine ⟨?_, mapUpdate_ne _ _ _ _ (Ne.symm hq_ne_p), rfl, rfl, rfl, rfl, rfl, rfl⟩
        apply hcell_upd (cq.rc - 1) wl hwf.wlNodup hwf.pNotInWl
        · intro r hr
          have hrne : r ≠ q := fun heq => hq_not_wl (heq ▸ hr)
          rcases hwf.wlLive r hr with ⟨cr, hcr, hcrimm, hcrrc⟩
          exact ⟨cr, by rw [mapUpdate_ne _ _ _ _ hrne]; exact hcr, hcrimm, hcrrc⟩
        · intro r cr hrp hr hrimm
          rw [hsr_upd]
          by_cases hrq : r = q
          · subst hrq; rw [mapUpdate_same] at hr; cases hr
            constructor
            · intro hmem; exact absurd hmem hq_not_wl
            · intro _; dsimp only; omega
          · rw [mapUpdate_ne _ _ _ _ hrq] at hr
            have hsr : scanRefs st.cells st.nextNodeId roots p (q :: qs) r =
                scanRefs st.cells st.nextNodeId roots p qs r := by
              simp [scanRefs, countPtr, Ne.symm hrq]
            rw [← hsr]
            exact hwf.rcExact r cr hrp hr hrimm
      · rename_i hngt
        unfold setCellRc; rw [hcq]
        refine ⟨?_, mapUpdate_ne _ _ _ _ (Ne.symm hq_ne_p), rfl, rfl, rfl, rfl, rfl, rfl⟩
        apply hcell_upd 0 (q :: wl) (List.nodup_cons.mpr ⟨hq_not_wl, hwf.wlNodup⟩)
          (by simp [Ne.symm hq_ne_p, hwf.pNotInWl])
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨{ cq with rc := 0 }, mapUpdate_same _ _ _, himmf, rfl⟩
          · have hrne : r ≠ q := fun heq => hq_not_wl (heq ▸ hr)
            rcases hwf.wlLive r hr with ⟨cr, hcr, hcrimm, hcrrc⟩
            exact ⟨cr, by rw [mapUpdate_ne _ _ _ _ hrne]; exact hcr, hcrimm, hcrrc⟩
        · intro r cr hrp hr hrimm
          rw [hsr_upd]
          by_cases hrq : r = q
          · subst hrq; rw [mapUpdate_same] at hr; cases hr
            constructor
            · intro _; exact ⟨rfl, by omega⟩
            · intro hnot; exact absurd List.mem_cons_self hnot
          · rw [mapUpdate_ne _ _ _ _ hrq] at hr
            have hsr : scanRefs st.cells st.nextNodeId roots p (q :: qs) r =
                scanRefs st.cells st.nextNodeId roots p qs r := by
              simp [scanRefs, countPtr, Ne.symm hrq]
            rw [← hsr]
            have ⟨h1, h2⟩ := hwf.rcExact r cr hrp hr hrimm
            constructor
            · intro hmem
              simp only [List.mem_cons, hrq, false_or] at hmem
              exact h1 hmem
            · intro hnot
              exact h2 (fun hmem => hnot (List.mem_cons_of_mem q hmem))

/-- Iterating `pushChildren` over `rem` preserves `DropScanWf` down to `rem = []`. -/
theorem pushChildren_preserves_dropScanWf (st : HeapState) (roots wl : List Nat) (p : Nat)
    (rem : List Nat) (hwf : DropScanWf st roots wl p rem) :
    let (st1, wl1) := pushChildren st wl rem
    DropScanWf st1 roots wl1 p [] ∧
    st1.cells p = st.cells p ∧
    st1.liveObjects = st.liveObjects ∧
    st1.nextNodeId = st.nextNodeId ∧
    st1.nodeSlab = st.nodeSlab ∧
    st1.bufs = st.bufs ∧
    st1.bufSlab = st.bufSlab ∧
    st1.strict = st.strict := by
  induction rem generalizing st wl with
  | nil =>
    exact ⟨hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons q qs ih =>
    unfold pushChildren
    have hstep := decChild_preserves_dropScanWf st roots wl p q qs hwf
    rcases h1 : decChild st wl q with ⟨st1, wl1⟩
    rw [h1] at hstep; dsimp only at hstep ⊢
    rcases hstep with ⟨hwf1, hp1, hlive1, hnext1, hns1, hbuf1, hbs1, hstr1⟩
    have hrest := ih st1 wl1 hwf1
    rcases h2 : pushChildren st1 wl1 qs with ⟨st2, wl2⟩
    rw [h2] at hrest; dsimp only at hrest ⊢
    rcases hrest with ⟨hwf2, hp2, hlive2, hnext2, hns2, hbuf2, hbs2, hstr2⟩
    exact ⟨hwf2, hp2.trans hp1, hlive2.trans hlive1, hnext2.trans hnext1,
           hns2.trans hns1, hbuf2.trans hbuf1, hbs2.trans hbs1, hstr2.trans hstr1⟩

/-- One step of `s1_rc_drop_iter` preserves `DropWf` and strictly decrements `liveObjects` by 1. -/
theorem dropIterStep_preserves_dropWf (st : HeapState) (roots wl : List Nat) (p : Nat)
    (hwf : DropWf st roots (p :: wl)) :
    let (st', wl') := dropIterStep st p wl
    DropWf st' roots wl' ∧ st'.liveObjects + 1 = st.liveObjects := by
  rcases hwf.wlLive p List.mem_cons_self with ⟨cp, hcp, hcpimm, hcprc⟩
  have hnd := List.nodup_cons.mp hwf.wlNodup
  have hp_lt : p < st.nextNodeId :=
    (Nat.lt_or_ge p st.nextNodeId).resolve_right fun hge => by
      have hnone := hwf.nodeBound p hge; rw [hnone] at hcp; cases hcp
  have hp_zero := ((hwf.rcExact p cp hcp hcpimm).1 List.mem_cons_self).2
  -- Enter DropScanWf
  have hscan0 : DropScanWf st roots wl p (cellChildren cp) := {
    nodeBound := hwf.nodeBound
    nodeSlabBound := hwf.nodeSlabBound
    nodeZeroUaf := hwf.nodeZeroUaf
    nodeSlabNodup := hwf.nodeSlabNodup
    nodeSlabDisjoint := hwf.nodeSlabDisjoint
    nodeSlabCapOk := hwf.nodeSlabCapOk
    bufBound := hwf.bufBound
    bufSlabBound := hwf.bufSlabBound
    bufZeroUaf := hwf.bufZeroUaf
    bufSlabNodup := hwf.bufSlabNodup
    bufSlabDisjoint := hwf.bufSlabDisjoint
    bufSlabCapOk := hwf.bufSlabCapOk
    strictSlabsEmpty := hwf.strictSlabsEmpty
    liveObjectsExact := hwf.liveObjectsExact
    rootsLive := hwf.rootsLive
    childrenLive := hwf.childrenLive
    dagRank := hwf.dagRank
    pLive := ⟨cp, hcp, hcpimm, hcprc⟩
    pNotInWl := hnd.1
    pZeroRefs := hp_zero
    remLive := fun r hr => by
      refine ⟨hwf.childrenLive p cp r hcp hr, ?_⟩
      intro heq; subst heq
      have ⟨_, hchrank⟩ := hwf.dagRank r cp hcp
      have hlt := hchrank r cp hr hcp
      omega
    wlNodup := hnd.2
    wlLive := fun q hq => hwf.wlLive q (List.mem_cons_of_mem p hq)
    rcExact := fun q cq hqp hq hqimm => by
      have hsr : scanRefs st.cells st.nextNodeId roots p (cellChildren cp) q =
          totalRefs st.cells st.nextNodeId roots q := by
        unfold scanRefs totalRefs
        rw [heapRefsTo_split st.cells st.nextNodeId p q hp_lt]
        simp [cellRefsTo, hcp, Nat.add_assoc]
      rw [hsr]
      have ⟨h1, h2⟩ := hwf.rcExact q cq hq hqimm
      exact ⟨fun hm => h1 (List.mem_cons_of_mem p hm),
             fun hnm => h2 (by simp [hqp, hnm])⟩
    bufOwnedLive := hwf.bufOwnedLive
    bufUniqueOwner := hwf.bufUniqueOwner
    pairNonRcSlotsNone := hwf.pairNonRcSlotsNone
  }
  unfold dropIterStep
  rw [hcp]; dsimp only
  have hpush := pushChildren_preserves_dropScanWf st roots wl p (cellChildren cp) hscan0
  rcases h1 : pushChildren st wl (cellChildren cp) with ⟨st1, wl1⟩
  rw [h1] at hpush; dsimp only at hpush ⊢
  rcases hpush with ⟨hwf1, hp1, hlive1, hnext1, _, _, _, _⟩
  have hcp1 : st1.cells p = some cp := hp1.trans hcp
  -- Step 2: freeNodeBuf st1 p (only touches bufs & bufSlab if flatArr with some b)
  have hbuf_step : ∀ (st2 : HeapState), st2 = freeNodeBuf st1 p →
      st2.cells = st1.cells ∧ st2.liveObjects = st1.liveObjects ∧
      st2.nextNodeId = st1.nextNodeId ∧ st2.nextBufId = st1.nextBufId ∧
      st2.nextRank = st1.nextRank ∧ st2.nodeSlab = st1.nodeSlab ∧
      st2.strict = st1.strict ∧ st2.quarantine = st1.quarantine ∧
      (∀ b, st2.nextBufId ≤ b → st2.bufs b = none) ∧
      (∀ bi b, b ∈ st2.bufSlab bi → b < st2.nextBufId) ∧
      (∀ bi b, b ∈ st2.bufSlab bi → st2.bufs b = none) ∧
      (∀ bi, (st2.bufSlab bi).Nodup) ∧
      (∀ bi1 bi2 b, bi1 ≠ bi2 → b ∈ st2.bufSlab bi1 → b ∉ st2.bufSlab bi2) ∧
      (∀ bi, (st2.bufSlab bi).length ≤ bufSlabCapLimit bi) ∧
      (st2.strict = true → (∀ c, st2.nodeSlab c = []) ∧ (∀ bi, st2.bufSlab bi = [])) ∧
      (∀ q cq isRc b cap, q ≠ p → st2.cells q = some cq →
        cq.kind = .flatArr isRc (some b) cap → st2.bufs b = some cap) := by
    intro st2 hst2
    subst hst2
    unfold freeNodeBuf
    rw [hcp1]
    dsimp only
    cases hkind : cp.kind with
    | flatArr isRc ob cap =>
      cases ob with
      | none =>
        dsimp only
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          hwf1.bufBound, hwf1.bufSlabBound, hwf1.bufZeroUaf, hwf1.bufSlabNodup,
          hwf1.bufSlabDisjoint, hwf1.bufSlabCapOk, hwf1.strictSlabsEmpty,
          fun q cq isRc' b' cap' _ hq hk => hwf1.bufOwnedLive q cq isRc' b' cap' hq hk⟩
      | some b =>
        dsimp only
        have hb_live : st1.bufs b = some cap := hwf1.bufOwnedLive p cp isRc b cap hcp1 hkind
        have hb_lt : b < st1.nextBufId :=
          (Nat.lt_or_ge b st1.nextBufId).resolve_right fun hge => by
            have hnone := hwf1.bufBound b hge; rw [hnone] at hb_live; cases hb_live
        have hb_not_slab : ∀ bi, b ∉ st1.bufSlab bi := by
          intro bi hmem; have hnone := hwf1.bufZeroUaf bi b hmem; rw [hnone] at hb_live; cases hb_live
        have hb_other_ne : ∀ q cq isRc' b' cap', q ≠ p → st1.cells q = some cq →
            cq.kind = .flatArr isRc' (some b') cap' → b' ≠ b := by
          intro q cq isRc' b' cap' hqp hq hk heq
          subst heq
          exact hqp (hwf1.bufUniqueOwner q p cq cp isRc' isRc b' cap' cap hq hcp1 hk hkind)
        unfold freeBuf
        dsimp only
        have hbuf_base : ∀ (bs : Nat → List Nat),
            (∀ bi x, x ∈ bs bi → x < st1.nextBufId) →
            (∀ bi x, x ∈ bs bi → mapUpdate st1.bufs b none x = none) →
            (∀ bi, (bs bi).Nodup) →
            (∀ bi1 bi2 x, bi1 ≠ bi2 → x ∈ bs bi1 → x ∉ bs bi2) →
            (∀ bi, (bs bi).length ≤ bufSlabCapLimit bi) →
            (st1.strict = true → (∀ c, st1.nodeSlab c = []) ∧ (∀ bi, bs bi = [])) →
            let st2 := { st1 with bufs := mapUpdate st1.bufs b none, bufSlab := bs }
            st2.cells = st1.cells ∧ st2.liveObjects = st1.liveObjects ∧
            st2.nextNodeId = st1.nextNodeId ∧ st2.nextBufId = st1.nextBufId ∧
            st2.nextRank = st1.nextRank ∧ st2.nodeSlab = st1.nodeSlab ∧
            st2.strict = st1.strict ∧ st2.quarantine = st1.quarantine ∧
            (∀ x, st2.nextBufId ≤ x → st2.bufs x = none) ∧
            (∀ bi x, x ∈ st2.bufSlab bi → x < st2.nextBufId) ∧
            (∀ bi x, x ∈ st2.bufSlab bi → st2.bufs x = none) ∧
            (∀ bi, (st2.bufSlab bi).Nodup) ∧
            (∀ bi1 bi2 x, bi1 ≠ bi2 → x ∈ st2.bufSlab bi1 → x ∉ st2.bufSlab bi2) ∧
            (∀ bi, (st2.bufSlab bi).length ≤ bufSlabCapLimit bi) ∧
            (st2.strict = true → (∀ c, st2.nodeSlab c = []) ∧ (∀ bi, st2.bufSlab bi = [])) ∧
            (∀ q cq isRc' b' cap', q ≠ p → st2.cells q = some cq →
              cq.kind = .flatArr isRc' (some b') cap' → st2.bufs b' = some cap') := by
          intro bs hsb hzu hnd' hdj hcap' hstr'
          dsimp only
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hsb, hzu, hnd', hdj, hcap', hstr', ?_⟩
          · intro x hx
            have hne : x ≠ b := by omega
            rw [mapUpdate_ne _ _ _ _ hne]; exact hwf1.bufBound x hx
          · intro q cq isRc' b' cap' hqp hq hk
            rw [mapUpdate_ne _ _ _ _ (hb_other_ne q cq isRc' b' cap' hqp hq hk)]
            exact hwf1.bufOwnedLive q cq isRc' b' cap' hq hk
        have hbuf_none_pass := hbuf_base st1.bufSlab hwf1.bufSlabBound
          (fun bi x hx => by
            by_cases hxb : x = b
            · subst hxb; exact mapUpdate_same _ _ _
            · rw [mapUpdate_ne _ _ _ _ hxb]; exact hwf1.bufZeroUaf bi x hx)
          hwf1.bufSlabNodup hwf1.bufSlabDisjoint hwf1.bufSlabCapOk hwf1.strictSlabsEmpty
        split
        · rename_i hnotstr
          cases bufSlabIdx cap with
          | none => dsimp only; exact hbuf_none_pass
          | some bi =>
            dsimp only
            split
            · rename_i hlen
              apply hbuf_base (mapUpdate st1.bufSlab bi (b :: st1.bufSlab bi))
              · intro bi' x hx
                by_cases hbi : bi' = bi
                · subst hbi; rw [mapUpdate_same] at hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact hb_lt
                  · exact hwf1.bufSlabBound bi' x hx
                · rw [mapUpdate_ne _ _ _ _ hbi] at hx; exact hwf1.bufSlabBound bi' x hx
              · intro bi' x hx
                by_cases hxb : x = b
                · subst hxb; exact mapUpdate_same _ _ _
                · rw [mapUpdate_ne _ _ _ _ hxb]
                  by_cases hbi : bi' = bi
                  · subst hbi; rw [mapUpdate_same] at hx
                    simp only [List.mem_cons] at hx
                    rcases hx with rfl | hx
                    · exact absurd rfl hxb
                    · exact hwf1.bufZeroUaf bi' x hx
                  · rw [mapUpdate_ne _ _ _ _ hbi] at hx; exact hwf1.bufZeroUaf bi' x hx
              · intro bi'
                by_cases hbi : bi' = bi
                · subst hbi; rw [mapUpdate_same]
                  exact List.nodup_cons.mpr ⟨hb_not_slab bi', hwf1.bufSlabNodup bi'⟩
                · rw [mapUpdate_ne _ _ _ _ hbi]; exact hwf1.bufSlabNodup bi'
              · intro bi1 bi2 x hne hx1 hx2
                by_cases h1 : bi1 = bi
                · subst h1; rw [mapUpdate_same] at hx1; rw [mapUpdate_ne _ _ _ _ (Ne.symm hne)] at hx2
                  simp only [List.mem_cons] at hx1
                  rcases hx1 with rfl | hx1
                  · exact hb_not_slab bi2 hx2
                  · exact hwf1.bufSlabDisjoint bi1 bi2 x hne hx1 hx2
                · rw [mapUpdate_ne _ _ _ _ h1] at hx1
                  by_cases h2 : bi2 = bi
                  · subst h2; rw [mapUpdate_same] at hx2
                    simp only [List.mem_cons] at hx2
                    rcases hx2 with rfl | hx2
                    · exact hb_not_slab bi1 hx1
                    · exact hwf1.bufSlabDisjoint bi1 bi2 x hne hx1 hx2
                  · rw [mapUpdate_ne _ _ _ _ h2] at hx2
                    exact hwf1.bufSlabDisjoint bi1 bi2 x hne hx1 hx2
              · intro bi'
                by_cases hbi : bi' = bi
                · subst hbi; rw [mapUpdate_same]; simp only [List.length_cons]; omega
                · rw [mapUpdate_ne _ _ _ _ hbi]; exact hwf1.bufSlabCapOk bi'
              · intro hstr; rw [hstr] at hnotstr; simp at hnotstr
            · exact hbuf_none_pass
        · exact hbuf_none_pass
    | box _ _ | pair _ _ | strLeaf _ | other _ _ =>
      dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hwf1.bufBound, hwf1.bufSlabBound, hwf1.bufZeroUaf, hwf1.bufSlabNodup,
        hwf1.bufSlabDisjoint, hwf1.bufSlabCapOk, hwf1.strictSlabsEmpty,
        fun q cq isRc' b' cap' _ hq hk => hwf1.bufOwnedLive q cq isRc' b' cap' hq hk⟩
  let st2 := freeNodeBuf st1 p
  have ⟨h2cells, h2live, h2nextN, h2nextB, h2nextR, h2ns, h2str, _,
        h2bb, h2bsb, h2bzu, h2bsnd, h2bsdj, h2bscap, h2bstr, h2bown⟩ := hbuf_step st2 rfl
  -- Step 3: freeNode st2 p
  have hcp2 : st2.cells p = some cp := by rw [h2cells]; exact hcp1
  have hp_lt2 : p < st2.nextNodeId := by rw [h2nextN, hnext1]; exact hp_lt
  have hlive_eq : st2.liveObjects - 1 + 1 = st.liveObjects := by
    have hsub := countLiveCells_update_some_to_none st1.cells st1.nextNodeId p cp (by omega) hcp1
    have h1l := hwf1.liveObjectsExact
    omega
  have hlive_cnt : st2.liveObjects - 1 = countLiveCells (mapUpdate st2.cells p none) st2.nextNodeId := by
    have hsub := countLiveCells_update_some_to_none st1.cells st1.nextNodeId p cp (by omega) hcp1
    rw [h2live, h2cells, h2nextN, hwf1.liveObjectsExact]; omega
  have hp_not_roots1 : p ∉ roots := by
    have h0 := hwf1.pZeroRefs; unfold totalRefs at h0; rw [← countPtr_eq_zero_iff]; omega
  have hp_not_child1 : ∀ q cq, st1.cells q = some cq → p ∉ cellChildren cq := by
    intro q cq hq hmem
    have hq_lt : q < st1.nextNodeId :=
      (Nat.lt_or_ge q st1.nextNodeId).resolve_right fun hge => by
        have hnone := hwf1.nodeBound q hge; rw [hnone] at hq; cases hq
    have hsplit := heapRefsTo_split st1.cells st1.nextNodeId q p hq_lt
    have hpos : 0 < cellRefsTo st1.cells q p := by
      simp only [cellRefsTo, hq]; exact (countPtr_pos_iff _ p).mpr hmem
    have h0 := hwf1.pZeroRefs; unfold totalRefs at h0; omega
  have hp_not_slab2 : ∀ c, p ∉ st2.nodeSlab c := by
    intro c hmem; rw [h2ns] at hmem
    have hnone := hwf1.nodeZeroUaf c p hmem; rw [hnone] at hcp1; cases hcp1
  have hfree_base : ∀ (ns : Nat → List Nat) (quar : List Nat),
      (∀ c q, q ∈ ns c → q < st2.nextNodeId) →
      (∀ c q, q ∈ ns c → mapUpdate st2.cells p none q = none) →
      (∀ c, (ns c).Nodup) →
      (∀ c1 c2 q, c1 ≠ c2 → q ∈ ns c1 → q ∉ ns c2) →
      (∀ c, (ns c).length ≤ nodeSlabCap) →
      (st2.strict = true → (∀ c, ns c = []) ∧ (∀ bi, st2.bufSlab bi = [])) →
      DropWf { st2 with cells := mapUpdate st2.cells p none, liveObjects := st2.liveObjects - 1,
                        nodeSlab := ns, quarantine := quar } roots wl1 := by
    intro ns quar hsb hzu hnd' hdj hcap' hstr'
    constructor <;> try dsimp only
    · intro q hq
      have hne : q ≠ p := by omega
      rw [mapUpdate_ne _ _ _ _ hne, h2cells]; exact hwf1.nodeBound q (by omega)
    · exact hsb
    · exact hzu
    · exact hnd'
    · exact hdj
    · exact hcap'
    · exact h2bb
    · exact h2bsb
    · exact h2bzu
    · exact h2bsnd
    · exact h2bsdj
    · exact h2bscap
    · exact hstr'
    · exact hlive_cnt
    · intro q hq
      have hqp : q ≠ p := fun heq => hp_not_roots1 (heq ▸ hq)
      rw [mapUpdate_ne _ _ _ _ hqp, h2cells]; exact hwf1.rootsLive q hq
    · intro q cq r hq hr
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp, h2cells] at hq
        have hrp : r ≠ p := fun heq => hp_not_child1 q cq hq (heq ▸ hr)
        rw [mapUpdate_ne _ _ _ _ hrp, h2cells]
        exact hwf1.childrenLive q cq r hq hr
    · intro q cq hq
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp, h2cells] at hq
        have ⟨hrank, hchrank⟩ := hwf1.dagRank q cq hq
        refine ⟨by rw [h2nextR]; exact hrank, ?_⟩
        intro r cr hr hrcell
        by_cases hrp : r = p
        · subst hrp; rw [mapUpdate_same] at hrcell; cases hrcell
        · rw [mapUpdate_ne _ _ _ _ hrp, h2cells] at hrcell
          exact hchrank r cr hr hrcell
    · exact hwf1.wlNodup
    · intro q hq
      have hqp : q ≠ p := fun heq => hwf1.pNotInWl (heq ▸ hq)
      rcases hwf1.wlLive q hq with ⟨cq, hcq, hcqimm, hcqrc⟩
      exact ⟨cq, by rw [mapUpdate_ne _ _ _ _ hqp, h2cells]; exact hcq, hcqimm, hcqrc⟩
    · intro q cq hq hqimm
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp, h2cells] at hq
        have htr : totalRefs (mapUpdate st2.cells p none) st2.nextNodeId roots q =
            scanRefs st1.cells st1.nextNodeId roots p [] q := by
          unfold totalRefs scanRefs
          rw [h2cells, h2nextN, heapRefsTo_update_none st1.cells st1.nextNodeId p q (by omega)]
          simp [countPtr]
        rw [htr]
        exact hwf1.rcExact q cq hqp hq hqimm
    · intro q cq isRc b cap hq hk
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp] at hq
        exact h2bown q cq isRc b cap hqp hq hk
    · intro p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
      by_cases hp1 : p1 = p
      · subst hp1; rw [mapUpdate_same] at h1; cases h1
      · by_cases hp2 : p2 = p
        · subst hp2; rw [mapUpdate_same] at h2; cases h2
        · rw [mapUpdate_ne _ _ _ _ hp1, h2cells] at h1
          rw [mapUpdate_ne _ _ _ _ hp2, h2cells] at h2
          exact hwf1.bufUniqueOwner p1 p2 c1 c2 isRc1 isRc2 b cap1 cap2 h1 h2 hk1 hk2
    · intro q cq w0 w1 hq hk
      by_cases hqp : q = p
      · subst hqp; rw [mapUpdate_same] at hq; cases hq
      · rw [mapUpdate_ne _ _ _ _ hqp, h2cells] at hq
        exact hwf1.pairNonRcSlotsNone q cq w0 w1 hq hk
  unfold freeNode
  rw [hcp2]
  unfold freeNodeCls
  dsimp only
  let cls := nodeSlabCls cp.kind
  split
  · rename_i hcond
    refine ⟨?_, hlive_eq⟩
    apply hfree_base (mapUpdate st2.nodeSlab cls (p :: st2.nodeSlab cls)) st2.quarantine
    · intro c q hq
      by_cases hc : c = cls
      · subst hc; rw [mapUpdate_same] at hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hp_lt2
        · rw [h2nextN]; rw [h2ns] at hq; exact hwf1.nodeSlabBound cls q hq
      · rw [mapUpdate_ne _ _ _ _ hc] at hq
        rw [h2nextN]; rw [h2ns] at hq; exact hwf1.nodeSlabBound c q hq
    · intro c q hq
      by_cases hqp : q = p
      · subst hqp; exact mapUpdate_same _ _ _
      · rw [mapUpdate_ne _ _ _ _ hqp, h2cells]
        by_cases hc : c = cls
        · subst hc; rw [mapUpdate_same] at hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact absurd rfl hqp
          · rw [h2ns] at hq; exact hwf1.nodeZeroUaf cls q hq
        · rw [mapUpdate_ne _ _ _ _ hc] at hq; rw [h2ns] at hq; exact hwf1.nodeZeroUaf c q hq
    · intro c
      by_cases hc : c = cls
      · subst hc; rw [mapUpdate_same]
        exact List.nodup_cons.mpr ⟨hp_not_slab2 cls, by rw [h2ns]; exact hwf1.nodeSlabNodup cls⟩
      · rw [mapUpdate_ne _ _ _ _ hc, h2ns]; exact hwf1.nodeSlabNodup c
    · intro c1 c2 q hne h1 h2
      by_cases hc1 : c1 = cls
      · subst hc1; rw [mapUpdate_same] at h1; rw [mapUpdate_ne _ _ _ _ (Ne.symm hne)] at h2
        simp only [List.mem_cons] at h1
        rcases h1 with rfl | h1
        · exact hp_not_slab2 c2 h2
        · rw [h2ns] at h1 h2; exact hwf1.nodeSlabDisjoint cls c2 q hne h1 h2
      · rw [mapUpdate_ne _ _ _ _ hc1] at h1
        by_cases hc2 : c2 = cls
        · subst hc2; rw [mapUpdate_same] at h2
          simp only [List.mem_cons] at h2
          rcases h2 with rfl | h2
          · exact hp_not_slab2 c1 h1
          · rw [h2ns] at h1 h2; exact hwf1.nodeSlabDisjoint c1 cls q hne h1 h2
        · rw [mapUpdate_ne _ _ _ _ hc2] at h2
          rw [h2ns] at h1 h2; exact hwf1.nodeSlabDisjoint c1 c2 q hne h1 h2
    · intro c
      by_cases hc : c = cls
      · subst hc; rw [mapUpdate_same]; simp only [List.length_cons]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        dsimp only [st2, cls] at hcond ⊢
        omega
      · rw [mapUpdate_ne _ _ _ _ hc, h2ns]; exact hwf1.nodeSlabCapOk c
    · intro hstr; rw [hstr] at hcond; simp at hcond
  · split
    · refine ⟨?_, hlive_eq⟩
      apply hfree_base st2.nodeSlab (p :: st2.quarantine)
        (fun c q hq => by rw [h2nextN]; rw [h2ns] at hq; exact hwf1.nodeSlabBound c q hq)
        (fun c q hq => by
          by_cases hqp : q = p
          · subst hqp; exact mapUpdate_same _ _ _
          · rw [mapUpdate_ne _ _ _ _ hqp, h2cells]; rw [h2ns] at hq; exact hwf1.nodeZeroUaf c q hq)
        (fun c => by rw [h2ns]; exact hwf1.nodeSlabNodup c)
        (fun c1 c2 q hne h1 h2 => by rw [h2ns] at h1 h2; exact hwf1.nodeSlabDisjoint c1 c2 q hne h1 h2)
        (fun c => by rw [h2ns]; exact hwf1.nodeSlabCapOk c)
        h2bstr
    · refine ⟨?_, hlive_eq⟩
      apply hfree_base st2.nodeSlab st2.quarantine
        (fun c q hq => by rw [h2nextN]; rw [h2ns] at hq; exact hwf1.nodeSlabBound c q hq)
        (fun c q hq => by
          by_cases hqp : q = p
          · subst hqp; exact mapUpdate_same _ _ _
          · rw [mapUpdate_ne _ _ _ _ hqp, h2cells]; rw [h2ns] at hq; exact hwf1.nodeZeroUaf c q hq)
        (fun c => by rw [h2ns]; exact hwf1.nodeSlabNodup c)
        (fun c1 c2 q hne h1 h2 => by rw [h2ns] at h1 h2; exact hwf1.nodeSlabDisjoint c1 c2 q hne h1 h2)
        (fun c => by rw [h2ns]; exact hwf1.nodeSlabCapOk c)
        h2bstr

/-- Fuel-adequate `dropIterLoop` terminates with an empty worklist, restoring full `SlabWf`
    (zero-UAF, exact refcounts, and exact `liveObjects` conservation). -/
theorem dropIterLoop_preserves_wf (fuel : Nat) (st : HeapState) (roots wl : List Nat)
    (hwf : DropWf st roots wl) (hfuel : st.liveObjects ≤ fuel) :
    SlabWf (dropIterLoop fuel st wl) roots ∧
    (dropIterLoop fuel st wl).liveObjects ≤ st.liveObjects := by
  induction fuel generalizing st wl with
  | zero =>
    cases wl with
    | nil =>
      exact ⟨dropWf_nil_to_slabWf st roots hwf, Nat.le_refl _⟩
    | cons p rest =>
      rcases hwf.wlLive p List.mem_cons_self with ⟨cp, hcp, _, _⟩
      have hp_lt : p < st.nextNodeId :=
        (Nat.lt_or_ge p st.nextNodeId).resolve_right fun hge => by
          have hnone := hwf.nodeBound p hge; rw [hnone] at hcp; cases hcp
      have hsub := countLiveCells_update_some_to_none st.cells st.nextNodeId p cp hp_lt hcp
      have hl := hwf.liveObjectsExact
      omega
  | succ k ih =>
    cases wl with
    | nil =>
      exact ⟨dropWf_nil_to_slabWf st roots hwf, Nat.le_refl _⟩
    | cons p rest =>
      unfold dropIterLoop
      have hstep := dropIterStep_preserves_dropWf st roots rest p hwf
      rcases hs : dropIterStep st p rest with ⟨st', wl'⟩
      rw [hs] at hstep; dsimp only at hstep ⊢
      rcases hstep with ⟨hwf', hlive'⟩
      have ⟨hwf_final, hlive_final⟩ := ih st' wl' hwf' (by omega)
      exact ⟨hwf_final, by omega⟩

/-- End-to-end soundness of `s1_rc_drop_iter`: dropping a uniquely-owned root (`rc = 1`)
    with adequate fuel (`fuel ≥ st.liveObjects`) preserves zero-UAF, exact refcounts,
    and exact `liveObjects` accounting. -/
theorem dropIter_zero_uaf_and_conservation (fuel : Nat) (st : HeapState) (roots : List Nat)
    (rootP : Nat) (c : Cell) (hwf : SlabWf st (rootP :: roots))
    (hp : st.cells rootP = some c) (himm : c.immortal = false) (hrc : c.rc = 1)
    (hfuel : st.liveObjects ≤ fuel) :
    let st' := dropIter fuel (setCellRc st rootP 0) rootP
    SlabWf st' roots ∧
    st'.liveObjects < st.liveObjects ∧
    (∀ p cls, p ∈ roots → p ∉ st'.nodeSlab cls) := by
  have ⟨hdwf, hlive0⟩ := dropRoot_enters_dropWf st roots rootP c hwf hp himm hrc
  unfold dropIter
  have hlive_pos : 1 ≤ st.liveObjects := by
    have hp_lt : rootP < st.nextNodeId :=
      (Nat.lt_or_ge rootP st.nextNodeId).resolve_right fun hge => by
        have hnone := hwf.nodeBound rootP hge; rw [hnone] at hp; cases hp
    have hsub := countLiveCells_update_some_to_none st.cells st.nextNodeId rootP c hp_lt hp
    rw [hwf.liveObjectsExact]; omega
  cases fuel with
  | zero => omega
  | succ k =>
    unfold dropIterLoop
    have hstep := dropIterStep_preserves_dropWf (setCellRc st rootP 0) roots [] rootP hdwf
    rcases hs : dropIterStep (setCellRc st rootP 0) rootP [] with ⟨st1, wl1⟩
    rw [hs] at hstep; dsimp only at hstep ⊢
    rcases hstep with ⟨hdwf1, hlive1⟩
    have ⟨hwf', hlive'⟩ := dropIterLoop_preserves_wf k st1 roots wl1 hdwf1 (by omega)
    refine ⟨hwf', by omega, fun p cls hmem => slabWf_root_not_in_nodeSlab _ roots p cls hwf' hmem⟩

/-! ============================================================================
    Part 4: Frameless `s1_rc_drop_slow` Exact Equivalence to `s1_rc_drop_iter`
    ============================================================================ -/

/-- Result of scanning a `box` node's RC child slots in `s1_rc_drop_slow`. -/
inductive BoxScanResult where
  | zeroDead (st : HeapState)
  | oneDead (st : HeapState) (dead : Nat) (deadIdx : Nat)
  | twoDead (st : HeapState) (d1 : Nat) (k1 : Nat) (d2 : Nat) (k2 : Nat) (remIdx : List Nat)

/-- Exact model of the `box` RC-bitmask scan loop in `s1_rc_drop_slow`. -/
def boxScan (st : HeapState) (slots : List (Option Nat))
    (deadOpt : Option (Nat × Nat)) : List Nat → BoxScanResult
  | [] =>
    match deadOpt with
    | none => .zeroDead st
    | some (d, k) => .oneDead st d k
  | k :: ks =>
    match listGetOpt slots k with
    | none => boxScan st slots deadOpt ks
    | some q =>
      match st.cells q with
      | none => boxScan st slots deadOpt ks
      | some cq =>
        if cq.immortal then boxScan st slots deadOpt ks
        else if cq.rc > 1 then boxScan (setCellRc st q (cq.rc - 1)) slots deadOpt ks
        else
          let st1 := setCellRc st q 0
          match deadOpt with
          | none => boxScan st1 slots (some (q, k)) ks
          | some (d1, k1) => .twoDead st1 d1 k1 q k ks

/-- Single word scan for a `pair` slot (`0` or `1`) in `s1_rc_drop_slow`. -/
def pairWordStep (st : HeapState) (slots : List (Option Nat)) (idx : Nat)
    (isRc : Bool) : HeapState × Option Nat :=
  if isRc then
    match listGetOpt slots idx with
    | some q =>
      match st.cells q with
      | some cq =>
        if cq.immortal then (st, none)
        else if cq.rc > 1 then (setCellRc st q (cq.rc - 1), none)
        else (setCellRc st q 0, some q)
      | none => (st, none)
    | none => (st, none)
  else (st, none)

/-- Exact model of `s1_rc_drop_slow(p)` in `zed/selfhost/stage1_driver/rt_shim.c`:
    includes `ZED_RT_STRICT` / bigint bypass, box 0-dead / 1-dead tail-restart /
    1-dead slab-full `h0->meta` restoration / 2-dead `h0->meta` restoration,
    pair 0-dead / 1-dead tail-restart / 1-dead slab-full (including aliased
    `ws[0] == ws[1]`) / 2-dead fallback, flat non-RC array `buf_slab` recycle,
    and leaf string fast free. -/
def dropSlow : Nat → HeapState → Nat → HeapState
  | 0, st, _ => st
  | fuel + 1, st, p =>
    if st.strict || st.bigintActive then
      dropIter (fuel + 1) st p
    else
      match st.cells p with
      | none => st
      | some c0 =>
        match c0.kind with
        | .box nw rcIdx =>
          match boxScan st c0.slots none rcIdx with
          | .zeroDead st1 =>
            freeNode st1 p
          | .oneDead st1 dead deadIdx =>
            let cls := nodeSlabCls (.box nw rcIdx)
            if 1 ≤ cls && cls < nodeSlabClasses && (st1.nodeSlab cls).length < nodeSlabCap then
              let st2 := freeNodeCls st1 p cls
              dropSlow fuel st2 dead
            else
              let stR := setCellRc st1 dead 1
              let stM := setCellKind stR p (.box nw [deadIdx])
              dropIter (fuel + 1) stM p
          | .twoDead st1 d1 k1 d2 k2 remIdx =>
            let stR1 := setCellRc st1 d1 1
            let stR2 := setCellRc stR1 d2 1
            let stM := setCellKind stR2 p (.box nw (k1 :: k2 :: remIdx))
            dropIter (fuel + 1) stM p
        | .pair w0Rc w1Rc =>
          let (st1, d0) := pairWordStep st c0.slots 0 w0Rc
          let (st2, d1) := pairWordStep st1 c0.slots 1 w1Rc
          match d0, d1 with
          | none, none =>
            freeNode st2 p
          | some dead, none =>
            if (st2.nodeSlab pairSlabCls).length < nodeSlabCap then
              let st3 := freeNodeCls st2 p pairSlabCls
              dropSlow fuel st3 dead
            else
              let stR := setCellRc st2 dead 1
              let isW0 := listGetOpt c0.slots 0 == some dead
              let stM := setCellKind stR p (.pair isW0 (!isW0))
              dropIter (fuel + 1) stM p
          | none, some dead =>
            if (st2.nodeSlab pairSlabCls).length < nodeSlabCap then
              let st3 := freeNodeCls st2 p pairSlabCls
              dropSlow fuel st3 dead
            else
              let stR := setCellRc st2 dead 1
              let isW0 := listGetOpt c0.slots 0 == some dead
              let stM := setCellKind stR p (.pair isW0 (!isW0))
              dropIter (fuel + 1) stM p
          | some dd0, some dd1 =>
            let stR1 := setCellRc st2 dd0 1
            let stR2 := setCellRc stR1 dd1 1
            let stM := setCellKind stR2 p (.pair true true)
            dropIter (fuel + 1) stM p
        | .flatArr false ob cap =>
          let st1 := match ob with
            | some b => freeBuf st b cap
            | none => st
          freeNode st1 p
        | .strLeaf _ =>
          freeNode st p
        | .flatArr true _ _ =>
          dropIter (fuel + 1) st p
        | .other _ _ =>
          dropIter (fuel + 1) st p

theorem dropIterLoop_nil (fuel : Nat) (st : HeapState) :
    dropIterLoop fuel st [] = st := by
  cases fuel <;> rfl

theorem pushChildren_append (xs ys : List Nat) (s : HeapState) (w : List Nat) :
    pushChildren s w (xs ++ ys) =
      let (s', w') := pushChildren s w xs
      pushChildren s' w' ys := by
  induction xs generalizing s w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, pushChildren]
    rcases decChild s w x with ⟨s1, w1⟩
    exact ih s1 w1

theorem setCellRc_cells_same (st : HeapState) (p r : Nat) (c : Cell)
    (hc : st.cells p = some c) :
    (setCellRc st p r).cells p = some { c with rc := r } := by
  unfold setCellRc; rw [hc]; simp [mapUpdate]

theorem setCellRc_cells_ne (st : HeapState) (p q r : Nat) (hne : q ≠ p) :
    (setCellRc st p r).cells q = st.cells q := by
  unfold setCellRc
  cases h : st.cells p with
  | none => rfl
  | some c => simp [mapUpdate, hne]

theorem setCellRc_idempotent_restore (st : HeapState) (d : Nat) (c : Cell)
    (hc : st.cells d = some c) (hrc : c.rc = 0) :
    setCellRc (setCellRc st d 1) d 0 = st := by
  unfold setCellRc
  rw [hc]
  simp only [mapUpdate_same, mapUpdate_overwrite]
  have hceq : ({ c with rc := 0 } : Cell) = c := by
    cases c; simp only [Cell.mk.injEq] at *; exact ⟨hrc.symm, trivial, trivial, trivial, trivial⟩
  rw [hceq, ← hc, mapUpdate_id]

theorem setCellRc_restore_decChild (st : HeapState) (wl : List Nat) (d : Nat) (c : Cell)
    (hc : st.cells d = some c) (himm : c.immortal = false) (hrc : c.rc = 0) :
    decChild (setCellRc st d 1) wl d = (st, d :: wl) := by
  unfold decChild
  rw [setCellRc_cells_same st d 1 c hc]
  simp only [himm, Bool.false_eq_true, ↓reduceIte]
  have hng : ¬ (1 > 1) := by decide
  simp only [hng, ↓reduceIte]
  rw [setCellRc_idempotent_restore st d c hc hrc]

theorem setCellRc_restore2_pushChildren (st : HeapState) (d1 d2 : Nat) (c1 c2 : Cell)
    (rest : List Nat) (hne : d1 ≠ d2)
    (hc1 : st.cells d1 = some c1) (himm1 : c1.immortal = false) (hrc1 : c1.rc = 0)
    (hc2 : st.cells d2 = some c2) (himm2 : c2.immortal = false) (hrc2 : c2.rc = 0) :
    pushChildren (setCellRc (setCellRc st d1 1) d2 1) [] (d1 :: d2 :: rest) =
    pushChildren st [d2, d1] rest := by
  have hcomm : setCellRc (setCellRc st d1 1) d2 1 = setCellRc (setCellRc st d2 1) d1 1 := by
    unfold setCellRc
    rw [hc1, hc2]; dsimp only
    rw [mapUpdate_ne _ _ _ _ (Ne.symm hne), hc2]
    rw [mapUpdate_ne _ _ _ _ hne, hc1]
    dsimp only
    rw [mapUpdate_comm _ _ _ _ _ hne]
  rw [hcomm]
  have hstep1 : pushChildren (setCellRc (setCellRc st d2 1) d1 1) [] (d1 :: d2 :: rest) =
      let (s1, w1) := decChild (setCellRc (setCellRc st d2 1) d1 1) [] d1
      pushChildren s1 w1 (d2 :: rest) := rfl
  rw [hstep1]
  have hc1' : (setCellRc st d2 1).cells d1 = some c1 := by
    rw [setCellRc_cells_ne st d2 d1 1 hne]; exact hc1
  rw [setCellRc_restore_decChild (setCellRc st d2 1) [] d1 c1 hc1' himm1 hrc1]
  dsimp only
  have hstep2 : pushChildren (setCellRc st d2 1) [d1] (d2 :: rest) =
      let (s2, w2) := decChild (setCellRc st d2 1) [d1] d2
      pushChildren s2 w2 rest := rfl
  rw [hstep2, setCellRc_restore_decChild st [d1] d2 c2 hc2 himm2 hrc2]

theorem decChild_setCellKind_comm (st : HeapState) (wl : List Nat) (p q : Nat)
    (newKind : NodeKind) (hne : p ≠ q) :
    decChild (setCellKind st p newKind) wl q =
    let (st1, wl1) := decChild st wl q
    (setCellKind st1 p newKind, wl1) := by
  have hqcell : (setCellKind st p newKind).cells q = st.cells q := by
    unfold setCellKind
    cases st.cells p with
    | none => rfl
    | some cp => simp [mapUpdate, Ne.symm hne]
  have hcomm_rc : ∀ r, setCellRc (setCellKind st p newKind) q r =
      setCellKind (setCellRc st q r) p newKind := by
    intro r
    unfold setCellRc setCellKind
    cases hp : st.cells p with
    | none =>
      dsimp only
      cases hq : st.cells q with
      | none => simp [hp]
      | some cq => simp [mapUpdate, hne, hp]
    | some cp =>
      dsimp only
      rw [mapUpdate_ne _ _ _ _ (Ne.symm hne)]
      cases hq : st.cells q with
      | none => simp [hp]
      | some cq =>
        dsimp only
        rw [mapUpdate_ne _ _ _ _ hne, hp]
        dsimp only
        rw [mapUpdate_comm _ _ _ _ _ hne]
  unfold decChild
  rw [hqcell]
  cases hq : st.cells q with
  | none => rfl
  | some cq =>
    dsimp only
    split
    · rfl
    · split
      · dsimp only; rw [hcomm_rc]
      · dsimp only; rw [hcomm_rc]

theorem pushChildren_setCellKind_comm (st : HeapState) (wl : List Nat) (p : Nat)
    (newKind : NodeKind) (qs : List Nat) (hnot : p ∉ qs) :
    pushChildren (setCellKind st p newKind) wl qs =
    let (st1, wl1) := pushChildren st wl qs
    (setCellKind st1 p newKind, wl1) := by
  induction qs generalizing st wl with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hnot
    rcases hnot with ⟨hne, hnot'⟩
    unfold pushChildren
    rw [decChild_setCellKind_comm st wl p q newKind hne]
    rcases h1 : decChild st wl q with ⟨st1, wl1⟩
    dsimp only
    exact ih st1 wl1 hnot'

theorem pushChildren_preserves_other_cell (st : HeapState) (wl : List Nat) (p : Nat)
    (qs : List Nat) (hnot : p ∉ qs) :
    (pushChildren st wl qs).1.cells p = st.cells p := by
  induction qs generalizing st wl with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hnot
    rcases hnot with ⟨hne, hnot'⟩
    unfold pushChildren
    have hstep : (decChild st wl q).1.cells p = st.cells p := by
      unfold decChild
      cases st.cells q with
      | none => rfl
      | some cq =>
        dsimp only
        split
        · rfl
        · split
          · exact setCellRc_cells_ne st q p _ hne
          · exact setCellRc_cells_ne st q p _ hne
    rcases h1 : decChild st wl q with ⟨st1, wl1⟩
    rw [h1] at hstep; dsimp only at hstep ⊢
    exact (ih st1 wl1 hnot').trans hstep

theorem freeNode_setCellKind_eq (st : HeapState) (p : Nat) (cp : Cell) (newKind : NodeKind)
    (hcp : st.cells p = some cp) (hcls : nodeSlabCls newKind = nodeSlabCls cp.kind) :
    freeNode (setCellKind st p newKind) p = freeNode st p := by
  unfold freeNode setCellKind
  rw [hcp]
  simp only [mapUpdate_same, hcls]
  unfold freeNodeCls
  dsimp only
  rw [mapUpdate_overwrite]

theorem boxScan_cons (st : HeapState) (slots : List (Option Nat))
    (deadOpt : Option (Nat × Nat)) (k : Nat) (ks : List Nat) :
    boxScan st slots deadOpt (k :: ks) =
      match listGetOpt slots k with
      | none => boxScan st slots deadOpt ks
      | some q =>
        match st.cells q with
        | none => boxScan st slots deadOpt ks
        | some cq =>
          if cq.immortal then boxScan st slots deadOpt ks
          else if cq.rc > 1 then boxScan (setCellRc st q (cq.rc - 1)) slots deadOpt ks
          else
            let st1 := setCellRc st q 0
            match deadOpt with
            | none => boxScan st1 slots (some (q, k)) ks
            | some (d1, k1) => .twoDead st1 d1 k1 q k ks := rfl

def optCons (o : Option Nat) (wl : List Nat) : List Nat :=
  match o with
  | none => wl
  | some q => q :: wl

/-- Mapping `boxScan`'s `deadOpt` accumulator to the corresponding iterative worklist. -/
def deadOptWl : Option (Nat × Nat) → List Nat
  | none => []
  | some (d, _) => [d]

/-- Exact equivalence between `boxScan` and `pushChildren` under `DropScanWf`,
    carrying all cell/refcount/distinctness invariants needed by `dropSlow_eq_dropIter`. -/
theorem boxScan_equiv_pushChildren (st : HeapState) (roots : List Nat) (p : Nat)
    (slots : List (Option Nat)) (deadOpt : Option (Nat × Nat)) (ks : List Nat)
    (hwf : DropScanWf st roots (deadOptWl deadOpt) p (boxChildren slots ks))
    (hdead_slot : ∀ d k, deadOpt = some (d, k) → listGetOpt slots k = some d) :
    match boxScan st slots deadOpt ks with
    | .zeroDead st1 =>
      pushChildren st (deadOptWl deadOpt) (boxChildren slots ks) = (st1, []) ∧
      st1.cells p = st.cells p ∧ st1.strict = st.strict
    | .oneDead st1 dead deadIdx =>
      pushChildren st (deadOptWl deadOpt) (boxChildren slots ks) = (st1, [dead]) ∧
      listGetOpt slots deadIdx = some dead ∧
      dead ≠ p ∧
      (∃ cd, st1.cells dead = some cd ∧ cd.immortal = false ∧ cd.rc = 0) ∧
      st1.cells p = st.cells p ∧ st1.strict = st.strict
    | .twoDead st1 d1 k1 d2 k2 remIdx =>
      pushChildren st (deadOptWl deadOpt) (boxChildren slots ks) =
        pushChildren st1 [d2, d1] (boxChildren slots remIdx) ∧
      listGetOpt slots k1 = some d1 ∧
      listGetOpt slots k2 = some d2 ∧
      d1 ≠ d2 ∧ d1 ≠ p ∧ d2 ≠ p ∧
      p ∉ boxChildren slots remIdx ∧
      (∃ c1, st1.cells d1 = some c1 ∧ c1.immortal = false ∧ c1.rc = 0) ∧
      (∃ c2, st1.cells d2 = some c2 ∧ c2.immortal = false ∧ c2.rc = 0) ∧
      st1.cells p = st.cells p ∧ st1.strict = st.strict := by
  induction ks generalizing st deadOpt with
  | nil =>
    cases deadOpt with
    | none =>
      exact ⟨rfl, rfl, rfl⟩
    | some dk =>
      rcases dk with ⟨d, k⟩
      have hslot := hdead_slot d k rfl
      have hd_ne_p : d ≠ p := fun heq => hwf.pNotInWl (by simp [deadOptWl, heq])
      have hd_live := hwf.wlLive d (by simp [deadOptWl])
      exact ⟨rfl, hslot, hd_ne_p, hd_live, rfl, rfl⟩
  | cons k ks ih =>
    have hbc_step : boxChildren slots (k :: ks) =
        match listGetOpt slots k with
        | some q => q :: boxChildren slots ks
        | none => boxChildren slots ks := rfl
    rw [boxScan_cons, hbc_step]
    cases hslot : listGetOpt slots k with
    | none =>
      dsimp only
      have hwf' : DropScanWf st roots (deadOptWl deadOpt) p (boxChildren slots ks) := by
        simpa [boxChildren, hslot] using hwf
      exact ih st deadOpt hwf' hdead_slot
    | some q =>
      dsimp only
      have hwf_cons : DropScanWf st roots (deadOptWl deadOpt) p (q :: boxChildren slots ks) := by
        simpa [boxChildren, hslot] using hwf
      have hdec := decChild_preserves_dropScanWf st roots (deadOptWl deadOpt) p q
        (boxChildren slots ks) hwf_cons
      have hq_live_ne := hwf_cons.remLive q List.mem_cons_self
      cases hcq : st.cells q with
      | none =>
        have hl := hq_live_ne.1
        simp [hcq] at hl
      | some cq =>
        dsimp only
        have hpush_cons : pushChildren st (deadOptWl deadOpt) (q :: boxChildren slots ks) =
            let (st1, wl1) := decChild st (deadOptWl deadOpt) q
            pushChildren st1 wl1 (boxChildren slots ks) := rfl
        by_cases himm : cq.immortal = true
        · simp only [himm, ↓reduceIte]
          have hdec_eq : decChild st (deadOptWl deadOpt) q = (st, deadOptWl deadOpt) := by
            simp [decChild, hcq, himm]
          rw [hdec_eq] at hdec; dsimp only at hdec
          have hih := ih st deadOpt hdec.1 hdead_slot
          cases hres : boxScan st slots deadOpt ks with
          | zeroDead st1 =>
            rw [hres] at hih; dsimp only at hih ⊢
            rw [hpush_cons, hdec_eq]; exact hih
          | oneDead st1 dead deadIdx =>
            rw [hres] at hih; dsimp only at hih ⊢
            rw [hpush_cons, hdec_eq]; exact hih
          | twoDead st1 d1 k1 d2 k2 remIdx =>
            rw [hres] at hih; dsimp only at hih ⊢
            rw [hpush_cons, hdec_eq]; exact hih
        · simp only [himm, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : cq.rc > 1
          · simp only [hgt, ↓reduceIte]
            have hdec_eq : decChild st (deadOptWl deadOpt) q =
                (setCellRc st q (cq.rc - 1), deadOptWl deadOpt) := by
              simp [decChild, hcq, himm, hgt]
            rw [hdec_eq] at hdec; dsimp only at hdec
            have hih := ih (setCellRc st q (cq.rc - 1)) deadOpt hdec.1 hdead_slot
            cases hres : boxScan (setCellRc st q (cq.rc - 1)) slots deadOpt ks with
            | zeroDead st1 =>
              rw [hres] at hih; dsimp only at hih ⊢
              rw [hpush_cons, hdec_eq]; dsimp only
              exact ⟨hih.1, hih.2.1.trans hdec.2.1, hih.2.2.trans hdec.2.2.2.2.2.2.2⟩
            | oneDead st1 dead deadIdx =>
              rw [hres] at hih; dsimp only at hih ⊢
              rw [hpush_cons, hdec_eq]; dsimp only
              exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1,
                     hih.2.2.2.2.1.trans hdec.2.1,
                     hih.2.2.2.2.2.trans hdec.2.2.2.2.2.2.2⟩
            | twoDead st1 d1 k1 d2 k2 remIdx =>
              rw [hres] at hih; dsimp only at hih ⊢
              rw [hpush_cons, hdec_eq]; dsimp only
              exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
                     hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1,
                     hih.2.2.2.2.2.2.2.2.2.1.trans hdec.2.1,
                     hih.2.2.2.2.2.2.2.2.2.2.trans hdec.2.2.2.2.2.2.2⟩
          · simp only [hgt, ↓reduceIte]
            have hdec_eq : decChild st (deadOptWl deadOpt) q =
                (setCellRc st q 0, q :: deadOptWl deadOpt) := by
              simp [decChild, hcq, himm, hgt]
            rw [hdec_eq] at hdec; dsimp only at hdec
            cases deadOpt with
            | none =>
              dsimp only [deadOptWl] at hdec hpush_cons hdec_eq ⊢
              have hwf1 : DropScanWf (setCellRc st q 0) roots (deadOptWl (some (q, k))) p
                  (boxChildren slots ks) := hdec.1
              have hds1 : ∀ d' k', some (q, k) = some (d', k') → listGetOpt slots k' = some d' := by
                intro d' k' heq; cases heq; exact hslot
              have hih := ih (setCellRc st q 0) (some (q, k)) hwf1 hds1
              cases hres : boxScan (setCellRc st q 0) slots (some (q, k)) ks with
              | zeroDead st1 =>
                rw [hres] at hih; dsimp only at hih ⊢
                rw [hpush_cons, hdec_eq]; dsimp only
                exact ⟨hih.1, hih.2.1.trans hdec.2.1, hih.2.2.trans hdec.2.2.2.2.2.2.2⟩
              | oneDead st1 dead deadIdx =>
                rw [hres] at hih; dsimp only at hih ⊢
                rw [hpush_cons, hdec_eq]; dsimp only
                exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1,
                       hih.2.2.2.2.1.trans hdec.2.1,
                       hih.2.2.2.2.2.trans hdec.2.2.2.2.2.2.2⟩
              | twoDead st1 d1 k1 d2 k2 remIdx =>
                rw [hres] at hih; dsimp only at hih ⊢
                rw [hpush_cons, hdec_eq]; dsimp only
                exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
                       hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1,
                       hih.2.2.2.2.2.2.2.2.2.1.trans hdec.2.1,
                       hih.2.2.2.2.2.2.2.2.2.2.trans hdec.2.2.2.2.2.2.2⟩
            | some dk1 =>
              rcases dk1 with ⟨d1, k1⟩
              dsimp only [deadOptWl] at hdec hpush_cons hdec_eq ⊢
              rw [hpush_cons, hdec_eq]; dsimp only
              have hwf1 := hdec.1
              have hnd := List.nodup_cons.mp hwf1.wlNodup
              have hq_ne_d1 : q ≠ d1 := fun heq => hnd.1 (by simp [heq])
              have hd1_ne_p : d1 ≠ p := fun heq => hwf1.pNotInWl (by simp [heq])
              have hq_ne_p : q ≠ p := fun heq => hwf1.pNotInWl (by simp [heq])
              have hp_not_rem : p ∉ boxChildren slots ks := fun hmem =>
                (hwf1.remLive p hmem).2 rfl
              have hc1 := hwf1.wlLive d1 (by simp)
              have hc2 := hwf1.wlLive q (by simp)
              exact ⟨rfl, hdead_slot d1 k1 rfl, hslot, Ne.symm hq_ne_d1, hd1_ne_p, hq_ne_p,
                     hp_not_rem, hc1, hc2, hdec.2.1, hdec.2.2.2.2.2.2.2⟩

/-- Helper relating one `pairWordStep` to `pushChildren` and `DropScanWf`. -/
theorem pairWordStep_rel (st : HeapState) (roots wl : List Nat) (p : Nat)
    (slots : List (Option Nat)) (idx : Nat) (isRc : Bool) (remAfter : List Nat)
    (hwf : DropScanWf st roots wl p
      ((if isRc then match listGetOpt slots idx with | some q => [q] | none => [] else []) ++ remAfter)) :
    let (st1, d) := pairWordStep st slots idx isRc
    let wl1 := optCons d wl
    pushChildren st wl (if isRc then match listGetOpt slots idx with | some q => [q] | none => [] else []) = (st1, wl1) ∧
    DropScanWf st1 roots wl1 p remAfter ∧
    st1.cells p = st.cells p ∧
    (∀ q, d = some q → listGetOpt slots idx = some q ∧ isRc = true) := by
  unfold pairWordStep
  cases isRc with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, optCons]
    exact ⟨rfl, by simpa using hwf, trivial, fun _ h => nomatch h⟩
  | true =>
    simp only [↓reduceIte]
    cases hslot : listGetOpt slots idx with
    | none =>
      simp only [optCons]
      exact ⟨rfl, by simpa [hslot] using hwf, trivial, fun _ h => nomatch h⟩
    | some q =>
      dsimp only
      have hwf_cons : DropScanWf st roots wl p (q :: remAfter) := by
        simpa [hslot] using hwf
      have hdec := decChild_preserves_dropScanWf st roots wl p q remAfter hwf_cons
      cases hcq : st.cells q with
      | none =>
        have hl := (hwf_cons.remLive q List.mem_cons_self).1; simp [hcq] at hl
      | some cq =>
        dsimp only
        split
        · rename_i himm
          have hde : decChild st wl q = (st, wl) := by simp [decChild, hcq, himm]
          rw [hde] at hdec; dsimp only at hdec
          refine ⟨by simp [pushChildren, hde, optCons], hdec.1, rfl, fun _ h => nomatch h⟩
        · rename_i hni
          split
          · rename_i hgt
            have hde : decChild st wl q = (setCellRc st q (cq.rc - 1), wl) := by
              simp [decChild, hcq, hni, hgt]
            rw [hde] at hdec; dsimp only at hdec
            refine ⟨by simp [pushChildren, hde, optCons], hdec.1, hdec.2.1, fun _ h => nomatch h⟩
          · rename_i hngt
            have hde : decChild st wl q = (setCellRc st q 0, q :: wl) := by
              simp [decChild, hcq, hni, hngt]
            rw [hde] at hdec; dsimp only at hdec
            refine ⟨by simp [pushChildren, hde, optCons], hdec.1, hdec.2.1, fun d hd => by cases hd; exact ⟨rfl, trivial⟩⟩

/-- Main Equivalence Theorem: frameless `s1_rc_drop_slow` (including all box/pair
    0-dead, 1-dead tail-restart, 1-dead slab-full `h0->meta` restoration, 2-dead
    `h0->meta` restoration, flat non-RC array `buf_slab` recycle, leaf string fast
    free, and `ZED_RT_STRICT`/bigint bypass paths) is **state-for-state identical**
    to full iterative `s1_rc_drop_iter` for every `fuel : Nat`. -/
theorem dropSlow_eq_dropIter (fuel : Nat) (st : HeapState) (roots : List Nat) (p : Nat)
    (hwf : DropWf st roots [p]) :
    dropSlow fuel st p = dropIter fuel st p := by
  induction fuel generalizing st p with
  | zero => rfl
  | succ k ih =>
    unfold dropSlow
    split
    · rfl
    · rename_i hnotbypass
      rcases hwf.wlLive p List.mem_cons_self with ⟨c0, hc0, hc0imm, hc0rc⟩
      rw [hc0]; dsimp only
      have hp_lt : p < st.nextNodeId :=
        (Nat.lt_or_ge p st.nextNodeId).resolve_right fun hge => by
          have hnone := hwf.nodeBound p hge; rw [hnone] at hc0; cases hc0
      have hp_zero := ((hwf.rcExact p c0 hc0 hc0imm).1 List.mem_cons_self).2
      have hscan0 : DropScanWf st roots [] p (cellChildren c0) := {
        nodeBound := hwf.nodeBound
        nodeSlabBound := hwf.nodeSlabBound
        nodeZeroUaf := hwf.nodeZeroUaf
        nodeSlabNodup := hwf.nodeSlabNodup
        nodeSlabDisjoint := hwf.nodeSlabDisjoint
        nodeSlabCapOk := hwf.nodeSlabCapOk
        bufBound := hwf.bufBound
        bufSlabBound := hwf.bufSlabBound
        bufZeroUaf := hwf.bufZeroUaf
        bufSlabNodup := hwf.bufSlabNodup
        bufSlabDisjoint := hwf.bufSlabDisjoint
        bufSlabCapOk := hwf.bufSlabCapOk
        strictSlabsEmpty := hwf.strictSlabsEmpty
        liveObjectsExact := hwf.liveObjectsExact
        rootsLive := hwf.rootsLive
        childrenLive := hwf.childrenLive
        dagRank := hwf.dagRank
        pLive := ⟨c0, hc0, hc0imm, hc0rc⟩
        pNotInWl := by simp
        pZeroRefs := hp_zero
        remLive := fun r hr => by
          refine ⟨hwf.childrenLive p c0 r hc0 hr, ?_⟩
          intro heq; subst heq
          have ⟨_, hchrank⟩ := hwf.dagRank r c0 hc0
          have hlt := hchrank r c0 hr hc0
          omega
        wlNodup := List.nodup_nil
        wlLive := fun _ hq => nomatch hq
        rcExact := fun q cq hqp hq hqimm => by
          have hsr : scanRefs st.cells st.nextNodeId roots p (cellChildren c0) q =
              totalRefs st.cells st.nextNodeId roots q := by
            unfold scanRefs totalRefs
            rw [heapRefsTo_split st.cells st.nextNodeId p q hp_lt]
            simp [cellRefsTo, hc0, Nat.add_assoc]
          rw [hsr]
          have ⟨_, h2⟩ := hwf.rcExact q cq hq hqimm
          exact ⟨(fun hm => nomatch hm), fun _ => h2 (by simp [hqp])⟩
        bufOwnedLive := hwf.bufOwnedLive
        bufUniqueOwner := hwf.bufUniqueOwner
        pairNonRcSlotsNone := hwf.pairNonRcSlotsNone
      }
      have hstep_wf := dropIterStep_preserves_dropWf st roots [] p hwf
      cases hkind : c0.kind with
      | box nw rcIdx =>
        dsimp only
        have hch_box : cellChildren c0 = boxChildren c0.slots rcIdx := by
          simp [cellChildren, hkind]
        have hscan_box : DropScanWf st roots (deadOptWl none) p (boxChildren c0.slots rcIdx) := by
          simpa [deadOptWl, hch_box] using hscan0
        have hbox := boxScan_equiv_pushChildren st roots p c0.slots none rcIdx hscan_box
          (fun _ _ h => nomatch h)
        cases hres : boxScan st c0.slots none rcIdx with
        | zeroDead st1 =>
          rw [hres] at hbox; dsimp only at hbox ⊢
          rcases hbox with ⟨hpush, hp1, _⟩
          dsimp only [deadOptWl] at hpush
          unfold dropIter dropIterLoop dropIterStep
          rw [hc0]; dsimp only
          rw [hch_box, hpush]; dsimp only
          have hbuf1 : freeNodeBuf st1 p = st1 := by
            unfold freeNodeBuf; rw [hp1.trans hc0]; dsimp only; rw [hkind]
          rw [hbuf1, dropIterLoop_nil]
        | oneDead st1 dead deadIdx =>
          rw [hres] at hbox; dsimp only at hbox ⊢
          rcases hbox with ⟨hpush, hslot, hd_ne_p, ⟨cd, hcd, hcdimm, hcdrc⟩, hp1, _⟩
          dsimp only [deadOptWl] at hpush
          have hiter_step : dropIterStep st p [] = (freeNode st1 p, [dead]) := by
            unfold dropIterStep
            rw [hc0]; dsimp only
            rw [hch_box, hpush]; dsimp only
            have hbuf1 : freeNodeBuf st1 p = st1 := by
              unfold freeNodeBuf; rw [hp1.trans hc0]; dsimp only; rw [hkind]
            rw [hbuf1]
          rw [hiter_step] at hstep_wf; dsimp only at hstep_wf
          split
          · have hfree_eq : freeNode st1 p = freeNodeCls st1 p (nodeSlabCls (.box nw rcIdx)) := by
              unfold freeNode; rw [hp1.trans hc0]; dsimp only; rw [hkind]
            rw [← hfree_eq]
            rw [ih (freeNode st1 p) dead hstep_wf.1]
            unfold dropIter
            have hl : dropIterLoop (k + 1) st [p] =
                let (st', wl') := dropIterStep st p []
                dropIterLoop k st' wl' := rfl
            rw [hl, hiter_step]
          · unfold dropIter
            have hl1 : dropIterLoop (k + 1) st [p] =
                let (st', wl') := dropIterStep st p []
                dropIterLoop k st' wl' := rfl
            have hl2 : dropIterLoop (k + 1) (setCellKind (setCellRc st1 dead 1) p (.box nw [deadIdx])) [p] =
                let (st', wl') := dropIterStep (setCellKind (setCellRc st1 dead 1) p (.box nw [deadIdx])) p []
                dropIterLoop k st' wl' := rfl
            rw [hl1, hl2, hiter_step]; dsimp only
            have hstepM : dropIterStep (setCellKind (setCellRc st1 dead 1) p (.box nw [deadIdx])) p [] =
                (freeNode st1 p, [dead]) := by
              unfold dropIterStep
              have hpR : (setCellRc st1 dead 1).cells p = some c0 := by
                rw [setCellRc_cells_ne st1 dead p 1 (Ne.symm hd_ne_p)]; exact hp1.trans hc0
              have hpM : (setCellKind (setCellRc st1 dead 1) p (.box nw [deadIdx])).cells p =
                  some { c0 with kind := .box nw [deadIdx] } := by
                unfold setCellKind; rw [hpR]; simp [mapUpdate]
              rw [hpM]; dsimp only
              have hchM : cellChildren { c0 with kind := .box nw [deadIdx] } = [dead] := by
                simp [cellChildren, boxChildren, hslot]
              rw [hchM]
              rw [pushChildren_setCellKind_comm (setCellRc st1 dead 1) [] p (.box nw [deadIdx]) [dead]
                (by simp [Ne.symm hd_ne_p])]
              have hpushM : pushChildren (setCellRc st1 dead 1) [] [dead] = (st1, [dead]) := by
                unfold pushChildren
                rw [setCellRc_restore_decChild st1 [] dead cd hcd hcdimm hcdrc]
                rfl
              rw [hpushM]; dsimp only
              have hbufM : freeNodeBuf (setCellKind st1 p (.box nw [deadIdx])) p =
                  setCellKind st1 p (.box nw [deadIdx]) := by
                unfold freeNodeBuf setCellKind; rw [hp1.trans hc0]; simp [mapUpdate]
              rw [hbufM]
              rw [freeNode_setCellKind_eq st1 p c0 (.box nw [deadIdx]) (hp1.trans hc0)
                (by rw [hkind]; exact nodeSlabCls_box_mask_indep nw [deadIdx] rcIdx)]
            rw [hstepM]
        | twoDead st1 d1 k1 d2 k2 remIdx =>
          rw [hres] at hbox; dsimp only at hbox ⊢
          rcases hbox with ⟨hpush, hslot1, hslot2, hd12, hd1p, hd2p, hp_not_rem,
            ⟨c1, hc1, hc1imm, hc1rc⟩, ⟨c2, hc2, hc2imm, hc2rc⟩, hp1, _⟩
          dsimp only [deadOptWl] at hpush
          unfold dropIter
          have hl1 : dropIterLoop (k + 1) st [p] =
              let (st', wl') := dropIterStep st p []
              dropIterLoop k st' wl' := rfl
          have hl2 : dropIterLoop (k + 1)
              (setCellKind (setCellRc (setCellRc st1 d1 1) d2 1) p (.box nw (k1 :: k2 :: remIdx))) [p] =
              let (st', wl') := dropIterStep
                (setCellKind (setCellRc (setCellRc st1 d1 1) d2 1) p (.box nw (k1 :: k2 :: remIdx))) p []
              dropIterLoop k st' wl' := rfl
          rw [hl1, hl2]
          have hstep_eq :
              dropIterStep (setCellKind (setCellRc (setCellRc st1 d1 1) d2 1) p
                (.box nw (k1 :: k2 :: remIdx))) p [] =
              dropIterStep st p [] := by
            let stR2 := setCellRc (setCellRc st1 d1 1) d2 1
            have hpR2 : stR2.cells p = some c0 := by
              dsimp only [stR2]
              rw [setCellRc_cells_ne _ d2 p 1 (Ne.symm hd2p)]
              rw [setCellRc_cells_ne _ d1 p 1 (Ne.symm hd1p)]
              exact hp1.trans hc0
            have hpM : (setCellKind stR2 p (.box nw (k1 :: k2 :: remIdx))).cells p =
                some { c0 with kind := .box nw (k1 :: k2 :: remIdx) } := by
              unfold setCellKind; rw [hpR2]; simp [mapUpdate]
            unfold dropIterStep
            rw [hpM, hc0]; dsimp only
            rw [hch_box]
            have hchM : cellChildren { c0 with kind := .box nw (k1 :: k2 :: remIdx) } =
                d1 :: d2 :: boxChildren c0.slots remIdx := by
              simp [cellChildren, boxChildren, hslot1, hslot2]
            rw [hchM]
            have hp_not_all : p ∉ d1 :: d2 :: boxChildren c0.slots remIdx := by
              simp [Ne.symm hd1p, Ne.symm hd2p, hp_not_rem]
            rw [pushChildren_setCellKind_comm stR2 [] p (.box nw (k1 :: k2 :: remIdx)) _ hp_not_all]
            have hrestore := setCellRc_restore2_pushChildren st1 d1 d2 c1 c2
              (boxChildren c0.slots remIdx) hd12 hc1 hc1imm hc1rc hc2 hc2imm hc2rc
            dsimp only [stR2] at hrestore ⊢
            rw [hrestore, ← hpush]
            rcases hfin : pushChildren st [] (boxChildren c0.slots rcIdx) with ⟨stF, wlF⟩
            dsimp only
            have hpf_cell : stF.cells p = some c0 := by
              have hrem_not : p ∉ boxChildren c0.slots rcIdx := fun hmem =>
                (hscan_box.remLive p hmem).2 rfl
              have heq := pushChildren_preserves_other_cell st [] p (boxChildren c0.slots rcIdx) hrem_not
              rw [hfin] at heq; exact heq.trans hc0
            have hbufM : freeNodeBuf (setCellKind stF p (.box nw (k1 :: k2 :: remIdx))) p =
                setCellKind stF p (.box nw (k1 :: k2 :: remIdx)) := by
              unfold freeNodeBuf setCellKind; rw [hpf_cell]; simp [mapUpdate]
            have hbufF : freeNodeBuf stF p = stF := by
              unfold freeNodeBuf; rw [hpf_cell]; dsimp only; rw [hkind]
            rw [hbufM, hbufF]
            rw [freeNode_setCellKind_eq stF p c0 (.box nw (k1 :: k2 :: remIdx)) hpf_cell
              (by rw [hkind]; exact nodeSlabCls_box_mask_indep nw _ _)]
          rw [hstep_eq]
      | pair w0Rc w1Rc =>
        dsimp only
        have hch_pair : cellChildren c0 = pairChildren c0.slots w0Rc w1Rc := by
          simp [cellChildren, hkind]
        let c0List := if w0Rc then match listGetOpt c0.slots 0 with | some q => [q] | none => [] else []
        let c1List := if w1Rc then match listGetOpt c0.slots 1 with | some q => [q] | none => [] else []
        have hpair_split : pairChildren c0.slots w0Rc w1Rc = c0List ++ c1List := rfl
        have hscan_pair : DropScanWf st roots [] p (c0List ++ c1List) := by
          simpa [hch_pair, hpair_split] using hscan0
        have hrel0 := pairWordStep_rel st roots [] p c0.slots 0 w0Rc c1List hscan_pair
        rcases hs0_eq : pairWordStep st c0.slots 0 w0Rc with ⟨st1, d0⟩
        rw [hs0_eq] at hrel0; dsimp only at hrel0 ⊢
        rcases hrel0 with ⟨hpush0, hscan1, hp1, hd0_slot⟩
        let wl0 := optCons d0 []
        have hscan1' : DropScanWf st1 roots wl0 p (c1List ++ []) := by
          simpa [wl0] using hscan1
        have hrel1 := pairWordStep_rel st1 roots wl0 p c0.slots 1 w1Rc [] hscan1'
        rcases hs1_eq : pairWordStep st1 c0.slots 1 w1Rc with ⟨st2, d1⟩
        rw [hs1_eq] at hrel1; dsimp only at hrel1 ⊢
        rcases hrel1 with ⟨hpush1, hscan2, hp2, hd1_slot⟩
        have hpc2 : st2.cells p = some c0 := hp2.trans (hp1.trans hc0)
        have hpush_full :
            pushChildren st [] (pairChildren c0.slots w0Rc w1Rc) =
            (st2, optCons d1 wl0) := by
          rw [hpair_split, pushChildren_append, hpush0]; exact hpush1
        have hiter_step :
            dropIterStep st p [] =
            (freeNode st2 p, optCons d1 wl0) := by
          unfold dropIterStep
          rw [hc0]; dsimp only
          rw [hch_pair, hpush_full]; dsimp only
          have hbuf2 : freeNodeBuf st2 p = st2 := by
            unfold freeNodeBuf; rw [hpc2]; dsimp only; rw [hkind]
          rw [hbuf2]
        rw [hiter_step] at hstep_wf; dsimp only at hstep_wf
        have hpair_one_dead : ∀ (dead : Nat),
            optCons d1 wl0 = [dead] →
            (listGetOpt c0.slots 0 = some dead ∨ listGetOpt c0.slots 1 = some dead) →
            (if (st2.nodeSlab pairSlabCls).length < nodeSlabCap then
              dropSlow k (freeNodeCls st2 p pairSlabCls) dead
            else
              dropIter (k + 1)
                (setCellKind (setCellRc st2 dead 1) p
                  (.pair (listGetOpt c0.slots 0 == some dead) (!(listGetOpt c0.slots 0 == some dead)))) p) =
            dropIter (k + 1) st p := by
          intro dead hwl_eq hslot_or
          rw [hwl_eq] at hscan2 hiter_step hstep_wf
          have hd_ne_p : dead ≠ p := fun heq => hscan2.pNotInWl (by simp [heq])
          rcases hscan2.wlLive dead List.mem_cons_self with ⟨cd, hcd, hcdimm, hcdrc⟩
          split
          · have hfree_eq : freeNode st2 p = freeNodeCls st2 p pairSlabCls := by
              unfold freeNode; rw [hpc2]; dsimp only; rw [hkind]; rfl
            rw [← hfree_eq]
            rw [ih (freeNode st2 p) dead hstep_wf.1]
            unfold dropIter
            have hl : dropIterLoop (k + 1) st [p] =
                let (st', wl') := dropIterStep st p []
                dropIterLoop k st' wl' := rfl
            rw [hl, hiter_step]
          · unfold dropIter
            let isW0 := listGetOpt c0.slots 0 == some dead
            have hl1 : dropIterLoop (k + 1) st [p] =
                let (st', wl') := dropIterStep st p []
                dropIterLoop k st' wl' := rfl
            have hl2 : dropIterLoop (k + 1) (setCellKind (setCellRc st2 dead 1) p (.pair isW0 (!isW0))) [p] =
                let (st', wl') := dropIterStep (setCellKind (setCellRc st2 dead 1) p (.pair isW0 (!isW0))) p []
                dropIterLoop k st' wl' := rfl
            rw [hl1, hl2, hiter_step]; dsimp only
            have hchM : pairChildren c0.slots isW0 (!isW0) = [dead] := by
              dsimp only [isW0]
              cases hs0 : listGetOpt c0.slots 0 with
              | none =>
                rcases hslot_or with h0 | h1
                · rw [hs0] at h0; cases h0
                · simp [pairChildren, h1]
              | some q0 =>
                by_cases hq0d : q0 = dead
                · subst hq0d; simp [pairChildren, hs0]
                · have hbeq : (some q0 == some dead) = false := by
                    simp [beq_eq_false_iff_ne, hq0d]
                  rcases hslot_or with h0 | h1
                  · rw [hs0] at h0; cases h0; exact absurd rfl hq0d
                  · simp [pairChildren, hbeq, h1]
            have hstepM :
                dropIterStep (setCellKind (setCellRc st2 dead 1) p (.pair isW0 (!isW0))) p [] =
                (freeNode st2 p, [dead]) := by
              unfold dropIterStep
              have hpR : (setCellRc st2 dead 1).cells p = some c0 := by
                rw [setCellRc_cells_ne st2 dead p 1 (Ne.symm hd_ne_p)]; exact hpc2
              have hpM : (setCellKind (setCellRc st2 dead 1) p (.pair isW0 (!isW0))).cells p =
                  some { c0 with kind := .pair isW0 (!isW0) } := by
                unfold setCellKind; rw [hpR]; simp [mapUpdate]
              rw [hpM]; dsimp only
              have hchM' : cellChildren { c0 with kind := .pair isW0 (!isW0) } = [dead] := by
                simp [cellChildren, hchM]
              rw [hchM']
              rw [pushChildren_setCellKind_comm (setCellRc st2 dead 1) [] p (.pair isW0 (!isW0)) [dead]
                (by simp [Ne.symm hd_ne_p])]
              have hpushM : pushChildren (setCellRc st2 dead 1) [] [dead] = (st2, [dead]) := by
                unfold pushChildren
                rw [setCellRc_restore_decChild st2 [] dead cd hcd hcdimm hcdrc]
                rfl
              rw [hpushM]; dsimp only
              have hbufM : freeNodeBuf (setCellKind st2 p (.pair isW0 (!isW0))) p =
                  setCellKind st2 p (.pair isW0 (!isW0)) := by
                unfold freeNodeBuf setCellKind; rw [hpc2]; simp [mapUpdate]
              rw [hbufM]
              rw [freeNode_setCellKind_eq st2 p c0 (.pair isW0 (!isW0)) hpc2
                (by rw [hkind]; exact nodeSlabCls_pair_indep _ _ _ _)]
            rw [hstepM]
        cases d0 with
        | none =>
          cases d1 with
          | none =>
            dsimp only
            unfold dropIter
            have hl : dropIterLoop (k + 1) st [p] =
                let (st', wl') := dropIterStep st p []
                dropIterLoop k st' wl' := rfl
            rw [hl, hiter_step]; simp [wl0, optCons, dropIterLoop_nil]
          | some dead =>
            dsimp only
            exact hpair_one_dead dead (by simp [wl0, optCons]) (Or.inr (hd1_slot dead rfl).1)
        | some dead0 =>
          cases d1 with
          | none =>
            dsimp only
            exact hpair_one_dead dead0 (by simp [wl0, optCons]) (Or.inl (hd0_slot dead0 rfl).1)
          | some dead1 =>
            dsimp only
            have ⟨hs0, _⟩ := hd0_slot dead0 rfl
            have ⟨hs1, _⟩ := hd1_slot dead1 rfl
            have hnd := List.nodup_cons.mp hscan2.wlNodup
            have hd10_ne : dead1 ≠ dead0 := fun heq => hnd.1 (by simp [wl0, optCons, heq])
            have hd0_ne_p : dead0 ≠ p := fun heq => hscan2.pNotInWl (by simp [wl0, optCons, heq])
            have hd1_ne_p : dead1 ≠ p := fun heq => hscan2.pNotInWl (by simp [wl0, optCons, heq])
            rcases hscan2.wlLive dead0 (by simp [wl0, optCons]) with ⟨cd0, hcd0, hcd0imm, hcd0rc⟩
            rcases hscan2.wlLive dead1 (by simp [wl0, optCons]) with ⟨cd1, hcd1, hcd1imm, hcd1rc⟩
            unfold dropIter
            have hl1 : dropIterLoop (k + 1) st [p] =
                let (st', wl') := dropIterStep st p []
                dropIterLoop k st' wl' := rfl
            have hl2 : dropIterLoop (k + 1)
                (setCellKind (setCellRc (setCellRc st2 dead0 1) dead1 1) p (.pair true true)) [p] =
                let (st', wl') := dropIterStep
                  (setCellKind (setCellRc (setCellRc st2 dead0 1) dead1 1) p (.pair true true)) p []
                dropIterLoop k st' wl' := rfl
            rw [hl1, hl2, hiter_step]; dsimp only
            have hstepM :
                dropIterStep (setCellKind (setCellRc (setCellRc st2 dead0 1) dead1 1) p (.pair true true)) p [] =
                (freeNode st2 p, [dead1, dead0]) := by
              let stR2 := setCellRc (setCellRc st2 dead0 1) dead1 1
              have hpR2 : stR2.cells p = some c0 := by
                dsimp only [stR2]
                rw [setCellRc_cells_ne _ dead1 p 1 (Ne.symm hd1_ne_p)]
                rw [setCellRc_cells_ne _ dead0 p 1 (Ne.symm hd0_ne_p)]
                exact hpc2
              unfold dropIterStep
              have hpM : (setCellKind stR2 p (.pair true true)).cells p =
                  some { c0 with kind := .pair true true } := by
                unfold setCellKind; rw [hpR2]; simp [mapUpdate]
              rw [hpM]; dsimp only
              have hchM : cellChildren { c0 with kind := .pair true true } = [dead0, dead1] := by
                simp [cellChildren, pairChildren, hs0, hs1]
              rw [hchM]
              rw [pushChildren_setCellKind_comm stR2 [] p (.pair true true) [dead0, dead1]
                (by simp [Ne.symm hd0_ne_p, Ne.symm hd1_ne_p])]
              have hrestore := setCellRc_restore2_pushChildren st2 dead0 dead1 cd0 cd1 []
                (Ne.symm hd10_ne) hcd0 hcd0imm hcd0rc hcd1 hcd1imm hcd1rc
              dsimp only [stR2] at hrestore ⊢
              rw [hrestore]; simp only [pushChildren]
              have hbufM : freeNodeBuf (setCellKind st2 p (.pair true true)) p =
                  setCellKind st2 p (.pair true true) := by
                unfold freeNodeBuf setCellKind; rw [hpc2]; simp [mapUpdate]
              rw [hbufM]
              rw [freeNode_setCellKind_eq st2 p c0 (.pair true true) hpc2
                (by rw [hkind]; exact nodeSlabCls_pair_indep _ _ _ _)]
            rw [hstepM]; rfl
      | flatArr isRc ob cap =>
        cases isRc with
        | true => rfl
        | false =>
          cases ob with
          | none =>
            dsimp only
            unfold dropIter dropIterLoop dropIterStep
            rw [hc0]; dsimp only
            have hch_fa : cellChildren c0 = [] := by simp [cellChildren, hkind]
            rw [hch_fa]; simp only [pushChildren]
            have hbuf_fa : freeNodeBuf st p = st := by
              unfold freeNodeBuf; rw [hc0]; dsimp only; rw [hkind]
            rw [hbuf_fa, dropIterLoop_nil]
          | some b =>
            dsimp only
            unfold dropIter dropIterLoop dropIterStep
            rw [hc0]; dsimp only
            have hch_fa : cellChildren c0 = [] := by simp [cellChildren, hkind]
            rw [hch_fa]; simp only [pushChildren]
            have hbuf_fa : freeNodeBuf st p = freeBuf st b cap := by
              unfold freeNodeBuf; rw [hc0]; dsimp only; rw [hkind]
            rw [hbuf_fa, dropIterLoop_nil]
      | strLeaf scls =>
        dsimp only
        unfold dropIter dropIterLoop dropIterStep
        rw [hc0]; dsimp only
        have hch_str : cellChildren c0 = [] := by simp [cellChildren, hkind]
        rw [hch_str]; simp only [pushChildren]
        have hbuf_str : freeNodeBuf st p = st := by
          unfold freeNodeBuf; rw [hc0]; dsimp only; rw [hkind]
        rw [hbuf_str, dropIterLoop_nil]
      | other cls cs => rfl

/-- End-to-end soundness of `s1_rc_drop_slow`: dropping a uniquely-owned root (`rc = 1`)
    preserves zero-UAF, exact refcounts, and exact `liveObjects` conservation across
    all frameless single-chain, slab-full fallback, 2-dead fallback, and strict paths. -/
theorem dropSlow_zero_uaf_and_conservation (fuel : Nat) (st : HeapState) (roots : List Nat)
    (rootP : Nat) (c : Cell) (hwf : SlabWf st (rootP :: roots))
    (hp : st.cells rootP = some c) (himm : c.immortal = false) (hrc : c.rc = 1)
    (hfuel : st.liveObjects ≤ fuel) :
    let st' := dropSlow fuel (setCellRc st rootP 0) rootP
    SlabWf st' roots ∧
    st'.liveObjects < st.liveObjects ∧
    (∀ p cls, p ∈ roots → p ∉ st'.nodeSlab cls) := by
  have ⟨hdwf, _⟩ := dropRoot_enters_dropWf st roots rootP c hwf hp himm hrc
  have heq := dropSlow_eq_dropIter fuel (setCellRc st rootP 0) roots rootP hdwf
  dsimp only
  rw [heq]
  exact dropIter_zero_uaf_and_conservation fuel st roots rootP c hwf hp himm hrc hfuel

/-! ============================================================================
    Part 5: Fail-Closed Negative Controls & Kernel-Checked Executable Witnesses
    ============================================================================ -/

/-- Empty initial heap helper for constructing concrete witness states. -/
def emptyHeap (strict : Bool := false) : HeapState := {
  cells := fun _ => none
  bufs := fun _ => none
  nodeSlab := fun _ => []
  bufSlab := fun _ => []
  liveObjects := 0
  nextNodeId := 0
  nextBufId := 0
  nextRank := 0
  strict := strict
  bigintActive := false
  quarantine := []
}

/-- Observable heap equality over node IDs `< nBound`, buffer IDs `< bBound`,
    all 33 node slab classes, and all 8 flat buffer slab buckets. -/
def heapEqOn (nBound bBound : Nat) (s1 s2 : HeapState) : Bool :=
  s1.liveObjects == s2.liveObjects &&
  s1.nextNodeId == s2.nextNodeId &&
  s1.nextBufId == s2.nextBufId &&
  s1.strict == s2.strict &&
  s1.quarantine == s2.quarantine &&
  (List.range nBound).all (fun i => s1.cells i == s2.cells i) &&
  (List.range bBound).all (fun i => s1.bufs i == s2.bufs i) &&
  (List.range nodeSlabClasses).all (fun c => s1.nodeSlab c == s2.nodeSlab c) &&
  (List.range bufSlabClasses).all (fun bi => s1.bufSlab bi == s2.bufSlab bi)

/-! ### Fail-Closed Negative Controls -/

/-- Concrete 3-child box: `p = 0` holds surviving sibling `1` (`rc = 2`) and two
    uniquely-owned dead children `2` (`rc = 1`) and `3` (`rc = 1`). -/
def negTwoDeadHeap : HeapState :=
  let c1 : Cell := { rc := 2, immortal := false, rank := 0, kind := .strLeaf 1, slots := [] }
  let c2 : Cell := { rc := 1, immortal := false, rank := 0, kind := .strLeaf 1, slots := [] }
  let c3 : Cell := { rc := 1, immortal := false, rank := 0, kind := .strLeaf 1, slots := [] }
  let c0 : Cell := { rc := 0, immortal := false, rank := 1,
                     kind := .box 3 [0, 1, 2], slots := [some 1, some 2, some 3] }
  let cells := mapUpdate (mapUpdate (mapUpdate (mapUpdate (fun _ => none) 1 (some c1))
                 2 (some c2)) 3 (some c3)) 0 (some c0)
  { emptyHeap with cells := cells, liveObjects := 4, nextNodeId := 4, nextRank := 2 }

/-- Negative Control 1: Omitting `h0->meta` restoration on the 2-dead fallback
    double-decrements the already-decremented surviving sibling `1` (`rc: 2 -> 1 -> 0`)
    and frees it (use-after-free), whereas `dropSlow` preserves sibling `1` at `rc = 1`. -/
theorem neg_two_dead_without_meta_restore_double_decrements :
    let stAfterScan :=
      match boxScan negTwoDeadHeap [some 1, some 2, some 3] none [0, 1, 2] with
      | .twoDead st1 d1 _ d2 _ _ => setCellRc (setCellRc st1 d1 1) d2 1
      | _ => negTwoDeadHeap
    -- Buggy fallback omits `setCellKind stAfterScan 0 (.box 3 [1, 2])`:
    (dropIter 10 stAfterScan 0).cells 1 = none ∧
    (dropSlow 10 negTwoDeadHeap 0).cells 1 =
      some { rc := 1, immortal := false, rank := 0, kind := .strLeaf 1, slots := [] } := by
  decide

/-- Negative Control 2: Omitting `dead->rc = 1` restoration before delegating to
    `s1_rc_drop_iter` on a 1-dead slab-full fallback leaves `dead` at `rc = 0` while
    `dead ∉ [rootP]`, violating `DropWf.rcExact`. -/
theorem neg_slab_full_without_rc_restore_leaks_child :
    let c1 : Cell := { rc := 0, immortal := false, rank := 0, kind := .strLeaf 1, slots := [] }
    let c0 : Cell := { rc := 0, immortal := false, rank := 1, kind := .box 1 [0], slots := [some 1] }
    let stNoRestore : HeapState :=
      { emptyHeap with
          cells := mapUpdate (mapUpdate (fun _ => none) 1 (some c1)) 0 (some c0)
          liveObjects := 2, nextNodeId := 2, nextRank := 2 }
    ¬ DropWf stNoRestore [] [0] := by
  intro c1 c0 stNoRestore hwf
  have h1 : stNoRestore.cells 1 = some c1 := by decide
  have ⟨_, hge⟩ := (hwf.rcExact 1 c1 h1 rfl).2 (by decide)
  change 1 ≤ 0 at hge
  omega

/-- Negative Control 3: Pushing any node onto `nodeSlab[cls]` when `ZED_RT_STRICT`
    is enabled (`strict = true`) immediately violates `SlabWf.strictSlabsEmpty`. -/
theorem neg_strict_push_violates_strict_invariant :
    let stBad : HeapState :=
      { emptyHeap true with
          nodeSlab := mapUpdate (fun _ => []) 1 [0]
          nextNodeId := 1 }
    ¬ SlabWf stBad [] := by
  intro stBad hwf
  have hnil := (hwf.strictSlabsEmpty rfl).1 1
  have hne : stBad.nodeSlab 1 ≠ [] := by decide
  exact hne hnil

/-- Negative Control 4: Pushing a still-live node `p` onto `nodeSlab[cls]`
    immediately violates `SlabWf.nodeZeroUaf` (use-after-free). -/
theorem neg_push_live_node_violates_zero_uaf :
    let c0 : Cell := { rc := 1, immortal := false, rank := 0, kind := .strLeaf 1, slots := [] }
    let stBad : HeapState :=
      { emptyHeap with
          cells := mapUpdate (fun _ => none) 0 (some c0)
          nodeSlab := mapUpdate (fun _ => []) 1 [0]
          liveObjects := 1, nextNodeId := 1, nextRank := 1 }
    ¬ SlabWf stBad [0] := by
  intro c0 stBad hwf
  have hmem : (0 : Nat) ∈ stBad.nodeSlab 1 := by decide
  have hnone := hwf.nodeZeroUaf 1 0 hmem
  have hsome : stBad.cells 0 = some c0 := by decide
  rw [hsome] at hnone
  cases hnone

/-! ### Kernel-Checked Executable `decide` Witnesses -/

/-- Witness 1: 3-node single-chain box (`0 -> 1 -> 2`) executes frameless tail-restart,
    matches `dropIter` state-for-state, frees all 3 nodes (`liveObjects = 0`), and
    recycles `[2, 1, 0]` into `nodeSlab[1]`. -/
theorem witness_box_single_chain_3node :
    let c2 : Cell := { rc := 1, immortal := false, rank := 0, kind := .box 1 [], slots := [] }
    let c1 : Cell := { rc := 1, immortal := false, rank := 1, kind := .box 1 [0], slots := [some 2] }
    let c0 : Cell := { rc := 0, immortal := false, rank := 2, kind := .box 1 [0], slots := [some 1] }
    let st : HeapState :=
      { emptyHeap with
          cells := mapUpdate (mapUpdate (mapUpdate (fun _ => none) 2 (some c2)) 1 (some c1)) 0 (some c0)
          liveObjects := 3, nextNodeId := 3, nextRank := 3 }
    let sSlow := dropSlow 10 st 0
    let sIter := dropIter 10 st 0
    heapEqOn 4 2 sSlow sIter = true ∧
    sSlow.liveObjects = 0 ∧
    sSlow.nodeSlab 1 = [2, 1, 0] := by
  decide

/-- Witness 2: 2-dead box with surviving sibling (`negTwoDeadHeap`) executes `h0->meta`
    restoration fallback, matches `dropIter` state-for-state, preserves sibling `1`
    at `rc = 1` (`liveObjects = 1`), and recycles `0` (class 3) and `2, 3` (class 1). -/
theorem witness_box_two_dead_with_surviving_sibling :
    let sSlow := dropSlow 10 negTwoDeadHeap 0
    let sIter := dropIter 10 negTwoDeadHeap 0
    heapEqOn 5 2 sSlow sIter = true ∧
    sSlow.liveObjects = 1 ∧
    sSlow.nodeSlab 3 = [0] ∧
    sSlow.nodeSlab 1 = [2, 3] := by
  decide

/-- Witness 3: 1-dead box slab-bypass fallback (`nw = 0` -> `cls = 0`) restores
    `dead->rc = 1` and `h0->meta = [0]`, matching `dropIter` state-for-state. -/
theorem witness_box_one_dead_slab_bypass_fallback :
    let c1 : Cell := { rc := 1, immortal := false, rank := 0, kind := .strLeaf 1, slots := [] }
    let c0 : Cell := { rc := 0, immortal := false, rank := 1, kind := .box 0 [0], slots := [some 1] }
    let st : HeapState :=
      { emptyHeap with
          cells := mapUpdate (mapUpdate (fun _ => none) 1 (some c1)) 0 (some c0)
          liveObjects := 2, nextNodeId := 2, nextRank := 2 }
    let sSlow := dropSlow 10 st 0
    let sIter := dropIter 10 st 0
    heapEqOn 3 2 sSlow sIter = true ∧
    sSlow.liveObjects = 0 ∧
    sSlow.nodeSlab 0 = [] ∧
    sSlow.nodeSlab 1 = [1] := by
  decide

/-- Witness 4: Aliased `pair` (`ws[0] = ws[1] = 1`, child `1` has `rc = 2`):
    `w0` decrements `1` (`2 -> 1`), `w1` kills `1` (`1 -> 0`), and `dropSlow`
    matches `dropIter` state-for-state while recycling `0` to `nodeSlab[pairSlabCls]`. -/
theorem witness_pair_aliased_one_dead :
    let c1 : Cell := { rc := 2, immortal := false, rank := 0, kind := .strLeaf 1, slots := [] }
    let c0 : Cell := { rc := 0, immortal := false, rank := 1,
                       kind := .pair true true, slots := [some 1, some 1] }
    let st : HeapState :=
      { emptyHeap with
          cells := mapUpdate (mapUpdate (fun _ => none) 1 (some c1)) 0 (some c0)
          liveObjects := 2, nextNodeId := 2, nextRank := 2 }
    let sSlow := dropSlow 10 st 0
    let sIter := dropIter 10 st 0
    heapEqOn 3 2 sSlow sIter = true ∧
    sSlow.liveObjects = 0 ∧
    sSlow.nodeSlab pairSlabCls = [0] ∧
    sSlow.nodeSlab 1 = [1] := by
  decide

/-- Witness 5: Flat non-RC array (`cap = 16`, `bufSlabIdx 16 = some 2`) recycles
    its buffer `b = 0` into `bufSlab[2]` and its header `p = 0` into `nodeSlab[arrSlabCls]`,
    matching `dropIter` state-for-state. -/
theorem witness_flat_non_rc_array_buf_slab :
    let c0 : Cell := { rc := 0, immortal := false, rank := 0,
                       kind := .flatArr false (some 0) 16, slots := [] }
    let st : HeapState :=
      { emptyHeap with
          cells := mapUpdate (fun _ => none) 0 (some c0)
          bufs := mapUpdate (fun _ => none) 0 (some 16)
          liveObjects := 1, nextNodeId := 1, nextBufId := 1, nextRank := 1 }
    let sSlow := dropSlow 10 st 0
    let sIter := dropIter 10 st 0
    heapEqOn 2 2 sSlow sIter = true ∧
    sSlow.liveObjects = 0 ∧
    sSlow.bufs 0 = none ∧
    sSlow.bufSlab 2 = [0] ∧
    sSlow.nodeSlab arrSlabCls = [0] := by
  decide

/-- Witness 6: Under `ZED_RT_STRICT = true`, `dropSlow` bypasses all size-class
    slabs, quarantines `[1, 0]`, and matches `dropIter` state-for-state. -/
theorem witness_strict_bypass_and_quarantine :
    let c1 : Cell := { rc := 1, immortal := false, rank := 0, kind := .strLeaf 1, slots := [] }
    let c0 : Cell := { rc := 0, immortal := false, rank := 1, kind := .box 1 [0], slots := [some 1] }
    let st : HeapState :=
      { emptyHeap true with
          cells := mapUpdate (mapUpdate (fun _ => none) 1 (some c1)) 0 (some c0)
          liveObjects := 2, nextNodeId := 2, nextRank := 2 }
    let sSlow := dropSlow 10 st 0
    let sIter := dropIter 10 st 0
    heapEqOn 3 2 sSlow sIter = true ∧
    sSlow.liveObjects = 0 ∧
    sSlow.quarantine = [1, 0] ∧
    (List.range nodeSlabClasses).all (fun c => sSlow.nodeSlab c == []) = true := by
  decide

end ZedVerify.PerceusSlabReuseSound
