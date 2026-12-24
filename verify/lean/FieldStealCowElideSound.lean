/-
  Wave O11 — Formal Zero-Trust Lean 4.36.0 Soundness Proofs:
  Beyond-Perceus #5 Dead-Container Field Stealing (`s1_box_take_field`) &
  Earliest Last-Use Drop Placement (COW Copy & RRB-Tree Demotion Elision)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FieldStealCowElideSound.lean

  Complete zero-trust, zero-import formal proofs (`Init` only; zero `sorry`,
  zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`,
  zero `implemented_by`, zero `partial def`) covering:

    Part 1 — Boxed-Container & RC-Field Value Heap, DAG Acyclicity & Perceus RC Invariants
      - Positive:
          * `wellFormed_no_leaks`
          * `wellFormed_root_is_live`
          * `wellFormed_unique_owner_no_other_refs`
          * `wellFormed_unique_child_of_unique_box`

    Part 2 — `s1_box_take_field` Runtime Semantics: Unique Steal vs. Shared Dup & COW/RRB Elision
      - Positive:
          * `takeField_preserves_wellFormed`
          * `takeField_unique_preserves_field_rc_one`
          * `cowArrSet_preserves_wellFormed`
          * `cowStrAppend_preserves_wellFormed`
          * `takeField_unique_elides_cow_and_rrb_demotion`
          * `takeField_unique_elides_cow_string`
          * `takeField_shared_preserves_box_and_other_readers`
          * `takeField_shared_str_preserves_other_readers`
          * `takeField_multi_field_sequential_steal`

    Part 3 — Cascading Drop, Earliest Last-Use Drop Placement & Dead-Container Steal Equivalence
      - Positive:
          * `dropStep_preserves_rcWithWorklist`
          * `dropLoop_complete_and_wellFormed`
          * `dropSlot_preserves_wellFormed`
          * `earliest_drop_unlocks_field_uniqueness`
          * `field_steal_rewrite_preserves_wellFormed`
          * `field_steal_rewrite_unique_exact_equivalence`
          * `field_steal_rewrite_shared_exact_equivalence`
          * `field_steal_rewrite_exact_equivalence`

    Part 4 — Fail-Closed Negative Controls (Concrete Counterexamples)
      - Negative Controls:
          * `neg_unchecked_steal_on_shared_box_corrupts_reader`
          * `neg_steal_with_subsequent_use_reads_null`
          * `neg_premature_drop_before_last_use_fails`
          * `neg_delayed_drop_without_steal_forces_cow_demotion`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/FieldStealCowElideSound.lean
-/

namespace ZedVerify.FieldStealCowElideSound

/-! ============================================================================
    Part 1: Boxed-Container & RC-Field Value Heap, DAG Acyclicity & RC Invariants
    ============================================================================ -/

/-- Runtime heap cell kind modeling ZedC's boxed structs/pairs (`S1_KIND_BOX`,
    `S1_KIND_BOX_BIG`, `S1_KIND_PAIR`) owning optional RC-counted child pointers,
    alongside RC-counted flat/RRB-tree arrays and UTF-8 strings. -/
inductive CellKind where
  | box (fields : List (Option Nat))
  | array (elems : List Int) (isRrb : Bool)
  | str (bytes : List Nat)
  deriving DecidableEq, Repr

/-- A heap-allocated RC-counted cell with reference count and typed payload. -/
structure Cell where
  rc : Nat
  kind : CellKind
  deriving DecidableEq, Repr

/-- Total map from pointer address to optional live heap cell. -/
abbrev Heap := Nat → Option Cell

/-- Finite root environment mapping local variable / SSA vreg slots to optional
    heap pointers (`none` = uninitialized, scalar, or already moved/dropped). -/
abbrev Env := List (Option Nat)

/-- Machine state for the Beyond-Perceus boxed-container value heap. -/
structure State where
  heap : Heap
  env : Env
  nextId : Nat

/-- Pointwise heap update at address `p`. -/
def heapUpdate (h : Heap) (p : Nat) (v : Option Cell) : Heap :=
  fun q => if q = p then v else h q

/-- Look up slot `x` in an optional-pointer list (`Env` or box `fields`). -/
def slotGet : List (Option Nat) → Nat → Option Nat
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => slotGet xs n

/-- Update slot `x` in an optional-pointer list (`Env` or box `fields`). -/
def slotSet : List (Option Nat) → Nat → Option Nat → List (Option Nat)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: slotSet xs n v

/-- Indicator `1` if `o = some p`, else `0`. -/
def optEq (o : Option Nat) (p : Nat) : Nat :=
  if o = some p then 1 else 0

/-- Number of occurrences of `some p` in a list of optional pointers (`Env` or box `fields`). -/
def countOptPtr : List (Option Nat) → Nat → Nat
  | [], _ => 0
  | o :: xs, p => optEq o p + countOptPtr xs p

/-- Number of root references to pointer `p` in `env`. -/
abbrev rootRefs (env : Env) (p : Nat) : Nat := countOptPtr env p

/-- Number of occurrences of pointer `p` in a raw pointer list (e.g., drop worklist). -/
def countPtr : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, p => (if x = p then 1 else 0) + countPtr xs p

/-- Extract all live child pointers owned by a `CellKind`. -/
def kindChildren : CellKind → List Nat
  | .box fs => fs.filterMap id
  | .array _ _ => []
  | .str _ => []

/-- Number of references to `p` held by cell `q`. -/
def cellRefs (h : Heap) (q p : Nat) : Nat :=
  match h q with
  | none => 0
  | some c => countPtr (kindChildren c.kind) p

/-- Total number of heap references to `p` from all cells `q < limit`. -/
def heapRefs (h : Heap) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p => heapRefs h n p + cellRefs h n p

/-- Reference count of cell `q`, or `0` if unallocated/freed. -/
def cellRc (h : Heap) (q : Nat) : Nat :=
  match h q with
  | none => 0
  | some c => c.rc

/-- Sum of reference counts across all cells `q < limit` (termination measure
    for cascading Perceus drop). -/
def rcSum (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => rcSum h n + cellRc h n

/-- Every allocated cell index is strictly below `nextId`. -/
def HeapBounded (h : Heap) (nextId : Nat) : Prop :=
  ∀ q, nextId ≤ q → h q = none

/-- Acyclic value heap (DAG) invariant: every child pointer points strictly to
    a lower-index cell. -/
def HeapDAG (h : Heap) : Prop :=
  ∀ q c ch, h q = some c → ch ∈ kindChildren c.kind → ch < q

/-- Exact Perceus reference-counting invariant parameterized by a pending-drop
    worklist `W`. -/
def RcWithWorklist (h : Heap) (nextId : Nat) (env : Env) (W : List Nat) : Prop :=
  ∀ p, match h p with
    | none => rootRefs env p = 0 ∧ heapRefs h nextId p = 0 ∧ countPtr W p = 0
    | some c => c.rc = rootRefs env p + heapRefs h nextId p + countPtr W p ∧ c.rc > 0

/-- Exact Perceus reference-counting invariant at quiescent states (`W = []`):
    `rc(p) == rootRefs(p) + heapRefs(p)` for live cells and `0` refs for freed cells. -/
def RcExact (s : State) : Prop :=
  ∀ p, match s.heap p with
    | none => rootRefs s.env p = 0 ∧ heapRefs s.heap s.nextId p = 0
    | some c => c.rc = rootRefs s.env p + heapRefs s.heap s.nextId p ∧ c.rc > 0

/-- Full well-formedness of a Beyond-Perceus boxed-container machine state. -/
structure WellFormed (s : State) : Prop where
  bounded : HeapBounded s.heap s.nextId
  dag : HeapDAG s.heap
  rcExact : RcExact s

/-! ### Foundational Helper Lemmas for `slotGet`, `slotSet`, `countPtr`, `countOptPtr`, and `heapRefs` -/

theorem slotSet_length (xs : List (Option Nat)) (i : Nat) (v : Option Nat) :
    (slotSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [slotSet, ih]

theorem slotGet_slotSet_self (xs : List (Option Nat)) (i : Nat) (v : Option Nat) (hi : i < xs.length) :
    slotGet (slotSet xs i v) i = v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)

theorem slotGet_slotSet_ne (xs : List (Option Nat)) (i j : Nat) (v : Option Nat) (hne : j ≠ i) :
    slotGet (slotSet xs i v) j = slotGet xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k =>
        exact ih m k (fun h => hne (congrArg Nat.succ h))

theorem optEq_le_countOptPtr (xs : List (Option Nat)) (i p : Nat) :
    optEq (slotGet xs i) p ≤ countOptPtr xs p := by
  induction xs generalizing i with
  | nil => simp [slotGet, optEq, countOptPtr]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [slotGet, countOptPtr]
      exact Nat.le_add_right _ _
    | succ k =>
      simp only [slotGet, countOptPtr]
      exact Nat.le_trans (ih k) (Nat.le_add_left _ _)

theorem countOptPtr_slotSet (xs : List (Option Nat)) (i : Nat) (v : Option Nat) (p : Nat)
    (hi : i < xs.length) :
    countOptPtr (slotSet xs i v) p + optEq (slotGet xs i) p = countOptPtr xs p + optEq v p := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [slotSet, slotGet, countOptPtr]
      omega
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih k hk
      simp only [slotSet, slotGet, countOptPtr]
      omega

theorem countPtr_append (xs ys : List Nat) (p : Nat) :
    countPtr (xs ++ ys) p = countPtr xs p + countPtr ys p := by
  induction xs with
  | nil => simp [countPtr]
  | cons x xs ih =>
    simp [countPtr, ih]
    omega

theorem countPtr_filterMap_id (fs : List (Option Nat)) (p : Nat) :
    countPtr (fs.filterMap id) p = countOptPtr fs p := by
  induction fs with
  | nil => rfl
  | cons o xs ih =>
    cases o with
    | none =>
      simp [List.filterMap, countOptPtr, optEq, ih]
    | some x =>
      simp [List.filterMap, countPtr, countOptPtr, optEq, ih]

theorem mem_filterMap_id_slotSet_none {fs : List (Option Nat)} {i ch : Nat}
    (h : ch ∈ (slotSet fs i none).filterMap id) : ch ∈ fs.filterMap id := by
  induction fs generalizing i with
  | nil => simp [slotSet] at h
  | cons o xs ih =>
    cases i with
    | zero =>
      simp only [slotSet, List.filterMap] at h
      cases o with
      | none => simpa [List.filterMap] using h
      | some x =>
        simp only [List.filterMap, id_eq]
        exact List.Mem.tail x h
    | succ k =>
      cases o with
      | none =>
        simp only [slotSet, List.filterMap] at h ⊢
        exact ih h
      | some x =>
        simp only [slotSet, List.filterMap, id_eq] at h ⊢
        cases h with
        | head => exact List.Mem.head _
        | tail _ hmem => exact List.Mem.tail _ (ih hmem)

theorem heapUpdate_self (h : Heap) (p : Nat) (v : Option Cell) :
    heapUpdate h p v p = v := by
  simp [heapUpdate]

theorem heapUpdate_ne (h : Heap) (p q : Nat) (v : Option Cell) (hne : q ≠ p) :
    heapUpdate h p v q = h q := by
  simp [heapUpdate, hne]

theorem cellRefs_le_heapRefs (h : Heap) (limit q p : Nat) (hq : q < limit) :
    cellRefs h q p ≤ heapRefs h limit p := by
  induction limit with
  | zero => omega
  | succ n ih =>
    simp only [heapRefs]
    by_cases hqn : q = n
    · subst hqn; exact Nat.le_add_left _ _
    · have hlt : q < n := by omega
      exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)

theorem heapRefs_eq_zero_imp (h : Heap) (limit p : Nat) (h0 : heapRefs h limit p = 0)
    (q : Nat) (hq : q < limit) : cellRefs h q p = 0 := by
  have hle := cellRefs_le_heapRefs h limit q p hq
  omega

theorem heapRefs_update_of_ge (h : Heap) (limit q p : Nat) (v : Option Cell) (hge : limit ≤ q) :
    heapRefs (heapUpdate h q v) limit p = heapRefs h limit p := by
  induction limit with
  | zero => rfl
  | succ n ih =>
    have hneq : n ≠ q := by omega
    simp only [heapRefs, cellRefs, heapUpdate_ne h q n v hneq]
    rw [ih (by omega)]

theorem heapRefs_update_of_lt (h : Heap) (limit q p : Nat) (v : Option Cell) (hq : q < limit) :
    heapRefs (heapUpdate h q v) limit p + cellRefs h q p =
      heapRefs h limit p + cellRefs (heapUpdate h q v) q p := by
  induction limit with
  | zero => omega
  | succ n ih =>
    by_cases hqn : q = n
    · subst hqn
      simp only [heapRefs]
      rw [heapRefs_update_of_ge h q q p v (Nat.le_refl q)]
      omega
    · have hlt : q < n := by omega
      have hrec := ih hlt
      have hneq : n ≠ q := fun h => hqn h.symm
      simp only [heapRefs]
      have hcell : cellRefs (heapUpdate h q v) n p = cellRefs h n p := by
        simp [cellRefs, heapUpdate_ne h q n v hneq]
      rw [hcell]
      omega

theorem rcSum_update_of_ge (h : Heap) (limit q : Nat) (v : Option Cell) (hge : limit ≤ q) :
    rcSum (heapUpdate h q v) limit = rcSum h limit := by
  induction limit with
  | zero => rfl
  | succ n ih =>
    have hneq : n ≠ q := by omega
    simp only [rcSum, cellRc, heapUpdate_ne h q n v hneq]
    rw [ih (by omega)]

theorem rcSum_update_of_lt (h : Heap) (limit q : Nat) (v : Option Cell) (hq : q < limit) :
    rcSum (heapUpdate h q v) limit + cellRc h q =
      rcSum h limit + cellRc (heapUpdate h q v) q := by
  induction limit with
  | zero => omega
  | succ n ih =>
    by_cases hqn : q = n
    · subst hqn
      simp only [rcSum]
      rw [rcSum_update_of_ge h q q v (Nat.le_refl q)]
      omega
    · have hlt : q < n := by omega
      have hrec := ih hlt
      have hneq : n ≠ q := fun h => hqn h.symm
      simp only [rcSum]
      have hcell : cellRc (heapUpdate h q v) n = cellRc h n := by
        simp [cellRc, heapUpdate_ne h q n v hneq]
      rw [hcell]
      omega

theorem rcExact_iff_rcWithWorklist_nil (s : State) :
    RcExact s ↔ RcWithWorklist s.heap s.nextId s.env [] := by
  constructor
  · intro h p
    specialize h p
    cases hp : s.heap p with
    | none =>
      rw [hp] at h
      exact ⟨h.1, h.2, rfl⟩
    | some c =>
      rw [hp] at h
      dsimp only at h
      exact ⟨by simp [countPtr, h.1], h.2⟩
  · intro h p
    specialize h p
    cases hp : s.heap p with
    | none =>
      rw [hp] at h
      exact ⟨h.1, h.2.1⟩
    | some c =>
      rw [hp] at h
      dsimp only at h
      simp [countPtr] at h
      exact h

theorem heapBounded_lt_of_some {h : Heap} {nextId q : Nat} {c : Cell}
    (hb : HeapBounded h nextId) (hq : h q = some c) : q < nextId := by
  cases Nat.lt_or_ge q nextId with
  | inl hlt => exact hlt
  | inr hge =>
    have hnone := hb q hge
    rw [hq] at hnone
    cases hnone

theorem countPtr_pos_imp_mem {xs : List Nat} {p : Nat} (h : 0 < countPtr xs p) : p ∈ xs := by
  induction xs with
  | nil => simp [countPtr] at h
  | cons x xs ih =>
    simp only [countPtr] at h
    by_cases hxp : x = p
    · subst hxp; exact List.Mem.head _
    · simp [hxp] at h
      exact List.Mem.tail _ (ih h)

/-! ### Part 1 Main Theorems -/

/-- **Theorem 1a (Positive Soundness — Zero Leaks)**:
    In any well-formed state, every live cell has strictly positive total
    references (`rootRefs + heapRefs > 0`). No unreferenced leaked cell can
    exist in the heap. -/
theorem wellFormed_no_leaks (s : State) (hwf : WellFormed s) (p : Nat) (c : Cell)
    (hp : s.heap p = some c) :
    0 < rootRefs s.env p + heapRefs s.heap s.nextId p := by
  have hrc := hwf.rcExact p
  rw [hp] at hrc
  dsimp only at hrc
  omega

/--
info: 'ZedVerify.FieldStealCowElideSound.wellFormed_no_leaks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.wellFormed_no_leaks

/-- **Theorem 1b (Positive Soundness — Zero Dangling Root Pointers)**:
    In any well-formed state, every non-null root pointer in `env` points to a
    live heap cell with `rc ≥ 1`. -/
theorem wellFormed_root_is_live (s : State) (hwf : WellFormed s) (slot p : Nat)
    (hget : slotGet s.env slot = some p) :
    ∃ c, s.heap p = some c ∧ c.rc ≥ 1 := by
  have hle := optEq_le_countOptPtr s.env slot p
  rw [hget] at hle
  simp [optEq] at hle
  have hrc := hwf.rcExact p
  dsimp only [rootRefs] at hrc
  cases hp : s.heap p with
  | none =>
    rw [hp] at hrc
    dsimp only at hrc
    omega
  | some c =>
    rw [hp] at hrc
    dsimp only at hrc
    exact ⟨c, rfl, hrc.2⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.wellFormed_root_is_live' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.wellFormed_root_is_live

/-- **Theorem 1c (Positive Soundness — Unique Owner Exclusivity)**:
    If a live cell `bp` has `rc == 1` and is held in root slot `boxSlot`, then
    no other root slot and no heap cell anywhere in the machine holds a
    reference to `bp`. -/
theorem wellFormed_unique_owner_no_other_refs (s : State) (hwf : WellFormed s)
    (boxSlot bp : Nat) (b : Cell)
    (hslot : boxSlot < s.env.length)
    (hget : slotGet s.env boxSlot = some bp)
    (hbp : s.heap bp = some b)
    (huniq : b.rc = 1) :
    rootRefs (slotSet s.env boxSlot none) bp = 0 ∧
    heapRefs s.heap s.nextId bp = 0 ∧
    (∀ otherSlot, otherSlot ≠ boxSlot → slotGet s.env otherSlot ≠ some bp) := by
  have hrc := hwf.rcExact bp
  rw [hbp] at hrc
  dsimp only at hrc
  rw [huniq] at hrc
  have hroot := countOptPtr_slotSet s.env boxSlot none bp hslot
  rw [hget] at hroot
  simp [optEq] at hroot
  dsimp only [rootRefs] at hrc ⊢
  have hroot0 : countOptPtr (slotSet s.env boxSlot none) bp = 0 := by omega
  have hheap0 : heapRefs s.heap s.nextId bp = 0 := by omega
  refine ⟨hroot0, hheap0, ?_⟩
  intro otherSlot hne heq
  have hget' : slotGet (slotSet s.env boxSlot none) otherSlot = some bp := by
    rw [slotGet_slotSet_ne s.env boxSlot otherSlot none hne]
    exact heq
  have hle := optEq_le_countOptPtr (slotSet s.env boxSlot none) otherSlot bp
  rw [hget'] at hle
  simp [optEq] at hle
  omega

/--
info: 'ZedVerify.FieldStealCowElideSound.wellFormed_unique_owner_no_other_refs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.wellFormed_unique_owner_no_other_refs

/-- **Theorem 1d (Positive Soundness — Unique Child Exclusivity)**:
    If a boxed struct `bp` holds RC field pointer `fp` at slot `fpos`, and `fp`
    has `rc == 1`, then `bp` at `fpos` is the SOLE reference to `fp` in the
    entire machine: zero root references, zero other heap-cell references, and
    zero duplicate occurrences of `fp` in other fields of `bp`. -/
theorem wellFormed_unique_child_of_unique_box (s : State) (hwf : WellFormed s)
    (bp fpos fp : Nat) (b fc : Cell) (fs : List (Option Nat))
    (hbp : s.heap bp = some b)
    (hkind : b.kind = .box fs)
    (hfpos : fpos < fs.length)
    (hfield : slotGet fs fpos = some fp)
    (hfp : s.heap fp = some fc)
    (hfuniq : fc.rc = 1) :
    rootRefs s.env fp = 0 ∧
    countOptPtr (slotSet fs fpos none) fp = 0 ∧
    (∀ q, q < s.nextId → q ≠ bp → cellRefs s.heap q fp = 0) := by
  have hbplt : bp < s.nextId := heapBounded_lt_of_some hwf.bounded hbp
  have hrc := hwf.rcExact fp
  rw [hfp] at hrc
  dsimp only at hrc
  rw [hfuniq] at hrc
  have hcell_bp : cellRefs s.heap bp fp = countOptPtr fs fp := by
    simp [cellRefs, hbp, hkind, kindChildren, countPtr_filterMap_id]
  have hopt_le : 1 ≤ countOptPtr fs fp := by
    have := optEq_le_countOptPtr fs fpos fp
    rw [hfield] at this
    simpa [optEq] using this
  have hcell_le := cellRefs_le_heapRefs s.heap s.nextId bp fp hbplt
  rw [hcell_bp] at hcell_le
  have hroot0 : rootRefs s.env fp = 0 := by omega
  have hcnt1 : countOptPtr fs fp = 1 := by omega
  have hset := countOptPtr_slotSet fs fpos none fp hfpos
  rw [hfield] at hset
  simp [optEq] at hset
  have hset0 : countOptPtr (slotSet fs fpos none) fp = 0 := by omega
  refine ⟨hroot0, hset0, ?_⟩
  intro q hqlt hqne
  have hupd := heapRefs_update_of_lt s.heap s.nextId bp fp none hbplt
  have hcell_none : cellRefs (heapUpdate s.heap bp none) bp fp = 0 := by
    simp [cellRefs, heapUpdate_self]
  rw [hcell_bp, hcell_none] at hupd
  have hrem0 : heapRefs (heapUpdate s.heap bp none) s.nextId fp = 0 := by omega
  have hq0 := heapRefs_eq_zero_imp (heapUpdate s.heap bp none) s.nextId fp hrem0 q hqlt
  simpa [cellRefs, heapUpdate_ne s.heap bp q none hqne] using hq0

/--
info: 'ZedVerify.FieldStealCowElideSound.wellFormed_unique_child_of_unique_box' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.wellFormed_unique_child_of_unique_box


/-! ============================================================================
    Part 2: `s1_box_take_field` Operational Semantics, Unique Steal vs. Shared
    Dup & COW Copy / RRB-Tree Demotion Elision
    ============================================================================ -/

/-- Exact runtime semantics of ZedC's `s1_box_take_field(box_ptr, fpos)`
    (`zed/selfhost/stage1_driver/rt_shim.c:975-1008`):
    - Requires `dstSlot` to be an empty target register (`slotGet env dstSlot = none`)
      distinct from `boxSlot` (`dstSlot ≠ boxSlot`), and `fpos` to hold an RC child
      pointer `some fp` inside boxed container `bp`.
    - **Unique dying container (`b.rc == 1`)**: zeroes `fields[fpos] := none` in `bp`
      and transfers ownership directly into `dstSlot` with **ZERO RC bump** on `fp`.
    - **Shared container (`b.rc > 1`)**: leaves `bp`'s fields strictly untouched,
      increments `fc.rc` by `1` (`s1_rc_dup`), and binds `dstSlot` to `some fp`. -/
def takeField (s : State) (boxSlot dstSlot fpos : Nat) : Option State :=
  if boxSlot < s.env.length ∧ dstSlot < s.env.length ∧ dstSlot ≠ boxSlot ∧
     slotGet s.env dstSlot = none then
    match slotGet s.env boxSlot with
    | none => none
    | some bp =>
      match s.heap bp with
      | some { rc := brc, kind := .box fs } =>
        if fpos < fs.length then
          match slotGet fs fpos with
          | some fp =>
            match s.heap fp with
            | some fc =>
              if brc == 1 then
                let b' : Cell := { rc := 1, kind := .box (slotSet fs fpos none) }
                some {
                  heap := heapUpdate s.heap bp (some b')
                  env := slotSet s.env dstSlot (some fp)
                  nextId := s.nextId
                }
              else
                let fc' : Cell := { rc := fc.rc + 1, kind := fc.kind }
                some {
                  heap := heapUpdate s.heap fp (some fc')
                  env := slotSet s.env dstSlot (some fp)
                  nextId := s.nextId
                }
            | none => none
          | none => none
        else none
      | _ => none
  else none

/-- Exact runtime semantics of COW array update `arr.set(idx, val)`:
    - **Unique (`rc == 1`)**: mutates `elems` in-place at `ap`, preserving `isRrb`
      (flat arrays stay flat: zero COW copy, zero allocation, zero RRB-tree demotion!).
    - **Shared (`rc > 1`)**: decrements `ap.rc` by `1`, leaves `ap`'s original `elems`
      completely untouched for all other readers, and allocates a fresh copy at
      `nextId` with `rc = 1` and `isRrb = true` (COW copy / RRB-tree demotion). -/
def cowArrSet (s : State) (arrSlot idx : Nat) (val : Int) : Option State :=
  if arrSlot < s.env.length then
    match slotGet s.env arrSlot with
    | none => none
    | some ap =>
      match s.heap ap with
      | some { rc := arc, kind := .array elems isRrb } =>
        if idx < elems.length then
          if arc == 1 then
            let c' : Cell := { rc := 1, kind := .array (elems.set idx val) isRrb }
            some {
              heap := heapUpdate s.heap ap (some c')
              env := s.env
              nextId := s.nextId
            }
          else
            let old' : Cell := { rc := arc - 1, kind := .array elems isRrb }
            let fresh : Cell := { rc := 1, kind := .array (elems.set idx val) true }
            let h1 := heapUpdate s.heap ap (some old')
            let h2 := heapUpdate h1 s.nextId (some fresh)
            some {
              heap := h2
              env := slotSet s.env arrSlot (some s.nextId)
              nextId := s.nextId + 1
            }
        else none
      | _ => none
  else none

/-- Exact runtime semantics of COW string append `str ++ suffix`:
    - **Unique (`rc == 1`)**: appends `suffix` in-place at `sp` (zero COW copy,
      zero allocation).
    - **Shared (`rc > 1`)**: decrements `sp.rc` by `1`, leaves `sp`'s original
      bytes untouched for all other readers, and allocates a fresh copy at `nextId`. -/
def cowStrAppend (s : State) (strSlot : Nat) (suffix : List Nat) : Option State :=
  if strSlot < s.env.length then
    match slotGet s.env strSlot with
    | none => none
    | some sp =>
      match s.heap sp with
      | some { rc := src, kind := .str bs } =>
        if src == 1 then
          let c' : Cell := { rc := 1, kind := .str (bs ++ suffix) }
          some {
            heap := heapUpdate s.heap sp (some c')
            env := s.env
            nextId := s.nextId
          }
        else
          let old' : Cell := { rc := src - 1, kind := .str bs }
          let fresh : Cell := { rc := 1, kind := .str (bs ++ suffix) }
          let h1 := heapUpdate s.heap sp (some old')
          let h2 := heapUpdate h1 s.nextId (some fresh)
          some {
            heap := h2
            env := slotSet s.env strSlot (some s.nextId)
            nextId := s.nextId + 1
          }
      | _ => none
  else none

/-- Read the array elements observable through a box slot `boxSlot` at field `fpos`. -/
def readBoxArrayField (s : State) (boxSlot fpos : Nat) : Option (List Int) :=
  match slotGet s.env boxSlot with
  | none => none
  | some bp =>
    match s.heap bp with
    | some { kind := .box fs, .. } =>
      match slotGet fs fpos with
      | some fp =>
        match s.heap fp with
        | some { kind := .array elems _, .. } => some elems
        | _ => none
      | none => none
    | _ => none

/-- Read the string bytes observable through a box slot `boxSlot` at field `fpos`. -/
def readBoxStrField (s : State) (boxSlot fpos : Nat) : Option (List Nat) :=
  match slotGet s.env boxSlot with
  | none => none
  | some bp =>
    match s.heap bp with
    | some { kind := .box fs, .. } =>
      match slotGet fs fpos with
      | some fp =>
        match s.heap fp with
        | some { kind := .str bs, .. } => some bs
        | _ => none
      | none => none
    | _ => none

/-- **Theorem 2a (Positive Soundness — `s1_box_take_field` Preserves Full Well-Formedness)**:
    For BOTH unique (`b.rc == 1`) and shared (`b.rc > 1`) containers,
    `takeField` preserves `HeapBounded`, `HeapDAG`, and exact Perceus `RcExact`
    for every pointer in the heap. -/
theorem takeField_preserves_wellFormed (s s' : State) (boxSlot dstSlot fpos : Nat)
    (hwf : WellFormed s)
    (hstep : takeField s boxSlot dstSlot fpos = some s') :
    WellFormed s' := by
  unfold takeField at hstep
  split at hstep
  · rename_i hcond
    rcases hcond with ⟨_, hdst_lt, _, hdst_none⟩
    cases hbox_get : slotGet s.env boxSlot with
    | none => rw [hbox_get] at hstep; cases hstep
    | some bp =>
      rw [hbox_get] at hstep; dsimp only at hstep
      cases hbp : s.heap bp with
      | none => rw [hbp] at hstep; cases hstep
      | some b =>
        rw [hbp] at hstep
        cases b with
        | mk brc bkind =>
          cases bkind with
          | array _ _ => cases hstep
          | str _ => cases hstep
          | box fs =>
            dsimp only at hstep
            split at hstep
            · rename_i hfpos
              cases hfi : slotGet fs fpos with
              | none => rw [hfi] at hstep; cases hstep
              | some fp =>
                rw [hfi] at hstep; dsimp only at hstep
                cases hfp : s.heap fp with
                | none => rw [hfp] at hstep; cases hstep
                | some fc =>
                  rw [hfp] at hstep; dsimp only at hstep
                  have hbplt : bp < s.nextId := heapBounded_lt_of_some hwf.bounded hbp
                  have hfplt : fp < s.nextId := heapBounded_lt_of_some hwf.bounded hfp
                  have hfp_ne_bp : fp ≠ bp := by
                    have hpos : 0 < countPtr (fs.filterMap id) fp := by
                      rw [countPtr_filterMap_id]
                      have hle := optEq_le_countOptPtr fs fpos fp
                      rw [hfi] at hle
                      simp [optEq] at hle
                      omega
                    have hlt := hwf.dag bp { rc := brc, kind := .box fs } fp hbp (countPtr_pos_imp_mem hpos)
                    omega
                  split at hstep
                  · -- Unique branch: brc == 1
                    rename_i hbrc1
                    have hbrc_eq : brc = 1 := by simpa using hbrc1
                    cases hstep
                    constructor
                    · intro q hq; dsimp only at hq ⊢
                      have hne : q ≠ bp := by omega
                      rw [heapUpdate_ne s.heap bp q _ hne]
                      exact hwf.bounded q hq
                    · intro q c ch hq hch; dsimp only at hq ⊢
                      by_cases hqbp : q = bp
                      · subst hqbp
                        rw [heapUpdate_self] at hq
                        cases hq
                        have hch' : ch ∈ kindChildren (CellKind.box fs) :=
                          mem_filterMap_id_slotSet_none hch
                        exact hwf.dag q { rc := brc, kind := .box fs } ch hbp hch'
                      · rw [heapUpdate_ne s.heap bp q _ hqbp] at hq
                        exact hwf.dag q c ch hq hch
                    · intro p; dsimp only [rootRefs] at *
                      have hroot := countOptPtr_slotSet s.env dstSlot (some fp) p hdst_lt
                      rw [hdst_none] at hroot
                      simp only [optEq, reduceCtorEq, ↓reduceIte] at hroot
                      have hheap := heapRefs_update_of_lt s.heap s.nextId bp p
                        (some { rc := 1, kind := .box (slotSet fs fpos none) }) hbplt
                      have hcell_old : cellRefs s.heap bp p = countOptPtr fs p := by
                        simp [cellRefs, hbp, kindChildren, countPtr_filterMap_id]
                      have hcell_new :
                          cellRefs (heapUpdate s.heap bp (some { rc := 1, kind := .box (slotSet fs fpos none) })) bp p =
                            countOptPtr (slotSet fs fpos none) p := by
                        simp [cellRefs, heapUpdate_self, kindChildren, countPtr_filterMap_id]
                      have hcnt := countOptPtr_slotSet fs fpos none p hfpos
                      rw [hfi] at hcnt
                      simp only [optEq, reduceCtorEq, ↓reduceIte] at hcnt
                      have hrc_p := hwf.rcExact p
                      dsimp only [rootRefs] at hrc_p ⊢
                      by_cases hpbp : p = bp
                      · subst hpbp
                        rw [heapUpdate_self]
                        rw [hbp] at hrc_p; dsimp only at hrc_p; rw [hbrc_eq] at hrc_p
                        have hne_pf : (some fp = some p) ↔ False := by simp [hfp_ne_bp]
                        simp only [hne_pf, ↓reduceIte] at hroot hcnt
                        rw [hcell_old, hcell_new] at hheap
                        dsimp only
                        exact ⟨by omega, by omega⟩
                      · rw [heapUpdate_ne s.heap bp p _ hpbp]
                        rw [hcell_old, hcell_new] at hheap
                        cases hp_eq : s.heap p with
                        | none =>
                          rw [hp_eq] at hrc_p; dsimp only at hrc_p
                          have hpf_ne : p ≠ fp := by
                            intro heq; subst heq; rw [hfp] at hp_eq; cases hp_eq
                          have hne_pf : (some fp = some p) ↔ False := by simp [Ne.symm hpf_ne]
                          simp only [hne_pf, ↓reduceIte] at hroot hcnt
                          exact ⟨by omega, by omega⟩
                        | some cp =>
                          rw [hp_eq] at hrc_p; dsimp only at hrc_p
                          by_cases hpf : fp = p
                          · subst hpf
                            simp only [↓reduceIte] at hroot hcnt
                            exact ⟨by omega, hrc_p.2⟩
                          · have hne_pf : (some fp = some p) ↔ False := by simp [hpf]
                            simp only [hne_pf, ↓reduceIte] at hroot hcnt
                            exact ⟨by omega, hrc_p.2⟩
                  · -- Shared branch: brc ≠ 1
                    cases hstep
                    constructor
                    · intro q hq; dsimp only at hq ⊢
                      have hne : q ≠ fp := by omega
                      rw [heapUpdate_ne s.heap fp q _ hne]
                      exact hwf.bounded q hq
                    · intro q c ch hq hch; dsimp only at hq ⊢
                      by_cases hqfp : q = fp
                      · subst hqfp
                        rw [heapUpdate_self] at hq
                        cases hq
                        exact hwf.dag q fc ch hfp hch
                      · rw [heapUpdate_ne s.heap fp q _ hqfp] at hq
                        exact hwf.dag q c ch hq hch
                    · intro p; dsimp only [rootRefs] at *
                      have hroot := countOptPtr_slotSet s.env dstSlot (some fp) p hdst_lt
                      rw [hdst_none] at hroot
                      simp only [optEq, reduceCtorEq, ↓reduceIte] at hroot
                      have hheap := heapRefs_update_of_lt s.heap s.nextId fp p
                        (some { rc := fc.rc + 1, kind := fc.kind }) hfplt
                      have hcell_eq :
                          cellRefs (heapUpdate s.heap fp (some { rc := fc.rc + 1, kind := fc.kind })) fp p =
                            cellRefs s.heap fp p := by
                        simp [cellRefs, heapUpdate_self, hfp]
                      rw [hcell_eq] at hheap
                      have hheap_eq :
                          heapRefs (heapUpdate s.heap fp (some { rc := fc.rc + 1, kind := fc.kind })) s.nextId p =
                            heapRefs s.heap s.nextId p := by omega
                      have hrc_p := hwf.rcExact p
                      dsimp only [rootRefs] at hrc_p ⊢
                      by_cases hpfp : p = fp
                      · subst hpfp
                        rw [heapUpdate_self, hheap_eq]
                        rw [hfp] at hrc_p; dsimp only at hrc_p ⊢
                        simp only [↓reduceIte] at hroot
                        exact ⟨by omega, by omega⟩
                      · rw [heapUpdate_ne s.heap fp p _ hpfp, hheap_eq]
                        have hne_pf : (some fp = some p) ↔ False := by simp [Ne.symm hpfp]
                        simp only [hne_pf, ↓reduceIte] at hroot
                        cases hp_eq : s.heap p with
                        | none =>
                          rw [hp_eq] at hrc_p; dsimp only at hrc_p
                          exact ⟨by omega, hrc_p.2⟩
                        | some cp =>
                          rw [hp_eq] at hrc_p; dsimp only at hrc_p
                          exact ⟨by omega, hrc_p.2⟩
            · cases hstep
  · cases hstep

/--
info: 'ZedVerify.FieldStealCowElideSound.takeField_preserves_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.takeField_preserves_wellFormed

/-- **Theorem 2b (Positive Soundness — Unique Field Steal Preserves `rc(field) == 1`)**:
    When stealing RC field `fp` (`rc(fp) == 1`) from a uniquely-owned container
    `bp` (`rc(bp) == 1`), `takeField` succeeds, transfers `fp` into `dstSlot`,
    zeroes `bp`'s field slot `fpos`, and leaves `fp`'s reference count at
    EXACTLY `1` (zero RC bump!). -/
theorem takeField_unique_preserves_field_rc_one (s : State) (hwf : WellFormed s)
    (boxSlot dstSlot fpos bp fp : Nat) (fs : List (Option Nat)) (fc : Cell)
    (hbox_lt : boxSlot < s.env.length)
    (hdst_lt : dstSlot < s.env.length)
    (hne : dstSlot ≠ boxSlot)
    (hdst_none : slotGet s.env dstSlot = none)
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hbp : s.heap bp = some { rc := 1, kind := .box fs })
    (hfpos : fpos < fs.length)
    (hfi : slotGet fs fpos = some fp)
    (hfp : s.heap fp = some fc)
    (hf_rc1 : fc.rc = 1) :
    ∃ s',
      takeField s boxSlot dstSlot fpos = some s' ∧
      WellFormed s' ∧
      slotGet s'.env dstSlot = some fp ∧
      s'.heap fp = some fc ∧
      fc.rc = 1 ∧
      s'.heap bp = some { rc := 1, kind := .box (slotSet fs fpos none) } ∧
      s'.nextId = s.nextId := by
  have hfp_ne_bp : fp ≠ bp := by
    have hpos : 0 < countPtr (fs.filterMap id) fp := by
      rw [countPtr_filterMap_id]
      have hle := optEq_le_countOptPtr fs fpos fp
      rw [hfi] at hle
      simp [optEq] at hle
      omega
    have hlt := hwf.dag bp { rc := 1, kind := .box fs } fp hbp (countPtr_pos_imp_mem hpos)
    omega
  let s' : State := {
    heap := heapUpdate s.heap bp (some { rc := 1, kind := .box (slotSet fs fpos none) })
    env := slotSet s.env dstSlot (some fp)
    nextId := s.nextId
  }
  have hstep : takeField s boxSlot dstSlot fpos = some s' := by
    unfold takeField
    simp [hbox_lt, hdst_lt, hne, hdst_none, hbox_get, hbp, hfpos, hfi, hfp, s']
  refine ⟨s', hstep, takeField_preserves_wellFormed s s' boxSlot dstSlot fpos hwf hstep, ?_, ?_, hf_rc1, ?_, rfl⟩
  · exact slotGet_slotSet_self s.env dstSlot (some fp) hdst_lt
  · show heapUpdate s.heap bp _ fp = some fc
    rw [heapUpdate_ne s.heap bp fp _ hfp_ne_bp]; exact hfp
  · exact heapUpdate_self s.heap bp _

/--
info: 'ZedVerify.FieldStealCowElideSound.takeField_unique_preserves_field_rc_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.takeField_unique_preserves_field_rc_one

/-- **Theorem 2c (Positive Soundness — `cowArrSet` Preserves Well-Formedness)**:
    Both the in-place unique path (`rc == 1`) and the COW-copy/RRB-demotion
    shared path (`rc > 1`) of `cowArrSet` preserve `WellFormed`. -/
theorem cowArrSet_preserves_wellFormed (s s' : State) (arrSlot idx : Nat) (val : Int)
    (hwf : WellFormed s)
    (hstep : cowArrSet s arrSlot idx val = some s') :
    WellFormed s' := by
  unfold cowArrSet at hstep
  split at hstep
  · rename_i harr_lt
    cases hget : slotGet s.env arrSlot with
    | none => rw [hget] at hstep; cases hstep
    | some ap =>
      rw [hget] at hstep; dsimp only at hstep
      cases hap : s.heap ap with
      | none => rw [hap] at hstep; cases hstep
      | some c =>
        rw [hap] at hstep
        cases c with
        | mk arc akind =>
          cases akind with
          | box _ => cases hstep
          | str _ => cases hstep
          | array elems isRrb =>
            dsimp only at hstep
            split at hstep
            · have haplt : ap < s.nextId := heapBounded_lt_of_some hwf.bounded hap
              split at hstep
              · rename_i harc1
                have harc_eq : arc = 1 := by simpa using harc1
                cases hstep
                constructor
                · intro q hq; dsimp only at hq ⊢
                  have hne : q ≠ ap := by omega
                  rw [heapUpdate_ne s.heap ap q _ hne]
                  exact hwf.bounded q hq
                · intro q c ch hq hch; dsimp only at hq ⊢
                  by_cases hqap : q = ap
                  · subst hqap
                    rw [heapUpdate_self] at hq
                    cases hq
                    simp [kindChildren] at hch
                  · rw [heapUpdate_ne s.heap ap q _ hqap] at hq
                    exact hwf.dag q c ch hq hch
                · intro p; dsimp only
                  have hheap := heapRefs_update_of_lt s.heap s.nextId ap p
                    (some { rc := 1, kind := .array (elems.set idx val) isRrb }) haplt
                  have hcell0 : cellRefs s.heap ap p = 0 := by simp [cellRefs, hap, kindChildren, countPtr]
                  have hcell1 :
                      cellRefs (heapUpdate s.heap ap (some { rc := 1, kind := .array (elems.set idx val) isRrb })) ap p = 0 := by
                    simp [cellRefs, heapUpdate_self, kindChildren, countPtr]
                  rw [hcell0, hcell1] at hheap
                  have hheap_eq :
                      heapRefs (heapUpdate s.heap ap (some { rc := 1, kind := .array (elems.set idx val) isRrb })) s.nextId p =
                        heapRefs s.heap s.nextId p := by omega
                  have hrc_p := hwf.rcExact p
                  by_cases hpap : p = ap
                  · subst hpap
                    rw [heapUpdate_self, hheap_eq]
                    rw [hap] at hrc_p; dsimp only at hrc_p; rw [harc_eq] at hrc_p
                    exact hrc_p
                  · rw [heapUpdate_ne s.heap ap p _ hpap, hheap_eq]
                    exact hrc_p
              · rename_i harc_ne1
                have harc_gt1 : arc > 1 := by
                  have hrc_ap := hwf.rcExact ap
                  rw [hap] at hrc_ap; dsimp only at hrc_ap
                  have hne : arc ≠ 1 := by simpa using harc_ne1
                  omega
                cases hstep
                let h1 := heapUpdate s.heap ap (some { rc := arc - 1, kind := .array elems isRrb })
                let h2 := heapUpdate h1 s.nextId (some { rc := 1, kind := .array (elems.set idx val) true })
                constructor
                · intro q hq; dsimp only at hq ⊢
                  have hq_ne_next : q ≠ s.nextId := by omega
                  have hq_ne_ap : q ≠ ap := by omega
                  show h2 q = none
                  simp only [h2, h1, heapUpdate_ne _ _ q _ hq_ne_next, heapUpdate_ne _ _ q _ hq_ne_ap]
                  exact hwf.bounded q (by omega)
                · intro q c ch hq hch
                  change h2 q = some c at hq
                  by_cases hq_next : q = s.nextId
                  · subst hq_next
                    simp only [h2, heapUpdate_self] at hq
                    cases hq
                    simp [kindChildren] at hch
                  · simp only [h2, heapUpdate_ne _ _ q _ hq_next] at hq
                    by_cases hq_ap : q = ap
                    · subst hq_ap
                      simp only [h1, heapUpdate_self] at hq
                      cases hq
                      simp [kindChildren] at hch
                    · simp only [h1, heapUpdate_ne _ _ q _ hq_ap] at hq
                      exact hwf.dag q c ch hq hch
                · intro p
                  have hroot := countOptPtr_slotSet s.env arrSlot (some s.nextId) p harr_lt
                  rw [hget] at hroot
                  simp only [optEq] at hroot
                  have hheap_h2_step : heapRefs h2 (s.nextId + 1) p = heapRefs h2 s.nextId p + cellRefs h2 s.nextId p := rfl
                  have hcell_fresh : cellRefs h2 s.nextId p = 0 := by
                    simp [h2, cellRefs, heapUpdate_self, kindChildren, countPtr]
                  have hheap_h2_eq_h1 : heapRefs h2 s.nextId p = heapRefs h1 s.nextId p :=
                    heapRefs_update_of_ge h1 s.nextId s.nextId p _ (Nat.le_refl s.nextId)
                  have hheap_h1 := heapRefs_update_of_lt s.heap s.nextId ap p (some { rc := arc - 1, kind := .array elems isRrb }) haplt
                  have hcell_ap0 : cellRefs s.heap ap p = 0 := by simp [cellRefs, hap, kindChildren, countPtr]
                  have hcell_ap1 : cellRefs h1 ap p = 0 := by simp [h1, cellRefs, heapUpdate_self, kindChildren, countPtr]
                  have hheap_eq : heapRefs h2 (s.nextId + 1) p = heapRefs s.heap s.nextId p := by
                    rw [hheap_h2_step, hcell_fresh, hheap_h2_eq_h1]
                    rw [hcell_ap0, hcell_ap1] at hheap_h1
                    omega
                  have hrc_p := hwf.rcExact p
                  change match h2 p with
                    | none => rootRefs (slotSet s.env arrSlot (some s.nextId)) p = 0 ∧ heapRefs h2 (s.nextId + 1) p = 0
                    | some c => c.rc = rootRefs (slotSet s.env arrSlot (some s.nextId)) p + heapRefs h2 (s.nextId + 1) p ∧ c.rc > 0
                  rw [hheap_eq]
                  dsimp only [rootRefs] at hrc_p ⊢
                  by_cases hp_next : p = s.nextId
                  · subst hp_next
                    simp only [h2, heapUpdate_self]
                    have hnone : s.heap s.nextId = none := hwf.bounded s.nextId (Nat.le_refl _)
                    rw [hnone] at hrc_p; dsimp only at hrc_p
                    have hap_ne_next : (some ap = some s.nextId) ↔ False := by simp [Nat.ne_of_lt haplt]
                    simp only [↓reduceIte, hap_ne_next] at hroot
                    exact ⟨by omega, by omega⟩
                  · simp only [h2, heapUpdate_ne _ _ p _ hp_next]
                    have hnext_ne_p : (some s.nextId = some p) ↔ False := by simp [Ne.symm hp_next]
                    by_cases hp_ap : p = ap
                    · subst hp_ap
                      simp only [h1, heapUpdate_self]
                      rw [hap] at hrc_p; dsimp only at hrc_p
                      simp only [↓reduceIte, hnext_ne_p] at hroot
                      exact ⟨by omega, by omega⟩
                    · simp only [h1, heapUpdate_ne _ _ p _ hp_ap]
                      have hap_ne_p : (some ap = some p) ↔ False := by simp [Ne.symm hp_ap]
                      simp only [hnext_ne_p, hap_ne_p, ↓reduceIte] at hroot
                      cases hp_eq : s.heap p with
                      | none =>
                        rw [hp_eq] at hrc_p; dsimp only at hrc_p
                        exact ⟨by omega, hrc_p.2⟩
                      | some cp =>
                        rw [hp_eq] at hrc_p; dsimp only at hrc_p
                        exact ⟨by omega, hrc_p.2⟩
            · cases hstep
  · cases hstep

/--
info: 'ZedVerify.FieldStealCowElideSound.cowArrSet_preserves_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.cowArrSet_preserves_wellFormed

/-- **Theorem 2d (Positive Soundness — `cowStrAppend` Preserves Well-Formedness)**:
    Both the in-place unique path (`rc == 1`) and the COW-copy shared path
    (`rc > 1`) of `cowStrAppend` preserve `WellFormed`. -/
theorem cowStrAppend_preserves_wellFormed (s s' : State) (strSlot : Nat) (suffix : List Nat)
    (hwf : WellFormed s)
    (hstep : cowStrAppend s strSlot suffix = some s') :
    WellFormed s' := by
  unfold cowStrAppend at hstep
  split at hstep
  · rename_i hstr_lt
    cases hget : slotGet s.env strSlot with
    | none => rw [hget] at hstep; cases hstep
    | some sp =>
      rw [hget] at hstep; dsimp only at hstep
      cases hsp : s.heap sp with
      | none => rw [hsp] at hstep; cases hstep
      | some c =>
        rw [hsp] at hstep
        cases c with
        | mk src skind =>
          cases skind with
          | box _ => cases hstep
          | array _ _ => cases hstep
          | str bs =>
            dsimp only at hstep
            have hsplt : sp < s.nextId := heapBounded_lt_of_some hwf.bounded hsp
            split at hstep
            · rename_i hsrc1
              have hsrc_eq : src = 1 := by simpa using hsrc1
              cases hstep
              constructor
              · intro q hq; dsimp only at hq ⊢
                have hne : q ≠ sp := by omega
                rw [heapUpdate_ne s.heap sp q _ hne]
                exact hwf.bounded q hq
              · intro q c ch hq hch; dsimp only at hq ⊢
                by_cases hqsp : q = sp
                · subst hqsp
                  rw [heapUpdate_self] at hq
                  cases hq
                  simp [kindChildren] at hch
                · rw [heapUpdate_ne s.heap sp q _ hqsp] at hq
                  exact hwf.dag q c ch hq hch
              · intro p; dsimp only
                have hheap := heapRefs_update_of_lt s.heap s.nextId sp p
                  (some { rc := 1, kind := .str (bs ++ suffix) }) hsplt
                have hcell0 : cellRefs s.heap sp p = 0 := by simp [cellRefs, hsp, kindChildren, countPtr]
                have hcell1 :
                    cellRefs (heapUpdate s.heap sp (some { rc := 1, kind := .str (bs ++ suffix) })) sp p = 0 := by
                  simp [cellRefs, heapUpdate_self, kindChildren, countPtr]
                rw [hcell0, hcell1] at hheap
                have hheap_eq :
                    heapRefs (heapUpdate s.heap sp (some { rc := 1, kind := .str (bs ++ suffix) })) s.nextId p =
                      heapRefs s.heap s.nextId p := by omega
                have hrc_p := hwf.rcExact p
                by_cases hpsp : p = sp
                · subst hpsp
                  rw [heapUpdate_self, hheap_eq]
                  rw [hsp] at hrc_p; dsimp only at hrc_p; rw [hsrc_eq] at hrc_p
                  exact hrc_p
                · rw [heapUpdate_ne s.heap sp p _ hpsp, hheap_eq]
                  exact hrc_p
            · rename_i hsrc_ne1
              have hsrc_gt1 : src > 1 := by
                have hrc_sp := hwf.rcExact sp
                rw [hsp] at hrc_sp; dsimp only at hrc_sp
                have hne : src ≠ 1 := by simpa using hsrc_ne1
                omega
              cases hstep
              let h1 := heapUpdate s.heap sp (some { rc := src - 1, kind := .str bs })
              let h2 := heapUpdate h1 s.nextId (some { rc := 1, kind := .str (bs ++ suffix) })
              constructor
              · intro q hq; dsimp only at hq ⊢
                have hq_ne_next : q ≠ s.nextId := by omega
                have hq_ne_sp : q ≠ sp := by omega
                show h2 q = none
                simp only [h2, h1, heapUpdate_ne _ _ q _ hq_ne_next, heapUpdate_ne _ _ q _ hq_ne_sp]
                exact hwf.bounded q (by omega)
              · intro q c ch hq hch
                change h2 q = some c at hq
                by_cases hq_next : q = s.nextId
                · subst hq_next
                  simp only [h2, heapUpdate_self] at hq
                  cases hq
                  simp [kindChildren] at hch
                · simp only [h2, heapUpdate_ne _ _ q _ hq_next] at hq
                  by_cases hq_sp : q = sp
                  · subst hq_sp
                    simp only [h1, heapUpdate_self] at hq
                    cases hq
                    simp [kindChildren] at hch
                  · simp only [h1, heapUpdate_ne _ _ q _ hq_sp] at hq
                    exact hwf.dag q c ch hq hch
              · intro p
                have hroot := countOptPtr_slotSet s.env strSlot (some s.nextId) p hstr_lt
                rw [hget] at hroot
                simp only [optEq] at hroot
                have hheap_h2_step : heapRefs h2 (s.nextId + 1) p = heapRefs h2 s.nextId p + cellRefs h2 s.nextId p := rfl
                have hcell_fresh : cellRefs h2 s.nextId p = 0 := by
                  simp [h2, cellRefs, heapUpdate_self, kindChildren, countPtr]
                have hheap_h2_eq_h1 : heapRefs h2 s.nextId p = heapRefs h1 s.nextId p :=
                  heapRefs_update_of_ge h1 s.nextId s.nextId p _ (Nat.le_refl s.nextId)
                have hheap_h1 := heapRefs_update_of_lt s.heap s.nextId sp p (some { rc := src - 1, kind := .str bs }) hsplt
                have hcell_sp0 : cellRefs s.heap sp p = 0 := by simp [cellRefs, hsp, kindChildren, countPtr]
                have hcell_sp1 : cellRefs h1 sp p = 0 := by simp [h1, cellRefs, heapUpdate_self, kindChildren, countPtr]
                have hheap_eq : heapRefs h2 (s.nextId + 1) p = heapRefs s.heap s.nextId p := by
                  rw [hheap_h2_step, hcell_fresh, hheap_h2_eq_h1]
                  rw [hcell_sp0, hcell_sp1] at hheap_h1
                  omega
                have hrc_p := hwf.rcExact p
                change match h2 p with
                  | none => rootRefs (slotSet s.env strSlot (some s.nextId)) p = 0 ∧ heapRefs h2 (s.nextId + 1) p = 0
                  | some c => c.rc = rootRefs (slotSet s.env strSlot (some s.nextId)) p + heapRefs h2 (s.nextId + 1) p ∧ c.rc > 0
                rw [hheap_eq]
                dsimp only [rootRefs] at hrc_p ⊢
                by_cases hp_next : p = s.nextId
                · subst hp_next
                  simp only [h2, heapUpdate_self]
                  have hnone : s.heap s.nextId = none := hwf.bounded s.nextId (Nat.le_refl _)
                  rw [hnone] at hrc_p; dsimp only at hrc_p
                  have hsp_ne_next : (some sp = some s.nextId) ↔ False := by simp [Nat.ne_of_lt hsplt]
                  simp only [↓reduceIte, hsp_ne_next] at hroot
                  exact ⟨by omega, by omega⟩
                · simp only [h2, heapUpdate_ne _ _ p _ hp_next]
                  have hnext_ne_p : (some s.nextId = some p) ↔ False := by simp [Ne.symm hp_next]
                  by_cases hp_sp : p = sp
                  · subst hp_sp
                    simp only [h1, heapUpdate_self]
                    rw [hsp] at hrc_p; dsimp only at hrc_p
                    simp only [↓reduceIte, hnext_ne_p] at hroot
                    exact ⟨by omega, by omega⟩
                  · simp only [h1, heapUpdate_ne _ _ p _ hp_sp]
                    have hsp_ne_p : (some sp = some p) ↔ False := by simp [Ne.symm hp_sp]
                    simp only [hnext_ne_p, hsp_ne_p, ↓reduceIte] at hroot
                    cases hp_eq : s.heap p with
                    | none =>
                      rw [hp_eq] at hrc_p; dsimp only at hrc_p
                      exact ⟨by omega, hrc_p.2⟩
                    | some cp =>
                      rw [hp_eq] at hrc_p; dsimp only at hrc_p
                      exact ⟨by omega, hrc_p.2⟩
  · cases hstep

/--
info: 'ZedVerify.FieldStealCowElideSound.cowStrAppend_preserves_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.cowStrAppend_preserves_wellFormed

/-- **Theorem 2e (Positive Soundness — Unique Field Steal Elides COW Copy & RRB-Tree Demotion)**:
    When a uniquely-owned boxed struct (`rc(bp) == 1`) owns a uniquely-owned
    flat array field (`rc(fp) == 1`, `isRrb = false`), stealing the field via
    `takeField` and immediately running `cowArrSet`:
    1. Preserves full `WellFormed` state,
    2. Mutates the array **in-place** at the original address `fp`,
    3. Allocates **ZERO** new heap cells (`s2.nextId = s.nextId`, no COW copy),
    4. Keeps `isRrb = false` (no RRB-tree demotion!), and
    5. Preserves `rc(fp) == 1`. -/
theorem takeField_unique_elides_cow_and_rrb_demotion (s : State) (hwf : WellFormed s)
    (boxSlot dstSlot fpos bp fp idx : Nat) (val : Int)
    (fs : List (Option Nat)) (elems : List Int)
    (hbox_lt : boxSlot < s.env.length)
    (hdst_lt : dstSlot < s.env.length)
    (hne : dstSlot ≠ boxSlot)
    (hdst_none : slotGet s.env dstSlot = none)
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hbp : s.heap bp = some { rc := 1, kind := .box fs })
    (hfpos : fpos < fs.length)
    (hfi : slotGet fs fpos = some fp)
    (hfp : s.heap fp = some { rc := 1, kind := .array elems false })
    (hidx : idx < elems.length) :
    ∃ s1 s2,
      takeField s boxSlot dstSlot fpos = some s1 ∧
      cowArrSet s1 dstSlot idx val = some s2 ∧
      WellFormed s2 ∧
      slotGet s2.env dstSlot = some fp ∧
      s2.heap fp = some { rc := 1, kind := .array (elems.set idx val) false } ∧
      s2.nextId = s.nextId := by
  obtain ⟨s1, hstep1, hwf1, hdst1, hfp1, _, _, hnext1⟩ :=
    takeField_unique_preserves_field_rc_one s hwf boxSlot dstSlot fpos bp fp fs
      { rc := 1, kind := .array elems false }
      hbox_lt hdst_lt hne hdst_none hbox_get hbp hfpos hfi hfp rfl
  have hdst1_lt : dstSlot < s1.env.length := by
    unfold takeField at hstep1
    simp [hbox_lt, hdst_lt, hne, hdst_none, hbox_get, hbp, hfpos, hfi, hfp] at hstep1
    cases hstep1
    rw [slotSet_length]
    exact hdst_lt
  have hstep2 : cowArrSet s1 dstSlot idx val =
      some {
        heap := heapUpdate s1.heap fp (some { rc := 1, kind := .array (elems.set idx val) false })
        env := s1.env
        nextId := s1.nextId
      } := by
    unfold cowArrSet
    simp [hdst1_lt, hdst1, hfp1, hidx]
  refine ⟨s1, _, hstep1, hstep2, cowArrSet_preserves_wellFormed s1 _ dstSlot idx val hwf1 hstep2,
    hdst1, heapUpdate_self s1.heap fp _, hnext1⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.takeField_unique_elides_cow_and_rrb_demotion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.takeField_unique_elides_cow_and_rrb_demotion

/-- **Theorem 2f (Positive Soundness — Unique Field Steal Elides COW String Copy)**:
    Same zero-allocation in-place mutation guarantee for a uniquely-owned RC
    string field (`rc(fp) == 1`) stolen from a unique dying container (`rc(bp) == 1`). -/
theorem takeField_unique_elides_cow_string (s : State) (hwf : WellFormed s)
    (boxSlot dstSlot fpos bp fp : Nat) (suffix : List Nat)
    (fs : List (Option Nat)) (bs : List Nat)
    (hbox_lt : boxSlot < s.env.length)
    (hdst_lt : dstSlot < s.env.length)
    (hne : dstSlot ≠ boxSlot)
    (hdst_none : slotGet s.env dstSlot = none)
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hbp : s.heap bp = some { rc := 1, kind := .box fs })
    (hfpos : fpos < fs.length)
    (hfi : slotGet fs fpos = some fp)
    (hfp : s.heap fp = some { rc := 1, kind := .str bs }) :
    ∃ s1 s2,
      takeField s boxSlot dstSlot fpos = some s1 ∧
      cowStrAppend s1 dstSlot suffix = some s2 ∧
      WellFormed s2 ∧
      slotGet s2.env dstSlot = some fp ∧
      s2.heap fp = some { rc := 1, kind := .str (bs ++ suffix) } ∧
      s2.nextId = s.nextId := by
  obtain ⟨s1, hstep1, hwf1, hdst1, hfp1, _, _, hnext1⟩ :=
    takeField_unique_preserves_field_rc_one s hwf boxSlot dstSlot fpos bp fp fs
      { rc := 1, kind := .str bs }
      hbox_lt hdst_lt hne hdst_none hbox_get hbp hfpos hfi hfp rfl
  have hdst1_lt : dstSlot < s1.env.length := by
    unfold takeField at hstep1
    simp [hbox_lt, hdst_lt, hne, hdst_none, hbox_get, hbp, hfpos, hfi, hfp] at hstep1
    cases hstep1
    rw [slotSet_length]
    exact hdst_lt
  have hstep2 : cowStrAppend s1 dstSlot suffix =
      some {
        heap := heapUpdate s1.heap fp (some { rc := 1, kind := .str (bs ++ suffix) })
        env := s1.env
        nextId := s1.nextId
      } := by
    unfold cowStrAppend
    simp [hdst1_lt, hdst1, hfp1]
  refine ⟨s1, _, hstep1, hstep2, cowStrAppend_preserves_wellFormed s1 _ dstSlot suffix hwf1 hstep2,
    hdst1, heapUpdate_self s1.heap fp _, hnext1⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.takeField_unique_elides_cow_string' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.takeField_unique_elides_cow_string

/-- **Theorem 2g (Positive Soundness — Shared Container Strictly Preserves Original Array Value for All Other Readers)**:
    When a container `bp` is shared (`rc(bp) > 1`) and another reader slot
    `otherSlot` (`otherSlot ≠ dstSlot`) aliases `bp`, executing `takeField`
    followed by `cowArrSet` on `dstSlot`:
    1. Leaves `bp`'s fields strictly untouched,
    2. Bumps `fp.rc` to `fc.rc + 1 ≥ 2` so `cowArrSet` takes the safe COW branch,
    3. Gives `dstSlot` the updated elements `elems.set idx val`, AND
    4. Strictly preserves the ORIGINAL UNMODIFIED array `elems` for `otherSlot`! -/
theorem takeField_shared_preserves_box_and_other_readers (s : State) (hwf : WellFormed s)
    (boxSlot otherSlot dstSlot fpos bp fp brc arc idx : Nat) (val : Int)
    (fs : List (Option Nat)) (elems : List Int) (isRrb : Bool)
    (hbox_lt : boxSlot < s.env.length)
    (hdst_lt : dstSlot < s.env.length)
    (hne_box : dstSlot ≠ boxSlot)
    (hne_other : otherSlot ≠ dstSlot)
    (hdst_none : slotGet s.env dstSlot = none)
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hother_get : slotGet s.env otherSlot = some bp)
    (hbp : s.heap bp = some { rc := brc, kind := .box fs })
    (hshared : brc > 1)
    (hfpos : fpos < fs.length)
    (hfi : slotGet fs fpos = some fp)
    (hfp : s.heap fp = some { rc := arc, kind := .array elems isRrb })
    (hidx : idx < elems.length) :
    ∃ s1 s2,
      takeField s boxSlot dstSlot fpos = some s1 ∧
      cowArrSet s1 dstSlot idx val = some s2 ∧
      WellFormed s2 ∧
      readBoxArrayField s2 otherSlot fpos = some elems ∧
      s2.heap bp = some { rc := brc, kind := .box fs } ∧
      s2.heap s.nextId = some { rc := 1, kind := .array (elems.set idx val) true } := by
  have hfp_ne_bp : fp ≠ bp := by
    have hpos : 0 < countPtr (fs.filterMap id) fp := by
      rw [countPtr_filterMap_id]
      have hle := optEq_le_countOptPtr fs fpos fp
      rw [hfi] at hle
      simp [optEq] at hle
      omega
    have hlt := hwf.dag bp { rc := brc, kind := .box fs } fp hbp (countPtr_pos_imp_mem hpos)
    omega
  have hbrc_ne1 : (brc == 1) = false := by
    cases h : (brc == 1)
    · rfl
    · have : brc = 1 := by simpa using h
      omega
  have harc_pos : arc > 0 := by
    have hrc := hwf.rcExact fp
    rw [hfp] at hrc; dsimp only at hrc
    exact hrc.2
  have harc1_ne1 : (arc + 1 == 1) = false := by
    cases h : (arc + 1 == 1)
    · rfl
    · have : arc + 1 = 1 := by simpa using h
      omega
  have hbplt : bp < s.nextId := heapBounded_lt_of_some hwf.bounded hbp
  have hfplt : fp < s.nextId := heapBounded_lt_of_some hwf.bounded hfp
  let s1 : State := {
    heap := heapUpdate s.heap fp (some { rc := arc + 1, kind := .array elems isRrb })
    env := slotSet s.env dstSlot (some fp)
    nextId := s.nextId
  }
  have hstep1 : takeField s boxSlot dstSlot fpos = some s1 := by
    unfold takeField
    simp [hbox_lt, hdst_lt, hne_box, hdst_none, hbox_get, hbp, hfpos, hfi, hfp, hbrc_ne1, s1]
  have hwf1 : WellFormed s1 :=
    takeField_preserves_wellFormed s s1 boxSlot dstSlot fpos hwf hstep1
  have hdst1_lt : dstSlot < s1.env.length := by
    simp [s1, slotSet_length, hdst_lt]
  have hdst1_get : slotGet s1.env dstSlot = some fp :=
    slotGet_slotSet_self s.env dstSlot (some fp) hdst_lt
  have hfp1 : s1.heap fp = some { rc := arc + 1, kind := .array elems isRrb } :=
    heapUpdate_self s.heap fp _
  let h2a := heapUpdate s1.heap fp (some { rc := arc + 1 - 1, kind := .array elems isRrb })
  let h2b := heapUpdate h2a s.nextId (some { rc := 1, kind := .array (elems.set idx val) true })
  let s2 : State := {
    heap := h2b
    env := slotSet s1.env dstSlot (some s.nextId)
    nextId := s.nextId + 1
  }
  have hstep2 : cowArrSet s1 dstSlot idx val = some s2 := by
    unfold cowArrSet
    simp [hdst1_lt, hdst1_get, hidx, heapUpdate_self, s2, h2b, h2a, s1]
    omega
  have hwf2 : WellFormed s2 :=
    cowArrSet_preserves_wellFormed s1 s2 dstSlot idx val hwf1 hstep2
  have hbp2 : s2.heap bp = some { rc := brc, kind := .box fs } := by
    have hbp_ne_next : bp ≠ s.nextId := Nat.ne_of_lt hbplt
    have hbp_ne_fp : bp ≠ fp := Ne.symm hfp_ne_bp
    simp [s2, h2b, h2a, s1, heapUpdate_ne _ _ bp _ hbp_ne_next, heapUpdate_ne _ _ bp _ hbp_ne_fp, hbp]
  have hfp2 : s2.heap fp = some { rc := arc + 1 - 1, kind := .array elems isRrb } := by
    have hfp_ne_next : fp ≠ s.nextId := Nat.ne_of_lt hfplt
    simp [s2, h2b, h2a, heapUpdate_ne _ _ fp _ hfp_ne_next, heapUpdate_self]
  have hother2 : slotGet s2.env otherSlot = some bp := by
    simp only [s2, s1]
    rw [slotGet_slotSet_ne _ dstSlot otherSlot _ hne_other]
    rw [slotGet_slotSet_ne _ dstSlot otherSlot _ hne_other]
    exact hother_get
  have hread2 : readBoxArrayField s2 otherSlot fpos = some elems := by
    simp [readBoxArrayField, hother2, hbp2, hfi, hfp2]
  have hfresh2 : s2.heap s.nextId = some { rc := 1, kind := .array (elems.set idx val) true } := by
    simp [s2, h2b, heapUpdate_self]
  exact ⟨s1, s2, hstep1, hstep2, hwf2, hread2, hbp2, hfresh2⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.takeField_shared_preserves_box_and_other_readers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.takeField_shared_preserves_box_and_other_readers

/-- **Theorem 2h (Positive Soundness — Shared Container Preserves Original String Value for All Other Readers)**:
    Same immutability guarantee for RC-counted string fields owned by a shared
    container (`rc(bp) > 1`) when `takeField` is followed by `cowStrAppend`. -/
theorem takeField_shared_str_preserves_other_readers (s : State) (hwf : WellFormed s)
    (boxSlot otherSlot dstSlot fpos bp fp brc src : Nat) (suffix : List Nat)
    (fs : List (Option Nat)) (bs : List Nat)
    (hbox_lt : boxSlot < s.env.length)
    (hdst_lt : dstSlot < s.env.length)
    (hne_box : dstSlot ≠ boxSlot)
    (hne_other : otherSlot ≠ dstSlot)
    (hdst_none : slotGet s.env dstSlot = none)
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hother_get : slotGet s.env otherSlot = some bp)
    (hbp : s.heap bp = some { rc := brc, kind := .box fs })
    (hshared : brc > 1)
    (hfpos : fpos < fs.length)
    (hfi : slotGet fs fpos = some fp)
    (hfp : s.heap fp = some { rc := src, kind := .str bs }) :
    ∃ s1 s2,
      takeField s boxSlot dstSlot fpos = some s1 ∧
      cowStrAppend s1 dstSlot suffix = some s2 ∧
      WellFormed s2 ∧
      readBoxStrField s2 otherSlot fpos = some bs ∧
      s2.heap bp = some { rc := brc, kind := .box fs } ∧
      s2.heap s.nextId = some { rc := 1, kind := .str (bs ++ suffix) } := by
  have hfp_ne_bp : fp ≠ bp := by
    have hpos : 0 < countPtr (fs.filterMap id) fp := by
      rw [countPtr_filterMap_id]
      have hle := optEq_le_countOptPtr fs fpos fp
      rw [hfi] at hle
      simp [optEq] at hle
      omega
    have hlt := hwf.dag bp { rc := brc, kind := .box fs } fp hbp (countPtr_pos_imp_mem hpos)
    omega
  have hbrc_ne1 : (brc == 1) = false := by
    cases h : (brc == 1)
    · rfl
    · have : brc = 1 := by simpa using h
      omega
  have hsrc_pos : src > 0 := by
    have hrc := hwf.rcExact fp
    rw [hfp] at hrc; dsimp only at hrc
    exact hrc.2
  have hsrc1_ne1 : (src + 1 == 1) = false := by
    cases h : (src + 1 == 1)
    · rfl
    · have : src + 1 = 1 := by simpa using h
      omega
  have hbplt : bp < s.nextId := heapBounded_lt_of_some hwf.bounded hbp
  have hfplt : fp < s.nextId := heapBounded_lt_of_some hwf.bounded hfp
  let s1 : State := {
    heap := heapUpdate s.heap fp (some { rc := src + 1, kind := .str bs })
    env := slotSet s.env dstSlot (some fp)
    nextId := s.nextId
  }
  have hstep1 : takeField s boxSlot dstSlot fpos = some s1 := by
    unfold takeField
    simp [hbox_lt, hdst_lt, hne_box, hdst_none, hbox_get, hbp, hfpos, hfi, hfp, hbrc_ne1, s1]
  have hwf1 : WellFormed s1 :=
    takeField_preserves_wellFormed s s1 boxSlot dstSlot fpos hwf hstep1
  have hdst1_lt : dstSlot < s1.env.length := by
    simp [s1, slotSet_length, hdst_lt]
  have hdst1_get : slotGet s1.env dstSlot = some fp :=
    slotGet_slotSet_self s.env dstSlot (some fp) hdst_lt
  have hfp1 : s1.heap fp = some { rc := src + 1, kind := .str bs } :=
    heapUpdate_self s.heap fp _
  let h2a := heapUpdate s1.heap fp (some { rc := src + 1 - 1, kind := .str bs })
  let h2b := heapUpdate h2a s.nextId (some { rc := 1, kind := .str (bs ++ suffix) })
  let s2 : State := {
    heap := h2b
    env := slotSet s1.env dstSlot (some s.nextId)
    nextId := s.nextId + 1
  }
  have hstep2 : cowStrAppend s1 dstSlot suffix = some s2 := by
    unfold cowStrAppend
    simp [hdst1_lt, hdst1_get, heapUpdate_self, s2, h2b, h2a, s1]
    omega
  have hwf2 : WellFormed s2 :=
    cowStrAppend_preserves_wellFormed s1 s2 dstSlot suffix hwf1 hstep2
  have hbp2 : s2.heap bp = some { rc := brc, kind := .box fs } := by
    have hbp_ne_next : bp ≠ s.nextId := Nat.ne_of_lt hbplt
    have hbp_ne_fp : bp ≠ fp := Ne.symm hfp_ne_bp
    simp [s2, h2b, h2a, s1, heapUpdate_ne _ _ bp _ hbp_ne_next, heapUpdate_ne _ _ bp _ hbp_ne_fp, hbp]
  have hfp2 : s2.heap fp = some { rc := src + 1 - 1, kind := .str bs } := by
    have hfp_ne_next : fp ≠ s.nextId := Nat.ne_of_lt hfplt
    simp [s2, h2b, h2a, heapUpdate_ne _ _ fp _ hfp_ne_next, heapUpdate_self]
  have hother2 : slotGet s2.env otherSlot = some bp := by
    simp only [s2, s1]
    rw [slotGet_slotSet_ne _ dstSlot otherSlot _ hne_other]
    rw [slotGet_slotSet_ne _ dstSlot otherSlot _ hne_other]
    exact hother_get
  have hread2 : readBoxStrField s2 otherSlot fpos = some bs := by
    simp [readBoxStrField, hother2, hbp2, hfi, hfp2]
  have hfresh2 : s2.heap s.nextId = some { rc := 1, kind := .str (bs ++ suffix) } := by
    simp [s2, h2b, heapUpdate_self]
  exact ⟨s1, s2, hstep1, hstep2, hwf2, hread2, hbp2, hfresh2⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.takeField_shared_str_preserves_other_readers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.takeField_shared_str_preserves_other_readers

/-- **Theorem 2i (Positive Soundness — Sequential Multi-Field Stealing)**:
    Stealing two distinct RC fields (`fpos1 ≠ fpos2`) from a unique dying
    container (`rc(bp) == 1`) into distinct empty registers preserves
    `WellFormed` and keeps BOTH stolen fields at `rc == 1`. -/
theorem takeField_multi_field_sequential_steal (s : State) (hwf : WellFormed s)
    (boxSlot dst1 dst2 fpos1 fpos2 bp fp1 fp2 : Nat)
    (fs : List (Option Nat)) (c1 c2 : Cell)
    (hbox_lt : boxSlot < s.env.length)
    (hdst1_lt : dst1 < s.env.length)
    (hdst2_lt : dst2 < s.env.length)
    (hne1 : dst1 ≠ boxSlot)
    (hne2 : dst2 ≠ boxSlot)
    (hne12 : dst2 ≠ dst1)
    (hfne : fpos2 ≠ fpos1)
    (hdst1_none : slotGet s.env dst1 = none)
    (hdst2_none : slotGet s.env dst2 = none)
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hbp : s.heap bp = some { rc := 1, kind := .box fs })
    (hf1_lt : fpos1 < fs.length)
    (hf2_lt : fpos2 < fs.length)
    (hfi1 : slotGet fs fpos1 = some fp1)
    (hfi2 : slotGet fs fpos2 = some fp2)
    (hfp1 : s.heap fp1 = some c1)
    (hfp2 : s.heap fp2 = some c2)
    (hrc1 : c1.rc = 1)
    (hrc2 : c2.rc = 1) :
    ∃ s1 s2,
      takeField s boxSlot dst1 fpos1 = some s1 ∧
      takeField s1 boxSlot dst2 fpos2 = some s2 ∧
      WellFormed s2 ∧
      slotGet s2.env dst1 = some fp1 ∧
      slotGet s2.env dst2 = some fp2 ∧
      s2.heap fp1 = some c1 ∧
      s2.heap fp2 = some c2 := by
  obtain ⟨s1, hstep1, hwf1, hdst1_get, hfp1_1, _, hbp1, _⟩ :=
    takeField_unique_preserves_field_rc_one s hwf boxSlot dst1 fpos1 bp fp1 fs c1
      hbox_lt hdst1_lt hne1 hdst1_none hbox_get hbp hf1_lt hfi1 hfp1 hrc1
  have hs1_eq : s1 = {
      heap := heapUpdate s.heap bp (some { rc := 1, kind := .box (slotSet fs fpos1 none) })
      env := slotSet s.env dst1 (some fp1)
      nextId := s.nextId
    } := by
    unfold takeField at hstep1
    simp [hbox_lt, hdst1_lt, hne1, hdst1_none, hbox_get, hbp, hf1_lt, hfi1, hfp1] at hstep1
    exact hstep1.symm
  have hfp2_ne_bp : fp2 ≠ bp := by
    have hpos : 0 < countPtr (fs.filterMap id) fp2 := by
      rw [countPtr_filterMap_id]
      have hle := optEq_le_countOptPtr fs fpos2 fp2
      rw [hfi2] at hle
      simp [optEq] at hle
      omega
    have hlt := hwf.dag bp { rc := 1, kind := .box fs } fp2 hbp (countPtr_pos_imp_mem hpos)
    omega
  have hbox1_lt : boxSlot < s1.env.length := by rw [hs1_eq, slotSet_length]; exact hbox_lt
  have hdst2_1_lt : dst2 < s1.env.length := by rw [hs1_eq, slotSet_length]; exact hdst2_lt
  have hdst2_1_none : slotGet s1.env dst2 = none := by
    rw [hs1_eq, slotGet_slotSet_ne _ dst1 dst2 _ hne12]; exact hdst2_none
  have hbox1_get : slotGet s1.env boxSlot = some bp := by
    rw [hs1_eq, slotGet_slotSet_ne _ dst1 boxSlot _ (Ne.symm hne1)]; exact hbox_get
  have hf2_1_lt : fpos2 < (slotSet fs fpos1 none).length := by rw [slotSet_length]; exact hf2_lt
  have hfi2_1 : slotGet (slotSet fs fpos1 none) fpos2 = some fp2 := by
    rw [slotGet_slotSet_ne fs fpos1 fpos2 none hfne]; exact hfi2
  have hfp2_1 : s1.heap fp2 = some c2 := by
    rw [hs1_eq]
    show heapUpdate s.heap bp _ fp2 = some c2
    rw [heapUpdate_ne _ bp fp2 _ hfp2_ne_bp]; exact hfp2
  obtain ⟨s2, hstep2, hwf2, hdst2_get, hfp2_2, _, _, _⟩ :=
    takeField_unique_preserves_field_rc_one s1 hwf1 boxSlot dst2 fpos2 bp fp2
      (slotSet fs fpos1 none) c2
      hbox1_lt hdst2_1_lt hne2 hdst2_1_none hbox1_get hbp1 hf2_1_lt hfi2_1 hfp2_1 hrc2
  have hs2_eq : s2 = {
      heap := heapUpdate s1.heap bp (some { rc := 1, kind := .box (slotSet (slotSet fs fpos1 none) fpos2 none) })
      env := slotSet s1.env dst2 (some fp2)
      nextId := s1.nextId
    } := by
    unfold takeField at hstep2
    simp [hbox1_lt, hdst2_1_lt, hne2, hdst2_1_none, hbox1_get, hbp1, hf2_1_lt, hfi2_1, hfp2_1] at hstep2
    exact hstep2.symm
  have hfp1_ne_bp : fp1 ≠ bp := by
    have hpos : 0 < countPtr (fs.filterMap id) fp1 := by
      rw [countPtr_filterMap_id]
      have hle := optEq_le_countOptPtr fs fpos1 fp1
      rw [hfi1] at hle
      simp [optEq] at hle
      omega
    have hlt := hwf.dag bp { rc := 1, kind := .box fs } fp1 hbp (countPtr_pos_imp_mem hpos)
    omega
  have hdst1_2_get : slotGet s2.env dst1 = some fp1 := by
    rw [hs2_eq, slotGet_slotSet_ne _ dst2 dst1 _ (Ne.symm hne12)]; exact hdst1_get
  have hfp1_2 : s2.heap fp1 = some c1 := by
    rw [hs2_eq]
    show heapUpdate s1.heap bp _ fp1 = some c1
    rw [heapUpdate_ne _ bp fp1 _ hfp1_ne_bp]; exact hfp1_1
  exact ⟨s1, s2, hstep1, hstep2, hwf2, hdst1_2_get, hdst2_get, hfp1_2, hfp2_2⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.takeField_multi_field_sequential_steal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.takeField_multi_field_sequential_steal


/-! ============================================================================
    Part 3: Cascading Drop, Earliest Last-Use Drop Placement & Dead-Container
    Field-Stealing Rewrite Soundness (`loadDup + drop` ≡ `takeField + drop`)
    ============================================================================ -/

/-- Single step of Perceus cascading reference-count drop on worklist `p :: W`:
    - If `rc(p) == 1`: frees `p` (`heapUpdate h p none`) and pushes all live
      children of `p` (`kindChildren c.kind`) onto the pending worklist `W`.
    - If `rc(p) > 1`: decrements `rc(p)` by `1`, leaving children untouched. -/
def dropStep (h : Heap) (p : Nat) (W : List Nat) : Option (Heap × List Nat) :=
  match h p with
  | none => none
  | some c =>
    if c.rc == 1 then
      some (heapUpdate h p none, kindChildren c.kind ++ W)
    else
      some (heapUpdate h p (some { rc := c.rc - 1, kind := c.kind }), W)

/-- Fuel-bounded Perceus cascading drop loop (strictly terminating, zero `partial`). -/
def dropLoop : Nat → Heap → List Nat → Option (Heap × List Nat)
  | _, h, [] => some (h, [])
  | 0, h, W => some (h, W)
  | fuel + 1, h, p :: W =>
    match dropStep h p W with
    | none => none
    | some (h', W') => dropLoop fuel h' W'

/-- **Theorem 3a (Positive Soundness — Single Cascading Drop Step Preserves Invariants & Decreases `rcSum`)**:
    Every `dropStep` on a well-formed worklist state succeeds without UAF or
    double-free, preserves `HeapBounded`, `HeapDAG`, and `RcWithWorklist`, and
    strictly decreases `rcSum h nextId` by `1`. -/
theorem dropStep_preserves_rcWithWorklist (h : Heap) (nextId : Nat) (env : Env)
    (p : Nat) (W : List Nat)
    (hb : HeapBounded h nextId)
    (hdag : HeapDAG h)
    (hrc : RcWithWorklist h nextId env (p :: W)) :
    ∃ h' W',
      dropStep h p W = some (h', W') ∧
      HeapBounded h' nextId ∧
      HeapDAG h' ∧
      RcWithWorklist h' nextId env W' ∧
      rcSum h' nextId + 1 = rcSum h nextId := by
  have hrc_p := hrc p
  cases hp : h p with
  | none =>
    rw [hp] at hrc_p
    dsimp only at hrc_p
    simp [countPtr] at hrc_p
  | some c =>
    rw [hp] at hrc_p; dsimp only at hrc_p
    have hplt : p < nextId := heapBounded_lt_of_some hb hp
    by_cases hrc1 : c.rc = 1
    · have hstep : dropStep h p W = some (heapUpdate h p none, kindChildren c.kind ++ W) := by
        simp [dropStep, hp, hrc1]
      refine ⟨heapUpdate h p none, kindChildren c.kind ++ W, hstep, ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hne : q ≠ p := by omega
        rw [heapUpdate_ne h p q none hne]
        exact hb q hq
      · intro q cq ch hq hch
        by_cases hqp : q = p
        · subst hqp; rw [heapUpdate_self] at hq; cases hq
        · rw [heapUpdate_ne h p q none hqp] at hq
          exact hdag q cq ch hq hch
      · intro q
        have hheap := heapRefs_update_of_lt h nextId p q none hplt
        have hcell_old : cellRefs h p q = countPtr (kindChildren c.kind) q := by
          simp [cellRefs, hp]
        have hcell_new : cellRefs (heapUpdate h p none) p q = 0 := by
          simp [cellRefs, heapUpdate_self]
        rw [hcell_old, hcell_new] at hheap
        have hrc_q := hrc q
        by_cases hqp : q = p
        · subst hqp
          rw [heapUpdate_self]
          simp only [countPtr, ↓reduceIte] at hrc_p
          have hself_ch : countPtr (kindChildren c.kind) q = 0 := by
            cases Nat.eq_zero_or_pos (countPtr (kindChildren c.kind) q) with
            | inl h0 => exact h0
            | inr hpos =>
              have hlt := hdag q c q hp (countPtr_pos_imp_mem hpos)
              omega
          rw [countPtr_append, hself_ch]
          exact ⟨by omega, by omega, by omega⟩
        · rw [heapUpdate_ne h p q none hqp]
          simp only [countPtr, show (p = q) ↔ False from ⟨fun h => hqp h.symm, False.elim⟩,
            ↓reduceIte] at hrc_q
          rw [countPtr_append]
          cases hq_eq : h q with
          | none =>
            rw [hq_eq] at hrc_q; dsimp only at hrc_q
            have hch0 : countPtr (kindChildren c.kind) q = 0 := by
              have hle := cellRefs_le_heapRefs h nextId p q hplt
              rw [hcell_old] at hle
              omega
            exact ⟨hrc_q.1, by omega, by omega⟩
          | some cq =>
            rw [hq_eq] at hrc_q; dsimp only at hrc_q
            exact ⟨by omega, hrc_q.2⟩
      · have hsum := rcSum_update_of_lt h nextId p none hplt
        have hc0 : cellRc h p = 1 := by simp [cellRc, hp, hrc1]
        have hc1 : cellRc (heapUpdate h p none) p = 0 := by simp [cellRc, heapUpdate_self]
        rw [hc0, hc1] at hsum
        omega
    · have hrc1_b : (c.rc == 1) = false := by
        cases h : (c.rc == 1)
        · rfl
        · exact absurd (by simpa using h) hrc1
      have hstep : dropStep h p W =
          some (heapUpdate h p (some { rc := c.rc - 1, kind := c.kind }), W) := by
        simp [dropStep, hp, hrc1_b]
      refine ⟨heapUpdate h p (some { rc := c.rc - 1, kind := c.kind }), W, hstep, ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hne : q ≠ p := by omega
        rw [heapUpdate_ne h p q _ hne]
        exact hb q hq
      · intro q cq ch hq hch
        by_cases hqp : q = p
        · subst hqp
          rw [heapUpdate_self] at hq
          cases hq
          exact hdag q c ch hp hch
        · rw [heapUpdate_ne h p q _ hqp] at hq
          exact hdag q cq ch hq hch
      · intro q
        have hheap := heapRefs_update_of_lt h nextId p q
          (some { rc := c.rc - 1, kind := c.kind }) hplt
        have hcell_eq : cellRefs (heapUpdate h p (some { rc := c.rc - 1, kind := c.kind })) p q =
            cellRefs h p q := by
          simp [cellRefs, heapUpdate_self, hp]
        rw [hcell_eq] at hheap
        have hheap_eq :
            heapRefs (heapUpdate h p (some { rc := c.rc - 1, kind := c.kind })) nextId q =
              heapRefs h nextId q := by omega
        have hrc_q := hrc q
        by_cases hqp : q = p
        · subst hqp
          rw [heapUpdate_self, hheap_eq]
          simp only [countPtr, ↓reduceIte] at hrc_p
          dsimp only
          exact ⟨by omega, by omega⟩
        · rw [heapUpdate_ne h p q _ hqp, hheap_eq]
          simp only [countPtr, show (p = q) ↔ False from ⟨fun h => hqp h.symm, False.elim⟩,
            ↓reduceIte, Nat.zero_add] at hrc_q
          exact hrc_q
      · have hsum := rcSum_update_of_lt h nextId p (some { rc := c.rc - 1, kind := c.kind }) hplt
        have hc0 : cellRc h p = c.rc := by simp [cellRc, hp]
        have hc1 : cellRc (heapUpdate h p (some { rc := c.rc - 1, kind := c.kind })) p = c.rc - 1 := by
          simp [cellRc, heapUpdate_self]
        rw [hc0, hc1] at hsum
        omega

/--
info: 'ZedVerify.FieldStealCowElideSound.dropStep_preserves_rcWithWorklist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.dropStep_preserves_rcWithWorklist

/-- **Theorem 3b (Positive Soundness — Complete Termination of Cascading Drop)**:
    With `fuel ≥ rcSum h nextId`, `dropLoop` drains the entire drop worklist `W`
    to `[]` and terminates in a fully `WellFormed` quiescent state. -/
theorem dropLoop_complete_and_wellFormed (fuel : Nat) (h : Heap) (nextId : Nat)
    (env : Env) (W : List Nat)
    (hfuel : rcSum h nextId ≤ fuel)
    (hb : HeapBounded h nextId)
    (hdag : HeapDAG h)
    (hrc : RcWithWorklist h nextId env W) :
    ∃ h',
      dropLoop fuel h W = some (h', []) ∧
      WellFormed { heap := h', env := env, nextId := nextId } := by
  induction fuel generalizing h W with
  | zero =>
    cases W with
    | nil =>
      refine ⟨h, rfl, ⟨hb, hdag, (rcExact_iff_rcWithWorklist_nil _).2 hrc⟩⟩
    | cons p ws =>
      obtain ⟨h', W', _, _, _, _, hsum⟩ :=
        dropStep_preserves_rcWithWorklist h nextId env p ws hb hdag hrc
      omega
  | succ k ih =>
    cases W with
    | nil =>
      refine ⟨h, rfl, ⟨hb, hdag, (rcExact_iff_rcWithWorklist_nil _).2 hrc⟩⟩
    | cons p ws =>
      obtain ⟨h1, W1, hstep, hb1, hdag1, hrc1, hsum1⟩ :=
        dropStep_preserves_rcWithWorklist h nextId env p ws hb hdag hrc
      have hfuel1 : rcSum h1 nextId ≤ k := by omega
      obtain ⟨h', hloop, hwf'⟩ := ih h1 W1 hfuel1 hb1 hdag1 hrc1
      refine ⟨h', ?_, hwf'⟩
      simp [dropLoop, hstep, hloop]

/--
info: 'ZedVerify.FieldStealCowElideSound.dropLoop_complete_and_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.dropLoop_complete_and_wellFormed

/-- Drop the root reference in `slot` (`s1_rc_drop(slot)`): clears `slot` to
    `none` and runs cascading Perceus drop with exact fuel `rcSum s.heap s.nextId`. -/
def dropSlot (s : State) (slot : Nat) : Option State :=
  if slot < s.env.length then
    match slotGet s.env slot with
    | none => some s
    | some p =>
      let env' := slotSet s.env slot none
      match dropLoop (rcSum s.heap s.nextId) s.heap [p] with
      | some (h', []) => some { heap := h', env := env', nextId := s.nextId }
      | _ => none
  else none

/-- Naive load + dup (`IR_LOAD_I64(box, off)` followed by `s1_rc_dup(ld)`):
    always leaves the box intact and bumps `fp.rc` by `1` regardless of whether
    the container is unique or shared. -/
def loadDup (s : State) (boxSlot dstSlot fpos : Nat) : Option State :=
  if boxSlot < s.env.length ∧ dstSlot < s.env.length ∧ dstSlot ≠ boxSlot ∧
     slotGet s.env dstSlot = none then
    match slotGet s.env boxSlot with
    | none => none
    | some bp =>
      match s.heap bp with
      | some { kind := .box fs, .. } =>
        if fpos < fs.length then
          match slotGet fs fpos with
          | some fp =>
            match s.heap fp with
            | some fc =>
              let fc' : Cell := { rc := fc.rc + 1, kind := fc.kind }
              some {
                heap := heapUpdate s.heap fp (some fc')
                env := slotSet s.env dstSlot (some fp)
                nextId := s.nextId
              }
            | none => none
          | none => none
        else none
      | _ => none
  else none

/-- **Theorem 3c (Positive Soundness — `dropSlot` Preserves Well-Formedness)**:
    Dropping any valid root slot in a well-formed state always succeeds and
    preserves `WellFormed`. -/
theorem dropSlot_preserves_wellFormed (s : State) (slot : Nat) (hwf : WellFormed s)
    (hslot : slot < s.env.length) :
    ∃ s', dropSlot s slot = some s' ∧ WellFormed s' := by
  unfold dropSlot
  simp only [hslot, ↓reduceIte]
  cases hget : slotGet s.env slot with
  | none => exact ⟨s, rfl, hwf⟩
  | some p =>
    have hrcW : RcWithWorklist s.heap s.nextId (slotSet s.env slot none) [p] := by
      intro q
      have hroot := countOptPtr_slotSet s.env slot none q hslot
      rw [hget] at hroot
      simp only [optEq, reduceCtorEq, ↓reduceIte] at hroot
      have hrc_q := hwf.rcExact q
      dsimp only [rootRefs] at hrc_q ⊢
      by_cases hqp : q = p
      · subst hqp
        simp only [countPtr, ↓reduceIte] at hroot ⊢
        cases hq_eq : s.heap q with
        | none =>
          rw [hq_eq] at hrc_q; dsimp only at hrc_q
          omega
        | some cq =>
          rw [hq_eq] at hrc_q; dsimp only at hrc_q
          exact ⟨by omega, hrc_q.2⟩
      · have hne : (some p = some q) ↔ False := by simp [Ne.symm hqp]
        simp only [countPtr, show (p = q) ↔ False from ⟨fun h => hqp h.symm, False.elim⟩,
          hne, ↓reduceIte] at hroot ⊢
        cases hq_eq : s.heap q with
        | none =>
          rw [hq_eq] at hrc_q; dsimp only at hrc_q
          exact ⟨by omega, hrc_q.2, trivial⟩
        | some cq =>
          rw [hq_eq] at hrc_q; dsimp only at hrc_q
          exact ⟨by omega, hrc_q.2⟩
    obtain ⟨h', hloop, hwf'⟩ :=
      dropLoop_complete_and_wellFormed (rcSum s.heap s.nextId) s.heap s.nextId
        (slotSet s.env slot none) [p] (Nat.le_refl _) hwf.bounded hwf.dag hrcW
    refine ⟨{ heap := h', env := slotSet s.env slot none, nextId := s.nextId }, ?_, hwf'⟩
    simp [hloop]

/--
info: 'ZedVerify.FieldStealCowElideSound.dropSlot_preserves_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.dropSlot_preserves_wellFormed

/-- Helper: `loadDup` preserves `WellFormed`. -/
theorem loadDup_preserves_wellFormed (s s' : State) (boxSlot dstSlot fpos : Nat)
    (hwf : WellFormed s)
    (hstep : loadDup s boxSlot dstSlot fpos = some s') :
    WellFormed s' := by
  unfold loadDup at hstep
  split at hstep
  · rename_i hcond
    rcases hcond with ⟨_, hdst_lt, _, hdst_none⟩
    cases hbox_get : slotGet s.env boxSlot with
    | none => rw [hbox_get] at hstep; cases hstep
    | some bp =>
      rw [hbox_get] at hstep; dsimp only at hstep
      cases hbp : s.heap bp with
      | none => rw [hbp] at hstep; cases hstep
      | some b =>
        rw [hbp] at hstep
        cases b with
        | mk brc bkind =>
          cases bkind with
          | array _ _ => cases hstep
          | str _ => cases hstep
          | box fs =>
            dsimp only at hstep
            split at hstep
            · cases hfi : slotGet fs fpos with
              | none => rw [hfi] at hstep; cases hstep
              | some fp =>
                rw [hfi] at hstep; dsimp only at hstep
                cases hfp : s.heap fp with
                | none => rw [hfp] at hstep; cases hstep
                | some fc =>
                  rw [hfp] at hstep; dsimp only at hstep
                  cases hstep
                  have hfplt : fp < s.nextId := heapBounded_lt_of_some hwf.bounded hfp
                  constructor
                  · intro q hq; dsimp only at hq ⊢
                    have hne : q ≠ fp := by omega
                    rw [heapUpdate_ne s.heap fp q _ hne]
                    exact hwf.bounded q hq
                  · intro q c ch hq hch; dsimp only at hq ⊢
                    by_cases hqfp : q = fp
                    · subst hqfp
                      rw [heapUpdate_self] at hq
                      cases hq
                      exact hwf.dag q fc ch hfp hch
                    · rw [heapUpdate_ne s.heap fp q _ hqfp] at hq
                      exact hwf.dag q c ch hq hch
                  · intro p; dsimp only [rootRefs] at *
                    have hroot := countOptPtr_slotSet s.env dstSlot (some fp) p hdst_lt
                    rw [hdst_none] at hroot
                    simp only [optEq, reduceCtorEq, ↓reduceIte] at hroot
                    have hheap := heapRefs_update_of_lt s.heap s.nextId fp p
                      (some { rc := fc.rc + 1, kind := fc.kind }) hfplt
                    have hcell_eq :
                        cellRefs (heapUpdate s.heap fp (some { rc := fc.rc + 1, kind := fc.kind })) fp p =
                          cellRefs s.heap fp p := by
                      simp [cellRefs, heapUpdate_self, hfp]
                    rw [hcell_eq] at hheap
                    have hheap_eq :
                        heapRefs (heapUpdate s.heap fp (some { rc := fc.rc + 1, kind := fc.kind })) s.nextId p =
                          heapRefs s.heap s.nextId p := by omega
                    have hrc_p := hwf.rcExact p
                    dsimp only [rootRefs] at hrc_p ⊢
                    by_cases hpfp : p = fp
                    · subst hpfp
                      rw [heapUpdate_self, hheap_eq]
                      rw [hfp] at hrc_p; dsimp only at hrc_p ⊢
                      simp only [↓reduceIte] at hroot
                      exact ⟨by omega, by omega⟩
                    · rw [heapUpdate_ne s.heap fp p _ hpfp, hheap_eq]
                      have hne_pf : (some fp = some p) ↔ False := by simp [Ne.symm hpfp]
                      simp only [hne_pf, ↓reduceIte] at hroot
                      cases hp_eq : s.heap p with
                      | none =>
                        rw [hp_eq] at hrc_p; dsimp only at hrc_p
                        exact ⟨by omega, hrc_p.2⟩
                      | some cp =>
                        rw [hp_eq] at hrc_p; dsimp only at hrc_p
                        exact ⟨by omega, hrc_p.2⟩
            · cases hstep
  · cases hstep

/-- **Theorem 3d (Positive Soundness — Earliest Last-Use Drop Placement Unlocks Field Uniqueness)**:
    Even when a field `fp` (`rc = 1`, flat array `isRrb = false`) was extracted
    from a single-field unique box `bp` (`rc = 1`) via naive `loadDup` (bumping
    `fp.rc` to `2`), placing `dropSlot boxSlot` at its **earliest last use**
    (immediately after `loadDup`, BEFORE `cowArrSet`) frees `bp`, decrements
    `fp.rc` back to `1`, and enables zero-allocation in-place `cowArrSet`
    with `isRrb = false` (avoiding COW copy and RRB-tree demotion)! -/
theorem earliest_drop_unlocks_field_uniqueness (s : State) (hwf : WellFormed s)
    (boxSlot dstSlot bp fp idx : Nat) (val : Int) (elems : List Int)
    (hbox_lt : boxSlot < s.env.length)
    (hdst_lt : dstSlot < s.env.length)
    (hne : dstSlot ≠ boxSlot)
    (hdst_none : slotGet s.env dstSlot = none)
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hbp : s.heap bp = some { rc := 1, kind := .box [some fp] })
    (hfp : s.heap fp = some { rc := 1, kind := .array elems false })
    (hidx : idx < elems.length) :
    ∃ s1 s2 s3,
      loadDup s boxSlot dstSlot 0 = some s1 ∧
      dropSlot s1 boxSlot = some s2 ∧
      cowArrSet s2 dstSlot idx val = some s3 ∧
      WellFormed s3 ∧
      s3.heap bp = none ∧
      s3.heap fp = some { rc := 1, kind := .array (elems.set idx val) false } ∧
      s3.nextId = s.nextId := by
  have hfp_ne_bp : fp ≠ bp := by
    have hlt := hwf.dag bp { rc := 1, kind := .box [some fp] } fp hbp (by simp [kindChildren])
    omega
  let h1 := heapUpdate s.heap fp (some { rc := 2, kind := .array elems false })
  let env1 := slotSet s.env dstSlot (some fp)
  let s1 : State := { heap := h1, env := env1, nextId := s.nextId }
  have hstep1 : loadDup s boxSlot dstSlot 0 = some s1 := by
    unfold loadDup
    simp [hbox_lt, hdst_lt, hne, hdst_none, hbox_get, hbp, hfp, slotGet, s1, h1, env1]
  have hwf1 : WellFormed s1 :=
    loadDup_preserves_wellFormed s s1 boxSlot dstSlot 0 hwf hstep1
  have hbox1_lt : boxSlot < s1.env.length := by simp [s1, env1, slotSet_length, hbox_lt]
  have hbox1_get : slotGet s1.env boxSlot = some bp := by
    simp only [s1, env1]
    rw [slotGet_slotSet_ne _ dstSlot boxSlot _ (Ne.symm hne)]
    exact hbox_get
  have hbp1 : h1 bp = some { rc := 1, kind := .box [some fp] } := by
    simp [h1, heapUpdate_ne _ fp bp _ (Ne.symm hfp_ne_bp), hbp]
  have hfp1 : h1 fp = some { rc := 2, kind := .array elems false } := by
    simp [h1, heapUpdate_self]
  have hbplt : bp < s.nextId := heapBounded_lt_of_some hwf.bounded hbp
  have hfplt : fp < s.nextId := heapBounded_lt_of_some hwf.bounded hfp
  have hrcSum_ge : 2 ≤ rcSum h1 s.nextId := by
    have h1_upd := rcSum_update_of_lt h1 s.nextId bp none hbplt
    have hc_bp : cellRc h1 bp = 1 := by simp [cellRc, hbp1]
    have hc_bp0 : cellRc (heapUpdate h1 bp none) bp = 0 := by simp [cellRc, heapUpdate_self]
    have h2_upd := rcSum_update_of_lt (heapUpdate h1 bp none) s.nextId fp none hfplt
    have hc_fp : cellRc (heapUpdate h1 bp none) fp = 2 := by
      simp [cellRc, heapUpdate_ne _ bp fp _ hfp_ne_bp, hfp1]
    have hc_fp0 : cellRc (heapUpdate (heapUpdate h1 bp none) fp none) fp = 0 := by
      simp [cellRc, heapUpdate_self]
    rw [hc_bp, hc_bp0] at h1_upd
    rw [hc_fp, hc_fp0] at h2_upd
    omega
  obtain ⟨k, hk⟩ : ∃ k, rcSum h1 s.nextId = k + 2 := ⟨rcSum h1 s.nextId - 2, by omega⟩
  let h2a := heapUpdate h1 bp none
  let h2b := heapUpdate h2a fp (some { rc := 1, kind := .array elems false })
  have hdrop_loop : dropLoop (rcSum h1 s.nextId) h1 [bp] = some (h2b, []) := by
    rw [hk]
    have hds1 : dropStep h1 bp [] = some (h2a, [fp]) := by
      simp [dropStep, hbp1, kindChildren, h2a]
    have hds2 : dropStep h2a fp [] = some (h2b, []) := by
      have hfp2a : h2a fp = some { rc := 2, kind := .array elems false } := by
        simp [h2a, heapUpdate_ne _ bp fp _ hfp_ne_bp, hfp1]
      simp [dropStep, hfp2a, h2b]
    simp [dropLoop, hds1, hds2]
  let s2 : State := { heap := h2b, env := slotSet env1 boxSlot none, nextId := s.nextId }
  have hstep2 : dropSlot s1 boxSlot = some s2 := by
    unfold dropSlot
    simp [hbox1_lt, hbox1_get, s1, hdrop_loop, s2]
  have hwf2 : WellFormed s2 := by
    obtain ⟨s2', hds', hwf2'⟩ := dropSlot_preserves_wellFormed s1 boxSlot hwf1 hbox1_lt
    rw [hstep2] at hds'
    cases hds'
    exact hwf2'
  have hdst2_lt : dstSlot < s2.env.length := by
    simp [s2, env1, slotSet_length, hdst_lt]
  have hdst2_get : slotGet s2.env dstSlot = some fp := by
    simp only [s2, env1]
    rw [slotGet_slotSet_ne _ boxSlot dstSlot _ hne]
    exact slotGet_slotSet_self s.env dstSlot (some fp) hdst_lt
  have hfp2 : s2.heap fp = some { rc := 1, kind := .array elems false } := by
    simp [s2, h2b, heapUpdate_self]
  let s3 : State := {
    heap := heapUpdate s2.heap fp (some { rc := 1, kind := .array (elems.set idx val) false })
    env := s2.env
    nextId := s.nextId
  }
  have hstep3 : cowArrSet s2 dstSlot idx val = some s3 := by
    unfold cowArrSet
    simp [hdst2_lt, hdst2_get, hidx, heapUpdate_self, s3, s2, h2b]
  have hwf3 : WellFormed s3 :=
    cowArrSet_preserves_wellFormed s2 s3 dstSlot idx val hwf2 hstep3
  have hbp3 : s3.heap bp = none := by
    simp [s3, s2, h2b, h2a, heapUpdate_ne _ fp bp _ (Ne.symm hfp_ne_bp), heapUpdate_self]
  have hfp3 : s3.heap fp = some { rc := 1, kind := .array (elems.set idx val) false } := by
    simp [s3, heapUpdate_self]
  exact ⟨s1, s2, s3, hstep1, hstep2, hstep3, hwf3, hbp3, hfp3, rfl⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.earliest_drop_unlocks_field_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.earliest_drop_unlocks_field_uniqueness

/-- **Theorem 3e (Positive Soundness — Dead-Container Field-Stealing Rewrite Preserves Well-Formedness)**:
    Replacing `[loadDup boxSlot dstSlot fpos, dropSlot boxSlot]` with
    `[takeField boxSlot dstSlot fpos, dropSlot boxSlot]` always preserves
    `WellFormed` on every valid state. -/
theorem field_steal_rewrite_preserves_wellFormed (s s1 s2 : State)
    (boxSlot dstSlot fpos : Nat)
    (hwf : WellFormed s)
    (h1 : takeField s boxSlot dstSlot fpos = some s1)
    (h2 : dropSlot s1 boxSlot = some s2) :
    WellFormed s2 := by
  have hwf1 := takeField_preserves_wellFormed s s1 boxSlot dstSlot fpos hwf h1
  have hbox_lt : boxSlot < s1.env.length := by
    unfold dropSlot at h2
    split at h2
    · assumption
    · cases h2
  obtain ⟨s2', h2', hwf2'⟩ := dropSlot_preserves_wellFormed s1 boxSlot hwf1 hbox_lt
  rw [h2] at h2'
  cases h2'
  exact hwf2'

/--
info: 'ZedVerify.FieldStealCowElideSound.field_steal_rewrite_preserves_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.field_steal_rewrite_preserves_wellFormed

/-- Pointwise extensional equality of two machine states (`heap`, `env`, `nextId`). -/
def StateEq (s1 s2 : State) : Prop :=
  (∀ p, s1.heap p = s2.heap p) ∧ s1.env = s2.env ∧ s1.nextId = s2.nextId

/-- **Theorem 3f (Positive Soundness — Exact Semantic Equivalence on Unique Dying Containers)**:
    On a uniquely-owned single-field dying container (`rc(bp) == 1`, zero
    subsequent uses of `boxSlot`), the Beyond-Perceus #5 field-stealing sequence
    `[takeField boxSlot dstSlot 0, dropSlot boxSlot]` produces the **EXACT SAME**
    final machine state (pointwise identical heap, env, and `nextId`) as the
    unoptimized `[loadDup boxSlot dstSlot 0, dropSlot boxSlot]`, while doing
    ZERO RC bump and ZERO RC drop on the stolen field `fp`! -/
theorem field_steal_rewrite_unique_exact_equivalence (s : State) (hwf : WellFormed s)
    (boxSlot dstSlot bp fp : Nat) (fc : Cell)
    (hbox_lt : boxSlot < s.env.length)
    (hdst_lt : dstSlot < s.env.length)
    (hne : dstSlot ≠ boxSlot)
    (hdst_none : slotGet s.env dstSlot = none)
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hbp : s.heap bp = some { rc := 1, kind := .box [some fp] })
    (hfp : s.heap fp = some fc) :
    ∃ s_opt s_orig,
      (takeField s boxSlot dstSlot 0 >>= fun s1 => dropSlot s1 boxSlot) = some s_opt ∧
      (loadDup s boxSlot dstSlot 0 >>= fun s1 => dropSlot s1 boxSlot) = some s_orig ∧
      StateEq s_opt s_orig ∧
      WellFormed s_opt := by
  have hfp_ne_bp : fp ≠ bp := by
    have hlt := hwf.dag bp { rc := 1, kind := .box [some fp] } fp hbp (by simp [kindChildren])
    omega
  have hbplt : bp < s.nextId := heapBounded_lt_of_some hwf.bounded hbp
  have hfplt : fp < s.nextId := heapBounded_lt_of_some hwf.bounded hfp
  have hfc_pos : fc.rc > 0 := by
    have hrc := hwf.rcExact fp
    rw [hfp] at hrc; dsimp only at hrc
    exact hrc.2
  -- 1. Optimized path: takeField (zeroes slot 0) then dropSlot (frees bp in 1 step!)
  let h_o1 := heapUpdate s.heap bp (some { rc := 1, kind := .box [none] })
  let env1 := slotSet s.env dstSlot (some fp)
  let s_o1 : State := { heap := h_o1, env := env1, nextId := s.nextId }
  have htake : takeField s boxSlot dstSlot 0 = some s_o1 := by
    unfold takeField
    simp [hbox_lt, hdst_lt, hne, hdst_none, hbox_get, hbp, hfp, slotGet, slotSet, s_o1, h_o1, env1]
  have hsum_o1 : 1 ≤ rcSum h_o1 s.nextId := by
    have hu := rcSum_update_of_lt h_o1 s.nextId bp none hbplt
    have hc1 : cellRc h_o1 bp = 1 := by simp [cellRc, h_o1, heapUpdate_self]
    have hc0 : cellRc (heapUpdate h_o1 bp none) bp = 0 := by simp [cellRc, heapUpdate_self]
    rw [hc1, hc0] at hu
    omega
  obtain ⟨ko, hko⟩ : ∃ ko, rcSum h_o1 s.nextId = ko + 1 := ⟨rcSum h_o1 s.nextId - 1, by omega⟩
  have hdrop_o : dropLoop (rcSum h_o1 s.nextId) h_o1 [bp] = some (heapUpdate h_o1 bp none, []) := by
    rw [hko]
    have hds : dropStep h_o1 bp [] = some (heapUpdate h_o1 bp none, []) := by
      simp [dropStep, h_o1, heapUpdate_self, kindChildren]
    simp [dropLoop, hds]
  let s_opt : State := {
    heap := heapUpdate h_o1 bp none
    env := slotSet env1 boxSlot none
    nextId := s.nextId
  }
  have hbox1_lt : boxSlot < env1.length := by simp [env1, slotSet_length, hbox_lt]
  have hbox1_get : slotGet env1 boxSlot = some bp := by
    simp only [env1]
    rw [slotGet_slotSet_ne _ dstSlot boxSlot _ (Ne.symm hne)]
    exact hbox_get
  have hdrop_opt : dropSlot s_o1 boxSlot = some s_opt := by
    unfold dropSlot
    simp [s_o1, hbox1_lt, hbox1_get, hdrop_o, s_opt]
  -- 2. Unoptimized path: loadDup (bumps fp.rc to fc.rc + 1) then dropSlot (frees bp, decs fp back to fc.rc)
  let h_u1 := heapUpdate s.heap fp (some { rc := fc.rc + 1, kind := fc.kind })
  let s_u1 : State := { heap := h_u1, env := env1, nextId := s.nextId }
  have hload : loadDup s boxSlot dstSlot 0 = some s_u1 := by
    unfold loadDup
    simp [hbox_lt, hdst_lt, hne, hdst_none, hbox_get, hbp, hfp, slotGet, s_u1, h_u1, env1]
  have hbp_u1 : h_u1 bp = some { rc := 1, kind := .box [some fp] } := by
    simp [h_u1, heapUpdate_ne _ fp bp _ (Ne.symm hfp_ne_bp), hbp]
  have hfp_u1 : h_u1 fp = some { rc := fc.rc + 1, kind := fc.kind } := by
    simp [h_u1, heapUpdate_self]
  have hsum_u1 : 2 ≤ rcSum h_u1 s.nextId := by
    have hu1 := rcSum_update_of_lt h_u1 s.nextId bp none hbplt
    have hc1 : cellRc h_u1 bp = 1 := by simp [cellRc, hbp_u1]
    have hc0 : cellRc (heapUpdate h_u1 bp none) bp = 0 := by simp [cellRc, heapUpdate_self]
    have hu2 := rcSum_update_of_lt (heapUpdate h_u1 bp none) s.nextId fp none hfplt
    have hc2 : cellRc (heapUpdate h_u1 bp none) fp = fc.rc + 1 := by
      simp [cellRc, heapUpdate_ne _ bp fp _ hfp_ne_bp, hfp_u1]
    have hc20 : cellRc (heapUpdate (heapUpdate h_u1 bp none) fp none) fp = 0 := by
      simp [cellRc, heapUpdate_self]
    rw [hc1, hc0] at hu1
    rw [hc2, hc20] at hu2
    omega
  obtain ⟨ku, hku⟩ : ∃ ku, rcSum h_u1 s.nextId = ku + 2 := ⟨rcSum h_u1 s.nextId - 2, by omega⟩
  have hfc1_ne1 : (fc.rc + 1 == 1) = false := by
    cases h : (fc.rc + 1 == 1)
    · rfl
    · have : fc.rc + 1 = 1 := by simpa using h
      omega
  let h_u2a := heapUpdate h_u1 bp none
  let h_u2b := heapUpdate h_u2a fp (some { rc := fc.rc + 1 - 1, kind := fc.kind })
  have hdrop_u : dropLoop (rcSum h_u1 s.nextId) h_u1 [bp] = some (h_u2b, []) := by
    rw [hku]
    have hds1 : dropStep h_u1 bp [] = some (h_u2a, [fp]) := by
      simp [dropStep, hbp_u1, kindChildren, h_u2a]
    have hds2 : dropStep h_u2a fp [] = some (h_u2b, []) := by
      have hfp_u2a : h_u2a fp = some { rc := fc.rc + 1, kind := fc.kind } := by
        simp [h_u2a, heapUpdate_ne _ bp fp _ hfp_ne_bp, hfp_u1]
      simp [dropStep, hfp_u2a, hfc1_ne1, h_u2b]
    simp [dropLoop, hds1, hds2]
  let s_orig : State := {
    heap := h_u2b
    env := slotSet env1 boxSlot none
    nextId := s.nextId
  }
  have hdrop_orig : dropSlot s_u1 boxSlot = some s_orig := by
    unfold dropSlot
    simp [s_u1, hbox1_lt, hbox1_get, hdrop_u, s_orig]
  -- 3. Prove pointwise StateEq s_opt s_orig
  have heq : StateEq s_opt s_orig := by
    refine ⟨?_, rfl, rfl⟩
    intro p
    by_cases hpbp : p = bp
    · subst hpbp
      simp [s_opt, s_orig, h_u2b, h_u2a, heapUpdate_self, heapUpdate_ne _ fp p _ (Ne.symm hfp_ne_bp)]
    · by_cases hpfp : p = fp
      · subst hpfp
        simp [s_opt, s_orig, h_o1, h_u2b, heapUpdate_ne _ bp p _ hfp_ne_bp, heapUpdate_self, hfp]
      · simp [s_opt, s_orig, h_o1, h_u2b, h_u2a, h_u1,
          heapUpdate_ne _ bp p _ hpbp, heapUpdate_ne _ fp p _ hpfp]
  refine ⟨s_opt, s_orig, ?_, ?_, heq,
    field_steal_rewrite_preserves_wellFormed s s_o1 s_opt boxSlot dstSlot 0 hwf htake hdrop_opt⟩
  · simp [Bind.bind, Option.bind, htake, hdrop_opt]
  · simp [Bind.bind, Option.bind, hload, hdrop_orig]

/--
info: 'ZedVerify.FieldStealCowElideSound.field_steal_rewrite_unique_exact_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.field_steal_rewrite_unique_exact_equivalence

/-- **Theorem 3g (Positive Soundness — Exact Semantic Equivalence on Shared Containers)**:
    When `rc(bp) > 1` (container is shared), `takeField` takes the exact same
    dup branch as `loadDup`, so `[takeField, dropSlot]` and `[loadDup, dropSlot]`
    produce literally identical states for ANY field layout `fs` and `fpos`. -/
theorem field_steal_rewrite_shared_exact_equivalence (s : State)
    (boxSlot dstSlot fpos bp brc : Nat) (fs : List (Option Nat))
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hbp : s.heap bp = some { rc := brc, kind := .box fs })
    (hshared : brc > 1) :
    (takeField s boxSlot dstSlot fpos >>= fun s1 => dropSlot s1 boxSlot) =
    (loadDup s boxSlot dstSlot fpos >>= fun s1 => dropSlot s1 boxSlot) := by
  have hbrc_ne1 : brc ≠ 1 := by omega
  have hsame : takeField s boxSlot dstSlot fpos = loadDup s boxSlot dstSlot fpos := by
    unfold takeField loadDup
    split
    · simp only [hbox_get, hbp]
      split
      · cases hfi : slotGet fs fpos with
        | none => rfl
        | some fp =>
          dsimp only
          cases hfp : s.heap fp with
          | none => rfl
          | some fc =>
            simp [hbrc_ne1]
      · rfl
    · rfl
  rw [hsame]

/--
info: 'ZedVerify.FieldStealCowElideSound.field_steal_rewrite_shared_exact_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.field_steal_rewrite_shared_exact_equivalence

/-- **Theorem 3h (Positive Soundness — Unified Dead-Container Field-Stealing Soundness)**:
    Combining unique (`rc(bp) == 1`) and shared (`rc(bp) > 1`) cases: for ANY
    well-formed state where `bp` is a live single-field boxed struct (`rc ≥ 1`),
    replacing `[loadDup, dropSlot]` with `[takeField, dropSlot]` always succeeds,
    preserves `WellFormed`, and produces an extensionally identical final state! -/
theorem field_steal_rewrite_exact_equivalence (s : State) (hwf : WellFormed s)
    (boxSlot dstSlot bp fp brc : Nat) (fc : Cell)
    (hbox_lt : boxSlot < s.env.length)
    (hdst_lt : dstSlot < s.env.length)
    (hne : dstSlot ≠ boxSlot)
    (hdst_none : slotGet s.env dstSlot = none)
    (hbox_get : slotGet s.env boxSlot = some bp)
    (hbp : s.heap bp = some { rc := brc, kind := .box [some fp] })
    (hfp : s.heap fp = some fc) :
    ∃ s_opt s_orig,
      (takeField s boxSlot dstSlot 0 >>= fun s1 => dropSlot s1 boxSlot) = some s_opt ∧
      (loadDup s boxSlot dstSlot 0 >>= fun s1 => dropSlot s1 boxSlot) = some s_orig ∧
      StateEq s_opt s_orig ∧
      WellFormed s_opt := by
  have hbrc_pos : brc > 0 := by
    have hrc := hwf.rcExact bp
    rw [hbp] at hrc; dsimp only at hrc
    exact hrc.2
  by_cases hbrc1 : brc = 1
  · subst hbrc1
    exact field_steal_rewrite_unique_exact_equivalence s hwf boxSlot dstSlot bp fp fc
      hbox_lt hdst_lt hne hdst_none hbox_get hbp hfp
  · have hshared : brc > 1 := by omega
    have hload : loadDup s boxSlot dstSlot 0 =
        some {
          heap := heapUpdate s.heap fp (some { rc := fc.rc + 1, kind := fc.kind })
          env := slotSet s.env dstSlot (some fp)
          nextId := s.nextId
        } := by
      unfold loadDup
      simp [hbox_lt, hdst_lt, hne, hdst_none, hbox_get, hbp, hfp, slotGet]
    have hwf1 := loadDup_preserves_wellFormed s _ boxSlot dstSlot 0 hwf hload
    have hbox1_lt : boxSlot < (slotSet s.env dstSlot (some fp)).length := by
      rw [slotSet_length]; exact hbox_lt
    obtain ⟨s_orig, hdrop, hwf_orig⟩ := dropSlot_preserves_wellFormed _ boxSlot hwf1 hbox1_lt
    have heq_bind := field_steal_rewrite_shared_exact_equivalence s boxSlot dstSlot 0 bp brc
      [some fp] hbox_get hbp hshared
    have hright : (loadDup s boxSlot dstSlot 0 >>= fun s1 => dropSlot s1 boxSlot) = some s_orig := by
      simp [Bind.bind, Option.bind, hload, hdrop]
    refine ⟨s_orig, s_orig, heq_bind.trans hright, hright, ⟨fun _ => rfl, rfl, rfl⟩, hwf_orig⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.field_steal_rewrite_exact_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.field_steal_rewrite_exact_equivalence


/-! ============================================================================
    Part 4: Fail-Closed Negative Controls (Concrete Counterexamples)
    ============================================================================ -/

/-- Buggy `s1_box_take_field` that OMITS the `b.rc == 1` uniqueness guard and
    unconditionally zeroes `fields[fpos]` even on shared containers (`b.rc > 1`). -/
def buggyUncheckedTakeField (s : State) (boxSlot dstSlot fpos : Nat) : Option State :=
  if boxSlot < s.env.length ∧ dstSlot < s.env.length ∧ dstSlot ≠ boxSlot ∧
     slotGet s.env dstSlot = none then
    match slotGet s.env boxSlot with
    | none => none
    | some bp =>
      match s.heap bp with
      | some { rc := brc, kind := .box fs } =>
        if fpos < fs.length then
          match slotGet fs fpos with
          | some fp =>
            let b' : Cell := { rc := brc, kind := .box (slotSet fs fpos none) }
            some {
              heap := heapUpdate s.heap bp (some b')
              env := slotSet s.env dstSlot (some fp)
              nextId := s.nextId
            }
          | none => none
        else none
      | _ => none
  else none

/-- Concrete shared-container state:
    - Cell 0: flat array `[10, 20]` with `rc = 1`
    - Cell 1: boxed struct `[some 0]` with `rc = 2`
    - `env = [some 1, some 1, none]` (slot 0 = `box`, slot 1 = `otherReader`, slot 2 = `dst`). -/
def sharedBoxState : State :=
  {
    heap := fun p =>
      if p = 0 then some { rc := 1, kind := .array [10, 20] false }
      else if p = 1 then some { rc := 2, kind := .box [some 0] }
      else none
    env := [some 1, some 1, none]
    nextId := 2
  }

/-- **Theorem 4a (Negative Control 1 — Omitting `rc(box) == 1` Guard Corrupts Shared Reader)**:
    In `sharedBoxState`, `otherReader` (slot 1) initially reads `some [10, 20]`.
    Running `buggyUncheckedTakeField` on slot 0 zeroes the shared container's
    field slot, destroying `otherReader`'s view (it now reads `none`!). -/
theorem neg_unchecked_steal_on_shared_box_corrupts_reader :
    readBoxArrayField sharedBoxState 1 0 = some [10, 20] ∧
    ∃ s',
      buggyUncheckedTakeField sharedBoxState 0 2 0 = some s' ∧
      readBoxArrayField s' 1 0 = none := by
  refine ⟨rfl, ?_⟩
  refine ⟨_, rfl, rfl⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.neg_unchecked_steal_on_shared_box_corrupts_reader' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.neg_unchecked_steal_on_shared_box_corrupts_reader

/-- Concrete unique-container state:
    - Cell 0: flat array `[10, 20]` with `rc = 1`
    - Cell 1: boxed struct `[some 0]` with `rc = 1`
    - `env = [some 1, none]` (slot 0 = `box`, slot 1 = `dst`). -/
def uniqueBoxState : State :=
  {
    heap := fun p =>
      if p = 0 then some { rc := 1, kind := .array [10, 20] false }
      else if p = 1 then some { rc := 1, kind := .box [some 0] }
      else none
    env := [some 1, none]
    nextId := 2
  }

/-- **Theorem 4b (Negative Control 2 — Stealing When Container Has a Subsequent Read Fails)**:
    If the compiler steals field 0 from `uniqueBoxState` (`rc == 1`) while slot 0
    still has a subsequent read of field 0 (violating the "zero subsequent uses"
    guard), the subsequent read observes `none` instead of `some [10, 20]`. -/
theorem neg_steal_with_subsequent_use_reads_null :
    readBoxArrayField uniqueBoxState 0 0 = some [10, 20] ∧
    ∃ s',
      takeField uniqueBoxState 0 1 0 = some s' ∧
      readBoxArrayField s' 0 0 = none := by
  refine ⟨rfl, ?_⟩
  refine ⟨_, rfl, rfl⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.neg_steal_with_subsequent_use_reads_null' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.neg_steal_with_subsequent_use_reads_null

/-- **Theorem 4c (Negative Control 3 — Premature Drop Before Last Use Fails)**:
    If `dropSlot` is placed BEFORE the last use of `box` (`loadDup`), `box` and
    its owned array are freed prematurely, causing the subsequent `loadDup` to
    fail (`none`) instead of succeeding. -/
theorem neg_premature_drop_before_last_use_fails :
    ∃ s',
      dropSlot uniqueBoxState 0 = some s' ∧
      s'.heap 1 = none ∧
      s'.heap 0 = none ∧
      loadDup s' 0 1 0 = none := by
  refine ⟨_, rfl, rfl, rfl, rfl⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.neg_premature_drop_before_last_use_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.neg_premature_drop_before_last_use_fails

/-- **Theorem 4d (Negative Control 4 — Delayed Drop Without Field Stealing Forces COW Copy & RRB-Tree Demotion)**:
    Without Beyond-Perceus #5 field stealing AND with `dropSlot` delayed until
    after `cowArrSet`, `loadDup` bumps the flat array's `rc` from `1` to `2`,
    forcing `cowArrSet` to allocate a fresh copy (`nextId = 3 > 2`) and demote
    the array to `isRrb = true`! -/
theorem neg_delayed_drop_without_steal_forces_cow_demotion :
    ∃ s1 s2,
      loadDup uniqueBoxState 0 1 0 = some s1 ∧
      cowArrSet s1 1 0 99 = some s2 ∧
      s2.nextId = 3 ∧
      s2.heap 2 = some { rc := 1, kind := .array [99, 20] true } := by
  refine ⟨_, _, rfl, rfl, rfl, rfl⟩

/--
info: 'ZedVerify.FieldStealCowElideSound.neg_delayed_drop_without_steal_forces_cow_demotion' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FieldStealCowElideSound.neg_delayed_drop_without_steal_forces_cow_demotion

end ZedVerify.FieldStealCowElideSound
