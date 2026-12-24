/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Beyond-Perceus #6 — Dominated-Lifetime Zero-Copy BorrowedSlice Elision
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DominatedBorrowSliceSound.lean

  Complete zero-trust, zero-import formal proofs covering Beyond-Perceus #6
  Dominated-Lifetime Zero-Copy BorrowedSlice Elision plus explicit fail-closed
  negative-control counterexample theorems:

    Part 1 — Array Ownership, Bit-Exact Slice Model `[lo, hi)` & Sub-Slicing
      - `sliceList_length`
      - `sliceList_getElem?_lt`
      - `sliceList_getElem?_ge`
      - `sliceList_subslice`
      - `listSet_length`
      - `listSet_getElem?_ne`
      - `listSet_getElem?_eq`

    Part 2 — Operational Semantics: BorrowedSlice, Materialized Copy & Refcounted Slice
      - Models heap-allocated arrays with exact Perceus reference counts (`rc : Nat`)
        and bit-exact 64-bit word payloads (`List UInt64`).
      - Models execution traces with `dup`, `drop`, `writeElem`, `allocArray`,
        `readSlice`, and `nop`, tracking exact `(allocs, dups, drops)` ledgers.
      - Models the static Beyond-Perceus #6 certificate:
          * `BoundsValid` (`0 ≤ lo ≤ hi ≤ parent.data.length`, `parent.rc ≥ 1`)
          * `ParentLiveDominated` (all slice uses dominated by parent's live region)
          * `ZeroAliasingWrites` and generalized `ZeroOverlappingWrites`
          * `FreshCopyAddr` (copy buffer disjoint from program trace)

    Part 3 — Core Soundness Theorems
      - `parent_invariance_under_dominated_window`
      - `borrowed_slice_bit_identical_to_copy`
      - `borrowed_slice_matches_rc_slice_zero_extra_rc_ops`
      - `borrowed_slice_bounds_exact`
      - `nested_subslice_sound`
      - `dominated_borrow_slice_elision_sound` (Master End-to-End Theorem)

    Part 4 — Fail-Closed Negative Controls
      - `neg_early_parent_drop_dangles`
      - `neg_aliasing_write_corrupts_slice`
      - `neg_invalid_bounds_hi_gt_len`
      - `neg_unbalanced_dup_leaks_refcount`

    Part 5 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DominatedBorrowSliceSound.lean
-/

namespace ZedVerify.DominatedBorrowSliceSound

/-! ============================================================================
    Part 1: Array Ownership, Bit-Exact Slice Model `[lo, hi)` & Sub-Slicing
    ============================================================================ -/

/-- A heap-allocated array object with exact Perceus reference count `rc`
    and bit-exact 64-bit word payload `data`. -/
structure ArrayObj where
  rc : Nat
  data : List UInt64
  deriving DecidableEq, Repr

/-- Total map from heap address to optional live array object. -/
abbrev Heap := Nat → Option ArrayObj

/-- Pointwise heap update at address `p`. -/
def heapUpdate (h : Heap) (p : Nat) (v : Option ArrayObj) : Heap :=
  fun q => if q = p then v else h q

theorem heapUpdate_eq (h : Heap) (p : Nat) (v : Option ArrayObj) :
    heapUpdate h p v p = v := by
  simp [heapUpdate]

theorem heapUpdate_ne (h : Heap) (p q : Nat) (v : Option ArrayObj) (hne : q ≠ p) :
    heapUpdate h p v q = h q := by
  simp [heapUpdate, hne]

/-- Zero-copy borrowed slice descriptor `{ parent, lo, hi }` over `[lo, hi)`. -/
structure BorrowedSlice where
  parent : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Slice length `hi - lo`. -/
def BorrowedSlice.len (s : BorrowedSlice) : Nat :=
  s.hi - s.lo

/-- Nested zero-copy sub-slice `[subLo, subHi)` of an existing `BorrowedSlice`. -/
def BorrowedSlice.subslice (s : BorrowedSlice) (subLo subHi : Nat) : BorrowedSlice :=
  { parent := s.parent, lo := s.lo + subLo, hi := s.lo + subHi }

/-- Outcome of reading a 64-bit word from a slice.
    Explicitly distinguishes valid word reads, bounds violations, and dangling UAF. -/
inductive ReadOutcome where
  | ok (word : UInt64)
  | outOfBounds
  | dangling
  deriving DecidableEq, Repr

/-- Pure list slice `[lo, hi)` matching array copy semantics. -/
def sliceList (xs : List UInt64) (lo hi : Nat) : List UInt64 :=
  (xs.drop lo).take (hi - lo)

/-- Functional element update at index `i` of a `List UInt64`. -/
def listSet : List UInt64 → Nat → UInt64 → List UInt64
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

theorem listSet_length (xs : List UInt64) (i : Nat) (v : UInt64) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases i with
    | zero => simp [listSet]
    | succ n => simp [listSet, ih]

theorem listSet_getElem?_eq (xs : List UInt64) (i : Nat) (v : UInt64) (h : i < xs.length) :
    (listSet xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [listSet]
    | succ n =>
      simp only [listSet, List.getElem?_cons_succ]
      exact ih n (by simp at h; omega)

theorem listSet_getElem?_ne (xs : List UInt64) (i j : Nat) (v : UInt64) (hne : j ≠ i) :
    (listSet xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => simp [listSet]
    | succ n =>
      cases j with
      | zero => simp [listSet]
      | succ m =>
        simp only [listSet, List.getElem?_cons_succ]
        exact ih n m (by omega)

theorem sliceList_length (xs : List UInt64) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ xs.length) :
    (sliceList xs lo hi).length = hi - lo := by
  simp only [sliceList, List.length_take, List.length_drop]
  omega

theorem sliceList_getElem?_lt (xs : List UInt64) (lo hi i : Nat)
    (hlt : i < hi - lo) :
    (sliceList xs lo hi)[i]? = xs[lo + i]? := by
  simp only [sliceList, List.getElem?_take, List.getElem?_drop, hlt, ↓reduceIte]

theorem sliceList_getElem?_ge (xs : List UInt64) (lo hi i : Nat)
    (hge : hi - lo ≤ i) :
    (sliceList xs lo hi)[i]? = none := by
  have hnot : ¬ (i < hi - lo) := by omega
  simp only [sliceList, List.getElem?_take, hnot, ↓reduceIte]

theorem sliceList_subslice (xs : List UInt64) (lo hi subLo subHi : Nat)
    (hsub : subHi ≤ hi - lo) :
    sliceList (sliceList xs lo hi) subLo subHi = sliceList xs (lo + subLo) (lo + subHi) := by
  apply List.ext_getElem?
  intro i
  by_cases h1 : i < subHi - subLo
  · have h2 : i < (lo + subHi) - (lo + subLo) := by omega
    have h3 : subLo + i < hi - lo := by omega
    rw [sliceList_getElem?_lt _ subLo subHi i h1]
    rw [sliceList_getElem?_lt xs lo hi (subLo + i) h3]
    rw [sliceList_getElem?_lt xs (lo + subLo) (lo + subHi) i h2]
    congr 1
    omega
  · have h2 : (lo + subHi) - (lo + subLo) ≤ i := by omega
    have h1' : subHi - subLo ≤ i := by omega
    rw [sliceList_getElem?_ge _ subLo subHi i h1']
    rw [sliceList_getElem?_ge xs (lo + subLo) (lo + subHi) i h2]

/-! ============================================================================
    Part 2: Operational Semantics: BorrowedSlice, Materialized Copy & RC Slice
    ============================================================================ -/

/-- Exact Perceus allocation and reference-count operation ledger. -/
structure RcMetrics where
  allocs : Nat := 0
  dups : Nat := 0
  drops : Nat := 0
  deriving DecidableEq, Repr

/-- Operations that may occur inside a slice's lifetime region. -/
inductive StepOp where
  | dup (p : Nat)
  | drop (p : Nat)
  | writeElem (p : Nat) (idx : Nat) (val : UInt64)
  | allocArray (p : Nat) (data : List UInt64)
  | readSlice (idx : Nat)
  | nop
  deriving DecidableEq, Repr

/-- Read element `idx` through a zero-copy `BorrowedSlice`. -/
def readBorrowed (h : Heap) (s : BorrowedSlice) (idx : Nat) : ReadOutcome :=
  match h s.parent with
  | none => .dangling
  | some obj =>
    if idx < s.len then
      match obj.data[s.lo + idx]? with
      | some w => .ok w
      | none => .outOfBounds
    else
      .outOfBounds

/-- Read element `idx` through a materialized heap-allocated copy at `copyAddr`. -/
def readCopied (h : Heap) (copyAddr : Nat) (idx : Nat) : ReadOutcome :=
  match h copyAddr with
  | none => .dangling
  | some obj =>
    match obj.data[idx]? with
    | some w => .ok w
    | none => .outOfBounds

/-- Apply a single Perceus `dup` to address `p`. -/
def applyDup (h : Heap) (p : Nat) : Heap :=
  match h p with
  | none => h
  | some obj => heapUpdate h p (some { obj with rc := obj.rc + 1 })

/-- Apply a single Perceus `drop` to address `p` (frees cell when `rc ≤ 1`). -/
def applyDrop (h : Heap) (p : Nat) : Heap :=
  match h p with
  | none => h
  | some obj =>
    if obj.rc ≤ 1 then
      heapUpdate h p none
    else
      heapUpdate h p (some { obj with rc := obj.rc - 1 })

/-- Apply an element write `p[idx] := val` on a live array. -/
def applyWrite (h : Heap) (p : Nat) (idx : Nat) (val : UInt64) : Heap :=
  match h p with
  | none => h
  | some obj => heapUpdate h p (some { obj with data := listSet obj.data idx val })

/-- Allocate a fresh array at `p` with `rc = 1`. -/
def applyAlloc (h : Heap) (p : Nat) (data : List UInt64) : Heap :=
  heapUpdate h p (some { rc := 1, data := data })

theorem applyDup_ne (h : Heap) (p q : Nat) (hne : q ≠ p) :
    applyDup h p q = h q := by
  unfold applyDup
  cases h p with
  | none => rfl
  | some _ => exact heapUpdate_ne h p q _ hne

theorem applyDrop_ne (h : Heap) (p q : Nat) (hne : q ≠ p) :
    applyDrop h p q = h q := by
  unfold applyDrop
  cases h p with
  | none => rfl
  | some obj =>
    by_cases hle : obj.rc ≤ 1
    · simp only [hle, ↓reduceIte]; exact heapUpdate_ne h p q none hne
    · simp only [hle, ↓reduceIte]; exact heapUpdate_ne h p q _ hne

theorem applyWrite_ne (h : Heap) (p q idx : Nat) (val : UInt64) (hne : q ≠ p) :
    applyWrite h p idx val q = h q := by
  unfold applyWrite
  cases h p with
  | none => rfl
  | some _ => exact heapUpdate_ne h p q _ hne

theorem applyAlloc_ne (h : Heap) (p q : Nat) (data : List UInt64) (hne : q ≠ p) :
    applyAlloc h p data q = h q :=
  heapUpdate_ne h p q _ hne

/-- Machine state during trace execution. -/
structure ExecState where
  heap : Heap
  metrics : RcMetrics
  reads : List ReadOutcome

/-- Single-step operational semantics parameterized by a slice read function. -/
def stepWith (reader : Heap → Nat → ReadOutcome) (st : ExecState) (op : StepOp) : ExecState :=
  match op with
  | .dup p =>
    { st with
      heap := applyDup st.heap p
      metrics := { st.metrics with dups := st.metrics.dups + 1 } }
  | .drop p =>
    { st with
      heap := applyDrop st.heap p
      metrics := { st.metrics with drops := st.metrics.drops + 1 } }
  | .writeElem p idx val =>
    { st with
      heap := applyWrite st.heap p idx val }
  | .allocArray p data =>
    { st with
      heap := applyAlloc st.heap p data
      metrics := { st.metrics with allocs := st.metrics.allocs + 1 } }
  | .readSlice idx =>
    { st with
      reads := st.reads ++ [reader st.heap idx] }
  | .nop => st

/-- Execute a full trace of operations. -/
def execWith (reader : Heap → Nat → ReadOutcome) (st : ExecState) : List StepOp → ExecState
  | [] => st
  | op :: ops => execWith reader (stepWith reader st op) ops

/-- End-to-end execution under Beyond-Perceus #6 Zero-Copy `BorrowedSlice`:
    - 0 allocations on slice creation
    - 0 dups on slice creation
    - 0 drops on slice end-of-life. -/
def runBorrowedSlice (h0 : Heap) (s : BorrowedSlice) (trace : List StepOp) : ExecState :=
  execWith (fun h idx => readBorrowed h s idx) { heap := h0, metrics := {}, reads := [] } trace

/-- End-to-end execution under Materialized-Copy Slice baseline:
    - +1 heap allocation at `copyAddr` with `rc = 1` and `data = sliceList parent.data lo hi`
    - Executes `trace` reading from `copyAddr`
    - +1 Perceus drop of `copyAddr` at slice end-of-life. -/
def runCopiedSlice (h0 : Heap) (s : BorrowedSlice) (copyAddr : Nat) (trace : List StepOp) :
    ExecState :=
  let sliceData :=
    match h0 s.parent with
    | none => []
    | some obj => sliceList obj.data s.lo s.hi
  let initState : ExecState :=
    { heap := applyAlloc h0 copyAddr sliceData
      metrics := { allocs := 1, dups := 0, drops := 0 }
      reads := [] }
  let midState := execWith (fun h idx => readCopied h copyAddr idx) initState trace
  { midState with
    heap := applyDrop midState.heap copyAddr
    metrics := { midState.metrics with drops := midState.metrics.drops + 1 } }

/-- End-to-end execution under Refcounted-Borrow Slice baseline (without Beyond-Perceus #6):
    - +1 Perceus `dup(parent)` on slice creation
    - Executes `trace` reading from `parent`
    - +1 Perceus `drop(parent)` at slice end-of-life. -/
def runRcSlice (h0 : Heap) (s : BorrowedSlice) (trace : List StepOp) : ExecState :=
  let initState : ExecState :=
    { heap := applyDup h0 s.parent
      metrics := { allocs := 0, dups := 1, drops := 0 }
      reads := [] }
  let midState := execWith (fun h idx => readBorrowed h s idx) initState trace
  { midState with
    heap := applyDrop midState.heap s.parent
    metrics := { midState.metrics with drops := midState.metrics.drops + 1 } }

/-! ### Static Analysis Certificate Predicates (Beyond-Perceus #6) -/

/-- Valid parent ownership and slice bounds `[lo, hi)` at slice creation. -/
def BoundsValid (h : Heap) (s : BorrowedSlice) : Prop :=
  ∃ obj, h s.parent = some obj ∧ obj.rc ≥ 1 ∧ s.lo ≤ s.hi ∧ s.hi ≤ obj.data.length

/-- Dominance of all slice uses by parent's live region:
    starting from `rc ≥ 1`, every operation in `trace` keeps `parent` strictly live
    (`rc ≥ 1`) and never overwrites `parent` with a fresh allocation. -/
def ParentLiveDominated (parent : Nat) : Nat → List StepOp → Prop
  | rc, [] => rc ≥ 1
  | rc, .dup p :: ops =>
    rc ≥ 1 ∧ ParentLiveDominated parent (if p = parent then rc + 1 else rc) ops
  | rc, .drop p :: ops =>
    rc ≥ 1 ∧ (p = parent → rc ≥ 2) ∧
      ParentLiveDominated parent (if p = parent then rc - 1 else rc) ops
  | rc, .allocArray p _ :: ops =>
    rc ≥ 1 ∧ p ≠ parent ∧ ParentLiveDominated parent rc ops
  | rc, .writeElem _ _ _ :: ops =>
    rc ≥ 1 ∧ ParentLiveDominated parent rc ops
  | rc, .readSlice _ :: ops =>
    rc ≥ 1 ∧ ParentLiveDominated parent rc ops
  | rc, .nop :: ops =>
    rc ≥ 1 ∧ ParentLiveDominated parent rc ops

/-- Sufficient syntactic condition: `parent` is never dropped or re-allocated in `trace`. -/
def NoParentDropOrRealloc (parent : Nat) : List StepOp → Prop
  | [] => True
  | .drop p :: ops => p ≠ parent ∧ NoParentDropOrRealloc parent ops
  | .allocArray p _ :: ops => p ≠ parent ∧ NoParentDropOrRealloc parent ops
  | _ :: ops => NoParentDropOrRealloc parent ops

/-- `NoParentDropOrRealloc` directly implies `ParentLiveDominated` for any `rc ≥ 1`. -/
theorem noParentDropOrRealloc_implies_dominated (parent rc : Nat) (trace : List StepOp)
    (hrc : rc ≥ 1) (hno : NoParentDropOrRealloc parent trace) :
    ParentLiveDominated parent rc trace := by
  induction trace generalizing rc with
  | nil => exact hrc
  | cons op ops ih =>
    cases op with
    | dup p =>
      refine ⟨hrc, ih (if p = parent then rc + 1 else rc) ?_ hno⟩
      split <;> omega
    | drop p =>
      rcases hno with ⟨hne, hrest⟩
      refine ⟨hrc, fun heq => absurd heq hne, ?_⟩
      simp only [hne, ↓reduceIte]
      exact ih rc hrc hrest
    | allocArray p _ =>
      rcases hno with ⟨hne, hrest⟩
      exact ⟨hrc, hne, ih rc hrc hrest⟩
    | writeElem _ _ _ => exact ⟨hrc, ih rc hrc hno⟩
    | readSlice _ => exact ⟨hrc, ih rc hrc hno⟩
    | nop => exact ⟨hrc, ih rc hrc hno⟩

/-- Zero aliasing writes to `parent` anywhere in `trace`. -/
def ZeroAliasingWrites (parent : Nat) : List StepOp → Prop
  | [] => True
  | .writeElem p _ _ :: ops => p ≠ parent ∧ ZeroAliasingWrites parent ops
  | _ :: ops => ZeroAliasingWrites parent ops

/-- Generalized non-overlapping writes: any write to `parent` must target an index
    strictly outside `[lo, hi)`. -/
def ZeroOverlappingWrites (s : BorrowedSlice) : List StepOp → Prop
  | [] => True
  | .writeElem p idx _ :: ops =>
    (p = s.parent → idx < s.lo ∨ s.hi ≤ idx) ∧ ZeroOverlappingWrites s ops
  | _ :: ops => ZeroOverlappingWrites s ops

/-- `ZeroAliasingWrites` immediately implies `ZeroOverlappingWrites`. -/
theorem zeroAliasingWrites_implies_nonOverlapping (s : BorrowedSlice) (trace : List StepOp)
    (hz : ZeroAliasingWrites s.parent trace) :
    ZeroOverlappingWrites s trace := by
  induction trace with
  | nil => trivial
  | cons op ops ih =>
    cases op with
    | writeElem p idx val =>
      rcases hz with ⟨hne, hrest⟩
      exact ⟨fun heq => absurd heq hne, ih hrest⟩
    | dup _ | drop _ | allocArray _ _ | readSlice _ | nop =>
      exact ih hz

/-- Address `addr` is never referenced by any operation in `trace`. -/
def TraceDisjointFrom (addr : Nat) : List StepOp → Prop
  | [] => True
  | .dup p :: ops => p ≠ addr ∧ TraceDisjointFrom addr ops
  | .drop p :: ops => p ≠ addr ∧ TraceDisjointFrom addr ops
  | .writeElem p _ _ :: ops => p ≠ addr ∧ TraceDisjointFrom addr ops
  | .allocArray p _ :: ops => p ≠ addr ∧ TraceDisjointFrom addr ops
  | .readSlice _ :: ops => TraceDisjointFrom addr ops
  | .nop :: ops => TraceDisjointFrom addr ops

/-- Address `copyAddr` is fresh (distinct from `parent`, unallocated in `h0`, and
    never referenced by any operation in `trace`). -/
def FreshCopyAddr (h0 : Heap) (parent copyAddr : Nat) (trace : List StepOp) : Prop :=
  copyAddr ≠ parent ∧ h0 copyAddr = none ∧ TraceDisjointFrom copyAddr trace

private theorem exec_preserves_disjoint_addr
    (reader : Heap → Nat → ReadOutcome) (addr : Nat) (st : ExecState) (ops : List StepOp)
    (hdisj : TraceDisjointFrom addr ops) :
    (execWith reader st ops).heap addr = st.heap addr := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | dup p =>
      rcases hdisj with ⟨hpne, hrest⟩
      simp only [execWith, stepWith]
      rw [ih _ hrest]; dsimp only
      exact applyDup_ne _ _ _ (Ne.symm hpne)
    | drop p =>
      rcases hdisj with ⟨hpne, hrest⟩
      simp only [execWith, stepWith]
      rw [ih _ hrest]; dsimp only
      exact applyDrop_ne _ _ _ (Ne.symm hpne)
    | writeElem p idx val =>
      rcases hdisj with ⟨hpne, hrest⟩
      simp only [execWith, stepWith]
      rw [ih _ hrest]; dsimp only
      exact applyWrite_ne _ _ _ _ _ (Ne.symm hpne)
    | allocArray p data =>
      rcases hdisj with ⟨hpne, hrest⟩
      simp only [execWith, stepWith]
      rw [ih _ hrest]; dsimp only
      exact applyAlloc_ne _ _ _ _ (Ne.symm hpne)
    | readSlice _ =>
      simp only [execWith, stepWith]
      exact ih _ hdisj
    | nop =>
      simp only [execWith, stepWith]
      exact ih _ hdisj

/-! ============================================================================
    Part 3: Core Soundness Theorems
    ============================================================================ -/

/-- Slice-window agreement between two lists on `[lo, hi)`. -/
def SliceRegionEq (d1 d2 : List UInt64) (lo hi : Nat) : Prop :=
  d1.length = d2.length ∧ ∀ k, lo ≤ k → k < hi → d1[k]? = d2[k]?

theorem sliceRegionEq_refl (d : List UInt64) (lo hi : Nat) :
    SliceRegionEq d d lo hi :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem sliceRegionEq_trans {d1 d2 d3 : List UInt64} {lo hi : Nat}
    (h12 : SliceRegionEq d1 d2 lo hi) (h23 : SliceRegionEq d2 d3 lo hi) :
    SliceRegionEq d1 d3 lo hi :=
  ⟨h12.1.trans h23.1, fun k hk1 hk2 => (h12.2 k hk1 hk2).trans (h23.2 k hk1 hk2)⟩

/-- Helper: single-read agreement between `readBorrowed` and `readCopied` when
    parent is live, bounds are valid, and slice regions match. -/
theorem readBorrowed_eq_readCopied (hB hC : Heap) (s : BorrowedSlice) (copyAddr : Nat)
    (objB obj0 : ArrayObj) (idx : Nat)
    (hB_parent : hB s.parent = some objB)
    (hC_copy : hC copyAddr = some { rc := 1, data := sliceList obj0.data s.lo s.hi })
    (hlo : s.lo ≤ s.hi) (hhi : s.hi ≤ obj0.data.length)
    (hreg : SliceRegionEq objB.data obj0.data s.lo s.hi) :
    readBorrowed hB s idx = readCopied hC copyAddr idx ∧
    readBorrowed hB s idx ≠ .dangling ∧
    (idx < s.len → ∃ w, readBorrowed hB s idx = .ok w ∧ obj0.data[s.lo + idx]? = some w) ∧
    (s.len ≤ idx → readBorrowed hB s idx = .outOfBounds) := by
  by_cases hlt : idx < s.len
  · have hlt' : idx < s.hi - s.lo := hlt
    have hk_lo : s.lo ≤ s.lo + idx := by omega
    have hk_hi : s.lo + idx < s.hi := by omega
    have hk_len0 : s.lo + idx < obj0.data.length := by omega
    have hget_some : ∃ w, obj0.data[s.lo + idx]? = some w :=
      ⟨obj0.data[s.lo + idx]'hk_len0, List.getElem?_eq_getElem hk_len0⟩
    rcases hget_some with ⟨w, hw0⟩
    have hwB : objB.data[s.lo + idx]? = some w := by
      rw [hreg.2 (s.lo + idx) hk_lo hk_hi, hw0]
    have hwC : (sliceList obj0.data s.lo s.hi)[idx]? = some w := by
      rw [sliceList_getElem?_lt obj0.data s.lo s.hi idx hlt', hw0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [readBorrowed, readCopied, hB_parent, hC_copy, hlt, hwB, hwC]
    · simp [readBorrowed, hB_parent, hlt, hwB]
    · intro _
      exact ⟨w, by simp [readBorrowed, hB_parent, hlt, hwB], hw0⟩
    · intro hge
      omega
  · have hge : s.hi - s.lo ≤ idx := by
      unfold BorrowedSlice.len at hlt
      omega
    have hnone : (sliceList obj0.data s.lo s.hi)[idx]? = none :=
      sliceList_getElem?_ge obj0.data s.lo s.hi idx hge
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [readBorrowed, readCopied, hB_parent, hC_copy, hlt, hnone]
    · simp [readBorrowed, hB_parent, hlt]
    · intro hcontr
      exact absurd hcontr hlt
    · intro _
      simp [readBorrowed, hB_parent, hlt]

/-- Heap agreement everywhere except at `copyAddr`, where `hC copyAddr = some copyObj`. -/
def CopySimRel (hB hC : Heap) (copyAddr : Nat) (copyObj : ArrayObj) : Prop :=
  (∀ q, q ≠ copyAddr → hB q = hC q) ∧ hC copyAddr = some copyObj

theorem copySimRel_step_dup {hB hC : Heap} {copyAddr p : Nat} {copyObj : ArrayObj}
    (hsim : CopySimRel hB hC copyAddr copyObj) (hne : p ≠ copyAddr) :
    CopySimRel (applyDup hB p) (applyDup hC p) copyAddr copyObj := by
  rcases hsim with ⟨heq, hcopy⟩
  have hp : hB p = hC p := heq p hne
  constructor
  · intro q hq
    by_cases hqp : q = p
    · subst hqp
      unfold applyDup
      rw [hp]
      cases hC q with
      | none => exact hp
      | some _ => simp [heapUpdate]
    · rw [applyDup_ne _ _ _ hqp, applyDup_ne _ _ _ hqp]
      exact heq q hq
  · rw [applyDup_ne _ _ _ (Ne.symm hne)]
    exact hcopy

theorem copySimRel_step_drop {hB hC : Heap} {copyAddr p : Nat} {copyObj : ArrayObj}
    (hsim : CopySimRel hB hC copyAddr copyObj) (hne : p ≠ copyAddr) :
    CopySimRel (applyDrop hB p) (applyDrop hC p) copyAddr copyObj := by
  rcases hsim with ⟨heq, hcopy⟩
  have hp : hB p = hC p := heq p hne
  constructor
  · intro q hq
    by_cases hqp : q = p
    · subst hqp
      unfold applyDrop
      rw [hp]
      cases hC q with
      | none => exact hp
      | some obj =>
        by_cases hle : obj.rc ≤ 1 <;> simp [hle, heapUpdate]
    · rw [applyDrop_ne _ _ _ hqp, applyDrop_ne _ _ _ hqp]
      exact heq q hq
  · rw [applyDrop_ne _ _ _ (Ne.symm hne)]
    exact hcopy

theorem copySimRel_step_write {hB hC : Heap} {copyAddr p idx : Nat} {val : UInt64}
    {copyObj : ArrayObj}
    (hsim : CopySimRel hB hC copyAddr copyObj) (hne : p ≠ copyAddr) :
    CopySimRel (applyWrite hB p idx val) (applyWrite hC p idx val) copyAddr copyObj := by
  rcases hsim with ⟨heq, hcopy⟩
  have hp : hB p = hC p := heq p hne
  constructor
  · intro q hq
    by_cases hqp : q = p
    · subst hqp
      unfold applyWrite
      rw [hp]
      cases hC q with
      | none => exact hp
      | some _ => simp [heapUpdate]
    · rw [applyWrite_ne _ _ _ _ _ hqp, applyWrite_ne _ _ _ _ _ hqp]
      exact heq q hq
  · rw [applyWrite_ne _ _ _ _ _ (Ne.symm hne)]
    exact hcopy

theorem copySimRel_step_alloc {hB hC : Heap} {copyAddr p : Nat} {data : List UInt64}
    {copyObj : ArrayObj}
    (hsim : CopySimRel hB hC copyAddr copyObj) (hne : p ≠ copyAddr) :
    CopySimRel (applyAlloc hB p data) (applyAlloc hC p data) copyAddr copyObj := by
  rcases hsim with ⟨heq, hcopy⟩
  constructor
  · intro q hq
    by_cases hqp : q = p
    · subst hqp; simp [applyAlloc, heapUpdate]
    · rw [applyAlloc_ne _ _ _ _ hqp, applyAlloc_ne _ _ _ _ hqp]
      exact heq q hq
  · rw [applyAlloc_ne _ _ _ _ (Ne.symm hne)]
    exact hcopy

/-- Exact simulation between `BorrowedSlice` and `OwnedCopySlice` over any trace `trace`. -/
private theorem exec_borrow_copy_sim
    (s : BorrowedSlice) (copyAddr : Nat) (obj0 : ArrayObj)
    (hlo : s.lo ≤ s.hi) (hhi : s.hi ≤ obj0.data.length)
    (stB stC : ExecState) (objB : ArrayObj) (trace : List StepOp)
    (hB_parent : stB.heap s.parent = some objB)
    (hreg : SliceRegionEq objB.data obj0.data s.lo s.hi)
    (hsim : CopySimRel stB.heap stC.heap copyAddr
              { rc := 1, data := sliceList obj0.data s.lo s.hi })
    (hreads : stB.reads = stC.reads)
    (hallocs : stC.metrics.allocs = stB.metrics.allocs + 1)
    (hdups : stC.metrics.dups = stB.metrics.dups)
    (hdrops : stC.metrics.drops = stB.metrics.drops)
    (hdom : ParentLiveDominated s.parent objB.rc trace)
    (hnoW : ZeroOverlappingWrites s trace)
    (hdisj : TraceDisjointFrom copyAddr trace)
    (hprevNoDangle : ∀ r ∈ stB.reads, r ≠ .dangling) :
    let resB := execWith (fun h idx => readBorrowed h s idx) stB trace
    let resC := execWith (fun h idx => readCopied h copyAddr idx) stC trace
    resB.reads = resC.reads ∧
    (∀ r ∈ resB.reads, r ≠ .dangling) ∧
    (∃ objFinal, resB.heap s.parent = some objFinal ∧ objFinal.rc ≥ 1 ∧
      SliceRegionEq objFinal.data obj0.data s.lo s.hi) ∧
    CopySimRel resB.heap resC.heap copyAddr
      { rc := 1, data := sliceList obj0.data s.lo s.hi } ∧
    resC.metrics.allocs = resB.metrics.allocs + 1 ∧
    resC.metrics.dups = resB.metrics.dups ∧
    resC.metrics.drops = resB.metrics.drops := by
  induction trace generalizing stB stC objB with
  | nil =>
    exact ⟨hreads, hprevNoDangle, ⟨objB, hB_parent, hdom, hreg⟩, hsim, hallocs, hdups, hdrops⟩
  | cons op ops ih =>
    cases op with
    | dup p =>
      rcases hdom with ⟨_, hdom'⟩
      rcases hdisj with ⟨hpne, hdisj'⟩
      simp only [execWith, stepWith]
      by_cases hpp : p = s.parent
      · subst hpp
        have hB' : applyDup stB.heap s.parent s.parent = some { objB with rc := objB.rc + 1 } := by
          simp [applyDup, hB_parent, heapUpdate]
        have hdom'' : ParentLiveDominated s.parent (objB.rc + 1) ops := by
          simpa using hdom'
        exact ih _ _ { objB with rc := objB.rc + 1 } hB' hreg
          (copySimRel_step_dup hsim hpne) hreads hallocs (by dsimp; omega) hdrops
          hdom'' hnoW hdisj' hprevNoDangle
      · have hB' : applyDup stB.heap p s.parent = some objB := by
          rw [applyDup_ne _ _ _ (Ne.symm hpp), hB_parent]
        have hdom'' : ParentLiveDominated s.parent objB.rc ops := by
          simpa [hpp] using hdom'
        exact ih _ _ objB hB' hreg
          (copySimRel_step_dup hsim hpne) hreads hallocs (by dsimp; omega) hdrops
          hdom'' hnoW hdisj' hprevNoDangle
    | drop p =>
      rcases hdom with ⟨_, hge2, hdom'⟩
      rcases hdisj with ⟨hpne, hdisj'⟩
      simp only [execWith, stepWith]
      by_cases hpp : p = s.parent
      · subst hpp
        have hrc2 : objB.rc ≥ 2 := hge2 rfl
        have hnotle : ¬ (objB.rc ≤ 1) := by omega
        have hB' : applyDrop stB.heap s.parent s.parent = some { objB with rc := objB.rc - 1 } := by
          simp [applyDrop, hB_parent, hnotle, heapUpdate]
        have hdom'' : ParentLiveDominated s.parent (objB.rc - 1) ops := by
          simpa using hdom'
        exact ih _ _ { objB with rc := objB.rc - 1 } hB' hreg
          (copySimRel_step_drop hsim hpne) hreads hallocs hdups (by dsimp; omega)
          hdom'' hnoW hdisj' hprevNoDangle
      · have hB' : applyDrop stB.heap p s.parent = some objB := by
          rw [applyDrop_ne _ _ _ (Ne.symm hpp), hB_parent]
        have hdom'' : ParentLiveDominated s.parent objB.rc ops := by
          simpa [hpp] using hdom'
        exact ih _ _ objB hB' hreg
          (copySimRel_step_drop hsim hpne) hreads hallocs hdups (by dsimp; omega)
          hdom'' hnoW hdisj' hprevNoDangle
    | writeElem p idx val =>
      rcases hdom with ⟨_, hdom'⟩
      rcases hnoW with ⟨hidxOut, hnoW'⟩
      rcases hdisj with ⟨hpne, hdisj'⟩
      simp only [execWith, stepWith]
      by_cases hpp : p = s.parent
      · subst hpp
        have hB' : applyWrite stB.heap s.parent idx val s.parent =
            some { objB with data := listSet objB.data idx val } := by
          simp [applyWrite, hB_parent, heapUpdate]
        have hreg' : SliceRegionEq (listSet objB.data idx val) obj0.data s.lo s.hi := by
          constructor
          · rw [listSet_length, hreg.1]
          · intro k hk1 hk2
            have hk_ne : k ≠ idx := by
              have hdisjIdx := hidxOut rfl
              omega
            rw [listSet_getElem?_ne objB.data idx k val hk_ne]
            exact hreg.2 k hk1 hk2
        exact ih _ _ { objB with data := listSet objB.data idx val } hB' hreg'
          (copySimRel_step_write hsim hpne) hreads hallocs hdups hdrops
          hdom' hnoW' hdisj' hprevNoDangle
      · have hB' : applyWrite stB.heap p idx val s.parent = some objB := by
          rw [applyWrite_ne _ _ _ _ _ (Ne.symm hpp), hB_parent]
        exact ih _ _ objB hB' hreg
          (copySimRel_step_write hsim hpne) hreads hallocs hdups hdrops
          hdom' hnoW' hdisj' hprevNoDangle
    | allocArray p data =>
      rcases hdom with ⟨_, hpp, hdom'⟩
      rcases hdisj with ⟨hpne, hdisj'⟩
      simp only [execWith, stepWith]
      have hB' : applyAlloc stB.heap p data s.parent = some objB := by
        rw [applyAlloc_ne _ _ _ _ (Ne.symm hpp), hB_parent]
      exact ih _ _ objB hB' hreg
        (copySimRel_step_alloc hsim hpne) hreads (by dsimp; omega) hdups hdrops
        hdom' hnoW hdisj' hprevNoDangle
    | readSlice idx =>
      rcases hdom with ⟨_, hdom'⟩
      simp only [execWith, stepWith]
      have hreadStep := readBorrowed_eq_readCopied stB.heap stC.heap s copyAddr objB obj0 idx
        hB_parent hsim.2 hlo hhi hreg
      have hreads' : stB.reads ++ [readBorrowed stB.heap s idx] =
          stC.reads ++ [readCopied stC.heap copyAddr idx] := by
        rw [hreads, hreadStep.1]
      have hnoDangle' : ∀ r ∈ stB.reads ++ [readBorrowed stB.heap s idx], r ≠ .dangling := by
        intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hprevNoDangle r hr
        · exact hreadStep.2.1
      exact ih _ _ objB hB_parent hreg hsim hreads' hallocs hdups hdrops
        hdom' hnoW hdisj hnoDangle'
    | nop =>
      rcases hdom with ⟨_, hdom'⟩
      simp only [execWith, stepWith]
      exact ih _ _ objB hB_parent hreg hsim hreads hallocs hdups hdrops
        hdom' hnoW hdisj hprevNoDangle

/-- **Theorem 1 (`parent_invariance_under_dominated_window`)**:
    Under a valid dominated-borrow certificate with zero aliasing writes,
    the parent array remains strictly live (`rc ≥ 1`) and retains its exact
    backing buffer (`data = obj0.data`) at the end of the borrow window. -/
theorem parent_invariance_under_dominated_window
    (h0 : Heap) (s : BorrowedSlice) (obj0 : ArrayObj) (trace : List StepOp)
    (hparent : h0 s.parent = some obj0)
    (hdom : ParentLiveDominated s.parent obj0.rc trace)
    (hz : ZeroAliasingWrites s.parent trace) :
    let res := runBorrowedSlice h0 s trace
    ∃ objFinal, res.heap s.parent = some objFinal ∧
      objFinal.rc ≥ 1 ∧ objFinal.data = obj0.data := by
  suffices ∀ (st : ExecState) (cur : ArrayObj) (ops : List StepOp),
      st.heap s.parent = some cur →
      cur.data = obj0.data →
      ParentLiveDominated s.parent cur.rc ops →
      ZeroAliasingWrites s.parent ops →
      ∃ objFinal, (execWith (fun h idx => readBorrowed h s idx) st ops).heap s.parent =
        some objFinal ∧ objFinal.rc ≥ 1 ∧ objFinal.data = obj0.data by
    exact this { heap := h0, metrics := {}, reads := [] } obj0 trace hparent rfl hdom hz
  intro st cur ops hcur hdata hdom' hz'
  induction ops generalizing st cur with
  | nil => exact ⟨cur, hcur, hdom', hdata⟩
  | cons op rest ih =>
    cases op with
    | dup p =>
      rcases hdom' with ⟨_, hdom''⟩
      simp only [execWith, stepWith]
      by_cases hpp : p = s.parent
      · subst hpp
        have h' : applyDup st.heap s.parent s.parent = some { cur with rc := cur.rc + 1 } := by
          simp [applyDup, hcur, heapUpdate]
        exact ih _ { cur with rc := cur.rc + 1 } h' hdata (by simpa using hdom'') hz'
      · have h' : applyDup st.heap p s.parent = some cur := by
          rw [applyDup_ne _ _ _ (Ne.symm hpp), hcur]
        exact ih _ cur h' hdata (by simpa [hpp] using hdom'') hz'
    | drop p =>
      rcases hdom' with ⟨_, hge2, hdom''⟩
      simp only [execWith, stepWith]
      by_cases hpp : p = s.parent
      · subst hpp
        have hrc2 : cur.rc ≥ 2 := hge2 rfl
        have hnotle : ¬ (cur.rc ≤ 1) := by omega
        have h' : applyDrop st.heap s.parent s.parent = some { cur with rc := cur.rc - 1 } := by
          simp [applyDrop, hcur, hnotle, heapUpdate]
        exact ih _ { cur with rc := cur.rc - 1 } h' hdata (by simpa using hdom'') hz'
      · have h' : applyDrop st.heap p s.parent = some cur := by
          rw [applyDrop_ne _ _ _ (Ne.symm hpp), hcur]
        exact ih _ cur h' hdata (by simpa [hpp] using hdom'') hz'
    | writeElem p idx val =>
      rcases hdom' with ⟨_, hdom''⟩
      rcases hz' with ⟨hpp, hz''⟩
      simp only [execWith, stepWith]
      have h' : applyWrite st.heap p idx val s.parent = some cur := by
        rw [applyWrite_ne _ _ _ _ _ (Ne.symm hpp), hcur]
      exact ih _ cur h' hdata hdom'' hz''
    | allocArray p data =>
      rcases hdom' with ⟨_, hpp, hdom''⟩
      simp only [execWith, stepWith]
      have h' : applyAlloc st.heap p data s.parent = some cur := by
        rw [applyAlloc_ne _ _ _ _ (Ne.symm hpp), hcur]
      exact ih _ cur h' hdata hdom'' hz'
    | readSlice idx =>
      rcases hdom' with ⟨_, hdom''⟩
      simp only [execWith, stepWith]
      exact ih _ cur hcur hdata hdom'' hz'
    | nop =>
      rcases hdom' with ⟨_, hdom''⟩
      simp only [execWith, stepWith]
      exact ih _ cur hcur hdata hdom'' hz'

/-- **Theorem 2 (`borrowed_slice_bit_identical_to_copy`)**:
    Under a valid Beyond-Perceus #6 dominated-borrow certificate (bounds valid,
    parent live-dominated, zero overlapping/aliasing writes, fresh copy address),
    zero-copy `BorrowedSlice` produces the exact same sequence of 64-bit word
    `ReadOutcome`s as a materialized copy, never dangles, preserves pointwise
    identical final heaps (and exact refcounts for all addresses), and incurs
    0 extra allocations and 0 extra drops. -/
theorem borrowed_slice_bit_identical_to_copy
    (h0 : Heap) (s : BorrowedSlice) (copyAddr : Nat) (obj0 : ArrayObj) (trace : List StepOp)
    (hparent : h0 s.parent = some obj0)
    (hlo : s.lo ≤ s.hi) (hhi : s.hi ≤ obj0.data.length)
    (hdom : ParentLiveDominated s.parent obj0.rc trace)
    (hnoW : ZeroOverlappingWrites s trace)
    (hfresh : FreshCopyAddr h0 s.parent copyAddr trace) :
    let resB := runBorrowedSlice h0 s trace
    let resC := runCopiedSlice h0 s copyAddr trace
    resB.reads = resC.reads ∧
    (∀ r ∈ resB.reads, r ≠ .dangling) ∧
    (∀ q, resB.heap q = resC.heap q) ∧
    resC.metrics.allocs = resB.metrics.allocs + 1 ∧
    resC.metrics.dups = resB.metrics.dups ∧
    resC.metrics.drops = resB.metrics.drops + 1 := by
  rcases hfresh with ⟨_, hcopy_none, hdisj⟩
  let copyObj : ArrayObj := { rc := 1, data := sliceList obj0.data s.lo s.hi }
  have hsim0 : CopySimRel h0 (applyAlloc h0 copyAddr (sliceList obj0.data s.lo s.hi))
      copyAddr copyObj := by
    constructor
    · intro q hq
      simp [applyAlloc, heapUpdate, hq]
    · simp [applyAlloc, heapUpdate, copyObj]
  have hsimExec := exec_borrow_copy_sim s copyAddr obj0 hlo hhi
    { heap := h0, metrics := {}, reads := [] }
    { heap := applyAlloc h0 copyAddr (sliceList obj0.data s.lo s.hi)
      metrics := { allocs := 1, dups := 0, drops := 0 }
      reads := [] }
    obj0 trace hparent (sliceRegionEq_refl obj0.data s.lo s.hi)
    hsim0 rfl rfl rfl rfl hdom hnoW hdisj (by simp)
  rcases hsimExec with ⟨hreads, hnoDangle, _, hsimEnd, hallocs, hdups, hdrops⟩
  have hBcopyNone :
      (execWith (fun h idx => readBorrowed h s idx)
        { heap := h0, metrics := {}, reads := [] } trace).heap copyAddr = none := by
    rw [exec_preserves_disjoint_addr _ copyAddr _ trace hdisj]
    exact hcopy_none
  have hdropCopy :
      ∀ q, (execWith (fun h idx => readBorrowed h s idx)
              { heap := h0, metrics := {}, reads := [] } trace).heap q =
           applyDrop (execWith (fun h idx => readCopied h copyAddr idx)
              { heap := applyAlloc h0 copyAddr (sliceList obj0.data s.lo s.hi)
                metrics := { allocs := 1, dups := 0, drops := 0 }
                reads := [] } trace).heap copyAddr q := by
    intro q
    simp only [applyDrop, hsimEnd.2, Nat.le_refl, ↓reduceIte]
    by_cases hqc : q = copyAddr
    · subst hqc
      rw [heapUpdate_eq]
      exact hBcopyNone
    · rw [heapUpdate_ne _ _ _ _ hqc]
      exact hsimEnd.1 q hqc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [runBorrowedSlice, runCopiedSlice, hparent] using hreads
  · simpa [runBorrowedSlice] using hnoDangle
  · intro q
    simpa [runBorrowedSlice, runCopiedSlice, hparent] using hdropCopy q
  · simpa [runBorrowedSlice, runCopiedSlice, hparent] using hallocs
  · simpa [runBorrowedSlice, runCopiedSlice, hparent] using hdups
  · dsimp only [runBorrowedSlice, runCopiedSlice]
    rw [hparent]
    dsimp only
    omega

/-! ### Exact Refcount Equivalence vs Refcounted-Borrow Slice (`dup(parent); ...; drop(parent)`) -/

/-- Simulation relation between zero-copy `BorrowedSlice` heap `hB` and
    refcounted-slice heap `hR`: identical everywhere except `parent.rc` is
    exactly `+1` in `hR`. -/
def RcSliceSimRel (parent : Nat) (hB hR : Heap) : Prop :=
  (∀ q, q ≠ parent → hB q = hR q) ∧
  (∀ obj, hB parent = some obj → hR parent = some { obj with rc := obj.rc + 1 })

theorem rcSliceSimRel_step_dup (parent p : Nat) {hB hR : Heap} {objB : ArrayObj}
    (hB_parent : hB parent = some objB)
    (hsim : RcSliceSimRel parent hB hR) :
    RcSliceSimRel parent (applyDup hB p) (applyDup hR p) := by
  rcases hsim with ⟨heq, hpar⟩
  by_cases hpp : p = parent
  · subst hpp
    have hR_parent := hpar objB hB_parent
    constructor
    · intro q hq
      rw [applyDup_ne _ _ _ hq, applyDup_ne _ _ _ hq]
      exact heq q hq
    · intro obj hobj
      simp [applyDup, hB_parent, heapUpdate] at hobj
      subst hobj
      simp [applyDup, hR_parent, heapUpdate]
  · have hp : hB p = hR p := heq p hpp
    constructor
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        unfold applyDup
        rw [hp]
        cases hR q with
        | none => exact hp
        | some _ => simp [heapUpdate]
      · rw [applyDup_ne _ _ _ hqp, applyDup_ne _ _ _ hqp]
        exact heq q hq
    · intro obj hobj
      rw [applyDup_ne _ _ _ (Ne.symm hpp)] at hobj ⊢
      exact hpar obj hobj

theorem rcSliceSimRel_step_drop (parent p : Nat) {hB hR : Heap} {objB : ArrayObj}
    (hB_parent : hB parent = some objB)
    (hge2 : p = parent → objB.rc ≥ 2)
    (hsim : RcSliceSimRel parent hB hR) :
    RcSliceSimRel parent (applyDrop hB p) (applyDrop hR p) := by
  rcases hsim with ⟨heq, hpar⟩
  by_cases hpp : p = parent
  · subst hpp
    have hrc2 : objB.rc ≥ 2 := hge2 rfl
    have hR_parent := hpar objB hB_parent
    have hnot1B : ¬ (objB.rc ≤ 1) := by omega
    have hnot1R : ¬ (objB.rc + 1 ≤ 1) := by omega
    constructor
    · intro q hq
      rw [applyDrop_ne _ _ _ hq, applyDrop_ne _ _ _ hq]
      exact heq q hq
    · intro obj hobj
      simp [applyDrop, hB_parent, hnot1B, heapUpdate] at hobj
      subst hobj
      simp only [applyDrop, hR_parent, hnot1R, ↓reduceIte, heapUpdate]
      congr 2
      omega
  · have hp : hB p = hR p := heq p hpp
    constructor
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        unfold applyDrop
        rw [hp]
        cases hR q with
        | none => exact hp
        | some o =>
          by_cases hle : o.rc ≤ 1 <;> simp [hle, heapUpdate]
      · rw [applyDrop_ne _ _ _ hqp, applyDrop_ne _ _ _ hqp]
        exact heq q hq
    · intro obj hobj
      rw [applyDrop_ne _ _ _ (Ne.symm hpp)] at hobj ⊢
      exact hpar obj hobj

theorem rcSliceSimRel_step_write (parent p idx : Nat) (val : UInt64) {hB hR : Heap}
    {objB : ArrayObj}
    (hB_parent : hB parent = some objB)
    (hsim : RcSliceSimRel parent hB hR) :
    RcSliceSimRel parent (applyWrite hB p idx val) (applyWrite hR p idx val) := by
  rcases hsim with ⟨heq, hpar⟩
  by_cases hpp : p = parent
  · subst hpp
    have hR_parent := hpar objB hB_parent
    constructor
    · intro q hq
      rw [applyWrite_ne _ _ _ _ _ hq, applyWrite_ne _ _ _ _ _ hq]
      exact heq q hq
    · intro obj hobj
      simp [applyWrite, hB_parent, heapUpdate] at hobj
      subst hobj
      simp [applyWrite, hR_parent, heapUpdate]
  · have hp : hB p = hR p := heq p hpp
    constructor
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        unfold applyWrite
        rw [hp]
        cases hR q with
        | none => exact hp
        | some _ => simp [heapUpdate]
      · rw [applyWrite_ne _ _ _ _ _ hqp, applyWrite_ne _ _ _ _ _ hqp]
        exact heq q hq
    · intro obj hobj
      rw [applyWrite_ne _ _ _ _ _ (Ne.symm hpp)] at hobj ⊢
      exact hpar obj hobj

theorem rcSliceSimRel_step_alloc (parent p : Nat) (data : List UInt64) {hB hR : Heap}
    (hne : p ≠ parent) (hsim : RcSliceSimRel parent hB hR) :
    RcSliceSimRel parent (applyAlloc hB p data) (applyAlloc hR p data) := by
  rcases hsim with ⟨heq, hpar⟩
  constructor
  · intro q hq
    by_cases hqp : q = p
    · subst hqp; simp [applyAlloc, heapUpdate]
    · rw [applyAlloc_ne _ _ _ _ hqp, applyAlloc_ne _ _ _ _ hqp]
      exact heq q hq
  · intro obj hobj
    rw [applyAlloc_ne _ _ _ _ (Ne.symm hne)] at hobj ⊢
    exact hpar obj hobj

private theorem exec_borrow_rc_sim
    (s : BorrowedSlice) (stB stR : ExecState) (objB : ArrayObj) (trace : List StepOp)
    (hB_parent : stB.heap s.parent = some objB)
    (hsim : RcSliceSimRel s.parent stB.heap stR.heap)
    (hreads : stB.reads = stR.reads)
    (hallocs : stR.metrics.allocs = stB.metrics.allocs)
    (hdups : stR.metrics.dups = stB.metrics.dups + 1)
    (hdrops : stR.metrics.drops = stB.metrics.drops)
    (hdom : ParentLiveDominated s.parent objB.rc trace) :
    let resB := execWith (fun h idx => readBorrowed h s idx) stB trace
    let resR := execWith (fun h idx => readBorrowed h s idx) stR trace
    resB.reads = resR.reads ∧
    (∃ objFinal, resB.heap s.parent = some objFinal ∧ objFinal.rc ≥ 1) ∧
    RcSliceSimRel s.parent resB.heap resR.heap ∧
    resR.metrics.allocs = resB.metrics.allocs ∧
    resR.metrics.dups = resB.metrics.dups + 1 ∧
    resR.metrics.drops = resB.metrics.drops := by
  induction trace generalizing stB stR objB with
  | nil =>
    exact ⟨hreads, ⟨objB, hB_parent, hdom⟩, hsim, hallocs, hdups, hdrops⟩
  | cons op ops ih =>
    cases op with
    | dup p =>
      rcases hdom with ⟨_, hdom'⟩
      simp only [execWith, stepWith]
      have hsim' := rcSliceSimRel_step_dup s.parent p hB_parent hsim
      by_cases hpp : p = s.parent
      · subst hpp
        have hB' : applyDup stB.heap s.parent s.parent = some { objB with rc := objB.rc + 1 } := by
          simp [applyDup, hB_parent, heapUpdate]
        exact ih _ _ { objB with rc := objB.rc + 1 } hB' hsim' hreads hallocs (by dsimp; omega)
          hdrops (by simpa using hdom')
      · have hB' : applyDup stB.heap p s.parent = some objB := by
          rw [applyDup_ne _ _ _ (Ne.symm hpp), hB_parent]
        exact ih _ _ objB hB' hsim' hreads hallocs (by dsimp; omega) hdrops
          (by simpa [hpp] using hdom')
    | drop p =>
      rcases hdom with ⟨_, hge2, hdom'⟩
      simp only [execWith, stepWith]
      have hsim' := rcSliceSimRel_step_drop s.parent p hB_parent hge2 hsim
      by_cases hpp : p = s.parent
      · subst hpp
        have hrc2 : objB.rc ≥ 2 := hge2 rfl
        have hnotle : ¬ (objB.rc ≤ 1) := by omega
        have hB' : applyDrop stB.heap s.parent s.parent = some { objB with rc := objB.rc - 1 } := by
          simp [applyDrop, hB_parent, hnotle, heapUpdate]
        exact ih _ _ { objB with rc := objB.rc - 1 } hB' hsim' hreads hallocs hdups
          (by dsimp; omega) (by simpa using hdom')
      · have hB' : applyDrop stB.heap p s.parent = some objB := by
          rw [applyDrop_ne _ _ _ (Ne.symm hpp), hB_parent]
        exact ih _ _ objB hB' hsim' hreads hallocs hdups (by dsimp; omega)
          (by simpa [hpp] using hdom')
    | writeElem p idx val =>
      rcases hdom with ⟨_, hdom'⟩
      simp only [execWith, stepWith]
      have hsim' := rcSliceSimRel_step_write s.parent p idx val hB_parent hsim
      by_cases hpp : p = s.parent
      · subst hpp
        have hB' : applyWrite stB.heap s.parent idx val s.parent =
            some { objB with data := listSet objB.data idx val } := by
          simp [applyWrite, hB_parent, heapUpdate]
        exact ih _ _ { objB with data := listSet objB.data idx val } hB' hsim' hreads
          hallocs hdups hdrops hdom'
      · have hB' : applyWrite stB.heap p idx val s.parent = some objB := by
          rw [applyWrite_ne _ _ _ _ _ (Ne.symm hpp), hB_parent]
        exact ih _ _ objB hB' hsim' hreads hallocs hdups hdrops hdom'
    | allocArray p data =>
      rcases hdom with ⟨_, hpp, hdom'⟩
      simp only [execWith, stepWith]
      have hsim' := rcSliceSimRel_step_alloc s.parent p data hpp hsim
      have hB' : applyAlloc stB.heap p data s.parent = some objB := by
        rw [applyAlloc_ne _ _ _ _ (Ne.symm hpp), hB_parent]
      exact ih _ _ objB hB' hsim' hreads (by dsimp; omega) hdups hdrops hdom'
    | readSlice idx =>
      rcases hdom with ⟨_, hdom'⟩
      simp only [execWith, stepWith]
      have hR_parent := hsim.2 objB hB_parent
      have hreadEq : readBorrowed stB.heap s idx = readBorrowed stR.heap s idx := by
        simp [readBorrowed, hB_parent, hR_parent]
      have hreads' : stB.reads ++ [readBorrowed stB.heap s idx] =
          stR.reads ++ [readBorrowed stR.heap s idx] := by
        rw [hreads, hreadEq]
      exact ih _ _ objB hB_parent hsim hreads' hallocs hdups hdrops hdom'
    | nop =>
      rcases hdom with ⟨_, hdom'⟩
      simp only [execWith, stepWith]
      exact ih _ _ objB hB_parent hsim hreads hallocs hdups hdrops hdom'

/-- **Theorem 3 (`borrowed_slice_matches_rc_slice_zero_extra_rc_ops`)**:
    Eliding the `dup(parent)` / `drop(parent)` pair of a refcounted borrow slice
    yields bit-identical read traces, pointwise identical final heaps (exact
    refcounts for every address including `parent`), and saves exactly 1 dup
    and 1 drop (0 extra dups, 0 extra drops, 0 extra allocations). -/
theorem borrowed_slice_matches_rc_slice_zero_extra_rc_ops
    (h0 : Heap) (s : BorrowedSlice) (obj0 : ArrayObj) (trace : List StepOp)
    (hparent : h0 s.parent = some obj0)
    (hdom : ParentLiveDominated s.parent obj0.rc trace) :
    let resB := runBorrowedSlice h0 s trace
    let resR := runRcSlice h0 s trace
    resB.reads = resR.reads ∧
    (∀ q, resB.heap q = resR.heap q) ∧
    resR.metrics.allocs = resB.metrics.allocs ∧
    resR.metrics.dups = resB.metrics.dups + 1 ∧
    resR.metrics.drops = resB.metrics.drops + 1 := by
  have hsim0 : RcSliceSimRel s.parent h0 (applyDup h0 s.parent) := by
    constructor
    · intro q hq
      exact (applyDup_ne h0 s.parent q hq).symm
    · intro obj hobj
      rw [hparent] at hobj
      injection hobj with hEq
      subst hEq
      simp [applyDup, hparent, heapUpdate]
  have hsimExec := exec_borrow_rc_sim s
    { heap := h0, metrics := {}, reads := [] }
    { heap := applyDup h0 s.parent, metrics := { allocs := 0, dups := 1, drops := 0 }, reads := [] }
    obj0 trace hparent hsim0 rfl rfl rfl rfl hdom
  rcases hsimExec with ⟨hreads, ⟨objFinal, hBfinal, hrcFinal⟩, hsimEnd, hallocs, hdups, hdrops⟩
  have hRfinal := hsimEnd.2 objFinal hBfinal
  have hheapEq : ∀ q,
      (execWith (fun h idx => readBorrowed h s idx)
        { heap := h0, metrics := {}, reads := [] } trace).heap q =
      applyDrop (execWith (fun h idx => readBorrowed h s idx)
        { heap := applyDup h0 s.parent, metrics := { allocs := 0, dups := 1, drops := 0 },
          reads := [] } trace).heap s.parent q := by
    intro q
    have hnotle : ¬ (objFinal.rc + 1 ≤ 1) := by omega
    simp only [applyDrop, hRfinal, hnotle, ↓reduceIte]
    by_cases hqp : q = s.parent
    · subst hqp
      rw [heapUpdate_eq, hBfinal]
      simp
    · rw [heapUpdate_ne _ _ _ _ hqp]
      exact hsimEnd.1 q hqp
  refine ⟨hreads, hheapEq, hallocs, hdups, ?_⟩
  dsimp only [runBorrowedSlice, runRcSlice]
  omega

/-- **Theorem 4 (`borrowed_slice_bounds_exact`)**:
    Every in-bounds read (`idx < s.len`) in a dominated zero-copy borrow window
    returns `.ok w` for the exact 64-bit word `w = obj0.data[s.lo + idx]`,
    and every out-of-bounds read (`idx ≥ s.len`) returns `.outOfBounds` (never `.dangling`). -/
theorem borrowed_slice_bounds_exact
    (h0 : Heap) (s : BorrowedSlice) (obj0 : ArrayObj) (trace : List StepOp)
    (hparent : h0 s.parent = some obj0)
    (hlo : s.lo ≤ s.hi) (hhi : s.hi ≤ obj0.data.length)
    (hdom : ParentLiveDominated s.parent obj0.rc trace)
    (hnoW : ZeroOverlappingWrites s trace) :
    let res := runBorrowedSlice h0 s trace
    ∀ idx,
      (idx < s.len →
        ∃ w, readBorrowed res.heap s idx = .ok w ∧ obj0.data[s.lo + idx]? = some w) ∧
      (s.len ≤ idx →
        readBorrowed res.heap s idx = .outOfBounds) := by
  have hinv : ∀ (st : ExecState) (cur : ArrayObj) (ops : List StepOp),
      st.heap s.parent = some cur →
      SliceRegionEq cur.data obj0.data s.lo s.hi →
      ParentLiveDominated s.parent cur.rc ops →
      ZeroOverlappingWrites s ops →
      ∃ objFinal, (execWith (fun h idx => readBorrowed h s idx) st ops).heap s.parent =
        some objFinal ∧ objFinal.rc ≥ 1 ∧
        SliceRegionEq objFinal.data obj0.data s.lo s.hi := by
    intro st cur ops hcur hreg hdom' hnoW'
    induction ops generalizing st cur with
    | nil => exact ⟨cur, hcur, hdom', hreg⟩
    | cons op rest ih =>
      cases op with
      | dup p =>
        rcases hdom' with ⟨_, hdom''⟩
        simp only [execWith, stepWith]
        by_cases hpp : p = s.parent
        · subst hpp
          have h' : applyDup st.heap s.parent s.parent = some { cur with rc := cur.rc + 1 } := by
            simp [applyDup, hcur, heapUpdate]
          exact ih _ { cur with rc := cur.rc + 1 } h' hreg (by simpa using hdom'') hnoW'
        · have h' : applyDup st.heap p s.parent = some cur := by
            rw [applyDup_ne _ _ _ (Ne.symm hpp), hcur]
          exact ih _ cur h' hreg (by simpa [hpp] using hdom'') hnoW'
      | drop p =>
        rcases hdom' with ⟨_, hge2, hdom''⟩
        simp only [execWith, stepWith]
        by_cases hpp : p = s.parent
        · subst hpp
          have hrc2 : cur.rc ≥ 2 := hge2 rfl
          have hnotle : ¬ (cur.rc ≤ 1) := by omega
          have h' : applyDrop st.heap s.parent s.parent = some { cur with rc := cur.rc - 1 } := by
            simp [applyDrop, hcur, hnotle, heapUpdate]
          exact ih _ { cur with rc := cur.rc - 1 } h' hreg (by simpa using hdom'') hnoW'
        · have h' : applyDrop st.heap p s.parent = some cur := by
            rw [applyDrop_ne _ _ _ (Ne.symm hpp), hcur]
          exact ih _ cur h' hreg (by simpa [hpp] using hdom'') hnoW'
      | writeElem p idx val =>
        rcases hdom' with ⟨_, hdom''⟩
        rcases hnoW' with ⟨hidxOut, hnoW''⟩
        simp only [execWith, stepWith]
        by_cases hpp : p = s.parent
        · subst hpp
          have h' : applyWrite st.heap s.parent idx val s.parent =
              some { cur with data := listSet cur.data idx val } := by
            simp [applyWrite, hcur, heapUpdate]
          have hreg' : SliceRegionEq (listSet cur.data idx val) obj0.data s.lo s.hi := by
            constructor
            · rw [listSet_length, hreg.1]
            · intro k hk1 hk2
              have hne : k ≠ idx := by
                have := hidxOut rfl
                omega
              rw [listSet_getElem?_ne cur.data idx k val hne]
              exact hreg.2 k hk1 hk2
          exact ih _ { cur with data := listSet cur.data idx val } h' hreg' hdom'' hnoW''
        · have h' : applyWrite st.heap p idx val s.parent = some cur := by
            rw [applyWrite_ne _ _ _ _ _ (Ne.symm hpp), hcur]
          exact ih _ cur h' hreg hdom'' hnoW''
      | allocArray p data =>
        rcases hdom' with ⟨_, hpp, hdom''⟩
        simp only [execWith, stepWith]
        have h' : applyAlloc st.heap p data s.parent = some cur := by
          rw [applyAlloc_ne _ _ _ _ (Ne.symm hpp), hcur]
        exact ih _ cur h' hreg hdom'' hnoW'
      | readSlice idx =>
        rcases hdom' with ⟨_, hdom''⟩
        simp only [execWith, stepWith]
        exact ih _ cur hcur hreg hdom'' hnoW'
      | nop =>
        rcases hdom' with ⟨_, hdom''⟩
        simp only [execWith, stepWith]
        exact ih _ cur hcur hreg hdom'' hnoW'
  rcases hinv { heap := h0, metrics := {}, reads := [] } obj0 trace
    hparent (sliceRegionEq_refl obj0.data s.lo s.hi) hdom hnoW with
    ⟨objFinal, hBfinal, _, hregFinal⟩
  dsimp only
  intro idx
  constructor
  · intro hlt
    have hk_lo : s.lo ≤ s.lo + idx := by omega
    have hk_hi : s.lo + idx < s.hi := by unfold BorrowedSlice.len at hlt; omega
    have hk_len : s.lo + idx < obj0.data.length := by omega
    let w := obj0.data[s.lo + idx]'hk_len
    have hw0 : obj0.data[s.lo + idx]? = some w := List.getElem?_eq_getElem hk_len
    have hwF : objFinal.data[s.lo + idx]? = some w := by
      rw [hregFinal.2 (s.lo + idx) hk_lo hk_hi, hw0]
    refine ⟨w, ?_, hw0⟩
    unfold readBorrowed runBorrowedSlice
    rw [hBfinal]
    simp [hlt, hwF]
  · intro hge
    have hnot : ¬ (idx < s.len) := by omega
    unfold readBorrowed runBorrowedSlice
    rw [hBfinal]
    simp [hnot]

/-- **Theorem 5 (`nested_subslice_sound`)**:
    Zero-copy nested sub-slicing `s.subslice subLo subHi` preserves `BoundsValid`
    and yields bit-identical reads to slicing the materialized copy twice. -/
theorem nested_subslice_sound
    (h : Heap) (s : BorrowedSlice) (obj : ArrayObj) (subLo subHi : Nat)
    (hparent : h s.parent = some obj)
    (hrc : obj.rc ≥ 1)
    (hlo : s.lo ≤ s.hi) (hhi : s.hi ≤ obj.data.length)
    (hsubLo : subLo ≤ subHi) (hsubHi : subHi ≤ s.len) :
    let sub := s.subslice subLo subHi
    BoundsValid h sub ∧
    (∀ idx,
      readBorrowed h sub idx =
        match (sliceList (sliceList obj.data s.lo s.hi) subLo subHi)[idx]? with
        | some w => .ok w
        | none => .outOfBounds) ∧
    (∀ idx, readBorrowed h sub idx ≠ .dangling) := by
  dsimp only
  have hsub_hi_le : s.lo + subHi ≤ obj.data.length := by
    unfold BorrowedSlice.len at hsubHi
    omega
  refine ⟨⟨obj, hparent, hrc, by simp [BorrowedSlice.subslice]; omega,
            by simp [BorrowedSlice.subslice]; exact hsub_hi_le⟩, ?_, ?_⟩
  · intro idx
    rw [sliceList_subslice obj.data s.lo s.hi subLo subHi hsubHi]
    have hlenEq : (s.subslice subLo subHi).len = (s.lo + subHi) - (s.lo + subLo) := rfl
    have hparSub : h (s.subslice subLo subHi).parent = some obj := hparent
    by_cases hlt : idx < (s.subslice subLo subHi).len
    · have hlt' : idx < (s.lo + subHi) - (s.lo + subLo) := hlenEq ▸ hlt
      rw [sliceList_getElem?_lt obj.data (s.lo + subLo) (s.lo + subHi) idx hlt']
      unfold readBorrowed
      rw [hparSub]
      simp only [hlt, ↓reduceIte]
      rfl
    · have hge : (s.lo + subHi) - (s.lo + subLo) ≤ idx := by
        rw [hlenEq] at hlt
        omega
      rw [sliceList_getElem?_ge obj.data (s.lo + subLo) (s.lo + subHi) idx hge]
      unfold readBorrowed
      rw [hparSub]
      simp only [hlt, ↓reduceIte]
  · intro idx
    have hparSub : h (s.subslice subLo subHi).parent = some obj := hparent
    unfold readBorrowed
    rw [hparSub]
    by_cases hlt : idx < (s.subslice subLo subHi).len
    · simp only [hlt, ↓reduceIte]
      cases obj.data[(s.subslice subLo subHi).lo + idx]? <;> simp
    · simp [hlt]

/-- **Theorem 6 (`dominated_borrow_slice_elision_sound` — Master End-to-End Theorem)**:
    For any parent array satisfying `BoundsValid`, dominated by its live region
    (`ParentLiveDominated`), with zero aliasing writes (`ZeroAliasingWrites`),
    Beyond-Perceus #6 Dominated-Lifetime Zero-Copy `BorrowedSlice` Elision:
      1. Yields bit-identical 64-bit word reads vs both materialized copy AND refcounted slice;
      2. Preserves pointwise identical final heaps and exact Perceus refcounts for all addresses;
      3. Incurs 0 extra allocations (vs +1 for copy) and 0 extra dups/drops (vs +1 dup, +1 drop
         for refcounted borrow);
      4. Never dangles (zero UAF) and satisfies exact `[lo, hi)` bounds semantics. -/
theorem dominated_borrow_slice_elision_sound
    (h0 : Heap) (s : BorrowedSlice) (copyAddr : Nat) (obj0 : ArrayObj) (trace : List StepOp)
    (hparent : h0 s.parent = some obj0)
    (hlo : s.lo ≤ s.hi) (hhi : s.hi ≤ obj0.data.length)
    (hdom : ParentLiveDominated s.parent obj0.rc trace)
    (hz : ZeroAliasingWrites s.parent trace)
    (hfresh : FreshCopyAddr h0 s.parent copyAddr trace) :
    let resB := runBorrowedSlice h0 s trace
    let resC := runCopiedSlice h0 s copyAddr trace
    let resR := runRcSlice h0 s trace
    resB.reads = resC.reads ∧
    resB.reads = resR.reads ∧
    (∀ q, resB.heap q = resC.heap q) ∧
    (∀ q, resB.heap q = resR.heap q) ∧
    resC.metrics.allocs = resB.metrics.allocs + 1 ∧
    resR.metrics.dups = resB.metrics.dups + 1 ∧
    resR.metrics.drops = resB.metrics.drops + 1 ∧
    (∀ r ∈ resB.reads, r ≠ .dangling) ∧
    (∀ idx,
      (idx < s.len →
        ∃ w, readBorrowed resB.heap s idx = .ok w ∧ obj0.data[s.lo + idx]? = some w) ∧
      (s.len ≤ idx →
        readBorrowed resB.heap s idx = .outOfBounds)) := by
  have hnoW := zeroAliasingWrites_implies_nonOverlapping s trace hz
  have hcopy := borrowed_slice_bit_identical_to_copy h0 s copyAddr obj0 trace
    hparent hlo hhi hdom hnoW hfresh
  have hrc := borrowed_slice_matches_rc_slice_zero_extra_rc_ops h0 s obj0 trace
    hparent hdom
  have hbounds := borrowed_slice_bounds_exact h0 s obj0 trace
    hparent hlo hhi hdom hnoW
  exact ⟨hcopy.1, hrc.1, hcopy.2.2.1, hrc.2.1, hcopy.2.2.2.1, hrc.2.2.2.1,
    hrc.2.2.2.2, hcopy.2.1, hbounds⟩

/-! ============================================================================
    Part 4: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Negative Control 1 (`neg_early_parent_drop_dangles`):
    Violating parent-live dominance by dropping the parent (`rc: 1 → 0`) before a
    slice read causes `BorrowedSlice` to return `.dangling` (UAF), whereas the
    materialized copy still returns `.ok 0xDEADBEEF`. -/
theorem neg_early_parent_drop_dangles :
    let h0 : Heap := heapUpdate (fun _ => none) 0 (some { rc := 1, data := [10, 0xDEADBEEF, 30] })
    let s : BorrowedSlice := { parent := 0, lo := 1, hi := 2 }
    let trace : List StepOp := [.drop 0, .readSlice 0]
    (runBorrowedSlice h0 s trace).reads = [.dangling] ∧
    (runCopiedSlice h0 s 1 trace).reads = [.ok 0xDEADBEEF] ∧
    (runBorrowedSlice h0 s trace).reads ≠ (runCopiedSlice h0 s 1 trace).reads := by
  decide

/-- Negative Control 2 (`neg_aliasing_write_corrupts_slice`):
    Violating `ZeroAliasingWrites` by writing to `parent` inside `[lo, hi)` before
    reading causes `BorrowedSlice` to observe the mutated word `0xBAD0` instead of
    the original word `0xCAFE` observed by the materialized copy. -/
theorem neg_aliasing_write_corrupts_slice :
    let h0 : Heap := heapUpdate (fun _ => none) 0 (some { rc := 1, data := [1, 0xCAFE, 3] })
    let s : BorrowedSlice := { parent := 0, lo := 1, hi := 2 }
    let trace : List StepOp := [.writeElem 0 1 0xBAD0, .readSlice 0]
    (runBorrowedSlice h0 s trace).reads = [.ok 0xBAD0] ∧
    (runCopiedSlice h0 s 1 trace).reads = [.ok 0xCAFE] ∧
    (runBorrowedSlice h0 s trace).reads ≠ (runCopiedSlice h0 s 1 trace).reads := by
  decide

/-- Negative Control 3 (`neg_invalid_bounds_hi_gt_len`):
    Violating `hi ≤ parent.data.length` allows an index `idx < s.len` to fail with
    `.outOfBounds` even though the parent is live and `idx < s.len`. -/
theorem neg_invalid_bounds_hi_gt_len :
    let h0 : Heap := heapUpdate (fun _ => none) 0 (some { rc := 1, data := [10, 20] })
    let s : BorrowedSlice := { parent := 0, lo := 1, hi := 5 }
    2 < s.len ∧ readBorrowed h0 s 2 = .outOfBounds := by
  decide

/-- Negative Control 4 (`neg_unbalanced_dup_leaks_refcount`):
    Performing `dup(parent)` on slice creation without a matching `drop(parent)`
    leaves `parent.rc = 2` instead of `1`, breaking exact refcount preservation. -/
theorem neg_unbalanced_dup_leaks_refcount :
    let h0 : Heap := heapUpdate (fun _ => none) 0 (some { rc := 1, data := [42] })
    let s : BorrowedSlice := { parent := 0, lo := 0, hi := 1 }
    let hLeaked := applyDup h0 s.parent
    (runBorrowedSlice h0 s [.readSlice 0]).heap 0 = some { rc := 1, data := [42] } ∧
    hLeaked 0 = some { rc := 2, data := [42] } ∧
    (runBorrowedSlice h0 s [.readSlice 0]).heap 0 ≠ hLeaked 0 := by
  decide

/-! ============================================================================
    Part 5: Zero-Trust Axiom Audit
    ============================================================================ -/

/--
info: 'ZedVerify.DominatedBorrowSliceSound.parent_invariance_under_dominated_window' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.parent_invariance_under_dominated_window

/--
info: 'ZedVerify.DominatedBorrowSliceSound.borrowed_slice_bit_identical_to_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.borrowed_slice_bit_identical_to_copy

/--
info: 'ZedVerify.DominatedBorrowSliceSound.borrowed_slice_matches_rc_slice_zero_extra_rc_ops' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.borrowed_slice_matches_rc_slice_zero_extra_rc_ops

/--
info: 'ZedVerify.DominatedBorrowSliceSound.borrowed_slice_bounds_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.borrowed_slice_bounds_exact

/--
info: 'ZedVerify.DominatedBorrowSliceSound.nested_subslice_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.nested_subslice_sound

/--
info: 'ZedVerify.DominatedBorrowSliceSound.dominated_borrow_slice_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.dominated_borrow_slice_elision_sound

/--
info: 'ZedVerify.DominatedBorrowSliceSound.neg_early_parent_drop_dangles' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.neg_early_parent_drop_dangles

/--
info: 'ZedVerify.DominatedBorrowSliceSound.neg_aliasing_write_corrupts_slice' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.neg_aliasing_write_corrupts_slice

/--
info: 'ZedVerify.DominatedBorrowSliceSound.neg_invalid_bounds_hi_gt_len' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.neg_invalid_bounds_hi_gt_len

/--
info: 'ZedVerify.DominatedBorrowSliceSound.neg_unbalanced_dup_leaks_refcount' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DominatedBorrowSliceSound.neg_unbalanced_dup_leaks_refcount

end ZedVerify.DominatedBorrowSliceSound
