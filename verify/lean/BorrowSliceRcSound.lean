/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Zero-RC Borrowed Array/Slice Views (`ir_opt_borrow_slice`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BorrowSliceRcSound.lean

  Complete standalone, zero-import, zero-trust formal proofs of the soundness of
  `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed`:
  eliminating matched `rc_dup`/`rc_drop` pairs and slice allocation on read-only,
  non-escaping slices preserves reference counts >= 1 throughout the borrow region,
  preserves bit-exact observable reads, and yields zero live-object delta on exit.

  Structure:
    Part 1 — Clamped Borrowed-Slice Geometry (`emit_view` & `rw_i`)
      - `clampLo_nonneg`, `clampLo_le_plen`, `clampHi_le_plen`
      - `sliceLen_nonneg`, `clampLo_add_sliceLen_le_plen`
      - `safeCheckedIdx_in_bounds`, `safeCheckedIdx_oob`
      - `extractSlice_length`, `extractSlice_getElem?_lt`, `extractSlice_getElem?_ge`
      - `checkedPayloadGet_extractSlice`

    Part 2 — Perceus Heap, Live-Object Cardinality & Reference-Count Operational Semantics
      - Exact Perceus reference-counted heap (`HeapObj`, `HeapState`) with
        allocation/free ledgers, RC dup/drop ledgers, and exact finite-prefix
        live-object cardinality `countLive`.
      - Operational semantics for slice materialization (`mkSlice`), `rcDup`, `rcDrop`,
        `sliceLenOp`, `sliceGetUnchecked`, `sliceGetChecked`, `parentWrite`,
        `escapeSlice`, `roOp`, `emitConstLen`, and `nop`.
      - Well-formedness invariant (`HeapWf`): every live object has `rc >= 1`.

    Part 3 — Static Analysis Certificate & `ir_opt_borrow_slice` Transformation
      - `RegionNonEscaping`, `RegionParentReadOnly`, `BalancedSliceRc`, `MatchedInteriorRc`.
      - `rewriteOp`, `rewriteRegion`, `origBorrowTrace`, `optBorrowTrace`.
      - `BorrowSliceCert` mirroring `classify_uses`, `is_safe_live`, `parent_ok`.

    Part 4 — Core Soundness Theorems
      - `entry_establishes_simRel`
      - `step_preserves_simRel_dup`, `step_preserves_simRel_drop`, `step_preserves_simRel_other`
      - `region_interior_sim_sound`
      - `borrow_region_rc_ge_one_throughout` (every intermediate state has `parent.rc >= 1`)
      - `exit_zero_live_object_delta` (pointwise identical heap, exact `countLive` equality,
        and zero `(allocs - frees)` live-object delta on exit)
      - `borrow_slice_rc_elision_master_sound` (Master End-to-End Theorem)
      - `sequential_borrow_regions_compose` (multi-pass / sequential composition)
      - `cryptosafe_fn_untouched` (`@cryptosafe` verbatim preservation)

    Part 5 — Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
      - `neg_escaping_slice_breaks_exit_delta`
      - `neg_unmatched_rc_drop_underflows`
      - `neg_unmatched_rc_dup_leaks_live_object`
      - `neg_parent_drop_during_borrow_causes_uaf`
      - `neg_parent_mutation_corrupts_borrowed_read`
      - `neg_missing_checked_clamp_reads_past_slice_end`

    Part 6 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BorrowSliceRcSound.lean
-/

namespace ZedVerify.BorrowSliceRcSound

/-! ============================================================================
    Part 1: Clamped Borrowed-Slice Geometry (`emit_view` & `rw_i`)
    ============================================================================ -/

/-- Mirrors `cl_lo` computation in `emit_view` (`ir_opt_borrow_slice.zed:331-335`):
    clamps `lo` to `[0, plen]`. -/
def clampLo (lo plen : Int) : Int :=
  let lo0 := if lo < 0 then 0 else lo
  if lo0 > plen then plen else lo0

/-- Mirrors `cl_hi` computation in `emit_view` (`ir_opt_borrow_slice.zed:336-337`):
    clamps `hi` from above by `plen`. -/
def clampHi (hi plen : Int) : Int :=
  if hi > plen then plen else hi

/-- Mirrors `slen` computation in `emit_view` (`ir_opt_borrow_slice.zed:338-340`):
    `max(0, cl_hi - cl_lo)`. -/
def sliceLen (lo hi plen : Int) : Int :=
  let clLo := clampLo lo plen
  let clHi := clampHi hi plen
  if clHi > clLo then clHi - clLo else 0

/-- Mirrors `safe_i` in `rw_i` (`ir_opt_borrow_slice.zed:356-358`):
    for checked indexing, if `0 <= idx < slen` (equivalently unsigned `idx <u slen`
    for non-negative `slen`), maps to `clLo + idx`; otherwise maps to sentinel `plen`
    so the parent's checked lookup triggers the exact same OOB path. -/
def safeCheckedIdx (clLo slen plen idx : Int) : Int :=
  if 0 ≤ idx ∧ idx < slen then clLo + idx else plen

theorem clampLo_nonneg (lo plen : Int) (hPlen : 0 ≤ plen) :
    0 ≤ clampLo lo plen := by
  unfold clampLo
  dsimp only
  split <;> split <;> omega

theorem clampLo_le_plen (lo plen : Int) :
    clampLo lo plen ≤ plen := by
  unfold clampLo
  dsimp only
  split <;> split <;> omega

theorem clampHi_le_plen (hi plen : Int) :
    clampHi hi plen ≤ plen := by
  unfold clampHi
  split <;> omega

theorem sliceLen_nonneg (lo hi plen : Int) :
    0 ≤ sliceLen lo hi plen := by
  unfold sliceLen
  dsimp only
  split <;> omega

theorem clampLo_add_sliceLen_le_plen (lo hi plen : Int) :
    clampLo lo plen + sliceLen lo hi plen ≤ plen := by
  have hLo : clampLo lo plen ≤ plen := clampLo_le_plen lo plen
  have hHi : clampHi hi plen ≤ plen := clampHi_le_plen hi plen
  unfold sliceLen
  dsimp only
  split <;> omega

theorem safeCheckedIdx_in_bounds (lo hi plen idx : Int)
    (hPlen : 0 ≤ plen)
    (hLo : 0 ≤ idx) (hHi : idx < sliceLen lo hi plen) :
    safeCheckedIdx (clampLo lo plen) (sliceLen lo hi plen) plen idx = clampLo lo plen + idx ∧
    0 ≤ clampLo lo plen + idx ∧
    clampLo lo plen + idx < plen := by
  have hClLo0 : 0 ≤ clampLo lo plen := clampLo_nonneg lo plen hPlen
  have hEnd : clampLo lo plen + sliceLen lo hi plen ≤ plen := clampLo_add_sliceLen_le_plen lo hi plen
  refine ⟨?_, ?_, ?_⟩
  · unfold safeCheckedIdx
    simp [hLo, hHi]
  · omega
  · omega

theorem safeCheckedIdx_oob (clLo slen plen idx : Int)
    (hOob : ¬ (0 ≤ idx ∧ idx < slen)) :
    safeCheckedIdx clLo slen plen idx = plen := by
  unfold safeCheckedIdx
  simp [hOob]

/-- Natural-number slice extraction mirroring materialized `s1_arr_slice` payload copy:
    extracts `slen` elements starting at `clLo` from `xs`. -/
def extractSlice (xs : List UInt64) (clLo slen : Nat) : List UInt64 :=
  (xs.drop clLo).take slen

theorem extractSlice_length (xs : List UInt64) (clLo slen : Nat)
    (hBound : clLo + slen ≤ xs.length) :
    (extractSlice xs clLo slen).length = slen := by
  unfold extractSlice
  simp [List.length_take, List.length_drop]
  omega

theorem extractSlice_getElem?_lt (xs : List UInt64) (clLo slen idx : Nat)
    (hIdx : idx < slen) :
    (extractSlice xs clLo slen)[idx]? = xs[clLo + idx]? := by
  unfold extractSlice
  rw [List.getElem?_take_of_lt hIdx, List.getElem?_drop]

theorem extractSlice_getElem?_ge (xs : List UInt64) (clLo slen idx : Nat)
    (hIdx : slen ≤ idx) :
    (extractSlice xs clLo slen)[idx]? = none := by
  unfold extractSlice
  have hNotLt : ¬ idx < slen := Nat.not_lt.mpr hIdx
  simp [List.getElem?_take, hNotLt]

/-- Checked element lookup on a payload list given an `Int` index and OOB fallback. -/
def checkedPayloadGet (payload : List UInt64) (idx : Int) (oob : UInt64) : UInt64 :=
  if 0 ≤ idx ∧ idx < (payload.length : Int) then
    match payload[idx.toNat]? with
    | some w => w
    | none => oob
  else
    oob

/-- Checked lookup on `extractSlice pPayload clLo slen` is bit-identical to
    checked lookup on `pPayload` using `safeCheckedIdx clLo slen plen idx`. -/
theorem checkedPayloadGet_extractSlice (pPayload : List UInt64) (clLo slen plen : Nat)
    (idx : Int) (oob : UInt64)
    (hLen : pPayload.length = plen)
    (hBound : clLo + slen ≤ plen) :
    checkedPayloadGet (extractSlice pPayload clLo slen) idx oob =
    checkedPayloadGet pPayload (safeCheckedIdx (clLo : Int) (slen : Int) (plen : Int) idx) oob := by
  have hExLen : (extractSlice pPayload clLo slen).length = slen :=
    extractSlice_length pPayload clLo slen (by omega)
  unfold checkedPayloadGet
  by_cases hIn : 0 ≤ idx ∧ idx < (slen : Int)
  · have hSafe : safeCheckedIdx (clLo : Int) (slen : Int) (plen : Int) idx = (clLo : Int) + idx := by
      unfold safeCheckedIdx
      simp [hIn]
    rw [hSafe]
    have hIn1 : 0 ≤ idx ∧ idx < ((extractSlice pPayload clLo slen).length : Int) := by
      rw [hExLen]; exact hIn
    have hIn2 : 0 ≤ (clLo : Int) + idx ∧ (clLo : Int) + idx < (pPayload.length : Int) := by
      omega
    simp only [hIn1, hIn2]
    have hIdxNat : idx.toNat < slen := by omega
    have hToNat : ((clLo : Int) + idx).toNat = clLo + idx.toNat := by omega
    rw [hToNat, extractSlice_getElem?_lt pPayload clLo slen idx.toNat hIdxNat]
  · have hSafe : safeCheckedIdx (clLo : Int) (slen : Int) (plen : Int) idx = (plen : Int) :=
      safeCheckedIdx_oob (clLo : Int) (slen : Int) (plen : Int) idx hIn
    rw [hSafe]
    have hOut1 : ¬ (0 ≤ idx ∧ idx < ((extractSlice pPayload clLo slen).length : Int)) := by
      rw [hExLen]; exact hIn
    have hOut2 : ¬ (0 ≤ (plen : Int) ∧ (plen : Int) < (pPayload.length : Int)) := by
      omega
    simp only [hOut1, hOut2, ↓reduceIte]

/-- Pure helper for updating a single element in a payload list. -/
def listSet (xs : List UInt64) (idx : Nat) (v : UInt64) : List UInt64 :=
  match xs, idx with
  | [], _ => []
  | _ :: rest, 0 => v :: rest
  | x :: rest, n + 1 => x :: listSet rest n v

theorem listSet_length (xs : List UInt64) (idx : Nat) (v : UInt64) :
    (listSet xs idx v).length = xs.length := by
  induction xs generalizing idx with
  | nil => simp [listSet]
  | cons x rest ih =>
    cases idx with
    | zero => simp [listSet]
    | succ n => simp [listSet, ih]

theorem listSet_getElem?_eq (xs : List UInt64) (idx : Nat) (v : UInt64)
    (h : idx < xs.length) :
    (listSet xs idx v)[idx]? = some v := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x rest ih =>
    cases idx with
    | zero => simp [listSet]
    | succ n =>
      simp only [listSet, List.getElem?_cons_succ]
      apply ih
      simp only [List.length_cons] at h
      omega

/-! ============================================================================
    Part 2: Perceus Heap, Live-Object Cardinality & RC Operational Semantics
    ============================================================================ -/

/-- Heap object identifier. -/
abbrev ObjId := Nat

/-- A Perceus heap-allocated buffer object with exact reference count `rc`
    and 64-bit word payload `payload`. -/
structure HeapObj where
  rc : Nat
  payload : List UInt64
  deriving DecidableEq, Repr

/-- Total map from heap address to optional live object. -/
abbrev Heap := ObjId → Option HeapObj

/-- Pointwise heap update. -/
def heapUpdate (h : Heap) (p : ObjId) (v : Option HeapObj) : Heap :=
  fun q => if q = p then v else h q

theorem heapUpdate_eq (h : Heap) (p : ObjId) (v : Option HeapObj) :
    heapUpdate h p v p = v := by
  simp [heapUpdate]

theorem heapUpdate_ne (h : Heap) (p q : ObjId) (v : Option HeapObj) (hne : q ≠ p) :
    heapUpdate h p v q = h q := by
  simp [heapUpdate, hne]

/-- Exact number of live objects in heap `h` across address range `[0, bound)`. -/
def countLive (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => (if (h n).isSome then 1 else 0) + countLive h n

theorem countLive_eq_of_pointwise (h1 h2 : Heap) (bound : Nat)
    (hEq : ∀ q, q < bound → h1 q = h2 q) :
    countLive h1 bound = countLive h2 bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    simp only [countLive]
    rw [hEq n (Nat.lt_succ_self n), ih (fun q hq => hEq q (Nat.lt_succ_of_lt hq))]

theorem countLive_diff_one_slot (h1 h2 : Heap) (slot bound : Nat) (obj : HeapObj)
    (hLt : slot < bound)
    (hAt1 : h1 slot = some obj)
    (hAt2 : h2 slot = none)
    (hOther : ∀ q, q ≠ slot → h1 q = h2 q) :
    countLive h1 bound = countLive h2 bound + 1 := by
  induction bound with
  | zero => omega
  | succ n ih =>
    simp only [countLive]
    by_cases hsn : n = slot
    · subst hsn
      rw [hAt1, hAt2]
      have hRest : countLive h1 n = countLive h2 n :=
        countLive_eq_of_pointwise h1 h2 n (fun q hq => hOther q (by omega))
      simp [hRest]
      omega
    · have hLtN : slot < n := by omega
      have hAtN : h1 n = h2 n := hOther n hsn
      rw [hAtN, ih hLtN]
      omega

/-- Machine state tracking the Perceus heap, allocation/free ledgers,
    RC dup/drop traffic ledgers, and fault flag. -/
structure HeapState where
  objs : Heap
  allocs : Nat
  frees : Nat
  rcDups : Nat
  rcDrops : Nat
  faulted : Bool

/-- Net live-object balance tracked by allocation minus free counters (`allocs - frees`). -/
def netLiveBalance (st : HeapState) : Int :=
  (st.allocs : Int) - (st.frees : Int)

/-- Net live-object delta between entry state `stStart` and exit state `stEnd`. -/
def liveObjDelta (stStart stEnd : HeapState) : Int :=
  netLiveBalance stEnd - netLiveBalance stStart

/-- Well-formedness of a Perceus heap: every live object has `rc >= 1`. -/
def HeapWf (st : HeapState) : Prop :=
  ∀ q obj, st.objs q = some obj → 1 ≤ obj.rc

/-- Query the reference count of object `q` (0 if freed / absent). -/
def rcOf (st : HeapState) (q : ObjId) : Nat :=
  match st.objs q with
  | none => 0
  | some obj => obj.rc

/-- Observable result emitted by a single IR step (for read equivalence). -/
inductive Obs where
  | none
  | val (w : UInt64)
  | lenVal (n : Nat)
  | fault
  deriving DecidableEq, Repr

/-- IR operations in the borrow-slice region, mirroring `ir_opt_borrow_slice.zed`. -/
inductive IrOp where
  | mkSlice (parent sliceId : ObjId) (lo hi : Int)
  | rcDup (obj : ObjId)
  | rcDrop (obj : ObjId)
  | sliceLenOp (obj : ObjId)
  | sliceGetUnchecked (obj : ObjId) (idx : Nat)
  | sliceGetChecked (obj : ObjId) (idx : Int) (oob : UInt64)
  | parentWrite (obj : ObjId) (idx : Nat) (w : UInt64)
  | escapeSlice (obj : ObjId)
  | roOp (obj : ObjId)
  | emitConstLen (n : Nat)
  | nop
  deriving DecidableEq, Repr

/-- Mark state as faulted. -/
def failState (st : HeapState) : HeapState × Obs :=
  ({ st with faulted := true }, .fault)

/-- Single-step operational semantics of `IrOp` on `HeapState`. -/
def stepOp (st : HeapState) (op : IrOp) : HeapState × Obs :=
  if st.faulted then
    (st, .fault)
  else
    match op with
    | .mkSlice parent sliceId lo hi =>
      match st.objs parent, st.objs sliceId with
      | some pObj, none =>
        let plen : Int := (pObj.payload.length : Int)
        let clLo : Nat := (clampLo lo plen).toNat
        let slen : Nat := (sliceLen lo hi plen).toNat
        let sObj : HeapObj := { rc := 1, payload := extractSlice pObj.payload clLo slen }
        ({ st with
            objs := heapUpdate st.objs sliceId (some sObj)
            allocs := st.allocs + 1 }, .none)
      | _, _ => failState st
    | .rcDup obj =>
      match st.objs obj with
      | some o =>
        ({ st with
            objs := heapUpdate st.objs obj (some { o with rc := o.rc + 1 })
            rcDups := st.rcDups + 1 }, .none)
      | none => failState st
    | .rcDrop obj =>
      match st.objs obj with
      | some o =>
        if o.rc = 0 then
          failState st
        else if o.rc = 1 then
          ({ st with
              objs := heapUpdate st.objs obj none
              frees := st.frees + 1
              rcDrops := st.rcDrops + 1 }, .none)
        else
          ({ st with
              objs := heapUpdate st.objs obj (some { o with rc := o.rc - 1 })
              rcDrops := st.rcDrops + 1 }, .none)
      | none => failState st
    | .sliceLenOp obj =>
      match st.objs obj with
      | some o => (st, .lenVal o.payload.length)
      | none => failState st
    | .sliceGetUnchecked obj idx =>
      match st.objs obj with
      | some o =>
        match o.payload[idx]? with
        | some w => (st, .val w)
        | none => failState st
      | none => failState st
    | .sliceGetChecked obj idx oob =>
      match st.objs obj with
      | some o => (st, .val (checkedPayloadGet o.payload idx oob))
      | none => failState st
    | .parentWrite obj idx w =>
      match st.objs obj with
      | some o =>
        if idx < o.payload.length then
          ({ st with objs := heapUpdate st.objs obj (some { o with payload := listSet o.payload idx w }) }, .none)
        else
          failState st
      | none => failState st
    | .escapeSlice obj =>
      match st.objs obj with
      | some _ => (st, .none)
      | none => failState st
    | .roOp obj =>
      match st.objs obj with
      | some o => (st, .lenVal o.payload.length)
      | none => failState st
    | .emitConstLen n =>
      (st, .lenVal n)
    | .nop =>
      (st, .none)

/-- Multi-step trace execution collecting the exact list of observations. -/
def execTrace (st : HeapState) : List IrOp → HeapState × List Obs
  | [] => (st, [])
  | op :: rest =>
    let (st1, obs1) := stepOp st op
    let (st2, obsRest) := execTrace st1 rest
    (st2, obs1 :: obsRest)

theorem execTrace_nil (st : HeapState) :
    execTrace st [] = (st, []) := rfl

theorem execTrace_cons (st : HeapState) (op : IrOp) (rest : List IrOp) :
    execTrace st (op :: rest) =
      let (st1, obs1) := stepOp st op
      let (st2, obsRest) := execTrace st1 rest
      (st2, obs1 :: obsRest) := rfl

theorem execTrace_append (st : HeapState) (ops1 ops2 : List IrOp) :
    execTrace st (ops1 ++ ops2) =
      let (st1, obs1) := execTrace st ops1
      let (st2, obs2) := execTrace st1 ops2
      (st2, obs1 ++ obs2) := by
  induction ops1 generalizing st with
  | nil => simp [execTrace]
  | cons op rest ih =>
    simp only [List.cons_append, execTrace]
    rw [ih]

/-- Faults are sticky: once `st.faulted = true`, all subsequent states remain faulted. -/
theorem stepOp_faulted_sticky (st : HeapState) (op : IrOp) (hF : st.faulted = true) :
    (stepOp st op).1.faulted = true := by
  simp [stepOp, hF]

theorem execTrace_faulted_sticky (st : HeapState) (ops : List IrOp) (hF : st.faulted = true) :
    (execTrace st ops).1.faulted = true := by
  induction ops generalizing st with
  | nil => exact hF
  | cons op rest ih =>
    simp only [execTrace]
    exact ih (stepOp st op).1 (stepOp_faulted_sticky st op hF)

theorem execTrace_faulted_run (ops : List IrOp) (s : HeapState) (hs : s.faulted = true) :
    (execTrace s ops).1 = s ∧ (execTrace s ops).2 = ops.map (fun _ => .fault) := by
  induction ops with
  | nil => simp [execTrace]
  | cons x xs ih =>
    simp only [execTrace, stepOp, hs, ↓reduceIte]
    exact ⟨ih.1, by simp [ih.2]⟩

/-- If a full trace finishes without faulting, then every prefix finishes without faulting. -/
theorem execTrace_prefix_no_fault (st : HeapState) (ops1 ops2 : List IrOp)
    (hNoF : (execTrace st (ops1 ++ ops2)).1.faulted = false) :
    (execTrace st ops1).1.faulted = false := by
  rw [execTrace_append] at hNoF
  cases h : (execTrace st ops1).1.faulted with
  | false => rfl
  | true =>
    have hSticky := execTrace_faulted_sticky (execTrace st ops1).1 ops2 h
    rw [hSticky] at hNoF
    cases hNoF

/-- Two non-faulted states with pointwise identical heaps behave identically under any trace,
    producing identical observations, identical final heaps, and identical alloc/free deltas. -/
theorem execTrace_same_heap (ops : List IrOp) :
    ∀ (s1 s2 : HeapState),
      s1.faulted = false → s2.faulted = false → (∀ q, s1.objs q = s2.objs q) →
      let (e1, o1) := execTrace s1 ops
      let (e2, o2) := execTrace s2 ops
      o1 = o2 ∧ e1.faulted = e2.faulted ∧ (∀ q, e1.objs q = e2.objs q) ∧
      (e1.allocs : Int) - (s1.allocs : Int) = (e2.allocs : Int) - (s2.allocs : Int) ∧
      (e1.frees : Int) - (s1.frees : Int) = (e2.frees : Int) - (s2.frees : Int) := by
  induction ops with
  | nil =>
    intro s1 s2 hF1 hF2 hEq
    simp [execTrace, hF1, hF2, hEq]
  | cons op rest ih =>
    intro s1 s2 hF1 hF2 hEq
    have hFunEq : s1.objs = s2.objs := funext hEq
    have hOne :
        (stepOp s1 op).2 = (stepOp s2 op).2 ∧
        (stepOp s1 op).1.faulted = (stepOp s2 op).1.faulted ∧
        (∀ q, (stepOp s1 op).1.objs q = (stepOp s2 op).1.objs q) ∧
        ((stepOp s1 op).1.allocs : Int) - (s1.allocs : Int) =
          ((stepOp s2 op).1.allocs : Int) - (s2.allocs : Int) ∧
        ((stepOp s1 op).1.frees : Int) - (s1.frees : Int) =
          ((stepOp s2 op).1.frees : Int) - (s2.frees : Int) := by
      cases op with
      | mkSlice p s lo hi =>
        simp only [stepOp, hF1, hF2, hFunEq, Bool.false_eq_true, ↓reduceIte]
        cases s2.objs p <;> cases s2.objs s <;> simp [failState, hFunEq] <;> omega
      | rcDup o =>
        simp only [stepOp, hF1, hF2, hFunEq, Bool.false_eq_true, ↓reduceIte]
        cases s2.objs o <;> simp [failState, hFunEq]
      | rcDrop o =>
        simp only [stepOp, hF1, hF2, hFunEq, Bool.false_eq_true, ↓reduceIte]
        cases s2.objs o with
        | none => simp [failState, hFunEq]
        | some obj =>
          by_cases h0 : obj.rc = 0
          · simp [h0, failState, hFunEq]
          · by_cases h1 : obj.rc = 1
            · simp [h1]; omega
            · simp [h0, h1]
      | sliceLenOp o =>
        simp only [stepOp, hF1, hF2, hFunEq, Bool.false_eq_true, ↓reduceIte]
        cases s2.objs o <;> simp [failState, hFunEq, hF1, hF2]
      | sliceGetUnchecked o idx =>
        simp only [stepOp, hF1, hF2, hFunEq, Bool.false_eq_true, ↓reduceIte]
        cases s2.objs o with
        | none => simp [failState, hFunEq]
        | some obj => cases h : obj.payload[idx]? <;> simp [h, failState, hFunEq, hF1, hF2]
      | sliceGetChecked o idx oob =>
        simp only [stepOp, hF1, hF2, hFunEq, Bool.false_eq_true, ↓reduceIte]
        cases s2.objs o <;> simp [failState, hFunEq, hF1, hF2]
      | parentWrite o idx w =>
        simp only [stepOp, hF1, hF2, hFunEq, Bool.false_eq_true, ↓reduceIte]
        cases s2.objs o with
        | none => simp [failState, hFunEq]
        | some obj => by_cases hlt : idx < obj.payload.length <;> simp [hlt, failState, hFunEq]
      | escapeSlice o =>
        simp only [stepOp, hF1, hF2, hFunEq, Bool.false_eq_true, ↓reduceIte]
        cases s2.objs o <;> simp [failState, hFunEq, hF1, hF2]
      | roOp o =>
        simp only [stepOp, hF1, hF2, hFunEq, Bool.false_eq_true, ↓reduceIte]
        cases s2.objs o <;> simp [failState, hFunEq, hF1, hF2]
      | emitConstLen n =>
        simp [stepOp, hF1, hF2, hFunEq]
      | nop =>
        simp [stepOp, hF1, hF2, hFunEq]
    obtain ⟨hO1, hF12, hEq1, hA1, hFr1⟩ := hOne
    simp only [execTrace]
    cases hStepF : (stepOp s1 op).1.faulted with
    | false =>
      have hStepF2 : (stepOp s2 op).1.faulted = false := by rw [← hF12, hStepF]
      have hRest := ih (stepOp s1 op).1 (stepOp s2 op).1 hStepF hStepF2 hEq1
      obtain ⟨hOR, hFR, hEqR, hAR, hFrR⟩ := hRest
      refine ⟨by rw [hO1, hOR], hFR, hEqR, by omega, by omega⟩
    | true =>
      have hStepF2 : (stepOp s2 op).1.faulted = true := by rw [← hF12, hStepF]
      obtain ⟨he1, ho1⟩ := execTrace_faulted_run rest (stepOp s1 op).1 hStepF
      obtain ⟨he2, ho2⟩ := execTrace_faulted_run rest (stepOp s2 op).1 hStepF2
      rw [he1, he2, ho1, ho2]
      exact ⟨by rw [hO1], hF12, hEq1, hA1, hFr1⟩

/-! ============================================================================
    Part 3: Static Analysis Certificate & `ir_opt_borrow_slice` Rewrite
    ============================================================================ -/

/-- A single op does not escape, mutate, sub-slice, or re-allocate `sliceId`
    (mirrors `classify_uses` in `ir_opt_borrow_slice.zed:186-225`). -/
def OpNonEscaping (sliceId : ObjId) : IrOp → Prop
  | .mkSlice p s _ _ => p ≠ sliceId ∧ s ≠ sliceId
  | .parentWrite o _ _ => o ≠ sliceId
  | .escapeSlice o => o ≠ sliceId
  | .roOp o => o ≠ sliceId
  | _ => True

/-- Every op in the region is non-escaping for `sliceId`. -/
def RegionNonEscaping (sliceId : ObjId) (body : List IrOp) : Prop :=
  ∀ op ∈ body, OpNonEscaping sliceId op

/-- A single op does not mutate, drop, or overwrite `parent`
    (mirrors `is_safe_live` and `parent_ok` in `ir_opt_borrow_slice.zed:227-299`). -/
def OpParentReadOnly (parent : ObjId) : IrOp → Prop
  | .mkSlice _ s _ _ => s ≠ parent
  | .rcDrop o => o ≠ parent
  | .parentWrite o _ _ => o ≠ parent
  | _ => True

/-- Every op in the borrow region keeps `parent` live and immutable. -/
def RegionParentReadOnly (parent : ObjId) (body : List IrOp) : Prop :=
  ∀ op ∈ body, OpParentReadOnly parent op

/-- Count of `rcDup sliceId` ops in a trace. -/
def countSliceDups (sliceId : ObjId) : List IrOp → Nat
  | [] => 0
  | (.rcDup o) :: rest => (if o = sliceId then 1 else 0) + countSliceDups sliceId rest
  | _ :: rest => countSliceDups sliceId rest

/-- Count of `rcDrop sliceId` ops in a trace. -/
def countSliceDrops (sliceId : ObjId) : List IrOp → Nat
  | [] => 0
  | (.rcDrop o) :: rest => (if o = sliceId then 1 else 0) + countSliceDrops sliceId rest
  | _ :: rest => countSliceDrops sliceId rest

/-- Inductive predicate certifying that `body` has prefix-balanced `rcDup`/`rcDrop`
    operations on `sliceId`, starting at extra dup depth `dStart` (where actual
    `sliceId.rc = 1 + dStart >= 1`) and ending at `dEnd`.
    Every interior `rcDrop sliceId` is matched by a prior active `rcDup sliceId`
    (`d + 1 >= 1`), so `sliceId` stays alive (`rc >= 1`) at every interior point. -/
inductive BalancedSliceRc (sliceId : ObjId) : Nat → List IrOp → Nat → Prop where
  | nil (d : Nat) : BalancedSliceRc sliceId d [] d
  | dup (d dEnd : Nat) (rest : List IrOp) :
      BalancedSliceRc sliceId (d + 1) rest dEnd →
      BalancedSliceRc sliceId d (.rcDup sliceId :: rest) dEnd
  | drop (d dEnd : Nat) (rest : List IrOp) :
      BalancedSliceRc sliceId d rest dEnd →
      BalancedSliceRc sliceId (d + 1) (.rcDrop sliceId :: rest) dEnd
  | other (d dEnd : Nat) (op : IrOp) (rest : List IrOp) :
      op ≠ .rcDup sliceId →
      op ≠ .rcDrop sliceId →
      BalancedSliceRc sliceId d rest dEnd →
      BalancedSliceRc sliceId d (op :: rest) dEnd

/-- A matched borrow-region interior starts at depth `0` (right after `mkSlice` sets `rc = 1`)
    and finishes at depth `0` (so `sliceId.rc = 1` right before the exit `rcDrop sliceId`). -/
abbrev MatchedInteriorRc (sliceId : ObjId) (body : List IrOp) : Prop :=
  BalancedSliceRc sliceId 0 body 0

theorem balancedSliceRc_counts (sliceId : ObjId) {dStart dEnd : Nat} {body : List IrOp}
    (hBal : BalancedSliceRc sliceId dStart body dEnd) :
    dStart + countSliceDups sliceId body = dEnd + countSliceDrops sliceId body := by
  induction hBal with
  | nil d =>
    simp [countSliceDups, countSliceDrops]
  | dup d dEnd rest _ ih =>
    simp [countSliceDups, countSliceDrops]
    omega
  | drop d dEnd rest _ ih =>
    simp [countSliceDups, countSliceDrops]
    omega
  | other d dEnd op rest hNeDup hNeDrop _ ih =>
    cases op with
    | rcDup o =>
      have hNe : o ≠ sliceId := fun h => hNeDup (by rw [h])
      simp [countSliceDups, countSliceDrops, hNe]
      exact ih
    | rcDrop o =>
      have hNe : o ≠ sliceId := fun h => hNeDrop (by rw [h])
      simp [countSliceDups, countSliceDrops, hNe]
      exact ih
    | _ =>
      simp [countSliceDups, countSliceDrops]
      exact ih

theorem matchedInteriorRc_eq_counts (sliceId : ObjId) {body : List IrOp}
    (hMatch : MatchedInteriorRc sliceId body) :
    countSliceDups sliceId body = countSliceDrops sliceId body := by
  have h := balancedSliceRc_counts sliceId hMatch
  omega

/-- Rewriting a single IR op in `ir_opt_borrow_slice` (`rw_i` in `ir_opt_borrow_slice.zed:344-372`):
    - `rcDup sliceId` and `rcDrop sliceId` → `nop` (eliminated, 0 RC traffic)
    - `sliceLenOp sliceId` → `emitConstLen slen`
    - `sliceGetUnchecked sliceId idx` → `sliceGetUnchecked parent (clLo + idx)`
    - `sliceGetChecked sliceId idx oob` → `sliceGetChecked parent (safeCheckedIdx clLo slen plen idx) oob`
    - all other ops → unchanged. -/
def rewriteOp (parent sliceId : ObjId) (clLo slen plen : Nat) : IrOp → IrOp
  | .rcDup o => if o = sliceId then .nop else .rcDup o
  | .rcDrop o => if o = sliceId then .nop else .rcDrop o
  | .sliceLenOp o => if o = sliceId then .emitConstLen slen else .sliceLenOp o
  | .sliceGetUnchecked o idx =>
      if o = sliceId then .sliceGetUnchecked parent (clLo + idx) else .sliceGetUnchecked o idx
  | .sliceGetChecked o idx oob =>
      if o = sliceId then
        .sliceGetChecked parent (safeCheckedIdx (clLo : Int) (slen : Int) (plen : Int) idx) oob
      else
        .sliceGetChecked o idx oob
  | op => op

/-- Rewriting an entire borrow-region interior. -/
def rewriteRegion (parent sliceId : ObjId) (clLo slen plen : Nat) (body : List IrOp) : List IrOp :=
  body.map (rewriteOp parent sliceId clLo slen plen)

/-- Full original borrow region: `[mkSlice parent sliceId lo hi] ++ body ++ [rcDrop sliceId]`. -/
def origBorrowTrace (parent sliceId : ObjId) (lo hi : Int) (body : List IrOp) : List IrOp :=
  .mkSlice parent sliceId lo hi :: (body ++ [.rcDrop sliceId])

/-- Full optimized borrow region: `[nop] ++ rewriteRegion ... body ++ [nop]`
    (zero allocation, zero free, zero `sliceId` RC ops; `nop` slots keep 1-to-1 trace alignment). -/
def optBorrowTrace (parent sliceId : ObjId) (clLo slen plen : Nat) (body : List IrOp) : List IrOp :=
  .nop :: (rewriteRegion parent sliceId clLo slen plen body ++ [.nop])

/-- Complete static certificate produced by `ir_opt_borrow_slice` for a candidate slice. -/
structure BorrowSliceCert (parent sliceId : ObjId) (body : List IrOp) : Prop where
  distinct : sliceId ≠ parent
  nonEscaping : RegionNonEscaping sliceId body
  parentReadOnly : RegionParentReadOnly parent body
  matchedRc : MatchedInteriorRc sliceId body

/-! ============================================================================
    Part 4: Core Soundness Theorems
    ============================================================================ -/

/-- Simulation relation between original state `stO` (with materialized `sliceId` at
    `rc = 1 + depth`) and optimized state `stB` (zero-RC borrowed view with `sliceId` absent). -/
structure SimRel (parent sliceId : ObjId) (clLo slen plen depth : Nat)
    (pPayload : List UInt64) (stO stB : HeapState) : Prop where
  notFaultedO : stO.faulted = false
  notFaultedB : stB.faulted = false
  wfO : HeapWf stO
  wfB : HeapWf stB
  parentLen : pPayload.length = plen
  sliceBound : clLo + slen ≤ plen
  parentLive : ∃ pRc, 1 ≤ pRc ∧
    stO.objs parent = some { rc := pRc, payload := pPayload } ∧
    stB.objs parent = some { rc := pRc, payload := pPayload }
  sliceOrig : stO.objs sliceId = some { rc := 1 + depth, payload := extractSlice pPayload clLo slen }
  sliceOptNone : stB.objs sliceId = none
  otherEq : ∀ q, q ≠ sliceId → stO.objs q = stB.objs q
  allocDelta : stO.allocs = stB.allocs + 1
  freeEq : stO.frees = stB.frees

/-- Every `SimRel` state guarantees `parent` has `rc >= 1` in both original and optimized heaps. -/
theorem simRel_parent_rc_ge_one
    {parent sliceId : ObjId} {clLo slen plen depth : Nat} {pPayload : List UInt64}
    {stO stB : HeapState}
    (hSim : SimRel parent sliceId clLo slen plen depth pPayload stO stB) :
    1 ≤ rcOf stO parent ∧ 1 ≤ rcOf stB parent ∧ rcOf stO parent = rcOf stB parent := by
  obtain ⟨pRc, hPRc, hPO, hPB⟩ := hSim.parentLive
  simp [rcOf, hPO, hPB, hPRc]

/-- Every `SimRel` state guarantees `sliceId` has `rc >= 1` in the original heap and
    exact live-object cardinality difference `+1` across any bound `> sliceId`. -/
theorem simRel_interior_live_count
    {parent sliceId : ObjId} {clLo slen plen depth : Nat} {pPayload : List UInt64}
    {stO stB : HeapState} (bound : Nat)
    (hLt : sliceId < bound)
    (hSim : SimRel parent sliceId clLo slen plen depth pPayload stO stB) :
    1 ≤ rcOf stO sliceId ∧
    countLive stO.objs bound = countLive stB.objs bound + 1 ∧
    netLiveBalance stO = netLiveBalance stB + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rcOf, hSim.sliceOrig]
  · exact countLive_diff_one_slot stO.objs stB.objs sliceId bound
      { rc := 1 + depth, payload := extractSlice pPayload clLo slen }
      hLt hSim.sliceOrig hSim.sliceOptNone hSim.otherEq
  · dsimp only [netLiveBalance]
    have ha := hSim.allocDelta
    have hf := hSim.freeEq
    omega

/-- **Theorem 1 (`entry_establishes_simRel`)**:
    Entering the borrow region via `mkSlice parent sliceId lo hi` (original) vs. `nop` (optimized)
    from a well-formed state where `parent` is live (`rc >= 1`) and `sliceId` is fresh (`none`)
    establishes `SimRel` at `depth = 0`, produces identical observations, and eliminates 1 allocation. -/
theorem entry_establishes_simRel
    (st0 : HeapState) (parent sliceId : ObjId) (lo hi : Int) (pObj : HeapObj)
    (hDistinct : sliceId ≠ parent)
    (hNotFault : st0.faulted = false)
    (hWf : HeapWf st0)
    (hParent : st0.objs parent = some pObj)
    (hFresh : st0.objs sliceId = none) :
    let plen := pObj.payload.length
    let clLo := (clampLo lo (plen : Int)).toNat
    let slen := (sliceLen lo hi (plen : Int)).toNat
    let stO1 := (stepOp st0 (.mkSlice parent sliceId lo hi)).1
    let obsO1 := (stepOp st0 (.mkSlice parent sliceId lo hi)).2
    let stB1 := (stepOp st0 .nop).1
    let obsB1 := (stepOp st0 .nop).2
    SimRel parent sliceId clLo slen plen 0 pObj.payload stO1 stB1 ∧
    obsO1 = obsB1 ∧
    stO1.rcDups = stB1.rcDups ∧
    stO1.rcDrops = stB1.rcDrops := by
  have hPlenNN : (0 : Int) ≤ (pObj.payload.length : Int) := Int.natCast_nonneg _
  have hClLo0 : 0 ≤ clampLo lo (pObj.payload.length : Int) := clampLo_nonneg lo _ hPlenNN
  have hSlen0 : 0 ≤ sliceLen lo hi (pObj.payload.length : Int) := sliceLen_nonneg lo hi _
  have hEndInt : clampLo lo (pObj.payload.length : Int) + sliceLen lo hi (pObj.payload.length : Int) ≤
      (pObj.payload.length : Int) := clampLo_add_sliceLen_le_plen lo hi _
  have hBound : (clampLo lo (pObj.payload.length : Int)).toNat +
      (sliceLen lo hi (pObj.payload.length : Int)).toNat ≤ pObj.payload.length := by
    omega
  have hParentRc : 1 ≤ pObj.rc := hWf parent pObj hParent
  simp only [stepOp, hNotFault, hParent, hFresh, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, trivial, trivial, trivial⟩
  refine {
    notFaultedO := rfl
    notFaultedB := hNotFault
    wfO := ?_
    wfB := hWf
    parentLen := rfl
    sliceBound := hBound
    parentLive := ⟨pObj.rc, hParentRc, ?_, hParent⟩
    sliceOrig := by simp [heapUpdate]
    sliceOptNone := hFresh
    otherEq := fun q hNe => by simp [heapUpdate, hNe]
    allocDelta := rfl
    freeEq := rfl
  }
  · intro q obj hq
    by_cases hqs : q = sliceId
    · subst hqs
      simp [heapUpdate] at hq
      rw [← hq]
      dsimp only
      omega
    · simp [heapUpdate, hqs] at hq
      exact hWf q obj hq
  · have hNe : parent ≠ sliceId := fun h => hDistinct h.symm
    simp [heapUpdate, hNe, hParent]

/-- **Theorem 2 (`step_preserves_simRel_dup`)**:
    Eliminating `rcDup sliceId` advances `depth` by `+1`, preserves `SimRel`, keeps
    `parent.rc >= 1`, yields identical observations, and saves 1 `rcDup`. -/
theorem step_preserves_simRel_dup
    {parent sliceId : ObjId} {clLo slen plen depth : Nat} {pPayload : List UInt64}
    {stO stB : HeapState}
    (hDistinct : sliceId ≠ parent)
    (hSim : SimRel parent sliceId clLo slen plen depth pPayload stO stB) :
    let stO1 := (stepOp stO (.rcDup sliceId)).1
    let obsO1 := (stepOp stO (.rcDup sliceId)).2
    let stB1 := (stepOp stB (rewriteOp parent sliceId clLo slen plen (.rcDup sliceId))).1
    let obsB1 := (stepOp stB (rewriteOp parent sliceId clLo slen plen (.rcDup sliceId))).2
    SimRel parent sliceId clLo slen plen (depth + 1) pPayload stO1 stB1 ∧
    obsO1 = obsB1 ∧
    stO1.rcDups = stO.rcDups + 1 ∧ stB1.rcDups = stB.rcDups ∧
    stO1.rcDrops = stO.rcDrops ∧ stB1.rcDrops = stB.rcDrops := by
  obtain ⟨pRc, hPRc, hPO, hPB⟩ := hSim.parentLive
  have hNePS : parent ≠ sliceId := fun h => hDistinct h.symm
  simp only [rewriteOp, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB, hSim.sliceOrig,
    Bool.false_eq_true]
  refine ⟨?_, trivial, trivial, trivial, trivial, trivial⟩
  refine {
    notFaultedO := rfl
    notFaultedB := hSim.notFaultedB
    wfO := ?_
    wfB := hSim.wfB
    parentLen := hSim.parentLen
    sliceBound := hSim.sliceBound
    parentLive := ⟨pRc, hPRc, by simp [heapUpdate, hNePS, hPO], hPB⟩
    sliceOrig := by simp [heapUpdate, Nat.add_assoc]
    sliceOptNone := hSim.sliceOptNone
    otherEq := fun q hNe => by
      simp [heapUpdate, hNe]
      exact hSim.otherEq q hNe
    allocDelta := hSim.allocDelta
    freeEq := hSim.freeEq
  }
  · intro q obj hq
    by_cases hqs : q = sliceId
    · subst hqs
      simp [heapUpdate] at hq
      rw [← hq]
      dsimp only
      omega
    · simp [heapUpdate, hqs] at hq
      exact hSim.wfO q obj hq

/-- **Theorem 3 (`step_preserves_simRel_drop`)**:
    Eliminating a matched interior `rcDrop sliceId` (when `depth = d + 1`, so `sliceId.rc = d + 2 >= 2`)
    decrements `depth` to `d`, preserves `SimRel` without freeing `sliceId`, keeps
    `parent.rc >= 1`, yields identical observations, and saves 1 `rcDrop`. -/
theorem step_preserves_simRel_drop
    {parent sliceId : ObjId} {clLo slen plen d : Nat} {pPayload : List UInt64}
    {stO stB : HeapState}
    (hDistinct : sliceId ≠ parent)
    (hSim : SimRel parent sliceId clLo slen plen (d + 1) pPayload stO stB) :
    let stO1 := (stepOp stO (.rcDrop sliceId)).1
    let obsO1 := (stepOp stO (.rcDrop sliceId)).2
    let stB1 := (stepOp stB (rewriteOp parent sliceId clLo slen plen (.rcDrop sliceId))).1
    let obsB1 := (stepOp stB (rewriteOp parent sliceId clLo slen plen (.rcDrop sliceId))).2
    SimRel parent sliceId clLo slen plen d pPayload stO1 stB1 ∧
    obsO1 = obsB1 ∧
    stO1.rcDups = stO.rcDups ∧ stB1.rcDups = stB.rcDups ∧
    stO1.rcDrops = stO.rcDrops + 1 ∧ stB1.rcDrops = stB.rcDrops := by
  obtain ⟨pRc, hPRc, hPO, hPB⟩ := hSim.parentLive
  have hNePS : parent ≠ sliceId := fun h => hDistinct h.symm
  have hRcNe0 : (1 + (d + 1) = 0) = False := by simp
  have hRcNe1 : (1 + (d + 1) = 1) = False := by simp
  simp only [rewriteOp, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB, hSim.sliceOrig,
    hRcNe0, hRcNe1, Bool.false_eq_true]
  refine ⟨?_, trivial, trivial, trivial, trivial, trivial⟩
  refine {
    notFaultedO := rfl
    notFaultedB := hSim.notFaultedB
    wfO := ?_
    wfB := hSim.wfB
    parentLen := hSim.parentLen
    sliceBound := hSim.sliceBound
    parentLive := ⟨pRc, hPRc, by simp [heapUpdate, hNePS, hPO], hPB⟩
    sliceOrig := by
      simp only [heapUpdate, ↓reduceIte, Option.some.injEq]
      have hArith : 1 + (d + 1) - 1 = 1 + d := by omega
      rw [hArith]
    sliceOptNone := hSim.sliceOptNone
    otherEq := fun q hNe => by
      simp [heapUpdate, hNe]
      exact hSim.otherEq q hNe
    allocDelta := hSim.allocDelta
    freeEq := hSim.freeEq
  }
  · intro q obj hq
    by_cases hqs : q = sliceId
    · subst hqs
      simp [heapUpdate] at hq
      rw [← hq]
      dsimp only
      omega
    · simp [heapUpdate, hqs] at hq
      exact hSim.wfO q obj hq

/-- **Theorem 4 (`step_preserves_simRel_other`)**:
    For any non-`rcDup sliceId`, non-`rcDrop sliceId` op satisfying `OpNonEscaping` and
    `OpParentReadOnly` that does not fault in the original trace, executing the original op
    vs. `rewriteOp` preserves `SimRel` at the same `depth`, keeps `parent.rc >= 1`,
    emits bit-identical observations, and incurs identical RC traffic. -/
theorem step_preserves_simRel_other
    {parent sliceId : ObjId} {clLo slen plen depth : Nat} {pPayload : List UInt64}
    {stO stB : HeapState} {op : IrOp}
    (hNonEsc : OpNonEscaping sliceId op)
    (hParentRO : OpParentReadOnly parent op)
    (hNeDup : op ≠ .rcDup sliceId)
    (hNeDrop : op ≠ .rcDrop sliceId)
    (hSim : SimRel parent sliceId clLo slen plen depth pPayload stO stB)
    (hNoFaultO : (stepOp stO op).1.faulted = false) :
    let stO1 := (stepOp stO op).1
    let obsO1 := (stepOp stO op).2
    let stB1 := (stepOp stB (rewriteOp parent sliceId clLo slen plen op)).1
    let obsB1 := (stepOp stB (rewriteOp parent sliceId clLo slen plen op)).2
    SimRel parent sliceId clLo slen plen depth pPayload stO1 stB1 ∧
    obsO1 = obsB1 ∧
    (stO1.rcDups : Int) - (stB1.rcDups : Int) = (stO.rcDups : Int) - (stB.rcDups : Int) ∧
    (stO1.rcDrops : Int) - (stB1.rcDrops : Int) = (stO.rcDrops : Int) - (stB.rcDrops : Int) := by
  obtain ⟨pRc, hPRc, hPO, hPB⟩ := hSim.parentLive
  cases op with
  | mkSlice p s lo hi =>
    obtain ⟨hpNeSlice, hsNeSlice⟩ := hNonEsc
    have hsNeParent : s ≠ parent := hParentRO
    have hPOEq : stO.objs p = stB.objs p := hSim.otherEq p hpNeSlice
    have hSOEq : stO.objs s = stB.objs s := hSim.otherEq s hsNeSlice
    simp only [rewriteOp, stepOp, hSim.notFaultedO, hSim.notFaultedB, Bool.false_eq_true, ↓reduceIte] at hNoFaultO ⊢
    rw [← hPOEq, ← hSOEq]
    cases hP : stO.objs p with
    | none => simp [hP, failState] at hNoFaultO
    | some po =>
      cases hS : stO.objs s with
      | some _ => simp [hP, hS, failState] at hNoFaultO
      | none =>
        refine ⟨?_, rfl, rfl, rfl⟩
        refine {
          notFaultedO := rfl
          notFaultedB := rfl
          wfO := ?_
          wfB := ?_
          parentLen := hSim.parentLen
          sliceBound := hSim.sliceBound
          parentLive := ⟨pRc, hPRc,
            by simp [heapUpdate, Ne.symm hsNeParent, hPO],
            by simp [heapUpdate, Ne.symm hsNeParent, hPB]⟩
          sliceOrig := by simp [heapUpdate, Ne.symm hsNeSlice, hSim.sliceOrig]
          sliceOptNone := by simp [heapUpdate, Ne.symm hsNeSlice, hSim.sliceOptNone]
          otherEq := fun q hNe => by
            by_cases hqs : q = s
            · subst hqs; simp [heapUpdate]
            · simp [heapUpdate, hqs]; exact hSim.otherEq q hNe
          allocDelta := by dsimp only; have := hSim.allocDelta; omega
          freeEq := hSim.freeEq
        }
        · intro q obj hq
          by_cases hqs : q = s
          · subst hqs; simp [heapUpdate] at hq; rw [← hq]; dsimp only; omega
          · simp [heapUpdate, hqs] at hq; exact hSim.wfO q obj hq
        · intro q obj hq
          by_cases hqs : q = s
          · subst hqs; simp [heapUpdate] at hq; rw [← hq]; dsimp only; omega
          · simp [heapUpdate, hqs] at hq; exact hSim.wfB q obj hq
  | rcDup o =>
    have hoNeSlice : o ≠ sliceId := fun h => hNeDup (by rw [h])
    have hOEq : stO.objs o = stB.objs o := hSim.otherEq o hoNeSlice
    simp only [rewriteOp, hoNeSlice, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB,
      Bool.false_eq_true] at hNoFaultO ⊢
    rw [← hOEq]
    cases hO : stO.objs o with
    | none => simp [hO, failState] at hNoFaultO
    | some obj =>
      refine ⟨?_, rfl, by dsimp only; omega, rfl⟩
      refine {
        notFaultedO := rfl
        notFaultedB := rfl
        wfO := ?_
        wfB := ?_
        parentLen := hSim.parentLen
        sliceBound := hSim.sliceBound
        parentLive := ?_
        sliceOrig := by simp [heapUpdate, Ne.symm hoNeSlice, hSim.sliceOrig]
        sliceOptNone := by simp [heapUpdate, Ne.symm hoNeSlice, hSim.sliceOptNone]
        otherEq := fun q hNe => by
          by_cases hqo : q = o
          · subst hqo; simp [heapUpdate]
          · simp [heapUpdate, hqo]; exact hSim.otherEq q hNe
        allocDelta := hSim.allocDelta
        freeEq := hSim.freeEq
      }
      · intro q x hq
        by_cases hqo : q = o
        · subst hqo; simp [heapUpdate] at hq; rw [← hq]; dsimp only; omega
        · simp [heapUpdate, hqo] at hq; exact hSim.wfO q x hq
      · intro q x hq
        by_cases hqo : q = o
        · subst hqo; simp [heapUpdate] at hq; rw [← hq]; dsimp only; omega
        · simp [heapUpdate, hqo] at hq; exact hSim.wfB q x hq
      · by_cases hop : o = parent
        · subst hop
          rw [hPO] at hO
          injection hO with hObjEq
          subst hObjEq
          exact ⟨pRc + 1, by omega, by simp [heapUpdate], by simp [heapUpdate]⟩
        · exact ⟨pRc, hPRc, by simp [heapUpdate, Ne.symm hop, hPO], by simp [heapUpdate, Ne.symm hop, hPB]⟩
  | rcDrop o =>
    have hoNeSlice : o ≠ sliceId := fun h => hNeDrop (by rw [h])
    have hoNeParent : o ≠ parent := hParentRO
    have hOEq : stO.objs o = stB.objs o := hSim.otherEq o hoNeSlice
    simp only [rewriteOp, hoNeSlice, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB,
      Bool.false_eq_true] at hNoFaultO ⊢
    rw [← hOEq]
    cases hO : stO.objs o with
    | none => simp [hO, failState] at hNoFaultO
    | some obj =>
      have hObjRc : 1 ≤ obj.rc := hSim.wfO o obj hO
      have hRcNe0 : (obj.rc = 0) = False := by simp; omega
      simp only [hRcNe0, ↓reduceIte]
      by_cases hRc1 : obj.rc = 1
      · simp only [hRc1, ↓reduceIte]
        refine ⟨?_, trivial, trivial, by omega⟩
        refine {
          notFaultedO := rfl
          notFaultedB := rfl
          wfO := ?_
          wfB := ?_
          parentLen := hSim.parentLen
          sliceBound := hSim.sliceBound
          parentLive := ⟨pRc, hPRc,
            by simp [heapUpdate, Ne.symm hoNeParent, hPO],
            by simp [heapUpdate, Ne.symm hoNeParent, hPB]⟩
          sliceOrig := by simp [heapUpdate, Ne.symm hoNeSlice, hSim.sliceOrig]
          sliceOptNone := by simp [heapUpdate, Ne.symm hoNeSlice, hSim.sliceOptNone]
          otherEq := fun q hNe => by
            by_cases hqo : q = o
            · subst hqo; simp [heapUpdate]
            · simp [heapUpdate, hqo]; exact hSim.otherEq q hNe
          allocDelta := hSim.allocDelta
          freeEq := by dsimp only; have := hSim.freeEq; omega
        }
        · intro q x hq
          by_cases hqo : q = o
          · subst hqo; simp [heapUpdate] at hq
          · simp [heapUpdate, hqo] at hq; exact hSim.wfO q x hq
        · intro q x hq
          by_cases hqo : q = o
          · subst hqo; simp [heapUpdate] at hq
          · simp [heapUpdate, hqo] at hq; exact hSim.wfB q x hq
      · simp only [hRc1, ↓reduceIte]
        refine ⟨?_, trivial, trivial, by omega⟩
        refine {
          notFaultedO := rfl
          notFaultedB := rfl
          wfO := ?_
          wfB := ?_
          parentLen := hSim.parentLen
          sliceBound := hSim.sliceBound
          parentLive := ⟨pRc, hPRc,
            by simp [heapUpdate, Ne.symm hoNeParent, hPO],
            by simp [heapUpdate, Ne.symm hoNeParent, hPB]⟩
          sliceOrig := by simp [heapUpdate, Ne.symm hoNeSlice, hSim.sliceOrig]
          sliceOptNone := by simp [heapUpdate, Ne.symm hoNeSlice, hSim.sliceOptNone]
          otherEq := fun q hNe => by
            by_cases hqo : q = o
            · subst hqo; simp [heapUpdate]
            · simp [heapUpdate, hqo]; exact hSim.otherEq q hNe
          allocDelta := hSim.allocDelta
          freeEq := hSim.freeEq
        }
        · intro q x hq
          by_cases hqo : q = o
          · subst hqo; simp [heapUpdate] at hq; rw [← hq]; dsimp only; omega
          · simp [heapUpdate, hqo] at hq; exact hSim.wfO q x hq
        · intro q x hq
          by_cases hqo : q = o
          · subst hqo; simp [heapUpdate] at hq; rw [← hq]; dsimp only; omega
          · simp [heapUpdate, hqo] at hq; exact hSim.wfB q x hq
  | sliceLenOp o =>
    by_cases hos : o = sliceId
    · subst hos
      simp only [rewriteOp, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB, hSim.sliceOrig,
    Bool.false_eq_true]
      have hExLen : (extractSlice pPayload clLo slen).length = slen :=
        extractSlice_length pPayload clLo slen (by rw [hSim.parentLen]; exact hSim.sliceBound)
      exact ⟨hSim, by rw [hExLen], trivial, trivial⟩
    · have hOEq : stO.objs o = stB.objs o := hSim.otherEq o hos
      simp only [rewriteOp, hos, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB,
        Bool.false_eq_true] at hNoFaultO ⊢
      rw [← hOEq]
      cases hO : stO.objs o with
      | none => simp [hO, failState] at hNoFaultO
      | some obj =>
        exact ⟨hSim, rfl, rfl, rfl⟩
  | sliceGetUnchecked o idx =>
    by_cases hos : o = sliceId
    · subst hos
      simp only [rewriteOp, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB,
        hSim.sliceOrig, hPB, Bool.false_eq_true] at hNoFaultO ⊢
      by_cases hIdx : idx < slen
      · rw [extractSlice_getElem?_lt pPayload clLo slen idx hIdx] at hNoFaultO ⊢
        cases hGet : pPayload[clLo + idx]? with
        | none => simp [hGet, failState] at hNoFaultO
        | some w =>
          exact ⟨hSim, rfl, rfl, rfl⟩
      · have hGe : slen ≤ idx := Nat.le_of_not_lt hIdx
        rw [extractSlice_getElem?_ge pPayload clLo slen idx hGe] at hNoFaultO
        simp [failState] at hNoFaultO
    · have hOEq : stO.objs o = stB.objs o := hSim.otherEq o hos
      simp only [rewriteOp, hos, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB,
        Bool.false_eq_true] at hNoFaultO ⊢
      rw [← hOEq]
      cases hO : stO.objs o with
      | none => simp [hO, failState] at hNoFaultO
      | some obj =>
        cases hGet : obj.payload[idx]? with
        | none => simp [hO, hGet, failState] at hNoFaultO
        | some w =>
          simp only [hGet]
          exact ⟨hSim, trivial, trivial, trivial⟩
  | sliceGetChecked o idx oob =>
    by_cases hos : o = sliceId
    · subst hos
      simp only [rewriteOp, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB,
        hSim.sliceOrig, hPB, Bool.false_eq_true]
      have hGetEq := checkedPayloadGet_extractSlice pPayload clLo slen plen idx oob
        hSim.parentLen hSim.sliceBound
      exact ⟨hSim, by rw [hGetEq], trivial, trivial⟩
    · have hOEq : stO.objs o = stB.objs o := hSim.otherEq o hos
      simp only [rewriteOp, hos, ↓reduceIte, stepOp, hSim.notFaultedO, hSim.notFaultedB,
        Bool.false_eq_true] at hNoFaultO ⊢
      rw [← hOEq]
      cases hO : stO.objs o with
      | none => simp [hO, failState] at hNoFaultO
      | some obj =>
        exact ⟨hSim, rfl, rfl, rfl⟩
  | parentWrite o idx w =>
    have hoNeSlice : o ≠ sliceId := hNonEsc
    have hoNeParent : o ≠ parent := hParentRO
    have hOEq : stO.objs o = stB.objs o := hSim.otherEq o hoNeSlice
    simp only [rewriteOp, stepOp, hSim.notFaultedO, hSim.notFaultedB, Bool.false_eq_true, ↓reduceIte] at hNoFaultO ⊢
    rw [← hOEq]
    cases hO : stO.objs o with
    | none => simp [hO, failState] at hNoFaultO
    | some obj =>
      by_cases hIdx : idx < obj.payload.length
      · simp only [hIdx, ↓reduceIte]
        refine ⟨?_, trivial, trivial, trivial⟩
        refine {
          notFaultedO := rfl
          notFaultedB := rfl
          wfO := ?_
          wfB := ?_
          parentLen := hSim.parentLen
          sliceBound := hSim.sliceBound
          parentLive := ⟨pRc, hPRc,
            by simp [heapUpdate, Ne.symm hoNeParent, hPO],
            by simp [heapUpdate, Ne.symm hoNeParent, hPB]⟩
          sliceOrig := by simp [heapUpdate, Ne.symm hoNeSlice, hSim.sliceOrig]
          sliceOptNone := by simp [heapUpdate, Ne.symm hoNeSlice, hSim.sliceOptNone]
          otherEq := fun q hNe => by
            by_cases hqo : q = o
            · subst hqo; simp [heapUpdate]
            · simp [heapUpdate, hqo]; exact hSim.otherEq q hNe
          allocDelta := hSim.allocDelta
          freeEq := hSim.freeEq
        }
        · intro q x hq
          by_cases hqo : q = o
          · rw [hqo] at hq; simp [heapUpdate] at hq; rw [← hq]; exact hSim.wfO o obj hO
          · simp [heapUpdate, hqo] at hq; exact hSim.wfO q x hq
        · intro q x hq
          by_cases hqo : q = o
          · rw [hqo] at hq; simp [heapUpdate] at hq; rw [← hq]
            rw [hOEq] at hO; exact hSim.wfB o obj hO
          · simp [heapUpdate, hqo] at hq; exact hSim.wfB q x hq
      · simp [hO, hIdx, failState] at hNoFaultO
  | escapeSlice o =>
    have hoNeSlice : o ≠ sliceId := hNonEsc
    have hOEq : stO.objs o = stB.objs o := hSim.otherEq o hoNeSlice
    simp only [rewriteOp, stepOp, hSim.notFaultedO, hSim.notFaultedB, Bool.false_eq_true, ↓reduceIte] at hNoFaultO ⊢
    rw [← hOEq]
    cases hO : stO.objs o with
    | none => simp [hO, failState] at hNoFaultO
    | some obj =>
      exact ⟨hSim, rfl, rfl, rfl⟩
  | roOp o =>
    have hoNeSlice : o ≠ sliceId := hNonEsc
    have hOEq : stO.objs o = stB.objs o := hSim.otherEq o hoNeSlice
    simp only [rewriteOp, stepOp, hSim.notFaultedO, hSim.notFaultedB, Bool.false_eq_true, ↓reduceIte] at hNoFaultO ⊢
    rw [← hOEq]
    cases hO : stO.objs o with
    | none => simp [hO, failState] at hNoFaultO
    | some obj =>
      exact ⟨hSim, rfl, rfl, rfl⟩
  | emitConstLen n =>
    simp only [rewriteOp, stepOp, hSim.notFaultedO, hSim.notFaultedB]
    exact ⟨hSim, rfl, rfl, rfl⟩
  | nop =>
    simp only [rewriteOp, stepOp, hSim.notFaultedO, hSim.notFaultedB]
    exact ⟨hSim, rfl, rfl, rfl⟩

/-- **Theorem 5 (`region_interior_sim_sound`)**:
    Inductive simulation across an entire prefix-balanced borrow-region interior `body`:
    - Preserves `SimRel` from `dStart` to `dEnd`,
    - Produces bit-identical observation lists `obsO = obsB`,
    - Eliminates every interior `rcDup sliceId` and `rcDrop sliceId`! -/
theorem region_interior_sim_sound
    {parent sliceId : ObjId} {clLo slen plen dStart dEnd : Nat} {pPayload : List UInt64}
    {body : List IrOp} {stO stB : HeapState}
    (hDistinct : sliceId ≠ parent)
    (hNonEsc : RegionNonEscaping sliceId body)
    (hParentRO : RegionParentReadOnly parent body)
    (hBal : BalancedSliceRc sliceId dStart body dEnd)
    (hSim : SimRel parent sliceId clLo slen plen dStart pPayload stO stB)
    (hNoFaultO : (execTrace stO body).1.faulted = false) :
    let stOEnd := (execTrace stO body).1
    let obsO := (execTrace stO body).2
    let stBEnd := (execTrace stB (rewriteRegion parent sliceId clLo slen plen body)).1
    let obsB := (execTrace stB (rewriteRegion parent sliceId clLo slen plen body)).2
    SimRel parent sliceId clLo slen plen dEnd pPayload stOEnd stBEnd ∧
    obsO = obsB ∧
    (stOEnd.rcDups : Int) - (stBEnd.rcDups : Int) =
      (stO.rcDups : Int) - (stB.rcDups : Int) + (countSliceDups sliceId body : Int) ∧
    (stOEnd.rcDrops : Int) - (stBEnd.rcDrops : Int) =
      (stO.rcDrops : Int) - (stB.rcDrops : Int) + (countSliceDrops sliceId body : Int) := by
  induction hBal generalizing stO stB with
  | nil d =>
    simp [execTrace, rewriteRegion, countSliceDups, countSliceDrops]
    exact hSim
  | dup d dEnd rest hRest ih =>
    have hStep := step_preserves_simRel_dup hDistinct hSim
    obtain ⟨hSim1, hObs1, hDupO1, hDupB1, hDropO1, hDropB1⟩ := hStep
    have hNonEscRest : RegionNonEscaping sliceId rest :=
      fun op hop => hNonEsc op (List.mem_cons_of_mem _ hop)
    have hParentRORest : RegionParentReadOnly parent rest :=
      fun op hop => hParentRO op (List.mem_cons_of_mem _ hop)
    have hNoFaultRest : (execTrace (stepOp stO (.rcDup sliceId)).1 rest).1.faulted = false := by
      simpa [execTrace] using hNoFaultO
    have hIH := ih hNonEscRest hParentRORest hSim1 hNoFaultRest
    obtain ⟨hSimEnd, hObsRest, hDupsEnd, hDropsEnd⟩ := hIH
    simp only [rewriteRegion, List.map_cons, execTrace, countSliceDups, countSliceDrops, ↓reduceIte] at hObsRest hDupsEnd hDropsEnd ⊢
    refine ⟨hSimEnd, by rw [hObs1, hObsRest], ?_, ?_⟩
    · rw [hDupsEnd, hDupO1, hDupB1]; omega
    · rw [hDropsEnd, hDropO1, hDropB1]
  | drop d dEnd rest hRest ih =>
    have hStep := step_preserves_simRel_drop hDistinct hSim
    obtain ⟨hSim1, hObs1, hDupO1, hDupB1, hDropO1, hDropB1⟩ := hStep
    have hNonEscRest : RegionNonEscaping sliceId rest :=
      fun op hop => hNonEsc op (List.mem_cons_of_mem _ hop)
    have hParentRORest : RegionParentReadOnly parent rest :=
      fun op hop => hParentRO op (List.mem_cons_of_mem _ hop)
    have hNoFaultRest : (execTrace (stepOp stO (.rcDrop sliceId)).1 rest).1.faulted = false := by
      simpa [execTrace] using hNoFaultO
    have hIH := ih hNonEscRest hParentRORest hSim1 hNoFaultRest
    obtain ⟨hSimEnd, hObsRest, hDupsEnd, hDropsEnd⟩ := hIH
    simp only [rewriteRegion, List.map_cons, execTrace, countSliceDups, countSliceDrops, ↓reduceIte] at hObsRest hDupsEnd hDropsEnd ⊢
    refine ⟨hSimEnd, by rw [hObs1, hObsRest], ?_, ?_⟩
    · rw [hDupsEnd, hDupO1, hDupB1]
    · rw [hDropsEnd, hDropO1, hDropB1]; omega
  | other d dEnd op rest hNeDup hNeDrop hRest ih =>
    have hNonEscOp : OpNonEscaping sliceId op := hNonEsc op (List.mem_cons_self ..)
    have hParentROOp : OpParentReadOnly parent op := hParentRO op (List.mem_cons_self ..)
    have hNoFaultOp : (stepOp stO op).1.faulted = false := by
      have hPref := execTrace_prefix_no_fault stO [op] rest (by simpa using hNoFaultO)
      simpa [execTrace] using hPref
    have hStep := step_preserves_simRel_other hNonEscOp hParentROOp hNeDup hNeDrop hSim hNoFaultOp
    obtain ⟨hSim1, hObs1, hDups1, hDrops1⟩ := hStep
    have hNonEscRest : RegionNonEscaping sliceId rest :=
      fun x hx => hNonEsc x (List.mem_cons_of_mem _ hx)
    have hParentRORest : RegionParentReadOnly parent rest :=
      fun x hx => hParentRO x (List.mem_cons_of_mem _ hx)
    have hNoFaultRest : (execTrace (stepOp stO op).1 rest).1.faulted = false := by
      simpa [execTrace] using hNoFaultO
    have hIH := ih hNonEscRest hParentRORest hSim1 hNoFaultRest
    obtain ⟨hSimEnd, hObsRest, hDupsEnd, hDropsEnd⟩ := hIH
    have hCountDupOp : countSliceDups sliceId (op :: rest) = countSliceDups sliceId rest := by
      cases op with
      | rcDup o =>
        have hNe : o ≠ sliceId := fun h => hNeDup (by rw [h])
        simp [countSliceDups, hNe]
      | _ => simp [countSliceDups]
    have hCountDropOp : countSliceDrops sliceId (op :: rest) = countSliceDrops sliceId rest := by
      cases op with
      | rcDrop o =>
        have hNe : o ≠ sliceId := fun h => hNeDrop (by rw [h])
        simp [countSliceDrops, hNe]
      | _ => simp [countSliceDrops]
    simp only [rewriteRegion, List.map_cons, execTrace] at hObsRest hDupsEnd hDropsEnd ⊢
    rw [hCountDupOp, hCountDropOp]
    refine ⟨hSimEnd, by rw [hObs1, hObsRest], ?_, ?_⟩
    · rw [hDupsEnd, hDups1]
    · rw [hDropsEnd, hDrops1]

/-- Helper: any prefix of a `BalancedSliceRc` trace is itself `BalancedSliceRc` to some depth `dMid`. -/
theorem balancedSliceRc_prefix (sliceId : ObjId) {dStart dEnd : Nat} {pre suf : List IrOp}
    (hBal : BalancedSliceRc sliceId dStart (pre ++ suf) dEnd) :
    ∃ dMid, BalancedSliceRc sliceId dStart pre dMid := by
  induction pre generalizing dStart with
  | nil => exact ⟨dStart, .nil dStart⟩
  | cons op rest ih =>
    simp only [List.cons_append] at hBal
    match hBal with
    | .dup _ _ _ hRest =>
      obtain ⟨dMid, hPre⟩ := ih hRest
      exact ⟨dMid, .dup _ dMid rest hPre⟩
    | .drop _ _ _ hRest =>
      obtain ⟨dMid, hPre⟩ := ih hRest
      exact ⟨dMid, .drop _ dMid rest hPre⟩
    | .other _ _ _ _ hNeDup hNeDrop hRest =>
      obtain ⟨dMid, hPre⟩ := ih hRest
      exact ⟨dMid, .other _ dMid op rest hNeDup hNeDrop hPre⟩

/-- **Theorem 6 (`borrow_region_rc_ge_one_throughout`)**:
    At EVERY intermediate step (for every prefix `pre` of `body` where `body = pre ++ suf`)
    throughout the borrow region:
    - `parent` has `rc >= 1` in both the original and optimized heaps (and identical `rc`!),
    - `sliceId` has `rc >= 1` in the original heap,
    - neither execution faults. -/
theorem borrow_region_rc_ge_one_throughout
    {parent sliceId : ObjId} {clLo slen plen : Nat} {pPayload : List UInt64}
    {pre suf : List IrOp} {stO stB : HeapState}
    (hCert : BorrowSliceCert parent sliceId (pre ++ suf))
    (hSim : SimRel parent sliceId clLo slen plen 0 pPayload stO stB)
    (hNoFaultO : (execTrace stO (pre ++ suf)).1.faulted = false) :
    let stOMid := (execTrace stO pre).1
    let stBMid := (execTrace stB (rewriteRegion parent sliceId clLo slen plen pre)).1
    1 ≤ rcOf stOMid parent ∧
    1 ≤ rcOf stBMid parent ∧
    rcOf stOMid parent = rcOf stBMid parent ∧
    1 ≤ rcOf stOMid sliceId ∧
    stOMid.faulted = false ∧
    stBMid.faulted = false := by
  obtain ⟨dMid, hBalPre⟩ := balancedSliceRc_prefix sliceId hCert.matchedRc
  have hNonEscPre : RegionNonEscaping sliceId pre :=
    fun op hop => hCert.nonEscaping op (List.mem_append_left suf hop)
  have hParentROPre : RegionParentReadOnly parent pre :=
    fun op hop => hCert.parentReadOnly op (List.mem_append_left suf hop)
  have hNoFaultPre : (execTrace stO pre).1.faulted = false :=
    execTrace_prefix_no_fault stO pre suf hNoFaultO
  have hSimPre := region_interior_sim_sound hCert.distinct hNonEscPre hParentROPre hBalPre hSim hNoFaultPre
  obtain ⟨hSimMid, _, _, _⟩ := hSimPre
  obtain ⟨hRcO, hRcB, hRcEq⟩ := simRel_parent_rc_ge_one hSimMid
  refine ⟨hRcO, hRcB, hRcEq, ?_, hSimMid.notFaultedO, hSimMid.notFaultedB⟩
  simp [rcOf, hSimMid.sliceOrig]

/-- **Theorem 7 (`exit_zero_live_object_delta`)**:
    On exit from the borrow region (`depth = 0`, so `sliceId.rc = 1` in original),
    executing the final owning `rcDrop sliceId` (original) vs. `nop` (optimized):
    - Restores pointwise **identical heaps** (`stOExit.objs = stBExit.objs` for ALL addresses),
    - Yields **zero live-object delta** (`netLiveBalance stOExit = netLiveBalance stBExit` AND
      `countLive stOExit.objs bound = countLive stBExit.objs bound` for every `bound`),
    - Preserves `parent.rc >= 1` and exact RC for every object on exit,
    - Eliminates 1 free and 1 `rcDrop`! -/
theorem exit_zero_live_object_delta
    {parent sliceId : ObjId} {clLo slen plen : Nat} {pPayload : List UInt64}
    {stO stB : HeapState}
    (hSim : SimRel parent sliceId clLo slen plen 0 pPayload stO stB) :
    let stOExit := (stepOp stO (.rcDrop sliceId)).1
    let obsOExit := (stepOp stO (.rcDrop sliceId)).2
    let stBExit := (stepOp stB .nop).1
    let obsBExit := (stepOp stB .nop).2
    stOExit.faulted = false ∧
    stBExit.faulted = false ∧
    HeapWf stOExit ∧
    HeapWf stBExit ∧
    obsOExit = obsBExit ∧
    (∀ q, stOExit.objs q = stBExit.objs q) ∧
    (∀ q, rcOf stOExit q = rcOf stBExit q) ∧
    1 ≤ rcOf stBExit parent ∧
    netLiveBalance stOExit = netLiveBalance stBExit ∧
    (∀ bound, countLive stOExit.objs bound = countLive stBExit.objs bound) ∧
    stOExit.allocs = stBExit.allocs + 1 ∧
    stOExit.frees = stBExit.frees + 1 ∧
    stOExit.rcDups = stO.rcDups ∧
    stBExit.rcDups = stB.rcDups ∧
    stOExit.rcDrops = stO.rcDrops + 1 ∧
    stBExit.rcDrops = stB.rcDrops := by
  obtain ⟨pRc, hPRc, _, hPB⟩ := hSim.parentLive
  have h10 : (1 = 0) = False := by simp
  simp only [stepOp, hSim.notFaultedO, hSim.notFaultedB, hSim.sliceOrig,
    Bool.false_eq_true, Nat.add_zero, h10, ↓reduceIte]
  have hObjsEq : ∀ q, heapUpdate stO.objs sliceId none q = stB.objs q := by
    intro q
    by_cases hqs : q = sliceId
    · subst hqs
      simp [heapUpdate, hSim.sliceOptNone]
    · simp [heapUpdate, hqs]
      exact hSim.otherEq q hqs
  have hWfOExit : HeapWf { stO with
      objs := heapUpdate stO.objs sliceId none
      frees := stO.frees + 1
      rcDrops := stO.rcDrops + 1 } := by
    intro q obj hq
    dsimp only at hq
    rw [hObjsEq q] at hq
    exact hSim.wfB q obj hq
  refine ⟨trivial, trivial, hWfOExit, hSim.wfB, trivial, hObjsEq, ?_, ?_, ?_, ?_,
    hSim.allocDelta, by have := hSim.freeEq; omega, trivial, trivial, trivial, trivial⟩
  · intro q
    simp [rcOf, hObjsEq q]
  · simp [rcOf, hPB, hPRc]
  · simp only [netLiveBalance]
    have ha := hSim.allocDelta
    have hf := hSim.freeEq
    omega
  · intro bound
    exact countLive_eq_of_pointwise _ _ bound (fun q _ => hObjsEq q)

/-- **Theorem 8 (`borrow_slice_rc_elision_master_sound` — Master End-to-End Theorem)**:
    For any well-formed entry state `st0` with live `parent` (`rc >= 1`) and fresh `sliceId`,
    and any borrow region `body` certified by `BorrowSliceCert parent sliceId body`:
    executing `origBorrowTrace parent sliceId lo hi body` vs. `optBorrowTrace parent sliceId clLo slen plen body`:
    1. Produces **bit-identical observable outputs** (`obsO = obsB`) across the entire region;
    2. Preserves **well-formedness** and **`parent.rc >= 1` at EVERY intermediate step**;
    3. Exits with **pointwise identical heaps** (`∀ q, stOExit.objs q = stBExit.objs q`) and
       **identical reference counts** for every object (`∀ q, rcOf stOExit q = rcOf stBExit q`);
    4. Yields **zero live-object delta on exit**:
       `liveObjDelta st0 stOExit = liveObjDelta st0 stBExit` AND
       `∀ bound, countLive stOExit.objs bound = countLive stBExit.objs bound`;
    5. Strictly eliminates `1` slice allocation, `1` slice free, `k` `rcDup` ops, and `k + 1`
       `rcDrop` ops (where `k = countSliceDups sliceId body = countSliceDrops sliceId body`). -/
theorem borrow_slice_rc_elision_master_sound
    (st0 : HeapState) (parent sliceId : ObjId) (lo hi : Int) (pObj : HeapObj)
    (body : List IrOp)
    (hNotFault : st0.faulted = false)
    (hWf : HeapWf st0)
    (hParent : st0.objs parent = some pObj)
    (hFresh : st0.objs sliceId = none)
    (hCert : BorrowSliceCert parent sliceId body)
    (hNoFaultO : (execTrace st0 (origBorrowTrace parent sliceId lo hi body)).1.faulted = false) :
    let plen := pObj.payload.length
    let clLo := (clampLo lo (plen : Int)).toNat
    let slen := (sliceLen lo hi (plen : Int)).toNat
    let stOExit := (execTrace st0 (origBorrowTrace parent sliceId lo hi body)).1
    let obsO := (execTrace st0 (origBorrowTrace parent sliceId lo hi body)).2
    let stBExit := (execTrace st0 (optBorrowTrace parent sliceId clLo slen plen body)).1
    let obsB := (execTrace st0 (optBorrowTrace parent sliceId clLo slen plen body)).2
    let k := countSliceDups sliceId body
    obsO = obsB ∧
    stOExit.faulted = false ∧
    stBExit.faulted = false ∧
    HeapWf stOExit ∧
    HeapWf stBExit ∧
    (∀ q, stOExit.objs q = stBExit.objs q) ∧
    (∀ q, rcOf stOExit q = rcOf stBExit q) ∧
    1 ≤ rcOf stBExit parent ∧
    liveObjDelta st0 stOExit = liveObjDelta st0 stBExit ∧
    (∀ bound, countLive stOExit.objs bound = countLive stBExit.objs bound) ∧
    stOExit.allocs = stBExit.allocs + 1 ∧
    stOExit.frees = stBExit.frees + 1 ∧
    (stOExit.rcDups : Int) - (stBExit.rcDups : Int) = (k : Int) ∧
    (stOExit.rcDrops : Int) - (stBExit.rcDrops : Int) = (k : Int) + 1 := by
  have hEntry := entry_establishes_simRel st0 parent sliceId lo hi pObj
    hCert.distinct hNotFault hWf hParent hFresh
  obtain ⟨hSim1, hObs1, hDup1, hDrop1⟩ := hEntry
  have hNoFaultBody :
      (execTrace (stepOp st0 (.mkSlice parent sliceId lo hi)).1 body).1.faulted = false := by
    have hTail :
        (execTrace (stepOp st0 (.mkSlice parent sliceId lo hi)).1 (body ++ [.rcDrop sliceId])).1.faulted = false := by
      simpa [origBorrowTrace, execTrace] using hNoFaultO
    exact execTrace_prefix_no_fault _ body [.rcDrop sliceId] hTail
  have hBody := region_interior_sim_sound hCert.distinct hCert.nonEscaping hCert.parentReadOnly
    hCert.matchedRc hSim1 hNoFaultBody
  obtain ⟨hSim2, hObsBody, hDupsBody, hDropsBody⟩ := hBody
  have hExit := exit_zero_live_object_delta hSim2
  obtain ⟨hNFO, hNFB, hWfO, hWfB, hObsExit, hObjsEq, hRcEq, hPRcExit, hNetEq, hCountEq,
    hAllocEq, hFreeEq, hDupExitO, hDupExitB, hDropExitO, hDropExitB⟩ := hExit
  have hMatchCnt : countSliceDups sliceId body = countSliceDrops sliceId body :=
    matchedInteriorRc_eq_counts sliceId hCert.matchedRc
  simp only [origBorrowTrace, optBorrowTrace, execTrace, execTrace_append]
  refine ⟨?_, hNFO, hNFB, hWfO, hWfB, hObjsEq, hRcEq, hPRcExit, ?_, hCountEq,
    hAllocEq, hFreeEq, ?_, ?_⟩
  · rw [hObs1, hObsBody, hObsExit]
  · unfold liveObjDelta
    rw [hNetEq]
  · rw [hDupExitO, hDupExitB, hDupsBody, hDup1]; omega
  · rw [hDropExitO, hDropExitB]; omega

/-- **Theorem 9 (`sequential_borrow_regions_compose`)**:
    Multi-pass / sequential composition matching the fixpoint loop in `optimize_borrow_slice_fn`
    (`ir_opt_borrow_slice.zed:423-466`): if two consecutive non-escaping read-only borrow regions
    (even on the same `parent` and reusing or using distinct `sliceId`s!) are both optimized,
    the composed execution produces bit-identical observations, identical exit heaps,
    `parent.rc >= 1` on exit, and zero live-object delta across both regions combined. -/
theorem sequential_borrow_regions_compose
    (st0 : HeapState) (parent slice1 slice2 : ObjId) (lo1 hi1 lo2 hi2 : Int)
    (pObj1 : HeapObj) (body1 body2 : List IrOp)
    (hNotFault : st0.faulted = false)
    (hWf : HeapWf st0)
    (hParent1 : st0.objs parent = some pObj1)
    (hFresh1 : st0.objs slice1 = none)
    (hCert1 : BorrowSliceCert parent slice1 body1)
    (hCert2 : BorrowSliceCert parent slice2 body2)
    (hNoFaultBoth :
      (execTrace st0
        (origBorrowTrace parent slice1 lo1 hi1 body1 ++
         origBorrowTrace parent slice2 lo2 hi2 body2)).1.faulted = false)
    (hFresh2 : (execTrace st0 (origBorrowTrace parent slice1 lo1 hi1 body1)).1.objs slice2 = none) :
    let plen1 := pObj1.payload.length
    let clLo1 := (clampLo lo1 (plen1 : Int)).toNat
    let slen1 := (sliceLen lo1 hi1 (plen1 : Int)).toNat
    let stMidB := (execTrace st0 (optBorrowTrace parent slice1 clLo1 slen1 plen1 body1)).1
    ∃ pObj2, stMidB.objs parent = some pObj2 ∧
      let plen2 := pObj2.payload.length
      let clLo2 := (clampLo lo2 (plen2 : Int)).toNat
      let slen2 := (sliceLen lo2 hi2 (plen2 : Int)).toNat
      let (stOEnd, obsO) :=
        execTrace st0 (origBorrowTrace parent slice1 lo1 hi1 body1 ++
                       origBorrowTrace parent slice2 lo2 hi2 body2)
      let (stBEnd, obsB) :=
        execTrace st0 (optBorrowTrace parent slice1 clLo1 slen1 plen1 body1 ++
                       optBorrowTrace parent slice2 clLo2 slen2 plen2 body2)
      obsO = obsB ∧
      (∀ q, stOEnd.objs q = stBEnd.objs q) ∧
      1 ≤ rcOf stBEnd parent ∧
      liveObjDelta st0 stOEnd = liveObjDelta st0 stBEnd ∧
      stOEnd.allocs = stBEnd.allocs + 2 ∧
      stOEnd.frees = stBEnd.frees + 2 := by
  have hNoFault1 :
      (execTrace st0 (origBorrowTrace parent slice1 lo1 hi1 body1)).1.faulted = false :=
    execTrace_prefix_no_fault st0 _ _ hNoFaultBoth
  have hR1 := borrow_slice_rc_elision_master_sound st0 parent slice1 lo1 hi1 pObj1 body1
    hNotFault hWf hParent1 hFresh1 hCert1 hNoFault1
  obtain ⟨hObs1, hNFO1, hNFB1, hWfO1, _, hObjsEq1, _, hPRc1, _, _, hAlloc1, hFree1, _, _⟩ := hR1
  let plen1 := pObj1.payload.length
  let clLo1 := (clampLo lo1 (plen1 : Int)).toNat
  let slen1 := (sliceLen lo1 hi1 (plen1 : Int)).toNat
  let orig1 := origBorrowTrace parent slice1 lo1 hi1 body1
  let opt1 := optBorrowTrace parent slice1 clLo1 slen1 plen1 body1
  let stMidO := (execTrace st0 orig1).1
  let stMidB := (execTrace st0 opt1).1
  cases hP2 : stMidB.objs parent with
  | none =>
    change 1 ≤ match stMidB.objs parent with | none => 0 | some o => o.rc at hPRc1
    rw [hP2] at hPRc1
    exact absurd hPRc1 (Nat.not_succ_le_zero 0)
  | some pObj2 =>
    have hP2O : stMidO.objs parent = some pObj2 := by
      have hEqP : stMidO.objs parent = stMidB.objs parent := hObjsEq1 parent
      rw [hEqP, hP2]
    have hNoFault2O :
        (execTrace stMidO (origBorrowTrace parent slice2 lo2 hi2 body2)).1.faulted = false := by
      have hApp := execTrace_append st0 orig1 (origBorrowTrace parent slice2 lo2 hi2 body2)
      change (execTrace st0 (orig1 ++ origBorrowTrace parent slice2 lo2 hi2 body2)).1.faulted = false at hNoFaultBoth
      rw [hApp] at hNoFaultBoth
      exact hNoFaultBoth
    have hR2O := borrow_slice_rc_elision_master_sound stMidO parent slice2 lo2 hi2 pObj2 body2
      hNFO1 hWfO1 hP2O hFresh2 hCert2 hNoFault2O
    let plen2 := pObj2.payload.length
    let clLo2 := (clampLo lo2 (plen2 : Int)).toNat
    let slen2 := (sliceLen lo2 hi2 (plen2 : Int)).toNat
    let orig2 := origBorrowTrace parent slice2 lo2 hi2 body2
    let opt2 := optBorrowTrace parent slice2 clLo2 slen2 plen2 body2
    have hSame2 := execTrace_same_heap opt2 stMidO stMidB hNFO1 hNFB1 hObjsEq1
    obtain ⟨hObs2Eq, _, hObjs2Eq, hAlloc2Diff, hFree2Diff⟩ := hSame2
    obtain ⟨hObs2, _, _, _, _, hObjs2O, _, hPRc2O, _, _, hAlloc2O, hFree2O, _, _⟩ := hR2O
    refine ⟨pObj2, hP2, ?_⟩
    dsimp only
    rw [execTrace_append, execTrace_append]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (execTrace st0 orig1).2 ++ (execTrace stMidO orig2).2 =
             (execTrace st0 opt1).2 ++ (execTrace stMidB opt2).2
      have h1 : (execTrace st0 orig1).2 = (execTrace st0 opt1).2 := hObs1
      have h2 : (execTrace stMidO orig2).2 = (execTrace stMidO opt2).2 := hObs2
      have h2Eq : (execTrace stMidO opt2).2 = (execTrace stMidB opt2).2 := hObs2Eq
      rw [h1, h2, h2Eq]
    · intro q
      exact (hObjs2O q).trans (hObjs2Eq q)
    · have hEqP : (execTrace stMidO opt2).1.objs parent = (execTrace stMidB opt2).1.objs parent :=
        hObjs2Eq parent
      change 1 ≤ rcOf (execTrace stMidB opt2).1 parent
      change 1 ≤ rcOf (execTrace stMidO opt2).1 parent at hPRc2O
      unfold rcOf at hPRc2O ⊢
      rw [← hEqP]
      exact hPRc2O
    · unfold liveObjDelta netLiveBalance
      have hA1 : stMidO.allocs = stMidB.allocs + 1 := hAlloc1
      have hF1 : stMidO.frees = stMidB.frees + 1 := hFree1
      have hA2 : (execTrace stMidO orig2).1.allocs = (execTrace stMidO opt2).1.allocs + 1 := hAlloc2O
      have hF2 : (execTrace stMidO orig2).1.frees = (execTrace stMidO opt2).1.frees + 1 := hFree2O
      have hAD : ((execTrace stMidO opt2).1.allocs : Int) - (stMidO.allocs : Int) =
                 ((execTrace stMidB opt2).1.allocs : Int) - (stMidB.allocs : Int) := hAlloc2Diff
      have hFD : ((execTrace stMidO opt2).1.frees : Int) - (stMidO.frees : Int) =
                 ((execTrace stMidB opt2).1.frees : Int) - (stMidB.frees : Int) := hFree2Diff
      change (((execTrace stMidO orig2).1.allocs : Int) - ((execTrace stMidO orig2).1.frees : Int)) -
             ((st0.allocs : Int) - (st0.frees : Int)) =
             (((execTrace stMidB opt2).1.allocs : Int) - ((execTrace stMidB opt2).1.frees : Int)) -
             ((st0.allocs : Int) - (st0.frees : Int))
      omega
    · have hA1 : stMidO.allocs = stMidB.allocs + 1 := hAlloc1
      have hA2 : (execTrace stMidO orig2).1.allocs = (execTrace stMidO opt2).1.allocs + 1 := hAlloc2O
      have hAD : ((execTrace stMidO opt2).1.allocs : Int) - (stMidO.allocs : Int) =
                 ((execTrace stMidB opt2).1.allocs : Int) - (stMidB.allocs : Int) := hAlloc2Diff
      change (execTrace stMidO orig2).1.allocs = (execTrace stMidB opt2).1.allocs + 2
      omega
    · have hF1 : stMidO.frees = stMidB.frees + 1 := hFree1
      have hF2 : (execTrace stMidO orig2).1.frees = (execTrace stMidO opt2).1.frees + 1 := hFree2O
      have hFD : ((execTrace stMidO opt2).1.frees : Int) - (stMidO.frees : Int) =
                 ((execTrace stMidB opt2).1.frees : Int) - (stMidB.frees : Int) := hFree2Diff
      change (execTrace stMidO orig2).1.frees = (execTrace stMidB opt2).1.frees + 2
      omega

/-- **Theorem 10 (`cryptosafe_fn_untouched`)**:
    Mirrors line 422 of `ir_opt_borrow_slice.zed`: when `isCryptosafe = true`, the pass
    skips rewriting verbatim and returns the original trace unchanged. -/
def passBorrowSlice (isCryptosafe : Bool) (parent sliceId : ObjId)
    (lo hi : Int) (clLo slen plen : Nat) (body : List IrOp) : List IrOp :=
  if isCryptosafe then
    origBorrowTrace parent sliceId lo hi body
  else
    optBorrowTrace parent sliceId clLo slen plen body

theorem cryptosafe_fn_untouched (parent sliceId : ObjId)
    (lo hi : Int) (clLo slen plen : Nat) (body : List IrOp) :
    passBorrowSlice true parent sliceId lo hi clLo slen plen body =
    origBorrowTrace parent sliceId lo hi body := rfl

/-! ============================================================================
    Part 5: Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Concrete base heap with a live parent `0` (`rc = 1`, payload `[10, 20, 30, 40]`)
    and fresh slice slot `1` (`none`). -/
def baseTestState : HeapState :=
  { objs := fun q => if q = 0 then some { rc := 1, payload := [10, 20, 30, 40] } else none
    allocs := 1
    frees := 0
    rcDups := 0
    rcDrops := 0
    faulted := false }

/-- **Negative Control 1 (`neg_escaping_slice_breaks_exit_delta`)**:
    If the slice escapes (represented by an unmatched `rcDup 1` that keeps `sliceId = 1`
    alive after the region's exit drop, so `sliceId` survives with `rc = 1`),
    eliminating the slice allocation and RC ops leaves a **non-zero live-object delta**
    and a missing object on exit! -/
theorem neg_escaping_slice_breaks_exit_delta :
    let body : List IrOp := [.rcDup 1, .escapeSlice 1]
    let stO := (execTrace baseTestState (origBorrowTrace 0 1 1 3 body)).1
    let stB := (execTrace baseTestState (optBorrowTrace 0 1 1 2 4 body)).1
    ¬ (liveObjDelta baseTestState stO = liveObjDelta baseTestState stB ∧
       stO.objs 1 = stB.objs 1) := by
  intro body stO stB h
  have hDelta : liveObjDelta baseTestState stO = 1 ∧ liveObjDelta baseTestState stB = 0 := by
    decide
  omega

/-- **Negative Control 2 (`neg_unmatched_rc_drop_underflows`)**:
    If `body` contains an unmatched `rcDrop 1` (violating prefix balance of `BalancedSliceRc`),
    the original trace frees `sliceId = 1` early and faults on the exit `rcDrop 1`
    (double-free), whereas the elided trace does not fault — violating semantic equivalence! -/
theorem neg_unmatched_rc_drop_underflows :
    let body : List IrOp := [.rcDrop 1]
    let stO := (execTrace baseTestState (origBorrowTrace 0 1 1 3 body)).1
    let stB := (execTrace baseTestState (optBorrowTrace 0 1 1 2 4 body)).1
    ¬ (stO.faulted = stB.faulted) := by
  decide

/-- **Negative Control 3 (`neg_unmatched_rc_dup_leaks_live_object`)**:
    If `body` contains an unmatched `rcDup 1` without a matching `rcDrop 1`, the original
    trace exits with `countLive stO.objs 4 = 2` (leaked slice with `rc = 1`) while the
    optimized trace exits with `countLive stB.objs 4 = 1` — non-zero live-object delta! -/
theorem neg_unmatched_rc_dup_leaks_live_object :
    let body : List IrOp := [.rcDup 1]
    let stO := (execTrace baseTestState (origBorrowTrace 0 1 1 3 body)).1
    let stB := (execTrace baseTestState (optBorrowTrace 0 1 1 2 4 body)).1
    ¬ (countLive stO.objs 4 = countLive stB.objs 4) := by
  decide

/-- **Negative Control 4 (`neg_parent_drop_during_borrow_causes_uaf`)**:
    If `parent` (object `0`, `rc = 1`) is dropped inside the borrow region while the slice
    is still read (violating `RegionParentReadOnly` / `parent_ok`), the original materialized
    slice read succeeds with `val 20` and `faulted = false`, whereas the zero-RC borrowed view
    suffers a use-after-free (`faulted = true`, `obs = fault`)! -/
theorem neg_parent_drop_during_borrow_causes_uaf :
    let body : List IrOp := [.rcDrop 0, .sliceGetUnchecked 1 0]
    let (stO, obsO) := execTrace baseTestState (origBorrowTrace 0 1 1 3 body)
    let (stB, obsB) := execTrace baseTestState (optBorrowTrace 0 1 1 2 4 body)
    ¬ (1 ≤ rcOf stB 0 ∧ obsO = obsB ∧ stO.faulted = stB.faulted) := by
  decide

/-- **Negative Control 5 (`neg_parent_mutation_corrupts_borrowed_read`)**:
    If `parent` (object `0`) is mutated at index `1` inside the borrow region (violating
    `RegionParentReadOnly` / `is_safe_live`), the materialized slice still reads the original
    element `20`, whereas the zero-RC borrowed view reads the mutated value `999`! -/
theorem neg_parent_mutation_corrupts_borrowed_read :
    let body : List IrOp := [.parentWrite 0 1 999, .sliceGetUnchecked 1 0]
    let obsO := (execTrace baseTestState (origBorrowTrace 0 1 1 3 body)).2
    let obsB := (execTrace baseTestState (optBorrowTrace 0 1 1 2 4 body)).2
    ¬ (obsO = obsB) := by
  decide

/-- **Negative Control 6 (`neg_missing_checked_clamp_reads_past_slice_end`)**:
    If a checked slice read at `idx = 2` (which equals `slen = 2`, out-of-bounds for the
    slice `[1, 3)` of parent `[10, 20, 30, 40]`, yet `clLo + idx = 3 < plen = 4`) omits the
    `safeCheckedIdx` clamp, it reads parent element `40` instead of returning the OOB sentinel `777`! -/
theorem neg_missing_checked_clamp_reads_past_slice_end :
    let pPayload : List UInt64 := [10, 20, 30, 40]
    let slicePayload := extractSlice pPayload 1 2
    let origVal := checkedPayloadGet slicePayload 2 777
    let unclampedBorrowedVal := checkedPayloadGet pPayload (1 + 2) 777
    ¬ (origVal = unclampedBorrowedVal) := by
  decide

/-! ============================================================================
    Part 6: Zero-Trust Axiom Audit
    ============================================================================ -/

/--
info: 'ZedVerify.BorrowSliceRcSound.entry_establishes_simRel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.entry_establishes_simRel

/--
info: 'ZedVerify.BorrowSliceRcSound.region_interior_sim_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.region_interior_sim_sound

/--
info: 'ZedVerify.BorrowSliceRcSound.borrow_region_rc_ge_one_throughout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.borrow_region_rc_ge_one_throughout

/--
info: 'ZedVerify.BorrowSliceRcSound.exit_zero_live_object_delta' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.exit_zero_live_object_delta

/--
info: 'ZedVerify.BorrowSliceRcSound.borrow_slice_rc_elision_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.borrow_slice_rc_elision_master_sound

/--
info: 'ZedVerify.BorrowSliceRcSound.sequential_borrow_regions_compose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.sequential_borrow_regions_compose

/--
info: 'ZedVerify.BorrowSliceRcSound.neg_escaping_slice_breaks_exit_delta' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.neg_escaping_slice_breaks_exit_delta

/--
info: 'ZedVerify.BorrowSliceRcSound.neg_unmatched_rc_drop_underflows' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.neg_unmatched_rc_drop_underflows

/--
info: 'ZedVerify.BorrowSliceRcSound.neg_unmatched_rc_dup_leaks_live_object' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.neg_unmatched_rc_dup_leaks_live_object

/--
info: 'ZedVerify.BorrowSliceRcSound.neg_parent_drop_during_borrow_causes_uaf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.neg_parent_drop_during_borrow_causes_uaf

/--
info: 'ZedVerify.BorrowSliceRcSound.neg_parent_mutation_corrupts_borrowed_read' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.neg_parent_mutation_corrupts_borrowed_read

/--
info: 'ZedVerify.BorrowSliceRcSound.neg_missing_checked_clamp_reads_past_slice_end' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BorrowSliceRcSound.neg_missing_checked_clamp_reads_past_slice_end

end ZedVerify.BorrowSliceRcSound
