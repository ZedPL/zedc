/-!
# Perceus Pure-Read-Before-Mutate Hoisting Soundness (`W106PureReadBeforeMutateSound.lean`)

Standalone zero-trust Lean 4 formalization (zero `import`, zero `sorry`, zero `admit`,
zero `axiom`, zero `opaque`, zero `unsafe`, zero `partial`, zero `native_decide`,
zero `implemented_by`, zero `extern`, zero `#eval`, zero warnings) proving semantic
equivalence and Perceus uniqueness (`rc = 1` in-place mutation without COW clone) when
hoisting pure array reads (`arr[k]`, `arr.len`) before consuming `arr.set(i, v)` on an
immutable value array `arr`.

Verify:
  lean --trust=0 -DwarningAsError=true verify/lean/W106PureReadBeforeMutateSound.lean
-/

namespace W106PureReadBeforeMutateSound

/-! ## 1. Heap, Perceus Reference Counts, and Pure Array Operations -/

abbrev Ptr := Nat
inductive Rc where | live (n : Nat) | immortal deriving DecidableEq, Repr

def Rc.isUnique : Rc → Bool | .live 1 => true | _ => false
def Rc.isLive : Rc → Bool | .live n => decide (0 < n) | .immortal => true
def Rc.inc : Rc → Rc | .live n => .live (n + 1) | .immortal => .immortal
def Rc.dec : Rc → Rc | .live (n + 1) => .live n | .live 0 => .live 0 | .immortal => .immortal

structure ArrCell where
  rc : Rc
  elems : List Nat
  deriving DecidableEq, Repr

structure Metrics where
  cowClones : Nat := 0
  inPlaceWrites : Nat := 0
  dups : Nat := 0
  drops : Nat := 0
  deriving DecidableEq, Repr

structure Heap where
  cells : List (Option ArrCell)
  metrics : Metrics := {}
  deriving DecidableEq, Repr

def Heap.lookup (h : Heap) (p : Ptr) : Option ArrCell :=
  match h.cells[p]? with | some (some c) => some c | _ => none
def Heap.writeCell (h : Heap) (p : Ptr) (c : Option ArrCell) (m : Metrics) : Heap :=
  { cells := h.cells.set p c, metrics := m }
def Heap.alloc (h : Heap) (elems : List Nat) (m : Metrics) : Heap × Ptr :=
  ({ cells := h.cells ++ [some { rc := .live 1, elems := elems }], metrics := m }, h.cells.length)

inductive Fault where | danglingPtr | oobGet | oobSet deriving DecidableEq, Repr
inductive PureRead where | getElem (idx : Nat) | getLen deriving DecidableEq, Repr

def ReadsInBounds (len : Nat) : List PureRead → Prop
  | [] => True
  | .getLen :: rs => ReadsInBounds len rs
  | .getElem k :: rs => k < len ∧ ReadsInBounds len rs

def evalRead (h : Heap) (p : Ptr) : PureRead → Except Fault Nat
  | .getLen =>
    match h.lookup p with
    | some c => if c.rc.isLive then .ok c.elems.length else .error .danglingPtr
    | none => .error .danglingPtr
  | .getElem k =>
    match h.lookup p with
    | some c =>
      if c.rc.isLive then
        match c.elems[k]? with | some x => .ok x | none => .error .oobGet
      else .error .danglingPtr
    | none => .error .danglingPtr
def evalReads (h : Heap) (p : Ptr) : List PureRead → Except Fault (List Nat)
  | [] => .ok []
  | r :: rs => do let v ← evalRead h p r; let vs ← evalReads h p rs; pure (v :: vs)

def heapDup (h : Heap) (p : Ptr) : Except Fault Heap :=
  match h.lookup p with
  | some c =>
    if c.rc.isLive then
      .ok (h.writeCell p (some { c with rc := c.rc.inc })
        { h.metrics with dups := h.metrics.dups + 1 })
    else .error .danglingPtr
  | none => .error .danglingPtr
def heapDrop (h : Heap) (p : Ptr) : Except Fault Heap :=
  match h.lookup p with
  | some c =>
    if c.rc.isLive then
      let m' := { h.metrics with drops := h.metrics.drops + 1 }
      if c.rc.isUnique then .ok (h.writeCell p none m')
      else .ok (h.writeCell p (some { c with rc := c.rc.dec }) m')
    else .error .danglingPtr
  | none => .error .danglingPtr

/-- Perceus consuming `arr.set(i, v)`: mutates in place iff `rc = 1`; otherwise COW-clones. -/
def heapArrSetCow (h : Heap) (p : Ptr) (i v : Nat) : Except Fault (Heap × Ptr) :=
  match h.lookup p with
  | some c =>
    if c.rc.isLive then
      if i < c.elems.length then
        let newElems := c.elems.set i v
        if c.rc.isUnique then
          let m' := { h.metrics with inPlaceWrites := h.metrics.inPlaceWrites + 1 }
          .ok (h.writeCell p (some { rc := .live 1, elems := newElems }) m', p)
        else
          let m' := { h.metrics with cowClones := h.metrics.cowClones + 1 }
          .ok ((h.writeCell p (some { c with rc := c.rc.dec }) m').alloc newElems m')
      else .error .oobSet
    else .error .danglingPtr
  | none => .error .danglingPtr

/-! ## 2. Structural Heap, Reference-Count, and Pure-Read Invariance Lemmas -/

theorem Heap.lookup_writeCell_eq (h : Heap) (p : Ptr) (c : Option ArrCell) (m : Metrics)
    (hp : p < h.cells.length) : (h.writeCell p c m).lookup p = c := by
  unfold Heap.lookup Heap.writeCell; simp [List.getElem?_set_self hp]; cases c <;> rfl
theorem Heap.lookup_writeCell_ne (h : Heap) (p q : Ptr) (c : Option ArrCell) (m : Metrics)
    (hne : p ≠ q) : (h.writeCell p c m).lookup q = h.lookup q := by
  unfold Heap.lookup Heap.writeCell; rw [List.getElem?_set_ne hne]
theorem Heap.lookup_alloc_eq (h : Heap) (elems : List Nat) (m : Metrics) :
    (h.alloc elems m).1.lookup (h.alloc elems m).2 = some { rc := .live 1, elems := elems } := by
  unfold Heap.lookup Heap.alloc; simp
theorem Heap.lookup_alloc_lt (h : Heap) (elems : List Nat) (m : Metrics) {q : Ptr}
    (hq : q < h.cells.length) : (h.alloc elems m).1.lookup q = h.lookup q := by
  unfold Heap.lookup Heap.alloc; simp [List.getElem?_append_left hq]
theorem Heap.cells_length_writeCell (h : Heap) (p : Ptr) (c : Option ArrCell) (m : Metrics) :
    (h.writeCell p c m).cells.length = h.cells.length := by simp [Heap.writeCell]
theorem Heap.cells_length_alloc (h : Heap) (elems : List Nat) (m : Metrics) :
    (h.alloc elems m).1.cells.length = h.cells.length + 1 := by simp [Heap.alloc]
theorem Rc.inc_isLive {r : Rc} : r.inc.isLive = true := by cases r <;> simp [Rc.inc, Rc.isLive]
theorem Rc.dec_inc (r : Rc) : r.inc.dec = r := by cases r <;> rfl

theorem Rc.inc_not_unique {r : Rc} (hl : r.isLive = true) : r.inc.isUnique = false := by
  cases r with
  | immortal => rfl
  | live n =>
    have hn : 0 < n := by simpa [Rc.isLive] using hl
    cases n with | zero => omega | succ _ => rfl

theorem evalRead_rc_invariant {h1 h2 : Heap} {p : Ptr} {c1 c2 : ArrCell}
    (h1p : h1.lookup p = some c1) (h2p : h2.lookup p = some c2)
    (hl1 : c1.rc.isLive = true) (hl2 : c2.rc.isLive = true)
    (he : c1.elems = c2.elems) (r : PureRead) : evalRead h1 p r = evalRead h2 p r := by
  cases r <;> simp [evalRead, h1p, h2p, hl1, hl2, he]

theorem evalReads_rc_invariant {h1 h2 : Heap} {p : Ptr} {c1 c2 : ArrCell}
    (h1p : h1.lookup p = some c1) (h2p : h2.lookup p = some c2)
    (hl1 : c1.rc.isLive = true) (hl2 : c2.rc.isLive = true)
    (he : c1.elems = c2.elems) (rs : List PureRead) : evalReads h1 p rs = evalReads h2 p rs := by
  induction rs with
  | nil => rfl
  | cons r _ ih =>
    simp only [evalReads, bind, Except.bind]
    rw [evalRead_rc_invariant h1p h2p hl1 hl2 he r]
    cases evalRead h2 p r with | error _ => rfl | ok _ => rw [ih]

theorem evalReads_ok_of_bounds {h : Heap} {p : Ptr} {c : ArrCell}
    (hp : h.lookup p = some c) (hl : c.rc.isLive = true) (rs : List PureRead)
    (hrib : ReadsInBounds c.elems.length rs) : ∃ vs : List Nat, evalReads h p rs = .ok vs := by
  induction rs with
  | nil => exact ⟨[], rfl⟩
  | cons r _ ih =>
    cases r with
    | getLen =>
      obtain ⟨vs, hvs⟩ := ih hrib
      exact ⟨c.elems.length :: vs, by
        simp [evalReads, evalRead, hp, hl, hvs, bind, Except.bind, pure, Except.pure]⟩
    | getElem k =>
      obtain ⟨hk, hrest⟩ := hrib; obtain ⟨vs, hvs⟩ := ih hrest
      exact ⟨c.elems[k]'hk :: vs, by
        simp [evalReads, evalRead, hp, hl, List.getElem?_eq_getElem hk, hvs,
          bind, Except.bind, pure, Except.pure]⟩

theorem heapArrSetCow_unique_fast {h : Heap} {p i v : Nat} {es : List Nat}
    (hp : h.lookup p = some { rc := .live 1, elems := es }) (hi : i < es.length) :
    heapArrSetCow h p i v =
      .ok (h.writeCell p (some { rc := .live 1, elems := es.set i v })
             { h.metrics with inPlaceWrites := h.metrics.inPlaceWrites + 1 }, p) := by
  simp [heapArrSetCow, hp, Rc.isLive, Rc.isUnique, hi]

theorem heapArrSetCow_nonunique_cow {h : Heap} {p i : Nat} (v : Nat) {c : ArrCell}
    (hp : h.lookup p = some c) (hl : c.rc.isLive = true) (hu : c.rc.isUnique = false)
    (hi : i < c.elems.length) :
    let m' := { h.metrics with cowClones := h.metrics.cowClones + 1 }
    let hDec := h.writeCell p (some { c with rc := c.rc.dec }) m'
    heapArrSetCow h p i v = .ok (hDec.alloc (c.elems.set i v) m') := by
  simp [heapArrSetCow, hp, hl, hu, hi]

/-! ## 3. Unhoisted vs. Hoisted Pipelines and Soundness Theorems -/

structure ExecOut where
  heap : Heap
  arrOut : Ptr
  readVals : List Nat
  deriving DecidableEq, Repr

/-- Baseline Perceus order: `dup(arr); arr2 = arr.set(i, v); reads(arr); drop(arr)`. -/
def runUnhoisted (h : Heap) (p : Ptr) (i v : Nat) (rs : List PureRead) : Except Fault ExecOut := do
  let h1 ← heapDup h p
  let (h2, pNew) ← heapArrSetCow h1 p i v
  let vs ← evalReads h2 p rs
  let h3 ← heapDrop h2 p
  pure { heap := h3, arrOut := pNew, readVals := vs }

/-- Hoisted order: `reads(arr); arr2 = arr.set(i, v)` (consuming `arr`, zero `dup`/`drop`). -/
def runHoisted (h : Heap) (p : Ptr) (i v : Nat) (rs : List PureRead) : Except Fault ExecOut := do
  let vs ← evalReads h p rs
  let (h1, pNew) ← heapArrSetCow h p i v
  pure { heap := h1, arrOut := pNew, readVals := vs }

private theorem unhoisted_dup_cow_prefix {h : Heap} {p i v : Nat} {c : ArrCell}
    (hplen : p < h.cells.length) (hp : h.lookup p = some c) (hl : c.rc.isLive = true)
    (hi : i < c.elems.length) :
    ∃ h1 h2 : Heap, ∃ pNew : Ptr,
      heapDup h p = .ok h1 ∧ heapArrSetCow h1 p i v = .ok (h2, pNew) ∧
      h2.lookup p = some c ∧ h2.lookup pNew = some { rc := .live 1, elems := c.elems.set i v } ∧
      pNew = h.cells.length ∧
      h2.cells = (h.cells.set p (some c)) ++ [some { rc := .live 1, elems := c.elems.set i v }] ∧
      h2.metrics = { h.metrics with cowClones := h.metrics.cowClones + 1,
                                    dups := h.metrics.dups + 1 } ∧
      (∀ q, q ≠ p → q < h.cells.length → h2.lookup q = h.lookup q) := by
  let m1 := { h.metrics with dups := h.metrics.dups + 1 }
  let h1 := h.writeCell p (some { c with rc := c.rc.inc }) m1
  have h1p : h1.lookup p = some { c with rc := c.rc.inc } := Heap.lookup_writeCell_eq h p _ m1 hplen
  let m2 := { m1 with cowClones := m1.cowClones + 1 }
  let hDec := h1.writeCell p (some c) m2
  let h2 := (hDec.alloc (c.elems.set i v) m2).1
  let pNew := (hDec.alloc (c.elems.set i v) m2).2
  have hDecLen : hDec.cells.length = h.cells.length := by simp [hDec, h1, Heap.cells_length_writeCell]
  refine ⟨h1, h2, pNew, by simp [heapDup, hp, hl, m1, h1], ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · have h0 := heapArrSetCow_nonunique_cow v h1p Rc.inc_isLive (Rc.inc_not_unique hl) hi
    simpa [h1, Heap.writeCell, Rc.dec_inc, m2, hDec, h2, pNew] using h0
  · rw [Heap.lookup_alloc_lt hDec (c.elems.set i v) m2 (by rw [hDecLen]; exact hplen)]
    exact Heap.lookup_writeCell_eq h1 p (some c) m2 (by simp [h1, Heap.cells_length_writeCell, hplen])
  · exact Heap.lookup_alloc_eq hDec (c.elems.set i v) m2
  · simp [pNew, Heap.alloc, hDecLen]
  · simp only [h2, hDec, h1, Heap.alloc, Heap.writeCell, List.set_set]
  · intro q hqp hqlen
    rw [Heap.lookup_alloc_lt hDec (c.elems.set i v) m2 (by rw [hDecLen]; exact hqlen),
        Heap.lookup_writeCell_ne h1 p q (some c) m2 hqp.symm,
        Heap.lookup_writeCell_ne h p q _ m1 hqp.symm]

/-- Main Theorem 1: For a Perceus-unique array (`rc = 1`), hoisting arbitrary in-bounds pure
reads (`arr[k]`, `arr.len`) before consuming `arr.set(i, v)` is semantically equivalent to the
unhoisted `dup + set + reads + drop` sequence AND eliminates the COW clone, allocation, `dup`,
and `drop` via in-place mutation (`arrOut = p`, `rc = 1`). -/
theorem hoist_unique_semantic_eq_and_no_cow {h : Heap} {p i v : Nat} {es : List Nat}
    {rs : List PureRead} (hplen : p < h.cells.length)
    (hp : h.lookup p = some { rc := .live 1, elems := es })
    (hi : i < es.length) (hrib : ReadsInBounds es.length rs) :
    ∃ outU outH : ExecOut,
      runUnhoisted h p i v rs = .ok outU ∧ runHoisted h p i v rs = .ok outH ∧
      outH.readVals = outU.readVals ∧
      outH.heap.lookup outH.arrOut = some { rc := .live 1, elems := es.set i v } ∧
      outU.heap.lookup outU.arrOut = some { rc := .live 1, elems := es.set i v } ∧
      (∀ q, q ≠ p → q < h.cells.length → outH.heap.lookup q = outU.heap.lookup q) ∧
      outH.arrOut = p ∧
      outH.heap.metrics.cowClones = h.metrics.cowClones ∧
      outH.heap.metrics.inPlaceWrites = h.metrics.inPlaceWrites + 1 ∧
      outH.heap.metrics.dups = h.metrics.dups ∧ outH.heap.metrics.drops = h.metrics.drops ∧
      outH.heap.cells.length = h.cells.length ∧
      outU.heap.metrics.cowClones = h.metrics.cowClones + 1 ∧
      outU.heap.metrics.dups = h.metrics.dups + 1 ∧
      outU.heap.metrics.drops = h.metrics.drops + 1 ∧ outU.heap.lookup p = none := by
  have hlive1 : (Rc.live 1).isLive = true := rfl
  obtain ⟨vs, hvs⟩ := evalReads_ok_of_bounds hp hlive1 rs hrib
  let mH := { h.metrics with inPlaceWrites := h.metrics.inPlaceWrites + 1 }
  let hH := h.writeCell p (some { rc := .live 1, elems := es.set i v }) mH
  have hHoist : runHoisted h p i v rs = .ok { heap := hH, arrOut := p, readVals := vs } := by
    simp [runHoisted, hvs, heapArrSetCow_unique_fast hp hi, mH, hH,
      bind, Except.bind, pure, Except.pure]
  obtain ⟨_, h2, pNew, hDup, hSetU, h2p, h2New, hpNew, h2Cells, h2Met, h2Other⟩ :=
    unhoisted_dup_cow_prefix (v := v) hplen hp hlive1 hi
  have hvs2 : evalReads h2 p rs = .ok vs := by
    rw [evalReads_rc_invariant h2p hp hlive1 hlive1 rfl rs, hvs]
  let m3 := { h2.metrics with drops := h2.metrics.drops + 1 }
  let h3 := h2.writeCell p none m3
  have hDropU : heapDrop h2 p = .ok h3 := by simp [heapDrop, h2p, Rc.isLive, Rc.isUnique, m3, h3]
  have hUnhoist : runUnhoisted h p i v rs = .ok { heap := h3, arrOut := pNew, readVals := vs } := by
    simp [runUnhoisted, hDup, hSetU, hvs2, hDropU, bind, Except.bind, pure, Except.pure]
  refine ⟨{ heap := h3, arrOut := pNew, readVals := vs },
          { heap := hH, arrOut := p, readVals := vs },
          hUnhoist, hHoist, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact Heap.lookup_writeCell_eq h p _ mH hplen
  · rw [Heap.lookup_writeCell_ne h2 p pNew none m3 (by rw [hpNew]; exact Nat.ne_of_lt hplen)]
    exact h2New
  · intro q hqp hqlen
    rw [Heap.lookup_writeCell_ne h p q _ mH hqp.symm,
        Heap.lookup_writeCell_ne h2 p q none m3 hqp.symm, h2Other q hqp hqlen]
  · exact Heap.cells_length_writeCell h p _ mH
  · simp [h3, Heap.writeCell, m3, h2Met]
  · simp [h3, Heap.writeCell, m3, h2Met]
  · simp [h3, Heap.writeCell, m3, h2Met]
  · exact Heap.lookup_writeCell_eq h2 p none m3 (by rw [h2Cells]; simp; exact Nat.lt_succ_of_lt hplen)

/-- Main Theorem 2: For any non-unique live array (`rc ≥ 2` or `.immortal`), hoisting pure
reads before consuming `arr.set(i, v)` produces cell-for-cell identical heaps, identical read
values, identical output pointer, and eliminates the redundant `dup`/`drop` pair. -/
theorem hoist_nonunique_semantic_eq {h : Heap} {p i v : Nat} {c : ArrCell}
    {rs : List PureRead} (hplen : p < h.cells.length)
    (hp : h.lookup p = some c) (hl : c.rc.isLive = true) (hu : c.rc.isUnique = false)
    (hi : i < c.elems.length) (hrib : ReadsInBounds c.elems.length rs) :
    ∃ outU outH : ExecOut,
      runUnhoisted h p i v rs = .ok outU ∧ runHoisted h p i v rs = .ok outH ∧
      outH.readVals = outU.readVals ∧ outH.arrOut = outU.arrOut ∧
      outH.heap.cells = outU.heap.cells ∧
      outH.heap.lookup p = some { c with rc := c.rc.dec } ∧
      outH.heap.lookup outH.arrOut = some { rc := .live 1, elems := c.elems.set i v } ∧
      outH.heap.metrics.dups = h.metrics.dups ∧ outU.heap.metrics.dups = h.metrics.dups + 1 := by
  obtain ⟨vs, hvs⟩ := evalReads_ok_of_bounds hp hl rs hrib
  let mH := { h.metrics with cowClones := h.metrics.cowClones + 1 }
  let hDecH := h.writeCell p (some { c with rc := c.rc.dec }) mH
  let hH := (hDecH.alloc (c.elems.set i v) mH).1
  let pH := (hDecH.alloc (c.elems.set i v) mH).2
  have hHoist : runHoisted h p i v rs = .ok { heap := hH, arrOut := pH, readVals := vs } := by
    simp [runHoisted, hvs, heapArrSetCow_nonunique_cow v hp hl hu hi, mH, hDecH, hH, pH,
      bind, Except.bind, pure, Except.pure]
  obtain ⟨_, h2, pU, hDup, hSetU, h2p, _, hpU, h2Cells, h2Met, _⟩ :=
    unhoisted_dup_cow_prefix (v := v) hplen hp hl hi
  have hvs2 : evalReads h2 p rs = .ok vs := by
    rw [evalReads_rc_invariant h2p hp hl hl rfl rs, hvs]
  let m3 := { h2.metrics with drops := h2.metrics.drops + 1 }
  let h3 := h2.writeCell p (some { c with rc := c.rc.dec }) m3
  have hDropU : heapDrop h2 p = .ok h3 := by simp [heapDrop, h2p, hl, hu, m3, h3]
  have hUnhoist : runUnhoisted h p i v rs = .ok { heap := h3, arrOut := pU, readVals := vs } := by
    simp [runUnhoisted, hDup, hSetU, hvs2, hDropU, bind, Except.bind, pure, Except.pure]
  have hpEq : pH = pU := by rw [hpU]; simp [pH, Heap.alloc, hDecH, Heap.cells_length_writeCell]
  have hCellsEq : hH.cells = h3.cells := by
    simp only [hH, h3, hDecH, Heap.alloc, Heap.writeCell, h2Cells]
    have hpSetLen : p < (h.cells.set p (some c)).length := by simp [hplen]
    rw [List.set_append_left _ _ hpSetLen, List.set_set]
  refine ⟨{ heap := h3, arrOut := pU, readVals := vs },
          { heap := hH, arrOut := pH, readVals := vs },
          hUnhoist, hHoist, rfl, hpEq, hCellsEq, ?_, ?_, rfl, ?_⟩
  · rw [Heap.lookup_alloc_lt hDecH (c.elems.set i v) mH
      (by simp [hDecH, Heap.cells_length_writeCell, hplen])]
    exact Heap.lookup_writeCell_eq h p _ mH hplen
  · exact Heap.lookup_alloc_eq hDecH (c.elems.set i v) mH
  · simp [h3, Heap.writeCell, m3, h2Met]

/-- Main Theorem 3: Out-of-bounds `set` fault is preserved when hoisted reads are in bounds. -/
theorem hoist_oob_set_preserves_fault {h : Heap} {p i v : Nat} {c : ArrCell}
    {rs : List PureRead} (hplen : p < h.cells.length)
    (hp : h.lookup p = some c) (hl : c.rc.isLive = true)
    (hi : ¬ i < c.elems.length) (hrib : ReadsInBounds c.elems.length rs) :
    runUnhoisted h p i v rs = .error .oobSet ∧ runHoisted h p i v rs = .error .oobSet := by
  obtain ⟨vs, hvs⟩ := evalReads_ok_of_bounds hp hl rs hrib
  have hDup : heapDup h p =
      .ok (h.writeCell p (some { c with rc := c.rc.inc })
            { h.metrics with dups := h.metrics.dups + 1 }) := by simp [heapDup, hp, hl]
  have h1p : (h.writeCell p (some { c with rc := c.rc.inc })
      { h.metrics with dups := h.metrics.dups + 1 }).lookup p =
      some { c with rc := c.rc.inc } := Heap.lookup_writeCell_eq h p _ _ hplen
  exact ⟨by simp [runUnhoisted, hDup, heapArrSetCow, h1p, Rc.inc_isLive, hi, bind, Except.bind],
         by simp [runHoisted, hvs, heapArrSetCow, hp, hl, hi, bind, Except.bind]⟩

/-- Main Theorem 4: Out-of-bounds `get` fault is preserved when `set` is in bounds. -/
theorem hoist_oob_get_preserves_fault {h : Heap} {p i v : Nat} {c : ArrCell}
    {rs : List PureRead} {f : Fault} (hplen : p < h.cells.length)
    (hp : h.lookup p = some c) (hl : c.rc.isLive = true)
    (hi : i < c.elems.length) (herr : evalReads h p rs = .error f) :
    runUnhoisted h p i v rs = .error f ∧ runHoisted h p i v rs = .error f := by
  obtain ⟨_, _, _, hDup, hSetU, h2p, _, _, _, _, _⟩ :=
    unhoisted_dup_cow_prefix (v := v) hplen hp hl hi
  have herr2 := (evalReads_rc_invariant h2p hp hl hl rfl rs).trans herr
  exact ⟨by simp [runUnhoisted, hDup, hSetU, herr2, bind, Except.bind],
         by simp [runHoisted, herr, bind, Except.bind]⟩

/-- Corollary: Canonical `[arr[k], arr.len]` read pattern hoisted before `arr.set(i, v)`. -/
theorem hoist_get_and_len_unique_corollary {h : Heap} {p k i v : Nat} {es : List Nat}
    (hplen : p < h.cells.length) (hp : h.lookup p = some { rc := .live 1, elems := es })
    (hk : k < es.length) (hi : i < es.length) :
    ∃ outU outH : ExecOut,
      runUnhoisted h p i v [.getElem k, .getLen] = .ok outU ∧
      runHoisted h p i v [.getElem k, .getLen] = .ok outH ∧
      outH.readVals = [es[k]'hk, es.length] ∧ outU.readVals = [es[k]'hk, es.length] ∧
      outH.arrOut = p ∧ outH.heap.metrics.cowClones = h.metrics.cowClones ∧
      outU.heap.metrics.cowClones = h.metrics.cowClones + 1 := by
  obtain ⟨outU, outH, hU, hH, hEqV, _, _, _, hPtr, hCowH, _, _, _, _, hCowU, _, _, _⟩ :=
    hoist_unique_semantic_eq_and_no_cow hplen hp hi (rs := [.getElem k, .getLen]) ⟨hk, trivial⟩
  have hReads : evalReads h p [.getElem k, .getLen] = .ok [es[k]'hk, es.length] := by
    simp [evalReads, evalRead, hp, Rc.isLive, List.getElem?_eq_getElem hk,
      bind, Except.bind, pure, Except.pure]
  have hValH : outH.readVals = [es[k]'hk, es.length] := by
    simp [runHoisted, hReads, heapArrSetCow_unique_fast hp hi,
      bind, Except.bind, pure, Except.pure] at hH
    cases hH; rfl
  exact ⟨outU, outH, hU, hH, hValH, hEqV.symm.trans hValH, hPtr, hCowH, hCowU⟩

/-! ## 4. Refcount Balance Conservation & Multi-Step Inductive Chain -/

def RcBalanced (roots : List Ptr) (h : Heap) : Prop :=
  ∀ p c, h.lookup p = some c →
    match c.rc with | .live n => n = roots.count p ∧ 0 < n | .immortal => True

theorem rcBalanced_unique_no_alias {roots : List Ptr} {h : Heap} {p : Ptr} {es : List Nat}
    (hbal : RcBalanced (p :: roots) h)
    (hp : h.lookup p = some { rc := .live 1, elems := es }) : p ∉ roots := by
  have hcnt := hbal p { rc := .live 1, elems := es } hp
  simp only [List.count_cons_self] at hcnt
  intro hmem; have hpos : 0 < roots.count p := List.count_pos_iff.mpr hmem; omega

theorem runHoisted_unique_preserves_rcBalanced {roots : List Ptr} {h : Heap} {p i v : Nat}
    {es : List Nat} {rs : List PureRead} (hplen : p < h.cells.length)
    (hp : h.lookup p = some { rc := .live 1, elems := es })
    (hi : i < es.length) (hrib : ReadsInBounds es.length rs)
    (hbal : RcBalanced (p :: roots) h) :
    ∃ outH : ExecOut,
      runHoisted h p i v rs = .ok outH ∧ outH.arrOut = p ∧
      RcBalanced (outH.arrOut :: roots) outH.heap := by
  obtain ⟨_, outH, _, hH, _, hLookupH, _, _, hPtr, _, _, _, _, _, _, _, _, _⟩ :=
    hoist_unique_semantic_eq_and_no_cow hplen hp hi hrib
  refine ⟨outH, hH, hPtr, ?_⟩
  intro q cq hq; rw [hPtr]
  by_cases hqp : q = p
  · subst hqp; rw [hPtr] at hLookupH; rw [hLookupH] at hq; cases hq
    exact hbal q { rc := .live 1, elems := es } hp
  · obtain ⟨vs, hvs⟩ := evalReads_ok_of_bounds hp rfl rs hrib
    simp [runHoisted, hvs, heapArrSetCow_unique_fast hp hi,
      bind, Except.bind, pure, Except.pure] at hH
    cases hH; rw [Heap.lookup_writeCell_ne h p q _ _ (Ne.symm hqp)] at hq
    exact hbal q cq hq

def runHoistedChain (h : Heap) (p : Ptr) :
    List (List PureRead × Nat × Nat) → Except Fault (Heap × Ptr × List (List Nat))
  | [] => .ok (h, p, [])
  | (rs, i, v) :: rest => do
    let out ← runHoisted h p i v rs
    let (hEnd, pEnd, vss) ← runHoistedChain out.heap out.arrOut rest
    pure (hEnd, pEnd, out.readVals :: vss)
def ChainInBounds (len : Nat) : List (List PureRead × Nat × Nat) → Prop
  | [] => True
  | (rs, i, _) :: rest => ReadsInBounds len rs ∧ i < len ∧ ChainInBounds len rest

/-- Inductive multi-step theorem: `k` hoisted read-then-set steps on a unique array (`rc = 1`)
perform ZERO COW clones, ZERO heap growth, and `k` in-place mutations on `p`. -/
theorem runHoistedChain_unique_zero_cow
    (steps : List (List PureRead × Nat × Nat)) (h : Heap) (p : Ptr) (es : List Nat)
    (hplen : p < h.cells.length) (hp : h.lookup p = some { rc := .live 1, elems := es })
    (hchain : ChainInBounds es.length steps) :
    ∃ hEnd vss,
      runHoistedChain h p steps = .ok (hEnd, p, vss) ∧
      hEnd.metrics.cowClones = h.metrics.cowClones ∧
      hEnd.metrics.inPlaceWrites = h.metrics.inPlaceWrites + steps.length ∧
      hEnd.cells.length = h.cells.length := by
  induction steps generalizing h es with
  | nil => exact ⟨h, [], rfl, rfl, rfl, rfl⟩
  | cons step rest ih =>
    rcases step with ⟨rs, i, v⟩; rcases hchain with ⟨hrib, hi, hrest⟩
    obtain ⟨_, outH, _, hH, _, hLookupH, _, _, hPtr, hCow, hInPl, _, _, hLen, _, _, _, _⟩ :=
      hoist_unique_semantic_eq_and_no_cow hplen hp hi hrib
    rw [hPtr] at hLookupH
    have hrest' : ChainInBounds (es.set i v).length rest := by rw [List.length_set]; exact hrest
    obtain ⟨hEnd, vss, hRun, hCowEnd, hInPlEnd, hLenEnd⟩ :=
      ih outH.heap (es.set i v) (by rw [hLen]; exact hplen) hLookupH hrest'
    refine ⟨hEnd, outH.readVals :: vss, ?_, ?_, ?_, ?_⟩
    · simp [runHoistedChain, hH, hPtr, hRun, bind, Except.bind, pure, Except.pure]
    · rw [hCowEnd, hCow]
    · simp [hInPlEnd, hInPl]; omega
    · rw [hLenEnd, hLen]

/-! ## 5. Executable Decidable Negative-Control Counterexamples -/

private def sampleUniqueHeap : Heap := { cells := [some { rc := .live 1, elems := [10, 20, 30] }] }
private def sampleSharedHeap : Heap := { cells := [some { rc := .live 2, elems := [10, 20, 30] }] }
private def sampleImmortalHeap : Heap :=
  { cells := [some { rc := .immortal, elems := [10, 20, 30] }] }

theorem cex_unhoisted_forces_cow_clone :
    ∃ outU outH : ExecOut,
      runUnhoisted sampleUniqueHeap 0 1 99 [.getElem 1, .getLen] = .ok outU ∧
      runHoisted sampleUniqueHeap 0 1 99 [.getElem 1, .getLen] = .ok outH ∧
      outU.readVals = [20, 3] ∧ outH.readVals = [20, 3] ∧
      outU.heap.metrics.cowClones = 1 ∧ outH.heap.metrics.cowClones = 0 :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem cex_elide_dup_without_hoist_unsound :
    let badRes : Except Fault (List Nat) := do
      let (h1, _) ← heapArrSetCow sampleUniqueHeap 0 1 99; evalReads h1 0 [.getElem 1]
    badRes = .ok [99] ∧ evalReads sampleUniqueHeap 0 [.getElem 1] = .ok [20] ∧
    ([99] : List Nat) ≠ [20] := ⟨rfl, rfl, by decide⟩
theorem cex_shared_rc2_must_cow_clone :
    ∃ outH : ExecOut,
      runHoisted sampleSharedHeap 0 1 99 [.getElem 1] = .ok outH ∧
      outH.heap.metrics.cowClones = 1 ∧ outH.arrOut ≠ 0 := ⟨_, rfl, rfl, by decide⟩
theorem cex_immortal_must_cow_clone :
    ∃ outH : ExecOut,
      runHoisted sampleImmortalHeap 0 1 99 [.getElem 1] = .ok outH ∧
      outH.heap.metrics.cowClones = 1 ∧ outH.arrOut ≠ 0 := ⟨_, rfl, rfl, by decide⟩
theorem cex_both_oob_fault_order_differs :
    runUnhoisted sampleUniqueHeap 0 5 99 [.getElem 9] = .error .oobSet ∧
    runHoisted sampleUniqueHeap 0 5 99 [.getElem 9] = .error .oobGet ∧
    Fault.oobSet ≠ Fault.oobGet := ⟨rfl, rfl, by decide⟩

end W106PureReadBeforeMutateSound
