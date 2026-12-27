/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  P0-2 Multi-Field `with` Evaluation Order, Owning-Transfer (`own_p`) Registration,
  and Use-After-Free (UAF) Freedom

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MultiFieldWithEvalOrderSound.lean

  Formalizes the P0-2 fix in `zed/selfhost/stage1_driver/lower_with.zed`
  (`step_with_push`), `zed/selfhost/stage1_driver/ir_opt_with_fuse_ext.zed` (`emit_box_set_fast_scalar`),
  and `rc_pass.zed` / `rc_pass_emit.zed`:

    Part 1 — Reference-Counted Heap Struct Model & Safe Memory Operations
    Part 2 — Multi-Field `with` Surface Expressions (`e with { f1 = rhs1(e), ... }`)
             and Pure Functional Reference Semantics
    Part 3 — Evaluate-All-RHS-First Execution: Zero-UAF (`rc(e) >= 1` at every read)
             and Exact Functional Equivalence (Arbitrary n-Field & 2-Field Specialization)
    Part 4 — Perceus `rc_pass` Owning-Transfer Registration (`own_p`):
             Preventing Premature `rc_drop` Before the Final Field Store
    Part 5 — Constructive Negative-Control Counterexample Theorems:
             (1) P0-2 `rc_shift` Interleaved Lowering + Unregistered `own_p` -> Live UAF
             (2) Interleaved Lowering Breaks Functional Equivalence on `e with { a = x, b = e.a }`
             (3) Unregistered `own_p` Causes Premature `rc_drop` UAF Before Final Store
    Part 6 — Master End-to-End Soundness Theorem
    Part 7 — Executable Finite-Heap Kernel Witnesses (`decide`)
    Part 8 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MultiFieldWithEvalOrderSound.lean
-/

namespace ZedVerify.MultiFieldWithEvalOrderSound

/-! ============================================================================
    Part 1: Reference-Counted Heap Struct Model & Safe Memory Operations
    ============================================================================ -/

/-- Zero-based struct field identifier. -/
abbrev FieldId := Nat

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- Scalar field value stored inside a heap-boxed struct. -/
abbrev Val := Int

/-- A heap-allocated struct object with a Perceus reference count and field map.
    An object is live iff `rc >= 1`, and freed iff `rc = 0`. -/
structure BoxObj where
  rc     : Nat
  fields : FieldId → Val

/-- Reference-counted heap with a monotonic fresh-address watermark `nextAddr`. -/
structure Heap where
  objs     : Addr → Option BoxObj
  nextAddr : Addr

/-- Well-formedness: every address at or above `nextAddr` is unallocated. -/
def Heap.WellFormed (h : Heap) : Prop :=
  ∀ a : Addr, h.nextAddr ≤ a → h.objs a = none

/-- Total reference count lookup (`0` for unallocated or freed addresses). -/
def Heap.rcOf (h : Heap) (a : Addr) : Nat :=
  match h.objs a with
  | some obj => obj.rc
  | none     => 0

/-- An address is live in `h` iff its reference count is at least `1`. -/
def Heap.IsLive (h : Heap) (a : Addr) : Prop :=
  1 ≤ h.rcOf a

/-- Decidable liveness check for executable traces and witnesses. -/
def Heap.isLiveBool (h : Heap) (a : Addr) : Bool :=
  decide (1 ≤ h.rcOf a)

/-- Update the heap mapping at a single address `a`. -/
def Heap.setObj (h : Heap) (a : Addr) (obj : BoxObj) : Heap :=
  { objs := fun x => if x == a then some obj else h.objs x
    nextAddr := h.nextAddr }

/-- Safe field read: succeeds iff `a` is allocated and live (`rc >= 1`). -/
def Heap.readField (h : Heap) (a : Addr) (f : FieldId) : Option Val :=
  match h.objs a with
  | some obj => if 1 ≤ obj.rc then some (obj.fields f) else none
  | none     => none

/-- Safe in-place field store: succeeds iff `a` is allocated and live (`rc >= 1`).
    Preserves `rc` and all other fields and addresses. -/
def Heap.writeField (h : Heap) (a : Addr) (f : FieldId) (v : Val) : Option Heap :=
  match h.objs a with
  | some obj =>
      if 1 ≤ obj.rc then
        some (h.setObj a { rc := obj.rc, fields := fun k => if k == f then v else obj.fields k })
      else
        none
  | none => none

/-- Perceus `s1_rc_dup`: increments `rc(a)` by 1 when `a` is live (`rc >= 1`). -/
def Heap.rcDup (h : Heap) (a : Addr) : Option Heap :=
  match h.objs a with
  | some obj =>
      if 1 ≤ obj.rc then
        some (h.setObj a { rc := obj.rc + 1, fields := obj.fields })
      else
        none
  | none => none

/-- Perceus `s1_rc_drop`: decrements `rc(a)` by 1 when `a` is live (`rc >= 1`).
    When `rc = 1`, `rc` becomes `0` (the box is freed; subsequent reads/writes are UAF). -/
def Heap.rcDrop (h : Heap) (a : Addr) : Option Heap :=
  match h.objs a with
  | some obj =>
      if 1 ≤ obj.rc then
        some (h.setObj a { rc := obj.rc - 1, fields := obj.fields })
      else
        none
  | none => none

/-- COW clone (`s1_box_set` slow path): allocates a fresh box at `h.nextAddr`
    with `rc = 1` and a copy of `a`'s fields, advancing `nextAddr`. -/
def Heap.cloneBox (h : Heap) (a : Addr) : Option (Heap × Addr) :=
  match h.objs a with
  | some obj =>
      if 1 ≤ obj.rc then
        let newA := h.nextAddr
        let h' : Heap := {
          objs := fun x => if x == newA then some { rc := 1, fields := obj.fields } else h.objs x
          nextAddr := newA + 1
        }
        some (h', newA)
      else
        none
  | none => none

/-- Memory access event recorded in an operational trace for UAF auditing. -/
inductive MemEvent where
  | read  (addr : Addr) (field : FieldId) (rcBefore : Nat) : MemEvent
  | write (addr : Addr) (field : FieldId) (val : Val) (rcBefore : Nat) : MemEvent
  | dup   (addr : Addr) (rcBefore : Nat) : MemEvent
  | drop  (addr : Addr) (rcBefore : Nat) : MemEvent
  | clone (srcAddr : Addr) (dstAddr : Addr) (rcBefore : Nat) : MemEvent
  deriving DecidableEq, Repr

/-- The reference count observed right before a memory event occurred. -/
def MemEvent.rcBefore : MemEvent → Nat
  | .read _ _ rc   => rc
  | .write _ _ _ rc => rc
  | .dup _ rc      => rc
  | .drop _ rc     => rc
  | .clone _ _ rc  => rc

/-- A memory event is UAF-free iff the accessed object had `rc >= 1`. -/
def MemEvent.NoUAF (ev : MemEvent) : Prop :=
  1 ≤ ev.rcBefore

/-- Every event in a trace is UAF-free (`rc >= 1` at every read, write, dup, drop, clone). -/
def TraceNoUAF (evs : List MemEvent) : Prop :=
  ∀ ev ∈ evs, ev.NoUAF

/-- Every read event in a trace accesses `target` with `rc >= 1`. -/
def AllReadsLive (evs : List MemEvent) : Prop :=
  ∀ a f rc, MemEvent.read a f rc ∈ evs → 1 ≤ rc

theorem traceNoUAF_nil : TraceNoUAF [] := by
  intro ev hMem
  cases hMem

theorem traceNoUAF_cons {ev : MemEvent} {evs : List MemEvent}
    (h1 : ev.NoUAF) (h2 : TraceNoUAF evs) : TraceNoUAF (ev :: evs) := by
  intro x hMem
  cases hMem with
  | head => exact h1
  | tail _ hTail => exact h2 x hTail

theorem traceNoUAF_append {evs1 evs2 : List MemEvent}
    (h1 : TraceNoUAF evs1) (h2 : TraceNoUAF evs2) : TraceNoUAF (evs1 ++ evs2) := by
  intro ev hMem
  rcases List.mem_append.mp hMem with hL | hR
  · exact h1 ev hL
  · exact h2 ev hR

theorem traceNoUAF_implies_allReadsLive {evs : List MemEvent}
    (h : TraceNoUAF evs) : AllReadsLive evs := by
  intro a f rc hMem
  exact h (MemEvent.read a f rc) hMem

/-- Basic heap lemmas for `setObj`, `rcOf`, and `WellFormed`. -/
theorem Heap.objs_setObj_eq (h : Heap) (a : Addr) (obj : BoxObj) :
    (h.setObj a obj).objs a = some obj := by
  simp [Heap.setObj]

theorem Heap.objs_setObj_ne (h : Heap) (a b : Addr) (obj : BoxObj) (hne : b ≠ a) :
    (h.setObj a obj).objs b = h.objs b := by
  simp [Heap.setObj, hne]

theorem Heap.rcOf_setObj_eq (h : Heap) (a : Addr) (obj : BoxObj) :
    (h.setObj a obj).rcOf a = obj.rc := by
  simp [Heap.rcOf, Heap.setObj]

theorem Heap.rcOf_setObj_ne (h : Heap) (a b : Addr) (obj : BoxObj) (hne : b ≠ a) :
    (h.setObj a obj).rcOf b = h.rcOf b := by
  simp [Heap.rcOf, Heap.objs_setObj_ne h a b obj hne]

theorem Heap.wellFormed_setObj (h : Heap) (hWF : h.WellFormed) (a : Addr) (obj : BoxObj)
    (hLt : a < h.nextAddr) : (h.setObj a obj).WellFormed := by
  intro x hGe
  have hne : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hLt hGe)
  rw [Heap.objs_setObj_ne h a x obj hne]
  exact hWF x hGe

theorem Heap.alloc_lt_nextAddr (h : Heap) (hWF : h.WellFormed) (a : Addr) (obj : BoxObj)
    (hObj : h.objs a = some obj) : a < h.nextAddr := by
  match Nat.lt_or_ge a h.nextAddr with
  | .inl hLt => exact hLt
  | .inr hGe =>
      have hNone := hWF a hGe
      rw [hObj] at hNone
      cases hNone

/-! ============================================================================
    Part 2: Multi-Field `with` Expressions & Pure Functional Reference Semantics
    ============================================================================ -/

/-- Side-effect-free RHS expression inside `e with { f1 = rhs1(e), f2 = rhs2(e), ... }`.
    Can read arbitrary fields of the receiver struct `e`, combine them arithmetically,
    or branch on field values. -/
inductive RhsExpr where
  | const  (v : Val)                  : RhsExpr
  | field  (f : FieldId)              : RhsExpr
  | add    (e1 e2 : RhsExpr)          : RhsExpr
  | sub    (e1 e2 : RhsExpr)          : RhsExpr
  | mul    (e1 e2 : RhsExpr)          : RhsExpr
  | iteEq  (c1 c2 t f : RhsExpr)      : RhsExpr
  deriving DecidableEq, Repr

/-- Pure functional semantics of an RHS expression evaluated against receiver fields. -/
def RhsExpr.evalPure (fields : FieldId → Val) : RhsExpr → Val
  | .const v        => v
  | .field f        => fields f
  | .add e1 e2      => e1.evalPure fields + e2.evalPure fields
  | .sub e1 e2      => e1.evalPure fields - e2.evalPure fields
  | .mul e1 e2      => e1.evalPure fields * e2.evalPure fields
  | .iteEq c1 c2 t f =>
      if c1.evalPure fields == c2.evalPure fields then t.evalPure fields else f.evalPure fields

/-- A single field update `f = rhs(e)` in a multi-field `with` clause. -/
abbrev FieldUpdate := FieldId × RhsExpr

/-- Pure functional semantics of evaluating ALL RHS expressions against the
    original receiver fields `origFields` before any field is mutated. -/
def evalAllRhsPure (origFields : FieldId → Val) (upds : List FieldUpdate) :
    List (FieldId × Val) :=
  upds.map (fun u => (u.1, u.2.evalPure origFields))

/-- Apply a list of evaluated `(field, value)` updates to a field map (last-write-wins). -/
def applyFieldVals (fields : FieldId → Val) : List (FieldId × Val) → (FieldId → Val)
  | []             => fields
  | (f, v) :: rest => applyFieldVals (fun k => if k == f then v else fields k) rest

/-- Pure functional reference semantics of `e with { f1 = rhs1(e), ..., fn = rhsn(e) }`:
    every RHS reads from the pre-update `origFields`, and then all writes are applied. -/
def refMultiFieldWith (origFields : FieldId → Val) (upds : List FieldUpdate) : FieldId → Val :=
  applyFieldVals origFields (evalAllRhsPure origFields upds)

/-- Specialization to two-field `e with { f1 = rhs1(e), f2 = rhs2(e) }`. -/
def refTwoFieldWith (origFields : FieldId → Val)
    (f1 : FieldId) (rhs1 : RhsExpr) (f2 : FieldId) (rhs2 : RhsExpr) : FieldId → Val :=
  refMultiFieldWith origFields [(f1, rhs1), (f2, rhs2)]

/-- Explicit characterization of `refTwoFieldWith` on distinct fields `f1 ≠ f2`:
    `f1` gets `rhs1(origFields)`, `f2` gets `rhs2(origFields)` (reading the UNMUTATED `f1`),
    and all other fields `k` remain `origFields k`. -/
theorem refTwoFieldWith_distinct (origFields : FieldId → Val)
    (f1 f2 : FieldId) (rhs1 rhs2 : RhsExpr) (hNe : f1 ≠ f2) :
    refTwoFieldWith origFields f1 rhs1 f2 rhs2 f1 = rhs1.evalPure origFields ∧
    refTwoFieldWith origFields f1 rhs1 f2 rhs2 f2 = rhs2.evalPure origFields ∧
    (∀ k, k ≠ f1 → k ≠ f2 → refTwoFieldWith origFields f1 rhs1 f2 rhs2 k = origFields k) := by
  refine ⟨?_, ?_, ?_⟩
  · have h12 : (f1 == f2) = false := beq_false_of_ne hNe
    simp [refTwoFieldWith, refMultiFieldWith, evalAllRhsPure, applyFieldVals, h12]
  · simp [refTwoFieldWith, refMultiFieldWith, evalAllRhsPure, applyFieldVals]
  · intro k hk1 hk2
    have h1 : (k == f1) = false := beq_false_of_ne hk1
    have h2 : (k == f2) = false := beq_false_of_ne hk2
    simp [refTwoFieldWith, refMultiFieldWith, evalAllRhsPure, applyFieldVals, h1, h2]

/-! ============================================================================
    Part 3: Evaluate-All-RHS-First Execution — Zero-UAF & Functional Equivalence
    ============================================================================ -/

/-- Heap-backed evaluation of a single RHS expression against receiver `ePtr`.
    Fails (`none`) on any Use-After-Free (`rc(ePtr) = 0`), and logs every read event
    with the exact `rc(ePtr)` observed at that read. -/
def RhsExpr.evalHeap (h : Heap) (ePtr : Addr) : RhsExpr → Option (Val × List MemEvent)
  | .const v => some (v, [])
  | .field f =>
      match h.readField ePtr f with
      | some v => some (v, [.read ePtr f (h.rcOf ePtr)])
      | none   => none
  | .add e1 e2 =>
      match e1.evalHeap h ePtr, e2.evalHeap h ePtr with
      | some (v1, ev1), some (v2, ev2) => some (v1 + v2, ev1 ++ ev2)
      | _, _                           => none
  | .sub e1 e2 =>
      match e1.evalHeap h ePtr, e2.evalHeap h ePtr with
      | some (v1, ev1), some (v2, ev2) => some (v1 - v2, ev1 ++ ev2)
      | _, _                           => none
  | .mul e1 e2 =>
      match e1.evalHeap h ePtr, e2.evalHeap h ePtr with
      | some (v1, ev1), some (v2, ev2) => some (v1 * v2, ev1 ++ ev2)
      | _, _                           => none
  | .iteEq c1 c2 t f =>
      match c1.evalHeap h ePtr, c2.evalHeap h ePtr with
      | some (vc1, evc1), some (vc2, evc2) =>
          if vc1 == vc2 then
            match t.evalHeap h ePtr with
            | some (vt, evt) => some (vt, evc1 ++ evc2 ++ evt)
            | none           => none
          else
            match f.evalHeap h ePtr with
            | some (vf, evf) => some (vf, evc1 ++ evc2 ++ evf)
            | none           => none
      | _, _ => none

/-- **Lemma (Single RHS Evaluation Safety & Equivalence)**:
    If `ePtr` is live (`rc >= 1`) in `h`, evaluating any `RhsExpr` against `(h, ePtr)`
    always succeeds, yields the exact pure value `rhs.evalPure obj.fields`, and every
    read event in the trace observes `rc = obj.rc >= 1` (zero UAF). -/
theorem RhsExpr.evalHeap_live_sound (h : Heap) (ePtr : Addr) (obj : BoxObj)
    (hObj : h.objs ePtr = some obj) (hLive : 1 ≤ obj.rc) (rhs : RhsExpr) :
    ∃ evs, rhs.evalHeap h ePtr = some (rhs.evalPure obj.fields, evs) ∧
           TraceNoUAF evs ∧
           (∀ a f rc, MemEvent.read a f rc ∈ evs → a = ePtr ∧ rc = obj.rc ∧ 1 ≤ rc) := by
  induction rhs with
  | const v =>
      refine ⟨[], rfl, traceNoUAF_nil, ?_⟩
      intro a f rc hMem; cases hMem
  | field f =>
      have hRead : h.readField ePtr f = some (obj.fields f) := by
        simp [Heap.readField, hObj, hLive]
      have hRc : h.rcOf ePtr = obj.rc := by
        simp [Heap.rcOf, hObj]
      refine ⟨[.read ePtr f obj.rc], ?_, ?_, ?_⟩
      · simp [RhsExpr.evalHeap, hRead, hRc, RhsExpr.evalPure]
      · exact traceNoUAF_cons hLive traceNoUAF_nil
      · intro a f' rc hMem
        cases hMem with
        | head => exact ⟨rfl, rfl, hLive⟩
        | tail _ hT => cases hT
  | add e1 e2 ih1 ih2 =>
      rcases ih1 with ⟨ev1, hE1, hN1, hR1⟩
      rcases ih2 with ⟨ev2, hE2, hN2, hR2⟩
      refine ⟨ev1 ++ ev2, ?_, traceNoUAF_append hN1 hN2, ?_⟩
      · simp [RhsExpr.evalHeap, hE1, hE2, RhsExpr.evalPure]
      · intro a f rc hMem
        rcases List.mem_append.mp hMem with hL | hR
        · exact hR1 a f rc hL
        · exact hR2 a f rc hR
  | sub e1 e2 ih1 ih2 =>
      rcases ih1 with ⟨ev1, hE1, hN1, hR1⟩
      rcases ih2 with ⟨ev2, hE2, hN2, hR2⟩
      refine ⟨ev1 ++ ev2, ?_, traceNoUAF_append hN1 hN2, ?_⟩
      · simp [RhsExpr.evalHeap, hE1, hE2, RhsExpr.evalPure]
      · intro a f rc hMem
        rcases List.mem_append.mp hMem with hL | hR
        · exact hR1 a f rc hL
        · exact hR2 a f rc hR
  | mul e1 e2 ih1 ih2 =>
      rcases ih1 with ⟨ev1, hE1, hN1, hR1⟩
      rcases ih2 with ⟨ev2, hE2, hN2, hR2⟩
      refine ⟨ev1 ++ ev2, ?_, traceNoUAF_append hN1 hN2, ?_⟩
      · simp [RhsExpr.evalHeap, hE1, hE2, RhsExpr.evalPure]
      · intro a f rc hMem
        rcases List.mem_append.mp hMem with hL | hR
        · exact hR1 a f rc hL
        · exact hR2 a f rc hR
  | iteEq c1 c2 t f ihc1 ihc2 iht ihf =>
      rcases ihc1 with ⟨evc1, hC1, hNc1, hRc1⟩
      rcases ihc2 with ⟨evc2, hC2, hNc2, hRc2⟩
      by_cases hEq : (c1.evalPure obj.fields == c2.evalPure obj.fields) = true
      · rcases iht with ⟨evt, hT, hNt, hRt⟩
        refine ⟨evc1 ++ evc2 ++ evt, ?_, traceNoUAF_append (traceNoUAF_append hNc1 hNc2) hNt, ?_⟩
        · simp [RhsExpr.evalHeap, hC1, hC2, hEq, hT, RhsExpr.evalPure]
        · intro a fld rc hMem
          rcases List.mem_append.mp hMem with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hRc1 a fld rc h1
            · exact hRc2 a fld rc h2
          · exact hRt a fld rc h3
      · have hNe : (c1.evalPure obj.fields == c2.evalPure obj.fields) = false := by
          cases hB : (c1.evalPure obj.fields == c2.evalPure obj.fields)
          · rfl
          · exact absurd hB hEq
        rcases ihf with ⟨evf, hF, hNf, hRf⟩
        refine ⟨evc1 ++ evc2 ++ evf, ?_, traceNoUAF_append (traceNoUAF_append hNc1 hNc2) hNf, ?_⟩
        · simp [RhsExpr.evalHeap, hC1, hC2, hNe, hF, RhsExpr.evalPure]
        · intro a fld rc hMem
          rcases List.mem_append.mp hMem with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hRc1 a fld rc h1
            · exact hRc2 a fld rc h2
          · exact hRf a fld rc h3

/-- Phase 1 of the fixed multi-field `with` lowering:
    evaluate ALL RHS expressions against `(h, ePtr)` BEFORE any mutation or `rc_drop`. -/
def evalAllRhsHeap (h : Heap) (ePtr : Addr) :
    List FieldUpdate → Option (List (FieldId × Val) × List MemEvent)
  | [] => some ([], [])
  | (f, rhs) :: rest =>
      match rhs.evalHeap h ePtr, evalAllRhsHeap h ePtr rest with
      | some (v, ev1), some (vs, ev2) => some ((f, v) :: vs, ev1 ++ ev2)
      | _, _                          => none

/-- **Theorem (Phase 1 — Evaluate-All-RHS-First Guarantees Zero UAF & Exact Values)**:
    When all field RHS expressions are evaluated before mutating or dropping `e`,
    every read of `e` sees `rc(e) = obj.rc >= 1` and produces `evalAllRhsPure obj.fields upds`. -/
theorem evalAllRhsHeap_live_sound (h : Heap) (ePtr : Addr) (obj : BoxObj)
    (hObj : h.objs ePtr = some obj) (hLive : 1 ≤ obj.rc) (upds : List FieldUpdate) :
    ∃ evs, evalAllRhsHeap h ePtr upds = some (evalAllRhsPure obj.fields upds, evs) ∧
           TraceNoUAF evs ∧
           (∀ a f rc, MemEvent.read a f rc ∈ evs → a = ePtr ∧ rc = obj.rc ∧ 1 ≤ rc) := by
  induction upds with
  | nil =>
      refine ⟨[], rfl, traceNoUAF_nil, ?_⟩
      intro a f rc hMem; cases hMem
  | cons u rest ih =>
      rcases u with ⟨f, rhs⟩
      rcases RhsExpr.evalHeap_live_sound h ePtr obj hObj hLive rhs with ⟨ev1, hE1, hN1, hR1⟩
      rcases ih with ⟨ev2, hE2, hN2, hR2⟩
      refine ⟨ev1 ++ ev2, ?_, traceNoUAF_append hN1 hN2, ?_⟩
      · simp [evalAllRhsHeap, hE1, hE2, evalAllRhsPure]
      · intro a fld rc hMem
        rcases List.mem_append.mp hMem with hL | hR
        · exact hR1 a fld rc hL
        · exact hR2 a fld rc hR

/-- Phase 2 helper: write a sequence of already-evaluated `(field, val)` pairs
    into an owned unique box `dstPtr` (`rc(dstPtr) = 1`), recording every store event. -/
def applyWritesInPlace (h : Heap) (dstPtr : Addr) :
    List (FieldId × Val) → Option (Heap × List MemEvent)
  | [] => some (h, [])
  | (f, v) :: rest =>
      match h.writeField dstPtr f v with
      | some h1 =>
          match applyWritesInPlace h1 dstPtr rest with
          | some (h2, evs) => some (h2, .write dstPtr f v (h.rcOf dstPtr) :: evs)
          | none           => none
      | none => none

/-- **Lemma (In-Place Field Store Sequence Preserves `rc = 1`, `WellFormed`, & Exact Fields)**:
    Writing any list of `(field, val)` pairs into a box `dstPtr` with `rc = 1`
    succeeds with zero UAF (`rc = 1` at every single store through the final store),
    preserves `rc = 1`, leaves all other heap addresses unchanged, and produces
    exact `applyFieldVals origFields vals`. -/
theorem applyWritesInPlace_sound (h : Heap) (dstPtr : Addr) (obj : BoxObj)
    (hObj : h.objs dstPtr = some obj) (hUniq : obj.rc = 1) (vals : List (FieldId × Val)) :
    ∃ h' evs,
      applyWritesInPlace h dstPtr vals = some (h', evs) ∧
      TraceNoUAF evs ∧
      h'.nextAddr = h.nextAddr ∧
      h'.objs dstPtr = some { rc := 1, fields := applyFieldVals obj.fields vals } ∧
      (∀ a, a ≠ dstPtr → h'.objs a = h.objs a) ∧
      (∀ a f v rc, MemEvent.write a f v rc ∈ evs → a = dstPtr ∧ rc = 1) := by
  induction vals generalizing h obj with
  | nil =>
      refine ⟨h, [], rfl, traceNoUAF_nil, rfl, ?_, ?_, ?_⟩
      · simp [applyFieldVals, hObj, ← hUniq]
      · intro _ _; rfl
      · intro a f v rc hMem; cases hMem
  | cons p rest ih =>
      rcases p with ⟨f, v⟩
      let obj1 : BoxObj := { rc := 1, fields := fun k => if k == f then v else obj.fields k }
      let h1 : Heap := h.setObj dstPtr obj1
      have hWrite : h.writeField dstPtr f v = some h1 := by
        simp [Heap.writeField, hObj, hUniq, h1, obj1]
      have hRc : h.rcOf dstPtr = 1 := by
        simp [Heap.rcOf, hObj, hUniq]
      have hObj1 : h1.objs dstPtr = some obj1 := Heap.objs_setObj_eq h dstPtr obj1
      rcases ih h1 obj1 hObj1 rfl with ⟨h', evs', hApply, hNoUaf, hNext, hFinal, hOther, hWr⟩
      refine ⟨h', .write dstPtr f v 1 :: evs', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [applyWritesInPlace, hWrite, hApply, hRc]
      · exact traceNoUAF_cons (by simp [MemEvent.NoUAF, MemEvent.rcBefore]) hNoUaf
      · rw [hNext]; rfl
      · simpa [applyFieldVals, obj1] using hFinal
      · intro a hne
        rw [hOther a hne]
        exact Heap.objs_setObj_ne h dstPtr a obj1 hne
      · intro a fld val rc hMem
        cases hMem with
        | head => exact ⟨rfl, rfl⟩
        | tail _ hT => exact hWr a fld val rc hT

/-- Complete fixed operational lowering of `e with { f1 = rhs1(e), ..., fn = rhsn(e) }`
    when `e` is consumed (transferred to `own_p` with `eDeadAfter = true`) or kept live
    (`eDeadAfter = false`, causing `rc_pass` to emit `rc_dup(e)` before transfer).

    Steps:
    1. Evaluate ALL RHS expressions in `h` BEFORE any mutation or `rc_drop`.
    2. If `e` is still live after the `with` (`!eDeadAfter`), `rc_pass` emits `rc_dup(e)`
       because `own_p` is registered as an owning transfer.
    3. Ownership transfer `orig_p -> own_p`:
       - Fast path (`rc(own_p) = 1`): mutate `own_p` in-place across all fields (`known_unique`).
       - COW slow path (`rc(own_p) >= 2`): clone `own_p` into fresh `new_p` (`rc = 1`),
         drop the transferred ref on `own_p` (`rc` decreases by 1, staying `>= 1`),
         and mutate `new_p` in-place across all fields. -/
def execFixedMultiFieldWith (h : Heap) (ePtr : Addr) (upds : List FieldUpdate)
    (eDeadAfter : Bool) : Option (Heap × Addr × List MemEvent) :=
  match evalAllRhsHeap h ePtr upds with
  | none => none
  | some (vals, evsRhs) =>
      let stepDup : Option (Heap × List MemEvent) :=
        if eDeadAfter then
          some (h, [])
        else
          match h.rcDup ePtr with
          | some hDup => some (hDup, [.dup ePtr (h.rcOf ePtr)])
          | none      => none
      match stepDup with
      | none => none
      | some (h1, evsDup) =>
          let rc1 := h1.rcOf ePtr
          if rc1 == 1 then
            match applyWritesInPlace h1 ePtr vals with
            | some (h2, evsW) => some (h2, ePtr, evsRhs ++ evsDup ++ evsW)
            | none            => none
          else
            match h1.cloneBox ePtr with
            | none => none
            | some (hCloned, newPtr) =>
                match hCloned.rcDrop ePtr with
                | none => none
                | some hDropped =>
                    match applyWritesInPlace hDropped newPtr vals with
                    | some (h2, evsW) =>
                        some (h2, newPtr,
                              evsRhs ++ evsDup ++
                              [.clone ePtr newPtr rc1, .drop ePtr (hCloned.rcOf ePtr)] ++ evsW)
                    | none => none

/-- **Theorem (Fixed Multi-Field `with` — Unique Fast Path, `rc(e) = 1`, `eDeadAfter = true`)**:
    Evaluating all RHS expressions before mutating `e` on a unique dead receiver:
    - Succeeds with zero UAF (`rc >= 1` at every read and every store),
    - Reuses `ePtr` in-place (`outPtr = ePtr`, zero allocations: `h'.nextAddr = h.nextAddr`),
    - Preserves `rc(outPtr) = 1`,
    - Produces fields functionally identical to `refMultiFieldWith obj.fields upds`,
    - Leaves every other heap object untouched. -/
theorem execFixedMultiFieldWith_unique_dead_sound
    (h : Heap) (ePtr : Addr) (obj : BoxObj) (upds : List FieldUpdate)
    (hObj : h.objs ePtr = some obj) (hUniq : obj.rc = 1) :
    ∃ h' evs,
      execFixedMultiFieldWith h ePtr upds true = some (h', ePtr, evs) ∧
      TraceNoUAF evs ∧
      h'.nextAddr = h.nextAddr ∧
      h'.objs ePtr = some { rc := 1, fields := refMultiFieldWith obj.fields upds } ∧
      (∀ f, h'.readField ePtr f = some (refMultiFieldWith obj.fields upds f)) ∧
      (∀ a, a ≠ ePtr → h'.objs a = h.objs a) := by
  have hLive : 1 ≤ obj.rc := by omega
  rcases evalAllRhsHeap_live_sound h ePtr obj hObj hLive upds with ⟨evsRhs, hRhs, hNoUafRhs, _⟩
  have hRc1 : h.rcOf ePtr = 1 := by simp [Heap.rcOf, hObj, hUniq]
  rcases applyWritesInPlace_sound h ePtr obj hObj hUniq (evalAllRhsPure obj.fields upds)
    with ⟨h', evsW, hW, hNoUafW, hNext, hFinal, hOther, _⟩
  refine ⟨h', evsRhs ++ [] ++ evsW, ?_, ?_, hNext, hFinal, ?_, hOther⟩
  · simp [execFixedMultiFieldWith, hRhs, hRc1, hW]
  · exact traceNoUAF_append (traceNoUAF_append hNoUafRhs traceNoUAF_nil) hNoUafW
  · intro f
    simp [Heap.readField, hFinal, refMultiFieldWith]

/-- **Theorem (Fixed Multi-Field `with` — Shared COW Path, `rc(e) >= 2`, `eDeadAfter = true`)**:
    Evaluating all RHS expressions before cloning & dropping `e` on a shared dead receiver:
    - Succeeds with zero UAF (`rc >= 1` at every read, clone, drop, and store),
    - Allocates a fresh `newPtr = h.nextAddr ≠ ePtr` with `rc(newPtr) = 1`,
    - Produces fields on `newPtr` functionally identical to `refMultiFieldWith obj.fields upds`,
    - Preserves original `ePtr` live with `rc = obj.rc - 1 >= 1` and UNMODIFIED `obj.fields`,
    - Leaves every other heap object untouched. -/
theorem execFixedMultiFieldWith_shared_dead_sound
    (h : Heap) (hWF : h.WellFormed) (ePtr : Addr) (obj : BoxObj) (upds : List FieldUpdate)
    (hObj : h.objs ePtr = some obj) (hShared : 2 ≤ obj.rc) :
    ∃ h' evs,
      execFixedMultiFieldWith h ePtr upds true = some (h', h.nextAddr, evs) ∧
      TraceNoUAF evs ∧
      h.nextAddr ≠ ePtr ∧
      h'.objs h.nextAddr = some { rc := 1, fields := refMultiFieldWith obj.fields upds } ∧
      (∀ f, h'.readField h.nextAddr f = some (refMultiFieldWith obj.fields upds f)) ∧
      h'.objs ePtr = some { rc := obj.rc - 1, fields := obj.fields } ∧
      1 ≤ h'.rcOf ePtr ∧
      (∀ a, a ≠ ePtr → a ≠ h.nextAddr → h'.objs a = h.objs a) := by
  have hLive : 1 ≤ obj.rc := by omega
  have hLt : ePtr < h.nextAddr := Heap.alloc_lt_nextAddr h hWF ePtr obj hObj
  have hNe : h.nextAddr ≠ ePtr := Nat.ne_of_gt hLt
  have hNeSymm : ePtr ≠ h.nextAddr := Nat.ne_of_lt hLt
  rcases evalAllRhsHeap_live_sound h ePtr obj hObj hLive upds with ⟨evsRhs, hRhs, hNoUafRhs, _⟩
  have hRc : h.rcOf ePtr = obj.rc := by simp [Heap.rcOf, hObj]
  have hRcNot1 : (h.rcOf ePtr == 1) = false := by
    rw [hRc]
    exact beq_false_of_ne (by omega)
  let hCloned : Heap := {
    objs := fun x => if x == h.nextAddr then some { rc := 1, fields := obj.fields } else h.objs x
    nextAddr := h.nextAddr + 1
  }
  have hClone : h.cloneBox ePtr = some (hCloned, h.nextAddr) := by
    simp [Heap.cloneBox, hObj, hLive, hCloned]
  have hClonedE : hCloned.objs ePtr = some obj := by
    have hb : (ePtr == h.nextAddr) = false := beq_false_of_ne hNeSymm
    simp [hCloned, hb, hObj]
  have hClonedNew : hCloned.objs h.nextAddr = some { rc := 1, fields := obj.fields } := by
    simp [hCloned]
  have hClonedRcE : hCloned.rcOf ePtr = obj.rc := by
    simp [Heap.rcOf, hClonedE]
  let hDropped : Heap := hCloned.setObj ePtr { rc := obj.rc - 1, fields := obj.fields }
  have hDrop : hCloned.rcDrop ePtr = some hDropped := by
    simp [Heap.rcDrop, hClonedE, hLive, hDropped]
  have hDroppedNew : hDropped.objs h.nextAddr = some { rc := 1, fields := obj.fields } := by
    rw [Heap.objs_setObj_ne hCloned ePtr h.nextAddr _ hNe]
    exact hClonedNew
  have hDroppedE : hDropped.objs ePtr = some { rc := obj.rc - 1, fields := obj.fields } :=
    Heap.objs_setObj_eq hCloned ePtr _
  rcases applyWritesInPlace_sound hDropped h.nextAddr { rc := 1, fields := obj.fields }
    hDroppedNew rfl (evalAllRhsPure obj.fields upds)
    with ⟨h', evsW, hW, hNoUafW, _, hFinalNew, hOtherW, _⟩
  have hFinalE : h'.objs ePtr = some { rc := obj.rc - 1, fields := obj.fields } := by
    rw [hOtherW ePtr hNeSymm]
    exact hDroppedE
  refine ⟨h',
    evsRhs ++ [] ++ [.clone ePtr h.nextAddr (h.rcOf ePtr), .drop ePtr (hCloned.rcOf ePtr)] ++ evsW,
    ?_, ?_, hNe, hFinalNew, ?_, hFinalE, ?_, ?_⟩
  · simp [execFixedMultiFieldWith, hRhs, hRcNot1, hClone, hDrop, hW]
  · refine traceNoUAF_append (traceNoUAF_append (traceNoUAF_append hNoUafRhs traceNoUAF_nil) ?_) hNoUafW
    refine traceNoUAF_cons ?_ (traceNoUAF_cons ?_ traceNoUAF_nil)
    · simp [MemEvent.NoUAF, MemEvent.rcBefore, hRc]; omega
    · simp [MemEvent.NoUAF, MemEvent.rcBefore, hClonedRcE]; omega
  · intro f
    simp [Heap.readField, hFinalNew, refMultiFieldWith]
  · simp [Heap.rcOf, hFinalE]; omega
  · intro a haE haN
    rw [hOtherW a haN]
    rw [Heap.objs_setObj_ne hCloned ePtr a _ haE]
    have hb : (a == h.nextAddr) = false := beq_false_of_ne haN
    simp [hCloned, hb]

/-- **Theorem (Fixed Multi-Field `with` — Live-After Receiver, `eDeadAfter = false`, ANY `rc >= 1`)**:
    When `e` is still live after the `with` expression, owning-transfer registration (`own_p`)
    causes `rc_pass` to emit `rc_dup(e)` (raising `rc(e)` to `obj.rc + 1 >= 2`), forcing
    the COW slow path. Result:
    - Zero UAF across all reads, dup, clone, drop, and writes,
    - Fresh `newPtr = h.nextAddr ≠ ePtr` with `rc = 1` and exact `refMultiFieldWith` fields,
    - Original `ePtr` preserved intact with its EXACT original `rc = obj.rc >= 1` and `obj.fields`! -/
theorem execFixedMultiFieldWith_live_after_sound
    (h : Heap) (hWF : h.WellFormed) (ePtr : Addr) (obj : BoxObj) (upds : List FieldUpdate)
    (hObj : h.objs ePtr = some obj) (hLive : 1 ≤ obj.rc) :
    ∃ h' evs,
      execFixedMultiFieldWith h ePtr upds false = some (h', h.nextAddr, evs) ∧
      TraceNoUAF evs ∧
      h.nextAddr ≠ ePtr ∧
      h'.objs h.nextAddr = some { rc := 1, fields := refMultiFieldWith obj.fields upds } ∧
      (∀ f, h'.readField h.nextAddr f = some (refMultiFieldWith obj.fields upds f)) ∧
      h'.objs ePtr = some obj ∧
      (∀ a, a ≠ ePtr → a ≠ h.nextAddr → h'.objs a = h.objs a) := by
  have hLt : ePtr < h.nextAddr := Heap.alloc_lt_nextAddr h hWF ePtr obj hObj
  have hNe : h.nextAddr ≠ ePtr := Nat.ne_of_gt hLt
  have hNeSymm : ePtr ≠ h.nextAddr := Nat.ne_of_lt hLt
  rcases evalAllRhsHeap_live_sound h ePtr obj hObj hLive upds with ⟨evsRhs, hRhs, hNoUafRhs, _⟩
  let objDup : BoxObj := { rc := obj.rc + 1, fields := obj.fields }
  let hDup : Heap := h.setObj ePtr objDup
  have hDupStep : h.rcDup ePtr = some hDup := by
    simp [Heap.rcDup, hObj, hLive, hDup, objDup]
  have hDupObj : hDup.objs ePtr = some objDup := Heap.objs_setObj_eq h ePtr objDup
  have hDupRc : hDup.rcOf ePtr = obj.rc + 1 := Heap.rcOf_setObj_eq h ePtr objDup
  have hDupRcNot1 : (hDup.rcOf ePtr == 1) = false := by
    rw [hDupRc]
    exact beq_false_of_ne (by omega)
  have hDupNext : hDup.nextAddr = h.nextAddr := rfl
  let hCloned : Heap := {
    objs := fun x => if x == h.nextAddr then some { rc := 1, fields := obj.fields } else hDup.objs x
    nextAddr := h.nextAddr + 1
  }
  have hDupLive : 1 ≤ objDup.rc := by simp [objDup]
  have hClone : hDup.cloneBox ePtr = some (hCloned, h.nextAddr) := by
    simp [Heap.cloneBox, hDupObj, hDupLive, hCloned, hDupNext, objDup]
  have hClonedE : hCloned.objs ePtr = some objDup := by
    have hb : (ePtr == h.nextAddr) = false := beq_false_of_ne hNeSymm
    simp [hCloned, hb, hDupObj]
  have hClonedNew : hCloned.objs h.nextAddr = some { rc := 1, fields := obj.fields } := by
    simp [hCloned]
  have hClonedRcE : hCloned.rcOf ePtr = obj.rc + 1 := by
    simp [Heap.rcOf, hClonedE, objDup]
  let hDropped : Heap := hCloned.setObj ePtr obj
  have hDrop : hCloned.rcDrop ePtr = some hDropped := by
    have hSub : obj.rc + 1 - 1 = obj.rc := by omega
    simp [Heap.rcDrop, hClonedE, hDupLive, hDropped, objDup, hSub]
  have hDroppedNew : hDropped.objs h.nextAddr = some { rc := 1, fields := obj.fields } := by
    rw [Heap.objs_setObj_ne hCloned ePtr h.nextAddr _ hNe]
    exact hClonedNew
  have hDroppedE : hDropped.objs ePtr = some obj := Heap.objs_setObj_eq hCloned ePtr obj
  rcases applyWritesInPlace_sound hDropped h.nextAddr { rc := 1, fields := obj.fields }
    hDroppedNew rfl (evalAllRhsPure obj.fields upds)
    with ⟨h', evsW, hW, hNoUafW, _, hFinalNew, hOtherW, _⟩
  have hFinalE : h'.objs ePtr = some obj := by
    rw [hOtherW ePtr hNeSymm]
    exact hDroppedE
  have hRcOrig : h.rcOf ePtr = obj.rc := by simp [Heap.rcOf, hObj]
  refine ⟨h',
    evsRhs ++ [.dup ePtr (h.rcOf ePtr)] ++
      [.clone ePtr h.nextAddr (hDup.rcOf ePtr), .drop ePtr (hCloned.rcOf ePtr)] ++ evsW,
    ?_, ?_, hNe, hFinalNew, ?_, hFinalE, ?_⟩
  · simp [execFixedMultiFieldWith, hRhs, hDupStep, hDupRcNot1, hClone, hDrop, hW]
  · refine traceNoUAF_append
      (traceNoUAF_append
        (traceNoUAF_append hNoUafRhs
          (traceNoUAF_cons (by simp [MemEvent.NoUAF, MemEvent.rcBefore, hRcOrig, hLive]) traceNoUAF_nil))
        ?_)
      hNoUafW
    refine traceNoUAF_cons ?_ (traceNoUAF_cons ?_ traceNoUAF_nil)
    · simp [MemEvent.NoUAF, MemEvent.rcBefore, hDupRc]
    · simp [MemEvent.NoUAF, MemEvent.rcBefore, hClonedRcE]
  · intro f
    simp [Heap.readField, hFinalNew, refMultiFieldWith]
  · intro a haE haN
    rw [hOtherW a haN]
    rw [Heap.objs_setObj_ne hCloned ePtr a _ haE]
    have hb : (a == h.nextAddr) = false := beq_false_of_ne haN
    simp [hCloned, hb]
    exact Heap.objs_setObj_ne h ePtr a objDup haE

/-! ============================================================================
    Part 4: Perceus `rc_pass` Owning-Transfer Registration (`own_p`)
    ============================================================================ -/

/-- Models `rc_pass.zed` / `rc_pass_emit.zed` ownership classification for the
    `emit_box_set_fast_scalar` `IR_JMP -> own_p` transfer edge.
    - `ownRegistered = true`: `orig_p ∈ own_set` (fixed `rc_pass.zed`).
    - `ownRegistered = false`: `orig_p ∉ own_set` (buggy pre-P0-2 `rc_pass.zed`,
      which treated `orig_p` as borrowed on the `own_p` phi edge). -/
structure RcTransferPolicy where
  ownRegistered : Bool
  origLiveAfter : Bool
  deriving DecidableEq, Repr

/-- Perceus RC action emitted around the `j_own: jmp own_blk(own_p := orig_p)` edge:
    - `emitDupBefore`: `emit_owned_dups` emits `rc_dup(orig_p)` iff `ownRegistered && origLiveAfter`.
    - `emitDropAfterTransfer`: `emit_dead_borrowed_drops` emits `rc_drop(orig_p)` iff
      `!ownRegistered && !origLiveAfter`. -/
def RcTransferPolicy.emitDupBefore (p : RcTransferPolicy) : Bool :=
  p.ownRegistered && p.origLiveAfter

def RcTransferPolicy.emitDropAfterTransfer (p : RcTransferPolicy) : Bool :=
  (!p.ownRegistered) && (!p.origLiveAfter)

/-- Executes the `emit_box_set_fast_scalar` diamond + remaining `k - 1` field stores
    under a given `RcTransferPolicy` (`ownRegistered`, `origLiveAfter`), modeling
    the exact order of:
    1. Optional `rc_dup(orig_p)` before transfer (from `emit_owned_dups`),
    2. First field store via `own_p` (fast path if `rc = 1`, COW clone+drop if `rc >= 2`),
    3. Optional premature `rc_drop(orig_p)` (from `emit_dead_borrowed_drops` when unregistered!),
    4. Remaining field stores `restVals` through the final field store on `out_p`. -/
def execBoxSetDiamondWithPolicy (h : Heap) (origPtr : Addr)
    (firstVal : FieldId × Val) (restVals : List (FieldId × Val))
    (pol : RcTransferPolicy) : Option (Heap × Addr × List MemEvent) :=
  let s1 : Option (Heap × List MemEvent) :=
    if pol.emitDupBefore then
      match h.rcDup origPtr with
      | some h1 => some (h1, [.dup origPtr (h.rcOf origPtr)])
      | none    => none
    else
      some (h, [])
  match s1 with
  | none => none
  | some (h1, ev1) =>
      let s2 : Option (Heap × Addr × List MemEvent) :=
        if h1.rcOf origPtr == 1 then
          match h1.writeField origPtr firstVal.1 firstVal.2 with
          | some h2 => some (h2, origPtr, [.write origPtr firstVal.1 firstVal.2 1])
          | none    => none
        else
          match h1.cloneBox origPtr with
          | none => none
          | some (hC, newP) =>
              match hC.rcDrop origPtr with
              | none => none
              | some hD =>
                  match hD.writeField newP firstVal.1 firstVal.2 with
                  | some h2 =>
                      some (h2, newP,
                            [.clone origPtr newP (h1.rcOf origPtr),
                             .drop origPtr (hC.rcOf origPtr),
                             .write newP firstVal.1 firstVal.2 1])
                  | none => none
      match s2 with
      | none => none
      | some (h2, outPtr, ev2) =>
          let s3 : Option (Heap × List MemEvent) :=
            if pol.emitDropAfterTransfer then
              match h2.rcDrop origPtr with
              | some h3 => some (h3, [.drop origPtr (h2.rcOf origPtr)])
              | none    => none
            else
              some (h2, [])
          match s3 with
          | none => none
          | some (h3, ev3) =>
              match applyWritesInPlace h3 outPtr restVals with
              | some (h4, ev4) => some (h4, outPtr, ev1 ++ ev2 ++ ev3 ++ ev4)
              | none           => none

/-- **Theorem (Owning-Transfer Registration Prevents Premature `rc_drop`)**:
    When `own_p` IS registered as an owning transfer (`pol.ownRegistered = true`),
    `emitDropAfterTransfer` is ALWAYS `false`, regardless of whether `orig_p` is live
    after the transfer or dead after the transfer. -/
theorem own_p_registered_never_drops (origLiveAfter : Bool) :
    (RcTransferPolicy.mk true origLiveAfter).emitDropAfterTransfer = false := by
  cases origLiveAfter <;> rfl

/-- **Theorem (Registered `own_p` Preserves `rc(out_p) = 1 >= 1` Through the Final Field Store)**:
    For ANY live receiver `origPtr` (`rc >= 1`), ANY `origLiveAfter : Bool`, and ANY
    non-empty sequence of field updates `firstVal :: restVals`, registering `own_p` as an
    owning transfer (`pol.ownRegistered = true`) guarantees:
    1. No premature `rc_drop(orig_p)` occurs before the final field store,
    2. Every single store (from `firstVal` through the final element of `restVals`) observes
       `rc(outPtr) = 1 >= 1` (zero UAF),
    3. The final heap has `rc(outPtr) = 1` and exact `applyFieldVals obj.fields (firstVal :: restVals)`. -/
theorem own_p_registered_safe_through_final_store
    (h : Heap) (hWF : h.WellFormed) (origPtr : Addr) (obj : BoxObj)
    (firstVal : FieldId × Val) (restVals : List (FieldId × Val))
    (origLiveAfter : Bool)
    (hObj : h.objs origPtr = some obj) (hLive : 1 ≤ obj.rc) :
    ∃ h' outPtr evs,
      execBoxSetDiamondWithPolicy h origPtr firstVal restVals ⟨true, origLiveAfter⟩ =
        some (h', outPtr, evs) ∧
      TraceNoUAF evs ∧
      h'.objs outPtr = some { rc := 1, fields := applyFieldVals obj.fields (firstVal :: restVals) } ∧
      (∀ a f v rc, MemEvent.write a f v rc ∈ evs → a = outPtr ∧ rc = 1) := by
  rcases firstVal with ⟨f1, v1⟩
  cases origLiveAfter with
  | false =>
      by_cases hRc1 : obj.rc = 1
      · have hRcOf : h.rcOf origPtr = 1 := by simp [Heap.rcOf, hObj, hRc1]
        let obj1 : BoxObj := { rc := 1, fields := fun k => if k == f1 then v1 else obj.fields k }
        let h2 : Heap := h.setObj origPtr obj1
        have hW1 : h.writeField origPtr f1 v1 = some h2 := by
          simp [Heap.writeField, hObj, hRc1, h2, obj1]
        have hObj2 : h2.objs origPtr = some obj1 := Heap.objs_setObj_eq h origPtr obj1
        rcases applyWritesInPlace_sound h2 origPtr obj1 hObj2 rfl restVals
          with ⟨h', ev4, hRest, hNoUaf4, _, hFinal, _, hWr4⟩
        refine ⟨h', origPtr, [] ++ [.write origPtr f1 v1 1] ++ [] ++ ev4, ?_, ?_, ?_, ?_⟩
        · simp [execBoxSetDiamondWithPolicy, RcTransferPolicy.emitDupBefore,
                RcTransferPolicy.emitDropAfterTransfer, hRcOf, hW1, hRest]
        · exact traceNoUAF_append
            (traceNoUAF_append
              (traceNoUAF_append traceNoUAF_nil
                (traceNoUAF_cons (by simp [MemEvent.NoUAF, MemEvent.rcBefore]) traceNoUAF_nil))
              traceNoUAF_nil)
            hNoUaf4
        · simpa [applyFieldVals, obj1] using hFinal
        · intro a f v rc hMem
          simp only [List.nil_append, List.append_nil, List.cons_append] at hMem
          cases hMem with
          | head => exact ⟨rfl, rfl⟩
          | tail _ hIn4 => exact hWr4 a f v rc hIn4
      · have hShared : 2 ≤ obj.rc := by omega
        have hLt : origPtr < h.nextAddr := Heap.alloc_lt_nextAddr h hWF origPtr obj hObj
        have hNe : h.nextAddr ≠ origPtr := Nat.ne_of_gt hLt
        have hNeSymm : origPtr ≠ h.nextAddr := Nat.ne_of_lt hLt
        have hRcOf : h.rcOf origPtr = obj.rc := by simp [Heap.rcOf, hObj]
        have hRcNot1 : (h.rcOf origPtr == 1) = false := by
          rw [hRcOf]; exact beq_false_of_ne (by omega)
        let hC : Heap := {
          objs := fun x => if x == h.nextAddr then some { rc := 1, fields := obj.fields } else h.objs x
          nextAddr := h.nextAddr + 1
        }
        have hClone : h.cloneBox origPtr = some (hC, h.nextAddr) := by
          simp [Heap.cloneBox, hObj, hLive, hC]
        have hCE : hC.objs origPtr = some obj := by
          have hb : (origPtr == h.nextAddr) = false := beq_false_of_ne hNeSymm
          simp [hC, hb, hObj]
        have hCNew : hC.objs h.nextAddr = some { rc := 1, fields := obj.fields } := by
          simp [hC]
        have hCRcE : hC.rcOf origPtr = obj.rc := by simp [Heap.rcOf, hCE]
        let hD : Heap := hC.setObj origPtr { rc := obj.rc - 1, fields := obj.fields }
        have hDrop : hC.rcDrop origPtr = some hD := by
          simp [Heap.rcDrop, hCE, hLive, hD]
        have hDNew : hD.objs h.nextAddr = some { rc := 1, fields := obj.fields } := by
          rw [Heap.objs_setObj_ne hC origPtr h.nextAddr _ hNe]; exact hCNew
        let obj1 : BoxObj := { rc := 1, fields := fun k => if k == f1 then v1 else obj.fields k }
        let h2 : Heap := hD.setObj h.nextAddr obj1
        have hW1 : hD.writeField h.nextAddr f1 v1 = some h2 := by
          simp [Heap.writeField, hDNew, h2, obj1]
        have hObj2 : h2.objs h.nextAddr = some obj1 := Heap.objs_setObj_eq hD h.nextAddr obj1
        rcases applyWritesInPlace_sound h2 h.nextAddr obj1 hObj2 rfl restVals
          with ⟨h', ev4, hRest, hNoUaf4, _, hFinal, _, hWr4⟩
        refine ⟨h', h.nextAddr,
          [] ++ [.clone origPtr h.nextAddr (h.rcOf origPtr),
                 .drop origPtr (hC.rcOf origPtr),
                 .write h.nextAddr f1 v1 1] ++ [] ++ ev4,
          ?_, ?_, ?_, ?_⟩
        · simp [execBoxSetDiamondWithPolicy, RcTransferPolicy.emitDupBefore,
                RcTransferPolicy.emitDropAfterTransfer, hRcNot1, hClone, hDrop, hW1, hRest]
        · refine traceNoUAF_append (traceNoUAF_append (traceNoUAF_append traceNoUAF_nil ?_) traceNoUAF_nil) hNoUaf4
          refine traceNoUAF_cons ?_ (traceNoUAF_cons ?_ (traceNoUAF_cons ?_ traceNoUAF_nil))
          · simp [MemEvent.NoUAF, MemEvent.rcBefore, hRcOf]; omega
          · simp [MemEvent.NoUAF, MemEvent.rcBefore, hCRcE]; omega
          · simp [MemEvent.NoUAF, MemEvent.rcBefore]
        · simpa [applyFieldVals, obj1] using hFinal
        · intro a f v rc hMem
          simp only [List.nil_append, List.append_nil, List.cons_append] at hMem
          cases hMem with
          | tail _ hM1 =>
              cases hM1 with
              | tail _ hM2 =>
                  cases hM2 with
                  | head => exact ⟨rfl, rfl⟩
                  | tail _ hIn4 => exact hWr4 a f v rc hIn4
  | true =>
      have hLt : origPtr < h.nextAddr := Heap.alloc_lt_nextAddr h hWF origPtr obj hObj
      have hNe : h.nextAddr ≠ origPtr := Nat.ne_of_gt hLt
      have hNeSymm : origPtr ≠ h.nextAddr := Nat.ne_of_lt hLt
      have hRcOrig : h.rcOf origPtr = obj.rc := by simp [Heap.rcOf, hObj]
      let objDup : BoxObj := { rc := obj.rc + 1, fields := obj.fields }
      let h1 : Heap := h.setObj origPtr objDup
      have hDupStep : h.rcDup origPtr = some h1 := by
        simp [Heap.rcDup, hObj, hLive, h1, objDup]
      have h1Obj : h1.objs origPtr = some objDup := Heap.objs_setObj_eq h origPtr objDup
      have h1Rc : h1.rcOf origPtr = obj.rc + 1 := Heap.rcOf_setObj_eq h origPtr objDup
      have h1RcNot1 : (h1.rcOf origPtr == 1) = false := by
        rw [h1Rc]; exact beq_false_of_ne (by omega)
      have h1Live : 1 ≤ objDup.rc := by simp [objDup]
      let hC : Heap := {
        objs := fun x => if x == h.nextAddr then some { rc := 1, fields := obj.fields } else h1.objs x
        nextAddr := h.nextAddr + 1
      }
      have hClone : h1.cloneBox origPtr = some (hC, h.nextAddr) := by
        simp [Heap.cloneBox, h1Live, hC, h1, Heap.setObj, objDup]
      have hCE : hC.objs origPtr = some objDup := by
        have hb : (origPtr == h.nextAddr) = false := beq_false_of_ne hNeSymm
        simp [hC, hb, h1Obj]
      have hCNew : hC.objs h.nextAddr = some { rc := 1, fields := obj.fields } := by
        simp [hC]
      have hCRcE : hC.rcOf origPtr = obj.rc + 1 := by simp [Heap.rcOf, hCE, objDup]
      let hD : Heap := hC.setObj origPtr obj
      have hDrop : hC.rcDrop origPtr = some hD := by
        have hSub : obj.rc + 1 - 1 = obj.rc := by omega
        simp [Heap.rcDrop, hCE, h1Live, hD, objDup, hSub]
      have hDNew : hD.objs h.nextAddr = some { rc := 1, fields := obj.fields } := by
        rw [Heap.objs_setObj_ne hC origPtr h.nextAddr _ hNe]; exact hCNew
      let obj1 : BoxObj := { rc := 1, fields := fun k => if k == f1 then v1 else obj.fields k }
      let h2 : Heap := hD.setObj h.nextAddr obj1
      have hW1 : hD.writeField h.nextAddr f1 v1 = some h2 := by
        simp [Heap.writeField, hDNew, h2, obj1]
      have hObj2 : h2.objs h.nextAddr = some obj1 := Heap.objs_setObj_eq hD h.nextAddr obj1
      rcases applyWritesInPlace_sound h2 h.nextAddr obj1 hObj2 rfl restVals
        with ⟨h', ev4, hRest, hNoUaf4, _, hFinal, _, hWr4⟩
      refine ⟨h', h.nextAddr,
        [.dup origPtr (h.rcOf origPtr)] ++
          [.clone origPtr h.nextAddr (h1.rcOf origPtr),
           .drop origPtr (hC.rcOf origPtr),
           .write h.nextAddr f1 v1 1] ++ [] ++ ev4,
        ?_, ?_, ?_, ?_⟩
      · simp [execBoxSetDiamondWithPolicy, RcTransferPolicy.emitDupBefore,
              RcTransferPolicy.emitDropAfterTransfer, hDupStep, h1RcNot1, hClone, hDrop, hW1, hRest]
      · refine traceNoUAF_append
          (traceNoUAF_append
            (traceNoUAF_append
              (traceNoUAF_cons (by simp [MemEvent.NoUAF, MemEvent.rcBefore, hRcOrig, hLive]) traceNoUAF_nil)
              ?_)
            traceNoUAF_nil)
          hNoUaf4
        refine traceNoUAF_cons ?_ (traceNoUAF_cons ?_ (traceNoUAF_cons ?_ traceNoUAF_nil))
        · simp [MemEvent.NoUAF, MemEvent.rcBefore, h1Rc]
        · simp [MemEvent.NoUAF, MemEvent.rcBefore, hCRcE]
        · simp [MemEvent.NoUAF, MemEvent.rcBefore]
      · simpa [applyFieldVals, obj1] using hFinal
      · intro a f v rc hMem
        simp only [List.append_nil, List.cons_append, List.nil_append] at hMem
        cases hMem with
        | tail _ hM1 =>
            cases hM1 with
            | tail _ hM2 =>
                cases hM2 with
                | tail _ hM3 =>
                    cases hM3 with
                    | head => exact ⟨rfl, rfl⟩
                    | tail _ hIn4 => exact hWr4 a f v rc hIn4

/-! ============================================================================
    Part 5: Constructive Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Models the BUGGY pre-P0-2 interleaved lowering of `e with { f1 = rhs1(e), f2 = rhs2(e) }`
    with unregistered `own_p` (exact match to `comp_lzma_range_bt4` `rc_shift` UAF):
    1. Evaluate `rhs1(e)` -> `v1`.
    2. Mutate `e.f1 := v1` in-place (returning `out_p = e`, leaving `rc(e) = 1` without transfer).
    3. Evaluate `rhs2(e)` -> `v2` (last use of `e` in `rc_pass.zed`).
    4. `rc_pass.zed` emits `rc_drop(e)` (`rc: 1 -> 0`, freeing `e` = `out_p`!).
    5. Attempt to store `v2` to `out_p.f2` -> returns `none` (LIVE USE-AFTER-FREE!). -/
def execBuggyInterleavedUnregistered (h : Heap) (ePtr : Addr)
    (f1 : FieldId) (rhs1 : RhsExpr) (f2 : FieldId) (rhs2 : RhsExpr) : Option Heap :=
  match rhs1.evalHeap h ePtr with
  | none => none
  | some (v1, _) =>
      match h.writeField ePtr f1 v1 with
      | none => none
      | some h1 =>
          match rhs2.evalHeap h1 ePtr with
          | none => none
          | some (v2, _) =>
              match h1.rcDrop ePtr with
              | none => none
              | some hFreed =>
                  hFreed.writeField ePtr f2 v2

/-- Models interleaved evaluation WITHOUT UAF (e.g., if `own_p` were registered so no
    premature drop occurs, but `rhs2(e)` is still evaluated AFTER mutating `e.f1 := v1`). -/
def execBuggyInterleavedNoDrop (h : Heap) (ePtr : Addr)
    (f1 : FieldId) (rhs1 : RhsExpr) (f2 : FieldId) (rhs2 : RhsExpr) : Option Heap :=
  match rhs1.evalHeap h ePtr with
  | none => none
  | some (v1, _) =>
      match h.writeField ePtr f1 v1 with
      | none => none
      | some h1 =>
          match rhs2.evalHeap h1 ePtr with
          | none => none
          | some (v2, _) =>
              h1.writeField ePtr f2 v2

/-- **Negative Control 1 (P0-2 `rc_shift` Interleaved Lowering + Unregistered `own_p` = Live UAF)**:
    On `e with { lo = nl, meta = e.meta + 256 }` with `rc(e) = 1`, the buggy interleaved
    lowering with unregistered `own_p` ALWAYS fails with UAF (`none`) on the second field store,
    because `rc_drop(e)` after reading `e.meta` drops `rc(e)` from `1` to `0`! -/
theorem neg_ctrl_1_p0_2_rc_shift_interleaved_uaf
    (h : Heap) (ePtr : Addr) (obj : BoxObj) (nl : Val)
    (hObj : h.objs ePtr = some obj) (hUniq : obj.rc = 1) :
    execBuggyInterleavedUnregistered h ePtr 0 (.const nl) 2 (.add (.field 2) (.const 256)) = none := by
  let obj1 : BoxObj := { rc := 1, fields := fun k => if k == 0 then nl else obj.fields k }
  let h1 : Heap := h.setObj ePtr obj1
  have hW1 : h.writeField ePtr 0 nl = some h1 := by
    simp [Heap.writeField, hObj, hUniq, h1, obj1]
  have h1Obj : h1.objs ePtr = some obj1 := Heap.objs_setObj_eq h ePtr obj1
  have h1Read : h1.readField ePtr 2 = some (obj1.fields 2) := by
    simp [Heap.readField, h1Obj, obj1]
  let objFreed : BoxObj := { rc := 0, fields := obj1.fields }
  let hFreed : Heap := h1.setObj ePtr objFreed
  have hDrop : h1.rcDrop ePtr = some hFreed := by
    simp [Heap.rcDrop, h1Obj, hFreed, objFreed, obj1]
  have hFreedObj : hFreed.objs ePtr = some objFreed := Heap.objs_setObj_eq h1 ePtr objFreed
  have hUaf : hFreed.writeField ePtr 2 (obj1.fields 2 + 256) = none := by
    simp [Heap.writeField, hFreedObj, objFreed]
  simp [execBuggyInterleavedUnregistered, RhsExpr.evalHeap, hW1, h1Read, hDrop, hUaf]

/-- **Negative Control 2 (Interleaved Lowering Violates Functional Equivalence on `e with { a = x, b = e.a }`)**:
    Even with NO premature `rc_drop`, evaluating `rhs2(e) = e.a` AFTER mutating `e.a := x`
    produces `b = x` instead of `b = orig_a`, violating `refTwoFieldWith` whenever `x ≠ orig_a`! -/
theorem neg_ctrl_2_interleaved_eval_breaks_equiv
    (h : Heap) (ePtr : Addr) (obj : BoxObj) (x : Val)
    (hObj : h.objs ePtr = some obj) (hUniq : obj.rc = 1) (hDiff : x ≠ obj.fields 0) :
    ∃ hBad,
      execBuggyInterleavedNoDrop h ePtr 0 (.const x) 1 (.field 0) = some hBad ∧
      hBad.readField ePtr 1 = some x ∧
      hBad.readField ePtr 1 ≠ some (refTwoFieldWith obj.fields 0 (.const x) 1 (.field 0) 1) := by
  let obj1 : BoxObj := { rc := 1, fields := fun k => if k == 0 then x else obj.fields k }
  let h1 : Heap := h.setObj ePtr obj1
  have hW1 : h.writeField ePtr 0 x = some h1 := by
    simp [Heap.writeField, hObj, hUniq, h1, obj1]
  have h1Obj : h1.objs ePtr = some obj1 := Heap.objs_setObj_eq h ePtr obj1
  have h1Read : h1.readField ePtr 0 = some x := by
    simp [Heap.readField, h1Obj, obj1]
  let obj2 : BoxObj := { rc := 1, fields := fun k => if k == 1 then x else obj1.fields k }
  let h2 : Heap := h1.setObj ePtr obj2
  have hW2 : h1.writeField ePtr 1 x = some h2 := by
    simp [Heap.writeField, h1Obj, h2, obj2, obj1]
  have h2Obj : h2.objs ePtr = some obj2 := Heap.objs_setObj_eq h1 ePtr obj2
  have h2Read1 : h2.readField ePtr 1 = some x := by
    simp [Heap.readField, h2Obj, obj2]
  have hRef1 : refTwoFieldWith obj.fields 0 (.const x) 1 (.field 0) 1 = obj.fields 0 := by
    simp [refTwoFieldWith, refMultiFieldWith, evalAllRhsPure, applyFieldVals, RhsExpr.evalPure]
  refine ⟨h2, ?_, h2Read1, ?_⟩
  · simp [execBuggyInterleavedNoDrop, RhsExpr.evalHeap, hW1, h1Read, hW2]
  · rw [h2Read1, hRef1]
    intro hEq
    injection hEq with hVal
    exact hDiff hVal

/-- **Negative Control 3 (Unregistered `own_p` Causes Premature `rc_drop` UAF Before Final Store)**:
    Even when all RHS values are pre-evaluated, if `own_p` is NOT registered as an owning
    transfer (`pol = ⟨false, false⟩`), `emit_dead_borrowed_drops` drops unique `orig_p` (`rc: 1 -> 0`)
    right after the first store, so the final field store `f2 := v2` fails with UAF (`none`)! -/
theorem neg_ctrl_3_unregistered_own_p_premature_drop_uaf
    (h : Heap) (origPtr : Addr) (obj : BoxObj) (f1 f2 : FieldId) (v1 v2 : Val)
    (hObj : h.objs origPtr = some obj) (hUniq : obj.rc = 1) :
    execBoxSetDiamondWithPolicy h origPtr (f1, v1) [(f2, v2)] ⟨false, false⟩ = none := by
  have hRcOf : h.rcOf origPtr = 1 := by simp [Heap.rcOf, hObj, hUniq]
  let obj1 : BoxObj := { rc := 1, fields := fun k => if k == f1 then v1 else obj.fields k }
  let h2 : Heap := h.setObj origPtr obj1
  have hW1 : h.writeField origPtr f1 v1 = some h2 := by
    simp [Heap.writeField, hObj, hUniq, h2, obj1]
  have h2Obj : h2.objs origPtr = some obj1 := Heap.objs_setObj_eq h origPtr obj1
  let objFreed : BoxObj := { rc := 0, fields := obj1.fields }
  let h3 : Heap := h2.setObj origPtr objFreed
  have hDrop : h2.rcDrop origPtr = some h3 := by
    simp [Heap.rcDrop, h2Obj, h3, objFreed, obj1]
  have h3Obj : h3.objs origPtr = some objFreed := Heap.objs_setObj_eq h2 origPtr objFreed
  have hUaf : h3.writeField origPtr f2 v2 = none := by
    simp [Heap.writeField, h3Obj, objFreed]
  simp [execBoxSetDiamondWithPolicy, RcTransferPolicy.emitDupBefore,
        RcTransferPolicy.emitDropAfterTransfer, hRcOf, hW1, hDrop, applyWritesInPlace, hUaf]

/-! ============================================================================
    Part 6: Master End-to-End Soundness Theorem
    ============================================================================ -/

/-- **Master Soundness Theorem (`p0_2_multifield_with_master_soundness`)**:
    For any well-formed reference-counted heap `h`, live struct `ePtr` (`rc >= 1`),
    arbitrary multi-field update list `upds` (including 2-field `e with { f1 = rhs1(e), f2 = rhs2(e) }`),
    and arbitrary post-`with` liveness flag `eDeadAfter`:
    1. **Zero Use-After-Free**: Every read, write, dup, drop, and clone event in the
       execution trace observes `rc >= 1` (`TraceNoUAF evs`, hence `AllReadsLive evs`).
    2. **Exact Functional Equivalence**: The output struct `outPtr` is live with `rc = 1`
       and every field `f` equals `refMultiFieldWith obj.fields upds f`.
    3. **Owning-Transfer Safety**: For any non-empty `upds = u1 :: uRest`, registering
       `own_p` (`ownRegistered = true`) guarantees zero premature `rc_drop` and `rc = 1`
       at every field store through the final field store. -/
theorem p0_2_multifield_with_master_soundness
    (h : Heap) (hWF : h.WellFormed) (ePtr : Addr) (obj : BoxObj)
    (upds : List FieldUpdate) (eDeadAfter : Bool)
    (hObj : h.objs ePtr = some obj) (hLive : 1 ≤ obj.rc) :
    (∃ h' outPtr evs,
      execFixedMultiFieldWith h ePtr upds eDeadAfter = some (h', outPtr, evs) ∧
      TraceNoUAF evs ∧
      AllReadsLive evs ∧
      h'.rcOf outPtr = 1 ∧
      (∀ f, h'.readField outPtr f = some (refMultiFieldWith obj.fields upds f))) ∧
    (∀ u1 uRest, upds = u1 :: uRest →
      ∃ h'' outPtr' evs',
        execBoxSetDiamondWithPolicy h ePtr
          (u1.1, u1.2.evalPure obj.fields)
          (evalAllRhsPure obj.fields uRest)
          ⟨true, !eDeadAfter⟩ = some (h'', outPtr', evs') ∧
        TraceNoUAF evs' ∧
        h''.objs outPtr' = some { rc := 1, fields := refMultiFieldWith obj.fields upds } ∧
        (∀ a f v rc, MemEvent.write a f v rc ∈ evs' → a = outPtr' ∧ rc = 1)) := by
  constructor
  · cases eDeadAfter with
    | true =>
        by_cases hUniq : obj.rc = 1
        · rcases execFixedMultiFieldWith_unique_dead_sound h ePtr obj upds hObj hUniq
            with ⟨h', evs, hExec, hNoUaf, _, hFinal, hReads, _⟩
          refine ⟨h', ePtr, evs, hExec, hNoUaf, traceNoUAF_implies_allReadsLive hNoUaf, ?_, hReads⟩
          simp [Heap.rcOf, hFinal]
        · have hShared : 2 ≤ obj.rc := by omega
          rcases execFixedMultiFieldWith_shared_dead_sound h hWF ePtr obj upds hObj hShared
            with ⟨h', evs, hExec, hNoUaf, _, hFinal, hReads, _, _, _⟩
          refine ⟨h', h.nextAddr, evs, hExec, hNoUaf, traceNoUAF_implies_allReadsLive hNoUaf, ?_, hReads⟩
          simp [Heap.rcOf, hFinal]
    | false =>
        rcases execFixedMultiFieldWith_live_after_sound h hWF ePtr obj upds hObj hLive
          with ⟨h', evs, hExec, hNoUaf, _, hFinal, hReads, _, _⟩
        refine ⟨h', h.nextAddr, evs, hExec, hNoUaf, traceNoUAF_implies_allReadsLive hNoUaf, ?_, hReads⟩
        simp [Heap.rcOf, hFinal]
  · intro u1 uRest hEq
    subst hEq
    rcases own_p_registered_safe_through_final_store h hWF ePtr obj
      (u1.1, u1.2.evalPure obj.fields) (evalAllRhsPure obj.fields uRest) (!eDeadAfter) hObj hLive
      with ⟨h'', outPtr', evs', hExec, hNoUaf, hFinal, hWr⟩
    refine ⟨h'', outPtr', evs', hExec, hNoUaf, ?_, hWr⟩
    simpa [refMultiFieldWith, evalAllRhsPure] using hFinal

/-! ============================================================================
    Part 7: Executable Finite-Heap Kernel Witnesses (`decide`)
    ============================================================================ -/

/-- Decidable check that every event in a trace satisfies `1 <= rcBefore`. -/
def traceNoUAFBool (evs : List MemEvent) : Bool :=
  evs.all (fun ev => decide (1 ≤ ev.rcBefore))

/-- Build a single-object test heap at address `1` with reference count `rc` and fields. -/
def mkTestHeap (rc : Nat) (f0 f1 f2 : Val) : Heap :=
  { objs := fun a =>
      if a == 1 then
        some { rc := rc, fields := fun f => if f == 0 then f0 else if f == 1 then f1 else f2 }
      else
        none
    nextAddr := 2 }

/-- Witness 1: Exact P0-2 `rc_shift` (`e with { lo = 42, meta = e.meta + 256 }`) on unique `e` (`rc = 1`):
    - Fixed lowering succeeds in-place (`outPtr = 1`, `rc = 1`, `lo = 42`, `meta = 356`, zero UAF),
    - Buggy interleaved unregistered lowering returns `none` (live UAF!). -/
theorem witness_1_p0_2_rc_shift_unique_fixed_vs_buggy :
    (let h := mkTestHeap 1 10 99 100
     let upds : List FieldUpdate := [(0, .const 42), (2, .add (.field 2) (.const 256))]
     let fixedOk := match execFixedMultiFieldWith h 1 upds true with
       | some (h', outP, evs) =>
           outP == 1 && traceNoUAFBool evs && h'.rcOf 1 == 1 &&
           h'.readField 1 0 == some 42 &&
           h'.readField 1 1 == some 99 &&
           h'.readField 1 2 == some 356
       | none => false
     let buggyUaf := match execBuggyInterleavedUnregistered h 1 0 (.const 42) 2 (.add (.field 2) (.const 256)) with
       | none => true
       | some _ => false
     fixedOk && buggyUaf) = true := by
  decide

/-- Witness 2: Self-referential field swap `e with { a = e.b, b = e.a }` on unique `e` (`a = 10, b = 20`):
    - Fixed evaluate-all-RHS-first produces `a = 20, b = 10` with zero UAF.
    - Buggy interleaved produces `a = 20, b = 20` (corrupted!). -/
theorem witness_2_self_ref_swap_unique :
    (let h := mkTestHeap 1 10 20 30
     let upds : List FieldUpdate := [(0, .field 1), (1, .field 0)]
     let fixedOk := match execFixedMultiFieldWith h 1 upds true with
       | some (h', outP, evs) =>
           outP == 1 && traceNoUAFBool evs &&
           h'.readField 1 0 == some 20 &&
           h'.readField 1 1 == some 10 &&
           h'.readField 1 2 == some 30
       | none => false
     let buggyCorrupt := match execBuggyInterleavedNoDrop h 1 0 (.field 1) 1 (.field 0) with
       | some hBad => hBad.readField 1 1 == some 20
       | none => false
     fixedOk && buggyCorrupt) = true := by
  decide

/-- Witness 3: Shared COW (`rc = 2`, `eDeadAfter = true`):
    clones into `outPtr = 2` with `rc = 1` and updated fields, while `ePtr = 1` keeps
    `rc = 1` and original fields intact, with zero UAF. -/
theorem witness_3_shared_cow_preserves_original :
    (let h := mkTestHeap 2 10 20 100
     let upds : List FieldUpdate := [(0, .const 42), (2, .add (.field 2) (.const 256))]
     match execFixedMultiFieldWith h 1 upds true with
     | some (h', outP, evs) =>
         outP == 2 && traceNoUAFBool evs &&
         h'.rcOf 2 == 1 && h'.readField 2 0 == some 42 && h'.readField 2 2 == some 356 &&
         h'.rcOf 1 == 1 && h'.readField 1 0 == some 10 && h'.readField 1 2 == some 100
     | none => false) = true := by
  decide

/-- Witness 4: Live-after receiver (`rc = 1`, `eDeadAfter = false`) with `own_p` registered:
    emits `rc_dup(1)`, COW-clones into `outPtr = 2`, preserves `ePtr = 1` with `rc = 1`
    and original fields, zero UAF. -/
theorem witness_4_live_after_own_p_dup_and_cow :
    (let h := mkTestHeap 1 7 8 9
     let upds : List FieldUpdate := [(0, .add (.field 1) (.field 2)), (1, .const 100)]
     match execFixedMultiFieldWith h 1 upds false with
     | some (h', outP, evs) =>
         outP == 2 && traceNoUAFBool evs &&
         h'.rcOf 2 == 1 && h'.readField 2 0 == some 17 && h'.readField 2 1 == some 100 &&
         h'.rcOf 1 == 1 && h'.readField 1 0 == some 7 && h'.readField 1 1 == some 8
     | none => false) = true := by
  decide

/-- Witness 5: Registered vs unregistered `own_p` policy on a 3-field store sequence:
    - Registered (`⟨true, false⟩`) succeeds with zero UAF and all 3 fields updated.
    - Unregistered (`⟨false, false⟩`) crashes with premature-drop UAF (`none`). -/
theorem witness_5_own_p_registered_vs_unregistered :
    (let h := mkTestHeap 1 1 2 3
     let regOk := match execBoxSetDiamondWithPolicy h 1 (0, 10) [(1, 20), (2, 30)] ⟨true, false⟩ with
       | some (h', outP, evs) =>
           outP == 1 && traceNoUAFBool evs && h'.rcOf 1 == 1 &&
           h'.readField 1 0 == some 10 &&
           h'.readField 1 1 == some 20 &&
           h'.readField 1 2 == some 30
       | none => false
     let unregUaf := match execBoxSetDiamondWithPolicy h 1 (0, 10) [(1, 20), (2, 30)] ⟨false, false⟩ with
       | none => true
       | some _ => false
     regOk && unregUaf) = true := by
  decide

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit
    ============================================================================ -/

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.evalAllRhsHeap_live_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.evalAllRhsHeap_live_sound

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.execFixedMultiFieldWith_unique_dead_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.execFixedMultiFieldWith_unique_dead_sound

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.execFixedMultiFieldWith_shared_dead_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.execFixedMultiFieldWith_shared_dead_sound

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.execFixedMultiFieldWith_live_after_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.execFixedMultiFieldWith_live_after_sound

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.own_p_registered_safe_through_final_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.own_p_registered_safe_through_final_store

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.neg_ctrl_1_p0_2_rc_shift_interleaved_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.neg_ctrl_1_p0_2_rc_shift_interleaved_uaf

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.neg_ctrl_2_interleaved_eval_breaks_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.neg_ctrl_2_interleaved_eval_breaks_equiv

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.neg_ctrl_3_unregistered_own_p_premature_drop_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.neg_ctrl_3_unregistered_own_p_premature_drop_uaf

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.p0_2_multifield_with_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.p0_2_multifield_with_master_soundness

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.witness_1_p0_2_rc_shift_unique_fixed_vs_buggy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.witness_1_p0_2_rc_shift_unique_fixed_vs_buggy

/-- info: 'ZedVerify.MultiFieldWithEvalOrderSound.witness_5_own_p_registered_vs_unregistered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MultiFieldWithEvalOrderSound.witness_5_own_p_registered_vs_unregistered

end ZedVerify.MultiFieldWithEvalOrderSound
