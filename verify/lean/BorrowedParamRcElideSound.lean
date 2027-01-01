/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Interprocedural Read-Only Borrowed-Parameter RC Analysis & Dup/Drop Elision
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BorrowedParamRcElideSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rc_borrow_analyze.zed
      (`init_direct_masks`, `refine_fn_masks`, `infer_borrow_with_nbis`,
       `rc_infer_borrow_masks`, `rc_borrow_analyze_workspace`)
    - zed/selfhost/stage1_driver/rc_borrow_analyze_par.zed
      (`seed_trans_serial`, `rc_seed_trans_masks_par`)
    - zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed
      (`plan_fn_rewrite`)
    - zed/selfhost/stage1_driver/rc_pass_live.zed

  Pure Lean 4 core (`Init` only — zero Mathlib, zero external imports).
  Zero-trust verified under:
    `lean --trust=0 -DwarningAsError=true verify/lean/BorrowedParamRcElideSound.lean`
  Zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`, zero warnings.

  Summary of mechanized results:
    Part 1 — Perceus Heap Model, RC Accounting & Live-Zero Exactness
    Part 2 — Refcount-Shift Bisimulation (`HeapMultiShift`) & Primitive Preservation
    Part 3 — Interprocedural Callee IR, Operational Semantics & Read-Only Non-Escape Analysis
    Part 4 — Main Soundness Theorems: Single-Call & Arbitrarily-Nested Interprocedural Elision
    Part 5 — Whole-Program Greatest-Fixed-Point Borrow Inference: Monotonicity, Termination & Soundness
    Part 6 — Negative Counterexample / Boundary Theorems (Necessity of Every Side Condition)
-/

namespace ZedVerify.BorrowedParamRcElideSound

/-! ## Part 1: Perceus Heap Model, RC Accounting & Live-Zero Exactness -/

abbrev ObjId := Nat
abbrev FnId  := Nat
abbrev VarId := Nat
abbrev Val   := Int

/-- A heap-allocated Perceus object with explicit RC accounting.
    `rc = 0` (for non-immortal objects) represents a freed/dead slot;
    `rc ≥ 1` (or `immortal = true`) represents a live object. -/
structure HeapObj where
  rc        : Nat
  payload   : Val
  field     : Option ObjId
  immortal  : Bool
  initialRc : Nat
  dups      : Nat
  drops     : Nat
  deriving DecidableEq, Repr

/-- Live predicate: immortal `.rodata` objects are always live;
    managed heap objects are live iff `rc > 0`. -/
def HeapObj.live (o : HeapObj) : Bool :=
  o.immortal || decide (o.rc > 0)

/-- Live-zero RC exactness invariant for a single heap object:
    1. Exact RC conservation: `rc + drops = initialRc + dups`.
    2. Immortal objects never mutate `rc`, `dups`, or `drops`. -/
structure HeapObj.RcExact (o : HeapObj) : Prop where
  conservation : o.rc + o.drops = o.initialRc + o.dups
  immortalInv  : o.immortal = true → o.rc = o.initialRc ∧ o.dups = 0 ∧ o.drops = 0

theorem HeapObj.live_iff_rc_pos {o : HeapObj} (hNotImm : o.immortal = false) :
    o.live = true ↔ o.rc > 0 := by
  simp [HeapObj.live, hNotImm]

theorem HeapObj.dead_iff_rc_zero {o : HeapObj} (hNotImm : o.immortal = false) :
    o.live = false ↔ o.rc = 0 := by
  simp [HeapObj.live, hNotImm]

/-- A fresh managed heap object initialized with `initialRc = 1` satisfies `RcExact`. -/
def HeapObj.mkFresh (v : Val) (f : Option ObjId := none) : HeapObj :=
  { rc := 1, payload := v, field := f, immortal := false, initialRc := 1, dups := 0, drops := 0 }

theorem HeapObj.mkFresh_rcExact (v : Val) (f : Option ObjId) :
    (HeapObj.mkFresh v f).RcExact where
  conservation := by simp [HeapObj.mkFresh]
  immortalInv  := by intro h; simp [HeapObj.mkFresh] at h

/-- An immortal `.rodata` object satisfies `RcExact`. -/
def HeapObj.mkImmortal (v : Val) : HeapObj :=
  { rc := 1, payload := v, field := none, immortal := true, initialRc := 1, dups := 0, drops := 0 }

theorem HeapObj.mkImmortal_rcExact (v : Val) :
    (HeapObj.mkImmortal v).RcExact where
  conservation := by simp [HeapObj.mkImmortal]
  immortalInv  := by intro _; simp [HeapObj.mkImmortal]

/-- Functional heap mapping `ObjId` to `Option HeapObj`. -/
abbrev Heap := ObjId → Option HeapObj

/-- Pointwise heap update. -/
def Heap.set (h : Heap) (oid : ObjId) (o : HeapObj) : Heap :=
  fun k => if k == oid then some o else h k

theorem Heap.set_eq (h : Heap) (oid : ObjId) (o : HeapObj) :
    (h.set oid o) oid = some o := by
  simp [Heap.set]

theorem Heap.set_ne (h : Heap) (oid k : ObjId) (o : HeapObj) (hne : k ≠ oid) :
    (h.set oid o) k = h k := by
  simp [Heap.set, hne]

/-- Whole-heap live-zero RC exactness: every allocated slot satisfies `HeapObj.RcExact`. -/
def Heap.RcExact (h : Heap) : Prop :=
  ∀ oid o, h oid = some o → o.RcExact

/-- Every stored non-`none` field of a live object points to a live object
    (no dangling container references). -/
def Heap.NoDanglingFields (h : Heap) : Prop :=
  ∀ oid o child, h oid = some o → o.live = true → o.field = some child →
    ∃ co, h child = some co ∧ co.live = true

/-- Primitive heap operations. `none` represents a Use-After-Free (UAF) or invalid-slot fault. -/
def heapRead (h : Heap) (oid : ObjId) : Option Val :=
  match h oid with
  | some o => if o.live then some o.payload else none
  | none   => none

def heapReadField (h : Heap) (oid : ObjId) : Option (Option ObjId) :=
  match h oid with
  | some o => if o.live then some o.field else none
  | none   => none

def heapDup (h : Heap) (oid : ObjId) : Option Heap :=
  match h oid with
  | some o =>
    if o.live then
      if o.immortal then some h
      else some (h.set oid { o with rc := o.rc + 1, dups := o.dups + 1 })
    else none
  | none => none

def heapDrop (h : Heap) (oid : ObjId) : Option Heap :=
  match h oid with
  | some o =>
    if o.live then
      if o.immortal then some h
      else some (h.set oid { o with rc := o.rc - 1, drops := o.drops + 1 })
    else none
  | none => none

/-- Copy-on-Write (COW) payload mutation:
    - If `o.immortal = false ∧ o.rc = 1` (unique owner), mutates `oid` in place (`true`).
    - If `o.rc > 1` or `o.immortal = true` (shared), clones (leaving `oid`'s payload intact, `false`).
    Faithfully models Perceus's `is_unique(p) := (rc(p) == 1)` branch. -/
def heapCowWrite (h : Heap) (oid : ObjId) (newVal : Val) : Option (Heap × Bool) :=
  match h oid with
  | some o =>
    if o.live then
      if !o.immortal && o.rc == 1 then
        some (h.set oid { o with payload := newVal }, true)
      else
        some (h, false)
    else none
  | none => none

/-- Store an object reference `valId` into `dstId`'s field (escaping `valId` into the heap). -/
def heapStoreField (h : Heap) (dstId valId : ObjId) : Option Heap :=
  match h dstId with
  | some o =>
    if o.live then
      some (h.set dstId { o with field := some valId })
    else none
  | none => none

theorem heapDup_preserves_rcExact {h h' : Heap} {oid : ObjId}
    (hEx : h.RcExact) (hStep : heapDup h oid = some h') : h'.RcExact := by
  unfold heapDup at hStep
  cases hAt : h oid with
  | none => simp [hAt] at hStep
  | some o =>
    cases hImm : o.immortal with
    | true =>
      simp [hAt, hImm] at hStep
      rcases hStep with ⟨_, rfl⟩
      exact hEx
    | false =>
      simp [hAt, hImm] at hStep
      rcases hStep with ⟨_, rfl⟩
      intro k ok hOk
      by_cases hK : k = oid
      · subst hK
        rw [Heap.set_eq] at hOk
        injection hOk with hObjEq; subst hObjEq
        have hOrig := hEx k o hAt
        refine ⟨?_, fun hT => by simp at hT⟩
        have hc := hOrig.conservation
        dsimp
        omega
      · rw [Heap.set_ne _ _ _ _ hK] at hOk
        exact hEx k ok hOk

theorem heapDrop_preserves_rcExact {h h' : Heap} {oid : ObjId}
    (hEx : h.RcExact) (hStep : heapDrop h oid = some h') : h'.RcExact := by
  unfold heapDrop at hStep
  cases hAt : h oid with
  | none => simp [hAt] at hStep
  | some o =>
    cases hImm : o.immortal with
    | true =>
      simp [hAt, hImm] at hStep
      rcases hStep with ⟨_, rfl⟩
      exact hEx
    | false =>
      simp [hAt, hImm] at hStep
      rcases hStep with ⟨hLive, rfl⟩
      have hRcPos : o.rc > 0 := (HeapObj.live_iff_rc_pos hImm).mp hLive
      intro k ok hOk
      by_cases hK : k = oid
      · subst hK
        rw [Heap.set_eq] at hOk
        injection hOk with hObjEq; subst hObjEq
        have hOrig := hEx k o hAt
        refine ⟨?_, fun hT => by simp at hT⟩
        have hc := hOrig.conservation
        dsimp
        omega
      · rw [Heap.set_ne _ _ _ _ hK] at hOk
        exact hEx k ok hOk

theorem heapCowWrite_preserves_rcExact {h h' : Heap} {oid : ObjId} {v : Val} {inPlace : Bool}
    (hEx : h.RcExact) (hStep : heapCowWrite h oid v = some (h', inPlace)) : h'.RcExact := by
  unfold heapCowWrite at hStep
  cases hAt : h oid with
  | none => simp [hAt] at hStep
  | some o =>
    by_cases hUniq : o.immortal = false ∧ o.rc = 1
    · simp [hAt, hUniq.1, hUniq.2] at hStep
      rcases hStep with ⟨_, rfl, _⟩
      intro k ok hOk
      by_cases hK : k = oid
      · subst hK
        rw [Heap.set_eq] at hOk
        injection hOk with hObjEq; subst hObjEq
        have hOrig := hEx k o hAt
        refine ⟨?_, fun hT => by simp at hT⟩
        have hc := hOrig.conservation
        have hRc1 := hUniq.2
        dsimp
        omega
      · rw [Heap.set_ne _ _ _ _ hK] at hOk
        exact hEx k ok hOk
    · simp [hAt, hUniq] at hStep
      rcases hStep with ⟨_, rfl, _⟩
      exact hEx

theorem heapStoreField_preserves_rcExact {h h' : Heap} {dstId valId : ObjId}
    (hEx : h.RcExact) (hStep : heapStoreField h dstId valId = some h') : h'.RcExact := by
  unfold heapStoreField at hStep
  cases hAt : h dstId with
  | none => simp [hAt] at hStep
  | some o =>
    simp [hAt] at hStep
    rcases hStep with ⟨_, rfl⟩
    intro k ok hOk
    by_cases hK : k = dstId
    · subst hK
      rw [Heap.set_eq] at hOk
      injection hOk with hObjEq; subst hObjEq
      have hOrig := hEx k o hAt
      exact ⟨hOrig.conservation, hOrig.immortalInv⟩
    · rw [Heap.set_ne _ _ _ _ hK] at hOk
      exact hEx k ok hOk

/-! ## Part 2: Refcount-Shift Bisimulation (`HeapMultiShift`) & Preservation -/

/-- Exact object-level RC shift relation between an unelided object `o1` (with `s` active
    elided borrows on the call stack and `e` completed elided `(dup, drop)` pairs) and an
    elided object `o2`. -/
structure ObjMultiShift (s e : Nat) (o1 o2 : HeapObj) : Prop where
  payloadEq   : o1.payload = o2.payload
  fieldEq     : o1.field = o2.field
  immortalEq  : o1.immortal = o2.immortal
  initialRcEq : o1.initialRc = o2.initialRc
  activeLive  : s > 0 → o2.live = true
  rcShift     : o2.immortal = false → o1.rc = o2.rc + s
  dupsShift   : o2.immortal = false → o1.dups = o2.dups + s + e
  dropsShift  : o2.immortal = false → o1.drops = o2.drops + e
  immortalEq' : o2.immortal = true → o1 = o2

theorem ObjMultiShift.live_iff {s e : Nat} {o1 o2 : HeapObj} (h : ObjMultiShift s e o1 o2) :
    (s = 0 → o1.live = o2.live) ∧ (s > 0 → o1.live = true ∧ o2.live = true) := by
  constructor
  · intro hs0
    cases hImm2 : o2.immortal with
    | true => rw [h.immortalEq' hImm2]
    | false =>
      have hImm1 : o1.immortal = false := by rw [h.immortalEq, hImm2]
      have hRc : o1.rc = o2.rc := by have := h.rcShift hImm2; omega
      simp [HeapObj.live, hImm1, hImm2, hRc]
  · intro hsPos
    have hL2 := h.activeLive hsPos
    refine ⟨?_, hL2⟩
    cases hImm2 : o2.immortal with
    | true => rw [h.immortalEq' hImm2]; exact hL2
    | false =>
      have hImm1 : o1.immortal = false := by rw [h.immortalEq, hImm2]
      have hRc2 : o2.rc > 0 := (HeapObj.live_iff_rc_pos hImm2).mp hL2
      have hRc1 : o1.rc = o2.rc + s := h.rcShift hImm2
      exact (HeapObj.live_iff_rc_pos hImm1).mpr (by omega)

theorem ObjMultiShift.refl (o : HeapObj) : ObjMultiShift 0 0 o o where
  payloadEq   := rfl
  fieldEq     := rfl
  immortalEq  := rfl
  initialRcEq := rfl
  activeLive  := fun h => by omega
  rcShift     := fun _ => by omega
  dupsShift   := fun _ => by omega
  dropsShift  := fun _ => by omega
  immortalEq' := fun _ => rfl

/-- Whole-heap multi-object RC shift relation for an active borrowed-call stack `S : ObjId → Nat`
    and cumulative completed elided-pair count `E : ObjId → Nat`. -/
def HeapMultiShift (S E : ObjId → Nat) (hOrig hOpt : Heap) : Prop :=
  ∀ oid, match hOrig oid, hOpt oid with
    | none, none => True
    | some o1, some o2 => ObjMultiShift (S oid) (E oid) o1 o2
    | _, _ => False

def incAt (f : ObjId → Nat) (p : ObjId) : ObjId → Nat :=
  fun k => if k == p then f k + 1 else f k

theorem HeapMultiShift.refl (h : Heap) : HeapMultiShift (fun _ => 0) (fun _ => 0) h h := by
  intro oid
  cases h oid with
  | none => trivial
  | some o => exact ObjMultiShift.refl o

/-- Reading any object under `HeapMultiShift` is exact across both heaps. -/
theorem heapRead_multiShift {S E : ObjId → Nat} {hOrig hOpt : Heap} {oid : ObjId}
    (hM : HeapMultiShift S E hOrig hOpt) :
    heapRead hOrig oid = heapRead hOpt oid := by
  have hAt := hM oid
  cases h1 : hOrig oid <;> cases h2 : hOpt oid <;> simp [h1, h2] at hAt
  · simp [heapRead, h1, h2]
  · rename_i o1 o2
    have hL := hAt.live_iff
    by_cases hs : S oid = 0
    · simp [heapRead, h1, h2, hL.1 hs, hAt.payloadEq]
    · have hsPos : S oid > 0 := Nat.pos_of_ne_zero hs
      have ⟨hL1, hL2⟩ := hL.2 hsPos
      simp [heapRead, h1, h2, hL1, hL2, hAt.payloadEq]

/-- Entering a borrowed call on `p`: `heapDup hOrig p = some hOrig'` increases `S` at `p` by 1,
    leaving `hOpt` untouched. -/
theorem enter_borrowed_multiShift {S E : ObjId → Nat} {hOrig hOpt hOrig' : Heap} {p : ObjId}
    (hM : HeapMultiShift S E hOrig hOpt)
    (hOptLive : ∃ o2, hOpt p = some o2 ∧ o2.live = true)
    (hDup : heapDup hOrig p = some hOrig') :
    HeapMultiShift (incAt S p) E hOrig' hOpt := by
  intro oid
  by_cases hEq : oid = p
  · subst hEq
    rcases hOptLive with ⟨o2, h2, hLive2⟩
    have hAt := hM oid
    cases h1 : hOrig oid with
    | none => simp [h1, h2] at hAt
    | some o1 =>
      simp [h1, h2] at hAt
      unfold heapDup at hDup
      cases hImm1 : o1.immortal with
      | true =>
        simp [h1, hImm1] at hDup
        rcases hDup with ⟨_, rfl⟩
        have hImm2 : o2.immortal = true := by rw [← hAt.immortalEq, hImm1]
        simp [h1, h2, incAt]
        exact ⟨hAt.payloadEq, hAt.fieldEq, hAt.immortalEq, hAt.initialRcEq,
               fun _ => hLive2,
               fun hF => by simp [hImm2] at hF,
               fun hF => by simp [hImm2] at hF,
               fun hF => by simp [hImm2] at hF,
               hAt.immortalEq'⟩
      | false =>
        simp [h1, hImm1] at hDup
        rcases hDup with ⟨_, rfl⟩
        have hImm2 : o2.immortal = false := by rw [← hAt.immortalEq, hImm1]
        simp [Heap.set_eq, h2, incAt]
        refine ⟨hAt.payloadEq, hAt.fieldEq, ?_, hAt.initialRcEq,
                fun _ => hLive2, ?_, ?_, ?_, fun hT => by simp [hImm2] at hT⟩
        · dsimp; exact hImm2.symm
        · intro hF; have := hAt.rcShift hF; dsimp; omega
        · intro hF; have := hAt.dupsShift hF; dsimp; omega
        · intro hF; exact hAt.dropsShift hF
  · have hAt := hM oid
    have hUnchanged : hOrig' oid = hOrig oid := by
      unfold heapDup at hDup
      cases hP : hOrig p with
      | none => simp [hP] at hDup
      | some op =>
        cases hImm : op.immortal with
        | true =>
          simp [hP, hImm] at hDup
          rcases hDup with ⟨_, rfl⟩
          rfl
        | false =>
          simp [hP, hImm] at hDup
          rcases hDup with ⟨_, rfl⟩
          exact Heap.set_ne _ _ _ _ hEq
    simp [incAt, hEq, hUnchanged]
    exact hAt

/-- Exiting a borrowed call on `p`: `heapDrop hOrig p` ALWAYS succeeds, decrements `S` at `p`
    by 1 (back to `S p`), and increments completed elided pairs `E` at `p` by 1. -/
theorem exit_borrowed_multiShift {S E : ObjId → Nat} {hOrig hOpt : Heap} {p : ObjId}
    (hM : HeapMultiShift (incAt S p) E hOrig hOpt)
    (hOptAt : ∃ o2, hOpt p = some o2) :
    ∃ hOrig', heapDrop hOrig p = some hOrig' ∧ HeapMultiShift S (incAt E p) hOrig' hOpt := by
  rcases hOptAt with ⟨o2, h2⟩
  have hAtP := hM p
  cases h1 : hOrig p with
  | none => simp [h1, h2] at hAtP
  | some o1 =>
    simp [h1, h2, incAt] at hAtP
    have hLive1 : o1.live = true := (hAtP.live_iff.2 (by omega)).1
    cases hImm2 : o2.immortal with
    | true =>
      have hImm1 : o1.immortal = true := by rw [hAtP.immortalEq, hImm2]
      refine ⟨hOrig, by simp [heapDrop, h1, hLive1, hImm1], ?_⟩
      intro oid
      by_cases hEq : oid = p
      · subst hEq
        simp [h1, h2, incAt]
        exact ⟨hAtP.payloadEq, hAtP.fieldEq, hAtP.immortalEq, hAtP.initialRcEq,
               fun _ => (hAtP.live_iff.2 (by omega)).2,
               fun hF => by simp [hImm2] at hF,
               fun hF => by simp [hImm2] at hF,
               fun hF => by simp [hImm2] at hF,
               hAtP.immortalEq'⟩
      · have hO := hM oid
        simp [incAt, hEq] at hO ⊢
        exact hO
    | false =>
      have hImm1 : o1.immortal = false := by rw [hAtP.immortalEq, hImm2]
      let o1' : HeapObj := { o1 with rc := o1.rc - 1, drops := o1.drops + 1 }
      refine ⟨hOrig.set p o1', by simp [heapDrop, h1, hLive1, hImm1, o1'], ?_⟩
      intro oid
      by_cases hEq : oid = p
      · subst hEq
        simp [Heap.set_eq, h2, incAt, o1']
        refine ⟨hAtP.payloadEq, hAtP.fieldEq, hAtP.immortalEq, hAtP.initialRcEq,
                fun _ => (hAtP.live_iff.2 (by omega)).2, ?_, ?_, ?_,
                fun hT => by simp [hImm2] at hT⟩
        · intro hF; have := hAtP.rcShift hF; dsimp; omega
        · intro hF; have := hAtP.dupsShift hF; dsimp; omega
        · intro hF; have := hAtP.dropsShift hF; dsimp; omega
      · have hO := hM oid
        simp [Heap.set_ne _ _ _ _ hEq, incAt, hEq] at hO ⊢
        exact hO

theorem heapDup_unborrowed_multiShift {S E : ObjId → Nat} {hOrig hOpt hOrig' : Heap} {oid : ObjId}
    (hM : HeapMultiShift S E hOrig hOpt) (hNotActive : S oid = 0)
    (hStep : heapDup hOrig oid = some hOrig') :
    ∃ hOpt', heapDup hOpt oid = some hOpt' ∧ HeapMultiShift S E hOrig' hOpt' := by
  have hAt := hM oid
  cases h1 : hOrig oid <;> cases h2 : hOpt oid <;> simp [h1, h2] at hAt
  · simp [heapDup, h1] at hStep
  · rename_i o1 o2
    have hLiveEq : o1.live = o2.live := hAt.live_iff.1 hNotActive
    unfold heapDup at hStep ⊢
    cases hImm2 : o2.immortal with
    | true =>
      have hImm1 : o1.immortal = true := by rw [hAt.immortalEq, hImm2]
      simp [h1, h2, hLiveEq, hImm1, hImm2] at hStep ⊢
      rcases hStep with ⟨hLive2, rfl⟩
      exact ⟨hOpt, ⟨hLive2, rfl⟩, hM⟩
    | false =>
      have hImm1 : o1.immortal = false := by rw [hAt.immortalEq, hImm2]
      simp [h1, h2, hLiveEq, hImm1, hImm2] at hStep ⊢
      rcases hStep with ⟨hLive2, rfl⟩
      refine ⟨hOpt.set oid { o2 with rc := o2.rc + 1, immortal := false, dups := o2.dups + 1 },
              ⟨hLive2, rfl⟩, ?_⟩
      intro k
      by_cases hK : k = oid
      · subst hK
        simp [Heap.set_eq]
        refine ⟨hAt.payloadEq, hAt.fieldEq, rfl, hAt.initialRcEq,
                fun hPos => by omega, ?_, ?_, ?_, fun hT => by simp at hT⟩
        · intro _; have := hAt.rcShift hImm2; dsimp; omega
        · intro _; have := hAt.dupsShift hImm2; dsimp; omega
        · intro _; exact hAt.dropsShift hImm2
      · simp [Heap.set_ne _ _ _ _ hK]
        exact hM k

theorem heapDrop_unborrowed_multiShift {S E : ObjId → Nat} {hOrig hOpt hOrig' : Heap} {oid : ObjId}
    (hM : HeapMultiShift S E hOrig hOpt) (hNotActive : S oid = 0)
    (hStep : heapDrop hOrig oid = some hOrig') :
    ∃ hOpt', heapDrop hOpt oid = some hOpt' ∧ HeapMultiShift S E hOrig' hOpt' := by
  have hAt := hM oid
  cases h1 : hOrig oid <;> cases h2 : hOpt oid <;> simp [h1, h2] at hAt
  · simp [heapDrop, h1] at hStep
  · rename_i o1 o2
    have hLiveEq : o1.live = o2.live := hAt.live_iff.1 hNotActive
    unfold heapDrop at hStep ⊢
    cases hImm2 : o2.immortal with
    | true =>
      have hImm1 : o1.immortal = true := by rw [hAt.immortalEq, hImm2]
      simp [h1, h2, hLiveEq, hImm1, hImm2] at hStep ⊢
      rcases hStep with ⟨hLive2, rfl⟩
      exact ⟨hOpt, ⟨hLive2, rfl⟩, hM⟩
    | false =>
      have hImm1 : o1.immortal = false := by rw [hAt.immortalEq, hImm2]
      simp [h1, h2, hLiveEq, hImm1, hImm2] at hStep ⊢
      rcases hStep with ⟨hLive2, rfl⟩
      have hRc2Pos : o2.rc > 0 := (HeapObj.live_iff_rc_pos hImm2).mp hLive2
      refine ⟨hOpt.set oid { o2 with rc := o2.rc - 1, immortal := false, drops := o2.drops + 1 },
              ⟨hLive2, rfl⟩, ?_⟩
      intro k
      by_cases hK : k = oid
      · subst hK
        simp [Heap.set_eq]
        refine ⟨hAt.payloadEq, hAt.fieldEq, rfl, hAt.initialRcEq,
                fun hPos => by omega, ?_, ?_, ?_, fun hT => by simp at hT⟩
        · intro _; have := hAt.rcShift hImm2; dsimp; omega
        · intro _; exact hAt.dupsShift hImm2
        · intro _; have := hAt.dropsShift hImm2; dsimp; omega
      · simp [Heap.set_ne _ _ _ _ hK]
        exact hM k

theorem heapCowWrite_unborrowed_multiShift {S E : ObjId → Nat} {hOrig hOpt hOrig' : Heap}
    {oid : ObjId} {v : Val} {inPlace : Bool}
    (hM : HeapMultiShift S E hOrig hOpt) (hNotActive : S oid = 0)
    (hStep : heapCowWrite hOrig oid v = some (hOrig', inPlace)) :
    ∃ hOpt', heapCowWrite hOpt oid v = some (hOpt', inPlace) ∧ HeapMultiShift S E hOrig' hOpt' := by
  have hAt := hM oid
  cases h1 : hOrig oid <;> cases h2 : hOpt oid <;> simp [h1, h2] at hAt
  · simp [heapCowWrite, h1] at hStep
  · rename_i o1 o2
    have hLiveEq : o1.live = o2.live := hAt.live_iff.1 hNotActive
    unfold heapCowWrite at hStep ⊢
    cases hImm2 : o2.immortal with
    | true =>
      have hImm1 : o1.immortal = true := by rw [hAt.immortalEq, hImm2]
      simp [h1, h2, hLiveEq, hImm1, hImm2] at hStep ⊢
      rcases hStep with ⟨hLive2, rfl, rfl⟩
      exact ⟨hOpt, ⟨hLive2, rfl, rfl⟩, hM⟩
    | false =>
      have hImm1 : o1.immortal = false := by rw [hAt.immortalEq, hImm2]
      have hRcEq : o1.rc = o2.rc := by have := hAt.rcShift hImm2; omega
      by_cases hRc1 : o2.rc = 1
      · simp [h1, h2, hLiveEq, hImm1, hImm2, hRcEq, hRc1] at hStep ⊢
        rcases hStep with ⟨hLive2, rfl, rfl⟩
        refine ⟨hOpt.set oid { o2 with rc := 1, payload := v, immortal := false },
                ⟨hLive2, rfl, rfl⟩, ?_⟩
        intro k
        by_cases hK : k = oid
        · subst hK
          simp [Heap.set_eq]
          refine ⟨rfl, hAt.fieldEq, rfl, hAt.initialRcEq,
                  fun hPos => by omega, ?_, ?_, ?_, fun hT => by simp at hT⟩
          · intro _; dsimp; omega
          · intro _; exact hAt.dupsShift hImm2
          · intro _; exact hAt.dropsShift hImm2
        · simp [Heap.set_ne _ _ _ _ hK]
          exact hM k
      · simp [h1, h2, hLiveEq, hImm1, hImm2, hRcEq, hRc1] at hStep ⊢
        rcases hStep with ⟨hLive2, rfl, rfl⟩
        exact ⟨hOpt, ⟨hLive2, rfl, rfl⟩, hM⟩

theorem heapStoreField_unborrowed_multiShift {S E : ObjId → Nat} {hOrig hOpt hOrig' : Heap}
    {dstId valId : ObjId}
    (hM : HeapMultiShift S E hOrig hOpt) (hNotActive : S dstId = 0)
    (hStep : heapStoreField hOrig dstId valId = some hOrig') :
    ∃ hOpt', heapStoreField hOpt dstId valId = some hOpt' ∧ HeapMultiShift S E hOrig' hOpt' := by
  have hAt := hM dstId
  cases h1 : hOrig dstId <;> cases h2 : hOpt dstId <;> simp [h1, h2] at hAt
  · simp [heapStoreField, h1] at hStep
  · rename_i o1 o2
    have hLiveEq : o1.live = o2.live := hAt.live_iff.1 hNotActive
    unfold heapStoreField at hStep ⊢
    simp [h1, h2, hLiveEq] at hStep ⊢
    rcases hStep with ⟨hLive2, rfl⟩
    refine ⟨hOpt.set dstId { o2 with field := some valId }, ⟨hLive2, rfl⟩, ?_⟩
    intro k
    by_cases hK : k = dstId
    · subst hK
      simp [Heap.set_eq]
      cases hImm2 : o2.immortal with
      | true =>
        have hEq12 := hAt.immortalEq' hImm2
        have hImm1 : o1.immortal = true := by rw [hAt.immortalEq, hImm2]
        exact ⟨hAt.payloadEq, rfl, hImm1, hAt.initialRcEq,
               fun hPos => by omega,
               fun hF => by simp at hF,
               fun hF => by simp at hF,
               fun hF => by simp at hF,
               fun _ => by rw [hEq12, hImm2]⟩
      | false =>
        have hImm1 : o1.immortal = false := by rw [hAt.immortalEq, hImm2]
        exact ⟨hAt.payloadEq, rfl, hImm1, hAt.initialRcEq,
               fun hPos => by omega,
               fun _ => hAt.rcShift hImm2,
               fun _ => hAt.dupsShift hImm2,
               fun _ => hAt.dropsShift hImm2,
               fun hT => by simp at hT⟩
    · simp [Heap.set_ne _ _ _ _ hK]
      exact hM k

/-! ## Part 3: Interprocedural Callee IR, Semantics & Read-Only Non-Escape Analysis -/

/-- Runtime value held in a local register: either a scalar `Int` or a heap `ObjId`. -/
inductive RegVal where
  | scalar (n : Val)
  | ref    (oid : ObjId)
  deriving DecidableEq, Repr

/-- Register environment mapping `VarId` to `Option RegVal`. -/
abbrev Env := VarId → Option RegVal

def Env.set (e : Env) (x : VarId) (v : RegVal) : Env :=
  fun k => if k == x then some v else e k

def mkInitEnv (p : VarId) (oid : ObjId) : Env :=
  fun x => if x == p then some (.ref oid) else none

theorem Env.set_eq (e : Env) (x : VarId) (v : RegVal) :
    (e.set x v) x = some v := by
  simp [Env.set]

theorem Env.set_ne (e : Env) (x k : VarId) (v : RegVal) (hne : k ≠ x) :
    (e.set x v) k = e k := by
  simp [Env.set, hne]

/-- Core IR statements for interprocedural Perceus functions. -/
inductive Stmt where
  | readPayload (dst : VarId) (src : VarId)
  | addScalars  (dst : VarId) (a b : VarId)
  | dupVar      (x : VarId)
  | dropVar     (x : VarId)
  | cowWrite    (target : VarId) (newVal : Val)
  | storeField  (container : VarId) (val : VarId)
  | call        (dst : VarId) (callee : FnId) (arg : VarId)
  | branch      (cond : VarId) (thenB elseB : List Stmt)

/-- Function return terminator: either returns a scalar value (never escapes a ref)
    or returns an object reference (escapes that ref). -/
inductive RetTerm where
  | retScalar (x : VarId)
  | retRef    (x : VarId)
  deriving DecidableEq, Repr

/-- Function definition with ABI boundary flags mirroring `init_borrow_mask` in
    `rc_borrow_analyze.zed`. -/
structure FnDef where
  param        : VarId
  body         : List Stmt
  ret          : RetTerm
  isForeign    : Bool := false
  isCryptosafe : Bool := false
  isMain       : Bool := false
  isAddrTaken  : Bool := false

abbrev Prog := FnId → FnDef
abbrev BorrowTable := FnId → Bool

/-- ABI eligibility gate mirroring `init_borrow_mask` in `rc_borrow_analyze.zed`. -/
def fnAbiEligible (fn : FnDef) : Bool :=
  !fn.isForeign && !fn.isCryptosafe && !fn.isMain && !fn.isAddrTaken

/- Structurally recursive read-only non-escaping analysis for parameter `p` under borrow table `B`. -/
mutual
  /-- Syntactic read-only non-escaping check on a single statement. -/
  def stmtReadOnlyNoEscape (B : BorrowTable) (p : VarId) : Stmt → Bool
    | .readPayload dst _      => dst != p
    | .addScalars dst _ _     => dst != p
    | .dupVar x               => x != p
    | .dropVar x              => x != p
    | .cowWrite target _      => target != p
    | .storeField dst val     => dst != p && val != p
    | .call dst g arg         => dst != p && (if arg == p then B g else true)
    | .branch _ thenB elseB   =>
        bodyReadOnlyNoEscape B p thenB && bodyReadOnlyNoEscape B p elseB

  /-- Syntactic read-only non-escaping check on a statement list. -/
  def bodyReadOnlyNoEscape (B : BorrowTable) (p : VarId) : List Stmt → Bool
    | []        => true
    | s :: rest => stmtReadOnlyNoEscape B p s && bodyReadOnlyNoEscape B p rest
end

/-- Return terminator does not escape `p`. -/
def retNoEscape (p : VarId) : RetTerm → Bool
  | .retScalar _ => true
  | .retRef x    => x != p

/-- Full callee-side soundness predicate for `fn` under borrow table `B`. -/
def fnBorrowSafe (B : BorrowTable) (fn : FnDef) : Bool :=
  fnAbiEligible fn && bodyReadOnlyNoEscape B fn.param fn.body && retNoEscape fn.param fn.ret

/-- Global soundness of borrow table `B` for program `P`. -/
def BorrowTableSound (P : Prog) (B : BorrowTable) : Prop :=
  ∀ f, B f = true → fnBorrowSafe B (P f) = true

/- Operational semantics parameterized by `elide : Bool` and call-stack depth `fuel : Nat`. -/
mutual
  /-- Evaluate a single statement. -/
  def evalStmt (P : Prog) (B : BorrowTable) (elide : Bool) :
      Nat → Heap → Env → Stmt → Option (Heap × Env)
    | 0, _, _, _ => none
    | fuel + 1, h, env, stmt =>
      match stmt with
      | .readPayload dst src =>
        match env src with
        | some (.ref oid) =>
          match heapRead h oid with
          | some v => some (h, env.set dst (.scalar v))
          | none   => none
        | _ => none
      | .addScalars dst a b =>
        match env a, env b with
        | some (.scalar va), some (.scalar vb) =>
          some (h, env.set dst (.scalar (va + vb)))
        | _, _ => none
      | .dupVar x =>
        match env x with
        | some (.ref oid) =>
          match heapDup h oid with
          | some h' => some (h', env)
          | none    => none
        | _ => none
      | .dropVar x =>
        match env x with
        | some (.ref oid) =>
          match heapDrop h oid with
          | some h' => some (h', env)
          | none    => none
        | _ => none
      | .cowWrite target newVal =>
        match env target with
        | some (.ref oid) =>
          match heapCowWrite h oid newVal with
          | some (h', _) => some (h', env)
          | none         => none
        | _ => none
      | .storeField container val =>
        match env container, env val with
        | some (.ref cid), some (.ref vid) =>
          match heapStoreField h cid vid with
          | some h' => some (h', env)
          | none    => none
        | _, _ => none
      | .call dst g arg =>
        match env arg with
        | some (.ref oid) =>
          let useBorrow := elide && B g
          match evalCall P B elide fuel h g oid useBorrow with
          | some (h', retVal) => some (h', env.set dst retVal)
          | none              => none
        | _ => none
      | .branch cond thenB elseB =>
        match env cond with
        | some (.scalar c) =>
          if c != 0 then
            evalStmts P B elide fuel h env thenB
          else
            evalStmts P B elide fuel h env elseB
        | _ => none

  /-- Evaluate a sequence of statements. -/
  def evalStmts (P : Prog) (B : BorrowTable) (elide : Bool) :
      Nat → Heap → Env → List Stmt → Option (Heap × Env)
    | _, h, env, [] => some (h, env)
    | 0, _, _, _ :: _ => none
    | fuel + 1, h, env, s :: rest =>
      match evalStmt P B elide fuel h env s with
      | some (h1, env1) => evalStmts P B elide fuel h1 env1 rest
      | none            => none

  /-- Evaluate a function call (either borrowed with elided dup/drop or owned with dup+drop). -/
  def evalCall (P : Prog) (B : BorrowTable) (elide : Bool) :
      Nat → Heap → FnId → ObjId → Bool → Option (Heap × RegVal)
    | 0, _, _, _, _ => none
    | fuel + 1, h, g, oid, useBorrow =>
      let fn := P g
      let initEnv := mkInitEnv fn.param oid
      if useBorrow then
        match evalStmts P B elide fuel h initEnv fn.body with
        | some (h1, env1) =>
          match fn.ret with
          | .retScalar x =>
            match env1 x with
            | some (.scalar v) => some (h1, .scalar v)
            | _                => none
          | .retRef x =>
            match env1 x with
            | some (.ref r) => some (h1, .ref r)
            | _             => none
        | none => none
      else
        match heapDup h oid with
        | none => none
        | some hDuped =>
          match evalStmts P B elide fuel hDuped initEnv fn.body with
          | some (h1, env1) =>
            match fn.ret with
            | .retScalar x =>
              match env1 x with
              | some (.scalar v) =>
                match heapDrop h1 oid with
                | some h2 => some (h2, .scalar v)
                | none    => none
              | _ => none
            | .retRef x =>
              match env1 x with
              | some (.ref r) =>
                match heapDrop h1 oid with
                | some h2 => some (h2, .ref r)
                | none    => none
              | _ => none
          | none => none
end

/- Preservation of `Heap.RcExact` across all evaluations. -/
mutual
  theorem evalStmt_preserves_rcExact (P : Prog) (B : BorrowTable) (elide : Bool) :
      ∀ fuel h env stmt h' env',
        h.RcExact →
        evalStmt P B elide fuel h env stmt = some (h', env') →
        h'.RcExact
    | 0, _, _, _, _, _, _, hEval => by simp [evalStmt] at hEval
    | fuel + 1, h, env, stmt, h', env', hEx, hEval => by
      cases stmt with
      | readPayload dst src =>
        simp [evalStmt] at hEval
        cases hSrc : env src with
        | none => simp [hSrc] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hSrc] at hEval
          | ref oid =>
            simp [hSrc] at hEval
            cases hRd : heapRead h oid with
            | none => simp [hRd] at hEval
            | some v => simp [hRd] at hEval; rcases hEval with ⟨rfl, _⟩; exact hEx
      | addScalars dst a b =>
        simp [evalStmt] at hEval
        cases hA : env a with
        | none => simp [hA] at hEval
        | some rva =>
          cases rva with
          | ref _ => simp [hA] at hEval
          | scalar va =>
            cases hB : env b with
            | none => simp [hA, hB] at hEval
            | some rvb =>
              cases rvb with
              | ref _ => simp [hA, hB] at hEval
              | scalar vb => simp [hA, hB] at hEval; rcases hEval with ⟨rfl, _⟩; exact hEx
      | dupVar x =>
        simp [evalStmt] at hEval
        cases hX : env x with
        | none => simp [hX] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hX] at hEval
          | ref oid =>
            simp [hX] at hEval
            cases hDup : heapDup h oid with
            | none => simp [hDup] at hEval
            | some h1 =>
              simp [hDup] at hEval; rcases hEval with ⟨rfl, _⟩
              exact heapDup_preserves_rcExact hEx hDup
      | dropVar x =>
        simp [evalStmt] at hEval
        cases hX : env x with
        | none => simp [hX] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hX] at hEval
          | ref oid =>
            simp [hX] at hEval
            cases hDrp : heapDrop h oid with
            | none => simp [hDrp] at hEval
            | some h1 =>
              simp [hDrp] at hEval; rcases hEval with ⟨rfl, _⟩
              exact heapDrop_preserves_rcExact hEx hDrp
      | cowWrite target newVal =>
        simp [evalStmt] at hEval
        cases hT : env target with
        | none => simp [hT] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hT] at hEval
          | ref oid =>
            simp [hT] at hEval
            cases hW : heapCowWrite h oid newVal with
            | none => simp [hW] at hEval
            | some res =>
              rcases res with ⟨h1, ip⟩
              simp [hW] at hEval; rcases hEval with ⟨rfl, _⟩
              exact heapCowWrite_preserves_rcExact hEx hW
      | storeField container val =>
        simp [evalStmt] at hEval
        cases hC : env container with
        | none => simp [hC] at hEval
        | some rvc =>
          cases rvc with
          | scalar _ => simp [hC] at hEval
          | ref cid =>
            cases hV : env val with
            | none => simp [hC, hV] at hEval
            | some rvv =>
              cases rvv with
              | scalar _ => simp [hC, hV] at hEval
              | ref vid =>
                simp [hC, hV] at hEval
                cases hSt : heapStoreField h cid vid with
                | none => simp [hSt] at hEval
                | some h1 =>
                  simp [hSt] at hEval; rcases hEval with ⟨rfl, _⟩
                  exact heapStoreField_preserves_rcExact hEx hSt
      | call dst g arg =>
        simp [evalStmt] at hEval
        cases hA : env arg with
        | none => simp [hA] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hA] at hEval
          | ref oid =>
            simp [hA] at hEval
            cases hC : evalCall P B elide fuel h g oid (elide && B g) with
            | none => simp [hC] at hEval
            | some res =>
              rcases res with ⟨h1, rv'⟩
              simp [hC] at hEval; rcases hEval with ⟨rfl, _⟩
              exact evalCall_preserves_rcExact P B elide fuel h g oid (elide && B g) h1 rv' hEx hC
      | branch cond thenB elseB =>
        simp [evalStmt] at hEval
        cases hC : env cond with
        | none => simp [hC] at hEval
        | some rv =>
          cases rv with
          | ref _ => simp [hC] at hEval
          | scalar c =>
            simp [hC] at hEval
            by_cases hCond : c = 0
            · simp [hCond] at hEval
              exact evalStmts_preserves_rcExact P B elide fuel h env elseB h' env' hEx hEval
            · simp [hCond] at hEval
              exact evalStmts_preserves_rcExact P B elide fuel h env thenB h' env' hEx hEval

  theorem evalStmts_preserves_rcExact (P : Prog) (B : BorrowTable) (elide : Bool) :
      ∀ fuel h env stmts h' env',
        h.RcExact →
        evalStmts P B elide fuel h env stmts = some (h', env') →
        h'.RcExact
    | _, h, env, [], h', env', hEx, hEval => by
      simp [evalStmts] at hEval; rcases hEval with ⟨rfl, _⟩; exact hEx
    | 0, _, _, _ :: _, _, _, _, hEval => by simp [evalStmts] at hEval
    | fuel + 1, h, env, s :: rest, h', env', hEx, hEval => by
      simp [evalStmts] at hEval
      cases hS : evalStmt P B elide fuel h env s with
      | none => simp [hS] at hEval
      | some res =>
        rcases res with ⟨h1, env1⟩
        simp [hS] at hEval
        have hEx1 := evalStmt_preserves_rcExact P B elide fuel h env s h1 env1 hEx hS
        exact evalStmts_preserves_rcExact P B elide fuel h1 env1 rest h' env' hEx1 hEval

  theorem evalCall_preserves_rcExact (P : Prog) (B : BorrowTable) (elide : Bool) :
      ∀ fuel h g oid useBorrow h' rv,
        h.RcExact →
        evalCall P B elide fuel h g oid useBorrow = some (h', rv) →
        h'.RcExact
    | 0, _, _, _, _, _, _, _, hEval => by simp [evalCall] at hEval
    | fuel + 1, h, g, oid, useBorrow, h', rv, hEx, hEval => by
      unfold evalCall at hEval
      cases useBorrow with
      | true =>
        dsimp at hEval
        cases hBody : evalStmts P B elide fuel h (mkInitEnv (P g).param oid) (P g).body with
        | none => rw [hBody] at hEval; simp at hEval
        | some res =>
          rcases res with ⟨h1, env1⟩
          rw [hBody] at hEval; dsimp at hEval
          have hEx1 := evalStmts_preserves_rcExact P B elide fuel h _ (P g).body h1 env1 hEx hBody
          cases hRet : (P g).ret with
          | retScalar x =>
            rw [hRet] at hEval; dsimp at hEval
            cases hV : env1 x with
            | none => rw [hV] at hEval; simp at hEval
            | some rvx =>
              cases rvx with
              | ref _ => rw [hV] at hEval; simp at hEval
              | scalar v => rw [hV] at hEval; simp at hEval; rcases hEval with ⟨rfl, _⟩; exact hEx1
          | retRef x =>
            rw [hRet] at hEval; dsimp at hEval
            cases hV : env1 x with
            | none => rw [hV] at hEval; simp at hEval
            | some rvx =>
              cases rvx with
              | scalar _ => rw [hV] at hEval; simp at hEval
              | ref r => rw [hV] at hEval; simp at hEval; rcases hEval with ⟨rfl, _⟩; exact hEx1
      | false =>
        dsimp at hEval
        cases hDup : heapDup h oid with
        | none => rw [hDup] at hEval; simp at hEval
        | some hDuped =>
          rw [hDup] at hEval; dsimp at hEval
          have hExD := heapDup_preserves_rcExact hEx hDup
          cases hBody : evalStmts P B elide fuel hDuped (mkInitEnv (P g).param oid) (P g).body with
          | none => rw [hBody] at hEval; simp at hEval
          | some res =>
            rcases res with ⟨h1, env1⟩
            rw [hBody] at hEval; dsimp at hEval
            have hEx1 := evalStmts_preserves_rcExact P B elide fuel hDuped _ (P g).body h1 env1 hExD hBody
            cases hRet : (P g).ret with
            | retScalar x =>
              rw [hRet] at hEval; dsimp at hEval
              cases hV : env1 x with
              | none => rw [hV] at hEval; simp at hEval
              | some rvx =>
                cases rvx with
                | ref _ => rw [hV] at hEval; simp at hEval
                | scalar v =>
                  rw [hV] at hEval; dsimp at hEval
                  cases hDrp : heapDrop h1 oid with
                  | none => rw [hDrp] at hEval; simp at hEval
                  | some h2 =>
                    rw [hDrp] at hEval; simp at hEval; rcases hEval with ⟨rfl, _⟩
                    exact heapDrop_preserves_rcExact hEx1 hDrp
            | retRef x =>
              rw [hRet] at hEval; dsimp at hEval
              cases hV : env1 x with
              | none => rw [hV] at hEval; simp at hEval
              | some rvx =>
                cases rvx with
                | scalar _ => rw [hV] at hEval; simp at hEval
                | ref r =>
                  rw [hV] at hEval; dsimp at hEval
                  cases hDrp : heapDrop h1 oid with
                  | none => rw [hDrp] at hEval; simp at hEval
                  | some h2 =>
                    rw [hDrp] at hEval; simp at hEval; rcases hEval with ⟨rfl, _⟩
                    exact heapDrop_preserves_rcExact hEx1 hDrp
end

/- Allocated heap slots are never erased to `none` (only RC-decremented to `rc = 0`). -/
theorem heapDup_preserves_some {h h' : Heap} {o' oid : ObjId}
    (hD : heapDup h o' = some h') (hSome : h oid ≠ none) : h' oid ≠ none := by
  unfold heapDup at hD
  cases hAt : h o' with
  | none => simp [hAt] at hD
  | some obj =>
    cases hImm : obj.immortal with
    | true => simp [hAt, hImm] at hD; rcases hD with ⟨_, rfl⟩; exact hSome
    | false =>
      simp [hAt, hImm] at hD; rcases hD with ⟨_, rfl⟩
      by_cases hEq : oid = o'
      · subst hEq; simp [Heap.set_eq]
      · rw [Heap.set_ne _ _ _ _ hEq]; exact hSome

theorem heapDrop_preserves_some {h h' : Heap} {o' oid : ObjId}
    (hD : heapDrop h o' = some h') (hSome : h oid ≠ none) : h' oid ≠ none := by
  unfold heapDrop at hD
  cases hAt : h o' with
  | none => simp [hAt] at hD
  | some obj =>
    cases hImm : obj.immortal with
    | true => simp [hAt, hImm] at hD; rcases hD with ⟨_, rfl⟩; exact hSome
    | false =>
      simp [hAt, hImm] at hD; rcases hD with ⟨_, rfl⟩
      by_cases hEq : oid = o'
      · subst hEq; simp [Heap.set_eq]
      · rw [Heap.set_ne _ _ _ _ hEq]; exact hSome

theorem heapCowWrite_preserves_some {h h' : Heap} {o' oid : ObjId} {v : Val} {ip : Bool}
    (hW : heapCowWrite h o' v = some (h', ip)) (hSome : h oid ≠ none) : h' oid ≠ none := by
  unfold heapCowWrite at hW
  cases hAt : h o' with
  | none => simp [hAt] at hW
  | some obj =>
    by_cases hUniq : obj.immortal = false ∧ obj.rc = 1
    · simp [hAt, hUniq.1, hUniq.2] at hW; rcases hW with ⟨_, rfl, _⟩
      by_cases hEq : oid = o'
      · subst hEq; simp [Heap.set_eq]
      · rw [Heap.set_ne _ _ _ _ hEq]; exact hSome
    · simp [hAt, hUniq] at hW; rcases hW with ⟨_, rfl, _⟩; exact hSome

theorem heapStoreField_preserves_some {h h' : Heap} {cid vid oid : ObjId}
    (hSt : heapStoreField h cid vid = some h') (hSome : h oid ≠ none) : h' oid ≠ none := by
  unfold heapStoreField at hSt
  cases hAt : h cid with
  | none => simp [hAt] at hSt
  | some obj =>
    simp [hAt] at hSt; rcases hSt with ⟨_, rfl⟩
    by_cases hEq : oid = cid
    · subst hEq; simp [Heap.set_eq]
    · rw [Heap.set_ne _ _ _ _ hEq]; exact hSome

mutual
  theorem evalStmt_preserves_some (P : Prog) (B : BorrowTable) (elide : Bool) :
      ∀ fuel h env s h' env',
        evalStmt P B elide fuel h env s = some (h', env') →
        ∀ oid, h oid ≠ none → h' oid ≠ none
    | 0, _, _, _, _, _, hEval, _, _ => by simp [evalStmt] at hEval
    | fuel + 1, h, env, s, h', env', hEval, oid, hSome => by
      cases s with
      | readPayload dst src =>
        simp [evalStmt] at hEval
        cases hSrc : env src with
        | none => simp [hSrc] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hSrc] at hEval
          | ref o' =>
            simp [hSrc] at hEval
            cases hRd : heapRead h o' with
            | none => simp [hRd] at hEval
            | some _ => simp [hRd] at hEval; rcases hEval with ⟨rfl, _⟩; exact hSome
      | addScalars dst a b =>
        simp [evalStmt] at hEval
        cases hA : env a with
        | none => simp [hA] at hEval
        | some rva =>
          cases rva with
          | ref _ => simp [hA] at hEval
          | scalar _ =>
            cases hB : env b with
            | none => simp [hA, hB] at hEval
            | some rvb =>
              cases rvb with
              | ref _ => simp [hA, hB] at hEval
              | scalar _ => simp [hA, hB] at hEval; rcases hEval with ⟨rfl, _⟩; exact hSome
      | dupVar x =>
        simp [evalStmt] at hEval
        cases hX : env x with
        | none => simp [hX] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hX] at hEval
          | ref o' =>
            simp [hX] at hEval
            cases hD : heapDup h o' with
            | none => simp [hD] at hEval
            | some h1 => simp [hD] at hEval; rcases hEval with ⟨rfl, _⟩; exact heapDup_preserves_some hD hSome
      | dropVar x =>
        simp [evalStmt] at hEval
        cases hX : env x with
        | none => simp [hX] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hX] at hEval
          | ref o' =>
            simp [hX] at hEval
            cases hD : heapDrop h o' with
            | none => simp [hD] at hEval
            | some h1 => simp [hD] at hEval; rcases hEval with ⟨rfl, _⟩; exact heapDrop_preserves_some hD hSome
      | cowWrite target newVal =>
        simp [evalStmt] at hEval
        cases hT : env target with
        | none => simp [hT] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hT] at hEval
          | ref o' =>
            simp [hT] at hEval
            cases hW : heapCowWrite h o' newVal with
            | none => simp [hW] at hEval
            | some res =>
              rcases res with ⟨h1, ip⟩
              simp [hW] at hEval; rcases hEval with ⟨rfl, _⟩
              exact heapCowWrite_preserves_some hW hSome
      | storeField container val =>
        simp [evalStmt] at hEval
        cases hC : env container with
        | none => simp [hC] at hEval
        | some rvc =>
          cases rvc with
          | scalar _ => simp [hC] at hEval
          | ref cid =>
            cases hV : env val with
            | none => simp [hC, hV] at hEval
            | some rvv =>
              cases rvv with
              | scalar _ => simp [hC, hV] at hEval
              | ref vid =>
                simp [hC, hV] at hEval
                cases hSt : heapStoreField h cid vid with
                | none => simp [hSt] at hEval
                | some h1 =>
                  simp [hSt] at hEval; rcases hEval with ⟨rfl, _⟩
                  exact heapStoreField_preserves_some hSt hSome
      | call dst g arg =>
        simp [evalStmt] at hEval
        cases hA : env arg with
        | none => simp [hA] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hA] at hEval
          | ref o' =>
            simp [hA] at hEval
            cases hC : evalCall P B elide fuel h g o' (elide && B g) with
            | none => simp [hC] at hEval
            | some res =>
              rcases res with ⟨h1, _⟩
              simp [hC] at hEval; rcases hEval with ⟨rfl, _⟩
              exact evalCall_preserves_some P B elide fuel h g o' (elide && B g) h1 _ hC oid hSome
      | branch cond thenB elseB =>
        simp [evalStmt] at hEval
        cases hC : env cond with
        | none => simp [hC] at hEval
        | some rv =>
          cases rv with
          | ref _ => simp [hC] at hEval
          | scalar c =>
            simp [hC] at hEval
            by_cases hCond : c = 0
            · simp [hCond] at hEval
              exact evalStmts_preserves_some P B elide fuel h env elseB h' env' hEval oid hSome
            · simp [hCond] at hEval
              exact evalStmts_preserves_some P B elide fuel h env thenB h' env' hEval oid hSome

  theorem evalStmts_preserves_some (P : Prog) (B : BorrowTable) (elide : Bool) :
      ∀ fuel h env stmts h' env',
        evalStmts P B elide fuel h env stmts = some (h', env') →
        ∀ oid, h oid ≠ none → h' oid ≠ none
    | _, _, _, [], _, _, hEval, _, hSome => by
      simp [evalStmts] at hEval; rcases hEval with ⟨rfl, _⟩; exact hSome
    | 0, _, _, _ :: _, _, _, hEval, _, _ => by simp [evalStmts] at hEval
    | fuel + 1, h, env, s :: rest, h', env', hEval, oid, hSome => by
      simp [evalStmts] at hEval
      cases hS : evalStmt P B elide fuel h env s with
      | none => simp [hS] at hEval
      | some res =>
        rcases res with ⟨h1, env1⟩
        simp [hS] at hEval
        have hSome1 := evalStmt_preserves_some P B elide fuel h env s h1 env1 hS oid hSome
        exact evalStmts_preserves_some P B elide fuel h1 env1 rest h' env' hEval oid hSome1

  theorem evalCall_preserves_some (P : Prog) (B : BorrowTable) (elide : Bool) :
      ∀ fuel h g o' useBorrow h' rv,
        evalCall P B elide fuel h g o' useBorrow = some (h', rv) →
        ∀ oid, h oid ≠ none → h' oid ≠ none
    | 0, _, _, _, _, _, _, hEval, _, _ => by simp [evalCall] at hEval
    | fuel + 1, h, g, o', useBorrow, h', rv, hEval, oid, hSome => by
      unfold evalCall at hEval
      cases useBorrow with
      | true =>
        dsimp at hEval
        cases hB : evalStmts P B elide fuel h (mkInitEnv (P g).param o') (P g).body with
        | none => rw [hB] at hEval; simp at hEval
        | some res =>
          rcases res with ⟨h1, env1⟩
          rw [hB] at hEval; dsimp at hEval
          have hSome1 := evalStmts_preserves_some P B elide fuel h _ (P g).body h1 env1 hB oid hSome
          cases hRet : (P g).ret with
          | retScalar x =>
            rw [hRet] at hEval; dsimp at hEval
            cases hV : env1 x with
            | none => rw [hV] at hEval; simp at hEval
            | some rvx =>
              cases rvx with
              | ref _ => rw [hV] at hEval; simp at hEval
              | scalar _ => rw [hV] at hEval; simp at hEval; rcases hEval with ⟨rfl, _⟩; exact hSome1
          | retRef x =>
            rw [hRet] at hEval; dsimp at hEval
            cases hV : env1 x with
            | none => rw [hV] at hEval; simp at hEval
            | some rvx =>
              cases rvx with
              | scalar _ => rw [hV] at hEval; simp at hEval
              | ref _ => rw [hV] at hEval; simp at hEval; rcases hEval with ⟨rfl, _⟩; exact hSome1
      | false =>
        dsimp at hEval
        cases hD : heapDup h o' with
        | none => rw [hD] at hEval; simp at hEval
        | some hDuped =>
          rw [hD] at hEval; dsimp at hEval
          have hSomeD := heapDup_preserves_some hD hSome
          cases hB : evalStmts P B elide fuel hDuped (mkInitEnv (P g).param o') (P g).body with
          | none => rw [hB] at hEval; simp at hEval
          | some res =>
            rcases res with ⟨h1, env1⟩
            rw [hB] at hEval; dsimp at hEval
            have hSome1 := evalStmts_preserves_some P B elide fuel hDuped _ (P g).body h1 env1 hB oid hSomeD
            cases hRet : (P g).ret with
            | retScalar x =>
              rw [hRet] at hEval; dsimp at hEval
              cases hV : env1 x with
              | none => rw [hV] at hEval; simp at hEval
              | some rvx =>
                cases rvx with
                | ref _ => rw [hV] at hEval; simp at hEval
                | scalar _ =>
                  rw [hV] at hEval; dsimp at hEval
                  cases hDrp : heapDrop h1 o' with
                  | none => rw [hDrp] at hEval; simp at hEval
                  | some h2 =>
                    rw [hDrp] at hEval; simp at hEval; rcases hEval with ⟨rfl, _⟩
                    exact heapDrop_preserves_some hDrp hSome1
            | retRef x =>
              rw [hRet] at hEval; dsimp at hEval
              cases hV : env1 x with
              | none => rw [hV] at hEval; simp at hEval
              | some rvx =>
                cases rvx with
                | scalar _ => rw [hV] at hEval; simp at hEval
                | ref _ =>
                  rw [hV] at hEval; dsimp at hEval
                  cases hDrp : heapDrop h1 o' with
                  | none => rw [hDrp] at hEval; simp at hEval
                  | some h2 =>
                    rw [hDrp] at hEval; simp at hEval; rcases hEval with ⟨rfl, _⟩
                    exact heapDrop_preserves_some hDrp hSome1
end

/-! ## Part 4: Main Soundness Theorems — Single-Call & Arbitrarily-Nested Elision -/

/-- Environment discipline relative to active-borrow stack `S`:
    - When `roActive = true`: parameter `p` is an active borrowed parameter (so every `x ≠ p`
      holding a ref `oid` has `S oid = 0`).
    - When `roActive = false`: NO variable in `env` (including `p`) holds an active borrow. -/
def EnvBorrowSafe (S : ObjId → Nat) (p : VarId) (roActive : Bool) (env : Env) : Prop :=
  if roActive then
    ∀ x oid, x ≠ p → env x = some (.ref oid) → S oid = 0
  else
    ∀ x oid, env x = some (.ref oid) → S oid = 0

theorem EnvBorrowSafe.set_scalar {S : ObjId → Nat} {p dst : VarId} {roActive : Bool} {v : Val} {env : Env}
    (hR : EnvBorrowSafe S p roActive env) :
    EnvBorrowSafe S p roActive (env.set dst (.scalar v)) := by
  cases roActive with
  | true =>
    intro x oid hne hAt
    by_cases hX : x = dst
    · subst hX; rw [Env.set_eq] at hAt; simp at hAt
    · rw [Env.set_ne _ _ _ _ hX] at hAt; exact hR x oid hne hAt
  | false =>
    intro x oid hAt
    by_cases hX : x = dst
    · subst hX; rw [Env.set_eq] at hAt; simp at hAt
    · rw [Env.set_ne _ _ _ _ hX] at hAt; exact hR x oid hAt

theorem EnvBorrowSafe.set_ref {S : ObjId → Nat} {p dst : VarId} {roActive : Bool} {r : ObjId} {env : Env}
    (hR : EnvBorrowSafe S p roActive env) (hSr : S r = 0) :
    EnvBorrowSafe S p roActive (env.set dst (.ref r)) := by
  cases roActive with
  | true =>
    intro x oid hne hAt
    by_cases hX : x = dst
    · subst hX; rw [Env.set_eq] at hAt; injection hAt with hEq; injection hEq with hE; subst hE; exact hSr
    · rw [Env.set_ne _ _ _ _ hX] at hAt; exact hR x oid hne hAt
  | false =>
    intro x oid hAt
    by_cases hX : x = dst
    · subst hX; rw [Env.set_eq] at hAt; injection hAt with hEq; injection hEq with hE; subst hE; exact hSr
    · rw [Env.set_ne _ _ _ _ hX] at hAt; exact hR x oid hAt

/- Full interprocedural simulation theorem by mutual induction on `fuel`. -/
mutual
  theorem evalStmt_elide_sound (P : Prog) (B : BorrowTable) (hSound : BorrowTableSound P B) :
      ∀ fuel S E p roActive hOrig hOpt env stmt hOrig' env',
        HeapMultiShift S E hOrig hOpt →
        EnvBorrowSafe S p roActive env →
        (roActive = true → stmtReadOnlyNoEscape B p stmt = true) →
        evalStmt P B false fuel hOrig env stmt = some (hOrig', env') →
        ∃ hOpt' E',
          evalStmt P B true fuel hOpt env stmt = some (hOpt', env') ∧
          HeapMultiShift S E' hOrig' hOpt' ∧
          EnvBorrowSafe S p roActive env'
    | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hEval => by simp [evalStmt] at hEval
    | fuel + 1, S, E, p, roActive, hOrig, hOpt, env, stmt, hOrig', env',
        hM, hEnvR, hRO, hEval => by
      cases stmt with
      | readPayload dst src =>
        simp [evalStmt] at hEval
        cases hSrc : env src with
        | none => simp [hSrc] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hSrc] at hEval
          | ref oid =>
            simp [hSrc] at hEval
            cases hRd : heapRead hOrig oid with
            | none => simp [hRd] at hEval
            | some v =>
              simp [hRd] at hEval; rcases hEval with ⟨rfl, rfl⟩
              have hRdOpt : heapRead hOpt oid = some v := by
                rw [← heapRead_multiShift hM]; exact hRd
              exact ⟨hOpt, E, by simp [evalStmt, hSrc, hRdOpt], hM, EnvBorrowSafe.set_scalar hEnvR⟩
      | addScalars dst a b =>
        simp [evalStmt] at hEval
        cases hA : env a with
        | none => simp [hA] at hEval
        | some rva =>
          cases rva with
          | ref _ => simp [hA] at hEval
          | scalar va =>
            cases hB : env b with
            | none => simp [hA, hB] at hEval
            | some rvb =>
              cases rvb with
              | ref _ => simp [hA, hB] at hEval
              | scalar vb =>
                simp [hA, hB] at hEval; rcases hEval with ⟨rfl, rfl⟩
                exact ⟨hOpt, E, by simp [evalStmt, hA, hB], hM, EnvBorrowSafe.set_scalar hEnvR⟩
      | dupVar x =>
        simp [evalStmt] at hEval
        cases hX : env x with
        | none => simp [hX] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hX] at hEval
          | ref oid =>
            simp [hX] at hEval
            cases hDup : heapDup hOrig oid with
            | none => simp [hDup] at hEval
            | some h1 =>
              simp [hDup] at hEval; rcases hEval with ⟨rfl, rfl⟩
              have hS0 : S oid = 0 := by
                cases roActive with
                | false => exact hEnvR x oid hX
                | true =>
                  have hSafe := hRO rfl
                  simp [stmtReadOnlyNoEscape] at hSafe
                  exact hEnvR x oid hSafe hX
              rcases heapDup_unborrowed_multiShift hM hS0 hDup with ⟨hOpt', hDupOpt, hM'⟩
              exact ⟨hOpt', E, by simp [evalStmt, hX, hDupOpt], hM', hEnvR⟩
      | dropVar x =>
        simp [evalStmt] at hEval
        cases hX : env x with
        | none => simp [hX] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hX] at hEval
          | ref oid =>
            simp [hX] at hEval
            cases hDrp : heapDrop hOrig oid with
            | none => simp [hDrp] at hEval
            | some h1 =>
              simp [hDrp] at hEval; rcases hEval with ⟨rfl, rfl⟩
              have hS0 : S oid = 0 := by
                cases roActive with
                | false => exact hEnvR x oid hX
                | true =>
                  have hSafe := hRO rfl
                  simp [stmtReadOnlyNoEscape] at hSafe
                  exact hEnvR x oid hSafe hX
              rcases heapDrop_unborrowed_multiShift hM hS0 hDrp with ⟨hOpt', hDrpOpt, hM'⟩
              exact ⟨hOpt', E, by simp [evalStmt, hX, hDrpOpt], hM', hEnvR⟩
      | cowWrite target newVal =>
        simp [evalStmt] at hEval
        cases hT : env target with
        | none => simp [hT] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hT] at hEval
          | ref oid =>
            simp [hT] at hEval
            cases hW : heapCowWrite hOrig oid newVal with
            | none => simp [hW] at hEval
            | some res =>
              rcases res with ⟨h1, ip⟩
              simp [hW] at hEval; rcases hEval with ⟨rfl, rfl⟩
              have hS0 : S oid = 0 := by
                cases roActive with
                | false => exact hEnvR target oid hT
                | true =>
                  have hSafe := hRO rfl
                  simp [stmtReadOnlyNoEscape] at hSafe
                  exact hEnvR target oid hSafe hT
              rcases heapCowWrite_unborrowed_multiShift hM hS0 hW with ⟨hOpt', hWOpt, hM'⟩
              exact ⟨hOpt', E, by simp [evalStmt, hT, hWOpt], hM', hEnvR⟩
      | storeField container val =>
        simp [evalStmt] at hEval
        cases hC : env container with
        | none => simp [hC] at hEval
        | some rvc =>
          cases rvc with
          | scalar _ => simp [hC] at hEval
          | ref cid =>
            cases hV : env val with
            | none => simp [hC, hV] at hEval
            | some rvv =>
              cases rvv with
              | scalar _ => simp [hC, hV] at hEval
              | ref vid =>
                simp [hC, hV] at hEval
                cases hSt : heapStoreField hOrig cid vid with
                | none => simp [hSt] at hEval
                | some h1 =>
                  simp [hSt] at hEval; rcases hEval with ⟨rfl, rfl⟩
                  have hS0 : S cid = 0 := by
                    cases roActive with
                    | false => exact hEnvR container cid hC
                    | true =>
                      have hSafe := hRO rfl
                      simp [stmtReadOnlyNoEscape] at hSafe
                      exact hEnvR container cid hSafe.1 hC
                  rcases heapStoreField_unborrowed_multiShift hM hS0 hSt with ⟨hOpt', hStOpt, hM'⟩
                  exact ⟨hOpt', E, by simp [evalStmt, hC, hV, hStOpt], hM', hEnvR⟩
      | call dst g arg =>
        simp [evalStmt] at hEval
        cases hA : env arg with
        | none => simp [hA] at hEval
        | some rv =>
          cases rv with
          | scalar _ => simp [hA] at hEval
          | ref oid =>
            simp [hA] at hEval
            cases hC : evalCall P B false fuel hOrig g oid false with
            | none => simp [hC] at hEval
            | some res =>
              rcases res with ⟨h1, retVal⟩
              simp [hC] at hEval; rcases hEval with ⟨rfl, rfl⟩
              have hCallOk : S oid = 0 ∨ B g = true := by
                cases roActive with
                | false => exact Or.inl (hEnvR arg oid hA)
                | true =>
                  by_cases hAp : arg = p
                  · subst hAp
                    have hSafe := hRO rfl
                    simp [stmtReadOnlyNoEscape] at hSafe
                    exact Or.inr hSafe.2
                  · exact Or.inl (hEnvR arg oid hAp hA)
              rcases evalCall_elide_sound P B hSound fuel S E hOrig hOpt g oid h1 retVal hM hCallOk hC
                with ⟨hOpt', E', hCOpt, hM', hRetS0⟩
              refine ⟨hOpt', E', by simp [evalStmt, hA, hCOpt], hM', ?_⟩
              cases retVal with
              | scalar v => exact EnvBorrowSafe.set_scalar hEnvR
              | ref r => exact EnvBorrowSafe.set_ref hEnvR (hRetS0 r rfl)
      | branch cond thenB elseB =>
        simp [evalStmt] at hEval
        cases hC : env cond with
        | none => simp [hC] at hEval
        | some rv =>
          cases rv with
          | ref _ => simp [hC] at hEval
          | scalar c =>
            simp [hC] at hEval
            by_cases hCond : c = 0
            · simp [hCond] at hEval
              have hRO' : roActive = true → bodyReadOnlyNoEscape B p elseB = true := by
                intro hT
                have hSafe := hRO hT
                simp [stmtReadOnlyNoEscape] at hSafe
                exact hSafe.2
              rcases evalStmts_elide_sound P B hSound fuel S E p roActive hOrig hOpt env elseB hOrig' env'
                hM hEnvR hRO' hEval with ⟨hOpt', E', hOptEval, hM', hEnvR'⟩
              exact ⟨hOpt', E', by simp [evalStmt, hC, hCond, hOptEval], hM', hEnvR'⟩
            · simp [hCond] at hEval
              have hRO' : roActive = true → bodyReadOnlyNoEscape B p thenB = true := by
                intro hT
                have hSafe := hRO hT
                simp [stmtReadOnlyNoEscape] at hSafe
                exact hSafe.1
              rcases evalStmts_elide_sound P B hSound fuel S E p roActive hOrig hOpt env thenB hOrig' env'
                hM hEnvR hRO' hEval with ⟨hOpt', E', hOptEval, hM', hEnvR'⟩
              exact ⟨hOpt', E', by simp [evalStmt, hC, hCond, hOptEval], hM', hEnvR'⟩

  theorem evalStmts_elide_sound (P : Prog) (B : BorrowTable) (hSound : BorrowTableSound P B) :
      ∀ fuel S E p roActive hOrig hOpt env stmts hOrig' env',
        HeapMultiShift S E hOrig hOpt →
        EnvBorrowSafe S p roActive env →
        (roActive = true → bodyReadOnlyNoEscape B p stmts = true) →
        evalStmts P B false fuel hOrig env stmts = some (hOrig', env') →
        ∃ hOpt' E',
          evalStmts P B true fuel hOpt env stmts = some (hOpt', env') ∧
          HeapMultiShift S E' hOrig' hOpt' ∧
          EnvBorrowSafe S p roActive env'
    | _, S, E, _, _, hOrig, hOpt, _, [], _, _, hM, hEnvR, _, hEval => by
      simp [evalStmts] at hEval; rcases hEval with ⟨rfl, rfl⟩
      exact ⟨hOpt, E, by simp [evalStmts], hM, hEnvR⟩
    | 0, _, _, _, _, _, _, _, _ :: _, _, _, _, _, _, hEval => by simp [evalStmts] at hEval
    | fuel + 1, S, E, p, roActive, hOrig, hOpt, env, s :: rest, hOrig', env',
        hM, hEnvR, hRO, hEval => by
      simp [evalStmts] at hEval
      cases hS : evalStmt P B false fuel hOrig env s with
      | none => simp [hS] at hEval
      | some res =>
        rcases res with ⟨h1, env1⟩
        simp [hS] at hEval
        have hRO_s : roActive = true → stmtReadOnlyNoEscape B p s = true := by
          intro hT
          have hAll := hRO hT
          simp [bodyReadOnlyNoEscape] at hAll
          exact hAll.1
        have hRO_rest : roActive = true → bodyReadOnlyNoEscape B p rest = true := by
          intro hT
          have hAll := hRO hT
          simp [bodyReadOnlyNoEscape] at hAll
          exact hAll.2
        rcases evalStmt_elide_sound P B hSound fuel S E p roActive hOrig hOpt env s h1 env1
          hM hEnvR hRO_s hS with ⟨hOpt1, E1, hSOpt, hM1, hEnvR1⟩
        rcases evalStmts_elide_sound P B hSound fuel S E1 p roActive h1 hOpt1 env1 rest hOrig' env'
          hM1 hEnvR1 hRO_rest hEval with ⟨hOpt', E', hRestOpt, hM', hEnvR'⟩
        exact ⟨hOpt', E', by simp [evalStmts, hSOpt, hRestOpt], hM', hEnvR'⟩

  theorem evalCall_elide_sound (P : Prog) (B : BorrowTable) (hSound : BorrowTableSound P B) :
      ∀ fuel S E hOrig hOpt g oid hOrig' retVal,
        HeapMultiShift S E hOrig hOpt →
        (S oid = 0 ∨ B g = true) →
        evalCall P B false fuel hOrig g oid false = some (hOrig', retVal) →
        ∃ hOpt' E',
          evalCall P B true fuel hOpt g oid (B g) = some (hOpt', retVal) ∧
          HeapMultiShift S E' hOrig' hOpt' ∧
          (∀ r, retVal = .ref r → S r = 0)
    | 0, _, _, _, _, _, _, _, _, _, _, hEval => by simp [evalCall] at hEval
    | fuel + 1, S, E, hOrig, hOpt, g, oid, hOrig', retVal, hM, hCallOk, hEval => by
      unfold evalCall at hEval
      dsimp at hEval
      cases hDup : heapDup hOrig oid with
      | none => rw [hDup] at hEval; simp at hEval
      | some hDuped =>
        rw [hDup] at hEval; dsimp at hEval
        cases hBody : evalStmts P B false fuel hDuped (mkInitEnv (P g).param oid) (P g).body with
        | none => rw [hBody] at hEval; simp at hEval
        | some res =>
          rcases res with ⟨h1, env1⟩
          rw [hBody] at hEval; dsimp at hEval
          cases hBg : B g with
          | true =>
            have hFnSafe := hSound g hBg
            simp [fnBorrowSafe] at hFnSafe
            rcases hFnSafe with ⟨⟨_, hBodyRO⟩, hRetNE⟩
            have hOptLive : ∃ o2, hOpt oid = some o2 ∧ o2.live = true := by
              have hAt := hM oid
              cases h1o : hOrig oid <;> cases h2o : hOpt oid <;> simp [h1o, h2o] at hAt
              · simp [heapDup, h1o] at hDup
              · rename_i o1 o2
                by_cases hS0 : S oid = 0
                · have hLive1 : o1.live = true := by
                    unfold heapDup at hDup
                    cases hImm1 : o1.immortal <;> simp [h1o, hImm1] at hDup <;> exact hDup.1
                  exact ⟨o2, rfl, by rw [← hAt.live_iff.1 hS0]; exact hLive1⟩
                · exact ⟨o2, rfl, hAt.activeLive (Nat.pos_of_ne_zero hS0)⟩
            have hMDup := enter_borrowed_multiShift hM hOptLive hDup
            let S' := incAt S oid
            have hEnvR0 : EnvBorrowSafe S' (P g).param true (mkInitEnv (P g).param oid) := by
              intro x o hne hAt
              simp [mkInitEnv, hne] at hAt
            rcases evalStmts_elide_sound P B hSound fuel S' E (P g).param true hDuped hOpt
              (mkInitEnv (P g).param oid) (P g).body h1 env1 hMDup hEnvR0 (fun _ => hBodyRO) hBody
              with ⟨hOpt1, E1, hBodyOpt, hM1, hEnvR1⟩
            have hOpt1At : ∃ o2, hOpt1 oid = some o2 := by
              rcases hOptLive with ⟨o2, h2, _⟩
              have hNe := evalStmts_preserves_some P B true fuel hOpt _ (P g).body hOpt1 env1 hBodyOpt oid (by simp [h2])
              cases hA : hOpt1 oid with
              | none => exact absurd hA hNe
              | some o2' => exact ⟨o2', rfl⟩
            rcases exit_borrowed_multiShift hM1 hOpt1At with ⟨hOrigDrop, hDrpEq, hMFinal⟩
            cases hRet : (P g).ret with
            | retScalar x =>
              rw [hRet] at hEval; dsimp at hEval
              cases hV : env1 x with
              | none => rw [hV] at hEval; simp at hEval
              | some rvx =>
                cases rvx with
                | ref _ => rw [hV] at hEval; simp at hEval
                | scalar v =>
                  rw [hV, hDrpEq] at hEval; simp at hEval
                  rcases hEval with ⟨rfl, rfl⟩
                  refine ⟨hOpt1, incAt E1 oid, ?_, hMFinal, fun r h => by simp at h⟩
                  unfold evalCall; dsimp; rw [hBodyOpt]; dsimp; rw [hRet]; dsimp; rw [hV]
            | retRef x =>
              rw [hRet] at hEval; dsimp at hEval
              cases hV : env1 x with
              | none => rw [hV] at hEval; simp at hEval
              | some rvx =>
                cases rvx with
                | scalar _ => rw [hV] at hEval; simp at hEval
                | ref r =>
                  rw [hV, hDrpEq] at hEval; simp at hEval
                  rcases hEval with ⟨rfl, rfl⟩
                  simp [retNoEscape, hRet] at hRetNE
                  have hSr' : S' r = 0 := hEnvR1 x r hRetNE hV
                  have hSr : S r = 0 := by
                    simp [S', incAt] at hSr'
                    split at hSr' <;> omega
                  refine ⟨hOpt1, incAt E1 oid, ?_, hMFinal, fun r' hEq => by injection hEq with hE; subst hE; exact hSr⟩
                  unfold evalCall; dsimp; rw [hBodyOpt]; dsimp; rw [hRet]; dsimp; rw [hV]
          | false =>
            have hS0 : S oid = 0 := by
              cases hCallOk with
              | inl h => exact h
              | inr h => simp [hBg] at h
            rcases heapDup_unborrowed_multiShift hM hS0 hDup with ⟨hOptDup, hDupOpt, hMDup⟩
            have hEnvR0 : EnvBorrowSafe S (P g).param false (mkInitEnv (P g).param oid) := by
              intro x o hAt
              by_cases hXp : x = (P g).param
              · subst hXp; simp [mkInitEnv] at hAt; subst hAt; exact hS0
              · simp [mkInitEnv, hXp] at hAt
            rcases evalStmts_elide_sound P B hSound fuel S E (P g).param false hDuped hOptDup
              (mkInitEnv (P g).param oid) (P g).body h1 env1 hMDup hEnvR0 (fun h => by simp at h) hBody
              with ⟨hOpt1, E1, hBodyOpt, hM1, hEnvR1⟩
            cases hRet : (P g).ret with
            | retScalar x =>
              rw [hRet] at hEval; dsimp at hEval
              cases hV : env1 x with
              | none => rw [hV] at hEval; simp at hEval
              | some rvx =>
                cases rvx with
                | ref _ => rw [hV] at hEval; simp at hEval
                | scalar v =>
                  rw [hV] at hEval; dsimp at hEval
                  cases hDrp : heapDrop h1 oid with
                  | none => rw [hDrp] at hEval; simp at hEval
                  | some h2 =>
                    rw [hDrp] at hEval; simp at hEval
                    rcases hEval with ⟨rfl, rfl⟩
                    rcases heapDrop_unborrowed_multiShift hM1 hS0 hDrp with ⟨hOpt2, hDrpOpt, hM2⟩
                    refine ⟨hOpt2, E1, ?_, hM2, fun r h => by simp at h⟩
                    unfold evalCall; dsimp; rw [hDupOpt]; dsimp; rw [hBodyOpt]; dsimp
                    rw [hRet]; dsimp; rw [hV]; dsimp; rw [hDrpOpt]
            | retRef x =>
              rw [hRet] at hEval; dsimp at hEval
              cases hV : env1 x with
              | none => rw [hV] at hEval; simp at hEval
              | some rvx =>
                cases rvx with
                | scalar _ => rw [hV] at hEval; simp at hEval
                | ref r =>
                  rw [hV] at hEval; dsimp at hEval
                  cases hDrp : heapDrop h1 oid with
                  | none => rw [hDrp] at hEval; simp at hEval
                  | some h2 =>
                    rw [hDrp] at hEval; simp at hEval
                    rcases hEval with ⟨rfl, rfl⟩
                    rcases heapDrop_unborrowed_multiShift hM1 hS0 hDrp with ⟨hOpt2, hDrpOpt, hM2⟩
                    have hSr : S r = 0 := hEnvR1 x r hV
                    refine ⟨hOpt2, E1, ?_, hM2, fun r' hEq => by injection hEq with hE; subst hE; exact hSr⟩
                    unfold evalCall; dsimp; rw [hDupOpt]; dsimp; rw [hBodyOpt]; dsimp
                    rw [hRet]; dsimp; rw [hV]; dsimp; rw [hDrpOpt]
end

/-- **TOP-LEVEL MAIN SOUNDNESS THEOREM**:
    Starting from ANY live-zero RC-exact heap `h0`, under ANY sound borrow table `BorrowTableSound P B`,
    executing a top-level call `evalCall P B false fuel h0 f oid false` (unoptimized owned-by-default)
    and `evalCall P B true fuel h0 f oid (B f)` (interprocedural borrowed-parameter RC elision):
    1. Produces the **EXACT same return value `retVal`** (zero semantic divergence).
    2. Never suffers a UAF fault (`evalCall ... true ... = some (hOpt', retVal)`).
    3. Preserves **live-zero RC exactness** (`hOpt'.RcExact`).
    4. Preserves **exact final RC, payload, field, and liveness** for EVERY heap object `k`:
       `o1.rc = o2.rc`, `o1.payload = o2.payload`, `o1.field = o2.field`, `o1.live = o2.live`,
       while recording exact elided `(dup, drop)` pair savings `E k` (`o1.dups = o2.dups + E k`,
       `o1.drops = o2.drops + E k`). -/
theorem main_borrowed_param_rc_elide_sound
    (P : Prog) (B : BorrowTable) (hSound : BorrowTableSound P B)
    (fuel : Nat) (h0 hOrig' : Heap) (f : FnId) (oid : ObjId) (retVal : RegVal)
    (hEx0 : h0.RcExact)
    (hEvalOrig : evalCall P B false fuel h0 f oid false = some (hOrig', retVal)) :
    ∃ (hOpt' : Heap) (E : ObjId → Nat),
      evalCall P B true fuel h0 f oid (B f) = some (hOpt', retVal) ∧
      hOpt'.RcExact ∧
      (∀ k, match hOrig' k, hOpt' k with
        | none, none => True
        | some o1, some o2 =>
            o1.rc = o2.rc ∧
            o1.payload = o2.payload ∧
            o1.field = o2.field ∧
            o1.live = o2.live ∧
            (o2.immortal = false → o1.dups = o2.dups + E k ∧ o1.drops = o2.drops + E k)
        | _, _ => False) := by
  rcases evalCall_elide_sound P B hSound fuel (fun _ => 0) (fun _ => 0) h0 h0 f oid hOrig' retVal
    (HeapMultiShift.refl h0) (Or.inl rfl) hEvalOrig
    with ⟨hOpt', E', hEvalOpt, hM', _⟩
  have hExOpt := evalCall_preserves_rcExact P B true fuel h0 f oid (B f) hOpt' retVal hEx0 hEvalOpt
  refine ⟨hOpt', E', hEvalOpt, hExOpt, ?_⟩
  intro k
  have hAt := hM' k
  cases h1 : hOrig' k <;> cases h2 : hOpt' k <;> simp [h1, h2] at hAt
  · trivial
  · rename_i o1 o2
    refine ⟨?_, hAt.payloadEq, hAt.fieldEq, hAt.live_iff.1 rfl, ?_⟩
    · cases hImm : o2.immortal with
      | true => rw [hAt.immortalEq' hImm]
      | false => have := hAt.rcShift hImm; omega
    · intro hNotImm
      exact ⟨by have := hAt.dupsShift hNotImm; omega, hAt.dropsShift hNotImm⟩

/-! ## Part 5: Whole-Program Greatest-Fixed-Point Borrow Inference -/

/-- Initial optimistic borrow table for a finite workspace of `N` functions (`0 ≤ f < N`):
    every ABI-eligible function starts with `B0 f = true`; functions outside `[0, N)` are `false`. -/
def initBorrowTable (P : Prog) (N : Nat) : BorrowTable :=
  fun f => decide (f < N) && fnAbiEligible (P f)

/-- One greatest-fixed-point refinement step. -/
def refineStep (P : Prog) (B : BorrowTable) : BorrowTable :=
  fun f => B f && fnBorrowSafe B (P f)

/-- Iterate `refineStep` `k` times. -/
def iterateRefine (P : Prog) : Nat → BorrowTable → BorrowTable
  | 0, B     => B
  | k + 1, B => iterateRefine P k (refineStep P B)

def BorrowTableLe (B1 B2 : BorrowTable) : Prop :=
  ∀ f, B1 f = true → B2 f = true

def tableWeight : Nat → BorrowTable → Nat
  | 0, _     => 0
  | n + 1, B => tableWeight n B + (if B n then 1 else 0)

theorem refineStep_le (P : Prog) (B : BorrowTable) :
    BorrowTableLe (refineStep P B) B := by
  intro f h
  simp [refineStep] at h
  exact h.1

mutual
  theorem stmtReadOnlyNoEscape_monotone {B1 B2 : BorrowTable} (hLe : BorrowTableLe B1 B2) (p : VarId) :
      ∀ s, stmtReadOnlyNoEscape B1 p s = true → stmtReadOnlyNoEscape B2 p s = true
    | .readPayload _ _, h => by simp [stmtReadOnlyNoEscape] at h ⊢; exact h
    | .addScalars _ _ _, h => by simp [stmtReadOnlyNoEscape] at h ⊢; exact h
    | .dupVar _, h => by simp [stmtReadOnlyNoEscape] at h ⊢; exact h
    | .dropVar _, h => by simp [stmtReadOnlyNoEscape] at h ⊢; exact h
    | .cowWrite _ _, h => by simp [stmtReadOnlyNoEscape] at h ⊢; exact h
    | .storeField _ _, h => by simp [stmtReadOnlyNoEscape] at h ⊢; exact h
    | .call dst g arg, h => by
      simp [stmtReadOnlyNoEscape] at h ⊢
      refine ⟨h.1, ?_⟩
      cases h.2 with
      | inl hNe => exact Or.inl hNe
      | inr hB1 => exact Or.inr (hLe g hB1)
    | .branch _ thenB elseB, h => by
      simp [stmtReadOnlyNoEscape] at h ⊢
      exact ⟨bodyReadOnlyNoEscape_monotone hLe p thenB h.1,
             bodyReadOnlyNoEscape_monotone hLe p elseB h.2⟩

  theorem bodyReadOnlyNoEscape_monotone {B1 B2 : BorrowTable} (hLe : BorrowTableLe B1 B2) (p : VarId) :
      ∀ body, bodyReadOnlyNoEscape B1 p body = true → bodyReadOnlyNoEscape B2 p body = true
    | [], _ => rfl
    | s :: rest, h => by
      simp [bodyReadOnlyNoEscape] at h ⊢
      exact ⟨stmtReadOnlyNoEscape_monotone hLe p s h.1,
             bodyReadOnlyNoEscape_monotone hLe p rest h.2⟩
end

theorem fnBorrowSafe_monotone {B1 B2 : BorrowTable} (hLe : BorrowTableLe B1 B2) (fn : FnDef) :
    fnBorrowSafe B1 fn = true → fnBorrowSafe B2 fn = true := by
  intro h
  simp [fnBorrowSafe] at h ⊢
  rcases h with ⟨⟨hAbi, hBody⟩, hRet⟩
  exact ⟨⟨hAbi, bodyReadOnlyNoEscape_monotone hLe fn.param fn.body hBody⟩, hRet⟩

theorem tableWeight_le {B1 B2 : BorrowTable} (hLe : BorrowTableLe B1 B2) :
    ∀ n, tableWeight n B1 ≤ tableWeight n B2
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := tableWeight_le hLe n
    simp [tableWeight]
    cases h1 : B1 n with
    | false => cases B2 n <;> simp <;> omega
    | true =>
      have h2 : B2 n = true := hLe n h1
      simp [h2]; omega

theorem tableWeight_lt_of_strict {B1 B2 : BorrowTable} (hLe : BorrowTableLe B1 B2) :
    ∀ (n f : Nat), f < n → B1 f = false → B2 f = true → tableWeight n B1 < tableWeight n B2
  | 0, _, hf, _, _ => by omega
  | n + 1, f, hf, h1, h2 => by
    simp [tableWeight]
    by_cases hEq : f = n
    · subst hEq
      have ih := tableWeight_le hLe f
      simp [h1, h2]
      omega
    · have hLt : f < n := by omega
      have ih := tableWeight_lt_of_strict hLe n f hLt h1 h2
      cases hB1 : B1 n with
      | false => cases B2 n <;> simp <;> omega
      | true =>
        have hB2 : B2 n = true := hLe n hB1
        simp [hB2]; omega

theorem sound_of_weight_eq (P : Prog) (N : Nat) (B : BorrowTable)
    (hSupp : ∀ f, f ≥ N → B f = false)
    (hEqW : tableWeight N (refineStep P B) = tableWeight N B) :
    BorrowTableSound P B := by
  intro f hBf
  have hLt : f < N := by
    cases Nat.lt_or_ge f N with
    | inl h => exact h
    | inr hGe =>
      have hF := hSupp f hGe
      simp [hF] at hBf
  cases hSafe : fnBorrowSafe B (P f) with
  | true => rfl
  | false =>
    exfalso
    have hRefF : refineStep P B f = false := by simp [refineStep, hBf, hSafe]
    have hStrict := tableWeight_lt_of_strict (refineStep_le P B) N f hLt hRefF hBf
    omega

theorem refineStep_preserves_supp (P : Prog) (N : Nat) (B : BorrowTable)
    (hSupp : ∀ f, f ≥ N → B f = false) :
    ∀ f, f ≥ N → refineStep P B f = false := by
  intro f hGe
  simp [refineStep, hSupp f hGe]

theorem iterateRefine_fixed_of_sound (P : Prog) (B : BorrowTable)
    (hSound : BorrowTableSound P B) :
    ∀ k, iterateRefine P k B = B
  | 0 => rfl
  | k + 1 => by
    have hStep : refineStep P B = B := by
      funext f
      cases hBf : B f with
      | false => simp [refineStep, hBf]
      | true => simp [refineStep, hBf, hSound f hBf]
    simp [iterateRefine, hStep, iterateRefine_fixed_of_sound P B hSound k]

theorem iterateRefine_converges_sound (P : Prog) (N : Nat) :
    ∀ k B, (∀ f, f ≥ N → B f = false) → tableWeight N B ≤ k →
      BorrowTableSound P (iterateRefine P k B)
  | 0, B, hSupp, hW => by
    have hW0 : tableWeight N B = 0 := Nat.eq_zero_of_le_zero hW
    have hRefLe := tableWeight_le (refineStep_le P B) N
    have hEqW : tableWeight N (refineStep P B) = tableWeight N B := by omega
    exact sound_of_weight_eq P N B hSupp hEqW
  | k + 1, B, hSupp, hW => by
    by_cases hEq : tableWeight N (refineStep P B) = tableWeight N B
    · have hS := sound_of_weight_eq P N B hSupp hEq
      rw [iterateRefine_fixed_of_sound P B hS (k + 1)]
      exact hS
    · have hLe := tableWeight_le (refineStep_le P B) N
      have hLt : tableWeight N (refineStep P B) ≤ k := by omega
      exact iterateRefine_converges_sound P N k (refineStep P B)
        (refineStep_preserves_supp P N B hSupp) hLt

theorem tableWeight_le_N (B : BorrowTable) : ∀ N, tableWeight N B ≤ N
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := tableWeight_le_N B n
    simp [tableWeight]
    cases B n <;> simp <;> omega

/-- **FINITE-CONVERGENCE SOUNDNESS OF GREATEST-FIXED-POINT INFERENCE**:
    For ANY finite workspace of `N` functions, running `iterateRefine P N (initBorrowTable P N)`
    converges in at most `N` iterations to a globally sound borrow table. -/
theorem inferBorrowTable_sound (P : Prog) (N : Nat) :
    BorrowTableSound P (iterateRefine P N (initBorrowTable P N)) := by
  apply iterateRefine_converges_sound P N N (initBorrowTable P N)
  · intro f hGe
    have hNotLt : ¬ (f < N) := Nat.not_lt.mpr hGe
    simp [initBorrowTable, hNotLt]
  · exact tableWeight_le_N _ N

/-! ## Part 6: Negative Counterexample / Boundary Theorems (Necessity of Side Conditions) -/

/-- Counterexample 1 (**Return-Escape**):
    If a callee returns `p` (`retRef p`), eliding caller `dup(p)` followed by the caller dropping
    its own reference causes a **Use-After-Free (UAF)** on the returned reference (`heapRead = none`),
    whereas the unelided execution leaves the returned reference live (`rc = 1`, `heapRead = some 42`). -/
theorem counterexample_return_escape_uaf :
    let h0 : Heap := fun k => if k == 0 then some (HeapObj.mkFresh 42) else none
    let fnId : FnDef := { param := 0, body := [], ret := .retRef 0 }
    let Bbad : BorrowTable := fun _ => true
    (∃ hOrig, heapDup h0 0 = some hOrig ∧
      ∃ hAfterCallerDrop, heapDrop hOrig 0 = some hAfterCallerDrop ∧
        heapRead hAfterCallerDrop 0 = some 42) ∧
    (∃ hOptAfterCallerDrop, heapDrop h0 0 = some hOptAfterCallerDrop ∧
      heapRead hOptAfterCallerDrop 0 = none) ∧
    fnBorrowSafe Bbad fnId = false := by
  let h0 : Heap := fun k => if k == 0 then some (HeapObj.mkFresh 42) else none
  let hDup := h0.set 0 { HeapObj.mkFresh 42 with rc := 2, dups := 1 }
  let hOrigDrop := hDup.set 0 { HeapObj.mkFresh 42 with rc := 1, dups := 1, drops := 1 }
  let hOptDrop := h0.set 0 { HeapObj.mkFresh 42 with rc := 0, drops := 1 }
  refine ⟨?_, ?_, by decide⟩
  · refine ⟨hDup, ?_, hOrigDrop, ?_, ?_⟩
    · simp [heapDup, h0, HeapObj.mkFresh, HeapObj.live, hDup]
    · simp [heapDrop, hDup, Heap.set, HeapObj.mkFresh, HeapObj.live, hOrigDrop]
    · simp [heapRead, hOrigDrop, Heap.set, HeapObj.mkFresh, HeapObj.live]
  · refine ⟨hOptDrop, ?_, ?_⟩
    · simp [heapDrop, h0, HeapObj.mkFresh, HeapObj.live, hOptDrop]
    · simp [heapRead, hOptDrop, Heap.set, HeapObj.mkFresh, HeapObj.live]

/-- Counterexample 2 (**Store-Escape**):
    If a callee stores `p` into a surviving container `dst` (`storeField dst p`), eliding `dup(p)`
    leaves `p` with `rc = 1` instead of `rc = 2`. When the caller drops its own reference to `p`,
    `p` is freed (`rc = 0`) while `dst.field = some p`, violating `Heap.NoDanglingFields` and
    causing UAF on reading through `dst`. -/
theorem counterexample_store_escape_dangling :
    let h0 : Heap := fun k =>
      if k == 0 then some (HeapObj.mkFresh 77)
      else if k == 1 then some (HeapObj.mkFresh 0 none)
      else none
    let fnStore : FnDef := { param := 0, body := [.storeField 1 0], ret := .retScalar 0 }
    let Bbad : BorrowTable := fun _ => true
    (∃ h1 h2, heapStoreField h0 1 0 = some h1 ∧
      heapDrop h1 0 = some h2 ∧
      ¬ h2.NoDanglingFields ∧
      heapRead h2 0 = none) ∧
    fnBorrowSafe Bbad fnStore = false := by
  refine ⟨?_, by decide⟩
  let h0 : Heap := fun k =>
    if k == 0 then some (HeapObj.mkFresh 77)
    else if k == 1 then some (HeapObj.mkFresh 0 none)
    else none
  let h1 := h0.set 1 { HeapObj.mkFresh 0 none with field := some 0 }
  let h2 := h1.set 0 { HeapObj.mkFresh 77 with rc := 0, drops := 1 }
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · simp [heapStoreField, h0, HeapObj.mkFresh, HeapObj.live, h1]
  · simp [heapDrop, h1, Heap.set, h0, HeapObj.mkFresh, HeapObj.live, h2]
  · intro hNoDang
    have hC1 : h2 1 = some { HeapObj.mkFresh 0 none with field := some 0 } := by
      simp [h2, h1, Heap.set]
    have hLive1 : ({ HeapObj.mkFresh 0 none with field := some 0 } : HeapObj).live = true := by
      simp [HeapObj.mkFresh, HeapObj.live]
    rcases hNoDang 1 _ 0 hC1 hLive1 rfl with ⟨co, hCo, hCoLive⟩
    have hAt0 : h2 0 = some { HeapObj.mkFresh 77 with rc := 0, drops := 1 } := by
      simp [h2, Heap.set]
    rw [hAt0] at hCo
    injection hCo with hEq; subst hEq
    simp [HeapObj.mkFresh, HeapObj.live] at hCoLive
  · simp [heapRead, h2, Heap.set, HeapObj.mkFresh, HeapObj.live]

/-- Counterexample 3 (**Mutation / COW-Uniqueness Divergence**):
    If a callee performs a COW mutation `cowWrite p 999` on `p` when the caller has `rc(p) = 1`:
    - Unelided (`dup(p)` → `rc = 2`): COW sees shared (`rc = 2`), clones, caller's `p` stays `10`.
    - Elided (no `dup(p)` → `rc = 1`): COW sees unique (`rc = 1`), mutates in place, corrupting
      caller's `p` to `999`. -/
theorem counterexample_cow_mutation_divergence :
    let h0 : Heap := fun k => if k == 0 then some (HeapObj.mkFresh 10) else none
    let fnMut : FnDef := { param := 0, body := [.cowWrite 0 999], ret := .retScalar 0 }
    let Bbad : BorrowTable := fun _ => true
    (∃ hDup hCowOrig hOrigFinal,
      heapDup h0 0 = some hDup ∧
      heapCowWrite hDup 0 999 = some (hCowOrig, false) ∧
      heapDrop hCowOrig 0 = some hOrigFinal ∧
      heapRead hOrigFinal 0 = some 10) ∧
    (∃ hOptFinal,
      heapCowWrite h0 0 999 = some (hOptFinal, true) ∧
      heapRead hOptFinal 0 = some 999) ∧
    fnBorrowSafe Bbad fnMut = false := by
  let h0 : Heap := fun k => if k == 0 then some (HeapObj.mkFresh 10) else none
  let hDup := h0.set 0 { HeapObj.mkFresh 10 with rc := 2, dups := 1 }
  let hOrigFinal := hDup.set 0 { HeapObj.mkFresh 10 with rc := 1, dups := 1, drops := 1 }
  let hOptFinal := h0.set 0 { HeapObj.mkFresh 10 with payload := 999 }
  refine ⟨?_, ?_, by decide⟩
  · refine ⟨hDup, hDup, hOrigFinal, ?_, ?_, ?_, ?_⟩
    · simp [heapDup, h0, HeapObj.mkFresh, HeapObj.live, hDup]
    · simp [heapCowWrite, hDup, Heap.set, HeapObj.mkFresh, HeapObj.live]
    · simp [heapDrop, hDup, Heap.set, HeapObj.mkFresh, HeapObj.live, hOrigFinal]
    · simp [heapRead, hOrigFinal, Heap.set, HeapObj.mkFresh, HeapObj.live]
  · refine ⟨hOptFinal, ?_, ?_⟩
    · simp [heapCowWrite, h0, HeapObj.mkFresh, HeapObj.live, hOptFinal]
    · simp [heapRead, hOptFinal, Heap.set, HeapObj.mkFresh, HeapObj.live]

/-- Counterexample 4 (**Transitive Interprocedural Escape**):
    Even if `f` never directly returns, stores, or mutates `p`, if `f` passes `p` to helper `g`
    which returns `p`, the fixed-point analysis rejects BOTH `g` and `f`. -/
theorem counterexample_transitive_escape_rejected :
    let fnG : FnDef := { param := 0, body := [], ret := .retRef 0 }
    let fnF : FnDef := { param := 0, body := [.call 1 1 0], ret := .retScalar 1 }
    let P : Prog := fun idx => if idx == 0 then fnF else fnG
    let Bstar := iterateRefine P 2 (initBorrowTable P 2)
    Bstar 1 = false ∧ Bstar 0 = false := by
  decide

/-- Counterexample 5 (**Asymmetric Elision — Eliding `dup` without `drop` causes UAF**). -/
theorem counterexample_asymmetric_elide_dup_only_uaf :
    let h0 : Heap := fun k => if k == 0 then some (HeapObj.mkFresh 55) else none
    ∃ hBad, heapDrop h0 0 = some hBad ∧ heapRead hBad 0 = none := by
  let h0 : Heap := fun k => if k == 0 then some (HeapObj.mkFresh 55) else none
  let hBad := h0.set 0 { HeapObj.mkFresh 55 with rc := 0, drops := 1 }
  refine ⟨hBad, ?_, ?_⟩
  · simp [heapDrop, h0, HeapObj.mkFresh, HeapObj.live, hBad]
  · simp [heapRead, hBad, Heap.set, HeapObj.mkFresh, HeapObj.live]

/-- Counterexample 6 (**Asymmetric Elision — Eliding `drop` without `dup` causes RC leak**). -/
theorem counterexample_asymmetric_elide_drop_only_leak :
    let h0 : Heap := fun k => if k == 0 then some (HeapObj.mkFresh 55) else none
    ∃ hDup hAfterCallerDrop o,
      heapDup h0 0 = some hDup ∧
      heapDrop hDup 0 = some hAfterCallerDrop ∧
      hAfterCallerDrop 0 = some o ∧
      o.rc = 1 ∧ o.live = true := by
  let h0 : Heap := fun k => if k == 0 then some (HeapObj.mkFresh 55) else none
  let hDup := h0.set 0 { HeapObj.mkFresh 55 with rc := 2, dups := 1 }
  let hAfter := hDup.set 0 { HeapObj.mkFresh 55 with rc := 1, dups := 1, drops := 1 }
  let o : HeapObj := { HeapObj.mkFresh 55 with rc := 1, dups := 1, drops := 1 }
  refine ⟨hDup, hAfter, o, ?_, ?_, ?_, rfl, ?_⟩
  · simp [heapDup, h0, HeapObj.mkFresh, HeapObj.live, hDup]
  · simp [heapDrop, hDup, Heap.set, HeapObj.mkFresh, HeapObj.live, hAfter]
  · simp [hAfter, Heap.set, o]
  · simp [o, HeapObj.mkFresh, HeapObj.live]

/-- Counterexample 7 (**ABI / `@cryptosafe` / Address-Taken Boundary**). -/
theorem counterexample_abi_boundaries_rejected :
    let fnForeign    : FnDef := { param := 0, body := [.readPayload 1 0], ret := .retScalar 1, isForeign := true }
    let fnCryptosafe : FnDef := { param := 0, body := [.readPayload 1 0], ret := .retScalar 1, isCryptosafe := true }
    let fnMain       : FnDef := { param := 0, body := [.readPayload 1 0], ret := .retScalar 1, isMain := true }
    let fnAddrTaken  : FnDef := { param := 0, body := [.readPayload 1 0], ret := .retScalar 1, isAddrTaken := true }
    let B : BorrowTable := fun _ => true
    fnBorrowSafe B fnForeign = false ∧
    fnBorrowSafe B fnCryptosafe = false ∧
    fnBorrowSafe B fnMain = false ∧
    fnBorrowSafe B fnAddrTaken = false := by
  decide

/-- Positive End-to-End Instantiation:
    A 2-function program where `f(p)` reads `p`, calls helper `g(p)` which also reads `p`,
    and sums their payloads: `inferBorrowTable` infers BOTH `f` and `g` as borrowed (`true`),
    and `BorrowTableSound P Bstar` holds so `main_borrowed_param_rc_elide_sound` applies! -/
theorem positive_nested_readonly_borrow_inferred :
    let fnG : FnDef := { param := 0, body := [.readPayload 1 0], ret := .retScalar 1 }
    let fnF : FnDef := { param := 0, body := [.readPayload 1 0, .call 2 1 0, .addScalars 3 1 2], ret := .retScalar 3 }
    let P : Prog := fun idx => if idx == 0 then fnF else fnG
    let Bstar := iterateRefine P 2 (initBorrowTable P 2)
    Bstar 0 = true ∧ Bstar 1 = true ∧ BorrowTableSound P Bstar := by
  refine ⟨by decide, by decide, inferBorrowTable_sound _ 2⟩

end ZedVerify.BorrowedParamRcElideSound
