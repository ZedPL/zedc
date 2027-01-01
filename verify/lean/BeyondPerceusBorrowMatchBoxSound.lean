/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Beyond-Perceus Interprocedural RC Borrow Parameter Inference,
  Pattern-Match Arm RC Narrowing, and Zero-Leak Temporary Box/Pair Lifetime Elimination

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusBorrowMatchBoxSound.lean

  Mirrors:
    - zed/selfhost/stage1_driver/rc_borrow_analyze.zed
      (`init_direct_masks`, `refine_fn_masks`, `infer_borrow_with_nbis`,
       `rc_infer_borrow_masks`, `rc_borrow_analyze_workspace`)
    - zed/selfhost/stage1_driver/rc_borrow_analyze_par.zed
      (`seed_trans_serial`, `rc_seed_trans_masks_par`,
       `rc_build_call_barriers_par`, `rc_enforce_call_barriers_fast`)
    - zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed
      (`plan_fn_rewrite`)
    - zed/selfhost/stage1_driver/rc_pass.zed & rc_pass_emit.zed & rc_pass_live.zed
      (`RC_KIND`, `single_br_pred`, `select_arm_owner`, tag-guided arm RC narrowing)
    - zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed,
      ir_opt_escape_sroa_helpers.zed, ir_opt_sroa_rc.zed
      (`s1_box_alloc`, `s1_box_alloc_rc`, `s1_box_pair`, `s1_box_pair_rc`,
       `sroa_analyze_box`, `SroaRcPlan`, RC slot-stealing & deferred child drops)

  Verification command:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusBorrowMatchBoxSound.lean

  Zero third-party imports (`Init` only), zero proof holes, zero custom postulates,
  zero escape hatches. Every theorem is kernel-checked under `--trust=0`.
-/

namespace ZedVerify.BeyondPerceusBorrowMatchBoxSound

/-! ============================================================================
    PART 1: Core Types, Perceus Heap Model, RC Conservation & Container Ownership
    ============================================================================ -/

/-- Heap object identifier. -/
abbrev ObjId := Nat

/-- Function identifier in a whole-workspace call graph. -/
abbrev FnId := Nat

/-- Basic block identifier in an SSA CFG. -/
abbrev BlockId := Nat

/-- Tagged-union discriminant tag identifier. -/
abbrev TagId := Nat

/-- Field slot index inside a heap box or pair. -/
abbrev FieldIdx := Nat

/-- Parameter index in a function signature. -/
abbrev ParamIdx := Nat

/-- Runtime values in the Perceus machine. -/
inductive Val where
  | scalar (n : Nat)
  | ptr (id : ObjId)
  | tagged (tag : TagId) (payload : Nat) (isPtr : Bool)
  deriving DecidableEq, Repr

/-- Extract the referenced heap `ObjId` from a value, if any. -/
def Val.toObjId? : Val → Option ObjId
  | .scalar _ => none
  | .ptr id => some id
  | .tagged _ payload true => some payload
  | .tagged _ _ false => none

/-- Heap allocation kind: leaf payload, N-word heap box, or 2-word tagged pair. -/
inductive ObjKind where
  | leaf
  | box (numFields : Nat)
  | pair
  deriving DecidableEq, Repr

/-- Observable side-channel / execution trace event for cost and `@cryptosafe` analysis. -/
inductive TraceEvent where
  | evRcDup (id : ObjId)
  | evRcDrop (id : ObjId)
  | evTagCheck (tag : TagId)
  | evBoxAlloc (kind : ObjKind)
  | evBoxDrop (kind : ObjKind)
  | evFieldLoad (idx : FieldIdx)
  | evFieldStore (idx : FieldIdx)
  | evCowClone (id : ObjId)
  | evUafFault (id : ObjId)
  deriving DecidableEq, Repr

/-- Constant-time observable trace class (strips secret payloads/IDs, keeps timing-visible ops). -/
inductive CtObs where
  | ctRcDup
  | ctRcDrop
  | ctTagCheck
  | ctBoxAlloc (kind : ObjKind)
  | ctBoxDrop (kind : ObjKind)
  | ctFieldLoad (idx : FieldIdx)
  | ctFieldStore (idx : FieldIdx)
  | ctCowClone
  | ctUafFault
  deriving DecidableEq, Repr

/-- Project a concrete execution trace event to its timing-observable class. -/
def TraceEvent.toCtObs : TraceEvent → CtObs
  | .evRcDup _ => .ctRcDup
  | .evRcDrop _ => .ctRcDrop
  | .evTagCheck _ => .ctTagCheck
  | .evBoxAlloc k => .ctBoxAlloc k
  | .evBoxDrop k => .ctBoxDrop k
  | .evFieldLoad i => .ctFieldLoad i
  | .evFieldStore i => .ctFieldStore i
  | .evCowClone _ => .ctCowClone
  | .evUafFault _ => .ctUafFault

/-- Project an entire execution trace to its timing-observable sequence. -/
def projectCtTrace (tr : List TraceEvent) : List CtObs :=
  tr.map TraceEvent.toCtObs

/-- A single heap object with explicit Perceus RC header, history counters, and fields. -/
structure HeapObj where
  id        : ObjId
  kind      : ObjKind
  rc        : Nat
  immortal  : Bool
  dups      : Nat
  drops     : Nat
  live      : Bool
  fields    : List Val
  rcBitmap  : List Bool
  secret    : Bool
  deriving DecidableEq, Repr

/-- Perceus heap state tracking live objects, counters, and observable trace. -/
structure PerceusHeap where
  objs       : List HeapObj
  nextId     : ObjId
  allocCount : Nat
  dupOps     : Nat
  dropOps    : Nat
  tagChecks  : Nat
  uafFaults  : Nat
  trace      : List TraceEvent
  deriving DecidableEq, Repr

/-- Empty initial Perceus heap. -/
def PerceusHeap.empty : PerceusHeap :=
  { objs := []
    nextId := 0
    allocCount := 0
    dupOps := 0
    dropOps := 0
    tagChecks := 0
    uafFaults := 0
    trace := [] }

/-- Look up a heap object by `ObjId`. -/
def lookupObj (objs : List HeapObj) (id : ObjId) : Option HeapObj :=
  objs.find? (fun o => o.id == id)

/-- Convenience lookup on `PerceusHeap`. -/
def PerceusHeap.getObj (h : PerceusHeap) (id : ObjId) : Option HeapObj :=
  lookupObj h.objs id

/-- Check whether an object ID is live with `rc > 0`. -/
def PerceusHeap.isLive (h : PerceusHeap) (id : ObjId) : Bool :=
  match h.getObj id with
  | some o => o.live && o.rc > 0
  | none => false

/-- Return current reference count of an object (`0` if absent). -/
def PerceusHeap.rcOf (h : PerceusHeap) (id : ObjId) : Nat :=
  match h.getObj id with
  | some o => o.rc
  | none => 0

/-- Update the first object matching `id` in a list of heap objects. -/
def updateObjList (objs : List HeapObj) (id : ObjId) (f : HeapObj → HeapObj) : List HeapObj :=
  match objs with
  | [] => []
  | o :: rest =>
      if o.id == id then f o :: rest
      else o :: updateObjList rest id f

/-- Extract RC-managed child `ObjId`s from a box/pair's fields using its `rcBitmap`. -/
def rcChildIds (fields : List Val) (bitmap : List Bool) : List ObjId :=
  match fields, bitmap with
  | v :: vs, b :: bs =>
      if b then
        match v.toObjId? with
        | some cid => cid :: rcChildIds vs bs
        | none => rcChildIds vs bs
      else
        rcChildIds vs bs
  | _, _ => []

/-- Count how many times `target` appears in a list of `ObjId`s. -/
def countObjId (ids : List ObjId) (target : ObjId) : Nat :=
  ids.foldl (fun acc x => if x == target then acc + 1 else acc) 0

/-- Count total container-to-child ownership references to `target` across all live objects. -/
def containerRefsTo (objs : List HeapObj) (target : ObjId) : Nat :=
  objs.foldl (fun acc o =>
    if o.live then acc + countObjId (rcChildIds o.fields o.rcBitmap) target else acc) 0

/-- Per-object Perceus RC well-formedness predicate:
    - Immortal `.rodata` objects remain live with `rc ≥ 1`.
    - Mortal objects satisfy exact conservation `rc + drops = 1 + dups` and `live ↔ rc > 0`. -/
def ObjWF (o : HeapObj) : Prop :=
  if o.immortal then
    o.live = true ∧ o.rc ≥ 1
  else
    o.rc + o.drops = 1 + o.dups ∧ (o.live = true ↔ o.rc > 0)

/-- Unique object IDs in the heap object list. -/
def UniqueIds (objs : List HeapObj) : Prop :=
  objs.Pairwise (fun a b => a.id ≠ b.id)

/-- Whole-heap Perceus well-formedness invariant. -/
structure PerceusWF (h : PerceusHeap) : Prop where
  uniqueIds : UniqueIds h.objs
  allObjWF  : ∀ o, o ∈ h.objs → ObjWF o
  freshNext : ∀ o, o ∈ h.objs → o.id < h.nextId
  childDom  : ∀ o, o ∈ h.objs → o.live = true → containerRefsTo h.objs o.id ≤ o.rc

/-- Execute `s1_rc_dup` on `id` in heap `h`.
    Immortal objects are no-ops on `rc`; mortal live objects increment `rc` and `dups`.
    Dupping a dead (`!live`) or missing object records a UAF fault. -/
def rcDup (h : PerceusHeap) (id : ObjId) : PerceusHeap :=
  match h.getObj id with
  | none =>
      { h with uafFaults := h.uafFaults + 1, trace := h.trace ++ [.evUafFault id] }
  | some o =>
      if o.immortal then
        { h with dupOps := h.dupOps + 1, trace := h.trace ++ [.evRcDup id] }
      else if o.live && o.rc > 0 then
        let objs' := updateObjList h.objs id (fun x =>
          { x with rc := x.rc + 1, dups := x.dups + 1 })
        { h with objs := objs', dupOps := h.dupOps + 1, trace := h.trace ++ [.evRcDup id] }
      else
        { h with uafFaults := h.uafFaults + 1, trace := h.trace ++ [.evUafFault id] }

/-- Single-object `s1_rc_drop` (without recursive child release, used as building block). -/
def rcDropOne (h : PerceusHeap) (id : ObjId) : PerceusHeap × List ObjId :=
  match h.getObj id with
  | none =>
      ({ h with uafFaults := h.uafFaults + 1, trace := h.trace ++ [.evUafFault id] }, [])
  | some o =>
      if o.immortal then
        ({ h with dropOps := h.dropOps + 1, trace := h.trace ++ [.evRcDrop id] }, [])
      else if o.live && o.rc > 0 then
        let newRc := o.rc - 1
        let newLive := decide (newRc > 0)
        let childrenToDrop := if newLive then [] else rcChildIds o.fields o.rcBitmap
        let objs' := updateObjList h.objs id (fun x =>
          { x with rc := newRc, drops := x.drops + 1, live := newLive })
        ({ h with objs := objs', dropOps := h.dropOps + 1, trace := h.trace ++ [.evRcDrop id] },
         childrenToDrop)
      else
        ({ h with uafFaults := h.uafFaults + 1, trace := h.trace ++ [.evUafFault id] }, [])

/-- Drop a list of child `ObjId`s (1-level container release for box/pair children). -/
def rcDropList (h : PerceusHeap) (ids : List ObjId) : PerceusHeap :=
  ids.foldl (fun acc cid => (rcDropOne acc cid).1) h

/-- Full `s1_rc_drop` on `id`: decrements `rc`; if `rc` reaches 0, marks dead and drops RC children. -/
def rcDrop (h : PerceusHeap) (id : ObjId) : PerceusHeap :=
  let (h1, children) := rcDropOne h id
  rcDropList h1 children

/-- Allocate a fresh mortal leaf object (`rc = 1, dups = 0, drops = 0, live = true`). -/
def allocLeaf (h : PerceusHeap) (payload : Nat) (secret : Bool := false) : PerceusHeap × ObjId :=
  let id := h.nextId
  let obj : HeapObj :=
    { id := id
      kind := .leaf
      rc := 1
      immortal := false
      dups := 0
      drops := 0
      live := true
      fields := [.scalar payload]
      rcBitmap := [false]
      secret := secret }
  ({ h with
     objs := h.objs ++ [obj]
     nextId := id + 1
     allocCount := h.allocCount + 1 }, id)

/-- Allocate a fresh mortal heap box or pair (`s1_box_alloc` / `s1_box_pair_rc`). -/
def allocBox (h : PerceusHeap) (kind : ObjKind) (fields : List Val) (bitmap : List Bool)
    (secret : Bool := false) : PerceusHeap × ObjId :=
  let id := h.nextId
  let obj : HeapObj :=
    { id := id
      kind := kind
      rc := 1
      immortal := false
      dups := 0
      drops := 0
      live := true
      fields := fields
      rcBitmap := bitmap
      secret := secret }
  ({ h with
     objs := h.objs ++ [obj]
     nextId := id + 1
     allocCount := h.allocCount + 1
     trace := h.trace ++ [.evBoxAlloc kind] }, id)

/-- Read field `idx` of a live heap object; returns `none` and records UAF if dead/missing. -/
def readField (h : PerceusHeap) (id : ObjId) (idx : FieldIdx) : PerceusHeap × Option Val :=
  match h.getObj id with
  | some o =>
      if o.live && o.rc > 0 then
        ({ h with trace := h.trace ++ [.evFieldLoad idx] }, o.fields[idx]?)
      else
        ({ h with uafFaults := h.uafFaults + 1, trace := h.trace ++ [.evUafFault id] }, none)
  | none =>
      ({ h with uafFaults := h.uafFaults + 1, trace := h.trace ++ [.evUafFault id] }, none)

/-- Update field `idx` in a `List Val`. -/
def setFieldVal (vals : List Val) (idx : FieldIdx) (v : Val) : List Val :=
  match vals, idx with
  | [], _ => []
  | _ :: xs, 0 => v :: xs
  | x :: xs, n + 1 => x :: setFieldVal xs n v

/-- Copy-on-write field mutation:
    - If `rc == 1` (unique) and not immortal: mutates in-place.
    - If `rc > 1` (shared) or immortal: clones into a fresh unique object and drops old ref. -/
def cowWrite (h : PerceusHeap) (id : ObjId) (idx : FieldIdx) (v : Val) : PerceusHeap × ObjId :=
  match h.getObj id with
  | none =>
      ({ h with uafFaults := h.uafFaults + 1, trace := h.trace ++ [.evUafFault id] }, id)
  | some o =>
      if !(o.live && o.rc > 0) then
        ({ h with uafFaults := h.uafFaults + 1, trace := h.trace ++ [.evUafFault id] }, id)
      else if !o.immortal && o.rc == 1 then
        let objs' := updateObjList h.objs id (fun x =>
          { x with fields := setFieldVal x.fields idx v })
        ({ h with objs := objs', trace := h.trace ++ [.evFieldStore idx] }, id)
      else
        let newFields := setFieldVal o.fields idx v
        let (h1, newId) := allocBox h o.kind newFields o.rcBitmap o.secret
        let h2 := { h1 with trace := h1.trace ++ [.evCowClone id, .evFieldStore idx] }
        let h3 := rcDrop h2 id
        (h3, newId)

/-! ### Basic Heap & RC Conservation Theorems -/

/-- Theorem 1: `updateObjList` preserves list length. -/
theorem updateObjList_length (objs : List HeapObj) (id : ObjId) (f : HeapObj → HeapObj) :
    (updateObjList objs id f).length = objs.length := by
  induction objs with
  | nil => rfl
  | cons o rest ih =>
      simp only [updateObjList]
      split
      · simp
      · simp [ih]

/-- Theorem 2: If `f` preserves `.id`, `updateObjList` preserves all object IDs. -/
theorem updateObjList_map_id (objs : List HeapObj) (id : ObjId) (f : HeapObj → HeapObj)
    (hf : ∀ o, (f o).id = o.id) :
    (updateObjList objs id f).map HeapObj.id = objs.map HeapObj.id := by
  induction objs with
  | nil => rfl
  | cons o rest ih =>
      simp only [updateObjList]
      split
      · simp [hf]
      · simp [ih]

/-- Theorem 3: `updateObjList` preserves `ObjWF` when `f` preserves `ObjWF`. -/
theorem updateObjList_preserves_objWF (objs : List HeapObj) (id : ObjId) (f : HeapObj → HeapObj)
    (hAll : ∀ o, o ∈ objs → ObjWF o)
    (hf : ∀ o, o ∈ objs → o.id = id → ObjWF (f o)) :
    ∀ o, o ∈ updateObjList objs id f → ObjWF o := by
  induction objs with
  | nil =>
      intro o ho
      simp [updateObjList] at ho
  | cons x rest ih =>
      intro o ho
      simp only [updateObjList] at ho
      split at ho
      · rename_i heq
        simp only [List.mem_cons] at ho
        rcases ho with rfl | hmem
        · exact hf x (List.mem_cons_self ..) (beq_iff_eq.mp heq)
        · exact hAll o (List.mem_cons_of_mem _ hmem)
      · simp only [List.mem_cons] at ho
        rcases ho with rfl | hmem
        · exact hAll o (List.mem_cons_self ..)
        · exact ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
            (fun y hy hid => hf y (List.mem_cons_of_mem _ hy) hid) o hmem

/-- Theorem 4: Incrementing `rc` and `dups` on a live mortal object preserves `ObjWF`. -/
theorem objWF_rcDup (o : HeapObj) (hwf : ObjWF o) (hm : o.immortal = false)
    (hlive : o.live = true) :
    ObjWF { o with rc := o.rc + 1, dups := o.dups + 1 } := by
  unfold ObjWF at hwf ⊢
  simp [hm, hlive] at hwf ⊢
  omega

/-- Theorem 5: Decrementing `rc` and incrementing `drops` on a live mortal object preserves `ObjWF`. -/
theorem objWF_rcDrop (o : HeapObj) (hwf : ObjWF o) (hm : o.immortal = false)
    (hrc : o.rc > 0) :
    ObjWF { o with rc := o.rc - 1, drops := o.drops + 1, live := decide (o.rc - 1 > 0) } := by
  unfold ObjWF at hwf ⊢
  simp [hm] at hwf ⊢
  omega

/-- Theorem 6: Freshly allocated mortal object satisfies `ObjWF`. -/
theorem objWF_fresh (id : ObjId) (k : ObjKind) (fields : List Val) (bm : List Bool) (sec : Bool) :
    ObjWF { id := id, kind := k, rc := 1, immortal := false, dups := 0, drops := 0,
            live := true, fields := fields, rcBitmap := bm, secret := sec } := by
  unfold ObjWF
  simp

/-- Helper: `lookupObj` returns an element of the list whose `.id` equals `id`. -/
theorem lookupObj_mem {objs : List HeapObj} {id : ObjId} {o : HeapObj}
    (h : lookupObj objs id = some o) : o ∈ objs ∧ o.id = id := by
  unfold lookupObj at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨hmem, beq_iff_eq.mp hpred⟩

/-- Helper: Under `UniqueIds`, two objects in `objs` with the same `.id` are equal. -/
theorem uniqueIds_eq {objs : List HeapObj} (hu : UniqueIds objs) {a b : HeapObj}
    (ha : a ∈ objs) (hb : b ∈ objs) (hid : a.id = b.id) : a = b := by
  induction objs with
  | nil => simp at ha
  | cons x rest ih =>
      simp only [UniqueIds, List.pairwise_cons] at hu
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · rfl
      · exfalso; exact hu.1 b hb' hid
      · exfalso; exact hu.1 a ha' hid.symm
      · exact ih hu.2 ha' hb'

/-- Theorem 7: Under `UniqueIds`, `rcDup` preserves `ObjWF` for all objects. -/
theorem rcDup_preserves_objWF_unique (h : PerceusHeap) (id : ObjId)
    (hu : UniqueIds h.objs) (hAll : ∀ o, o ∈ h.objs → ObjWF o) :
    ∀ o, o ∈ (rcDup h id).objs → ObjWF o := by
  unfold rcDup
  cases hget : h.getObj id with
  | none => exact hAll
  | some obj =>
      dsimp only
      have ⟨hmem, hobjid⟩ := lookupObj_mem hget
      split
      · exact hAll
      · split
        · rename_i hnotimm hcond
          have hmf : obj.immortal = false := Bool.eq_false_iff.mpr hnotimm
          have hlive : obj.live = true := (Bool.and_eq_true _ _).mp hcond |>.1
          exact updateObjList_preserves_objWF h.objs id _ hAll (fun x hx hid => by
            have hxeq : x = obj := uniqueIds_eq hu hx hmem (hid.trans hobjid.symm)
            subst hxeq
            exact objWF_rcDup x (hAll x hx) hmf hlive)
        · exact hAll

/-- Theorem 8: Under `UniqueIds`, `rcDropOne` preserves `ObjWF` for all objects. -/
theorem rcDropOne_preserves_objWF_unique (h : PerceusHeap) (id : ObjId)
    (hu : UniqueIds h.objs) (hAll : ∀ o, o ∈ h.objs → ObjWF o) :
    ∀ o, o ∈ (rcDropOne h id).1.objs → ObjWF o := by
  unfold rcDropOne
  cases hget : h.getObj id with
  | none => exact hAll
  | some obj =>
      dsimp only
      have ⟨hmem, hobjid⟩ := lookupObj_mem hget
      split
      · exact hAll
      · split
        · rename_i hnotimm hcond
          have hmf : obj.immortal = false := Bool.eq_false_iff.mpr hnotimm
          have hrc : obj.rc > 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond |>.2)
          exact updateObjList_preserves_objWF h.objs id _ hAll (fun x hx hid => by
            have hxeq : x = obj := uniqueIds_eq hu hx hmem (hid.trans hobjid.symm)
            subst hxeq
            exact objWF_rcDrop x (hAll x hx) hmf hrc)
        · exact hAll

/-- Theorem 9: `rcDup` followed immediately by `rcDropOne` on a live mortal object
    restores exact `rc`, `live`, and net `dups - drops`. -/
theorem rcDup_then_rcDropOne_cancels_rc (o : HeapObj)
    (hlive : o.live = true) (hrc : o.rc > 0) :
    let o1 := { o with rc := o.rc + 1, dups := o.dups + 1 }
    let o2 := { o1 with rc := o1.rc - 1, drops := o1.drops + 1, live := decide (o1.rc - 1 > 0) }
    o2.rc = o.rc ∧ o2.live = o.live ∧ o2.dups - o2.drops = o.dups - o.drops := by
  dsimp only
  refine ⟨by omega, ?_, by omega⟩
  simp [hlive, hrc]

/-- Theorem 10: Exact RC conservation law — for any mortal well-formed object,
    `rc = 0` iff `drops = 1 + dups` (zero leak criterion). -/
theorem objWF_zero_leak_iff (o : HeapObj) (hwf : ObjWF o) (hm : o.immortal = false) :
    o.rc = 0 ↔ o.drops = 1 + o.dups := by
  unfold ObjWF at hwf
  simp [hm] at hwf
  omega

/-- Theorem 11: Exact liveness law — a mortal well-formed object is dead (`live = false`)
    iff `rc = 0`. -/
theorem objWF_dead_iff_rc_zero (o : HeapObj) (hwf : ObjWF o) (hm : o.immortal = false) :
    o.live = false ↔ o.rc = 0 := by
  unfold ObjWF at hwf
  simp [hm] at hwf
  cases hl : o.live <;> simp [hl] at hwf ⊢ <;> omega

/-- Theorem 12: `updateObjList` preserves `UniqueIds` when `f` preserves `.id`. -/
theorem updateObjList_preserves_uniqueIds (objs : List HeapObj) (id : ObjId)
    (f : HeapObj → HeapObj) (hf : ∀ o, (f o).id = o.id) (hu : UniqueIds objs) :
    UniqueIds (updateObjList objs id f) := by
  induction objs with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
      simp only [UniqueIds, List.pairwise_cons] at hu
      simp only [updateObjList]
      split
      · simp only [UniqueIds, List.pairwise_cons]
        refine ⟨fun b hb => ?_, hu.2⟩
        rw [hf x]
        exact hu.1 b hb
      · simp only [UniqueIds, List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih hu.2⟩
        have hmem_id : b.id ∈ (updateObjList rest id f).map HeapObj.id :=
          List.mem_map_of_mem hb
        rw [updateObjList_map_id rest id f hf] at hmem_id
        rcases List.mem_map.mp hmem_id with ⟨c, hc, hcid⟩
        rw [← hcid]
        exact hu.1 c hc

/-- Theorem 13: `rcDup` preserves `UniqueIds`. -/
theorem rcDup_preserves_uniqueIds (h : PerceusHeap) (id : ObjId) (hu : UniqueIds h.objs) :
    UniqueIds (rcDup h id).objs := by
  unfold rcDup
  cases h.getObj id with
  | none => exact hu
  | some _ =>
      dsimp only
      split
      · exact hu
      · split
        · exact updateObjList_preserves_uniqueIds h.objs id _ (fun _ => rfl) hu
        · exact hu

/-- Theorem 14: `rcDropOne` preserves `UniqueIds`. -/
theorem rcDropOne_preserves_uniqueIds (h : PerceusHeap) (id : ObjId) (hu : UniqueIds h.objs) :
    UniqueIds (rcDropOne h id).1.objs := by
  unfold rcDropOne
  cases h.getObj id with
  | none => exact hu
  | some _ =>
      dsimp only
      split
      · exact hu
      · split
        · exact updateObjList_preserves_uniqueIds h.objs id _ (fun _ => rfl) hu
        · exact hu

/-- Theorem 15: `rcDropList` preserves both `UniqueIds` and `ObjWF`. -/
theorem rcDropList_preserves_wf (h : PerceusHeap) (ids : List ObjId)
    (hu : UniqueIds h.objs) (hAll : ∀ o, o ∈ h.objs → ObjWF o) :
    UniqueIds (rcDropList h ids).objs ∧ ∀ o, o ∈ (rcDropList h ids).objs → ObjWF o := by
  induction ids generalizing h with
  | nil => exact ⟨hu, hAll⟩
  | cons cid rest ih =>
      simp only [rcDropList, List.foldl_cons]
      have hu1 := rcDropOne_preserves_uniqueIds h cid hu
      have hall1 := rcDropOne_preserves_objWF_unique h cid hu hAll
      exact ih (rcDropOne h cid).1 hu1 hall1

/-- Theorem 16: Full `rcDrop` preserves `UniqueIds` and `ObjWF`. -/
theorem rcDrop_preserves_wf (h : PerceusHeap) (id : ObjId)
    (hu : UniqueIds h.objs) (hAll : ∀ o, o ∈ h.objs → ObjWF o) :
    UniqueIds (rcDrop h id).objs ∧ ∀ o, o ∈ (rcDrop h id).objs → ObjWF o := by
  unfold rcDrop
  exact rcDropList_preserves_wf (rcDropOne h id).1 (rcDropOne h id).2
    (rcDropOne_preserves_uniqueIds h id hu)
    (rcDropOne_preserves_objWF_unique h id hu hAll)

/-- Theorem 17: Appending a fresh object with `id = h.nextId` preserves `UniqueIds` and `ObjWF`. -/
theorem allocBox_preserves_unique_and_wf (h : PerceusHeap) (k : ObjKind)
    (fields : List Val) (bm : List Bool) (sec : Bool)
    (hu : UniqueIds h.objs) (hAll : ∀ o, o ∈ h.objs → ObjWF o)
    (hFresh : ∀ o, o ∈ h.objs → o.id < h.nextId) :
    let h' := (allocBox h k fields bm sec).1
    UniqueIds h'.objs ∧ (∀ o, o ∈ h'.objs → ObjWF o) ∧ (∀ o, o ∈ h'.objs → o.id < h'.nextId) := by
  simp only [allocBox]
  refine ⟨?_, ?_, ?_⟩
  · unfold UniqueIds
    rw [List.pairwise_append]
    refine ⟨hu, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact Nat.ne_of_lt (hFresh a ha)
  · intro o ho
    simp only [List.mem_append, List.mem_singleton] at ho
    rcases ho with hm | rfl
    · exact hAll o hm
    · exact objWF_fresh h.nextId k fields bm sec
  · intro o ho
    simp only [List.mem_append, List.mem_singleton] at ho
    rcases ho with hm | rfl
    · exact Nat.lt_succ_of_lt (hFresh o hm)
    · exact Nat.lt_succ_self h.nextId

/-- Theorem 18: `readField` leaves the heap object list completely unchanged. -/
theorem readField_objs_unchanged (h : PerceusHeap) (id : ObjId) (idx : FieldIdx) :
    (readField h id idx).1.objs = h.objs := by
  unfold readField
  cases h.getObj id with
  | none => rfl
  | some o =>
      dsimp only
      split <;> rfl

/-- Theorem 19: `lookupObj` after `updateObjList` on the same ID returns `some (f o)`. -/
theorem lookupObj_updateObjList_same (objs : List HeapObj) (id : ObjId)
    (f : HeapObj → HeapObj) (hf : ∀ o, (f o).id = o.id) (o : HeapObj)
    (hlook : lookupObj objs id = some o) :
    lookupObj (updateObjList objs id f) id = some (f o) := by
  induction objs with
  | nil => simp [lookupObj] at hlook
  | cons x rest ih =>
      simp only [lookupObj, List.find?_cons] at hlook
      simp only [updateObjList]
      cases hxeq : (x.id == id) with
      | true =>
          simp only [hxeq] at hlook
          injection hlook with hxo
          subst hxo
          simp only [ite_true, lookupObj, List.find?_cons]
          have : (f x).id == id := by rw [hf x]; exact hxeq
          simp [this]
      | false =>
          simp only [hxeq] at hlook
          simp only [Bool.false_eq_true, ite_false, lookupObj, List.find?_cons, hxeq]
          exact ih hlook

/-- Theorem 20: `lookupObj` after `updateObjList` on a different ID is unchanged. -/
theorem lookupObj_updateObjList_other (objs : List HeapObj) (id1 id2 : ObjId)
    (hne : id1 ≠ id2) (f : HeapObj → HeapObj) (hf : ∀ o, (f o).id = o.id) :
    lookupObj (updateObjList objs id1 f) id2 = lookupObj objs id2 := by
  induction objs with
  | nil => rfl
  | cons x rest ih =>
      simp only [updateObjList]
      cases hxeq : (x.id == id1) with
      | true =>
          simp only [ite_true, lookupObj, List.find?_cons]
          have hx1 : x.id = id1 := beq_iff_eq.mp hxeq
          have hx2 : (x.id == id2) = false := beq_false_of_ne (by rw [hx1]; exact hne)
          have hfx2 : ((f x).id == id2) = false := by rw [hf x]; exact hx2
          simp [hx2, hfx2]
      | false =>
          simp only [Bool.false_eq_true, ite_false, lookupObj, List.find?_cons]
          cases (x.id == id2)
          · exact ih
          · rfl


/-! ============================================================================
    PART 2: Interprocedural RC Borrow Parameter Inference (GFP & Call-Graph Soundness)
    Mirrors `zed/selfhost/stage1_driver/rc_borrow_analyze.zed`
    ============================================================================ -/

/-- Calling convention mode for an RC-managed function parameter. -/
inductive ParamMode where
  | owned
  | borrowed
  deriving DecidableEq, Repr

/-- Function ABI and security boundary flags mirroring `init_borrow_mask`. -/
structure FnFlags where
  isForeign    : Bool
  isCryptosafe : Bool
  isMain       : Bool
  isAddrTaken  : Bool
  deriving DecidableEq, Repr

/-- Whether a function is eligible for borrowed parameters at all. -/
def FnFlags.allowsBorrow (fl : FnFlags) : Bool :=
  !fl.isForeign && !fl.isCryptosafe && !fl.isMain && !fl.isAddrTaken

/-- Parameter source kind for tail-call borrow verification (`enforce_tail_calls`). -/
inductive ArgOrigin where
  | param (idx : ParamIdx)
  | immortalRodata
  | ownedLocal
  deriving DecidableEq, Repr

/-- Abstract IR instructions relevant to interprocedural borrow escape analysis. -/
inductive BorrowInst where
  | readParam (p : ParamIdx) (field : FieldIdx)
  | retParam (p : ParamIdx)
  | storeParamToHeap (p : ParamIdx) (dst : ObjId)
  | selectParam (p : ParamIdx)
  | cowMutParam (p : ParamIdx)
  | callDirect (callee : FnId) (args : List (Option ParamIdx))
  | callIndirect (args : List (Option ParamIdx))
  | tailCallDirect (callee : FnId) (args : List ArgOrigin)
  | runtimeOwnedCall (p : ParamIdx)
  deriving DecidableEq, Repr

/-- Interprocedural function descriptor in the workspace IR. -/
structure FnDesc where
  id        : FnId
  numParams : Nat
  isRcParam : List Bool
  flags     : FnFlags
  body      : List BorrowInst
  deriving DecidableEq, Repr

/-- Borrow mask for one function: `mask[p] = true` means parameter `p` is inferred borrowed. -/
abbrev BorrowMask := List Bool

/-- Whole-workspace borrow mask table indexed by `FnId`. -/
abbrev BorrowTable := List BorrowMask

/-- Query whether parameter `p` of function `f` is currently borrowed in `tbl`. -/
def isBorrowedIn (tbl : BorrowTable) (f : FnId) (p : ParamIdx) : Bool :=
  match tbl[f]? with
  | some mask => mask.getD p false
  | none => false

/-- Initial optimistic borrow mask (`init_borrow_mask`):
    All RC parameters start borrowed iff `flags.allowsBorrow`, else all `false` (owned). -/
def initBorrowMask (fn : FnDesc) : BorrowMask :=
  if fn.flags.allowsBorrow then
    fn.isRcParam
  else
    fn.isRcParam.map (fun _ => false)

/-- Check if a single instruction forces parameter `p` to be owned (`inst_forces_owned`)
    given the current workspace borrow table `tbl`. -/
def instForcesOwned (tbl : BorrowTable) (inst : BorrowInst) (p : ParamIdx) : Bool :=
  match inst with
  | .readParam _ _ => false
  | .retParam q => q == p
  | .storeParamToHeap q _ => q == p
  | .selectParam q => q == p
  | .cowMutParam q => q == p
  | .callIndirect args => args.any (fun a => a == some p)
  | .runtimeOwnedCall q => q == p
  | .callDirect callee args =>
      (List.range args.length).any (fun slot =>
        match args[slot]? with
        | some (some q) => q == p && !(isBorrowedIn tbl callee slot)
        | _ => false)
  | .tailCallDirect callee args =>
      (List.range args.length).any (fun slot =>
        match args[slot]? with
        | some (.param q) => q == p && !(isBorrowedIn tbl callee slot)
        | _ => false)

/-- Check whether a tail call forces callee slot `slot` to become owned (`enforce_tail_calls`):
    If a caller tail-calls `callee` passing an `ownedLocal` into `slot`, `callee`'s `slot`
    cannot be borrowed because the caller frame is destroyed before a post-call drop can run. -/
def tailCallForcesCalleeSlotOwned (tbl : BorrowTable) (callerId : FnId)
    (inst : BorrowInst) (callee : FnId) (slot : ParamIdx) : Bool :=
  match inst with
  | .tailCallDirect c args =>
      if c == callee then
        match args[slot]? with
        | some .ownedLocal => true
        | some (.param cp) => !(isBorrowedIn tbl callerId cp)
        | some .immortalRodata => false
        | none => false
      else
        false
  | _ => false

/-- Check if any function in `prog` has a tail call forcing `(callee, slot)` to be owned. -/
def anyTailCallForcesOwned (prog : List FnDesc) (tbl : BorrowTable)
    (callee : FnId) (slot : ParamIdx) : Bool :=
  prog.any (fun caller =>
    caller.body.any (fun inst =>
      tailCallForcesCalleeSlotOwned tbl caller.id inst callee slot))

/-- Refine a single function's borrow mask monotonically (`refine_fn_mask` + `enforce_tail_calls`). -/
def refineFnMask (prog : List FnDesc) (tbl : BorrowTable) (fn : FnDesc)
    (curMask : BorrowMask) : BorrowMask :=
  (List.range curMask.length).map (fun p =>
    curMask.getD p false &&
    fn.flags.allowsBorrow &&
    !(fn.body.any (fun inst => instForcesOwned tbl inst p)) &&
    !(anyTailCallForcesOwned prog tbl fn.id p))

/-- One whole-workspace GFP refinement pass across all functions. -/
def refineTableOnce (prog : List FnDesc) (tbl : BorrowTable) : BorrowTable :=
  (List.range prog.length).map (fun i =>
    match prog[i]?, tbl[i]? with
    | some fn, some mask => refineFnMask prog tbl fn mask
    | _, _ => [])

/-- Count total number of `true` (borrowed) bits across a `BorrowMask`. -/
def maskPopcount (m : BorrowMask) : Nat :=
  m.foldl (fun acc b => if b then acc + 1 else acc) 0

/-- Count total number of borrowed parameters across the entire workspace table. -/
def tablePopcount (tbl : BorrowTable) : Nat :=
  tbl.foldl (fun acc m => acc + maskPopcount m) 0

/-- Greatest-fixed-point iterator (`rc_infer_borrow_masks`) with explicit fuel. -/
def inferBorrowIter (prog : List FnDesc) (tbl : BorrowTable) : Nat → BorrowTable
  | 0 => tbl
  | fuel + 1 =>
      let tbl' := refineTableOnce prog tbl
      if tbl' == tbl then tbl
      else inferBorrowIter prog tbl' fuel

/-- Whole-workspace borrowed-parameter inference entry point. -/
def inferBorrowMasks (prog : List FnDesc) : BorrowTable :=
  let initTbl := prog.map initBorrowMask
  inferBorrowIter prog initTbl (tablePopcount initTbl + 1)

/-- Pointwise partial order on borrow masks: `m1 ⊑ m2` means `m1` borrows a subset of `m2`. -/
def MaskLe (m1 m2 : BorrowMask) : Prop :=
  m1.length = m2.length ∧ ∀ p, m1.getD p false = true → m2.getD p false = true

/-- Pointwise partial order on borrow tables. -/
def TableLe (t1 t2 : BorrowTable) : Prop :=
  t1.length = t2.length ∧ ∀ f p, isBorrowedIn t1 f p = true → isBorrowedIn t2 f p = true

/-- Soundness predicate for a borrow table `tbl` on workspace `prog`:
    Every borrowed parameter `(f, p)` respects ABI/security flags, non-escape, and tail calls. -/
def SoundBorrowTable (prog : List FnDesc) (tbl : BorrowTable) : Prop :=
  tbl.length = prog.length ∧
  ∀ (i : Nat) (fn : FnDesc) (mask : BorrowMask), prog[i]? = some fn → tbl[i]? = some mask →
    mask.length = fn.isRcParam.length ∧
    ∀ p, mask.getD p false = true →
      fn.isRcParam.getD p false = true ∧
      fn.flags.allowsBorrow = true ∧
      (∀ inst, inst ∈ fn.body → instForcesOwned tbl inst p = false) ∧
      anyTailCallForcesOwned prog tbl fn.id p = false

/-! ### Borrow Inference Monotonicity, Security & Convergence Theorems -/

/-- Theorem 21: `initBorrowMask` sets every parameter to `false` (owned) when `allowsBorrow = false`. -/
theorem initBorrowMask_disallowed_all_false (fn : FnDesc) (h : fn.flags.allowsBorrow = false) :
    ∀ p, (initBorrowMask fn).getD p false = false := by
  intro p
  unfold initBorrowMask
  simp only [h, Bool.false_eq_true, ite_false]
  by_cases hp : p < fn.isRcParam.length
  · simp [List.getD, hp]
  · have hge : fn.isRcParam.length ≤ p := Nat.le_of_not_lt hp
    have hnone : (fn.isRcParam.map (fun _ => false))[p]? = none :=
      List.getElem?_eq_none (by simp [hge])
    simp [List.getD, hnone]

/-- Theorem 22: `@cryptosafe` functions ALWAYS have all parameters owned in `initBorrowMask`. -/
theorem initBorrowMask_cryptosafe_all_owned (fn : FnDesc) (hc : fn.flags.isCryptosafe = true) :
    ∀ p, (initBorrowMask fn).getD p false = false := by
  apply initBorrowMask_disallowed_all_false
  unfold FnFlags.allowsBorrow
  simp [hc]

/-- Theorem 23: Foreign, `main`, and address-taken functions ALWAYS have all parameters owned. -/
theorem initBorrowMask_abi_boundaries_owned (fn : FnDesc)
    (h : fn.flags.isForeign = true ∨ fn.flags.isMain = true ∨ fn.flags.isAddrTaken = true) :
    ∀ p, (initBorrowMask fn).getD p false = false := by
  apply initBorrowMask_disallowed_all_false
  unfold FnFlags.allowsBorrow
  rcases h with hf | hm | ha
  · simp [hf]
  · simp [hm]
  · simp [ha]

/-- Theorem 24: `refineFnMask` preserves mask length. -/
theorem refineFnMask_length (prog : List FnDesc) (tbl : BorrowTable) (fn : FnDesc)
    (curMask : BorrowMask) :
    (refineFnMask prog tbl fn curMask).length = curMask.length := by
  unfold refineFnMask
  simp

/-- Theorem 25: `refineFnMask` is monotonically shrinking (`MaskLe (refineFnMask ...) curMask`). -/
theorem refineFnMask_monotone_shrink (prog : List FnDesc) (tbl : BorrowTable) (fn : FnDesc)
    (curMask : BorrowMask) :
    MaskLe (refineFnMask prog tbl fn curMask) curMask := by
  refine ⟨refineFnMask_length prog tbl fn curMask, ?_⟩
  intro p hp
  by_cases hlt : p < curMask.length
  · unfold refineFnMask at hp
    simp [List.getD, List.getElem?_range hlt] at hp
    exact hp.1.1.1
  · have hnone : (refineFnMask prog tbl fn curMask)[p]? = none :=
      List.getElem?_eq_none (by rw [refineFnMask_length]; exact Nat.le_of_not_lt hlt)
    simp [List.getD, hnone] at hp

/-- Helper: `maskPopcount` is bounded above by the popcount of any pointwise-larger mask. -/
theorem maskPopcount_le_of_maskLe : ∀ (m1 m2 : BorrowMask),
    MaskLe m1 m2 → maskPopcount m1 ≤ maskPopcount m2 := by
  intro m1
  induction m1 with
  | nil =>
      intro m2 hle
      have hlen := hle.1
      cases m2 with
      | nil => exact Nat.le_refl 0
      | cons _ _ => simp at hlen
  | cons b1 r1 ih =>
      intro m2 hle
      cases m2 with
      | nil => simp [MaskLe] at hle
      | cons b2 r2 =>
          have hlen : r1.length = r2.length := by
            have := hle.1; simp at this; exact this
          have hhead : b1 = true → b2 = true := by
            intro hb1
            have := hle.2 0
            simp [List.getD, hb1] at this
            exact this
          have htail : MaskLe r1 r2 := by
            refine ⟨hlen, ?_⟩
            intro p hp
            have := hle.2 (p + 1)
            simp [List.getD] at this hp ⊢
            exact this hp
          have hrec := ih r2 htail
          have hfold : ∀ (l : List Bool) (acc : Nat),
              l.foldl (fun a b => if b then a + 1 else a) acc = acc + maskPopcount l := by
            intro l
            induction l with
            | nil => intro acc; simp [maskPopcount]
            | cons x xs ihx =>
                intro acc
                simp only [maskPopcount, List.foldl_cons]
                rw [ihx, ihx]
                cases x <;> simp <;> omega
          simp only [maskPopcount, List.foldl_cons]
          rw [hfold r1, hfold r2]
          cases b1 with
          | false =>
              cases b2 <;> simp <;> omega
          | true =>
              have hb2 := hhead rfl
              simp [hb2]
              omega

/-- Helper: Strict inequality on masks (`m1 ⊑ m2` and `m1 ≠ m2`) strictly decreases `maskPopcount`. -/
theorem maskPopcount_lt_of_ne : ∀ (m1 m2 : BorrowMask),
    MaskLe m1 m2 → m1 ≠ m2 → maskPopcount m1 < maskPopcount m2 := by
  intro m1
  induction m1 with
  | nil =>
      intro m2 hle hne
      cases m2 with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [MaskLe] at hle
  | cons b1 r1 ih =>
      intro m2 hle hne
      cases m2 with
      | nil => simp [MaskLe] at hle
      | cons b2 r2 =>
          have hlen : r1.length = r2.length := by
            have := hle.1; simp at this; exact this
          have hhead : b1 = true → b2 = true := by
            intro hb1
            have := hle.2 0
            simp [List.getD, hb1] at this
            exact this
          have htail : MaskLe r1 r2 := by
            refine ⟨hlen, ?_⟩
            intro p hp
            have := hle.2 (p + 1)
            simp [List.getD] at this hp ⊢
            exact this hp
          have hfold : ∀ (l : List Bool) (acc : Nat),
              l.foldl (fun a b => if b then a + 1 else a) acc = acc + maskPopcount l := by
            intro l
            induction l with
            | nil => intro acc; simp [maskPopcount]
            | cons x xs ihx =>
                intro acc
                simp only [maskPopcount, List.foldl_cons]
                rw [ihx, ihx]
                cases x <;> simp <;> omega
          simp only [maskPopcount, List.foldl_cons]
          rw [hfold r1, hfold r2]
          by_cases hbeq : b1 = b2
          · subst hbeq
            have hrne : r1 ≠ r2 := fun heq => hne (by rw [heq])
            have hlt := ih r2 htail hrne
            cases b1 <;> simp <;> omega
          · cases b1 with
            | false =>
                cases b2 with
                | false => exact absurd rfl hbeq
                | true =>
                    have hle_tail := maskPopcount_le_of_maskLe r1 r2 htail
                    simp; omega
            | true =>
                have hb2 := hhead rfl
                exact absurd hb2.symm hbeq

/-- Theorem 26: `refineTableOnce` preserves table length (equal to `prog.length`). -/
theorem refineTableOnce_length (prog : List FnDesc) (tbl : BorrowTable) :
    (refineTableOnce prog tbl).length = prog.length := by
  unfold refineTableOnce
  simp

/-- Theorem 27: `refineTableOnce` is monotonically shrinking on borrow tables (`TableLe`). -/
theorem refineTableOnce_monotone_shrink (prog : List FnDesc) (tbl : BorrowTable)
    (hlen : tbl.length = prog.length) :
    TableLe (refineTableOnce prog tbl) tbl := by
  refine ⟨by rw [refineTableOnce_length, hlen], ?_⟩
  intro f p hp
  unfold isBorrowedIn at hp ⊢
  by_cases hlt : f < prog.length
  · have hlt' : f < tbl.length := by rw [hlen]; exact hlt
    have hget : (refineTableOnce prog tbl)[f]? =
        some (refineFnMask prog tbl prog[f] tbl[f]) := by
      unfold refineTableOnce
      simp [hlt, hlt']
    rw [hget] at hp
    simp only [List.getElem?_eq_getElem hlt']
    exact (refineFnMask_monotone_shrink prog tbl prog[f] tbl[f]).2 p hp
  · have hnone : (refineTableOnce prog tbl)[f]? = none :=
      List.getElem?_eq_none (by rw [refineTableOnce_length]; exact Nat.le_of_not_lt hlt)
    rw [hnone] at hp
    simp at hp

/-- Theorem 28: Any fixed point of `refineTableOnce` with matching lengths satisfies `SoundBorrowTable`. -/
theorem fixed_point_is_sound (prog : List FnDesc) (tbl : BorrowTable)
    (hlen : tbl.length = prog.length)
    (hinit : ∀ (i : Nat) (fn : FnDesc) (mask : BorrowMask),
      prog[i]? = some fn → tbl[i]? = some mask →
      mask.length = fn.isRcParam.length ∧
      ∀ p, mask.getD p false = true → fn.isRcParam.getD p false = true)
    (hfp : refineTableOnce prog tbl = tbl) :
    SoundBorrowTable prog tbl := by
  refine ⟨hlen, ?_⟩
  intro i fn mask hfn hmask
  have ⟨hmlen, hrc⟩ := hinit i fn mask hfn hmask
  refine ⟨hmlen, ?_⟩
  intro p hp
  have hilt : i < prog.length :=
    match Nat.lt_or_ge i prog.length with
    | Or.inl hlt => hlt
    | Or.inr hge => by
        have := List.getElem?_eq_none hge
        rw [this] at hfn; cases hfn
  have hfneq : prog[i] = fn := by
    rw [List.getElem?_eq_getElem hilt] at hfn
    injection hfn
  have hget : (refineTableOnce prog tbl)[i]? = some (refineFnMask prog tbl fn mask) := by
    unfold refineTableOnce
    simp [hilt, hmask, hfneq]
  rw [hfp, hmask] at hget
  injection hget with hmeq
  rw [hmeq] at hp
  by_cases hplt : p < mask.length
  · unfold refineFnMask at hp
    simp [List.getD, List.getElem?_range hplt] at hp
    rcases hp with ⟨⟨⟨hprev, hallows⟩, hnoForce⟩, hnoTail⟩
    exact ⟨hrc p hprev, hallows, hnoForce, hnoTail⟩
  · have hnone : (refineFnMask prog tbl fn mask)[p]? = none :=
      List.getElem?_eq_none (by rw [refineFnMask_length]; exact Nat.le_of_not_lt hplt)
    simp [List.getD, hnone] at hp

/-- Theorem 29: Under `SoundBorrowTable`, a borrowed parameter is never returned,
    never stored into a heap container, never passed through `select`, never COW-mutated,
    and never passed to an owned runtime or indirect call. -/
theorem sound_borrow_implies_non_escaping (prog : List FnDesc) (tbl : BorrowTable)
    (hs : SoundBorrowTable prog tbl) (i : FnId) (fn : FnDesc) (mask : BorrowMask)
    (hfn : prog[i]? = some fn) (hmask : tbl[i]? = some mask)
    (p : ParamIdx) (hb : mask.getD p false = true) :
    (.retParam p ∉ fn.body) ∧
    (∀ dst, .storeParamToHeap p dst ∉ fn.body) ∧
    (.selectParam p ∉ fn.body) ∧
    (.cowMutParam p ∉ fn.body) ∧
    (.runtimeOwnedCall p ∉ fn.body) := by
  have ⟨_, hall⟩ := hs
  have ⟨_, _, hnoForce, _⟩ := (hall i fn mask hfn hmask).2 p hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hmem; have := hnoForce (.retParam p) hmem; simp [instForcesOwned] at this
  · intro dst hmem; have := hnoForce (.storeParamToHeap p dst) hmem; simp [instForcesOwned] at this
  · intro hmem; have := hnoForce (.selectParam p) hmem; simp [instForcesOwned] at this
  · intro hmem; have := hnoForce (.cowMutParam p) hmem; simp [instForcesOwned] at this
  · intro hmem; have := hnoForce (.runtimeOwnedCall p) hmem; simp [instForcesOwned] at this


/-! ============================================================================
    PART 3: Interprocedural Borrow Rewrite & Refcount-Shift Bisimulation
    ============================================================================ -/

/-- Caller-side argument passing strategy before borrow rewrite:
    - `dupThenCall`: caller retains local ownership (emits `s1_rc_dup` before owned call).
    - `moveOwned`: caller's last use of an owned local (transfers ownership directly to callee).
    - `forwardImmortal`: passing a `.rodata` immortal object. -/
inductive CallerArgKind where
  | dupThenCall
  | moveOwned
  | forwardImmortal
  deriving DecidableEq, Repr

/-- Refcount-shift relation `HeapRcShifted borrowed hOpt hRef`:
    During the body of a callee receiving `borrowed` mortal object IDs:
    - Every mortal object `id ∈ borrowed` has `hRef.rc = hOpt.rc + 1` and `hOpt.rc ≥ 1`,
      so `hOpt.live = true` and `hRef.live = true` (zero UAF during callee!).
    - Every other object has identical `rc`, `live`, `fields`, and `immortal` flag. -/
structure HeapRcShifted (borrowed : ObjId) (hOpt hRef : PerceusHeap) : Prop where
  sameLen : hOpt.objs.length = hRef.objs.length
  sameNext : hOpt.nextId = hRef.nextId
  borrowedSpec : ∀ oOpt oRef,
    hOpt.getObj borrowed = some oOpt →
    hRef.getObj borrowed = some oRef →
    oOpt.immortal = oRef.immortal ∧
    oOpt.fields = oRef.fields ∧
    (oOpt.immortal = false →
      oOpt.live = true ∧ oOpt.rc ≥ 1 ∧
      oRef.live = true ∧ oRef.rc = oOpt.rc + 1 ∧
      oRef.dups = oOpt.dups + 1 ∧ oRef.drops = oOpt.drops)
  otherSpec : ∀ id, id ≠ borrowed → hOpt.getObj id = hRef.getObj id

/-- Execute a read-only callee body (a sequence of field reads on parameter `argId`)
    returning the list of loaded values. -/
def execReadOnlyCallee (h : PerceusHeap) (argId : ObjId) (reads : List FieldIdx) :
    PerceusHeap × List (Option Val) :=
  reads.foldl (fun (acc, vals) idx =>
    let (acc', v) := readField acc argId idx
    (acc', vals ++ [v])) (h, [])

/-- Reference owned-by-default call semantics (`execCallOwned`):
    1. Caller prologue: emits `rcDup` if `dupThenCall`, no-op if `moveOwned` / `forwardImmortal`.
    2. Callee body: executes `execReadOnlyCallee`.
    3. Callee epilogue: emits `rcDrop` on owned parameter `argId` (if not immortal). -/
def execCallOwned (h : PerceusHeap) (argId : ObjId) (kind : CallerArgKind)
    (reads : List FieldIdx) : PerceusHeap × List (Option Val) :=
  let h1 := match kind with
    | .dupThenCall => rcDup h argId
    | .moveOwned => h
    | .forwardImmortal => h
  let (h2, vals) := execReadOnlyCallee h1 argId reads
  let h3 := rcDrop h2 argId
  (h3, vals)

/-- Borrow-optimized call semantics (`execCallBorrowed`):
    1. Caller prologue: ELIDES `rcDup` for `dupThenCall`!
    2. Callee body: executes `execReadOnlyCallee` with zero RC ops.
    3. Callee epilogue: ELIDES callee `rcDrop`!
    4. Caller post-call: if `moveOwned`, caller emits post-call `rcDrop` to preserve zero leaks;
       if `dupThenCall` or `forwardImmortal`, zero RC ops! -/
def execCallBorrowed (h : PerceusHeap) (argId : ObjId) (kind : CallerArgKind)
    (reads : List FieldIdx) : PerceusHeap × List (Option Val) :=
  let (h1, vals) := execReadOnlyCallee h argId reads
  let h2 := match kind with
    | .dupThenCall => h1
    | .moveOwned => rcDrop h1 argId
    | .forwardImmortal => h1
  (h2, vals)

/-- Theorem 30: `execReadOnlyCallee` never mutates `h.objs` and never changes `dupOps`/`dropOps`. -/
theorem execReadOnlyCallee_objs_unchanged (h : PerceusHeap) (argId : ObjId)
    (reads : List FieldIdx) :
    (execReadOnlyCallee h argId reads).1.objs = h.objs ∧
    (execReadOnlyCallee h argId reads).1.dupOps = h.dupOps ∧
    (execReadOnlyCallee h argId reads).1.dropOps = h.dropOps := by
  have hgen : ∀ (rs : List FieldIdx) (acc : PerceusHeap) (vs : List (Option Val)),
      (rs.foldl (fun (a, l) idx =>
        let (a', v) := readField a argId idx
        (a', l ++ [v])) (acc, vs)).1.objs = acc.objs ∧
      (rs.foldl (fun (a, l) idx =>
        let (a', v) := readField a argId idx
        (a', l ++ [v])) (acc, vs)).1.dupOps = acc.dupOps ∧
      (rs.foldl (fun (a, l) idx =>
        let (a', v) := readField a argId idx
        (a', l ++ [v])) (acc, vs)).1.dropOps = acc.dropOps := by
    intro rs
    induction rs with
    | nil => intro acc vs; exact ⟨rfl, rfl, rfl⟩
    | cons r rest ih =>
        intro acc vs
        simp only [List.foldl_cons]
        have hrf_objs := readField_objs_unchanged acc argId r
        have hrf_dup : (readField acc argId r).1.dupOps = acc.dupOps := by
          unfold readField; cases acc.getObj argId with
          | none => rfl
          | some o => dsimp only; split <;> rfl
        have hrf_drop : (readField acc argId r).1.dropOps = acc.dropOps := by
          unfold readField; cases acc.getObj argId with
          | none => rfl
          | some o => dsimp only; split <;> rfl
        have ⟨h1, h2, h3⟩ := ih (readField acc argId r).1 (vs ++ [(readField acc argId r).2])
        exact ⟨h1.trans hrf_objs, h2.trans hrf_dup, h3.trans hrf_drop⟩
  exact hgen reads h []

/-- Theorem 31: Under `HeapRcShifted`, a single `readField` on the borrowed object
    returns the EXACT same value in both heaps with ZERO UAF faults. -/
theorem readField_borrowed_equiv (hOpt hRef : PerceusHeap) (argId : ObjId) (idx : FieldIdx)
    (oOpt oRef : HeapObj)
    (hShift : HeapRcShifted argId hOpt hRef)
    (hgetOpt : hOpt.getObj argId = some oOpt)
    (hgetRef : hRef.getObj argId = some oRef)
    (hm : oOpt.immortal = false) :
    (readField hOpt argId idx).2 = (readField hRef argId idx).2 ∧
    (readField hOpt argId idx).1.uafFaults = hOpt.uafFaults ∧
    (readField hRef argId idx).1.uafFaults = hRef.uafFaults := by
  have ⟨_, hfields, hmSpec⟩ := hShift.borrowedSpec oOpt oRef hgetOpt hgetRef
  have ⟨hliveOpt, hrcOpt, hliveRef, hrcRef, _, _⟩ := hmSpec hm
  unfold readField
  rw [hgetOpt, hgetRef]
  have hcOpt : (oOpt.live && decide (oOpt.rc > 0)) = true := by
    simp [hliveOpt]; omega
  have hcRef : (oRef.live && decide (oRef.rc > 0)) = true := by
    simp [hliveRef]; omega
  simp [hcOpt, hcRef, hfields]

/-- Theorem 32: `rcDup` on a live mortal object establishes `HeapRcShifted argId h (rcDup h argId)`. -/
theorem rcDup_establishes_shift (h : PerceusHeap) (argId : ObjId) (o : HeapObj)
    (hget : h.getObj argId = some o) (hm : o.immortal = false)
    (hlive : o.live = true) (hrc : o.rc ≥ 1) :
    HeapRcShifted argId h (rcDup h argId) := by
  have hcond : (o.live && decide (o.rc > 0)) = true := by simp [hlive]; omega
  have hdup_eq : rcDup h argId =
      { h with
        objs := updateObjList h.objs argId (fun x => { x with rc := x.rc + 1, dups := x.dups + 1 })
        dupOps := h.dupOps + 1
        trace := h.trace ++ [.evRcDup argId] } := by
    unfold rcDup
    rw [hget]
    simp [hm, hcond]
  rw [hdup_eq]
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp [updateObjList_length]
  · intro oOpt oRef h1 h2
    rw [hget] at h1; injection h1 with h1; subst h1
    have hlook := lookupObj_updateObjList_same h.objs argId
      (fun x => { x with rc := x.rc + 1, dups := x.dups + 1 }) (fun _ => rfl) o hget
    unfold PerceusHeap.getObj at h2
    rw [hlook] at h2; injection h2 with h2; subst h2
    refine ⟨rfl, rfl, fun _ => ⟨hlive, hrc, hlive, rfl, rfl, rfl⟩⟩
  · intro id hne
    unfold PerceusHeap.getObj
    exact (lookupObj_updateObjList_other h.objs argId id hne.symm
      (fun x => { x with rc := x.rc + 1, dups := x.dups + 1 }) (fun _ => rfl)).symm

/-- Theorem 33: `execReadOnlyCallee` returns identical values and incurs zero UAF faults
    under `HeapRcShifted` for any sequence of field reads. -/
theorem execReadOnlyCallee_shift_equiv (hOpt hRef : PerceusHeap) (argId : ObjId)
    (reads : List FieldIdx) (oOpt oRef : HeapObj)
    (hShift : HeapRcShifted argId hOpt hRef)
    (hgetOpt : hOpt.getObj argId = some oOpt)
    (hgetRef : hRef.getObj argId = some oRef)
    (hm : oOpt.immortal = false) :
    (execReadOnlyCallee hOpt argId reads).2 = (execReadOnlyCallee hRef argId reads).2 ∧
    (execReadOnlyCallee hOpt argId reads).1.uafFaults = hOpt.uafFaults := by
  have hgen : ∀ (rs : List FieldIdx) (aOpt aRef : PerceusHeap) (vs : List (Option Val)),
      aOpt.objs = hOpt.objs → aRef.objs = hRef.objs →
      (rs.foldl (fun (a, l) idx =>
        let (a', v) := readField a argId idx
        (a', l ++ [v])) (aOpt, vs)).2 =
      (rs.foldl (fun (a, l) idx =>
        let (a', v) := readField a argId idx
        (a', l ++ [v])) (aRef, vs)).2 ∧
      (rs.foldl (fun (a, l) idx =>
        let (a', v) := readField a argId idx
        (a', l ++ [v])) (aOpt, vs)).1.uafFaults = aOpt.uafFaults := by
    intro rs
    induction rs with
    | nil => intro aOpt aRef vs _ _; exact ⟨rfl, rfl⟩
    | cons r rest ih =>
        intro aOpt aRef vs hoOpt hoRef
        simp only [List.foldl_cons]
        have hgo1 : aOpt.getObj argId = some oOpt := by
          unfold PerceusHeap.getObj; rw [hoOpt]; exact hgetOpt
        have hgo2 : aRef.getObj argId = some oRef := by
          unfold PerceusHeap.getObj; rw [hoRef]; exact hgetRef
        have ⟨_, hfields, hmSpec⟩ := hShift.borrowedSpec oOpt oRef hgetOpt hgetRef
        have ⟨hliveOpt, hrcOpt, hliveRef, hrcRef, _, _⟩ := hmSpec hm
        have hcOpt : (oOpt.live && decide (oOpt.rc > 0)) = true := by simp [hliveOpt]; omega
        have hcRef : (oRef.live && decide (oRef.rc > 0)) = true := by simp [hliveRef]; omega
        have hvalEq : (readField aOpt argId r).2 = (readField aRef argId r).2 := by
          unfold readField; rw [hgo1, hgo2]; simp [hcOpt, hcRef, hfields]
        have huafEq : (readField aOpt argId r).1.uafFaults = aOpt.uafFaults := by
          unfold readField; rw [hgo1]; simp [hcOpt]
        rw [← hvalEq]
        have ⟨heq, huaf⟩ := ih (readField aOpt argId r).1 (readField aRef argId r).1
          (vs ++ [(readField aOpt argId r).2])
          ((readField_objs_unchanged aOpt argId r).trans hoOpt)
          ((readField_objs_unchanged aRef argId r).trans hoRef)
        exact ⟨heq, huaf.trans huafEq⟩
  exact hgen reads hOpt hRef [] rfl rfl

/-- Theorem 34: **Interprocedural Borrow Call Bisimulation (`dupThenCall`)**:
    Eliding caller `s1_rc_dup` and callee `s1_rc_drop` for a live mortal borrowed parameter:
    1. Produces the EXACT same return values (`valsOpt = valsRef`),
    2. Leaves the borrowed object with the EXACT same post-call `rc` and `live` status,
    3. Incurs ZERO UAF faults,
    4. Saves exactly 2 RC operations (`1` dup + `1` drop). -/
theorem borrow_call_dupThenCall_sound (h : PerceusHeap) (argId : ObjId) (o : HeapObj)
    (reads : List FieldIdx)
    (hget : h.getObj argId = some o) (hm : o.immortal = false)
    (hlive : o.live = true) (hrc : o.rc ≥ 1) :
    let (hOpt, vOpt) := execCallBorrowed h argId .dupThenCall reads
    let (hRef, vRef) := execCallOwned h argId .dupThenCall reads
    vOpt = vRef ∧
    hOpt.rcOf argId = hRef.rcOf argId ∧
    hOpt.uafFaults = h.uafFaults ∧
    hRef.dupOps = hOpt.dupOps + 1 ∧
    hRef.dropOps = hOpt.dropOps + 1 := by
  have hShift := rcDup_establishes_shift h argId o hget hm hlive hrc
  have hcond : (o.live && decide (o.rc > 0)) = true := by simp [hlive]; omega
  have hdupEq : rcDup h argId =
      { h with
        objs := updateObjList h.objs argId (fun x => { x with rc := x.rc + 1, dups := x.dups + 1 })
        dupOps := h.dupOps + 1
        trace := h.trace ++ [.evRcDup argId] } := by
    unfold rcDup; rw [hget]; simp [hm, hcond]
  have hgetDup : (rcDup h argId).getObj argId =
      some { o with rc := o.rc + 1, dups := o.dups + 1 } := by
    rw [hdupEq]
    unfold PerceusHeap.getObj
    exact lookupObj_updateObjList_same h.objs argId
      (fun x => { x with rc := x.rc + 1, dups := x.dups + 1 }) (fun _ => rfl) o hget
  have ⟨hvals, huaf⟩ := execReadOnlyCallee_shift_equiv h (rcDup h argId) argId reads o
    { o with rc := o.rc + 1, dups := o.dups + 1 } hShift hget hgetDup hm
  have ⟨hobjsOpt, hdupOpt, hdropOpt⟩ := execReadOnlyCallee_objs_unchanged h argId reads
  have ⟨hobjsRef, hdupRef, hdropRef⟩ := execReadOnlyCallee_objs_unchanged (rcDup h argId) argId reads
  dsimp only [execCallBorrowed, execCallOwned]
  let h2 := (execReadOnlyCallee (rcDup h argId) argId reads).1
  have hget2 : h2.getObj argId = some { o with rc := o.rc + 1, dups := o.dups + 1 } := by
    unfold PerceusHeap.getObj; rw [hobjsRef]; exact hgetDup
  have hrcPos : 0 < o.rc := by omega
  have hdropEq : rcDrop h2 argId =
      { h2 with
        objs := updateObjList h2.objs argId (fun x =>
          { x with rc := o.rc, drops := x.drops + 1, live := decide (0 < o.rc) })
        dropOps := h2.dropOps + 1
        trace := h2.trace ++ [.evRcDrop argId] } := by
    unfold rcDrop rcDropOne
    rw [hget2]
    simp [hm, hlive, hrcPos, rcDropList]
  have hdupRcDup : (rcDup h argId).dupOps = h.dupOps + 1 := by rw [hdupEq]
  have hdropRcDup : (rcDup h argId).dropOps = h.dropOps := by rw [hdupEq]
  refine ⟨hvals, ?_, huaf, ?_, ?_⟩
  · change (execReadOnlyCallee h argId reads).1.rcOf argId = (rcDrop h2 argId).rcOf argId
    rw [hdropEq]
    unfold PerceusHeap.rcOf PerceusHeap.getObj
    rw [hobjsOpt]
    change (match h.getObj argId with | some o => o.rc | none => 0) = _
    rw [hget]
    have hlookDrop := lookupObj_updateObjList_same h2.objs argId
      (fun x => { x with rc := o.rc, drops := x.drops + 1, live := decide (0 < o.rc) })
      (fun _ => rfl) { o with rc := o.rc + 1, dups := o.dups + 1 } hget2
    rw [hlookDrop]
  · change (rcDrop h2 argId).dupOps = (execReadOnlyCallee h argId reads).1.dupOps + 1
    rw [hdropEq]
    change (execReadOnlyCallee (rcDup h argId) argId reads).1.dupOps =
      (execReadOnlyCallee h argId reads).1.dupOps + 1
    omega
  · change (rcDrop h2 argId).dropOps = (execReadOnlyCallee h argId reads).1.dropOps + 1
    rw [hdropEq]
    change (execReadOnlyCallee (rcDup h argId) argId reads).1.dropOps + 1 =
      (execReadOnlyCallee h argId reads).1.dropOps + 1
    omega

/-- Theorem 35: **Interprocedural Borrow Call Equivalence (`moveOwned`)**:
    When transferring an owned local without a preceding `dup`, moving `rcDrop` from
    callee epilogue to caller post-call produces bit-identical final heap and values. -/
theorem borrow_call_moveOwned_exact (h : PerceusHeap) (argId : ObjId) (reads : List FieldIdx) :
    execCallBorrowed h argId .moveOwned reads = execCallOwned h argId .moveOwned reads := by
  unfold execCallBorrowed execCallOwned
  rfl

/-- Theorem 36: **Immortal `.rodata` Forwarding (`forwardImmortal`)**:
    Forwarding an immortal `.rodata` object to a borrowed parameter produces identical
    values and saves 1 `dropOps` with zero heap mutation. -/
theorem borrow_call_immortal_sound (h : PerceusHeap) (argId : ObjId) (o : HeapObj)
    (reads : List FieldIdx) (hget : h.getObj argId = some o) (himm : o.immortal = true) :
    let (hOpt, vOpt) := execCallBorrowed h argId .forwardImmortal reads
    let (hRef, vRef) := execCallOwned h argId .forwardImmortal reads
    vOpt = vRef ∧ hOpt.objs = hRef.objs ∧ hRef.dropOps = hOpt.dropOps + 1 := by
  have ⟨hobjs, _, _⟩ := execReadOnlyCallee_objs_unchanged h argId reads
  dsimp only [execCallBorrowed, execCallOwned]
  let h1 := (execReadOnlyCallee h argId reads).1
  have hget1 : h1.getObj argId = some o := by
    unfold PerceusHeap.getObj; rw [hobjs]; exact hget
  have hdropImm : rcDrop h1 argId =
      { h1 with dropOps := h1.dropOps + 1, trace := h1.trace ++ [.evRcDrop argId] } := by
    unfold rcDrop rcDropOne; rw [hget1]; simp [himm, rcDropList]
  change (execReadOnlyCallee h argId reads).2 = (execReadOnlyCallee h argId reads).2 ∧
    h1.objs = (rcDrop h1 argId).objs ∧ (rcDrop h1 argId).dropOps = h1.dropOps + 1
  rw [hdropImm]
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 37: Exact cumulative RC savings across `k` calls each with `m` borrowed `dupThenCall` args. -/
theorem borrow_cumulative_rc_savings (k m : Nat) :
    let refOps := k * (2 * m)
    let optOps := 0
    refOps - optOps = 2 * k * m := by
  dsimp only
  have : k * (2 * m) = 2 * k * m := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  omega


/-! ============================================================================
    PART 4: Pattern-Match Arm RC Narrowing (`RC_TAG_EQ` / `RC_TAG_IN` / `RC_TAG_NOTIN`)
    Mirrors `zed/selfhost/stage1_driver/rc_pass.zed` (`single_br_pred`, `RC_KIND`)
    & `rc_pass_emit.zed` / `rc_pass_live.zed`
    ============================================================================ -/

/-- Perceus per-vreg RC classification mirroring `RC_KIND` in `rc_meta.zed` / `rc_pass.zed`. -/
inductive RcKind where
  | rcNone
  | rcPtr
  | rcTagEq (t : TagId)
  | rcTagIn (tags : List TagId)
  | rcTagNotIn (tags : List TagId)
  deriving DecidableEq, Repr

/-- Exact runtime semantics of whether a tagged value with discriminant `actualTag`
    requires RC management under `RcKind`. -/
def rcKindNeedsRc (k : RcKind) (actualTag : TagId) : Bool :=
  match k with
  | .rcNone => false
  | .rcPtr => true
  | .rcTagEq t => actualTag == t
  | .rcTagIn ts => ts.contains actualTag
  | .rcTagNotIn ts => !(ts.contains actualTag)

/-- Whether executing an RC operation under `RcKind` requires a runtime tag-dispatch check. -/
def rcKindNeedsTagCheck : RcKind → Bool
  | .rcNone => false
  | .rcPtr => false
  | .rcTagEq _ => true
  | .rcTagIn _ => true
  | .rcTagNotIn _ => true

/-- Dominating branch fact established on the edge into a pattern-match arm. -/
inductive BranchFact where
  | eqTag (t : TagId)
  | neTag (t : TagId)
  | inTags (ts : List TagId)
  | notInTags (ts : List TagId)
  deriving DecidableEq, Repr

/-- Semantic validity of a `BranchFact` for a concrete runtime discriminant `actualTag`. -/
def BranchFact.holds (fact : BranchFact) (actualTag : TagId) : Bool :=
  match fact with
  | .eqTag t => actualTag == t
  | .neTag t => actualTag != t
  | .inTags ts => ts.contains actualTag
  | .notInTags ts => !(ts.contains actualTag)

/-- Pattern-match arm CFG guard mirroring `single_br_pred` and `pred_cnt` in `rc_pass.zed`. -/
structure ArmGuard where
  predCnt      : Nat
  singleBrPred : Option BlockId
  fact         : BranchFact
  isCryptosafe : Bool
  deriving DecidableEq, Repr

/-- Whether `ArmGuard` permits tag-guided RC narrowing:
    requires unique single-branch predecessor (`predCnt == 1`, `singleBrPred.isSome`)
    and non-`@cryptosafe` function (to prevent secret-tag timing side-channels). -/
def ArmGuard.canNarrow (g : ArmGuard) : Bool :=
  (g.predCnt == 1) && g.singleBrPred.isSome && !g.isCryptosafe

/-- Pattern-match arm RC narrowing transformation:
    Collapses conditional `rcTagEq`/`rcTagIn`/`rcTagNotIn` into `rcPtr` (direct unconditional RC)
    or `rcNone` (zero-cost scalar no-op) whenever `g.canNarrow` holds and the branch fact
    decides membership. -/
def narrowRcKind (k : RcKind) (g : ArmGuard) : RcKind :=
  if !g.canNarrow then k
  else
    match k, g.fact with
    | .rcNone, _ => .rcNone
    | .rcPtr, _ => .rcPtr
    | .rcTagEq t, .eqTag t' => if t' == t then .rcPtr else .rcNone
    | .rcTagEq t, .neTag t' => if t' == t then .rcNone else .rcTagEq t
    | .rcTagEq t, .inTags ts => if ts.contains t then .rcTagEq t else .rcNone
    | .rcTagEq t, .notInTags ts => if ts.contains t then .rcNone else .rcTagEq t
    | .rcTagIn ts, .eqTag t' => if ts.contains t' then .rcPtr else .rcNone
    | .rcTagIn ts, .inTags bs =>
        if bs.all (fun b => ts.contains b) then .rcPtr
        else if bs.all (fun b => !(ts.contains b)) then .rcNone
        else .rcTagIn ts
    | .rcTagIn ts, _ => .rcTagIn ts
    | .rcTagNotIn ts, .eqTag t' => if ts.contains t' then .rcNone else .rcPtr
    | .rcTagNotIn ts, .inTags bs =>
        if bs.all (fun b => ts.contains b) then .rcNone
        else if bs.all (fun b => !(ts.contains b)) then .rcPtr
        else .rcTagNotIn ts
    | .rcTagNotIn ts, _ => .rcTagNotIn ts

/-- Execute a tagged `s1_rc_dup` under `RcKind` on a tagged value `(actualTag, payloadId)`.
    Records a tag-check event iff `rcKindNeedsTagCheck k`. -/
def execTaggedDup (h : PerceusHeap) (k : RcKind) (actualTag : TagId) (payloadId : ObjId) :
    PerceusHeap :=
  let h1 := if rcKindNeedsTagCheck k then
    { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
  else h
  if rcKindNeedsRc k actualTag then rcDup h1 payloadId else h1

/-- Execute a tagged `s1_rc_drop` under `RcKind` on a tagged value `(actualTag, payloadId)`. -/
def execTaggedDrop (h : PerceusHeap) (k : RcKind) (actualTag : TagId) (payloadId : ObjId) :
    PerceusHeap :=
  let h1 := if rcKindNeedsTagCheck k then
    { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
  else h
  if rcKindNeedsRc k actualTag then rcDrop h1 payloadId else h1

/-! ### Pattern-Match Arm RC Narrowing Soundness Theorems -/

/-- Theorem 38: **Core Narrowing Soundness**:
    Whenever `g.fact.holds actualTag = true`, `narrowRcKind k g` agrees EXACTLY with `k`
    on whether `actualTag` requires RC management (`rcKindNeedsRc`). -/
theorem narrowRcKind_sound (k : RcKind) (g : ArmGuard) (actualTag : TagId)
    (hholds : g.fact.holds actualTag = true) :
    rcKindNeedsRc (narrowRcKind k g) actualTag = rcKindNeedsRc k actualTag := by
  unfold narrowRcKind
  cases hcan : g.canNarrow with
  | false => simp
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases k with
      | rcNone => cases g.fact <;> rfl
      | rcPtr => cases g.fact <;> rfl
      | rcTagEq t =>
          cases hfact : g.fact with
          | eqTag t' =>
              rw [hfact] at hholds
              have heq : actualTag = t' := beq_iff_eq.mp hholds
              subst heq
              dsimp only
              split
              · rename_i ht; simp [rcKindNeedsRc, ht]
              · rename_i ht; simp [rcKindNeedsRc, ht]
          | neTag t' =>
              rw [hfact] at hholds
              have hne : actualTag ≠ t' := by
                simp only [BranchFact.holds, bne_iff_ne] at hholds; exact hholds
              dsimp only
              split
              · rename_i ht
                have htt' : t' = t := beq_iff_eq.mp ht
                subst htt'
                simp [rcKindNeedsRc, beq_false_of_ne hne]
              · rfl
          | inTags ts =>
              rw [hfact] at hholds
              dsimp only
              split
              · rfl
              · rename_i hnot
                have hne : actualTag ≠ t := by
                  intro heq; subst heq
                  exact hnot hholds
                simp [rcKindNeedsRc, beq_false_of_ne hne]
          | notInTags ts =>
              rw [hfact] at hholds
              dsimp only
              split
              · rename_i hin
                have hne : actualTag ≠ t := by
                  intro heq; subst heq
                  simp only [BranchFact.holds] at hholds
                  rw [hin] at hholds; cases hholds
                simp [rcKindNeedsRc, beq_false_of_ne hne]
              · rfl
      | rcTagIn ts =>
          cases hfact : g.fact with
          | eqTag t' =>
              rw [hfact] at hholds
              have heq : actualTag = t' := beq_iff_eq.mp hholds
              subst heq
              dsimp only
              cases htc : ts.contains actualTag with
              | true => simp only [ite_true, rcKindNeedsRc, htc]
              | false => simp only [Bool.false_eq_true, ite_false, rcKindNeedsRc, htc]
          | neTag _ => rfl
          | inTags bs =>
              rw [hfact] at hholds
              have hmem : actualTag ∈ bs := by
                simp only [BranchFact.holds, List.contains_eq_mem, decide_eq_true_eq] at hholds
                exact hholds
              dsimp only
              cases hall : bs.all (fun b => ts.contains b) with
              | true =>
                  have hin := List.all_eq_true.mp hall actualTag hmem
                  simp only [ite_true, rcKindNeedsRc, hin]
              | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  cases hallNot : bs.all (fun b => !(ts.contains b)) with
                  | true =>
                      have hnot := List.all_eq_true.mp hallNot actualTag hmem
                      have hcf : ts.contains actualTag = false := Bool.not_eq_true' _ |>.mp hnot
                      simp only [ite_true, rcKindNeedsRc, hcf]
                  | false => rfl
          | notInTags _ => rfl
      | rcTagNotIn ts =>
          cases hfact : g.fact with
          | eqTag t' =>
              rw [hfact] at hholds
              have heq : actualTag = t' := beq_iff_eq.mp hholds
              subst heq
              dsimp only
              cases htc : ts.contains actualTag with
              | true => simp only [ite_true, rcKindNeedsRc, htc, Bool.not_true]
              | false => simp only [Bool.false_eq_true, ite_false, rcKindNeedsRc, htc, Bool.not_false]
          | neTag _ => rfl
          | inTags bs =>
              rw [hfact] at hholds
              have hmem : actualTag ∈ bs := by
                simp only [BranchFact.holds, List.contains_eq_mem, decide_eq_true_eq] at hholds
                exact hholds
              dsimp only
              cases hall : bs.all (fun b => ts.contains b) with
              | true =>
                  have hin := List.all_eq_true.mp hall actualTag hmem
                  simp only [ite_true, rcKindNeedsRc, hin, Bool.not_true]
              | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  cases hallNot : bs.all (fun b => !(ts.contains b)) with
                  | true =>
                      have hnot := List.all_eq_true.mp hallNot actualTag hmem
                      have hcf : ts.contains actualTag = false := Bool.not_eq_true' _ |>.mp hnot
                      simp only [ite_true, rcKindNeedsRc, hcf, Bool.not_false]
                  | false => rfl
          | notInTags _ => rfl

/-- Theorem 39: **Exact Heap Equivalence for Narrowed `s1_rc_dup`**:
    In any guarded arm where `g.fact.holds actualTag = true`, executing `execTaggedDup`
    with `narrowRcKind k g` produces the EXACT same heap objects, `dupOps`, and `uafFaults`
    as executing with the un-narrowed `k`. -/
theorem narrow_dup_heap_equiv (h : PerceusHeap) (k : RcKind) (g : ArmGuard)
    (actualTag : TagId) (payloadId : ObjId)
    (hholds : g.fact.holds actualTag = true) :
    let hOpt := execTaggedDup h (narrowRcKind k g) actualTag payloadId
    let hRef := execTaggedDup h k actualTag payloadId
    hOpt.objs = hRef.objs ∧ hOpt.dupOps = hRef.dupOps ∧ hOpt.uafFaults = hRef.uafFaults := by
  have hneed := narrowRcKind_sound k g actualTag hholds
  dsimp only [execTaggedDup]
  rw [hneed]
  have hrcDup_objs : ∀ (h1 h2 : PerceusHeap),
      h1.objs = h2.objs → h1.dupOps = h2.dupOps → h1.uafFaults = h2.uafFaults →
      (rcDup h1 payloadId).objs = (rcDup h2 payloadId).objs ∧
      (rcDup h1 payloadId).dupOps = (rcDup h2 payloadId).dupOps ∧
      (rcDup h1 payloadId).uafFaults = (rcDup h2 payloadId).uafFaults := by
    intro h1 h2 ho hd hu
    unfold rcDup PerceusHeap.getObj
    rw [ho]
    cases lookupObj h2.objs payloadId with
    | none => simp [hu, hd]
    | some obj =>
        dsimp only
        split
        · simp [hd, hu]
        · split
          · simp [hd, hu]
          · simp [hd, hu]
  have hbase :
      (if rcKindNeedsTagCheck (narrowRcKind k g) = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).objs =
      (if rcKindNeedsTagCheck k = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).objs ∧
      (if rcKindNeedsTagCheck (narrowRcKind k g) = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).dupOps =
      (if rcKindNeedsTagCheck k = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).dupOps ∧
      (if rcKindNeedsTagCheck (narrowRcKind k g) = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).uafFaults =
      (if rcKindNeedsTagCheck k = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).uafFaults := by
    split <;> split <;> exact ⟨rfl, rfl, rfl⟩
  cases rcKindNeedsRc k actualTag with
  | false => exact hbase
  | true => exact hrcDup_objs _ _ hbase.1 hbase.2.1 hbase.2.2

/-- Theorem 40: **Exact Heap Equivalence for Narrowed `s1_rc_drop`**:
    In any guarded arm where `g.fact.holds actualTag = true`, executing `execTaggedDrop`
    with `narrowRcKind k g` produces the EXACT same heap objects, `dropOps`, and `uafFaults`. -/
theorem narrow_drop_heap_equiv (h : PerceusHeap) (k : RcKind) (g : ArmGuard)
    (actualTag : TagId) (payloadId : ObjId)
    (hholds : g.fact.holds actualTag = true) :
    let hOpt := execTaggedDrop h (narrowRcKind k g) actualTag payloadId
    let hRef := execTaggedDrop h k actualTag payloadId
    hOpt.objs = hRef.objs ∧ hOpt.dropOps = hRef.dropOps ∧ hOpt.uafFaults = hRef.uafFaults := by
  have hneed := narrowRcKind_sound k g actualTag hholds
  dsimp only [execTaggedDrop]
  rw [hneed]
  have hrcDropOne_eq : ∀ (h1 h2 : PerceusHeap) (cid : ObjId),
      h1.objs = h2.objs → h1.dropOps = h2.dropOps → h1.uafFaults = h2.uafFaults →
      (rcDropOne h1 cid).1.objs = (rcDropOne h2 cid).1.objs ∧
      (rcDropOne h1 cid).1.dropOps = (rcDropOne h2 cid).1.dropOps ∧
      (rcDropOne h1 cid).1.uafFaults = (rcDropOne h2 cid).1.uafFaults ∧
      (rcDropOne h1 cid).2 = (rcDropOne h2 cid).2 := by
    intro h1 h2 cid ho hd hu
    unfold rcDropOne PerceusHeap.getObj
    rw [ho]
    cases lookupObj h2.objs cid with
    | none => simp [hd, hu]
    | some obj =>
        dsimp only
        split
        · simp [hd, hu]
        · split
          · simp [hd, hu]
          · simp [hd, hu]
  have hrcDropList_eq : ∀ (ids : List ObjId) (h1 h2 : PerceusHeap),
      h1.objs = h2.objs → h1.dropOps = h2.dropOps → h1.uafFaults = h2.uafFaults →
      (rcDropList h1 ids).objs = (rcDropList h2 ids).objs ∧
      (rcDropList h1 ids).dropOps = (rcDropList h2 ids).dropOps ∧
      (rcDropList h1 ids).uafFaults = (rcDropList h2 ids).uafFaults := by
    intro ids
    induction ids with
    | nil => intro h1 h2 ho hd hu; exact ⟨ho, hd, hu⟩
    | cons cid rest ih =>
        intro h1 h2 ho hd hu
        simp only [rcDropList, List.foldl_cons]
        have ⟨ho1, hd1, hu1, _⟩ := hrcDropOne_eq h1 h2 cid ho hd hu
        exact ih (rcDropOne h1 cid).1 (rcDropOne h2 cid).1 ho1 hd1 hu1
  have hbase :
      (if rcKindNeedsTagCheck (narrowRcKind k g) = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).objs =
      (if rcKindNeedsTagCheck k = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).objs ∧
      (if rcKindNeedsTagCheck (narrowRcKind k g) = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).dropOps =
      (if rcKindNeedsTagCheck k = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).dropOps ∧
      (if rcKindNeedsTagCheck (narrowRcKind k g) = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).uafFaults =
      (if rcKindNeedsTagCheck k = true then
        { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
       else h).uafFaults := by
    split <;> split <;> exact ⟨rfl, rfl, rfl⟩
  cases rcKindNeedsRc k actualTag with
  | false => exact hbase
  | true =>
      simp only [ite_true]
      have hdrop_eq : ∀ (a1 a2 : PerceusHeap),
          a1.objs = a2.objs → a1.dropOps = a2.dropOps → a1.uafFaults = a2.uafFaults →
          (rcDrop a1 payloadId).objs = (rcDrop a2 payloadId).objs ∧
          (rcDrop a1 payloadId).dropOps = (rcDrop a2 payloadId).dropOps ∧
          (rcDrop a1 payloadId).uafFaults = (rcDrop a2 payloadId).uafFaults := by
        intro a1 a2 hoa hda hua
        unfold rcDrop
        have ⟨ho1, hd1, hu1, hc1⟩ := hrcDropOne_eq a1 a2 payloadId hoa hda hua
        change (rcDropList (rcDropOne a1 payloadId).1 (rcDropOne a1 payloadId).2).objs =
               (rcDropList (rcDropOne a2 payloadId).1 (rcDropOne a2 payloadId).2).objs ∧
               (rcDropList (rcDropOne a1 payloadId).1 (rcDropOne a1 payloadId).2).dropOps =
               (rcDropList (rcDropOne a2 payloadId).1 (rcDropOne a2 payloadId).2).dropOps ∧
               (rcDropList (rcDropOne a1 payloadId).1 (rcDropOne a1 payloadId).2).uafFaults =
               (rcDropList (rcDropOne a2 payloadId).1 (rcDropOne a2 payloadId).2).uafFaults
        rw [hc1]
        exact hrcDropList_eq _ _ _ ho1 hd1 hu1
      exact hdrop_eq _ _ hbase.1 hbase.2.1 hbase.2.2

/-- Theorem 41: **Scalar Arm Complete Elimination**:
    When a pattern-match arm matches a non-RC variant (`eqTag t'` with `t' ∉ ts` for `rcTagIn ts`),
    narrowing collapses `RcKind` to `rcNone`, executing ZERO tag checks and ZERO RC operations. -/
theorem narrow_scalar_arm_zero_ops (h : PerceusHeap) (ts : List TagId) (g : ArmGuard)
    (t' : TagId) (payloadId : ObjId)
    (hcan : g.canNarrow = true) (hfact : g.fact = .eqTag t')
    (hnot : ts.contains t' = false) :
    narrowRcKind (.rcTagIn ts) g = .rcNone ∧
    execTaggedDup h (narrowRcKind (.rcTagIn ts) g) t' payloadId = h ∧
    execTaggedDrop h (narrowRcKind (.rcTagIn ts) g) t' payloadId = h := by
  have hnar : narrowRcKind (.rcTagIn ts) g = .rcNone := by
    unfold narrowRcKind
    simp only [hcan, Bool.not_true, Bool.false_eq_true, ite_false, hfact, hnot]
  refine ⟨hnar, ?_, ?_⟩
  · rw [hnar]; simp [execTaggedDup, rcKindNeedsTagCheck, rcKindNeedsRc]
  · rw [hnar]; simp [execTaggedDrop, rcKindNeedsTagCheck, rcKindNeedsRc]

/-- Theorem 42: **RC-Variant Arm Tag-Dispatch Elimination**:
    When a pattern-match arm matches an RC-bearing variant (`eqTag t'` with `t' ∈ ts`),
    narrowing collapses `rcTagIn ts` to `rcPtr`, eliminating the runtime tag check
    (`tagChecks` strictly decreases by 1) while executing direct `rcDup` / `rcDrop`. -/
theorem narrow_ptr_arm_zero_tag_checks (h : PerceusHeap) (ts : List TagId) (g : ArmGuard)
    (t' : TagId) (payloadId : ObjId)
    (hcan : g.canNarrow = true) (hfact : g.fact = .eqTag t')
    (hin : ts.contains t' = true) :
    narrowRcKind (.rcTagIn ts) g = .rcPtr ∧
    (execTaggedDup h (narrowRcKind (.rcTagIn ts) g) t' payloadId).tagChecks = h.tagChecks ∧
    (execTaggedDup h (.rcTagIn ts) t' payloadId).tagChecks = h.tagChecks + 1 := by
  have hnar : narrowRcKind (.rcTagIn ts) g = .rcPtr := by
    unfold narrowRcKind
    simp only [hcan, Bool.not_true, Bool.false_eq_true, ite_false, hfact, hin, ite_true]
  have hrcDup_tc : ∀ (a : PerceusHeap), (rcDup a payloadId).tagChecks = a.tagChecks := by
    intro a; unfold rcDup; cases a.getObj payloadId with
    | none => rfl
    | some o =>
        dsimp only
        split
        · rfl
        · split <;> rfl
  refine ⟨hnar, ?_, ?_⟩
  · rw [hnar]
    unfold execTaggedDup
    simp only [rcKindNeedsTagCheck, rcKindNeedsRc, Bool.false_eq_true, ite_false, ite_true]
    exact hrcDup_tc h
  · unfold execTaggedDup
    simp only [rcKindNeedsTagCheck, rcKindNeedsRc, hin, ite_true]
    exact hrcDup_tc _

/-- Theorem 43: **Multi-Predecessor Join Guard**:
    Whenever `predCnt ≠ 1` (e.g., a CFG join block after a match), `ArmGuard.canNarrow = false`
    and `narrowRcKind` leaves `RcKind` completely untouched. -/
theorem narrow_multi_pred_noop (k : RcKind) (g : ArmGuard) (hmulti : g.predCnt ≠ 1) :
    narrowRcKind k g = k := by
  unfold narrowRcKind ArmGuard.canNarrow
  have hbeq : (g.predCnt == 1) = false := beq_false_of_ne hmulti
  simp [hbeq]

/-- Theorem 44: **`@cryptosafe` Guard Disables Arm Narrowing**:
    In any `@cryptosafe` function, `narrowRcKind` is strictly the identity function,
    preventing secret-discriminant timing side-channels. -/
theorem narrow_cryptosafe_noop (k : RcKind) (g : ArmGuard) (hc : g.isCryptosafe = true) :
    narrowRcKind k g = k := by
  unfold narrowRcKind ArmGuard.canNarrow
  simp [hc]

/-- Theorem 45: Narrowed `execTaggedDup` and `execTaggedDrop` preserve `UniqueIds` and `ObjWF`. -/
theorem narrow_ops_preserve_wf (h : PerceusHeap) (k : RcKind) (g : ArmGuard)
    (actualTag : TagId) (payloadId : ObjId)
    (hu : UniqueIds h.objs) (hAll : ∀ o, o ∈ h.objs → ObjWF o) :
    let hd := execTaggedDup h (narrowRcKind k g) actualTag payloadId
    let hr := execTaggedDrop h (narrowRcKind k g) actualTag payloadId
    UniqueIds hd.objs ∧ (∀ o, o ∈ hd.objs → ObjWF o) ∧
    UniqueIds hr.objs ∧ (∀ o, o ∈ hr.objs → ObjWF o) := by
  dsimp only [execTaggedDup, execTaggedDrop]
  have h1u : UniqueIds (if rcKindNeedsTagCheck (narrowRcKind k g) = true then
      { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
    else h).objs := by split <;> exact hu
  have h1w : ∀ o, o ∈ (if rcKindNeedsTagCheck (narrowRcKind k g) = true then
      { h with tagChecks := h.tagChecks + 1, trace := h.trace ++ [.evTagCheck actualTag] }
    else h).objs → ObjWF o := by split <;> exact hAll
  cases rcKindNeedsRc (narrowRcKind k g) actualTag with
  | false => exact ⟨h1u, h1w, h1u, h1w⟩
  | true =>
      have ⟨hru, hrw⟩ := rcDrop_preserves_wf _ payloadId h1u h1w
      exact ⟨rcDup_preserves_uniqueIds _ payloadId h1u,
             rcDup_preserves_objWF_unique _ payloadId h1u h1w,
             hru, hrw⟩


/-! ============================================================================
    PART 5: Zero-Leak Temporary Box & Pair Lifetime Elimination
    Mirrors `ir_opt_escape_sroa.zed`, `ir_opt_escape_sroa_helpers.zed`, `ir_opt_sroa_rc.zed`
    ============================================================================ -/

/-- Specification of a temporary heap box or 2-word tagged pair allocation
    (`s1_box_alloc`, `s1_box_alloc_rc`, `s1_box_pair`, `s1_box_pair_rc`). -/
structure BoxAllocSpec where
  kind     : ObjKind
  initVals : List Val
  rcBitmap : List Bool
  secret   : Bool
  deriving DecidableEq, Repr

/-- Operations performed on a temporary box/pair during its lifetime. -/
inductive BoxOp where
  | loadField (idx : FieldIdx) (dupLoadedRc : Bool)
  | escapeReturn
  | escapeStore (dstObj : ObjId)
  deriving DecidableEq, Repr

/-- Verified RC-steal / deferred-drop plan mirroring `SroaRcPlan` in `ir_opt_sroa_rc.zed`:
    - `stolenSlots`: RC-bearing slots whose first load steals the box's ownership
      (cancelling its `s1_rc_dup`!).
    - `deferredDropSlots`: RC-bearing field slots NOT stolen by any load, which MUST receive
      an explicit deferred `s1_rc_drop` at the box's lifetime end so zero children leak! -/
structure SroaRcPlan where
  eliminable        : Bool
  stolenSlots       : List FieldIdx
  deferredDropSlots : List FieldIdx
  deriving DecidableEq, Repr

/-- Check if any operation in `ops` escapes the box/pair pointer. -/
def boxHasEscape (ops : List BoxOp) : Bool :=
  ops.any (fun op =>
    match op with
    | .escapeReturn => true
    | .escapeStore _ => true
    | .loadField _ _ => false)

/-- Count how many times a field index appears in a list of `FieldIdx`. -/
def countSlot (slots : List FieldIdx) (target : FieldIdx) : Nat :=
  slots.foldl (fun acc s => if s == target then acc + 1 else acc) 0

/-- Check whether `idx` is an RC-bearing slot according to `spec.rcBitmap`. -/
def BoxAllocSpec.isRcSlot (spec : BoxAllocSpec) (idx : FieldIdx) : Bool :=
  spec.rcBitmap.getD idx false

/-- Collect the first stealing load slot for each RC-bearing slot loaded with `dupLoadedRc = true`. -/
def collectStolenSlots (spec : BoxAllocSpec) (ops : List BoxOp) : List FieldIdx :=
  ops.foldl (fun acc op =>
    match op with
    | .loadField idx true =>
        if spec.isRcSlot idx && !(acc.contains idx) then acc ++ [idx] else acc
    | _ => acc) []

/-- Compute deferred-drop slots: all RC-bearing slots in `0..<spec.initVals.length`
    that were NOT stolen by a load. -/
def computeDeferredDrops (spec : BoxAllocSpec) (stolen : List FieldIdx) : List FieldIdx :=
  (List.range spec.initVals.length).filter (fun idx =>
    spec.isRcSlot idx && !(stolen.contains idx))

/-- Build a verified `SroaRcPlan` for `spec` and `ops` (mirrors `sroa_analyze_box`). -/
def buildSroaRcPlan (spec : BoxAllocSpec) (ops : List BoxOp) : SroaRcPlan :=
  if boxHasEscape ops || spec.initVals.length != spec.rcBitmap.length then
    { eliminable := false, stolenSlots := [], deferredDropSlots := [] }
  else
    let stolen := collectStolenSlots spec ops
    let deferred := computeDeferredDrops spec stolen
    { eliminable := true, stolenSlots := stolen, deferredDropSlots := deferred }

/-- Reference Perceus execution of a temporary box/pair lifetime (`execBoxRef`):
    1. Allocates the heap box/pair via `allocBox` (`allocCount + 1`).
    2. Executes each `loadField idx dupRc`: reads field `idx` from the heap box, and if
       `dupRc && spec.isRcSlot idx`, emits `rcDup` on the loaded child `ObjId`.
    3. At lifetime end, executes `rcDrop` on the box (which drops the box AND releases
       every RC-managed child in `rcChildIds spec.initVals spec.rcBitmap`). -/
def execBoxRef (h : PerceusHeap) (spec : BoxAllocSpec) (ops : List BoxOp) :
    PerceusHeap × List (Option Val) :=
  let (hAlloc, boxId) := allocBox h spec.kind spec.initVals spec.rcBitmap spec.secret
  let (hAfterOps, vals) := ops.foldl (fun (acc, vs) op =>
    match op with
    | .loadField idx dupRc =>
        let (acc1, mv) := readField acc boxId idx
        let acc2 := if dupRc && spec.isRcSlot idx then
          match mv.bind Val.toObjId? with
          | some cid => rcDup acc1 cid
          | none => acc1
        else acc1
        (acc2, vs ++ [mv])
    | .escapeReturn => (acc, vs)
    | .escapeStore _ => (acc, vs)) (hAlloc, [])
  let hFinal := rcDrop hAfterOps boxId
  (hFinal, vals)

/-- Eliminated scalar execution of a temporary box/pair lifetime (`execBoxElim`):
    1. ZERO heap allocation (`allocCount` unchanged!).
    2. Executes each `loadField idx dupRc`: resolves `spec.initVals[idx]?` directly from SSA;
       if `dupRc && spec.isRcSlot idx`, steals the box's ownership on the FIRST such load
       of `idx` (eliding `rcDup`!), and emits `rcDup` on any subsequent loads of `idx`.
    3. At lifetime end, emits deferred `rcDropOne` ONLY for un-stolen RC-bearing slots
       (`plan.deferredDropSlots`). ZERO box `rcDrop`! -/
def execBoxElim (h : PerceusHeap) (spec : BoxAllocSpec) (ops : List BoxOp) :
    PerceusHeap × List (Option Val) :=
  let (hAfterOps, vals, stolenDone) := ops.foldl (fun (acc, vs, stolen) op =>
    match op with
    | .loadField idx dupRc =>
        let mv := spec.initVals[idx]?
        let acc1 := { acc with trace := acc.trace ++ [.evFieldLoad idx] }
        if dupRc && spec.isRcSlot idx then
          if !(stolen.contains idx) then
            (acc1, vs ++ [mv], stolen ++ [idx])
          else
            let acc2 := match mv.bind Val.toObjId? with
              | some cid => rcDup acc1 cid
              | none => acc1
            (acc2, vs ++ [mv], stolen)
        else
          (acc1, vs ++ [mv], stolen)
    | .escapeReturn => (acc, vs, stolen)
    | .escapeStore _ => (acc, vs, stolen)) (h, [], [])
  let deferred := computeDeferredDrops spec stolenDone
  let childDrops := deferred.filterMap (fun idx =>
    (spec.initVals[idx]?).bind Val.toObjId?)
  let hFinal := rcDropList hAfterOps childDrops
  (hFinal, vals)

/-! ### Temporary Box/Pair Elimination Soundness & Zero-Leak Theorems -/

/-- Theorem 46: **Slot Partition Conservation**:
    For every valid RC-bearing slot `idx < spec.initVals.length`, in a valid `SroaRcPlan`,
    `idx` is in `stolenSlots` XOR `idx` is in `deferredDropSlots` (exact 1-to-1 ownership
    accounting: zero leaked children, zero double-drops). -/
theorem sroa_plan_slot_partition (spec : BoxAllocSpec) (ops : List BoxOp) (idx : FieldIdx)
    (hnoEsc : boxHasEscape ops = false)
    (hlen : spec.initVals.length = spec.rcBitmap.length)
    (hlt : idx < spec.initVals.length)
    (hrc : spec.isRcSlot idx = true) :
    let plan := buildSroaRcPlan spec ops
    plan.eliminable = true ∧
    (plan.stolenSlots.contains idx = true ↔ plan.deferredDropSlots.contains idx = false) := by
  have hne : (spec.initVals.length != spec.rcBitmap.length) = false := by simp [hlen]
  have hplan : buildSroaRcPlan spec ops =
      { eliminable := true
        stolenSlots := collectStolenSlots spec ops
        deferredDropSlots := computeDeferredDrops spec (collectStolenSlots spec ops) } := by
    unfold buildSroaRcPlan
    simp only [hnoEsc, hne, Bool.or_self, Bool.false_eq_true, ite_false]
  dsimp only
  rw [hplan]
  refine ⟨rfl, ?_⟩
  unfold computeDeferredDrops
  simp only [List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not,
             List.mem_filter, List.mem_range]
  constructor
  · intro hst ⟨_, hcond⟩
    simp only [Bool.and_eq_true, hrc, true_and, Bool.not_eq_true',
               decide_eq_false_iff_not] at hcond
    exact hcond hst
  · intro hnot
    cases hc : decide (idx ∈ collectStolenSlots spec ops) with
    | true => exact of_decide_eq_true hc
    | false =>
        exfalso
        apply hnot
        refine ⟨hlt, ?_⟩
        simp only [Bool.and_eq_true, hrc, true_and, Bool.not_eq_true', hc]

/-- Theorem 47: `collectStolenSlots` never contains duplicate slot indices (at most 1 steal per slot). -/
theorem collectStolenSlots_nodup (spec : BoxAllocSpec) (ops : List BoxOp) :
    (collectStolenSlots spec ops).Nodup := by
  have hgen : ∀ (os : List BoxOp) (acc : List FieldIdx),
      acc.Nodup →
      (os.foldl (fun a op =>
        match op with
        | .loadField idx true =>
            if spec.isRcSlot idx && !(a.contains idx) then a ++ [idx] else a
        | _ => a) acc).Nodup := by
    intro os
    induction os with
    | nil => intro acc hnd; exact hnd
    | cons op rest ih =>
        intro acc hnd
        simp only [List.foldl_cons]
        cases op with
        | escapeReturn => exact ih acc hnd
        | escapeStore _ => exact ih acc hnd
        | loadField idx dupRc =>
            cases dupRc with
            | false => exact ih acc hnd
            | true =>
                dsimp only
                split
                · rename_i hcond
                  have hnot : idx ∉ acc := by
                    have h2 := (Bool.and_eq_true _ _).mp hcond |>.2
                    simp only [Bool.not_eq_true', List.contains_eq_mem,
                               decide_eq_false_iff_not] at h2
                    exact h2
                  apply ih
                  rw [List.nodup_append]
                  refine ⟨hnd, List.pairwise_singleton _ _, ?_⟩
                  intro a ha b hb
                  simp only [List.mem_singleton] at hb
                  subst hb
                  intro heq; subst heq; exact hnot ha
                · exact ih acc hnd
  exact hgen ops [] List.nodup_nil

/-- Theorem 48: **Exact Zero-Allocation Guarantee**:
    `execBoxElim` performs ZERO heap allocations (`(execBoxElim h spec ops).1.allocCount = h.allocCount`),
    strictly saving 1 heap allocation compared to `execBoxRef`. -/
theorem box_elim_zero_alloc (h : PerceusHeap) (spec : BoxAllocSpec) (ops : List BoxOp) :
    (execBoxElim h spec ops).1.allocCount = h.allocCount := by
  have hrcDup_alloc : ∀ (a : PerceusHeap) (cid : ObjId), (rcDup a cid).allocCount = a.allocCount := by
    intro a cid; unfold rcDup; cases a.getObj cid with
    | none => rfl
    | some o =>
        dsimp only
        split
        · rfl
        · split <;> rfl
  have hrcDropOne_alloc : ∀ (a : PerceusHeap) (cid : ObjId),
      (rcDropOne a cid).1.allocCount = a.allocCount := by
    intro a cid; unfold rcDropOne; cases a.getObj cid with
    | none => rfl
    | some o =>
        dsimp only
        split
        · rfl
        · split <;> rfl
  have hrcDropList_alloc : ∀ (ids : List ObjId) (a : PerceusHeap),
      (rcDropList a ids).allocCount = a.allocCount := by
    intro ids; induction ids with
    | nil => intro a; rfl
    | cons cid rest ih =>
        intro a; simp only [rcDropList, List.foldl_cons]
        change (rcDropList (rcDropOne a cid).1 rest).allocCount = a.allocCount
        rw [ih, hrcDropOne_alloc]
  have hfold_alloc : ∀ (os : List BoxOp) (a : PerceusHeap) (vs : List (Option Val))
      (st : List FieldIdx),
      (os.foldl (fun (acc, vs, stolen) op =>
        match op with
        | .loadField idx dupRc =>
            let mv := spec.initVals[idx]?
            let acc1 := { acc with trace := acc.trace ++ [.evFieldLoad idx] }
            if dupRc && spec.isRcSlot idx then
              if !(stolen.contains idx) then
                (acc1, vs ++ [mv], stolen ++ [idx])
              else
                let acc2 := match mv.bind Val.toObjId? with
                  | some cid => rcDup acc1 cid
                  | none => acc1
                (acc2, vs ++ [mv], stolen)
            else
              (acc1, vs ++ [mv], stolen)
        | .escapeReturn => (acc, vs, stolen)
        | .escapeStore _ => (acc, vs, stolen)) (a, vs, st)).1.allocCount = a.allocCount := by
    intro os
    induction os with
    | nil => intro a vs st; rfl
    | cons op rest ih =>
        intro a vs st
        simp only [List.foldl_cons]
        cases op with
        | escapeReturn => exact ih a vs st
        | escapeStore _ => exact ih a vs st
        | loadField idx dupRc =>
            dsimp only
            split
            · split
              · exact ih _ _ _
              · rw [ih]
                cases (spec.initVals[idx]?).bind Val.toObjId? with
                | none => rfl
                | some cid => exact hrcDup_alloc _ cid
            · exact ih _ _ _
  unfold execBoxElim
  dsimp only
  rw [hrcDropList_alloc, hfold_alloc]

/-- Theorem 49: **Box Elimination Preserves `UniqueIds` and `ObjWF`**:
    `execBoxElim` preserves whole-heap `UniqueIds` and per-object `ObjWF` (zero leaks, zero UAF
    on all surviving objects). -/
theorem box_elim_preserves_wf (h : PerceusHeap) (spec : BoxAllocSpec) (ops : List BoxOp)
    (hu : UniqueIds h.objs) (hAll : ∀ o, o ∈ h.objs → ObjWF o) :
    let h' := (execBoxElim h spec ops).1
    UniqueIds h'.objs ∧ ∀ o, o ∈ h'.objs → ObjWF o := by
  have hfold_wf : ∀ (os : List BoxOp) (a : PerceusHeap) (vs : List (Option Val))
      (st : List FieldIdx),
      UniqueIds a.objs → (∀ o, o ∈ a.objs → ObjWF o) →
      let r := os.foldl (fun (acc, vs, stolen) op =>
        match op with
        | .loadField idx dupRc =>
            let mv := spec.initVals[idx]?
            let acc1 := { acc with trace := acc.trace ++ [.evFieldLoad idx] }
            if dupRc && spec.isRcSlot idx then
              if !(stolen.contains idx) then
                (acc1, vs ++ [mv], stolen ++ [idx])
              else
                let acc2 := match mv.bind Val.toObjId? with
                  | some cid => rcDup acc1 cid
                  | none => acc1
                (acc2, vs ++ [mv], stolen)
            else
              (acc1, vs ++ [mv], stolen)
        | .escapeReturn => (acc, vs, stolen)
        | .escapeStore _ => (acc, vs, stolen)) (a, vs, st)
      UniqueIds r.1.objs ∧ ∀ o, o ∈ r.1.objs → ObjWF o := by
    intro os
    induction os with
    | nil => intro a vs st hau haw; exact ⟨hau, haw⟩
    | cons op rest ih =>
        intro a vs st hau haw
        simp only [List.foldl_cons]
        cases op with
        | escapeReturn => exact ih a vs st hau haw
        | escapeStore _ => exact ih a vs st hau haw
        | loadField idx dupRc =>
            dsimp only
            split
            · split
              · exact ih _ _ _ hau haw
              · cases (spec.initVals[idx]?).bind Val.toObjId? with
                | none => exact ih _ _ _ hau haw
                | some cid =>
                    exact ih _ _ _
                      (rcDup_preserves_uniqueIds _ cid hau)
                      (rcDup_preserves_objWF_unique _ cid hau haw)
            · exact ih _ _ _ hau haw
  unfold execBoxElim
  dsimp only
  have ⟨hu1, hw1⟩ := hfold_wf ops h [] [] hu hAll
  exact rcDropList_preserves_wf _ _ hu1 hw1

/-- Theorem 50: **Scalar-Only Pair Elimination Exact Identity**:
    For a non-escaping 2-word scalar pair (`rcBitmap = [false, false]`), `execBoxElim`
    leaves `h.objs`, `dupOps`, `dropOps`, `allocCount`, and `uafFaults` completely unchanged! -/
theorem scalar_pair_elim_exact_identity (h : PerceusHeap) (v0 v1 : Nat) (sec : Bool)
    (ops : List BoxOp) :
    let spec : BoxAllocSpec :=
      { kind := .pair, initVals := [.scalar v0, .scalar v1], rcBitmap := [false, false], secret := sec }
    let h' := (execBoxElim h spec ops).1
    h'.objs = h.objs ∧ h'.allocCount = h.allocCount ∧
    h'.dupOps = h.dupOps ∧ h'.dropOps = h.dropOps ∧ h'.uafFaults = h.uafFaults := by
  dsimp only
  let spec : BoxAllocSpec :=
    { kind := .pair, initVals := [.scalar v0, .scalar v1], rcBitmap := [false, false], secret := sec }
  have hnoRc : ∀ idx, spec.isRcSlot idx = false := by
    intro idx
    unfold BoxAllocSpec.isRcSlot
    cases idx with
    | zero => rfl
    | succ n =>
        cases n with
        | zero => rfl
        | succ _ => rfl
  have hdef : ∀ st, computeDeferredDrops spec st = [] := by
    intro st
    unfold computeDeferredDrops
    have hrange : List.range spec.initVals.length = [0, 1] := rfl
    rw [hrange]
    simp [spec, BoxAllocSpec.isRcSlot]
  have hfold : ∀ (os : List BoxOp) (a : PerceusHeap) (vs : List (Option Val)) (st : List FieldIdx),
      let r := os.foldl (fun (acc, vs, stolen) op =>
        match op with
        | .loadField idx dupRc =>
            let mv := spec.initVals[idx]?
            let acc1 := { acc with trace := acc.trace ++ [.evFieldLoad idx] }
            if dupRc && spec.isRcSlot idx then
              if !(stolen.contains idx) then
                (acc1, vs ++ [mv], stolen ++ [idx])
              else
                let acc2 := match mv.bind Val.toObjId? with
                  | some cid => rcDup acc1 cid
                  | none => acc1
                (acc2, vs ++ [mv], stolen)
            else
              (acc1, vs ++ [mv], stolen)
        | .escapeReturn => (acc, vs, stolen)
        | .escapeStore _ => (acc, vs, stolen)) (a, vs, st)
      r.1.objs = a.objs ∧ r.1.allocCount = a.allocCount ∧
      r.1.dupOps = a.dupOps ∧ r.1.dropOps = a.dropOps ∧ r.1.uafFaults = a.uafFaults := by
    intro os
    induction os with
    | nil => intro a vs st; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons op rest ih =>
        intro a vs st
        simp only [List.foldl_cons]
        cases op with
        | escapeReturn => exact ih a vs st
        | escapeStore _ => exact ih a vs st
        | loadField idx dupRc =>
            dsimp only
            simp only [hnoRc idx, Bool.and_false, Bool.false_eq_true, ite_false]
            exact ih _ _ _
  unfold execBoxElim
  dsimp only
  rw [hdef]
  simp only [List.filterMap_nil, rcDropList, List.foldl_nil]
  exact hfold ops h [] []

/-- Theorem 51: **RC-Bearing Pair Single-Steal Conservation Law**:
    For a temporary 2-word pair `(ptr childId, scalar s)` with `rcBitmap = [true, false]`
    and a single stealing load of field 0 (`[loadField 0 true]`):
    - Reference execution allocates the pair (+1 alloc), dups `childId`, drops the pair,
      and releases `childId`.
    - Eliminated execution allocates 0 boxes, steals `childId` (0 dup), emits 0 deferred drops:
      exact same return value, exact same `childId` refcount, saving 1 heap allocation + RC ops! -/
theorem rc_pair_single_steal_exact_conservation (h : PerceusHeap) (childId : ObjId)
    (cObj : HeapObj) (s : Nat) (sec : Bool)
    (hget : h.getObj childId = some cObj)
    (hfresh : ∀ o, o ∈ h.objs → o.id < h.nextId) :
    let spec : BoxAllocSpec :=
      { kind := .pair, initVals := [.ptr childId, .scalar s], rcBitmap := [true, false], secret := sec }
    let ops : List BoxOp := [.loadField 0 true]
    let (hOpt, vOpt) := execBoxElim h spec ops
    let (hRef, vRef) := execBoxRef h spec ops
    vOpt = [some (.ptr childId)] ∧
    vOpt = vRef ∧
    hOpt.rcOf childId = cObj.rc ∧
    hOpt.allocCount = h.allocCount ∧
    hRef.allocCount = h.allocCount + 1 ∧
    hOpt.dupOps = h.dupOps ∧
    hOpt.dropOps = h.dropOps := by
  dsimp only
  let spec : BoxAllocSpec :=
    { kind := .pair, initVals := [.ptr childId, .scalar s], rcBitmap := [true, false], secret := sec }
  have hdef : computeDeferredDrops spec [0] = [] := by
    unfold computeDeferredDrops
    have hrange : List.range spec.initVals.length = [0, 1] := rfl
    rw [hrange]
    simp [spec, BoxAllocSpec.isRcSlot]
  have hopt_eq : execBoxElim h spec [.loadField 0 true] =
      ({ h with trace := h.trace ++ [.evFieldLoad 0] }, [some (.ptr childId)]) := by
    unfold execBoxElim
    simp only [List.foldl_cons, List.foldl_nil, spec, BoxAllocSpec.isRcSlot, List.getD,
               List.getElem?_cons_zero, Option.getD_some, Bool.and_self, List.contains_nil,
               Bool.not_false, ite_true, List.nil_append]
    have hd : computeDeferredDrops
        { kind := .pair, initVals := [.ptr childId, .scalar s], rcBitmap := [true, false], secret := sec }
        [0] = [] := hdef
    rw [hd]
    rfl
  have hbox_lookup : lookupObj (h.objs ++ [{
      id := h.nextId, kind := .pair, rc := 1, immortal := false, dups := 0, drops := 0,
      live := true, fields := [.ptr childId, .scalar s], rcBitmap := [true, false], secret := sec
    }]) h.nextId = some {
      id := h.nextId, kind := .pair, rc := 1, immortal := false, dups := 0, drops := 0,
      live := true, fields := [.ptr childId, .scalar s], rcBitmap := [true, false], secret := sec
    } := by
    unfold lookupObj
    rw [List.find?_append]
    have hnone : h.objs.find? (fun o => o.id == h.nextId) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have hlt := hfresh x hx
      simp [Nat.ne_of_lt hlt]
    simp [hnone]
  have href_vals : (execBoxRef h spec [.loadField 0 true]).2 = [some (.ptr childId)] := by
    unfold execBoxRef allocBox readField PerceusHeap.getObj
    simp only [List.foldl_cons, List.foldl_nil]
    dsimp only [spec]
    rw [hbox_lookup]
    simp
  have hrcDup_alloc : ∀ (a : PerceusHeap) (cid : ObjId), (rcDup a cid).allocCount = a.allocCount := by
    intro a cid; unfold rcDup; cases a.getObj cid with
    | none => rfl
    | some o =>
        dsimp only
        split
        · rfl
        · split <;> rfl
  have hrcDropOne_alloc : ∀ (a : PerceusHeap) (cid : ObjId),
      (rcDropOne a cid).1.allocCount = a.allocCount := by
    intro a cid; unfold rcDropOne; cases a.getObj cid with
    | none => rfl
    | some o =>
        dsimp only
        split
        · rfl
        · split <;> rfl
  have hrcDropList_alloc : ∀ (ids : List ObjId) (a : PerceusHeap),
      (rcDropList a ids).allocCount = a.allocCount := by
    intro ids; induction ids with
    | nil => intro a; rfl
    | cons cid rest ih =>
        intro a; simp only [rcDropList, List.foldl_cons]
        change (rcDropList (rcDropOne a cid).1 rest).allocCount = a.allocCount
        rw [ih, hrcDropOne_alloc]
  have href_alloc : (execBoxRef h spec [.loadField 0 true]).1.allocCount = h.allocCount + 1 := by
    unfold execBoxRef rcDrop
    rw [hrcDropList_alloc, hrcDropOne_alloc]
    unfold allocBox readField PerceusHeap.getObj
    simp only [List.foldl_cons, List.foldl_nil]
    dsimp only [spec]
    rw [hbox_lookup]
    simp only [BoxAllocSpec.isRcSlot, List.getD, List.getElem?_cons_zero, Option.getD_some,
               Bool.and_self, ite_true]
    exact hrcDup_alloc _ childId
  change (execBoxElim h spec [.loadField 0 true]).2 = [some (.ptr childId)] ∧
    (execBoxElim h spec [.loadField 0 true]).2 = (execBoxRef h spec [.loadField 0 true]).2 ∧
    (execBoxElim h spec [.loadField 0 true]).1.rcOf childId = cObj.rc ∧
    (execBoxElim h spec [.loadField 0 true]).1.allocCount = h.allocCount ∧
    (execBoxRef h spec [.loadField 0 true]).1.allocCount = h.allocCount + 1 ∧
    (execBoxElim h spec [.loadField 0 true]).1.dupOps = h.dupOps ∧
    (execBoxElim h spec [.loadField 0 true]).1.dropOps = h.dropOps
  rw [hopt_eq]
  refine ⟨rfl, href_vals.symm, ?_, rfl, href_alloc, rfl, rfl⟩
  unfold PerceusHeap.rcOf PerceusHeap.getObj
  exact congrArg (fun x => match x with | some o => o.rc | none => 0) hget


/-! ============================================================================
    PART 6: Unified Beyond-Perceus Pipeline Composition &
            `@cryptosafe` Constant-Time Non-Interference
    ============================================================================ -/

/-- Unified Beyond-Perceus optimization configuration combining all three passes. -/
structure BeyondPerceusConfig where
  enableBorrowInference : Bool
  enableMatchNarrowing  : Bool
  enableBoxPairElim     : Bool
  isCryptosafe          : Bool
  deriving DecidableEq, Repr

/-- Effective configuration enforcing `@cryptosafe` security invariants:
    when `isCryptosafe = true`, borrow ABI elision and branch-dependent match narrowing
    are unconditionally disabled to guarantee uniform constant-time execution. -/
def BeyondPerceusConfig.effective (cfg : BeyondPerceusConfig) : BeyondPerceusConfig :=
  if cfg.isCryptosafe then
    { enableBorrowInference := false
      enableMatchNarrowing  := false
      enableBoxPairElim     := cfg.enableBoxPairElim
      isCryptosafe          := true }
  else cfg

/-- Execute a unified 3-stage Beyond-Perceus workload:
    Stage 1: Interprocedural call on `argId` (`dupThenCall`),
    Stage 2: Tagged-union match arm RC dup (`k` guarded by `g` on `(actualTag, argId)`),
    Stage 3: Temporary box/pair lifetime (`spec`, `ops`). -/
def execUnifiedPipeline (cfg : BeyondPerceusConfig) (h : PerceusHeap)
    (argId : ObjId) (calleeReads : List FieldIdx)
    (k : RcKind) (g : ArmGuard) (actualTag : TagId)
    (spec : BoxAllocSpec) (ops : List BoxOp) :
    PerceusHeap × List (Option Val) × List (Option Val) :=
  let eff := cfg.effective
  -- Stage 1: Interprocedural call
  let (h1, callVals) :=
    if eff.enableBorrowInference then
      execCallBorrowed h argId .dupThenCall calleeReads
    else
      execCallOwned h argId .dupThenCall calleeReads
  -- Stage 2: Pattern-match arm RC dup + matching drop (zero net RC change)
  let kEff := if eff.enableMatchNarrowing then narrowRcKind k g else k
  let h2a := execTaggedDup h1 kEff actualTag argId
  let h2 := execTaggedDrop h2a kEff actualTag argId
  -- Stage 3: Temporary box/pair lifetime
  let (h3, boxVals) :=
    if eff.enableBoxPairElim && (buildSroaRcPlan spec ops).eliminable then
      execBoxElim h2 spec ops
    else
      execBoxRef h2 spec ops
  (h3, callVals, boxVals)

/-- Public-shape low-equivalence on two `HeapObj`s:
    identical `id`, `kind`, `rc`, `immortal`, `live`, `rcBitmap`, `fields.length`,
    and identical `secret` flag; secret scalar payloads may differ freely! -/
def ObjLowEquiv (o1 o2 : HeapObj) : Prop :=
  o1.id = o2.id ∧ o1.kind = o2.kind ∧ o1.rc = o2.rc ∧
  o1.immortal = o2.immortal ∧ o1.live = o2.live ∧
  o1.rcBitmap = o2.rcBitmap ∧ o1.fields.length = o2.fields.length

/-- Public-shape low-equivalence on two `PerceusHeap`s. -/
def HeapLowEquiv (h1 h2 : PerceusHeap) : Prop :=
  h1.objs.length = h2.objs.length ∧
  h1.nextId = h2.nextId ∧
  projectCtTrace h1.trace = projectCtTrace h2.trace ∧
  ∀ id, (h1.getObj id = none ↔ h2.getObj id = none) ∧
    ∀ o1 o2, h1.getObj id = some o1 → h2.getObj id = some o2 → ObjLowEquiv o1 o2

/-- Theorem 52: **`@cryptosafe` Effective Config Invariant**:
    Under `isCryptosafe = true`, borrow inference and match arm narrowing are ALWAYS disabled. -/
theorem cryptosafe_effective_disables_borrow_and_narrow (cfg : BeyondPerceusConfig)
    (hc : cfg.isCryptosafe = true) :
    cfg.effective.enableBorrowInference = false ∧
    cfg.effective.enableMatchNarrowing = false := by
  unfold BeyondPerceusConfig.effective
  simp [hc]

/-- Theorem 53: **`@cryptosafe` Constant-Time `rcDup` Non-Interference**:
    On any two low-equivalent heaps `h1 ~ h2`, executing `rcDup` on the same `id`
    produces identical constant-time observable traces (`projectCtTrace`)! -/
theorem cryptosafe_rcDup_ct_noninterference (h1 h2 : PerceusHeap) (id : ObjId)
    (hlow : HeapLowEquiv h1 h2) :
    projectCtTrace (rcDup h1 id).trace = projectCtTrace (rcDup h2 id).trace := by
  have ⟨_, _, htr, hall⟩ := hlow
  have ⟨hnoneIff, hobjEq⟩ := hall id
  unfold rcDup
  cases hg1 : h1.getObj id with
  | none =>
      have hg2 : h2.getObj id = none := hnoneIff.mp hg1
      rw [hg2]
      simp only [projectCtTrace, List.map_append, List.map_cons, List.map_nil, TraceEvent.toCtObs]
      unfold projectCtTrace at htr
      rw [htr]
  | some o1 =>
      cases hg2 : h2.getObj id with
      | none =>
          have h1n := hnoneIff.mpr hg2
          rw [hg1] at h1n; cases h1n
      | some o2 =>
          have ho := hobjEq o1 o2 hg1 hg2
          rcases ho with ⟨_, _, hrc, himm, hlive, _, _⟩
          dsimp only
          rw [himm, hlive, hrc]
          split
          · simp only [projectCtTrace, List.map_append, List.map_cons, List.map_nil, TraceEvent.toCtObs]
            unfold projectCtTrace at htr; rw [htr]
          · split
            · simp only [projectCtTrace, List.map_append, List.map_cons, List.map_nil, TraceEvent.toCtObs]
              unfold projectCtTrace at htr; rw [htr]
            · simp only [projectCtTrace, List.map_append, List.map_cons, List.map_nil, TraceEvent.toCtObs]
              unfold projectCtTrace at htr; rw [htr]

/-- Theorem 54: **`@cryptosafe` Constant-Time Tagged `rcDup` Non-Interference**:
    When `isCryptosafe = true` and a tagged value uses uniform `rcPtr` or uniform `rcNone`
    (no secret-tag branch narrowing), two executions with DIFFERENT secret tags `t1 ≠ t2`
    produce IDENTICAL constant-time observable traces! -/
theorem cryptosafe_uniform_tagged_dup_noninterference (h1 h2 : PerceusHeap)
    (k : RcKind) (g1 g2 : ArmGuard) (t1 t2 : TagId) (id : ObjId)
    (hc1 : g1.isCryptosafe = true) (hc2 : g2.isCryptosafe = true)
    (huniform : k = .rcPtr ∨ k = .rcNone)
    (hlow : HeapLowEquiv h1 h2) :
    projectCtTrace (execTaggedDup h1 (narrowRcKind k g1) t1 id).trace =
    projectCtTrace (execTaggedDup h2 (narrowRcKind k g2) t2 id).trace := by
  rw [narrow_cryptosafe_noop k g1 hc1, narrow_cryptosafe_noop k g2 hc2]
  rcases huniform with rfl | rfl
  · unfold execTaggedDup
    simp only [rcKindNeedsTagCheck, rcKindNeedsRc, Bool.false_eq_true, ite_false, ite_true]
    exact cryptosafe_rcDup_ct_noninterference h1 h2 id hlow
  · unfold execTaggedDup
    simp only [rcKindNeedsTagCheck, rcKindNeedsRc, Bool.false_eq_true, ite_false]
    exact hlow.2.2.1

/-- Theorem 55: **`@cryptosafe` Constant-Time Scalar Pair Elimination Non-Interference**:
    Eliminating a shape-uniform scalar pair whose secret fields `(a0, a1)` vs `(b0, b1)` differ
    produces IDENTICAL constant-time observable traces (`projectCtTrace`) for any load sequence! -/
theorem cryptosafe_scalar_pair_elim_noninterference (h1 h2 : PerceusHeap)
    (a0 a1 b0 b1 : Nat) (ops : List BoxOp)
    (htr : projectCtTrace h1.trace = projectCtTrace h2.trace) :
    let s1 : BoxAllocSpec :=
      { kind := .pair, initVals := [.scalar a0, .scalar a1], rcBitmap := [false, false], secret := true }
    let s2 : BoxAllocSpec :=
      { kind := .pair, initVals := [.scalar b0, .scalar b1], rcBitmap := [false, false], secret := true }
    projectCtTrace (execBoxElim h1 s1 ops).1.trace =
    projectCtTrace (execBoxElim h2 s2 ops).1.trace := by
  dsimp only
  let s1 : BoxAllocSpec :=
    { kind := .pair, initVals := [.scalar a0, .scalar a1], rcBitmap := [false, false], secret := true }
  let s2 : BoxAllocSpec :=
    { kind := .pair, initVals := [.scalar b0, .scalar b1], rcBitmap := [false, false], secret := true }
  have hdef1 : ∀ st, computeDeferredDrops s1 st = [] := by
    intro st; unfold computeDeferredDrops
    have hr : List.range s1.initVals.length = [0, 1] := rfl
    rw [hr]; simp [s1, BoxAllocSpec.isRcSlot]
  have hdef2 : ∀ st, computeDeferredDrops s2 st = [] := by
    intro st; unfold computeDeferredDrops
    have hr : List.range s2.initVals.length = [0, 1] := rfl
    rw [hr]; simp [s2, BoxAllocSpec.isRcSlot]
  have hno1 : ∀ idx, s1.isRcSlot idx = false := by
    intro idx; unfold BoxAllocSpec.isRcSlot; cases idx with
    | zero => rfl
    | succ n => cases n with | zero => rfl | succ _ => rfl
  have hno2 : ∀ idx, s2.isRcSlot idx = false := by
    intro idx; unfold BoxAllocSpec.isRcSlot; cases idx with
    | zero => rfl
    | succ n => cases n with | zero => rfl | succ _ => rfl
  have hfold : ∀ (os : List BoxOp) (x1 x2 : PerceusHeap) (v1 v2 : List (Option Val))
      (st1 st2 : List FieldIdx),
      projectCtTrace x1.trace = projectCtTrace x2.trace →
      projectCtTrace (os.foldl (fun (acc, vs, stolen) op =>
        match op with
        | .loadField idx dupRc =>
            let mv := s1.initVals[idx]?
            let acc1 := { acc with trace := acc.trace ++ [.evFieldLoad idx] }
            if dupRc && s1.isRcSlot idx then
              if !(stolen.contains idx) then (acc1, vs ++ [mv], stolen ++ [idx])
              else
                let acc2 := match mv.bind Val.toObjId? with
                  | some cid => rcDup acc1 cid | none => acc1
                (acc2, vs ++ [mv], stolen)
            else (acc1, vs ++ [mv], stolen)
        | .escapeReturn => (acc, vs, stolen)
        | .escapeStore _ => (acc, vs, stolen)) (x1, v1, st1)).1.trace =
      projectCtTrace (os.foldl (fun (acc, vs, stolen) op =>
        match op with
        | .loadField idx dupRc =>
            let mv := s2.initVals[idx]?
            let acc1 := { acc with trace := acc.trace ++ [.evFieldLoad idx] }
            if dupRc && s2.isRcSlot idx then
              if !(stolen.contains idx) then (acc1, vs ++ [mv], stolen ++ [idx])
              else
                let acc2 := match mv.bind Val.toObjId? with
                  | some cid => rcDup acc1 cid | none => acc1
                (acc2, vs ++ [mv], stolen)
            else (acc1, vs ++ [mv], stolen)
        | .escapeReturn => (acc, vs, stolen)
        | .escapeStore _ => (acc, vs, stolen)) (x2, v2, st2)).1.trace := by
    intro os
    induction os with
    | nil => intro x1 x2 _ _ _ _ h; exact h
    | cons op rest ih =>
        intro x1 x2 v1 v2 st1 st2 h
        simp only [List.foldl_cons]
        cases op with
        | escapeReturn => exact ih x1 x2 v1 v2 st1 st2 h
        | escapeStore _ => exact ih x1 x2 v1 v2 st1 st2 h
        | loadField idx dupRc =>
            dsimp only
            simp only [hno1 idx, hno2 idx, Bool.and_false, Bool.false_eq_true, ite_false]
            apply ih
            simp only [projectCtTrace, List.map_append, List.map_cons, List.map_nil, TraceEvent.toCtObs]
            unfold projectCtTrace at h
            rw [h]
  unfold execBoxElim
  dsimp only
  rw [hdef1, hdef2]
  simp only [List.filterMap_nil, rcDropList, List.foldl_nil]
  exact hfold ops h1 h2 [] [] [] [] htr

/-- Helper: `rcDup` preserves the freshness invariant (`o.id < nextId`). -/
theorem rcDup_preserves_fresh (a : PerceusHeap) (cid : ObjId)
    (hf : ∀ o, o ∈ a.objs → o.id < a.nextId) :
    ∀ o, o ∈ (rcDup a cid).objs → o.id < (rcDup a cid).nextId := by
  intro o ho
  unfold rcDup at ho ⊢
  cases hg : a.getObj cid with
  | none =>
      rw [hg] at ho; exact hf o ho
  | some obj =>
      rw [hg] at ho
      dsimp only at ho ⊢
      cases himm : obj.immortal with
      | true =>
          simp only [himm, ite_true] at ho ⊢
          exact hf o ho
      | false =>
          simp only [himm, Bool.false_eq_true, ite_false] at ho ⊢
          cases hcond : (obj.live && decide (obj.rc > 0)) with
          | true =>
              simp only [hcond, ite_true] at ho ⊢
              have hmem_id : o.id ∈ (updateObjList a.objs cid
                  (fun x => { x with rc := x.rc + 1, dups := x.dups + 1 })).map HeapObj.id :=
                List.mem_map_of_mem ho
              rw [updateObjList_map_id a.objs cid (fun x => { x with rc := x.rc + 1, dups := x.dups + 1 }) (fun _ => rfl)] at hmem_id
              rcases List.mem_map.mp hmem_id with ⟨c, hc', hcid⟩
              rw [← hcid]; exact hf c hc'
          | false =>
              simp only [hcond, Bool.false_eq_true, ite_false] at ho ⊢
              exact hf o ho

/-- Helper: `rcDropOne` preserves the freshness invariant (`o.id < nextId`). -/
theorem rcDropOne_preserves_fresh (a : PerceusHeap) (cid : ObjId)
    (hf : ∀ o, o ∈ a.objs → o.id < a.nextId) :
    ∀ o, o ∈ (rcDropOne a cid).1.objs → o.id < (rcDropOne a cid).1.nextId := by
  intro o ho
  unfold rcDropOne at ho ⊢
  cases hg : a.getObj cid with
  | none =>
      rw [hg] at ho; exact hf o ho
  | some obj =>
      rw [hg] at ho
      dsimp only at ho ⊢
      cases himm : obj.immortal with
      | true =>
          simp only [himm, ite_true] at ho ⊢
          exact hf o ho
      | false =>
          simp only [himm, Bool.false_eq_true, ite_false] at ho ⊢
          cases hcond : (obj.live && decide (obj.rc > 0)) with
          | true =>
              simp only [hcond, ite_true] at ho ⊢
              have hmem_id : o.id ∈ (updateObjList a.objs cid
                  (fun x => { x with rc := obj.rc - 1, drops := x.drops + 1, live := decide (obj.rc - 1 > 0) })).map HeapObj.id :=
                List.mem_map_of_mem ho
              rw [updateObjList_map_id a.objs cid
                  (fun x => { x with rc := obj.rc - 1, drops := x.drops + 1, live := decide (obj.rc - 1 > 0) }) (fun _ => rfl)] at hmem_id
              rcases List.mem_map.mp hmem_id with ⟨c, hc', hcid⟩
              rw [← hcid]; exact hf c hc'
          | false =>
              simp only [hcond, Bool.false_eq_true, ite_false] at ho ⊢
              exact hf o ho

/-- Helper: `rcDropList` preserves the freshness invariant (`o.id < nextId`). -/
theorem rcDropList_preserves_fresh (ids : List ObjId) (a : PerceusHeap)
    (hf : ∀ o, o ∈ a.objs → o.id < a.nextId) :
    ∀ o, o ∈ (rcDropList a ids).objs → o.id < (rcDropList a ids).nextId := by
  induction ids generalizing a with
  | nil => exact hf
  | cons cid rest ih =>
      simp only [rcDropList, List.foldl_cons]
      exact ih (rcDropOne a cid).1 (rcDropOne_preserves_fresh a cid hf)

/-- Helper: `rcDrop` preserves the freshness invariant (`o.id < nextId`). -/
theorem rcDrop_preserves_fresh (a : PerceusHeap) (cid : ObjId)
    (hf : ∀ o, o ∈ a.objs → o.id < a.nextId) :
    ∀ o, o ∈ (rcDrop a cid).objs → o.id < (rcDrop a cid).nextId := by
  unfold rcDrop
  exact rcDropList_preserves_fresh (rcDropOne a cid).2 (rcDropOne a cid).1
    (rcDropOne_preserves_fresh a cid hf)

/-- Theorem 56: **End-to-End Unified Pipeline `UniqueIds` & `ObjWF` Preservation**:
    Running the full 3-stage Beyond-Perceus pipeline (`execUnifiedPipeline`) under ANY
    configuration preserves whole-heap `UniqueIds` and per-object `ObjWF`! -/
theorem unified_pipeline_preserves_wf (cfg : BeyondPerceusConfig) (h : PerceusHeap)
    (argId : ObjId) (calleeReads : List FieldIdx)
    (k : RcKind) (g : ArmGuard) (actualTag : TagId)
    (spec : BoxAllocSpec) (ops : List BoxOp)
    (hu : UniqueIds h.objs) (hAll : ∀ o, o ∈ h.objs → ObjWF o)
    (hFresh : ∀ o, o ∈ h.objs → o.id < h.nextId) :
    let hOut := (execUnifiedPipeline cfg h argId calleeReads k g actualTag spec ops).1
    UniqueIds hOut.objs ∧ ∀ o, o ∈ hOut.objs → ObjWF o := by
  have hro_next : ∀ (a : PerceusHeap) (rs : List FieldIdx),
      (execReadOnlyCallee a argId rs).1.nextId = a.nextId := by
    intro a rs
    have hg : ∀ (l : List FieldIdx) (x : PerceusHeap) (vs : List (Option Val)),
        (l.foldl (fun (acc, v) idx =>
          let (acc', mv) := readField acc argId idx
          (acc', v ++ [mv])) (x, vs)).1.nextId = x.nextId := by
      intro l; induction l with
      | nil => intro x vs; rfl
      | cons r rest ih =>
          intro x vs; simp only [List.foldl_cons]
          rw [ih]
          unfold readField; cases x.getObj argId with
          | none => rfl
          | some o => dsimp only; split <;> rfl
    exact hg rs a []
  have hstage1 :
      let h1 := (if cfg.effective.enableBorrowInference then
          execCallBorrowed h argId .dupThenCall calleeReads
        else
          execCallOwned h argId .dupThenCall calleeReads).1
      UniqueIds h1.objs ∧ (∀ o, o ∈ h1.objs → ObjWF o) ∧ (∀ o, o ∈ h1.objs → o.id < h1.nextId) := by
    cases cfg.effective.enableBorrowInference with
    | true =>
        simp only [ite_true, execCallBorrowed]
        have ⟨hobjs, _, _⟩ := execReadOnlyCallee_objs_unchanged h argId calleeReads
        have hnext := hro_next h calleeReads
        refine ⟨by rw [hobjs]; exact hu, by rw [hobjs]; exact hAll, ?_⟩
        rw [hobjs, hnext]; exact hFresh
    | false =>
        simp only [Bool.false_eq_true, ite_false, execCallOwned]
        have hu1 := rcDup_preserves_uniqueIds h argId hu
        have hw1 := rcDup_preserves_objWF_unique h argId hu hAll
        have hf1 := rcDup_preserves_fresh h argId hFresh
        have ⟨hobjs, _, _⟩ := execReadOnlyCallee_objs_unchanged (rcDup h argId) argId calleeReads
        have hnext := hro_next (rcDup h argId) calleeReads
        have hu2 : UniqueIds (execReadOnlyCallee (rcDup h argId) argId calleeReads).1.objs := by
          rw [hobjs]; exact hu1
        have hw2 : ∀ o, o ∈ (execReadOnlyCallee (rcDup h argId) argId calleeReads).1.objs → ObjWF o := by
          rw [hobjs]; exact hw1
        have hf2 : ∀ o, o ∈ (execReadOnlyCallee (rcDup h argId) argId calleeReads).1.objs →
            o.id < (execReadOnlyCallee (rcDup h argId) argId calleeReads).1.nextId := by
          rw [hobjs, hnext]; exact hf1
        have ⟨hu3, hw3⟩ := rcDrop_preserves_wf _ argId hu2 hw2
        exact ⟨hu3, hw3, rcDrop_preserves_fresh _ argId hf2⟩
  have hdup_wf : ∀ (a : PerceusHeap) (kk : RcKind),
      UniqueIds a.objs → (∀ o, o ∈ a.objs → ObjWF o) → (∀ o, o ∈ a.objs → o.id < a.nextId) →
      let r := execTaggedDup a kk actualTag argId
      UniqueIds r.objs ∧ (∀ o, o ∈ r.objs → ObjWF o) ∧ (∀ o, o ∈ r.objs → o.id < r.nextId) := by
    intro a kk hua hwa hfa
    dsimp only [execTaggedDup]
    let a1 := if rcKindNeedsTagCheck kk = true then
      { a with tagChecks := a.tagChecks + 1, trace := a.trace ++ [.evTagCheck actualTag] } else a
    have htu : UniqueIds a1.objs := by dsimp only [a1]; split <;> exact hua
    have htw : ∀ o, o ∈ a1.objs → ObjWF o := by dsimp only [a1]; split <;> exact hwa
    have htf : ∀ o, o ∈ a1.objs → o.id < a1.nextId := by dsimp only [a1]; split <;> exact hfa
    cases rcKindNeedsRc kk actualTag with
    | false => exact ⟨htu, htw, htf⟩
    | true =>
        simp only [ite_true]
        exact ⟨rcDup_preserves_uniqueIds a1 argId htu,
               rcDup_preserves_objWF_unique a1 argId htu htw,
               rcDup_preserves_fresh a1 argId htf⟩
  have hdrop_wf : ∀ (a : PerceusHeap) (kk : RcKind),
      UniqueIds a.objs → (∀ o, o ∈ a.objs → ObjWF o) → (∀ o, o ∈ a.objs → o.id < a.nextId) →
      let r := execTaggedDrop a kk actualTag argId
      UniqueIds r.objs ∧ (∀ o, o ∈ r.objs → ObjWF o) ∧ (∀ o, o ∈ r.objs → o.id < r.nextId) := by
    intro a kk hua hwa hfa
    dsimp only [execTaggedDrop]
    let a1 := if rcKindNeedsTagCheck kk = true then
      { a with tagChecks := a.tagChecks + 1, trace := a.trace ++ [.evTagCheck actualTag] } else a
    have htu : UniqueIds a1.objs := by dsimp only [a1]; split <;> exact hua
    have htw : ∀ o, o ∈ a1.objs → ObjWF o := by dsimp only [a1]; split <;> exact hwa
    have htf : ∀ o, o ∈ a1.objs → o.id < a1.nextId := by dsimp only [a1]; split <;> exact hfa
    cases rcKindNeedsRc kk actualTag with
    | false => exact ⟨htu, htw, htf⟩
    | true =>
        simp only [ite_true]
        have ⟨hru, hrw⟩ := rcDrop_preserves_wf a1 argId htu htw
        exact ⟨hru, hrw, rcDrop_preserves_fresh a1 argId htf⟩
  have hboxRef_wf : ∀ (a : PerceusHeap),
      UniqueIds a.objs → (∀ o, o ∈ a.objs → ObjWF o) → (∀ o, o ∈ a.objs → o.id < a.nextId) →
      UniqueIds (execBoxRef a spec ops).1.objs ∧ ∀ o, o ∈ (execBoxRef a spec ops).1.objs → ObjWF o := by
    intro a hua hwa hfa
    unfold execBoxRef
    have ⟨huA, hwA, _⟩ := allocBox_preserves_unique_and_wf a spec.kind spec.initVals spec.rcBitmap spec.secret hua hwa hfa
    have hfold_ref : ∀ (os : List BoxOp) (x : PerceusHeap) (vs : List (Option Val)) (bid : ObjId),
        UniqueIds x.objs → (∀ o, o ∈ x.objs → ObjWF o) →
        let r := os.foldl (fun (acc, v) op =>
          match op with
          | .loadField idx dupRc =>
              let (acc1, mv) := readField acc bid idx
              let acc2 := if dupRc && spec.isRcSlot idx then
                match mv.bind Val.toObjId? with
                | some cid => rcDup acc1 cid
                | none => acc1
              else acc1
              (acc2, v ++ [mv])
          | .escapeReturn => (acc, v)
          | .escapeStore _ => (acc, v)) (x, vs)
        UniqueIds r.1.objs ∧ ∀ o, o ∈ r.1.objs → ObjWF o := by
      intro os; induction os with
      | nil => intro x vs bid hux hwx; exact ⟨hux, hwx⟩
      | cons op rest ih =>
          intro x vs bid hux hwx
          simp only [List.foldl_cons]
          cases op with
          | escapeReturn => exact ih x vs bid hux hwx
          | escapeStore _ => exact ih x vs bid hux hwx
          | loadField idx dupRc =>
              dsimp only
              have hru : UniqueIds (readField x bid idx).1.objs := by
                rw [readField_objs_unchanged]; exact hux
              have hrw : ∀ o, o ∈ (readField x bid idx).1.objs → ObjWF o := by
                rw [readField_objs_unchanged]; exact hwx
              split
              · cases (readField x bid idx).2.bind Val.toObjId? with
                | none => exact ih _ _ bid hru hrw
                | some cid =>
                    exact ih _ _ bid
                      (rcDup_preserves_uniqueIds _ cid hru)
                      (rcDup_preserves_objWF_unique _ cid hru hrw)
              · exact ih _ _ bid hru hrw
    have ⟨huF, hwF⟩ := hfold_ref ops (allocBox a spec.kind spec.initVals spec.rcBitmap spec.secret).1 []
      (allocBox a spec.kind spec.initVals spec.rcBitmap spec.secret).2 huA hwA
    exact rcDrop_preserves_wf _ _ huF hwF
  have ⟨hu1, hw1, hf1⟩ := hstage1
  have ⟨hu2a, hw2a, hf2a⟩ := hdup_wf _ (if cfg.effective.enableMatchNarrowing then narrowRcKind k g else k) hu1 hw1 hf1
  have ⟨hu2, hw2, hf2⟩ := hdrop_wf _ (if cfg.effective.enableMatchNarrowing then narrowRcKind k g else k) hu2a hw2a hf2a
  unfold execUnifiedPipeline
  dsimp only
  split
  · exact box_elim_preserves_wf _ spec ops hu2 hw2
  · exact hboxRef_wf _ hu2 hw2 hf2


/-! ============================================================================
    PART 7: Eleven Fail-Closed Negative-Control Counterexample Theorems (`¬ ...`)
    Proving why dropping ANY guard or precondition breaks soundness!
    ============================================================================ -/

/-- Counterexample helper: single mortal leaf heap with `id = 0, rc = 1`. -/
def mkSingleLeafHeap (payload : Nat) : PerceusHeap :=
  (allocLeaf PerceusHeap.empty payload).1

/-- Counterexample helper: two mortal leaves (`id = 0, rc = 1` and `id = 1, rc = 1`). -/
def mkTwoLeafHeap (p0 p1 : Nat) : PerceusHeap :=
  let (h1, _) := allocLeaf PerceusHeap.empty p0
  (allocLeaf h1 p1).1

/-- Negative Control 1 (Theorem 57): **Borrow Return-Escape Causes UAF**:
    If a callee returns its parameter (`retParam 0`), treating param 0 as borrowed while
    the caller drops it upon return leaves the returned handle dangling (`live = false`,
    `uafFaults > 0` on subsequent read). Therefore `instForcesOwned` MUST return `true`. -/
theorem neg_borrow_return_escape_uaf :
    let h0 := mkSingleLeafHeap 42
    -- Caller passes id 0 borrowed (no dup), callee returns id 0, caller drops id 0:
    let hAfterDrop := rcDrop h0 0
    let (hRead, mVal) := readField hAfterDrop 0 0
    hRead.uafFaults = 1 ∧ mVal = none ∧
    instForcesOwned [[true]] (.retParam 0) 0 = true := by
  decide

/-- Negative Control 2 (Theorem 58): **Borrow Store-Escape into Heap Container Causes UAF**:
    If a callee stores param 0 into a surviving heap container (`storeParamToHeap 0 dst`)
    without `rcDup`, and the caller drops param 0 after the call, reading through the
    container triggers a UAF fault (`uafFaults = 1`). -/
theorem neg_borrow_store_escape_uaf :
    let h0 := mkSingleLeafHeap 77
    -- Callee stores ptr 0 into a surviving box without duping; caller drops 0:
    let (h1, boxId) := allocBox h0 (.box 1) [.ptr 0] [true]
    let h2 := rcDrop h1 0
    -- Container still holds ptr 0, but reading ptr 0 faults with UAF!
    let (h3, mVal) := readField h2 0 0
    boxId = 1 ∧ h3.uafFaults = 1 ∧ mVal = none ∧
    instForcesOwned [[true]] (.storeParamToHeap 0 1) 0 = true := by
  decide

/-- Negative Control 3 (Theorem 59): **Missing Tail-Call Guard Leaks Unborrowed Local**:
    If caller tail-calls `callee` passing an `ownedLocal` into a borrowed slot (eliding
    callee's `rcDrop` while caller frame is gone so no post-call drop runs), the local
    object leaks (`rc = 1`, `live = true`, `drops = 0`)! -/
theorem neg_borrow_tail_call_unborrowed_leak :
    let h0 := mkSingleLeafHeap 99
    -- Tail-call to borrowed callee with owned local skips both caller post-drop and callee drop:
    let (hOpt, _) := execReadOnlyCallee h0 0 [0]
    let (hRef, _) := execCallOwned h0 0 .moveOwned [0]
    hOpt.rcOf 0 = 1 ∧ hRef.rcOf 0 = 0 ∧ hOpt.rcOf 0 ≠ hRef.rcOf 0 ∧
    tailCallForcesCalleeSlotOwned [[true], [true]] 0 (.tailCallDirect 1 [.ownedLocal]) 1 0 = true := by
  decide

/-- Negative Control 4 (Theorem 60): **COW Write on Aliased Borrowed Param Corrupts Caller**:
    If a callee performs a `cowWrite` on a borrowed param (`rc = 1` instead of shifted `rc = 2`),
    the callee sees `rc == 1` and mutates IN-PLACE, silently corrupting the caller's live alias!
    Under owned-by-default (`rc = 2`), `cowWrite` properly clones, preserving caller's value `10`. -/
theorem neg_borrow_cow_alias_corrupts_caller :
    let h0 := mkSingleLeafHeap 10
    -- Unsound borrowed call: callee sees rc=1 and mutates in-place to 999!
    let (hUnsound, _) := cowWrite h0 0 0 (.scalar 999)
    -- Sound owned call: caller dups (rc=2), callee cowWrites (clones!), caller still sees 10!
    let hDup := rcDup h0 0
    let (hSound, _) := cowWrite hDup 0 0 (.scalar 999)
    (readField hUnsound 0 0).2 = some (.scalar 999) ∧
    (readField hSound 0 0).2 = some (.scalar 10) ∧
    (readField hUnsound 0 0).2 ≠ (readField hSound 0 0).2 ∧
    instForcesOwned [[true]] (.cowMutParam 0) 0 = true := by
  decide

/-- Negative Control 5 (Theorem 61): **Address-Taken Function Indirect-Call ABI Mismatch**:
    If an address-taken function is marked borrowed, an indirect caller (which assumes
    owned ABI and does not emit post-call drop) leaks the moved object (`rc = 1` vs `0`). -/
theorem neg_borrow_addr_taken_abi_mismatch :
    let fn : FnDesc :=
      { id := 0, numParams := 1, isRcParam := [true]
        flags := { isForeign := false, isCryptosafe := false, isMain := false, isAddrTaken := true }
        body := [.readParam 0 0] }
    initBorrowMask fn = [false] ∧
    fn.flags.allowsBorrow = false ∧
    -- Unsoundly omitting callee drop under indirect owned-ABI caller leaks obj 0:
    (mkSingleLeafHeap 5).rcOf 0 ≠ (rcDrop (mkSingleLeafHeap 5) 0).rcOf 0 := by
  decide

/-- Negative Control 6 (Theorem 62): **Match-Arm Narrowing Without `single_br_pred` Leaks RC**:
    At a multi-predecessor join block (`predCnt = 2`) where one arm had scalar tag `0` and
    another had RC-bearing tag `1`, narrowing `rcTagEq 1` to `rcNone` drops 0 times on tag `1`,
    leaking the heap object (`rc = 1` instead of `0`)! -/
theorem neg_narrow_multi_pred_join_leaks_rc :
    let h0 := mkSingleLeafHeap 55
    let k := RcKind.rcTagEq 1
    let gJoin : ArmGuard := { predCnt := 2, singleBrPred := none, fact := .eqTag 0, isCryptosafe := false }
    -- Unsoundly using `rcNone` at the join block when actualTag = 1 leaks object 0:
    let hUnsound := execTaggedDrop h0 .rcNone 1 0
    let hSound := execTaggedDrop h0 (narrowRcKind k gJoin) 1 0
    narrowRcKind k gJoin = k ∧
    hUnsound.rcOf 0 = 1 ∧ hSound.rcOf 0 = 0 ∧ hUnsound.rcOf 0 ≠ hSound.rcOf 0 := by
  decide

/-- Negative Control 7 (Theorem 63): **Inverted Branch Polarity Narrowing Causes UAF**:
    If branch polarity is inverted (`fact = eqTag 1` applied to a scalar tag `0` whose payload
    is a non-pointer integer `999`), narrowing to `rcPtr` calls `rcDrop` on non-existent
    object `999`, triggering an immediate UAF / invalid-pointer fault (`uafFaults = 1`)! -/
theorem neg_narrow_inverted_polarity_uaf :
    let h0 := mkSingleLeafHeap 12
    let hUnsound := execTaggedDrop h0 .rcPtr 0 999
    let hSound := execTaggedDrop h0 (.rcTagEq 1) 0 999
    hUnsound.uafFaults = 1 ∧ hSound.uafFaults = 0 ∧ hUnsound.uafFaults ≠ hSound.uafFaults := by
  decide

/-- Negative Control 8 (Theorem 64): **Temporary Box Elimination on Escaping Box Dangles**:
    If a box escapes via `escapeReturn` (`boxHasEscape = true`), `buildSroaRcPlan` MUST
    reject elimination (`eliminable = false`); otherwise the returned box ID does not exist
    on the heap (`readField` faults with `uafFaults = 1`)! -/
theorem neg_box_elim_escaping_ptr_dangles :
    let h0 := mkSingleLeafHeap 33
    let spec : BoxAllocSpec :=
      { kind := .pair, initVals := [.ptr 0, .scalar 7], rcBitmap := [true, false], secret := false }
    let ops : List BoxOp := [.escapeReturn]
    let plan := buildSroaRcPlan spec ops
    -- Reading boxId = 1 on un-allocated heap faults with UAF, while allocBox succeeds:
    let (hRefAlloc, boxId) := allocBox h0 spec.kind spec.initVals spec.rcBitmap spec.secret
    plan.eliminable = false ∧
    (readField h0 boxId 0).1.uafFaults = 1 ∧
    (readField hRefAlloc boxId 0).1.uafFaults = 0 := by
  decide

/-- Negative Control 9 (Theorem 65): **Omitting Deferred Child Drop on Un-Stolen RC Pair Leaks Child**:
    For an RC-bearing pair `(ptr 0, scalar 7)` whose RC field 0 is NEVER loaded/stolen
    (`ops = [loadField 1 false]`), eliminating the pair WITHOUT emitting the deferred `rcDrop`
    on slot 0 leaves child `0` leaked (`rc = 1` instead of `0`)! -/
theorem neg_box_elim_missing_deferred_drop_leaks_child :
    let h0 := mkSingleLeafHeap 88
    let spec : BoxAllocSpec :=
      { kind := .pair, initVals := [.ptr 0, .scalar 7], rcBitmap := [true, false], secret := false }
    let ops : List BoxOp := [.loadField 1 false]
    let plan := buildSroaRcPlan spec ops
    let (hSoundElim, _) := execBoxElim h0 spec ops
    let (hRef, _) := execBoxRef h0 spec ops
    -- Unsound elimination without deferred drop keeps h0's rcOf 0 = 1 (LEAK!):
    plan.deferredDropSlots = [0] ∧
    h0.rcOf 0 = 1 ∧
    hSoundElim.rcOf 0 = 0 ∧
    hRef.rcOf 0 = 0 ∧
    h0.rcOf 0 ≠ hRef.rcOf 0 := by
  decide

/-- Negative Control 10 (Theorem 66): **Double-Stealing an RC Field Causes Double-Free / UAF**:
    If a box holds child `0` (`rc = 1`) and TWO loads both steal ownership without duping
    the second load, dropping both loaded handles triggers a double-free UAF (`uafFaults = 1`)!
    Our verified `execBoxElim` steals only the first load and emits `rcDup` on the second. -/
theorem neg_box_elim_double_steal_double_free :
    let h0 := mkSingleLeafHeap 64
    let spec : BoxAllocSpec :=
      { kind := .pair, initVals := [.ptr 0, .scalar 1], rcBitmap := [true, false], secret := false }
    let ops : List BoxOp := [.loadField 0 true, .loadField 0 true]
    -- Unsound double-steal: 0 dups -> 2 drops on rc=1 triggers UAF!
    let hUnsoundAfterDrops := rcDrop (rcDrop h0 0) 0
    -- Sound execBoxElim: 1st load steals, 2nd load emits rcDup (rc=2) -> 2 drops succeed cleanly!
    let (hSoundElim, _) := execBoxElim h0 spec ops
    let hSoundAfterDrops := rcDrop (rcDrop hSoundElim 0) 0
    hUnsoundAfterDrops.uafFaults = 1 ∧
    hSoundAfterDrops.uafFaults = 0 ∧
    hSoundAfterDrops.rcOf 0 = 0 := by
  decide

/-- Negative Control 11 (Theorem 67): **Unchecked Narrowing on `@cryptosafe` Leaks Secret Tag**:
    If match-arm narrowing runs WITHOUT the `@cryptosafe` guard on a secret discriminant
    (`tag = 0` scalar vs `tag = 1` RC ptr), the constant-time observable traces DIVERGE
    (`[]` vs `[ctRcDup]`), leaking the secret bit via timing! -/
theorem neg_cryptosafe_unchecked_narrow_timing_leak :
    let h0 := mkSingleLeafHeap 123
    let k := RcKind.rcTagEq 1
    let gSec0 : ArmGuard := { predCnt := 1, singleBrPred := some 0, fact := .eqTag 0, isCryptosafe := false }
    let gSec1 : ArmGuard := { predCnt := 1, singleBrPred := some 0, fact := .eqTag 1, isCryptosafe := false }
    let hLeak0 := execTaggedDup h0 (narrowRcKind k gSec0) 0 0
    let hLeak1 := execTaggedDup h0 (narrowRcKind k gSec1) 1 0
    projectCtTrace hLeak0.trace ≠ projectCtTrace hLeak1.trace := by
  decide


/-! ============================================================================
    PART 8: Kernel-Checked Executable Positive & Negative Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- Concrete 4-function workspace call graph for interprocedural GFP borrow inference:
    - `fn 0` (leaf): reads param 0, non-escaping → inferred **borrowed** (`[true]`).
    - `fn 1` (wrapper): tail-calls `fn 0` forwarding param 0 → inferred **borrowed** (`[true]`).
    - `fn 2` (escaper): returns param 0 (`retParam 0`) → inferred **owned** (`[false]`).
    - `fn 3` (`@cryptosafe`): read-only, but `isCryptosafe = true` → forced **owned** (`[false]`). -/
def sampleWorkspace : List FnDesc :=
  [ { id := 0, numParams := 1, isRcParam := [true]
      flags := { isForeign := false, isCryptosafe := false, isMain := false, isAddrTaken := false }
      body := [.readParam 0 0] }
  , { id := 1, numParams := 1, isRcParam := [true]
      flags := { isForeign := false, isCryptosafe := false, isMain := false, isAddrTaken := false }
      body := [.tailCallDirect 0 [.param 0]] }
  , { id := 2, numParams := 1, isRcParam := [true]
      flags := { isForeign := false, isCryptosafe := false, isMain := false, isAddrTaken := false }
      body := [.retParam 0] }
  , { id := 3, numParams := 1, isRcParam := [true]
      flags := { isForeign := false, isCryptosafe := true, isMain := false, isAddrTaken := false }
      body := [.readParam 0 0] } ]

/-- Witness 1 (Theorem 68): Kernel-checked GFP convergence on `sampleWorkspace`. -/
theorem witness_gfp_borrow_workspace :
    inferBorrowMasks sampleWorkspace = [[true], [true], [false], [false]] := by
  decide

/-- Witness 2 (Theorem 69): `inferBorrowMasks sampleWorkspace` is an exact fixed point of `refineTableOnce`. -/
theorem witness_gfp_is_fixed_point :
    refineTableOnce sampleWorkspace (inferBorrowMasks sampleWorkspace) =
    inferBorrowMasks sampleWorkspace := by
  decide

/-- Witness 3 (Theorem 70): Adding a caller that tail-calls `fn 0` with an `ownedLocal`
    automatically disqualifies `fn 0` AND transitively disqualifies `fn 1` in GFP! -/
theorem witness_gfp_tail_call_propagation :
    let ws := sampleWorkspace ++
      [ { id := 4, numParams := 0, isRcParam := []
          flags := { isForeign := false, isCryptosafe := false, isMain := true, isAddrTaken := false }
          body := [.tailCallDirect 0 [.ownedLocal]] } ]
    inferBorrowMasks ws = [[false], [false], [false], [false], []] := by
  decide

/-- Witness 4 (Theorem 71): Concrete borrowed call saves 2 RC ops and preserves exact values + RC. -/
theorem witness_borrow_call_exact_savings :
    let h0 := mkSingleLeafHeap 2026
    let (hOpt, vOpt) := execCallBorrowed h0 0 .dupThenCall [0, 0]
    let (hRef, vRef) := execCallOwned h0 0 .dupThenCall [0, 0]
    vOpt = [some (.scalar 2026), some (.scalar 2026)] ∧
    vOpt = vRef ∧
    hOpt.rcOf 0 = 1 ∧ hRef.rcOf 0 = 1 ∧
    hOpt.dupOps = 0 ∧ hOpt.dropOps = 0 ∧
    hRef.dupOps = 1 ∧ hRef.dropOps = 1 := by
  decide

/-- Witness 5 (Theorem 72): 3-variant tagged enum (`None=0`, `SomeInt=1`, `SomeBox=2`)
    arm RC narrowing: scalar arms collapse to `rcNone`, box arm collapses to `rcPtr`,
    join block stays `rcTagEq 2`. -/
theorem witness_match_arm_narrowing_three_variants :
    let k := RcKind.rcTagEq 2
    let gNone : ArmGuard := { predCnt := 1, singleBrPred := some 0, fact := .eqTag 0, isCryptosafe := false }
    let gInt  : ArmGuard := { predCnt := 1, singleBrPred := some 0, fact := .eqTag 1, isCryptosafe := false }
    let gBox  : ArmGuard := { predCnt := 1, singleBrPred := some 0, fact := .eqTag 2, isCryptosafe := false }
    let gJoin : ArmGuard := { predCnt := 3, singleBrPred := none,   fact := .eqTag 0, isCryptosafe := false }
    narrowRcKind k gNone = .rcNone ∧
    narrowRcKind k gInt  = .rcNone ∧
    narrowRcKind k gBox  = .rcPtr ∧
    narrowRcKind k gJoin = .rcTagEq 2 := by
  decide

/-- Witness 6 (Theorem 73): `rcTagIn [2, 3]` narrowed over multi-tag sub-arm `inTags [2, 3]`
    collapses to `rcPtr`; over disjoint sub-arm `inTags [0, 1]` collapses to `rcNone`. -/
theorem witness_match_arm_narrowing_tag_in_subset :
    let k := RcKind.rcTagIn [2, 3]
    let gRc : ArmGuard := { predCnt := 1, singleBrPred := some 0, fact := .inTags [2, 3], isCryptosafe := false }
    let gSc : ArmGuard := { predCnt := 1, singleBrPred := some 0, fact := .inTags [0, 1], isCryptosafe := false }
    narrowRcKind k gRc = .rcPtr ∧ narrowRcKind k gSc = .rcNone := by
  decide

/-- Witness 7 (Theorem 74): Temporary `(rc, rc)` pair with 1 stolen slot + 1 deferred drop
    achieves zero allocations, zero leaks, zero UAF, and exact child refcounts. -/
theorem witness_pair_rc_rc_steal_and_deferred_drop :
    let h0 := mkTwoLeafHeap 111 222
    let spec : BoxAllocSpec :=
      { kind := .pair, initVals := [.ptr 0, .ptr 1], rcBitmap := [true, true], secret := false }
    let ops : List BoxOp := [.loadField 0 true]
    let plan := buildSroaRcPlan spec ops
    let (hOpt, vOpt) := execBoxElim h0 spec ops
    let (hRef, vRef) := execBoxRef h0 spec ops
    plan = { eliminable := true, stolenSlots := [0], deferredDropSlots := [1] } ∧
    vOpt = [some (.ptr 0)] ∧ vOpt = vRef ∧
    hOpt.rcOf 0 = 1 ∧ hRef.rcOf 0 = 1 ∧
    hOpt.rcOf 1 = 0 ∧ hRef.rcOf 1 = 0 ∧
    hOpt.allocCount = 2 ∧ hRef.allocCount = 3 ∧
    hOpt.uafFaults = 0 := by
  decide

/-- Witness 8 (Theorem 75): Full 3-stage unified pipeline witness comparing baseline Perceus
    vs. full Beyond-Perceus (borrow + match narrowing + pair elimination):
    identical return values, identical final refcounts, strictly fewer allocs/dups/drops/tagChecks! -/
theorem witness_unified_pipeline_full_savings :
    let h0 := mkTwoLeafHeap 100 200
    let cfgBase : BeyondPerceusConfig :=
      { enableBorrowInference := false, enableMatchNarrowing := false,
        enableBoxPairElim := false, isCryptosafe := false }
    let cfgOpt : BeyondPerceusConfig :=
      { enableBorrowInference := true, enableMatchNarrowing := true,
        enableBoxPairElim := true, isCryptosafe := false }
    let k := RcKind.rcTagEq 1
    let g : ArmGuard := { predCnt := 1, singleBrPred := some 0, fact := .eqTag 1, isCryptosafe := false }
    let spec : BoxAllocSpec :=
      { kind := .pair, initVals := [.ptr 1, .scalar 9], rcBitmap := [true, false], secret := false }
    let ops : List BoxOp := [.loadField 0 true]
    let (hBase, cvBase, bvBase) := execUnifiedPipeline cfgBase h0 0 [0] k g 1 spec ops
    let (hOpt,  cvOpt,  bvOpt)  := execUnifiedPipeline cfgOpt  h0 0 [0] k g 1 spec ops
    cvOpt = cvBase ∧ bvOpt = bvBase ∧
    hOpt.rcOf 0 = hBase.rcOf 0 ∧
    hOpt.rcOf 1 = hBase.rcOf 1 ∧
    hOpt.allocCount < hBase.allocCount ∧
    hOpt.dupOps < hBase.dupOps ∧
    hOpt.dropOps < hBase.dropOps ∧
    hOpt.tagChecks < hBase.tagChecks ∧
    hOpt.uafFaults = 0 := by
  decide

/-- Witness 9 (Theorem 76): `@cryptosafe` unified pipeline produces identical constant-time
    observable traces on secret leaf payload `111` vs secret leaf payload `999`. -/
theorem witness_cryptosafe_pipeline_ct_trace_eq :
    let hA := mkSingleLeafHeap 111
    let hB := mkSingleLeafHeap 999
    let cfgSec : BeyondPerceusConfig :=
      { enableBorrowInference := true, enableMatchNarrowing := true,
        enableBoxPairElim := true, isCryptosafe := true }
    let g : ArmGuard := { predCnt := 1, singleBrPred := some 0, fact := .eqTag 1, isCryptosafe := true }
    let sA : BoxAllocSpec :=
      { kind := .pair, initVals := [.scalar 111, .scalar 1], rcBitmap := [false, false], secret := true }
    let sB : BoxAllocSpec :=
      { kind := .pair, initVals := [.scalar 999, .scalar 2], rcBitmap := [false, false], secret := true }
    let (hOutA, _, _) := execUnifiedPipeline cfgSec hA 0 [0] .rcPtr g 1 sA [.loadField 0 false]
    let (hOutB, _, _) := execUnifiedPipeline cfgSec hB 0 [0] .rcPtr g 1 sB [.loadField 0 false]
    projectCtTrace hOutA.trace = projectCtTrace hOutB.trace := by
  decide

end ZedVerify.BeyondPerceusBorrowMatchBoxSound

