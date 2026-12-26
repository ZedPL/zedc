/-
  Wave 89 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w89_lean_04_perceus_arena_bulk`)
  Repository: ZedPL/zedc
  Module: verify/lean/PerceusRegionArenaBulkReclaimSound.lean

  Formalizes scoped bump-arena bulk reclamation soundness for non-escaping compiler/IR passes
  under Zed's deterministic Perceus memory model:

    1. Scoped Bump-Arena & Global Perceus Store Model (`RegionId`, `ObjId`, `Val`, `Obj`,
       `ArenaFrame`, `Store`) with exact live-object accounting (`liveObjects`, `globalLive`,
       `arenaLive`) and region-depth stack (`StackDescending`).
    2. Core Safety Invariants (`UniqueIds`, `BoundedIds`, `AllLiveRefsValid`,
       `RegionStratified`, `ActiveRegionsContainLive`, `ExactLiveAccounting`,
       `WellFormedStore`) enforcing zero dangling references and LIFO region stratification
       (outer objects never point into younger inner bump-arena regions).
    3. Executable Operational Semantics for `regionEnter`, `arenaAlloc`, `globalAlloc`,
       `regionBulkReclaim` (O(1) bump-pointer mark reset), and `globalDrop` (Perceus RC
       decrement/reclamation).
    4. Core Preservation & Zero-Dangling Theorems:
       - `regionEnter_wellFormed`, `arenaAlloc_wellFormed`, `globalAlloc_wellFormed`
       - `regionBulkReclaim_kills_exact_region`, `regionBulkReclaim_preserves_outer_live`
       - `regionBulkReclaim_no_dangling_outer_val` (zero dangling refs on non-escaping values)
       - `regionBulkReclaim_preserves_allLiveRefsValid` (heap-wide zero dangling refs)
       - `regionBulkReclaim_wellFormed` (full store invariant preservation across region exit)
       - `regionBulkReclaim_root_arenaLive_zero` (outermost region exit zeroes `arenaLive`)
    5. Compiler/IR Pass Composition & Master `live_objects() == 0` Theorems:
       - `scoped_pass_zero_dangling_and_exact_reclaim`: single non-escaping pass preserves
         `WellFormedStore`, zero dangling refs, live non-escaping outputs, and exact
         `liveObjects` conservation (`liveObjects s_out = liveObjects s0`).
       - `nested_regions_lifo_sound`: nested multi-region LIFO composition soundness.
       - `compiler_pipeline_exact_live_objects_zero`: arbitrary sequence of non-escaping
         compiler/IR passes starting from `initStore` terminates with zero dangling
         references and exact `liveObjects s_final = 0`.
       - `perceus_plus_arena_teardown_live_zero`: combined global Perceus RC + scoped
         bump-arena teardown yields `liveObjects = 0` with zero dangling references at
         every intermediate step.
    6. Five Concrete Negative-Control Refutation Theorems (`¬ ...`) proving buggy variants
       fail (escaping return pointer, outer-to-inner store violating stratification, missing
       region exit leaking objects, wrong-region reclaim corrupting outer objects, and
       non-LIFO outer-before-inner reclaim dangling live inner pointers).
    7. Six Executable `rfl`/`decide` Witnesses demonstrating single-pass, nested-region,
       multi-pass pipeline, combined Perceus+arena teardown, escaping-pointer refutation,
       and exact bump-cursor reset traces.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusRegionArenaBulkReclaimSound.lean
-/

namespace ZedVerify.PerceusRegionArenaBulkReclaimSound

/-! ## Section 1: Memory Domain, Scoped Bump-Arena Frames & Store -/

/-- Region identifier: `0` is the global Perceus RC heap; `r ≥ 1` are lexically nested
    scoped bump-arena regions ordered by nesting depth. -/
abbrev RegionId := Nat

/-- Monotonically allocated unique object identifier. -/
abbrev ObjId := Nat

/-- Runtime / IR value stored in registers, pass returns, or object fields. -/
inductive Val where
  | scalar : Int → Val
  | ptr    : ObjId → Val
  deriving Repr, DecidableEq

/-- Heap or bump-arena object representing an AST, ZIR, or SSA IR node. -/
structure Obj where
  id     : ObjId
  region : RegionId
  rc     : Nat
  fields : List Val
  offset : Nat
  size   : Nat
  alive  : Bool
  deriving Repr, DecidableEq

/-- Active bump-arena frame pushed on `regionEnter` and popped on `regionBulkReclaim`. -/
structure ArenaFrame where
  regionId   : RegionId
  markCursor : Nat
  curCursor  : Nat
  allocCount : Nat
  deriving Repr, DecidableEq

/-- Combined Perceus global heap and scoped bump-arena store state. -/
structure Store where
  objs          : List Obj
  nextId        : Nat
  activeRegions : List ArenaFrame
  globalLive    : Nat
  arenaLive     : Nat
  deriving Repr, DecidableEq

/-- Current bump-arena nesting depth (`0` means no active bump-arena frame). -/
def currentDepth (s : Store) : Nat := s.activeRegions.length

/-- Current bump-pointer cursor (top frame's `curCursor`, or `0` if no arena is active). -/
def currentCursor (s : Store) : Nat :=
  match s.activeRegions with
  | [] => 0
  | f :: _ => f.curCursor

/-- Lookup an object by `ObjId` in an object list. -/
def lookupObjList : List Obj → ObjId → Option Obj
  | [], _ => none
  | o :: os, id => if o.id == id then some o else lookupObjList os id

/-- Lookup an object by `ObjId` in a `Store`. -/
def lookupObj (s : Store) (id : ObjId) : Option Obj :=
  lookupObjList s.objs id

/-- Returns `true` iff `id` resolves to a currently live object in `s`. -/
def isLive (s : Store) (id : ObjId) : Bool :=
  match lookupObj s id with
  | some o => o.alive
  | none => false

/-- Returns `true` iff value `v` is safe to dereference in `s` (scalars are always live;
    pointers must target a live object). -/
def valLive (s : Store) : Val → Bool
  | .scalar _ => true
  | .ptr id   => isLive s id

/-- Returns `true` iff value `v` does not point into any region strictly deeper than `maxReg`.
    In particular, `valRegionLe s 0 v` means `v` is non-arena (scalar or global Perceus object). -/
def valRegionLe (s : Store) (maxReg : RegionId) : Val → Bool
  | .scalar _ => true
  | .ptr id   =>
      match lookupObj s id with
      | some o => decide (o.region ≤ maxReg)
      | none   => false

/-- Returns `true` iff value `v` contains no reference into any scoped bump-arena (`region > 0`). -/
def valNoArena (s : Store) (v : Val) : Bool :=
  valRegionLe s 0 v

/-- Exact count of live objects (`live_objects()` in Zed's Perceus runtime). -/
def liveObjects (s : Store) : Nat :=
  (s.objs.filter (fun o => o.alive)).length

/-- Exact count of live global Perceus objects (`region = 0`). -/
def countGlobalLive (objs : List Obj) : Nat :=
  (objs.filter (fun o => o.alive && (o.region == 0))).length

/-- Exact count of live scoped bump-arena objects (`region > 0`). -/
def countArenaLive (objs : List Obj) : Nat :=
  (objs.filter (fun o => o.alive && decide (o.region > 0))).length

/-- Exact count of live objects belonging to a specific region `r`. -/
def countRegionLive (objs : List Obj) (r : RegionId) : Nat :=
  (objs.filter (fun o => o.alive && (o.region == r))).length

/-- Initial empty store: `live_objects() == 0`, no active bump-arena regions. -/
def initStore : Store :=
  { objs := []
  , nextId := 0
  , activeRegions := []
  , globalLive := 0
  , arenaLive := 0 }

/-! ## Section 2: Core Safety Invariants -/

/-- No two entries in `objs` share the same `ObjId`. -/
def UniqueIds : List Obj → Prop
  | [] => True
  | o :: os => (∀ o' ∈ os, o'.id ≠ o.id) ∧ UniqueIds os

/-- Every object ID in `objs` is strictly less than `nextId`. -/
def BoundedIds (objs : List Obj) (nextId : Nat) : Prop :=
  ∀ o ∈ objs, o.id < nextId

/-- Active region stack has strictly descending positive IDs `d, d-1, ..., 1` and
    monotone bump cursors `markCursor ≤ curCursor`. -/
def StackDescending : List ArenaFrame → Nat → Prop
  | [], 0 => True
  | f :: fs, d + 1 =>
      f.regionId = d + 1 ∧ f.markCursor ≤ f.curCursor ∧ StackDescending fs d
  | _, _ => False

/-- Zero dangling references across the entire live heap: every field of every live
    object resolves to a live value. -/
def AllLiveRefsValid (s : Store) : Prop :=
  ∀ o ∈ s.objs, o.alive = true → ∀ v ∈ o.fields, valLive s v = true

/-- LIFO region stratification (outlives invariant): every field of every live object `o`
    points only to scalars or objects in regions `≤ o.region` (no outer/global object
    may point into a younger inner bump-arena region). -/
def RegionStratified (s : Store) : Prop :=
  ∀ o ∈ s.objs, o.alive = true → ∀ v ∈ o.fields, valRegionLe s o.region v = true

/-- Every live object belongs to either global heap (`0`) or an active region (`≤ currentDepth s`). -/
def ActiveRegionsContainLive (s : Store) : Prop :=
  ∀ o ∈ s.objs, o.alive = true → o.region ≤ currentDepth s

/-- Global Perceus objects (`region = 0`) have positive RC while live and `rc = 0` when dead. -/
def GlobalRcConsistent (s : Store) : Prop :=
  ∀ o ∈ s.objs, o.region = 0 → (o.alive = true ↔ o.rc > 0)

/-- Exact accounting invariant linking `globalLive` and `arenaLive` to actual live objects. -/
def ExactLiveAccounting (s : Store) : Prop :=
  s.globalLive = countGlobalLive s.objs ∧ s.arenaLive = countArenaLive s.objs

/-- Master store well-formedness invariant preserved by all sound arena & Perceus operations. -/
structure WellFormedStore (s : Store) : Prop where
  uniqueIds    : UniqueIds s.objs
  boundedIds   : BoundedIds s.objs s.nextId
  stackDesc    : StackDescending s.activeRegions (currentDepth s)
  refsValid    : AllLiveRefsValid s
  stratified   : RegionStratified s
  activeBound  : ActiveRegionsContainLive s
  globalRc     : GlobalRcConsistent s
  accounting   : ExactLiveAccounting s

/-! ## Section 3: Executable Scoped Bump-Arena & Perceus Operations -/

/-- Enter a new lexically nested bump-arena region (`regionId = currentDepth s + 1`),
    recording the current bump cursor as `markCursor`. -/
def regionEnter (s : Store) : Store :=
  let nextDepth := currentDepth s + 1
  let cur := currentCursor s
  let frame : ArenaFrame :=
    { regionId := nextDepth
    , markCursor := cur
    , curCursor := cur
    , allocCount := 0 }
  { s with activeRegions := frame :: s.activeRegions }

/-- Allocate an object of `size` bytes with child `fields` in the innermost active
    bump-arena region. If no arena is active (`activeRegions = []`), leaves `s` unchanged
    and returns `s.nextId` (caller precondition requires `currentDepth s > 0`). -/
def arenaAlloc (s : Store) (size : Nat) (fields : List Val) : Store × ObjId :=
  match s.activeRegions with
  | [] => (s, s.nextId)
  | f :: fs =>
      let id := s.nextId
      let obj : Obj :=
        { id := id
        , region := f.regionId
        , rc := 0
        , fields := fields
        , offset := f.curCursor
        , size := size
        , alive := true }
      let f' : ArenaFrame :=
        { f with curCursor := f.curCursor + size, allocCount := f.allocCount + 1 }
      let s' : Store :=
        { objs := obj :: s.objs
        , nextId := id + 1
        , activeRegions := f' :: fs
        , globalLive := s.globalLive
        , arenaLive := s.arenaLive + 1 }
      (s', id)

/-- Allocate a persistent Perceus-managed object (`region = 0`, `rc = 1`) on the global heap. -/
def globalAlloc (s : Store) (size : Nat) (fields : List Val) : Store × ObjId :=
  let id := s.nextId
  let obj : Obj :=
    { id := id
    , region := 0
    , rc := 1
    , fields := fields
    , offset := 0
    , size := size
    , alive := true }
  let s' : Store :=
    { objs := obj :: s.objs
    , nextId := id + 1
    , activeRegions := s.activeRegions
    , globalLive := s.globalLive + 1
    , arenaLive := s.arenaLive }
  (s', id)

/-- Mark an object dead iff it belongs to region `r` (modeling O(1) bump-pointer reset
    invalidating all slots allocated in region `r`). -/
def killRegionObj (r : RegionId) (o : Obj) : Obj :=
  if o.region == r then { o with alive := false } else o

/-- O(1) scoped bump-arena bulk reclamation at region exit: pops the innermost frame `f`,
    resets the bump cursor to `f.markCursor` (implicitly via popping `f`), marks all objects
    in `f.regionId` dead in bulk, and decrements `arenaLive` by the exact count reclaimed. -/
def regionBulkReclaim (s : Store) : Store :=
  match s.activeRegions with
  | [] => s
  | f :: fs =>
      let reclaimed := countRegionLive s.objs f.regionId
      { objs := s.objs.map (killRegionObj f.regionId)
      , nextId := s.nextId
      , activeRegions := fs
      , globalLive := s.globalLive
      , arenaLive := s.arenaLive - reclaimed }

/-- Perceus RC decrement on a single global object (`region = 0`). -/
def dropGlobalObj (targetId : ObjId) (o : Obj) : Obj :=
  if o.id == targetId && (o.region == 0) && o.alive then
    if o.rc ≤ 1 then { o with rc := 0, alive := false }
    else { o with rc := o.rc - 1 }
  else o

/-- Execute a Perceus `drop` on global object `targetId`. Decrements `globalLive` by 1
    when `targetId` transitions from `rc = 1` to `rc = 0` (`alive := false`). -/
def globalDrop (s : Store) (targetId : ObjId) : Store :=
  let died : Nat :=
    match lookupObj s targetId with
    | some o => if o.region == 0 && o.alive && decide (o.rc ≤ 1) then 1 else 0
    | none => 0
  { s with
    objs := s.objs.map (dropGlobalObj targetId)
    globalLive := s.globalLive - died }

/-! ## Section 4: Fundamental Lookup, Accounting & Initial-State Lemmas -/

/-- Theorem 1: `initStore` satisfies `WellFormedStore`. -/
theorem initStore_wellFormed : WellFormedStore initStore := by
  refine ⟨trivial, ?_, trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho; cases ho
  · intro o ho; cases ho
  · intro o ho; cases ho
  · intro o ho; cases ho
  · intro o ho; cases ho
  · exact ⟨rfl, rfl⟩

/-- Theorem 2: `initStore` has exact `live_objects() == 0`. -/
theorem initStore_liveObjects_zero : liveObjects initStore = 0 := rfl

/-- Helper: partitioning a filtered list length by a boolean predicate `p` and `!p`. -/
theorem filter_length_partition {α : Type} (l : List α) (f p : α → Bool) :
    (l.filter f).length =
      (l.filter (fun x => f x && p x)).length +
      (l.filter (fun x => f x && !p x)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter]
      cases hfx : f x <;> cases hpx : p x <;> simp [ih] <;> omega

/-- Theorem 3: For any list of objects, live objects equal live global + live arena objects. -/
theorem live_eq_global_plus_arena (objs : List Obj) :
    (objs.filter (fun o => o.alive)).length =
      countGlobalLive objs + countArenaLive objs := by
  unfold countGlobalLive countArenaLive
  have hpart := filter_length_partition objs (fun o => o.alive) (fun o => o.region == 0)
  rw [hpart]
  congr 1
  apply congrArg List.length
  apply congrArg (fun p => List.filter p objs)
  funext o
  cases ho : o.alive
  · rfl
  · cases hr : o.region with
    | zero => rfl
    | succ k => rfl

/-- Theorem 4: Exact live-object conservation identity `liveObjects s = s.globalLive + s.arenaLive`. -/
theorem liveObjects_eq_sum (s : Store) (hAcc : ExactLiveAccounting s) :
    liveObjects s = s.globalLive + s.arenaLive := by
  unfold liveObjects
  rw [hAcc.1, hAcc.2]
  exact live_eq_global_plus_arena s.objs

/-- Theorem 5: `lookupObjList` returning `some o` guarantees `o ∈ objs ∧ o.id = id`. -/
theorem lookupObjList_some_mem (objs : List Obj) (id : ObjId) (o : Obj)
    (h : lookupObjList objs id = some o) : o ∈ objs ∧ o.id = id := by
  induction objs with
  | nil => simp [lookupObjList] at h
  | cons x xs ih =>
      simp only [lookupObjList] at h
      split at h
      · rename_i heq
        injection h with hxo
        subst hxo
        exact ⟨List.Mem.head _, beq_iff_eq.mp heq⟩
      · obtain ⟨hmem, hid⟩ := ih h
        exact ⟨List.Mem.tail _ hmem, hid⟩

/-- Theorem 6: Under `UniqueIds`, every `o ∈ objs` is uniquely retrieved by `lookupObjList`. -/
theorem lookupObjList_unique (objs : List Obj) (hUniq : UniqueIds objs) (o : Obj)
    (hMem : o ∈ objs) : lookupObjList objs o.id = some o := by
  induction objs with
  | nil => cases hMem
  | cons x xs ih =>
      obtain ⟨hNotIn, hUniqXs⟩ := hUniq
      simp only [lookupObjList]
      cases hMem with
      | head =>
          simp
      | tail _ hMemXs =>
          have hne : o.id ≠ x.id := hNotIn o hMemXs
          have hbeq : (x.id == o.id) = false := beq_false_of_ne (Ne.symm hne)
          rw [hbeq]
          exact ih hUniqXs hMemXs

/-- Theorem 7: `lookupObj` under `UniqueIds` characterizes `isLive` exactly. -/
theorem isLive_iff (s : Store) (hUniq : UniqueIds s.objs) (id : ObjId) :
    isLive s id = true ↔ ∃ o ∈ s.objs, o.id = id ∧ o.alive = true := by
  unfold isLive lookupObj
  constructor
  · intro h
    cases hlook : lookupObjList s.objs id with
    | none => rw [hlook] at h; cases h
    | some o =>
        rw [hlook] at h
        obtain ⟨hmem, hid⟩ := lookupObjList_some_mem s.objs id o hlook
        exact ⟨o, hmem, hid, h⟩
  · rintro ⟨o, hmem, hid, halive⟩
    subst hid
    rw [lookupObjList_unique s.objs hUniq o hmem]
    exact halive

/-- Helper: `lookupObjList` commutes with `List.map f` whenever `f` preserves `id`. -/
theorem lookupObjList_map_preserves_id (objs : List Obj) (f : Obj → Obj)
    (hf : ∀ o, (f o).id = o.id) (id : ObjId) :
    lookupObjList (objs.map f) id = (lookupObjList objs id).map f := by
  induction objs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map, lookupObjList, hf x]
      split
      · rfl
      · exact ih

/-- Helper: `UniqueIds` is preserved by `List.map f` when `f` preserves `id`. -/
theorem uniqueIds_map_preserves_id (objs : List Obj) (f : Obj → Obj)
    (hf : ∀ o, (f o).id = o.id) (hUniq : UniqueIds objs) :
    UniqueIds (objs.map f) := by
  induction objs with
  | nil => trivial
  | cons x xs ih =>
      obtain ⟨hNotIn, hUniqXs⟩ := hUniq
      refine ⟨?_, ih hUniqXs⟩
      intro o' ho'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho'
      rw [hf y, hf x]
      exact hNotIn y hy

/-- Helper: `BoundedIds` is preserved by `List.map f` when `f` preserves `id`. -/
theorem boundedIds_map_preserves_id (objs : List Obj) (nextId : Nat) (f : Obj → Obj)
    (hf : ∀ o, (f o).id = o.id) (hBnd : BoundedIds objs nextId) :
    BoundedIds (objs.map f) nextId := by
  intro o' ho'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho'
  rw [hf y]
  exact hBnd y hy

/-! ## Section 5: `regionEnter`, `arenaAlloc`, and `globalAlloc` Soundness -/

/-- Theorem 8: `regionEnter` preserves `liveObjects` identically. -/
theorem regionEnter_preserves_liveObjects (s : Store) :
    liveObjects (regionEnter s) = liveObjects s := rfl

/-- Theorem 9: `regionEnter` preserves `isLive` for every `ObjId`. -/
theorem regionEnter_preserves_isLive (s : Store) (id : ObjId) :
    isLive (regionEnter s) id = isLive s id := rfl

/-- Theorem 10: `regionEnter` increases `currentDepth` by 1. -/
theorem regionEnter_depth (s : Store) :
    currentDepth (regionEnter s) = currentDepth s + 1 := rfl

/-- Theorem 11: `regionEnter` preserves `WellFormedStore`. -/
theorem regionEnter_wellFormed (s : Store) (hWf : WellFormedStore s) :
    WellFormedStore (regionEnter s) := by
  refine ⟨hWf.uniqueIds, hWf.boundedIds, ?_, hWf.refsValid, hWf.stratified, ?_, hWf.globalRc, hWf.accounting⟩
  · show StackDescending ({ regionId := currentDepth s + 1
                          , markCursor := currentCursor s
                          , curCursor := currentCursor s
                          , allocCount := 0 } :: s.activeRegions) (currentDepth s + 1)
    exact ⟨rfl, Nat.le_refl _, hWf.stackDesc⟩
  · intro o ho halive
    have hle : o.region ≤ currentDepth s := hWf.activeBound o ho halive
    exact Nat.le_succ_of_le hle

/-- Theorem 12: Fresh `s.nextId` is strictly distinct from all existing object IDs. -/
theorem fresh_id_not_mem (objs : List Obj) (nextId : Nat)
    (hBnd : BoundedIds objs nextId) : ∀ o ∈ objs, o.id ≠ nextId := by
  intro o ho heq
  have hlt : o.id < nextId := hBnd o ho
  rw [heq] at hlt
  exact Nat.lt_irrefl nextId hlt

/-- Helper: prepending a fresh object does not alter lookup of any existing object `id ≠ obj.id`. -/
theorem lookupObjList_cons_old (obj : Obj) (objs : List Obj) (id : ObjId)
    (hne : obj.id ≠ id) :
    lookupObjList (obj :: objs) id = lookupObjList objs id := by
  simp only [lookupObjList]
  have hbeq : (obj.id == id) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Helper: prepending a fresh object with `id = s.nextId` preserves `valLive` for any
    previously live value. -/
theorem valLive_cons_fresh (s : Store) (obj : Obj) (nextId' : Nat)
    (active' : List ArenaFrame) (gl' al' : Nat) (v : Val)
    (hBnd : BoundedIds s.objs obj.id) (hLive : valLive s v = true) :
    valLive { objs := obj :: s.objs, nextId := nextId', activeRegions := active',
              globalLive := gl', arenaLive := al' } v = true := by
  cases v with
  | scalar _ => rfl
  | ptr id =>
      simp only [valLive, isLive, lookupObj] at hLive ⊢
      cases hlook : lookupObjList s.objs id with
      | none => rw [hlook] at hLive; cases hLive
      | some o =>
          rw [hlook] at hLive
          obtain ⟨hmem, hid⟩ := lookupObjList_some_mem s.objs id o hlook
          have hlt : o.id < obj.id := hBnd o hmem
          have hne : obj.id ≠ id := by rw [← hid]; exact Nat.ne_of_gt hlt
          rw [lookupObjList_cons_old obj s.objs id hne, hlook]
          exact hLive

/-- Helper: prepending a fresh object with `id = s.nextId` preserves `valRegionLe` for any
    previously bounded value. -/
theorem valRegionLe_cons_fresh (s : Store) (obj : Obj) (nextId' : Nat)
    (active' : List ArenaFrame) (gl' al' : Nat) (maxReg : RegionId) (v : Val)
    (hBnd : BoundedIds s.objs obj.id) (hReg : valRegionLe s maxReg v = true) :
    valRegionLe { objs := obj :: s.objs, nextId := nextId', activeRegions := active',
                  globalLive := gl', arenaLive := al' } maxReg v = true := by
  cases v with
  | scalar _ => rfl
  | ptr id =>
      simp only [valRegionLe, lookupObj] at hReg ⊢
      cases hlook : lookupObjList s.objs id with
      | none => rw [hlook] at hReg; cases hReg
      | some o =>
          rw [hlook] at hReg
          obtain ⟨hmem, hid⟩ := lookupObjList_some_mem s.objs id o hlook
          have hlt : o.id < obj.id := hBnd o hmem
          have hne : obj.id ≠ id := by rw [← hid]; exact Nat.ne_of_gt hlt
          rw [lookupObjList_cons_old obj s.objs id hne, hlook]
          exact hReg

/-- Theorem 13: `arenaAlloc` in an active region preserves `WellFormedStore` whenever all
    child fields are live in `s` (automatically region-stratified since `currentDepth s`
    is the deepest active region). -/
theorem arenaAlloc_wellFormed (s : Store) (size : Nat) (fields : List Val)
    (hWf : WellFormedStore s)
    (hActive : currentDepth s > 0)
    (hFieldsLive : ∀ v ∈ fields, valLive s v = true) :
    WellFormedStore (arenaAlloc s size fields).1 := by
  cases hStack : s.activeRegions with
  | nil =>
      simp [currentDepth, hStack] at hActive
  | cons f fs =>
      have hDepthEq : currentDepth s = fs.length + 1 := by
        unfold currentDepth; rw [hStack]; rfl
      have hDesc := hWf.stackDesc
      rw [hStack, hDepthEq] at hDesc
      obtain ⟨hfReg, hfCur, hFsDesc⟩ := hDesc
      simp only [arenaAlloc, hStack]
      let newObj : Obj :=
        { id := s.nextId
        , region := f.regionId
        , rc := 0
        , fields := fields
        , offset := f.curCursor
        , size := size
        , alive := true }
      let f' : ArenaFrame :=
        { f with curCursor := f.curCursor + size, allocCount := f.allocCount + 1 }
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- UniqueIds
        exact ⟨fresh_id_not_mem s.objs s.nextId hWf.boundedIds, hWf.uniqueIds⟩
      · -- BoundedIds
        intro o ho
        cases ho with
        | head => exact Nat.lt_succ_self s.nextId
        | tail _ hmem => exact Nat.lt_trans (hWf.boundedIds o hmem) (Nat.lt_succ_self _)
      · -- StackDescending
        show StackDescending (f' :: fs) (fs.length + 1)
        exact ⟨hfReg, Nat.le_trans hfCur (Nat.le_add_right _ _), hFsDesc⟩
      · -- AllLiveRefsValid
        intro o ho halive v hv
        cases ho with
        | head =>
            exact valLive_cons_fresh s newObj (s.nextId + 1) (f' :: fs) s.globalLive
              (s.arenaLive + 1) v hWf.boundedIds (hFieldsLive v hv)
        | tail _ hmem =>
            exact valLive_cons_fresh s newObj (s.nextId + 1) (f' :: fs) s.globalLive
              (s.arenaLive + 1) v hWf.boundedIds (hWf.refsValid o hmem halive v hv)
      · -- RegionStratified
        intro o ho halive v hv
        cases ho with
        | head =>
            have hRegLe : valRegionLe s f.regionId v = true := by
              have hvLive := hFieldsLive v hv
              cases v with
              | scalar _ => rfl
              | ptr id =>
                  simp only [valLive, isLive, lookupObj] at hvLive
                  simp only [valRegionLe, lookupObj]
                  cases hlook : lookupObjList s.objs id with
                  | none => rw [hlook] at hvLive; cases hvLive
                  | some target =>
                      rw [hlook] at hvLive
                      obtain ⟨hTMem, _⟩ := lookupObjList_some_mem s.objs id target hlook
                      have hTBound := hWf.activeBound target hTMem hvLive
                      rw [hDepthEq] at hTBound
                      rw [hfReg]
                      exact decide_eq_true hTBound
            exact valRegionLe_cons_fresh s newObj (s.nextId + 1) (f' :: fs) s.globalLive
              (s.arenaLive + 1) f.regionId v hWf.boundedIds hRegLe
        | tail _ hmem =>
            exact valRegionLe_cons_fresh s newObj (s.nextId + 1) (f' :: fs) s.globalLive
              (s.arenaLive + 1) o.region v hWf.boundedIds (hWf.stratified o hmem halive v hv)
      · -- ActiveRegionsContainLive
        intro o ho halive
        show o.region ≤ fs.length + 1
        cases ho with
        | head =>
            exact Nat.le_of_eq hfReg
        | tail _ hmem =>
            have hle := hWf.activeBound o hmem halive
            rw [hDepthEq] at hle
            exact hle
      · -- GlobalRcConsistent
        intro o ho hreg0
        cases ho with
        | head =>
            dsimp only at hreg0
            rw [hfReg] at hreg0
            exact absurd hreg0 (Nat.succ_ne_zero _)
        | tail _ hmem =>
            exact hWf.globalRc o hmem hreg0
      · -- ExactLiveAccounting
        obtain ⟨hGl, hAl⟩ := hWf.accounting
        constructor
        · unfold countGlobalLive
          simp only [List.filter]
          have hne0 : (f.regionId == 0) = false := by
            rw [hfReg]; rfl
          simp [hne0, hGl, countGlobalLive]
        · unfold countArenaLive
          simp only [List.filter]
          have hgt0 : decide (f.regionId > 0) = true := by
            rw [hfReg]; exact decide_eq_true (Nat.succ_pos _)
          simp [hgt0, hAl, countArenaLive]

/-- Theorem 14: `arenaAlloc` in an active region increases `liveObjects` by exactly 1
    and leaves `globalLive` unchanged. -/
theorem arenaAlloc_liveObjects_succ (s : Store) (size : Nat) (fields : List Val)
    (hActive : currentDepth s > 0) :
    liveObjects (arenaAlloc s size fields).1 = liveObjects s + 1 ∧
      (arenaAlloc s size fields).1.globalLive = s.globalLive ∧
      (arenaAlloc s size fields).1.arenaLive = s.arenaLive + 1 := by
  cases hStack : s.activeRegions with
  | nil =>
      simp [currentDepth, hStack] at hActive
  | cons f fs =>
      simp [arenaAlloc, hStack, liveObjects]

/-- Theorem 15: `arenaAlloc` preserves `isLive` for all previously allocated objects
    and makes the newly returned `ObjId` live. -/
theorem arenaAlloc_preserves_and_activates (s : Store) (size : Nat) (fields : List Val)
    (hActive : currentDepth s > 0) :
    let res := arenaAlloc s size fields
    isLive res.1 res.2 = true ∧
      ∀ id, id < s.nextId → isLive res.1 id = isLive s id := by
  cases hStack : s.activeRegions with
  | nil =>
      simp [currentDepth, hStack] at hActive
  | cons f fs =>
      simp only [arenaAlloc, hStack]
      constructor
      · simp [isLive, lookupObj, lookupObjList]
      · intro id hlt
        simp only [isLive, lookupObj, lookupObjList]
        have hbeq : (s.nextId == id) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
        simp [hbeq]

/-- Theorem 16: `globalAlloc` with live non-arena fields preserves `WellFormedStore`
    and increments `liveObjects` and `globalLive` by 1. -/
theorem globalAlloc_wellFormed (s : Store) (size : Nat) (fields : List Val)
    (hWf : WellFormedStore s)
    (hFieldsLive : ∀ v ∈ fields, valLive s v = true)
    (hFieldsGlobal : ∀ v ∈ fields, valNoArena s v = true) :
    WellFormedStore (globalAlloc s size fields).1 ∧
      liveObjects (globalAlloc s size fields).1 = liveObjects s + 1 := by
  let newObj : Obj :=
    { id := s.nextId, region := 0, rc := 1, fields := fields, offset := 0, size := size, alive := true }
  have hWf' : WellFormedStore (globalAlloc s size fields).1 := by
    simp only [globalAlloc]
    refine ⟨?_, ?_, hWf.stackDesc, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fresh_id_not_mem s.objs s.nextId hWf.boundedIds, hWf.uniqueIds⟩
    · intro o ho
      cases ho with
      | head => exact Nat.lt_succ_self s.nextId
      | tail _ hmem => exact Nat.lt_trans (hWf.boundedIds o hmem) (Nat.lt_succ_self _)
    · intro o ho halive v hv
      cases ho with
      | head =>
          exact valLive_cons_fresh s newObj (s.nextId + 1) s.activeRegions
            (s.globalLive + 1) s.arenaLive v hWf.boundedIds (hFieldsLive v hv)
      | tail _ hmem =>
          exact valLive_cons_fresh s newObj (s.nextId + 1) s.activeRegions
            (s.globalLive + 1) s.arenaLive v hWf.boundedIds (hWf.refsValid o hmem halive v hv)
    · intro o ho halive v hv
      cases ho with
      | head =>
          exact valRegionLe_cons_fresh s newObj (s.nextId + 1) s.activeRegions
            (s.globalLive + 1) s.arenaLive 0 v hWf.boundedIds (hFieldsGlobal v hv)
      | tail _ hmem =>
          exact valRegionLe_cons_fresh s newObj (s.nextId + 1) s.activeRegions
            (s.globalLive + 1) s.arenaLive o.region v hWf.boundedIds (hWf.stratified o hmem halive v hv)
    · intro o ho halive
      cases ho with
      | head => exact Nat.zero_le _
      | tail _ hmem => exact hWf.activeBound o hmem halive
    · intro o ho hreg0
      cases ho with
      | head => simp
      | tail _ hmem => exact hWf.globalRc o hmem hreg0
    · obtain ⟨hGl, hAl⟩ := hWf.accounting
      constructor
      · unfold countGlobalLive; simp [hGl, countGlobalLive]
      · unfold countArenaLive; simp [hAl, countArenaLive]
  exact ⟨hWf', by simp [globalAlloc, liveObjects]⟩

/-! ## Section 6: Bulk Reclamation & Zero Dangling References Across Region Exit -/

/-- Helper: `killRegionObj` preserves `id`, `region`, `rc`, and `fields`. -/
theorem killRegionObj_id (r : RegionId) (o : Obj) : (killRegionObj r o).id = o.id := by
  unfold killRegionObj; split <;> rfl

theorem killRegionObj_region (r : RegionId) (o : Obj) : (killRegionObj r o).region = o.region := by
  unfold killRegionObj; split <;> rfl

theorem killRegionObj_fields (r : RegionId) (o : Obj) : (killRegionObj r o).fields = o.fields := by
  unfold killRegionObj; split <;> rfl

theorem killRegionObj_rc (r : RegionId) (o : Obj) : (killRegionObj r o).rc = o.rc := by
  unfold killRegionObj; split <;> rfl

/-- Helper: `countGlobalLive` is invariant under `killRegionObj r` whenever `r > 0`. -/
theorem countGlobalLive_killRegion (objs : List Obj) (r : RegionId) (hr : r > 0) :
    countGlobalLive (objs.map (killRegionObj r)) = countGlobalLive objs := by
  unfold countGlobalLive
  induction objs with
  | nil => rfl
  | cons o os ih =>
      simp only [List.map, List.filter]
      by_cases hEq : o.region = r
      · have hkill : killRegionObj r o = { o with alive := false } := by
          unfold killRegionObj; simp [hEq]
        have hne0 : (o.region == 0) = false := beq_false_of_ne (by rw [hEq]; exact Nat.ne_of_gt hr)
        rw [hkill]
        simp [hne0, ih]
      · have hkill : killRegionObj r o = o := by
          unfold killRegionObj
          have hbeq : (o.region == r) = false := beq_false_of_ne hEq
          simp [hbeq]
        rw [hkill]
        cases (o.alive && (o.region == 0)) <;> simp [ih]

/-- Helper: `countArenaLive` decreases by exact `countRegionLive objs r` under `killRegionObj r`
    whenever `r > 0`. -/
theorem countArenaLive_killRegion (objs : List Obj) (r : RegionId) (hr : r > 0) :
    countArenaLive (objs.map (killRegionObj r)) + countRegionLive objs r = countArenaLive objs := by
  unfold countArenaLive countRegionLive
  induction objs with
  | nil => rfl
  | cons o os ih =>
      simp only [List.map, List.filter]
      by_cases hEq : o.region = r
      · have hkill : killRegionObj r o = { o with alive := false } := by
          unfold killRegionObj; simp [hEq]
        have hbeq : (o.region == r) = true := beq_iff_eq.mpr hEq
        have hgt0 : decide (o.region > 0) = true := decide_eq_true (by rw [hEq]; exact hr)
        rw [hkill]
        cases halive : o.alive
        · simp only [Bool.false_and]
          exact ih
        · simp only [Bool.false_and, Bool.true_and, hbeq, hgt0, List.length]
          omega
      · have hkill : killRegionObj r o = o := by
          unfold killRegionObj
          have hbeq : (o.region == r) = false := beq_false_of_ne hEq
          simp [hbeq]
        have hbeq : (o.region == r) = false := beq_false_of_ne hEq
        rw [hkill]
        cases halive : o.alive
        · simp only [Bool.false_and]
          exact ih
        · cases hgt : decide (o.region > 0)
          · simp only [Bool.true_and, hbeq]
            exact ih
          · simp only [Bool.true_and, hbeq, List.length]
            omega

/-- Theorem 17: `regionBulkReclaim` kills every object belonging to the exited innermost region. -/
theorem regionBulkReclaim_kills_exact_region (s : Store) (hWf : WellFormedStore s)
    (hActive : currentDepth s > 0) (id : ObjId) (o : Obj)
    (hLook : lookupObj s id = some o) (hReg : o.region = currentDepth s) :
    isLive (regionBulkReclaim s) id = false := by
  cases hStack : s.activeRegions with
  | nil =>
      simp [currentDepth, hStack] at hActive
  | cons f fs =>
      have hDepthEq : currentDepth s = fs.length + 1 := by
        unfold currentDepth; rw [hStack]; rfl
      have hDesc := hWf.stackDesc
      rw [hStack, hDepthEq] at hDesc
      obtain ⟨hfReg, _, _⟩ := hDesc
      have hoReg : o.region = f.regionId := by rw [hReg, hDepthEq, hfReg]
      simp only [regionBulkReclaim, hStack, isLive, lookupObj]
      rw [lookupObjList_map_preserves_id s.objs (killRegionObj f.regionId) (killRegionObj_id _)]
      unfold lookupObj at hLook
      rw [hLook]
      simp [Option.map, killRegionObj, hoReg]

/-- Theorem 18: `regionBulkReclaim` preserves `isLive` for every object in any outer region
    (`o.region < currentDepth s`), including all global Perceus objects (`o.region = 0`). -/
theorem regionBulkReclaim_preserves_outer_live (s : Store) (hWf : WellFormedStore s)
    (id : ObjId) (o : Obj) (hLook : lookupObj s id = some o)
    (hOuter : o.region < currentDepth s) :
    isLive (regionBulkReclaim s) id = isLive s id := by
  cases hStack : s.activeRegions with
  | nil =>
      simp [currentDepth, hStack] at hOuter
  | cons f fs =>
      have hDepthEq : currentDepth s = fs.length + 1 := by
        unfold currentDepth; rw [hStack]; rfl
      have hDesc := hWf.stackDesc
      rw [hStack, hDepthEq] at hDesc
      obtain ⟨hfReg, _, _⟩ := hDesc
      have hne : o.region ≠ f.regionId := by
        rw [hfReg, ← hDepthEq]; exact Nat.ne_of_lt hOuter
      simp only [regionBulkReclaim, hStack, isLive, lookupObj]
      rw [lookupObjList_map_preserves_id s.objs (killRegionObj f.regionId) (killRegionObj_id _)]
      unfold lookupObj at hLook
      rw [hLook]
      have hbeq : (o.region == f.regionId) = false := beq_false_of_ne hne
      simp [Option.map, killRegionObj, hbeq]

/-- Theorem 19 (Zero Dangling References Across Region Exit — Value Level):
    Any live value `v` that does not escape from the exiting region `currentDepth s`
    (i.e. `valRegionLe s (currentDepth s - 1) v = true`) remains live after `regionBulkReclaim`. -/
theorem regionBulkReclaim_no_dangling_outer_val (s : Store) (hWf : WellFormedStore s)
    (v : Val) (hLive : valLive s v = true)
    (hNonEscape : valRegionLe s (currentDepth s - 1) v = true) :
    valLive (regionBulkReclaim s) v = true := by
  cases v with
  | scalar _ => rfl
  | ptr id =>
      cases hStack : s.activeRegions with
      | nil =>
          simp [regionBulkReclaim, hStack, hLive]
      | cons f fs =>
          have hDepthEq : currentDepth s = fs.length + 1 := by
            unfold currentDepth; rw [hStack]; rfl
          simp only [valRegionLe] at hNonEscape
          cases hLook : lookupObj s id with
          | none => rw [hLook] at hNonEscape; cases hNonEscape
          | some o =>
              rw [hLook] at hNonEscape
              have hLe : o.region ≤ currentDepth s - 1 := of_decide_eq_true hNonEscape
              have hOuter : o.region < currentDepth s := by
                rw [hDepthEq] at hLe ⊢; exact Nat.lt_succ_of_le hLe
              simp only [valLive] at hLive ⊢
              rw [regionBulkReclaim_preserves_outer_live s hWf id o hLook hOuter]
              exact hLive

/-- Theorem 20 (Zero Dangling References Across Region Exit — Heap Wide):
    `regionBulkReclaim` preserves `AllLiveRefsValid` for every surviving object in the store. -/
theorem regionBulkReclaim_preserves_allLiveRefsValid (s : Store) (hWf : WellFormedStore s) :
    AllLiveRefsValid (regionBulkReclaim s) := by
  cases hStack : s.activeRegions with
  | nil =>
      simp only [regionBulkReclaim, hStack]
      exact hWf.refsValid
  | cons f fs =>
      have hDepthEq : currentDepth s = fs.length + 1 := by
        unfold currentDepth; rw [hStack]; rfl
      have hDesc := hWf.stackDesc
      rw [hStack, hDepthEq] at hDesc
      obtain ⟨hfReg, _, _⟩ := hDesc
      intro o' ho' halive' v hv
      have ho'Map : o' ∈ s.objs.map (killRegionObj f.regionId) := by
        simpa [regionBulkReclaim, hStack] using ho'
      obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp ho'Map
      have ⟨hoNe, hoAlive⟩ : o.region ≠ f.regionId ∧ o.alive = true := by
        unfold killRegionObj at halive'
        by_cases hEq : o.region = f.regionId
        · simp [hEq] at halive'
        · have hbeq : (o.region == f.regionId) = false := beq_false_of_ne hEq
          simp [hbeq] at halive'
          exact ⟨hEq, halive'⟩
      have hoBound : o.region ≤ fs.length + 1 := by
        have h := hWf.activeBound o hoMem hoAlive
        rw [hDepthEq] at h; exact h
      have hoOuter : o.region ≤ currentDepth s - 1 := by
        rw [hDepthEq]; rw [hfReg] at hoNe; exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hoBound hoNe)
      rw [killRegionObj_fields] at hv
      have hvLive : valLive s v = true := hWf.refsValid o hoMem hoAlive v hv
      have hvStrat : valRegionLe s o.region v = true := hWf.stratified o hoMem hoAlive v hv
      have hvNonEscape : valRegionLe s (currentDepth s - 1) v = true := by
        cases v with
        | scalar _ => rfl
        | ptr id =>
            simp only [valRegionLe] at hvStrat ⊢
            cases hLook : lookupObj s id with
            | none => rw [hLook] at hvStrat; cases hvStrat
            | some t =>
                rw [hLook] at hvStrat
                have hle : t.region ≤ o.region := of_decide_eq_true hvStrat
                exact decide_eq_true (Nat.le_trans hle hoOuter)
      exact regionBulkReclaim_no_dangling_outer_val s hWf v hvLive hvNonEscape

/-- Theorem 21 (Master Bulk-Reclaim Preservation Theorem):
    `regionBulkReclaim` preserves the full `WellFormedStore` invariant. -/
theorem regionBulkReclaim_wellFormed (s : Store) (hWf : WellFormedStore s) :
    WellFormedStore (regionBulkReclaim s) := by
  cases hStack : s.activeRegions with
  | nil =>
      simp only [regionBulkReclaim, hStack]
      exact hWf
  | cons f fs =>
      have hDepthEq : currentDepth s = fs.length + 1 := by
        unfold currentDepth; rw [hStack]; rfl
      have hDesc := hWf.stackDesc
      rw [hStack, hDepthEq] at hDesc
      obtain ⟨hfReg, _, hFsDesc⟩ := hDesc
      have hRefsValid := regionBulkReclaim_preserves_allLiveRefsValid s hWf
      simp only [regionBulkReclaim, hStack] at hRefsValid ⊢
      refine ⟨?_, ?_, hFsDesc, hRefsValid, ?_, ?_, ?_, ?_⟩
      · -- UniqueIds
        exact uniqueIds_map_preserves_id s.objs _ (killRegionObj_id _) hWf.uniqueIds
      · -- BoundedIds
        exact boundedIds_map_preserves_id s.objs s.nextId _ (killRegionObj_id _) hWf.boundedIds
      · -- RegionStratified
        intro o' ho' halive' v hv
        obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp ho'
        have hoAlive : o.alive = true := by
          unfold killRegionObj at halive'
          split at halive'
          · cases halive'
          · exact halive'
        rw [killRegionObj_fields] at hv
        rw [killRegionObj_region]
        have hvStrat := hWf.stratified o hoMem hoAlive v hv
        cases v with
        | scalar _ => rfl
        | ptr id =>
            simp only [valRegionLe, lookupObj] at hvStrat ⊢
            rw [lookupObjList_map_preserves_id s.objs _ (killRegionObj_id _)]
            cases hLook : lookupObjList s.objs id with
            | none => rw [hLook] at hvStrat; cases hvStrat
            | some t =>
                rw [hLook] at hvStrat
                simp [Option.map, killRegionObj_region, hvStrat]
      · -- ActiveRegionsContainLive
        intro o' ho' halive'
        obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp ho'
        have ⟨hoNe, hoAlive⟩ : o.region ≠ f.regionId ∧ o.alive = true := by
          unfold killRegionObj at halive'
          by_cases hEq : o.region = f.regionId
          · simp [hEq] at halive'
          · have hbeq : (o.region == f.regionId) = false := beq_false_of_ne hEq
            simp [hbeq] at halive'
            exact ⟨hEq, halive'⟩
        rw [killRegionObj_region]
        have hle := hWf.activeBound o hoMem hoAlive
        rw [hDepthEq] at hle
        show o.region ≤ fs.length
        rw [hfReg] at hoNe
        exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hoNe)
      · -- GlobalRcConsistent
        intro o' ho' hreg0
        obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp ho'
        rw [killRegionObj_region] at hreg0
        have hne : (o.region == f.regionId) = false := by
          apply beq_false_of_ne
          rw [hreg0, hfReg]
          exact Nat.zero_ne_add_one _
        simp only [killRegionObj, hne]
        exact hWf.globalRc o hoMem hreg0
      · -- ExactLiveAccounting
        obtain ⟨hGl, hAl⟩ := hWf.accounting
        have hrPos : f.regionId > 0 := by rw [hfReg]; exact Nat.succ_pos _
        constructor
        · dsimp only
          rw [countGlobalLive_killRegion s.objs f.regionId hrPos, hGl]
        · dsimp only
          have hSub := countArenaLive_killRegion s.objs f.regionId hrPos
          rw [hAl]
          exact Nat.sub_eq_of_eq_add hSub.symm

/-- Theorem 22: `regionBulkReclaim` decrements `currentDepth` by 1 and preserves `globalLive`. -/
theorem regionBulkReclaim_depth_and_global (s : Store) :
    currentDepth (regionBulkReclaim s) = currentDepth s - 1 ∧
      (regionBulkReclaim s).globalLive = s.globalLive := by
  cases hStack : s.activeRegions with
  | nil => simp [regionBulkReclaim, hStack, currentDepth]
  | cons f fs => simp [regionBulkReclaim, hStack, currentDepth]

/-- Helper: if every live object has `region ≤ 0`, then `countArenaLive objs = 0`. -/
theorem countArenaLive_zero_of_depth_zero (s : Store)
    (hBound : ActiveRegionsContainLive s) (hDepth0 : currentDepth s = 0) :
    countArenaLive s.objs = 0 := by
  unfold countArenaLive
  suffices h : s.objs.filter (fun o => o.alive && decide (o.region > 0)) = [] by
    rw [h]; rfl
  rw [List.filter_eq_nil_iff]
  intro o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro halive hgt
  have hle : o.region ≤ 0 := by rw [← hDepth0]; exact hBound o ho halive
  exact Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hgt hle)

/-- Theorem 23: Exiting the outermost bump-arena region (`currentDepth s = 1`) guarantees
    exact `arenaLive = 0` and `liveObjects = globalLive`. -/
theorem regionBulkReclaim_root_arenaLive_zero (s : Store) (hWf : WellFormedStore s)
    (hDepth1 : currentDepth s = 1) :
    (regionBulkReclaim s).arenaLive = 0 ∧
      liveObjects (regionBulkReclaim s) = s.globalLive := by
  have hWf' := regionBulkReclaim_wellFormed s hWf
  have ⟨hDepth', hGl'⟩ := regionBulkReclaim_depth_and_global s
  have hDepth0 : currentDepth (regionBulkReclaim s) = 0 := by omega
  have hAl0 : (regionBulkReclaim s).arenaLive = 0 := by
    rw [hWf'.accounting.2]
    exact countArenaLive_zero_of_depth_zero (regionBulkReclaim s) hWf'.activeBound hDepth0
  have hLive := liveObjects_eq_sum (regionBulkReclaim s) hWf'.accounting
  omega

/-! ## Section 7: Non-Escaping Scoped Pass & Multi-Pass Pipeline Soundness -/

/-- A sequence of `k` arena allocations inside the currently active region. -/
def runArenaAllocs (s : Store) : List (Nat × List Val) → Store
  | [] => s
  | (sz, flds) :: rest => runArenaAllocs (arenaAlloc s sz flds).1 rest

/-- Helper: `countRegionLive` of a fresh region `d + 1` is `0` before any allocation in it. -/
theorem countRegionLive_fresh_zero (s : Store) (hBound : ActiveRegionsContainLive s) :
    countRegionLive s.objs (currentDepth s + 1) = 0 := by
  unfold countRegionLive
  suffices h : s.objs.filter (fun o => o.alive && (o.region == currentDepth s + 1)) = [] by
    rw [h]; rfl
  rw [List.filter_eq_nil_iff]
  intro o ho
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro halive heq
  have hle : o.region ≤ currentDepth s := hBound o ho halive
  rw [heq] at hle
  exact Nat.not_succ_le_self (currentDepth s) hle

/-- Helper: `arenaAlloc` increments `countRegionLive` for the active innermost region by 1. -/
theorem countRegionLive_arenaAlloc_succ (s : Store) (hWf : WellFormedStore s)
    (hActive : currentDepth s > 0) (sz : Nat) (flds : List Val) :
    countRegionLive (arenaAlloc s sz flds).1.objs (currentDepth s) =
      countRegionLive s.objs (currentDepth s) + 1 := by
  cases hStack : s.activeRegions with
  | nil =>
      simp [currentDepth, hStack] at hActive
  | cons f fs =>
      have hDepthEq : currentDepth s = fs.length + 1 := by
        unfold currentDepth; rw [hStack]; rfl
      have hDesc := hWf.stackDesc
      rw [hStack, hDepthEq] at hDesc
      obtain ⟨hfReg, _, _⟩ := hDesc
      simp only [arenaAlloc, hStack, countRegionLive, List.filter]
      have hbeq : (f.regionId == currentDepth s) = true := beq_iff_eq.mpr (by rw [hfReg, hDepthEq])
      simp [hbeq]

/-- Inductive well-formedness for a batch of arena allocations in the current active region. -/
def ValidArenaBatch (s : Store) : List (Nat × List Val) → Prop
  | [] => True
  | (sz, flds) :: rest =>
      (∀ v ∈ flds, valLive s v = true) ∧
      ValidArenaBatch (arenaAlloc s sz flds).1 rest

/-- Theorem 24: Running a valid batch of `k` arena allocations preserves `WellFormedStore`,
    keeps `currentDepth` and `globalLive` fixed, and increases `arenaLive` and
    `countRegionLive` for the active region by exactly `k`. -/
theorem runArenaAllocs_sound (s : Store) (batch : List (Nat × List Val))
    (hWf : WellFormedStore s) (hActive : currentDepth s > 0)
    (hBatch : ValidArenaBatch s batch) :
    let s' := runArenaAllocs s batch
    WellFormedStore s' ∧
      currentDepth s' = currentDepth s ∧
      s'.globalLive = s.globalLive ∧
      s'.arenaLive = s.arenaLive + batch.length ∧
      countRegionLive s'.objs (currentDepth s) =
        countRegionLive s.objs (currentDepth s) + batch.length := by
  induction batch generalizing s with
  | nil =>
      exact ⟨hWf, rfl, rfl, by simp [runArenaAllocs], by simp [runArenaAllocs]⟩
  | cons hd tl ih =>
      rcases hd with ⟨sz, flds⟩
      obtain ⟨hFlds, hTl⟩ := hBatch
      have hWf1 := arenaAlloc_wellFormed s sz flds hWf hActive hFlds
      have hDepth1 : currentDepth (arenaAlloc s sz flds).1 = currentDepth s := by
        cases hStack : s.activeRegions with
        | nil => simp [currentDepth, hStack] at hActive
        | cons f fs => simp [arenaAlloc, hStack, currentDepth]
      have hActive1 : currentDepth (arenaAlloc s sz flds).1 > 0 := by omega
      have ⟨_, hGl1, hAl1⟩ := arenaAlloc_liveObjects_succ s sz flds hActive
      have hCnt1 := countRegionLive_arenaAlloc_succ s hWf hActive sz flds
      obtain ⟨hWf2, hDepth2, hGl2, hAl2, hCnt2⟩ := ih (arenaAlloc s sz flds).1 hWf1 hActive1 hTl
      refine ⟨hWf2, ?_, ?_, ?_, ?_⟩
      · simp only [runArenaAllocs]; omega
      · simp only [runArenaAllocs]; omega
      · simp only [runArenaAllocs, List.length]; omega
      · simp only [runArenaAllocs, List.length]
        rw [hDepth1] at hCnt2
        omega

/-- Theorem 25 (Master Single-Scope Non-Escaping Pass Soundness):
    Entering a fresh bump-arena region from any well-formed store `s0`, executing any valid
    batch of `k` temporary arena allocations, and calling `regionBulkReclaim` yields a
    well-formed store `s_out` with:
      1. `WellFormedStore s_out` (including `AllLiveRefsValid s_out`, zero dangling refs)
      2. Every live value `v` that does not escape into the exited region stays live
      3. Exact conservation of live objects: `liveObjects s_out = liveObjects s0`
      4. Exact restoration of `currentDepth`, `globalLive`, and `arenaLive`. -/
theorem scoped_pass_zero_dangling_and_exact_reclaim
    (s0 : Store) (batch : List (Nat × List Val))
    (hWf0 : WellFormedStore s0)
    (hBatch : ValidArenaBatch (regionEnter s0) batch) :
    let s1 := regionEnter s0
    let s2 := runArenaAllocs s1 batch
    let sOut := regionBulkReclaim s2
    WellFormedStore sOut ∧
      AllLiveRefsValid sOut ∧
      currentDepth sOut = currentDepth s0 ∧
      sOut.globalLive = s0.globalLive ∧
      sOut.arenaLive = s0.arenaLive ∧
      liveObjects sOut = liveObjects s0 ∧
      (∀ v, valLive s2 v = true → valRegionLe s2 (currentDepth s0) v = true →
        valLive sOut v = true) := by
  have hWf1 := regionEnter_wellFormed s0 hWf0
  have hActive1 : currentDepth (regionEnter s0) > 0 := by
    rw [regionEnter_depth]; exact Nat.succ_pos _
  obtain ⟨hWf2, hDepth2, hGl2, hAl2, hCnt2⟩ :=
    runArenaAllocs_sound (regionEnter s0) batch hWf1 hActive1 hBatch
  have hDepth1 : currentDepth (regionEnter s0) = currentDepth s0 + 1 := regionEnter_depth s0
  have hCntFresh : countRegionLive (regionEnter s0).objs (currentDepth (regionEnter s0)) = 0 := by
    rw [hDepth1]
    exact countRegionLive_fresh_zero s0 hWf0.activeBound
  have hWfOut := regionBulkReclaim_wellFormed (runArenaAllocs (regionEnter s0) batch) hWf2
  have ⟨hDepthOut, hGlOut⟩ := regionBulkReclaim_depth_and_global (runArenaAllocs (regionEnter s0) batch)
  have hAlOut : (regionBulkReclaim (runArenaAllocs (regionEnter s0) batch)).arenaLive = s0.arenaLive := by
    cases hStack2 : (runArenaAllocs (regionEnter s0) batch).activeRegions with
    | nil =>
        have hD0 : currentDepth (runArenaAllocs (regionEnter s0) batch) = 0 := by
          simp [currentDepth, hStack2]
        omega
    | cons f fs =>
        have hDesc2 := hWf2.stackDesc
        have hDepth2Eq : currentDepth (runArenaAllocs (regionEnter s0) batch) = fs.length + 1 := by
          unfold currentDepth; rw [hStack2]; rfl
        rw [hStack2, hDepth2Eq] at hDesc2
        have hfReg : f.regionId = currentDepth (regionEnter s0) := by
          rw [hDesc2.1, ← hDepth2Eq, hDepth2]
        simp only [regionBulkReclaim, hStack2, hfReg]
        have hAl1 : (regionEnter s0).arenaLive = s0.arenaLive := rfl
        omega
  have hLiveOut : liveObjects (regionBulkReclaim (runArenaAllocs (regionEnter s0) batch)) = liveObjects s0 := by
    rw [liveObjects_eq_sum _ hWfOut.accounting, liveObjects_eq_sum s0 hWf0.accounting]
    have hGl1 : (regionEnter s0).globalLive = s0.globalLive := rfl
    omega
  refine ⟨hWfOut, hWfOut.refsValid, ?_, ?_, hAlOut, hLiveOut, ?_⟩
  · omega
  · have hGl1 : (regionEnter s0).globalLive = s0.globalLive := rfl; omega
  · intro v hvLive hvNonEsc
    have hSub : currentDepth (runArenaAllocs (regionEnter s0) batch) - 1 = currentDepth s0 := by omega
    rw [← hSub] at hvNonEsc
    exact regionBulkReclaim_no_dangling_outer_val _ hWf2 v hvLive hvNonEsc

/-- Helper: allocating in region `r'` does not change `countRegionLive` for `r ≠ r'`. -/
theorem countRegionLive_batch_other_region (st : Store) (b : List (Nat × List Val))
    (rKeep : RegionId) (hWf : WellFormedStore st) (hAct : currentDepth st > 0)
    (hNe : currentDepth st ≠ rKeep) (hB : ValidArenaBatch st b) :
    countRegionLive (runArenaAllocs st b).objs rKeep = countRegionLive st.objs rKeep := by
  induction b generalizing st with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨sz, flds⟩
      obtain ⟨hFl, hRest⟩ := hB
      have hW1 := arenaAlloc_wellFormed st sz flds hWf hAct hFl
      cases hStk : st.activeRegions with
      | nil => simp [currentDepth, hStk] at hAct
      | cons f fs =>
          have hDst : currentDepth st = fs.length + 1 := by unfold currentDepth; rw [hStk]; rfl
          have hDescSt := hWf.stackDesc; rw [hStk, hDst] at hDescSt
          have hDst1 : currentDepth (arenaAlloc st sz flds).1 = currentDepth st := by
            simp [arenaAlloc, hStk, currentDepth]
          have hStep := ih (arenaAlloc st sz flds).1 hW1 (by omega) (by omega) hRest
          rw [runArenaAllocs, hStep]
          simp only [arenaAlloc, hStk, countRegionLive, List.filter]
          have hbeq : (f.regionId == rKeep) = false := by
            apply beq_false_of_ne
            rw [hDescSt.1, ← hDst]
            exact hNe
          simp [hbeq]

/-- Helper: `killRegionObj rKill` does not change `countRegionLive` for `rKeep ≠ rKill`. -/
theorem countRegionLive_killRegion_other (os : List Obj) (rKill rKeep : RegionId)
    (hne : rKill ≠ rKeep) :
    countRegionLive (os.map (killRegionObj rKill)) rKeep = countRegionLive os rKeep := by
  unfold countRegionLive
  induction os with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map, List.filter]
      by_cases hxEq : x.region = rKill
      · have hkill : killRegionObj rKill x = { x with alive := false } := by
          unfold killRegionObj; simp [hxEq]
        have hbeq2 : (x.region == rKeep) = false := by
          apply beq_false_of_ne; rw [hxEq]; exact hne
        rw [hkill]; simp [hbeq2, ih]
      · have hkill : killRegionObj rKill x = x := by
          unfold killRegionObj
          have hbeq : (x.region == rKill) = false := beq_false_of_ne hxEq
          simp [hbeq]
        rw [hkill]
        cases (x.alive && (x.region == rKeep)) <;> simp [ih]

/-- Theorem 26 (Nested Two-Level LIFO Region Composition Soundness):
    Entering an outer region, allocating `outerBatch1`, entering a nested inner region,
    allocating `innerBatch`, bulk-reclaiming the inner region, allocating `outerBatch2`,
    and bulk-reclaiming the outer region preserves `WellFormedStore`, zero dangling refs,
    and exact `liveObjects` conservation. -/
theorem nested_regions_lifo_sound
    (s0 : Store) (outerBatch1 innerBatch outerBatch2 : List (Nat × List Val))
    (hWf0 : WellFormedStore s0)
    (hB1 : ValidArenaBatch (regionEnter s0) outerBatch1)
    (hBi : ValidArenaBatch (regionEnter (runArenaAllocs (regionEnter s0) outerBatch1)) innerBatch)
    (hB2 : ValidArenaBatch
      (regionBulkReclaim (runArenaAllocs (regionEnter (runArenaAllocs (regionEnter s0) outerBatch1)) innerBatch))
      outerBatch2) :
    let sOuter1 := runArenaAllocs (regionEnter s0) outerBatch1
    let sAfterInner := regionBulkReclaim (runArenaAllocs (regionEnter sOuter1) innerBatch)
    let sOuter2 := runArenaAllocs sAfterInner outerBatch2
    let sFinal := regionBulkReclaim sOuter2
    WellFormedStore sFinal ∧
      AllLiveRefsValid sFinal ∧
      currentDepth sFinal = currentDepth s0 ∧
      liveObjects sFinal = liveObjects s0 := by
  let sOuter1 := runArenaAllocs (regionEnter s0) outerBatch1
  let sInnerEnd := runArenaAllocs (regionEnter sOuter1) innerBatch
  let sAfterInner := regionBulkReclaim sInnerEnd
  let sOuter2 := runArenaAllocs sAfterInner outerBatch2
  let sFinal := regionBulkReclaim sOuter2
  have hWf1 := regionEnter_wellFormed s0 hWf0
  have hAct1 : currentDepth (regionEnter s0) > 0 := by rw [regionEnter_depth]; exact Nat.succ_pos _
  obtain ⟨hWfO1, hDepthO1, hGlO1, hAlO1, hCntO1⟩ :=
    runArenaAllocs_sound (regionEnter s0) outerBatch1 hWf1 hAct1 hB1
  obtain ⟨hWfAI, _, hDepthAI, hGlAI, hAlAI, _, _⟩ :=
    scoped_pass_zero_dangling_and_exact_reclaim sOuter1 innerBatch hWfO1 hBi
  have hActAI : currentDepth sAfterInner > 0 := by
    change currentDepth sAfterInner = currentDepth sOuter1 at hDepthAI
    change currentDepth sOuter1 = currentDepth (regionEnter s0) at hDepthO1
    omega
  obtain ⟨hWfO2, hDepthO2, hGlO2, hAlO2, hCntO2⟩ :=
    runArenaAllocs_sound sAfterInner outerBatch2 hWfAI hActAI hB2
  have hWfFinal := regionBulkReclaim_wellFormed sOuter2 hWfO2
  have ⟨hDepthF, hGlF⟩ := regionBulkReclaim_depth_and_global sOuter2
  have hCntPreserved :
      countRegionLive sAfterInner.objs (currentDepth (regionEnter s0)) =
      countRegionLive sOuter1.objs (currentDepth (regionEnter s0)) := by
    have hWfIE := regionEnter_wellFormed sOuter1 hWfO1
    have hActIE : currentDepth (regionEnter sOuter1) > 0 := by
      rw [regionEnter_depth]; exact Nat.succ_pos _
    have hNeIE : currentDepth (regionEnter sOuter1) ≠ currentDepth (regionEnter s0) := by
      rw [regionEnter_depth, hDepthO1]; omega
    have hBInner := countRegionLive_batch_other_region (regionEnter sOuter1) innerBatch
      (currentDepth (regionEnter s0)) hWfIE hActIE hNeIE hBi
    obtain ⟨hWfI2, hDepthI2, _, _, _⟩ := runArenaAllocs_sound (regionEnter sOuter1) innerBatch hWfIE hActIE hBi
    cases hStkI : sInnerEnd.activeRegions with
    | nil =>
        have hD0 : currentDepth sInnerEnd = 0 := by simp [currentDepth, hStkI]
        rw [hD0, regionEnter_depth] at hDepthI2
        omega
    | cons fi fsi =>
        have hDescI := hWfI2.stackDesc
        have hDI : currentDepth sInnerEnd = fsi.length + 1 := by unfold currentDepth; rw [hStkI]; rfl
        rw [hStkI, hDI] at hDescI
        have hNeFi : fi.regionId ≠ currentDepth (regionEnter s0) := by
          rw [hDescI.1, ← hDI, hDepthI2]; exact hNeIE
        show countRegionLive (regionBulkReclaim sInnerEnd).objs (currentDepth (regionEnter s0)) = _
        simp only [regionBulkReclaim, hStkI]
        rw [countRegionLive_killRegion_other sInnerEnd.objs fi.regionId _ hNeFi]
        exact hBInner
  have hCntFresh : countRegionLive (regionEnter s0).objs (currentDepth (regionEnter s0)) = 0 := by
    rw [regionEnter_depth]
    exact countRegionLive_fresh_zero s0 hWf0.activeBound
  have hAlFinal : sFinal.arenaLive = s0.arenaLive := by
    cases hStk2 : sOuter2.activeRegions with
    | nil =>
        have hD0 : currentDepth sOuter2 = 0 := by simp [currentDepth, hStk2]
        rw [hD0, hDepthAI, hDepthO1, regionEnter_depth] at hDepthO2
        omega
    | cons fo fso =>
        have hDescO2 := hWfO2.stackDesc
        have hDO2 : currentDepth sOuter2 = fso.length + 1 := by unfold currentDepth; rw [hStk2]; rfl
        rw [hStk2, hDO2] at hDescO2
        have hfoReg : fo.regionId = currentDepth (regionEnter s0) := by
          rw [hDescO2.1, ← hDO2, hDepthO2, hDepthAI, hDepthO1]
        show (regionBulkReclaim sOuter2).arenaLive = s0.arenaLive
        simp only [regionBulkReclaim, hStk2, hfoReg]
        change currentDepth sAfterInner = currentDepth sOuter1 at hDepthAI
        change currentDepth sOuter1 = currentDepth (regionEnter s0) at hDepthO1
        change sOuter2.arenaLive = sAfterInner.arenaLive + outerBatch2.length at hAlO2
        change sAfterInner.arenaLive = sOuter1.arenaLive at hAlAI
        change sOuter1.arenaLive = (regionEnter s0).arenaLive + outerBatch1.length at hAlO1
        change countRegionLive sOuter2.objs (currentDepth sAfterInner) =
          countRegionLive sAfterInner.objs (currentDepth sAfterInner) + outerBatch2.length at hCntO2
        change countRegionLive sOuter1.objs (currentDepth (regionEnter s0)) =
          countRegionLive (regionEnter s0).objs (currentDepth (regionEnter s0)) + outerBatch1.length at hCntO1
        rw [hDepthAI, hDepthO1] at hCntO2
        have hAlEnter : (regionEnter s0).arenaLive = s0.arenaLive := rfl
        omega
  have hLiveFinal : liveObjects sFinal = liveObjects s0 := by
    rw [liveObjects_eq_sum sFinal hWfFinal.accounting, liveObjects_eq_sum s0 hWf0.accounting]
    change sFinal.globalLive = sOuter2.globalLive at hGlF
    change sOuter2.globalLive = sAfterInner.globalLive at hGlO2
    change sAfterInner.globalLive = sOuter1.globalLive at hGlAI
    change sOuter1.globalLive = (regionEnter s0).globalLive at hGlO1
    have hGlEnter : (regionEnter s0).globalLive = s0.globalLive := rfl
    omega
  refine ⟨hWfFinal, hWfFinal.refsValid, ?_, hLiveFinal⟩
  change currentDepth sFinal = currentDepth sOuter2 - 1 at hDepthF
  change currentDepth sOuter2 = currentDepth sAfterInner at hDepthO2
  change currentDepth sAfterInner = currentDepth sOuter1 at hDepthAI
  change currentDepth sOuter1 = currentDepth (regionEnter s0) at hDepthO1
  show currentDepth sFinal = currentDepth s0
  rw [regionEnter_depth] at hDepthO1
  omega

/-- Execute a pipeline of sequential non-escaping compiler/IR passes, where each pass
    enters a fresh scoped bump-arena, runs its temporary IR allocations, and bulk-reclaims
    on pass exit. -/
def runPassPipeline (s : Store) : List (List (Nat × List Val)) → Store
  | [] => s
  | passBatch :: rest =>
      let sAfterPass := regionBulkReclaim (runArenaAllocs (regionEnter s) passBatch)
      runPassPipeline sAfterPass rest

/-- Validity predicate for a multi-pass compiler pipeline. -/
def ValidPassPipeline (s : Store) : List (List (Nat × List Val)) → Prop
  | [] => True
  | passBatch :: rest =>
      ValidArenaBatch (regionEnter s) passBatch ∧
      ValidPassPipeline (regionBulkReclaim (runArenaAllocs (regionEnter s) passBatch)) rest

/-- Theorem 27 (Multi-Pass Pipeline Conservation):
    Any sequence of `m` sequential non-escaping compiler/IR passes preserves
    `WellFormedStore`, zero dangling references, and exact `liveObjects` conservation. -/
theorem pass_pipeline_sound (s0 : Store) (passes : List (List (Nat × List Val)))
    (hWf0 : WellFormedStore s0) (hPipe : ValidPassPipeline s0 passes) :
    let sFinal := runPassPipeline s0 passes
    WellFormedStore sFinal ∧
      AllLiveRefsValid sFinal ∧
      currentDepth sFinal = currentDepth s0 ∧
      liveObjects sFinal = liveObjects s0 := by
  induction passes generalizing s0 with
  | nil =>
      exact ⟨hWf0, hWf0.refsValid, rfl, rfl⟩
  | cons p ps ih =>
      obtain ⟨hBatch, hRest⟩ := hPipe
      obtain ⟨hWf1, _, hDepth1, _, _, hLive1, _⟩ :=
        scoped_pass_zero_dangling_and_exact_reclaim s0 p hWf0 hBatch
      obtain ⟨hWfF, hRefsF, hDepthF, hLiveF⟩ :=
        ih (regionBulkReclaim (runArenaAllocs (regionEnter s0) p)) hWf1 hRest
      simp only [runPassPipeline]
      exact ⟨hWfF, hRefsF, by omega, by omega⟩

/-- Theorem 28 (Master `live_objects() == 0` Invariant for Non-Escaping Compiler Passes):
    Starting from `initStore`, running any valid pipeline of non-escaping compiler/IR passes
    (e.g., Lexer → Parser → Typecheck → ZIR Lower → IR Opt) with scoped bump-arena bulk
    reclamation terminates with:
      - `WellFormedStore sFinal`
      - `AllLiveRefsValid sFinal` (zero dangling references)
      - `liveObjects sFinal = 0` (exact `live_objects() == 0` invariant!)
      - `sFinal.activeRegions = []` (all arena frames cleanly popped). -/
theorem compiler_pipeline_exact_live_objects_zero (passes : List (List (Nat × List Val)))
    (hPipe : ValidPassPipeline initStore passes) :
    let sFinal := runPassPipeline initStore passes
    WellFormedStore sFinal ∧
      AllLiveRefsValid sFinal ∧
      liveObjects sFinal = 0 ∧
      sFinal.activeRegions = [] := by
  obtain ⟨hWfF, hRefsF, hDepthF, hLiveF⟩ :=
    pass_pipeline_sound initStore passes initStore_wellFormed hPipe
  have hEmpty : (runPassPipeline initStore passes).activeRegions = [] := by
    unfold currentDepth at hDepthF
    exact List.eq_nil_of_length_eq_zero hDepthF
  exact ⟨hWfF, hRefsF, by simpa [initStore_liveObjects_zero] using hLiveF, hEmpty⟩

/-- Helper: `runArenaAllocs` preserves exact `lookupObj` for any pre-existing `id < st.nextId`. -/
theorem lookupObj_runArenaAllocs_old (st : Store) (b : List (Nat × List Val)) (id : ObjId)
    (hBnd : BoundedIds st.objs st.nextId) (hAct : currentDepth st > 0) (hLt : id < st.nextId) :
    lookupObj (runArenaAllocs st b) id = lookupObj st id := by
  induction b generalizing st with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨sz, flds⟩
      cases hStk : st.activeRegions with
      | nil => simp [currentDepth, hStk] at hAct
      | cons f fs =>
          have hBnd1 : BoundedIds (arenaAlloc st sz flds).1.objs (arenaAlloc st sz flds).1.nextId := by
            intro o ho
            simp only [arenaAlloc, hStk] at ho ⊢
            cases ho with
            | head => exact Nat.lt_succ_self st.nextId
            | tail _ hmem => exact Nat.lt_trans (hBnd o hmem) (Nat.lt_succ_self _)
          have hAct1 : currentDepth (arenaAlloc st sz flds).1 > 0 := by
            simp [arenaAlloc, hStk, currentDepth]
          have hLt1 : id < (arenaAlloc st sz flds).1.nextId := by
            simp only [arenaAlloc, hStk]; exact Nat.lt_succ_of_lt hLt
          rw [runArenaAllocs, ih _ hBnd1 hAct1 hLt1]
          simp only [arenaAlloc, hStk, lookupObj, lookupObjList]
          have hbeq : (st.nextId == id) = false := beq_false_of_ne (Nat.ne_of_gt hLt)
          simp [hbeq]

/-- Theorem 29 (Combined Global Perceus Object + Scoped Arena Teardown `live_objects() == 0`):
    Allocating a global Perceus object (`region = 0`, `rc = 1`), running a non-escaping
    scoped bump-arena pass whose temporary nodes may reference the global object, bulk-
    reclaiming the arena (preserving the global object live), and then dropping the global
    object via Perceus `globalDrop` terminates with exact `liveObjects = 0`. -/
theorem perceus_plus_arena_teardown_live_zero
    (size : Nat) (batch : List (Nat × List Val))
    (hBatch : ValidArenaBatch (regionEnter (globalAlloc initStore size []).1) batch) :
    let (sG, gid) := globalAlloc initStore size []
    let sAfterArena := regionBulkReclaim (runArenaAllocs (regionEnter sG) batch)
    let sFinal := globalDrop sAfterArena gid
    isLive sAfterArena gid = true ∧
      liveObjects sAfterArena = 1 ∧
      isLive sFinal gid = false ∧
      liveObjects sFinal = 0 := by
  let sG := (globalAlloc initStore size []).1
  let sEnter := regionEnter sG
  let sMid := runArenaAllocs sEnter batch
  let sAfterArena := regionBulkReclaim sMid
  let sFinal := globalDrop sAfterArena 0
  have ⟨hWfG, hLiveG⟩ := globalAlloc_wellFormed initStore size [] initStore_wellFormed
    (by intro v hv; cases hv) (by intro v hv; cases hv)
  have hLiveGEq1 : liveObjects sG = 1 := by
    simpa [sG, initStore_liveObjects_zero] using hLiveG
  obtain ⟨hWfA, _, _, _, _, hLiveA, _⟩ :=
    scoped_pass_zero_dangling_and_exact_reclaim sG batch hWfG hBatch
  have hGidLook0 : lookupObj sEnter 0 =
      some { id := 0, region := 0, rc := 1, fields := [], offset := 0, size := size, alive := true } := by
    simp [sEnter, sG, regionEnter, globalAlloc, initStore, lookupObj, lookupObjList]
  have hWfE := regionEnter_wellFormed sG hWfG
  have hActE : currentDepth sEnter > 0 := by
    show currentDepth (regionEnter sG) > 0
    rw [regionEnter_depth]; exact Nat.succ_pos _
  have hLookBeforeReclaim :
      lookupObj sMid 0 =
      some { id := 0, region := 0, rc := 1, fields := [], offset := 0, size := size, alive := true } := by
    rw [lookupObj_runArenaAllocs_old sEnter batch 0 hWfE.boundedIds hActE (by simp [sEnter, sG, regionEnter, globalAlloc, initStore])]
    exact hGidLook0
  have hLookAfterArena :
      lookupObj sAfterArena 0 =
      some { id := 0, region := 0, rc := 1, fields := [], offset := 0, size := size, alive := true } := by
    obtain ⟨hWf2, hDepth2, _, _, _⟩ := runArenaAllocs_sound sEnter batch hWfE hActE hBatch
    cases hStk2 : sMid.activeRegions with
    | nil =>
        have hD0 : currentDepth sMid = 0 := by simp [currentDepth, hStk2]
        rw [hD0] at hDepth2
        omega
    | cons f fs =>
        have hDesc2 := hWf2.stackDesc
        have hD2 : currentDepth sMid = fs.length + 1 := by unfold currentDepth; rw [hStk2]; rfl
        rw [hStk2, hD2] at hDesc2
        have hne0 : (0 == f.regionId) = false := by
          apply beq_false_of_ne; rw [hDesc2.1]; exact Nat.zero_ne_add_one _
        show lookupObj (regionBulkReclaim sMid) 0 = _
        simp only [regionBulkReclaim, hStk2, lookupObj]
        rw [lookupObjList_map_preserves_id sMid.objs _ (killRegionObj_id _)]
        unfold lookupObj at hLookBeforeReclaim
        rw [hLookBeforeReclaim]
        simp [Option.map, killRegionObj, hne0]
  have hIsLiveA : isLive sAfterArena 0 = true := by
    unfold isLive; rw [hLookAfterArena]
  have hLiveAEq1 : liveObjects sAfterArena = 1 := by
    change liveObjects sAfterArena = liveObjects sG at hLiveA
    omega
  have hDropId : ∀ o, (dropGlobalObj 0 o).id = o.id := by
    intro o; unfold dropGlobalObj; split <;> (try split) <;> rfl
  have hIsLiveF : isLive sFinal 0 = false := by
    simp only [sFinal, globalDrop, isLive, lookupObj]
    rw [lookupObjList_map_preserves_id sAfterArena.objs _ hDropId]
    unfold lookupObj at hLookAfterArena
    rw [hLookAfterArena]
    simp [Option.map, dropGlobalObj]
  have hLiveFZero : liveObjects sFinal = 0 := by
    have hMem0 : { id := 0, region := 0, rc := 1, fields := [], offset := 0, size := size, alive := true } ∈ sAfterArena.objs :=
      (lookupObjList_some_mem sAfterArena.objs 0 _ hLookAfterArena).1
    have hOnly0 : ∀ o ∈ sAfterArena.objs, o.alive = true → o.id = 0 ∧ o.region = 0 ∧ o.rc ≤ 1 := by
      intro o ho halive
      by_cases hid : o.id = 0
      · have hlookO := lookupObjList_unique sAfterArena.objs hWfA.uniqueIds o ho
        rw [hid] at hlookO
        unfold lookupObj at hLookAfterArena
        rw [hLookAfterArena] at hlookO
        injection hlookO with heq
        subst heq
        exact ⟨rfl, rfl, Nat.le_refl 1⟩
      · exfalso
        have hTwo : ∀ (l : List Obj) (a b : Obj), a ∈ l → b ∈ l → a.id ≠ b.id →
            a.alive = true → b.alive = true → (l.filter (fun x => x.alive)).length ≥ 2 := by
          intro l a b ha hb hne hab hbb
          induction l with
          | nil => cases ha
          | cons x xs ih =>
              cases ha with
              | head =>
                  cases hb with
                  | head => exact absurd rfl hne
                  | tail _ hbx =>
                      simp only [List.filter, hab, List.length]
                      have hMemFilt : b ∈ xs.filter (fun y => y.alive) :=
                        List.mem_filter.mpr ⟨hbx, hbb⟩
                      have hPos : 0 < (xs.filter (fun y => y.alive)).length :=
                        List.length_pos_of_mem hMemFilt
                      omega
              | tail _ hax =>
                  cases hb with
                  | head =>
                      simp only [List.filter, hbb, List.length]
                      have hMemFilt : a ∈ xs.filter (fun y => y.alive) :=
                        List.mem_filter.mpr ⟨hax, hab⟩
                      have hPos : 0 < (xs.filter (fun y => y.alive)).length :=
                        List.length_pos_of_mem hMemFilt
                      omega
                  | tail _ hbx =>
                      have hge := ih hax hbx
                      simp only [List.filter]
                      cases x.alive <;> simp <;> omega
        have hGe2 := hTwo sAfterArena.objs o
          { id := 0, region := 0, rc := 1, fields := [], offset := 0, size := size, alive := true }
          ho hMem0 hid halive rfl
        have hEq1 : (sAfterArena.objs.filter (fun x => x.alive)).length = 1 := hLiveAEq1
        omega
    unfold liveObjects
    show ((sAfterArena.objs.map (dropGlobalObj 0)).filter (fun o => o.alive)).length = 0
    suffices hNil : (sAfterArena.objs.map (dropGlobalObj 0)).filter (fun o => o.alive) = [] by
      rw [hNil]; rfl
    rw [List.filter_eq_nil_iff]
    intro o' ho'
    obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp ho'
    cases halive : o.alive
    · simp [dropGlobalObj, halive]
    · obtain ⟨hid0, hreg0, hrc1⟩ := hOnly0 o hoMem halive
      simp [dropGlobalObj, hid0, hreg0, halive, hrc1]
  exact ⟨hIsLiveA, hLiveAEq1, hIsLiveF, hLiveFZero⟩

/-! ## Section 8: Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Negative Control 1 (Escaping Return Pointer Dangles):
    If a compiler pass allocates an object inside scoped region `1` and returns its pointer
    across `regionBulkReclaim` (violating non-escape), the returned value is dangling. -/
theorem neg_ctrl_escaping_return_dangles :
    let s1 := regionEnter initStore
    let (s2, escapedId) := arenaAlloc s1 32 [.scalar 42]
    let sAfter := regionBulkReclaim s2
    ¬ (valLive sAfter (.ptr escapedId) = true) := by
  decide

/-- Negative Control 2 (Outer-to-Inner Store Violating `RegionStratified` Dangles):
    If a global object (`region = 0`) is mutated to store a pointer to an object in scoped
    region `1` (violating `RegionStratified`), then after `regionBulkReclaim` the live
    global object holds a dangling reference (`¬ AllLiveRefsValid`). -/
theorem neg_ctrl_outer_store_of_inner_ptr_dangles :
    let s1 := regionEnter initStore
    let (s2, innerId) := arenaAlloc s1 16 [.scalar 7]
    let (s3, _) := globalAlloc s2 24 [.ptr innerId]
    let sAfter := regionBulkReclaim s3
    ¬ AllLiveRefsValid sAfter := by
  dsimp only
  intro hValid
  have hMem :
      { id := 1, region := 0, rc := 1, fields := [.ptr 0], offset := 0, size := 24, alive := true } ∈
      (regionBulkReclaim (globalAlloc (arenaAlloc (regionEnter initStore) 16 [.scalar 7]).1 24 [.ptr 0]).1).objs := by
    decide
  have hLive := hValid _ hMem rfl (.ptr 0) (List.Mem.head _)
  exact absurd hLive (by decide)

/-- Negative Control 3 (Missing Region Exit Violates `live_objects() == 0`):
    If a pass allocates temporary IR objects in region `1` and forgets to call
    `regionBulkReclaim` at pass exit, `live_objects() == 0` fails. -/
theorem neg_ctrl_missing_region_exit_leaks :
    let s1 := regionEnter initStore
    let (s2, n0) := arenaAlloc s1 24 [.scalar 1]
    let (s3, _) := arenaAlloc s2 24 [.ptr n0]
    ¬ (liveObjects s3 = 0) := by
  decide

/-- Negative Control 4 (Buggy Bulk Reclaim Killing Wrong/Outer Region Corrupts Outer Live):
    A buggy reclaim that kills outer region `1` while exiting inner region `2` destroys a
    live outer-region object that must survive inner exit. -/
def buggyReclaimOuter (s : Store) : Store :=
  { s with objs := s.objs.map (killRegionObj 1) }

theorem neg_ctrl_wrong_region_reclaim_corrupts_outer :
    let s1 := regionEnter initStore
    let (s2, outerId) := arenaAlloc s1 32 [.scalar 100]
    let s3 := regionEnter s2
    let (s4, _) := arenaAlloc s3 16 [.ptr outerId]
    let sBuggy := buggyReclaimOuter s4
    ¬ (isLive sBuggy outerId = true) := by
  decide

/-- Negative Control 5 (Non-LIFO Reclaim — Exiting Outer Region Before Inner Region Dangles):
    Reclaiming outer region `1` while inner region `2` is still live leaves live inner-region
    objects holding dangling pointers to reclaimed outer objects (`¬ AllLiveRefsValid`). -/
theorem neg_ctrl_non_lifo_reclaim_dangles :
    let s1 := regionEnter initStore
    let (s2, outerId) := arenaAlloc s1 32 [.scalar 99]
    let s3 := regionEnter s2
    let (s4, _) := arenaAlloc s3 16 [.ptr outerId]
    let sNonLifo := buggyReclaimOuter s4
    ¬ AllLiveRefsValid sNonLifo := by
  dsimp only
  intro hValid
  have hMem :
      { id := 1, region := 2, rc := 0, fields := [.ptr 0], offset := 32, size := 16, alive := true } ∈
      (buggyReclaimOuter (arenaAlloc (regionEnter (arenaAlloc (regionEnter initStore) 32 [.scalar 99]).1) 16 [.ptr 0]).1).objs := by
    decide
  have hLive := hValid _ hMem rfl (.ptr 0) (List.Mem.head _)
  exact absurd hLive (by decide)

/-! ## Section 9: Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: Single non-escaping pass allocating 3 linked IR nodes (`n0`, `n1 → n0`,
    `n2 → [n0, n1]`), verifying `liveObjects = 3` mid-pass and exact `liveObjects = 0`
    after O(1) `regionBulkReclaim`. -/
theorem witness_single_pass_alloc_and_bulk_reclaim :
    let s1 := regionEnter initStore
    let (s2, n0) := arenaAlloc s1 24 [.scalar 10]
    let (s3, n1) := arenaAlloc s2 32 [.ptr n0, .scalar 20]
    let (s4, n2) := arenaAlloc s3 16 [.ptr n0, .ptr n1]
    let sOut := regionBulkReclaim s4
    liveObjects s4 = 3 ∧
      s4.arenaLive = 3 ∧
      liveObjects sOut = 0 ∧
      sOut.arenaLive = 0 ∧
      sOut.globalLive = 0 ∧
      isLive sOut n0 = false ∧
      isLive sOut n1 = false ∧
      isLive sOut n2 = false ∧
      valLive sOut (.scalar 30) = true := by
  decide

/-- Witness 2: Nested two-level bump-arena (outer AST region `1` + inner CFG region `2`),
    verifying inner reclaim preserves outer AST node `n0` while killing `n1, n2`, and outer
    reclaim restores `liveObjects = 0`. -/
theorem witness_nested_two_level_arena_reclaim :
    let s1 := regionEnter initStore
    let (s2, n0) := arenaAlloc s1 40 [.scalar 1]
    let s3 := regionEnter s2
    let (s4, n1) := arenaAlloc s3 24 [.ptr n0]
    let (s5, n2) := arenaAlloc s4 24 [.ptr n0, .ptr n1]
    let sAfterInner := regionBulkReclaim s5
    let sFinal := regionBulkReclaim sAfterInner
    liveObjects s5 = 3 ∧
      liveObjects sAfterInner = 1 ∧
      isLive sAfterInner n0 = true ∧
      isLive sAfterInner n1 = false ∧
      isLive sAfterInner n2 = false ∧
      liveObjects sFinal = 0 ∧
      isLive sFinal n0 = false := by
  decide

/-- Witness 3: Three-pass compiler pipeline (Parse → TypeCheck → IR Opt), each allocating
    temporary nodes in its own scoped bump arena and bulk-reclaiming on exit, terminating
    with `liveObjects = 0` and empty `activeRegions`. -/
theorem witness_multi_pass_pipeline_live_zero :
    let sFinal := runPassPipeline initStore
      [ [(24, [.scalar 1]), (24, [.ptr 0])]
      , [(32, [.scalar 2]), (16, [.ptr 2]), (16, [.ptr 3])]
      , [(48, [.scalar 3])] ]
    liveObjects sFinal = 0 ∧
      sFinal.arenaLive = 0 ∧
      sFinal.globalLive = 0 ∧
      sFinal.activeRegions = [] ∧
      sFinal.nextId = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 4: Combined global Perceus object + scoped bump-arena pass + Perceus drop
    achieving exact `liveObjects = 0`. -/
theorem witness_global_perceus_plus_arena_teardown :
    let (sG, gid) := globalAlloc initStore 64 [.scalar 777]
    let s1 := regionEnter sG
    let (s2, a0) := arenaAlloc s1 24 [.ptr gid]
    let (s3, a1) := arenaAlloc s2 24 [.ptr gid, .ptr a0]
    let sAfterArena := regionBulkReclaim s3
    let sFinal := globalDrop sAfterArena gid
    liveObjects s3 = 3 ∧
      liveObjects sAfterArena = 1 ∧
      isLive sAfterArena gid = true ∧
      isLive sAfterArena a0 = false ∧
      isLive sAfterArena a1 = false ∧
      liveObjects sFinal = 0 ∧
      isLive sFinal gid = false := by
  decide

/-- Witness 5: Exact bump-pointer cursor progression (`0 → 24 → 56 → 72`) and clean O(1)
    cursor reset to `0` on `regionBulkReclaim`. -/
theorem witness_bump_cursor_reset_exact :
    let s1 := regionEnter initStore
    let (s2, _) := arenaAlloc s1 24 [.scalar 1]
    let (s3, _) := arenaAlloc s2 32 [.scalar 2]
    let (s4, _) := arenaAlloc s3 16 [.scalar 3]
    let sOut := regionBulkReclaim s4
    currentCursor s1 = 0 ∧
      currentCursor s2 = 24 ∧
      currentCursor s3 = 56 ∧
      currentCursor s4 = 72 ∧
      currentCursor sOut = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 6: Nested bump-cursor mark restoration: outer region advances to `40`, inner
    region marks `40`, advances to `88`, and inner `regionBulkReclaim` restores cursor
    to `40` verbatim. -/
theorem witness_nested_bump_cursor_mark_restore :
    let s1 := regionEnter initStore
    let (s2, _) := arenaAlloc s1 40 [.scalar 1]
    let s3 := regionEnter s2
    let (s4, _) := arenaAlloc s3 48 [.scalar 2]
    let sAfterInner := regionBulkReclaim s4
    currentCursor s2 = 40 ∧
      currentCursor s4 = 88 ∧
      currentCursor sAfterInner = 40 ∧
      currentDepth sAfterInner = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.PerceusRegionArenaBulkReclaimSound

#print axioms ZedVerify.PerceusRegionArenaBulkReclaimSound.regionBulkReclaim_no_dangling_outer_val
#print axioms ZedVerify.PerceusRegionArenaBulkReclaimSound.regionBulkReclaim_wellFormed
#print axioms ZedVerify.PerceusRegionArenaBulkReclaimSound.scoped_pass_zero_dangling_and_exact_reclaim
#print axioms ZedVerify.PerceusRegionArenaBulkReclaimSound.nested_regions_lifo_sound
#print axioms ZedVerify.PerceusRegionArenaBulkReclaimSound.compiler_pipeline_exact_live_objects_zero
#print axioms ZedVerify.PerceusRegionArenaBulkReclaimSound.perceus_plus_arena_teardown_live_zero
