/-!
# Perceus Stack-Local Non-Escaping Allocation & `dup`/`drop` Elision Soundness
(`verify/lean/W105PerceusStackLocalSound.lean`)

Standalone zero-trust Lean 4 formalization (zero `import`, zero `sorry`, zero `admit`,
zero `axiom`, zero `opaque`, zero `unsafe`, zero `partial`, zero `native_decide`,
zero `implemented_by`, zero `extern`, zero `#eval`, zero warnings) of Perceus
stack-local non-escaping allocation and reference-count (`dup`/`drop`) elision.

Verify:
  lean --trust=0 -DwarningAsError=true verify/lean/W105PerceusStackLocalSound.lean
  bash scripts/check_lean_proofs.sh verify/lean/W105PerceusStackLocalSound.lean

## Main Theorems Proved

1. **Escape Lattice Algebra**:
   - `EscapeClass.le_refl`, `EscapeClass.le_trans`, `EscapeClass.le_antisymm`
   - `EscapeClass.join_comm`, `EscapeClass.join_assoc`, `EscapeClass.join_idem`
   - `EscapeClass.noEscape_bot`, `EscapeClass.heapEscape_top`, `EscapeClass.join_le_iff`

2. **Stack-Frame Bulk Reclamation (`reclaimFrameMem`) Exactness**:
   - `reclaimFrameMem_length`: frame reclamation preserves memory length.
   - `reclaimFrameMem_getElem?`: exact pointwise slot transition (`stackLive f ↦ stackDead f`).
   - `reclaimFrameMem_preserves_heap`: bulk stack reclamation never alters heap live count.
   - `reclaimFrameMem_clears_frame`: zero `stackLive` objects for `f` survive `reclaimFrameMem f`.
   - `reclaimFrameMem_preserves_other_frame`: other active frames' stack-local counts are invariant.
   - `reclaimFrameMem_liveStack_partition`: exact accounting `liveStack (reclaim f m) + frameLive f m = liveStack m`.

3. **Memory Safety & Refcount Conservation Under Elided `dup`/`drop`**:
   - `wellFormed_var_live`: every variable in every active frame resolves to a live object
     (`heapLive` with `rc > 0` or `stackLive` in an active frame) — **no use-after-free**.
   - `wellFormed_readVar_some`: reading any bound variable in the active frame always succeeds.
   - `dupLocal_preserves_wellFormed`: eliding `dup` on a stack-local object (zero memory writes,
     zero RC ops) preserves `WellFormed`, `NoEscapeInv`, `RcExactInv`, and `AcyclicMem`.
   - `dropLocal_preserves_wellFormed`: eliding `drop` on a stack-local object (zero memory writes,
     zero RC ops) preserves `WellFormed`, `NoEscapeInv`, `RcExactInv`, and `AcyclicMem`.
   - `dupHeap_preserves_wellFormed`: heap `dup` increments `rc` by 1 and preserves `WellFormed`.
   - `dropHeapShared_preserves_wellFormed`: heap `drop` with `rc ≥ 2` decrements `rc` by 1 and
     preserves `WellFormed`.
   - `dropHeapUnique_preserves_wellFormed`: Perceus unique heap `drop` (`rc = 1`) frees the cell,
     transfers any owned heap child to the active frame for subsequent drop, and preserves `WellFormed`.
   - `allocLocal_preserves_wellFormed`: allocating a header-free stack-local object in the active
     frame preserves `WellFormed` without modifying any heap refcounts.
   - `allocHeapLeaf_preserves_wellFormed`: allocating a heap object with `rc = 1` preserves
     `WellFormed` and `AcyclicMem`.
   - `enterFrame_preserves_wellFormed` & `exitFrame_preserves_wellFormed`: LIFO call-frame push
     and bulk stack-local pop preserve `WellFormed` with zero dangling references.

4. **Exact Zero-Leak Termination (`live_objects == 0`)**:
   - `acyclic_no_live_heap_when_roots_empty`: with empty call stack, empty globals, and empty
     return register, `liveHeapCount s.mem = 0` (by downward induction on DAG allocation order).
   - `no_live_stack_when_frames_empty`: with empty call stack, `liveStackCount s.mem = 0`.
   - `zero_leak_termination`: `s.frames = [] → s.globals = [] → s.retReg = none → WellFormed s → liveObjects s = 0`.

5. **Lock-Step Simulation & Observational Equivalence (`Sim`)**:
   - `sim_readVar_eq`: baseline Perceus (all heap RC) and optimized stack-local machine return
     identical observable payloads on every variable read.
   - `sim_dupLocal_step`: elided `dup` in `OptState` simulates heap `dup` in `BaseState`.
   - `sim_dropLocal_live_step`: elided `drop` in `OptState` simulates shared `drop` in `BaseState`.
   - `sim_exitFrame_bulk_reclaim`: bulk stack-frame pop in `OptState` simulates freeing all
     frame-local objects of the exiting frame in `BaseState`.

6. **RC Operation Reduction & Necessity Counterexamples**:
   - `rcOpsOpt_le_rcOpsBase` & `rcOpsOpt_lt_rcOpsBase_of_local_op`: eliding `dup`/`drop`
     on stack-local values strictly reduces runtime RC operations.
   - `counterexample_return_stack_local_uaf`: returning a stack-local object from its frame causes
     use-after-free upon frame exit.
   - `counterexample_store_local_in_heap_dangling`: storing a stack-local pointer in a heap cell
     leaves a dangling heap child after frame exit.
   - `counterexample_elide_heap_drop_leaks`: eliding `drop` on a heap-allocated object violates
     `liveObjects == 0` at termination.
-/

namespace ZedVerify.W105PerceusStackLocalSound

/-! ## Part 1: Identifiers & Escape Analysis Lattice -/

abbrev ObjId := Nat
abbrev VarId := Nat
abbrev FrameId := Nat

/-- Two-point escape lattice used by Perceus stack-local promotion:
    `noEscape` values stay strictly within their defining call frame lifetime;
    `heapEscape` values may outlive their frame (returned, stored in heap, or stored in globals). -/
inductive EscapeClass where
  | noEscape
  | heapEscape
  deriving DecidableEq, Repr

/-- Lattice ordering `noEscape ≤ heapEscape`. -/
def EscapeClass.le (a b : EscapeClass) : Prop :=
  match a, b with
  | .noEscape, _ => True
  | .heapEscape, .heapEscape => True
  | .heapEscape, .noEscape => False

/-- Least upper bound in the escape lattice. -/
def EscapeClass.join (a b : EscapeClass) : EscapeClass :=
  match a, b with
  | .noEscape, .noEscape => .noEscape
  | _, _ => .heapEscape

theorem EscapeClass.le_refl (a : EscapeClass) : EscapeClass.le a a := by
  cases a <;> trivial

theorem EscapeClass.le_trans {a b c : EscapeClass}
    (hab : EscapeClass.le a b) (hbc : EscapeClass.le b c) : EscapeClass.le a c := by
  cases a <;> cases b <;> cases c <;> simp_all [EscapeClass.le]

theorem EscapeClass.le_antisymm {a b : EscapeClass}
    (hab : EscapeClass.le a b) (hba : EscapeClass.le b a) : a = b := by
  cases a <;> cases b <;> simp_all [EscapeClass.le]

theorem EscapeClass.join_comm (a b : EscapeClass) : EscapeClass.join a b = EscapeClass.join b a := by
  cases a <;> cases b <;> rfl

theorem EscapeClass.join_assoc (a b c : EscapeClass) :
    EscapeClass.join (EscapeClass.join a b) c = EscapeClass.join a (EscapeClass.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem EscapeClass.join_idem (a : EscapeClass) : EscapeClass.join a a = a := by
  cases a <;> rfl

theorem EscapeClass.noEscape_bot (a : EscapeClass) : EscapeClass.le .noEscape a := by
  cases a <;> trivial

theorem EscapeClass.heapEscape_top (a : EscapeClass) : EscapeClass.le a .heapEscape := by
  cases a <;> trivial

theorem EscapeClass.join_le_iff (a b c : EscapeClass) :
    EscapeClass.le (EscapeClass.join a b) c ↔ EscapeClass.le a c ∧ EscapeClass.le b c := by
  cases a <;> cases b <;> cases c <;> simp [EscapeClass.join, EscapeClass.le]

/-! ## Part 2: Memory Slots, Call Frames, and Machine States -/

/-- A slot in the optimized Perceus + stack-local machine.
    Heap objects carry a strong reference count `rc`; stack-local objects are
    header-free (no `rc` field) and belong to a single owning call frame `ownerFrame`. -/
inductive OptSlot where
  | heapLive  (rc : Nat) (payload : Int) (child : Option ObjId)
  | heapFreed
  | stackLive (ownerFrame : FrameId) (payload : Int) (child : Option ObjId)
  | stackDead (ownerFrame : FrameId)
  deriving DecidableEq, Repr

/-- A slot in the baseline pure-Perceus machine where every allocation lives on the RC heap. -/
inductive BaseSlot where
  | live  (rc : Nat) (payload : Int) (child : Option ObjId)
  | freed
  deriving DecidableEq, Repr

abbrev OptMem := List OptSlot
abbrev BaseMem := List BaseSlot

/-- A call-stack activation frame carrying its unique `FrameId` and local variable bindings. -/
structure Frame where
  fid : FrameId
  env : List (VarId × ObjId)
  deriving DecidableEq, Repr

/-- State of the optimized Perceus machine with header-free stack-local allocation. -/
structure OptState where
  mem     : OptMem
  frames  : List Frame
  globals : List ObjId
  retReg  : Option ObjId
  deriving DecidableEq, Repr

/-- State of the baseline pure-Perceus machine (all allocations on RC heap). -/
structure BaseState where
  heap    : BaseMem
  frames  : List Frame
  globals : List ObjId
  retReg  : Option ObjId
  deriving DecidableEq, Repr

/-- Empty initial state of the optimized machine. -/
def initOptState : OptState :=
  { mem := [], frames := [], globals := [], retReg := none }

/-! ## Part 3: Live Object Counters & Stack-Frame Bulk Reclamation -/

/-- Number of live heap-allocated objects in `OptMem`. -/
def liveHeapCount : OptMem → Nat
  | [] => 0
  | OptSlot.heapLive _ _ _ :: rest => 1 + liveHeapCount rest
  | _ :: rest => liveHeapCount rest

/-- Number of live stack-local objects across all active frames in `OptMem`. -/
def liveStackCount : OptMem → Nat
  | [] => 0
  | OptSlot.stackLive _ _ _ :: rest => 1 + liveStackCount rest
  | _ :: rest => liveStackCount rest

/-- Total live objects (`live_objects`) in an optimized machine state. -/
def liveObjects (s : OptState) : Nat :=
  liveHeapCount s.mem + liveStackCount s.mem

/-- Number of live objects in a baseline pure-Perceus heap. -/
def liveBaseCount : BaseMem → Nat
  | [] => 0
  | BaseSlot.live _ _ _ :: rest => 1 + liveBaseCount rest
  | BaseSlot.freed :: rest => liveBaseCount rest

/-- Number of live stack-local objects owned by a specific frame `f`. -/
def countFrameLive (f : FrameId) : OptMem → Nat
  | [] => 0
  | OptSlot.stackLive owner _ _ :: rest =>
      (if owner == f then 1 else 0) + countFrameLive f rest
  | _ :: rest => countFrameLive f rest

/-- Pointwise slot reclamation on exiting frame `f`. -/
def reclaimSlot (f : FrameId) : OptSlot → OptSlot
  | OptSlot.stackLive owner p c =>
      if owner == f then OptSlot.stackDead owner else OptSlot.stackLive owner p c
  | s => s

/-- Bulk O(1)-stack-rewind reclamation of all stack-local objects owned by frame `f`. -/
def reclaimFrameMem (f : FrameId) (m : OptMem) : OptMem :=
  m.map (reclaimSlot f)

theorem reclaimFrameMem_length (f : FrameId) (m : OptMem) :
    (reclaimFrameMem f m).length = m.length := by
  simp [reclaimFrameMem]

theorem reclaimFrameMem_getElem? (f : FrameId) (m : OptMem) (id : ObjId) :
    (reclaimFrameMem f m)[id]? = (m[id]?).map (reclaimSlot f) := by
  simp [reclaimFrameMem]

theorem reclaimFrameMem_preserves_heap (f : FrameId) (m : OptMem) :
    liveHeapCount (reclaimFrameMem f m) = liveHeapCount m := by
  unfold reclaimFrameMem
  induction m with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | heapLive rc p c => simp [reclaimSlot, liveHeapCount, ih]
      | heapFreed => simp [reclaimSlot, liveHeapCount, ih]
      | stackLive owner p c =>
          cases h : (owner == f) <;> simp [reclaimSlot, h, liveHeapCount, ih]
      | stackDead owner => simp [reclaimSlot, liveHeapCount, ih]

theorem reclaimFrameMem_clears_frame (f : FrameId) (m : OptMem) :
    countFrameLive f (reclaimFrameMem f m) = 0 := by
  unfold reclaimFrameMem
  induction m with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | heapLive rc p c => simp [reclaimSlot, countFrameLive, ih]
      | heapFreed => simp [reclaimSlot, countFrameLive, ih]
      | stackLive owner p c =>
          cases h : (owner == f) <;> simp [reclaimSlot, h, countFrameLive, ih]
      | stackDead owner => simp [reclaimSlot, countFrameLive, ih]

theorem reclaimFrameMem_preserves_other_frame {f f' : FrameId} (hne : f' ≠ f) (m : OptMem) :
    countFrameLive f' (reclaimFrameMem f m) = countFrameLive f' m := by
  unfold reclaimFrameMem
  induction m with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | heapLive rc p c => simp [reclaimSlot, countFrameLive, ih]
      | heapFreed => simp [reclaimSlot, countFrameLive, ih]
      | stackLive owner p c =>
          cases h : (owner == f)
          · simp [reclaimSlot, h, countFrameLive, ih]
          · have howner : owner = f := eq_of_beq h
            have hne' : (owner == f') = false := by
              subst howner
              exact beq_false_of_ne (Ne.symm hne)
            simp [reclaimSlot, h, hne', countFrameLive, ih]
      | stackDead owner => simp [reclaimSlot, countFrameLive, ih]

theorem reclaimFrameMem_liveStack_partition (f : FrameId) (m : OptMem) :
    liveStackCount (reclaimFrameMem f m) + countFrameLive f m = liveStackCount m := by
  unfold reclaimFrameMem
  induction m with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | heapLive rc p c => simp [reclaimSlot, liveStackCount, countFrameLive]; exact ih
      | heapFreed => simp [reclaimSlot, liveStackCount, countFrameLive]; exact ih
      | stackLive owner p c =>
          cases h : (owner == f)
          · simp [reclaimSlot, h, liveStackCount, countFrameLive]; omega
          · simp [reclaimSlot, h, liveStackCount, countFrameLive]; omega
      | stackDead owner => simp [reclaimSlot, liveStackCount, countFrameLive]; exact ih

/-! ## Part 4: Lifetime Outlives, Strong Refcounts & Well-Formedness Invariants -/

/-- Active frame IDs currently on the call stack (head is innermost / youngest frame). -/
def activeFrames (frames : List Frame) : List FrameId :=
  frames.map Frame.fid

/-- Region/lifetime outlives relation on the active call stack:
    `frameOutlives fids fOuter fInner` holds when `fInner` is active in `fids` and
    `fOuter` is equal to `fInner` or an enclosing caller frame deeper in `fids`. -/
def frameOutlives : List FrameId → FrameId → FrameId → Prop
  | [], _, _ => False
  | hd :: tl, fOuter, fInner =>
      (fInner = hd ∧ (fOuter = hd ∨ fOuter ∈ tl)) ∨
      (fInner ≠ hd ∧ frameOutlives tl fOuter fInner)

theorem frameOutlives_mem_outer {fids : List FrameId} {fOuter fInner : FrameId}
    (h : frameOutlives fids fOuter fInner) : fOuter ∈ fids := by
  induction fids with
  | nil => cases h
  | cons hd tl ih =>
      rcases h with ⟨_, heq | hmem⟩ | ⟨_, htl⟩
      · subst heq; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem hd hmem
      · exact List.mem_cons_of_mem hd (ih htl)

theorem frameOutlives_mem_inner {fids : List FrameId} {fOuter fInner : FrameId}
    (h : frameOutlives fids fOuter fInner) : fInner ∈ fids := by
  induction fids with
  | nil => cases h
  | cons hd tl ih =>
      rcases h with ⟨heq, _⟩ | ⟨_, htl⟩
      · subst heq; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem hd (ih htl)

theorem frameOutlives_cons_fresh {hd : FrameId} {tl : List FrameId} {fOuter fInner : FrameId}
    (hfresh : hd ∉ tl) (h : frameOutlives tl fOuter fInner) :
    frameOutlives (hd :: tl) fOuter fInner := by
  have hmem := frameOutlives_mem_inner h
  have hne : fInner ≠ hd := fun heq => hfresh (heq ▸ hmem)
  exact Or.inr ⟨hne, h⟩

theorem frameOutlives_pop {hd : FrameId} {tl : List FrameId} {fOuter fInner : FrameId}
    (h : frameOutlives (hd :: tl) fOuter fInner) (hne : fInner ≠ hd) :
    frameOutlives tl fOuter fInner := by
  rcases h with ⟨heq, _⟩ | ⟨_, htl⟩
  · exact absurd heq hne
  · exact htl

/-- Count occurrences of `id` in a list of `ObjId`s. -/
def countInList (id : ObjId) : List ObjId → Nat
  | [] => 0
  | x :: xs => (if x == id then 1 else 0) + countInList id xs

/-- Count bindings to `id` in a single frame's local environment. -/
def countInEnv (id : ObjId) : List (VarId × ObjId) → Nat
  | [] => 0
  | (_, x) :: xs => (if x == id then 1 else 0) + countInEnv id xs

/-- Count bindings to `id` across the entire call stack. -/
def countInFrames (id : ObjId) : List Frame → Nat
  | [] => 0
  | fr :: rest => countInEnv id fr.env + countInFrames id rest

/-- Count occurrence of `id` in an optional reference. -/
def countInOption (id : ObjId) : Option ObjId → Nat
  | none => 0
  | some x => if x == id then 1 else 0

/-- Count strong references to `id` stored in `child` fields of live heap objects. -/
def countInHeapChildren (id : ObjId) : OptMem → Nat
  | [] => 0
  | OptSlot.heapLive _ _ c :: rest => countInOption id c + countInHeapChildren id rest
  | _ :: rest => countInHeapChildren id rest

/-- Total strong references to `id` across call frames, globals, return register, and live heap. -/
def totalStrongRefs (s : OptState) (id : ObjId) : Nat :=
  countInFrames id s.frames +
  countInList id s.globals +
  countInOption id s.retReg +
  countInHeapChildren id s.mem

/-- Slot `id` is a live heap object. -/
def isHeapLive (m : OptMem) (id : ObjId) : Prop :=
  ∃ rc p c, m[id]? = some (OptSlot.heapLive rc p c)

/-- Slot `id` is live (either heap with positive RC, or stack-local in some frame). -/
def isSlotLive (m : OptMem) (id : ObjId) : Prop :=
  (∃ rc p c, m[id]? = some (OptSlot.heapLive rc p c) ∧ rc > 0) ∨
  (∃ f p c, m[id]? = some (OptSlot.stackLive f p c))

/-- Acyclic Perceus value DAG invariant: every live heap object's child pointer
    strictly precedes it in allocation order (`c < id`). -/
def AcyclicMem (m : OptMem) : Prop :=
  ∀ (id : ObjId) rc p c, m[id]? = some (OptSlot.heapLive rc p (some c)) → c < id

/-- Stack discipline: active frame IDs on the call stack have no duplicates. -/
def UniqueFrames (frames : List Frame) : Prop :=
  (activeFrames frames).Nodup

/-- Exact heap reference count invariant:
    - Every live heap slot has `rc > 0` and `rc = totalStrongRefs s id`.
    - Every freed heap slot has `totalStrongRefs s id = 0` (no dangling references).
    - Every out-of-bounds `id` has `totalStrongRefs s id = 0`. -/
def RcExactInv (s : OptState) : Prop :=
  (∀ (id : ObjId) rc p c, s.mem[id]? = some (OptSlot.heapLive rc p c) →
    rc > 0 ∧ rc = totalStrongRefs s id) ∧
  (∀ (id : ObjId), s.mem[id]? = some OptSlot.heapFreed → totalStrongRefs s id = 0) ∧
  (∀ (id : ObjId), s.mem[id]? = none → totalStrongRefs s id = 0)

/-- Frame-lifetime ordering: a binding inside frame `fr` at position `frames` can only
    reference stack-local objects owned by `fr` or an enclosing caller frame in `callers`. -/
def StackRefScoped (m : OptMem) : List Frame → Prop
  | [] => True
  | fr :: callers =>
      (∀ v id, (v, id) ∈ fr.env →
        (∃ rc p c, m[id]? = some (OptSlot.heapLive rc p c)) ∨
        (∃ f p c, m[id]? = some (OptSlot.stackLive f p c) ∧ f ∈ activeFrames (fr :: callers))) ∧
      StackRefScoped m callers

/-- Non-escaping stack-local invariant (`NoEscapeInv`):
    1. Every live stack-local object belongs to an active frame on the call stack.
    2. No live heap object's `child` points to a stack-local (live or dead) object.
    3. Any live stack-local object's `child` points only to another live stack-local object
       whose owning frame outlives the parent's frame (no stack-to-heap ownership and no
       outer-frame-to-inner-frame dangling pointer).
    4. No global root points to a stack-local (live or dead) object.
    5. `retReg` never points to a stack-local (live or dead) object.
    6. Every variable binding in every frame respects `StackRefScoped`. -/
structure NoEscapeInv (s : OptState) : Prop where
  stackLiveActive :
    ∀ (id : ObjId) f p c, s.mem[id]? = some (OptSlot.stackLive f p c) → f ∈ activeFrames s.frames
  noHeapToStack :
    ∀ (id : ObjId) rc p cid, s.mem[id]? = some (OptSlot.heapLive rc p (some cid)) →
      ∃ crc cp cc, s.mem[cid]? = some (OptSlot.heapLive crc cp cc)
  noStackToHeap :
    ∀ (id : ObjId) f p cid, s.mem[id]? = some (OptSlot.stackLive f p (some cid)) →
      ∃ f' cp cc, s.mem[cid]? = some (OptSlot.stackLive f' cp cc) ∧
        frameOutlives (activeFrames s.frames) f' f
  noGlobalStack :
    ∀ id, id ∈ s.globals → ∃ rc p c, s.mem[id]? = some (OptSlot.heapLive rc p c)
  noReturnStack :
    ∀ id, s.retReg = some id → ∃ rc p c, s.mem[id]? = some (OptSlot.heapLive rc p c)
  scopedFrames :
    StackRefScoped s.mem s.frames

/-- Combined soundness invariant for the optimized Perceus stack-local machine. -/
structure WellFormed (s : OptState) : Prop where
  uniqueFrames : UniqueFrames s.frames
  acyclic      : AcyclicMem s.mem
  rcExact      : RcExactInv s
  noEscape     : NoEscapeInv s

theorem initOptState_wellFormed : WellFormed initOptState := by
  refine ⟨List.nodup_nil, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, trivial⟩⟩
  · intro id rc p c h; simp [initOptState] at h
  · intro id rc p c h; simp [initOptState] at h
  · intro id h; simp [initOptState] at h
  · intro id _; rfl
  · intro id f p c h; simp [initOptState] at h
  · intro id rc p cid h; simp [initOptState] at h
  · intro id f p cid h; simp [initOptState] at h
  · intro id h; cases h
  · intro id h; cases h

theorem initOptState_zero_live : liveObjects initOptState = 0 := rfl

/-! ## Part 5: Helper Lemmas for Counting, Lookup, and List Updates -/

theorem lt_length_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.length := by
  match Nat.lt_or_ge i xs.length with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
      rw [List.getElem?_eq_none hge] at h
      cases h

theorem countInEnv_pos_of_mem {v : VarId} {id : ObjId} {env : List (VarId × ObjId)}
    (h : (v, id) ∈ env) : 0 < countInEnv id env := by
  induction env with
  | nil => cases h
  | cons pair rest ih =>
      rcases pair with ⟨v', x⟩
      cases h with
      | head => simp [countInEnv]; omega
      | tail _ hmem =>
          have hpos := ih hmem
          simp [countInEnv]
          omega

theorem countInList_pos_of_mem {id : ObjId} {xs : List ObjId} (h : id ∈ xs) :
    0 < countInList id xs := by
  induction xs with
  | nil => cases h
  | cons g gs ih =>
      cases h with
      | head => simp [countInList]; omega
      | tail _ ht =>
          have := ih ht
          simp [countInList]; omega

theorem countInEnv_eq_zero_of_not_mem {id : ObjId} {env : List (VarId × ObjId)}
    (h : ∀ v, (v, id) ∉ env) : countInEnv id env = 0 := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨v', x⟩
      have hne : x ≠ id := fun heq => h v' (by subst heq; exact List.mem_cons_self ..)
      have htl : ∀ v, (v, id) ∉ tl := fun v hm => h v (List.mem_cons_of_mem (v', x) hm)
      simp [countInEnv, beq_false_of_ne hne, ih htl]

theorem countInFrames_pos_of_mem {fr : Frame} {v : VarId} {id : ObjId} {frames : List Frame}
    (hfr : fr ∈ frames) (hmem : (v, id) ∈ fr.env) : 0 < countInFrames id frames := by
  induction frames with
  | nil => cases hfr
  | cons f rest ih =>
      cases hfr with
      | head =>
          have hpos := countInEnv_pos_of_mem hmem
          simp [countInFrames]
          omega
      | tail _ htail =>
          have hpos := ih htail
          simp [countInFrames]
          omega

theorem countInHeapChildren_eq_zero_of_forall_ne {id : ObjId} {m : OptMem}
    (h : ∀ (j : ObjId) rc p c, m[j]? = some (OptSlot.heapLive rc p (some c)) → c ≠ id) :
    countInHeapChildren id m = 0 := by
  induction m with
  | nil => rfl
  | cons s rest ih =>
      have hrest : ∀ (j : ObjId) rc p c, rest[j]? = some (OptSlot.heapLive rc p (some c)) → c ≠ id := by
        intro j rc p c hj
        exact h (j + 1) rc p c hj
      have ih0 := ih hrest
      cases s with
      | heapLive rc p c =>
          cases c with
          | none => simp [countInHeapChildren, countInOption, ih0]
          | some cid =>
              have hne : cid ≠ id := h 0 rc p cid rfl
              have hbeq : (cid == id) = false := beq_false_of_ne hne
              simp [countInHeapChildren, countInOption, hbeq, ih0]
      | heapFreed => simp [countInHeapChildren, ih0]
      | stackLive _ _ _ => simp [countInHeapChildren, ih0]
      | stackDead _ => simp [countInHeapChildren, ih0]

theorem countInHeapChildren_append (id : ObjId) (m1 m2 : OptMem) :
    countInHeapChildren id (m1 ++ m2) = countInHeapChildren id m1 + countInHeapChildren id m2 := by
  induction m1 with
  | nil => simp [countInHeapChildren]
  | cons s rest ih =>
      cases s <;> simp [countInHeapChildren, ih, Nat.add_assoc]

theorem countInHeapChildren_reclaimFrameMem (f : FrameId) (id : ObjId) (m : OptMem) :
    countInHeapChildren id (reclaimFrameMem f m) = countInHeapChildren id m := by
  unfold reclaimFrameMem
  induction m with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | heapLive _ _ _ => simp [reclaimSlot, countInHeapChildren, ih]
      | heapFreed => simp [reclaimSlot, countInHeapChildren, ih]
      | stackLive owner _ _ =>
          cases h : (owner == f) <;> simp [reclaimSlot, h, countInHeapChildren, ih]
      | stackDead _ => simp [reclaimSlot, countInHeapChildren, ih]

theorem countInHeapChildren_set_heapLive_same_child
    (m : OptMem) (k : ObjId) (rc rc' : Nat) (p p' : Int) (c : Option ObjId) (id : ObjId)
    (hk : m[k]? = some (OptSlot.heapLive rc p c)) :
    countInHeapChildren id (m.set k (OptSlot.heapLive rc' p' c)) = countInHeapChildren id m := by
  induction m generalizing k with
  | nil => simp at hk
  | cons s rest ih =>
      cases k with
      | zero =>
          simp at hk
          subst hk
          simp [List.set, countInHeapChildren]
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          cases s <;> simp [List.set, countInHeapChildren, ih k' hk]

theorem countInHeapChildren_set_heapFreed
    (m : OptMem) (k : ObjId) (rc : Nat) (p : Int) (c : Option ObjId) (id : ObjId)
    (hk : m[k]? = some (OptSlot.heapLive rc p c)) :
    countInHeapChildren id (m.set k OptSlot.heapFreed) + countInOption id c =
      countInHeapChildren id m := by
  induction m generalizing k with
  | nil => simp at hk
  | cons s rest ih =>
      cases k with
      | zero =>
          simp at hk
          subst hk
          simp [List.set, countInHeapChildren]
          omega
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          have hih := ih k' hk
          cases s <;> simp [List.set, countInHeapChildren] <;> omega

theorem liveStackCount_eq_zero_of_no_stackLive {m : OptMem}
    (h : ∀ (id : ObjId) f p c, m[id]? ≠ some (OptSlot.stackLive f p c)) :
    liveStackCount m = 0 := by
  induction m with
  | nil => rfl
  | cons s rest ih =>
      have hrest : ∀ (id : ObjId) f p c, rest[id]? ≠ some (OptSlot.stackLive f p c) := by
        intro id f p c heq
        exact h (id + 1) f p c heq
      cases s with
      | heapLive _ _ _ => simp [liveStackCount, ih hrest]
      | heapFreed => simp [liveStackCount, ih hrest]
      | stackLive owner p c =>
          exfalso
          exact h 0 owner p c rfl
      | stackDead _ => simp [liveStackCount, ih hrest]

theorem liveHeapCount_eq_zero_of_no_heapLive {m : OptMem}
    (h : ∀ id, ¬ isHeapLive m id) :
    liveHeapCount m = 0 := by
  induction m with
  | nil => rfl
  | cons s rest ih =>
      have hrest : ∀ id, ¬ isHeapLive rest id := by
        intro id ⟨rc, p, c, hj⟩
        exact h (id + 1) ⟨rc, p, c, hj⟩
      cases s with
      | heapLive rc p c =>
          exfalso
          exact h 0 ⟨rc, p, c, rfl⟩
      | heapFreed => simp [liveHeapCount, ih hrest]
      | stackLive _ _ _ => simp [liveHeapCount, ih hrest]
      | stackDead _ => simp [liveHeapCount, ih hrest]

/-! ## Part 6: Memory Safety (No Use-After-Free) & Read Semantics -/

/-- Look up the first binding for variable `v` in a frame environment. -/
def lookupEnv (v : VarId) : List (VarId × ObjId) → Option ObjId
  | [] => none
  | (v', id) :: rest => if v' == v then some id else lookupEnv v rest

theorem lookupEnv_mem {v : VarId} {id : ObjId} {env : List (VarId × ObjId)}
    (h : lookupEnv v env = some id) : (v, id) ∈ env := by
  induction env with
  | nil => simp [lookupEnv] at h
  | cons pair rest ih =>
      rcases pair with ⟨v', x⟩
      by_cases hv : v' == v
      · simp [lookupEnv, hv] at h
        have hv' : v' = v := eq_of_beq hv
        subst hv'
        subst h
        exact List.mem_cons_self ..
      · simp [lookupEnv, hv] at h
        exact List.mem_cons_of_mem (v', x) (ih h)

/-- Read the integer payload of a slot in `OptMem` (returns `none` on use-after-free or OOB). -/
def readSlotOpt (m : OptMem) (id : ObjId) : Option Int :=
  match m[id]? with
  | some (OptSlot.heapLive _ p _) => some p
  | some (OptSlot.stackLive _ p _) => some p
  | _ => none

/-- Read variable `v` from the top active frame of `OptState`. -/
def readVarOpt (s : OptState) (v : VarId) : Option Int :=
  match s.frames with
  | [] => none
  | fr :: _ =>
      match lookupEnv v fr.env with
      | none => none
      | some id => readSlotOpt s.mem id

/-- Helper: every binding in a frame in `StackRefScoped` points to a live slot. -/
theorem stackRefScoped_mem_live {m : OptMem} {frames : List Frame}
    (hscoped : StackRefScoped m frames)
    (hrc : ∀ (id : ObjId) rc p c, m[id]? = some (OptSlot.heapLive rc p c) → rc > 0)
    {fr : Frame} {v : VarId} {id : ObjId}
    (hfr : fr ∈ frames) (hbind : (v, id) ∈ fr.env) :
    isSlotLive m id := by
  induction frames with
  | nil => cases hfr
  | cons f rest ih =>
      rcases hscoped with ⟨hhead, htail⟩
      cases hfr with
      | head =>
          rcases hhead v id hbind with ⟨rc, p, c, hslot⟩ | ⟨owner, p, c, hslot, _⟩
          · exact Or.inl ⟨rc, p, c, hslot, hrc id rc p c hslot⟩
          · exact Or.inr ⟨owner, p, c, hslot⟩
      | tail _ hmem =>
          exact ih htail hmem

/-- **Theorem (Memory Safety — No Use-After-Free)**:
    Under `WellFormed s`, every variable binding `(v, id)` in every active frame on the
    call stack points to a live object (either a live heap object with `rc > 0` or a
    live stack-local object owned by an active frame). -/
theorem wellFormed_var_live {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {v : VarId} {id : ObjId}
    (hfr : fr ∈ s.frames) (hbind : (v, id) ∈ fr.env) :
    isSlotLive s.mem id :=
  stackRefScoped_mem_live hwf.noEscape.scopedFrames
    (fun id rc p c hslot => (hwf.rcExact.1 id rc p c hslot).1)
    hfr hbind

/-- **Theorem (Read Progress)**:
    Under `WellFormed s`, reading any bound variable `v` in the active frame always succeeds
    with `some payload` (never hits `heapFreed`, `stackDead`, or out-of-bounds). -/
theorem wellFormed_readVar_some {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {rest : List Frame} {v : VarId} {id : ObjId}
    (hframes : s.frames = fr :: rest)
    (hlook : lookupEnv v fr.env = some id) :
    ∃ p : Int, readVarOpt s v = some p := by
  have hbind : (v, id) ∈ fr.env := lookupEnv_mem hlook
  have hfr : fr ∈ s.frames := by rw [hframes]; exact List.mem_cons_self ..
  have hlive := wellFormed_var_live hwf hfr hbind
  rcases hlive with ⟨rc, p, c, hslot, _⟩ | ⟨owner, p, c, hslot⟩
  · exact ⟨p, by simp [readVarOpt, hframes, hlook, readSlotOpt, hslot]⟩
  · exact ⟨p, by simp [readVarOpt, hframes, hlook, readSlotOpt, hslot]⟩

/-! ## Part 7: Operational Transitions & Elided `dup`/`drop` Soundness -/

/-- Remove one binding `(v, id)` from a frame environment (first exact occurrence). -/
def removeBinding (v : VarId) (id : ObjId) : List (VarId × ObjId) → List (VarId × ObjId)
  | [] => []
  | (v', x) :: rest =>
      if v' == v && x == id then rest else (v', x) :: removeBinding v id rest

theorem removeBinding_mem {v : VarId} {id : ObjId} {env : List (VarId × ObjId)}
    {p : VarId × ObjId} (h : p ∈ removeBinding v id env) : p ∈ env := by
  induction env with
  | nil => simp [removeBinding] at h
  | cons hd tl ih =>
      rcases hd with ⟨v', x⟩
      by_cases hcond : v' == v && x == id
      · simp [removeBinding, hcond] at h
        exact List.mem_cons_of_mem (v', x) h
      · simp [removeBinding, hcond] at h
        cases h with
        | inl heq => subst heq; exact List.mem_cons_self ..
        | inr htl => exact List.mem_cons_of_mem (v', x) (ih htl)

theorem countInEnv_removeBinding_self {v : VarId} {id : ObjId} {env : List (VarId × ObjId)}
    (h : (v, id) ∈ env) :
    countInEnv id (removeBinding v id env) + 1 = countInEnv id env := by
  induction env with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨v', x⟩
      cases hcond : (v' == v && x == id)
      · cases h with
        | head => simp at hcond
        | tail _ htl =>
            have hih := ih htl
            simp [removeBinding, hcond, countInEnv]
            omega
      · have hx : x = id := eq_of_beq (Bool.and_eq_true_iff.mp hcond).2
        have hrb : removeBinding v id ((v', x) :: tl) = tl := by
          simp [removeBinding, hcond]
        rw [hrb]
        simp [countInEnv, hx]
        omega

theorem countInEnv_removeBinding_ne {v : VarId} {id k : ObjId} {env : List (VarId × ObjId)}
    (hne : k ≠ id) :
    countInEnv k (removeBinding v id env) = countInEnv k env := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨v', x⟩
      cases hcond : (v' == v && x == id)
      · simp [removeBinding, hcond, countInEnv, ih]
      · have hx : x = id := eq_of_beq (Bool.and_eq_true_iff.mp hcond).2
        have hbeq : (x == k) = false := beq_false_of_ne (by rw [hx]; exact Ne.symm hne)
        simp [removeBinding, hcond, countInEnv, hbeq]

/-- **Elided `dup` on a stack-local object**:
    Adds a new alias `(v', id)` in the top frame while performing **ZERO** memory writes
    and **ZERO** reference-count increments (`s.mem` is strictly unchanged!). -/
def dupLocalStep (s : OptState) (v' : VarId) (id : ObjId) : OptState :=
  match s.frames with
  | [] => s
  | fr :: rest => { s with frames := { fr with env := (v', id) :: fr.env } :: rest }

/-- **Theorem (Elided Stack-Local `dup` Soundness)**:
    Eliding `dup` on a provably stack-local object preserves `WellFormed` (memory safety,
    exact heap refcounts, non-escape, and acyclicity) with zero heap or RC mutation. -/
theorem dupLocal_preserves_wellFormed {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {rest : List Frame} {v' : VarId} {id : ObjId}
    {owner : FrameId} {p : Int} {c : Option ObjId}
    (hframes : s.frames = fr :: rest)
    (hlocal : s.mem[id]? = some (OptSlot.stackLive owner p c)) :
    WellFormed (dupLocalStep s v' id) := by
  have howner : owner ∈ activeFrames (fr :: rest) := by
    have hact := hwf.noEscape.stackLiveActive id owner p c hlocal
    rwa [hframes] at hact
  have hrefs_eq : ∀ k, k ≠ id → totalStrongRefs (dupLocalStep s v' id) k = totalStrongRefs s k := by
    intro k hne
    have hbeq : (id == k) = false := beq_false_of_ne (Ne.symm hne)
    simp [dupLocalStep, hframes, totalStrongRefs, countInFrames, countInEnv, hbeq]
  have hact_eq : activeFrames (dupLocalStep s v' id).frames = activeFrames s.frames := by
    simp [dupLocalStep, hframes, activeFrames]
  constructor
  · have huf := hwf.uniqueFrames
    simp only [UniqueFrames, dupLocalStep, hframes, activeFrames] at huf ⊢
    exact huf
  · simpa [dupLocalStep, hframes] using hwf.acyclic
  · refine ⟨?_, ?_, ?_⟩
    · intro k rc kp kc hk
      have hne : k ≠ id := by
        intro heq; subst heq
        simp [dupLocalStep, hframes] at hk
        rw [hlocal] at hk; cases hk
      simp only [dupLocalStep, hframes] at hk
      rw [hrefs_eq k hne]
      exact hwf.rcExact.1 k rc kp kc hk
    · intro k hk
      have hne : k ≠ id := by
        intro heq; subst heq
        simp [dupLocalStep, hframes] at hk
        rw [hlocal] at hk; cases hk
      simp only [dupLocalStep, hframes] at hk
      rw [hrefs_eq k hne]
      exact hwf.rcExact.2.1 k hk
    · intro k hk
      simp only [dupLocalStep, hframes] at hk
      have hne : k ≠ id := by
        intro heq; rw [heq, hlocal] at hk; cases hk
      rw [hrefs_eq k hne]
      exact hwf.rcExact.2.2 k hk
  · have hne := hwf.noEscape
    have hsc := hne.scopedFrames
    rw [hframes] at hsc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k f kp kc hk
      rw [hact_eq]
      exact hne.stackLiveActive k f kp kc (by simpa [dupLocalStep, hframes] using hk)
    · simpa [dupLocalStep, hframes] using hne.noHeapToStack
    · intro k f kp cid hk
      have hk' : s.mem[k]? = some (OptSlot.stackLive f kp (some cid)) := by
        simpa [dupLocalStep, hframes] using hk
      rcases hne.noStackToHeap k f kp cid hk' with ⟨f', cp, cc, hcid, hout⟩
      exact ⟨f', cp, cc, by simpa [dupLocalStep, hframes] using hcid, by rwa [hact_eq]⟩
    · simpa [dupLocalStep, hframes] using hne.noGlobalStack
    · simpa [dupLocalStep, hframes] using hne.noReturnStack
    · simp only [dupLocalStep, hframes, StackRefScoped]
      refine ⟨?_, hsc.2⟩
      intro w kid hmem
      cases hmem with
      | head => exact Or.inr ⟨owner, p, c, hlocal, howner⟩
      | tail _ htl => exact hsc.1 w kid htl

/-- **Elided `drop` on a stack-local object**:
    Removes the local variable binding `(v, id)` from the top frame while performing
    **ZERO** memory writes and **ZERO** reference-count decrements (`s.mem` is unchanged!). -/
def dropLocalStep (s : OptState) (v : VarId) (id : ObjId) : OptState :=
  match s.frames with
  | [] => s
  | fr :: rest => { s with frames := { fr with env := removeBinding v id fr.env } :: rest }

/-- **Theorem (Elided Stack-Local `drop` Soundness)**:
    Eliding `drop` on a provably stack-local object preserves `WellFormed` (memory safety,
    exact heap refcounts, non-escape, and acyclicity) with zero heap or RC mutation. -/
theorem dropLocal_preserves_wellFormed {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {rest : List Frame} {v : VarId} {id : ObjId}
    {owner : FrameId} {p : Int} {c : Option ObjId}
    (hframes : s.frames = fr :: rest)
    (hlocal : s.mem[id]? = some (OptSlot.stackLive owner p c)) :
    WellFormed (dropLocalStep s v id) := by
  have hrefs_eq : ∀ k, k ≠ id → totalStrongRefs (dropLocalStep s v id) k = totalStrongRefs s k := by
    intro k hne
    simp [dropLocalStep, hframes, totalStrongRefs, countInFrames,
          countInEnv_removeBinding_ne hne]
  have hact_eq : activeFrames (dropLocalStep s v id).frames = activeFrames s.frames := by
    simp [dropLocalStep, hframes, activeFrames]
  constructor
  · have huf := hwf.uniqueFrames
    simp only [UniqueFrames, dropLocalStep, hframes, activeFrames] at huf ⊢
    exact huf
  · simpa [dropLocalStep, hframes] using hwf.acyclic
  · refine ⟨?_, ?_, ?_⟩
    · intro k rc kp kc hk
      have hne : k ≠ id := by
        intro heq; subst heq
        simp [dropLocalStep, hframes] at hk
        rw [hlocal] at hk; cases hk
      simp only [dropLocalStep, hframes] at hk
      rw [hrefs_eq k hne]
      exact hwf.rcExact.1 k rc kp kc hk
    · intro k hk
      have hne : k ≠ id := by
        intro heq; subst heq
        simp [dropLocalStep, hframes] at hk
        rw [hlocal] at hk; cases hk
      simp only [dropLocalStep, hframes] at hk
      rw [hrefs_eq k hne]
      exact hwf.rcExact.2.1 k hk
    · intro k hk
      simp only [dropLocalStep, hframes] at hk
      have hne : k ≠ id := by
        intro heq; rw [heq, hlocal] at hk; cases hk
      rw [hrefs_eq k hne]
      exact hwf.rcExact.2.2 k hk
  · have hne := hwf.noEscape
    have hsc := hne.scopedFrames
    rw [hframes] at hsc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k f kp kc hk
      rw [hact_eq]
      exact hne.stackLiveActive k f kp kc (by simpa [dropLocalStep, hframes] using hk)
    · simpa [dropLocalStep, hframes] using hne.noHeapToStack
    · intro k f kp cid hk
      have hk' : s.mem[k]? = some (OptSlot.stackLive f kp (some cid)) := by
        simpa [dropLocalStep, hframes] using hk
      rcases hne.noStackToHeap k f kp cid hk' with ⟨f', cp, cc, hcid, hout⟩
      exact ⟨f', cp, cc, by simpa [dropLocalStep, hframes] using hcid, by rwa [hact_eq]⟩
    · simpa [dropLocalStep, hframes] using hne.noGlobalStack
    · simpa [dropLocalStep, hframes] using hne.noReturnStack
    · simp only [dropLocalStep, hframes, StackRefScoped]
      refine ⟨?_, hsc.2⟩
      intro w kid hmem
      exact hsc.1 w kid (removeBinding_mem hmem)

/-- **Heap `dup` step**: increments `rc` of a live heap object and binds a new alias `v'`. -/
def dupHeapStep (s : OptState) (v' : VarId) (id : ObjId) : OptState :=
  match s.frames, s.mem[id]? with
  | fr :: rest, some (OptSlot.heapLive rc p c) =>
      { s with
        mem := s.mem.set id (OptSlot.heapLive (rc + 1) p c)
        frames := { fr with env := (v', id) :: fr.env } :: rest }
  | _, _ => s

/-- **Theorem (Heap `dup` Soundness)**:
    Incrementing `rc` on a live heap object and adding a frame alias preserves `WellFormed`. -/
theorem dupHeap_preserves_wellFormed {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {rest : List Frame} {v' : VarId} {id : ObjId}
    {rc : Nat} {p : Int} {c : Option ObjId}
    (hframes : s.frames = fr :: rest)
    (hslot : s.mem[id]? = some (OptSlot.heapLive rc p c)) :
    WellFormed (dupHeapStep s v' id) := by
  have hlt : id < s.mem.length := lt_length_of_getElem?_some hslot
  have hstep : dupHeapStep s v' id =
      { s with
        mem := s.mem.set id (OptSlot.heapLive (rc + 1) p c)
        frames := { fr with env := (v', id) :: fr.env } :: rest } := by
    simp [dupHeapStep, hframes, hslot]
  have hch : ∀ k, countInHeapChildren k (s.mem.set id (OptSlot.heapLive (rc + 1) p c)) =
      countInHeapChildren k s.mem :=
    fun k => countInHeapChildren_set_heapLive_same_child s.mem id rc (rc + 1) p p c k hslot
  have hscoped_set : ∀ fs, StackRefScoped s.mem fs →
      StackRefScoped (s.mem.set id (OptSlot.heapLive (rc + 1) p c)) fs := by
    intro fs hsc
    induction fs with
    | nil => trivial
    | cons f1 tl ih =>
        refine ⟨?_, ih hsc.2⟩
        intro w kid hmem
        rcases hsc.1 w kid hmem with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
        · by_cases heq : kid = id
          · subst kid
            exact Or.inl ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
          · exact Or.inl ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm heq)]⟩
        · have hne : kid ≠ id := by
            intro heq; subst heq; rw [hslot] at hk; cases hk
          exact Or.inr ⟨f2, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hne)], hact⟩
  rw [hstep]
  constructor
  · simpa [UniqueFrames, hframes, activeFrames] using hwf.uniqueFrames
  · intro k krc kp kc hk
    by_cases heq : k = id
    · subst k
      simp [List.getElem?_set_self hlt] at hk
      rcases hk with ⟨_, _, hceq⟩
      subst hceq
      exact hwf.acyclic id rc p kc hslot
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hk
      exact hwf.acyclic k krc kp kc hk
  · refine ⟨?_, ?_, ?_⟩
    · intro k krc kp kc hk
      by_cases heq : k = id
      · subst k
        simp [List.getElem?_set_self hlt] at hk
        rcases hk with ⟨hrc_eq, _, _⟩
        subst hrc_eq
        have horig := hwf.rcExact.1 id rc p c hslot
        refine ⟨by omega, ?_⟩
        simp only [totalStrongRefs, countInFrames, countInEnv, hch]
        have horig_eq := horig.2
        simp only [totalStrongRefs, hframes, countInFrames] at horig_eq
        simp [horig_eq]
        omega
      · rw [List.getElem?_set_ne (Ne.symm heq)] at hk
        have horig := hwf.rcExact.1 k krc kp kc hk
        have hbeq : (id == k) = false := beq_false_of_ne (Ne.symm heq)
        refine ⟨horig.1, ?_⟩
        have horig_eq := horig.2
        simp only [totalStrongRefs, hframes, countInFrames] at horig_eq
        simp [totalStrongRefs, countInFrames, countInEnv, hbeq, hch, horig_eq]
    · intro k hk
      have hne : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hne)] at hk
      have hbeq : (id == k) = false := beq_false_of_ne (Ne.symm hne)
      have horig := hwf.rcExact.2.1 k hk
      simp only [totalStrongRefs, hframes, countInFrames] at horig
      simp [totalStrongRefs, countInFrames, countInEnv, hbeq, hch, horig]
    · intro k hk
      have hne : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hne)] at hk
      have hbeq : (id == k) = false := beq_false_of_ne (Ne.symm hne)
      have horig := hwf.rcExact.2.2 k hk
      simp only [totalStrongRefs, hframes, countInFrames] at horig
      simp [totalStrongRefs, countInFrames, countInEnv, hbeq, hch, horig]
  · have hne := hwf.noEscape
    have hsc := hne.scopedFrames
    rw [hframes] at hsc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k f kp kc hk
      have hnek : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
      have hact := hne.stackLiveActive k f kp kc hk
      simpa [hframes, activeFrames] using hact
    · intro k krc kp cid hk
      have horig_cid : ∃ crc cp cc, s.mem[cid]? = some (OptSlot.heapLive crc cp cc) := by
        by_cases heq : k = id
        · subst k
          simp [List.getElem?_set_self hlt] at hk
          rcases hk with ⟨_, _, hceq⟩
          subst hceq
          exact hne.noHeapToStack id rc p cid hslot
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hk
          exact hne.noHeapToStack k krc kp cid hk
      rcases horig_cid with ⟨crc, cp, cc, hcid⟩
      by_cases hcid_eq : cid = id
      · subst cid
        exact ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
      · exact ⟨crc, cp, cc, by rwa [List.getElem?_set_ne (Ne.symm hcid_eq)]⟩
    · intro k f kp cid hk
      have hnek : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
      rcases hne.noStackToHeap k f kp cid hk with ⟨f', cp, cc, hcid, hout⟩
      have hnecid : cid ≠ id := by
        intro heq; subst heq; rw [hslot] at hcid; cases hcid
      refine ⟨f', cp, cc, by rwa [List.getElem?_set_ne (Ne.symm hnecid)], ?_⟩
      simpa [hframes, activeFrames] using hout
    · intro k hmem
      rcases hne.noGlobalStack k hmem with ⟨krc, kp, kc, hk⟩
      by_cases heq : k = id
      · subst k; exact ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
      · exact ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm heq)]⟩
    · intro k hret
      rcases hne.noReturnStack k hret with ⟨krc, kp, kc, hk⟩
      by_cases heq : k = id
      · subst k; exact ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
      · exact ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm heq)]⟩
    · simp only [StackRefScoped]
      refine ⟨?_, hscoped_set rest hsc.2⟩
      intro w kid hmem
      cases hmem with
      | head =>
          exact Or.inl ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
      | tail _ htl =>
          rcases hsc.1 w kid htl with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
          · by_cases heq : kid = id
            · subst kid; exact Or.inl ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
            · exact Or.inl ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm heq)]⟩
          · have hnek : kid ≠ id := by
              intro heq; subst heq; rw [hslot] at hk; cases hk
            exact Or.inr ⟨f2, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)], hact⟩

/-- **Shared Heap `drop` step (`rc ≥ 2`)**:
    Removes binding `(v, id)` from the top frame and decrements `rc` from `rc + 2` to `rc + 1`. -/
def dropHeapSharedStep (s : OptState) (v : VarId) (id : ObjId) : OptState :=
  match s.frames, s.mem[id]? with
  | fr :: rest, some (OptSlot.heapLive (rc + 2) p c) =>
      { s with
        mem := s.mem.set id (OptSlot.heapLive (rc + 1) p c)
        frames := { fr with env := removeBinding v id fr.env } :: rest }
  | _, _ => s

/-- **Theorem (Shared Heap `drop` Soundness)**:
    Dropping a shared heap reference (`rc ≥ 2`) preserves `WellFormed`. -/
theorem dropHeapShared_preserves_wellFormed {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {rest : List Frame} {v : VarId} {id : ObjId}
    {rc : Nat} {p : Int} {c : Option ObjId}
    (hframes : s.frames = fr :: rest)
    (hbind : (v, id) ∈ fr.env)
    (hslot : s.mem[id]? = some (OptSlot.heapLive (rc + 2) p c)) :
    WellFormed (dropHeapSharedStep s v id) := by
  have hlt : id < s.mem.length := lt_length_of_getElem?_some hslot
  have hstep : dropHeapSharedStep s v id =
      { s with
        mem := s.mem.set id (OptSlot.heapLive (rc + 1) p c)
        frames := { fr with env := removeBinding v id fr.env } :: rest } := by
    simp [dropHeapSharedStep, hframes, hslot]
  have hch : ∀ k, countInHeapChildren k (s.mem.set id (OptSlot.heapLive (rc + 1) p c)) =
      countInHeapChildren k s.mem :=
    fun k => countInHeapChildren_set_heapLive_same_child s.mem id (rc + 2) (rc + 1) p p c k hslot
  have hscoped_set : ∀ fs, StackRefScoped s.mem fs →
      StackRefScoped (s.mem.set id (OptSlot.heapLive (rc + 1) p c)) fs := by
    intro fs hsc
    induction fs with
    | nil => trivial
    | cons f1 tl ih =>
        refine ⟨?_, ih hsc.2⟩
        intro w kid hmem
        rcases hsc.1 w kid hmem with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
        · by_cases heq : kid = id
          · subst kid; exact Or.inl ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
          · exact Or.inl ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm heq)]⟩
        · have hne : kid ≠ id := by
            intro heq; subst heq; rw [hslot] at hk; cases hk
          exact Or.inr ⟨f2, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hne)], hact⟩
  rw [hstep]
  constructor
  · simpa [UniqueFrames, hframes, activeFrames] using hwf.uniqueFrames
  · intro k krc kp kc hk
    by_cases heq : k = id
    · subst k
      simp [List.getElem?_set_self hlt] at hk
      rcases hk with ⟨_, _, hceq⟩
      subst hceq
      exact hwf.acyclic id (rc + 2) p kc hslot
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hk
      exact hwf.acyclic k krc kp kc hk
  · refine ⟨?_, ?_, ?_⟩
    · intro k krc kp kc hk
      by_cases heq : k = id
      · subst k
        simp [List.getElem?_set_self hlt] at hk
        rcases hk with ⟨hrc_eq, _, _⟩
        subst hrc_eq
        have horig := (hwf.rcExact.1 id (rc + 2) p c hslot).2
        have hrem := countInEnv_removeBinding_self hbind
        simp only [totalStrongRefs, hframes, countInFrames] at horig
        refine ⟨by omega, ?_⟩
        simp only [totalStrongRefs, countInFrames, hch]
        omega
      · rw [List.getElem?_set_ne (Ne.symm heq)] at hk
        have horig := hwf.rcExact.1 k krc kp kc hk
        have hrem := countInEnv_removeBinding_ne (v := v) (env := fr.env) heq
        have horig_eq := horig.2
        simp only [totalStrongRefs, hframes, countInFrames] at horig_eq
        refine ⟨horig.1, ?_⟩
        simp only [totalStrongRefs, countInFrames, hch, hrem]
        exact horig_eq
    · intro k hk
      have hne : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hne)] at hk
      have hrem := countInEnv_removeBinding_ne (v := v) (env := fr.env) hne
      have horig := hwf.rcExact.2.1 k hk
      simp only [totalStrongRefs, hframes, countInFrames] at horig
      simp only [totalStrongRefs, countInFrames, hch, hrem]
      exact horig
    · intro k hk
      have hne : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hne)] at hk
      have hrem := countInEnv_removeBinding_ne (v := v) (env := fr.env) hne
      have horig := hwf.rcExact.2.2 k hk
      simp only [totalStrongRefs, hframes, countInFrames] at horig
      simp only [totalStrongRefs, countInFrames, hch, hrem]
      exact horig
  · have hne := hwf.noEscape
    have hsc := hne.scopedFrames
    rw [hframes] at hsc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k f kp kc hk
      have hnek : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
      have hact := hne.stackLiveActive k f kp kc hk
      simpa [hframes, activeFrames] using hact
    · intro k krc kp cid hk
      have horig_cid : ∃ crc cp cc, s.mem[cid]? = some (OptSlot.heapLive crc cp cc) := by
        by_cases heq : k = id
        · subst k
          simp [List.getElem?_set_self hlt] at hk
          rcases hk with ⟨_, _, hceq⟩
          subst hceq
          exact hne.noHeapToStack id (rc + 2) p cid hslot
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hk
          exact hne.noHeapToStack k krc kp cid hk
      rcases horig_cid with ⟨crc, cp, cc, hcid⟩
      by_cases hcid_eq : cid = id
      · subst cid
        exact ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
      · exact ⟨crc, cp, cc, by rwa [List.getElem?_set_ne (Ne.symm hcid_eq)]⟩
    · intro k f kp cid hk
      have hnek : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
      rcases hne.noStackToHeap k f kp cid hk with ⟨f', cp, cc, hcid, hout⟩
      have hnecid : cid ≠ id := by
        intro heq; subst heq; rw [hslot] at hcid; cases hcid
      refine ⟨f', cp, cc, by rwa [List.getElem?_set_ne (Ne.symm hnecid)], ?_⟩
      simpa [hframes, activeFrames] using hout
    · intro k hmem
      rcases hne.noGlobalStack k hmem with ⟨krc, kp, kc, hk⟩
      by_cases heq : k = id
      · subst k; exact ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
      · exact ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm heq)]⟩
    · intro k hret
      rcases hne.noReturnStack k hret with ⟨krc, kp, kc, hk⟩
      by_cases heq : k = id
      · subst k; exact ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
      · exact ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm heq)]⟩
    · simp only [StackRefScoped]
      refine ⟨?_, hscoped_set rest hsc.2⟩
      intro w kid hmem
      have hmem' := removeBinding_mem hmem
      rcases hsc.1 w kid hmem' with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
      · by_cases heq : kid = id
        · subst kid; exact Or.inl ⟨rc + 1, p, c, by simp [List.getElem?_set_self hlt]⟩
        · exact Or.inl ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm heq)]⟩
      · have hnek : kid ≠ id := by
          intro heq; subst heq; rw [hslot] at hk; cases hk
        exact Or.inr ⟨f2, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)], hact⟩

/-- Environment update helper for unique Perceus heap drop (`free(x); drop(child)`). -/
def dropUniqueEnv (v vChild : VarId) (id : ObjId) (c : Option ObjId)
    (env : List (VarId × ObjId)) : List (VarId × ObjId) :=
  match c with
  | none => removeBinding v id env
  | some cid => (vChild, cid) :: removeBinding v id env

/-- **Unique Heap `drop` step (`rc = 1`)**:
    Removes the sole binding `(v, id)` from the top frame, frees `id` (`heapFreed`),
    and transfers any owned heap child `c = some cid` to a temporary binding `(vChild, cid)`
    in the top frame (matching Perceus's `free(x); drop(child)` lowering). -/
def dropHeapUniqueStep (s : OptState) (v vChild : VarId) (id : ObjId) : OptState :=
  match s.frames, s.mem[id]? with
  | fr :: rest, some (OptSlot.heapLive 1 _ c) =>
      { s with
        mem := s.mem.set id OptSlot.heapFreed
        frames := { fr with env := dropUniqueEnv v vChild id c fr.env } :: rest }
  | _, _ => s

/-- **Theorem (Unique Heap `drop` Soundness)**:
    Freeing a uniquely owned heap object (`rc = 1`) and transferring its owned child to the
    active frame preserves `WellFormed`, exact refcounts, and memory safety. -/
theorem dropHeapUnique_preserves_wellFormed {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {rest : List Frame} {v vChild : VarId} {id : ObjId}
    {p : Int} {c : Option ObjId}
    (hframes : s.frames = fr :: rest)
    (hbind : (v, id) ∈ fr.env)
    (hslot : s.mem[id]? = some (OptSlot.heapLive 1 p c)) :
    WellFormed (dropHeapUniqueStep s v vChild id) := by
  have hlt : id < s.mem.length := lt_length_of_getElem?_some hslot
  have hstep : dropHeapUniqueStep s v vChild id =
      { s with
        mem := s.mem.set id OptSlot.heapFreed
        frames := { fr with env := dropUniqueEnv v vChild id c fr.env } :: rest } := by
    simp [dropHeapUniqueStep, hframes, hslot]
  have htot1 : totalStrongRefs s id = 1 := (hwf.rcExact.1 id 1 p c hslot).2.symm
  have hrem_id : countInEnv id (removeBinding v id fr.env) + 1 = countInEnv id fr.env :=
    countInEnv_removeBinding_self hbind
  have hzero_others :
      countInEnv id (removeBinding v id fr.env) = 0 ∧
      countInFrames id rest = 0 ∧
      countInList id s.globals = 0 ∧
      countInOption id s.retReg = 0 ∧
      countInHeapChildren id s.mem = 0 := by
    simp only [totalStrongRefs, hframes, countInFrames] at htot1
    omega
  have hc_ne_id : ∀ cid, c = some cid → cid ≠ id := by
    intro cid hceq
    subst hceq
    exact Nat.ne_of_lt (hwf.acyclic id 1 p cid hslot)
  have hno_env1 : ∀ w, (w, id) ∉ removeBinding v id fr.env := by
    intro w hm
    have hpos := countInEnv_pos_of_mem hm
    have h0 := hzero_others.1
    omega
  have hno_rest : ∀ fr' ∈ rest, ∀ w, (w, id) ∉ fr'.env := by
    intro fr' hfr' w hm
    have hpos := countInFrames_pos_of_mem hfr' hm
    have h0 := hzero_others.2.1
    omega
  have hno_glob : id ∉ s.globals := by
    intro hm
    have hpos := countInList_pos_of_mem hm
    have h0 := hzero_others.2.2.1
    omega
  have hno_ret : s.retReg ≠ some id := by
    intro hr
    have h1 : countInOption id s.retReg = 1 := by simp [hr, countInOption]
    have h0 := hzero_others.2.2.2.1
    omega
  have hno_heap_child : ∀ (k : ObjId) krc kp, s.mem[k]? = some (OptSlot.heapLive krc kp (some id)) → False := by
    intro k krc kp hk
    have hge : ∀ (m : OptMem) (idx : ObjId), m[idx]? = some (OptSlot.heapLive krc kp (some id)) →
        1 ≤ countInHeapChildren id m := by
      intro m
      induction m with
      | nil => intro idx h; simp at h
      | cons sl tl ih =>
          intro idx h
          cases idx with
          | zero => simp at h; subst h; simp [countInHeapChildren, countInOption]
          | succ idx' =>
              simp only [List.getElem?_cons_succ] at h
              have hih := ih idx' h
              cases sl <;> simp [countInHeapChildren] <;> omega
    have h1 := hge s.mem k hk
    have h0 := hzero_others.2.2.2.2
    omega
  have henv2_ne : ∀ k, k ≠ id →
      countInEnv k (dropUniqueEnv v vChild id c fr.env) =
        countInEnv k fr.env + countInOption k c := by
    intro k hne
    have hrem_k := countInEnv_removeBinding_ne (v := v) (env := fr.env) hne
    cases c with
    | none => simp [dropUniqueEnv, countInOption, hrem_k]
    | some cid =>
        simp [dropUniqueEnv, countInEnv, countInOption, hrem_k]
        omega
  have htot_ne : ∀ k, k ≠ id →
      totalStrongRefs (dropHeapUniqueStep s v vChild id) k = totalStrongRefs s k := by
    intro k hne
    have hch := countInHeapChildren_set_heapFreed s.mem id 1 p c k hslot
    have henv := henv2_ne k hne
    rw [hstep]
    simp only [totalStrongRefs, hframes, countInFrames, henv]
    omega
  have htot_id : totalStrongRefs (dropHeapUniqueStep s v vChild id) id = 0 := by
    have hch := countInHeapChildren_set_heapFreed s.mem id 1 p c id hslot
    have hc0 : countInOption id c = 0 := by
      cases hc : c with
      | none => rfl
      | some cid =>
          have hne := hc_ne_id cid hc
          simp [countInOption, beq_false_of_ne hne]
    have henv0 : countInEnv id (dropUniqueEnv v vChild id c fr.env) = 0 := by
      cases hc : c with
      | none => exact hzero_others.1
      | some cid =>
          have hne := hc_ne_id cid hc
          simp [dropUniqueEnv, countInEnv, beq_false_of_ne hne, hzero_others.1]
    rw [hstep]
    simp only [totalStrongRefs, countInFrames, henv0, hzero_others.2.1,
               hzero_others.2.2.1, hzero_others.2.2.2.1]
    have hch0 := hzero_others.2.2.2.2
    omega
  have hscoped_rest : ∀ fs, StackRefScoped s.mem fs →
      (∀ fr' ∈ fs, ∀ w, (w, id) ∉ fr'.env) →
      StackRefScoped (s.mem.set id OptSlot.heapFreed) fs := by
    intro fs hsc hno
    induction fs with
    | nil => trivial
    | cons f1 tl ih =>
        refine ⟨?_, ih hsc.2 (fun fr' hfr' => hno fr' (List.mem_cons_of_mem f1 hfr'))⟩
        intro w kid hmem
        have hnek : kid ≠ id := by
          intro heq; subst heq
          exact hno f1 (List.mem_cons_self ..) w hmem
        rcases hsc.1 w kid hmem with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
        · exact Or.inl ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)]⟩
        · exact Or.inr ⟨f2, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)], hact⟩
  rw [hstep]
  constructor
  · simpa [UniqueFrames, hframes, activeFrames] using hwf.uniqueFrames
  · intro k krc kp kc hk
    have hnek : k ≠ id := by
      intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
    rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
    exact hwf.acyclic k krc kp kc hk
  · refine ⟨?_, ?_, ?_⟩
    · intro k krc kp kc hk
      have hnek : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
      have horig := hwf.rcExact.1 k krc kp kc hk
      rw [← hstep, htot_ne k hnek]
      exact horig
    · intro k hk
      by_cases heq : k = id
      · subst k
        rw [← hstep]; exact htot_id
      · rw [List.getElem?_set_ne (Ne.symm heq)] at hk
        rw [← hstep, htot_ne k heq]
        exact hwf.rcExact.2.1 k hk
    · intro k hk
      have hnek : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
      rw [← hstep, htot_ne k hnek]
      exact hwf.rcExact.2.2 k hk
  · have hne := hwf.noEscape
    have hsc := hne.scopedFrames
    rw [hframes] at hsc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k f kp kc hk
      have hnek : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
      have hact := hne.stackLiveActive k f kp kc hk
      simpa [hframes, activeFrames] using hact
    · intro k krc kp cid hk
      have hnek : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
      have hnecid : cid ≠ id := by
        intro heq; subst heq; exact hno_heap_child k krc kp hk
      rcases hne.noHeapToStack k krc kp cid hk with ⟨crc, cp, cc, hcid⟩
      exact ⟨crc, cp, cc, by rwa [List.getElem?_set_ne (Ne.symm hnecid)]⟩
    · intro k f kp cid hk
      have hnek : k ≠ id := by
        intro heq; subst heq; simp [List.getElem?_set_self hlt] at hk
      rw [List.getElem?_set_ne (Ne.symm hnek)] at hk
      rcases hne.noStackToHeap k f kp cid hk with ⟨f', cp, cc, hcid, hout⟩
      have hnecid : cid ≠ id := by
        intro heq; subst heq; rw [hslot] at hcid; cases hcid
      refine ⟨f', cp, cc, by rwa [List.getElem?_set_ne (Ne.symm hnecid)], ?_⟩
      simpa [hframes, activeFrames] using hout
    · intro k hmem
      have hnek : k ≠ id := fun heq => hno_glob (heq ▸ hmem)
      rcases hne.noGlobalStack k hmem with ⟨krc, kp, kc, hk⟩
      exact ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)]⟩
    · intro k hret
      have hnek : k ≠ id := fun heq => hno_ret (heq ▸ hret)
      rcases hne.noReturnStack k hret with ⟨krc, kp, kc, hk⟩
      exact ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)]⟩
    · simp only [StackRefScoped]
      refine ⟨?_, hscoped_rest rest hsc.2 hno_rest⟩
      intro w kid hmem
      cases hc : c with
      | none =>
          simp only [dropUniqueEnv, hc] at hmem
          have hnek : kid ≠ id := fun heq => hno_env1 w (heq ▸ hmem)
          rcases hsc.1 w kid (removeBinding_mem hmem) with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
          · exact Or.inl ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)]⟩
          · exact Or.inr ⟨f2, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)], hact⟩
      | some cid =>
          simp only [dropUniqueEnv, hc] at hmem
          cases hmem with
          | head =>
              have hnecid := hc_ne_id kid hc
              have hslot' : s.mem[id]? = some (OptSlot.heapLive 1 p (some kid)) := by rwa [hc] at hslot
              rcases hne.noHeapToStack id 1 p kid hslot' with ⟨crc, cp, cc, hcid⟩
              exact Or.inl ⟨crc, cp, cc, by rwa [List.getElem?_set_ne (Ne.symm hnecid)]⟩
          | tail _ htl =>
              have hnek : kid ≠ id := fun heq => hno_env1 w (heq ▸ htl)
              rcases hsc.1 w kid (removeBinding_mem htl) with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
              · exact Or.inl ⟨krc, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)]⟩
              · exact Or.inr ⟨f2, kp, kc, by rwa [List.getElem?_set_ne (Ne.symm hnek)], hact⟩

/-- **Header-free stack-local allocation step**:
    Allocates a fresh `OptSlot.stackLive fr.fid payload child` at `id = s.mem.length`
    with NO reference-count header, binding `v ↦ id` in the top frame `fr`. -/
def allocLocalStep (s : OptState) (v : VarId) (payload : Int) (child : Option ObjId) : OptState :=
  match s.frames with
  | [] => s
  | fr :: rest =>
      let newId := s.mem.length
      { s with
        mem := s.mem ++ [OptSlot.stackLive fr.fid payload child]
        frames := { fr with env := (v, newId) :: fr.env } :: rest }

/-- **Theorem (Header-Free Stack-Local Allocation Soundness)**:
    Allocating a non-escaping stack-local object (with `child = none` or `child = some cid`
    pointing to an existing live stack-local object in an active frame) preserves `WellFormed`. -/
theorem allocLocal_preserves_wellFormed {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {rest : List Frame} {v : VarId} {payload : Int} {child : Option ObjId}
    (hframes : s.frames = fr :: rest)
    (hchild : ∀ cid, child = some cid →
      ∃ f' cp cc, s.mem[cid]? = some (OptSlot.stackLive f' cp cc)) :
    WellFormed (allocLocalStep s v payload child) := by
  let newId : Nat := s.mem.length
  have hstep : allocLocalStep s v payload child =
      { s with
        mem := s.mem ++ [OptSlot.stackLive fr.fid payload child]
        frames := { fr with env := (v, newId) :: fr.env } :: rest } := by
    simp [allocLocalStep, hframes, newId]
  have hget_lt : ∀ k, k < newId →
      (s.mem ++ [OptSlot.stackLive fr.fid payload child])[k]? = s.mem[k]? := fun k hk =>
    List.getElem?_append_left hk
  have hget_eq : (s.mem ++ [OptSlot.stackLive fr.fid payload child])[newId]? =
      some (OptSlot.stackLive fr.fid payload child) := by
    simp [newId]
  have hch : ∀ k, countInHeapChildren k (s.mem ++ [OptSlot.stackLive fr.fid payload child]) =
      countInHeapChildren k s.mem := by
    intro k
    rw [countInHeapChildren_append]
    simp [countInHeapChildren]
  have hscoped_app : ∀ fs, StackRefScoped s.mem fs →
      StackRefScoped (s.mem ++ [OptSlot.stackLive fr.fid payload child]) fs := by
    intro fs hsc
    induction fs with
    | nil => trivial
    | cons f1 tl ih =>
        refine ⟨?_, ih hsc.2⟩
        intro w kid hmem
        rcases hsc.1 w kid hmem with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
        · have hlt : kid < newId := lt_length_of_getElem?_some hk
          exact Or.inl ⟨krc, kp, kc, by rw [hget_lt kid hlt]; exact hk⟩
        · have hlt : kid < newId := lt_length_of_getElem?_some hk
          exact Or.inr ⟨f2, kp, kc, by rw [hget_lt kid hlt]; exact hk, hact⟩
  rw [hstep]
  constructor
  · simpa [UniqueFrames, hframes, activeFrames] using hwf.uniqueFrames
  · intro k krc kp kc hk
    by_cases hlt : k < newId
    · rw [hget_lt k hlt] at hk
      exact hwf.acyclic k krc kp kc hk
    · by_cases heq : k = newId
      · subst heq; rw [hget_eq] at hk; cases hk
      · have hge : (s.mem ++ [OptSlot.stackLive fr.fid payload child]).length ≤ k := by
          have hle : newId ≤ k := Nat.le_of_not_lt hlt
          have hgt : newId < k := Nat.lt_of_le_of_ne hle (Ne.symm heq)
          simpa [newId] using Nat.succ_le_of_lt hgt
        rw [List.getElem?_eq_none hge] at hk; cases hk
  · refine ⟨?_, ?_, ?_⟩
    · intro k krc kp kc hk
      have hlt : k < newId := by
        have hlt1 : k < (s.mem ++ [OptSlot.stackLive fr.fid payload child]).length :=
          lt_length_of_getElem?_some hk
        simp only [List.length_append, List.length_singleton] at hlt1
        by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk; cases hk
        · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt1) heq
      rw [hget_lt k hlt] at hk
      have hne : newId ≠ k := Nat.ne_of_gt hlt
      have horig := hwf.rcExact.1 k krc kp kc hk
      have horig_eq := horig.2
      simp only [totalStrongRefs, hframes, countInFrames] at horig_eq
      refine ⟨horig.1, ?_⟩
      simp [totalStrongRefs, countInFrames, countInEnv, beq_false_of_ne hne, hch, horig_eq]
    · intro k hk
      have hlt : k < newId := by
        have hlt1 : k < (s.mem ++ [OptSlot.stackLive fr.fid payload child]).length :=
          lt_length_of_getElem?_some hk
        simp only [List.length_append, List.length_singleton] at hlt1
        by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk; cases hk
        · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt1) heq
      rw [hget_lt k hlt] at hk
      have hne : newId ≠ k := Nat.ne_of_gt hlt
      have horig := hwf.rcExact.2.1 k hk
      simp only [totalStrongRefs, hframes, countInFrames] at horig
      simp [totalStrongRefs, countInFrames, countInEnv, beq_false_of_ne hne, hch, horig]
    · intro k hk
      have hgt : newId < k := by
        have hge : s.mem.length + 1 ≤ k := by
          match Nat.lt_or_ge k (s.mem.length + 1) with
          | Or.inl hlt1 =>
              have hlt' : k < (s.mem ++ [OptSlot.stackLive fr.fid payload child]).length := by simp; omega
              rw [List.getElem?_eq_getElem hlt'] at hk; cases hk
          | Or.inr hge => exact hge
        omega
      have hnone : s.mem[k]? = none := List.getElem?_eq_none (by omega)
      have hne : newId ≠ k := Nat.ne_of_lt hgt
      have horig := hwf.rcExact.2.2 k hnone
      simp only [totalStrongRefs, hframes, countInFrames] at horig
      simp [totalStrongRefs, countInFrames, countInEnv, beq_false_of_ne hne, hch, horig]
  · have hne := hwf.noEscape
    have hsc := hne.scopedFrames
    rw [hframes] at hsc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k f kp kc hk
      by_cases hlt : k < newId
      · rw [hget_lt k hlt] at hk
        have hact := hne.stackLiveActive k f kp kc hk
        simpa [hframes, activeFrames] using hact
      · by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk
          cases hk
          exact List.mem_cons_self ..
        · have hge : (s.mem ++ [OptSlot.stackLive fr.fid payload child]).length ≤ k := by
            have hle : newId ≤ k := Nat.le_of_not_lt hlt
            have hgt : newId < k := Nat.lt_of_le_of_ne hle (Ne.symm heq)
            simpa [newId] using Nat.succ_le_of_lt hgt
          rw [List.getElem?_eq_none hge] at hk; cases hk
    · intro k krc kp cid hk
      have hlt : k < newId := by
        have hlt1 : k < (s.mem ++ [OptSlot.stackLive fr.fid payload child]).length :=
          lt_length_of_getElem?_some hk
        simp only [List.length_append, List.length_singleton] at hlt1
        by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk; cases hk
        · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt1) heq
      rw [hget_lt k hlt] at hk
      rcases hne.noHeapToStack k krc kp cid hk with ⟨crc, cp, cc, hcid⟩
      have hltc : cid < newId := lt_length_of_getElem?_some hcid
      exact ⟨crc, cp, cc, by rw [hget_lt cid hltc]; exact hcid⟩
    · intro k f kp cid hk
      by_cases hlt : k < newId
      · rw [hget_lt k hlt] at hk
        rcases hne.noStackToHeap k f kp cid hk with ⟨f', cp, cc, hcid, hout⟩
        have hltc : cid < newId := lt_length_of_getElem?_some hcid
        refine ⟨f', cp, cc, by rw [hget_lt cid hltc]; exact hcid, ?_⟩
        simpa [hframes, activeFrames] using hout
      · by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk
          cases hk
          rcases hchild cid rfl with ⟨f', cp, cc, hcid⟩
          have hltc : cid < newId := lt_length_of_getElem?_some hcid
          have hact := hne.stackLiveActive cid f' cp cc hcid
          rw [hframes, activeFrames] at hact
          have hf'_cases : f' = fr.fid ∨ f' ∈ activeFrames rest := by
            cases hact with
            | head => exact Or.inl rfl
            | tail _ htl => exact Or.inr htl
          exact ⟨f', cp, cc, by rw [hget_lt cid hltc]; exact hcid,
                 Or.inl ⟨rfl, hf'_cases⟩⟩
        · have hge : (s.mem ++ [OptSlot.stackLive fr.fid payload child]).length ≤ k := by
            have hle : newId ≤ k := Nat.le_of_not_lt hlt
            have hgt : newId < k := Nat.lt_of_le_of_ne hle (Ne.symm heq)
            simpa [newId] using Nat.succ_le_of_lt hgt
          rw [List.getElem?_eq_none hge] at hk; cases hk
    · intro k hmem
      rcases hne.noGlobalStack k hmem with ⟨krc, kp, kc, hk⟩
      have hlt : k < newId := lt_length_of_getElem?_some hk
      exact ⟨krc, kp, kc, by rw [hget_lt k hlt]; exact hk⟩
    · intro k hret
      rcases hne.noReturnStack k hret with ⟨krc, kp, kc, hk⟩
      have hlt : k < newId := lt_length_of_getElem?_some hk
      exact ⟨krc, kp, kc, by rw [hget_lt k hlt]; exact hk⟩
    · simp only [StackRefScoped]
      refine ⟨?_, hscoped_app rest hsc.2⟩
      intro w kid hmem
      cases hmem with
      | head =>
          exact Or.inr ⟨fr.fid, payload, child, hget_eq, List.mem_cons_self ..⟩
      | tail _ htl =>
          rcases hsc.1 w kid htl with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
          · have hlt : kid < newId := lt_length_of_getElem?_some hk
            exact Or.inl ⟨krc, kp, kc, by rw [hget_lt kid hlt]; exact hk⟩
          · have hlt : kid < newId := lt_length_of_getElem?_some hk
            exact Or.inr ⟨f2, kp, kc, by rw [hget_lt kid hlt]; exact hk, hact⟩

/-- **Heap allocation step (leaf)**:
    Allocates a fresh `OptSlot.heapLive 1 payload none` at `id = s.mem.length`
    and binds `v ↦ id` in the top frame `fr`. -/
def allocHeapLeafStep (s : OptState) (v : VarId) (payload : Int) : OptState :=
  match s.frames with
  | [] => s
  | fr :: rest =>
      let newId := s.mem.length
      { s with
        mem := s.mem ++ [OptSlot.heapLive 1 payload none]
        frames := { fr with env := (v, newId) :: fr.env } :: rest }

/-- **Theorem (Heap Leaf Allocation Soundness)**:
    Allocating a fresh heap object with `rc = 1` preserves `WellFormed` and `AcyclicMem`. -/
theorem allocHeapLeaf_preserves_wellFormed {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {rest : List Frame} {v : VarId} {payload : Int}
    (hframes : s.frames = fr :: rest) :
    WellFormed (allocHeapLeafStep s v payload) := by
  let newId : Nat := s.mem.length
  have hstep : allocHeapLeafStep s v payload =
      { s with
        mem := s.mem ++ [OptSlot.heapLive 1 payload none]
        frames := { fr with env := (v, newId) :: fr.env } :: rest } := by
    simp [allocHeapLeafStep, hframes, newId]
  have hget_lt : ∀ k, k < newId →
      (s.mem ++ [OptSlot.heapLive 1 payload none])[k]? = s.mem[k]? := fun k hk =>
    List.getElem?_append_left hk
  have hget_eq : (s.mem ++ [OptSlot.heapLive 1 payload none])[newId]? =
      some (OptSlot.heapLive 1 payload none) := by
    simp [newId]
  have hch : ∀ k, countInHeapChildren k (s.mem ++ [OptSlot.heapLive 1 payload none]) =
      countInHeapChildren k s.mem := by
    intro k
    rw [countInHeapChildren_append]
    simp [countInHeapChildren, countInOption]
  have hscoped_app : ∀ fs, StackRefScoped s.mem fs →
      StackRefScoped (s.mem ++ [OptSlot.heapLive 1 payload none]) fs := by
    intro fs hsc
    induction fs with
    | nil => trivial
    | cons f1 tl ih =>
        refine ⟨?_, ih hsc.2⟩
        intro w kid hmem
        rcases hsc.1 w kid hmem with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
        · have hlt : kid < newId := lt_length_of_getElem?_some hk
          exact Or.inl ⟨krc, kp, kc, by rw [hget_lt kid hlt]; exact hk⟩
        · have hlt : kid < newId := lt_length_of_getElem?_some hk
          exact Or.inr ⟨f2, kp, kc, by rw [hget_lt kid hlt]; exact hk, hact⟩
  rw [hstep]
  constructor
  · simpa [UniqueFrames, hframes, activeFrames] using hwf.uniqueFrames
  · intro k krc kp kc hk
    by_cases hlt : k < newId
    · rw [hget_lt k hlt] at hk
      exact hwf.acyclic k krc kp kc hk
    · by_cases heq : k = newId
      · subst heq; rw [hget_eq] at hk; cases hk
      · have hge : (s.mem ++ [OptSlot.heapLive 1 payload none]).length ≤ k := by
          have hle : newId ≤ k := Nat.le_of_not_lt hlt
          have hgt : newId < k := Nat.lt_of_le_of_ne hle (Ne.symm heq)
          simpa [newId] using Nat.succ_le_of_lt hgt
        rw [List.getElem?_eq_none hge] at hk; cases hk
  · refine ⟨?_, ?_, ?_⟩
    · intro k krc kp kc hk
      by_cases hlt : k < newId
      · rw [hget_lt k hlt] at hk
        have hne : newId ≠ k := Nat.ne_of_gt hlt
        have horig := hwf.rcExact.1 k krc kp kc hk
        have horig_eq := horig.2
        simp only [totalStrongRefs, hframes, countInFrames] at horig_eq
        refine ⟨horig.1, ?_⟩
        simp [totalStrongRefs, countInFrames, countInEnv, beq_false_of_ne hne, hch, horig_eq]
      · by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk
          cases hk
          have hnone : s.mem[newId]? = none := List.getElem?_eq_none (Nat.le_refl _)
          have horig := hwf.rcExact.2.2 newId hnone
          simp only [totalStrongRefs, hframes, countInFrames] at horig
          refine ⟨by omega, ?_⟩
          simp [totalStrongRefs, countInFrames, countInEnv, hch]
          omega
        · have hge : (s.mem ++ [OptSlot.heapLive 1 payload none]).length ≤ k := by
            have hle : newId ≤ k := Nat.le_of_not_lt hlt
            have hgt : newId < k := Nat.lt_of_le_of_ne hle (Ne.symm heq)
            simpa [newId] using Nat.succ_le_of_lt hgt
          rw [List.getElem?_eq_none hge] at hk; cases hk
    · intro k hk
      have hlt : k < newId := by
        have hlt1 : k < (s.mem ++ [OptSlot.heapLive 1 payload none]).length :=
          lt_length_of_getElem?_some hk
        simp only [List.length_append, List.length_singleton] at hlt1
        by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk; cases hk
        · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt1) heq
      rw [hget_lt k hlt] at hk
      have hne : newId ≠ k := Nat.ne_of_gt hlt
      have horig := hwf.rcExact.2.1 k hk
      simp only [totalStrongRefs, hframes, countInFrames] at horig
      simp [totalStrongRefs, countInFrames, countInEnv, beq_false_of_ne hne, hch, horig]
    · intro k hk
      have hgt : newId < k := by
        have hge : s.mem.length + 1 ≤ k := by
          match Nat.lt_or_ge k (s.mem.length + 1) with
          | Or.inl hlt1 =>
              have hlt' : k < (s.mem ++ [OptSlot.heapLive 1 payload none]).length := by simp; omega
              rw [List.getElem?_eq_getElem hlt'] at hk; cases hk
          | Or.inr hge => exact hge
        omega
      have hnone : s.mem[k]? = none := List.getElem?_eq_none (by omega)
      have hne : newId ≠ k := Nat.ne_of_lt hgt
      have horig := hwf.rcExact.2.2 k hnone
      simp only [totalStrongRefs, hframes, countInFrames] at horig
      simp [totalStrongRefs, countInFrames, countInEnv, beq_false_of_ne hne, hch, horig]
  · have hne := hwf.noEscape
    have hsc := hne.scopedFrames
    rw [hframes] at hsc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k f kp kc hk
      have hlt : k < newId := by
        have hlt1 : k < (s.mem ++ [OptSlot.heapLive 1 payload none]).length :=
          lt_length_of_getElem?_some hk
        simp only [List.length_append, List.length_singleton] at hlt1
        by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk; cases hk
        · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt1) heq
      rw [hget_lt k hlt] at hk
      have hact := hne.stackLiveActive k f kp kc hk
      simpa [hframes, activeFrames] using hact
    · intro k krc kp cid hk
      have hlt : k < newId := by
        have hlt1 : k < (s.mem ++ [OptSlot.heapLive 1 payload none]).length :=
          lt_length_of_getElem?_some hk
        simp only [List.length_append, List.length_singleton] at hlt1
        by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk; cases hk
        · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt1) heq
      rw [hget_lt k hlt] at hk
      rcases hne.noHeapToStack k krc kp cid hk with ⟨crc, cp, cc, hcid⟩
      have hltc : cid < newId := lt_length_of_getElem?_some hcid
      exact ⟨crc, cp, cc, by rw [hget_lt cid hltc]; exact hcid⟩
    · intro k f kp cid hk
      have hlt : k < newId := by
        have hlt1 : k < (s.mem ++ [OptSlot.heapLive 1 payload none]).length :=
          lt_length_of_getElem?_some hk
        simp only [List.length_append, List.length_singleton] at hlt1
        by_cases heq : k = newId
        · subst heq; rw [hget_eq] at hk; cases hk
        · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt1) heq
      rw [hget_lt k hlt] at hk
      rcases hne.noStackToHeap k f kp cid hk with ⟨f', cp, cc, hcid, hout⟩
      have hltc : cid < newId := lt_length_of_getElem?_some hcid
      refine ⟨f', cp, cc, by rw [hget_lt cid hltc]; exact hcid, ?_⟩
      simpa [hframes, activeFrames] using hout
    · intro k hmem
      rcases hne.noGlobalStack k hmem with ⟨krc, kp, kc, hk⟩
      have hlt : k < newId := lt_length_of_getElem?_some hk
      exact ⟨krc, kp, kc, by rw [hget_lt k hlt]; exact hk⟩
    · intro k hret
      rcases hne.noReturnStack k hret with ⟨krc, kp, kc, hk⟩
      have hlt : k < newId := lt_length_of_getElem?_some hk
      exact ⟨krc, kp, kc, by rw [hget_lt k hlt]; exact hk⟩
    · simp only [StackRefScoped]
      refine ⟨?_, hscoped_app rest hsc.2⟩
      intro w kid hmem
      cases hmem with
      | head =>
          exact Or.inl ⟨1, payload, none, hget_eq⟩
      | tail _ htl =>
          rcases hsc.1 w kid htl with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
          · have hlt : kid < newId := lt_length_of_getElem?_some hk
            exact Or.inl ⟨krc, kp, kc, by rw [hget_lt kid hlt]; exact hk⟩
          · have hlt : kid < newId := lt_length_of_getElem?_some hk
            exact Or.inr ⟨f2, kp, kc, by rw [hget_lt kid hlt]; exact hk, hact⟩

/-! ## Part 8: Call-Frame Push & Bulk Stack-Local Reclamation on Frame Exit -/

/-- Enter a fresh call frame `fid` with an empty local environment. -/
def enterFrameStep (s : OptState) (fid : FrameId) : OptState :=
  { s with frames := { fid := fid, env := [] } :: s.frames }

/-- **Theorem (Frame Entry Soundness)**:
    Pushing a fresh frame `fid ∉ activeFrames s.frames` preserves `WellFormed`. -/
theorem enterFrame_preserves_wellFormed {s : OptState} (hwf : WellFormed s)
    {fid : FrameId} (hfresh : fid ∉ activeFrames s.frames) :
    WellFormed (enterFrameStep s fid) := by
  have hrefs : ∀ k, totalStrongRefs (enterFrameStep s fid) k = totalStrongRefs s k := by
    intro k
    simp [enterFrameStep, totalStrongRefs, countInFrames, countInEnv]
  constructor
  · exact List.nodup_cons.mpr ⟨hfresh, hwf.uniqueFrames⟩
  · exact hwf.acyclic
  · refine ⟨?_, ?_, ?_⟩
    · intro k rc p c hk; rw [hrefs k]; exact hwf.rcExact.1 k rc p c hk
    · intro k hk; rw [hrefs k]; exact hwf.rcExact.2.1 k hk
    · intro k hk; rw [hrefs k]; exact hwf.rcExact.2.2 k hk
  · refine ⟨?_, hwf.noEscape.noHeapToStack, ?_,
            hwf.noEscape.noGlobalStack, hwf.noEscape.noReturnStack, ?_⟩
    · intro k f p c hk
      exact List.mem_cons_of_mem fid (hwf.noEscape.stackLiveActive k f p c hk)
    · intro k f p cid hk
      rcases hwf.noEscape.noStackToHeap k f p cid hk with ⟨f', cp, cc, hcid, hout⟩
      exact ⟨f', cp, cc, hcid, frameOutlives_cons_fresh hfresh hout⟩
    · refine ⟨?_, hwf.noEscape.scopedFrames⟩
      intro v id hmem; cases hmem

/-- Exit the top call frame `fr` and bulk-reclaim all stack-local objects owned by `fr.fid`.
    All heap bindings in `fr.env` must have been dropped; any number of stack-local
    bindings may remain un-dropped and are reclaimed en masse in O(1) by popping the frame. -/
def exitFrameStep (s : OptState) : OptState :=
  match s.frames with
  | [] => s
  | fr :: rest =>
      { s with
        mem := reclaimFrameMem fr.fid s.mem
        frames := rest }

/-- Predicate: a frame's environment holds no live heap bindings (all heap locals dropped;
    any remaining bindings are stack-local and require zero RC drops). -/
def NoHeapBindings (m : OptMem) (env : List (VarId × ObjId)) : Prop :=
  ∀ v id, (v, id) ∈ env → ∀ rc p c, m[id]? ≠ some (OptSlot.heapLive rc p c)

/-- **Theorem (Frame Exit & Bulk Stack-Local Reclamation Soundness)**:
    Popping the active frame `fr` (once its heap locals are dropped, even if arbitrary
    stack-local bindings remain un-dropped) and bulk-reclaiming `fr.fid` via
    `reclaimFrameMem fr.fid` preserves `WellFormed`, frees all `fr.fid` stack locals,
    and leaves zero dangling references in caller frames, globals, return register, or heap. -/
theorem exitFrame_preserves_wellFormed {s : OptState} (hwf : WellFormed s)
    {fr : Frame} {rest : List Frame}
    (hframes : s.frames = fr :: rest)
    (hnoHeap : NoHeapBindings s.mem fr.env) :
    WellFormed (exitFrameStep s) := by
  have huf := hwf.uniqueFrames
  rw [UniqueFrames, hframes, activeFrames] at huf
  have hnot_in_rest : fr.fid ∉ activeFrames rest := (List.nodup_cons.mp huf).1
  have hnodup_rest : UniqueFrames rest := (List.nodup_cons.mp huf).2
  have hstep : exitFrameStep s = { s with mem := reclaimFrameMem fr.fid s.mem, frames := rest } := by
    simp [exitFrameStep, hframes]
  have henv_zero_heap : ∀ k, (∀ f p c, s.mem[k]? ≠ some (OptSlot.stackLive f p c)) →
      (∀ f, s.mem[k]? ≠ some (OptSlot.stackDead f)) →
      countInEnv k fr.env = 0 := by
    intro k hnsl hnsd
    have hnotmem : ∀ v, (v, k) ∉ fr.env := by
      intro v hm
      have hsc := hwf.noEscape.scopedFrames
      rw [hframes] at hsc
      rcases hsc.1 v k hm with ⟨rc, p, c, hk⟩ | ⟨f, p, c, hk, _⟩
      · exact hnoHeap v k hm rc p c hk
      · exact hnsl f p c hk
    exact countInEnv_eq_zero_of_not_mem hnotmem
  have hch : ∀ k, countInHeapChildren k (reclaimFrameMem fr.fid s.mem) =
      countInHeapChildren k s.mem :=
    fun k => countInHeapChildren_reclaimFrameMem fr.fid k s.mem
  have hscoped_reclaim : ∀ fs, StackRefScoped s.mem fs →
      (∀ f ∈ activeFrames fs, f ≠ fr.fid) →
      StackRefScoped (reclaimFrameMem fr.fid s.mem) fs := by
    intro fs hsc hne_all
    induction fs with
    | nil => trivial
    | cons f1 tl ih =>
        refine ⟨?_, ih hsc.2 (fun f hf => hne_all f (List.mem_cons_of_mem f1.fid hf))⟩
        intro w kid hmem
        rcases hsc.1 w kid hmem with ⟨krc, kp, kc, hk⟩ | ⟨f2, kp, kc, hk, hact⟩
        · exact Or.inl ⟨krc, kp, kc, by simp [reclaimFrameMem_getElem?, hk, reclaimSlot]⟩
        · have hne_f2 : f2 ≠ fr.fid := hne_all f2 hact
          have hbeq : (f2 == fr.fid) = false := beq_false_of_ne hne_f2
          exact Or.inr ⟨f2, kp, kc,
            by simp [reclaimFrameMem_getElem?, hk, reclaimSlot, hbeq], hact⟩
  rw [hstep]
  constructor
  · exact hnodup_rest
  · intro k krc kp kc hk
    rw [reclaimFrameMem_getElem?] at hk
    cases hslot : s.mem[k]? with
    | none => simp [hslot] at hk
    | some sl =>
        rw [hslot] at hk
        cases sl with
        | heapLive rc p c =>
            simp [reclaimSlot] at hk
            rcases hk with ⟨_, _, hceq⟩
            subst hceq
            exact hwf.acyclic k rc p kc hslot
        | heapFreed => simp [reclaimSlot] at hk
        | stackLive owner _ _ =>
            by_cases heq : owner == fr.fid <;> simp [reclaimSlot, heq] at hk
        | stackDead _ => simp [reclaimSlot] at hk
  · refine ⟨?_, ?_, ?_⟩
    · intro k krc kp kc hk
      rw [reclaimFrameMem_getElem?] at hk
      cases hslot : s.mem[k]? with
      | none => simp [hslot] at hk
      | some sl =>
          rw [hslot] at hk
          cases sl with
          | heapLive rc p c =>
              simp [reclaimSlot] at hk
              rcases hk with ⟨h1, h2, h3⟩; subst h1; subst h2; subst h3
              have horig := hwf.rcExact.1 k rc p c hslot
              have hz : countInEnv k fr.env = 0 :=
                henv_zero_heap k
                  (fun _ _ _ h => by rw [hslot] at h; cases h)
                  (fun _ h => by rw [hslot] at h; cases h)
              have horig_eq := horig.2
              simp only [totalStrongRefs, hframes, countInFrames, hz] at horig_eq
              refine ⟨horig.1, ?_⟩
              simp [totalStrongRefs, hch, horig_eq]
          | heapFreed => simp [reclaimSlot] at hk
          | stackLive owner _ _ =>
              by_cases heq : owner == fr.fid <;> simp [reclaimSlot, heq] at hk
          | stackDead _ => simp [reclaimSlot] at hk
    · intro k hk
      rw [reclaimFrameMem_getElem?] at hk
      cases hslot : s.mem[k]? with
      | none => simp [hslot] at hk
      | some sl =>
          rw [hslot] at hk
          cases sl with
          | heapLive _ _ _ => simp [reclaimSlot] at hk
          | heapFreed =>
              have horig := hwf.rcExact.2.1 k hslot
              have hz : countInEnv k fr.env = 0 :=
                henv_zero_heap k
                  (fun _ _ _ h => by rw [hslot] at h; cases h)
                  (fun _ h => by rw [hslot] at h; cases h)
              simp only [totalStrongRefs, hframes, countInFrames, hz] at horig
              simp only [totalStrongRefs, hch]
              omega
          | stackLive owner _ _ =>
              by_cases heq : owner == fr.fid <;> simp [reclaimSlot, heq] at hk
          | stackDead _ => simp [reclaimSlot] at hk
    · intro k hk
      rw [reclaimFrameMem_getElem?] at hk
      cases hslot : s.mem[k]? with
      | none =>
          have horig := hwf.rcExact.2.2 k hslot
          have hz : countInEnv k fr.env = 0 :=
            henv_zero_heap k
              (fun _ _ _ h => by rw [hslot] at h; cases h)
              (fun _ h => by rw [hslot] at h; cases h)
          simp only [totalStrongRefs, hframes, countInFrames, hz] at horig
          simp only [totalStrongRefs, hch]
          omega
      | some sl => simp [hslot] at hk
  · have hne := hwf.noEscape
    have hsc := hne.scopedFrames
    rw [hframes] at hsc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k f kp kc hk
      rw [reclaimFrameMem_getElem?] at hk
      cases hslot : s.mem[k]? with
      | none => simp [hslot] at hk
      | some sl =>
          rw [hslot] at hk
          cases sl with
          | heapLive _ _ _ => simp [reclaimSlot] at hk
          | heapFreed => simp [reclaimSlot] at hk
          | stackLive owner p c =>
              by_cases heq : owner == fr.fid
              · simp [reclaimSlot, heq] at hk
              · simp [reclaimSlot, heq] at hk
                rcases hk with ⟨hf, _, _⟩; subst f
                have hact := hne.stackLiveActive k owner p c hslot
                rw [hframes] at hact
                cases hact with
                | head => exact absurd (beq_self_eq_true fr.fid) heq
                | tail _ htl => exact htl
          | stackDead _ => simp [reclaimSlot] at hk
    · intro k krc kp cid hk
      rw [reclaimFrameMem_getElem?] at hk
      cases hslot : s.mem[k]? with
      | none => simp [hslot] at hk
      | some sl =>
          rw [hslot] at hk
          cases sl with
          | heapLive rc p c =>
              simp [reclaimSlot] at hk
              rcases hk with ⟨_, _, hceq⟩; subst hceq
              rcases hne.noHeapToStack k rc p cid hslot with ⟨crc, cp, cc, hcid⟩
              exact ⟨crc, cp, cc, by simp [reclaimFrameMem_getElem?, hcid, reclaimSlot]⟩
          | heapFreed => simp [reclaimSlot] at hk
          | stackLive owner _ _ =>
              by_cases heq : owner == fr.fid <;> simp [reclaimSlot, heq] at hk
          | stackDead _ => simp [reclaimSlot] at hk
    · intro k f kp cid hk
      rw [reclaimFrameMem_getElem?] at hk
      cases hslot : s.mem[k]? with
      | none => simp [hslot] at hk
      | some sl =>
          rw [hslot] at hk
          cases sl with
          | heapLive _ _ _ => simp [reclaimSlot] at hk
          | heapFreed => simp [reclaimSlot] at hk
          | stackLive owner p c =>
              by_cases heq : owner == fr.fid
              · simp [reclaimSlot, heq] at hk
              · simp [reclaimSlot, heq] at hk
                rcases hk with ⟨hf, _, hceq⟩; subst hf; subst hceq
                rcases hne.noStackToHeap k owner p cid hslot with ⟨f', cp, cc, hcid, hout⟩
                have hne_owner : owner ≠ fr.fid := fun h => heq (by subst h; simp)
                rw [hframes, activeFrames] at hout
                have hout_rest : frameOutlives (activeFrames rest) f' owner :=
                  frameOutlives_pop hout hne_owner
                have hf'_mem : f' ∈ activeFrames rest := frameOutlives_mem_outer hout_rest
                have hne_f' : f' ≠ fr.fid := fun h => hnot_in_rest (h ▸ hf'_mem)
                have hbeq_f' : (f' == fr.fid) = false := beq_false_of_ne hne_f'
                exact ⟨f', cp, cc,
                  by simp [reclaimFrameMem_getElem?, hcid, reclaimSlot, hbeq_f'],
                  hout_rest⟩
          | stackDead _ => simp [reclaimSlot] at hk
    · intro k hmem
      rcases hne.noGlobalStack k hmem with ⟨krc, kp, kc, hk⟩
      exact ⟨krc, kp, kc, by simp [reclaimFrameMem_getElem?, hk, reclaimSlot]⟩
    · intro k hret
      rcases hne.noReturnStack k hret with ⟨krc, kp, kc, hk⟩
      exact ⟨krc, kp, kc, by simp [reclaimFrameMem_getElem?, hk, reclaimSlot]⟩
    · exact hscoped_reclaim rest hsc.2 (fun f hf heq => hnot_in_rest (heq ▸ hf))

/-! ## Part 9: Exact Zero-Leak Termination (`live_objects == 0`) -/

/-- Downward induction helper on DAG allocation order:
    when all root sets are empty (`frames = []`, `globals = []`, `retReg = none`),
    no heap object at any index `id` with `s.mem.length ≤ id + n` can remain live. -/
private theorem no_heapLive_tail_of_empty_roots {s : OptState}
    (hwf : WellFormed s)
    (hframes : s.frames = [])
    (hglobals : s.globals = [])
    (hret : s.retReg = none) :
    ∀ n id, s.mem.length ≤ id + n → ¬ isHeapLive s.mem id := by
  intro n
  induction n with
  | zero =>
      intro id hle ⟨rc, p, c, hslot⟩
      have hnone : s.mem[id]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hslot
      cases hslot
  | succ n ih =>
      intro id hle ⟨rc, p, c, hslot⟩
      have ⟨hpos, hrc_eq⟩ := hwf.rcExact.1 id rc p c hslot
      have hch_zero : countInHeapChildren id s.mem = 0 := by
        apply countInHeapChildren_eq_zero_of_forall_ne
        intro j jrc jp jc hj hceq
        subst jc
        have hlt : id < j := hwf.acyclic j jrc jp id hj
        have hle_j : s.mem.length ≤ j + n := by omega
        exact ih j hle_j ⟨jrc, jp, some id, hj⟩
      simp only [totalStrongRefs, hframes, hglobals, hret,
                 countInFrames, countInList, countInOption, hch_zero] at hrc_eq
      omega

/-- **Theorem (Zero Heap Leaks at Termination)**:
    When all call frames have exited and all global/return roots are empty,
    every heap-allocated object has been freed (`liveHeapCount s.mem = 0`). -/
theorem acyclic_no_live_heap_when_roots_empty {s : OptState}
    (hwf : WellFormed s)
    (hframes : s.frames = [])
    (hglobals : s.globals = [])
    (hret : s.retReg = none) :
    liveHeapCount s.mem = 0 := by
  apply liveHeapCount_eq_zero_of_no_heapLive
  intro id
  exact no_heapLive_tail_of_empty_roots hwf hframes hglobals hret s.mem.length id (by omega)

/-- **Theorem (Zero Stack-Local Leaks at Termination)**:
    When all call frames have exited (`s.frames = []`), zero stack-local objects remain live. -/
theorem no_live_stack_when_frames_empty {s : OptState}
    (hwf : WellFormed s)
    (hframes : s.frames = []) :
    liveStackCount s.mem = 0 := by
  apply liveStackCount_eq_zero_of_no_stackLive
  intro id f p c hslot
  have hact := hwf.noEscape.stackLiveActive id f p c hslot
  rw [hframes, activeFrames] at hact
  cases hact

/-- **Main Theorem (Exact Zero-Leak Termination — `live_objects == 0`)**:
    For any well-formed execution of the Perceus stack-local machine (with arbitrary
    elided `dup`/`drop` on non-escaping frame-local values), upon clean top-level termination
    (`frames = []`, `globals = []`, `retReg = none`), the total number of live objects
    across both the RC heap and stack frames is **identically zero** (`liveObjects s = 0`). -/
theorem zero_leak_termination {s : OptState}
    (hwf : WellFormed s)
    (hframes : s.frames = [])
    (hglobals : s.globals = [])
    (hret : s.retReg = none) :
    liveObjects s = 0 := by
  unfold liveObjects
  rw [acyclic_no_live_heap_when_roots_empty hwf hframes hglobals hret,
      no_live_stack_when_frames_empty hwf hframes]

/-! ## Part 10: Lock-Step Simulation Between Baseline Perceus and Stack-Local Machine -/

/-- Read the integer payload of a slot in the baseline pure-Perceus heap. -/
def readSlotBase (h : BaseMem) (id : ObjId) : Option Int :=
  match h[id]? with
  | some (BaseSlot.live _ p _) => some p
  | _ => none

/-- Read variable `v` from the top active frame of `BaseState`. -/
def readVarBase (b : BaseState) (v : VarId) : Option Int :=
  match b.frames with
  | [] => none
  | fr :: _ =>
      match lookupEnv v fr.env with
      | none => none
      | some id => readSlotBase b.heap id

/-- Pointwise slot simulation between baseline pure-Perceus (`BaseSlot`) and
    optimized stack-local Perceus (`OptSlot`):
    - Heap slots match identically (`rc`, `payload`, `child`, and freed status).
    - Live stack-local slots simulate live baseline heap slots with the **exact same
      `payload` and `child`** (for some positive baseline `rc > 0`).
    - Reclaimed stack-local slots (`stackDead`) simulate `BaseSlot.freed`. -/
def SlotSim : BaseSlot → OptSlot → Prop
  | BaseSlot.live brc bp bc, OptSlot.heapLive orc op oc =>
      brc = orc ∧ bp = op ∧ bc = oc
  | BaseSlot.freed, OptSlot.heapFreed => True
  | BaseSlot.live brc bp bc, OptSlot.stackLive _ op oc =>
      brc > 0 ∧ bp = op ∧ bc = oc
  | BaseSlot.freed, OptSlot.stackDead _ => True
  | _, _ => False

/-- Whole-state lock-step simulation relation `Sim b o`. -/
structure Sim (b : BaseState) (o : OptState) : Prop where
  sameLen     : b.heap.length = o.mem.length
  sameFrames  : b.frames = o.frames
  sameGlobals : b.globals = o.globals
  sameRet     : b.retReg = o.retReg
  slotSim     : ∀ (id : ObjId) bs os, b.heap[id]? = some bs → o.mem[id]? = some os → SlotSim bs os

/-- **Theorem (Observational Equivalence of Reads)**:
    Under `Sim b o`, reading any variable `v` in the active frame returns the
    **exact same `Option Int` payload** in the baseline Perceus machine and the
    optimized stack-local machine. -/
theorem sim_readVar_eq {b : BaseState} {o : OptState} (hsim : Sim b o) (v : VarId) :
    readVarBase b v = readVarOpt o v := by
  unfold readVarBase readVarOpt
  rw [hsim.sameFrames]
  cases o.frames with
  | nil => rfl
  | cons fr rest =>
      simp only []
      cases hlook : lookupEnv v fr.env with
      | none => rfl
      | some id =>
          simp only [readSlotBase, readSlotOpt]
          have hlen := hsim.sameLen
          cases hb : b.heap[id]? with
          | none =>
              have hge : b.heap.length ≤ id := by
                match Nat.lt_or_ge id b.heap.length with
                | Or.inl hlt' => rw [List.getElem?_eq_getElem hlt'] at hb; cases hb
                | Or.inr hge => exact hge
              have ho : o.mem[id]? = none := List.getElem?_eq_none (by omega)
              rw [ho]
          | some bs =>
              have hlt : id < b.heap.length := lt_length_of_getElem?_some hb
              have hlt_o : id < o.mem.length := hlen ▸ hlt
              cases ho : o.mem[id]? with
              | none =>
                  rw [List.getElem?_eq_getElem hlt_o] at ho
                  cases ho
              | some os =>
                  have hs := hsim.slotSim id bs os hb ho
                  cases bs <;> cases os <;> simp [SlotSim] at hs
                  · exact congrArg some hs.2.1
                  · exact congrArg some hs.2.1
                  · rfl
                  · rfl

/-- Baseline pure-Perceus `dup` on a heap slot (increments `rc` by 1 and adds alias `v'`). -/
def dupBaseStep (b : BaseState) (v' : VarId) (id : ObjId) : BaseState :=
  match b.frames, b.heap[id]? with
  | fr :: rest, some (BaseSlot.live rc p c) =>
      { b with
        heap := b.heap.set id (BaseSlot.live (rc + 1) p c)
        frames := { fr with env := (v', id) :: fr.env } :: rest }
  | _, _ => b

/-- **Theorem (Elided Stack-Local `dup` Simulates Baseline Heap `dup`)**:
    When `id` is stack-local in `o`, eliding `dup` (`dupLocalStep`, 0 RC ops) preserves
    `Sim` against the baseline machine's heap `dupBaseStep` (1 RC increment). -/
theorem sim_dupLocal_step {b : BaseState} {o : OptState} (hsim : Sim b o)
    {fr : Frame} {rest : List Frame} {v' : VarId} {id : ObjId}
    {owner : FrameId} {brc : Nat} {p : Int} {c : Option ObjId}
    (hframes : o.frames = fr :: rest)
    (hlocal : o.mem[id]? = some (OptSlot.stackLive owner p c))
    (hbase : b.heap[id]? = some (BaseSlot.live brc p c)) :
    Sim (dupBaseStep b v' id) (dupLocalStep o v' id) := by
  have hbframes : b.frames = fr :: rest := by rw [hsim.sameFrames, hframes]
  have hlt : id < b.heap.length := lt_length_of_getElem?_some hbase
  have hbstep : dupBaseStep b v' id =
      { b with
        heap := b.heap.set id (BaseSlot.live (brc + 1) p c)
        frames := { fr with env := (v', id) :: fr.env } :: rest } := by
    simp [dupBaseStep, hbframes, hbase]
  have hostep : dupLocalStep o v' id =
      { o with frames := { fr with env := (v', id) :: fr.env } :: rest } := by
    simp [dupLocalStep, hframes]
  rw [hbstep, hostep]
  refine ⟨by simp [hsim.sameLen], rfl, hsim.sameGlobals, hsim.sameRet, ?_⟩
  intro k bs os hbs hos
  by_cases heq : k = id
  · subst k
    simp [List.getElem?_set_self hlt] at hbs
    rw [hlocal] at hos
    cases hbs; cases hos
    exact ⟨by omega, rfl, rfl⟩
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hbs
    exact hsim.slotSim k bs os hbs hos

/-- Baseline pure-Perceus shared `drop` (`rc ≥ 2`, decrements `rc` by 1). -/
def dropBaseSharedStep (b : BaseState) (v : VarId) (id : ObjId) : BaseState :=
  match b.frames, b.heap[id]? with
  | fr :: rest, some (BaseSlot.live (rc + 2) p c) =>
      { b with
        heap := b.heap.set id (BaseSlot.live (rc + 1) p c)
        frames := { fr with env := removeBinding v id fr.env } :: rest }
  | _, _ => b

/-- **Theorem (Elided Stack-Local `drop` Simulates Baseline Shared `drop`)**:
    When `id` is stack-local in `o` and still live in `b` (`rc ≥ 2`), eliding `drop`
    (`dropLocalStep`, 0 RC ops) preserves `Sim` against `dropBaseSharedStep`. -/
theorem sim_dropLocal_live_step {b : BaseState} {o : OptState} (hsim : Sim b o)
    {fr : Frame} {rest : List Frame} {v : VarId} {id : ObjId}
    {owner : FrameId} {brc : Nat} {p : Int} {c : Option ObjId}
    (hframes : o.frames = fr :: rest)
    (hlocal : o.mem[id]? = some (OptSlot.stackLive owner p c))
    (hbase : b.heap[id]? = some (BaseSlot.live (brc + 2) p c)) :
    Sim (dropBaseSharedStep b v id) (dropLocalStep o v id) := by
  have hbframes : b.frames = fr :: rest := by rw [hsim.sameFrames, hframes]
  have hlt : id < b.heap.length := lt_length_of_getElem?_some hbase
  have hbstep : dropBaseSharedStep b v id =
      { b with
        heap := b.heap.set id (BaseSlot.live (brc + 1) p c)
        frames := { fr with env := removeBinding v id fr.env } :: rest } := by
    simp [dropBaseSharedStep, hbframes, hbase]
  have hostep : dropLocalStep o v id =
      { o with frames := { fr with env := removeBinding v id fr.env } :: rest } := by
    simp [dropLocalStep, hframes]
  rw [hbstep, hostep]
  refine ⟨by simp [hsim.sameLen], rfl, hsim.sameGlobals, hsim.sameRet, ?_⟩
  intro k bs os hbs hos
  by_cases heq : k = id
  · subst k
    simp [List.getElem?_set_self hlt] at hbs
    rw [hlocal] at hos
    cases hbs; cases hos
    exact ⟨by omega, rfl, rfl⟩
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hbs
    exact hsim.slotSim k bs os hbs hos

/-- Pointwise baseline bulk-free helper modeling the cumulative effect of dropping every
    frame-local binding owned by `f` upon exiting frame `f`. -/
def freeFrameSlot (f : FrameId) (bs : BaseSlot) (os : OptSlot) : BaseSlot :=
  match os with
  | OptSlot.stackLive owner _ _ => if owner == f then BaseSlot.freed else bs
  | _ => bs

def freeFrameSlotsBase (f : FrameId) : BaseMem → OptMem → BaseMem
  | bs :: brest, os :: orest => freeFrameSlot f bs os :: freeFrameSlotsBase f brest orest
  | _, _ => []

theorem freeFrameSlotsBase_length (f : FrameId) (h : BaseMem) (m : OptMem)
    (hlen : h.length = m.length) :
    (freeFrameSlotsBase f h m).length = m.length := by
  induction h generalizing m with
  | nil =>
      cases m with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons bs brest ih =>
      cases m with
      | nil => simp at hlen
      | cons os orest =>
          simp at hlen
          simp [freeFrameSlotsBase, ih orest hlen]

theorem freeFrameSlotsBase_getElem? (f : FrameId) (h : BaseMem) (m : OptMem) (k : ObjId) :
    (freeFrameSlotsBase f h m)[k]? =
      match h[k]?, m[k]? with
      | some bs, some os => some (freeFrameSlot f bs os)
      | _, _ => none := by
  induction h generalizing m k with
  | nil => simp [freeFrameSlotsBase]
  | cons bs brest ih =>
      cases m with
      | nil => simp [freeFrameSlotsBase]
      | cons os orest =>
          cases k with
          | zero => rfl
          | succ k' => exact ih orest k'

/-- **Theorem (Bulk Stack-Frame Pop Simulates Baseline Frame-Exit Drops)**:
    Popping frame `fr` via `exitFrameStep` in `OptState` preserves `Sim` against
    freeing all `fr.fid`-owned slots in `BaseState`. -/
theorem sim_exitFrame_bulk_reclaim {b : BaseState} {o : OptState} (hsim : Sim b o)
    {fr : Frame} {rest : List Frame}
    (hframes : o.frames = fr :: rest) :
    Sim { b with heap := freeFrameSlotsBase fr.fid b.heap o.mem, frames := rest }
        (exitFrameStep o) := by
  have hostep : exitFrameStep o = { o with mem := reclaimFrameMem fr.fid o.mem, frames := rest } := by
    simp [exitFrameStep, hframes]
  rw [hostep]
  have hlen : (freeFrameSlotsBase fr.fid b.heap o.mem).length = (reclaimFrameMem fr.fid o.mem).length := by
    rw [freeFrameSlotsBase_length fr.fid b.heap o.mem hsim.sameLen, reclaimFrameMem_length]
  refine ⟨hlen, rfl, hsim.sameGlobals, hsim.sameRet, ?_⟩
  intro k bs os hbs hos
  rw [freeFrameSlotsBase_getElem?] at hbs
  rw [reclaimFrameMem_getElem?] at hos
  cases hb0 : b.heap[k]? with
  | none => simp [hb0] at hbs
  | some bs0 =>
      cases ho0 : o.mem[k]? with
      | none => simp [ho0] at hos
      | some os0 =>
          simp [hb0, ho0] at hbs hos
          subst hbs; subst hos
          have h0 := hsim.slotSim k bs0 os0 hb0 ho0
          cases os0 with
          | heapLive _ _ _ => exact h0
          | heapFreed => exact h0
          | stackLive owner p c =>
              cases heq : (owner == fr.fid)
              · simp [freeFrameSlot, reclaimSlot, heq]; exact h0
              · simp [freeFrameSlot, reclaimSlot, heq, SlotSim]
          | stackDead _ => exact h0

/-! ## Part 11: RC Operation Reduction Theorem -/

/-- Dynamic RC event recorded in an execution trace. -/
inductive RcEvent where
  | dupHeap
  | dropHeap
  | dupLocal
  | dropLocal
  deriving DecidableEq, Repr

/-- Number of runtime RC atomic/branch operations executed by the baseline Perceus machine
    (every `dup` and `drop` executes on both heap and frame-local values). -/
def rcOpsBase : List RcEvent → Nat
  | [] => 0
  | _ :: rest => 1 + rcOpsBase rest

/-- Number of runtime RC operations executed by the optimized stack-local machine
    (`dupLocal` and `dropLocal` are elided to `0` runtime operations). -/
def rcOpsOpt : List RcEvent → Nat
  | [] => 0
  | RcEvent.dupHeap :: rest => 1 + rcOpsOpt rest
  | RcEvent.dropHeap :: rest => 1 + rcOpsOpt rest
  | RcEvent.dupLocal :: rest => rcOpsOpt rest
  | RcEvent.dropLocal :: rest => rcOpsOpt rest

/-- **Theorem (Monotone RC Op Reduction)**:
    Stack-local `dup`/`drop` elision never increases the number of runtime RC operations. -/
theorem rcOpsOpt_le_rcOpsBase (trace : List RcEvent) :
    rcOpsOpt trace ≤ rcOpsBase trace := by
  induction trace with
  | nil => exact Nat.le_refl 0
  | cons ev rest ih =>
      cases ev <;> simp [rcOpsOpt, rcOpsBase] <;> omega

/-- **Theorem (Strict RC Op Reduction on Elided Locals)**:
    Whenever a trace contains at least one `dupLocal` or `dropLocal`, the optimized
    stack-local machine executes strictly fewer runtime RC operations than baseline Perceus. -/
theorem rcOpsOpt_lt_rcOpsBase_of_local_op {trace : List RcEvent}
    (h : RcEvent.dupLocal ∈ trace ∨ RcEvent.dropLocal ∈ trace) :
    rcOpsOpt trace < rcOpsBase trace := by
  induction trace with
  | nil =>
      rcases h with h1 | h2
      · cases h1
      · cases h2
  | cons ev rest ih =>
      have hle := rcOpsOpt_le_rcOpsBase rest
      cases ev with
      | dupLocal =>
          simp [rcOpsOpt, rcOpsBase]; omega
      | dropLocal =>
          simp [rcOpsOpt, rcOpsBase]; omega
      | dupHeap =>
          have hrest : RcEvent.dupLocal ∈ rest ∨ RcEvent.dropLocal ∈ rest := by
            rcases h with h1 | h2
            · cases h1 with
              | tail _ ht => exact Or.inl ht
            · cases h2 with
              | tail _ ht => exact Or.inr ht
          have hlt := ih hrest
          simp [rcOpsOpt, rcOpsBase]; omega
      | dropHeap =>
          have hrest : RcEvent.dupLocal ∈ rest ∨ RcEvent.dropLocal ∈ rest := by
            rcases h with h1 | h2
            · cases h1 with
              | tail _ ht => exact Or.inl ht
            · cases h2 with
              | tail _ ht => exact Or.inr ht
          have hlt := ih hrest
          simp [rcOpsOpt, rcOpsBase]; omega

/-! ## Part 12: Necessity Counterexamples (Why Every Non-Escape Guard Is Required) -/

/-- **Counterexample 1 (Returning a Stack-Local Causes Use-After-Free)**:
    If a frame `f = 1` allocates a stack-local object at `id = 0`, places `id = 0` into
    `retReg` (violating `noReturnStack`), and exits frame `1`, then `retReg = some 0`
    points to `stackDead 1` and `readSlotOpt` fails with `none` (use-after-free). -/
theorem counterexample_return_stack_local_uaf :
    let badBefore : OptState :=
      { mem := [OptSlot.stackLive 1 42 none]
        frames := [{ fid := 1, env := [(0, 0)] }]
        globals := []
        retReg := some 0 }
    let badAfter := exitFrameStep badBefore
    badAfter.retReg = some 0 ∧ readSlotOpt badAfter.mem 0 = none := by
  decide

/-- **Counterexample 2 (Storing a Stack-Local in a Heap Object Leaves a Dangling Pointer)**:
    If a heap object at `id = 1` stores a stack-local `id = 0` (owned by frame `1`) in its
    `child` field (violating `noHeapToStack`), then exiting frame `1` leaves live heap
    object `1` pointing to dead stack slot `0` (`readSlotOpt = none`). -/
theorem counterexample_store_local_in_heap_dangling :
    let badBefore : OptState :=
      { mem := [OptSlot.stackLive 1 7 none, OptSlot.heapLive 1 99 (some 0)]
        frames := [{ fid := 1, env := [] }]
        globals := [1]
        retReg := none }
    let badAfter := exitFrameStep badBefore
    badAfter.mem[1]? = some (OptSlot.heapLive 1 99 (some 0)) ∧
      readSlotOpt badAfter.mem 0 = none := by
  decide

/-- **Counterexample 3 (Eliding `drop` on a Heap Object Leaks Memory)**:
    If a frame drops the local binding to a heap-allocated object (`id = 0`, `rc = 1`)
    using `dropLocalStep` instead of `dropHeapUniqueStep` and exits, the terminated state
    has `frames = []`, `globals = []`, `retReg = none`, yet `liveObjects = 1 ≠ 0`. -/
theorem counterexample_elide_heap_drop_leaks :
    let start : OptState :=
      { mem := [OptSlot.heapLive 1 123 none]
        frames := [{ fid := 1, env := [(0, 0)] }]
        globals := []
        retReg := none }
    let afterBadDrop := dropLocalStep start 0 0
    let afterExit := exitFrameStep afterBadDrop
    afterExit.frames = [] ∧ afterExit.globals = [] ∧ afterExit.retReg = none ∧
      liveObjects afterExit = 1 := by
  decide

end ZedVerify.W105PerceusStackLocalSound
