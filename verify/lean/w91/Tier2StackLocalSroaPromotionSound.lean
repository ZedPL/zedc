/-!
# Tier-2 Non-Escaping Small Array/Struct Stack-Frame & `sret` Promotion Soundness

Standalone zero-import Lean 4 formalization proving the soundness of Zed's Tier-2
stack-frame and caller-allocated `sret` promotion for small non-escaping structs and
fixed-size arrays.

Key verified properties:
1. **Local Stack-Frame Promotion Simulation (`stackPromo_alloc_sound`,
   `stackPromo_step_sound`, `stackPromo_execBlock_sound`,
   `stackPromo_return_value_exact`)**: Promoting a small non-escaping heap allocation
   to a fresh current-frame stack slot preserves exact register/field observable
   semantics and `ZeroDanglingRefs`.
2. **Heap-Free Semantics (`stepInstr_nonAllocHeap_preserves_heapAllocs`,
   `execBlock_heapFree_zeroAllocs`)**: Promoted blocks containing no `allocHeap`
   instructions incur strictly zero heap allocations (`heapAllocs` delta = 0).
3. **Caller-Allocated `sret` Promotion Across Call/Return (`sretPromo_init_sound`,
   `sretPromo_step_sound`, `sretPromo_execBlock_sound`,
   `sretPromo_return_pop_zeroDangling_and_caller_read_exact`)**: Promoting a
   return-escaping small aggregate into a caller-owned `sret` slot preserves
   exact observable semantics across callee execution, callee frame pop, and
   subsequent caller field reads, with zero dangling references and zero heap
   allocations.
4. **Negative-Control Counterexamples (`counterexample_escaping_return_dangling`,
   `counterexample_heap_escape_dangling`, `counterexample_oversized_agg_rejected`,
   `counterexample_aliased_reg_breaks_sim`)**: Formal proofs that relaxing any of
   the safety guards (non-escaping return, no stack-to-heap escape, small-aggregate
   size gate, or non-aliasing) breaks `ZeroDanglingRefs` or observable equivalence.
5. **Executable Kernel-Checked Witnesses (`witness_local_struct_stack_promo`,
   `witness_local_array_stack_promo`, `witness_sret_cross_frame_promo`)**:
   Concrete end-to-end execution witnesses verified by `decide`.

Zero-trust compliance: pure core Lean 4 only — zero external imports, zero `sorry`,
zero `admit`, zero `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`.
-/

namespace ZedVerify.Tier2StackLocalSroaPromotionSound

/-! ## Section 1: Core Types, Aggregate Size Gate, and Association-List Algebra -/

abbrev Reg := Nat
abbrev Slot := Nat
abbrev Addr := Nat
abbrev FrameId := Nat
abbrev FieldIdx := Nat

/-- Maximum byte size eligible for Tier-2 stack-frame or `sret` promotion (128 bytes = 16 x 8-byte words). -/
def maxStackPromoBytes : Nat := 128

/-- Small aggregate descriptor: either a struct with `fields` 8-byte fields or a fixed-size array with `len` 8-byte elements. -/
inductive AggKind where
  | structKind (fields : Nat)
  | arrayKind (len : Nat)
  deriving DecidableEq, Repr

/-- Number of scalar slots in an aggregate. -/
def AggKind.arity : AggKind → Nat
  | .structKind n => n
  | .arrayKind n => n

/-- Byte size of an aggregate assuming 8-byte scalar elements/fields. -/
def AggKind.byteSize (k : AggKind) : Nat :=
  k.arity * 8

/-- Tier-2 small-aggregate eligibility gate: non-empty and at most `maxStackPromoBytes` (128 bytes). -/
def isSmallAgg (k : AggKind) : Bool :=
  decide (0 < k.arity ∧ k.byteSize ≤ maxStackPromoBytes)

/-- Runtime values: scalar immediates, heap pointers, or frame-indexed stack pointers. -/
inductive Val where
  | imm (n : Int)
  | heapPtr (addr : Addr)
  | stackPtr (fid : FrameId) (slot : Slot)
  deriving DecidableEq, Repr

/-- Lifetime dominance check: a value `v` may be stored into frame `dstFid` iff
    it is not a `stackPtr` to a younger frame (`vfid > dstFid`). -/
def valDominatesFrame (dstFid : FrameId) : Val → Bool
  | .imm _ => true
  | .heapPtr _ => true
  | .stackPtr vfid _ => decide (vfid ≤ dstFid)

/-- Aggregate object payload stored either on the heap or in a stack-frame slot. -/
structure AggObj where
  kind : AggKind
  fields : List Val
  deriving DecidableEq, Repr

/-- Association-list lookup (head-most binding shadows older bindings). -/
def alistLookup {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k, v) :: rest, target => if k = target then some v else alistLookup rest target

/-- Association-list update (prepends new binding). -/
def alistSet {K V : Type} (xs : List (K × V)) (k : K) (v : V) : List (K × V) :=
  (k, v) :: xs

/-- Indexed list read. -/
def listGet {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet xs n

/-- Indexed list functional update (returns `none` if out of bounds). -/
def listSet {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match listSet xs n v with
      | some xs' => some (x :: xs')
      | none => none

/-- Universal predicate on all values stored in an association list. -/
def AlistValuesProp {K V : Type} (P : V → Prop) : List (K × V) → Prop
  | [] => True
  | (_, v) :: rest => P v ∧ AlistValuesProp P rest

/-- Universal predicate on all elements of a list. -/
def ListProp {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => P x ∧ ListProp P xs

theorem alistLookup_set_same {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) (v : V) :
    alistLookup (alistSet xs k v) k = some v := by
  simp [alistSet, alistLookup]

theorem alistLookup_set_ne {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k1 k2 : K) (v : V) (hne : k1 ≠ k2) :
    alistLookup (alistSet xs k1 v) k2 = alistLookup xs k2 := by
  simp [alistSet, alistLookup, hne]

theorem alistLookup_prop {K V : Type} [DecidableEq K] {P : V → Prop}
    {xs : List (K × V)} {k : K} {v : V}
    (hall : AlistValuesProp P xs) (hlook : alistLookup xs k = some v) :
    P v := by
  induction xs with
  | nil => simp [alistLookup] at hlook
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      rcases hall with ⟨hv', htl⟩
      simp [alistLookup] at hlook
      split at hlook
      · cases hlook
        exact hv'
      · exact ih htl hlook

theorem alistSet_preserves_prop {K V : Type} {P : V → Prop}
    {xs : List (K × V)} {k : K} {v : V}
    (hall : AlistValuesProp P xs) (hv : P v) :
    AlistValuesProp P (alistSet xs k v) :=
  ⟨hv, hall⟩

theorem alistValuesProp_mono {K V : Type} {P Q : V → Prop}
    (himp : ∀ v, P v → Q v) {xs : List (K × V)} (h : AlistValuesProp P xs) :
    AlistValuesProp Q xs := by
  induction xs with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      rcases h with ⟨hv, htl⟩
      exact ⟨himp v hv, ih htl⟩

theorem listGet_prop {α : Type} {P : α → Prop} {xs : List α} {i : Nat} {v : α}
    (hall : ListProp P xs) (hget : listGet xs i = some v) :
    P v := by
  induction xs generalizing i with
  | nil => simp [listGet] at hget
  | cons x tl ih =>
      rcases hall with ⟨hx, htl⟩
      cases i with
      | zero =>
          simp [listGet] at hget
          cases hget
          exact hx
      | succ n =>
          simp [listGet] at hget
          exact ih htl hget

theorem listSet_preserves_prop {α : Type} {P : α → Prop}
    {xs xs' : List α} {i : Nat} {v : α}
    (hall : ListProp P xs) (hv : P v) (hset : listSet xs i v = some xs') :
    ListProp P xs' := by
  induction xs generalizing i xs' with
  | nil => simp [listSet] at hset
  | cons x tl ih =>
      rcases hall with ⟨hx, htl⟩
      cases i with
      | zero =>
          simp [listSet] at hset
          cases hset
          exact ⟨hv, htl⟩
      | succ n =>
          simp [listSet] at hset
          cases hrec : listSet tl n v with
          | none => simp [hrec] at hset
          | some tl' =>
              simp [hrec] at hset
              cases hset
              exact ⟨hx, ih htl hrec⟩

theorem listProp_mono {α : Type} {P Q : α → Prop}
    (himp : ∀ x, P x → Q x) {xs : List α} (h : ListProp P xs) :
    ListProp Q xs := by
  induction xs with
  | nil => trivial
  | cons x tl ih =>
      rcases h with ⟨hx, htl⟩
      exact ⟨himp x hx, ih htl⟩

theorem listProp_map_imm {P : Val → Prop} (himm : ∀ n, P (.imm n)) (xs : List Int) :
    ListProp P (xs.map Val.imm) := by
  induction xs with
  | nil => trivial
  | cons x tl ih => exact ⟨himm x, ih⟩

/-! ## Section 2: Machine State, Call Stack, and Zero-Dangling-References Invariant -/

/-- A single call-stack frame with scalar/pointer registers, local stack-promoted aggregate slots, and optional caller `sret` destination. -/
structure Frame where
  fid : FrameId
  regs : List (Reg × Val)
  slots : List (Slot × AggObj)
  sretDest : Option (FrameId × Slot)
  deriving DecidableEq, Repr

/-- Complete machine state: active call stack (head = current frame), heap store, next fresh heap address, and monotonic heap allocation counter. -/
structure MachineState where
  frames : List Frame
  heap : List (Addr × AggObj)
  nextAddr : Addr
  heapAllocs : Nat
  deriving DecidableEq, Repr

/-- Find an active frame by its unique `FrameId`. -/
def findFrame : List Frame → FrameId → Option Frame
  | [], _ => none
  | f :: rest, target => if f.fid = target then some f else findFrame rest target

/-- Update an aggregate slot in a frame identified by `FrameId`. -/
def updateFrameSlot : List Frame → FrameId → Slot → AggObj → Option (List Frame)
  | [], _, _, _ => none
  | f :: rest, target, slot, obj =>
      if f.fid = target then
        some ({ f with slots := alistSet f.slots slot obj } :: rest)
      else
        match updateFrameSlot rest target slot obj with
        | some rest' => some (f :: rest')
        | none => none

/-- Read an aggregate object from a frame's stack slot. -/
def readFrameSlot (frames : List Frame) (fid : FrameId) (slot : Slot) : Option AggObj :=
  match findFrame frames fid with
  | some f => alistLookup f.slots slot
  | none => none

/-- Pop the top (callee) frame upon function return. -/
def popFrame (st : MachineState) : Option MachineState :=
  match st.frames with
  | [] => none
  | _ :: rest => some { st with frames := rest }

/-- Predicate: `(fid, slot)` resolves to a live stack slot in `frames`. -/
def LiveSlot (frames : List Frame) (fid : FrameId) (slot : Slot) : Prop :=
  ∃ obj, readFrameSlot frames fid slot = some obj

/-- Predicate: `addr` resolves to a live heap object in `heap`. -/
def LiveAddr (heap : List (Addr × AggObj)) (addr : Addr) : Prop :=
  ∃ obj, alistLookup heap addr = some obj

/-- Value safety relative to an owning frame id `ownerFid`:
    - immediates are always safe,
    - heap pointers must resolve to a live heap object,
    - stack pointers must resolve to a live stack slot in an active frame whose `fid ≤ ownerFid`
      (an older caller frame or the current frame itself, never a younger/already-popped callee frame). -/
def ValSafe (frames : List Frame) (heap : List (Addr × AggObj)) (ownerFid : FrameId) : Val → Prop
  | .imm _ => True
  | .heapPtr a => LiveAddr heap a
  | .stackPtr fid slot => fid ≤ ownerFid ∧ LiveSlot frames fid slot

/-- Heap-value safety: heap objects may NEVER store stack pointers (zero stack-to-heap escape). -/
def HeapValSafe (heap : List (Addr × AggObj)) : Val → Prop
  | .imm _ => True
  | .heapPtr a => LiveAddr heap a
  | .stackPtr _ _ => False

/-- All fields of an aggregate satisfy predicate `P`. -/
abbrev AggFieldsProp (P : Val → Prop) (obj : AggObj) : Prop :=
  ListProp P obj.fields

/-- Every heap object contains only immediates or live heap pointers (no dangling heap refs and no stack pointers). -/
abbrev HeapNoDanglingOrStack (heap : List (Addr × AggObj)) : Prop :=
  AlistValuesProp (AggFieldsProp (HeapValSafe heap)) heap

theorem aggFields_get_prop {P : Val → Prop} {obj : AggObj} {i : Nat} {v : Val}
    (h : AggFieldsProp P obj) (hget : listGet obj.fields i = some v) : P v :=
  listGet_prop h hget

theorem aggFields_mono {P Q : Val → Prop} (himp : ∀ x, P x → Q x) {obj : AggObj}
    (h : AggFieldsProp P obj) : AggFieldsProp Q obj :=
  listProp_mono himp h

theorem aggFields_set_prop {P : Val → Prop} {obj : AggObj} {fields' : List Val} {i : Nat} {v : Val}
    (h : AggFieldsProp P obj) (hset : listSet obj.fields i v = some fields') (hv : P v) :
    AggFieldsProp P { obj with fields := fields' } :=
  listSet_preserves_prop h hv hset

/-- Strict descending order of frame IDs along the call stack (head is newest callee, tail contains older callers). -/
def AllFidsLt (bound : FrameId) : List Frame → Prop
  | [] => True
  | f :: rest => f.fid < bound ∧ AllFidsLt bound rest

def FramesOrdered : List Frame → Prop
  | [] => True
  | f :: rest => AllFidsLt f.fid rest ∧ FramesOrdered rest

/-- A frame is safe when all its registers and stack-slot fields satisfy `ValSafe` at `f.fid`,
    and any `sretDest` points strictly to an older caller frame (`dfid < f.fid`). -/
def FrameSafe (frames : List Frame) (heap : List (Addr × AggObj)) (f : Frame) : Prop :=
  AlistValuesProp (ValSafe frames heap f.fid) f.regs ∧
  AlistValuesProp (AggFieldsProp (ValSafe frames heap f.fid)) f.slots ∧
  match f.sretDest with
  | none => True
  | some (dfid, dslot) => dfid < f.fid ∧ LiveSlot frames dfid dslot

def AllFramesSafe (allFrames : List Frame) (heap : List (Addr × AggObj)) : List Frame → Prop
  | [] => True
  | f :: rest => FrameSafe allFrames heap f ∧ AllFramesSafe allFrames heap rest

/-- Master memory-safety invariant: ordered stack frames, no dangling or stack-escaping heap refs, and all frames safe. -/
def ZeroDanglingRefs (st : MachineState) : Prop :=
  FramesOrdered st.frames ∧
  HeapNoDanglingOrStack st.heap ∧
  AllFramesSafe st.frames st.heap st.frames

/-! ### Frame Lookup, Pop-Preservation & Monotonicity Lemmas -/

theorem findFrame_of_lt {top : Frame} {rest : List Frame} {fid : FrameId}
    (hlt : fid < top.fid) :
    findFrame (top :: rest) fid = findFrame rest fid := by
  have hne : top.fid ≠ fid := Nat.ne_of_gt hlt
  simp [findFrame, hne]

theorem readFrameSlot_of_lt {top : Frame} {rest : List Frame} {fid : FrameId} {slot : Slot}
    (hlt : fid < top.fid) :
    readFrameSlot (top :: rest) fid slot = readFrameSlot rest fid slot := by
  simp [readFrameSlot, findFrame_of_lt hlt]

theorem liveSlot_pop_of_lt {top : Frame} {rest : List Frame} {fid : FrameId} {slot : Slot}
    (hlt : fid < top.fid) (hlive : LiveSlot (top :: rest) fid slot) :
    LiveSlot rest fid slot := by
  rcases hlive with ⟨obj, hread⟩
  rw [readFrameSlot_of_lt hlt] at hread
  exact ⟨obj, hread⟩

theorem valSafe_pop_of_lt {top : Frame} {rest : List Frame} {heap : List (Addr × AggObj)}
    {ownerFid : FrameId} {v : Val}
    (hlt : ownerFid < top.fid) (hsafe : ValSafe (top :: rest) heap ownerFid v) :
    ValSafe rest heap ownerFid v := by
  cases v with
  | imm _ => trivial
  | heapPtr a => exact hsafe
  | stackPtr fid slot =>
      rcases hsafe with ⟨hle, hlive⟩
      exact ⟨hle, liveSlot_pop_of_lt (Nat.lt_of_le_of_lt hle hlt) hlive⟩

theorem frameSafe_pop {top : Frame} {rest : List Frame} {heap : List (Addr × AggObj)} {f : Frame}
    (hlt : f.fid < top.fid) (hsafe : FrameSafe (top :: rest) heap f) :
    FrameSafe rest heap f := by
  rcases hsafe with ⟨hregs, hslots, hsret⟩
  refine ⟨?_, ?_, ?_⟩
  · exact alistValuesProp_mono (fun _ hv => valSafe_pop_of_lt hlt hv) hregs
  · exact alistValuesProp_mono (fun _ hobj => listProp_mono (fun _ hv => valSafe_pop_of_lt hlt hv) hobj) hslots
  · cases hsd : f.sretDest with
    | none => trivial
    | some p =>
        rcases p with ⟨dfid, dslot⟩
        simp [hsd] at hsret
        rcases hsret with ⟨hdfid, hlive⟩
        exact ⟨hdfid, liveSlot_pop_of_lt (Nat.lt_trans hdfid hlt) hlive⟩

theorem allFramesSafe_pop {top : Frame} {rest : List Frame} {heap : List (Addr × AggObj)}
    {fs : List Frame}
    (hlt : AllFidsLt top.fid fs) (hsafe : AllFramesSafe (top :: rest) heap fs) :
    AllFramesSafe rest heap fs := by
  induction fs with
  | nil => trivial
  | cons f tl ih =>
      rcases hlt with ⟨hf_lt, htl_lt⟩
      rcases hsafe with ⟨hf_safe, htl_safe⟩
      exact ⟨frameSafe_pop hf_lt hf_safe, ih htl_lt htl_safe⟩

/-- Popping the top callee frame unconditionally preserves `ZeroDanglingRefs`:
    because no older caller frame can hold a `stackPtr` to a younger `fid`,
    reclaiming the callee's stack frame leaves zero dangling references. -/
theorem popFrame_preserves_zeroDanglingRefs
    {st st' : MachineState}
    (hz : ZeroDanglingRefs st) (hpop : popFrame st = some st') :
    ZeroDanglingRefs st' := by
  cases hfr : st.frames with
  | nil => simp [popFrame, hfr] at hpop
  | cons top rest =>
      simp [popFrame, hfr] at hpop
      cases hpop
      rcases hz with ⟨hord, hheap, hall⟩
      rw [hfr] at hord hall
      rcases hord with ⟨hlt, hord_rest⟩
      rcases hall with ⟨_, hall_rest⟩
      exact ⟨hord_rest, hheap, allFramesSafe_pop hlt hall_rest⟩

theorem valSafe_of_dominates {frames : List Frame} {heap : List (Addr × AggObj)}
    {srcFid dstFid : FrameId} {v : Val}
    (hsafe : ValSafe frames heap srcFid v)
    (hdom : valDominatesFrame dstFid v = true) :
    ValSafe frames heap dstFid v := by
  cases v with
  | imm _ => trivial
  | heapPtr a => exact hsafe
  | stackPtr vfid vslot =>
      simp [valDominatesFrame] at hdom
      exact ⟨hdom, hsafe.2⟩

theorem liveAddr_heap_extend {heap : List (Addr × AggObj)} {a newAddr : Addr} {obj : AggObj}
    (hlive : LiveAddr heap a) :
    LiveAddr (alistSet heap newAddr obj) a := by
  by_cases h : newAddr = a
  · subst h
    exact ⟨obj, alistLookup_set_same heap newAddr obj⟩
  · rcases hlive with ⟨o, ho⟩
    exact ⟨o, by rw [alistLookup_set_ne heap newAddr a obj h]; exact ho⟩

theorem valSafe_heap_extend {frames : List Frame} {heap : List (Addr × AggObj)}
    {ownerFid : FrameId} {newAddr : Addr} {obj : AggObj} {v : Val}
    (hsafe : ValSafe frames heap ownerFid v) :
    ValSafe frames (alistSet heap newAddr obj) ownerFid v := by
  cases v with
  | imm _ => trivial
  | heapPtr a => exact liveAddr_heap_extend hsafe
  | stackPtr _ _ => exact hsafe

theorem heapValSafe_heap_extend {heap : List (Addr × AggObj)} {newAddr : Addr} {obj : AggObj} {v : Val}
    (hsafe : HeapValSafe heap v) :
    HeapValSafe (alistSet heap newAddr obj) v := by
  cases v with
  | imm _ => trivial
  | heapPtr a => exact liveAddr_heap_extend hsafe
  | stackPtr _ _ => exact hsafe

theorem frameSafe_heap_extend {frames : List Frame} {heap : List (Addr × AggObj)}
    {newAddr : Addr} {obj : AggObj} {f : Frame}
    (hsafe : FrameSafe frames heap f) :
    FrameSafe frames (alistSet heap newAddr obj) f := by
  rcases hsafe with ⟨hregs, hslots, hsret⟩
  refine ⟨?_, ?_, hsret⟩
  · exact alistValuesProp_mono (fun _ hv => valSafe_heap_extend hv) hregs
  · exact alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => valSafe_heap_extend hv) ho) hslots

theorem allFramesSafe_heap_extend {allFrames fs : List Frame} {heap : List (Addr × AggObj)}
    {newAddr : Addr} {obj : AggObj}
    (hall : AllFramesSafe allFrames heap fs) :
    AllFramesSafe allFrames (alistSet heap newAddr obj) fs := by
  induction fs with
  | nil => trivial
  | cons f tl ih =>
      rcases hall with ⟨hf, htl⟩
      exact ⟨frameSafe_heap_extend hf, ih htl⟩

theorem liveSlot_top_slot_extend {f : Frame} {rest : List Frame}
    {newSlot : Slot} {obj : AggObj} {sd' : Option (FrameId × Slot)} {fid : FrameId} {slot : Slot}
    (hlive : LiveSlot (f :: rest) fid slot) :
    LiveSlot ({ f with slots := alistSet f.slots newSlot obj, sretDest := sd' } :: rest) fid slot := by
  rcases hlive with ⟨o, hread⟩
  by_cases hfid : f.fid = fid
  · subst hfid
    simp [readFrameSlot, findFrame] at hread
    by_cases hs : newSlot = slot
    · subst hs
      exact ⟨obj, by simp [readFrameSlot, findFrame, alistLookup_set_same]⟩
    · exact ⟨o, by simp [readFrameSlot, findFrame, alistLookup_set_ne f.slots newSlot slot obj hs, hread]⟩
  · exact ⟨o, by simp [readFrameSlot, findFrame, hfid] at hread ⊢; exact hread⟩

theorem liveSlot_top_regs_update {f : Frame} {rest : List Frame}
    {regs' : List (Reg × Val)} {sd' : Option (FrameId × Slot)} {fid : FrameId} {slot : Slot} :
    LiveSlot ({ f with regs := regs', sretDest := sd' } :: rest) fid slot ↔ LiveSlot (f :: rest) fid slot := by
  unfold LiveSlot readFrameSlot findFrame
  by_cases hfid : f.fid = fid <;> simp [hfid]

theorem updateFrameSlot_of_findFrame {fs : List Frame} {fid : FrameId} {f : Frame}
    (hfind : findFrame fs fid = some f) (slot : Slot) (obj : AggObj) :
    ∃ fs', updateFrameSlot fs fid slot obj = some fs' := by
  induction fs with
  | nil => simp [findFrame] at hfind
  | cons g tl ih =>
      simp [findFrame] at hfind
      split at hfind
      · rename_i heq
        exact ⟨{ g with slots := alistSet g.slots slot obj } :: tl, by simp [updateFrameSlot, heq]⟩
      · rename_i hne
        rcases ih hfind with ⟨tl', htl'⟩
        exact ⟨g :: tl', by simp [updateFrameSlot, hne, htl']⟩

theorem valSafe_top_slot_extend {f : Frame} {rest : List Frame} {heap : List (Addr × AggObj)}
    {newSlot : Slot} {obj : AggObj} {ownerFid : FrameId} {v : Val}
    (hsafe : ValSafe (f :: rest) heap ownerFid v) :
    ValSafe ({ f with slots := alistSet f.slots newSlot obj } :: rest) heap ownerFid v := by
  cases v with
  | imm _ => trivial
  | heapPtr a => exact hsafe
  | stackPtr fid slot =>
      rcases hsafe with ⟨hle, hlive⟩
      exact ⟨hle, liveSlot_top_slot_extend hlive⟩

theorem valSafe_top_regs_update {f : Frame} {rest : List Frame} {heap : List (Addr × AggObj)}
    {regs' : List (Reg × Val)} {ownerFid : FrameId} {v : Val} :
    ValSafe ({ f with regs := regs' } :: rest) heap ownerFid v ↔
      ValSafe (f :: rest) heap ownerFid v := by
  cases v with
  | imm _ => simp [ValSafe]
  | heapPtr a => simp [ValSafe]
  | stackPtr fid slot => simp [ValSafe, liveSlot_top_regs_update]

theorem allFramesSafe_top_regs_update {f : Frame} {rest fs : List Frame} {heap : List (Addr × AggObj)}
    {regs' : List (Reg × Val)}
    (hall : AllFramesSafe (f :: rest) heap fs) :
    AllFramesSafe ({ f with regs := regs' } :: rest) heap fs := by
  induction fs with
  | nil => trivial
  | cons g tl ih =>
      rcases hall with ⟨⟨hregs, hslots, hsret⟩, htl⟩
      refine ⟨⟨?_, ?_, ?_⟩, ih htl⟩
      · exact alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregs
      · exact alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslots
      · cases hsd : g.sretDest with
        | none => trivial
        | some p =>
            rcases p with ⟨dfid, dslot⟩
            simp [hsd] at hsret ⊢
            exact ⟨hsret.1, (liveSlot_top_regs_update).2 hsret.2⟩

theorem allFramesSafe_top_slot_extend {f : Frame} {rest fs : List Frame} {heap : List (Addr × AggObj)}
    {newSlot : Slot} {obj : AggObj}
    (hall : AllFramesSafe (f :: rest) heap fs) :
    AllFramesSafe ({ f with slots := alistSet f.slots newSlot obj } :: rest) heap fs := by
  induction fs with
  | nil => trivial
  | cons g tl ih =>
      rcases hall with ⟨⟨hregs, hslots, hsret⟩, htl⟩
      refine ⟨⟨?_, ?_, ?_⟩, ih htl⟩
      · exact alistValuesProp_mono (fun _ hv => valSafe_top_slot_extend hv) hregs
      · exact alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => valSafe_top_slot_extend hv) ho) hslots
      · cases hsd : g.sretDest with
        | none => trivial
        | some p =>
            rcases p with ⟨dfid, dslot⟩
            simp [hsd] at hsret ⊢
            exact ⟨hsret.1, liveSlot_top_slot_extend hsret.2⟩

theorem updateFrameSlot_preserves_allFidsLt {bound : FrameId} {fs fs' : List Frame}
    {target : FrameId} {slot : Slot} {obj : AggObj}
    (hlt : AllFidsLt bound fs) (hupd : updateFrameSlot fs target slot obj = some fs') :
    AllFidsLt bound fs' := by
  induction fs generalizing fs' with
  | nil => simp [updateFrameSlot] at hupd
  | cons f tl ih =>
      rcases hlt with ⟨hf_lt, htl_lt⟩
      simp [updateFrameSlot] at hupd
      split at hupd
      · cases hupd
        exact ⟨hf_lt, htl_lt⟩
      · cases hrec : updateFrameSlot tl target slot obj with
        | none => simp [hrec] at hupd
        | some tl' =>
            simp [hrec] at hupd
            cases hupd
            exact ⟨hf_lt, ih htl_lt hrec⟩

theorem updateFrameSlot_preserves_ordered {fs fs' : List Frame}
    {target : FrameId} {slot : Slot} {obj : AggObj}
    (hord : FramesOrdered fs) (hupd : updateFrameSlot fs target slot obj = some fs') :
    FramesOrdered fs' := by
  induction fs generalizing fs' with
  | nil => simp [updateFrameSlot] at hupd
  | cons f tl ih =>
      rcases hord with ⟨hlt, hord_tl⟩
      simp [updateFrameSlot] at hupd
      split at hupd
      · cases hupd
        exact ⟨hlt, hord_tl⟩
      · cases hrec : updateFrameSlot tl target slot obj with
        | none => simp [hrec] at hupd
        | some tl' =>
            simp [hrec] at hupd
            cases hupd
            exact ⟨updateFrameSlot_preserves_allFidsLt hlt hrec, ih hord_tl hrec⟩

theorem readFrameSlot_updateFrameSlot_same {fs fs' : List Frame}
    {target : FrameId} {slot : Slot} {obj : AggObj}
    (hupd : updateFrameSlot fs target slot obj = some fs') :
    readFrameSlot fs' target slot = some obj := by
  induction fs generalizing fs' with
  | nil => simp [updateFrameSlot] at hupd
  | cons f tl ih =>
      simp [updateFrameSlot] at hupd
      split at hupd
      · rename_i heq
        cases hupd
        simp [readFrameSlot, findFrame, heq, alistLookup_set_same]
      · rename_i hne
        cases hrec : updateFrameSlot tl target slot obj with
        | none => simp [hrec] at hupd
        | some tl' =>
            simp [hrec] at hupd
            cases hupd
            simp [readFrameSlot, findFrame, hne]
            exact ih hrec

theorem liveSlot_updateFrameSlot {fs fs' : List Frame}
    {target : FrameId} {newSlot : Slot} {obj : AggObj} {fid : FrameId} {slot : Slot}
    (hupd : updateFrameSlot fs target newSlot obj = some fs')
    (hlive : LiveSlot fs fid slot) :
    LiveSlot fs' fid slot := by
  induction fs generalizing fs' with
  | nil => simp [updateFrameSlot] at hupd
  | cons f tl ih =>
      simp [updateFrameSlot] at hupd
      split at hupd
      · rename_i heq
        cases hupd
        exact liveSlot_top_slot_extend hlive
      · rename_i hne
        cases hrec : updateFrameSlot tl target newSlot obj with
        | none => simp [hrec] at hupd
        | some tl' =>
            simp [hrec] at hupd
            cases hupd
            by_cases hfid : f.fid = fid
            · rcases hlive with ⟨o, hread⟩
              exact ⟨o, by simp [readFrameSlot, findFrame, hfid] at hread ⊢; exact hread⟩
            · rcases hlive with ⟨o, hread⟩
              simp [readFrameSlot, findFrame, hfid] at hread
              have hlive_tl : LiveSlot tl fid slot := ⟨o, hread⟩
              rcases ih hrec hlive_tl with ⟨o', hread'⟩
              exact ⟨o', by simp [readFrameSlot, findFrame, hfid]; exact hread'⟩

theorem valSafe_updateFrameSlot {fs fs' : List Frame} {heap : List (Addr × AggObj)}
    {target : FrameId} {newSlot : Slot} {obj : AggObj} {ownerFid : FrameId} {v : Val}
    (hupd : updateFrameSlot fs target newSlot obj = some fs')
    (hsafe : ValSafe fs heap ownerFid v) :
    ValSafe fs' heap ownerFid v := by
  cases v with
  | imm _ => trivial
  | heapPtr a => exact hsafe
  | stackPtr fid slot =>
      rcases hsafe with ⟨hle, hlive⟩
      exact ⟨hle, liveSlot_updateFrameSlot hupd hlive⟩

theorem allFramesSafe_updateFrameSlot {allFs allFs' fs fs' : List Frame} {heap : List (Addr × AggObj)}
    {target : FrameId} {newSlot : Slot} {obj : AggObj}
    (hupdAll : updateFrameSlot allFs target newSlot obj = some allFs')
    (hupdFs : updateFrameSlot fs target newSlot obj = some fs')
    (hobjSafe : AggFieldsProp (ValSafe allFs' heap target) obj)
    (hall : AllFramesSafe allFs heap fs) :
    AllFramesSafe allFs' heap fs' := by
  induction fs generalizing fs' with
  | nil => simp [updateFrameSlot] at hupdFs
  | cons g tl ih =>
      rcases hall with ⟨⟨hregs, hslots, hsret⟩, htl⟩
      simp [updateFrameSlot] at hupdFs
      split at hupdFs
      · rename_i heq
        cases hupdFs
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact alistValuesProp_mono (fun _ hv => valSafe_updateFrameSlot hupdAll hv) hregs
        · refine alistSet_preserves_prop ?_ ?_
          · exact alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => valSafe_updateFrameSlot hupdAll hv) ho) hslots
          · rw [heq]; exact hobjSafe
        · cases hsd : g.sretDest with
          | none => trivial
          | some p =>
              rcases p with ⟨dfid, dslot⟩
              simp [hsd] at hsret ⊢
              exact ⟨hsret.1, liveSlot_updateFrameSlot hupdAll hsret.2⟩
        · clear ih hregs hslots hsret heq
          induction tl with
          | nil => trivial
          | cons g2 tl2 ih2 =>
              rcases htl with ⟨⟨hr2, hs2, hsr2⟩, htl2⟩
              refine ⟨⟨?_, ?_, ?_⟩, ih2 htl2⟩
              · exact alistValuesProp_mono (fun _ hv => valSafe_updateFrameSlot hupdAll hv) hr2
              · exact alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => valSafe_updateFrameSlot hupdAll hv) ho) hs2
              · cases hsd2 : g2.sretDest with
                | none => trivial
                | some p =>
                    rcases p with ⟨dfid, dslot⟩
                    simp [hsd2] at hsr2 ⊢
                    exact ⟨hsr2.1, liveSlot_updateFrameSlot hupdAll hsr2.2⟩
      · cases hrec : updateFrameSlot tl target newSlot obj with
        | none => simp [hrec] at hupdFs
        | some tl' =>
            simp [hrec] at hupdFs
            cases hupdFs
            refine ⟨⟨?_, ?_, ?_⟩, ih hrec htl⟩
            · exact alistValuesProp_mono (fun _ hv => valSafe_updateFrameSlot hupdAll hv) hregs
            · exact alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => valSafe_updateFrameSlot hupdAll hv) ho) hslots
            · cases hsd : g.sretDest with
              | none => trivial
              | some p =>
                  rcases p with ⟨dfid, dslot⟩
                  simp [hsd] at hsret ⊢
                  exact ⟨hsret.1, liveSlot_updateFrameSlot hupdAll hsret.2⟩

theorem allFramesSafe_findFrame {allFs fs : List Frame} {heap : List (Addr × AggObj)}
    {fid : FrameId} {f : Frame}
    (hall : AllFramesSafe allFs heap fs) (hfind : findFrame fs fid = some f) :
    FrameSafe allFs heap f ∧ f.fid = fid := by
  induction fs with
  | nil => simp [findFrame] at hfind
  | cons g tl ih =>
      rcases hall with ⟨hg, htl⟩
      simp [findFrame] at hfind
      split at hfind
      · rename_i heq
        cases hfind
        exact ⟨hg, heq⟩
      · exact ih htl hfind

theorem valSafe_mono_fid {frames : List Frame} {heap : List (Addr × AggObj)}
    {fid1 fid2 : FrameId} {v : Val}
    (hle : fid1 ≤ fid2) (hsafe : ValSafe frames heap fid1 v) :
    ValSafe frames heap fid2 v := by
  cases v with
  | imm _ => trivial
  | heapPtr a => exact hsafe
  | stackPtr fid slot =>
      rcases hsafe with ⟨h1, h2⟩
      exact ⟨Nat.le_trans h1 hle, h2⟩

theorem readFrameSlot_updateFrameSlot_ne {fs fs' : List Frame}
    {target fid : FrameId} {newSlot slot : Slot} {obj : AggObj}
    (hne : target ≠ fid ∨ newSlot ≠ slot)
    (hupd : updateFrameSlot fs target newSlot obj = some fs') :
    readFrameSlot fs' fid slot = readFrameSlot fs fid slot := by
  induction fs generalizing fs' with
  | nil => simp [updateFrameSlot] at hupd
  | cons f tl ih =>
      simp [updateFrameSlot] at hupd
      split at hupd
      · rename_i heq
        cases hupd
        by_cases hfid : f.fid = fid
        · have hsne : newSlot ≠ slot := by
            rcases hne with h1 | h2
            · exact False.elim (h1 (Eq.trans heq.symm hfid))
            · exact h2
          simp [readFrameSlot, findFrame, hfid, alistLookup_set_ne f.slots newSlot slot obj hsne]
        · simp [readFrameSlot, findFrame, hfid]
      · rename_i hneTop
        cases hrec : updateFrameSlot tl target newSlot obj with
        | none => simp [hrec] at hupd
        | some tl' =>
            simp [hrec] at hupd
            cases hupd
            by_cases hfid : f.fid = fid
            · simp [readFrameSlot, findFrame, hfid]
            · simp [readFrameSlot, findFrame, hfid]
              exact ih hrec

/-! ## Section 3: Small-Step Operational Semantics & Heap-Free Execution -/

/-- Core IR instructions modeling scalar ops, heap allocation, stack-frame promotion, `sret` initialization, and aggregate field loads/stores. -/
inductive Instr where
  | loadImm (dst : Reg) (n : Int)
  | addRegs (dst r1 r2 : Reg)
  | allocHeap (dst : Reg) (kind : AggKind) (initVals : List Int)
  | allocStack (dst : Reg) (slot : Slot) (kind : AggKind) (initVals : List Int)
  | initSret (dst : Reg) (kind : AggKind) (initVals : List Int)
  | loadField (dst ptrReg : Reg) (idx : FieldIdx)
  | storeField (ptrReg : Reg) (idx : FieldIdx) (valReg : Reg)
  deriving DecidableEq, Repr

/-- Build an initialized aggregate object from integer literals if length matches `kind.arity`. -/
def mkInitAgg (kind : AggKind) (initVals : List Int) : Option AggObj :=
  if initVals.length = kind.arity then
    some { kind := kind, fields := initVals.map Val.imm }
  else
    none

/-- Single-instruction small-step semantics with stack-escape and lifetime-dominance guards. -/
def stepInstr (st : MachineState) (ins : Instr) : Option MachineState :=
  match st.frames with
  | [] => none
  | f :: rest =>
      match ins with
      | .loadImm dst n =>
          let f' := { f with regs := alistSet f.regs dst (.imm n) }
          some { st with frames := f' :: rest }
      | .addRegs dst r1 r2 =>
          match alistLookup f.regs r1, alistLookup f.regs r2 with
          | some (.imm a), some (.imm b) =>
              let f' := { f with regs := alistSet f.regs dst (.imm (a + b)) }
              some { st with frames := f' :: rest }
          | _, _ => none
      | .allocHeap dst kind initVals =>
          match mkInitAgg kind initVals with
          | none => none
          | some obj =>
              let addr := st.nextAddr
              let heap' := alistSet st.heap addr obj
              let f' := { f with regs := alistSet f.regs dst (.heapPtr addr) }
              some {
                frames := f' :: rest
                heap := heap'
                nextAddr := addr + 1
                heapAllocs := st.heapAllocs + 1
              }
      | .allocStack dst slot kind initVals =>
          if isSmallAgg kind then
            match mkInitAgg kind initVals with
            | none => none
            | some obj =>
                let f' := { f with
                  slots := alistSet f.slots slot obj
                  regs := alistSet f.regs dst (.stackPtr f.fid slot)
                }
                some { st with frames := f' :: rest }
          else
            none
      | .initSret dst kind initVals =>
          if isSmallAgg kind then
            match f.sretDest, mkInitAgg kind initVals with
            | some (dfid, dslot), some obj =>
                match updateFrameSlot (f :: rest) dfid dslot obj with
                | none => none
                | some (f1 :: rest1) =>
                    let f' := { f1 with regs := alistSet f1.regs dst (.stackPtr dfid dslot) }
                    some { st with frames := f' :: rest1 }
                | some [] => none
            | _, _ => none
          else
            none
      | .loadField dst ptrReg idx =>
          match alistLookup f.regs ptrReg with
          | some (.heapPtr addr) =>
              match alistLookup st.heap addr with
              | some obj =>
                  match listGet obj.fields idx with
                  | some v =>
                      let f' := { f with regs := alistSet f.regs dst v }
                      some { st with frames := f' :: rest }
                  | none => none
              | none => none
          | some (.stackPtr fid slot) =>
              match readFrameSlot (f :: rest) fid slot with
              | some obj =>
                  match listGet obj.fields idx with
                  | some v =>
                      let f' := { f with regs := alistSet f.regs dst v }
                      some { st with frames := f' :: rest }
                  | none => none
              | none => none
          | _ => none
      | .storeField ptrReg idx valReg =>
          match alistLookup f.regs ptrReg, alistLookup f.regs valReg with
          | some (.heapPtr addr), some v =>
              match v with
              | .stackPtr _ _ => none
              | _ =>
                  match alistLookup st.heap addr with
                  | some obj =>
                      match listSet obj.fields idx v with
                      | some fields' =>
                          let obj' := { obj with fields := fields' }
                          some { st with heap := alistSet st.heap addr obj' }
                      | none => none
                  | none => none
          | some (.stackPtr fid slot), some v =>
              if valDominatesFrame fid v then
                match readFrameSlot (f :: rest) fid slot with
                | some obj =>
                    match listSet obj.fields idx v with
                    | some fields' =>
                        let obj' := { obj with fields := fields' }
                        match updateFrameSlot (f :: rest) fid slot obj' with
                        | some frames' => some { st with frames := frames' }
                        | none => none
                    | none => none
                | none => none
              else
                none
          | _, _ => none

/-- Execute a sequential basic block of instructions. -/
def execBlock : MachineState → List Instr → Option MachineState
  | st, [] => some st
  | st, ins :: rest =>
      match stepInstr st ins with
      | some st' => execBlock st' rest
      | none => none

/-- Count of `allocHeap` instructions in a block. -/
def countAllocHeap : List Instr → Nat
  | [] => 0
  | .allocHeap _ _ _ :: rest => 1 + countAllocHeap rest
  | _ :: rest => countAllocHeap rest

/-- Every non-`allocHeap` instruction leaves `heapAllocs` strictly unchanged. -/
theorem stepInstr_nonAllocHeap_preserves_heapAllocs
    {st st' : MachineState} {ins : Instr}
    (hnot : ∀ dst k iv, ins ≠ .allocHeap dst k iv)
    (hstep : stepInstr st ins = some st') :
    st'.heapAllocs = st.heapAllocs := by
  cases hfr : st.frames with
  | nil => simp [stepInstr, hfr] at hstep
  | cons f rest =>
      cases ins with
      | loadImm dst n =>
          simp [stepInstr, hfr] at hstep
          cases hstep; rfl
      | addRegs dst r1 r2 =>
          simp [stepInstr, hfr] at hstep
          cases h1 : alistLookup f.regs r1 with
          | none => simp [h1] at hstep
          | some v1 =>
              cases v1 with
              | imm a =>
                  cases h2 : alistLookup f.regs r2 with
                  | none => simp [h1, h2] at hstep
                  | some v2 =>
                      cases v2 with
                      | imm b => simp [h1, h2] at hstep; cases hstep; rfl
                      | heapPtr _ => simp [h1, h2] at hstep
                      | stackPtr _ _ => simp [h1, h2] at hstep
              | heapPtr _ => simp [h1] at hstep
              | stackPtr _ _ => simp [h1] at hstep
      | allocHeap dst k iv =>
          exact False.elim (hnot dst k iv rfl)
      | allocStack dst slot k iv =>
          simp [stepInstr, hfr] at hstep
          cases hsm : isSmallAgg k with
          | false => simp [hsm] at hstep
          | true =>
              cases hmk : mkInitAgg k iv with
              | none => simp [hsm, hmk] at hstep
              | some obj => simp [hsm, hmk] at hstep; cases hstep; rfl
      | initSret dst k iv =>
          simp [stepInstr, hfr] at hstep
          cases hsm : isSmallAgg k with
          | false => simp [hsm] at hstep
          | true =>
              cases hsd : f.sretDest with
              | none => simp [hsm, hsd] at hstep
              | some p =>
                  rcases p with ⟨dfid, dslot⟩
                  cases hmk : mkInitAgg k iv with
                  | none => simp [hsm, hsd, hmk] at hstep
                  | some obj =>
                      simp [hsm, hsd, hmk] at hstep
                      cases hupd : updateFrameSlot (f :: rest) dfid dslot obj with
                      | none => simp [hupd] at hstep
                      | some fs' =>
                          cases fs' with
                          | nil => simp [hupd] at hstep
                          | cons f1 rest1 => simp [hupd] at hstep; cases hstep; rfl
      | loadField dst ptrReg idx =>
          simp [stepInstr, hfr] at hstep
          cases hp : alistLookup f.regs ptrReg with
          | none => simp [hp] at hstep
          | some vp =>
              cases vp with
              | imm _ => simp [hp] at hstep
              | heapPtr addr =>
                  cases ho : alistLookup st.heap addr with
                  | none => simp [hp, ho] at hstep
                  | some obj =>
                      cases hg : listGet obj.fields idx with
                      | none => simp [hp, ho, hg] at hstep
                      | some v => simp [hp, ho, hg] at hstep; cases hstep; rfl
              | stackPtr fid slot =>
                  cases ho : readFrameSlot (f :: rest) fid slot with
                  | none => simp [hp, ho] at hstep
                  | some obj =>
                      cases hg : listGet obj.fields idx with
                      | none => simp [hp, ho, hg] at hstep
                      | some v => simp [hp, ho, hg] at hstep; cases hstep; rfl
      | storeField ptrReg idx valReg =>
          simp [stepInstr, hfr] at hstep
          cases hp : alistLookup f.regs ptrReg with
          | none => simp [hp] at hstep
          | some vp =>
              cases hv : alistLookup f.regs valReg with
              | none => simp [hp, hv] at hstep
              | some vv =>
                  cases vp with
                  | imm _ => simp [hp, hv] at hstep
                  | heapPtr addr =>
                      cases vv with
                      | stackPtr _ _ => simp [hp, hv] at hstep
                      | imm n =>
                          cases ho : alistLookup st.heap addr with
                          | none => simp [hp, hv, ho] at hstep
                          | some obj =>
                              cases hs : listSet obj.fields idx (.imm n) with
                              | none => simp [hp, hv, ho, hs] at hstep
                              | some fields' => simp [hp, hv, ho, hs] at hstep; cases hstep; rfl
                      | heapPtr a2 =>
                          cases ho : alistLookup st.heap addr with
                          | none => simp [hp, hv, ho] at hstep
                          | some obj =>
                              cases hs : listSet obj.fields idx (.heapPtr a2) with
                              | none => simp [hp, hv, ho, hs] at hstep
                              | some fields' => simp [hp, hv, ho, hs] at hstep; cases hstep; rfl
                  | stackPtr fid slot =>
                      simp [hp, hv] at hstep
                      cases hdom : valDominatesFrame fid vv with
                      | false => simp [hdom] at hstep
                      | true =>
                          cases ho : readFrameSlot (f :: rest) fid slot with
                          | none => simp [hdom, ho] at hstep
                          | some obj =>
                              cases hs : listSet obj.fields idx vv with
                              | none => simp [hdom, ho, hs] at hstep
                              | some fields' =>
                                  simp [hdom, ho, hs] at hstep
                                  cases hupd : updateFrameSlot (f :: rest) fid slot { obj with fields := fields' } with
                                  | none => simp [hupd] at hstep
                                  | some fs' => simp [hupd] at hstep; cases hstep; rfl

/-- Heap-free execution theorem: any block with `countAllocHeap block = 0` incurs strictly zero heap allocations. -/
theorem execBlock_heapFree_zeroAllocs
    {st st' : MachineState} {block : List Instr}
    (hzero : countAllocHeap block = 0)
    (hexec : execBlock st block = some st') :
    st'.heapAllocs = st.heapAllocs := by
  induction block generalizing st with
  | nil =>
      simp [execBlock] at hexec
      cases hexec
      rfl
  | cons ins rest ih =>
      simp [execBlock] at hexec
      cases hstep : stepInstr st ins with
      | none => simp [hstep] at hexec
      | some st1 =>
          simp [hstep] at hexec
          have hnot : ∀ dst k iv, ins ≠ .allocHeap dst k iv := by
            intro dst k iv heq
            subst heq
            simp [countAllocHeap] at hzero
          have hzeroRest : countAllocHeap rest = 0 := by
            cases ins with
            | allocHeap dst k iv => exact False.elim (hnot dst k iv rfl)
            | loadImm _ _ => exact hzero
            | addRegs _ _ _ => exact hzero
            | allocStack _ _ _ _ => exact hzero
            | initSret _ _ _ => exact hzero
            | loadField _ _ _ => exact hzero
            | storeField _ _ _ => exact hzero
          have h1 := stepInstr_nonAllocHeap_preserves_heapAllocs hnot hstep
          have h2 := ih hzeroRest hexec
          exact Eq.trans h2 h1

/-! ## Section 4: Local Non-Escaping Stack-Frame Promotion Soundness -/

/-- A value does not alias the promoted heap address `targetAddr`. -/
def NoAliasVal (targetAddr : Addr) (v : Val) : Prop :=
  v ≠ .heapPtr targetAddr

/-- No stack slot in any active frame holds a pointer to `targetAddr`. -/
def FramesSlotsNoAlias (targetAddr : Addr) : List Frame → Prop
  | [] => True
  | f :: rest =>
      AlistValuesProp (AggFieldsProp (NoAliasVal targetAddr)) f.slots ∧
      FramesSlotsNoAlias targetAddr rest

/-- Non-escaping instruction constraint for a locally promoted register `targetReg`
    in a heap-free Tier-2 slice. -/
def NonEscapingInstr (targetReg : Reg) (targetSlot : Slot) : Instr → Prop
  | .loadImm dst _ => dst ≠ targetReg
  | .addRegs dst r1 r2 => dst ≠ targetReg ∧ r1 ≠ targetReg ∧ r2 ≠ targetReg
  | .allocHeap _ _ _ => False
  | .allocStack dst slot _ _ => dst ≠ targetReg ∧ slot ≠ targetSlot
  | .initSret _ _ _ => False
  | .loadField dst _ _ => dst ≠ targetReg
  | .storeField _ _ valReg => valReg ≠ targetReg

/-- Block-level non-escaping predicate. -/
def NonEscapingBlock (targetReg : Reg) (targetSlot : Slot) : List Instr → Prop
  | [] => True
  | ins :: rest => NonEscapingInstr targetReg targetSlot ins ∧ NonEscapingBlock targetReg targetSlot rest

/-- Helper: `st.nextAddr` is strictly fresh when all addresses `a ≥ st.nextAddr` are unbound. -/
def HeapFresh (st : MachineState) : Prop :=
  ∀ a, st.nextAddr ≤ a → alistLookup st.heap a = none

/-- Simulation relation between the baseline heap-allocated state `stH` and the
    Tier-2 stack-promoted state `stS` for a single non-escaping aggregate. -/
structure StackPromoSimData (targetReg : Reg) (targetAddr : Addr) (targetSlot : Slot)
    (stH stS : MachineState) where
  topH : Frame
  topS : Frame
  restFrames : List Frame
  hfrH : stH.frames = topH :: restFrames
  hfrS : stS.frames = topS :: restFrames
  hfid : topS.fid = topH.fid
  hsret : topS.sretDest = topH.sretDest
  hregTargetH : alistLookup topH.regs targetReg = some (.heapPtr targetAddr)
  hregTargetS : alistLookup topS.regs targetReg = some (.stackPtr topS.fid targetSlot)
  hregOther : ∀ r, r ≠ targetReg →
      alistLookup topH.regs r = alistLookup topS.regs r ∧
      (∀ v, alistLookup topH.regs r = some v → NoAliasVal targetAddr v)
  hobjEq : ∃ obj,
      alistLookup stH.heap targetAddr = some obj ∧
      alistLookup topS.slots targetSlot = some obj ∧
      AggFieldsProp (NoAliasVal targetAddr) obj
  hslotFresh : alistLookup topH.slots targetSlot = none
  hslotOther : ∀ s, s ≠ targetSlot → alistLookup topS.slots s = alistLookup topH.slots s
  hheapOther : ∀ a, a ≠ targetAddr → alistLookup stS.heap a = alistLookup stH.heap a
  hheapNoAlias : AlistValuesProp (AggFieldsProp (NoAliasVal targetAddr)) stS.heap
  hframesNoAlias : FramesSlotsNoAlias targetAddr (topH :: restFrames)
  hzdH : ZeroDanglingRefs stH
  hzdS : ZeroDanglingRefs stS

def StackPromoSim (targetReg : Reg) (targetAddr : Addr) (targetSlot : Slot)
    (stH stS : MachineState) : Prop :=
  Nonempty (StackPromoSimData targetReg targetAddr targetSlot stH stS)

theorem noAlias_of_heapFresh {heap : List (Addr × AggObj)} {nextAddr : Addr}
    (hfresh : ∀ a, nextAddr ≤ a → alistLookup heap a = none)
    {v : Val} {frames : List Frame} {ownerFid : FrameId}
    (hsafe : ValSafe frames heap ownerFid v) :
    NoAliasVal nextAddr v := by
  cases v with
  | imm _ => intro h; cases h
  | stackPtr _ _ => intro h; cases h
  | heapPtr a =>
      intro h
      cases h
      rcases hsafe with ⟨obj, hlook⟩
      have hnone := hfresh nextAddr (Nat.le_refl nextAddr)
      rw [hnone] at hlook
      cases hlook

theorem aggFields_noAlias_of_safe {frames : List Frame} {heap : List (Addr × AggObj)}
    {nextAddr : Addr} {ownerFid : FrameId} {obj : AggObj}
    (hfresh : ∀ a, nextAddr ≤ a → alistLookup heap a = none)
    (hsafe : AggFieldsProp (ValSafe frames heap ownerFid) obj) :
    AggFieldsProp (NoAliasVal nextAddr) obj :=
  listProp_mono (fun _ hv => noAlias_of_heapFresh hfresh hv) hsafe

theorem heapNoAlias_of_safe {heap : List (Addr × AggObj)} {nextAddr : Addr}
    (hfresh : ∀ a, nextAddr ≤ a → alistLookup heap a = none)
    (hheap : HeapNoDanglingOrStack heap) :
    AlistValuesProp (AggFieldsProp (NoAliasVal nextAddr)) heap := by
  refine alistValuesProp_mono (fun _ ho => listProp_mono (fun v hv => ?_) ho) hheap
  cases v with
  | imm _ => intro h; cases h
  | stackPtr _ _ => exact False.elim hv
  | heapPtr a =>
      intro h
      cases h
      rcases hv with ⟨obj, hlook⟩
      have hnone := hfresh nextAddr (Nat.le_refl nextAddr)
      rw [hnone] at hlook
      cases hlook

theorem framesSlotsNoAlias_of_safe {allFrames fs : List Frame} {heap : List (Addr × AggObj)}
    {nextAddr : Addr}
    (hfresh : ∀ a, nextAddr ≤ a → alistLookup heap a = none)
    (hall : AllFramesSafe allFrames heap fs) :
    FramesSlotsNoAlias nextAddr fs := by
  induction fs with
  | nil => trivial
  | cons f tl ih =>
      rcases hall with ⟨⟨_, hslots, _⟩, htl⟩
      refine ⟨?_, ih htl⟩
      exact alistValuesProp_mono (fun _ ho => aggFields_noAlias_of_safe hfresh ho) hslots

theorem framesSlotsNoAlias_findFrame {targetAddr : Addr} {fs : List Frame} {fid : FrameId} {f : Frame}
    (hna : FramesSlotsNoAlias targetAddr fs) (hfind : findFrame fs fid = some f) :
    AlistValuesProp (AggFieldsProp (NoAliasVal targetAddr)) f.slots := by
  induction fs with
  | nil => simp [findFrame] at hfind
  | cons g tl ih =>
      rcases hna with ⟨hg, htl⟩
      simp [findFrame] at hfind
      split at hfind
      · cases hfind; exact hg
      · exact ih htl hfind

theorem framesSlotsNoAlias_updateFrameSlot {targetAddr : Addr} {fs fs' : List Frame}
    {fid : FrameId} {slot : Slot} {obj : AggObj}
    (hna : FramesSlotsNoAlias targetAddr fs)
    (hobj : AggFieldsProp (NoAliasVal targetAddr) obj)
    (hupd : updateFrameSlot fs fid slot obj = some fs') :
    FramesSlotsNoAlias targetAddr fs' := by
  induction fs generalizing fs' with
  | nil => simp [updateFrameSlot] at hupd
  | cons g tl ih =>
      rcases hna with ⟨hg, htl⟩
      simp [updateFrameSlot] at hupd
      split at hupd
      · cases hupd
        exact ⟨alistSet_preserves_prop hg hobj, htl⟩
      · cases hrec : updateFrameSlot tl fid slot obj with
        | none => simp [hrec] at hupd
        | some tl' =>
            simp [hrec] at hupd
            cases hupd
            exact ⟨hg, ih htl hrec⟩

theorem readFrameSlot_sim_other {fH fS : Frame} {rest : List Frame} {targetSlot : Slot}
    (hfid : fS.fid = fH.fid)
    (hslotOther : ∀ s, s ≠ targetSlot → alistLookup fS.slots s = alistLookup fH.slots s)
    {fid : FrameId} {slot : Slot}
    (hnotTarget : fid ≠ fH.fid ∨ slot ≠ targetSlot) :
    readFrameSlot (fS :: rest) fid slot = readFrameSlot (fH :: rest) fid slot := by
  by_cases h : fH.fid = fid
  · subst h
    have hsne : slot ≠ targetSlot := by
      rcases hnotTarget with h1 | h2
      · exact False.elim (h1 rfl)
      · exact h2
    simp [readFrameSlot, findFrame, hfid, hslotOther slot hsne]
  · have hS : fS.fid ≠ fid := by rw [hfid]; exact h
    simp [readFrameSlot, findFrame, h, hS]

/-- Theorem 4.1 (Allocation Promotion Soundness):
    Replacing `allocHeap targetReg kind initVals` with `allocStack targetReg targetSlot kind initVals`
    on a small aggregate with a fresh stack slot establishes `StackPromoSim` and saves 1 heap allocation. -/
theorem stackPromo_alloc_sound
    {st stH stS : MachineState}
    {targetReg : Reg} {targetSlot : Slot} {kind : AggKind} {initVals : List Int}
    (hsmall : isSmallAgg kind = true)
    (hzd : ZeroDanglingRefs st)
    (hfresh : HeapFresh st)
    (hslotFree : ∀ f rest, st.frames = f :: rest → alistLookup f.slots targetSlot = none)
    (hstepH : stepInstr st (.allocHeap targetReg kind initVals) = some stH)
    (hstepS : stepInstr st (.allocStack targetReg targetSlot kind initVals) = some stS) :
    StackPromoSim targetReg st.nextAddr targetSlot stH stS ∧
    stS.heapAllocs = st.heapAllocs ∧
    stH.heapAllocs = st.heapAllocs + 1 := by
  cases hfr : st.frames with
  | nil => simp [stepInstr, hfr] at hstepH
  | cons f rest =>
      simp [stepInstr, hfr] at hstepH
      simp [stepInstr, hfr, hsmall] at hstepS
      cases hmk : mkInitAgg kind initVals with
      | none => simp [hmk] at hstepH
      | some obj =>
          simp [hmk] at hstepH hstepS
          cases hstepH
          cases hstepS
          have hobjFields : ∀ P : Val → Prop, (∀ n, P (.imm n)) → AggFieldsProp P obj := by
            intro P himm
            simp [mkInitAgg] at hmk
            rcases hmk with ⟨_, hmkEq⟩
            cases hmkEq
            exact listProp_map_imm himm initVals
          rcases hzd with ⟨hord, hheap, hall⟩
          rw [hfr] at hord hall
          rcases hall with ⟨⟨hregs_f, hslots_f, hsret_f⟩, hall_rest⟩
          have hzdH : ZeroDanglingRefs {
              frames := { f with regs := alistSet f.regs targetReg (.heapPtr st.nextAddr) } :: rest
              heap := alistSet st.heap st.nextAddr obj
              nextAddr := st.nextAddr + 1
              heapAllocs := st.heapAllocs + 1 } := by
            refine ⟨hord, ?_, ?_⟩
            · refine alistSet_preserves_prop ?_ ?_
              · exact alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => heapValSafe_heap_extend hv) ho) hheap
              · exact hobjFields _ (fun _ => trivial)
            · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
              · refine alistSet_preserves_prop ?_ ?_
                · exact alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 (valSafe_heap_extend hv)) hregs_f
                · exact ⟨obj, alistLookup_set_same st.heap st.nextAddr obj⟩
              · exact alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 (valSafe_heap_extend hv)) ho) hslots_f
              · cases hsd : f.sretDest with
                | none => trivial
                | some p =>
                    rcases p with ⟨dfid, dslot⟩
                    simp [hsd] at hsret_f ⊢
                    exact ⟨hsret_f.1, (liveSlot_top_regs_update).2 hsret_f.2⟩
              · exact allFramesSafe_top_regs_update (allFramesSafe_heap_extend hall_rest)
          have hzdS : ZeroDanglingRefs {
              st with frames := { f with
                slots := alistSet f.slots targetSlot obj
                regs := alistSet f.regs targetReg (.stackPtr f.fid targetSlot) } :: rest } := by
            refine ⟨hord, hheap, ?_⟩
            have hslotLive : LiveSlot ({ f with slots := alistSet f.slots targetSlot obj, regs := alistSet f.regs targetReg (.stackPtr f.fid targetSlot) } :: rest) f.fid targetSlot :=
              ⟨obj, by simp [readFrameSlot, findFrame, alistLookup_set_same]⟩
            have hregStep : ∀ v, ValSafe (f :: rest) st.heap f.fid v →
                ValSafe ({ f with slots := alistSet f.slots targetSlot obj, regs := alistSet f.regs targetReg (.stackPtr f.fid targetSlot) } :: rest) st.heap f.fid v := by
              intro v hv
              have h1 := valSafe_top_slot_extend (newSlot := targetSlot) (obj := obj) hv
              exact (valSafe_top_regs_update (f := { f with slots := alistSet f.slots targetSlot obj }) (regs' := alistSet f.regs targetReg (.stackPtr f.fid targetSlot))).2 h1
            refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
            · refine alistSet_preserves_prop ?_ ?_
              · exact alistValuesProp_mono (fun _ hv => hregStep _ hv) hregs_f
              · exact ⟨Nat.le_refl f.fid, hslotLive⟩
            · refine alistSet_preserves_prop ?_ ?_
              · exact alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => hregStep _ hv) ho) hslots_f
              · exact hobjFields _ (fun _ => trivial)
            · cases hsd : f.sretDest with
              | none => trivial
              | some p =>
                  rcases p with ⟨dfid, dslot⟩
                  simp [hsd] at hsret_f ⊢
                  refine ⟨hsret_f.1, ?_⟩
                  have h1 := liveSlot_top_slot_extend (newSlot := targetSlot) (obj := obj) (sd' := f.sretDest) hsret_f.2
                  exact (liveSlot_top_regs_update (f := { f with slots := alistSet f.slots targetSlot obj }) (regs' := alistSet f.regs targetReg (.stackPtr f.fid targetSlot))).2 h1
            · have h1 := allFramesSafe_top_slot_extend (newSlot := targetSlot) (obj := obj) hall_rest
              exact allFramesSafe_top_regs_update (f := { f with slots := alistSet f.slots targetSlot obj }) (regs' := alistSet f.regs targetReg (.stackPtr f.fid targetSlot)) h1
          refine ⟨?_, rfl, rfl⟩
          refine ⟨{
            topH := { f with regs := alistSet f.regs targetReg (.heapPtr st.nextAddr) }
            topS := { f with slots := alistSet f.slots targetSlot obj, regs := alistSet f.regs targetReg (.stackPtr f.fid targetSlot) }
            restFrames := rest
            hfrH := rfl
            hfrS := rfl
            hfid := rfl
            hsret := rfl
            hregTargetH := alistLookup_set_same f.regs targetReg (.heapPtr st.nextAddr)
            hregTargetS := alistLookup_set_same f.regs targetReg (.stackPtr f.fid targetSlot)
            hregOther := by
              intro r hne
              have hne' : targetReg ≠ r := Ne.symm hne
              rw [alistLookup_set_ne f.regs targetReg r _ hne', alistLookup_set_ne f.regs targetReg r _ hne']
              refine ⟨rfl, ?_⟩
              intro v hlook
              exact noAlias_of_heapFresh hfresh (alistLookup_prop hregs_f hlook)
            hobjEq := ⟨obj, alistLookup_set_same st.heap st.nextAddr obj, alistLookup_set_same f.slots targetSlot obj, hobjFields _ (fun _ h => by cases h)⟩
            hslotFresh := hslotFree f rest hfr
            hslotOther := by
              intro s hne
              exact alistLookup_set_ne f.slots targetSlot s obj (Ne.symm hne)
            hheapOther := by
              intro a hne
              exact (alistLookup_set_ne st.heap st.nextAddr a obj (Ne.symm hne)).symm
            hheapNoAlias := heapNoAlias_of_safe hfresh hheap
            hframesNoAlias := by have hallOrig : AllFramesSafe (f :: rest) st.heap (f :: rest) := ⟨⟨hregs_f, hslots_f, hsret_f⟩, hall_rest⟩; have hfa : FramesSlotsNoAlias st.nextAddr (f :: rest) := framesSlotsNoAlias_of_safe hfresh hallOrig; exact hfa
            hzdH := hzdH
            hzdS := hzdS
          }⟩

/-- Theorem 4.2 (Single-Step Simulation Preservation):
    Any non-escaping instruction preserves `StackPromoSim` and locks the baseline and
    stack-promoted executions in step-for-step lockstep. -/
theorem stackPromo_step_sound
    {targetReg : Reg} {targetAddr : Addr} {targetSlot : Slot}
    {stH stS stH' : MachineState} {ins : Instr}
    (hsim : StackPromoSim targetReg targetAddr targetSlot stH stS)
    (hnesc : NonEscapingInstr targetReg targetSlot ins)
    (hstepH : stepInstr stH ins = some stH') :
    ∃ stS', stepInstr stS ins = some stS' ∧
      StackPromoSim targetReg targetAddr targetSlot stH' stS' := by
  rcases hsim with ⟨⟨fH, fS, rest, hfrH, hfrS, hfid, hsret, hrtH, hrtS, hro, hobjEq, hsf, hso, hho, hhna, hfna, hzdH, hzdS⟩⟩
  rcases hzdH with ⟨hordH, hheapH, hallH⟩
  rcases hzdS with ⟨hordS, hheapS, hallS⟩
  rw [hfrH] at hordH hallH
  rw [hfrS] at hordS hallS
  rcases hallH with ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩
  rcases hallS with ⟨⟨hregsS, hslotsS, hsretS⟩, hallRestS⟩
  cases ins with
  | loadImm dst n =>
      simp [NonEscapingInstr] at hnesc
      simp [stepInstr, hfrH] at hstepH
      cases hstepH
      refine ⟨{ stS with frames := { fS with regs := alistSet fS.regs dst (.imm n) } :: rest }, ?_, ?_⟩
      · simp [stepInstr, hfrS]
      · refine ⟨{
          topH := { fH with regs := alistSet fH.regs dst (.imm n) }
          topS := { fS with regs := alistSet fS.regs dst (.imm n) }
          restFrames := rest
          hfrH := rfl
          hfrS := rfl
          hfid := hfid
          hsret := hsret
          hregTargetH := by rw [alistLookup_set_ne fH.regs dst targetReg _ hnesc]; exact hrtH
          hregTargetS := by rw [alistLookup_set_ne fS.regs dst targetReg _ hnesc]; exact hrtS
          hregOther := by
            intro r hrne
            by_cases hdr : dst = r
            · subst hdr
              rw [alistLookup_set_same, alistLookup_set_same]
              exact ⟨rfl, fun v hv => by cases hv; intro h; cases h⟩
            · rw [alistLookup_set_ne _ _ _ _ hdr, alistLookup_set_ne _ _ _ _ hdr]
              exact hro r hrne
          hobjEq := hobjEq
          hslotFresh := hsf
          hslotOther := hso
          hheapOther := hho
          hheapNoAlias := hhna
          hframesNoAlias := hfna
          hzdH := ⟨hordH, hheapH, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsH) trivial,
              alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsH,
              by cases hsd : fH.sretDest with
                 | none => trivial
                 | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretH ⊢; exact ⟨hsretH.1, (liveSlot_top_regs_update).2 hsretH.2⟩⟩,
              allFramesSafe_top_regs_update hallRestH⟩⟩
          hzdS := ⟨hordS, hheapS, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsS) trivial,
              alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsS,
              by cases hsd : fS.sretDest with
                 | none => trivial
                 | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretS ⊢; exact ⟨hsretS.1, (liveSlot_top_regs_update).2 hsretS.2⟩⟩,
              allFramesSafe_top_regs_update hallRestS⟩⟩
        }⟩
  | addRegs dst r1 r2 =>
      rcases hnesc with ⟨hdst, hr1, hr2⟩
      simp [stepInstr, hfrH] at hstepH
      have h1eq := (hro r1 hr1).1
      have h2eq := (hro r2 hr2).1
      cases h1 : alistLookup fH.regs r1 with
      | none => simp [h1] at hstepH
      | some v1 =>
          cases v1 with
          | imm a =>
              cases h2 : alistLookup fH.regs r2 with
              | none => simp [h1, h2] at hstepH
              | some v2 =>
                  cases v2 with
                  | imm b =>
                      simp [h1, h2] at hstepH
                      cases hstepH
                      have h1S : alistLookup fS.regs r1 = some (.imm a) := by rw [← h1eq, h1]
                      have h2S : alistLookup fS.regs r2 = some (.imm b) := by rw [← h2eq, h2]
                      refine ⟨{ stS with frames := { fS with regs := alistSet fS.regs dst (.imm (a + b)) } :: rest }, ?_, ?_⟩
                      · simp [stepInstr, hfrS, h1S, h2S]
                      · refine ⟨{
                          topH := { fH with regs := alistSet fH.regs dst (.imm (a + b)) }
                          topS := { fS with regs := alistSet fS.regs dst (.imm (a + b)) }
                          restFrames := rest
                          hfrH := rfl
                          hfrS := rfl
                          hfid := hfid
                          hsret := hsret
                          hregTargetH := by rw [alistLookup_set_ne fH.regs dst targetReg _ hdst]; exact hrtH
                          hregTargetS := by rw [alistLookup_set_ne fS.regs dst targetReg _ hdst]; exact hrtS
                          hregOther := by
                            intro r hrne
                            by_cases hdr : dst = r
                            · subst hdr
                              rw [alistLookup_set_same, alistLookup_set_same]
                              exact ⟨rfl, fun v hv => by cases hv; intro h; cases h⟩
                            · rw [alistLookup_set_ne _ _ _ _ hdr, alistLookup_set_ne _ _ _ _ hdr]
                              exact hro r hrne
                          hobjEq := hobjEq
                          hslotFresh := hsf
                          hslotOther := hso
                          hheapOther := hho
                          hheapNoAlias := hhna
                          hframesNoAlias := hfna
                          hzdH := ⟨hordH, hheapH, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsH) trivial,
                              alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsH,
                              by cases hsd : fH.sretDest with
                                 | none => trivial
                                 | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretH ⊢; exact ⟨hsretH.1, (liveSlot_top_regs_update).2 hsretH.2⟩⟩,
                              allFramesSafe_top_regs_update hallRestH⟩⟩
                          hzdS := ⟨hordS, hheapS, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsS) trivial,
                              alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsS,
                              by cases hsd : fS.sretDest with
                                 | none => trivial
                                 | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretS ⊢; exact ⟨hsretS.1, (liveSlot_top_regs_update).2 hsretS.2⟩⟩,
                              allFramesSafe_top_regs_update hallRestS⟩⟩
                        }⟩
                  | heapPtr _ => simp [h1, h2] at hstepH
                  | stackPtr _ _ => simp [h1, h2] at hstepH
          | heapPtr _ => simp [h1] at hstepH
          | stackPtr _ _ => simp [h1] at hstepH
  | allocHeap _ _ _ =>
      exact False.elim hnesc
  | allocStack dst slot kind initVals =>
      rcases hnesc with ⟨hdst, hsl⟩
      simp [stepInstr, hfrH] at hstepH
      cases hsm : isSmallAgg kind with
      | false => simp [hsm] at hstepH
      | true =>
        cases hmk : mkInitAgg kind initVals with
        | none => simp [hsm, hmk] at hstepH
        | some obj =>
            simp [hsm, hmk] at hstepH
            cases hstepH
            have hobjFields : ∀ P : Val → Prop, (∀ n, P (.imm n)) → AggFieldsProp P obj := by
              intro P himm
              simp [mkInitAgg] at hmk
              rcases hmk with ⟨_, hmkEq⟩
              cases hmkEq
              exact listProp_map_imm himm initVals
            let fH' : Frame := { fH with slots := alistSet fH.slots slot obj, regs := alistSet fH.regs dst (.stackPtr fH.fid slot) }
            let fS' : Frame := { fS with slots := alistSet fS.slots slot obj, regs := alistSet fS.regs dst (.stackPtr fS.fid slot) }
            refine ⟨{ stS with frames := fS' :: rest }, ?_, ?_⟩
            · simp [stepInstr, hfrS, hsm, hmk, fS']
            · have hzdH' : ZeroDanglingRefs { stH with frames := fH' :: rest } := by
                refine ⟨hordH, hheapH, ?_⟩
                have hlive : LiveSlot (fH' :: rest) fH.fid slot := ⟨obj, by simp [readFrameSlot, findFrame, fH', alistLookup_set_same]⟩
                have hup : ∀ v, ValSafe (fH :: rest) stH.heap fH.fid v → ValSafe (fH' :: rest) stH.heap fH.fid v := by
                  intro v hv
                  exact (valSafe_top_regs_update (f := { fH with slots := alistSet fH.slots slot obj }) (regs' := alistSet fH.regs dst (.stackPtr fH.fid slot))).2
                    (valSafe_top_slot_extend (newSlot := slot) (obj := obj) hv)
                refine ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => hup _ hv) hregsH) ⟨Nat.le_refl fH.fid, hlive⟩,
                    alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => hup _ hv) ho) hslotsH) (hobjFields _ (fun _ => trivial)),
                    ?_⟩, ?_⟩
                · cases hsd : fH.sretDest with
                  | none => trivial
                  | some p =>
                      rcases p with ⟨df, ds⟩
                      simp [hsd] at hsretH ⊢
                      exact ⟨hsretH.1, (liveSlot_top_regs_update (f := { fH with slots := alistSet fH.slots slot obj }) (regs' := alistSet fH.regs dst (.stackPtr fH.fid slot))).2
                        (liveSlot_top_slot_extend (newSlot := slot) (obj := obj) hsretH.2)⟩
                · exact allFramesSafe_top_regs_update (f := { fH with slots := alistSet fH.slots slot obj }) (regs' := alistSet fH.regs dst (.stackPtr fH.fid slot))
                    (allFramesSafe_top_slot_extend (newSlot := slot) (obj := obj) hallRestH)
              have hzdS' : ZeroDanglingRefs { stS with frames := fS' :: rest } := by
                refine ⟨hordS, hheapS, ?_⟩
                have hlive : LiveSlot (fS' :: rest) fS.fid slot := ⟨obj, by simp [readFrameSlot, findFrame, fS', alistLookup_set_same]⟩
                have hup : ∀ v, ValSafe (fS :: rest) stS.heap fS.fid v → ValSafe (fS' :: rest) stS.heap fS.fid v := by
                  intro v hv
                  exact (valSafe_top_regs_update (f := { fS with slots := alistSet fS.slots slot obj }) (regs' := alistSet fS.regs dst (.stackPtr fS.fid slot))).2
                    (valSafe_top_slot_extend (newSlot := slot) (obj := obj) hv)
                refine ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => hup _ hv) hregsS) ⟨Nat.le_refl fS.fid, hlive⟩,
                    alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => hup _ hv) ho) hslotsS) (hobjFields _ (fun _ => trivial)),
                    ?_⟩, ?_⟩
                · cases hsd : fS.sretDest with
                  | none => trivial
                  | some p =>
                      rcases p with ⟨df, ds⟩
                      simp [hsd] at hsretS ⊢
                      exact ⟨hsretS.1, (liveSlot_top_regs_update (f := { fS with slots := alistSet fS.slots slot obj }) (regs' := alistSet fS.regs dst (.stackPtr fS.fid slot))).2
                        (liveSlot_top_slot_extend (newSlot := slot) (obj := obj) hsretS.2)⟩
                · exact allFramesSafe_top_regs_update (f := { fS with slots := alistSet fS.slots slot obj }) (regs' := alistSet fS.regs dst (.stackPtr fS.fid slot))
                    (allFramesSafe_top_slot_extend (newSlot := slot) (obj := obj) hallRestS)
              refine ⟨{
                topH := fH'
                topS := fS'
                restFrames := rest
                hfrH := rfl
                hfrS := rfl
                hfid := hfid
                hsret := hsret
                hregTargetH := by simp [fH']; rw [alistLookup_set_ne fH.regs dst targetReg _ hdst]; exact hrtH
                hregTargetS := by simp [fS']; rw [alistLookup_set_ne fS.regs dst targetReg _ hdst]; exact hrtS
                hregOther := by
                  intro r hrne
                  by_cases hdr : dst = r
                  · subst hdr
                    simp [fH', fS', alistLookup_set_same, hfid]
                    intro h; cases h
                  · simp [fH', fS', alistLookup_set_ne _ _ _ _ hdr]
                    exact hro r hrne
                hobjEq := by
                  rcases hobjEq with ⟨o, hoH, hoS, hoNA⟩
                  exact ⟨o, hoH, by simp [fS']; rw [alistLookup_set_ne fS.slots slot targetSlot obj hsl]; exact hoS, hoNA⟩
                hslotFresh := by simp [fH']; rw [alistLookup_set_ne fH.slots slot targetSlot obj hsl]; exact hsf
                hslotOther := by
                  intro s hsne
                  by_cases hss : slot = s
                  · subst hss; simp [fH', fS', alistLookup_set_same]
                  · simp [fH', fS', alistLookup_set_ne _ _ _ _ hss]; exact hso s hsne
                hheapOther := hho
                hheapNoAlias := hhna
                hframesNoAlias := by
                  rcases hfna with ⟨hf1, hfr1⟩
                  exact ⟨alistSet_preserves_prop hf1 (hobjFields _ (fun _ h => by cases h)), hfr1⟩
                hzdH := hzdH'
                hzdS := hzdS'
              }⟩
  | initSret _ _ _ =>
      exact False.elim hnesc
  | loadField dst ptrReg idx =>
      simp [NonEscapingInstr] at hnesc
      simp [stepInstr, hfrH] at hstepH
      by_cases hpt : ptrReg = targetReg
      · subst ptrReg
        rcases hobjEq with ⟨obj, hoH, hoS, hoNA⟩
        simp [hrtH, hoH] at hstepH
        cases hget : listGet obj.fields idx with
        | none => simp [hget] at hstepH
        | some v =>
            simp [hget] at hstepH
            cases hstepH
            have hreadS : readFrameSlot (fS :: rest) fS.fid targetSlot = some obj := by
              simp [readFrameSlot, findFrame, hoS]
            have hvSafeH : ValSafe (fH :: rest) stH.heap fH.fid v := by
              have hvh := aggFields_get_prop (alistLookup_prop (P := AggFieldsProp (HeapValSafe stH.heap)) hheapH hoH) hget
              cases v with
              | imm _ => trivial
              | heapPtr a => exact hvh
              | stackPtr _ _ => exact False.elim hvh
            have hvSafeS : ValSafe (fS :: rest) stS.heap fS.fid v :=
              aggFields_get_prop (alistLookup_prop hslotsS hoS) hget
            refine ⟨{ stS with frames := { fS with regs := alistSet fS.regs dst v } :: rest }, ?_, ?_⟩
            · simp [stepInstr, hfrS, hrtS, hreadS, hget]
            · refine ⟨{
                topH := { fH with regs := alistSet fH.regs dst v }
                topS := { fS with regs := alistSet fS.regs dst v }
                restFrames := rest
                hfrH := rfl
                hfrS := rfl
                hfid := hfid
                hsret := hsret
                hregTargetH := by rw [alistLookup_set_ne fH.regs dst targetReg _ hnesc]; exact hrtH
                hregTargetS := by rw [alistLookup_set_ne fS.regs dst targetReg _ hnesc]; exact hrtS
                hregOther := by
                  intro r hrne
                  by_cases hdr : dst = r
                  · subst hdr
                    rw [alistLookup_set_same, alistLookup_set_same]
                    exact ⟨rfl, fun v' hv' => by cases hv'; exact listGet_prop hoNA hget⟩
                  · rw [alistLookup_set_ne _ _ _ _ hdr, alistLookup_set_ne _ _ _ _ hdr]
                    exact hro r hrne
                hobjEq := ⟨obj, hoH, hoS, hoNA⟩
                hslotFresh := hsf
                hslotOther := hso
                hheapOther := hho
                hheapNoAlias := hhna
                hframesNoAlias := hfna
                hzdH := ⟨hordH, hheapH, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsH) ((valSafe_top_regs_update).2 hvSafeH),
                    alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsH,
                    by cases hsd : fH.sretDest with
                       | none => trivial
                       | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretH ⊢; exact ⟨hsretH.1, (liveSlot_top_regs_update).2 hsretH.2⟩⟩,
                    allFramesSafe_top_regs_update hallRestH⟩⟩
                hzdS := ⟨hordS, hheapS, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsS) ((valSafe_top_regs_update).2 hvSafeS),
                    alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsS,
                    by cases hsd : fS.sretDest with
                       | none => trivial
                       | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretS ⊢; exact ⟨hsretS.1, (liveSlot_top_regs_update).2 hsretS.2⟩⟩,
                    allFramesSafe_top_regs_update hallRestS⟩⟩
              }⟩
      · have hpeq := (hro ptrReg hpt).1
        have hpna := (hro ptrReg hpt).2
        cases hp : alistLookup fH.regs ptrReg with
        | none => simp [hp] at hstepH
        | some vp =>
            have hpS : alistLookup fS.regs ptrReg = some vp := by rw [← hpeq, hp]
            cases vp with
            | imm _ => simp [hp] at hstepH
            | heapPtr addr =>
                have hane : addr ≠ targetAddr := by
                  intro heq
                  exact hpna (.heapPtr addr) hp (congrArg Val.heapPtr heq)
                cases ho : alistLookup stH.heap addr with
                | none => simp [hp, ho] at hstepH
                | some obj =>
                    have hoS : alistLookup stS.heap addr = some obj := by rw [hho addr hane, ho]
                    cases hget : listGet obj.fields idx with
                    | none => simp [hp, ho, hget] at hstepH
                    | some v =>
                        simp [hp, ho, hget] at hstepH
                        cases hstepH
                        have hvSafeH : ValSafe (fH :: rest) stH.heap fH.fid v := by
                          have hvh := aggFields_get_prop (alistLookup_prop (P := AggFieldsProp (HeapValSafe stH.heap)) hheapH ho) hget
                          cases v with
                          | imm _ => trivial
                          | heapPtr a => exact hvh
                          | stackPtr _ _ => exact False.elim hvh
                        have hvSafeS : ValSafe (fS :: rest) stS.heap fS.fid v := by
                          have hvh := aggFields_get_prop (alistLookup_prop (P := AggFieldsProp (HeapValSafe stS.heap)) hheapS hoS) hget
                          cases v with
                          | imm _ => trivial
                          | heapPtr a => exact hvh
                          | stackPtr _ _ => exact False.elim hvh
                        have hvNA : NoAliasVal targetAddr v :=
                          aggFields_get_prop (alistLookup_prop hhna hoS) hget
                        refine ⟨{ stS with frames := { fS with regs := alistSet fS.regs dst v } :: rest }, ?_, ?_⟩
                        · simp [stepInstr, hfrS, hpS, hoS, hget]
                        · refine ⟨{
                            topH := { fH with regs := alistSet fH.regs dst v }
                            topS := { fS with regs := alistSet fS.regs dst v }
                            restFrames := rest
                            hfrH := rfl
                            hfrS := rfl
                            hfid := hfid
                            hsret := hsret
                            hregTargetH := by rw [alistLookup_set_ne fH.regs dst targetReg _ hnesc]; exact hrtH
                            hregTargetS := by rw [alistLookup_set_ne fS.regs dst targetReg _ hnesc]; exact hrtS
                            hregOther := by
                              intro r hrne
                              by_cases hdr : dst = r
                              · subst hdr
                                rw [alistLookup_set_same, alistLookup_set_same]
                                exact ⟨rfl, fun v' hv' => by cases hv'; exact hvNA⟩
                              · rw [alistLookup_set_ne _ _ _ _ hdr, alistLookup_set_ne _ _ _ _ hdr]
                                exact hro r hrne
                            hobjEq := hobjEq
                            hslotFresh := hsf
                            hslotOther := hso
                            hheapOther := hho
                            hheapNoAlias := hhna
                            hframesNoAlias := hfna
                            hzdH := ⟨hordH, hheapH, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsH) ((valSafe_top_regs_update).2 hvSafeH),
                                alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsH,
                                by cases hsd : fH.sretDest with
                                   | none => trivial
                                   | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretH ⊢; exact ⟨hsretH.1, (liveSlot_top_regs_update).2 hsretH.2⟩⟩,
                                allFramesSafe_top_regs_update hallRestH⟩⟩
                            hzdS := ⟨hordS, hheapS, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsS) ((valSafe_top_regs_update).2 hvSafeS),
                                alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsS,
                                by cases hsd : fS.sretDest with
                                   | none => trivial
                                   | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretS ⊢; exact ⟨hsretS.1, (liveSlot_top_regs_update).2 hsretS.2⟩⟩,
                                allFramesSafe_top_regs_update hallRestS⟩⟩
                          }⟩
            | stackPtr fid' slot' =>
                cases ho : readFrameSlot (fH :: rest) fid' slot' with
                | none => simp [hp, ho] at hstepH
                | some obj =>
                    have hnotTarget : fid' ≠ fH.fid ∨ slot' ≠ targetSlot := by
                      by_cases h1 : fid' = fH.fid
                      · by_cases h2 : slot' = targetSlot
                        · subst fid'; subst slot'
                          simp [readFrameSlot, findFrame, hsf] at ho
                        · exact Or.inr h2
                      · exact Or.inl h1
                    have hoS : readFrameSlot (fS :: rest) fid' slot' = some obj := by
                      rw [readFrameSlot_sim_other hfid hso hnotTarget, ho]
                    cases hget : listGet obj.fields idx with
                    | none => simp [hp, ho, hget] at hstepH
                    | some v =>
                        simp [hp, ho, hget] at hstepH
                        cases hstepH
                        have hpSafeH := alistLookup_prop hregsH hp
                        have hpSafeS := alistLookup_prop hregsS hpS
                        have hvSafeH : ValSafe (fH :: rest) stH.heap fH.fid v := by
                          rcases hpSafeH with ⟨hle, _⟩
                          unfold readFrameSlot at ho
                          cases hff : findFrame (fH :: rest) fid' with
                          | none => simp [hff] at ho
                          | some f' =>
                              simp [hff] at ho
                              have hallFullH : AllFramesSafe (fH :: rest) stH.heap (fH :: rest) := ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩
                              rcases allFramesSafe_findFrame hallFullH hff with ⟨⟨_, hs', _⟩, hfeq⟩
                              have hv1 := aggFields_get_prop (alistLookup_prop hs' ho) hget
                              rw [hfeq] at hv1
                              exact valSafe_mono_fid hle hv1
                        have hvSafeS : ValSafe (fS :: rest) stS.heap fS.fid v := by
                          rcases hpSafeS with ⟨hle, _⟩
                          unfold readFrameSlot at hoS
                          cases hff : findFrame (fS :: rest) fid' with
                          | none => simp [hff] at hoS
                          | some f' =>
                              simp [hff] at hoS
                              have hallFullS : AllFramesSafe (fS :: rest) stS.heap (fS :: rest) := ⟨⟨hregsS, hslotsS, hsretS⟩, hallRestS⟩
                              rcases allFramesSafe_findFrame hallFullS hff with ⟨⟨_, hs', _⟩, hfeq⟩
                              have hv1 := aggFields_get_prop (alistLookup_prop hs' hoS) hget
                              rw [hfeq] at hv1
                              exact valSafe_mono_fid hle hv1
                        have hvNA : NoAliasVal targetAddr v := by
                          unfold readFrameSlot at ho
                          cases hff : findFrame (fH :: rest) fid' with
                          | none => simp [hff] at ho
                          | some f' =>
                              simp [hff] at ho
                              exact aggFields_get_prop (alistLookup_prop (framesSlotsNoAlias_findFrame hfna hff) ho) hget
                        refine ⟨{ stS with frames := { fS with regs := alistSet fS.regs dst v } :: rest }, ?_, ?_⟩
                        · simp [stepInstr, hfrS, hpS, hoS, hget]
                        · refine ⟨{
                            topH := { fH with regs := alistSet fH.regs dst v }
                            topS := { fS with regs := alistSet fS.regs dst v }
                            restFrames := rest
                            hfrH := rfl
                            hfrS := rfl
                            hfid := hfid
                            hsret := hsret
                            hregTargetH := by rw [alistLookup_set_ne fH.regs dst targetReg _ hnesc]; exact hrtH
                            hregTargetS := by rw [alistLookup_set_ne fS.regs dst targetReg _ hnesc]; exact hrtS
                            hregOther := by
                              intro r hrne
                              by_cases hdr : dst = r
                              · subst hdr
                                rw [alistLookup_set_same, alistLookup_set_same]
                                exact ⟨rfl, fun v' hv' => by cases hv'; exact hvNA⟩
                              · rw [alistLookup_set_ne _ _ _ _ hdr, alistLookup_set_ne _ _ _ _ hdr]
                                exact hro r hrne
                            hobjEq := hobjEq
                            hslotFresh := hsf
                            hslotOther := hso
                            hheapOther := hho
                            hheapNoAlias := hhna
                            hframesNoAlias := hfna
                            hzdH := ⟨hordH, hheapH, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsH) ((valSafe_top_regs_update).2 hvSafeH),
                                alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsH,
                                by cases hsd : fH.sretDest with
                                   | none => trivial
                                   | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretH ⊢; exact ⟨hsretH.1, (liveSlot_top_regs_update).2 hsretH.2⟩⟩,
                                allFramesSafe_top_regs_update hallRestH⟩⟩
                            hzdS := ⟨hordS, hheapS, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsS) ((valSafe_top_regs_update).2 hvSafeS),
                                alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsS,
                                by cases hsd : fS.sretDest with
                                   | none => trivial
                                   | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretS ⊢; exact ⟨hsretS.1, (liveSlot_top_regs_update).2 hsretS.2⟩⟩,
                                allFramesSafe_top_regs_update hallRestS⟩⟩
                          }⟩
  | storeField ptrReg idx valReg =>
      simp [NonEscapingInstr] at hnesc
      simp [stepInstr, hfrH] at hstepH
      have hveq := (hro valReg hnesc).1
      have hvna := (hro valReg hnesc).2
      cases hv : alistLookup fH.regs valReg with
      | none =>
          cases hp0 : alistLookup fH.regs ptrReg <;> simp [hp0, hv] at hstepH
      | some v =>
          have hvS : alistLookup fS.regs valReg = some v := by rw [← hveq, hv]
          have hvNA : NoAliasVal targetAddr v := hvna v hv
          have hvSafeH : ValSafe (fH :: rest) stH.heap fH.fid v := alistLookup_prop hregsH hv
          have hvSafeS : ValSafe (fS :: rest) stS.heap fS.fid v := alistLookup_prop hregsS hvS
          by_cases hpt : ptrReg = targetReg
          · subst ptrReg
            rcases hobjEq with ⟨obj, hoH, hoS, hoNA⟩
            simp [hrtH, hv] at hstepH
            cases v with
            | stackPtr _ _ => simp at hstepH
            | imm n =>
                simp [hoH] at hstepH
                cases hset : listSet obj.fields idx (.imm n) with
                | none => simp [hset] at hstepH
                | some fields' =>
                    simp [hset] at hstepH
                    cases hstepH
                    let obj' : AggObj := { obj with fields := fields' }
                    have hreadS : readFrameSlot (fS :: rest) fS.fid targetSlot = some obj := by
                      simp [readFrameSlot, findFrame, hoS]
                    have hupdS : updateFrameSlot (fS :: rest) fS.fid targetSlot obj' =
                        some ({ fS with slots := alistSet fS.slots targetSlot obj' } :: rest) := by
                      simp [updateFrameSlot]
                    have hobjSafeH : AggFieldsProp (HeapValSafe (alistSet stH.heap targetAddr obj')) obj' :=
                      aggFields_set_prop (aggFields_mono (fun _ x => heapValSafe_heap_extend x) (alistLookup_prop hheapH hoH)) hset trivial
                    have hobjSafeS : AggFieldsProp (ValSafe ({ fS with slots := alistSet fS.slots targetSlot obj' } :: rest) stS.heap fS.fid) obj' :=
                      aggFields_set_prop (aggFields_mono (fun _ x => valSafe_top_slot_extend (newSlot := targetSlot) (obj := obj') x) (alistLookup_prop hslotsS hoS)) hset trivial
                    refine ⟨{ stS with frames := { fS with slots := alistSet fS.slots targetSlot obj' } :: rest }, ?_, ?_⟩
                    · simp [stepInstr, hfrS, hrtS, hvS, valDominatesFrame, hreadS, hset, hupdS, obj']
                    · refine ⟨{
                        topH := fH
                        topS := { fS with slots := alistSet fS.slots targetSlot obj' }
                        restFrames := rest
                        hfrH := rfl
                        hfrS := rfl
                        hfid := hfid
                        hsret := hsret
                        hregTargetH := hrtH
                        hregTargetS := hrtS
                        hregOther := hro
                        hobjEq := ⟨obj', alistLookup_set_same stH.heap targetAddr obj', alistLookup_set_same fS.slots targetSlot obj',
                            listSet_preserves_prop hoNA hvNA hset⟩
                        hslotFresh := hsf
                        hslotOther := by
                          intro s hsne
                          rw [alistLookup_set_ne fS.slots targetSlot s obj' (Ne.symm hsne)]
                          exact hso s hsne
                        hheapOther := by
                          intro a hane
                          rw [alistLookup_set_ne stH.heap targetAddr a obj' (Ne.symm hane)]
                          exact hho a hane
                        hheapNoAlias := hhna
                        hframesNoAlias := hfna
                        hzdH := ⟨hordH, alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => heapValSafe_heap_extend x) ho) hheapH) hobjSafeH,
                            allFramesSafe_heap_extend ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩⟩
                        hzdS := ⟨hordS, hheapS, ⟨⟨alistValuesProp_mono (fun _ x => valSafe_top_slot_extend (newSlot := targetSlot) (obj := obj') x) hregsS,
                            alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => valSafe_top_slot_extend (newSlot := targetSlot) (obj := obj') x) ho) hslotsS) hobjSafeS,
                            by cases hsd : fS.sretDest with
                               | none => trivial
                               | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretS ⊢; exact ⟨hsretS.1, liveSlot_top_slot_extend hsretS.2⟩⟩,
                            allFramesSafe_top_slot_extend hallRestS⟩⟩
                      }⟩
            | heapPtr a2 =>
                simp [hoH] at hstepH
                cases hset : listSet obj.fields idx (.heapPtr a2) with
                | none => simp [hset] at hstepH
                | some fields' =>
                    simp [hset] at hstepH
                    cases hstepH
                    let obj' : AggObj := { obj with fields := fields' }
                    have hreadS : readFrameSlot (fS :: rest) fS.fid targetSlot = some obj := by
                      simp [readFrameSlot, findFrame, hoS]
                    have hupdS : updateFrameSlot (fS :: rest) fS.fid targetSlot obj' =
                        some ({ fS with slots := alistSet fS.slots targetSlot obj' } :: rest) := by
                      simp [updateFrameSlot]
                    have hobjSafeH : AggFieldsProp (HeapValSafe (alistSet stH.heap targetAddr obj')) obj' :=
                      aggFields_set_prop (aggFields_mono (fun _ x => heapValSafe_heap_extend x) (alistLookup_prop hheapH hoH)) hset (liveAddr_heap_extend hvSafeH)
                    have hobjSafeS : AggFieldsProp (ValSafe ({ fS with slots := alistSet fS.slots targetSlot obj' } :: rest) stS.heap fS.fid) obj' :=
                      aggFields_set_prop (aggFields_mono (fun _ x => valSafe_top_slot_extend (newSlot := targetSlot) (obj := obj') x) (alistLookup_prop hslotsS hoS)) hset (valSafe_top_slot_extend (newSlot := targetSlot) (obj := obj') hvSafeS)
                    refine ⟨{ stS with frames := { fS with slots := alistSet fS.slots targetSlot obj' } :: rest }, ?_, ?_⟩
                    · simp [stepInstr, hfrS, hrtS, hvS, valDominatesFrame, hreadS, hset, hupdS, obj']
                    · refine ⟨{
                        topH := fH
                        topS := { fS with slots := alistSet fS.slots targetSlot obj' }
                        restFrames := rest
                        hfrH := rfl
                        hfrS := rfl
                        hfid := hfid
                        hsret := hsret
                        hregTargetH := hrtH
                        hregTargetS := hrtS
                        hregOther := hro
                        hobjEq := ⟨obj', alistLookup_set_same stH.heap targetAddr obj', alistLookup_set_same fS.slots targetSlot obj',
                            listSet_preserves_prop hoNA hvNA hset⟩
                        hslotFresh := hsf
                        hslotOther := by
                          intro s hsne
                          rw [alistLookup_set_ne fS.slots targetSlot s obj' (Ne.symm hsne)]
                          exact hso s hsne
                        hheapOther := by
                          intro a hane
                          rw [alistLookup_set_ne stH.heap targetAddr a obj' (Ne.symm hane)]
                          exact hho a hane
                        hheapNoAlias := hhna
                        hframesNoAlias := hfna
                        hzdH := ⟨hordH, alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => heapValSafe_heap_extend x) ho) hheapH) hobjSafeH,
                            allFramesSafe_heap_extend ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩⟩
                        hzdS := ⟨hordS, hheapS, ⟨⟨alistValuesProp_mono (fun _ x => valSafe_top_slot_extend (newSlot := targetSlot) (obj := obj') x) hregsS,
                            alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => valSafe_top_slot_extend (newSlot := targetSlot) (obj := obj') x) ho) hslotsS) hobjSafeS,
                            by cases hsd : fS.sretDest with
                               | none => trivial
                               | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretS ⊢; exact ⟨hsretS.1, liveSlot_top_slot_extend hsretS.2⟩⟩,
                            allFramesSafe_top_slot_extend hallRestS⟩⟩
                      }⟩
          · have hpeq := (hro ptrReg hpt).1
            have hpna := (hro ptrReg hpt).2
            cases hp : alistLookup fH.regs ptrReg with
            | none => simp [hp, hv] at hstepH
            | some vp =>
                have hpS : alistLookup fS.regs ptrReg = some vp := by rw [← hpeq, hp]
                cases vp with
                | imm _ => simp [hp, hv] at hstepH
                | heapPtr addr =>
                    have hane : addr ≠ targetAddr := by
                      intro heq
                      exact hpna (.heapPtr addr) hp (congrArg Val.heapPtr heq)
                    cases v with
                    | stackPtr _ _ => simp [hp, hv] at hstepH
                    | imm n =>
                        cases ho : alistLookup stH.heap addr with
                        | none => simp [hp, hv, ho] at hstepH
                        | some obj =>
                            have hoS : alistLookup stS.heap addr = some obj := by rw [hho addr hane, ho]
                            cases hset : listSet obj.fields idx (.imm n) with
                            | none => simp [hp, hv, ho, hset] at hstepH
                            | some fields' =>
                                simp [hp, hv, ho, hset] at hstepH
                                cases hstepH
                                let obj' : AggObj := { obj with fields := fields' }
                                have hobjSafeH : AggFieldsProp (HeapValSafe (alistSet stH.heap addr obj')) obj' :=
                                  aggFields_set_prop (aggFields_mono (fun _ x => heapValSafe_heap_extend x) (alistLookup_prop hheapH ho)) hset trivial
                                have hobjSafeS : AggFieldsProp (HeapValSafe (alistSet stS.heap addr obj')) obj' :=
                                  aggFields_set_prop (aggFields_mono (fun _ x => heapValSafe_heap_extend x) (alistLookup_prop hheapS hoS)) hset trivial
                                have hobjNA : AggFieldsProp (NoAliasVal targetAddr) obj' :=
                                  aggFields_set_prop (alistLookup_prop hhna hoS) hset hvNA
                                refine ⟨{ stS with heap := alistSet stS.heap addr obj' }, ?_, ?_⟩
                                · simp [stepInstr, hfrS, hpS, hvS, hoS, hset, obj']
                                · refine ⟨{
                                    topH := fH
                                    topS := fS
                                    restFrames := rest
                                    hfrH := rfl
                                    hfrS := hfrS
                                    hfid := hfid
                                    hsret := hsret
                                    hregTargetH := hrtH
                                    hregTargetS := hrtS
                                    hregOther := hro
                                    hobjEq := by
                                      rcases hobjEq with ⟨o, ho1, ho2, ho3⟩
                                      exact ⟨o, by rw [alistLookup_set_ne stH.heap addr targetAddr obj' hane]; exact ho1, ho2, ho3⟩
                                    hslotFresh := hsf
                                    hslotOther := hso
                                    hheapOther := by
                                      intro a ha
                                      by_cases haa : addr = a
                                      · subst haa; simp [alistLookup_set_same, obj']
                                      · rw [alistLookup_set_ne _ _ _ _ haa, alistLookup_set_ne _ _ _ _ haa]; exact hho a ha
                                    hheapNoAlias := alistSet_preserves_prop hhna hobjNA
                                    hframesNoAlias := hfna
                                    hzdH := ⟨hordH, alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => heapValSafe_heap_extend x) ho) hheapH) hobjSafeH,
                                        allFramesSafe_heap_extend ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩⟩
                                    hzdS := by
                                      unfold ZeroDanglingRefs
                                      simp [hfrS]
                                      exact ⟨hordS, alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => heapValSafe_heap_extend x) ho) hheapS) hobjSafeS,
                                        allFramesSafe_heap_extend ⟨⟨hregsS, hslotsS, hsretS⟩, hallRestS⟩⟩
                                  }⟩
                    | heapPtr a2 =>
                        cases ho : alistLookup stH.heap addr with
                        | none => simp [hp, hv, ho] at hstepH
                        | some obj =>
                            have hoS : alistLookup stS.heap addr = some obj := by rw [hho addr hane, ho]
                            cases hset : listSet obj.fields idx (.heapPtr a2) with
                            | none => simp [hp, hv, ho, hset] at hstepH
                            | some fields' =>
                                simp [hp, hv, ho, hset] at hstepH
                                cases hstepH
                                let obj' : AggObj := { obj with fields := fields' }
                                have hobjSafeH : AggFieldsProp (HeapValSafe (alistSet stH.heap addr obj')) obj' :=
                                  aggFields_set_prop (aggFields_mono (fun _ x => heapValSafe_heap_extend x) (alistLookup_prop hheapH ho)) hset (liveAddr_heap_extend hvSafeH)
                                have hobjSafeS : AggFieldsProp (HeapValSafe (alistSet stS.heap addr obj')) obj' :=
                                  aggFields_set_prop (aggFields_mono (fun _ x => heapValSafe_heap_extend x) (alistLookup_prop hheapS hoS)) hset (liveAddr_heap_extend hvSafeS)
                                have hobjNA : AggFieldsProp (NoAliasVal targetAddr) obj' :=
                                  aggFields_set_prop (alistLookup_prop hhna hoS) hset hvNA
                                refine ⟨{ stS with heap := alistSet stS.heap addr obj' }, ?_, ?_⟩
                                · simp [stepInstr, hfrS, hpS, hvS, hoS, hset, obj']
                                · refine ⟨{
                                    topH := fH
                                    topS := fS
                                    restFrames := rest
                                    hfrH := rfl
                                    hfrS := hfrS
                                    hfid := hfid
                                    hsret := hsret
                                    hregTargetH := hrtH
                                    hregTargetS := hrtS
                                    hregOther := hro
                                    hobjEq := by
                                      rcases hobjEq with ⟨o, ho1, ho2, ho3⟩
                                      exact ⟨o, by rw [alistLookup_set_ne stH.heap addr targetAddr obj' hane]; exact ho1, ho2, ho3⟩
                                    hslotFresh := hsf
                                    hslotOther := hso
                                    hheapOther := by
                                      intro a ha
                                      by_cases haa : addr = a
                                      · subst haa; simp [alistLookup_set_same, obj']
                                      · rw [alistLookup_set_ne _ _ _ _ haa, alistLookup_set_ne _ _ _ _ haa]; exact hho a ha
                                    hheapNoAlias := alistSet_preserves_prop hhna hobjNA
                                    hframesNoAlias := hfna
                                    hzdH := ⟨hordH, alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => heapValSafe_heap_extend x) ho) hheapH) hobjSafeH,
                                        allFramesSafe_heap_extend ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩⟩
                                    hzdS := by
                                      unfold ZeroDanglingRefs
                                      simp [hfrS]
                                      exact ⟨hordS, alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => heapValSafe_heap_extend x) ho) hheapS) hobjSafeS,
                                        allFramesSafe_heap_extend ⟨⟨hregsS, hslotsS, hsretS⟩, hallRestS⟩⟩
                                  }⟩
                | stackPtr fid' slot' =>
                    simp [hp, hv] at hstepH
                    cases hdom : valDominatesFrame fid' v with
                    | false => simp [hdom] at hstepH
                    | true =>
                      cases ho : readFrameSlot (fH :: rest) fid' slot' with
                      | none => simp [hdom, ho] at hstepH
                      | some obj =>
                          have hnotTarget : fid' ≠ fH.fid ∨ slot' ≠ targetSlot := by
                            by_cases h1 : fid' = fH.fid
                            · by_cases h2 : slot' = targetSlot
                              · subst fid'; subst slot'
                                simp [readFrameSlot, findFrame, hsf] at ho
                              · exact Or.inr h2
                            · exact Or.inl h1
                          have hoS : readFrameSlot (fS :: rest) fid' slot' = some obj := by
                            rw [readFrameSlot_sim_other hfid hso hnotTarget, ho]
                          cases hset : listSet obj.fields idx v with
                          | none => simp [hdom, ho, hset] at hstepH
                          | some fields' =>
                              simp [hdom, ho, hset] at hstepH
                              let obj' : AggObj := { obj with fields := fields' }
                              cases hupdH : updateFrameSlot (fH :: rest) fid' slot' obj' with
                              | none => simp [obj', hupdH] at hstepH
                              | some fsH' =>
                                  simp [obj', hupdH] at hstepH
                                  cases hstepH
                                  by_cases htop : fH.fid = fid'
                                  · subst fid'
                                    have hsne : slot' ≠ targetSlot := by
                                      rcases hnotTarget with h1 | h2
                                      · exact False.elim (h1 rfl)
                                      · exact h2
                                    simp [updateFrameSlot] at hupdH
                                    cases hupdH
                                    have hupdS : updateFrameSlot (fS :: rest) fH.fid slot' obj' =
                                        some ({ fS with slots := alistSet fS.slots slot' obj' } :: rest) := by
                                      simp [updateFrameSlot, hfid]
                                    have hoSafeH : AggFieldsProp (ValSafe (fH :: rest) stH.heap fH.fid) obj := by
                                      simp [readFrameSlot, findFrame] at ho
                                      exact alistLookup_prop hslotsH ho
                                    have hoSafeS : AggFieldsProp (ValSafe (fS :: rest) stS.heap fS.fid) obj := by
                                      simp [readFrameSlot, findFrame, hfid] at hoS
                                      exact alistLookup_prop hslotsS hoS
                                    have hobjSafeH : AggFieldsProp (ValSafe ({ fH with slots := alistSet fH.slots slot' obj' } :: rest) stH.heap fH.fid) obj' :=
                                      listSet_preserves_prop (listProp_mono (fun _ x => valSafe_top_slot_extend x) hoSafeH) (valSafe_top_slot_extend hvSafeH) hset
                                    have hobjSafeS : AggFieldsProp (ValSafe ({ fS with slots := alistSet fS.slots slot' obj' } :: rest) stS.heap fS.fid) obj' :=
                                      listSet_preserves_prop (listProp_mono (fun _ x => valSafe_top_slot_extend x) hoSafeS) (valSafe_top_slot_extend hvSafeS) hset
                                    have hobjNA : AggFieldsProp (NoAliasVal targetAddr) obj' := by
                                      simp [readFrameSlot, findFrame] at ho
                                      exact listSet_preserves_prop (alistLookup_prop (P := AggFieldsProp (NoAliasVal targetAddr)) hfna.1 ho) hvNA hset
                                    refine ⟨{ stS with frames := { fS with slots := alistSet fS.slots slot' obj' } :: rest }, ?_, ?_⟩
                                    · simp [stepInstr, hfrS, hpS, hvS, hdom, hoS, hset, hupdS, obj']
                                    · refine ⟨{
                                        topH := { fH with slots := alistSet fH.slots slot' obj' }
                                        topS := { fS with slots := alistSet fS.slots slot' obj' }
                                        restFrames := rest
                                        hfrH := rfl
                                        hfrS := rfl
                                        hfid := hfid
                                        hsret := hsret
                                        hregTargetH := hrtH
                                        hregTargetS := hrtS
                                        hregOther := hro
                                        hobjEq := by
                                          rcases hobjEq with ⟨o, ho1, ho2, ho3⟩
                                          exact ⟨o, ho1, by rw [alistLookup_set_ne fS.slots slot' targetSlot obj' hsne]; exact ho2, ho3⟩
                                        hslotFresh := by rw [alistLookup_set_ne fH.slots slot' targetSlot obj' hsne]; exact hsf
                                        hslotOther := by
                                          intro s hs
                                          by_cases hss : slot' = s
                                          · subst hss; simp [alistLookup_set_same]
                                          · rw [alistLookup_set_ne _ _ _ _ hss, alistLookup_set_ne _ _ _ _ hss]; exact hso s hs
                                        hheapOther := hho
                                        hheapNoAlias := hhna
                                        hframesNoAlias := ⟨alistSet_preserves_prop hfna.1 hobjNA, hfna.2⟩
                                        hzdH := ⟨hordH, hheapH, ⟨⟨alistValuesProp_mono (fun _ x => valSafe_top_slot_extend x) hregsH,
                                            alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => valSafe_top_slot_extend x) ho) hslotsH) hobjSafeH,
                                            by cases hsd : fH.sretDest with
                                               | none => trivial
                                               | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretH ⊢; exact ⟨hsretH.1, liveSlot_top_slot_extend hsretH.2⟩⟩,
                                            allFramesSafe_top_slot_extend hallRestH⟩⟩
                                        hzdS := ⟨hordS, hheapS, ⟨⟨alistValuesProp_mono (fun _ x => valSafe_top_slot_extend x) hregsS,
                                            alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => valSafe_top_slot_extend x) ho) hslotsS) hobjSafeS,
                                            by cases hsd : fS.sretDest with
                                               | none => trivial
                                               | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretS ⊢; exact ⟨hsretS.1, liveSlot_top_slot_extend hsretS.2⟩⟩,
                                            allFramesSafe_top_slot_extend hallRestS⟩⟩
                                      }⟩
                                  · have htopS : fS.fid ≠ fid' := by rw [hfid]; exact htop
                                    simp [updateFrameSlot, htop] at hupdH
                                    cases hupdR : updateFrameSlot rest fid' slot' obj' with
                                    | none => simp [hupdR] at hupdH
                                    | some rest' =>
                                        simp [hupdR] at hupdH
                                        cases hupdH
                                        have hupdAllH : updateFrameSlot (fH :: rest) fid' slot' obj' = some (fH :: rest') := by
                                          simp [updateFrameSlot, htop, hupdR]
                                        have hupdAllS : updateFrameSlot (fS :: rest) fid' slot' obj' = some (fS :: rest') := by
                                          simp [updateFrameSlot, htopS, hupdR]
                                        have hobjSafeH : AggFieldsProp (ValSafe (fH :: rest') stH.heap fid') obj' := by
                                          unfold readFrameSlot at ho
                                          cases hff : findFrame (fH :: rest) fid' with
                                          | none => simp [hff] at ho
                                          | some f' =>
                                              simp [hff] at ho
                                              have hallFullH : AllFramesSafe (fH :: rest) stH.heap (fH :: rest) := ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩
                                              rcases allFramesSafe_findFrame hallFullH hff with ⟨⟨_, hs', _⟩, hfeq⟩
                                              have hoSafe := alistLookup_prop hs' ho
                                              rw [hfeq] at hoSafe
                                              have hoSafe' := listProp_mono (fun _ x => valSafe_updateFrameSlot hupdAllH x) hoSafe
                                              have hvDom := valSafe_of_dominates (valSafe_updateFrameSlot hupdAllH hvSafeH) hdom
                                              exact listSet_preserves_prop hoSafe' hvDom hset
                                        have hobjSafeS : AggFieldsProp (ValSafe (fS :: rest') stS.heap fid') obj' := by
                                          unfold readFrameSlot at hoS
                                          cases hff : findFrame (fS :: rest) fid' with
                                          | none => simp [hff] at hoS
                                          | some f' =>
                                              simp [hff] at hoS
                                              have hallFullS : AllFramesSafe (fS :: rest) stS.heap (fS :: rest) := ⟨⟨hregsS, hslotsS, hsretS⟩, hallRestS⟩
                                              rcases allFramesSafe_findFrame hallFullS hff with ⟨⟨_, hs', _⟩, hfeq⟩
                                              have hoSafe := alistLookup_prop hs' hoS
                                              rw [hfeq] at hoSafe
                                              have hoSafe' := listProp_mono (fun _ x => valSafe_updateFrameSlot hupdAllS x) hoSafe
                                              have hvDom := valSafe_of_dominates (valSafe_updateFrameSlot hupdAllS hvSafeS) hdom
                                              exact listSet_preserves_prop hoSafe' hvDom hset
                                        have hobjNA : AggFieldsProp (NoAliasVal targetAddr) obj' := by
                                          unfold readFrameSlot at ho
                                          cases hff : findFrame (fH :: rest) fid' with
                                          | none => simp [hff] at ho
                                          | some f' =>
                                              simp [hff] at ho
                                              exact aggFields_set_prop (alistLookup_prop (framesSlotsNoAlias_findFrame hfna hff) ho) hset hvNA
                                        refine ⟨{ stS with frames := fS :: rest' }, ?_, ?_⟩
                                        · simp [stepInstr, hfrS, hpS, hvS, hdom, hoS, hset, hupdAllS, obj']
                                        · refine ⟨{
                                            topH := fH
                                            topS := fS
                                            restFrames := rest'
                                            hfrH := rfl
                                            hfrS := rfl
                                            hfid := hfid
                                            hsret := hsret
                                            hregTargetH := hrtH
                                            hregTargetS := hrtS
                                            hregOther := hro
                                            hobjEq := hobjEq
                                            hslotFresh := hsf
                                            hslotOther := hso
                                            hheapOther := hho
                                            hheapNoAlias := hhna
                                            hframesNoAlias := framesSlotsNoAlias_updateFrameSlot hfna hobjNA hupdAllH
                                            hzdH := ⟨updateFrameSlot_preserves_ordered hordH hupdAllH, hheapH,
                                                allFramesSafe_updateFrameSlot hupdAllH hupdAllH hobjSafeH ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩⟩
                                            hzdS := ⟨updateFrameSlot_preserves_ordered hordS hupdAllS, hheapS,
                                                allFramesSafe_updateFrameSlot hupdAllS hupdAllS hobjSafeS ⟨⟨hregsS, hslotsS, hsretS⟩, hallRestS⟩⟩
                                          }⟩

/-- Theorem 4.3 (Multi-Step Block Simulation):
    Any non-escaping basic block preserves `StackPromoSim` end-to-end. -/
theorem stackPromo_execBlock_sound
    {targetReg : Reg} {targetAddr : Addr} {targetSlot : Slot}
    {stH stS stH' : MachineState} {block : List Instr}
    (hsim : StackPromoSim targetReg targetAddr targetSlot stH stS)
    (hnesc : NonEscapingBlock targetReg targetSlot block)
    (hexecH : execBlock stH block = some stH') :
    ∃ stS', execBlock stS block = some stS' ∧
      StackPromoSim targetReg targetAddr targetSlot stH' stS' := by
  induction block generalizing stH stS with
  | nil =>
      simp [execBlock] at hexecH
      cases hexecH
      exact ⟨stS, rfl, hsim⟩
  | cons ins rest ih =>
      rcases hnesc with ⟨hins, hrest⟩
      simp [execBlock] at hexecH
      cases hstepH : stepInstr stH ins with
      | none => simp [hstepH] at hexecH
      | some stH1 =>
          simp [hstepH] at hexecH
          rcases stackPromo_step_sound hsim hins hstepH with ⟨stS1, hstepS, hsim1⟩
          rcases ih hsim1 hrest hexecH with ⟨stS', hexecS, hsim'⟩
          exact ⟨stS', by simp [execBlock, hstepS, hexecS], hsim'⟩

/-- Theorem 4.4 (Exact Return-Value Equivalence & Post-Pop Safety):
    For any return register `retReg ≠ targetReg`, the baseline and stack-promoted
    states observe the exact same return value, and popping the callee frame leaves
    both states with `ZeroDanglingRefs`. -/
theorem stackPromo_return_value_exact
    {targetReg retReg : Reg} {targetAddr : Addr} {targetSlot : Slot}
    {stH stS stH_pop stS_pop : MachineState}
    (hsim : StackPromoSim targetReg targetAddr targetSlot stH stS)
    (hne : retReg ≠ targetReg)
    (hpopH : popFrame stH = some stH_pop)
    (hpopS : popFrame stS = some stS_pop) :
    (∀ fH restH fS restS,
      stH.frames = fH :: restH → stS.frames = fS :: restS →
      alistLookup fH.regs retReg = alistLookup fS.regs retReg) ∧
    ZeroDanglingRefs stH_pop ∧
    ZeroDanglingRefs stS_pop := by
  rcases hsim with ⟨d⟩
  refine ⟨?_, popFrame_preserves_zeroDanglingRefs d.hzdH hpopH, popFrame_preserves_zeroDanglingRefs d.hzdS hpopS⟩
  intro fH restH fS restS h1 h2
  rw [d.hfrH] at h1
  rw [d.hfrS] at h2
  cases h1
  cases h2
  exact (d.hregOther retReg hne).1

/-! ## Section 5: Caller-Allocated `sret` Promotion Across Call/Return -/

/-- Simulation relation for caller-allocated `sret` promotion:
    the callee's heap allocation `targetAddr` in `stH` is placed directly into the
    caller's pre-allocated stack slot `(callerFid, sretSlot)` in `stS` where `callerFid < calleeFid`. -/
structure SretSimData (targetReg : Reg) (targetAddr : Addr) (callerFid : FrameId) (sretSlot : Slot)
    (stH stS : MachineState) where
  calleeH : Frame
  calleeS : Frame
  restH : List Frame
  restS : List Frame
  hfrH : stH.frames = calleeH :: restH
  hfrS : stS.frames = calleeS :: restS
  hfid : calleeS.fid = calleeH.fid
  hcallerLt : callerFid < calleeH.fid
  hsretDestS : calleeS.sretDest = some (callerFid, sretSlot)
  hregTargetH : alistLookup calleeH.regs targetReg = some (.heapPtr targetAddr)
  hregTargetS : alistLookup calleeS.regs targetReg = some (.stackPtr callerFid sretSlot)
  hregOther : ∀ r, r ≠ targetReg →
      alistLookup calleeH.regs r = alistLookup calleeS.regs r ∧
      (∀ v, alistLookup calleeH.regs r = some v → NoAliasVal targetAddr v)
  hobjEq : ∃ obj,
      alistLookup stH.heap targetAddr = some obj ∧
      readFrameSlot restS callerFid sretSlot = some obj ∧
      AggFieldsProp (NoAliasVal targetAddr) obj
  hheapOther : ∀ a, a ≠ targetAddr → alistLookup stS.heap a = alistLookup stH.heap a
  hzdH : ZeroDanglingRefs stH
  hzdS : ZeroDanglingRefs stS

def SretSim (targetReg : Reg) (targetAddr : Addr) (callerFid : FrameId) (sretSlot : Slot)
    (stH stS : MachineState) : Prop :=
  Nonempty (SretSimData targetReg targetAddr callerFid sretSlot stH stS)

/-- Restricted callee body instructions for `sret`-promoted return-value construction
    (pure scalar computation + reading/updating the `sret` aggregate fields). -/
def SretBodyInstr (targetReg : Reg) : Instr → Prop
  | .loadImm dst _ => dst ≠ targetReg
  | .addRegs dst r1 r2 => dst ≠ targetReg ∧ r1 ≠ targetReg ∧ r2 ≠ targetReg
  | .loadField dst ptrReg _ => dst ≠ targetReg ∧ ptrReg = targetReg
  | .storeField ptrReg _ valReg => ptrReg = targetReg ∧ valReg ≠ targetReg
  | _ => False

def SretBodyBlock (targetReg : Reg) : List Instr → Prop
  | [] => True
  | ins :: rest => SretBodyInstr targetReg ins ∧ SretBodyBlock targetReg rest

/-- Theorem 5.1 (`sret` Initialization Promotion Soundness):
    Replacing a callee's `allocHeap targetReg kind initVals` with `initSret targetReg kind initVals`
    writes the small aggregate directly into the caller's `(callerFid, sretSlot)` slot,
    establishing `SretSim` with zero heap allocations (`stS.heapAllocs = st.heapAllocs`). -/
theorem sretPromo_init_sound
    {st stH stS : MachineState}
    {targetReg : Reg} {callerFid : FrameId} {sretSlot : Slot}
    {kind : AggKind} {initVals : List Int}
    (hsmall : isSmallAgg kind = true)
    (hzd : ZeroDanglingRefs st)
    (hfresh : HeapFresh st)
    (hsretDest : ∀ f rest, st.frames = f :: rest → f.sretDest = some (callerFid, sretSlot))
    (hstepH : stepInstr st (.allocHeap targetReg kind initVals) = some stH)
    (hstepS : stepInstr st (.initSret targetReg kind initVals) = some stS) :
    SretSim targetReg st.nextAddr callerFid sretSlot stH stS ∧
    stS.heapAllocs = st.heapAllocs ∧
    stH.heapAllocs = st.heapAllocs + 1 := by
  cases hfr : st.frames with
  | nil => simp [stepInstr, hfr] at hstepH
  | cons f rest =>
      have hsd := hsretDest f rest hfr
      simp [stepInstr, hfr] at hstepH
      simp [stepInstr, hfr, hsmall, hsd] at hstepS
      cases hmk : mkInitAgg kind initVals with
      | none => simp [hmk] at hstepH
      | some obj =>
          simp [hmk] at hstepH hstepS
          cases hstepH
          have hobjFields : ∀ P : Val → Prop, (∀ n, P (.imm n)) → AggFieldsProp P obj := by
            intro P himm
            simp [mkInitAgg] at hmk
            rcases hmk with ⟨_, hmkEq⟩
            cases hmkEq
            exact listProp_map_imm himm initVals
          rcases hzd with ⟨hord, hheap, hall⟩
          rw [hfr] at hord hall
          rcases hall with ⟨⟨hregs_f, hslots_f, hsret_f⟩, hall_rest⟩
          simp [hsd] at hsret_f
          rcases hsret_f with ⟨hcallerLt, hliveCaller⟩
          have hneTop : f.fid ≠ callerFid := Nat.ne_of_gt hcallerLt
          cases hupdR : updateFrameSlot rest callerFid sretSlot obj with
          | none => simp [updateFrameSlot, hneTop, hupdR] at hstepS
          | some rest' =>
              simp [updateFrameSlot, hneTop, hupdR] at hstepS
              cases hstepS
              have hupdAll : updateFrameSlot (f :: rest) callerFid sretSlot obj = some (f :: rest') := by
                simp [updateFrameSlot, hneTop, hupdR]
              have hzdH : ZeroDanglingRefs {
                  frames := { f with regs := alistSet f.regs targetReg (.heapPtr st.nextAddr) } :: rest
                  heap := alistSet st.heap st.nextAddr obj
                  nextAddr := st.nextAddr + 1
                  heapAllocs := st.heapAllocs + 1 } := by
                refine ⟨hord, ?_, ?_⟩
                · exact alistSet_preserves_prop
                    (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => heapValSafe_heap_extend hv) ho) hheap)
                    (hobjFields _ (fun _ => trivial))
                · refine ⟨⟨alistSet_preserves_prop
                      (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 (valSafe_heap_extend hv)) hregs_f)
                      ⟨obj, alistLookup_set_same st.heap st.nextAddr obj⟩,
                    alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 (valSafe_heap_extend hv)) ho) hslots_f,
                    by simp [hsd]; exact ⟨hcallerLt, (liveSlot_top_regs_update).2 hliveCaller⟩⟩,
                    allFramesSafe_top_regs_update (allFramesSafe_heap_extend hall_rest)⟩
              have hzdMid : ZeroDanglingRefs { st with frames := f :: rest' } := by
                refine ⟨updateFrameSlot_preserves_ordered hord hupdAll, hheap, ?_⟩
                exact allFramesSafe_updateFrameSlot hupdAll hupdAll (hobjFields _ (fun _ => trivial))
                  ⟨⟨hregs_f, hslots_f, by simp [hsd]; exact ⟨hcallerLt, hliveCaller⟩⟩, hall_rest⟩
              rcases hzdMid with ⟨hordS, _, ⟨⟨hregsM, hslotsM, hsretM⟩, hallRestM⟩⟩
              have hreadRest' : readFrameSlot rest' callerFid sretSlot = some obj :=
                readFrameSlot_updateFrameSlot_same hupdR
              have hliveS : LiveSlot ({ f with regs := alistSet f.regs targetReg (.stackPtr callerFid sretSlot) } :: rest') callerFid sretSlot := by
                refine ⟨obj, ?_⟩
                simp [readFrameSlot, findFrame, hneTop]
                exact hreadRest'
              have hzdS : ZeroDanglingRefs { st with frames := { f with regs := alistSet f.regs targetReg (.stackPtr callerFid sretSlot) } :: rest' } := by
                refine ⟨hordS, hheap, ⟨⟨alistSet_preserves_prop
                    (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsM)
                    ⟨Nat.le_of_lt hcallerLt, hliveS⟩,
                  alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsM,
                  by simp [hsd] at hsretM ⊢; exact ⟨hsretM.1, (liveSlot_top_regs_update).2 hsretM.2⟩⟩,
                  allFramesSafe_top_regs_update hallRestM⟩⟩
              refine ⟨?_, rfl, rfl⟩
              refine ⟨{
                calleeH := { f with regs := alistSet f.regs targetReg (.heapPtr st.nextAddr) }
                calleeS := { f with regs := alistSet f.regs targetReg (.stackPtr callerFid sretSlot) }
                restH := rest
                restS := rest'
                hfrH := rfl
                hfrS := rfl
                hfid := rfl
                hcallerLt := hcallerLt
                hsretDestS := hsd
                hregTargetH := alistLookup_set_same f.regs targetReg (.heapPtr st.nextAddr)
                hregTargetS := alistLookup_set_same f.regs targetReg (.stackPtr callerFid sretSlot)
                hregOther := by
                  intro r hne
                  have hne' : targetReg ≠ r := Ne.symm hne
                  rw [alistLookup_set_ne f.regs targetReg r _ hne', alistLookup_set_ne f.regs targetReg r _ hne']
                  exact ⟨rfl, fun v hv => noAlias_of_heapFresh hfresh (alistLookup_prop hregs_f hv)⟩
                hobjEq := ⟨obj, alistLookup_set_same st.heap st.nextAddr obj, hreadRest', hobjFields _ (fun _ h => by cases h)⟩
                hheapOther := by
                  intro a hane
                  exact (alistLookup_set_ne st.heap st.nextAddr a obj (Ne.symm hane)).symm
                hzdH := hzdH
                hzdS := hzdS
              }⟩

/-- Theorem 5.2 (`sret` Single-Step Simulation):
    Every `SretBodyInstr` preserves `SretSim` in lockstep. -/
theorem sretPromo_step_sound
    {targetReg : Reg} {targetAddr : Addr} {callerFid : FrameId} {sretSlot : Slot}
    {stH stS stH' : MachineState} {ins : Instr}
    (hsim : SretSim targetReg targetAddr callerFid sretSlot stH stS)
    (hbody : SretBodyInstr targetReg ins)
    (hstepH : stepInstr stH ins = some stH') :
    ∃ stS', stepInstr stS ins = some stS' ∧
      SretSim targetReg targetAddr callerFid sretSlot stH' stS' := by
  rcases hsim with ⟨⟨cH, cS, restH, restS, hfrH, hfrS, hfid, hclt, hsdS, hrtH, hrtS, hro, hobjEq, hho, hzdH, hzdS⟩⟩
  rcases hzdH with ⟨hordH, hheapH, hallH⟩
  rcases hzdS with ⟨hordS, hheapS, hallS⟩
  rw [hfrH] at hordH hallH
  rw [hfrS] at hordS hallS
  rcases hallH with ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩
  rcases hallS with ⟨⟨hregsS, hslotsS, hsretS⟩, hallRestS⟩
  have hneTopS : cS.fid ≠ callerFid := by rw [hfid]; exact Nat.ne_of_gt hclt
  cases ins with
  | loadImm dst n =>
      simp [SretBodyInstr] at hbody
      simp [stepInstr, hfrH] at hstepH
      cases hstepH
      refine ⟨{ stS with frames := { cS with regs := alistSet cS.regs dst (.imm n) } :: restS }, ?_, ?_⟩
      · simp [stepInstr, hfrS]
      · refine ⟨{
          calleeH := { cH with regs := alistSet cH.regs dst (.imm n) }
          calleeS := { cS with regs := alistSet cS.regs dst (.imm n) }
          restH := restH
          restS := restS
          hfrH := rfl
          hfrS := rfl
          hfid := hfid
          hcallerLt := hclt
          hsretDestS := hsdS
          hregTargetH := by rw [alistLookup_set_ne cH.regs dst targetReg _ hbody]; exact hrtH
          hregTargetS := by rw [alistLookup_set_ne cS.regs dst targetReg _ hbody]; exact hrtS
          hregOther := by
            intro r hrne
            by_cases hdr : dst = r
            · subst hdr
              rw [alistLookup_set_same, alistLookup_set_same]
              exact ⟨rfl, fun v hv => by cases hv; intro h; cases h⟩
            · rw [alistLookup_set_ne _ _ _ _ hdr, alistLookup_set_ne _ _ _ _ hdr]
              exact hro r hrne
          hobjEq := hobjEq
          hheapOther := hho
          hzdH := ⟨hordH, hheapH, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsH) trivial,
              alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsH,
              by cases hsd : cH.sretDest with
                 | none => trivial
                 | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretH ⊢; exact ⟨hsretH.1, (liveSlot_top_regs_update).2 hsretH.2⟩⟩,
              allFramesSafe_top_regs_update hallRestH⟩⟩
          hzdS := ⟨hordS, hheapS, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsS) trivial,
              alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsS,
              by simp [hsdS] at hsretS ⊢; exact ⟨hsretS.1, (liveSlot_top_regs_update).2 hsretS.2⟩⟩,
              allFramesSafe_top_regs_update hallRestS⟩⟩
        }⟩
  | addRegs dst r1 r2 =>
      rcases hbody with ⟨hdst, hr1, hr2⟩
      simp [stepInstr, hfrH] at hstepH
      have h1eq := (hro r1 hr1).1
      have h2eq := (hro r2 hr2).1
      cases h1 : alistLookup cH.regs r1 with
      | none => simp [h1] at hstepH
      | some v1 =>
          cases v1 with
          | imm a =>
              cases h2 : alistLookup cH.regs r2 with
              | none => simp [h1, h2] at hstepH
              | some v2 =>
                  cases v2 with
                  | imm b =>
                      simp [h1, h2] at hstepH
                      cases hstepH
                      have h1S : alistLookup cS.regs r1 = some (.imm a) := by rw [← h1eq, h1]
                      have h2S : alistLookup cS.regs r2 = some (.imm b) := by rw [← h2eq, h2]
                      refine ⟨{ stS with frames := { cS with regs := alistSet cS.regs dst (.imm (a + b)) } :: restS }, ?_, ?_⟩
                      · simp [stepInstr, hfrS, h1S, h2S]
                      · refine ⟨{
                          calleeH := { cH with regs := alistSet cH.regs dst (.imm (a + b)) }
                          calleeS := { cS with regs := alistSet cS.regs dst (.imm (a + b)) }
                          restH := restH
                          restS := restS
                          hfrH := rfl
                          hfrS := rfl
                          hfid := hfid
                          hcallerLt := hclt
                          hsretDestS := hsdS
                          hregTargetH := by rw [alistLookup_set_ne cH.regs dst targetReg _ hdst]; exact hrtH
                          hregTargetS := by rw [alistLookup_set_ne cS.regs dst targetReg _ hdst]; exact hrtS
                          hregOther := by
                            intro r hrne
                            by_cases hdr : dst = r
                            · subst hdr
                              rw [alistLookup_set_same, alistLookup_set_same]
                              exact ⟨rfl, fun v hv => by cases hv; intro h; cases h⟩
                            · rw [alistLookup_set_ne _ _ _ _ hdr, alistLookup_set_ne _ _ _ _ hdr]
                              exact hro r hrne
                          hobjEq := hobjEq
                          hheapOther := hho
                          hzdH := ⟨hordH, hheapH, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsH) trivial,
                              alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsH,
                              by cases hsd : cH.sretDest with
                                 | none => trivial
                                 | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretH ⊢; exact ⟨hsretH.1, (liveSlot_top_regs_update).2 hsretH.2⟩⟩,
                              allFramesSafe_top_regs_update hallRestH⟩⟩
                          hzdS := ⟨hordS, hheapS, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsS) trivial,
                              alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsS,
                              by simp [hsdS] at hsretS ⊢; exact ⟨hsretS.1, (liveSlot_top_regs_update).2 hsretS.2⟩⟩,
                              allFramesSafe_top_regs_update hallRestS⟩⟩
                        }⟩
                  | heapPtr _ => simp [h1, h2] at hstepH
                  | stackPtr _ _ => simp [h1, h2] at hstepH
          | heapPtr _ => simp [h1] at hstepH
          | stackPtr _ _ => simp [h1] at hstepH
  | loadField dst ptrReg idx =>
      rcases hbody with ⟨hdst, hpt⟩
      subst ptrReg
      rcases hobjEq with ⟨obj, hoH, hoS, hoNA⟩
      simp [stepInstr, hfrH, hrtH, hoH] at hstepH
      cases hget : listGet obj.fields idx with
      | none => simp [hget] at hstepH
      | some v =>
          simp [hget] at hstepH
          cases hstepH
          have hreadS : readFrameSlot (cS :: restS) callerFid sretSlot = some obj := by
            simp [readFrameSlot, findFrame, hneTopS]
            exact hoS
          have hvSafeH : ValSafe (cH :: restH) stH.heap cH.fid v := by
            have hvh := aggFields_get_prop (alistLookup_prop (P := AggFieldsProp (HeapValSafe stH.heap)) hheapH hoH) hget
            cases v with
            | imm _ => trivial
            | heapPtr a => exact hvh
            | stackPtr _ _ => exact False.elim hvh
          have hvSafeS : ValSafe (cS :: restS) stS.heap cS.fid v := by
            unfold readFrameSlot at hoS
            cases hff : findFrame restS callerFid with
            | none => simp [hff] at hoS
            | some cf =>
                simp [hff] at hoS
                rcases allFramesSafe_findFrame hallRestS hff with ⟨⟨_, hcs, _⟩, hfeq⟩
                have hv1 := aggFields_get_prop (alistLookup_prop hcs hoS) hget
                rw [hfeq] at hv1
                exact valSafe_mono_fid (by rw [hfid]; exact Nat.le_of_lt hclt) hv1
          refine ⟨{ stS with frames := { cS with regs := alistSet cS.regs dst v } :: restS }, ?_, ?_⟩
          · simp [stepInstr, hfrS, hrtS, hreadS, hget]
          · refine ⟨{
              calleeH := { cH with regs := alistSet cH.regs dst v }
              calleeS := { cS with regs := alistSet cS.regs dst v }
              restH := restH
              restS := restS
              hfrH := rfl
              hfrS := rfl
              hfid := hfid
              hcallerLt := hclt
              hsretDestS := hsdS
              hregTargetH := by rw [alistLookup_set_ne cH.regs dst targetReg _ hdst]; exact hrtH
              hregTargetS := by rw [alistLookup_set_ne cS.regs dst targetReg _ hdst]; exact hrtS
              hregOther := by
                intro r hrne
                by_cases hdr : dst = r
                · subst hdr
                  rw [alistLookup_set_same, alistLookup_set_same]
                  exact ⟨rfl, fun v' hv' => by cases hv'; exact listGet_prop hoNA hget⟩
                · rw [alistLookup_set_ne _ _ _ _ hdr, alistLookup_set_ne _ _ _ _ hdr]
                  exact hro r hrne
              hobjEq := ⟨obj, hoH, hoS, hoNA⟩
              hheapOther := hho
              hzdH := ⟨hordH, hheapH, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsH) ((valSafe_top_regs_update).2 hvSafeH),
                  alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsH,
                  by cases hsd : cH.sretDest with
                     | none => trivial
                     | some p => rcases p with ⟨df, ds⟩; simp [hsd] at hsretH ⊢; exact ⟨hsretH.1, (liveSlot_top_regs_update).2 hsretH.2⟩⟩,
                  allFramesSafe_top_regs_update hallRestH⟩⟩
              hzdS := ⟨hordS, hheapS, ⟨⟨alistSet_preserves_prop (alistValuesProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) hregsS) ((valSafe_top_regs_update).2 hvSafeS),
                  alistValuesProp_mono (fun _ ho => listProp_mono (fun _ hv => (valSafe_top_regs_update).2 hv) ho) hslotsS,
                  by simp [hsdS] at hsretS ⊢; exact ⟨hsretS.1, (liveSlot_top_regs_update).2 hsretS.2⟩⟩,
                  allFramesSafe_top_regs_update hallRestS⟩⟩
            }⟩
  | storeField ptrReg idx valReg =>
      rcases hbody with ⟨hpt, hvalne⟩
      subst ptrReg
      rcases hobjEq with ⟨obj, hoH, hoS, hoNA⟩
      have hveq := (hro valReg hvalne).1
      have hvna := (hro valReg hvalne).2
      simp [stepInstr, hfrH, hrtH] at hstepH
      cases hv : alistLookup cH.regs valReg with
      | none => simp [hv] at hstepH
      | some v =>
          have hvS : alistLookup cS.regs valReg = some v := by rw [← hveq, hv]
          have hvNA : NoAliasVal targetAddr v := hvna v hv
          have hvSafeH : ValSafe (cH :: restH) stH.heap cH.fid v := alistLookup_prop hregsH hv
          have hvSafeS : ValSafe (cS :: restS) stS.heap cS.fid v := alistLookup_prop hregsS hvS
          cases v with
          | stackPtr _ _ => simp [hv] at hstepH
          | imm n =>
              simp [hv, hoH] at hstepH
              cases hset : listSet obj.fields idx (.imm n) with
              | none => simp [hset] at hstepH
              | some fields' =>
                  simp [hset] at hstepH
                  cases hstepH
                  let obj' : AggObj := { obj with fields := fields' }
                  have hreadS : readFrameSlot (cS :: restS) callerFid sretSlot = some obj := by
                    simp [readFrameSlot, findFrame, hneTopS]
                    exact hoS
                  have hfindCaller : ∃ cf, findFrame restS callerFid = some cf := by
                    unfold readFrameSlot at hoS
                    cases hff : findFrame restS callerFid with
                    | none => simp [hff] at hoS
                    | some cf => exact ⟨cf, rfl⟩
                  rcases hfindCaller with ⟨cf, hff⟩
                  have hupdEx := updateFrameSlot_of_findFrame hff sretSlot obj'
                  rcases hupdEx with ⟨restS', hupdR⟩
                  have hupdAllS : updateFrameSlot (cS :: restS) callerFid sretSlot obj' = some (cS :: restS') := by
                    simp [updateFrameSlot, hneTopS, hupdR]
                  have hobjSafeH : AggFieldsProp (HeapValSafe (alistSet stH.heap targetAddr obj')) obj' :=
                    aggFields_set_prop (aggFields_mono (fun _ x => heapValSafe_heap_extend x) (alistLookup_prop hheapH hoH)) hset trivial
                  have hobjSafeS : AggFieldsProp (ValSafe (cS :: restS') stS.heap callerFid) obj' := by
                    unfold readFrameSlot at hoS
                    rw [hff] at hoS
                    rcases allFramesSafe_findFrame hallRestS hff with ⟨⟨_, hcs, _⟩, hfeq⟩
                    have hoSafe := alistLookup_prop hcs hoS
                    rw [hfeq] at hoSafe
                    exact aggFields_set_prop (aggFields_mono (fun _ x => valSafe_updateFrameSlot hupdAllS x) hoSafe) hset trivial
                  refine ⟨{ stS with frames := cS :: restS' }, ?_, ?_⟩
                  · simp [stepInstr, hfrS, hrtS, hvS, valDominatesFrame, hreadS, hset, hupdAllS, obj']
                  · refine ⟨{
                      calleeH := cH
                      calleeS := cS
                      restH := restH
                      restS := restS'
                      hfrH := rfl
                      hfrS := rfl
                      hfid := hfid
                      hcallerLt := hclt
                      hsretDestS := hsdS
                      hregTargetH := hrtH
                      hregTargetS := hrtS
                      hregOther := hro
                      hobjEq := ⟨obj', alistLookup_set_same stH.heap targetAddr obj',
                          readFrameSlot_updateFrameSlot_same hupdR, listSet_preserves_prop hoNA hvNA hset⟩
                      hheapOther := by
                        intro a hane
                        rw [alistLookup_set_ne stH.heap targetAddr a obj' (Ne.symm hane)]
                        exact hho a hane
                      hzdH := ⟨hordH, alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => heapValSafe_heap_extend x) ho) hheapH) hobjSafeH,
                          allFramesSafe_heap_extend ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩⟩
                      hzdS := ⟨updateFrameSlot_preserves_ordered hordS hupdAllS, hheapS,
                          allFramesSafe_updateFrameSlot hupdAllS hupdAllS hobjSafeS ⟨⟨hregsS, hslotsS, hsretS⟩, hallRestS⟩⟩
                    }⟩
          | heapPtr a2 =>
              simp [hv, hoH] at hstepH
              cases hset : listSet obj.fields idx (.heapPtr a2) with
              | none => simp [hset] at hstepH
              | some fields' =>
                  simp [hset] at hstepH
                  cases hstepH
                  let obj' : AggObj := { obj with fields := fields' }
                  have hreadS : readFrameSlot (cS :: restS) callerFid sretSlot = some obj := by
                    simp [readFrameSlot, findFrame, hneTopS]
                    exact hoS
                  have hfindCaller : ∃ cf, findFrame restS callerFid = some cf := by
                    unfold readFrameSlot at hoS
                    cases hff : findFrame restS callerFid with
                    | none => simp [hff] at hoS
                    | some cf => exact ⟨cf, rfl⟩
                  rcases hfindCaller with ⟨cf, hff⟩
                  have hupdEx := updateFrameSlot_of_findFrame hff sretSlot obj'
                  rcases hupdEx with ⟨restS', hupdR⟩
                  have hupdAllS : updateFrameSlot (cS :: restS) callerFid sretSlot obj' = some (cS :: restS') := by
                    simp [updateFrameSlot, hneTopS, hupdR]
                  have hobjSafeH : AggFieldsProp (HeapValSafe (alistSet stH.heap targetAddr obj')) obj' :=
                    aggFields_set_prop (aggFields_mono (fun _ x => heapValSafe_heap_extend x) (alistLookup_prop hheapH hoH)) hset (liveAddr_heap_extend hvSafeH)
                  have hobjSafeS : AggFieldsProp (ValSafe (cS :: restS') stS.heap callerFid) obj' := by
                    unfold readFrameSlot at hoS
                    rw [hff] at hoS
                    rcases allFramesSafe_findFrame hallRestS hff with ⟨⟨_, hcs, _⟩, hfeq⟩
                    have hoSafe := alistLookup_prop hcs hoS
                    rw [hfeq] at hoSafe
                    exact aggFields_set_prop (aggFields_mono (fun _ x => valSafe_updateFrameSlot hupdAllS x) hoSafe) hset (valSafe_updateFrameSlot hupdAllS (ownerFid := callerFid) hvSafeS)
                  refine ⟨{ stS with frames := cS :: restS' }, ?_, ?_⟩
                  · simp [stepInstr, hfrS, hrtS, hvS, valDominatesFrame, hreadS, hset, hupdAllS, obj']
                  · refine ⟨{
                      calleeH := cH
                      calleeS := cS
                      restH := restH
                      restS := restS'
                      hfrH := rfl
                      hfrS := rfl
                      hfid := hfid
                      hcallerLt := hclt
                      hsretDestS := hsdS
                      hregTargetH := hrtH
                      hregTargetS := hrtS
                      hregOther := hro
                      hobjEq := ⟨obj', alistLookup_set_same stH.heap targetAddr obj',
                          readFrameSlot_updateFrameSlot_same hupdR, listSet_preserves_prop hoNA hvNA hset⟩
                      hheapOther := by
                        intro a hane
                        rw [alistLookup_set_ne stH.heap targetAddr a obj' (Ne.symm hane)]
                        exact hho a hane
                      hzdH := ⟨hordH, alistSet_preserves_prop (alistValuesProp_mono (fun _ ho => listProp_mono (fun _ x => heapValSafe_heap_extend x) ho) hheapH) hobjSafeH,
                          allFramesSafe_heap_extend ⟨⟨hregsH, hslotsH, hsretH⟩, hallRestH⟩⟩
                      hzdS := ⟨updateFrameSlot_preserves_ordered hordS hupdAllS, hheapS,
                          allFramesSafe_updateFrameSlot hupdAllS hupdAllS hobjSafeS ⟨⟨hregsS, hslotsS, hsretS⟩, hallRestS⟩⟩
                    }⟩
  | allocHeap _ _ _ => exact False.elim hbody
  | allocStack _ _ _ _ => exact False.elim hbody
  | initSret _ _ _ => exact False.elim hbody

/-- Theorem 5.3 (`sret` Block Simulation):
    Any `SretBodyBlock` preserves `SretSim` across the entire callee body. -/
theorem sretPromo_execBlock_sound
    {targetReg : Reg} {targetAddr : Addr} {callerFid : FrameId} {sretSlot : Slot}
    {stH stS stH' : MachineState} {block : List Instr}
    (hsim : SretSim targetReg targetAddr callerFid sretSlot stH stS)
    (hbody : SretBodyBlock targetReg block)
    (hexecH : execBlock stH block = some stH') :
    ∃ stS', execBlock stS block = some stS' ∧
      SretSim targetReg targetAddr callerFid sretSlot stH' stS' := by
  induction block generalizing stH stS with
  | nil =>
      simp [execBlock] at hexecH
      cases hexecH
      exact ⟨stS, rfl, hsim⟩
  | cons ins rest ih =>
      rcases hbody with ⟨hins, hrest⟩
      simp [execBlock] at hexecH
      cases hstepH : stepInstr stH ins with
      | none => simp [hstepH] at hexecH
      | some stH1 =>
          simp [hstepH] at hexecH
          rcases sretPromo_step_sound hsim hins hstepH with ⟨stS1, hstepS, hsim1⟩
          rcases ih hsim1 hrest hexecH with ⟨stS', hexecS, hsim'⟩
          exact ⟨stS', by simp [execBlock, hstepS, hexecS], hsim'⟩

/-- Theorem 5.4 (Cross-Frame `sret` Return, Frame Pop & Caller Read Equivalence):
    After popping the callee frame from both states:
    1. Both post-return states satisfy `ZeroDanglingRefs`.
    2. The caller's `sretSlot` in `stS_pop` contains the exact same `AggObj` as
       `stH_pop.heap[targetAddr]`.
    3. Reading any field `idx` of the returned aggregate in the caller produces the
       exact same `Option Val` in both executions. -/
theorem sretPromo_return_pop_zeroDangling_and_caller_read_exact
    {targetReg : Reg} {targetAddr : Addr} {callerFid : FrameId} {sretSlot : Slot}
    {stH stS stH_pop stS_pop : MachineState}
    (hsim : SretSim targetReg targetAddr callerFid sretSlot stH stS)
    (hpopH : popFrame stH = some stH_pop)
    (hpopS : popFrame stS = some stS_pop) :
    ZeroDanglingRefs stH_pop ∧
    ZeroDanglingRefs stS_pop ∧
    ∃ obj,
      alistLookup stH_pop.heap targetAddr = some obj ∧
      readFrameSlot stS_pop.frames callerFid sretSlot = some obj ∧
      (∀ idx,
        (match alistLookup stH_pop.heap targetAddr with
         | some o => listGet o.fields idx
         | none => none) =
        (match readFrameSlot stS_pop.frames callerFid sretSlot with
         | some o => listGet o.fields idx
         | none => none)) := by
  rcases hsim with ⟨d⟩
  have hzdH' := popFrame_preserves_zeroDanglingRefs d.hzdH hpopH
  have hzdS' := popFrame_preserves_zeroDanglingRefs d.hzdS hpopS
  have hfrH := d.hfrH
  have hfrS := d.hfrS
  simp [popFrame, hfrH] at hpopH
  simp [popFrame, hfrS] at hpopS
  cases hpopH
  cases hpopS
  rcases d.hobjEq with ⟨obj, hoH, hoS, _⟩
  refine ⟨hzdH', hzdS', obj, hoH, hoS, ?_⟩
  intro idx
  simp [hoH, hoS]

/-! ## Section 6: Negative-Control Counterexample Theorems -/

/-- Negative Control 1 (Escaping Local Stack Pointer on Return):
    If a callee (`fid = 2`) illegally returns a pointer to its own local stack slot `(2, 0)`
    into the caller's register (`fid = 1`), popping the callee frame leaves a dangling pointer
    that violates `ZeroDanglingRefs`. -/
theorem counterexample_escaping_return_dangling :
    let callerBad : Frame := {
      fid := 1
      regs := [(0, .stackPtr 2 0)]
      slots := []
      sretDest := none
    }
    let stAfterPop : MachineState := {
      frames := [callerBad]
      heap := []
      nextAddr := 0
      heapAllocs := 0
    }
    ¬ ZeroDanglingRefs stAfterPop := by
  intro callerBad stAfterPop hzd
  rcases hzd with ⟨_, _, ⟨⟨hregs, _, _⟩, _⟩⟩
  rcases hregs with ⟨hval, _⟩
  rcases hval with ⟨hle, _⟩
  exact absurd hle (by decide)

/-- Negative Control 2 (Stack-to-Heap Escape):
    Storing a `stackPtr` inside a heap object violates `HeapNoDanglingOrStack` and
    therefore violates `ZeroDanglingRefs` (and `stepInstr` rejects it by returning `none`). -/
theorem counterexample_heap_escape_dangling :
    let badHeapObj : AggObj := {
      kind := .structKind 1
      fields := [.stackPtr 1 0]
    }
    let stBad : MachineState := {
      frames := []
      heap := [(0, badHeapObj)]
      nextAddr := 1
      heapAllocs := 1
    }
    ¬ ZeroDanglingRefs stBad := by
  intro badHeapObj stBad hzd
  rcases hzd with ⟨_, hheap, _⟩
  rcases hheap with ⟨hobj, _⟩
  rcases hobj with ⟨hfield, _⟩
  exact hfield

/-- Negative Control 3 (Oversized & Empty Aggregate Rejection):
    The Tier-2 small-aggregate gate strictly accepts 16-word (128-byte) aggregates
    and rejects 17-word (136-byte) structs/arrays as well as zero-arity aggregates. -/
theorem counterexample_oversized_agg_rejected :
    isSmallAgg (.arrayKind 17) = false ∧
    isSmallAgg (.structKind 17) = false ∧
    isSmallAgg (.arrayKind 0) = false ∧
    isSmallAgg (.arrayKind 16) = true := by
  decide

/-- Negative Control 4 (Aliased Register Breaks Unguarded Stack Promotion):
    If `reg 1` aliases `heapPtr 0` while `reg 0` is promoted to `stackPtr 1 0`,
    an in-place store of `99` through `reg 0` leaves the baseline reading `99`
    from `reg 1` while the unguarded promoted state still reads `10`. -/
theorem counterexample_aliased_reg_breaks_sim :
    let initObj : AggObj := { kind := .structKind 1, fields := [.imm 10] }
    let stBaseline : MachineState := {
      frames := [{ fid := 1, regs := [(0, .heapPtr 0), (1, .heapPtr 0), (2, .imm 99)], slots := [], sretDest := none }]
      heap := [(0, initObj)]
      nextAddr := 1
      heapAllocs := 1
    }
    let stUnguardedPromo : MachineState := {
      frames := [{ fid := 1, regs := [(0, .stackPtr 1 0), (1, .heapPtr 0), (2, .imm 99)], slots := [(0, initObj)], sretDest := none }]
      heap := [(0, initObj)]
      nextAddr := 1
      heapAllocs := 1
    }
    let prog : List Instr := [
      .storeField 0 0 2,
      .loadField 3 1 0
    ]
    (match execBlock stBaseline prog with
     | some st => match st.frames with
                  | f :: _ => alistLookup f.regs 3
                  | [] => none
     | none => none) = some (.imm 99) ∧
    (match execBlock stUnguardedPromo prog with
     | some st => match st.frames with
                  | f :: _ => alistLookup f.regs 3
                  | [] => none
     | none => none) = some (.imm 10) := by
  decide

/-! ## Section 7: Kernel-Checked Executable Witnesses -/

/-- Helper to read a register from the top frame of an `Option MachineState`. -/
def topRegOf (st? : Option MachineState) (r : Reg) : Option Val :=
  match st? with
  | some st =>
      match st.frames with
      | f :: _ => alistLookup f.regs r
      | [] => none
  | none => none

/-- Helper to read `heapAllocs` from an `Option MachineState`. -/
def heapAllocsOf (st? : Option MachineState) : Option Nat :=
  match st? with
  | some st => some st.heapAllocs
  | none => none

/-- Witness 1 (Local 3-Field Struct Stack-Frame Promotion):
    Allocates a 3-field struct `[10, 20, 30]`, updates field 1 to `25`, and sums all
    three fields to `65`. Baseline uses 1 heap allocation; Tier-2 promoted uses 0. -/
theorem witness_local_struct_stack_promo :
    let initSt : MachineState := {
      frames := [{ fid := 1, regs := [], slots := [], sretDest := none }]
      heap := []
      nextAddr := 0
      heapAllocs := 0
    }
    let body : List Instr := [
      .loadImm 1 25,
      .storeField 0 1 1,
      .loadField 2 0 0,
      .loadField 3 0 1,
      .loadField 4 0 2,
      .addRegs 5 2 3,
      .addRegs 6 5 4
    ]
    let resH := execBlock initSt (.allocHeap 0 (.structKind 3) [10, 20, 30] :: body)
    let resS := execBlock initSt (.allocStack 0 0 (.structKind 3) [10, 20, 30] :: body)
    topRegOf resH 6 = some (.imm 65) ∧
    topRegOf resS 6 = some (.imm 65) ∧
    heapAllocsOf resH = some 1 ∧
    heapAllocsOf resS = some 0 := by
  decide

/-- Witness 2 (Local 4-Element Fixed Array Stack-Frame Promotion):
    Allocates a 4-element array `[1, 2, 3, 4]`, updates index 3 to `40`, and sums
    all four elements to `46`. Baseline uses 1 heap allocation; Tier-2 promoted uses 0. -/
theorem witness_local_array_stack_promo :
    let initSt : MachineState := {
      frames := [{ fid := 1, regs := [], slots := [], sretDest := none }]
      heap := []
      nextAddr := 0
      heapAllocs := 0
    }
    let body : List Instr := [
      .loadImm 1 40,
      .storeField 0 3 1,
      .loadField 2 0 0,
      .loadField 3 0 1,
      .loadField 4 0 2,
      .loadField 5 0 3,
      .addRegs 6 2 3,
      .addRegs 7 4 5,
      .addRegs 8 6 7
    ]
    let resH := execBlock initSt (.allocHeap 0 (.arrayKind 4) [1, 2, 3, 4] :: body)
    let resS := execBlock initSt (.allocStack 0 0 (.arrayKind 4) [1, 2, 3, 4] :: body)
    topRegOf resH 8 = some (.imm 46) ∧
    topRegOf resS 8 = some (.imm 46) ∧
    heapAllocsOf resH = some 1 ∧
    heapAllocsOf resS = some 0 := by
  decide

/-- Witness 3 (Caller-Allocated `sret` Promotion Across Call/Return & Frame Pop):
    Caller (`fid = 1`) pre-allocates `sret` slot 0; callee (`fid = 2`) constructs a
    2-field struct `[100, 200]`, updates field 1 to `250`, and returns via `popFrame`.
    Caller reads both fields and sums them to `350`. Baseline uses 1 heap allocation;
    `sret`-promoted uses 0 heap allocations with zero dangling references. -/
theorem witness_sret_cross_frame_promo :
    let placeholder : AggObj := { kind := .structKind 2, fields := [.imm 0, .imm 0] }
    let callerFrame : Frame := {
      fid := 1
      regs := [(10, .stackPtr 1 0)]
      slots := [(0, placeholder)]
      sretDest := none
    }
    let calleeFrame : Frame := {
      fid := 2
      regs := []
      slots := []
      sretDest := some (1, 0)
    }
    let initSt : MachineState := {
      frames := [calleeFrame, callerFrame]
      heap := []
      nextAddr := 0
      heapAllocs := 0
    }
    let calleeBody : List Instr := [
      .loadImm 1 250,
      .storeField 0 1 1
    ]
    let afterCalleeH := execBlock initSt (.allocHeap 0 (.structKind 2) [100, 200] :: calleeBody)
    let afterCalleeS := execBlock initSt (.initSret 0 (.structKind 2) [100, 200] :: calleeBody)
    let afterPopH := match afterCalleeH with | some s => popFrame s | none => none
    let afterPopS := match afterCalleeS with | some s => popFrame s | none => none
    -- In baseline, caller receives `heapPtr 0` in reg 10; in `sret`, caller already holds `stackPtr 1 0` in reg 10.
    let callerReadProg : List Instr := [
      .loadField 11 10 0,
      .loadField 12 10 1,
      .addRegs 13 11 12
    ]
    let callerStH := match afterPopH with
      | some s =>
          match s.frames with
          | cf :: rest => some { s with frames := { cf with regs := alistSet cf.regs 10 (.heapPtr 0) } :: rest }
          | [] => none
      | none => none
    let finalH := match callerStH with | some s => execBlock s callerReadProg | none => none
    let finalS := match afterPopS with | some s => execBlock s callerReadProg | none => none
    topRegOf finalH 13 = some (.imm 350) ∧
    topRegOf finalS 13 = some (.imm 350) ∧
    heapAllocsOf finalH = some 1 ∧
    heapAllocsOf finalS = some 0 := by
  decide

end ZedVerify.Tier2StackLocalSroaPromotionSound
