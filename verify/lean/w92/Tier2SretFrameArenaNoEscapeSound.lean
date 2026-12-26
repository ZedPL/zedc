/-!
# Tier-2 `sret` & Frame-Arena No-Escape Allocation Soundness

Standalone zero-import Lean 4.36.0 formalization proving the soundness of Zed's
Tier-2 caller-allocated `sret` return-slot lowering combined with frame-scoped
bump-arena allocation.

## Main Verified Properties

1. **Zero Dangling Pointers Upon Frame Return (`returnFrame_preserves_wf`,
   `end_to_end_tier2_sret_call_sound`)**:
   Under the static Tier-2 no-escape discipline (`tier2VerifyProg` + `tier2VerifyCallee`),
   executing a callee that allocates arbitrarily many temporary aggregates in its
   frame-scoped bump arena and populates a caller-owned `sret` slot preserves full
   machine well-formedness across `enterSretCall`, `execProg`, and `returnFrame`:
   - `danglingTrap = false` at every step and after frame pop;
   - Every surviving pointer in caller registers, outer frame-arena objects,
     caller-owned `sret` slots, and live heap objects remains live and valid.
2. **Exact O(1) Frame-Arena Reclamation & Outer-Frame Preservation
   (`returnFrame_preserves_wf`, `end_to_end_tier2_sret_call_sound`)**:
   On frame return, rewinding the bump arena to `callee.savedMark` reclaims 100%
   of callee-allocated arena objects (`st'.arena.length = callee.savedMark`) while
   preserving every outer-frame arena object (`idx < callee.savedMark`) verbatim.
3. **Zero Heap Allocations & Zero Heap Leaks (`tier2_execProg_preserves_wf`,
   `end_to_end_tier2_sret_call_sound`)**:
   Verified Tier-2 `sret` + frame-arena callees perform strictly zero heap
   allocations (`heapAllocCount` unchanged) and leave `liveHeapCount` strictly
   unchanged upon frame return (zero heap leaks).
4. **Exact Caller `sret` Readability (`caller_sretLoad_after_return_no_trap`)**:
   Fields written by the callee into the caller-owned `sret` slot survive frame
   pop and arena rewind intact and are readable by the caller with zero trap.
5. **Executable Kernel-Checked Witnesses (`witness_single_frame_sret_and_arena`,
   `witness_nested_two_level_sret_and_arena`, `witness_static_verifier_accepts`)**:
   Concrete end-to-end executions verified by `rfl` / `decide`.
6. **Negative-Control Counterexample Theorems (`counterexample_arena_escape_via_sret_uaf`,
   `counterexample_arena_escape_via_return_uaf`, `counterexample_arena_escape_via_heap_uaf`,
   `counterexample_unreclaimed_heap_alloc_leaks`)**:
   Formal proofs that violating any guard (arena-to-`sret` escape, arena-to-return
   escape, arena-to-heap escape, or raw heap allocation without reclamation) is
   statically rejected and dynamically causes either a dangling-pointer trap
   (`danglingTrap = true`) or a heap leak (`liveHeapCount` strictly increases).

Zero-trust compliance: pure core Lean 4 only — zero external imports, zero `sorry`,
zero `admit`, zero `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`.
-/

namespace ZedVerify.Tier2SretFrameArenaNoEscapeSound

/-! ## Section 1: Self-Contained List & Association-List Helpers -/

/-- Total 0-indexed list lookup returning `Option α`. -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Total 0-indexed list update returning `Option (List α)` (fails iff out of bounds). -/
def listSet? {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match listSet? xs n v with
      | none => none
      | some xs' => some (x :: xs')

/-- Universal predicate lifted over all elements of a list. -/
def ListAll {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => P x ∧ ListAll P xs

/-- Decidable association-list lookup (head-most binding wins). -/
def alistLookup {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k, v) :: rest, target => if k = target then some v else alistLookup rest target

/-- Association-list update (prepends binding). -/
def alistSet {K V : Type} (xs : List (K × V)) (k : K) (v : V) : List (K × V) :=
  (k, v) :: xs

/-- Universal predicate on all values stored in an association list. -/
def AlistAll {K V : Type} (P : V → Prop) : List (K × V) → Prop
  | [] => True
  | (_, v) :: rest => P v ∧ AlistAll P rest

theorem listGet?_some_lt {α : Type} :
    ∀ {l : List α} {i : Nat} {x : α}, listGet? l i = some x → i < l.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, n + 1, _, h => Nat.succ_lt_succ (listGet?_some_lt h)

theorem listSet?_exists {α : Type} :
    ∀ (l : List α) (i : Nat) (v : α), i < l.length → ∃ l', listSet? l i v = some l'
  | [], _, _, h => by cases h
  | _ :: xs, 0, v, _ => ⟨v :: xs, rfl⟩
  | x :: xs, i + 1, v, h => by
      obtain ⟨xs', hxs'⟩ := listSet?_exists xs i v (Nat.lt_of_succ_lt_succ h)
      exact ⟨x :: xs', by simp [listSet?, hxs']⟩

theorem listSet?_length {α : Type} :
    ∀ {xs xs' : List α} {idx : Nat} {v : α},
      listSet? xs idx v = some xs' → xs'.length = xs.length
  | [], _, _, _, h => by cases h
  | _ :: _, _, 0, _, h => by simp [listSet?] at h; cases h; rfl
  | _ :: xs, _, n + 1, v, h => by
      simp only [listSet?] at h
      cases hrec : listSet? xs n v with
      | none => rw [hrec] at h; cases h
      | some tail =>
          rw [hrec] at h; cases h
          simp [listSet?_length hrec]

theorem listGet?_listSet?_eq {α : Type} :
    ∀ {xs xs' : List α} {idx : Nat} {v : α},
      listSet? xs idx v = some xs' → listGet? xs' idx = some v
  | [], _, _, _, h => by cases h
  | _ :: _, _, 0, _, h => by simp [listSet?] at h; cases h; rfl
  | _ :: xs, _, n + 1, v, h => by
      simp only [listSet?] at h
      cases hrec : listSet? xs n v with
      | none => rw [hrec] at h; cases h
      | some tail =>
          rw [hrec] at h; cases h
          simp only [listGet?]
          exact listGet?_listSet?_eq hrec

theorem listGet?_listSet?_ne {α : Type} :
    ∀ {xs xs' : List α} {i j : Nat} {v : α},
      listSet? xs i v = some xs' → j ≠ i → listGet? xs' j = listGet? xs j
  | [], _, _, _, _, h, _ => by cases h
  | _ :: _, _, 0, 0, _, _, hne => absurd rfl hne
  | _ :: _, _, 0, _ + 1, _, h, _ => by simp [listSet?] at h; cases h; rfl
  | _ :: _, _, _ + 1, 0, _, h, _ => by
      simp only [listSet?] at h
      cases hrec : listSet? _ _ _ with
      | none => rw [hrec] at h; cases h
      | some tail => rw [hrec] at h; cases h; rfl
  | _ :: xs, _, i + 1, j + 1, v, h, hne => by
      simp only [listSet?] at h
      cases hrec : listSet? xs i v with
      | none => rw [hrec] at h; cases h
      | some tail =>
          rw [hrec] at h; cases h
          simp only [listGet?]
          exact listGet?_listSet?_ne hrec (fun heq => hne (congrArg Nat.succ heq))

theorem listGet?_append_left {α : Type} :
    ∀ {xs ys : List α} {i : Nat}, i < xs.length → listGet? (xs ++ ys) i = listGet? xs i
  | [], _, _, h => by cases h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h =>
      listGet?_append_left (xs := xs) (ys := ys) (i := i) (Nat.lt_of_succ_lt_succ h)

theorem listGet?_append_right {α : Type} :
    ∀ (xs ys : List α) (i : Nat), listGet? (xs ++ ys) (xs.length + i) = listGet? ys i
  | [], ys, i => by simp
  | _ :: xs, ys, i => by
      have h : (xs.length + 1) + i = (xs.length + i) + 1 := by omega
      simp only [List.length_cons, List.cons_append, h, listGet?]
      exact listGet?_append_right xs ys i

theorem listGet?_take_of_lt {α : Type} :
    ∀ {xs : List α} {n i : Nat}, i < n → listGet? (xs.take n) i = listGet? xs i
  | [], _, _, _ => by simp
  | _ :: _, 0, _, h => by cases h
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: xs, n + 1, i + 1, h =>
      listGet?_take_of_lt (xs := xs) (n := n) (i := i) (Nat.lt_of_succ_lt_succ h)

theorem listAll_of_get {α : Type} {P : α → Prop} :
    ∀ {xs : List α} {i : Nat} {x : α}, ListAll P xs → listGet? xs i = some x → P x
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, ⟨hx, _⟩, h => by cases h; exact hx
  | _ :: xs, i + 1, _, ⟨_, hxs⟩, h => listAll_of_get hxs h

theorem listAll_imp {α : Type} {P Q : α → Prop} (himp : ∀ x, P x → Q x) :
    ∀ {xs : List α}, ListAll P xs → ListAll Q xs
  | [], _ => trivial
  | x :: _, ⟨hx, hxs⟩ => ⟨himp x hx, listAll_imp himp hxs⟩

theorem listAll_replicate {α : Type} {P : α → Prop} {x : α} (hx : P x) :
    ∀ n : Nat, ListAll P (List.replicate n x)
  | 0 => trivial
  | n + 1 => ⟨hx, listAll_replicate hx n⟩

theorem listAll_set? {α : Type} {P : α → Prop} :
    ∀ {xs xs' : List α} {i : Nat} {v : α},
      ListAll P xs → P v → listSet? xs i v = some xs' → ListAll P xs'
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, _, 0, _, ⟨_, hxs⟩, hv, h => by
      simp [listSet?] at h; cases h; exact ⟨hv, hxs⟩
  | _ :: xs, _, i + 1, v, ⟨hx, hxs⟩, hv, h => by
      simp only [listSet?] at h
      cases hrec : listSet? xs i v with
      | none => rw [hrec] at h; cases h
      | some tail =>
          rw [hrec] at h; cases h
          exact ⟨hx, listAll_set? hxs hv hrec⟩

theorem listAll_append {α : Type} {P : α → Prop} :
    ∀ {xs ys : List α}, ListAll P xs → ListAll P ys → ListAll P (xs ++ ys)
  | [], _, _, hys => hys
  | _ :: _, _, ⟨hx, hxs⟩, hys => ⟨hx, listAll_append hxs hys⟩

theorem listAll_from_get {α : Type} {P : α → Prop} :
    ∀ {xs : List α}, (∀ i x, listGet? xs i = some x → P x) → ListAll P xs
  | [], _ => trivial
  | x :: _, h =>
      ⟨h 0 x rfl, listAll_from_get (fun i y hy => h (i + 1) y hy)⟩

theorem alistAll_lookup {K V : Type} [DecidableEq K] {P : V → Prop} :
    ∀ {xs : List (K × V)} {k : K} {v : V},
      AlistAll P xs → alistLookup xs k = some v → P v
  | [], _, _, _, h => by cases h
  | (k', v') :: rest, k, v, ⟨hv', hrest⟩, h => by
      simp only [alistLookup] at h
      by_cases heq : k' = k
      · simp [heq] at h; cases h; exact hv'
      · simp [heq] at h; exact alistAll_lookup hrest h

theorem alistAll_imp {K V : Type} {P Q : V → Prop} (himp : ∀ v, P v → Q v) :
    ∀ {xs : List (K × V)}, AlistAll P xs → AlistAll Q xs
  | [], _ => trivial
  | (_, v) :: _, ⟨hv, hrest⟩ => ⟨himp v hv, alistAll_imp himp hrest⟩

theorem alistAll_set {K V : Type} {P : V → Prop} {xs : List (K × V)} {k : K} {v : V}
    (hxs : AlistAll P xs) (hv : P v) : AlistAll P (alistSet xs k v) :=
  ⟨hv, hxs⟩

theorem alistLookup_set_eq {K V : Type} [DecidableEq K] (xs : List (K × V)) (k : K) (v : V) :
    alistLookup (alistSet xs k v) k = some v := by
  simp [alistSet, alistLookup]

theorem alistLookup_set_ne {K V : Type} [DecidableEq K] (xs : List (K × V)) {k1 k2 : K}
    (v : V) (hne : k1 ≠ k2) :
    alistLookup (alistSet xs k1 v) k2 = alistLookup xs k2 := by
  simp [alistSet, alistLookup, hne]

/-! ## Section 2: Tier-2 `sret` & Frame-Arena Machine Model -/

abbrev Reg := Nat
abbrev FieldIdx := Nat

/-- Runtime values in the Tier-2 `sret` + frame-arena + Tier-4 heap machine. -/
inductive Val where
  | imm (n : Int)
  | arenaPtr (idx : Nat) (owner : Nat)
  | sretPtr (sid : Nat) (owner : Nat)
  | heapPtr (addr : Nat)
  deriving DecidableEq, Repr

/-- An object allocated in the frame-scoped bump arena. -/
structure ArenaObj where
  owner : Nat
  fields : List Val
  deriving DecidableEq, Repr

/-- A caller-allocated `sret` return slot residing in the caller's frame lifetime. -/
structure SretObj where
  owner : Nat
  fields : List Val
  deriving DecidableEq, Repr

/-- A Tier-4 heap object with explicit liveness flag for leak accounting. -/
structure HeapObj where
  live : Bool
  fields : List Val
  deriving DecidableEq, Repr

/-- An active call-stack frame. -/
structure Frame where
  depth : Nat
  savedMark : Nat
  savedSretLen : Nat
  regs : List (Reg × Val)
  retDst : Reg
  deriving DecidableEq, Repr

/-- Complete operational machine state. -/
structure MachineState where
  frames : List Frame
  arena : List ArenaObj
  sretSlots : List SretObj
  heap : List HeapObj
  heapAllocCount : Nat
  danglingTrap : Bool
  deriving DecidableEq, Repr

/-- Count of currently live heap objects (used to prove zero heap leaks). -/
def liveHeapCount (st : MachineState) : Nat :=
  (st.heap.filter (fun o => o.live)).length

/-- Initial single-frame empty machine state at depth `0`. -/
def initMachineState : MachineState :=
  { frames := [{ depth := 0, savedMark := 0, savedSretLen := 0, regs := [], retDst := 0 }]
    arena := []
    sretSlots := []
    heap := []
    heapAllocCount := 0
    danglingTrap := false }

/-- Read a register from the current (top) frame, defaulting to `imm 0` if unbound. -/
def readTopReg (st : MachineState) (r : Reg) : Val :=
  match st.frames with
  | [] => .imm 0
  | top :: _ => (alistLookup top.regs r).getD (.imm 0)

/-- Write a register in the current (top) frame. -/
def writeTopReg (st : MachineState) (r : Reg) (v : Val) : MachineState :=
  match st.frames with
  | [] => { st with danglingTrap := true }
  | top :: rest =>
      { st with frames := { top with regs := alistSet top.regs r v } :: rest }

/-- Tier-2 IR instructions executing inside a frame. -/
inductive Instr where
  | loadImm (dst : Reg) (n : Int)
  | addImm (dst : Reg) (src : Reg) (k : Int)
  | copyReg (dst : Reg) (src : Reg)
  | allocFrameArena (dst : Reg) (arity : Nat)
  | arenaStore (ptrReg : Reg) (field : FieldIdx) (valReg : Reg)
  | arenaLoad (dst : Reg) (ptrReg : Reg) (field : FieldIdx)
  | sretStore (sretReg : Reg) (field : FieldIdx) (valReg : Reg)
  | sretLoad (dst : Reg) (sretReg : Reg) (field : FieldIdx)
  | allocHeap (dst : Reg) (arity : Nat)
  | heapStore (ptrReg : Reg) (field : FieldIdx) (valReg : Reg)
  | heapLoad (dst : Reg) (ptrReg : Reg) (field : FieldIdx)
  | freeHeap (ptrReg : Reg)
  deriving DecidableEq, Repr

/-- Single-step operational semantics. Any dereference of a reclaimed arena slot,
    popped `sret` slot, freed heap object, or owner-mismatched pointer sets
    `danglingTrap := true`. -/
def stepInstr (st : MachineState) (ins : Instr) : MachineState :=
  match st.frames with
  | [] => { st with danglingTrap := true }
  | top :: _ =>
      match ins with
      | .loadImm dst n =>
          writeTopReg st dst (.imm n)
      | .addImm dst src k =>
          match readTopReg st src with
          | .imm n => writeTopReg st dst (.imm (n + k))
          | _ => writeTopReg st dst (.imm k)
      | .copyReg dst src =>
          writeTopReg st dst (readTopReg st src)
      | .allocFrameArena dst arity =>
          let idx := st.arena.length
          let obj : ArenaObj := { owner := top.depth, fields := List.replicate arity (.imm 0) }
          let st1 := { st with arena := st.arena ++ [obj] }
          writeTopReg st1 dst (.arenaPtr idx top.depth)
      | .arenaStore ptrReg field valReg =>
          match readTopReg st ptrReg with
          | .arenaPtr idx owner =>
              if owner < st.frames.length then
                match listGet? st.arena idx with
                | none => { st with danglingTrap := true }
                | some obj =>
                    if obj.owner = owner then
                      let v := readTopReg st valReg
                      match listSet? obj.fields field v with
                      | none => st
                      | some fields' =>
                          match listSet? st.arena idx { obj with fields := fields' } with
                          | none => { st with danglingTrap := true }
                          | some arena' => { st with arena := arena' }
                    else
                      { st with danglingTrap := true }
              else
                { st with danglingTrap := true }
          | _ => st
      | .arenaLoad dst ptrReg field =>
          match readTopReg st ptrReg with
          | .arenaPtr idx owner =>
              if owner < st.frames.length then
                match listGet? st.arena idx with
                | none => { st with danglingTrap := true }
                | some obj =>
                    if obj.owner = owner then
                      match listGet? obj.fields field with
                      | none => writeTopReg st dst (.imm 0)
                      | some v => writeTopReg st dst v
                    else
                      { st with danglingTrap := true }
              else
                { st with danglingTrap := true }
          | _ => writeTopReg st dst (.imm 0)
      | .sretStore sretReg field valReg =>
          match readTopReg st sretReg with
          | .sretPtr sid owner =>
              if owner < st.frames.length then
                match listGet? st.sretSlots sid with
                | none => { st with danglingTrap := true }
                | some slot =>
                    if slot.owner = owner then
                      let v := readTopReg st valReg
                      match listSet? slot.fields field v with
                      | none => st
                      | some fields' =>
                          match listSet? st.sretSlots sid { slot with fields := fields' } with
                          | none => { st with danglingTrap := true }
                          | some slots' => { st with sretSlots := slots' }
                    else
                      { st with danglingTrap := true }
              else
                { st with danglingTrap := true }
          | _ => st
      | .sretLoad dst sretReg field =>
          match readTopReg st sretReg with
          | .sretPtr sid owner =>
              if owner < st.frames.length then
                match listGet? st.sretSlots sid with
                | none => { st with danglingTrap := true }
                | some slot =>
                    if slot.owner = owner then
                      match listGet? slot.fields field with
                      | none => writeTopReg st dst (.imm 0)
                      | some v => writeTopReg st dst v
                    else
                      { st with danglingTrap := true }
              else
                { st with danglingTrap := true }
          | _ => writeTopReg st dst (.imm 0)
      | .allocHeap dst arity =>
          let addr := st.heap.length
          let obj : HeapObj := { live := true, fields := List.replicate arity (.imm 0) }
          let st1 := { st with heap := st.heap ++ [obj], heapAllocCount := st.heapAllocCount + 1 }
          writeTopReg st1 dst (.heapPtr addr)
      | .heapStore ptrReg field valReg =>
          match readTopReg st ptrReg with
          | .heapPtr addr =>
              match listGet? st.heap addr with
              | none => { st with danglingTrap := true }
              | some obj =>
                  if obj.live then
                    let v := readTopReg st valReg
                    match listSet? obj.fields field v with
                    | none => st
                    | some fields' =>
                        match listSet? st.heap addr { obj with fields := fields' } with
                        | none => { st with danglingTrap := true }
                        | some heap' => { st with heap := heap' }
                  else
                    { st with danglingTrap := true }
          | _ => st
      | .heapLoad dst ptrReg field =>
          match readTopReg st ptrReg with
          | .heapPtr addr =>
              match listGet? st.heap addr with
              | none => { st with danglingTrap := true }
              | some obj =>
                  if obj.live then
                    match listGet? obj.fields field with
                    | none => writeTopReg st dst (.imm 0)
                    | some v => writeTopReg st dst v
                  else
                    { st with danglingTrap := true }
          | _ => writeTopReg st dst (.imm 0)
      | .freeHeap ptrReg =>
          match readTopReg st ptrReg with
          | .heapPtr addr =>
              match listGet? st.heap addr with
              | none => { st with danglingTrap := true }
              | some obj =>
                  if obj.live then
                    match listSet? st.heap addr { obj with live := false } with
                    | none => { st with danglingTrap := true }
                    | some heap' => { st with heap := heap' }
                  else
                    { st with danglingTrap := true }
          | _ => st

/-- Execute a finite instruction sequence. -/
def execProg (st : MachineState) (prog : List Instr) : MachineState :=
  prog.foldl stepInstr st

/-- Enter a Tier-2 `sret` call from the current top frame (caller). -/
def enterSretCall (st : MachineState) (sretArity : Nat) (callerSretReg : Reg) (retDst : Reg) :
    MachineState :=
  match st.frames with
  | [] => { st with danglingTrap := true }
  | caller :: rest =>
      let sid := st.sretSlots.length
      let sretSlot : SretObj := { owner := caller.depth, fields := List.replicate sretArity (.imm 0) }
      let sretVal : Val := .sretPtr sid caller.depth
      let caller' := { caller with regs := alistSet caller.regs callerSretReg sretVal }
      let callee : Frame :=
        { depth := caller.depth + 1
          savedMark := st.arena.length
          savedSretLen := sid + 1
          regs := [(0, sretVal)]
          retDst := retDst }
      { st with
        frames := callee :: caller' :: rest
        sretSlots := st.sretSlots ++ [sretSlot] }

/-- Return from the top callee frame, rewinding the bump arena in O(1) to
    `callee.savedMark` and `sretSlots` to `callee.savedSretLen`. -/
def returnFrame (st : MachineState) (retReg : Reg) : MachineState :=
  match st.frames with
  | callee :: caller :: rest =>
      let retVal := (alistLookup callee.regs retReg).getD (.imm 0)
      let caller' := { caller with regs := alistSet caller.regs callee.retDst retVal }
      { st with
        frames := caller' :: rest
        arena := st.arena.take callee.savedMark
        sretSlots := st.sretSlots.take callee.savedSretLen }
  | _ => { st with danglingTrap := true }

/-! ## Section 3: Static Tier-2 No-Escape & Zero-Heap Verifier -/

/-- Static provenance class tracked per register during Tier-2 no-escape analysis. -/
inductive RegProv where
  | scalar
  | localArena
  | callerSret
  | outerHeap
  deriving DecidableEq, Repr

abbrev ProvEnv := List (Reg × RegProv)

def lookupProv (env : ProvEnv) (r : Reg) : RegProv :=
  (alistLookup env r).getD .scalar

def setProv (env : ProvEnv) (r : Reg) (p : RegProv) : ProvEnv :=
  alistSet env r p

/-- Provenance classes permitted to be returned directly to the caller. -/
def provCanEscapeToCaller : RegProv → Bool
  | .scalar => true
  | .callerSret => true
  | .outerHeap => true
  | .localArena => false

/-- Provenance classes permitted to be stored in an `sret` slot or Tier-4 heap object
    (strictly scalars or live heap pointers; never frame-arena or `sret` pointers). -/
def provCanStoreInHeap : RegProv → Bool
  | .scalar => true
  | .outerHeap => true
  | .localArena => false
  | .callerSret => false

/-- Static Tier-2 single-instruction verifier. -/
def tier2VerifyInstr (env : ProvEnv) (ins : Instr) : Option ProvEnv :=
  match ins with
  | .loadImm dst _ => some (setProv env dst .scalar)
  | .addImm dst _ _ => some (setProv env dst .scalar)
  | .copyReg dst src => some (setProv env dst (lookupProv env src))
  | .allocFrameArena dst _ => some (setProv env dst .localArena)
  | .arenaStore ptrReg _ valReg =>
      match lookupProv env ptrReg with
      | .localArena =>
          if provCanStoreInHeap (lookupProv env valReg) then some env else none
      | _ => none
  | .arenaLoad dst ptrReg _ =>
      match lookupProv env ptrReg with
      | .localArena => some (setProv env dst .outerHeap)
      | _ => none
  | .sretStore sretReg _ valReg =>
      match lookupProv env sretReg with
      | .callerSret =>
          if provCanStoreInHeap (lookupProv env valReg) then some env else none
      | _ => none
  | .sretLoad dst sretReg _ =>
      match lookupProv env sretReg with
      | .callerSret => some (setProv env dst .outerHeap)
      | _ => none
  | .allocHeap _ _ => none
  | .heapStore ptrReg _ valReg =>
      match lookupProv env ptrReg with
      | .outerHeap =>
          if provCanStoreInHeap (lookupProv env valReg) then some env else none
      | _ => none
  | .heapLoad dst ptrReg _ =>
      match lookupProv env ptrReg with
      | .outerHeap => some (setProv env dst .outerHeap)
      | _ => none
  | .freeHeap _ => none

/-- Verify a whole instruction list under the Tier-2 no-escape & zero-heap discipline. -/
def tier2VerifyProg (env : ProvEnv) : List Instr → Option ProvEnv
  | [] => some env
  | ins :: rest =>
      match tier2VerifyInstr env ins with
      | none => none
      | some env' => tier2VerifyProg env' rest

/-- Initial provenance environment for a Tier-2 `sret` callee (`reg 0` = caller `sret`). -/
def initCalleeProvEnv : ProvEnv :=
  [(0, .callerSret)]

/-- Full Tier-2 callee verification: program verifies from `initCalleeProvEnv` and
    the return register is permitted to escape to the caller. -/
def tier2VerifyCallee (prog : List Instr) (retReg : Reg) : Bool :=
  match tier2VerifyProg initCalleeProvEnv prog with
  | none => false
  | some env' => provCanEscapeToCaller (lookupProv env' retReg)

/-! ## Section 4: Liveness, Lifetime Dominance, and Machine Well-Formedness -/

/-- A value `v` is live in machine state `st` (no dangling pointer). -/
def ValLive (st : MachineState) : Val → Prop
  | .imm _ => True
  | .arenaPtr idx owner =>
      owner < st.frames.length ∧
      ∃ obj, listGet? st.arena idx = some obj ∧ obj.owner = owner
  | .sretPtr sid owner =>
      owner < st.frames.length ∧
      ∃ slot, listGet? st.sretSlots sid = some slot ∧ slot.owner = owner
  | .heapPtr addr =>
      ∃ obj, listGet? st.heap addr = some obj ∧ obj.live = true

/-- A value `v` is heap-safe (contains no frame-arena or `sret` pointer). -/
def ValHeapSafe : Val → Prop
  | .imm _ => True
  | .heapPtr _ => True
  | .arenaPtr _ _ => False
  | .sretPtr _ _ => False

/-- A value `v` is bounded by frame depth `maxF`, arena mark `maxArena`, and `sret` mark `maxSret`. -/
def ValBounded (maxF : Nat) (maxArena : Nat) (maxSret : Nat) : Val → Prop
  | .imm _ => True
  | .heapPtr _ => True
  | .arenaPtr idx owner => owner ≤ maxF ∧ idx < maxArena
  | .sretPtr sid owner => owner ≤ maxF ∧ sid < maxSret

/-- Well-formedness of the call-frame stack and monotonic marks. -/
def FramesStackWF : List Frame → Nat → Nat → Prop
  | [], _, _ => False
  | [f], arenaLen, sretLen =>
      f.depth = 0 ∧ f.savedMark = 0 ∧ f.savedSretLen = 0 ∧
      f.savedMark ≤ arenaLen ∧ f.savedSretLen ≤ sretLen
  | top :: caller :: rest, arenaLen, sretLen =>
      top.depth = caller.depth + 1 ∧
      caller.savedMark ≤ top.savedMark ∧ top.savedMark ≤ arenaLen ∧
      caller.savedSretLen ≤ top.savedSretLen ∧ top.savedSretLen ≤ sretLen ∧
      FramesStackWF (caller :: rest) top.savedMark top.savedSretLen

/-- Every frame in the stack has all register values live and bounded by its lifetime. -/
def FramesRegsWF (st : MachineState) : List Frame → Nat → Nat → Prop
  | [], _, _ => True
  | [f], boundArena, boundSret =>
      AlistAll (fun v => ValLive st v ∧ ValBounded f.depth boundArena boundSret v) f.regs
  | top :: caller :: rest, boundArena, boundSret =>
      AlistAll (fun v => ValLive st v ∧ ValBounded top.depth boundArena boundSret v) top.regs ∧
      FramesRegsWF st (caller :: rest) top.savedMark top.savedSretLen

/-- Ownership & mark-partition invariant on the bump arena. -/
def ArenaMarkPartition (frames : List Frame) (arena : List ArenaObj) : Prop :=
  ∀ (f : Frame), f ∈ frames →
    ∀ (idx : Nat) (obj : ArenaObj),
      idx < f.savedMark → listGet? arena idx = some obj → obj.owner < f.depth

/-- Ownership & mark-partition invariant on `sretSlots`. -/
def SretMarkPartition (frames : List Frame) (slots : List SretObj) : Prop :=
  ∀ (f : Frame), f ∈ frames →
    ∀ (sid : Nat) (slot : SretObj),
      sid < f.savedSretLen → listGet? slots sid = some slot → slot.owner < f.depth

/-- Complete machine well-formedness invariant (Zero Dangling Pointers + Lifetime Safety). -/
structure MachineWF (st : MachineState) : Prop where
  noTrap : st.danglingTrap = false
  stackWF : FramesStackWF st.frames st.arena.length st.sretSlots.length
  regsWF : FramesRegsWF st st.frames st.arena.length st.sretSlots.length
  arenaOwners : ListAll (fun obj => obj.owner < st.frames.length ∧
                  ListAll (fun v => ValLive st v ∧ ValHeapSafe v) obj.fields) st.arena
  arenaPart : ArenaMarkPartition st.frames st.arena
  sretOwners : ListAll (fun slot => slot.owner < st.frames.length ∧
                  ListAll (fun v => ValLive st v ∧ ValHeapSafe v) slot.fields) st.sretSlots
  sretPart : SretMarkPartition st.frames st.sretSlots
  heapFields : ListAll (fun obj =>
                  obj.live = true → ListAll (fun v => ValLive st v ∧ ValHeapSafe v) obj.fields) st.heap

/-- Soundness of a provenance tag `p` against a concrete value `v`. -/
def ProvValMatch (d : Nat) (mark : Nat) (sretMark : Nat) (p : RegProv) (v : Val) : Prop :=
  match p with
  | .scalar => ∃ n, v = .imm n
  | .outerHeap => ValHeapSafe v
  | .localArena => ∃ idx, v = .arenaPtr idx d ∧ mark ≤ idx
  | .callerSret => ∃ sid owner, v = .sretPtr sid owner ∧ owner < d ∧ sid < sretMark

/-- Soundness of the full provenance environment `env` against the top frame's registers. -/
def ProvEnvSound (st : MachineState) (env : ProvEnv) : Prop :=
  match st.frames with
  | [] => False
  | top :: _ =>
      ∀ r : Reg, ProvValMatch top.depth top.savedMark top.savedSretLen (lookupProv env r) (readTopReg st r)

/-! ## Section 5: Structural Lemmas for Stack, Liveness, and State Extensions -/

theorem framesStackWF_head_depth :
    ∀ {fs : List Frame} {a s : Nat},
      FramesStackWF fs a s →
      ∃ top rest, fs = top :: rest ∧ top.depth + 1 = fs.length
  | [], _, _, h => False.elim h
  | [f], _, _, ⟨hd, _, _, _, _⟩ => ⟨f, [], rfl, by simp [hd]⟩
  | top :: caller :: rest, _, _, ⟨hd, _, _, _, _, hrest⟩ => by
      obtain ⟨c, r, hcr, hcdepth⟩ := framesStackWF_head_depth hrest
      cases hcr
      refine ⟨top, caller :: rest, rfl, ?_⟩
      simp only [List.length_cons] at hcdepth ⊢
      omega

theorem framesStackWF_le_arena :
    ∀ {fs : List Frame} {a s : Nat},
      FramesStackWF fs a s →
      ∀ f, f ∈ fs → f.savedMark ≤ a
  | [], _, _, h => False.elim h
  | [f], _, _, ⟨_, _, _, ha, _⟩ => by
      intro x hx
      cases hx with
      | head => exact ha
      | tail _ hnil => cases hnil
  | top :: caller :: rest, a, s, ⟨_, _, htopa, _, _, hrest⟩ => by
      intro x hx
      cases hx with
      | head => exact htopa
      | tail _ hmem =>
          have h1 := framesStackWF_le_arena hrest x hmem
          omega

theorem framesStackWF_le_sret :
    ∀ {fs : List Frame} {a s : Nat},
      FramesStackWF fs a s →
      ∀ f, f ∈ fs → f.savedSretLen ≤ s
  | [], _, _, h => False.elim h
  | [f], _, _, ⟨_, _, _, _, hs⟩ => by
      intro x hx
      cases hx with
      | head => exact hs
      | tail _ hnil => cases hnil
  | top :: caller :: rest, a, s, ⟨_, _, _, _, htops, hrest⟩ => by
      intro x hx
      cases hx with
      | head => exact htops
      | tail _ hmem =>
          have h1 := framesStackWF_le_sret hrest x hmem
          omega

theorem framesStackWF_depth_le_head :
    ∀ {fs : List Frame} {a s : Nat},
      FramesStackWF fs a s →
      ∀ top rest, fs = top :: rest → ∀ f, f ∈ fs → f.depth ≤ top.depth
  | [], _, _, h, _, _, _, _, _ => False.elim h
  | [f], _, _, _, top, rest, heq, x, hx => by
      cases heq
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ hnil => cases hnil
  | t :: c :: rs, _, _, ⟨hd, _, _, _, _, hrest⟩, top, rest, heq, x, hx => by
      cases heq
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ hmem =>
          have h1 := framesStackWF_depth_le_head hrest c rs rfl x hmem
          omega

theorem framesStackWF_mono_arena {fs : List Frame} {a a' s : Nat}
    (h : FramesStackWF fs a s) (hle : a ≤ a') : FramesStackWF fs a' s := by
  cases fs with
  | nil => exact False.elim h
  | cons f rest =>
      cases rest with
      | nil =>
          rcases h with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, Nat.le_trans h4 hle, h5⟩
      | cons c rest' =>
          rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, Nat.le_trans h3 hle, h4, h5, h6⟩

theorem framesStackWF_mono_sret {fs : List Frame} {a s s' : Nat}
    (h : FramesStackWF fs a s) (hle : s ≤ s') : FramesStackWF fs a s' := by
  cases fs with
  | nil => exact False.elim h
  | cons f rest =>
      cases rest with
      | nil =>
          rcases h with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, h4, Nat.le_trans h5 hle⟩
      | cons c rest' =>
          rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, Nat.le_trans h5 hle, h6⟩

theorem framesStackWF_update_top_regs {top : Frame} {rest : List Frame} {a s : Nat}
    {regs' : List (Reg × Val)}
    (h : FramesStackWF (top :: rest) a s) :
    FramesStackWF ({ top with regs := regs' } :: rest) a s := by
  cases rest with
  | nil => exact h
  | cons _ _ => exact h

theorem valBounded_mono {f1 f2 a1 a2 s1 s2 : Nat} {v : Val}
    (h : ValBounded f1 a1 s1 v) (hf : f1 ≤ f2) (ha : a1 ≤ a2) (hs : s1 ≤ s2) :
    ValBounded f2 a2 s2 v := by
  cases v with
  | imm _ => trivial
  | heapPtr _ => trivial
  | arenaPtr idx owner => exact ⟨Nat.le_trans h.1 hf, Nat.lt_of_lt_of_le h.2 ha⟩
  | sretPtr sid owner => exact ⟨Nat.le_trans h.1 hf, Nat.lt_of_lt_of_le h.2 hs⟩

theorem valHeapSafe_implies_bounded (f a s : Nat) {v : Val} (h : ValHeapSafe v) :
    ValBounded f a s v := by
  cases v with
  | imm _ => trivial
  | heapPtr _ => trivial
  | arenaPtr _ _ => exact False.elim h
  | sretPtr _ _ => exact False.elim h

theorem provCanStoreInHeap_implies_valHeapSafe {d mark sretMark : Nat} {p : RegProv} {v : Val}
    (hcan : provCanStoreInHeap p = true) (hm : ProvValMatch d mark sretMark p v) :
    ValHeapSafe v := by
  cases p with
  | scalar => rcases hm with ⟨n, rfl⟩; trivial
  | outerHeap => exact hm
  | localArena => simp [provCanStoreInHeap] at hcan
  | callerSret => simp [provCanStoreInHeap] at hcan

theorem framesRegsWF_imp {st st' : MachineState} {fs : List Frame} {a a' s s' : Nat}
    (hlive : ∀ v, ValLive st v → ValLive st' v)
    (ha : a ≤ a') (hs : s ≤ s')
    (h : FramesRegsWF st fs a s) : FramesRegsWF st' fs a' s' := by
  induction fs generalizing a a' s s' with
  | nil => trivial
  | cons f rest ih =>
      cases rest with
      | nil =>
          exact alistAll_imp
            (fun v ⟨hl, hb⟩ => ⟨hlive v hl, valBounded_mono hb (Nat.le_refl _) ha hs⟩) h
      | cons c rest' =>
          rcases h with ⟨htop, hrest⟩
          refine ⟨alistAll_imp
            (fun v ⟨hl, hb⟩ => ⟨hlive v hl, valBounded_mono hb (Nat.le_refl _) ha hs⟩) htop, ?_⟩
          exact ih (Nat.le_refl _) (Nat.le_refl _) hrest

theorem framesRegsWF_survive_bounded {st st' : MachineState} {maxF maxA maxS : Nat}
    (hsurv : ∀ v, ValLive st v → ValBounded maxF maxA maxS v → ValLive st' v) :
    ∀ {fs : List Frame} {a s : Nat},
      FramesStackWF fs a s →
      a ≤ maxA → s ≤ maxS →
      (∀ f, f ∈ fs → f.depth ≤ maxF) →
      FramesRegsWF st fs a s → FramesRegsWF st' fs a s
  | [], _, _, hst, _, _, _, _ => False.elim hst
  | [f], a, s, _, ha, hs, hd, hrf =>
      alistAll_imp
        (fun v ⟨hl, hb⟩ => ⟨hsurv v hl (valBounded_mono hb (hd f (List.Mem.head [])) ha hs), hb⟩)
        hrf
  | f :: g :: rs, a, s, ⟨_, _, hfm_le, _, hfs_le, hst_rest⟩, ha, hs, hd, ⟨htop, hrest⟩ => by
      have hf_le : f.depth ≤ maxF := hd f (List.Mem.head (g :: rs))
      refine ⟨alistAll_imp
        (fun v ⟨hl, hb⟩ => ⟨hsurv v hl (valBounded_mono hb hf_le ha hs), hb⟩) htop, ?_⟩
      exact framesRegsWF_survive_bounded hsurv hst_rest
        (Nat.le_trans hfm_le ha) (Nat.le_trans hfs_le hs)
        (fun x hx => hd x (List.Mem.tail f hx)) hrest

theorem readTopReg_live_and_bounded {st : MachineState} {top : Frame} {rest : List Frame}
    (hfs : st.frames = top :: rest) (hwf : MachineWF st) (r : Reg) :
    ValLive st (readTopReg st r) ∧
    ValBounded top.depth st.arena.length st.sretSlots.length (readTopReg st r) := by
  have hregs := hwf.regsWF
  rw [hfs] at hregs
  have htop : AlistAll (fun v => ValLive st v ∧ ValBounded top.depth st.arena.length st.sretSlots.length v) top.regs := by
    cases rest with
    | nil => exact hregs
    | cons _ _ => exact hregs.1
  unfold readTopReg
  rw [hfs]
  simp only []
  cases hlook : alistLookup top.regs r with
  | none => exact ⟨trivial, trivial⟩
  | some v =>
      simp only [Option.getD_some]
      exact alistAll_lookup
        (P := fun u => ValLive st u ∧ ValBounded top.depth st.arena.length st.sretSlots.length u)
        htop hlook

theorem valLive_same_mem {st st' : MachineState}
    (hflen : st'.frames.length = st.frames.length)
    (harena : st'.arena = st.arena)
    (hsret : st'.sretSlots = st.sretSlots)
    (hheap : st'.heap = st.heap)
    {v : Val} (hv : ValLive st v) : ValLive st' v := by
  cases v with
  | imm _ => trivial
  | arenaPtr idx owner =>
      rcases hv with ⟨ho, obj, hget, hown⟩
      exact ⟨by rw [hflen]; exact ho, obj, by rw [harena]; exact hget, hown⟩
  | sretPtr sid owner =>
      rcases hv with ⟨ho, slot, hget, hown⟩
      exact ⟨by rw [hflen]; exact ho, slot, by rw [hsret]; exact hget, hown⟩
  | heapPtr addr =>
      rcases hv with ⟨obj, hget, hlive⟩
      exact ⟨obj, by rw [hheap]; exact hget, hlive⟩

theorem writeTopReg_preserves_wf {st : MachineState} {top : Frame} {rest : List Frame}
    (hfs : st.frames = top :: rest) (hwf : MachineWF st) (r : Reg) (v : Val)
    (hlive : ValLive st v)
    (hbound : ValBounded top.depth st.arena.length st.sretSlots.length v) :
    MachineWF (writeTopReg st r v) := by
  have hst' : writeTopReg st r v =
      { st with frames := { top with regs := alistSet top.regs r v } :: rest } := by
    simp [writeTopReg, hfs]
  rw [hst']
  have hflen : ({ st with frames := { top with regs := alistSet top.regs r v } :: rest }).frames.length =
      st.frames.length := by
    simp [hfs]
  have hval : ∀ u, ValLive st u →
      ValLive { st with frames := { top with regs := alistSet top.regs r v } :: rest } u :=
    fun u hu => valLive_same_mem hflen rfl rfl rfl hu
  have hstack : FramesStackWF ({ top with regs := alistSet top.regs r v } :: rest)
      st.arena.length st.sretSlots.length := by
    have hs := hwf.stackWF
    rw [hfs] at hs
    exact framesStackWF_update_top_regs hs
  have hregs : FramesRegsWF
      { st with frames := { top with regs := alistSet top.regs r v } :: rest }
      ({ top with regs := alistSet top.regs r v } :: rest)
      st.arena.length st.sretSlots.length := by
    have hr := hwf.regsWF
    rw [hfs] at hr
    cases rest with
    | nil =>
        exact alistAll_set
          (alistAll_imp (fun u ⟨hl, hb⟩ => ⟨hval u hl, hb⟩) hr)
          ⟨hval v hlive, hbound⟩
    | cons c rest' =>
        rcases hr with ⟨htop, hrest⟩
        refine ⟨alistAll_set
          (alistAll_imp (fun u ⟨hl, hb⟩ => ⟨hval u hl, hb⟩) htop)
          ⟨hval v hlive, hbound⟩, ?_⟩
        exact framesRegsWF_imp hval (Nat.le_refl _) (Nat.le_refl _) hrest
  have hpartA : ArenaMarkPartition ({ top with regs := alistSet top.regs r v } :: rest) st.arena := by
    intro f hf idx obj hidx hget
    have hp := hwf.arenaPart
    rw [hfs] at hp
    cases hf with
    | head => exact hp top (List.Mem.head rest) idx obj hidx hget
    | tail _ hmem => exact hp f (List.Mem.tail top hmem) idx obj hidx hget
  have hpartS : SretMarkPartition ({ top with regs := alistSet top.regs r v } :: rest) st.sretSlots := by
    intro f hf sid slot hsid hget
    have hp := hwf.sretPart
    rw [hfs] at hp
    cases hf with
    | head => exact hp top (List.Mem.head rest) sid slot hsid hget
    | tail _ hmem => exact hp f (List.Mem.tail top hmem) sid slot hsid hget
  exact
    { noTrap := hwf.noTrap
      stackWF := hstack
      regsWF := hregs
      arenaOwners := listAll_imp
        (fun obj ⟨ho, hfs'⟩ => ⟨by rw [hflen]; exact ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval u hl, hs⟩) hfs'⟩)
        hwf.arenaOwners
      arenaPart := hpartA
      sretOwners := listAll_imp
        (fun slot ⟨ho, hfs'⟩ => ⟨by rw [hflen]; exact ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval u hl, hs⟩) hfs'⟩)
        hwf.sretOwners
      sretPart := hpartS
      heapFields := listAll_imp
        (fun obj hobj => fun hlive' => listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval u hl, hs⟩) (hobj hlive'))
        hwf.heapFields }

theorem provEnvSound_writeTopReg {st : MachineState} {top : Frame} {rest : List Frame}
    {env : ProvEnv} (hfs : st.frames = top :: rest)
    (hsound : ProvEnvSound st env) (dst : Reg) (p : RegProv) (v : Val)
    (hpv : ProvValMatch top.depth top.savedMark top.savedSretLen p v) :
    ProvEnvSound (writeTopReg st dst v) (setProv env dst p) := by
  unfold ProvEnvSound at hsound ⊢
  rw [hfs] at hsound
  simp only [writeTopReg, hfs]
  intro r
  unfold readTopReg
  simp only []
  by_cases heq : dst = r
  · subst heq
    simp only [setProv, lookupProv, alistLookup_set_eq, Option.getD_some]
    exact hpv
  · simp only [setProv, lookupProv, alistLookup_set_ne _ _ heq]
    have hprev := hsound r
    unfold readTopReg at hprev
    rw [hfs] at hprev
    exact hprev

/-! ## Section 6: Initial State & `enterSretCall` Preservation Theorems -/

theorem initMachineState_wf : MachineWF initMachineState := by
  refine
    { noTrap := rfl
      stackWF := ⟨rfl, rfl, rfl, Nat.le_refl 0, Nat.le_refl 0⟩
      regsWF := trivial
      arenaOwners := trivial
      arenaPart := fun f hf idx obj hidx _ => by
        cases hf with
        | head => simp at hidx
        | tail _ hnil => cases hnil
      sretOwners := trivial
      sretPart := fun f hf sid slot hsid _ => by
        cases hf with
        | head => simp at hsid
        | tail _ hnil => cases hnil
      heapFields := trivial }

/-- Entering a Tier-2 `sret` call preserves `MachineWF` and establishes `ProvEnvSound`
    for `initCalleeProvEnv`, with zero heap allocations and unchanged `liveHeapCount`. -/
theorem enterSretCall_preserves_wf {st : MachineState} (hwf : MachineWF st)
    (sretArity : Nat) (callerSretReg : Reg) (retDst : Reg) :
    MachineWF (enterSretCall st sretArity callerSretReg retDst) ∧
    ProvEnvSound (enterSretCall st sretArity callerSretReg retDst) initCalleeProvEnv ∧
    (enterSretCall st sretArity callerSretReg retDst).heapAllocCount = st.heapAllocCount ∧
    liveHeapCount (enterSretCall st sretArity callerSretReg retDst) = liveHeapCount st := by
  obtain ⟨caller, rest, hfs, hdepth⟩ := framesStackWF_head_depth hwf.stackWF
  let sid := st.sretSlots.length
  let sretSlot : SretObj := { owner := caller.depth, fields := List.replicate sretArity (.imm 0) }
  let sretVal : Val := .sretPtr sid caller.depth
  let caller' := { caller with regs := alistSet caller.regs callerSretReg sretVal }
  let callee : Frame :=
    { depth := caller.depth + 1
      savedMark := st.arena.length
      savedSretLen := sid + 1
      regs := [(0, sretVal)]
      retDst := retDst }
  let st' : MachineState :=
    { st with
      frames := callee :: caller' :: rest
      sretSlots := st.sretSlots ++ [sretSlot] }
  have heq : enterSretCall st sretArity callerSretReg retDst = st' := by
    simp [enterSretCall, hfs, st', callee, caller', sretVal, sretSlot, sid]
  rw [heq]
  have hflen : st'.frames.length = st.frames.length + 1 := by
    simp [st', hfs]
  have hslen : st'.sretSlots.length = sid + 1 := by
    simp [st', sid]
  have hvalLive : ∀ u, ValLive st u → ValLive st' u := by
    intro u hu
    cases u with
    | imm _ => trivial
    | arenaPtr idx owner =>
        rcases hu with ⟨ho, obj, hget, hown⟩
        exact ⟨by show owner < st'.frames.length; omega, obj, hget, hown⟩
    | sretPtr s owner =>
        rcases hu with ⟨ho, slot, hget, hown⟩
        have hs_lt : s < st.sretSlots.length := listGet?_some_lt hget
        exact ⟨by show owner < st'.frames.length; omega, slot, by
          show listGet? (st.sretSlots ++ [sretSlot]) s = some slot
          rw [listGet?_append_left hs_lt]; exact hget, hown⟩
    | heapPtr addr => exact hu
  have hsretValLive : ValLive st' sretVal := by
    refine ⟨by show caller.depth < st'.frames.length; omega, sretSlot, ?_, rfl⟩
    show listGet? (st.sretSlots ++ [sretSlot]) st.sretSlots.length = some sretSlot
    have h := listGet?_append_right st.sretSlots [sretSlot] 0
    simpa [listGet?] using h
  have hstack : FramesStackWF st'.frames st'.arena.length st'.sretSlots.length := by
    have hs := hwf.stackWF
    rw [hfs] at hs
    have hcallerM : caller.savedMark ≤ st.arena.length :=
      framesStackWF_le_arena hwf.stackWF caller (by rw [hfs]; exact List.Mem.head rest)
    have hcallerS : caller.savedSretLen ≤ sid :=
      framesStackWF_le_sret hwf.stackWF caller (by rw [hfs]; exact List.Mem.head rest)
    refine ⟨rfl, hcallerM, Nat.le_refl _, Nat.le_trans hcallerS (Nat.le_succ _), by show sid + 1 ≤ st'.sretSlots.length; omega, ?_⟩
    exact framesStackWF_update_top_regs (framesStackWF_mono_sret hs (Nat.le_succ _))
  have hregs : FramesRegsWF st' st'.frames st'.arena.length st'.sretSlots.length := by
    have hr := hwf.regsWF
    rw [hfs] at hr
    have hcalleeRegs : AlistAll
        (fun v => ValLive st' v ∧ ValBounded callee.depth st'.arena.length st'.sretSlots.length v)
        callee.regs := by
      refine ⟨⟨hsretValLive, ?_⟩, trivial⟩
      exact ⟨Nat.le_succ _, by show sid < st'.sretSlots.length; omega⟩
    refine ⟨hcalleeRegs, ?_⟩
    cases rest with
    | nil =>
        exact alistAll_set
          (alistAll_imp (fun u ⟨hl, hb⟩ => ⟨hvalLive u hl, valBounded_mono hb (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _)⟩) hr)
          ⟨hsretValLive, ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
    | cons c rest' =>
        rcases hr with ⟨htop, hrest⟩
        refine ⟨alistAll_set
          (alistAll_imp (fun u ⟨hl, hb⟩ => ⟨hvalLive u hl, valBounded_mono hb (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _)⟩) htop)
          ⟨hsretValLive, ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩, ?_⟩
        exact framesRegsWF_imp hvalLive (Nat.le_refl _) (Nat.le_refl _) hrest
  have hpartA : ArenaMarkPartition st'.frames st'.arena := by
    intro f hf idx obj hidx hget
    cases hf with
    | head =>
        have ho := (listAll_of_get hwf.arenaOwners hget).1
        show obj.owner < caller.depth + 1
        omega
    | tail _ hmem =>
        have hp := hwf.arenaPart
        rw [hfs] at hp
        cases hmem with
        | head => exact hp caller (List.Mem.head rest) idx obj hidx hget
        | tail _ hmem' => exact hp f (List.Mem.tail caller hmem') idx obj hidx hget
  have hpartS : SretMarkPartition st'.frames st'.sretSlots := by
    intro f hf s slot hs_lt hget
    cases hf with
    | head =>
        simp only [callee] at hs_lt ⊢
        by_cases hlt : s < st.sretSlots.length
        · rw [listGet?_append_left hlt] at hget
          have ho := (listAll_of_get hwf.sretOwners hget).1
          show slot.owner < caller.depth + 1
          omega
        · have hseq : s = st.sretSlots.length := by omega
          subst hseq
          have hget' : listGet? (st.sretSlots ++ [sretSlot]) (st.sretSlots.length + 0) = some sretSlot :=
            listGet?_append_right st.sretSlots [sretSlot] 0
          simp only [Nat.add_zero] at hget'
          rw [hget'] at hget
          cases hget
          exact Nat.lt_succ_self _
    | tail _ hmem =>
        have hfs_le : f.savedSretLen ≤ st.sretSlots.length := by
          cases hmem with
          | head => exact framesStackWF_le_sret hwf.stackWF caller (by rw [hfs]; exact List.Mem.head rest)
          | tail _ hmem' => exact framesStackWF_le_sret hwf.stackWF f (by rw [hfs]; exact List.Mem.tail caller hmem')
        have hs_lt' : s < st.sretSlots.length := Nat.lt_of_lt_of_le hs_lt hfs_le
        rw [listGet?_append_left hs_lt'] at hget
        have hp := hwf.sretPart
        rw [hfs] at hp
        cases hmem with
        | head => exact hp caller (List.Mem.head rest) s slot hs_lt hget
        | tail _ hmem' => exact hp f (List.Mem.tail caller hmem') s slot hs_lt hget
  have hsretOwners : ListAll (fun slot => slot.owner < st'.frames.length ∧
      ListAll (fun v => ValLive st' v ∧ ValHeapSafe v) slot.fields) st'.sretSlots := by
    refine listAll_append
      (listAll_imp (fun slot ⟨ho, hfs'⟩ =>
        ⟨by omega, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hvalLive u hl, hs⟩) hfs'⟩) hwf.sretOwners)
      ?_
    exact ⟨⟨by show caller.depth < st'.frames.length; omega, listAll_replicate ⟨trivial, trivial⟩ sretArity⟩, trivial⟩
  have hwf' : MachineWF st' :=
    { noTrap := hwf.noTrap
      stackWF := hstack
      regsWF := hregs
      arenaOwners := listAll_imp
        (fun obj ⟨ho, hfs'⟩ => ⟨by omega, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hvalLive u hl, hs⟩) hfs'⟩)
        hwf.arenaOwners
      arenaPart := hpartA
      sretOwners := hsretOwners
      sretPart := hpartS
      heapFields := listAll_imp
        (fun obj hobj => fun hlive' => listAll_imp (fun u ⟨hl, hs⟩ => ⟨hvalLive u hl, hs⟩) (hobj hlive'))
        hwf.heapFields }
  have hprov : ProvEnvSound st' initCalleeProvEnv := by
    unfold ProvEnvSound
    simp only [st']
    intro r
    unfold readTopReg
    simp only [callee, initCalleeProvEnv, lookupProv, alistLookup]
    by_cases hr : 0 = r
    · subst hr
      simp only [↓reduceIte, Option.getD_some, ProvValMatch]
      exact ⟨sid, caller.depth, rfl, Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · simp only [hr, ↓reduceIte, Option.getD_none, ProvValMatch]
      exact ⟨0, rfl⟩
  exact ⟨hwf', hprov, rfl, rfl⟩

/-! ## Section 7: Single-Step & Multi-Step Tier-2 Soundness Theorems -/

/-- Every statically verified Tier-2 instruction preserves `MachineWF`, `ProvEnvSound`,
    `heapAllocCount` (zero heap allocations), `liveHeapCount` (zero heap leaks), and
    preserves all outer-frame arena objects (`idx < top.savedMark`) verbatim. -/
theorem tier2_step_preserves_wf {st : MachineState} {env env' : ProvEnv} {ins : Instr}
    (hwf : MachineWF st) (hsound : ProvEnvSound st env)
    (hver : tier2VerifyInstr env ins = some env') :
    MachineWF (stepInstr st ins) ∧
    ProvEnvSound (stepInstr st ins) env' ∧
    (stepInstr st ins).heapAllocCount = st.heapAllocCount ∧
    liveHeapCount (stepInstr st ins) = liveHeapCount st ∧
    (∀ top rest, st.frames = top :: rest →
      ∃ top', (stepInstr st ins).frames = top' :: rest ∧
        top'.depth = top.depth ∧
        top'.savedMark = top.savedMark ∧
        top'.savedSretLen = top.savedSretLen ∧
        top'.retDst = top.retDst ∧
        (∀ idx, idx < top.savedMark → listGet? (stepInstr st ins).arena idx = listGet? st.arena idx)) := by
  obtain ⟨top, rest, hfs, hdepth⟩ := framesStackWF_head_depth hwf.stackWF
  have hsound_top : ∀ r, ProvValMatch top.depth top.savedMark top.savedSretLen
      (lookupProv env r) (readTopReg st r) := by
    unfold ProvEnvSound at hsound
    rw [hfs] at hsound
    exact hsound
  cases ins with
  | loadImm dst n =>
      simp only [tier2VerifyInstr] at hver; cases hver
      have hstep : stepInstr st (.loadImm dst n) = writeTopReg st dst (.imm n) := by
        simp [stepInstr, hfs]
      rw [hstep]
      refine ⟨writeTopReg_preserves_wf hfs hwf dst (.imm n) trivial trivial,
              provEnvSound_writeTopReg hfs hsound dst .scalar (.imm n) ⟨n, rfl⟩,
              by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
      intro t r htr; rw [hfs] at htr; cases htr
      exact ⟨{ top with regs := alistSet top.regs dst (.imm n) },
             by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
             fun _ _ => by simp [writeTopReg, hfs]⟩
  | addImm dst src k =>
      simp only [tier2VerifyInstr] at hver; cases hver
      have hstep : ∃ m, stepInstr st (.addImm dst src k) = writeTopReg st dst (.imm m) := by
        simp only [stepInstr, hfs]
        cases readTopReg st src with
        | imm n => exact ⟨n + k, rfl⟩
        | _ => exact ⟨k, rfl⟩
      rcases hstep with ⟨m, hstep⟩
      rw [hstep]
      refine ⟨writeTopReg_preserves_wf hfs hwf dst (.imm m) trivial trivial,
              provEnvSound_writeTopReg hfs hsound dst .scalar (.imm m) ⟨m, rfl⟩,
              by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
      intro t r htr; rw [hfs] at htr; cases htr
      exact ⟨{ top with regs := alistSet top.regs dst (.imm m) },
             by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
             fun _ _ => by simp [writeTopReg, hfs]⟩
  | copyReg dst src =>
      simp only [tier2VerifyInstr] at hver; cases hver
      have hstep : stepInstr st (.copyReg dst src) = writeTopReg st dst (readTopReg st src) := by
        simp [stepInstr, hfs]
      rw [hstep]
      have hrb := readTopReg_live_and_bounded hfs hwf src
      refine ⟨writeTopReg_preserves_wf hfs hwf dst (readTopReg st src) hrb.1 hrb.2,
              provEnvSound_writeTopReg hfs hsound dst (lookupProv env src) (readTopReg st src) (hsound_top src),
              by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
      intro t r htr; rw [hfs] at htr; cases htr
      exact ⟨{ top with regs := alistSet top.regs dst (readTopReg st src) },
             by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
             fun _ _ => by simp [writeTopReg, hfs]⟩
  | allocFrameArena dst arity =>
      simp only [tier2VerifyInstr] at hver; cases hver
      let idx := st.arena.length
      let obj : ArenaObj := { owner := top.depth, fields := List.replicate arity (.imm 0) }
      let st1 := { st with arena := st.arena ++ [obj] }
      have hstep : stepInstr st (.allocFrameArena dst arity) =
          writeTopReg st1 dst (.arenaPtr idx top.depth) := by
        simp [stepInstr, hfs, st1, obj, idx]
      rw [hstep]
      have hmark_le : top.savedMark ≤ st.arena.length :=
        framesStackWF_le_arena hwf.stackWF top (by rw [hfs]; exact List.Mem.head rest)
      have hval1 : ∀ u, ValLive st u → ValLive st1 u := by
        intro u hu
        cases u with
        | imm _ => trivial
        | arenaPtr i o =>
            rcases hu with ⟨ho, ob, hget, hown⟩
            have hi : i < st.arena.length := listGet?_some_lt hget
            exact ⟨ho, ob, by show listGet? (st.arena ++ [obj]) i = some ob; rw [listGet?_append_left hi]; exact hget, hown⟩
        | sretPtr _ _ => exact hu
        | heapPtr _ => exact hu
      have hwf1 : MachineWF st1 :=
        { noTrap := hwf.noTrap
          stackWF := framesStackWF_mono_arena hwf.stackWF (by simp [st1])
          regsWF := framesRegsWF_imp hval1 (by simp [st1]) (Nat.le_refl _) hwf.regsWF
          arenaOwners := listAll_append
            (listAll_imp (fun ob ⟨ho, hfl⟩ => ⟨ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval1 u hl, hs⟩) hfl⟩) hwf.arenaOwners)
            ⟨⟨by show top.depth < st1.frames.length; simp only [st1]; omega, listAll_replicate ⟨trivial, trivial⟩ arity⟩, trivial⟩
          arenaPart := fun f hf i ob hi hget => by
            have hf_le : f.savedMark ≤ st.arena.length := framesStackWF_le_arena hwf.stackWF f hf
            have hi_lt : i < st.arena.length := Nat.lt_of_lt_of_le hi hf_le
            rw [listGet?_append_left hi_lt] at hget
            exact hwf.arenaPart f hf i ob hi hget
          sretOwners := listAll_imp (fun sl ⟨ho, hfl⟩ => ⟨ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval1 u hl, hs⟩) hfl⟩) hwf.sretOwners
          sretPart := hwf.sretPart
          heapFields := listAll_imp (fun ob hob => fun hl => listAll_imp (fun u ⟨hl', hs⟩ => ⟨hval1 u hl', hs⟩) (hob hl)) hwf.heapFields }
      have hptrLive : ValLive st1 (.arenaPtr idx top.depth) := by
        refine ⟨by show top.depth < st1.frames.length; simp only [st1]; omega, obj, ?_, rfl⟩
        show listGet? (st.arena ++ [obj]) st.arena.length = some obj
        have h := listGet?_append_right st.arena [obj] 0
        simpa [listGet?] using h
      have hptrBound : ValBounded top.depth st1.arena.length st1.sretSlots.length (.arenaPtr idx top.depth) :=
        ⟨Nat.le_refl _, by simp [st1, idx]⟩
      have hsound1 : ProvEnvSound st1 env := by
        unfold ProvEnvSound at hsound ⊢
        simpa [st1, readTopReg, hfs] using hsound
      have hfs1 : st1.frames = top :: rest := hfs
      refine ⟨writeTopReg_preserves_wf hfs1 hwf1 dst (.arenaPtr idx top.depth) hptrLive hptrBound,
              provEnvSound_writeTopReg hfs1 hsound1 dst .localArena (.arenaPtr idx top.depth) ⟨idx, rfl, hmark_le⟩,
              by simp [writeTopReg, st1, hfs], by simp [liveHeapCount, writeTopReg, st1, hfs], ?_⟩
      intro t r htr; rw [hfs] at htr; cases htr
      refine ⟨{ top with regs := alistSet top.regs dst (.arenaPtr idx top.depth) },
              by simp [writeTopReg, st1, hfs], rfl, rfl, rfl, rfl, ?_⟩
      intro i hi
      have hi_lt : i < st.arena.length := Nat.lt_of_lt_of_le hi hmark_le
      simp only [writeTopReg, st1, hfs]
      exact listGet?_append_left hi_lt
  | arenaStore ptrReg field valReg =>
      simp only [tier2VerifyInstr] at hver
      have hptr_prov : lookupProv env ptrReg = .localArena := by
        cases h1 : lookupProv env ptrReg <;> simp [h1] at hver ⊢
      rw [hptr_prov] at hver
      have hcan : provCanStoreInHeap (lookupProv env valReg) = true := by
        cases h2 : provCanStoreInHeap (lookupProv env valReg) <;> simp [h2] at hver ⊢
      rw [hcan] at hver; simp at hver; subst hver
      have hval_safe : ValHeapSafe (readTopReg st valReg) :=
        provCanStoreInHeap_implies_valHeapSafe hcan (hsound_top valReg)
      have hptr_match := hsound_top ptrReg
      rw [hptr_prov] at hptr_match
      rcases hptr_match with ⟨idx, hptr_val, hidx_ge⟩
      have hptr_live := (readTopReg_live_and_bounded hfs hwf ptrReg).1
      rw [hptr_val] at hptr_live
      rcases hptr_live with ⟨howner_lt, obj, hget_obj, hobj_owner⟩
      have hval_live := (readTopReg_live_and_bounded hfs hwf valReg).1
      have howner_lt' : top.depth < (top :: rest).length := by rw [← hfs]; exact howner_lt
      cases hset_f : listSet? obj.fields field (readTopReg st valReg) with
      | none =>
          have hstep : stepInstr st (.arenaStore ptrReg field valReg) = st := by
            unfold stepInstr
            rw [hfs]; simp only [hptr_val, howner_lt', ↓reduceIte, hget_obj, hobj_owner, hset_f]
          rw [hstep]
          refine ⟨hwf, hsound, rfl, rfl, ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          exact ⟨top, hfs, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      | some fields' =>
          have hidx_lt : idx < st.arena.length := listGet?_some_lt hget_obj
          obtain ⟨arena', hset_a⟩ := listSet?_exists st.arena idx { obj with fields := fields' } hidx_lt
          have hstep : stepInstr st (.arenaStore ptrReg field valReg) = { st with arena := arena' } := by
            unfold stepInstr
            rw [hfs]; simp only [hptr_val, howner_lt', ↓reduceIte, hget_obj, hobj_owner, hset_f]
            rw [← hobj_owner, hset_a]
          rw [hstep]
          have hlen_a : arena'.length = st.arena.length := listSet?_length hset_a
          have hval' : ∀ u, ValLive st u → ValLive { st with arena := arena' } u := by
            intro u hu
            cases u with
            | imm _ => trivial
            | arenaPtr i o =>
                rcases hu with ⟨ho, ob, hgi, hown⟩
                by_cases hi : i = idx
                · subst hi
                  rw [hget_obj] at hgi; cases hgi
                  exact ⟨ho, { obj with fields := fields' }, listGet?_listSet?_eq hset_a, hown⟩
                · exact ⟨ho, ob, by rw [listGet?_listSet?_ne hset_a hi]; exact hgi, hown⟩
            | sretPtr _ _ => exact hu
            | heapPtr _ => exact hu
          have hobj_wf := listAll_of_get hwf.arenaOwners hget_obj
          have hnew_fields : ListAll (fun u => ValLive { st with arena := arena' } u ∧ ValHeapSafe u) fields' :=
            listAll_set?
              (listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval' u hl, hs⟩) hobj_wf.2)
              ⟨hval' _ hval_live, hval_safe⟩ hset_f
          have hwf' : MachineWF { st with arena := arena' } :=
            { noTrap := hwf.noTrap
              stackWF := by rw [hlen_a]; exact hwf.stackWF
              regsWF := by rw [hlen_a]; exact framesRegsWF_imp hval' (Nat.le_refl _) (Nat.le_refl _) hwf.regsWF
              arenaOwners := listAll_set? (v := { obj with fields := fields' })
                (listAll_imp (fun ob ⟨ho, hfl⟩ => ⟨ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval' u hl, hs⟩) hfl⟩) hwf.arenaOwners)
                ⟨hobj_wf.1, hnew_fields⟩ hset_a
              arenaPart := fun f hf i ob hi hgi => by
                by_cases heq : i = idx
                · subst heq
                  rw [listGet?_listSet?_eq hset_a] at hgi; cases hgi
                  exact hwf.arenaPart f hf i obj hi hget_obj
                · rw [listGet?_listSet?_ne hset_a heq] at hgi
                  exact hwf.arenaPart f hf i ob hi hgi
              sretOwners := listAll_imp (fun sl ⟨ho, hfl⟩ => ⟨ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval' u hl, hs⟩) hfl⟩) hwf.sretOwners
              sretPart := hwf.sretPart
              heapFields := listAll_imp (fun ob hob => fun hl => listAll_imp (fun u ⟨hl', hs⟩ => ⟨hval' u hl', hs⟩) (hob hl)) hwf.heapFields }
          have hsound' : ProvEnvSound { st with arena := arena' } env := by
            unfold ProvEnvSound at hsound ⊢
            simpa [readTopReg, hfs] using hsound
          refine ⟨hwf', hsound', rfl, rfl, ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          refine ⟨top, hfs, rfl, rfl, rfl, rfl, ?_⟩
          intro i hi
          have hne : i ≠ idx := by omega
          exact listGet?_listSet?_ne hset_a hne
  | arenaLoad dst ptrReg field =>
      simp only [tier2VerifyInstr] at hver
      have hptr_prov : lookupProv env ptrReg = .localArena := by
        cases h1 : lookupProv env ptrReg <;> simp [h1] at hver ⊢
      have henv_eq : env' = setProv env dst .outerHeap := by
        rw [hptr_prov] at hver; cases hver; rfl
      subst henv_eq
      have hptr_match := hsound_top ptrReg
      rw [hptr_prov] at hptr_match
      rcases hptr_match with ⟨idx, hptr_val, _⟩
      have hptr_live := (readTopReg_live_and_bounded hfs hwf ptrReg).1
      rw [hptr_val] at hptr_live
      rcases hptr_live with ⟨howner_lt, obj, hget_obj, hobj_owner⟩
      have hobj_wf := listAll_of_get hwf.arenaOwners hget_obj
      have howner_lt' : top.depth < (top :: rest).length := by rw [← hfs]; exact howner_lt
      cases hget_f : listGet? obj.fields field with
      | none =>
          have hstep : stepInstr st (.arenaLoad dst ptrReg field) = writeTopReg st dst (.imm 0) := by
            unfold stepInstr
            rw [hfs]; simp only [hptr_val, howner_lt', ↓reduceIte, hget_obj, hobj_owner, hget_f]
          rw [hstep]
          refine ⟨writeTopReg_preserves_wf hfs hwf dst (.imm 0) trivial trivial,
                  provEnvSound_writeTopReg hfs hsound dst .outerHeap (.imm 0) trivial,
                  by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          exact ⟨{ top with regs := alistSet top.regs dst (.imm 0) },
                 by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
                 fun _ _ => by simp [writeTopReg, hfs]⟩
      | some v =>
          have hstep : stepInstr st (.arenaLoad dst ptrReg field) = writeTopReg st dst v := by
            unfold stepInstr
            rw [hfs]; simp only [hptr_val, howner_lt', ↓reduceIte, hget_obj, hobj_owner, hget_f]
          rw [hstep]
          have hv_wf := listAll_of_get hobj_wf.2 hget_f
          refine ⟨writeTopReg_preserves_wf hfs hwf dst v hv_wf.1
                    (valHeapSafe_implies_bounded top.depth st.arena.length st.sretSlots.length hv_wf.2),
                  provEnvSound_writeTopReg hfs hsound dst .outerHeap v hv_wf.2,
                  by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          exact ⟨{ top with regs := alistSet top.regs dst v },
                 by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
                 fun _ _ => by simp [writeTopReg, hfs]⟩
  | sretStore sretReg field valReg =>
      simp only [tier2VerifyInstr] at hver
      have hsret_prov : lookupProv env sretReg = .callerSret := by
        cases h1 : lookupProv env sretReg <;> simp [h1] at hver ⊢
      rw [hsret_prov] at hver
      have hcan : provCanStoreInHeap (lookupProv env valReg) = true := by
        cases h2 : provCanStoreInHeap (lookupProv env valReg) <;> simp [h2] at hver ⊢
      rw [hcan] at hver; simp at hver; subst hver
      have hval_safe : ValHeapSafe (readTopReg st valReg) :=
        provCanStoreInHeap_implies_valHeapSafe hcan (hsound_top valReg)
      have hsret_match := hsound_top sretReg
      rw [hsret_prov] at hsret_match
      rcases hsret_match with ⟨sid, owner, hsret_val, _, _⟩
      have hsret_live := (readTopReg_live_and_bounded hfs hwf sretReg).1
      rw [hsret_val] at hsret_live
      rcases hsret_live with ⟨howner_lt, slot, hget_slot, hslot_owner⟩
      have hval_live := (readTopReg_live_and_bounded hfs hwf valReg).1
      have howner_lt' : owner < (top :: rest).length := by rw [← hfs]; exact howner_lt
      cases hset_f : listSet? slot.fields field (readTopReg st valReg) with
      | none =>
          have hstep : stepInstr st (.sretStore sretReg field valReg) = st := by
            unfold stepInstr
            rw [hfs]; simp only [hsret_val, howner_lt', ↓reduceIte, hget_slot, hslot_owner, hset_f]
          rw [hstep]
          refine ⟨hwf, hsound, rfl, rfl, ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          exact ⟨top, hfs, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      | some fields' =>
          have hsid_lt : sid < st.sretSlots.length := listGet?_some_lt hget_slot
          obtain ⟨slots', hset_s⟩ := listSet?_exists st.sretSlots sid { slot with fields := fields' } hsid_lt
          have hstep : stepInstr st (.sretStore sretReg field valReg) = { st with sretSlots := slots' } := by
            unfold stepInstr
            rw [hfs]; simp only [hsret_val, howner_lt', ↓reduceIte, hget_slot, hslot_owner, hset_f]
            rw [← hslot_owner, hset_s]
          rw [hstep]
          have hlen_s : slots'.length = st.sretSlots.length := listSet?_length hset_s
          have hval' : ∀ u, ValLive st u → ValLive { st with sretSlots := slots' } u := by
            intro u hu
            cases u with
            | imm _ => trivial
            | arenaPtr _ _ => exact hu
            | sretPtr s o =>
                rcases hu with ⟨ho, sl, hgs, hown⟩
                by_cases hs : s = sid
                · subst hs
                  rw [hget_slot] at hgs; cases hgs
                  exact ⟨ho, { slot with fields := fields' }, listGet?_listSet?_eq hset_s, hown⟩
                · exact ⟨ho, sl, by rw [listGet?_listSet?_ne hset_s hs]; exact hgs, hown⟩
            | heapPtr _ => exact hu
          have hslot_wf := listAll_of_get hwf.sretOwners hget_slot
          have hnew_fields : ListAll (fun u => ValLive { st with sretSlots := slots' } u ∧ ValHeapSafe u) fields' :=
            listAll_set?
              (listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval' u hl, hs⟩) hslot_wf.2)
              ⟨hval' _ hval_live, hval_safe⟩ hset_f
          have hwf' : MachineWF { st with sretSlots := slots' } :=
            { noTrap := hwf.noTrap
              stackWF := by rw [hlen_s]; exact hwf.stackWF
              regsWF := by rw [hlen_s]; exact framesRegsWF_imp hval' (Nat.le_refl _) (Nat.le_refl _) hwf.regsWF
              arenaOwners := listAll_imp (fun ob ⟨ho, hfl⟩ => ⟨ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval' u hl, hs⟩) hfl⟩) hwf.arenaOwners
              arenaPart := hwf.arenaPart
              sretOwners := listAll_set? (v := { slot with fields := fields' })
                (listAll_imp (fun sl ⟨ho, hfl⟩ => ⟨ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval' u hl, hs⟩) hfl⟩) hwf.sretOwners)
                ⟨hslot_wf.1, hnew_fields⟩ hset_s
              sretPart := fun f hf s sl hs hgs => by
                by_cases heq : s = sid
                · subst heq
                  rw [listGet?_listSet?_eq hset_s] at hgs; cases hgs
                  exact hwf.sretPart f hf s slot hs hget_slot
                · rw [listGet?_listSet?_ne hset_s heq] at hgs
                  exact hwf.sretPart f hf s sl hs hgs
              heapFields := listAll_imp (fun ob hob => fun hl => listAll_imp (fun u ⟨hl', hs⟩ => ⟨hval' u hl', hs⟩) (hob hl)) hwf.heapFields }
          have hsound' : ProvEnvSound { st with sretSlots := slots' } env := by
            unfold ProvEnvSound at hsound ⊢
            simpa [readTopReg, hfs] using hsound
          refine ⟨hwf', hsound', rfl, rfl, ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          exact ⟨top, hfs, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | sretLoad dst sretReg field =>
      simp only [tier2VerifyInstr] at hver
      have hsret_prov : lookupProv env sretReg = .callerSret := by
        cases h1 : lookupProv env sretReg <;> simp [h1] at hver ⊢
      have henv_eq : env' = setProv env dst .outerHeap := by
        rw [hsret_prov] at hver; cases hver; rfl
      subst henv_eq
      have hsret_match := hsound_top sretReg
      rw [hsret_prov] at hsret_match
      rcases hsret_match with ⟨sid, owner, hsret_val, _, _⟩
      have hsret_live := (readTopReg_live_and_bounded hfs hwf sretReg).1
      rw [hsret_val] at hsret_live
      rcases hsret_live with ⟨howner_lt, slot, hget_slot, hslot_owner⟩
      have hslot_wf := listAll_of_get hwf.sretOwners hget_slot
      have howner_lt' : owner < (top :: rest).length := by rw [← hfs]; exact howner_lt
      cases hget_f : listGet? slot.fields field with
      | none =>
          have hstep : stepInstr st (.sretLoad dst sretReg field) = writeTopReg st dst (.imm 0) := by
            unfold stepInstr
            rw [hfs]; simp only [hsret_val, howner_lt', ↓reduceIte, hget_slot, hslot_owner, hget_f]
          rw [hstep]
          refine ⟨writeTopReg_preserves_wf hfs hwf dst (.imm 0) trivial trivial,
                  provEnvSound_writeTopReg hfs hsound dst .outerHeap (.imm 0) trivial,
                  by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          exact ⟨{ top with regs := alistSet top.regs dst (.imm 0) },
                 by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
                 fun _ _ => by simp [writeTopReg, hfs]⟩
      | some v =>
          have hstep : stepInstr st (.sretLoad dst sretReg field) = writeTopReg st dst v := by
            unfold stepInstr
            rw [hfs]; simp only [hsret_val, howner_lt', ↓reduceIte, hget_slot, hslot_owner, hget_f]
          rw [hstep]
          have hv_wf := listAll_of_get hslot_wf.2 hget_f
          refine ⟨writeTopReg_preserves_wf hfs hwf dst v hv_wf.1
                    (valHeapSafe_implies_bounded top.depth st.arena.length st.sretSlots.length hv_wf.2),
                  provEnvSound_writeTopReg hfs hsound dst .outerHeap v hv_wf.2,
                  by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          exact ⟨{ top with regs := alistSet top.regs dst v },
                 by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
                 fun _ _ => by simp [writeTopReg, hfs]⟩
  | allocHeap _ _ =>
      simp [tier2VerifyInstr] at hver
  | heapStore ptrReg field valReg =>
      simp only [tier2VerifyInstr] at hver
      have hptr_prov : lookupProv env ptrReg = .outerHeap := by
        cases h1 : lookupProv env ptrReg <;> simp [h1] at hver ⊢
      rw [hptr_prov] at hver
      have hcan : provCanStoreInHeap (lookupProv env valReg) = true := by
        cases h2 : provCanStoreInHeap (lookupProv env valReg) <;> simp [h2] at hver ⊢
      rw [hcan] at hver; simp at hver; subst hver
      have hval_safe : ValHeapSafe (readTopReg st valReg) :=
        provCanStoreInHeap_implies_valHeapSafe hcan (hsound_top valReg)
      have hptr_safe : ValHeapSafe (readTopReg st ptrReg) := by
        have hm := hsound_top ptrReg; rw [hptr_prov] at hm; exact hm
      have hptr_live := (readTopReg_live_and_bounded hfs hwf ptrReg).1
      have hval_live := (readTopReg_live_and_bounded hfs hwf valReg).1
      cases hptr_val : readTopReg st ptrReg with
      | imm _ =>
          have hstep : stepInstr st (.heapStore ptrReg field valReg) = st := by
            simp [stepInstr, hfs, hptr_val]
          rw [hstep]
          refine ⟨hwf, hsound, rfl, rfl, ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          exact ⟨top, hfs, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      | arenaPtr _ _ =>
          rw [hptr_val] at hptr_safe; exact False.elim hptr_safe
      | sretPtr _ _ =>
          rw [hptr_val] at hptr_safe; exact False.elim hptr_safe
      | heapPtr addr =>
          rw [hptr_val] at hptr_live
          rcases hptr_live with ⟨obj, hget_obj, hobj_live⟩
          cases hset_f : listSet? obj.fields field (readTopReg st valReg) with
          | none =>
              have hstep : stepInstr st (.heapStore ptrReg field valReg) = st := by
                simp [stepInstr, hfs, hptr_val, hget_obj, hobj_live, hset_f]
              rw [hstep]
              refine ⟨hwf, hsound, rfl, rfl, ?_⟩
              intro t r htr; rw [hfs] at htr; cases htr
              exact ⟨top, hfs, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
          | some fields' =>
              have haddr_lt : addr < st.heap.length := listGet?_some_lt hget_obj
              obtain ⟨heap', hset_h⟩ := listSet?_exists st.heap addr { obj with fields := fields' } haddr_lt
              have hstep : stepInstr st (.heapStore ptrReg field valReg) = { st with heap := heap' } := by
                unfold stepInstr
                rw [hfs]; simp only [hptr_val, hget_obj, hobj_live, ↓reduceIte, hset_f]
                rw [← hobj_live, hset_h]
              rw [hstep]
              have hval' : ∀ u, ValLive st u → ValLive { st with heap := heap' } u := by
                intro u hu
                cases u with
                | imm _ => trivial
                | arenaPtr _ _ => exact hu
                | sretPtr _ _ => exact hu
                | heapPtr a =>
                    rcases hu with ⟨ob, hga, hlo⟩
                    by_cases ha : a = addr
                    · subst ha
                      rw [hget_obj] at hga; cases hga
                      exact ⟨{ obj with fields := fields' }, listGet?_listSet?_eq hset_h, hlo⟩
                    · exact ⟨ob, by rw [listGet?_listSet?_ne hset_h ha]; exact hga, hlo⟩
              have hobj_wf := listAll_of_get hwf.heapFields hget_obj hobj_live
              have hnew_fields : ListAll (fun u => ValLive { st with heap := heap' } u ∧ ValHeapSafe u) fields' :=
                listAll_set?
                  (listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval' u hl, hs⟩) hobj_wf)
                  ⟨hval' _ hval_live, hval_safe⟩ hset_f
              have hwf' : MachineWF { st with heap := heap' } :=
                { noTrap := hwf.noTrap
                  stackWF := hwf.stackWF
                  regsWF := framesRegsWF_imp hval' (Nat.le_refl _) (Nat.le_refl _) hwf.regsWF
                  arenaOwners := listAll_imp (fun ob ⟨ho, hfl⟩ => ⟨ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval' u hl, hs⟩) hfl⟩) hwf.arenaOwners
                  arenaPart := hwf.arenaPart
                  sretOwners := listAll_imp (fun sl ⟨ho, hfl⟩ => ⟨ho, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hval' u hl, hs⟩) hfl⟩) hwf.sretOwners
                  sretPart := hwf.sretPart
                  heapFields := listAll_set?
                    (listAll_imp (fun ob hob => fun hl => listAll_imp (fun u ⟨hl', hs⟩ => ⟨hval' u hl', hs⟩) (hob hl)) hwf.heapFields)
                    (fun _ => hnew_fields) hset_h }
              have hlive_eq : liveHeapCount { st with heap := heap' } = liveHeapCount st := by
                unfold liveHeapCount
                simp only []
                have hfilt : ∀ (hs hs' : List HeapObj) (a : Nat) (o : HeapObj) (fs' : List Val),
                    listGet? hs a = some o →
                    listSet? hs a { o with fields := fs' } = some hs' →
                    (hs'.filter (fun x => x.live)).length = (hs.filter (fun x => x.live)).length := by
                  intro hs
                  induction hs with
                  | nil => intro _ _ _ _ hget; cases hget
                  | cons x xs ih =>
                      intro hs' a o fs' hget hset
                      cases a with
                      | zero =>
                          simp [listGet?] at hget; subst hget
                          simp [listSet?] at hset; subst hset
                          simp only [List.filter]
                          cases x.live <;> rfl
                      | succ n =>
                          simp [listGet?] at hget
                          simp only [listSet?] at hset
                          cases hrec : listSet? xs n { o with fields := fs' } with
                          | none => rw [hrec] at hset; cases hset
                          | some tail =>
                              rw [hrec] at hset; cases hset
                              have hsub := ih tail n o fs' hget hrec
                              simp only [List.filter]
                              cases x.live <;> simp [hsub]
                exact hfilt st.heap heap' addr obj fields' hget_obj hset_h
              have hsound' : ProvEnvSound { st with heap := heap' } env := by
                unfold ProvEnvSound at hsound ⊢
                simpa [readTopReg, hfs] using hsound
              refine ⟨hwf', hsound', rfl, hlive_eq, ?_⟩
              intro t r htr; rw [hfs] at htr; cases htr
              exact ⟨top, hfs, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | heapLoad dst ptrReg field =>
      simp only [tier2VerifyInstr] at hver
      have hptr_prov : lookupProv env ptrReg = .outerHeap := by
        cases h1 : lookupProv env ptrReg <;> simp [h1] at hver ⊢
      have henv_eq : env' = setProv env dst .outerHeap := by
        rw [hptr_prov] at hver; cases hver; rfl
      subst henv_eq
      have hptr_safe : ValHeapSafe (readTopReg st ptrReg) := by
        have hm := hsound_top ptrReg; rw [hptr_prov] at hm; exact hm
      have hptr_live := (readTopReg_live_and_bounded hfs hwf ptrReg).1
      cases hptr_val : readTopReg st ptrReg with
      | imm _ =>
          have hstep : stepInstr st (.heapLoad dst ptrReg field) = writeTopReg st dst (.imm 0) := by
            simp [stepInstr, hfs, hptr_val]
          rw [hstep]
          refine ⟨writeTopReg_preserves_wf hfs hwf dst (.imm 0) trivial trivial,
                  provEnvSound_writeTopReg hfs hsound dst .outerHeap (.imm 0) trivial,
                  by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
          intro t r htr; rw [hfs] at htr; cases htr
          exact ⟨{ top with regs := alistSet top.regs dst (.imm 0) },
                 by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
                 fun _ _ => by simp [writeTopReg, hfs]⟩
      | arenaPtr _ _ =>
          rw [hptr_val] at hptr_safe; exact False.elim hptr_safe
      | sretPtr _ _ =>
          rw [hptr_val] at hptr_safe; exact False.elim hptr_safe
      | heapPtr addr =>
          rw [hptr_val] at hptr_live
          rcases hptr_live with ⟨obj, hget_obj, hobj_live⟩
          have hobj_wf := listAll_of_get hwf.heapFields hget_obj hobj_live
          cases hget_f : listGet? obj.fields field with
          | none =>
              have hstep : stepInstr st (.heapLoad dst ptrReg field) = writeTopReg st dst (.imm 0) := by
                simp [stepInstr, hfs, hptr_val, hget_obj, hobj_live, hget_f]
              rw [hstep]
              refine ⟨writeTopReg_preserves_wf hfs hwf dst (.imm 0) trivial trivial,
                      provEnvSound_writeTopReg hfs hsound dst .outerHeap (.imm 0) trivial,
                      by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
              intro t r htr; rw [hfs] at htr; cases htr
              exact ⟨{ top with regs := alistSet top.regs dst (.imm 0) },
                     by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
                     fun _ _ => by simp [writeTopReg, hfs]⟩
          | some v =>
              have hstep : stepInstr st (.heapLoad dst ptrReg field) = writeTopReg st dst v := by
                simp [stepInstr, hfs, hptr_val, hget_obj, hobj_live, hget_f]
              rw [hstep]
              have hv_wf := listAll_of_get hobj_wf hget_f
              refine ⟨writeTopReg_preserves_wf hfs hwf dst v hv_wf.1
                        (valHeapSafe_implies_bounded top.depth st.arena.length st.sretSlots.length hv_wf.2),
                      provEnvSound_writeTopReg hfs hsound dst .outerHeap v hv_wf.2,
                      by simp [writeTopReg, hfs], by simp [liveHeapCount, writeTopReg, hfs], ?_⟩
              intro t r htr; rw [hfs] at htr; cases htr
              exact ⟨{ top with regs := alistSet top.regs dst v },
                     by simp [writeTopReg, hfs], rfl, rfl, rfl, rfl,
                     fun _ _ => by simp [writeTopReg, hfs]⟩
  | freeHeap _ =>
      simp [tier2VerifyInstr] at hver

/-- Inductive lifting of Tier-2 single-step soundness to any verified program `prog`. -/
theorem tier2_execProg_preserves_wf :
    ∀ (prog : List Instr) {st : MachineState} {env env' : ProvEnv},
      MachineWF st → ProvEnvSound st env → tier2VerifyProg env prog = some env' →
      MachineWF (execProg st prog) ∧
      ProvEnvSound (execProg st prog) env' ∧
      (execProg st prog).heapAllocCount = st.heapAllocCount ∧
      liveHeapCount (execProg st prog) = liveHeapCount st ∧
      (∀ top rest, st.frames = top :: rest →
        ∃ top', (execProg st prog).frames = top' :: rest ∧
          top'.depth = top.depth ∧
          top'.savedMark = top.savedMark ∧
          top'.savedSretLen = top.savedSretLen ∧
          top'.retDst = top.retDst ∧
          (∀ idx, idx < top.savedMark → listGet? (execProg st prog).arena idx = listGet? st.arena idx))
  | [], st, env, env', hwf, hsound, hver => by
      simp only [tier2VerifyProg] at hver; cases hver
      refine ⟨hwf, hsound, rfl, rfl, ?_⟩
      intro top rest hfs
      exact ⟨top, hfs, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | ins :: restProg, st, env, env', hwf, hsound, hver => by
      simp only [tier2VerifyProg] at hver
      cases hstepV : tier2VerifyInstr env ins with
      | none => rw [hstepV] at hver; cases hver
      | some env1 =>
          rw [hstepV] at hver
          obtain ⟨hwf1, hsound1, halloc1, hlive1, hframe1⟩ :=
            tier2_step_preserves_wf hwf hsound hstepV
          obtain ⟨hwf2, hsound2, halloc2, hlive2, hframe2⟩ :=
            tier2_execProg_preserves_wf restProg hwf1 hsound1 hver
          refine ⟨hwf2, hsound2, Eq.trans halloc2 halloc1, Eq.trans hlive2 hlive1, ?_⟩
          intro top rest hfs
          obtain ⟨top1, hfs1, hd1, hm1, hs1, hr1, hpres1⟩ := hframe1 top rest hfs
          obtain ⟨top2, hfs2, hd2, hm2, hs2, hr2, hpres2⟩ := hframe2 top1 rest hfs1
          refine ⟨top2, hfs2, Eq.trans hd2 hd1, Eq.trans hm2 hm1, Eq.trans hs2 hs1, Eq.trans hr2 hr1, ?_⟩
          intro idx hidx
          have hidx1 : idx < top1.savedMark := by omega
          exact Eq.trans (hpres2 idx hidx1) (hpres1 idx hidx)

/-! ## Section 8: Frame Return, Zero Dangling Pointers, and End-to-End Soundness -/

/-- Upon returning from a verified Tier-2 callee frame:
    1. `MachineWF (returnFrame st retReg)` holds (zero dangling pointers anywhere in
       caller registers, surviving outer arena, surviving `sret` slots, or live heap);
    2. `danglingTrap = false`;
    3. Exact O(1) bump-arena reclamation: `(returnFrame st retReg).arena.length = callee.savedMark`;
    4. Exact outer-arena preservation: every index `< callee.savedMark` is unchanged;
    5. Zero heap allocations and zero heap leaks (`heapAllocCount` and `liveHeapCount` unchanged). -/
theorem returnFrame_preserves_wf {st : MachineState} {callee caller : Frame}
    {rest : List Frame} {env : ProvEnv} {retReg : Reg}
    (hfs : st.frames = callee :: caller :: rest)
    (hwf : MachineWF st) (hsound : ProvEnvSound st env)
    (hretOk : provCanEscapeToCaller (lookupProv env retReg) = true) :
    MachineWF (returnFrame st retReg) ∧
    (returnFrame st retReg).danglingTrap = false ∧
    (returnFrame st retReg).arena.length = callee.savedMark ∧
    (∀ idx, idx < callee.savedMark →
      listGet? (returnFrame st retReg).arena idx = listGet? st.arena idx) ∧
    (returnFrame st retReg).heapAllocCount = st.heapAllocCount ∧
    liveHeapCount (returnFrame st retReg) = liveHeapCount st := by
  let retVal := (alistLookup callee.regs retReg).getD (.imm 0)
  let caller' := { caller with regs := alistSet caller.regs callee.retDst retVal }
  let st' : MachineState :=
    { st with
      frames := caller' :: rest
      arena := st.arena.take callee.savedMark
      sretSlots := st.sretSlots.take callee.savedSretLen }
  have heq : returnFrame st retReg = st' := by
    simp [returnFrame, hfs, st', caller', retVal]
  rw [heq]
  have hstack_orig := hwf.stackWF
  rw [hfs] at hstack_orig
  rcases hstack_orig with ⟨hcd, hcm_le, htm_le, hcs_le, hts_le, hstack_caller⟩
  obtain ⟨_, _, hcr_eq, hcaller_depth⟩ := framesStackWF_head_depth hstack_caller
  have hflen' : st'.frames.length = caller.depth + 1 := by
    cases hcr_eq
    simp only [st', List.length_cons] at hcaller_depth ⊢
    omega
  have harenalen' : st'.arena.length = callee.savedMark := by
    simp [st', List.length_take, Nat.min_eq_left htm_le]
  have hsretlen' : st'.sretSlots.length = callee.savedSretLen := by
    simp [st', List.length_take, Nat.min_eq_left hts_le]
  have hsurvive : ∀ v, ValLive st v →
      ValBounded caller.depth callee.savedMark callee.savedSretLen v →
      ValLive st' v := by
    intro v hlive hbound
    cases v with
    | imm _ => trivial
    | arenaPtr idx owner =>
        rcases hlive with ⟨_, obj, hget, hown⟩
        rcases hbound with ⟨ho_le, hidx_lt⟩
        refine ⟨by rw [hflen']; omega, obj, ?_, hown⟩
        show listGet? (st.arena.take callee.savedMark) idx = some obj
        rw [listGet?_take_of_lt hidx_lt]
        exact hget
    | sretPtr sid owner =>
        rcases hlive with ⟨_, slot, hget, hown⟩
        rcases hbound with ⟨ho_le, hsid_lt⟩
        refine ⟨by rw [hflen']; omega, slot, ?_, hown⟩
        show listGet? (st.sretSlots.take callee.savedSretLen) sid = some slot
        rw [listGet?_take_of_lt hsid_lt]
        exact hget
    | heapPtr addr => exact hlive
  have hheapSafeSurvive : ∀ v, ValLive st v → ValHeapSafe v → ValLive st' v :=
    fun v hl hs => hsurvive v hl (valHeapSafe_implies_bounded caller.depth callee.savedMark callee.savedSretLen hs)
  have hret_eq : retVal = readTopReg st retReg := by
    simp [readTopReg, hfs, retVal]
  have hret_live_st : ValLive st retVal := by
    rw [hret_eq]; exact (readTopReg_live_and_bounded hfs hwf retReg).1
  have hret_bound : ValBounded caller.depth callee.savedMark callee.savedSretLen retVal := by
    unfold ProvEnvSound at hsound
    rw [hfs] at hsound
    have hm := hsound retReg
    rw [← hret_eq] at hm
    cases hp : lookupProv env retReg with
    | scalar =>
        rw [hp] at hm; rcases hm with ⟨n, hrv⟩; rw [hrv]; trivial
    | outerHeap =>
        rw [hp] at hm
        exact valHeapSafe_implies_bounded caller.depth callee.savedMark callee.savedSretLen hm
    | localArena =>
        rw [hp] at hretOk; simp [provCanEscapeToCaller] at hretOk
    | callerSret =>
        rw [hp] at hm
        rcases hm with ⟨sid, owner, hrv, ho_lt, hsid_lt⟩
        rw [hrv]
        exact ⟨by omega, hsid_lt⟩
  have hret_live' : ValLive st' retVal := hsurvive retVal hret_live_st hret_bound
  have hregs_caller_st : FramesRegsWF st (caller :: rest) callee.savedMark callee.savedSretLen := by
    have hr := hwf.regsWF
    rw [hfs] at hr
    exact hr.2
  have hdepth_le : ∀ f, f ∈ caller :: rest → f.depth ≤ caller.depth :=
    framesStackWF_depth_le_head hstack_caller caller rest rfl
  have hregs_caller_st' : FramesRegsWF st' (caller :: rest) callee.savedMark callee.savedSretLen :=
    framesRegsWF_survive_bounded hsurvive hstack_caller (Nat.le_refl _) (Nat.le_refl _) hdepth_le hregs_caller_st
  have hregs' : FramesRegsWF st' st'.frames st'.arena.length st'.sretSlots.length := by
    rw [harenalen', hsretlen']
    simp only [st']
    cases rest with
    | nil =>
        exact alistAll_set hregs_caller_st' ⟨hret_live', hret_bound⟩
    | cons c rest' =>
        rcases hregs_caller_st' with ⟨hctop, hcrest⟩
        exact ⟨alistAll_set hctop ⟨hret_live', hret_bound⟩, hcrest⟩
  have hstack' : FramesStackWF st'.frames st'.arena.length st'.sretSlots.length := by
    rw [harenalen', hsretlen']
    exact framesStackWF_update_top_regs hstack_caller
  have harenaOwners' : ListAll (fun obj => obj.owner < st'.frames.length ∧
      ListAll (fun v => ValLive st' v ∧ ValHeapSafe v) obj.fields) st'.arena := by
    refine listAll_from_get (fun i obj hget => ?_)
    have hi_lt : i < callee.savedMark := by
      have h := listGet?_some_lt hget; rw [harenalen'] at h; exact h
    have hget_st : listGet? st.arena i = some obj := by
      simpa [st', listGet?_take_of_lt hi_lt] using hget
    have hown_lt : obj.owner < callee.depth :=
      hwf.arenaPart callee (by rw [hfs]; exact List.Mem.head (caller :: rest)) i obj hi_lt hget_st
    have hobj_wf := listAll_of_get hwf.arenaOwners hget_st
    exact ⟨by rw [hflen']; omega, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hheapSafeSurvive u hl hs, hs⟩) hobj_wf.2⟩
  have harenaPart' : ArenaMarkPartition st'.frames st'.arena := by
    intro f hf idx obj hidx hget
    have hi_lt : idx < callee.savedMark := by
      have h := listGet?_some_lt hget; rw [harenalen'] at h; exact h
    have hget_st : listGet? st.arena idx = some obj := by
      simpa [st', listGet?_take_of_lt hi_lt] using hget
    have hp := hwf.arenaPart
    rw [hfs] at hp
    cases hf with
    | head => exact hp caller (List.Mem.tail callee (List.Mem.head rest)) idx obj hidx hget_st
    | tail _ hmem => exact hp f (List.Mem.tail callee (List.Mem.tail caller hmem)) idx obj hidx hget_st
  have hsretOwners' : ListAll (fun slot => slot.owner < st'.frames.length ∧
      ListAll (fun v => ValLive st' v ∧ ValHeapSafe v) slot.fields) st'.sretSlots := by
    refine listAll_from_get (fun i slot hget => ?_)
    have hi_lt : i < callee.savedSretLen := by
      have h := listGet?_some_lt hget; rw [hsretlen'] at h; exact h
    have hget_st : listGet? st.sretSlots i = some slot := by
      simpa [st', listGet?_take_of_lt hi_lt] using hget
    have hown_lt : slot.owner < callee.depth :=
      hwf.sretPart callee (by rw [hfs]; exact List.Mem.head (caller :: rest)) i slot hi_lt hget_st
    have hslot_wf := listAll_of_get hwf.sretOwners hget_st
    exact ⟨by rw [hflen']; omega, listAll_imp (fun u ⟨hl, hs⟩ => ⟨hheapSafeSurvive u hl hs, hs⟩) hslot_wf.2⟩
  have hsretPart' : SretMarkPartition st'.frames st'.sretSlots := by
    intro f hf sid slot hsid hget
    have hi_lt : sid < callee.savedSretLen := by
      have h := listGet?_some_lt hget; rw [hsretlen'] at h; exact h
    have hget_st : listGet? st.sretSlots sid = some slot := by
      simpa [st', listGet?_take_of_lt hi_lt] using hget
    have hp := hwf.sretPart
    rw [hfs] at hp
    cases hf with
    | head => exact hp caller (List.Mem.tail callee (List.Mem.head rest)) sid slot hsid hget_st
    | tail _ hmem => exact hp f (List.Mem.tail callee (List.Mem.tail caller hmem)) sid slot hsid hget_st
  have hwf' : MachineWF st' :=
    { noTrap := hwf.noTrap
      stackWF := hstack'
      regsWF := hregs'
      arenaOwners := harenaOwners'
      arenaPart := harenaPart'
      sretOwners := hsretOwners'
      sretPart := hsretPart'
      heapFields := listAll_imp
        (fun obj hobj => fun hlive' => listAll_imp (fun u ⟨hl, hs⟩ => ⟨hheapSafeSurvive u hl hs, hs⟩) (hobj hlive'))
        hwf.heapFields }
  refine ⟨hwf', hwf.noTrap, harenalen', ?_, rfl, rfl⟩
  intro idx hidx
  show listGet? (st.arena.take callee.savedMark) idx = listGet? st.arena idx
  exact listGet?_take_of_lt hidx

/-- **Main End-to-End Tier-2 `sret` + Frame-Arena Soundness Theorem**:
    Given ANY well-formed caller state `st0` and ANY statically verified Tier-2 callee
    (`tier2VerifyCallee prog retReg = true`), running the complete call lifecycle
    `st0 → enterSretCall → execProg prog → returnFrame retReg` guarantees:
    1. Post-return state `stRet` satisfies `MachineWF stRet` (zero dangling pointers);
    2. `stRet.danglingTrap = false`;
    3. Exact O(1) frame-arena reclamation: `stRet.arena.length = st0.arena.length`
       and every caller-side arena object at `idx < st0.arena.length` is preserved verbatim;
    4. Zero heap allocations (`stRet.heapAllocCount = st0.heapAllocCount`);
    5. Zero heap leaks (`liveHeapCount stRet = liveHeapCount st0`). -/
theorem end_to_end_tier2_sret_call_sound
    {st0 : MachineState} (hwf0 : MachineWF st0)
    (sretArity : Nat) (callerSretReg : Reg) (retDst : Reg)
    (prog : List Instr) (retReg : Reg)
    (hverify : tier2VerifyCallee prog retReg = true) :
    let stCall := enterSretCall st0 sretArity callerSretReg retDst
    let stBody := execProg stCall prog
    let stRet := returnFrame stBody retReg
    MachineWF stRet ∧
    stRet.danglingTrap = false ∧
    stRet.arena.length = st0.arena.length ∧
    (∀ idx, idx < st0.arena.length → listGet? stRet.arena idx = listGet? st0.arena idx) ∧
    stRet.heapAllocCount = st0.heapAllocCount ∧
    liveHeapCount stRet = liveHeapCount st0 := by
  unfold tier2VerifyCallee at hverify
  cases hverProg : tier2VerifyProg initCalleeProvEnv prog with
  | none => rw [hverProg] at hverify; cases hverify
  | some env' =>
      rw [hverProg] at hverify
      obtain ⟨caller, rest, hfs0, _⟩ := framesStackWF_head_depth hwf0.stackWF
      obtain ⟨hwfCall, hsoundCall, hallocCall, hliveCall⟩ :=
        enterSretCall_preserves_wf hwf0 sretArity callerSretReg retDst
      obtain ⟨hwfBody, hsoundBody, hallocBody, hliveBody, hframeBody⟩ :=
        tier2_execProg_preserves_wf prog hwfCall hsoundCall hverProg
      let sid := st0.sretSlots.length
      let sretVal : Val := .sretPtr sid caller.depth
      let caller' := { caller with regs := alistSet caller.regs callerSretReg sretVal }
      let callee : Frame :=
        { depth := caller.depth + 1
          savedMark := st0.arena.length
          savedSretLen := sid + 1
          regs := [(0, sretVal)]
          retDst := retDst }
      have hfsCall : (enterSretCall st0 sretArity callerSretReg retDst).frames =
          callee :: caller' :: rest := by
        simp [enterSretCall, hfs0, callee, caller', sretVal, sid]
      obtain ⟨callee', hfsBody, _, hmEq, _, _, hpresArenaBody⟩ :=
        hframeBody callee (caller' :: rest) hfsCall
      obtain ⟨hwfRet, hnoTrapRet, harenaLenRet, hpresArenaRet, hallocRet, hliveRet⟩ :=
        returnFrame_preserves_wf hfsBody hwfBody hsoundBody hverify
      refine ⟨hwfRet, hnoTrapRet, by rw [harenaLenRet, hmEq], ?_,
              by rw [hallocRet, hallocBody, hallocCall],
              by rw [hliveRet, hliveBody, hliveCall]⟩
      intro idx hidx
      have hidx' : idx < callee'.savedMark := by rw [hmEq]; exact hidx
      have h1 := hpresArenaRet idx hidx'
      have h2 := hpresArenaBody idx hidx
      have h3 : (enterSretCall st0 sretArity callerSretReg retDst).arena = st0.arena := by
        simp [enterSretCall, hfs0]
      rw [h1, h2, h3]

/-- Caller `sretLoad` on a live `sret` register after frame return never traps and
    preserves `MachineWF`. -/
theorem caller_sretLoad_after_return_no_trap {st : MachineState} (hwf : MachineWF st)
    (dst sretReg : Reg) (field : FieldIdx) :
    MachineWF (stepInstr st (.sretLoad dst sretReg field)) ∧
    (stepInstr st (.sretLoad dst sretReg field)).danglingTrap = false := by
  obtain ⟨top, rest, hfs, _⟩ := framesStackWF_head_depth hwf.stackWF
  have hrb := readTopReg_live_and_bounded hfs hwf sretReg
  cases hval : readTopReg st sretReg with
  | imm _ =>
      have hstep : stepInstr st (.sretLoad dst sretReg field) = writeTopReg st dst (.imm 0) := by
        simp [stepInstr, hfs, hval]
      rw [hstep]
      have hwf' := writeTopReg_preserves_wf hfs hwf dst (.imm 0) trivial trivial
      exact ⟨hwf', hwf'.noTrap⟩
  | arenaPtr _ _ =>
      have hstep : stepInstr st (.sretLoad dst sretReg field) = writeTopReg st dst (.imm 0) := by
        simp [stepInstr, hfs, hval]
      rw [hstep]
      have hwf' := writeTopReg_preserves_wf hfs hwf dst (.imm 0) trivial trivial
      exact ⟨hwf', hwf'.noTrap⟩
  | heapPtr _ =>
      have hstep : stepInstr st (.sretLoad dst sretReg field) = writeTopReg st dst (.imm 0) := by
        simp [stepInstr, hfs, hval]
      rw [hstep]
      have hwf' := writeTopReg_preserves_wf hfs hwf dst (.imm 0) trivial trivial
      exact ⟨hwf', hwf'.noTrap⟩
  | sretPtr sid owner =>
      have hlive := hrb.1
      rw [hval] at hlive
      rcases hlive with ⟨howner_lt, slot, hget_slot, hslot_owner⟩
      have hslot_wf := listAll_of_get hwf.sretOwners hget_slot
      have howner_lt' : owner < (top :: rest).length := by rw [← hfs]; exact howner_lt
      cases hget_f : listGet? slot.fields field with
      | none =>
          have hstep : stepInstr st (.sretLoad dst sretReg field) = writeTopReg st dst (.imm 0) := by
            unfold stepInstr
            rw [hfs]; simp only [hval, howner_lt', ↓reduceIte, hget_slot, hslot_owner, hget_f]
          rw [hstep]
          have hwf' := writeTopReg_preserves_wf hfs hwf dst (.imm 0) trivial trivial
          exact ⟨hwf', hwf'.noTrap⟩
      | some v =>
          have hstep : stepInstr st (.sretLoad dst sretReg field) = writeTopReg st dst v := by
            unfold stepInstr
            rw [hfs]; simp only [hval, howner_lt', ↓reduceIte, hget_slot, hslot_owner, hget_f]
          rw [hstep]
          have hv_wf := listAll_of_get hslot_wf.2 hget_f
          have hwf' := writeTopReg_preserves_wf hfs hwf dst v hv_wf.1
            (valHeapSafe_implies_bounded top.depth st.arena.length st.sretSlots.length hv_wf.2)
          exact ⟨hwf', hwf'.noTrap⟩

/-! ## Section 9: Concrete Executable Kernel-Checked Witnesses (`decide` / `rfl`) -/

/-- Sample Tier-2 callee program:
    - Allocates a 2-field temporary working struct in its frame bump arena (`reg 1`).
    - Stores `10` and `32` into the arena temporary, loads them back, computes `42` and `99`.
    - Writes `(10, 42, 99)` into the caller-owned 3-field `sret` slot (`reg 0`).
    - Returns the caller `sret` pointer (`reg 0`). -/
def sampleCalleeProg : List Instr :=
  [ .allocFrameArena 1 2
  , .loadImm 2 10
  , .loadImm 3 32
  , .arenaStore 1 0 2
  , .arenaStore 1 1 3
  , .arenaLoad 4 1 0
  , .arenaLoad 5 1 1
  , .addImm 6 5 10
  , .loadImm 7 99
  , .sretStore 0 0 4
  , .sretStore 0 1 6
  , .sretStore 0 2 7 ]

/-- Witness 1: Static Tier-2 verifier accepts `sampleCalleeProg` returning `reg 0` (`callerSret`). -/
theorem witness_static_verifier_accepts :
    tier2VerifyCallee sampleCalleeProg 0 = true := by
  decide

/-- Witness 2: Full single-frame `sret` + frame-arena execution:
    - Callee arena grows to 1 during execution, then rewinds cleanly to `0` on `returnFrame`.
    - Caller reads all 3 fields `(10, 42, 99)` from the returned `sret` slot with zero trap.
    - `heapAllocCount = 0` and `liveHeapCount = 0`. -/
theorem witness_single_frame_sret_and_arena :
    let stCall := enterSretCall initMachineState 3 10 11
    let stBody := execProg stCall sampleCalleeProg
    let stRet := returnFrame stBody 0
    let stRead := execProg stRet [.sretLoad 20 10 0, .sretLoad 21 10 1, .sretLoad 22 10 2]
    stBody.arena.length = 1 ∧
    stRet.arena.length = 0 ∧
    stRet.danglingTrap = false ∧
    stRead.danglingTrap = false ∧
    stRead.heapAllocCount = 0 ∧
    liveHeapCount stRead = 0 ∧
    readTopReg stRead 20 = .imm 10 ∧
    readTopReg stRead 21 = .imm 42 ∧
    readTopReg stRead 22 = .imm 99 := by
  decide

/-- Witness 3: Two-level nested call (`main` → `outer` → `inner`):
    - `outer` allocates a 1-field arena object (index `0`) storing `777`.
    - `outer` calls `inner` (`sampleCalleeProg`), which allocates its own arena object (index `1`).
    - When `inner` returns, `arena.length` rewinds from `2` back to `1`, reclaiming `inner`'s
      arena while preserving `outer`'s arena object (`777`) intact!
    - `outer` reads both `777` (from its own arena) and `42` (from `inner`'s `sret` slot),
      writes `777` into `main`'s `sret` slot, and returns — rewinding `arena.length` to `0`. -/
theorem witness_nested_two_level_sret_and_arena :
    let stOuterEnter := enterSretCall initMachineState 1 1 2
    let stOuterSetup := execProg stOuterEnter [.allocFrameArena 1 1, .loadImm 2 777, .arenaStore 1 0 2]
    let stInnerEnter := enterSretCall stOuterSetup 3 5 6
    let stInnerBody := execProg stInnerEnter sampleCalleeProg
    let stInnerRet := returnFrame stInnerBody 0
    let stOuterAfter := execProg stInnerRet
      [.arenaLoad 7 1 0, .sretLoad 8 5 1, .sretStore 0 0 7]
    let stMainRet := returnFrame stOuterAfter 0
    let stMainRead := stepInstr stMainRet (.sretLoad 9 1 0)
    stOuterSetup.arena.length = 1 ∧
    stInnerBody.arena.length = 2 ∧
    stInnerRet.arena.length = 1 ∧
    readTopReg stOuterAfter 7 = .imm 777 ∧
    readTopReg stOuterAfter 8 = .imm 42 ∧
    stMainRet.arena.length = 0 ∧
    stMainRead.danglingTrap = false ∧
    stMainRead.heapAllocCount = 0 ∧
    liveHeapCount stMainRead = 0 ∧
    readTopReg stMainRead 9 = .imm 777 := by
  decide

/-! ## Section 10: Negative-Control Counterexample Theorems -/

/-- Counterexample 1 (Escaping Frame-Arena Pointer via `sret` Slot):
    1. The static Tier-2 verifier REJECTS storing a `.localArena` pointer into `sret`.
    2. If the static check is bypassed, returning rewinds the arena to `0`; the caller
       reading the `sret` field obtains a dangling `arenaPtr 0 1`, and dereferencing it
       triggers `danglingTrap = true` (use-after-free!). -/
def badProgEscapeViaSret : List Instr :=
  [ .allocFrameArena 1 1
  , .sretStore 0 0 1 ]

theorem counterexample_arena_escape_via_sret_uaf :
    tier2VerifyCallee badProgEscapeViaSret 0 = false ∧
    let stCall := enterSretCall initMachineState 1 10 11
    let stBody := execProg stCall badProgEscapeViaSret
    let stRet := returnFrame stBody 0
    let stCallerRead := stepInstr stRet (.sretLoad 20 10 0)
    let stCallerDeref := stepInstr stCallerRead (.arenaLoad 21 20 0)
    stRet.arena.length = 0 ∧
    readTopReg stCallerRead 20 = .arenaPtr 0 1 ∧
    stCallerDeref.danglingTrap = true := by
  decide

/-- Counterexample 2 (Escaping Frame-Arena Pointer via Direct Return Register):
    1. The static Tier-2 verifier REJECTS returning a `.localArena` register (`reg 1`).
    2. If bypassed, the caller receives dangling `arenaPtr 0 1` in `retDst` and
       dereferencing it triggers `danglingTrap = true`. -/
def badProgEscapeViaReturn : List Instr :=
  [ .allocFrameArena 1 1 ]

theorem counterexample_arena_escape_via_return_uaf :
    tier2VerifyCallee badProgEscapeViaReturn 1 = false ∧
    let stCall := enterSretCall initMachineState 1 10 11
    let stBody := execProg stCall badProgEscapeViaReturn
    let stRet := returnFrame stBody 1
    let stCallerDeref := stepInstr stRet (.arenaLoad 21 11 0)
    stRet.arena.length = 0 ∧
    readTopReg stRet 11 = .arenaPtr 0 1 ∧
    stCallerDeref.danglingTrap = true := by
  decide

/-- Counterexample 3 (Escaping Frame-Arena Pointer into a Tier-4 Heap Object):
    1. The static Tier-2 verifier REJECTS storing a `.localArena` pointer into a heap object.
    2. If bypassed on a live heap object, after callee return rewinds the arena,
       loading the pointer from the heap and dereferencing it triggers `danglingTrap = true`. -/
def badProgEscapeViaHeap : List Instr :=
  [ .sretLoad 2 0 0
  , .allocFrameArena 1 1
  , .heapStore 2 0 1 ]

theorem counterexample_arena_escape_via_heap_uaf :
    tier2VerifyCallee badProgEscapeViaHeap 0 = false ∧
    let st0 := stepInstr initMachineState (.allocHeap 5 1)
    let stCall := enterSretCall st0 1 10 11
    let stPre := stepInstr (writeTopReg stCall 9 (.heapPtr 0)) (.sretStore 0 0 9)
    let stBody := execProg stPre badProgEscapeViaHeap
    let stRet := returnFrame stBody 0
    let stCallerLoad := stepInstr stRet (.heapLoad 20 5 0)
    let stCallerDeref := stepInstr stCallerLoad (.arenaLoad 21 20 0)
    stRet.arena.length = 0 ∧
    readTopReg stCallerLoad 20 = .arenaPtr 0 1 ∧
    stCallerDeref.danglingTrap = true := by
  decide

/-- Counterexample 4 (Unreclaimed Heap Allocation Inside Callee → Heap Leak):
    1. The static Tier-2 verifier REJECTS `allocHeap` inside a Tier-2 zero-heap callee.
    2. If bypassed, returning from the callee leaves an unreclaimed live heap object:
       `liveHeapCount stRet = liveHeapCount initMachineState + 1` (concrete heap leak!). -/
def badProgHeapLeak : List Instr :=
  [ .allocHeap 1 2 ]

theorem counterexample_unreclaimed_heap_alloc_leaks :
    tier2VerifyCallee badProgHeapLeak 0 = false ∧
    let stCall := enterSretCall initMachineState 1 10 11
    let stBody := execProg stCall badProgHeapLeak
    let stRet := returnFrame stBody 0
    liveHeapCount initMachineState = 0 ∧
    stRet.heapAllocCount = 1 ∧
    liveHeapCount stRet = 1 := by
  decide

end ZedVerify.Tier2SretFrameArenaNoEscapeSound
