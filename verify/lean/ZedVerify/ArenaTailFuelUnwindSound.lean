namespace ZedVerify.ArenaTailFuelUnwindSound

/-!
## Scoped `RegionArena` Mark-Stack Unwinding Soundness Across Tail Calls & `@fuel` Early Exits

Machine-checked Lean 4 (`--trust=0 -DwarningAsError=true`) formalization and soundness
proofs mirroring:
- `zed/selfhost/rt/region_arena.zed` (`ArenaMark`, `RegionArena`,
  `leave_region`, `leave_region_token`; former helpers enter_region, alloc_raw_header, is_region_arena_ptr, reject_arena_rc_ptr were removed/refactored)
- `zed/selfhost/codegen/ssa_ump_arena.zed` (`admit_comp`; former helpers enter, pop_mark, leave, emit_arena_leave_all_active were removed/refactored)
- `zed/selfhost/codegen/tail_return_call.zed` (self-tail jump, direct `return_call`, and fueled tail cleanup) and
  `zed/selfhost/codegen/tail_return_indirect.zed` (`return_call_indirect`)
- `zed/selfhost/codegen/ssa_lower_fuel/cleanup.zed` (`@fuel` early-exhaustion cleanup)

Proved guarantees:
1. Mark-stack LIFO depth preservation across `enter_region`, `alloc_bump`, `leave_region`,
   and `leave_all_active`.
2. Zero arena object and byte leaks (`live_objects = 0 ∧ live_bytes = 0`) on every
   terminating path including normal exit, self-tail jump, direct `return_call`,
   indirect `return_call_indirect`, and `@fuel` early exhaustion (plus leak counterexample
   when unwinding is omitted).
3. Non-escape isolation: no live tail-call argument, closure receiver, normal region result,
   or `#fuelExhausted` / restituted word aliases freed arena memory (plus dangling-alias
   counterexample).
4. Poisoned-heap RC disjointness: `RC_REGION_ARENA` and `REGION_ARENA_FLAG` cleanly
   partition arena objects from inline fast-RC heap objects, and `reject_arena_rc_ptr`
   fails closed on any stray RC operation targeting arena memory.
-/

/-! ### 1. `RegionArena` Mark-Stack Model & LIFO Depth Preservation -/

/-- Upper bound of inline fast-RC refcounts (`1 << 62`), matching `zed/selfhost/rt/rc_fast.zed`. -/
def fastRcCeil : Nat := 4611686018427387904

/-- Non-RC refcount sentinel for `RegionArena` objects (`(1 << 62) | 0xA2E4_A2E4`). -/
def rcRegionArena : Nat := fastRcCeil + 0xA2E4A2E4

/-- Header flag bit marking an object owned by `RegionArena` (`0x4000`). -/
def regionArenaFlag : Nat := 0x4000

/-- Saved snapshot of `RegionArena` at region entry, mirroring `zed_rt::ArenaMark`. -/
structure ArenaMark where
  chunkIdx : Nat
  chunkOffset : Nat
  liveObjects : Nat
  liveBytes : Nat
  depth : Nat
  deriving DecidableEq, Repr

/-- Metadata of a bump-allocated object inside `RegionArena`. -/
structure ArenaObj where
  objId : Nat
  allocDepth : Nat
  alignedBytes : Nat
  refcount : Nat
  flags : Nat
  deriving DecidableEq, Repr

/-- Abstract `RegionArena` state with LIFO mark stack (`head` = innermost active mark). -/
structure ArenaState where
  activeChunk : Nat
  chunkOffset : Nat
  liveObjects : Nat
  liveBytes : Nat
  depth : Nat
  resetCount : Nat
  marks : List ArenaMark
  nextObjId : Nat
  objs : List ArenaObj
  deriving DecidableEq, Repr

/-- Fresh empty `RegionArena` state (`RegionArena::new`). -/
def emptyArena : ArenaState :=
  { activeChunk := 0
    chunkOffset := 0
    liveObjects := 0
    liveBytes := 0
    depth := 0
    resetCount := 0
    marks := []
    nextObjId := 0
    objs := [] }

/-- Enters a nested region frame, pushing an `ArenaMark` snapshot and incrementing `depth`. -/
def enterRegion (st : ArenaState) : ArenaState :=
  let mark : ArenaMark :=
    { chunkIdx := st.activeChunk
      chunkOffset := st.chunkOffset
      liveObjects := st.liveObjects
      liveBytes := st.liveBytes
      depth := st.depth }
  { st with
    depth := st.depth + 1
    marks := mark :: st.marks }

/-- Bump-allocates an arena-tagged object of `alignedBytes` in the current active region. -/
def allocBump (st : ArenaState) (alignedBytes : Nat) : ArenaState × ArenaObj :=
  let obj : ArenaObj :=
    { objId := st.nextObjId
      allocDepth := st.depth
      alignedBytes := alignedBytes
      refcount := rcRegionArena
      flags := regionArenaFlag }
  let st' : ArenaState :=
    { st with
      chunkOffset := st.chunkOffset + alignedBytes
      liveObjects := st.liveObjects + 1
      liveBytes := st.liveBytes + alignedBytes
      nextObjId := st.nextObjId + 1
      objs := obj :: st.objs }
  (st', obj)

/-- Pops the innermost active `ArenaMark` and bulk-releases all objects allocated since it. -/
def leaveRegion (st : ArenaState) : ArenaState :=
  match st.marks with
  | [] => st
  | m :: rest =>
      { st with
        activeChunk := m.chunkIdx
        chunkOffset := m.chunkOffset
        liveObjects := m.liveObjects
        liveBytes := m.liveBytes
        depth := m.depth
        resetCount := st.resetCount + 1
        marks := rest
        objs := st.objs.filter (fun o => decide (o.allocDepth ≤ m.depth)) }

/-- Structural LIFO fold unwinding every active mark on `st.marks` (mirrors `emit_arena_leave_all_active`). -/
def leaveAllActiveAux : List ArenaMark → ArenaState → ArenaState
  | [], st => st
  | _ :: rest, st => leaveAllActiveAux rest (leaveRegion st)

/-- Unwinds all active arena region marks in strict LIFO order. -/
def leaveAllActive (st : ArenaState) : ArenaState :=
  leaveAllActiveAux st.marks st

/-- LIFO structural chain invariant linking mark snapshots to depth and monotonic counters. -/
def MarksChain : List ArenaMark → Nat → Nat → Nat → List ArenaObj → Prop
  | [], d, lo, lb, objs =>
      d = 0 ∧ lo = 0 ∧ lb = 0 ∧ objs = []
  | m :: rest, d, lo, lb, objs =>
      d = m.depth + 1 ∧
      m.liveObjects ≤ lo ∧
      m.liveBytes ≤ lb ∧
      MarksChain rest m.depth m.liveObjects m.liveBytes
        (objs.filter (fun o => decide (o.allocDepth ≤ m.depth)))

/-- Full well-formedness invariant of `ArenaState`. -/
structure ArenaWF (st : ArenaState) : Prop where
  chain : MarksChain st.marks st.depth st.liveObjects st.liveBytes st.objs
  objsBounded : ∀ o ∈ st.objs, 1 ≤ o.allocDepth ∧ o.allocDepth ≤ st.depth
  objsTagged : ∀ o ∈ st.objs, o.refcount = rcRegionArena ∧ o.flags = regionArenaFlag

theorem emptyArena_wf : ArenaWF emptyArena := by
  refine ⟨?_, ?_, ?_⟩
  · simp [emptyArena, MarksChain]
  · intro o ho
    simp [emptyArena] at ho
  · intro o ho
    simp [emptyArena] at ho

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.emptyArena_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.emptyArena_wf

theorem marksChain_length_eq_depth :
    ∀ (ms : List ArenaMark) (d lo lb : Nat) (objs : List ArenaObj),
      MarksChain ms d lo lb objs → ms.length = d
  | [], d, lo, lb, objs, h => by
      simp [MarksChain] at h
      simp [h.1]
  | m :: rest, d, lo, lb, objs, h => by
      rcases h with ⟨hd, _, _, hrest⟩
      have ih := marksChain_length_eq_depth rest m.depth m.liveObjects m.liveBytes
        (objs.filter (fun o => decide (o.allocDepth ≤ m.depth))) hrest
      simp [ih, hd]

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.marksChain_length_eq_depth' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.marksChain_length_eq_depth

theorem arenaWF_marks_length_eq_depth (st : ArenaState) (hwf : ArenaWF st) :
    st.marks.length = st.depth :=
  marksChain_length_eq_depth st.marks st.depth st.liveObjects st.liveBytes st.objs hwf.chain

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.arenaWF_marks_length_eq_depth' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.arenaWF_marks_length_eq_depth

private theorem filter_all_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true) → xs.filter p = xs
  | [], _ => rfl
  | x :: xs, h => by
      have hx : p x = true := h x (by simp)
      have hxs : ∀ y ∈ xs, p y = true := fun y hy => h y (by simp [hy])
      simp [List.filter, hx, filter_all_true p xs hxs]

theorem enterRegion_preserves_wf (st : ArenaState) (hwf : ArenaWF st) :
    ArenaWF (enterRegion st) := by
  refine ⟨?_, ?_, ?_⟩
  · have hfilt : st.objs.filter (fun o => decide (o.allocDepth ≤ st.depth)) = st.objs := by
      apply filter_all_true
      intro o ho
      have hb := (hwf.objsBounded o ho).2
      simp [hb]
    simp [enterRegion, MarksChain, hfilt, hwf.chain]
  · intro o ho
    have ⟨h1, h2⟩ := hwf.objsBounded o ho
    exact ⟨h1, Nat.le_trans h2 (Nat.le_succ _)⟩
  · exact hwf.objsTagged

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.enterRegion_preserves_wf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.enterRegion_preserves_wf

theorem enterRegion_depth_and_marks (st : ArenaState) :
    (enterRegion st).depth = st.depth + 1 ∧
      (enterRegion st).marks.length = st.marks.length + 1 := by
  simp [enterRegion]

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.enterRegion_depth_and_marks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.enterRegion_depth_and_marks

theorem allocBump_preserves_wf (st : ArenaState) (bytes : Nat)
    (hwf : ArenaWF st) (hdepth : 1 ≤ st.depth) :
    ArenaWF (allocBump st bytes).1 := by
  cases hm : st.marks with
  | nil =>
      have hch := hwf.chain
      rw [hm] at hch
      simp [MarksChain] at hch
      omega
  | cons m rest =>
      have hch := hwf.chain
      rw [hm] at hch
      rcases hch with ⟨hd, hlo, hlb, hrest⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [allocBump, hm, MarksChain]
        have hnotle : ¬ (st.depth ≤ m.depth) := by omega
        have hfilt :
            ({ objId := st.nextObjId, allocDepth := st.depth, alignedBytes := bytes,
               refcount := rcRegionArena, flags := regionArenaFlag } :: st.objs).filter
              (fun o => decide (o.allocDepth ≤ m.depth)) =
            st.objs.filter (fun o => decide (o.allocDepth ≤ m.depth)) := by
          simp [List.filter, hnotle]
        rw [hfilt]
        exact ⟨hd, Nat.le_trans hlo (Nat.le_succ _), Nat.le_add_right_of_le hlb, hrest⟩
      · intro o ho
        simp only [allocBump, List.mem_cons] at ho
        rcases ho with rfl | hmem
        · exact ⟨hdepth, Nat.le_refl _⟩
        · exact hwf.objsBounded o hmem
      · intro o ho
        simp only [allocBump, List.mem_cons] at ho
        rcases ho with rfl | hmem
        · exact ⟨rfl, rfl⟩
        · exact hwf.objsTagged o hmem

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.allocBump_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.allocBump_preserves_wf

theorem allocBump_preserves_depth_and_marks (st : ArenaState) (bytes : Nat) :
    (allocBump st bytes).1.depth = st.depth ∧
      (allocBump st bytes).1.marks = st.marks ∧
      (allocBump st bytes).1.liveObjects = st.liveObjects + 1 ∧
      (allocBump st bytes).1.liveBytes = st.liveBytes + bytes := by
  simp [allocBump]

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.allocBump_preserves_depth_and_marks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.allocBump_preserves_depth_and_marks

theorem leaveRegion_preserves_wf (st : ArenaState) (hwf : ArenaWF st) :
    ArenaWF (leaveRegion st) := by
  cases hm : st.marks with
  | nil =>
      simpa [leaveRegion, hm] using hwf
  | cons m rest =>
      have hch := hwf.chain
      rw [hm] at hch
      rcases hch with ⟨_, _, _, hrest⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [leaveRegion, hm] using hrest
      · intro o ho
        simp only [leaveRegion, hm, List.mem_filter, decide_eq_true_eq] at ho
        simp only [leaveRegion, hm]
        exact ⟨(hwf.objsBounded o ho.1).1, ho.2⟩
      · intro o ho
        simp only [leaveRegion, hm, List.mem_filter] at ho
        exact hwf.objsTagged o ho.1

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.leaveRegion_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.leaveRegion_preserves_wf

theorem leaveRegion_after_enter_restores (st : ArenaState) (hwf : ArenaWF st) :
    let st' := leaveRegion (enterRegion st)
    st'.depth = st.depth ∧
      st'.liveObjects = st.liveObjects ∧
      st'.liveBytes = st.liveBytes ∧
      st'.marks = st.marks ∧
      st'.resetCount = st.resetCount + 1 ∧
      st'.objs = st.objs := by
  have hfilt : st.objs.filter (fun o => decide (o.allocDepth ≤ st.depth)) = st.objs := by
    apply filter_all_true
    intro o ho
    have hb := (hwf.objsBounded o ho).2
    simp [hb]
  simp [leaveRegion, enterRegion, hfilt]

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.leaveRegion_after_enter_restores' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.leaveRegion_after_enter_restores

private theorem leaveAllActiveAux_spec :
    ∀ (ms : List ArenaMark) (st : ArenaState),
      st.marks = ms →
      ArenaWF st →
      let st' := leaveAllActiveAux ms st
      ArenaWF st' ∧
        st'.marks = [] ∧
        st'.depth = 0 ∧
        st'.liveObjects = 0 ∧
        st'.liveBytes = 0 ∧
        st'.objs = [] ∧
        st'.resetCount = st.resetCount + ms.length
  | [], st, hm, hwf => by
      have hch := hwf.chain
      rw [hm] at hch
      rcases hch with ⟨hd, hlo, hlb, hobjs⟩
      simp [leaveAllActiveAux, hm, hd, hlo, hlb, hobjs, hwf]
  | m :: rest, st, hm, hwf => by
      have hwf1 : ArenaWF (leaveRegion st) := leaveRegion_preserves_wf st hwf
      have hm1 : (leaveRegion st).marks = rest := by simp [leaveRegion, hm]
      have hrc1 : (leaveRegion st).resetCount = st.resetCount + 1 := by simp [leaveRegion, hm]
      have ih := leaveAllActiveAux_spec rest (leaveRegion st) hm1 hwf1
      rcases ih with ⟨hwf', hm', hd', hlo', hlb', hobjs', hrc'⟩
      refine ⟨hwf', hm', hd', hlo', hlb', hobjs', ?_⟩
      simp [leaveAllActiveAux, hrc', hrc1]
      omega

theorem leaveAllActive_preserves_wf (st : ArenaState) (hwf : ArenaWF st) :
    ArenaWF (leaveAllActive st) :=
  (leaveAllActiveAux_spec st.marks st rfl hwf).1

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.leaveAllActive_preserves_wf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.leaveAllActive_preserves_wf

theorem leaveAllActive_empties_stack_and_zero_leaks (st : ArenaState) (hwf : ArenaWF st) :
    let st' := leaveAllActive st
    st'.marks = [] ∧
      st'.depth = 0 ∧
      st'.liveObjects = 0 ∧
      st'.liveBytes = 0 ∧
      st'.objs = [] := by
  have h := leaveAllActiveAux_spec st.marks st rfl hwf
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.leaveAllActive_empties_stack_and_zero_leaks' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.leaveAllActive_empties_stack_and_zero_leaks

theorem leaveAllActive_resetCount (st : ArenaState) (hwf : ArenaWF st) :
    (leaveAllActive st).resetCount = st.resetCount + st.marks.length :=
  (leaveAllActiveAux_spec st.marks st rfl hwf).2.2.2.2.2.2

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.leaveAllActive_resetCount' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.leaveAllActive_resetCount

/-! ### 2. Structured Regions, Tail Calls, `@fuel` Exhaustion & Zero-Leak Soundness -/

/-- Operational transitions over scoped `RegionArena` regions in `zed/selfhost/codegen/`. -/
inductive RegionStep where
  | enter
  | alloc (alignedBytes : Nat)
  | normalExit
  | selfTailJump
  | directReturnCall
  | indirectReturnCall
  | fuelExhausted
  deriving DecidableEq, Repr

/-- Precondition for a well-scoped transition step (allocations occur inside an active region). -/
def stepValid (st : ArenaState) : RegionStep → Prop
  | .alloc _ => 1 ≤ st.depth
  | _ => True

/-- Small-step semantics of `RegionArena` unwinding across all 5 control-flow transitions. -/
def stepArena (st : ArenaState) : RegionStep → ArenaState
  | .enter => enterRegion st
  | .alloc bytes => (allocBump st bytes).1
  | .normalExit => leaveRegion st
  | .selfTailJump => leaveAllActive st
  | .directReturnCall => leaveAllActive st
  | .indirectReturnCall => leaveAllActive st
  | .fuelExhausted => leaveAllActive st

/-- Multi-step execution of a structured transition trace. -/
def runTrace (st : ArenaState) : List RegionStep → ArenaState
  | [] => st
  | s :: rest => runTrace (stepArena st s) rest

/-- Validity of every step along a transition trace. -/
def traceValid : ArenaState → List RegionStep → Prop
  | _, [] => True
  | st, s :: rest => stepValid st s ∧ traceValid (stepArena st s) rest

theorem stepArena_preserves_wf (st : ArenaState) (s : RegionStep)
    (hwf : ArenaWF st) (hv : stepValid st s) :
    ArenaWF (stepArena st s) := by
  cases s with
  | enter => exact enterRegion_preserves_wf st hwf
  | alloc bytes => exact allocBump_preserves_wf st bytes hwf hv
  | normalExit => exact leaveRegion_preserves_wf st hwf
  | selfTailJump => exact leaveAllActive_preserves_wf st hwf
  | directReturnCall => exact leaveAllActive_preserves_wf st hwf
  | indirectReturnCall => exact leaveAllActive_preserves_wf st hwf
  | fuelExhausted => exact leaveAllActive_preserves_wf st hwf

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.stepArena_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.stepArena_preserves_wf

theorem runTrace_preserves_wf :
    ∀ (tr : List RegionStep) (st : ArenaState),
      ArenaWF st → traceValid st tr → ArenaWF (runTrace st tr)
  | [], _, hwf, _ => hwf
  | s :: rest, st, hwf, ⟨hv, hrest⟩ =>
      runTrace_preserves_wf rest (stepArena st s) (stepArena_preserves_wf st s hwf hv) hrest

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.runTrace_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.runTrace_preserves_wf

theorem selfTailJump_zero_leak (st : ArenaState) (hwf : ArenaWF st) :
    let st' := stepArena st .selfTailJump
    st'.liveObjects = 0 ∧ st'.liveBytes = 0 ∧ st'.depth = 0 ∧ st'.marks = [] := by
  have h := leaveAllActive_empties_stack_and_zero_leaks st hwf
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.1, h.1⟩

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.selfTailJump_zero_leak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.selfTailJump_zero_leak

theorem directReturnCall_zero_leak (st : ArenaState) (hwf : ArenaWF st) :
    let st' := stepArena st .directReturnCall
    st'.liveObjects = 0 ∧ st'.liveBytes = 0 ∧ st'.depth = 0 ∧ st'.marks = [] := by
  have h := leaveAllActive_empties_stack_and_zero_leaks st hwf
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.1, h.1⟩

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.directReturnCall_zero_leak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.directReturnCall_zero_leak

theorem indirectReturnCall_zero_leak (st : ArenaState) (hwf : ArenaWF st) :
    let st' := stepArena st .indirectReturnCall
    st'.liveObjects = 0 ∧ st'.liveBytes = 0 ∧ st'.depth = 0 ∧ st'.marks = [] := by
  have h := leaveAllActive_empties_stack_and_zero_leaks st hwf
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.1, h.1⟩

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.indirectReturnCall_zero_leak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.indirectReturnCall_zero_leak

theorem fuelExhausted_zero_leak (st : ArenaState) (hwf : ArenaWF st) :
    let st' := stepArena st .fuelExhausted
    st'.liveObjects = 0 ∧ st'.liveBytes = 0 ∧ st'.depth = 0 ∧ st'.marks = [] := by
  have h := leaveAllActive_empties_stack_and_zero_leaks st hwf
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.1, h.1⟩

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.fuelExhausted_zero_leak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.fuelExhausted_zero_leak

theorem depth_zero_wf_implies_zero_leaks (st : ArenaState) (hwf : ArenaWF st)
    (hd : st.depth = 0) :
    st.liveObjects = 0 ∧ st.liveBytes = 0 ∧ st.marks = [] ∧ st.objs = [] := by
  have hlen : st.marks.length = 0 := by
    have := arenaWF_marks_length_eq_depth st hwf
    omega
  cases hm : st.marks with
  | nil =>
      have hch := hwf.chain
      rw [hm] at hch
      rcases hch with ⟨_, hlo, hlb, hobjs⟩
      exact ⟨hlo, hlb, rfl, hobjs⟩
  | cons _ _ =>
      rw [hm] at hlen
      simp at hlen

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.depth_zero_wf_implies_zero_leaks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.depth_zero_wf_implies_zero_leaks

/-- Any valid trace starting from `emptyArena` and ending at `depth = 0` (including balanced
    normal exits, tail calls, or `@fuel` early exhaustion) leaks zero objects and zero bytes. -/
theorem terminating_trace_zero_leak (tr : List RegionStep)
    (hv : traceValid emptyArena tr)
    (hterm : (runTrace emptyArena tr).depth = 0) :
    let fin := runTrace emptyArena tr
    fin.liveObjects = 0 ∧ fin.liveBytes = 0 ∧ fin.marks = [] ∧ fin.objs = [] := by
  have hwf := runTrace_preserves_wf tr emptyArena emptyArena_wf hv
  exact depth_zero_wf_implies_zero_leaks (runTrace emptyArena tr) hwf hterm

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.terminating_trace_zero_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.terminating_trace_zero_leak

/-- Negative counterexample: omitting `leaveAllActive` before a tail call or `@fuel` early exit
    after entering a region and bump-allocating 64 bytes strictly leaks 1 object and 64 bytes. -/
theorem counterexample_omitted_unwind_leaks :
    let st := runTrace emptyArena [.enter, .alloc 64]
    st.liveObjects = 1 ∧ st.liveBytes = 64 ∧ st.depth = 1 ∧ st.marks.length = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.counterexample_omitted_unwind_leaks' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.counterexample_omitted_unwind_leaks

/-! ### 3. Non-Escape Isolation (Tail Arguments & Returned Words Never Alias Freed Arena) -/

/-- Runtime word classification across scalar/atom values, RC heap pointers, and arena pointers. -/
inductive RuntimeWord where
  | scalar (val : Nat)
  | heapRc (objId : Nat)
  | arenaPtr (objId : Nat) (allocDepth : Nat)
  deriving DecidableEq, Repr

/-- Built-in `#fuelExhausted` sentinel word (scalar atom, never an arena pointer). -/
def fuelExhaustedWord : RuntimeWord := RuntimeWord.scalar 0xF0E1

/-- Returns `true` iff `w` aliases an arena object whose owning region depth exceeds `liveDepth`. -/
def wordAliasesFreed (liveDepth : Nat) : RuntimeWord → Bool
  | .arenaPtr _ allocDepth => decide (liveDepth < allocDepth)
  | _ => false

/-- Static non-escape admissibility bound: any arena pointer in `w` lives at depth `≤ boundDepth`. -/
def wordAdmittedForDepth (boundDepth : Nat) : RuntimeWord → Bool
  | .arenaPtr _ allocDepth => decide (allocDepth ≤ boundDepth)
  | _ => true

/-- No word in `ws` aliases freed arena memory at `liveDepth`. -/
def noWordAliasesFreed (liveDepth : Nat) (ws : List RuntimeWord) : Prop :=
  ∀ w ∈ ws, wordAliasesFreed liveDepth w = false

/-- Every word in `ws` satisfies the static non-escape depth bound `boundDepth`. -/
def allWordsAdmitted (boundDepth : Nat) (ws : List RuntimeWord) : Prop :=
  ∀ w ∈ ws, wordAdmittedForDepth boundDepth w = true

theorem admitted_word_never_aliases_freed (d : Nat) (w : RuntimeWord)
    (hadm : wordAdmittedForDepth d w = true) :
    wordAliasesFreed d w = false := by
  cases w with
  | scalar _ => rfl
  | heapRc _ => rfl
  | arenaPtr _ ad =>
      simp only [wordAdmittedForDepth, decide_eq_true_eq] at hadm
      simp only [wordAliasesFreed, decide_eq_false_iff_not]
      omega

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.admitted_word_never_aliases_freed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.admitted_word_never_aliases_freed

theorem normalExit_results_no_freed_alias (st : ArenaState) (results : List RuntimeWord)
    (hadm : allWordsAdmitted (leaveRegion st).depth results) :
    noWordAliasesFreed (leaveRegion st).depth results := by
  intro w hw
  exact admitted_word_never_aliases_freed (leaveRegion st).depth w (hadm w hw)

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.normalExit_results_no_freed_alias' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.normalExit_results_no_freed_alias

/-- Across self-tail jump, direct `return_call`, or indirect `return_call_indirect`, every
    non-escaping argument (and closure receiver) is isolated from arena memory freed by
    `leaveAllActive`. -/
theorem tailCall_args_no_freed_alias (st : ArenaState) (args : List RuntimeWord)
    (hwf : ArenaWF st)
    (hadm : allWordsAdmitted 0 args) :
    noWordAliasesFreed (leaveAllActive st).depth args := by
  have hd : (leaveAllActive st).depth = 0 :=
    (leaveAllActive_empties_stack_and_zero_leaks st hwf).2.1
  rw [hd]
  intro w hw
  exact admitted_word_never_aliases_freed 0 w (hadm w hw)

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.tailCall_args_no_freed_alias' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.tailCall_args_no_freed_alias

/-- On `@fuel` early exhaustion, neither the returned `#fuelExhausted` sentinel nor any
    restituted RC heap parameter aliases freed arena memory. -/
theorem fuelExhausted_return_and_restituted_no_freed_alias
    (st : ArenaState) (restituted : List RuntimeWord)
    (hwf : ArenaWF st)
    (hrc : ∀ w ∈ restituted, ∃ oid, w = RuntimeWord.heapRc oid) :
    wordAliasesFreed (leaveAllActive st).depth fuelExhaustedWord = false ∧
      noWordAliasesFreed (leaveAllActive st).depth restituted := by
  have hd : (leaveAllActive st).depth = 0 :=
    (leaveAllActive_empties_stack_and_zero_leaks st hwf).2.1
  constructor
  · rfl
  · intro w hw
    rcases hrc w hw with ⟨oid, rfl⟩
    rfl

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.fuelExhausted_return_and_restituted_no_freed_alias' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.fuelExhausted_return_and_restituted_no_freed_alias

/-- Negative counterexample: passing an arena pointer from an active depth-1 frame as a
    tail-call argument immediately aliases freed arena memory after `leaveAllActive`. -/
theorem counterexample_escaping_tail_arg_aliases_freed :
    let st := runTrace emptyArena [.enter, .alloc 64]
    let st' := leaveAllActive st
    wordAliasesFreed st'.depth (RuntimeWord.arenaPtr 0 1) = true := by
  rfl

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.counterexample_escaping_tail_arg_aliases_freed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.counterexample_escaping_tail_arg_aliases_freed

/-! ### 4. Poisoned-Heap RC Disjointness -/

/-- Model of `zed_rt::RcHeader` refcount and flags fields. -/
structure RcHeaderModel where
  refcount : Nat
  flags : Nat
  deriving DecidableEq, Repr

/-- Exact inline fast-RC predicate (`1 <= rc < (1 << 62)`). -/
def isInlineFastRc (rc : Nat) : Bool :=
  decide (1 ≤ rc ∧ rc < fastRcCeil)

/-- Exact arena-pointer predicate mirroring `zed_rt::region_arena::is_region_arena_ptr`. -/
def isRegionArenaPtr (hdr : RcHeaderModel) : Bool :=
  decide (hdr.refcount = rcRegionArena) || decide ((hdr.flags &&& regionArenaFlag) ≠ 0)

/-- Runtime heap guard state tracking poison trips and disjoint RC vs. arena object counts. -/
structure HeapGuardState where
  uniquePoisonTrips : Nat
  heapLiveObjects : Nat
  arenaLiveObjects : Nat
  deriving DecidableEq, Repr

/-- Result of `RtHeap::reject_arena_rc_ptr`. -/
inductive RcGuardResult where
  | ok (st : HeapGuardState)
  | errRefCount (st : HeapGuardState)
  deriving DecidableEq, Repr

/-- Poisoned-heap guard mirroring `RtHeap::reject_arena_rc_ptr`. -/
def rejectArenaRcPtr (st : HeapGuardState) (hdr : RcHeaderModel) : RcGuardResult :=
  if isRegionArenaPtr hdr then
    RcGuardResult.errRefCount { st with uniquePoisonTrips := st.uniquePoisonTrips + 1 }
  else
    RcGuardResult.ok st

theorem rcRegionArena_disjoint_from_fast_rc :
    isInlineFastRc rcRegionArena = false ∧ fastRcCeil ≤ rcRegionArena := by
  decide

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.rcRegionArena_disjoint_from_fast_rc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.rcRegionArena_disjoint_from_fast_rc

theorem allocBump_header_is_region_arena (st : ArenaState) (bytes : Nat) :
    let obj := (allocBump st bytes).2
    let hdr : RcHeaderModel := { refcount := obj.refcount, flags := obj.flags }
    isRegionArenaPtr hdr = true ∧ isInlineFastRc hdr.refcount = false := by
  refine ⟨?_, ?_⟩
  · simp [allocBump, isRegionArenaPtr]
  · simpa [allocBump] using rcRegionArena_disjoint_from_fast_rc.1

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.allocBump_header_is_region_arena' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.allocBump_header_is_region_arena

theorem rejectArenaRcPtr_trips_on_arena_obj (st : ArenaState) (bytes : Nat)
    (hst : HeapGuardState) :
    let obj := (allocBump st bytes).2
    let hdr : RcHeaderModel := { refcount := obj.refcount, flags := obj.flags }
    rejectArenaRcPtr hst hdr =
      RcGuardResult.errRefCount { hst with uniquePoisonTrips := hst.uniquePoisonTrips + 1 } := by
  have h := (allocBump_header_is_region_arena st bytes).1
  simp [rejectArenaRcPtr, h]

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.rejectArenaRcPtr_trips_on_arena_obj' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.rejectArenaRcPtr_trips_on_arena_obj

theorem rejectArenaRcPtr_accepts_valid_heap_rc (hst : HeapGuardState) (hdr : RcHeaderModel)
    (hfast : isInlineFastRc hdr.refcount = true)
    (hflag : (hdr.flags &&& regionArenaFlag) = 0) :
    isRegionArenaPtr hdr = false ∧ rejectArenaRcPtr hst hdr = RcGuardResult.ok hst := by
  simp only [isInlineFastRc, decide_eq_true_eq] at hfast
  have hne : hdr.refcount ≠ rcRegionArena := by
    unfold rcRegionArena
    omega
  have his : isRegionArenaPtr hdr = false := by
    simp [isRegionArenaPtr, hne, hflag]
  exact ⟨his, by simp [rejectArenaRcPtr, his]⟩

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.rejectArenaRcPtr_accepts_valid_heap_rc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.rejectArenaRcPtr_accepts_valid_heap_rc

/-- Executing a list of Perceus RC drops exclusively on non-arena heap objects never trips the
    poisoned-heap guard and preserves `uniquePoisonTrips`. -/
def runRcCleanupList (hst : HeapGuardState) : List RcHeaderModel → RcGuardResult
  | [] => RcGuardResult.ok hst
  | hdr :: rest =>
      match rejectArenaRcPtr hst hdr with
      | .errRefCount st' => RcGuardResult.errRefCount st'
      | .ok st' =>
          runRcCleanupList { st' with heapLiveObjects := st'.heapLiveObjects - 1 } rest

theorem disjoint_rc_cleanup_zero_poison_trips :
    ∀ (hdrs : List RcHeaderModel) (hst : HeapGuardState),
      (∀ h ∈ hdrs, isInlineFastRc h.refcount = true ∧ (h.flags &&& regionArenaFlag) = 0) →
      runRcCleanupList hst hdrs =
        RcGuardResult.ok { hst with heapLiveObjects := hst.heapLiveObjects - hdrs.length }
  | [], hst, _ => by
      simp [runRcCleanupList]
  | h :: rest, hst, hall => by
      have ⟨hfast, hflag⟩ := hall h (by simp)
      have hok := (rejectArenaRcPtr_accepts_valid_heap_rc hst h hfast hflag).2
      have hrest :
          ∀ x ∈ rest, isInlineFastRc x.refcount = true ∧ (x.flags &&& regionArenaFlag) = 0 :=
        fun x hx => hall x (by simp [hx])
      have ih := disjoint_rc_cleanup_zero_poison_trips rest
        { hst with heapLiveObjects := hst.heapLiveObjects - 1 } hrest
      simp [runRcCleanupList, hok, ih, Nat.sub_sub, Nat.add_comm]

/--
info: 'ZedVerify.ArenaTailFuelUnwindSound.disjoint_rc_cleanup_zero_poison_trips' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArenaTailFuelUnwindSound.disjoint_rc_cleanup_zero_poison_trips

end ZedVerify.ArenaTailFuelUnwindSound
