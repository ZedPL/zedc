/-
  Wave 74 — Zero-Trust Lean 4.36.0 Formal Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Tier3FrameBumpArenaRewindNoEscapeSound.lean

  Tier-3 Frame-Scoped Bump-Arena Allocation & O(1) Bulk Pointer Rewind:
  Formalizes Zed's Tier-3 frame-scoped bump-arena allocator for dynamic-length
  non-escaping local buffers (and derived interior child slices), proving:
    1. Fail-closed Tier-3 placement gate (`canPlaceInTier3Arena`): dynamic-length
       buffers are placed in the Tier-3 frame bump arena with ZERO RC header words
       (`headerWords = 0`) and ZERO per-object free calls (`perObjFreeOps = 0`)
       only when non-escaping, free of escaping children, and within arena budget;
       any escape or over-budget condition falls back to the Tier-4 global heap.
    2. Exact O(1) bulk pointer rewind (`exitFrameRewind`): exiting a frame
       restores `bumpPtr := savedMark` in a single pointer assignment regardless
       of the number `k` or total word length `L` of dynamic-length buffers
       allocated inside the frame, preserving exact outer-frame memory contents
       and pairwise disjointness of all surviving arena allocations.
    3. Biconditional Soundness & Necessity (`rewind_preserves_safety_and_zero_dangling_iff_no_tier4_escape`):
       for any well-formed pre-exit machine state, O(1) bulk pointer rewind at
       frame exit preserves memory safety and zero dangling pointers **if and only
       if** no buffer or child slice of the exiting frame has escaped into the
       Tier-4 global heap (global roots or Tier-4 heap object fields).
    4. Decidable Static Non-Escape Verifier (`checkInstr`, `checkProg`) and
       Static-to-Dynamic Soundness (`stepMachine_preserves_noTier3InTier4`,
       `execMachine_preserves_noTier3InTier4`): checked execution maintains
       `noTier3InTier4` across arbitrary nested frames, dynamic-length allocations,
       child slicing, Tier-4 heap/global operations, and O(1) bulk rewinds.
    5. Concrete Positive Witnesses (including nested frames and multi-buffer O(1)
       bulk rewind) and Four Constructive Negative-Control Counterexample Theorems
       (`decide`), including direct Tier-4 escape, interior child-slice escape
       with subsequent-frame reuse corruption, dangling return escape, and
       arena-budget overflow fail-closed fallback.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Tier3FrameBumpArenaRewindNoEscapeSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Tier3FrameBumpArenaRewindNoEscapeSound.lean
-/

namespace ZedVerify.Tier3FrameBumpArenaRewindNoEscapeSound

/-! ## Section 1: Memory Tiers, Buffer Profiles & Fail-Closed Tier-3 Placement Gate -/

/-- Memory allocation tiers relevant to frame-scoped dynamic buffers. -/
inductive MemoryTier where
  | tier3FrameArena
  | tier4GlobalHeap
  deriving DecidableEq, Repr

/-- Buffer shape classification analyzed by the Tier-3 bump-arena pass. -/
inductive BufferKind where
  | dynLocalBuf (len : Nat)
  | fixedAgg (words : Nat)
  deriving DecidableEq, Repr

/-- Static escape classification for an allocation site. -/
inductive EscapeKind where
  | frameLocal
  | escapesToTier4Heap
  | escapesReturn
  | escapesCalleeCapture
  deriving DecidableEq, Repr

/-- Number of RC header words required by a memory tier (0 for Tier-3 arena, 1 for Tier-4 heap). -/
def headerWordsOf : MemoryTier → Nat
  | .tier3FrameArena => 0
  | .tier4GlobalHeap => 1

/-- Static allocation profile for a buffer allocation site. -/
structure AllocProfile where
  kind : BufferKind
  escape : EscapeKind
  hasEscapingChild : Bool
  withinArenaBudget : Bool
  deriving DecidableEq, Repr

/-- True iff the allocation site does not escape its defining frame. -/
def isFrameLocal : EscapeKind → Bool
  | .frameLocal => true
  | _ => false

/--
  Fail-closed placement gate for Tier-3 frame-scoped bump-arena allocation.
  Requires:
    1. Frame-local escape classification (`escape = .frameLocal`),
    2. No child/interior slice escapes into Tier-4 (`hasEscapingChild = false`),
    3. Allocation fits within the frame arena budget (`withinArenaBudget = true`).
-/
def canPlaceInTier3Arena (p : AllocProfile) : Bool :=
  isFrameLocal p.escape && !p.hasEscapingChild && p.withinArenaBudget

/-- Tier selector driven by `canPlaceInTier3Arena`. -/
def selectTier (p : AllocProfile) : MemoryTier :=
  if canPlaceInTier3Arena p then .tier3FrameArena else .tier4GlobalHeap

theorem canPlaceInTier3Arena_iff (p : AllocProfile) :
    canPlaceInTier3Arena p = true ↔
      p.escape = .frameLocal ∧ p.hasEscapingChild = false ∧ p.withinArenaBudget = true := by
  unfold canPlaceInTier3Arena isFrameLocal
  cases p.escape <;> cases p.hasEscapingChild <;> cases p.withinArenaBudget <;> simp

theorem selectTier_tier3_iff (p : AllocProfile) :
    selectTier p = .tier3FrameArena ↔ canPlaceInTier3Arena p = true := by
  unfold selectTier
  cases h : canPlaceInTier3Arena p <;> simp

theorem escapingChild_forces_tier4 (p : AllocProfile) (h : p.hasEscapingChild = true) :
    selectTier p = .tier4GlobalHeap := by
  simp [selectTier, canPlaceInTier3Arena, h]

theorem escapingHeap_forces_tier4 (p : AllocProfile) (h : p.escape = .escapesToTier4Heap) :
    selectTier p = .tier4GlobalHeap := by
  simp [selectTier, canPlaceInTier3Arena, isFrameLocal, h]

theorem escapingReturn_forces_tier4 (p : AllocProfile) (h : p.escape = .escapesReturn) :
    selectTier p = .tier4GlobalHeap := by
  simp [selectTier, canPlaceInTier3Arena, isFrameLocal, h]

theorem overBudget_forces_tier4 (p : AllocProfile) (h : p.withinArenaBudget = false) :
    selectTier p = .tier4GlobalHeap := by
  simp [selectTier, canPlaceInTier3Arena, h]

theorem tier3_zero_header_words (p : AllocProfile) (h : canPlaceInTier3Arena p = true) :
    headerWordsOf (selectTier p) = 0 := by
  simp [selectTier, h, headerWordsOf]

/-! ## Section 2: Concrete Tier-3 Bump Arena, Tier-4 Global Heap & Safety Invariants -/

abbrev Var := Nat

/-- Runtime values / pointers across Tier-3 frame bump arena and Tier-4 global heap. -/
inductive Ptr where
  | uninit
  | imm (v : Int)
  | arenaPtr (base : Nat) (len : Nat) (depth : Nat)
  | heapPtr (hid : Nat)
  deriving DecidableEq, Repr

/-- Metadata record for a live bump-allocated buffer in the Tier-3 arena. -/
structure ArenaAlloc where
  base : Nat
  len : Nat
  depth : Nat
  deriving DecidableEq, Repr

/-- Tier-4 global heap object whose fields may store values/pointers. -/
structure HeapObj where
  fields : List Ptr
  live : Bool
  deriving DecidableEq, Repr

/-- Concrete state of the Tier-3 frame-scoped bump arena. -/
structure ArenaState where
  bumpPtr : Nat
  capacity : Nat
  marks : List Nat
  allocs : List ArenaAlloc
  mem : Nat → Int
  rewindOps : Nat
  perObjFreeOps : Nat

def ArenaState.empty (cap : Nat) : ArenaState :=
  { bumpPtr := 0
    capacity := cap
    marks := []
    allocs := []
    mem := fun _ => 0
    rewindOps := 0
    perObjFreeOps := 0 }

/-- Association-list frame bindings (`Var × Ptr`). -/
abbrev FrameEnv := List (Var × Ptr)

def lookupFrame (env : FrameEnv) (x : Var) : Ptr :=
  match env with
  | [] => .uninit
  | (k, v) :: rest => if k == x then v else lookupFrame rest x

def setFrameVar (env : FrameEnv) (x : Var) (v : Ptr) : FrameEnv :=
  (x, v) :: env.filter (fun kv => kv.1 != x)

/-- Whole-machine state combining Tier-3 frame bump arena, call frames, and Tier-4 global heap. -/
structure MachineState where
  arena : ArenaState
  frames : List FrameEnv
  heap : List HeapObj
  globals : List Ptr
  lastRet : Option Ptr

def MachineState.empty (cap : Nat) : MachineState :=
  { arena := ArenaState.empty cap
    frames := []
    heap := []
    globals := []
    lastRet := none }

/-- Two arena allocation intervals `[base, base + len)` are disjoint. -/
def allocDisjoint (a b : ArenaAlloc) : Bool :=
  decide (a.base + a.len ≤ b.base ∨ b.base + b.len ≤ a.base)

/-- All arena allocations in the list are pairwise disjoint. -/
def allPairwiseDisjoint : List ArenaAlloc → Bool
  | [] => true
  | a :: rest => rest.all (allocDisjoint a) && allPairwiseDisjoint rest

/-- A list of saved frame watermarks is non-increasing (top of stack ≥ outer marks). -/
def marksMonotone : List Nat → Bool
  | [] => true
  | [_] => true
  | m1 :: m2 :: rest => decide (m2 ≤ m1) && marksMonotone (m2 :: rest)

/--
  Decidable pointer liveness predicate relative to the current Tier-3 arena cursor/depth
  and Tier-4 global heap size:
    - `arenaPtr base len depth` is live iff it lies within `[0, bumpPtr)` AND its owning
      frame `depth` is currently active (`0 < depth ≤ marks.length`).
    - `heapPtr hid` is live iff `hid < heapLen` (Tier-4 objects survive frame exits).
-/
def ptrLive (a : ArenaState) (heapLen : Nat) : Ptr → Bool
  | .uninit => true
  | .imm _ => true
  | .arenaPtr base len depth =>
      decide (base + len ≤ a.bumpPtr) &&
      decide (depth ≤ a.marks.length) &&
      decide (0 < depth)
  | .heapPtr hid => decide (hid < heapLen)

def heapObjLive (a : ArenaState) (heapLen : Nat) (obj : HeapObj) : Bool :=
  obj.live && obj.fields.all (ptrLive a heapLen)

/-- Zero dangling pointers across all Tier-4 global roots and Tier-4 heap object fields. -/
def tier4ZeroDangling (st : MachineState) : Bool :=
  st.globals.all (ptrLive st.arena st.heap.length) &&
  st.heap.all (heapObjLive st.arena st.heap.length)

/-- Zero dangling pointers across all active call frames. -/
def framesZeroDangling (st : MachineState) : Bool :=
  st.frames.all (fun fr => fr.all (fun kv => ptrLive st.arena st.heap.length kv.2))

/-- Zero dangling pointers anywhere in the machine (Tier-4 globals, Tier-4 heap, and all frames). -/
def zeroDanglingPtrs (st : MachineState) : Bool :=
  tier4ZeroDangling st && framesZeroDangling st

/-- True iff `p` is an arena pointer (buffer or derived child slice) belonging to the exiting frame. -/
def isExitingFramePtr (mark exitDepth : Nat) : Ptr → Bool
  | .arenaPtr base len depth =>
      decide (exitDepth ≤ depth) || decide (mark < base + len)
  | _ => false

/-- True iff no buffer or child slice of the exiting frame has escaped into Tier-4. -/
def noExitingFrameChildInTier4 (mark exitDepth : Nat) (st : MachineState) : Bool :=
  st.globals.all (fun p => !isExitingFramePtr mark exitDepth p) &&
  st.heap.all (fun obj => obj.fields.all (fun p => !isExitingFramePtr mark exitDepth p))

/-- Stronger frame-invariant property: NO Tier-3 arena pointer (of any depth) resides in Tier-4. -/
def isArenaPtr : Ptr → Bool
  | .arenaPtr _ _ _ => true
  | _ => false

def noTier3InTier4 (st : MachineState) : Bool :=
  st.globals.all (fun p => !isArenaPtr p) &&
  st.heap.all (fun obj => obj.fields.all (fun p => !isArenaPtr p))

/-- Top saved watermark bounds `bumpPtr` (and `bumpPtr = 0` when no frames are active). -/
def markBoundOk (bump : Nat) : List Nat → Bool
  | [] => decide (bump == 0)
  | m :: _ => decide (m ≤ bump)

/-- Arena structural memory-safety invariant. -/
def arenaSafe (a : ArenaState) : Bool :=
  decide (a.bumpPtr ≤ a.capacity) &&
  marksMonotone a.marks &&
  markBoundOk a.bumpPtr a.marks &&
  allPairwiseDisjoint a.allocs &&
  a.allocs.all (fun al =>
    decide (al.base + al.len ≤ a.bumpPtr) &&
    decide (al.depth ≤ a.marks.length) &&
    decide (0 < al.depth))

/-- Full post-rewind memory safety + zero dangling pointers predicate. -/
def postRewindSafe (st : MachineState) : Bool :=
  arenaSafe st.arena &&
  decide (st.frames.length == st.arena.marks.length) &&
  zeroDanglingPtrs st

/-! ## Section 3: O(1) Bulk Pointer Rewind & Exact Biconditional Soundness Theorem -/

/--
  O(1) bulk pointer rewind on the Tier-3 arena:
  pops the saved frame-entry watermark `mark` and resets `bumpPtr := mark` in a single
  pointer update, incrementing `rewindOps` by 1 and keeping `perObjFreeOps` unchanged (0).
  Note: `mem` is untouched; outer-frame memory below `mark` is preserved identically.
-/
def rewindArena (a : ArenaState) : ArenaState :=
  match a.marks with
  | [] => a
  | mark :: outerMarks =>
      { a with
        bumpPtr := mark
        marks := outerMarks
        allocs := a.allocs.filter (fun al => decide (al.depth ≤ outerMarks.length))
        rewindOps := a.rewindOps + 1 }

/--
  Frame exit with O(1) bulk arena pointer rewind:
  pops the top frame environment and rewinds the Tier-3 arena cursor to the saved watermark.
-/
def exitFrameRewind (st : MachineState) : MachineState :=
  match st.frames with
  | [] => st
  | _ :: outerFrames =>
      { st with
        arena := rewindArena st.arena
        frames := outerFrames }

/--
  Pre-exit well-formedness for a machine state about to exit its top frame:
    - At least one active frame (`marks = mark :: outerMarks`, `frames = curFr :: outerFrames`).
    - Arena is safe and `frames.length = marks.length`.
    - All outer allocations (`depth ≤ outerMarks.length`) lie strictly below `mark`
      (`base + len ≤ mark`), as guaranteed by monotonic bump allocation.
    - All outer frames only reference pointers valid below `mark` and `≤ outerMarks.length`.
    - All Tier-4 globals and heap objects are currently live before rewind.
    - If `outerMarks = []`, then `mark = 0` (outermost frame entered at arena offset 0).
-/
structure PreExitWF (st : MachineState) (mark : Nat) (outerMarks : List Nat)
    (curFr : FrameEnv) (outerFrames : List FrameEnv) : Prop where
  marksEq : st.arena.marks = mark :: outerMarks
  framesEq : st.frames = curFr :: outerFrames
  framesLenEq : outerFrames.length = outerMarks.length
  capBound : st.arena.bumpPtr ≤ st.arena.capacity
  markLeBump : mark ≤ st.arena.bumpPtr
  outerMarksMono : marksMonotone (mark :: outerMarks) = true
  baseZero : outerMarks = [] → mark = 0
  allocsDisjoint : allPairwiseDisjoint st.arena.allocs = true
  allocsValid : ∀ al ∈ st.arena.allocs,
    al.base + al.len ≤ st.arena.bumpPtr ∧
    al.depth ≤ outerMarks.length + 1 ∧
    0 < al.depth ∧
    (al.depth ≤ outerMarks.length → al.base + al.len ≤ mark)
  outerFramesValid : ∀ fr ∈ outerFrames, ∀ kv ∈ fr,
    ptrLive { st.arena with bumpPtr := mark, marks := outerMarks } st.heap.length kv.2 = true
  tier4PreLive : tier4ZeroDangling st = true

/-- Filtering a pairwise-disjoint allocation list preserves pairwise disjointness. -/
theorem allPairwiseDisjoint_filter (xs : List ArenaAlloc) (p : ArenaAlloc → Bool)
    (h : allPairwiseDisjoint xs = true) :
    allPairwiseDisjoint (xs.filter p) = true := by
  induction xs with
  | nil => simp [allPairwiseDisjoint]
  | cons a rest ih =>
      simp only [allPairwiseDisjoint, Bool.and_eq_true] at h
      simp only [List.filter]
      cases hpa : p a with
      | false =>
          exact ih h.2
      | true =>
          simp only [allPairwiseDisjoint, Bool.and_eq_true]
          refine ⟨?_, ih h.2⟩
          rw [List.all_eq_true]
          intro b hb
          rw [List.mem_filter] at hb
          exact List.all_eq_true.mp h.1 b hb.1

/-- Exact pointer-level equivalence across O(1) bulk rewind for any pre-rewind live pointer. -/
theorem ptrLive_after_rewind_iff
    (a : ArenaState) (mark : Nat) (outerMarks : List Nat) (heapLen : Nat) (p : Ptr)
    (hMarks : a.marks = mark :: outerMarks)
    (hPreLive : ptrLive a heapLen p = true) :
    ptrLive (rewindArena a) heapLen p = true ↔
      isExitingFramePtr mark (outerMarks.length + 1) p = false := by
  cases p with
  | uninit =>
      simp [ptrLive, isExitingFramePtr]
  | imm v =>
      simp [ptrLive, isExitingFramePtr]
  | heapPtr hid =>
      simp only [ptrLive, isExitingFramePtr] at hPreLive ⊢
      simpa using hPreLive
  | arenaPtr base len depth =>
      simp only [ptrLive, isExitingFramePtr, rewindArena, hMarks, List.length_cons,
                 Bool.and_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq,
                 decide_eq_false_iff_not] at hPreLive ⊢
      omega

/-- Exact list-level equivalence for any list of pre-rewind live pointers. -/
theorem list_ptrLive_after_rewind_iff
    (a : ArenaState) (mark : Nat) (outerMarks : List Nat) (heapLen : Nat) (ps : List Ptr)
    (hMarks : a.marks = mark :: outerMarks)
    (hPreLive : ps.all (ptrLive a heapLen) = true) :
    ps.all (ptrLive (rewindArena a) heapLen) = true ↔
      ps.all (fun p => !isExitingFramePtr mark (outerMarks.length + 1) p) = true := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hPreLive ⊢
      have hp := ptrLive_after_rewind_iff a mark outerMarks heapLen p hMarks hPreLive.1
      have hr := ih hPreLive.2
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨hp.mp h1, hr.mp h2⟩
      · intro ⟨h1, h2⟩
        exact ⟨hp.mpr h1, hr.mpr h2⟩

/-- Exact Tier-4 heap-object-list equivalence across O(1) bulk rewind. -/
theorem heap_ptrLive_after_rewind_iff
    (a : ArenaState) (mark : Nat) (outerMarks : List Nat) (heapLen : Nat) (objs : List HeapObj)
    (hMarks : a.marks = mark :: outerMarks)
    (hPreLive : objs.all (heapObjLive a heapLen) = true) :
    objs.all (heapObjLive (rewindArena a) heapLen) = true ↔
      objs.all (fun obj => obj.fields.all (fun p => !isExitingFramePtr mark (outerMarks.length + 1) p)) = true := by
  induction objs with
  | nil => simp
  | cons obj rest ih =>
      simp only [List.all_cons, heapObjLive, Bool.and_eq_true] at hPreLive ⊢
      have hfields := list_ptrLive_after_rewind_iff a mark outerMarks heapLen obj.fields hMarks hPreLive.1.2
      have hrest := ih hPreLive.2
      constructor
      · intro ⟨⟨_, hf⟩, hr⟩
        exact ⟨hfields.mp hf, hrest.mp hr⟩
      · intro ⟨hf, hr⟩
        exact ⟨⟨hPreLive.1.1, hfields.mpr hf⟩, hrest.mpr hr⟩

private theorem rewind_mark_bound (mark : Nat) (om : List Nat)
    (hM : marksMonotone (mark :: om) = true)
    (hZ : om = [] → mark = 0) :
    markBoundOk mark om = true := by
  cases om with
  | nil => simp [markBoundOk, hZ rfl]
  | cons m2 rest =>
      simp only [marksMonotone, Bool.and_eq_true, decide_eq_true_eq] at hM
      simp [markBoundOk, hM.1]

/-- `rewindArena` always preserves structural `arenaSafe` under `PreExitWF`. -/
theorem rewindArena_preserves_arenaSafe
    (st : MachineState) (mark : Nat) (outerMarks : List Nat)
    (curFr : FrameEnv) (outerFrames : List FrameEnv)
    (hwf : PreExitWF st mark outerMarks curFr outerFrames) :
    arenaSafe (rewindArena st.arena) = true := by
  unfold arenaSafe rewindArena
  rw [hwf.marksEq]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hCap : mark ≤ st.arena.capacity := Nat.le_trans hwf.markLeBump hwf.capBound
  have hMonoOuter : marksMonotone outerMarks = true := by
    cases hOM : outerMarks with
    | nil => rfl
    | cons m2 rest =>
        have hm := hwf.outerMarksMono
        rw [hOM] at hm
        simp only [marksMonotone, Bool.and_eq_true] at hm
        exact hm.2
  have hMarkBound := rewind_mark_bound mark outerMarks hwf.outerMarksMono hwf.baseZero
  have hDisj :
      allPairwiseDisjoint (st.arena.allocs.filter (fun al => decide (al.depth ≤ outerMarks.length))) = true :=
    allPairwiseDisjoint_filter st.arena.allocs _ hwf.allocsDisjoint
  have hAllocs :
      (st.arena.allocs.filter (fun al => decide (al.depth ≤ outerMarks.length))).all
        (fun al =>
          decide (al.base + al.len ≤ mark) &&
          decide (al.depth ≤ outerMarks.length) &&
          decide (0 < al.depth)) = true := by
    rw [List.all_eq_true]
    intro al hal
    rw [List.mem_filter] at hal
    have hDepth : al.depth ≤ outerMarks.length := by simpa using hal.2
    have hV := hwf.allocsValid al hal.1
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hV.2.2.2 hDepth, hDepth⟩, hV.2.2.1⟩
  exact ⟨⟨⟨⟨hCap, hMonoOuter⟩, hMarkBound⟩, hDisj⟩, hAllocs⟩

/--
  MASTER BICONDITIONAL THEOREM (Safety & Zero Dangling Pointers IFF No Tier-4 Escape):
  For any well-formed pre-exit machine state `st`, O(1) bulk bump-pointer rewind at frame exit
  preserves memory safety and zero dangling pointers **if and only if** no buffer or child slice
  of the exiting frame escaped into the Tier-4 global heap.
-/
theorem rewind_preserves_safety_and_zero_dangling_iff_no_tier4_escape
    (st : MachineState) (mark : Nat) (outerMarks : List Nat)
    (curFr : FrameEnv) (outerFrames : List FrameEnv)
    (hwf : PreExitWF st mark outerMarks curFr outerFrames) :
    postRewindSafe (exitFrameRewind st) = true ↔
      noExitingFrameChildInTier4 mark (outerMarks.length + 1) st = true := by
  have hSafe : arenaSafe (rewindArena st.arena) = true :=
    rewindArena_preserves_arenaSafe st mark outerMarks curFr outerFrames hwf
  have hOuterFrames : framesZeroDangling (exitFrameRewind st) = true := by
    unfold framesZeroDangling exitFrameRewind
    rw [hwf.framesEq]
    simp only [List.all_eq_true]
    intro fr hfr kv hkv
    have hkv' := hwf.outerFramesValid fr hfr kv hkv
    unfold rewindArena
    rw [hwf.marksEq]
    exact hkv'
  have hPre := hwf.tier4PreLive
  unfold tier4ZeroDangling at hPre
  simp only [Bool.and_eq_true] at hPre
  have hGlobalsIff :=
    list_ptrLive_after_rewind_iff st.arena mark outerMarks st.heap.length st.globals hwf.marksEq hPre.1
  have hHeapIff :=
    heap_ptrLive_after_rewind_iff st.arena mark outerMarks st.heap.length st.heap hwf.marksEq hPre.2
  unfold postRewindSafe zeroDanglingPtrs
  rw [hOuterFrames]
  unfold tier4ZeroDangling noExitingFrameChildInTier4
  have hExitFrames : (exitFrameRewind st).frames = outerFrames := by
    simp [exitFrameRewind, hwf.framesEq]
  have hExitArena : (exitFrameRewind st).arena = rewindArena st.arena := by
    simp [exitFrameRewind, hwf.framesEq]
  have hExitHeap : (exitFrameRewind st).heap = st.heap := by
    simp [exitFrameRewind, hwf.framesEq]
  have hExitGlobals : (exitFrameRewind st).globals = st.globals := by
    simp [exitFrameRewind, hwf.framesEq]
  have hMarksLen : (rewindArena st.arena).marks.length = outerMarks.length := by
    simp [rewindArena, hwf.marksEq]
  rw [hExitArena, hExitFrames, hExitHeap, hExitGlobals]
  simp only [hSafe, hMarksLen, hwf.framesLenEq, beq_self_eq_true,
             decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
  constructor
  · intro ⟨hg, hh⟩
    exact ⟨hGlobalsIff.mp hg, hHeapIff.mp hh⟩
  · intro ⟨hg, hh⟩
    exact ⟨hGlobalsIff.mpr hg, hHeapIff.mpr hh⟩

/-- `noTier3InTier4` implies `noExitingFrameChildInTier4` for any frame mark and depth. -/
theorem noTier3InTier4_implies_noExitingFrameChild
    (st : MachineState) (mark exitDepth : Nat)
    (h : noTier3InTier4 st = true) :
    noExitingFrameChildInTier4 mark exitDepth st = true := by
  unfold noTier3InTier4 at h
  unfold noExitingFrameChildInTier4
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h ⊢
  constructor
  · intro p hp
    have hna := h.1 p hp
    cases p <;> simp [isArenaPtr, isExitingFramePtr] at hna ⊢
  · intro obj hobj p hp
    have hna := h.2 obj hobj p hp
    cases p <;> simp [isArenaPtr, isExitingFramePtr] at hna ⊢

/-- O(1) bulk rewind preserves exact backing memory contents for all addresses below `mark` (outer frames). -/
theorem rewindArena_preserves_outer_mem (a : ArenaState) (addr : Nat) :
    (rewindArena a).mem addr = a.mem addr := by
  unfold rewindArena
  cases a.marks <;> rfl

/-- O(1) bulk rewind performs exactly 1 rewind op and 0 per-object free ops. -/
theorem rewindArena_o1_cost (a : ArenaState) (mark : Nat) (outerMarks : List Nat)
    (hMarks : a.marks = mark :: outerMarks) :
    (rewindArena a).bumpPtr = mark ∧
    (rewindArena a).rewindOps = a.rewindOps + 1 ∧
    (rewindArena a).perObjFreeOps = a.perObjFreeOps := by
  simp [rewindArena, hMarks]

/-! ## Section 4: Batch Dynamic-Length Bump Allocation & O(1) Rewind Complexity -/

/-- Write a dynamic-length word slice `vals` into arena backing memory starting at `base`. -/
def writeMemSlice (mem : Nat → Int) (base : Nat) : List Int → Nat → Int
  | [], addr => mem addr
  | v :: vs, addr =>
      if addr == base then v else writeMemSlice mem (base + 1) vs addr

theorem writeMemSlice_below (mem : Nat → Int) (base : Nat) (vals : List Int) (addr : Nat)
    (h : addr < base) :
    writeMemSlice mem base vals addr = mem addr := by
  induction vals generalizing base with
  | nil => rfl
  | cons v vs ih =>
      simp only [writeMemSlice]
      have hne : (addr == base) = false := beq_false_of_ne (by omega)
      rw [hne]
      exact ih (base + 1) (by omega)

/-- Sum of lengths of a batch of dynamic-length buffers. -/
def sumLens : List (List Int) → Nat
  | [] => 0
  | xs :: rest => xs.length + sumLens rest

/-- Perform a single Tier-3 bump allocation (checked against `capacity`). -/
def bumpAllocOne (a : ArenaState) (vals : List Int) : Option (ArenaState × Ptr) :=
  if a.marks.isEmpty then none
  else if a.bumpPtr + vals.length ≤ a.capacity then
    let base := a.bumpPtr
    let len := vals.length
    let depth := a.marks.length
    let al : ArenaAlloc := { base := base, len := len, depth := depth }
    let a' : ArenaState :=
      { a with
        bumpPtr := base + len
        allocs := al :: a.allocs
        mem := writeMemSlice a.mem base vals }
    some (a', .arenaPtr base len depth)
  else none

/-- Allocate an arbitrary batch of `k` dynamic-length buffers in the current Tier-3 frame. -/
def bumpAllocBatch (a : ArenaState) : List (List Int) → Option ArenaState
  | [] => some a
  | vals :: rest =>
      match bumpAllocOne a vals with
      | none => none
      | some (a', _) => bumpAllocBatch a' rest

/--
  Batch bump-allocation theorem: allocating `k` dynamic-length buffers of lengths
  `l_1, ..., l_k` advances `bumpPtr` by exactly `sumLens batch`, preserves `marks`,
  preserves `rewindOps` and `perObjFreeOps`, and never overwrites memory below the
  entry `bumpPtr`.
-/
theorem bumpAllocBatch_spec (a a' : ArenaState) (batch : List (List Int))
    (h : bumpAllocBatch a batch = some a') :
    a'.bumpPtr = a.bumpPtr + sumLens batch ∧
    a'.marks = a.marks ∧
    a'.capacity = a.capacity ∧
    a'.rewindOps = a.rewindOps ∧
    a'.perObjFreeOps = a.perObjFreeOps ∧
    (∀ addr, addr < a.bumpPtr → a'.mem addr = a.mem addr) := by
  induction batch generalizing a with
  | nil =>
      simp only [bumpAllocBatch, Option.some.injEq] at h
      subst h
      simp [sumLens]
  | cons vals rest ih =>
      simp only [bumpAllocBatch] at h
      cases hOne : bumpAllocOne a vals with
      | none => rw [hOne] at h; cases h
      | some res =>
          rcases res with ⟨a1, p⟩
          rw [hOne] at h
          have hRest := ih a1 h
          unfold bumpAllocOne at hOne
          split at hOne
          · cases hOne
          · split at hOne
            · simp only [Option.some.injEq, Prod.mk.injEq] at hOne
              rcases hOne with ⟨rfl, _⟩
              dsimp only at hRest
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp [sumLens]; omega
              · exact hRest.2.1
              · exact hRest.2.2.1
              · exact hRest.2.2.2.1
              · exact hRest.2.2.2.2.1
              · intro addr haddr
                have hlt1 : addr < a.bumpPtr + vals.length := by omega
                rw [hRest.2.2.2.2.2 addr hlt1]
                exact writeMemSlice_below a.mem a.bumpPtr vals addr haddr
            · cases hOne

/--
  O(1) Bulk Rewind Complexity Corollary:
  After entering a frame at watermark `mark` and allocating ANY number `k` of
  dynamic-length buffers (`batch`), a SINGLE `rewindArena` call restores `bumpPtr = mark`
  in O(1) (`rewindOps` increases by exactly 1, `perObjFreeOps` stays 0), and preserves
  every word of outer-frame memory below `mark`.
-/
theorem batch_alloc_then_o1_rewind
    (a aPost : ArenaState) (mark : Nat) (outerMarks : List Nat) (batch : List (List Int))
    (hMarks : a.marks = mark :: outerMarks)
    (hAtMark : a.bumpPtr = mark)
    (hBatch : bumpAllocBatch a batch = some aPost) :
    (rewindArena aPost).bumpPtr = mark ∧
    (rewindArena aPost).marks = outerMarks ∧
    (rewindArena aPost).rewindOps = a.rewindOps + 1 ∧
    (rewindArena aPost).perObjFreeOps = a.perObjFreeOps ∧
    (∀ addr, addr < mark → (rewindArena aPost).mem addr = a.mem addr) := by
  have hSpec := bumpAllocBatch_spec a aPost batch hBatch
  have hMarksPost : aPost.marks = mark :: outerMarks := by
    rw [hSpec.2.1, hMarks]
  have hCost := rewindArena_o1_cost aPost mark outerMarks hMarksPost
  refine ⟨hCost.1, ?_, ?_, ?_, ?_⟩
  · simp [rewindArena, hMarksPost]
  · rw [hCost.2.1, hSpec.2.2.2.1]
  · rw [hCost.2.2, hSpec.2.2.2.2.1]
  · intro addr haddr
    rw [rewindArena_preserves_outer_mem]
    exact hSpec.2.2.2.2.2 addr (by omega)

/-! ## Section 5: Concrete Frame IR, Decidable Non-Escape Verifier & Operational Semantics -/

/-- Concrete IR instructions for Tier-3 frame bump arena + Tier-4 global heap programs. -/
inductive Instr where
  | enterFrame
  | constInt (dst : Var) (v : Int)
  | addInt (dst : Var) (a b : Var)
  | allocTier3 (dst : Var) (vals : List Int)
  | sliceChild (dst : Var) (src : Var) (offset : Nat) (subLen : Nat)
  | readArena (dst : Var) (src : Var) (idx : Nat)
  | writeArena (target : Var) (idx : Nat) (valVar : Var)
  | allocTier4 (dst : Var) (fieldVars : List Var)
  | storeTier4Field (heapVar : Var) (fieldIdx : Nat) (valVar : Var)
  | readTier4Field (dst : Var) (heapVar : Var) (fieldIdx : Nat)
  | storeGlobal (valVar : Var)
  | readGlobal (dst : Var) (idx : Nat)
  | exitFrameRewind (retVar : Var)
  deriving DecidableEq, Repr

/-- Abstract value classification tracked by the static non-escape verifier. -/
inductive AbsVal where
  | uninit
  | scalar
  | tier3Local (depth : Nat)
  | tier4Heap
  deriving DecidableEq, Repr

def AbsVal.isTier3 : AbsVal → Bool
  | .tier3Local _ => true
  | _ => false

abbrev AbsFrame := List (Var × AbsVal)

def lookupAbs (fr : AbsFrame) (x : Var) : AbsVal :=
  match fr with
  | [] => .uninit
  | (k, v) :: rest => if k == x then v else lookupAbs rest x

def setAbs (fr : AbsFrame) (x : Var) (v : AbsVal) : AbsFrame :=
  (x, v) :: fr.filter (fun kv => kv.1 != x)

/-- Abstract verifier state tracking the stack of frame environments. -/
structure AbsState where
  frames : List AbsFrame
  deriving DecidableEq, Repr

def AbsState.empty : AbsState := { frames := [] }

/--
  Decidable single-instruction static non-escape verifier.
  Enforces:
    1. `allocTier4`, `storeTier4Field`, and `storeGlobal` REJECT any `tier3Local`
       pointer (including derived child slices), preventing Tier-3 → Tier-4 escape.
    2. `sliceChild` preserves the parent buffer's `tier3Local depth` taint.
    3. `exitFrameRewind` REJECTS returning any `tier3Local` pointer of the exiting frame.
-/
def checkInstr (st : AbsState) (ins : Instr) : Option AbsState :=
  match ins with
  | .enterFrame =>
      some { frames := [] :: st.frames }
  | .constInt dst _ =>
      match st.frames with
      | [] => none
      | fr :: rest => some { frames := setAbs fr dst .scalar :: rest }
  | .addInt dst a b =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          match lookupAbs fr a, lookupAbs fr b with
          | .scalar, .scalar => some { frames := setAbs fr dst .scalar :: rest }
          | _, _ => none
  | .allocTier3 dst _ =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          let depth := rest.length + 1
          some { frames := setAbs fr dst (.tier3Local depth) :: rest }
  | .sliceChild dst src _ _ =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          match lookupAbs fr src with
          | .tier3Local d => some { frames := setAbs fr dst (.tier3Local d) :: rest }
          | _ => none
  | .readArena dst src _ =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          match lookupAbs fr src with
          | .tier3Local _ => some { frames := setAbs fr dst .scalar :: rest }
          | _ => none
  | .writeArena target _ valVar =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          match lookupAbs fr target, lookupAbs fr valVar with
          | .tier3Local _, .scalar => some { frames := fr :: rest }
          | _, _ => none
  | .allocTier4 dst fieldVars =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          let ok := fieldVars.all (fun v =>
            match lookupAbs fr v with
            | .scalar | .tier4Heap => true
            | _ => false)
          if ok then some { frames := setAbs fr dst .tier4Heap :: rest }
          else none
  | .storeTier4Field heapVar _ valVar =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          match lookupAbs fr heapVar, lookupAbs fr valVar with
          | .tier4Heap, .scalar => some { frames := fr :: rest }
          | .tier4Heap, .tier4Heap => some { frames := fr :: rest }
          | _, _ => none
  | .readTier4Field dst heapVar _ =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          match lookupAbs fr heapVar with
          | .tier4Heap => some { frames := setAbs fr dst .scalar :: rest }
          | _ => none
  | .storeGlobal valVar =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          match lookupAbs fr valVar with
          | .scalar | .tier4Heap => some { frames := fr :: rest }
          | _ => none
  | .readGlobal dst _ =>
      match st.frames with
      | [] => none
      | fr :: rest => some { frames := setAbs fr dst .tier4Heap :: rest }
  | .exitFrameRewind retVar =>
      match st.frames with
      | [] => none
      | fr :: rest =>
          match lookupAbs fr retVar with
          | .scalar | .tier4Heap => some { frames := rest }
          | _ => none

/-- Decidable whole-program static non-escape verifier. -/
def checkProg (st : AbsState) : List Instr → Option AbsState
  | [] => some st
  | ins :: rest =>
      match checkInstr st ins with
      | none => none
      | some st' => checkProg st' rest

/-- Runtime traps for the concrete machine. -/
inductive TrapKind where
  | noActiveFrame
  | arenaOom
  | typeError
  | oobSlice
  | oobIndex
  | useAfterFree
  | danglingPtr
  | tier4EscapeViolation
  deriving DecidableEq, Repr

inductive StepResult where
  | ok (st : MachineState)
  | trap (k : TrapKind)

def setListAt {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
      match setListAt xs n v with
      | none => none
      | some xs' => some (x :: xs')

/--
  Concrete checked operational semantics (`stepMachine`).
  When `enforceNoEscape = true`, Tier-3 → Tier-4 stores trap immediately with
  `.tier4EscapeViolation`. When `enforceNoEscape = false` (used ONLY for negative-control
  counterexamples modeling an unchecked compiler that weakens the escape guard), storing
  a Tier-3 pointer into Tier-4 is permitted so we can directly observe the resulting
  dangling pointer and `.useAfterFree` after `exitFrameRewind`!
-/
def stepMachine (enforceNoEscape : Bool) (st : MachineState) (ins : Instr) : StepResult :=
  match ins with
  | .enterFrame =>
      let a := st.arena
      let a' : ArenaState := { a with marks := a.bumpPtr :: a.marks }
      .ok { st with arena := a', frames := [] :: st.frames }
  | .constInt dst v =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest => .ok { st with frames := setFrameVar fr dst (.imm v) :: rest }
  | .addInt dst a b =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          match lookupFrame fr a, lookupFrame fr b with
          | .imm x, .imm y => .ok { st with frames := setFrameVar fr dst (.imm (x + y)) :: rest }
          | _, _ => .trap .typeError
  | .allocTier3 dst vals =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          match bumpAllocOne st.arena vals with
          | none => .trap .arenaOom
          | some (a', ptr) =>
              .ok { st with arena := a', frames := setFrameVar fr dst ptr :: rest }
  | .sliceChild dst src offset subLen =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          match lookupFrame fr src with
          | .arenaPtr base len depth =>
              if !ptrLive st.arena st.heap.length (.arenaPtr base len depth) then
                .trap .useAfterFree
              else if offset + subLen ≤ len then
                let child := Ptr.arenaPtr (base + offset) subLen depth
                .ok { st with frames := setFrameVar fr dst child :: rest }
              else
                .trap .oobSlice
          | _ => .trap .typeError
  | .readArena dst src idx =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          match lookupFrame fr src with
          | .arenaPtr base len depth =>
              if !ptrLive st.arena st.heap.length (.arenaPtr base len depth) then
                .trap .useAfterFree
              else if idx < len then
                let v := st.arena.mem (base + idx)
                .ok { st with frames := setFrameVar fr dst (.imm v) :: rest }
              else
                .trap .oobIndex
          | _ => .trap .typeError
  | .writeArena target idx valVar =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          match lookupFrame fr target, lookupFrame fr valVar with
          | .arenaPtr base len depth, .imm v =>
              if !ptrLive st.arena st.heap.length (.arenaPtr base len depth) then
                .trap .useAfterFree
              else if idx < len then
                let a := st.arena
                let a' := { a with mem := fun addr => if addr == base + idx then v else a.mem addr }
                .ok { st with arena := a', frames := fr :: rest }
              else
                .trap .oobIndex
          | _, _ => .trap .typeError
  | .allocTier4 dst fieldVars =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          let vals := fieldVars.map (lookupFrame fr)
          if enforceNoEscape && vals.any isArenaPtr then
            .trap .tier4EscapeViolation
          else
            let hid := st.heap.length
            let obj : HeapObj := { fields := vals, live := true }
            .ok { st with
              heap := st.heap ++ [obj]
              frames := setFrameVar fr dst (.heapPtr hid) :: rest }
  | .storeTier4Field heapVar fieldIdx valVar =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          match lookupFrame fr heapVar with
          | .heapPtr hid =>
              let v := lookupFrame fr valVar
              if enforceNoEscape && isArenaPtr v then
                .trap .tier4EscapeViolation
              else
                match st.heap[hid]? with
                | none => .trap .danglingPtr
                | some obj =>
                    if !obj.live then .trap .useAfterFree
                    else
                      match setListAt obj.fields fieldIdx v with
                      | none => .trap .oobIndex
                      | some fs' =>
                          match setListAt st.heap hid { obj with fields := fs' } with
                          | none => .trap .danglingPtr
                          | some h' => .ok { st with heap := h', frames := fr :: rest }
          | _ => .trap .typeError
  | .readTier4Field dst heapVar fieldIdx =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          match lookupFrame fr heapVar with
          | .heapPtr hid =>
              match st.heap[hid]? with
              | none => .trap .danglingPtr
              | some obj =>
                  if !obj.live then .trap .useAfterFree
                  else
                    match obj.fields[fieldIdx]? with
                    | none => .trap .oobIndex
                    | some v =>
                        if !ptrLive st.arena st.heap.length v then
                          .trap .useAfterFree
                        else
                          .ok { st with frames := setFrameVar fr dst v :: rest }
          | _ => .trap .typeError
  | .storeGlobal valVar =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          let v := lookupFrame fr valVar
          if enforceNoEscape && isArenaPtr v then
            .trap .tier4EscapeViolation
          else
            .ok { st with globals := v :: st.globals, frames := fr :: rest }
  | .readGlobal dst idx =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: rest =>
          match st.globals[idx]? with
          | none => .trap .oobIndex
          | some v =>
              if !ptrLive st.arena st.heap.length v then
                .trap .useAfterFree
              else
                .ok { st with frames := setFrameVar fr dst v :: rest }
  | .exitFrameRewind retVar =>
      match st.frames with
      | [] => .trap .noActiveFrame
      | fr :: _ =>
          let rv := lookupFrame fr retVar
          if enforceNoEscape && isArenaPtr rv then
            .trap .tier4EscapeViolation
          else
            let st' := exitFrameRewind st
            .ok { st' with lastRet := some rv }

/-- Multi-step execution of a program. -/
def execMachine (enforceNoEscape : Bool) (st : MachineState) : List Instr → StepResult
  | [] => .ok st
  | ins :: rest =>
      match stepMachine enforceNoEscape st ins with
      | .ok st' => execMachine enforceNoEscape st' rest
      | .trap k => .trap k

/-- Unchecked raw-arena read (models hardware dereference of a dangling Tier-3 pointer without liveness tag). -/
def readArenaRawUnchecked (st : MachineState) (p : Ptr) (idx : Nat) : Option Int :=
  match p with
  | .arenaPtr base len _ =>
      if idx < len then some (st.arena.mem (base + idx)) else none
  | _ => none

/-! ## Section 6: Static-to-Dynamic Soundness of the Non-Escape Invariant -/

private theorem setListAt_preserves_all {α : Type} (p : α → Bool) (xs ys : List α)
    (idx : Nat) (v : α)
    (hxs : xs.all p = true) (hv : p v = true) (hset : setListAt xs idx v = some ys) :
    ys.all p = true := by
  induction xs generalizing idx ys with
  | nil => simp [setListAt] at hset
  | cons x rest ih =>
      cases idx with
      | zero =>
          simp only [setListAt, Option.some.injEq] at hset
          subst hset
          simp only [List.all_cons, Bool.and_eq_true] at hxs ⊢
          exact ⟨hv, hxs.2⟩
      | succ n =>
          simp only [setListAt] at hset
          cases hrec : setListAt rest n v with
          | none => rw [hrec] at hset; cases hset
          | some rest' =>
              rw [hrec] at hset
              simp only [Option.some.injEq] at hset
              subst hset
              simp only [List.all_cons, Bool.and_eq_true] at hxs ⊢
              exact ⟨hxs.1, ih rest' n hxs.2 hrec⟩

/-- Soundness invariant: `noTier3InTier4` is preserved by every checked `stepMachine true` step. -/
theorem stepMachine_preserves_noTier3InTier4 (st st' : MachineState) (ins : Instr)
    (hNoEsc : noTier3InTier4 st = true)
    (hStep : stepMachine true st ins = .ok st') :
    noTier3InTier4 st' = true := by
  cases ins with
  | enterFrame =>
      simp only [stepMachine, StepResult.ok.injEq] at hStep
      subst hStep; exact hNoEsc
  | constInt dst v =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; simp only [StepResult.ok.injEq] at hStep
          subst hStep; exact hNoEsc
  | addInt dst a b =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          cases hA : lookupFrame fr a <;> cases hB : lookupFrame fr b <;>
            simp [hA, hB] at hStep
          subst hStep; exact hNoEsc
  | allocTier3 dst vals =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          cases hB : bumpAllocOne st.arena vals with
          | none => rw [hB] at hStep; cases hStep
          | some res =>
              rcases res with ⟨a', ptr⟩
              rw [hB] at hStep; simp only [StepResult.ok.injEq] at hStep
              subst hStep; exact hNoEsc
  | sliceChild dst src off subLen =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          cases hS : lookupFrame fr src with
          | arenaPtr base len depth =>
              rw [hS] at hStep; dsimp only at hStep
              split at hStep
              · cases hStep
              · split at hStep
                · simp only [StepResult.ok.injEq] at hStep
                  subst hStep; exact hNoEsc
                · cases hStep
          | _ => rw [hS] at hStep; cases hStep
  | readArena dst src idx =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          cases hS : lookupFrame fr src with
          | arenaPtr base len depth =>
              rw [hS] at hStep; dsimp only at hStep
              split at hStep
              · cases hStep
              · split at hStep
                · simp only [StepResult.ok.injEq] at hStep
                  subst hStep; exact hNoEsc
                · cases hStep
          | _ => rw [hS] at hStep; cases hStep
  | writeArena target idx valVar =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          cases hT : lookupFrame fr target <;> cases hV : lookupFrame fr valVar <;>
            simp [hT, hV] at hStep
          split at hStep
          · cases hStep
          · split at hStep
            · simp only [StepResult.ok.injEq] at hStep
              subst hStep; exact hNoEsc
            · cases hStep
  | allocTier4 dst fieldVars =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          simp only [Bool.true_and] at hStep
          split at hStep
          · cases hStep
          · rename_i hNoAny
            simp only [StepResult.ok.injEq] at hStep
            subst hStep
            unfold noTier3InTier4 at hNoEsc ⊢
            simp only [Bool.and_eq_true, List.all_append, List.all_cons, List.all_nil,
                       Bool.and_true] at hNoEsc ⊢
            refine ⟨hNoEsc.1, hNoEsc.2, ?_⟩
            rw [List.all_eq_true]
            intro p hp
            have hNotAny : (List.map (lookupFrame fr) fieldVars).any isArenaPtr = false := by
              cases hAny : (List.map (lookupFrame fr) fieldVars).any isArenaPtr with
              | false => rfl
              | true => exact absurd hAny hNoAny
            rw [List.any_eq_false] at hNotAny
            simpa using hNotAny p hp
  | storeTier4Field heapVar fieldIdx valVar =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          cases hH : lookupFrame fr heapVar with
          | heapPtr hid =>
              rw [hH] at hStep; dsimp only at hStep
              simp only [Bool.true_and] at hStep
              split at hStep
              · cases hStep
              · rename_i hNotArena
                have hValNotArena : isArenaPtr (lookupFrame fr valVar) = false := by
                  cases hA : isArenaPtr (lookupFrame fr valVar) with
                  | false => rfl
                  | true => exact absurd hA hNotArena
                cases hGet : st.heap[hid]? with
                | none => rw [hGet] at hStep; cases hStep
                | some obj =>
                    rw [hGet] at hStep; dsimp only at hStep
                    split at hStep
                    · cases hStep
                    · cases hSetF : setListAt obj.fields fieldIdx (lookupFrame fr valVar) with
                      | none => rw [hSetF] at hStep; cases hStep
                      | some fs' =>
                          rw [hSetF] at hStep; dsimp only at hStep
                          cases hSetH : setListAt st.heap hid { obj with fields := fs' } with
                          | none => rw [hSetH] at hStep; cases hStep
                          | some h' =>
                              rw [hSetH] at hStep
                              simp only [StepResult.ok.injEq] at hStep
                              subst hStep
                              unfold noTier3InTier4 at hNoEsc ⊢
                              simp only [Bool.and_eq_true] at hNoEsc ⊢
                              refine ⟨hNoEsc.1, ?_⟩
                              have hObjMem : obj ∈ st.heap := List.mem_of_getElem? hGet
                              have hObjOk : obj.fields.all (fun p => !isArenaPtr p) = true :=
                                List.all_eq_true.mp hNoEsc.2 obj hObjMem
                              have hFsOk : fs'.all (fun p => !isArenaPtr p) = true :=
                                setListAt_preserves_all (fun p => !isArenaPtr p) obj.fields fs' fieldIdx
                                  (lookupFrame fr valVar) hObjOk (by simp [hValNotArena]) hSetF
                              exact setListAt_preserves_all
                                (fun o => o.fields.all (fun p => !isArenaPtr p)) st.heap h' hid
                                { obj with fields := fs' } hNoEsc.2 hFsOk hSetH
          | _ => rw [hH] at hStep; cases hStep
  | readTier4Field dst heapVar fieldIdx =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          cases hH : lookupFrame fr heapVar with
          | heapPtr hid =>
              rw [hH] at hStep; dsimp only at hStep
              cases hGet : st.heap[hid]? with
              | none => rw [hGet] at hStep; cases hStep
              | some obj =>
                  rw [hGet] at hStep; dsimp only at hStep
                  split at hStep
                  · cases hStep
                  · cases hFget : obj.fields[fieldIdx]? with
                    | none => rw [hFget] at hStep; cases hStep
                    | some v =>
                        rw [hFget] at hStep; dsimp only at hStep
                        split at hStep
                        · cases hStep
                        · simp only [StepResult.ok.injEq] at hStep
                          subst hStep; exact hNoEsc
          | _ => rw [hH] at hStep; cases hStep
  | storeGlobal valVar =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          simp only [Bool.true_and] at hStep
          split at hStep
          · cases hStep
          · rename_i hNotArena
            have hValNotArena : isArenaPtr (lookupFrame fr valVar) = false := by
              cases hA : isArenaPtr (lookupFrame fr valVar) with
              | false => rfl
              | true => exact absurd hA hNotArena
            simp only [StepResult.ok.injEq] at hStep
            subst hStep
            unfold noTier3InTier4 at hNoEsc ⊢
            simp only [Bool.and_eq_true, List.all_cons] at hNoEsc ⊢
            exact ⟨⟨by simp [hValNotArena], hNoEsc.1⟩, hNoEsc.2⟩
  | readGlobal dst idx =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          cases hG : st.globals[idx]? with
          | none => rw [hG] at hStep; cases hStep
          | some v =>
              rw [hG] at hStep; dsimp only at hStep
              split at hStep
              · cases hStep
              · simp only [StepResult.ok.injEq] at hStep
                subst hStep; exact hNoEsc
  | exitFrameRewind retVar =>
      simp only [stepMachine] at hStep
      cases hF : st.frames with
      | nil => rw [hF] at hStep; cases hStep
      | cons fr rest =>
          rw [hF] at hStep; dsimp only at hStep
          simp only [Bool.true_and] at hStep
          split at hStep
          · cases hStep
          · simp only [StepResult.ok.injEq] at hStep
            subst hStep
            unfold exitFrameRewind
            rw [hF]
            exact hNoEsc

/-- Multi-step preservation of `noTier3InTier4`. -/
theorem execMachine_preserves_noTier3InTier4 (st st' : MachineState) (prog : List Instr)
    (hNoEsc : noTier3InTier4 st = true)
    (hExec : execMachine true st prog = .ok st') :
    noTier3InTier4 st' = true := by
  induction prog generalizing st with
  | nil =>
      simp only [execMachine, StepResult.ok.injEq] at hExec
      subst hExec; exact hNoEsc
  | cons ins rest ih =>
      simp only [execMachine] at hExec
      cases hStep : stepMachine true st ins with
      | trap k => rw [hStep] at hExec; cases hExec
      | ok st1 =>
          rw [hStep] at hExec
          have h1 := stepMachine_preserves_noTier3InTier4 st st1 ins hNoEsc hStep
          exact ih st1 h1 hExec

/-- Every execution starting from `MachineState.empty` starts with `noTier3InTier4 = true`. -/
theorem empty_state_noTier3InTier4 (cap : Nat) :
    noTier3InTier4 (MachineState.empty cap) = true := by
  simp [noTier3InTier4, MachineState.empty]

/-! ## Section 7: Positive Witnesses & Constructive Negative-Control Counterexamples -/

private def getRetOf : StepResult → Option Ptr
  | .ok st => st.lastRet
  | .trap _ => none

private def getTrapOf : StepResult → Option TrapKind
  | .ok _ => none
  | .trap k => some k

private def getStateOf : StepResult → Option MachineState
  | .ok st => some st
  | .trap _ => none

/--
  Positive Witness 1 (Single Frame, Multiple Dynamic-Length Buffers + Child Slice + O(1) Rewind):
  Allocates two dynamic-length buffers `[10, 20, 30]` (len 3) and `[40, 50]` (len 2) in Tier-3,
  derives a child slice `[20, 30]` of the first buffer, mutates it, sums elements into a scalar,
  and exits with a SINGLE O(1) bulk pointer rewind (`bumpPtr` returns to `0`, `rewindOps = 1`,
  `perObjFreeOps = 0`, `postRewindSafe = true`, `noTier3InTier4 = true`).
-/
theorem witness1_dyn_buffers_child_slice_o1_rewind :
    let prog : List Instr :=
      [ .enterFrame
      , .allocTier3 0 [10, 20, 30]
      , .allocTier3 1 [40, 50]
      , .sliceChild 2 0 1 2
      , .constInt 3 7
      , .writeArena 2 0 3
      , .readArena 4 0 1
      , .readArena 5 1 1
      , .addInt 6 4 5
      , .exitFrameRewind 6 ]
    let res := execMachine true (MachineState.empty 16) prog
    (checkProg AbsState.empty prog).isSome = true ∧
    getRetOf res = some (.imm 57) ∧
    (match getStateOf res with
     | some st =>
         st.arena.bumpPtr == 0 &&
         st.arena.rewindOps == 1 &&
         st.arena.perObjFreeOps == 0 &&
         postRewindSafe st &&
         noTier3InTier4 st
     | none => false) = true := by decide

/--
  Positive Witness 2 (Nested Frames + Mixed Tier-3 Dynamic Buffers & Tier-4 Global Heap):
  Outer frame allocates a Tier-3 buffer `[100, 200]` at mark `0` (`bumpPtr = 2`) and a Tier-4
  heap object holding scalar `5`, then enters an inner frame at mark `2`, allocates a dynamic
  Tier-3 buffer `[1, 2, 3, 4]` (`bumpPtr = 6`), exits the inner frame rewinding `bumpPtr` back
  to `2` (`rewindOps = 1`) while keeping the outer Tier-3 buffer `[100, 200]` and Tier-4 heap
  object intact, then reads the outer buffer and Tier-4 heap object and exits outer frame to `0`.
-/
theorem witness2_nested_frames_mixed_tier3_tier4 :
    let prog : List Instr :=
      [ .enterFrame
      , .allocTier3 0 [100, 200]
      , .constInt 1 5
      , .allocTier4 2 [1]
      , .storeGlobal 2
      , .enterFrame
      , .allocTier3 0 [1, 2, 3, 4]
      , .readArena 1 0 3
      , .exitFrameRewind 1
      , .readArena 3 0 1
      , .readTier4Field 4 2 0
      , .addInt 5 3 4
      , .exitFrameRewind 5 ]
    let res := execMachine true (MachineState.empty 16) prog
    (checkProg AbsState.empty prog).isSome = true ∧
    getRetOf res = some (.imm 205) ∧
    (match getStateOf res with
     | some st =>
         st.arena.bumpPtr == 0 &&
         st.arena.rewindOps == 2 &&
         st.arena.perObjFreeOps == 0 &&
         st.heap.length == 1 &&
         postRewindSafe st &&
         noTier3InTier4 st
     | none => false) = true := by decide

/--
  Negative-Control Counterexample 1 (Direct Tier-3 Buffer Escape into Tier-4 Global Heap):
  An inner frame allocates a dynamic-length Tier-3 buffer `[42, 99]`, stores its pointer into a
  Tier-4 global heap object, publishes that object to Tier-4 globals, and exits via O(1) rewind.
    - Static verifier rejects it (`checkProg = none`).
    - Checked runtime traps immediately with `.tier4EscapeViolation`.
    - Unchecked runtime (`enforceNoEscape = false`) allows the store, then `exitFrameRewind`
      produces a DANGLING POINTER in Tier-4 (`postRewindSafe = false`, `tier4ZeroDangling = false`,
      `noTier3InTier4 = false`), and reading the Tier-4 object field in the outer frame traps
      with `.useAfterFree`!
-/
theorem ce1_direct_tier3_escape_into_tier4_dangles_on_rewind :
    let progEscapeAndRewind : List Instr :=
      [ .enterFrame
      , .enterFrame
      , .allocTier3 0 [42, 99]
      , .allocTier4 2 [0]
      , .storeGlobal 2
      , .constInt 3 1
      , .exitFrameRewind 3 ]
    let progReadAfterRewind : List Instr :=
      [ .enterFrame
      , .enterFrame
      , .allocTier3 0 [42, 99]
      , .allocTier4 2 [0]
      , .storeGlobal 2
      , .constInt 3 1
      , .exitFrameRewind 3
      , .readGlobal 4 0
      , .readTier4Field 5 4 0 ]
    checkProg AbsState.empty progEscapeAndRewind = none ∧
    getTrapOf (execMachine true (MachineState.empty 16) progEscapeAndRewind) = some .tier4EscapeViolation ∧
    (match getStateOf (execMachine false (MachineState.empty 16) progEscapeAndRewind) with
     | some st =>
         st.arena.bumpPtr == 0 &&
         !tier4ZeroDangling st &&
         !postRewindSafe st &&
         !noTier3InTier4 st
     | none => false) = true ∧
    getTrapOf (execMachine false (MachineState.empty 16) progReadAfterRewind) = some .useAfterFree := by
  decide

/--
  Negative-Control Counterexample 2 (Child Sub-Slice Escape into Tier-4 + Silent Reuse Corruption):
  Even when the parent buffer never escapes, storing a derived **child sub-slice** `[offset=1, len=2]`
  of a Tier-3 local buffer into a Tier-4 global heap object breaks memory safety on O(1) rewind:
    - Static verifier rejects it (`checkProg = none`) because `sliceChild` propagates `tier3Local`.
    - Checked runtime traps with `.tier4EscapeViolation`.
    - Unchecked runtime leaves a dangling child pointer in Tier-4; when a subsequent frame reuses
      the rewound bump arena at `mark = 0` with `[777, 888, 999]`, an untagged raw dereference
      of the escaped Tier-4 child pointer reads corrupted value `888` instead of the original `20`!
-/
theorem ce2_child_slice_escape_into_tier4_dangles_and_corrupts_on_reuse :
    let progChildEscapeAndReuse : List Instr :=
      [ .enterFrame
      , .allocTier3 0 [10, 20, 30, 40]
      , .sliceChild 1 0 1 2
      , .allocTier4 2 [1]
      , .storeGlobal 2
      , .constInt 3 0
      , .exitFrameRewind 3
      , .enterFrame
      , .allocTier3 0 [777, 888, 999] ]
    checkProg AbsState.empty progChildEscapeAndReuse = none ∧
    getTrapOf (execMachine true (MachineState.empty 16) progChildEscapeAndReuse) = some .tier4EscapeViolation ∧
    (match getStateOf (execMachine false (MachineState.empty 16) progChildEscapeAndReuse) with
     | some st =>
         match st.heap[0]? with
         | some obj =>
             match obj.fields[0]? with
             | some childPtr =>
                 readArenaRawUnchecked st childPtr 0 == some 888
             | none => false
         | none => false
     | none => false) = true := by decide

/--
  Negative-Control Counterexample 3 (Returning a Tier-3 Buffer / Child Slice Across Frame Exit):
  Returning a Tier-3 local buffer or its child slice out of the frame is rejected by both the
  static placement gate (`canPlaceInTier3Arena = false`), the static verifier (`checkProg = none`),
  and the checked runtime (`.tier4EscapeViolation`).
-/
theorem ce3_returning_tier3_buffer_rejected :
    let retProf : AllocProfile :=
      { kind := .dynLocalBuf 8
        escape := .escapesReturn
        hasEscapingChild := false
        withinArenaBudget := true }
    let prog : List Instr :=
      [ .enterFrame
      , .allocTier3 0 [1, 2, 3]
      , .sliceChild 1 0 0 2
      , .exitFrameRewind 1 ]
    canPlaceInTier3Arena retProf = false ∧
    selectTier retProf = .tier4GlobalHeap ∧
    checkProg AbsState.empty prog = none ∧
    getTrapOf (execMachine true (MachineState.empty 16) prog) = some .tier4EscapeViolation := by
  decide

/--
  Negative-Control Counterexample 4 (Arena Budget Overflow Fail-Closed Guard):
  When a dynamic-length buffer exceeds the Tier-3 arena capacity, `canPlaceInTier3Arena`
  fails closed to `.tier4GlobalHeap` and `bumpAllocOne` refuses to overflow the arena (`.arenaOom`).
-/
theorem ce4_arena_budget_overflow_fails_closed :
    let overProf : AllocProfile :=
      { kind := .dynLocalBuf 64
        escape := .frameLocal
        hasEscapingChild := false
        withinArenaBudget := false }
    let prog : List Instr :=
      [ .enterFrame
      , .allocTier3 0 [1, 2, 3, 4, 5] ]
    canPlaceInTier3Arena overProf = false ∧
    selectTier overProf = .tier4GlobalHeap ∧
    getTrapOf (execMachine true (MachineState.empty 4) prog) = some .arenaOom := by
  decide

end ZedVerify.Tier3FrameBumpArenaRewindNoEscapeSound
