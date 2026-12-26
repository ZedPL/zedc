/-!
  Wave 92 — Mechanized Zero-Trust Proof (`w92_lean_15_ffi_child_isolate`)
  File: `verify/lean/w92/FfiChildProcessFaultContainmentSound.lean`

  Formal fault-containment model for Zed's isolated child-process FFI
  (`isolate: true`, `design/05-compilation-and-runtime/06-ffi-and-interoperability.md` §7),
  proving that any child-process FFI crash (`SIGSEGV`, `SIGABRT`, `SIGILL`, `SIGBUS`,
  `SIGSYS` seccomp violation, `SIGXCPU`, non-zero exit, broken IPC) or OOM
  (`RLIMIT_AS` / `RLIMIT_DATA` / cgroup memory limit) leaves:
    1. the parent's Perceus heap bit-for-bit identical,
    2. the parent's `ParentHeapInv` (unique IDs, ID bounds, `alive ↔ rc > 0`,
       exact `live_objects` accounting, parent page ownership) intact, and
    3. the parent's `live_objects` counter invariant intact across arbitrary
       crash/OOM sequences and through full Perceus teardown (`live_objects == 0`).

  Zero-trust guarantees:
    - ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`,
      ZERO `native_decide`, ZERO external imports (pure core Lean 4 only).
    - Verified with `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.W92.FfiChildProcessFaultContainmentSound

/-! ## Section 1: Core Identifiers, Fault Kinds, and Typed Failure Atoms -/

abbrev ObjId := Nat
abbrev PageId := Nat

/-- Process identity distinguishing the host Zed parent from isolated FFI workers. -/
inductive ProcId where
  | parent : ProcId
  | child (pid : Nat) : ProcId
  deriving DecidableEq, Repr

/-- Hardware/OS faults and resource-limit terminations that can occur inside an
    isolated FFI child process. -/
inductive FaultKind where
  | sigsegv : FaultKind          -- SIGSEGV (11): wild pointer, null deref, stack guard page
  | sigabrt : FaultKind          -- SIGABRT (6):  C abort(), double-free, assertion failure
  | sigill : FaultKind           -- SIGILL (4):   illegal instruction / corrupted code ptr
  | sigbus : FaultKind           -- SIGBUS (7):   misaligned access / truncated mapping
  | oom : FaultKind              -- RLIMIT_AS / RLIMIT_DATA / cgroup OOM-kill
  | sigxcpu : FaultKind          -- SIGXCPU (24): RLIMIT_CPU exhaustion
  | sigsys : FaultKind           -- SIGSYS (31):  seccomp-bpf disallowed syscall trap
  | nonzeroExit (code : Nat) : FaultKind
  | pipeBroken : FaultKind       -- unexpected IPC EOF or oversized/malformed frame
  deriving DecidableEq, Repr

/-- Zed's typed FFI failure atoms surfaced to the parent process (§7.1):
    `#signal`, `#exit`, or `#lost`. -/
inductive ZedFfiFailureAtom where
  | atomSignal (sig : Nat) : ZedFfiFailureAtom
  | atomExit (code : Nat) : ZedFfiFailureAtom
  | atomLost : ZedFfiFailureAtom
  deriving DecidableEq, Repr

/-- Total deterministic mapping from child faults to Zed typed failure atoms. -/
def faultToAtom : FaultKind → ZedFfiFailureAtom
  | .sigsegv => .atomSignal 11
  | .sigabrt => .atomSignal 6
  | .sigill => .atomSignal 4
  | .sigbus => .atomSignal 7
  | .oom => .atomLost
  | .sigxcpu => .atomSignal 24
  | .sigsys => .atomSignal 31
  | .nonzeroExit code => .atomExit code
  | .pipeBroken => .atomLost

/-! ## Section 2: Parent Perceus Heap and `live_objects` Invariant -/

/-- A heap-allocated Perceus object residing in the parent Zed process. -/
structure HeapObj where
  id : ObjId
  page : PageId
  rc : Nat
  payload : List Nat
  alive : Bool
  deriving DecidableEq, Repr

/-- Exact count of live objects in a heap object list (`live_objects()`). -/
def countAlive : List HeapObj → Nat
  | [] => 0
  | o :: os => (if o.alive then 1 else 0) + countAlive os

/-- Parent Zed process heap state with explicit `live_objects` runtime counter
    (`g_s1_live_objects`) and owned memory pages. -/
structure ParentHeap where
  objects : List HeapObj
  nextId : Nat
  liveObjectsCounter : Nat
  pinnedPages : List PageId
  deriving DecidableEq, Repr

/-- Computed live object count from the object table. -/
def liveObjectsCount (h : ParentHeap) : Nat :=
  countAlive h.objects

/-- Distinctness of object IDs in a list of heap objects. -/
def uniqueIds : List HeapObj → Prop
  | [] => True
  | o :: os => (∀ o' ∈ os, o'.id ≠ o.id) ∧ uniqueIds os

/-- Decidable Boolean check for `uniqueIds`, useful for executable witnesses. -/
def uniqueIdsBool : List HeapObj → Bool
  | [] => true
  | o :: os => os.all (fun o' => o'.id != o.id) && uniqueIdsBool os

/-- Parent heap integrity and `live_objects` accounting invariant. -/
structure ParentHeapInv (h : ParentHeap) : Prop where
  idsDistinct : uniqueIds h.objects
  idsBounded : ∀ o ∈ h.objects, o.id < h.nextId
  aliveIffRcPos : ∀ o ∈ h.objects, o.alive = true ↔ o.rc > 0
  liveCounterExact : h.liveObjectsCounter = countAlive h.objects
  pagesOwned : ∀ o ∈ h.objects, o.page ∈ h.pinnedPages

/-- Initial empty parent heap with a given set of parent-owned pages. -/
def emptyParentHeap (pages : List PageId) : ParentHeap :=
  { objects := []
    nextId := 0
    liveObjectsCounter := 0
    pinnedPages := pages }

theorem emptyParentHeap_inv (pages : List PageId) :
    ParentHeapInv (emptyParentHeap pages) where
  idsDistinct := trivial
  idsBounded := by intro o ho; cases ho
  aliveIffRcPos := by intro o ho; cases ho
  liveCounterExact := rfl
  pagesOwned := by intro o ho; cases ho

theorem emptyParentHeap_live_zero (pages : List PageId) :
    (emptyParentHeap pages).liveObjectsCounter = 0 ∧
    liveObjectsCount (emptyParentHeap pages) = 0 := by
  exact ⟨rfl, rfl⟩

/-! ## Section 3: Parent Perceus Allocation and RC Decrement Operations -/

/-- Allocate a fresh Perceus object (`rc = 1`, `alive = true`) on a parent-owned page. -/
def parentAlloc (h : ParentHeap) (page : PageId) (payload : List Nat) : ParentHeap :=
  let obj : HeapObj :=
    { id := h.nextId
      page := page
      rc := 1
      payload := payload
      alive := true }
  { objects := obj :: h.objects
    nextId := h.nextId + 1
    liveObjectsCounter := h.liveObjectsCounter + 1
    pinnedPages := h.pinnedPages }

theorem parentAlloc_inv (h : ParentHeap) (page : PageId) (payload : List Nat)
    (hInv : ParentHeapInv h) (hPage : page ∈ h.pinnedPages) :
    ParentHeapInv (parentAlloc h page payload) where
  idsDistinct := by
    constructor
    · intro o' ho'
      have hlt : o'.id < h.nextId := hInv.idsBounded o' ho'
      exact Nat.ne_of_lt hlt
    · exact hInv.idsDistinct
  idsBounded := by
    intro o ho
    cases ho with
    | head =>
      change h.nextId < h.nextId + 1
      omega
    | tail _ hmem =>
      exact Nat.lt_succ_of_lt (hInv.idsBounded o hmem)
  aliveIffRcPos := by
    intro o ho
    cases ho with
    | head =>
      constructor
      · intro _; exact Nat.zero_lt_one
      · intro _; rfl
    | tail _ hmem =>
      exact hInv.aliveIffRcPos o hmem
  liveCounterExact := by
    simp only [parentAlloc, countAlive, ite_true]
    have hEq := hInv.liveCounterExact
    omega
  pagesOwned := by
    intro o ho
    cases ho with
    | head => exact hPage
    | tail _ hmem => exact hInv.pagesOwned o hmem

/-- Decrement reference count of a specific object ID in a list of objects, returning
    the updated list and whether the object transitioned from `alive = true` to `false`. -/
def decRcList (target : ObjId) : List HeapObj → List HeapObj × Bool
  | [] => ([], false)
  | o :: os =>
      if o.id == target then
        if o.alive then
          let rc' := o.rc - 1
          let alive' := decide (rc' > 0)
          ({ o with rc := rc', alive := alive' } :: os, !alive')
        else
          (o :: os, false)
      else
        let (os', freed) := decRcList target os
        (o :: os', freed)

/-- Parent Perceus RC decrement updating `liveObjectsCounter` when `rc` reaches 0. -/
def parentDecRc (h : ParentHeap) (target : ObjId) : ParentHeap :=
  let (objs', freed) := decRcList target h.objects
  { h with
    objects := objs'
    liveObjectsCounter := if freed then h.liveObjectsCounter - 1 else h.liveObjectsCounter }

private theorem decRcList_mem_id (target : ObjId) :
    ∀ (os : List HeapObj) (o : HeapObj),
      o ∈ (decRcList target os).1 → ∃ o0 ∈ os, o.id = o0.id ∧ o.page = o0.page := by
  intro os
  induction os with
  | nil =>
    intro o ho
    cases ho
  | cons hd tl ih =>
    intro o ho
    simp only [decRcList] at ho
    split at ho
    · split at ho
      · cases ho with
        | head => exact ⟨hd, List.Mem.head _, rfl, rfl⟩
        | tail _ hmem => exact ⟨o, List.Mem.tail _ hmem, rfl, rfl⟩
      · exact ⟨o, ho, rfl, rfl⟩
    · cases ho with
      | head => exact ⟨hd, List.Mem.head _, rfl, rfl⟩
      | tail _ hmem =>
        obtain ⟨o0, hmem0, hid, hpg⟩ := ih o hmem
        exact ⟨o0, List.Mem.tail _ hmem0, hid, hpg⟩

private theorem decRcList_uniqueIds (target : ObjId) :
    ∀ (os : List HeapObj), uniqueIds os → uniqueIds (decRcList target os).1 := by
  intro os
  induction os with
  | nil =>
    intro _; exact trivial
  | cons hd tl ih =>
    intro ⟨hfresh, htl⟩
    simp only [decRcList]
    split
    · split
      · exact ⟨hfresh, htl⟩
      · exact ⟨hfresh, htl⟩
    · constructor
      · intro o' ho'
        obtain ⟨o0, hmem0, hid, _⟩ := decRcList_mem_id target tl o' ho'
        rw [hid]
        exact hfresh o0 hmem0
      · exact ih htl

private theorem decRcList_aliveIffRcPos (target : ObjId) :
    ∀ (os : List HeapObj),
      (∀ o ∈ os, o.alive = true ↔ o.rc > 0) →
      (∀ o ∈ (decRcList target os).1, o.alive = true ↔ o.rc > 0) := by
  intro os
  induction os with
  | nil =>
    intro _ o ho; cases ho
  | cons hd tl ih =>
    intro hall o ho
    simp only [decRcList] at ho
    split at ho
    · split at ho
      · cases ho with
        | head =>
          simp only [decide_eq_true_eq]
        | tail _ hmem =>
          exact hall o (List.Mem.tail _ hmem)
      · exact hall o ho
    · cases ho with
      | head => exact hall hd (List.Mem.head _)
      | tail _ hmem =>
        exact ih (fun x hx => hall x (List.Mem.tail _ hx)) o hmem

private theorem decRcList_countAlive (target : ObjId) :
    ∀ (os : List HeapObj),
      countAlive (decRcList target os).1 + (if (decRcList target os).2 then 1 else 0) =
      countAlive os := by
  intro os
  induction os with
  | nil => rfl
  | cons hd tl ih =>
    simp only [decRcList]
    split
    · split
      · rename_i halive
        simp only [countAlive, halive, ite_true]
        cases hdec : decide (hd.rc - 1 > 0) <;> simp <;> omega
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    · simp only [countAlive]
      omega

private theorem decRcList_freed_implies_pos (target : ObjId) :
    ∀ (os : List HeapObj), (decRcList target os).2 = true → countAlive os > 0 := by
  intro os
  induction os with
  | nil =>
    intro h; cases h
  | cons hd tl ih =>
    simp only [decRcList]
    split
    · split
      · rename_i halive
        intro _
        simp only [countAlive, halive, ite_true]
        omega
      · intro h; cases h
    · intro hfreed
      have hpos := ih hfreed
      simp only [countAlive]
      omega

theorem parentDecRc_inv (h : ParentHeap) (target : ObjId) (hInv : ParentHeapInv h) :
    ParentHeapInv (parentDecRc h target) where
  idsDistinct := decRcList_uniqueIds target h.objects hInv.idsDistinct
  idsBounded := by
    intro o ho
    obtain ⟨o0, hmem0, hid, _⟩ := decRcList_mem_id target h.objects o ho
    rw [hid]
    exact hInv.idsBounded o0 hmem0
  aliveIffRcPos := decRcList_aliveIffRcPos target h.objects hInv.aliveIffRcPos
  liveCounterExact := by
    simp only [parentDecRc]
    have hcnt := decRcList_countAlive target h.objects
    have hEq := hInv.liveCounterExact
    cases hfr : (decRcList target h.objects).2 with
    | false =>
      simp only [hfr, Bool.false_eq_true, ite_false, Nat.add_zero] at hcnt ⊢
      omega
    | true =>
      have hpos := decRcList_freed_implies_pos target h.objects hfr
      simp only [hfr, ite_true] at hcnt ⊢
      omega
  pagesOwned := by
    intro o ho
    obtain ⟨o0, hmem0, _, hpg⟩ := decRcList_mem_id target h.objects o ho
    rw [hpg]
    exact hInv.pagesOwned o0 hmem0

/-! ## Section 4: Isolated Child Process, Resource Limits, and IPC Channel -/

/-- OS-enforced resource limits and anti-ptrace hardening on the child process (§7.1). -/
structure ChildLimits where
  memLimitBytes : Nat
  cpuLimitMs : Nat
  dumpable : Bool  -- `false` enforces `PR_SET_DUMPABLE = 0`
  deriving DecidableEq, Repr

/-- Execution status of an isolated FFI child worker. -/
inductive ChildStatus where
  | running : ChildStatus
  | exitedOk (reply : List Nat) : ChildStatus
  | faulted (fault : FaultKind) : ChildStatus
  deriving DecidableEq, Repr

/-- State of an isolated FFI child worker process. -/
structure ChildState where
  pid : Nat
  memUsedBytes : Nat
  cpuUsedMs : Nat
  childPages : List PageId
  childHeap : List (PageId × Nat)
  limits : ChildLimits
  status : ChildStatus
  deriving DecidableEq, Repr

/-- Value-copy IPC channel between parent and child (zero shared heap pointers). -/
structure IpcChannel where
  reqFrame : List Nat
  respFrame : Option (List Nat)
  maxFrameBytes : Nat
  isOpen : Bool
  deriving DecidableEq, Repr

/-- Combined parent + isolated child system state. -/
structure SystemState where
  parent : ParentHeap
  child : Option ChildState
  ipc : IpcChannel
  reapedCount : Nat
  deriving DecidableEq, Repr

/-- Hardware/OS MMU address-space disjointness: no page mapped writable in the
    child process belongs to the parent's pinned heap pages. -/
def AddressSpaceDisjoint (parent : ParentHeap) (child : ChildState) : Prop :=
  ∀ p ∈ child.childPages, p ∉ parent.pinnedPages

/-- Global fault-containment invariant for the parent-child runtime. -/
structure SystemInv (st : SystemState) : Prop where
  parentInv : ParentHeapInv st.parent
  childIsolated : ∀ c, st.child = some c →
    AddressSpaceDisjoint st.parent c ∧ c.limits.dumpable = false

/-! ## Section 5: Child-Side Operations and Hardware/OS Fault Containment Semantics -/

/-- Arbitrary operations an untrusted C library inside the isolated child can attempt. -/
inductive ChildOp where
  | writePage (page : PageId) (val : Nat) : ChildOp
  | allocBytes (n : Nat) : ChildOp
  | burnCpu (ms : Nat) : ChildOp
  | triggerAbort : ChildOp
  | triggerIllegal : ChildOp
  | triggerBusError : ChildOp
  | triggerSeccomp : ChildOp
  | exitWith (code : Nat) : ChildOp
  | completeOk (reply : List Nat) : ChildOp
  deriving DecidableEq, Repr

/-- Helper to update or insert a page value in the child's private memory map. -/
def childMemWrite (mem : List (PageId × Nat)) (p : PageId) (v : Nat) : List (PageId × Nat) :=
  (p, v) :: mem.filter (fun kv => kv.1 != p)

/-- Single-step operational semantics of an untrusted C operation inside the child.
    Crucially, the hardware MMU and OS kernel confine every effect to `st.child`
    (and `st.ipc` on clean reply); `st.parent` is structurally immutable. -/
def stepChild (st : SystemState) (op : ChildOp) : SystemState :=
  match st.child with
  | none => st
  | some c =>
    match c.status with
    | .running =>
      match op with
      | .writePage p v =>
        if p ∈ c.childPages then
          { st with child := some { c with childHeap := childMemWrite c.childHeap p v } }
        else
          -- Hardware MMU fault: unmapped or parent-owned page -> SIGSEGV in child only
          { st with child := some { c with status := .faulted .sigsegv } }
      | .allocBytes n =>
        let nextMem := c.memUsedBytes + n
        if nextMem ≤ c.limits.memLimitBytes then
          { st with child := some { c with memUsedBytes := nextMem } }
        else
          -- Kernel RLIMIT_AS / cgroup OOM-killer terminates child only
          { st with child := some { c with status := .faulted .oom } }
      | .burnCpu ms =>
        let nextCpu := c.cpuUsedMs + ms
        if nextCpu ≤ c.limits.cpuLimitMs then
          { st with child := some { c with cpuUsedMs := nextCpu } }
        else
          -- Kernel RLIMIT_CPU delivers SIGXCPU to child only
          { st with child := some { c with status := .faulted .sigxcpu } }
      | .triggerAbort =>
        { st with child := some { c with status := .faulted .sigabrt } }
      | .triggerIllegal =>
        { st with child := some { c with status := .faulted .sigill } }
      | .triggerBusError =>
        { st with child := some { c with status := .faulted .sigbus } }
      | .triggerSeccomp =>
        { st with child := some { c with status := .faulted .sigsys } }
      | .exitWith code =>
        if code == 0 then
          { st with child := some { c with status := .exitedOk [] } }
        else
          { st with child := some { c with status := .faulted (.nonzeroExit code) } }
      | .completeOk reply =>
        if reply.length ≤ st.ipc.maxFrameBytes then
          { st with
            child := some { c with status := .exitedOk reply }
            ipc := { st.ipc with respFrame := some reply } }
        else
          { st with child := some { c with status := .faulted .pipeBroken } }
    | .exitedOk _ => st
    | .faulted _ => st

/-- Execute an arbitrary finite trace of untrusted child-process operations. -/
def runChildTrace (st : SystemState) : List ChildOp → SystemState
  | [] => st
  | op :: ops => runChildTrace (stepChild st op) ops

/-- Spawn an isolated child worker via value-copy IPC serialization. -/
def spawnIsolatedChild (h : ParentHeap) (pid : Nat) (reqPayload : List Nat)
    (childPages : List PageId) (memLimit cpuLimit maxFrame : Nat) : SystemState :=
  { parent := h
    child := some
      { pid := pid
        memUsedBytes := 0
        cpuUsedMs := 0
        childPages := childPages
        childHeap := []
        limits := { memLimitBytes := memLimit, cpuLimitMs := cpuLimit, dumpable := false }
        status := .running }
    ipc :=
      { reqFrame := reqPayload
        respFrame := none
        maxFrameBytes := maxFrame
        isOpen := true }
    reapedCount := 0 }

/-- Parent-side waitpid/reap and typed error recovery (§7.1). -/
def reapAndRecover (st : SystemState) : SystemState × Sum ZedFfiFailureAtom (List Nat) :=
  match st.child with
  | none =>
    ({ st with ipc := { st.ipc with isOpen := false } }, Sum.inl .atomLost)
  | some c =>
    let stReaped : SystemState :=
      { st with
        child := none
        ipc := { st.ipc with isOpen := false }
        reapedCount := st.reapedCount + 1 }
    match c.status with
    | .exitedOk reply =>
      if reply.length ≤ st.ipc.maxFrameBytes then
        (stReaped, Sum.inr reply)
      else
        (stReaped, Sum.inl .atomLost)
    | .faulted f =>
      (stReaped, Sum.inl (faultToAtom f))
    | .running =>
      -- Child hung or disappeared without replying -> force-reap and surface `#lost`
      (stReaped, Sum.inl .atomLost)

/-- Complete end-to-end supervised FFI call: spawn isolated child, execute arbitrary
    foreign C trace `ops`, reap child, and return `(postParentHeap, result)`. -/
def supervisedFfiCall (h : ParentHeap) (pid : Nat) (reqPayload : List Nat)
    (childPages : List PageId) (memLimit cpuLimit maxFrame : Nat)
    (ops : List ChildOp) : ParentHeap × Sum ZedFfiFailureAtom (List Nat) :=
  let st0 := spawnIsolatedChild h pid reqPayload childPages memLimit cpuLimit maxFrame
  let st1 := runChildTrace st0 ops
  let (st2, res) := reapAndRecover st1
  (st2.parent, res)

/-- Descriptor for a single FFI call in a multi-call sequence. -/
structure FfiCallSpec where
  pid : Nat
  reqPayload : List Nat
  childPages : List PageId
  memLimit : Nat
  cpuLimit : Nat
  maxFrame : Nat
  ops : List ChildOp
  deriving DecidableEq, Repr

/-- Execute a sequence of supervised FFI calls against a parent heap, collecting
    each call's typed result. -/
def runFfiCallSequence (h : ParentHeap) :
    List FfiCallSpec → ParentHeap × List (Sum ZedFfiFailureAtom (List Nat))
  | [] => (h, [])
  | spec :: rest =>
    let (h1, res) :=
      supervisedFfiCall h spec.pid spec.reqPayload spec.childPages
        spec.memLimit spec.cpuLimit spec.maxFrame spec.ops
    let (hFinal, ress) := runFfiCallSequence h1 rest
    (hFinal, res :: ress)

/-! ## Section 6: Core Fault-Containment & Invariant Preservation Theorems -/

/-- Theorem 1 (Single-Step Parent Immutability):
    No single operation in an isolated child process can alter any field of the
    parent heap. -/
theorem stepChild_preserves_parent (st : SystemState) (op : ChildOp) :
    (stepChild st op).parent = st.parent := by
  cases st with
  | mk parent child ipc reapedCount =>
    cases child with
    | none => rfl
    | some c =>
      cases c with
      | mk pid memUsed cpuUsed childPages childHeap limits status =>
        cases status with
        | running =>
          cases op <;> simp only [stepChild] <;> (try split) <;> rfl
        | exitedOk _ => rfl
        | faulted _ => rfl

/-- Theorem 2 (Multi-Step Trace Parent Immutability):
    An arbitrary finite sequence of untrusted child operations leaves the parent
    heap bit-for-bit identical. -/
theorem runChildTrace_preserves_parent (st : SystemState) (ops : List ChildOp) :
    (runChildTrace st ops).parent = st.parent := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp only [runChildTrace]
    rw [ih (stepChild st op), stepChild_preserves_parent]

/-- Helper: `stepChild` preserves the child's page list and `dumpable` flag. -/
private theorem stepChild_preserves_child_isolation (st : SystemState) (op : ChildOp)
    (hIso : ∀ c, st.child = some c → AddressSpaceDisjoint st.parent c ∧ c.limits.dumpable = false) :
    ∀ c', (stepChild st op).child = some c' →
      AddressSpaceDisjoint (stepChild st op).parent c' ∧ c'.limits.dumpable = false := by
  rw [stepChild_preserves_parent]
  cases st with
  | mk parent child ipc reapedCount =>
    cases child with
    | none =>
      intro c' hsome
      simp only [stepChild] at hsome
      cases hsome
    | some c =>
      have hBase : AddressSpaceDisjoint parent c ∧ c.limits.dumpable = false := hIso c rfl
      cases c with
      | mk pid memUsed cpuUsed childPages childHeap limits status =>
        cases status with
        | running =>
          cases op <;> simp only [stepChild] <;>
            (try split) <;>
            (intro c' hsome; injection hsome with heq; subst heq; exact hBase)
        | exitedOk _ =>
          intro c' hsome
          simp only [stepChild] at hsome
          injection hsome with heq; subst heq; exact hBase
        | faulted _ =>
          intro c' hsome
          simp only [stepChild] at hsome
          injection hsome with heq; subst heq; exact hBase

/-- Theorem 3 (Single-Step System Invariant Preservation):
    `stepChild` preserves `SystemInv` (parent heap integrity, `live_objects`,
    MMU disjointness, and `PR_SET_DUMPABLE = 0`). -/
theorem stepChild_preserves_systemInv (st : SystemState) (op : ChildOp)
    (hInv : SystemInv st) :
    SystemInv (stepChild st op) where
  parentInv := by
    rw [stepChild_preserves_parent]
    exact hInv.parentInv
  childIsolated := stepChild_preserves_child_isolation st op hInv.childIsolated

/-- Theorem 4 (Multi-Step System Invariant Preservation):
    Any finite trace of untrusted child operations preserves `SystemInv`. -/
theorem runChildTrace_preserves_systemInv (st : SystemState) (ops : List ChildOp)
    (hInv : SystemInv st) :
    SystemInv (runChildTrace st ops) := by
  induction ops generalizing st with
  | nil => exact hInv
  | cons op rest ih =>
    exact ih (stepChild st op) (stepChild_preserves_systemInv st op hInv)

/-- Theorem 5 (Parent-Page Wild Write Traps with SIGSEGV, Parent Untouched):
    If a running isolated child attempts to write to ANY parent-owned page
    `p ∈ st.parent.pinnedPages`, MMU disjointness guarantees the child faults with
    `SIGSEGV`, `reapAndRecover` surfaces `#signal 11`, and `st.parent` is unchanged. -/
theorem child_write_to_parent_page_traps_sigsegv
    (st : SystemState) (c : ChildState) (p : PageId) (v : Nat)
    (hInv : SystemInv st)
    (hChild : st.child = some c)
    (hRun : c.status = .running)
    (hParentPage : p ∈ st.parent.pinnedPages) :
    let st1 := stepChild st (.writePage p v)
    let (st2, res) := reapAndRecover st1
    st1.child = some { c with status := .faulted .sigsegv } ∧
    res = Sum.inl (.atomSignal 11) ∧
    st2.parent = st.parent ∧
    ParentHeapInv st2.parent ∧
    st2.parent.liveObjectsCounter = st.parent.liveObjectsCounter := by
  have hDisj : AddressSpaceDisjoint st.parent c := (hInv.childIsolated c hChild).1
  have hNotInChild : p ∉ c.childPages := fun hmem => hDisj p hmem hParentPage
  have hStep : stepChild st (.writePage p v) =
      { st with child := some { c with status := .faulted .sigsegv } } := by
    simp only [stepChild, hChild, hRun, hNotInChild, ite_false]
  dsimp only
  rw [hStep]
  simp only [reapAndRecover, faultToAtom, true_and, and_true]
  exact hInv.parentInv

/-- Theorem 6 (Child OOM Kills Only Child, Surfaces `#lost`, Preserves Parent Heap & `live_objects`):
    When the child attempts an allocation exceeding `limits.memLimitBytes`, the kernel
    OOM-kills only the child, `reapAndRecover` returns `Sum.inl .atomLost`, and the parent's
    heap integrity and `live_objects` counter remain completely intact. -/
theorem child_oom_traps_and_preserves_parent
    (st : SystemState) (c : ChildState) (n : Nat)
    (hInv : SystemInv st)
    (hChild : st.child = some c)
    (hRun : c.status = .running)
    (hExceed : c.memUsedBytes + n > c.limits.memLimitBytes) :
    let st1 := stepChild st (.allocBytes n)
    let (st2, res) := reapAndRecover st1
    st1.child = some { c with status := .faulted .oom } ∧
    res = Sum.inl .atomLost ∧
    st2.parent = st.parent ∧
    ParentHeapInv st2.parent ∧
    st2.parent.liveObjectsCounter = st.parent.liveObjectsCounter ∧
    liveObjectsCount st2.parent = liveObjectsCount st.parent := by
  have hNotLe : ¬ (c.memUsedBytes + n ≤ c.limits.memLimitBytes) := by omega
  have hStep : stepChild st (.allocBytes n) =
      { st with child := some { c with status := .faulted .oom } } := by
    simp only [stepChild, hChild, hRun, hNotLe, ite_false]
  dsimp only
  rw [hStep]
  simp only [reapAndRecover, faultToAtom, true_and, and_true]
  exact hInv.parentInv

/-- Theorem 7 (Child CPU Limit Exhaustion Traps `SIGXCPU`, Preserves Parent):
    Exceeding `limits.cpuLimitMs` terminates only the child with `#signal 24` (`SIGXCPU`). -/
theorem child_cpu_limit_traps_and_preserves_parent
    (st : SystemState) (c : ChildState) (ms : Nat)
    (hInv : SystemInv st)
    (hChild : st.child = some c)
    (hRun : c.status = .running)
    (hExceed : c.cpuUsedMs + ms > c.limits.cpuLimitMs) :
    let st1 := stepChild st (.burnCpu ms)
    let (st2, res) := reapAndRecover st1
    st1.child = some { c with status := .faulted .sigxcpu } ∧
    res = Sum.inl (.atomSignal 24) ∧
    st2.parent = st.parent ∧
    ParentHeapInv st2.parent := by
  have hNotLe : ¬ (c.cpuUsedMs + ms ≤ c.limits.cpuLimitMs) := by omega
  have hStep : stepChild st (.burnCpu ms) =
      { st with child := some { c with status := .faulted .sigxcpu } } := by
    simp only [stepChild, hChild, hRun, hNotLe, ite_false]
  dsimp only
  rw [hStep]
  simp only [reapAndRecover, faultToAtom, true_and]
  exact hInv.parentInv

/-- Theorem 8 (Reap & Recovery Preserves Parent Heap and Leaves Zero Zombie Children): -/
theorem reapAndRecover_preserves_parent_and_clears_child (st : SystemState)
    (hInv : SystemInv st) :
    (reapAndRecover st).1.parent = st.parent ∧
    (reapAndRecover st).1.child = none ∧
    SystemInv (reapAndRecover st).1 := by
  cases st with
  | mk parent child ipc reapedCount =>
    cases child with
    | none =>
      dsimp only [reapAndRecover]
      refine ⟨rfl, rfl, ?_⟩
      exact
        { parentInv := hInv.parentInv
          childIsolated := by intro c hnone; cases hnone }
    | some c =>
      cases c with
      | mk pid memUsed cpuUsed childPages childHeap limits status =>
        cases status with
        | exitedOk reply =>
          dsimp only [reapAndRecover]
          split
          · refine ⟨rfl, rfl, ?_⟩
            exact
              { parentInv := hInv.parentInv
                childIsolated := by intro c' hnone; cases hnone }
          · refine ⟨rfl, rfl, ?_⟩
            exact
              { parentInv := hInv.parentInv
                childIsolated := by intro c' hnone; cases hnone }
        | faulted f =>
          dsimp only [reapAndRecover]
          refine ⟨rfl, rfl, ?_⟩
          exact
            { parentInv := hInv.parentInv
              childIsolated := by intro c' hnone; cases hnone }
        | running =>
          dsimp only [reapAndRecover]
          refine ⟨rfl, rfl, ?_⟩
          exact
            { parentInv := hInv.parentInv
              childIsolated := by intro c' hnone; cases hnone }

/-- Helper: `reapAndRecover` always preserves `parent` unconditionally. -/
theorem reapAndRecover_preserves_parent (st : SystemState) :
    (reapAndRecover st).1.parent = st.parent := by
  cases st with
  | mk parent child ipc reapedCount =>
    cases child with
    | none => rfl
    | some c =>
      cases c with
      | mk pid memUsed cpuUsed childPages childHeap limits status =>
        cases status with
        | exitedOk reply =>
          dsimp only [reapAndRecover]
          split <;> rfl
        | faulted f => rfl
        | running => rfl

/-- Theorem 9 (Spawn Preserves `SystemInv` When Child Pages Are Disjoint): -/
theorem spawnIsolatedChild_inv (h : ParentHeap) (pid : Nat) (reqPayload : List Nat)
    (childPages : List PageId) (memLimit cpuLimit maxFrame : Nat)
    (hInv : ParentHeapInv h)
    (hDisj : ∀ p ∈ childPages, p ∉ h.pinnedPages) :
    SystemInv (spawnIsolatedChild h pid reqPayload childPages memLimit cpuLimit maxFrame) where
  parentInv := hInv
  childIsolated := by
    intro c hc
    simp only [spawnIsolatedChild] at hc
    injection hc with heq
    subst heq
    exact ⟨hDisj, rfl⟩

/-- Theorem 10 (End-to-End Supervised FFI Call Exact Parent Preservation):
    Regardless of what operations `ops` the isolated child executes (crashes, OOM,
    seccomp violations, wild writes, or clean return), the parent heap is preserved
    bit-for-bit identically. -/
theorem supervisedFfiCall_preserves_parent_exact
    (h : ParentHeap) (pid : Nat) (reqPayload : List Nat)
    (childPages : List PageId) (memLimit cpuLimit maxFrame : Nat)
    (ops : List ChildOp) :
    (supervisedFfiCall h pid reqPayload childPages memLimit cpuLimit maxFrame ops).1 = h := by
  unfold supervisedFfiCall
  dsimp only
  rw [reapAndRecover_preserves_parent, runChildTrace_preserves_parent]
  rfl

/-- Theorem 11 (End-to-End Supervised FFI Call Preserves `ParentHeapInv` and `live_objects`): -/
theorem supervisedFfiCall_preserves_heapInv_and_liveObjects
    (h : ParentHeap) (pid : Nat) (reqPayload : List Nat)
    (childPages : List PageId) (memLimit cpuLimit maxFrame : Nat)
    (ops : List ChildOp)
    (hInv : ParentHeapInv h) :
    let h' := (supervisedFfiCall h pid reqPayload childPages memLimit cpuLimit maxFrame ops).1
    ParentHeapInv h' ∧
    h'.liveObjectsCounter = h.liveObjectsCounter ∧
    liveObjectsCount h' = liveObjectsCount h ∧
    h'.liveObjectsCounter = liveObjectsCount h' := by
  have hEq := supervisedFfiCall_preserves_parent_exact h pid reqPayload childPages
    memLimit cpuLimit maxFrame ops
  dsimp only
  rw [hEq]
  exact ⟨hInv, rfl, rfl, hInv.liveCounterExact⟩

/-- Helper: `runFfiCallSequence` preserves `h` unconditionally. -/
theorem runFfiCallSequence_preserves_parent_exact
    (h : ParentHeap) (calls : List FfiCallSpec) :
    (runFfiCallSequence h calls).1 = h := by
  induction calls generalizing h with
  | nil => rfl
  | cons spec rest ih =>
    simp only [runFfiCallSequence]
    have hStep := supervisedFfiCall_preserves_parent_exact h spec.pid spec.reqPayload
      spec.childPages spec.memLimit spec.cpuLimit spec.maxFrame spec.ops
    rw [hStep]
    exact ih h

/-- Theorem 12 (Arbitrary Sequence of FFI Calls — Mixing Crashes, OOMs, and Successes —
    Preserves Parent Heap Integrity and Exact `live_objects` Invariant): -/
theorem multi_call_sequence_preserves_parent_and_liveObjects
    (h : ParentHeap) (calls : List FfiCallSpec) (hInv : ParentHeapInv h) :
    let h' := (runFfiCallSequence h calls).1
    h' = h ∧
    ParentHeapInv h' ∧
    h'.liveObjectsCounter = h.liveObjectsCounter ∧
    liveObjectsCount h' = liveObjectsCount h := by
  have hEq := runFfiCallSequence_preserves_parent_exact h calls
  dsimp only
  rw [hEq]
  exact ⟨rfl, hInv, rfl, rfl⟩

/-- Theorem 13 (Master Full-Lifecycle `live_objects == 0` Conservation Across Child Crashes):
    Starting from an empty parent heap (`live_objects = 0`), allocating an object,
    running an arbitrary sequence of isolated FFI calls (which may crash or OOM),
    and then dropping that object via Perceus `parentDecRc` ends with:
      - `ParentHeapInv` preserved,
      - `liveObjectsCounter = 0`, and
      - `liveObjectsCount = 0`. -/
theorem parent_lifecycle_across_child_crashes_live_zero
    (pages : List PageId) (p : PageId) (payload : List Nat)
    (calls : List FfiCallSpec) (hPage : p ∈ pages) :
    let h0 := emptyParentHeap pages
    let h1 := parentAlloc h0 p payload
    let h2 := (runFfiCallSequence h1 calls).1
    let h3 := parentDecRc h2 0
    ParentHeapInv h3 ∧
    h3.liveObjectsCounter = 0 ∧
    liveObjectsCount h3 = 0 := by
  have hInv0 : ParentHeapInv (emptyParentHeap pages) := emptyParentHeap_inv pages
  have hInv1 : ParentHeapInv (parentAlloc (emptyParentHeap pages) p payload) :=
    parentAlloc_inv (emptyParentHeap pages) p payload hInv0 hPage
  have hSeq := multi_call_sequence_preserves_parent_and_liveObjects
    (parentAlloc (emptyParentHeap pages) p payload) calls hInv1
  obtain ⟨hEq2, hInv2, _, _⟩ := hSeq
  have hInv3 : ParentHeapInv (parentDecRc (runFfiCallSequence
      (parentAlloc (emptyParentHeap pages) p payload) calls).1 0) :=
    parentDecRc_inv _ 0 hInv2
  refine ⟨hInv3, ?_, ?_⟩
  · rw [hEq2]
    rfl
  · rw [hEq2]
    rfl

/-- Theorem 14 (Every Child Fault Maps Deterministically to a Typed Zed Atom):
    No child fault can ever escape as an untyped parent crash. -/
theorem fault_always_maps_to_typed_atom (f : FaultKind) :
    (∃ sig, faultToAtom f = .atomSignal sig) ∨
    (∃ code, faultToAtom f = .atomExit code) ∨
    faultToAtom f = .atomLost := by
  cases f with
  | sigsegv => exact Or.inl ⟨11, rfl⟩
  | sigabrt => exact Or.inl ⟨6, rfl⟩
  | sigill => exact Or.inl ⟨4, rfl⟩
  | sigbus => exact Or.inl ⟨7, rfl⟩
  | oom => exact Or.inr (Or.inr rfl)
  | sigxcpu => exact Or.inl ⟨24, rfl⟩
  | sigsys => exact Or.inl ⟨31, rfl⟩
  | nonzeroExit code => exact Or.inr (Or.inl ⟨code, rfl⟩)
  | pipeBroken => exact Or.inr (Or.inr rfl)

/-! ## Section 7: Negative Counterexample Theorems (Why Isolation Is Necessary) -/

/-- Unisolated in-process FFI state where foreign C code shares the parent's address space. -/
structure InProcessState where
  parent : ParentHeap
  parentAlive : Bool
  deriving DecidableEq, Repr

/-- An unisolated in-process C wild write can directly corrupt a parent object's `rc`
    header without updating `alive` or `liveObjectsCounter`. -/
def inProcessWildWriteRc (h : ParentHeap) (target : ObjId) (corruptRc : Nat) : ParentHeap :=
  { h with
    objects := h.objects.map (fun o => if o.id == target then { o with rc := corruptRc } else o) }

/-- An unisolated in-process C OOM aborts/kills the host parent process itself. -/
def inProcessOomAbort (st : InProcessState) : InProcessState :=
  { st with parentAlive := false }

/-- Sample parent heap with 3 live Perceus objects on pages `[10, 11, 12]`. -/
def sampleParentHeap : ParentHeap :=
  let h0 := emptyParentHeap [10, 11, 12]
  let h1 := parentAlloc h0 10 [100, 200]
  let h2 := parentAlloc h1 11 [300]
  parentAlloc h2 12 [400, 500, 600]

/-- Sample parent heap satisfies `ParentHeapInv`. -/
theorem sampleParentHeap_inv : ParentHeapInv sampleParentHeap := by
  have h0 := emptyParentHeap_inv [10, 11, 12]
  have h1 := parentAlloc_inv _ 10 [100, 200] h0 (by decide)
  have h2 := parentAlloc_inv _ 11 [300] h1 (by decide)
  exact parentAlloc_inv _ 12 [400, 500, 600] h2 (by decide)

/-- Negative Counterexample 1 (Unisolated Wild Write Breaks `ParentHeapInv`):
    Without child-process isolation, a C wild write zeroing `rc` on object `0`
    while `alive = true` violates `ParentHeapInv` (`alive ↔ rc > 0` fails!). -/
theorem counterexample_inprocess_wild_write_breaks_heapInv :
    ¬ ParentHeapInv (inProcessWildWriteRc sampleParentHeap 0 0) := by
  intro hInv
  have hMem : ({ id := 0, page := 10, rc := 0, payload := [100, 200], alive := true } : HeapObj)
      ∈ (inProcessWildWriteRc sampleParentHeap 0 0).objects := by
    decide
  have hPos : (0 : Nat) > 0 := (hInv.aliveIffRcPos _ hMem).mp rfl
  exact Nat.lt_irrefl 0 hPos

/-- Negative Counterexample 2 (Unisolated OOM Kills Host Parent Process):
    Without child-process isolation, a C OOM abort kills the host parent
    (`parentAlive = false`), whereas isolated child OOM leaves parent intact. -/
theorem counterexample_inprocess_oom_kills_parent :
    (inProcessOomAbort { parent := sampleParentHeap, parentAlive := true }).parentAlive = false :=
  rfl

/-- Negative Counterexample 3 (Broken Sandbox Sharing a Parent Page Violates Disjointness):
    If a child process is erroneously granted a mapping to parent page `10`,
    `AddressSpaceDisjoint` is provably false. -/
theorem counterexample_shared_page_violates_disjointness :
    let badChild : ChildState :=
      { pid := 99
        memUsedBytes := 0
        cpuUsedMs := 0
        childPages := [10, 200]
        childHeap := []
        limits := { memLimitBytes := 1024, cpuLimitMs := 500, dumpable := false }
        status := .running }
    ¬ AddressSpaceDisjoint sampleParentHeap badChild := by
  dsimp only
  intro hDisj
  exact hDisj 10 (by decide) (by decide)

/-- Negative Counterexample 4 (Skipping Reap Leaves a Zombie Child Slot):
    After a child crashes with `SIGABRT`, failing to call `reapAndRecover` leaves
    `st.child ≠ none` (zombie process descriptor leak), unlike `reapAndRecover`. -/
theorem counterexample_unreaped_child_remains_zombie :
    let st0 := spawnIsolatedChild sampleParentHeap 7 [1, 2] [200, 201] 1024 500 64
    let st1 := stepChild st0 .triggerAbort
    st1.child ≠ none ∧ (reapAndRecover st1).1.child = none := by
  constructor
  · intro h
    cases h
  · rfl

/-! ## Section 8: Concrete Executable Witnesses (`decide` / `rfl`) -/

/-- Witness 1: Child attempts a wild write to parent-owned page `10` ->
    MMU traps with `SIGSEGV`, parent receives `#signal 11`, and parent heap &
    `liveObjectsCounter = 3` are completely preserved. -/
theorem witness_wild_write_sigsegv_contained :
    let (h', res) :=
      supervisedFfiCall sampleParentHeap 1 [1, 2, 3] [200, 201] 1024 500 64
        [.writePage 200 77, .writePage 10 999, .completeOk [1]]
    res = Sum.inl (.atomSignal 11) ∧
    h' = sampleParentHeap ∧
    h'.liveObjectsCounter = 3 ∧
    liveObjectsCount h' = 3 := by
  decide

/-- Witness 2: Child exceeds memory limit (`600 + 600 = 1200 > 1024`) ->
    kernel OOM-kills child, parent receives `#lost`, and parent heap &
    `liveObjectsCounter = 3` are completely preserved. -/
theorem witness_child_oom_contained :
    let (h', res) :=
      supervisedFfiCall sampleParentHeap 2 [9] [200] 1024 500 64
        [.allocBytes 600, .allocBytes 600]
    res = Sum.inl .atomLost ∧
    h' = sampleParentHeap ∧
    h'.liveObjectsCounter = 3 ∧
    liveObjectsCount h' = 3 := by
  decide

/-- Witness 3: Child triggers `SIGABRT`, `SIGSYS` (seccomp-bpf), and `SIGXCPU` in
    three consecutive FFI calls -> all three surface typed failure atoms while
    leaving `sampleParentHeap` and `liveObjectsCounter = 3` intact. -/
theorem witness_multi_fault_sequence_contained :
    let calls : List FfiCallSpec :=
      [ { pid := 10, reqPayload := [1], childPages := [200], memLimit := 1024, cpuLimit := 500,
          maxFrame := 64, ops := [.triggerAbort] }
      , { pid := 11, reqPayload := [2], childPages := [201], memLimit := 1024, cpuLimit := 500,
          maxFrame := 64, ops := [.triggerSeccomp] }
      , { pid := 12, reqPayload := [3], childPages := [202], memLimit := 1024, cpuLimit := 100,
          maxFrame := 64, ops := [.burnCpu 80, .burnCpu 50] } ]
    let (h', ress) := runFfiCallSequence sampleParentHeap calls
    ress = [Sum.inl (.atomSignal 6), Sum.inl (.atomSignal 31), Sum.inl (.atomSignal 24)] ∧
    h' = sampleParentHeap ∧
    h'.liveObjectsCounter = 3 ∧
    liveObjectsCount h' = 3 := by
  decide

/-- Witness 4: Clean isolated child execution returns serialized IPC reply `[42, 99]`
    and preserves parent heap & `liveObjectsCounter = 3`. -/
theorem witness_clean_ffi_reply_preserved :
    let (h', res) :=
      supervisedFfiCall sampleParentHeap 3 [10, 20] [200, 201] 1024 500 64
        [.allocBytes 256, .writePage 200 55, .burnCpu 10, .completeOk [42, 99]]
    res = Sum.inr [42, 99] ∧
    h' = sampleParentHeap ∧
    h'.liveObjectsCounter = 3 ∧
    liveObjectsCount h' = 3 := by
  decide

/-- Witness 5: Oversized IPC reply triggers `pipeBroken` -> `#lost`, parent intact. -/
theorem witness_oversized_ipc_reply_contained :
    let (h', res) :=
      supervisedFfiCall sampleParentHeap 4 [] [200] 1024 500 2
        [.completeOk [1, 2, 3]]
    res = Sum.inl .atomLost ∧
    h' = sampleParentHeap ∧
    h'.liveObjectsCounter = 3 := by
  decide

/-- Witness 6: End-to-end parent lifecycle (empty -> alloc 2 objects -> SIGSEGV + OOM
    child FFI calls -> Perceus `decRc` both objects) concludes with exact
    `live_objects == 0`! -/
theorem witness_full_lifecycle_live_objects_zero :
    let h0 := emptyParentHeap [10, 11]
    let h1 := parentAlloc h0 10 [7]
    let h2 := parentAlloc h1 11 [8, 9]
    let calls : List FfiCallSpec :=
      [ { pid := 20, reqPayload := [7], childPages := [300], memLimit := 512, cpuLimit := 100,
          maxFrame := 32, ops := [.writePage 10 1234] }
      , { pid := 21, reqPayload := [8], childPages := [301], memLimit := 512, cpuLimit := 100,
          maxFrame := 32, ops := [.allocBytes 9999] } ]
    let (h3, ress) := runFfiCallSequence h2 calls
    let h4 := parentDecRc h3 0
    let h5 := parentDecRc h4 1
    ress = [Sum.inl (.atomSignal 11), Sum.inl .atomLost] ∧
    h3.liveObjectsCounter = 2 ∧
    h5.liveObjectsCounter = 0 ∧
    liveObjectsCount h5 = 0 ∧
    uniqueIdsBool h5.objects = true := by
  decide

end ZedVerify.W92.FfiChildProcessFaultContainmentSound
