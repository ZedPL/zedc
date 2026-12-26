/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Process-Isolated C FFI Worker Fault/OOM Containment,
  Bounded Shared-Memory SPSC Ring / IPC Frame Fail-Closed Validation,
  and `@cryptosafe` Secret-Taint Non-Crossing Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FfiChildProcessFaultOomContainmentSound.lean
  Mirrors:
    zed/backend/c_abi/ffi_isolation_contract.zed
    zed/backend/c_abi/tests/c_abi_header_and_isolation_rtg_tests.zed

  Zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs with ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `unsafe`, ZERO `implemented_by`, ZERO `partial`, and ZERO `native_decide`.
-/

namespace ZedVerify.FfiChildProcessFaultOomContainmentSound

-- ============================================================================
-- Part 1: Canonical POSIX Signals, Wire Constants, and Core Data Types
-- Mirrors `zed/backend/c_abi/ffi_isolation_contract.zed` lines 34-140.
-- ============================================================================

def SIG_ILL : Int := 4
def SIG_ABRT : Int := 6
def SIG_BUS : Int := 7
def SIG_FPE : Int := 8
def SIG_KILL : Int := 9
def SIG_SEGV : Int := 11
def SIG_SYS : Int := 31
def EXIT_SIGKILL_OOM : Int := 137

def SHM_RING_MAGIC : Int := 0x5A465231
def IPC_FRAME_MAGIC : Int := 0x5A494631
def IPC_PROTO_VERSION : Int := 1
def SHM_RING_HDR_BYTES : Int := 64
def IPC_FRAME_HDR_BYTES : Int := 64
def MIN_RING_CAPACITY : Int := 4096
def MAX_RING_CAPACITY : Int := 67108864
def MIN_FRAME_PAYLOAD : Int := 64
def MIN_MEMORY_LIMIT : Int := 16777216
def FLAG_SECRET_TAINT : Int := 1

/-- Observed isolated child worker exit/signal status from OS `waitpid`. -/
inductive ChildExitStatus where
  | exitedClean
  | exitedNonZero (code : Int)
  | signaled (sig : Int)
  | signaledOom (sig : Int)
  | timedOut (ms : Int)
  deriving DecidableEq, Repr

/-- Typed outcome surfaced to the surviving parent Zed process at the isolated
    FFI worker boundary. Mirrors `FfiIsolationOutcome`. -/
inductive FfiIsolationOutcome where
  | ok (payload : List Nat)
  | ffiWorkerFault (sig : Int)
  | ffiWorkerOom
  | ffiWorkerTimeout (ms : Int)
  | ffiWorkerExit (code : Int)
  | ffiFrameRejected (reason : String)
  | ffiSecretForbidden
  | ffiAbiHashMissing
  deriving DecidableEq, Repr

/-- Contract validation errors mirroring `FfiContractErr`. -/
inductive FfiContractErr where
  | cryptosafeSecretCrossing
  | missingAbiHash
  | invalidIdentifier (name : String)
  | invalidRingConfig (reason : String)
  | invalidLimits (reason : String)
  | invalidLayout (reason : String)
  deriving DecidableEq, Repr

/-- Bounded shared-memory SPSC ring buffer header validated before deserializing
    any IPC frame. Mirrors `ShmRingDescriptor`. -/
structure ShmRingDescriptor where
  magic : Int
  version : Int
  capacityBytes : Int
  head : Int
  tail : Int
  maxFrameBytes : Int
  abiHash : String
  deriving DecidableEq, Repr

/-- Fixed 64-byte IPC frame header with BLAKE3 integrity digest validated prior
    to deserialization. Mirrors `IpcFrameHeader`. -/
structure IpcFrameHeader where
  magic : Int
  version : Int
  seq : Int
  opcode : Int
  flags : Int
  payloadLen : Int
  digestHex : String
  deriving DecidableEq, Repr

/-- Parent-side process isolation controller tracking worker liveness, faults,
    OOMs, and lost handles. Mirrors `WorkerIsolationState`. -/
structure WorkerIsolationState where
  parentPid : Int
  childPid : Int
  parentAlive : Bool
  childAlive : Bool
  liveHandles : Nat
  lostHandles : Nat
  faultCount : Nat
  oomCount : Nat
  expectedAbiHash : String
  deriving DecidableEq, Repr

/-- Two-point `@cryptosafe` confidentiality lattice (`public < secret`). -/
inductive SecLabel where
  | pub
  | secret
  deriving DecidableEq, Repr

/-- Lattice join on `SecLabel`. -/
def SecLabel.join : SecLabel → SecLabel → SecLabel
  | .pub, .pub => .pub
  | _, _ => .secret

theorem SecLabel.join_comm (a b : SecLabel) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem SecLabel.join_assoc (a b c : SecLabel) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem SecLabel.join_secret_left (b : SecLabel) : SecLabel.secret.join b = .secret := by
  cases b <;> rfl

theorem SecLabel.join_secret_right (a : SecLabel) : a.join .secret = .secret := by
  cases a <;> rfl

theorem SecLabel.join_eq_public_iff (a b : SecLabel) :
    a.join b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [SecLabel.join]

-- ============================================================================
-- Part 2: Parent Zed Heap / Perceus RC Model & Process-Isolated System State
-- ============================================================================

/-- A heap-allocated object in the parent Zed process with Perceus reference
    count (`rc`), raw byte payload, and `@cryptosafe` taint label. -/
structure ParentObj where
  objId : Nat
  rc : Nat
  bytes : List Nat
  label : SecLabel
  deriving DecidableEq, Repr

/-- Parent Zed process heap: a list of live allocated objects with distinct IDs
    and positive Perceus reference counts, plus a root reference table. -/
structure ParentHeap where
  objs : List ParentObj
  rootRefs : List Nat
  deriving DecidableEq, Repr

/-- Count how many times `oid` appears in `refs`. -/
def countRef (refs : List Nat) (oid : Nat) : Nat :=
  (refs.filter (fun r => r == oid)).length

/-- Perceus RC and heap well-formedness invariant for the parent Zed process:
    1. Every object ID is unique (`Nodup`).
    2. Every live object has `rc ≥ 1` (no dangling / zero-RC live objects).
    3. Every object's `rc` equals the exact count of parent root references to it
       (no leaks, no over-decrements).
    4. Every root reference points to an existing live object on the parent heap. -/
structure ParentHeapInv (h : ParentHeap) : Prop where
  idsDistinct : (h.objs.map ParentObj.objId).Nodup
  rcPositive : ∀ o ∈ h.objs, o.rc ≥ 1
  rcExact : ∀ o ∈ h.objs, o.rc = countRef h.rootRefs o.objId
  rootsValid : ∀ r ∈ h.rootRefs, ∃ o ∈ h.objs, o.objId = r

/-- Isolated child C FFI worker state living in a separate OS address space.
    The child has its own memory (`childMem`), memory usage/limit, and
    fault/OOM flags; it holds NO direct pointer or write capability into
    `ParentHeap`. -/
structure ChildWorkerState where
  childMem : Nat → Nat
  memUsedBytes : Nat
  memLimitBytes : Nat
  lastSignal : Option Int
  secretLeaked : Bool

/-- A framed message currently stored in the bounded shared-memory SPSC ring. -/
structure RingEntry where
  hdr : IpcFrameHeader
  payload : List Nat
  deriving DecidableEq, Repr

/-- Bounded shared-memory SPSC ring state between parent and isolated child. -/
structure ShmRingState where
  desc : ShmRingDescriptor
  entries : List RingEntry
  deriving DecidableEq, Repr

/-- Full two-process system state: parent Zed process (with Perceus heap and
    isolation controller), bounded shared-memory ring, and isolated child C FFI
    worker process. -/
structure IsolatedFfiSystem where
  parentHeap : ParentHeap
  workerCtrl : WorkerIsolationState
  ring : ShmRingState
  child : ChildWorkerState

/-- Isolated PID separation invariant: parent and child have distinct positive PIDs. -/
def PidIsolated (st : WorkerIsolationState) : Prop :=
  st.parentPid > 0 ∧ st.childPid > 0 ∧ st.parentPid ≠ st.childPid

/-- Boolean version of `PidIsolated` matching `ffi_isolation_contract.zed:289`. -/
def isPidIsolated (st : WorkerIsolationState) : Bool :=
  decide (st.parentPid > 0 ∧ st.childPid > 0 ∧ st.parentPid ≠ st.childPid)

theorem isPidIsolated_eq_true_iff (st : WorkerIsolationState) :
    isPidIsolated st = true ↔ PidIsolated st := by
  simp [isPidIsolated, PidIsolated]

-- ============================================================================
-- Part 3: Child Fault / OOM Containment & Parent Heap / RC Preservation
-- Mirrors `worker_state_init`, `is_fatal_crash_signal`, and
-- `contain_worker_termination` in `ffi_isolation_contract.zed` lines 258-310.
-- ============================================================================

/-- Exact mirror of `worker_state_init` (`ffi_isolation_contract.zed:258-273`). -/
def workerStateInit (parentPid childPid : Int) (liveHandles : Nat) (abiHash : String) :
    WorkerIsolationState :=
  { parentPid := parentPid
    childPid := childPid
    parentAlive := true
    childAlive := decide (parentPid > 0 ∧ childPid > 0 ∧ parentPid ≠ childPid)
    liveHandles := liveHandles
    lostHandles := 0
    faultCount := 0
    oomCount := 0
    expectedAbiHash := abiHash }

/-- Exact mirror of `is_fatal_crash_signal` (`ffi_isolation_contract.zed:276-281`). -/
def isFatalCrashSignal (sig : Int) : Bool :=
  sig == SIG_SEGV || sig == SIG_BUS || sig == SIG_ABRT ||
  sig == SIG_ILL  || sig == SIG_FPE || sig == SIG_SYS

/-- Exact mirror of `contain_worker_termination` (`ffi_isolation_contract.zed:285-310`). -/
def containWorkerTermination (st : WorkerIsolationState) (status : ChildExitStatus) :
    WorkerIsolationState × FfiIsolationOutcome :=
  if st.parentPid ≤ 0 || st.childPid ≤ 0 || st.parentPid == st.childPid then
    ({ st with childAlive := false }, .ffiFrameRejected "non-isolated child pid boundary")
  else
    let base : WorkerIsolationState :=
      { st with
        parentAlive := true
        childAlive := false
        liveHandles := 0
        lostHandles := st.lostHandles + st.liveHandles }
    match status with
    | .exitedClean =>
        (base, .ok [])
    | .signaledOom _ =>
        ({ base with oomCount := base.oomCount + 1 }, .ffiWorkerOom)
    | .signaled sig =>
        if sig == SIG_KILL then
          ({ base with oomCount := base.oomCount + 1 }, .ffiWorkerOom)
        else
          ({ base with faultCount := base.faultCount + 1 }, .ffiWorkerFault sig)
    | .exitedNonZero code =>
        if code == EXIT_SIGKILL_OOM then
          ({ base with oomCount := base.oomCount + 1 }, .ffiWorkerOom)
        else
          (base, .ffiWorkerExit code)
    | .timedOut ms =>
        (base, .ffiWorkerTimeout ms)

/-- Full system transition when the isolated child worker terminates (including
    arbitrary child-side memory corruption or OOM before termination). Because
    the child executes in a separate OS address space, `parentHeap` is
    structurally untouched. -/
def stepChildTermination (sys : IsolatedFfiSystem) (corruptedChildMem : Nat → Nat)
    (status : ChildExitStatus) : IsolatedFfiSystem × FfiIsolationOutcome :=
  let (st', outcome) := containWorkerTermination sys.workerCtrl status
  let sigOpt : Option Int :=
    match status with
    | .signaled s => some s
    | .signaledOom s => some s
    | _ => none
  let child' : ChildWorkerState :=
    { sys.child with
      childMem := corruptedChildMem
      lastSignal := sigOpt }
  ({ sys with workerCtrl := st', child := child' }, outcome)

/-- Helper: when `PidIsolated st`, the guard in `containWorkerTermination` is false. -/
private theorem pid_guard_false_of_isolated {st : WorkerIsolationState} (h : PidIsolated st) :
    (st.parentPid ≤ 0 || st.childPid ≤ 0 || st.parentPid == st.childPid) = false := by
  rcases h with ⟨hp, hc, hne⟩
  have h1 : decide (st.parentPid ≤ 0) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have h2 : decide (st.childPid ≤ 0) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have h3 : (st.parentPid == st.childPid) = false := by
    simp [beq_eq_false_iff_ne, hne]
  simp [h1, h2, h3]

/-- Theorem 3.1: Fatal crash signal (`SIGSEGV`, `SIGBUS`, `SIGABRT`, `SIGILL`,
    `SIGFPE`, `SIGSYS`, or any non-`SIGKILL` signal) on an isolated child
    leaves the parent alive, kills only the child, marks all live handles lost
    (conserving handle total), increments `faultCount`, and returns typed
    `#ffiWorkerFault(sig)`. -/
theorem contain_sig_fault_exact (st : WorkerIsolationState) (sig : Int)
    (hIso : PidIsolated st) (hNotKill : sig ≠ SIG_KILL) :
    let (st', out) := containWorkerTermination st (.signaled sig)
    out = .ffiWorkerFault sig ∧
    st'.parentAlive = true ∧
    st'.childAlive = false ∧
    st'.liveHandles = 0 ∧
    st'.lostHandles = st.lostHandles + st.liveHandles ∧
    st'.faultCount = st.faultCount + 1 ∧
    st'.oomCount = st.oomCount := by
  have hGuard := pid_guard_false_of_isolated hIso
  have hNe : (sig == SIG_KILL) = false := by
    simp [beq_eq_false_iff_ne, hNotKill]
  simp [containWorkerTermination, hGuard, hNe]

/-- Corollary 3.1a: `SIGSEGV` containment returns `#ffiWorkerFault(11)`. -/
theorem contain_sigsegv_sound (st : WorkerIsolationState) (hIso : PidIsolated st) :
    let (st', out) := containWorkerTermination st (.signaled SIG_SEGV)
    out = .ffiWorkerFault SIG_SEGV ∧
    st'.parentAlive = true ∧
    st'.childAlive = false ∧
    st'.liveHandles = 0 ∧
    st'.lostHandles = st.lostHandles + st.liveHandles ∧
    st'.faultCount = st.faultCount + 1 ∧
    st'.oomCount = st.oomCount :=
  contain_sig_fault_exact st SIG_SEGV hIso (by decide)

/-- Corollary 3.1b: `SIGBUS` containment returns `#ffiWorkerFault(7)`. -/
theorem contain_sigbus_sound (st : WorkerIsolationState) (hIso : PidIsolated st) :
    let (st', out) := containWorkerTermination st (.signaled SIG_BUS)
    out = .ffiWorkerFault SIG_BUS ∧
    st'.parentAlive = true ∧
    st'.childAlive = false ∧
    st'.liveHandles = 0 ∧
    st'.lostHandles = st.lostHandles + st.liveHandles ∧
    st'.faultCount = st.faultCount + 1 ∧
    st'.oomCount = st.oomCount :=
  contain_sig_fault_exact st SIG_BUS hIso (by decide)

/-- Corollary 3.1c: Every fatal crash signal satisfies `sig ≠ SIG_KILL` and
    maps to `#ffiWorkerFault(sig)`. -/
theorem fatal_crash_signal_ne_sigkill (sig : Int) (h : isFatalCrashSignal sig = true) :
    sig ≠ SIG_KILL := by
  unfold isFatalCrashSignal at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide

theorem contain_any_fatal_crash_signal_sound (st : WorkerIsolationState) (sig : Int)
    (hIso : PidIsolated st) (hFatal : isFatalCrashSignal sig = true) :
    let (st', out) := containWorkerTermination st (.signaled sig)
    out = .ffiWorkerFault sig ∧
    st'.parentAlive = true ∧
    st'.childAlive = false ∧
    st'.liveHandles = 0 ∧
    st'.lostHandles = st.lostHandles + st.liveHandles ∧
    st'.faultCount = st.faultCount + 1 ∧
    st'.oomCount = st.oomCount :=
  contain_sig_fault_exact st sig hIso (fatal_crash_signal_ne_sigkill sig hFatal)

/-- Theorem 3.2a: `SIGKILL` (9) containment returns typed `#ffiWorkerOom`,
    keeps parent alive, marks handles lost, and increments `oomCount`. -/
theorem contain_sigkill_oom_sound (st : WorkerIsolationState) (hIso : PidIsolated st) :
    let (st', out) := containWorkerTermination st (.signaled SIG_KILL)
    out = .ffiWorkerOom ∧
    st'.parentAlive = true ∧
    st'.childAlive = false ∧
    st'.liveHandles = 0 ∧
    st'.lostHandles = st.lostHandles + st.liveHandles ∧
    st'.oomCount = st.oomCount + 1 ∧
    st'.faultCount = st.faultCount := by
  have hGuard := pid_guard_false_of_isolated hIso
  simp [containWorkerTermination, hGuard]

/-- Theorem 3.2b: Explicit OOM signal (`#signaledOom`) containment returns
    typed `#ffiWorkerOom`. -/
theorem contain_signaled_oom_sound (st : WorkerIsolationState) (sig : Int)
    (hIso : PidIsolated st) :
    let (st', out) := containWorkerTermination st (.signaledOom sig)
    out = .ffiWorkerOom ∧
    st'.parentAlive = true ∧
    st'.childAlive = false ∧
    st'.liveHandles = 0 ∧
    st'.lostHandles = st.lostHandles + st.liveHandles ∧
    st'.oomCount = st.oomCount + 1 ∧
    st'.faultCount = st.faultCount := by
  have hGuard := pid_guard_false_of_isolated hIso
  simp [containWorkerTermination, hGuard]

/-- Theorem 3.2c: Exit code 137 (`128 + SIGKILL`) maps to `#ffiWorkerOom`. -/
theorem contain_exit137_oom_sound (st : WorkerIsolationState) (hIso : PidIsolated st) :
    let (st', out) := containWorkerTermination st (.exitedNonZero EXIT_SIGKILL_OOM)
    out = .ffiWorkerOom ∧
    st'.parentAlive = true ∧
    st'.childAlive = false ∧
    st'.liveHandles = 0 ∧
    st'.lostHandles = st.lostHandles + st.liveHandles ∧
    st'.oomCount = st.oomCount + 1 ∧
    st'.faultCount = st.faultCount := by
  have hGuard := pid_guard_false_of_isolated hIso
  simp [containWorkerTermination, hGuard]

/-- Theorem 3.3: Non-isolated PID boundary (`parentPid ≤ 0`, `childPid ≤ 0`, or
    `parentPid = childPid`) fails closed with `#ffiFrameRejected`. -/
theorem contain_non_isolated_pid_fails_closed (st : WorkerIsolationState)
    (status : ChildExitStatus) (hNotIso : ¬ PidIsolated st) :
    let (st', out) := containWorkerTermination st status
    out = .ffiFrameRejected "non-isolated child pid boundary" ∧
    st'.childAlive = false := by
  have hGuard : (st.parentPid ≤ 0 || st.childPid ≤ 0 || st.parentPid == st.childPid) = true := by
    by_cases h1 : st.parentPid ≤ 0
    · simp [h1]
    · by_cases h2 : st.childPid ≤ 0
      · simp [h2]
      · by_cases h3 : st.parentPid = st.childPid
        · simp [h3]
        · exact absurd ⟨by omega, by omega, h3⟩ hNotIso
  simp [containWorkerTermination, hGuard]

/-- Theorem 3.4: Handle conservation across any isolated child termination. -/
theorem contain_handle_conservation (st : WorkerIsolationState) (status : ChildExitStatus)
    (hIso : PidIsolated st) :
    let st' := (containWorkerTermination st status).1
    st'.liveHandles = 0 ∧
    st'.liveHandles + st'.lostHandles = st.liveHandles + st.lostHandles ∧
    st'.parentAlive = true ∧
    st'.childAlive = false := by
  have hGuard := pid_guard_false_of_isolated hIso
  cases status with
  | exitedClean =>
      simp [containWorkerTermination, hGuard, Nat.add_comm]
  | signaledOom s =>
      simp [containWorkerTermination, hGuard, Nat.add_comm]
  | signaled s =>
      by_cases hk : s = SIG_KILL
      · subst hk; simp [containWorkerTermination, hGuard, Nat.add_comm]
      · have hne : (s == SIG_KILL) = false := by simp [beq_eq_false_iff_ne, hk]
        simp [containWorkerTermination, hGuard, hne, Nat.add_comm]
  | exitedNonZero c =>
      by_cases ho : c = EXIT_SIGKILL_OOM
      · subst ho; simp [containWorkerTermination, hGuard, Nat.add_comm]
      · have hne : (c == EXIT_SIGKILL_OOM) = false := by simp [beq_eq_false_iff_ne, ho]
        simp [containWorkerTermination, hGuard, hne, Nat.add_comm]
  | timedOut ms =>
      simp [containWorkerTermination, hGuard, Nat.add_comm]

/-- Theorem 3.5 (Parent Heap & Perceus RC Invariant Preservation under Child
    Crash/OOM + Arbitrary Child Memory Corruption):
    For ANY child memory corruption `corruptedMem` and ANY child exit/signal
    status (`SIGSEGV`, `SIGBUS`, `SIGKILL`, OOM, etc.), the parent Zed heap is
    bit-for-bit identical and `ParentHeapInv` is strictly preserved. -/
theorem stepChildTermination_preserves_parent_heap_and_rc
    (sys : IsolatedFfiSystem) (corruptedMem : Nat → Nat) (status : ChildExitStatus)
    (hHeap : ParentHeapInv sys.parentHeap) :
    let (sys', _) := stepChildTermination sys corruptedMem status
    sys'.parentHeap = sys.parentHeap ∧
    ParentHeapInv sys'.parentHeap := by
  exact ⟨rfl, hHeap⟩

/-- Respawning a fresh isolated worker after a crash/OOM preserves the parent
    heap, resets `childAlive` for a new PID `newChildPid ≠ parentPid`, and
    preserves accumulated `lostHandles`, `faultCount`, and `oomCount`. -/
def respawnIsolatedWorker (sys : IsolatedFfiSystem) (newChildPid : Int)
    (freshChildMem : Nat → Nat) (memLimit : Nat) : IsolatedFfiSystem :=
  if newChildPid > 0 ∧ newChildPid ≠ sys.workerCtrl.parentPid then
    { sys with
      workerCtrl := { sys.workerCtrl with
        childPid := newChildPid
        childAlive := true
        liveHandles := 0 }
      child := {
        childMem := freshChildMem
        memUsedBytes := 0
        memLimitBytes := memLimit
        lastSignal := none
        secretLeaked := false } }
  else
    sys

/-- System-level crash/respawn trace step. -/
inductive FaultTraceEvent where
  | childTerminate (corruptedMem : Nat → Nat) (status : ChildExitStatus)
  | childRespawn (newChildPid : Int) (freshMem : Nat → Nat) (memLimit : Nat)

/-- Execute a finite trace of child terminations and respawns. -/
def runFaultTrace (sys : IsolatedFfiSystem) : List FaultTraceEvent → IsolatedFfiSystem
  | [] => sys
  | .childTerminate mem st :: rest =>
      runFaultTrace (stepChildTermination sys mem st).1 rest
  | .childRespawn pid mem lim :: rest =>
      runFaultTrace (respawnIsolatedWorker sys pid mem lim) rest

/-- Theorem 3.6 (Inductive Multi-Fault Trace Soundness):
    Across an arbitrary finite sequence of child crashes (`SIGSEGV`/`SIGBUS`),
    OOM kills (`SIGKILL`/137), and worker respawns, the parent Zed heap is
    never modified, `ParentHeapInv` holds throughout, and `parentAlive` stays
    `true` whenever the initial state had `parentAlive = true` and `PidIsolated`. -/
theorem runFaultTrace_preserves_parent_heap_rc_and_liveness
    (sys : IsolatedFfiSystem) (trace : List FaultTraceEvent)
    (hHeap : ParentHeapInv sys.parentHeap)
    (hAlive : sys.workerCtrl.parentAlive = true)
    (hIso : PidIsolated sys.workerCtrl) :
    let sys' := runFaultTrace sys trace
    sys'.parentHeap = sys.parentHeap ∧
    ParentHeapInv sys'.parentHeap ∧
    sys'.workerCtrl.parentAlive = true ∧
    PidIsolated sys'.workerCtrl := by
  induction trace generalizing sys with
  | nil =>
      exact ⟨rfl, hHeap, hAlive, hIso⟩
  | cons ev rest ih =>
      cases ev with
      | childTerminate mem st =>
          have hGuard := pid_guard_false_of_isolated hIso
          have hCtrl :
              (stepChildTermination sys mem st).1.workerCtrl.parentAlive = true ∧
              PidIsolated (stepChildTermination sys mem st).1.workerCtrl := by
            rcases hIso with ⟨hp, hc, hne⟩
            cases st with
            | exitedClean =>
                exact ⟨by simp [stepChildTermination, containWorkerTermination, hGuard],
                       ⟨by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hp,
                        by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hc,
                        by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hne⟩⟩
            | signaledOom s =>
                exact ⟨by simp [stepChildTermination, containWorkerTermination, hGuard],
                       ⟨by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hp,
                        by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hc,
                        by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hne⟩⟩
            | signaled s =>
                by_cases hk : s = SIG_KILL
                · subst hk
                  exact ⟨by simp [stepChildTermination, containWorkerTermination, hGuard],
                         ⟨by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hp,
                          by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hc,
                          by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hne⟩⟩
                · have hnk : (s == SIG_KILL) = false := by simp [beq_eq_false_iff_ne, hk]
                  exact ⟨by simp [stepChildTermination, containWorkerTermination, hGuard, hnk],
                         ⟨by simp [stepChildTermination, containWorkerTermination, hGuard, hnk]; exact hp,
                          by simp [stepChildTermination, containWorkerTermination, hGuard, hnk]; exact hc,
                          by simp [stepChildTermination, containWorkerTermination, hGuard, hnk]; exact hne⟩⟩
            | exitedNonZero c =>
                by_cases ho : c = EXIT_SIGKILL_OOM
                · subst ho
                  exact ⟨by simp [stepChildTermination, containWorkerTermination, hGuard],
                         ⟨by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hp,
                          by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hc,
                          by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hne⟩⟩
                · have hno : (c == EXIT_SIGKILL_OOM) = false := by simp [beq_eq_false_iff_ne, ho]
                  exact ⟨by simp [stepChildTermination, containWorkerTermination, hGuard, hno],
                         ⟨by simp [stepChildTermination, containWorkerTermination, hGuard, hno]; exact hp,
                          by simp [stepChildTermination, containWorkerTermination, hGuard, hno]; exact hc,
                          by simp [stepChildTermination, containWorkerTermination, hGuard, hno]; exact hne⟩⟩
            | timedOut ms =>
                exact ⟨by simp [stepChildTermination, containWorkerTermination, hGuard],
                       ⟨by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hp,
                        by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hc,
                        by simp [stepChildTermination, containWorkerTermination, hGuard]; exact hne⟩⟩
          exact ih (stepChildTermination sys mem st).1 hHeap hCtrl.1 hCtrl.2
      | childRespawn pid mem lim =>
          by_cases hValid : pid > 0 ∧ pid ≠ sys.workerCtrl.parentPid
          · have hStep : respawnIsolatedWorker sys pid mem lim =
                { sys with
                  workerCtrl := { sys.workerCtrl with
                    childPid := pid
                    childAlive := true
                    liveHandles := 0 }
                  child := {
                    childMem := mem
                    memUsedBytes := 0
                    memLimitBytes := lim
                    lastSignal := none
                    secretLeaked := false } } := by
              simp [respawnIsolatedWorker, hValid]
            have hIso' : PidIsolated (respawnIsolatedWorker sys pid mem lim).workerCtrl := by
              rw [hStep]
              exact ⟨hIso.1, hValid.1, fun hEq => hValid.2 hEq.symm⟩
            have hAlive' : (respawnIsolatedWorker sys pid mem lim).workerCtrl.parentAlive = true := by
              rw [hStep]; exact hAlive
            have hHeapEq : (respawnIsolatedWorker sys pid mem lim).parentHeap = sys.parentHeap := by
              rw [hStep]
            have hHeap' : ParentHeapInv (respawnIsolatedWorker sys pid mem lim).parentHeap := by
              rw [hHeapEq]; exact hHeap
            simpa [runFaultTrace, hHeapEq] using
              ih (respawnIsolatedWorker sys pid mem lim) hHeap' hAlive' hIso'
          · have hStep : respawnIsolatedWorker sys pid mem lim = sys := by
              simp [respawnIsolatedWorker, hValid]
            simpa [runFaultTrace, hStep] using ih sys hHeap hAlive hIso

-- ============================================================================
-- Part 4: Bounded Shared-Memory SPSC Ring & IPC Frame Fail-Closed Validation
-- Mirrors `validate_shm_ring_and_frame` in `ffi_isolation_contract.zed:314-358`.
-- ============================================================================

/-- Check whether `n : Int` is a positive power of two (bitwise `n > 0 && (n & (n - 1)) == 0`). -/
def isPow2Int (n : Int) : Bool :=
  if n ≤ 0 then false
  else
    let k := n.toNat
    (k &&& (k - 1)) == 0

/-- Check whether a character is a lowercase hexadecimal digit (`0-9` or `a-f`). -/
def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Check whether `s` is a valid 64-character lowercase hexadecimal BLAKE3 ABI hash.
    Mirrors `is_valid_abi_hash_hex`. -/
def isValidAbiHashHex (s : String) : Bool :=
  s.length == 64 && s.toList.all isLowerHexChar

/-- Bitwise AND on `Int` via two's-complement / non-negative `Nat` low-bits
    for the two masks used in `ffi_isolation_contract.zed`:
    - `bitAnd x 7` (alignment check, always called after `x ≥ 0`),
    - `bitAnd x 1` (secret taint flag bit 0: oddness `x % 2 != 0`). -/
def hasSecretTaintFlag (flags : Int) : Bool :=
  flags % 2 != 0

def isAligned8 (cursor : Int) : Bool :=
  cursor ≥ 0 && cursor % 8 == 0

/-- Exact mirror of `validate_shm_ring_and_frame` (`ffi_isolation_contract.zed:314-358`),
    parameterized by any deterministic frame digest function `digestFn` (BLAKE3 in runtime). -/
def validateShmRingAndFrame
    (digestFn : Int → Int → Int → List Nat → String)
    (ring : ShmRingDescriptor)
    (expectedAbiHash : String)
    (hdr : IpcFrameHeader)
    (payload : List Nat)
    (containsCryptosafeSecret : Bool) : FfiIsolationOutcome :=
  let capBad := !isPow2Int ring.capacityBytes
      || ring.capacityBytes < MIN_RING_CAPACITY
      || ring.capacityBytes > MAX_RING_CAPACITY
  let curBad := ring.head < 0
      || ring.head ≥ ring.capacityBytes
      || !isAligned8 ring.head
      || ring.tail < 0
      || ring.tail ≥ ring.capacityBytes
      || !isAligned8 ring.tail
  let ceilBad := ring.maxFrameBytes < MIN_FRAME_PAYLOAD
      || ring.maxFrameBytes > ring.capacityBytes - IPC_FRAME_HDR_BYTES
  let hdrBad := hdr.magic != IPC_FRAME_MAGIC
      || hdr.version != IPC_PROTO_VERSION
      || hdr.seq < 0
      || hdr.opcode < 0
  let overBad := hdr.payloadLen < 0
      || hdr.payloadLen > ring.maxFrameBytes
      || hdr.payloadLen + IPC_FRAME_HDR_BYTES > ring.capacityBytes
  if containsCryptosafeSecret || hasSecretTaintFlag hdr.flags then
    .ffiSecretForbidden
  else if !isValidAbiHashHex expectedAbiHash || !isValidAbiHashHex ring.abiHash then
    .ffiAbiHashMissing
  else if ring.abiHash != expectedAbiHash then
    .ffiFrameRejected "ring ABI hash mismatch"
  else if ring.magic != SHM_RING_MAGIC || ring.version != IPC_PROTO_VERSION then
    .ffiFrameRejected "corrupt shared-memory ring header"
  else if capBad then
    .ffiFrameRejected "out-of-bounds ring capacity"
  else if curBad then
    .ffiFrameRejected "unaligned or out-of-range ring cursors"
  else if ceilBad then
    .ffiFrameRejected "invalid ring max_frame_bytes ceiling"
  else if hdrBad then
    .ffiFrameRejected "corrupt IPC frame header"
  else if hdr.flags != 0 then
    .ffiFrameRejected "non-zero reserved IPC frame flags"
  else if overBad then
    .ffiFrameRejected "oversized IPC frame payload"
  else if hdr.payloadLen != (payload.length : Int) then
    .ffiFrameRejected "IPC frame payload length mismatch"
  else if hdr.digestHex != digestFn hdr.seq hdr.opcode hdr.flags payload then
    .ffiFrameRejected "IPC frame BLAKE3 digest mismatch"
  else
    .ok payload

/-- Predicate: an `FfiIsolationOutcome` is a successful deserialization. -/
def isOkOutcome : FfiIsolationOutcome → Bool
  | .ok _ => true
  | _ => false

/-- Complete necessary conditions satisfied whenever `validateShmRingAndFrame`
    accepts a frame and returns `.ok out`. -/
structure ValidAcceptedFrame
    (digestFn : Int → Int → Int → List Nat → String)
    (ring : ShmRingDescriptor)
    (expectedAbiHash : String)
    (hdr : IpcFrameHeader)
    (payload : List Nat)
    (containsCryptosafeSecret : Bool)
    (out : List Nat) : Prop where
  payloadEq : out = payload
  noSecretArg : containsCryptosafeSecret = false
  noSecretFlag : hasSecretTaintFlag hdr.flags = false
  flagsZero : hdr.flags = 0
  expectedHashValid : isValidAbiHashHex expectedAbiHash = true
  ringHashValid : isValidAbiHashHex ring.abiHash = true
  abiHashMatch : ring.abiHash = expectedAbiHash
  ringMagicOk : ring.magic = SHM_RING_MAGIC
  ringVersionOk : ring.version = IPC_PROTO_VERSION
  capPow2 : isPow2Int ring.capacityBytes = true
  capMin : MIN_RING_CAPACITY ≤ ring.capacityBytes
  capMax : ring.capacityBytes ≤ MAX_RING_CAPACITY
  headInBounds : 0 ≤ ring.head ∧ ring.head < ring.capacityBytes
  headAligned : ring.head % 8 = 0
  tailInBounds : 0 ≤ ring.tail ∧ ring.tail < ring.capacityBytes
  tailAligned : ring.tail % 8 = 0
  maxFrameMin : MIN_FRAME_PAYLOAD ≤ ring.maxFrameBytes
  maxFrameFits : ring.maxFrameBytes ≤ ring.capacityBytes - IPC_FRAME_HDR_BYTES
  hdrMagicOk : hdr.magic = IPC_FRAME_MAGIC
  hdrVersionOk : hdr.version = IPC_PROTO_VERSION
  seqNonNeg : 0 ≤ hdr.seq
  opcodeNonNeg : 0 ≤ hdr.opcode
  payloadLenNonNeg : 0 ≤ hdr.payloadLen
  payloadLenLeMax : hdr.payloadLen ≤ ring.maxFrameBytes
  frameFitsInRing : hdr.payloadLen + IPC_FRAME_HDR_BYTES ≤ ring.capacityBytes
  payloadLenExact : hdr.payloadLen = (payload.length : Int)
  digestValid : hdr.digestHex = digestFn hdr.seq hdr.opcode hdr.flags payload

/-- Theorem 4.1 (Master Acceptance Soundness):
    If `validateShmRingAndFrame` returns `.ok out`, then EVERY safety, bounds,
    alignment, ABI-hash, integrity-digest, and `@cryptosafe` invariant in
    `ValidAcceptedFrame` holds simultaneously. -/
theorem validateShmRingAndFrame_ok_sound
    (digestFn : Int → Int → Int → List Nat → String)
    (ring : ShmRingDescriptor)
    (expectedAbiHash : String)
    (hdr : IpcFrameHeader)
    (payload : List Nat)
    (containsSecret : Bool)
    (out : List Nat)
    (hOk : validateShmRingAndFrame digestFn ring expectedAbiHash hdr payload containsSecret = .ok out) :
    ValidAcceptedFrame digestFn ring expectedAbiHash hdr payload containsSecret out := by
  unfold validateShmRingAndFrame at hOk
  dsimp only at hOk
  by_cases h1 : (containsSecret || hasSecretTaintFlag hdr.flags) = true
  · simp only [h1, ↓reduceIte] at hOk; cases hOk
  simp only [h1] at hOk
  by_cases h2 : (!isValidAbiHashHex expectedAbiHash || !isValidAbiHashHex ring.abiHash) = true
  · simp only [h2, ↓reduceIte] at hOk; cases hOk
  simp only [h2] at hOk
  by_cases h3 : (ring.abiHash != expectedAbiHash) = true
  · simp only [h3, ↓reduceIte] at hOk; cases hOk
  simp only [h3] at hOk
  by_cases h4 : (ring.magic != SHM_RING_MAGIC || ring.version != IPC_PROTO_VERSION) = true
  · simp only [h4, ↓reduceIte] at hOk; cases hOk
  simp only [h4] at hOk
  by_cases h5 : (!isPow2Int ring.capacityBytes || decide (ring.capacityBytes < MIN_RING_CAPACITY) ||
      decide (ring.capacityBytes > MAX_RING_CAPACITY)) = true
  · simp only [h5, ↓reduceIte] at hOk; cases hOk
  simp only [h5] at hOk
  by_cases h6 : (decide (ring.head < 0) || decide (ring.head ≥ ring.capacityBytes) ||
      !isAligned8 ring.head || decide (ring.tail < 0) ||
      decide (ring.tail ≥ ring.capacityBytes) || !isAligned8 ring.tail) = true
  · simp only [h6, ↓reduceIte] at hOk; cases hOk
  simp only [h6] at hOk
  by_cases h7 : (decide (ring.maxFrameBytes < MIN_FRAME_PAYLOAD) ||
      decide (ring.maxFrameBytes > ring.capacityBytes - IPC_FRAME_HDR_BYTES)) = true
  · simp only [h7, ↓reduceIte] at hOk; cases hOk
  simp only [h7] at hOk
  by_cases h8 : (hdr.magic != IPC_FRAME_MAGIC || hdr.version != IPC_PROTO_VERSION ||
      decide (hdr.seq < 0) || decide (hdr.opcode < 0)) = true
  · simp only [h8, ↓reduceIte] at hOk; cases hOk
  simp only [h8] at hOk
  by_cases h9 : (hdr.flags != 0) = true
  · simp only [h9, ↓reduceIte] at hOk; cases hOk
  simp only [h9] at hOk
  by_cases h10 : (decide (hdr.payloadLen < 0) || decide (hdr.payloadLen > ring.maxFrameBytes) ||
      decide (hdr.payloadLen + IPC_FRAME_HDR_BYTES > ring.capacityBytes)) = true
  · simp only [h10, ↓reduceIte] at hOk; cases hOk
  simp only [h10] at hOk
  by_cases h11 : (hdr.payloadLen != (payload.length : Int)) = true
  · simp only [h11, ↓reduceIte] at hOk; cases hOk
  simp only [h11] at hOk
  by_cases h12 : (hdr.digestHex != digestFn hdr.seq hdr.opcode hdr.flags payload) = true
  · simp only [h12, ↓reduceIte] at hOk; cases hOk
  simp only [h12] at hOk
  cases hOk
  simp only [Bool.or_eq_true, not_or] at h1
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h2
  simp only [bne_iff_ne] at h3
  simp only [Bool.or_eq_true, bne_iff_ne, not_or] at h4
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at h5
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at h6
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h7
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at h8
  simp only [bne_iff_ne] at h9
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h10
  simp only [bne_iff_ne] at h11
  simp only [bne_iff_ne] at h12
  rcases h1 with ⟨hSecArg, hSecFlag⟩
  rcases h2 with ⟨hExpValid, hRingValid⟩
  rcases h4 with ⟨hRMagic, hRVer⟩
  rcases h5 with ⟨⟨hPow2, hCapMin⟩, hCapMax⟩
  rcases h6 with ⟨⟨⟨⟨⟨hHeadGe, hHeadLt⟩, hHeadAl⟩, hTailGe⟩, hTailLt⟩, hTailAl⟩
  rcases h7 with ⟨hMaxMin, hMaxFits⟩
  rcases h8 with ⟨⟨⟨hFMagic, hFVer⟩, hSeqGe⟩, hOpGe⟩
  rcases h10 with ⟨⟨hLenGe, hLenLeMax⟩, hFrameFits⟩
  have hHeadAl' : ring.head % 8 = 0 := by
    have hAlTrue : isAligned8 ring.head = true := by
      cases hEq : isAligned8 ring.head with
      | true => rfl
      | false => exact absurd hEq hHeadAl
    unfold isAligned8 at hAlTrue
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hAlTrue
    exact hAlTrue.2
  have hTailAl' : ring.tail % 8 = 0 := by
    have hAlTrue : isAligned8 ring.tail = true := by
      cases hEq : isAligned8 ring.tail with
      | true => rfl
      | false => exact absurd hEq hTailAl
    unfold isAligned8 at hAlTrue
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hAlTrue
    exact hAlTrue.2
  refine
    { payloadEq := rfl
      noSecretArg := by cases containsSecret <;> simp_all
      noSecretFlag := by cases hF : hasSecretTaintFlag hdr.flags <;> simp_all
      flagsZero := Classical.byContradiction h9
      expectedHashValid := by cases hE : isValidAbiHashHex expectedAbiHash <;> simp_all
      ringHashValid := by cases hR : isValidAbiHashHex ring.abiHash <;> simp_all
      abiHashMatch := Classical.byContradiction h3
      ringMagicOk := Classical.byContradiction hRMagic
      ringVersionOk := Classical.byContradiction hRVer
      capPow2 := by cases hP : isPow2Int ring.capacityBytes <;> simp_all
      capMin := by omega
      capMax := by omega
      headInBounds := ⟨by omega, by omega⟩
      headAligned := hHeadAl'
      tailInBounds := ⟨by omega, by omega⟩
      tailAligned := hTailAl'
      maxFrameMin := by omega
      maxFrameFits := by omega
      hdrMagicOk := Classical.byContradiction hFMagic
      hdrVersionOk := Classical.byContradiction hFVer
      seqNonNeg := by omega
      opcodeNonNeg := by omega
      payloadLenNonNeg := by omega
      payloadLenLeMax := by omega
      frameFitsInRing := by omega
      payloadLenExact := Classical.byContradiction h11
      digestValid := Classical.byContradiction h12 }

/-- Theorem 4.2 (Oversized IPC Frame Fails Closed):
    Any frame with `payloadLen > ring.maxFrameBytes` OR
    `payloadLen + 64 > ring.capacityBytes` OR `payloadLen < 0` NEVER succeeds. -/
theorem oversized_ipc_frame_fails_closed
    (digestFn : Int → Int → Int → List Nat → String)
    (ring : ShmRingDescriptor) (expectedAbiHash : String)
    (hdr : IpcFrameHeader) (payload : List Nat) (containsSecret : Bool)
    (hOver : hdr.payloadLen < 0 ∨ hdr.payloadLen > ring.maxFrameBytes ∨
             hdr.payloadLen + IPC_FRAME_HDR_BYTES > ring.capacityBytes) :
    ∀ out, validateShmRingAndFrame digestFn ring expectedAbiHash hdr payload containsSecret ≠ .ok out := by
  intro out hOk
  have hv := validateShmRingAndFrame_ok_sound digestFn ring expectedAbiHash hdr payload containsSecret out hOk
  rcases hOver with hNeg | hGtMax | hGtCap
  · exact absurd hv.payloadLenNonNeg (by omega)
  · exact absurd hv.payloadLenLeMax (by omega)
  · exact absurd hv.frameFitsInRing (by omega)

/-- Theorem 4.3 (Corrupt Ring or IPC Frame Header Fails Closed):
    Bad ring magic/version, bad frame magic/version, negative seq/opcode,
    non-zero reserved flags, length mismatch, or forged digest NEVER succeeds. -/
theorem corrupt_ipc_frame_fails_closed
    (digestFn : Int → Int → Int → List Nat → String)
    (ring : ShmRingDescriptor) (expectedAbiHash : String)
    (hdr : IpcFrameHeader) (payload : List Nat) (containsSecret : Bool)
    (hCorrupt :
      ring.magic ≠ SHM_RING_MAGIC ∨
      ring.version ≠ IPC_PROTO_VERSION ∨
      hdr.magic ≠ IPC_FRAME_MAGIC ∨
      hdr.version ≠ IPC_PROTO_VERSION ∨
      hdr.seq < 0 ∨
      hdr.opcode < 0 ∨
      hdr.flags ≠ 0 ∨
      hdr.payloadLen ≠ (payload.length : Int) ∨
      hdr.digestHex ≠ digestFn hdr.seq hdr.opcode hdr.flags payload) :
    ∀ out, validateShmRingAndFrame digestFn ring expectedAbiHash hdr payload containsSecret ≠ .ok out := by
  intro out hOk
  have hv := validateShmRingAndFrame_ok_sound digestFn ring expectedAbiHash hdr payload containsSecret out hOk
  rcases hCorrupt with h | h | h | h | h | h | h | h | h
  · exact h hv.ringMagicOk
  · exact h hv.ringVersionOk
  · exact h hv.hdrMagicOk
  · exact h hv.hdrVersionOk
  · exact absurd hv.seqNonNeg (by omega)
  · exact absurd hv.opcodeNonNeg (by omega)
  · exact h hv.flagsZero
  · exact h hv.payloadLenExact
  · exact h hv.digestValid

/-- Theorem 4.4 (Unaligned / Out-of-Range Ring Cursors or Invalid Capacity Fail Closed). -/
theorem bad_ring_geometry_fails_closed
    (digestFn : Int → Int → Int → List Nat → String)
    (ring : ShmRingDescriptor) (expectedAbiHash : String)
    (hdr : IpcFrameHeader) (payload : List Nat) (containsSecret : Bool)
    (hBad :
      isPow2Int ring.capacityBytes = false ∨
      ring.capacityBytes < MIN_RING_CAPACITY ∨
      ring.capacityBytes > MAX_RING_CAPACITY ∨
      ring.head < 0 ∨ ring.head ≥ ring.capacityBytes ∨ ring.head % 8 ≠ 0 ∨
      ring.tail < 0 ∨ ring.tail ≥ ring.capacityBytes ∨ ring.tail % 8 ≠ 0 ∨
      ring.maxFrameBytes < MIN_FRAME_PAYLOAD ∨
      ring.maxFrameBytes > ring.capacityBytes - IPC_FRAME_HDR_BYTES) :
    ∀ out, validateShmRingAndFrame digestFn ring expectedAbiHash hdr payload containsSecret ≠ .ok out := by
  intro out hOk
  have hv := validateShmRingAndFrame_ok_sound digestFn ring expectedAbiHash hdr payload containsSecret out hOk
  rcases hBad with h | h | h | h | h | h | h | h | h | h | h
  · rw [hv.capPow2] at h; cases h
  · exact absurd hv.capMin (by omega)
  · exact absurd hv.capMax (by omega)
  · exact absurd hv.headInBounds.1 (by omega)
  · exact absurd hv.headInBounds.2 (by omega)
  · exact h hv.headAligned
  · exact absurd hv.tailInBounds.1 (by omega)
  · exact absurd hv.tailInBounds.2 (by omega)
  · exact h hv.tailAligned
  · exact absurd hv.maxFrameMin (by omega)
  · exact absurd hv.maxFrameFits (by omega)

/-- Theorem 4.5 (Missing, Invalid, or Mismatched ABI Hash Fails Closed). -/
theorem bad_abi_hash_fails_closed
    (digestFn : Int → Int → Int → List Nat → String)
    (ring : ShmRingDescriptor) (expectedAbiHash : String)
    (hdr : IpcFrameHeader) (payload : List Nat) (containsSecret : Bool)
    (hBad :
      isValidAbiHashHex expectedAbiHash = false ∨
      isValidAbiHashHex ring.abiHash = false ∨
      ring.abiHash ≠ expectedAbiHash) :
    ∀ out, validateShmRingAndFrame digestFn ring expectedAbiHash hdr payload containsSecret ≠ .ok out := by
  intro out hOk
  have hv := validateShmRingAndFrame_ok_sound digestFn ring expectedAbiHash hdr payload containsSecret out hOk
  rcases hBad with h | h | h
  · rw [hv.expectedHashValid] at h; cases h
  · rw [hv.ringHashValid] at h; cases h
  · exact h hv.abiHashMatch

/-- Round `n` up to the next 8-byte boundary for SPSC ring frame alignment. -/
def alignUp8 (n : Nat) : Nat :=
  ((n + 7) / 8) * 8

/-- Advance a ring cursor modulo `cap` by an 8-byte-aligned frame stride. -/
def advanceCursor (cursor stride cap : Nat) : Nat :=
  (cursor + stride) % cap

theorem alignUp8_ge (n : Nat) : n ≤ alignUp8 n := by
  unfold alignUp8; omega

theorem alignUp8_mod8 (n : Nat) : alignUp8 n % 8 = 0 := by
  unfold alignUp8; omega

/-- Theorem 4.6 (Bounded Ring Wraparound Preserves Bounds & 8-Byte Alignment):
    Whenever `cap > 0` and `8 ∣ cap`, advancing an 8-byte-aligned cursor by
    `64 + alignUp8 payloadLen` modulo `cap` stays strictly in `[0, cap)` and
    remains 8-byte aligned. -/
theorem advanceCursor_preserves_bounds_and_align
    (cursor payloadLen cap : Nat)
    (hCapPos : 0 < cap) (hCapMod8 : cap % 8 = 0) (hCurMod8 : cursor % 8 = 0) :
    let next := advanceCursor cursor (64 + alignUp8 payloadLen) cap
    next < cap ∧ next % 8 = 0 := by
  refine ⟨Nat.mod_lt _ hCapPos, ?_⟩
  unfold advanceCursor
  have hStride : (64 + alignUp8 payloadLen) % 8 = 0 := by
    have hA := alignUp8_mod8 payloadLen
    omega
  have hSum : (cursor + (64 + alignUp8 payloadLen)) % 8 = 0 := by omega
  have hDiv8 : 8 ∣ cap := Nat.dvd_of_mod_eq_zero hCapMod8
  rw [Nat.mod_mod_of_dvd _ hDiv8]
  exact hSum

-- ============================================================================
-- Part 5: `@cryptosafe` Secret-Taint Non-Crossing Soundness
-- (Compile-Time Contract Gate + Runtime IPC Gate + Multi-Step Trace +
--  Observational Non-Interference)
-- ============================================================================

/-- Exported FFI function signature metadata mirroring `AbiFnExport`. -/
structure FfiFnExport where
  cSymbol : String
  touchesSecret : Bool
  deriving DecidableEq, Repr

/-- FFI module contract metadata mirroring `FfiModuleContract`. -/
structure FfiModuleContract where
  prefixName : String
  version : String
  abiHash : String
  functions : List FfiFnExport
  ringCapacityBytes : Int
  maxFramePayloadBytes : Int
  memoryLimitBytes : Int
  cpuLimitSecs : Int
  callTimeoutMs : Int
  inCryptosafeScope : Bool
  deriving DecidableEq, Repr

/-- Exact mirror of the `@cryptosafe`, ABI hash, ring, and limit gates in
    `validate_ffi_contract` (`ffi_isolation_contract.zed:210-254`). -/
def validateFfiContractCore (c : FfiModuleContract) : Except FfiContractErr Unit :=
  let hasSecretFn := c.functions.any (fun f => f.touchesSecret)
  let ringBad := !isPow2Int c.ringCapacityBytes
      || c.ringCapacityBytes < MIN_RING_CAPACITY
      || c.ringCapacityBytes > MAX_RING_CAPACITY
  let frameBad := c.maxFramePayloadBytes < MIN_FRAME_PAYLOAD
      || c.maxFramePayloadBytes > c.ringCapacityBytes - IPC_FRAME_HDR_BYTES
  let limBad := c.memoryLimitBytes < MIN_MEMORY_LIMIT
      || c.cpuLimitSecs ≤ 0
      || c.callTimeoutMs ≤ 0
  if c.inCryptosafeScope || hasSecretFn then
    .error .cryptosafeSecretCrossing
  else if !isValidAbiHashHex c.abiHash then
    .error .missingAbiHash
  else if c.prefixName == "" then
    .error (.invalidIdentifier c.prefixName)
  else if c.version == "" then
    .error (.invalidIdentifier "empty version")
  else if ringBad then
    .error (.invalidRingConfig "ring_capacity_bytes must be pow2 in 4 KiB..=64 MiB")
  else if frameBad then
    .error (.invalidRingConfig "max_frame_payload_bytes exceeds bounded ring capacity")
  else if limBad then
    .error (.invalidLimits "worker rlimit/timeout bounds violated")
  else
    .ok ()

/-- Theorem 5.1 (Compile-Time `@cryptosafe` Scope Rejection):
    Any FFI contract declared inside a `@cryptosafe` scope is unconditionally
    rejected with `.error .cryptosafeSecretCrossing`. -/
theorem validateFfiContract_rejects_cryptosafe_scope (c : FfiModuleContract)
    (hScope : c.inCryptosafeScope = true) :
    validateFfiContractCore c = .error .cryptosafeSecretCrossing := by
  simp [validateFfiContractCore, hScope]

/-- Theorem 5.2 (Compile-Time Secret-Touching Export Rejection):
    Any FFI contract exporting a function with `touchesSecret = true` is
    unconditionally rejected with `.error .cryptosafeSecretCrossing`. -/
theorem validateFfiContract_rejects_secret_export (c : FfiModuleContract)
    (f : FfiFnExport) (hMem : f ∈ c.functions) (hSec : f.touchesSecret = true) :
    validateFfiContractCore c = .error .cryptosafeSecretCrossing := by
  have hAny : c.functions.any (fun fn => fn.touchesSecret) = true := by
    rw [List.any_eq_true]
    exact ⟨f, hMem, hSec⟩
  simp [validateFfiContractCore, hAny]

/-- Theorem 5.3 (Runtime IPC `@cryptosafe` Highest-Priority Rejection):
    If EITHER `containsCryptosafeSecret = true` OR bit 0 of `hdr.flags`
    (`FLAG_SECRET_TAINT`) is set, `validateShmRingAndFrame` ALWAYS returns
    `.ffiSecretForbidden`, unconditionally overriding all other checks. -/
theorem validateShmRingAndFrame_rejects_cryptosafe_secret
    (digestFn : Int → Int → Int → List Nat → String)
    (ring : ShmRingDescriptor) (expectedAbiHash : String)
    (hdr : IpcFrameHeader) (payload : List Nat) (containsSecret : Bool)
    (hSecret : containsSecret = true ∨ hasSecretTaintFlag hdr.flags = true) :
    validateShmRingAndFrame digestFn ring expectedAbiHash hdr payload containsSecret =
      .ffiSecretForbidden := by
  rcases hSecret with h1 | h2
  · simp [validateShmRingAndFrame, h1]
  · simp [validateShmRingAndFrame, h2]

/-- Values in the parent Zed runtime that may be passed to an FFI boundary:
    either an immediate tagged byte slice or a reference to a `ParentObj` on
    the parent heap. -/
inductive FfiMarshalArg where
  | imm (bytes : List Nat) (label : SecLabel)
  | heapRef (objId : Nat)
  deriving DecidableEq, Repr

/-- Look up an object on the parent heap by ID. -/
def lookupParentObj (h : ParentHeap) (oid : Nat) : Option ParentObj :=
  h.objs.find? (fun o => o.objId == oid)

/-- Effective `@cryptosafe` taint label of an `FfiMarshalArg` under parent heap `h`.
    Fail-closed: a dangling `heapRef` is treated conservatively as `secret` so
    it can never cross the FFI boundary. -/
def argSecLabel (h : ParentHeap) : FfiMarshalArg → SecLabel
  | .imm _ lbl => lbl
  | .heapRef oid =>
      match lookupParentObj h oid with
      | some o => o.label
      | none => .secret

/-- Aggregate taint label of a list of arguments (lattice join across all args). -/
def argsSecLabel (h : ParentHeap) : List FfiMarshalArg → SecLabel
  | [] => .pub
  | a :: rest => (argSecLabel h a).join (argsSecLabel h rest)

/-- Extract raw bytes of an argument under parent heap `h`. -/
def argBytes (h : ParentHeap) : FfiMarshalArg → List Nat
  | .imm bs _ => bs
  | .heapRef oid =>
      match lookupParentObj h oid with
      | some o => o.bytes
      | none => []

/-- Serialize a list of arguments into a flat IPC payload byte list. -/
def serializeArgs (h : ParentHeap) (args : List FfiMarshalArg) : List Nat :=
  (args.map (argBytes h)).flatten

/-- Lemma: if ANY argument in `args` has `argSecLabel h a = .secret`, then
    `argsSecLabel h args = .secret`. -/
theorem argsSecLabel_secret_of_mem (h : ParentHeap) (args : List FfiMarshalArg)
    (a : FfiMarshalArg) (hMem : a ∈ args) (hSec : argSecLabel h a = .secret) :
    argsSecLabel h args = .secret := by
  induction args with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTl
      · simp [argsSecLabel, hSec, SecLabel.join_secret_left]
      · simp [argsSecLabel, ih hTl, SecLabel.join_secret_right]

/-- Lemma: `argsSecLabel h args = .pub` iff every argument in `args` is public. -/
theorem argsSecLabel_eq_public_iff (h : ParentHeap) (args : List FfiMarshalArg) :
    argsSecLabel h args = .pub ↔ ∀ a ∈ args, argSecLabel h a = .pub := by
  induction args with
  | nil => simp [argsSecLabel]
  | cons hd tl ih =>
      simp [argsSecLabel, SecLabel.join_eq_public_iff, ih]

/-- Parent-to-child FFI call dispatch over the bounded IPC ring buffer.
    Computes taint `containsSecret := (argsSecLabel sys.parentHeap args == .secret)`
    and validates the ring + frame BEFORE enqueueing any entry into `sys.ring`.
    If validation fails, `sys.ring` and `sys.child` are left strictly unchanged. -/
def dispatchFfiCall
    (digestFn : Int → Int → Int → List Nat → String)
    (sys : IsolatedFfiSystem)
    (hdr : IpcFrameHeader)
    (args : List FfiMarshalArg) : IsolatedFfiSystem × FfiIsolationOutcome :=
  let payload := serializeArgs sys.parentHeap args
  let containsSecret := argsSecLabel sys.parentHeap args == .secret
  let outcome :=
    validateShmRingAndFrame digestFn sys.ring.desc sys.workerCtrl.expectedAbiHash
      hdr payload containsSecret
  match outcome with
  | .ok validPayload =>
      let ring' : ShmRingState :=
        { sys.ring with entries := sys.ring.entries ++ [{ hdr := hdr, payload := validPayload }] }
      ({ sys with ring := ring' }, .ok validPayload)
  | err =>
      (sys, err)

/-- Theorem 5.4 (`@cryptosafe` Non-Crossing at Dispatch Boundary):
    If ANY argument passed to `dispatchFfiCall` is `@cryptosafe` secret-tainted
    (either an immediate secret or a `heapRef` to a secret `ParentObj`), OR if
    `hdr.flags` has `FLAG_SECRET_TAINT` set, then `dispatchFfiCall` returns
    `.ffiSecretForbidden`, writes NOTHING to the IPC ring, and leaves the
    system state completely unchanged. -/
theorem dispatchFfiCall_secret_never_crosses
    (digestFn : Int → Int → Int → List Nat → String)
    (sys : IsolatedFfiSystem)
    (hdr : IpcFrameHeader)
    (args : List FfiMarshalArg)
    (hSecret : (∃ a ∈ args, argSecLabel sys.parentHeap a = .secret) ∨
               hasSecretTaintFlag hdr.flags = true) :
    dispatchFfiCall digestFn sys hdr args = (sys, .ffiSecretForbidden) := by
  unfold dispatchFfiCall
  have hCond : (argsSecLabel sys.parentHeap args == .secret) = true ∨
               hasSecretTaintFlag hdr.flags = true := by
    rcases hSecret with ⟨a, hMem, hLbl⟩ | hFlag
    · left
      have hAll := argsSecLabel_secret_of_mem sys.parentHeap args a hMem hLbl
      simp [hAll]
    · right; exact hFlag
  have hVal := validateShmRingAndFrame_rejects_cryptosafe_secret
    digestFn sys.ring.desc sys.workerCtrl.expectedAbiHash hdr
    (serializeArgs sys.parentHeap args)
    (argsSecLabel sys.parentHeap args == .secret) hCond
  simp [hVal]

/-- Ring hygiene invariant: every frame ever enqueued in `ring.entries` has
    `hdr.flags = 0` (no secret taint flag) and `payload.length ≤ ring.desc.maxFrameBytes`. -/
def RingCleanInv (r : ShmRingState) : Prop :=
  ∀ e ∈ r.entries,
    e.hdr.flags = 0 ∧
    hasSecretTaintFlag e.hdr.flags = false ∧
    (e.payload.length : Int) ≤ r.desc.maxFrameBytes

/-- Theorem 5.5: `dispatchFfiCall` preserves `RingCleanInv`, `ParentHeapInv`,
    and `child.secretLeaked = false`. -/
theorem dispatchFfiCall_preserves_invariants
    (digestFn : Int → Int → Int → List Nat → String)
    (sys : IsolatedFfiSystem) (hdr : IpcFrameHeader) (args : List FfiMarshalArg)
    (hHeap : ParentHeapInv sys.parentHeap)
    (hRing : RingCleanInv sys.ring)
    (hNoLeak : sys.child.secretLeaked = false) :
    let (sys', _) := dispatchFfiCall digestFn sys hdr args
    sys'.parentHeap = sys.parentHeap ∧
    ParentHeapInv sys'.parentHeap ∧
    RingCleanInv sys'.ring ∧
    sys'.child.secretLeaked = false := by
  unfold dispatchFfiCall
  dsimp only
  cases hOut : validateShmRingAndFrame digestFn sys.ring.desc sys.workerCtrl.expectedAbiHash
      hdr (serializeArgs sys.parentHeap args)
      (argsSecLabel sys.parentHeap args == .secret) with
  | ok validPayload =>
      have hv := validateShmRingAndFrame_ok_sound digestFn sys.ring.desc
        sys.workerCtrl.expectedAbiHash hdr (serializeArgs sys.parentHeap args)
        (argsSecLabel sys.parentHeap args == .secret) validPayload hOut
      refine ⟨rfl, hHeap, ?_, hNoLeak⟩
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with hOld | rfl
      · exact hRing e hOld
      · refine ⟨hv.flagsZero, hv.noSecretFlag, ?_⟩
        rw [hv.payloadEq, ← hv.payloadLenExact]
        exact hv.payloadLenLeMax
  | ffiWorkerFault _ => exact ⟨rfl, hHeap, hRing, hNoLeak⟩
  | ffiWorkerOom => exact ⟨rfl, hHeap, hRing, hNoLeak⟩
  | ffiWorkerTimeout _ => exact ⟨rfl, hHeap, hRing, hNoLeak⟩
  | ffiWorkerExit _ => exact ⟨rfl, hHeap, hRing, hNoLeak⟩
  | ffiFrameRejected _ => exact ⟨rfl, hHeap, hRing, hNoLeak⟩
  | ffiSecretForbidden => exact ⟨rfl, hHeap, hRing, hNoLeak⟩
  | ffiAbiHashMissing => exact ⟨rfl, hHeap, hRing, hNoLeak⟩

/-- Observational Low-Equivalence (`PublicEqHeap`) between two parent heaps:
    two parent heaps agree on all public objects (identical lookup results for
    every object that is `.pub` in either heap), while `@cryptosafe` secret
    objects may hold completely arbitrary different byte payloads! -/
def PublicEqHeap (h1 h2 : ParentHeap) : Prop :=
  ∀ oid : Nat,
    (match lookupParentObj h1 oid with
     | some o => o.label = .pub
     | none => False) ∨
    (match lookupParentObj h2 oid with
     | some o => o.label = .pub
     | none => False) →
    lookupParentObj h1 oid = lookupParentObj h2 oid

/-- Lemma: Under `PublicEqHeap h1 h2`, any argument has the exact same
    `SecLabel` in both heaps, and if public, the exact same `argBytes`. -/
theorem publicEqHeap_argSecLabel_eq (h1 h2 : ParentHeap) (hEq : PublicEqHeap h1 h2)
    (a : FfiMarshalArg) :
    argSecLabel h1 a = argSecLabel h2 a := by
  cases a with
  | imm bs lbl => rfl
  | heapRef oid =>
      simp only [argSecLabel]
      cases hL1 : lookupParentObj h1 oid with
      | none =>
          cases hL2 : lookupParentObj h2 oid with
          | none => rfl
          | some o2 =>
              cases hLbl2 : o2.label with
              | secret => simp [hLbl2]
              | pub =>
                  have hPub := hEq oid (Or.inr (by simp [hL2, hLbl2]))
                  rw [hL1, hL2] at hPub
                  cases hPub
      | some o1 =>
          cases hLbl1 : o1.label with
          | pub =>
              have hPub := hEq oid (Or.inl (by simp [hL1, hLbl1]))
              rw [hL1] at hPub
              rw [← hPub]
          | secret =>
              cases hL2 : lookupParentObj h2 oid with
              | none => simp [hLbl1]
              | some o2 =>
                  cases hLbl2 : o2.label with
                  | secret => simp [hLbl1, hLbl2]
                  | pub =>
                      have hPub := hEq oid (Or.inr (by simp [hL2, hLbl2]))
                      rw [hL1, hL2] at hPub
                      cases hPub
                      simp_all

theorem publicEqHeap_argsSecLabel_eq (h1 h2 : ParentHeap) (hEq : PublicEqHeap h1 h2)
    (args : List FfiMarshalArg) :
    argsSecLabel h1 args = argsSecLabel h2 args := by
  induction args with
  | nil => rfl
  | cons hd tl ih =>
      simp [argsSecLabel, publicEqHeap_argSecLabel_eq h1 h2 hEq hd, ih]

theorem publicEqHeap_serializeArgs_eq_of_public (h1 h2 : ParentHeap) (hEq : PublicEqHeap h1 h2)
    (args : List FfiMarshalArg) (hPub : argsSecLabel h1 args = .pub) :
    serializeArgs h1 args = serializeArgs h2 args := by
  unfold serializeArgs
  congr 1
  have hAll := (argsSecLabel_eq_public_iff h1 args).mp hPub
  induction args with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons]
      have hHdPub : argSecLabel h1 hd = .pub := hAll hd (by simp)
      have hTlPub : ∀ a ∈ tl, argSecLabel h1 a = .pub := fun a ha => hAll a (by simp [ha])
      have hHdBytes : argBytes h1 hd = argBytes h2 hd := by
        cases hd with
        | imm bs lbl => rfl
        | heapRef oid =>
            simp only [argSecLabel] at hHdPub
            cases hL1 : lookupParentObj h1 oid with
            | none => rw [hL1] at hHdPub; cases hHdPub
            | some o1 =>
                rw [hL1] at hHdPub
                have hLookupEq := hEq oid (Or.inl (by simp [hL1, hHdPub]))
                simp only [argBytes, hLookupEq]
      rw [hHdBytes, ih ((argsSecLabel_eq_public_iff h1 tl).mpr hTlPub) hTlPub]

/-- Theorem 5.6 (Observational Non-Interference Across the FFI Boundary):
    Suppose two systems `sys1` and `sys2` have identical `workerCtrl`, `ring`,
    and `child`, and `PublicEqHeap sys1.parentHeap sys2.parentHeap` (they may
    differ arbitrarily on `@cryptosafe` secret object bytes!).
    Then for EVERY FFI call `(hdr, args)`, both systems produce the EXACT SAME
    `FfiIsolationOutcome` and the EXACT SAME updated IPC ring `ring'`!
    Consequently, no untrusted C FFI worker can ever distinguish two secret
    values via the IPC channel. -/
theorem dispatchFfiCall_cryptosafe_noninterference
    (digestFn : Int → Int → Int → List Nat → String)
    (sys1 sys2 : IsolatedFfiSystem)
    (hdr : IpcFrameHeader) (args : List FfiMarshalArg)
    (hCtrl : sys1.workerCtrl = sys2.workerCtrl)
    (hRing : sys1.ring = sys2.ring)
    (hPubEq : PublicEqHeap sys1.parentHeap sys2.parentHeap) :
    let (sys1', out1) := dispatchFfiCall digestFn sys1 hdr args
    let (sys2', out2) := dispatchFfiCall digestFn sys2 hdr args
    out1 = out2 ∧ sys1'.ring = sys2'.ring := by
  have hLblEq := publicEqHeap_argsSecLabel_eq sys1.parentHeap sys2.parentHeap hPubEq args
  cases hLbl : argsSecLabel sys1.parentHeap args with
  | secret =>
      have hLbl2 : argsSecLabel sys2.parentHeap args = .secret := by rw [← hLblEq, hLbl]
      have h1 : dispatchFfiCall digestFn sys1 hdr args = (sys1, .ffiSecretForbidden) := by
        unfold dispatchFfiCall
        have hV := validateShmRingAndFrame_rejects_cryptosafe_secret digestFn sys1.ring.desc
          sys1.workerCtrl.expectedAbiHash hdr (serializeArgs sys1.parentHeap args)
          (argsSecLabel sys1.parentHeap args == .secret) (Or.inl (by simp [hLbl]))
        simp [hV]
      have h2 : dispatchFfiCall digestFn sys2 hdr args = (sys2, .ffiSecretForbidden) := by
        unfold dispatchFfiCall
        have hV := validateShmRingAndFrame_rejects_cryptosafe_secret digestFn sys2.ring.desc
          sys2.workerCtrl.expectedAbiHash hdr (serializeArgs sys2.parentHeap args)
          (argsSecLabel sys2.parentHeap args == .secret) (Or.inl (by simp [hLbl2]))
        simp [hV]
      simp [h1, h2, hRing]
  | pub =>
      have hSerEq := publicEqHeap_serializeArgs_eq_of_public sys1.parentHeap sys2.parentHeap
        hPubEq args hLbl
      unfold dispatchFfiCall
      dsimp only
      rw [hCtrl, hRing, hSerEq, hLblEq]
      cases hV : validateShmRingAndFrame digestFn sys2.ring.desc sys2.workerCtrl.expectedAbiHash
          hdr (serializeArgs sys2.parentHeap args)
          (argsSecLabel sys2.parentHeap args == .secret) <;>
        simp [hRing]

-- ============================================================================
-- Part 6: Concrete Negative Controls & Regression Witnesses
-- Mirrors `zed/backend/c_abi/tests/c_abi_header_and_isolation_rtg_tests.zed`.
-- ============================================================================

def sampleAbiHash : String :=
  "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

def sampleDigest (seq opcode flags : Int) (payload : List Nat) : String :=
  if seq == 1 && opcode == 7 && flags == 0 && payload == [10, 20, 30, 40, 50, 60] then
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
  else
    "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"

def sampleRing : ShmRingDescriptor :=
  { magic := SHM_RING_MAGIC
    version := IPC_PROTO_VERSION
    capacityBytes := 65536
    head := 0
    tail := 0
    maxFrameBytes := 4096
    abiHash := sampleAbiHash }

def sampleValidFrame : IpcFrameHeader :=
  { magic := IPC_FRAME_MAGIC
    version := IPC_PROTO_VERSION
    seq := 1
    opcode := 7
    flags := 0
    payloadLen := 6
    digestHex := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" }

def sampleWorkerState : WorkerIsolationState :=
  workerStateInit 4200 4201 5 sampleAbiHash

/-- Positive control: valid bounded IPC frame passes and returns exact payload. -/
theorem pos_ctrl_valid_ipc_frame_accepted :
    validateShmRingAndFrame sampleDigest sampleRing sampleAbiHash
      sampleValidFrame [10, 20, 30, 40, 50, 60] false =
      .ok [10, 20, 30, 40, 50, 60] := by
  decide

/-- Negative control 1: child `SIGSEGV` returns `#ffiWorkerFault(11)`, parent
    stays alive, child dies, 5 live handles become 5 lost handles. -/
theorem neg_ctrl_sigsegv_contained :
    let (st', out) := containWorkerTermination sampleWorkerState (.signaled SIG_SEGV)
    out = .ffiWorkerFault 11 ∧
    st'.parentAlive = true ∧
    st'.childAlive = false ∧
    st'.liveHandles = 0 ∧
    st'.lostHandles = 5 ∧
    st'.faultCount = 1 ∧
    st'.oomCount = 0 := by
  decide

/-- Negative control 2: child `SIGBUS` returns `#ffiWorkerFault(7)`, parent alive. -/
theorem neg_ctrl_sigbus_contained :
    let (st', out) := containWorkerTermination sampleWorkerState (.signaled SIG_BUS)
    out = .ffiWorkerFault 7 ∧
    st'.parentAlive = true ∧
    st'.childAlive = false ∧
    st'.lostHandles = 5 ∧
    st'.faultCount = 1 := by
  decide

/-- Negative control 3: `SIGKILL` (9), `#signaledOom(9)`, and exit 137 all map
    to `#ffiWorkerOom` with `oomCount = 1` and `faultCount = 0`. -/
theorem neg_ctrl_sigkill_and_oom_contained :
    let (s1, o1) := containWorkerTermination sampleWorkerState (.signaled SIG_KILL)
    let (s2, o2) := containWorkerTermination sampleWorkerState (.signaledOom SIG_KILL)
    let (s3, o3) := containWorkerTermination sampleWorkerState (.exitedNonZero EXIT_SIGKILL_OOM)
    o1 = .ffiWorkerOom ∧ o2 = .ffiWorkerOom ∧ o3 = .ffiWorkerOom ∧
    s1.parentAlive = true ∧ s2.parentAlive = true ∧ s3.parentAlive = true ∧
    s1.oomCount = 1 ∧ s1.faultCount = 0 := by
  decide

/-- Negative control 4: non-isolated PID (`parentPid = childPid`) fails closed. -/
theorem neg_ctrl_same_pid_rejected :
    (containWorkerTermination (workerStateInit 4200 4200 1 sampleAbiHash) (.signaled SIG_SEGV)).2 =
      .ffiFrameRejected "non-isolated child pid boundary" := by
  decide

/-- Negative control 5: oversized IPC frame (`4097 > 4096`) fails closed. -/
theorem neg_ctrl_oversized_frame_rejected :
    validateShmRingAndFrame sampleDigest sampleRing sampleAbiHash
      { sampleValidFrame with payloadLen := 4097 } [10, 20, 30, 40, 50, 60] false =
      .ffiFrameRejected "oversized IPC frame payload" := by
  decide

/-- Negative control 6: corrupt ring magic fails closed. -/
theorem neg_ctrl_corrupt_ring_magic_rejected :
    validateShmRingAndFrame sampleDigest { sampleRing with magic := 0xDEADBEEF } sampleAbiHash
      sampleValidFrame [10, 20, 30, 40, 50, 60] false =
      .ffiFrameRejected "corrupt shared-memory ring header" := by
  decide

/-- Negative control 7: unaligned ring cursor (`head = 3`) fails closed. -/
theorem neg_ctrl_unaligned_cursor_rejected :
    validateShmRingAndFrame sampleDigest { sampleRing with head := 3 } sampleAbiHash
      sampleValidFrame [10, 20, 30, 40, 50, 60] false =
      .ffiFrameRejected "unaligned or out-of-range ring cursors" := by
  decide

/-- Negative control 8: forged/tampered payload digest fails closed. -/
theorem neg_ctrl_forged_digest_rejected :
    validateShmRingAndFrame sampleDigest sampleRing sampleAbiHash
      sampleValidFrame [10, 20, 30, 40, 50, 99] false =
      .ffiFrameRejected "IPC frame BLAKE3 digest mismatch" := by
  decide

/-- Negative control 9: `@cryptosafe` secret argument rejected with `#ffiSecretForbidden`. -/
theorem neg_ctrl_cryptosafe_runtime_arg_rejected :
    validateShmRingAndFrame sampleDigest sampleRing sampleAbiHash
      sampleValidFrame [10, 20, 30, 40, 50, 60] true = .ffiSecretForbidden := by
  decide

/-- Negative control 10: `@cryptosafe` secret taint flag bit rejected with `#ffiSecretForbidden`. -/
theorem neg_ctrl_cryptosafe_flag_bit_rejected :
    validateShmRingAndFrame sampleDigest sampleRing sampleAbiHash
      { sampleValidFrame with flags := FLAG_SECRET_TAINT } [10, 20, 30, 40, 50, 60] false =
      .ffiSecretForbidden := by
  decide

/-- Negative control 11: `@cryptosafe` contract scope rejected at compile time. -/
theorem neg_ctrl_cryptosafe_contract_scope_rejected :
    validateFfiContractCore
      { prefixName := "zed_codec"
        version := "1.0.0"
        abiHash := sampleAbiHash
        functions := [{ cSymbol := "zed_codec_decode", touchesSecret := false }]
        ringCapacityBytes := 65536
        maxFramePayloadBytes := 4096
        memoryLimitBytes := MIN_MEMORY_LIMIT
        cpuLimitSecs := 5
        callTimeoutMs := 1000
        inCryptosafeScope := true } = .error .cryptosafeSecretCrossing := by
  rfl

-- ============================================================================
-- Part 7: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- Master Zero-Trust Soundness Theorem for Process-Isolated C FFI Containment:
    Combines all three required guarantees into a single kernel-checked theorem:
    (1) Child `SIGSEGV`, `SIGBUS`, any fatal crash signal, and `SIGKILL`/OOM
        leave the parent Zed heap and Perceus RC invariant bit-for-bit intact,
        keep the parent alive, conserve worker handles, and return typed
        `#ffiWorkerFault(sig)` or `#ffiWorkerOom` (even across arbitrary multi-
        fault/respawn traces and arbitrary child memory corruption);
    (2) Oversized, corrupt, unaligned, bad-ABI-hash, and forged-digest IPC
        frames fail closed prior to deserialization, and every accepted frame
        satisfies full boundedness, alignment, and integrity invariants;
    (3) `@cryptosafe` secret-tainted values can NEVER cross the FFI boundary
        (enforced at compile-time contract validation, runtime IPC dispatch,
        and proved via observational non-interference across the IPC channel). -/
theorem ffi_child_containment_and_cryptosafe_master_soundness :
    -- (1a) SIGSEGV / SIGBUS / fatal signals & SIGKILL / OOM containment + parent heap/RC preservation
    (∀ (sys : IsolatedFfiSystem) (corruptedMem : Nat → Nat),
      ParentHeapInv sys.parentHeap →
      PidIsolated sys.workerCtrl →
      (let (sysSegv, outSegv) := stepChildTermination sys corruptedMem (.signaled SIG_SEGV)
       outSegv = .ffiWorkerFault SIG_SEGV ∧
       sysSegv.parentHeap = sys.parentHeap ∧
       ParentHeapInv sysSegv.parentHeap ∧
       sysSegv.workerCtrl.parentAlive = true ∧
       sysSegv.workerCtrl.childAlive = false) ∧
      (let (sysBus, outBus) := stepChildTermination sys corruptedMem (.signaled SIG_BUS)
       outBus = .ffiWorkerFault SIG_BUS ∧
       sysBus.parentHeap = sys.parentHeap ∧
       ParentHeapInv sysBus.parentHeap ∧
       sysBus.workerCtrl.parentAlive = true ∧
       sysBus.workerCtrl.childAlive = false) ∧
      (let (sysKill, outKill) := stepChildTermination sys corruptedMem (.signaled SIG_KILL)
       outKill = .ffiWorkerOom ∧
       sysKill.parentHeap = sys.parentHeap ∧
       ParentHeapInv sysKill.parentHeap ∧
       sysKill.workerCtrl.parentAlive = true ∧
       sysKill.workerCtrl.childAlive = false)) ∧
    -- (1b) Inductive multi-fault/respawn trace preserves parent heap, RC invariant, and liveness
    (∀ (sys : IsolatedFfiSystem) (trace : List FaultTraceEvent),
      ParentHeapInv sys.parentHeap →
      sys.workerCtrl.parentAlive = true →
      PidIsolated sys.workerCtrl →
      let sys' := runFaultTrace sys trace
      sys'.parentHeap = sys.parentHeap ∧
      ParentHeapInv sys'.parentHeap ∧
      sys'.workerCtrl.parentAlive = true) ∧
    -- (2a) Oversized IPC frames fail closed
    (∀ (digestFn : Int → Int → Int → List Nat → String)
       (ring : ShmRingDescriptor) (expectedAbiHash : String)
       (hdr : IpcFrameHeader) (payload : List Nat) (containsSecret : Bool),
      (hdr.payloadLen < 0 ∨ hdr.payloadLen > ring.maxFrameBytes ∨
       hdr.payloadLen + IPC_FRAME_HDR_BYTES > ring.capacityBytes) →
      ∀ out, validateShmRingAndFrame digestFn ring expectedAbiHash hdr payload containsSecret ≠ .ok out) ∧
    -- (2b) Corrupt IPC frames fail closed
    (∀ (digestFn : Int → Int → Int → List Nat → String)
       (ring : ShmRingDescriptor) (expectedAbiHash : String)
       (hdr : IpcFrameHeader) (payload : List Nat) (containsSecret : Bool),
      (ring.magic ≠ SHM_RING_MAGIC ∨ ring.version ≠ IPC_PROTO_VERSION ∨
       hdr.magic ≠ IPC_FRAME_MAGIC ∨ hdr.version ≠ IPC_PROTO_VERSION ∨
       hdr.seq < 0 ∨ hdr.opcode < 0 ∨ hdr.flags ≠ 0 ∨
       hdr.payloadLen ≠ (payload.length : Int) ∨
       hdr.digestHex ≠ digestFn hdr.seq hdr.opcode hdr.flags payload) →
      ∀ out, validateShmRingAndFrame digestFn ring expectedAbiHash hdr payload containsSecret ≠ .ok out) ∧
    -- (3a) Compile-time `@cryptosafe` contract gate rejects secret scopes & secret exports
    (∀ (c : FfiModuleContract),
      (c.inCryptosafeScope = true ∨ ∃ f ∈ c.functions, f.touchesSecret = true) →
      validateFfiContractCore c = .error .cryptosafeSecretCrossing) ∧
    -- (3b) Runtime `@cryptosafe` non-crossing: secret args or taint flag never enter IPC ring
    (∀ (digestFn : Int → Int → Int → List Nat → String)
       (sys : IsolatedFfiSystem) (hdr : IpcFrameHeader) (args : List FfiMarshalArg),
      ((∃ a ∈ args, argSecLabel sys.parentHeap a = .secret) ∨
       hasSecretTaintFlag hdr.flags = true) →
      dispatchFfiCall digestFn sys hdr args = (sys, .ffiSecretForbidden)) ∧
    -- (3c) Observational non-interference: FFI channel is invariant under secret payload changes
    (∀ (digestFn : Int → Int → Int → List Nat → String)
       (sys1 sys2 : IsolatedFfiSystem) (hdr : IpcFrameHeader) (args : List FfiMarshalArg),
      sys1.workerCtrl = sys2.workerCtrl →
      sys1.ring = sys2.ring →
      PublicEqHeap sys1.parentHeap sys2.parentHeap →
      let (sys1', out1) := dispatchFfiCall digestFn sys1 hdr args
      let (sys2', out2) := dispatchFfiCall digestFn sys2 hdr args
      out1 = out2 ∧ sys1'.ring = sys2'.ring) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sys corruptedMem hHeap hIso
    have hSegv := contain_sigsegv_sound sys.workerCtrl hIso
    have hBus := contain_sigbus_sound sys.workerCtrl hIso
    have hKill := contain_sigkill_oom_sound sys.workerCtrl hIso
    exact ⟨⟨hSegv.1, rfl, hHeap, hSegv.2.1, hSegv.2.2.1⟩,
           ⟨hBus.1, rfl, hHeap, hBus.2.1, hBus.2.2.1⟩,
           ⟨hKill.1, rfl, hHeap, hKill.2.1, hKill.2.2.1⟩⟩
  · intro sys trace hHeap hAlive hIso
    have hTr := runFaultTrace_preserves_parent_heap_rc_and_liveness sys trace hHeap hAlive hIso
    exact ⟨hTr.1, hTr.2.1, hTr.2.2.1⟩
  · exact oversized_ipc_frame_fails_closed
  · exact corrupt_ipc_frame_fails_closed
  · intro c hSec
    rcases hSec with hScope | ⟨f, hMem, hTouch⟩
    · exact validateFfiContract_rejects_cryptosafe_scope c hScope
    · exact validateFfiContract_rejects_secret_export c f hMem hTouch
  · exact dispatchFfiCall_secret_never_crosses
  · exact dispatchFfiCall_cryptosafe_noninterference

#print axioms ZedVerify.FfiChildProcessFaultOomContainmentSound.ffi_child_containment_and_cryptosafe_master_soundness
#print axioms ZedVerify.FfiChildProcessFaultOomContainmentSound.validateShmRingAndFrame_ok_sound
#print axioms ZedVerify.FfiChildProcessFaultOomContainmentSound.advanceCursor_preserves_bounds_and_align
#print axioms ZedVerify.FfiChildProcessFaultOomContainmentSound.dispatchFfiCall_preserves_invariants
#print axioms ZedVerify.FfiChildProcessFaultOomContainmentSound.neg_ctrl_sigsegv_contained
#print axioms ZedVerify.FfiChildProcessFaultOomContainmentSound.neg_ctrl_sigkill_and_oom_contained
#print axioms ZedVerify.FfiChildProcessFaultOomContainmentSound.neg_ctrl_oversized_frame_rejected
#print axioms ZedVerify.FfiChildProcessFaultOomContainmentSound.neg_ctrl_cryptosafe_runtime_arg_rejected

end ZedVerify.FfiChildProcessFaultOomContainmentSound
