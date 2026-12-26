/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Beyond-Perceus Borrow-Mask Compatibility Across ZABI v1 Dynamic Library Boundaries
  (`verify/lean/zabi_borrow_mask_sound_proof.lean`)
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/zabi_borrow_mask_sound_proof.lean
-/
namespace ZedVerify.ZabiBorrowMaskSound

/-! ## Part 1: ZABI v1 Ownership Modes, 64-Bit Borrow Masks & Bitwise Encoding -/

abbrev ZABI_V1 : Nat := 1
abbrev MAX_ZABI_ARITY : Nat := 64
abbrev CtxId := Nat
abbrev ObjId := Nat

/-- Parameter ownership passing convention across a ZABI v1 dylib boundary. -/
inductive ParamMode where
  | owned     -- bit 0: caller transfers ownership; callee must consume/drop
  | borrowed  -- bit 1: Beyond-Perceus zero-copy borrow; caller retains ownership
  deriving DecidableEq, Repr

/-- Flip ownership mode (used to model single-bit ABI skew). -/
@[simp] def ParamMode.flip : ParamMode → ParamMode
  | .owned => .borrowed
  | .borrowed => .owned

/-- Canonical little-endian bitmask encoding: bit `i` is `1` iff parameter `i` is `borrowed`. -/
def encodeMask : List ParamMode → Nat
  | [] => 0
  | .owned :: rest => 2 * encodeMask rest
  | .borrowed :: rest => 2 * encodeMask rest + 1

/-- Extract bit `i` of a natural-number borrow mask as a `Bool`. -/
@[simp] def maskBit (mask i : Nat) : Bool :=
  (mask / 2 ^ i) % 2 == 1

/-- Caller-side ZABI v1 call-site descriptor. -/
structure ZabiCallSite where
  abiVersion : Nat
  ctxId : CtxId
  arity : Nat
  borrowMask : Nat
  modes : List ParamMode
  deriving DecidableEq, Repr

/-- Callee-side ZABI v1 exported symbol descriptor. -/
structure ZabiExportDesc where
  abiVersion : Nat
  ctxId : CtxId
  arity : Nat
  borrowMask : Nat
  modes : List ParamMode
  deriving DecidableEq, Repr

/-- Well-formedness of a descriptor: `modes` matches `arity ≤ 64` and `borrowMask` is its canonical encoding. -/
def DescriptorWellEncoded (arity mask : Nat) (modes : List ParamMode) : Prop :=
  modes.length = arity ∧ arity ≤ MAX_ZABI_ARITY ∧ mask = encodeMask modes

/-- Fail-closed ZABI v1 dynamic-link / call-site compatibility gate. -/
@[simp] def zabiBorrowMaskCompat (caller : ZabiCallSite) (callee : ZabiExportDesc) : Bool :=
  (caller.abiVersion == ZABI_V1) &&
  (callee.abiVersion == ZABI_V1) &&
  (caller.ctxId == callee.ctxId) &&
  (caller.arity == callee.arity) &&
  (caller.borrowMask == callee.borrowMask)

/-! ## Part 2: Bit-Level Encoding Soundness & Injectivity Theorems -/

private theorem div_pow_succ (n i : Nat) : n / 2 ^ (i + 1) = (n / 2) / 2 ^ i := by
  rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

/-- Theorem 1: Bit `i` of `encodeMask modes` equals `true` iff `modes[i]? = some .borrowed`. -/
theorem encodeMask_maskBit (modes : List ParamMode) (i : Nat) :
    maskBit (encodeMask modes) i = (modes[i]? == some .borrowed) := by
  induction modes generalizing i with
  | nil =>
    simp [encodeMask, maskBit]
  | cons m rest ih =>
    cases i with
    | zero =>
      cases m <;> simp [encodeMask, maskBit]
    | succ k =>
      cases m with
      | owned =>
        have hdiv : (2 * encodeMask rest) / 2 = encodeMask rest := by omega
        simp only [encodeMask, maskBit, div_pow_succ, hdiv, List.getElem?_cons_succ]
        exact ih k
      | borrowed =>
        have hdiv : (2 * encodeMask rest + 1) / 2 = encodeMask rest := by omega
        simp only [encodeMask, maskBit, div_pow_succ, hdiv, List.getElem?_cons_succ]
        exact ih k

/-- Theorem 2: `encodeMask modes` strictly fits in `modes.length` bits (`< 2 ^ modes.length`). -/
theorem encodeMask_lt_pow (modes : List ParamMode) :
    encodeMask modes < 2 ^ modes.length := by
  induction modes with
  | nil => simp [encodeMask]
  | cons m rest ih =>
    cases m <;> simp [encodeMask, Nat.pow_succ] <;> omega

/-- Corollary: Any valid ZABI v1 signature with `arity ≤ 64` fits in a single 64-bit word. -/
theorem encodeMask_fits_u64 (modes : List ParamMode) (h : modes.length ≤ MAX_ZABI_ARITY) :
    encodeMask modes < 2 ^ MAX_ZABI_ARITY := by
  have h1 := encodeMask_lt_pow modes
  have h2 : 2 ^ modes.length ≤ 2 ^ MAX_ZABI_ARITY := Nat.pow_le_pow_right (by omega) h
  omega

/-- Theorem 3: All high bits at index `i ≥ modes.length` are canonically zero. -/
theorem encodeMask_upper_bits_zero (modes : List ParamMode) {i : Nat} (hi : modes.length ≤ i) :
    maskBit (encodeMask modes) i = false := by
  rw [encodeMask_maskBit]
  have hnone : modes[i]? = none := List.getElem?_eq_none hi
  simp [hnone]

/-- Theorem 4: `encodeMask` is injective for equal-arity parameter lists. -/
theorem encodeMask_injective :
    ∀ {ms1 ms2 : List ParamMode},
      ms1.length = ms2.length → encodeMask ms1 = encodeMask ms2 → ms1 = ms2
  | [], [], _, _ => rfl
  | m1 :: r1, m2 :: r2, hlen, hmask => by
    have hlen' : r1.length = r2.length := by simpa using hlen
    cases m1 <;> cases m2
    · simp only [encodeMask] at hmask
      have hr : encodeMask r1 = encodeMask r2 := by omega
      rw [encodeMask_injective hlen' hr]
    · simp only [encodeMask] at hmask
      omega
    · simp only [encodeMask] at hmask
      omega
    · simp only [encodeMask] at hmask
      have hr : encodeMask r1 = encodeMask r2 := by omega
      rw [encodeMask_injective hlen' hr]

/-- Theorem 5: Under well-encoded ZABI v1 descriptors, `zabiBorrowMaskCompat` holds
    if and only if ABI version, context ID, arity, and every parameter mode match bit-for-bit. -/
theorem zabiCompat_iff_bit_for_bit_modes
    (caller : ZabiCallSite) (callee : ZabiExportDesc)
    (hCaller : DescriptorWellEncoded caller.arity caller.borrowMask caller.modes)
    (hCallee : DescriptorWellEncoded callee.arity callee.borrowMask callee.modes) :
    zabiBorrowMaskCompat caller callee = true ↔
      caller.abiVersion = ZABI_V1 ∧
      callee.abiVersion = ZABI_V1 ∧
      caller.ctxId = callee.ctxId ∧
      caller.arity = callee.arity ∧
      caller.modes = callee.modes := by
  rcases hCaller with ⟨hcLen, _, hcMask⟩
  rcases hCallee with ⟨heLen, _, heMask⟩
  constructor
  · intro h
    simp only [zabiBorrowMaskCompat, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    have hlen : caller.modes.length = callee.modes.length := by omega
    have hmeq : encodeMask caller.modes = encodeMask callee.modes := by rw [← hcMask, ← heMask]; exact h5
    exact encodeMask_injective hlen hmeq
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [zabiBorrowMaskCompat, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
    rw [hcMask, heMask, h5]

/-! ## Part 3: Perceus Heap Model, Zero-Copy Borrow Lifecycle & Operational Safety -/

/-- Runtime state of a single Perceus-managed heap object in the shared `ZedRtContext`. -/
structure HeapObj where
  rc : Nat             -- 0 = freed/dead, ≥ 1 = live
  activeBorrows : Nat  -- active cross-dylib zero-copy borrows
  rcOps : Nat          -- total RC traffic (inc/dec count) to track zero-copy overhead
  deriving DecidableEq, Repr

/-- Memory and ABI safety errors tracked by the operational semantics. -/
inductive MemError where
  | doubleFree (obj : ObjId)
  | useAfterFree (obj : ObjId)
  | dropWhileBorrowed (obj : ObjId)
  | abiMismatch
  deriving DecidableEq, Repr

/-- Step 1 (Caller entry): open borrow if caller passes `.borrowed`, or transfer ownership if `.owned`. -/
@[simp] def callerEnter (obj : ObjId) (mode : ParamMode) (h : HeapObj) : Except MemError HeapObj :=
  if h.rc = 0 then
    .error (.useAfterFree obj)
  else
    match mode with
    | .owned => .ok h
    | .borrowed => .ok { h with activeBorrows := h.activeBorrows + 1 }

/-- Step 2 (Callee body, strict borrow-guarded): read object; if callee expects `.owned`, drop it. -/
@[simp] def calleeExecStrict (obj : ObjId) (mode : ParamMode) (h : HeapObj) : Except MemError HeapObj :=
  if h.rc = 0 then
    .error (.useAfterFree obj)
  else
    match mode with
    | .borrowed => .ok h
    | .owned =>
      if h.rc = 1 ∧ h.activeBorrows > 0 then
        .error (.dropWhileBorrowed obj)
      else
        .ok { h with rc := h.rc - 1, rcOps := h.rcOps + 1 }

/-- Step 2b (Callee body, raw/unchecked): models compiled machine code without runtime borrow-guard
    checks — blindly decrements `rc` when callee expects `.owned`. -/
@[simp] def calleeExecRaw (obj : ObjId) (mode : ParamMode) (h : HeapObj) : Except MemError HeapObj :=
  if h.rc = 0 then
    .error (.useAfterFree obj)
  else
    match mode with
    | .borrowed => .ok h
    | .owned => .ok { h with rc := h.rc - 1, rcOps := h.rcOps + 1 }

/-- Step 3 (Caller post-call read): if caller borrowed the arg, it ends the borrow and reads `obj`. -/
@[simp] def callerPostRead (obj : ObjId) (mode : ParamMode) (h : HeapObj) : Except MemError HeapObj :=
  match mode with
  | .owned => .ok h
  | .borrowed =>
    if h.rc = 0 then
      .error (.useAfterFree obj)
    else
      .ok { h with activeBorrows := h.activeBorrows - 1 }

/-- Step 4 (Caller final drop): if caller retained ownership (`.borrowed`), caller eventually drops `obj`. -/
@[simp] def callerPostDrop (obj : ObjId) (mode : ParamMode) (h : HeapObj) : Except MemError HeapObj :=
  match mode with
  | .owned => .ok h
  | .borrowed =>
    if h.rc = 0 then
      .error (.doubleFree obj)
    else
      .ok { h with rc := h.rc - 1, rcOps := h.rcOps + 1 }

/-- Full boundary call (caller enter -> callee exec -> caller end-borrow/read) without caller's final drop. -/
def execBoundaryCall (obj : ObjId) (callerMode calleeMode : ParamMode) (h : HeapObj) :
    Except MemError HeapObj := do
  let h1 ← callerEnter obj callerMode h
  let h2 ← calleeExecStrict obj calleeMode h1
  callerPostRead obj callerMode h2

/-- Full parameter lifecycle (boundary call + caller's final drop if retained). -/
def execFullLifecycle (obj : ObjId) (callerMode calleeMode : ParamMode) (h : HeapObj) :
    Except MemError HeapObj := do
  let hAfterCall ← execBoundaryCall obj callerMode calleeMode h
  callerPostDrop obj callerMode hAfterCall

/-- Theorem 6 (Zero-Copy Borrow Safety): A matched `(.borrowed, .borrowed)` cross-dylib call
    on any live object (`rc ≥ 1`) succeeds with ZERO RC traffic (`rcOps` unchanged),
    exact RC preservation (`rc` unchanged), and restored `activeBorrows`. -/
theorem borrowed_call_zero_copy_and_rc_invariant
    (obj : ObjId) (h : HeapObj) (hlive : h.rc ≥ 1) :
    execBoundaryCall obj .borrowed .borrowed h = .ok h := by
  have hne : h.rc ≠ 0 := by omega
  simp [execBoundaryCall, Bind.bind, Except.bind, callerEnter, calleeExecStrict, callerPostRead, hne]

/-- Theorem 7 (Borrowed Post-Call Safety): After a matched `(.borrowed, .borrowed)` call,
    the full lifecycle (including caller post-call read and final drop) succeeds with
    no use-after-free, no double-free, and exact Perceus RC conservation (`rc' = rc - 1`). -/
theorem borrowed_lifecycle_sound
    (obj : ObjId) (h : HeapObj) (hlive : h.rc ≥ 1) :
    execFullLifecycle obj .borrowed .borrowed h =
      .ok { h with rc := h.rc - 1, rcOps := h.rcOps + 1 } := by
  have hne : h.rc ≠ 0 := by omega
  simp [execFullLifecycle, Bind.bind, Except.bind, borrowed_call_zero_copy_and_rc_invariant obj h hlive,
        callerPostDrop, hne]

/-- Theorem 8 (Owned Transfer Soundness): A matched `(.owned, .owned)` cross-dylib call
    on a live unborrowed object (`rc ≥ 1`, `activeBorrows = 0`) succeeds with exact
    Perceus RC conservation (`rc' = rc - 1`) and no double-free. -/
theorem owned_lifecycle_sound
    (obj : ObjId) (h : HeapObj) (hlive : h.rc ≥ 1) (hnoBorrow : h.activeBorrows = 0) :
    execFullLifecycle obj .owned .owned h =
      .ok { h with rc := h.rc - 1, rcOps := h.rcOps + 1 } := by
  have hne : h.rc ≠ 0 := by omega
  simp [execFullLifecycle, execBoundaryCall, Bind.bind, Except.bind,
        callerEnter, calleeExecStrict, callerPostRead, callerPostDrop, hne, hnoBorrow]

/-- Theorem 9 (Unified Single-Parameter Soundness): Whenever `callerMode = calleeMode`,
    any live unborrowed object completes the entire cross-dylib call and caller-resume
    lifecycle without error and with exact Perceus RC conservation (`rc' = rc - 1`). -/
theorem matched_param_lifecycle_sound
    (obj : ObjId) (m : ParamMode) (h : HeapObj) (hlive : h.rc ≥ 1) (hnoBorrow : h.activeBorrows = 0) :
    execFullLifecycle obj m m h =
      .ok { h with rc := h.rc - 1, rcOps := h.rcOps + 1 } := by
  cases m with
  | owned => exact owned_lifecycle_sound obj h hlive hnoBorrow
  | borrowed => exact borrowed_lifecycle_sound obj h hlive

/-! ## Part 4: Multi-Argument ZABI v1 Boundary Execution & Soundness -/

/-- A heap maps each object ID to its Perceus runtime record. -/
abbrev Heap := ObjId → HeapObj

/-- Functional heap update at a single `ObjId`. -/
@[simp] def heapUpdate (hp : Heap) (o : ObjId) (v : HeapObj) : Heap :=
  fun x => if x = o then v else hp x

/-- Pairwise distinct list predicate (pure core Lean, no Mathlib dependency). -/
inductive AllDistinct : List ObjId → Prop where
  | nil : AllDistinct []
  | cons {x : ObjId} {xs : List ObjId} : x ∉ xs → AllDistinct xs → AllDistinct (x :: xs)

/-- Execute a multi-argument cross-dylib call across paired caller/callee parameter lists. -/
def execArgList : List ObjId → List ParamMode → List ParamMode → Heap → Except MemError Heap
  | [], [], [], hp => .ok hp
  | o :: os, cm :: cms, em :: ems, hp => do
    let h' ← execFullLifecycle o cm em (hp o)
    execArgList os cms ems (heapUpdate hp o h')
  | _, _, _, _ => .error .abiMismatch

/-- Gated ZABI v1 cross-dylib call: enforces `zabiBorrowMaskCompat` fail-closed before executing. -/
def execZabiCall
    (caller : ZabiCallSite) (callee : ZabiExportDesc) (args : List ObjId) (hp : Heap) :
    Except MemError Heap :=
  if zabiBorrowMaskCompat caller callee then
    execArgList args caller.modes callee.modes hp
  else
    .error .abiMismatch

/-- Helper: executing `execArgList` on identical mode lists with distinct live unborrowed args
    always succeeds and decrements every argument's RC by exactly 1 while leaving non-args untouched. -/
theorem execArgList_matched_sound
    (args : List ObjId) (modes : List ParamMode) (hp : Heap)
    (hlen : args.length = modes.length)
    (hdist : AllDistinct args)
    (hlive : ∀ o ∈ args, (hp o).rc ≥ 1 ∧ (hp o).activeBorrows = 0) :
    ∃ hp', execArgList args modes modes hp = .ok hp' ∧
      (∀ o ∈ args, hp' o = { hp o with rc := (hp o).rc - 1, rcOps := (hp o).rcOps + 1 }) ∧
      (∀ o, o ∉ args → hp' o = hp o) := by
  induction args generalizing modes hp with
  | nil =>
    cases modes with
    | nil =>
      refine ⟨hp, rfl, ?_, ?_⟩
      · intro o ho; cases ho
      · intro o _; rfl
    | cons _ _ => simp at hlen
  | cons a rest ih =>
    cases modes with
    | nil => simp at hlen
    | cons m mrest =>
      have hlen' : rest.length = mrest.length := by simpa using hlen
      cases hdist with
      | cons hnotmem hdistRest =>
        have ha : (hp a).rc ≥ 1 ∧ (hp a).activeBorrows = 0 := hlive a (List.Mem.head _)
        have hstep : execFullLifecycle a m m (hp a) =
            .ok { hp a with rc := (hp a).rc - 1, rcOps := (hp a).rcOps + 1 } :=
          matched_param_lifecycle_sound a m (hp a) ha.1 ha.2
        let hp1 := heapUpdate hp a { hp a with rc := (hp a).rc - 1, rcOps := (hp a).rcOps + 1 }
        have hliveRest : ∀ o ∈ rest, (hp1 o).rc ≥ 1 ∧ (hp1 o).activeBorrows = 0 := by
          intro o ho
          have hne : o ≠ a := fun heq => hnotmem (heq ▸ ho)
          have heq1 : hp1 o = hp o := by simp [hp1, heapUpdate, hne]
          rw [heq1]
          exact hlive o (List.Mem.tail _ ho)
        obtain ⟨hp', hrun, hargs, hother⟩ := ih mrest hp1 hlen' hdistRest hliveRest
        refine ⟨hp', ?_, ?_, ?_⟩
        · simp [execArgList, Bind.bind, Except.bind, hstep, hp1, hrun]
        · intro o ho
          cases ho with
          | head =>
            have hkeep : hp' a = hp1 a := hother a hnotmem
            rw [hkeep]
            simp [hp1, heapUpdate]
          | tail _ hmem =>
            have hne : o ≠ a := fun heq => hnotmem (heq ▸ hmem)
            have h1o : hp1 o = hp o := by simp [hp1, heapUpdate, hne]
            rw [hargs o hmem, h1o]
        · intro o hnot
          have hne : o ≠ a := fun heq => hnot (heq ▸ List.Mem.head _)
          have hnotRest : o ∉ rest := fun hmem => hnot (List.Mem.tail _ hmem)
          rw [hother o hnotRest]
          simp [hp1, heapUpdate, hne]

/-- Theorem 10 (Multi-Argument ZABI v1 Boundary Soundness): Any ZABI v1 call that passes
    `zabiBorrowMaskCompat` with well-encoded descriptors and distinct live unborrowed arguments
    executes with zero memory errors (no UAF, no double-free, no drop-while-borrowed)
    and exact Perceus RC conservation across all arguments. -/
theorem multi_arg_zabi_call_sound
    (caller : ZabiCallSite) (callee : ZabiExportDesc) (args : List ObjId) (hp : Heap)
    (hCaller : DescriptorWellEncoded caller.arity caller.borrowMask caller.modes)
    (hCallee : DescriptorWellEncoded callee.arity callee.borrowMask callee.modes)
    (hCompat : zabiBorrowMaskCompat caller callee = true)
    (hArgLen : args.length = caller.arity)
    (hdist : AllDistinct args)
    (hlive : ∀ o ∈ args, (hp o).rc ≥ 1 ∧ (hp o).activeBorrows = 0) :
    ∃ hp', execZabiCall caller callee args hp = .ok hp' ∧
      (∀ o ∈ args, hp' o = { hp o with rc := (hp o).rc - 1, rcOps := (hp o).rcOps + 1 }) ∧
      (∀ o, o ∉ args → hp' o = hp o) := by
  have hmodes := (zabiCompat_iff_bit_for_bit_modes caller callee hCaller hCallee).mp hCompat
  rcases hmodes with ⟨_, _, _, _, hmeq⟩
  have hlen : args.length = caller.modes.length := by
    rw [hArgLen, hCaller.1]
  simp only [execZabiCall, hCompat, ite_true, ← hmeq]
  exact execArgList_matched_sound args caller.modes hp hlen hdist hlive

/-! ## Part 5: Counterexample / Hazard Proofs & Fail-Closed Rejection Theorems -/

/-- Theorem 11 (Hazard: Borrowed-to-Owned Mismatch -> Drop-While-Borrowed, UAF & Double-Free):
    If caller passes `.borrowed` on a unique live object (`rc = 1`) but callee treats it as `.owned`:
    (a) strict borrow-guarded execution fails immediately with `MemError.dropWhileBorrowed`, and
    (b) raw/unchecked execution lets callee drop `rc` to `0`, causing BOTH `useAfterFree` on
        caller's post-call read AND `doubleFree` on caller's post-call drop. -/
theorem mismatch_borrowed_to_owned_causes_uaf_and_double_free
    (obj : ObjId) (h : HeapObj) (huniq : h.rc = 1) :
    execBoundaryCall obj .borrowed .owned h = .error (.dropWhileBorrowed obj) ∧
    (∃ hFreed,
      (callerEnter obj .borrowed h >>= calleeExecRaw obj .owned) = .ok hFreed ∧
      hFreed.rc = 0 ∧
      callerPostRead obj .borrowed hFreed = .error (.useAfterFree obj) ∧
      callerPostDrop obj .borrowed hFreed = .error (.doubleFree obj)) := by
  constructor
  · simp [execBoundaryCall, Bind.bind, Except.bind, callerEnter, calleeExecStrict, huniq]
  · refine ⟨{ h with rc := 0, activeBorrows := h.activeBorrows + 1, rcOps := h.rcOps + 1 }, ?_, rfl, ?_, ?_⟩
    · simp [Bind.bind, Except.bind, callerEnter, calleeExecRaw, huniq]
    · simp [callerPostRead]
    · simp [callerPostDrop]

/-- Theorem 12 (Hazard: Owned-to-Borrowed Mismatch -> Deterministic Perceus RC Leak):
    If caller passes `.owned` (transferring ownership) but callee treats it as `.borrowed`
    (never dropping), the object's reference count is never decremented (`finalRc = h.rc ≠ h.rc - 1`). -/
theorem mismatch_owned_to_borrowed_causes_rc_leak
    (obj : ObjId) (h : HeapObj) (hlive : h.rc ≥ 1) :
    execFullLifecycle obj .owned .borrowed h = .ok h ∧ h.rc ≠ h.rc - 1 := by
  have hne : h.rc ≠ 0 := by omega
  constructor
  · simp [execFullLifecycle, execBoundaryCall, Bind.bind, Except.bind,
          callerEnter, calleeExecStrict, callerPostRead, callerPostDrop, hne]
  · omega

/-- Flip the parameter mode at index `k` in a mode list. -/
def flipModeAt : List ParamMode → Nat → List ParamMode
  | [], _ => []
  | m :: rest, 0 => m.flip :: rest
  | m :: rest, k + 1 => m :: flipModeAt rest k

theorem flipModeAt_length (ms : List ParamMode) (k : Nat) :
    (flipModeAt ms k).length = ms.length := by
  induction ms generalizing k with
  | nil => simp [flipModeAt]
  | cons _ _ ih =>
    cases k with
    | zero => simp [flipModeAt]
    | succ k' => simp [flipModeAt, ih k']

theorem flipModeAt_ne_self (ms : List ParamMode) {k : Nat} (hk : k < ms.length) :
    flipModeAt ms k ≠ ms := by
  induction ms generalizing k with
  | nil => simp at hk
  | cons m rest ih =>
    cases k with
    | zero =>
      cases m <;> simp [flipModeAt]
    | succ k' =>
      simp only [List.length_cons] at hk
      intro heq
      simp only [flipModeAt, List.cons.injEq] at heq
      exact ih (by omega) heq.2

/-- Theorem 13 (Fail-Closed Rejection of Any Single-Bit Flip):
    Flipping ANY single parameter's ownership mode at index `k < arity` strictly alters
    `encodeMask`, causing `zabiBorrowMaskCompat` to return `false` and `execZabiCall`
    to reject fail-closed with `MemError.abiMismatch`. -/
theorem zabi_gate_rejects_any_single_bit_flip
    (caller : ZabiCallSite) (callee : ZabiExportDesc) (args : List ObjId) (hp : Heap)
    {k : Nat} (hk : k < caller.modes.length)
    (hCaller : DescriptorWellEncoded caller.arity caller.borrowMask caller.modes)
    (hCallee : DescriptorWellEncoded callee.arity callee.borrowMask callee.modes)
    (hFlipped : callee.modes = flipModeAt caller.modes k) :
    zabiBorrowMaskCompat caller callee = false ∧
    execZabiCall caller callee args hp = .error .abiMismatch := by
  have hneModes : callee.modes ≠ caller.modes := by
    rw [hFlipped]
    exact flipModeAt_ne_self caller.modes hk
  have hfalse : zabiBorrowMaskCompat caller callee = false := by
    cases hc : zabiBorrowMaskCompat caller callee with
    | false => rfl
    | true =>
      have hEq := ((zabiCompat_iff_bit_for_bit_modes caller callee hCaller hCallee).mp hc).2.2.2.2
      exact False.elim (hneModes hEq.symm)
  exact ⟨hfalse, by simp only [execZabiCall, hfalse, Bool.false_eq_true, ite_false]⟩

/-- Theorem 14 (Fail-Closed Rejection of Version, Context, or Arity Skew):
    Any mismatch in `abiVersion`, `ctxId`, or `arity` causes `zabiBorrowMaskCompat` to fail
    and `execZabiCall` to return `MemError.abiMismatch`. -/
theorem zabi_gate_rejects_header_skew
    (caller : ZabiCallSite) (callee : ZabiExportDesc) (args : List ObjId) (hp : Heap)
    (hSkew : caller.abiVersion ≠ ZABI_V1 ∨ callee.abiVersion ≠ ZABI_V1 ∨
             caller.ctxId ≠ callee.ctxId ∨ caller.arity ≠ callee.arity) :
    zabiBorrowMaskCompat caller callee = false ∧
    execZabiCall caller callee args hp = .error .abiMismatch := by
  have hfalse : zabiBorrowMaskCompat caller callee = false := by
    cases hc : zabiBorrowMaskCompat caller callee with
    | false => rfl
    | true =>
      simp only [zabiBorrowMaskCompat, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩
      rcases hSkew with h | h | h | h
      · exact False.elim (h h1)
      · exact False.elim (h h2)
      · exact False.elim (h h3)
      · exact False.elim (h h4)
  exact ⟨hfalse, by simp only [execZabiCall, hfalse, Bool.false_eq_true, ite_false]⟩

/-! ## Part 6: Concrete Machine-Checked Witnesses (Positive & Rejection) -/

private def sampleCallerSig : ZabiCallSite :=
  { abiVersion := ZABI_V1
  , ctxId := 42
  , arity := 4
  , borrowMask := 5  -- 0b0101: [borrowed, owned, borrowed, owned]
  , modes := [.borrowed, .owned, .borrowed, .owned] }

private def sampleCalleeGood : ZabiExportDesc :=
  { abiVersion := ZABI_V1
  , ctxId := 42
  , arity := 4
  , borrowMask := 5  -- 0b0101: exact match
  , modes := [.borrowed, .owned, .borrowed, .owned] }

private def sampleCalleeSkewed : ZabiExportDesc :=
  { abiVersion := ZABI_V1
  , ctxId := 42
  , arity := 4
  , borrowMask := 4  -- 0b0100: bit 0 flipped (callee expects owned, caller passes borrowed!)
  , modes := [.owned, .owned, .borrowed, .owned] }

theorem witness_sample_masks_encoded :
    encodeMask sampleCallerSig.modes = 5 ∧ encodeMask sampleCalleeSkewed.modes = 4 := by
  decide

theorem witness_good_zabi_call_accepted :
    zabiBorrowMaskCompat sampleCallerSig sampleCalleeGood = true := by
  decide

theorem witness_skewed_zabi_call_rejected :
    zabiBorrowMaskCompat sampleCallerSig sampleCalleeSkewed = false := by
  decide

end ZedVerify.ZabiBorrowMaskSound
