/-
  W104 ZABI W^X RO-Thunk Slot Binding Soundness and Monotonicity Proof
  Zero-trust standalone Lean 4 formalization (`Init` only, zero imports, zero axioms).

  Models the ZABI W^X RO-thunk slot binding state machine:
  1. Strict `W^X` invariant (`¬(writable ∧ executable)`) on both the thunk code page
     and the companion slot table across all reachable states and arbitrary operation traces.
  2. Monotonic lifecycle transition `Writable (RW) -> Executable-RO (RX)` with
     irreversible phase ordering (`phaseLe`), monotonic `lockEpoch`, and monotonic `writeCount`.
  3. Complete rejection of all post-lock mutations (`bindSlot`, `patchCode`, double `lockExecRo`,
     and writable `mprotect` downgrades) with exact slot-table and write-counter immutability
     across arbitrary post-lock traces.
  4. Dispatch soundness: indirect thunk dispatch succeeds only after `Executable-RO` locking
     on a sealed slot with matching ABI hash and non-zero target address, while leaving state
     purely read-only.
  5. Positive end-to-end witness and negative-control counterexamples confirming each guard
     is non-vacuous and necessary.
-/

namespace ZedVerify.W104ZabiWxThunkSound

/-- Hardware page protection bits `(R, W, X)`. -/
structure Perm where
  readable : Bool
  writable : Bool
  executable : Bool
  deriving DecidableEq, Repr

def permNone : Perm := ⟨false, false, false⟩
def permR    : Perm := ⟨true,  false, false⟩
def permRW   : Perm := ⟨true,  true,  false⟩
def permRX   : Perm := ⟨true,  false, true⟩
def permRWX  : Perm := ⟨true,  true,  true⟩

/-- `W^X` safety predicate on a page protection bitmask: never simultaneously W and X. -/
def WxValid (p : Perm) : Prop :=
  ¬(p.writable = true ∧ p.executable = true)

/-- Executable boolean decision procedure for `W^X`. -/
def wxValidBool (p : Perm) : Bool :=
  !(p.writable && p.executable)

theorem wxValidBool_iff (p : Perm) : wxValidBool p = true ↔ WxValid p := by
  cases p with
  | mk r w x =>
    cases w <;> cases x <;> simp [wxValidBool, WxValid]

theorem permNone_wx : WxValid permNone := by
  intro h
  exact Bool.noConfusion h.1

theorem permR_wx : WxValid permR := by
  intro h
  exact Bool.noConfusion h.1

theorem permRW_wx : WxValid permRW := by
  intro h
  exact Bool.noConfusion h.2

theorem permRX_wx : WxValid permRX := by
  intro h
  exact Bool.noConfusion h.1

theorem permRWX_not_wx : ¬ WxValid permRWX := by
  intro h
  exact h ⟨rfl, rfl⟩

/-- Monotonic lifecycle phase for a W^X RO-thunk region. -/
inductive ThunkPhase where
  | writable
  | lockedExecRo
  deriving DecidableEq, Repr

/-- Numeric rank witnessing the linear phase lattice `writable < lockedExecRo`. -/
def phaseRank : ThunkPhase → Nat
  | .writable     => 0
  | .lockedExecRo => 1

/-- Monotonic phase ordering: once `lockedExecRo`, never reverts to `writable`. -/
def phaseLe (p₁ p₂ : ThunkPhase) : Prop :=
  phaseRank p₁ ≤ phaseRank p₂

theorem phaseLe_refl (p : ThunkPhase) : phaseLe p p :=
  Nat.le_refl (phaseRank p)

theorem phaseLe_trans {p₁ p₂ p₃ : ThunkPhase}
    (h₁₂ : phaseLe p₁ p₂) (h₂₃ : phaseLe p₂ p₃) : phaseLe p₁ p₃ :=
  Nat.le_trans h₁₂ h₂₃

theorem phaseLe_antisymm {p₁ p₂ : ThunkPhase}
    (h₁₂ : phaseLe p₁ p₂) (h₂₁ : phaseLe p₂ p₁) : p₁ = p₂ := by
  cases p₁ <;> cases p₂
  · rfl
  · simp [phaseLe, phaseRank] at h₂₁
  · simp [phaseLe, phaseRank] at h₁₂
  · rfl

theorem phaseLe_iff (p₁ p₂ : ThunkPhase) :
    phaseLe p₁ p₂ ↔ (p₁ = .lockedExecRo → p₂ = .lockedExecRo) := by
  cases p₁ <;> cases p₂ <;> simp [phaseLe, phaseRank]

/-- Canonical thunk code-page protection for each phase (`RW -> RX`). -/
def canonicalCodePerm : ThunkPhase → Perm
  | .writable     => permRW
  | .lockedExecRo => permRX

/-- Canonical slot-table protection for each phase (`RW -> R`). -/
def canonicalSlotPerm : ThunkPhase → Perm
  | .writable     => permRW
  | .lockedExecRo => permR

theorem canonicalCodePerm_wx (ph : ThunkPhase) : WxValid (canonicalCodePerm ph) := by
  cases ph
  · exact permRW_wx
  · exact permRX_wx

theorem canonicalSlotPerm_wx (ph : ThunkPhase) : WxValid (canonicalSlotPerm ph) := by
  cases ph
  · exact permRW_wx
  · exact permR_wx

/-- Lifecycle state of an individual RO-thunk slot. -/
inductive SlotState where
  | unbound
  | bound
  | sealed
  deriving DecidableEq, Repr

/-- Numeric rank for per-slot monotonicity (`unbound < bound < sealed`). -/
def slotRank : SlotState → Nat
  | .unbound => 0
  | .bound   => 1
  | .sealed  => 2

def slotLe (s₁ s₂ : SlotState) : Prop :=
  slotRank s₁ ≤ slotRank s₂

theorem slotLe_refl (s : SlotState) : slotLe s s :=
  Nat.le_refl (slotRank s)

theorem slotLe_trans {s₁ s₂ s₃ : SlotState}
    (h₁₂ : slotLe s₁ s₂) (h₂₃ : slotLe s₂ s₃) : slotLe s₁ s₃ :=
  Nat.le_trans h₁₂ h₂₃

/-- Single RO-thunk slot entry binding an ABI hash, target address, and thunk code word. -/
structure ThunkSlot where
  abiHash : Nat
  targetAddr : Nat
  codeWord : Nat
  state : SlotState
  deriving DecidableEq, Repr

def emptySlot : ThunkSlot :=
  { abiHash := 0, targetAddr := 0, codeWord := 0, state := .unbound }

/-- Seal a single slot upon transitioning from `writable` to `lockedExecRo`. -/
def sealSlot (s : ThunkSlot) : ThunkSlot :=
  match s.state with
  | .bound   => { s with state := .sealed }
  | .unbound => s
  | .sealed  => s

theorem sealSlot_monotonic (s : ThunkSlot) : slotLe s.state (sealSlot s).state := by
  cases hs : s.state <;> simp [sealSlot, hs, slotLe, slotRank]

theorem sealSlot_preserves_binding (s : ThunkSlot) :
    (sealSlot s).abiHash = s.abiHash ∧
    (sealSlot s).targetAddr = s.targetAddr ∧
    (sealSlot s).codeWord = s.codeWord := by
  cases hs : s.state <;> simp [sealSlot, hs]

/-- Pointwise slot-table update helper. -/
def updateSlot (slots : Nat → ThunkSlot) (idx : Nat) (val : ThunkSlot) : Nat → ThunkSlot :=
  fun i => if i = idx then val else slots i

theorem updateSlot_same (slots : Nat → ThunkSlot) (idx : Nat) (val : ThunkSlot) :
    updateSlot slots idx val idx = val := by
  simp [updateSlot]

theorem updateSlot_other (slots : Nat → ThunkSlot) (idx other : Nat) (val : ThunkSlot)
    (hne : other ≠ idx) :
    updateSlot slots idx val other = slots other := by
  simp [updateSlot, hne]

/-- Abstract state of a ZABI W^X RO-thunk binding table. -/
structure WxThunkState where
  phase : ThunkPhase
  codePerm : Perm
  slotPerm : Perm
  slots : Nat → ThunkSlot
  writeCount : Nat
  lockEpoch : Nat

/-- Initial loader state: writable (`RW`), non-executable, zero bound slots. -/
def initState : WxThunkState :=
  { phase := .writable
  , codePerm := permRW
  , slotPerm := permRW
  , slots := fun _ => emptySlot
  , writeCount := 0
  , lockEpoch := 0
  }

/-- Fail-closed error variants for guarded W^X RO-thunk operations. -/
inductive ThunkErr where
  | alreadyLocked
  | postLockMutation
  | wxViolation
  | invalidTarget
  | invalidAbiHash
  | unsealedDispatch
  | unboundSlot
  | abiMismatch
  | notWritable
  | downgradeForbidden
  deriving DecidableEq, Repr

/-- Guarded operations on the W^X RO-thunk slot binding table. -/
inductive ThunkOp where
  | bindSlot (idx : Nat) (abiHash : Nat) (targetAddr : Nat) (codeWord : Nat)
  | patchCode (idx : Nat) (newWord : Nat)
  | lockExecRo
  | mprotectCode (newPerm : Perm)
  | mprotectSlots (newPerm : Perm)
  | dispatch (idx : Nat) (expectedAbiHash : Nat)
  deriving DecidableEq, Repr

/-- Guarded single-step operational semantics returning explicit errors on policy violations. -/
def stepResult (st : WxThunkState) (op : ThunkOp) : Except ThunkErr WxThunkState :=
  match op with
  | .bindSlot idx abiHash targetAddr codeWord =>
      if st.phase == .lockedExecRo then
        .error .postLockMutation
      else if !(st.codePerm.writable && st.slotPerm.writable) then
        .error .notWritable
      else if abiHash == 0 then
        .error .invalidAbiHash
      else if targetAddr == 0 then
        .error .invalidTarget
      else
        let newSlot : ThunkSlot :=
          { abiHash := abiHash, targetAddr := targetAddr, codeWord := codeWord, state := .bound }
        .ok { st with
          slots := updateSlot st.slots idx newSlot
          writeCount := st.writeCount + 1
        }
  | .patchCode idx newWord =>
      if st.phase == .lockedExecRo then
        .error .postLockMutation
      else if !st.codePerm.writable then
        .error .notWritable
      else
        let cur := st.slots idx
        match cur.state with
        | .unbound => .error .unboundSlot
        | .sealed  => .error .postLockMutation
        | .bound   =>
            .ok { st with
              slots := updateSlot st.slots idx { cur with codeWord := newWord }
              writeCount := st.writeCount + 1
            }
  | .lockExecRo =>
      if st.phase == .lockedExecRo then
        .error .alreadyLocked
      else
        .ok { st with
          phase := .lockedExecRo
          codePerm := permRX
          slotPerm := permR
          slots := fun i => sealSlot (st.slots i)
          lockEpoch := st.lockEpoch + 1
        }
  | .mprotectCode newPerm =>
      if !wxValidBool newPerm then
        .error .wxViolation
      else if st.phase == .lockedExecRo && newPerm.writable then
        .error .postLockMutation
      else if st.phase == .writable && newPerm.executable then
        .error .downgradeForbidden
      else
        .ok { st with codePerm := newPerm }
  | .mprotectSlots newPerm =>
      if !wxValidBool newPerm then
        .error .wxViolation
      else if newPerm.executable then
        .error .wxViolation
      else if st.phase == .lockedExecRo && newPerm.writable then
        .error .postLockMutation
      else
        .ok { st with slotPerm := newPerm }
  | .dispatch idx expectedAbiHash =>
      if st.phase != .lockedExecRo then
        .error .unsealedDispatch
      else if !st.codePerm.executable || st.codePerm.writable then
        .error .unsealedDispatch
      else
        let cur := st.slots idx
        if cur.state != .sealed then
          .error .unboundSlot
        else if cur.abiHash != expectedAbiHash then
          .error .abiMismatch
        else if cur.targetAddr == 0 then
          .error .invalidTarget
        else
          .ok st

/-- Total single-step transition: accepted operations update state, rejected ones are no-ops. -/
def step (st : WxThunkState) (op : ThunkOp) : WxThunkState :=
  match stepResult st op with
  | .ok st'   => st'
  | .error _  => st

/-- Multi-step trace execution over a finite list of operations. -/
def runTrace (st : WxThunkState) (ops : List ThunkOp) : WxThunkState :=
  ops.foldl step st

theorem runTrace_nil (st : WxThunkState) : runTrace st [] = st := rfl

theorem runTrace_cons (st : WxThunkState) (op : ThunkOp) (ops : List ThunkOp) :
    runTrace st (op :: ops) = runTrace (step st op) ops := rfl

/-- Full safety invariant for the W^X RO-thunk slot binding state machine. -/
structure WxThunkSafe (st : WxThunkState) : Prop where
  codeWx : WxValid st.codePerm
  slotWx : WxValid st.slotPerm
  slotNeverExec : st.slotPerm.executable = false
  lockedCodeRo : st.phase = .lockedExecRo → st.codePerm.writable = false
  lockedSlotRo : st.phase = .lockedExecRo → st.slotPerm.writable = false
  writableNotExec : st.phase = .writable → st.codePerm.executable = false
  sealedOnlyWhenLocked : ∀ idx, (st.slots idx).state = .sealed → st.phase = .lockedExecRo
  boundValid : ∀ idx, (st.slots idx).state ≠ .unbound →
    (st.slots idx).targetAddr ≠ 0 ∧ (st.slots idx).abiHash ≠ 0

theorem initState_safe : WxThunkSafe initState where
  codeWx := permRW_wx
  slotWx := permRW_wx
  slotNeverExec := rfl
  lockedCodeRo := fun h => ThunkPhase.noConfusion h
  lockedSlotRo := fun h => ThunkPhase.noConfusion h
  writableNotExec := fun _ => rfl
  sealedOnlyWhenLocked := fun _ h => SlotState.noConfusion h
  boundValid := fun _ h => False.elim (h rfl)

/-- Helper: `stepResult` returning `.ok st'` always preserves `WxThunkSafe`. -/
theorem stepResult_preserves_safe (st st' : WxThunkState) (op : ThunkOp)
    (hs : WxThunkSafe st) (hok : stepResult st op = .ok st') :
    WxThunkSafe st' := by
  cases op with
  | bindSlot idx abiHash targetAddr codeWord =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · rename_i _ _ hHashNeZero hTargetNeZero
              cases hok
              have hHashNz : abiHash ≠ 0 := by
                intro hz
                exact hHashNeZero (by simp [hz])
              have hTargetNz : targetAddr ≠ 0 := by
                intro hz
                exact hTargetNeZero (by simp [hz])
              refine ⟨hs.codeWx, hs.slotWx, hs.slotNeverExec, hs.lockedCodeRo, hs.lockedSlotRo,
                hs.writableNotExec, ?_, ?_⟩
              · intro i hi
                by_cases hEq : i = idx
                · subst hEq
                  simp [updateSlot] at hi
                · simp [updateSlot, hEq] at hi
                  exact hs.sealedOnlyWhenLocked i hi
              · intro i hi
                by_cases hEq : i = idx
                · subst hEq
                  simp [updateSlot]
                  exact ⟨hTargetNz, hHashNz⟩
                · simp [updateSlot, hEq] at hi ⊢
                  exact hs.boundValid i hi
  | patchCode idx newWord =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · cases hCur : (st.slots idx).state with
          | unbound =>
              simp [hCur] at hok
          | sealed =>
              simp [hCur] at hok
          | bound =>
              simp [hCur] at hok
              cases hok
              refine ⟨hs.codeWx, hs.slotWx, hs.slotNeverExec, hs.lockedCodeRo, hs.lockedSlotRo,
                hs.writableNotExec, ?_, ?_⟩
              · intro i hi
                by_cases hEq : i = idx
                · subst hEq
                  simp [updateSlot] at hi
                · simp [updateSlot, hEq] at hi
                  exact hs.sealedOnlyWhenLocked i hi
              · intro i hi
                by_cases hEq : i = idx
                · subst hEq
                  simp [updateSlot]
                  exact hs.boundValid i (by simp [hCur])
                · simp [updateSlot, hEq] at hi ⊢
                  exact hs.boundValid i hi
  | lockExecRo =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · cases hok
        refine ⟨permRX_wx, permR_wx, rfl, fun _ => rfl, fun _ => rfl,
          fun h => ThunkPhase.noConfusion h, fun _ _ => rfl, ?_⟩
        intro i hi
        have hOrig : (st.slots i).state ≠ .unbound := by
          intro hUnb
          simp [sealSlot, hUnb] at hi
        have hPres := sealSlot_preserves_binding (st.slots i)
        have hB := hs.boundValid i hOrig
        exact ⟨by rw [hPres.2.1]; exact hB.1, by rw [hPres.1]; exact hB.2⟩
  | mprotectCode newPerm =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i hWxNotFalse hNotLockedW hNotWritableX
            cases hok
            have hWxBool : wxValidBool newPerm = true := by
              cases h : wxValidBool newPerm
              · exact False.elim (hWxNotFalse (by simp [h]))
              · rfl
            have hWx : WxValid newPerm := (wxValidBool_iff newPerm).mp hWxBool
            refine ⟨hWx, hs.slotWx, hs.slotNeverExec, ?_, hs.lockedSlotRo, ?_,
              hs.sealedOnlyWhenLocked, hs.boundValid⟩
            · intro hLocked
              dsimp at hLocked
              cases hw : newPerm.writable
              · rfl
              · exact False.elim (hNotLockedW (by simp [hLocked, hw]))
            · intro hWritable
              dsimp at hWritable
              cases hx : newPerm.executable
              · rfl
              · exact False.elim (hNotWritableX (by simp [hWritable, hx]))
  | mprotectSlots newPerm =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i hWxNotFalse hNotExec hNotLockedW
            cases hok
            have hWxBool : wxValidBool newPerm = true := by
              cases h : wxValidBool newPerm
              · exact False.elim (hWxNotFalse (by simp [h]))
              · rfl
            have hWx : WxValid newPerm := (wxValidBool_iff newPerm).mp hWxBool
            have hExecFalse : newPerm.executable = false := by
              cases hx : newPerm.executable
              · rfl
              · exact False.elim (hNotExec hx)
            refine ⟨hs.codeWx, hWx, hExecFalse, hs.lockedCodeRo, ?_, hs.writableNotExec,
              hs.sealedOnlyWhenLocked, hs.boundValid⟩
            intro hLocked
            dsimp at hLocked
            cases hw : newPerm.writable
            · rfl
            · exact False.elim (hNotLockedW (by simp [hLocked, hw]))
  | dispatch idx expectedAbiHash =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · cases hok
                exact hs

theorem step_preserves_safe (st : WxThunkState) (op : ThunkOp)
    (hs : WxThunkSafe st) : WxThunkSafe (step st op) := by
  unfold step
  cases h : stepResult st op with
  | ok st'  => exact stepResult_preserves_safe st st' op hs h
  | error _ => exact hs

theorem runTrace_preserves_safe (st : WxThunkState) (ops : List ThunkOp)
    (hs : WxThunkSafe st) : WxThunkSafe (runTrace st ops) := by
  induction ops generalizing st with
  | nil => exact hs
  | cons op rest ih =>
      exact ih (step st op) (step_preserves_safe st op hs)

theorem trace_from_init_safe (ops : List ThunkOp) :
    WxThunkSafe (runTrace initState ops) :=
  runTrace_preserves_safe initState ops initState_safe

theorem trace_from_init_wx_safe (ops : List ThunkOp) :
    WxValid (runTrace initState ops).codePerm ∧
    WxValid (runTrace initState ops).slotPerm :=
  let hs := trace_from_init_safe ops
  ⟨hs.codeWx, hs.slotWx⟩

/-! ### Monotonicity Theorems (`Writable -> Executable-RO`) -/

theorem stepResult_phase_monotonic (st st' : WxThunkState) (op : ThunkOp)
    (hok : stepResult st op = .ok st') :
    phaseLe st.phase st'.phase := by
  cases op with
  | bindSlot idx abiHash targetAddr codeWord =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · cases hok; exact phaseLe_refl st.phase
  | patchCode idx newWord =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · cases hCur : (st.slots idx).state <;> simp [hCur] at hok
          cases hok; exact phaseLe_refl st.phase
  | lockExecRo =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · cases hok
        cases st.phase <;> simp [phaseLe, phaseRank]
  | mprotectCode newPerm =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · cases hok; exact phaseLe_refl st.phase
  | mprotectSlots newPerm =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · cases hok; exact phaseLe_refl st.phase
  | dispatch idx expectedAbiHash =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · cases hok; exact phaseLe_refl st.phase

theorem step_phase_monotonic (st : WxThunkState) (op : ThunkOp) :
    phaseLe st.phase (step st op).phase := by
  unfold step
  cases h : stepResult st op with
  | error _ => exact phaseLe_refl st.phase
  | ok st'  => exact stepResult_phase_monotonic st st' op h

theorem runTrace_phase_monotonic (st : WxThunkState) (ops : List ThunkOp) :
    phaseLe st.phase (runTrace st ops).phase := by
  induction ops generalizing st with
  | nil => exact phaseLe_refl st.phase
  | cons op rest ih =>
      exact phaseLe_trans (step_phase_monotonic st op) (ih (step st op))

theorem locked_never_reverts_to_writable (st : WxThunkState) (ops : List ThunkOp)
    (hl : st.phase = .lockedExecRo) :
    (runTrace st ops).phase = .lockedExecRo :=
  (phaseLe_iff st.phase (runTrace st ops).phase).mp (runTrace_phase_monotonic st ops) hl

theorem stepResult_lockEpoch_monotonic (st st' : WxThunkState) (op : ThunkOp)
    (hok : stepResult st op = .ok st') :
    st.lockEpoch ≤ st'.lockEpoch := by
  cases op with
  | bindSlot idx abiHash targetAddr codeWord =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · cases hok; exact Nat.le_refl st.lockEpoch
  | patchCode idx newWord =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · cases hCur : (st.slots idx).state <;> simp [hCur] at hok
          cases hok; exact Nat.le_refl st.lockEpoch
  | lockExecRo =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · cases hok; exact Nat.le_succ st.lockEpoch
  | mprotectCode newPerm =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · cases hok; exact Nat.le_refl st.lockEpoch
  | mprotectSlots newPerm =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · cases hok; exact Nat.le_refl st.lockEpoch
  | dispatch idx expectedAbiHash =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · cases hok; exact Nat.le_refl st.lockEpoch

theorem step_lockEpoch_monotonic (st : WxThunkState) (op : ThunkOp) :
    st.lockEpoch ≤ (step st op).lockEpoch := by
  unfold step
  cases h : stepResult st op with
  | error _ => exact Nat.le_refl st.lockEpoch
  | ok st'  => exact stepResult_lockEpoch_monotonic st st' op h

theorem stepResult_writeCount_monotonic (st st' : WxThunkState) (op : ThunkOp)
    (hok : stepResult st op = .ok st') :
    st.writeCount ≤ st'.writeCount := by
  cases op with
  | bindSlot idx abiHash targetAddr codeWord =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · cases hok; exact Nat.le_succ st.writeCount
  | patchCode idx newWord =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · cases hCur : (st.slots idx).state <;> simp [hCur] at hok
          cases hok; exact Nat.le_succ st.writeCount
  | lockExecRo =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · cases hok; exact Nat.le_refl st.writeCount
  | mprotectCode newPerm =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · cases hok; exact Nat.le_refl st.writeCount
  | mprotectSlots newPerm =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · cases hok; exact Nat.le_refl st.writeCount
  | dispatch idx expectedAbiHash =>
      dsimp [stepResult] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · cases hok; exact Nat.le_refl st.writeCount

theorem step_writeCount_monotonic (st : WxThunkState) (op : ThunkOp) :
    st.writeCount ≤ (step st op).writeCount := by
  unfold step
  cases h : stepResult st op with
  | error _ => exact Nat.le_refl st.writeCount
  | ok st'  => exact stepResult_writeCount_monotonic st st' op h

/-- Locking from `writable` performs the exact `RW -> Executable-RO` transition and seals all bound slots. -/
theorem lockExecRo_transitions_writable_to_exec_ro (st : WxThunkState)
    (hw : st.phase = .writable) :
    ∃ st',
      stepResult st .lockExecRo = .ok st' ∧
      st'.phase = .lockedExecRo ∧
      st'.codePerm = permRX ∧
      st'.slotPerm = permR ∧
      st'.codePerm.executable = true ∧
      st'.codePerm.writable = false ∧
      st'.slotPerm.writable = false ∧
      st'.slotPerm.executable = false ∧
      st'.lockEpoch = st.lockEpoch + 1 ∧
      ∀ idx, (st.slots idx).state = .bound →
        (st'.slots idx).state = .sealed ∧
        (st'.slots idx).abiHash = (st.slots idx).abiHash ∧
        (st'.slots idx).targetAddr = (st.slots idx).targetAddr ∧
        (st'.slots idx).codeWord = (st.slots idx).codeWord := by
  refine ⟨{ st with
    phase := .lockedExecRo
    codePerm := permRX
    slotPerm := permR
    slots := fun i => sealSlot (st.slots i)
    lockEpoch := st.lockEpoch + 1
  }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [stepResult, hw]
  · intro idx hb
    simp [sealSlot, hb]

/-! ### Post-Lock Mutation Rejection & Immutability Theorems -/

theorem post_lock_bindSlot_rejected (st : WxThunkState) (idx abiHash targetAddr codeWord : Nat)
    (hl : st.phase = .lockedExecRo) :
    stepResult st (.bindSlot idx abiHash targetAddr codeWord) = .error .postLockMutation := by
  simp [stepResult, hl]

theorem post_lock_patchCode_rejected (st : WxThunkState) (idx newWord : Nat)
    (hl : st.phase = .lockedExecRo) :
    stepResult st (.patchCode idx newWord) = .error .postLockMutation := by
  simp [stepResult, hl]

theorem post_lock_relock_rejected (st : WxThunkState)
    (hl : st.phase = .lockedExecRo) :
    stepResult st .lockExecRo = .error .alreadyLocked := by
  simp [stepResult, hl]

theorem post_lock_mprotectCode_writable_rejected (st : WxThunkState) (newPerm : Perm)
    (hl : st.phase = .lockedExecRo) (hw : newPerm.writable = true) :
    ∃ e, stepResult st (.mprotectCode newPerm) = .error e := by
  dsimp [stepResult]
  cases wxValidBool newPerm with
  | false => exact ⟨.wxViolation, by simp⟩
  | true  => exact ⟨.postLockMutation, by simp [hl, hw]⟩

theorem post_lock_mprotectSlots_writable_rejected (st : WxThunkState) (newPerm : Perm)
    (hl : st.phase = .lockedExecRo) (hw : newPerm.writable = true) :
    ∃ e, stepResult st (.mprotectSlots newPerm) = .error e := by
  dsimp [stepResult]
  cases wxValidBool newPerm with
  | false => exact ⟨.wxViolation, by simp⟩
  | true  =>
      cases newPerm.executable with
      | true  => exact ⟨.wxViolation, by simp⟩
      | false => exact ⟨.postLockMutation, by simp [hl, hw]⟩

/-- After `lockedExecRo`, no single operation can alter `slots`, `writeCount`, or `lockEpoch`. -/
theorem post_lock_immutable_step (st : WxThunkState) (op : ThunkOp)
    (hl : st.phase = .lockedExecRo) :
    (step st op).slots = st.slots ∧
    (step st op).writeCount = st.writeCount ∧
    (step st op).lockEpoch = st.lockEpoch := by
  unfold step
  cases h : stepResult st op with
  | error _ => exact ⟨rfl, rfl, rfl⟩
  | ok st' =>
      cases op with
      | bindSlot idx abiHash targetAddr codeWord =>
          rw [post_lock_bindSlot_rejected st idx abiHash targetAddr codeWord hl] at h
          cases h
      | patchCode idx newWord =>
          rw [post_lock_patchCode_rejected st idx newWord hl] at h
          cases h
      | lockExecRo =>
          rw [post_lock_relock_rejected st hl] at h
          cases h
      | mprotectCode newPerm =>
          dsimp [stepResult] at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h; exact ⟨rfl, rfl, rfl⟩
      | mprotectSlots newPerm =>
          dsimp [stepResult] at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h; exact ⟨rfl, rfl, rfl⟩
      | dispatch idx expectedAbiHash =>
          dsimp [stepResult] at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- After `lockedExecRo`, NO arbitrary sequence of operations can mutate any slot or write counter. -/
theorem post_lock_immutable_trace (st : WxThunkState) (ops : List ThunkOp)
    (hl : st.phase = .lockedExecRo) :
    (runTrace st ops).phase = .lockedExecRo ∧
    (runTrace st ops).slots = st.slots ∧
    (runTrace st ops).writeCount = st.writeCount ∧
    (runTrace st ops).lockEpoch = st.lockEpoch := by
  induction ops generalizing st with
  | nil => exact ⟨hl, rfl, rfl, rfl⟩
  | cons op rest ih =>
      have hStepPhase : (step st op).phase = .lockedExecRo :=
        (phaseLe_iff st.phase (step st op).phase).mp (step_phase_monotonic st op) hl
      have hStepImm := post_lock_immutable_step st op hl
      have hRest := ih (step st op) hStepPhase
      exact ⟨hRest.1, hRest.2.1.trans hStepImm.1, hRest.2.2.1.trans hStepImm.2.1,
        hRest.2.2.2.trans hStepImm.2.2⟩

/-! ### Dispatch Soundness Theorems -/

theorem dispatch_before_lock_rejected (st : WxThunkState) (idx expectedAbiHash : Nat)
    (hw : st.phase = .writable) :
    stepResult st (.dispatch idx expectedAbiHash) = .error .unsealedDispatch := by
  simp [stepResult, hw]

theorem dispatch_requires_locked_exec_ro (st st' : WxThunkState) (idx expectedAbiHash : Nat)
    (hok : stepResult st (.dispatch idx expectedAbiHash) = .ok st') :
    st.phase = .lockedExecRo ∧
    st.codePerm.executable = true ∧
    st.codePerm.writable = false ∧
    (st.slots idx).state = .sealed ∧
    (st.slots idx).abiHash = expectedAbiHash ∧
    (st.slots idx).targetAddr ≠ 0 ∧
    st' = st := by
  dsimp [stepResult] at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i hPh hPerm hSeal hHash hTarget
            cases hok
            have hLocked : st.phase = .lockedExecRo := by
              cases hp : st.phase
              · exact False.elim (hPh (by simp [hp]))
              · rfl
            have hExec : st.codePerm.executable = true := by
              cases hx : st.codePerm.executable
              · exact False.elim (hPerm (by simp [hx]))
              · rfl
            have hNotW : st.codePerm.writable = false := by
              cases hw : st.codePerm.writable
              · rfl
              · exact False.elim (hPerm (by simp [hw]))
            have hSealed : (st.slots idx).state = .sealed := by
              cases hs : (st.slots idx).state
              · exact False.elim (hSeal (by simp [hs]))
              · exact False.elim (hSeal (by simp [hs]))
              · rfl
            have hHashEq : (st.slots idx).abiHash = expectedAbiHash := by
              by_cases heq : (st.slots idx).abiHash = expectedAbiHash
              · exact heq
              · exact False.elim (hHash (by simp [heq]))
            have hTargetNz : (st.slots idx).targetAddr ≠ 0 := by
              intro hz
              exact hTarget (by simp [hz])
            exact ⟨hLocked, hExec, hNotW, hSealed, hHashEq, hTargetNz, rfl⟩

/-! ### Positive End-to-End Witness & Negative Controls -/

/-- Positive witness: bind slot 0 while writable, lock to Executable-RO, then dispatch cleanly. -/
theorem witness_bind_lock_dispatch :
    let st1 := step initState (.bindSlot 0 0xA1B2 0x10000 0xD61F0200)
    let st2 := step st1 .lockExecRo
    st1.phase = .writable ∧
    st2.phase = .lockedExecRo ∧
    st2.codePerm = permRX ∧
    st2.slotPerm = permR ∧
    stepResult st2 (.dispatch 0 0xA1B2) = .ok st2 ∧
    (st2.slots 0).targetAddr = 0x10000 ∧
    (st2.slots 0).codeWord = 0xD61F0200 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative control 1: requesting RWX code permissions is rejected with `.wxViolation`. -/
theorem neg_rwx_code_rejected (st : WxThunkState) :
    stepResult st (.mprotectCode permRWX) = .error .wxViolation := by
  simp [stepResult, wxValidBool, permRWX]

/-- Negative control 2: requesting executable slot table permissions is rejected with `.wxViolation`. -/
theorem neg_exec_slots_rejected (st : WxThunkState) :
    stepResult st (.mprotectSlots permRX) = .error .wxViolation := by
  simp [stepResult, wxValidBool, permRX]

/-- Negative control 3: post-lock `bindSlot` and `patchCode` attempts are rejected and leave slot 0 unchanged. -/
theorem neg_post_lock_mutations_blocked :
    let st1 := step initState (.bindSlot 0 0xA1B2 0x10000 0xD61F0200)
    let st2 := step st1 .lockExecRo
    let attackTrace : List ThunkOp :=
      [ .bindSlot 0 0xDEAD 0x99999 0xBAD00000
      , .patchCode 0 0xBAD00001
      , .mprotectCode permRW
      , .mprotectCode permRWX
      , .mprotectSlots permRW
      , .lockExecRo
      ]
    let stAfter := runTrace st2 attackTrace
    stepResult st2 (.bindSlot 0 0xDEAD 0x99999 0xBAD00000) = .error .postLockMutation ∧
    stepResult st2 (.patchCode 0 0xBAD00001) = .error .postLockMutation ∧
    stAfter.phase = .lockedExecRo ∧
    stAfter.codePerm = permRX ∧
    stAfter.slotPerm = permR ∧
    stAfter.slots 0 = st2.slots 0 ∧
    stAfter.writeCount = st2.writeCount := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative control 4: without the W^X guard, an unguarded RWX transition breaks `WxValid`. -/
theorem neg_unguarded_rwx_breaks_safety :
    ¬ WxThunkSafe { initState with codePerm := permRWX } := by
  intro h
  exact permRWX_not_wx h.codeWx

/-- Negative control 5: without the post-lock guard, an unguarded post-lock write mutates a sealed slot. -/
theorem neg_unguarded_post_lock_write_mutates_slot :
    let stLocked := step (step initState (.bindSlot 0 0xA1B2 0x10000 0xD61F0200)) .lockExecRo
    let forged := { stLocked with
      slots := updateSlot stLocked.slots 0 ⟨0xDEAD, 0x99999, 0xBAD00000, .bound⟩
    }
    (forged.slots 0).targetAddr ≠ (stLocked.slots 0).targetAddr := by
  decide

end ZedVerify.W104ZabiWxThunkSound
