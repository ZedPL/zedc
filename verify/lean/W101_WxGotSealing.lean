/-
  ZedPL ZABI v1 — Startup-Time GOT Population, `mprotect(PROT_READ)` Sealing,
  W^X Invariant, and Post-Seal Function Pointer Immutability.

  Self-contained zero-trust Lean 4 proof module (stdlib `Init` only; no Mathlib,
  fully kernel-checked with `--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.W101WxGotSealing

/-! ## Section 1: Memory Regions, Protection Bits, and ZABI v1 GOT Model -/

/-- Memory regions managed by the ZABI v1 loader and runtime. -/
inductive Region where
  | text | rodata | zedGot | data | stack | heap
  deriving DecidableEq, Repr

/-- Hardware page protection flags `(R, W, X)`. -/
structure Prot where
  r : Bool
  w : Bool
  x : Bool
  deriving DecidableEq, Repr

def protNone : Prot := ⟨false, false, false⟩
def protRead : Prot := ⟨true,  false, false⟩
def protRW   : Prot := ⟨true,  true,  false⟩
def protRX   : Prot := ⟨true,  false, true⟩
def protRWX  : Prot := ⟨true,  true,  true⟩

/-- POSIX `mprotect` bitmask encoding (`PROT_READ=1`, `PROT_WRITE=2`, `PROT_EXEC=4`). -/
def protToMask (p : Prot) : Nat :=
  (if p.r then 1 else 0) + (if p.w then 2 else 0) + (if p.x then 4 else 0)

/-- W^X predicate for a single page protection setting. -/
def wxSafe (p : Prot) : Prop := ¬(p.w = true ∧ p.x = true)

/-- Decidable W^X check used by the loader/kernel `mprotect` guard. -/
def wxSafeBool (p : Prot) : Bool := !(p.w && p.x)

theorem wxSafeBool_eq_true_iff (p : Prot) :
    wxSafeBool p = true ↔ wxSafe p := by
  cases p with
  | mk _ w x => cases w <;> cases x <;> simp [wxSafeBool, wxSafe]

/-- Lifecycle phase of the ZABI v1 Global Offset Table (`.zed_got`). -/
inductive SealPhase where
  | populating | sealed
  deriving DecidableEq, Repr

abbrev SlotId := Nat
abbrev FnPtr  := Nat

/-- Abstract ZABI v1 process state tracking page protections, sealing phase,
    required GOT slot count, and resolved function pointers. -/
structure ZabiGotState where
  slotCount : Nat
  perms     : Region → Prot
  phase     : SealPhase
  got       : SlotId → Option FnPtr

/-- Initial ZABI v1 region protections at dynamic-loader startup. -/
def initialPerms : Region → Prot
  | .text   => protRX
  | .rodata => protRead
  | .zedGot => protRW
  | .data   => protRW
  | .stack  => protRW
  | .heap   => protRW

def initialState (n : Nat) : ZabiGotState :=
  { slotCount := n, perms := initialPerms, phase := .populating, got := fun _ => none }

def updateGot (g : SlotId → Option FnPtr) (slot : SlotId) (fp : FnPtr) :
    SlotId → Option FnPtr :=
  fun i => if i = slot then some fp else g i

def updatePerms (pm : Region → Prot) (r : Region) (p : Prot) : Region → Prot :=
  fun r' => if r' = r then p else pm r'

/-- Every required GOT slot `0 .. slotCount - 1` holds a non-null function pointer. -/
def allSlotsResolved (st : ZabiGotState) : Prop :=
  ∀ i, i < st.slotCount → ∃ fp, st.got i = some fp ∧ fp ≠ 0

/-! ## Section 2: Security Invariants -/

/-- Global W^X invariant: no region is simultaneously writable and executable. -/
def WxInvariant (st : ZabiGotState) : Prop :=
  ∀ r : Region, wxSafe (st.perms r)

/-- `.zed_got` is never executable in any state. -/
def GotNonExec (st : ZabiGotState) : Prop :=
  (st.perms .zedGot).x = false

/-- `.zed_got` sealing invariant: non-executable always, and strictly `PROT_READ`
    with all required slots resolved once sealed. -/
def SealInvariant (st : ZabiGotState) : Prop :=
  GotNonExec st ∧
  (st.phase = .sealed → st.perms .zedGot = protRead ∧ allSlotsResolved st)

/-- Combined ZABI v1 loader and runtime security invariant. -/
def SystemInvariant (st : ZabiGotState) : Prop :=
  WxInvariant st ∧ SealInvariant st

/-! ## Section 3: Loader & Runtime Transition Semantics -/

inductive Action where
  | populateSlot (slot : SlotId) (fp : FnPtr)
  | sealGot
  | callGot (slot : SlotId)
  | writeMem (r : Region) (slot : SlotId) (fp : FnPtr)
  | mprotect (r : Region) (newProt : Prot)
  deriving DecidableEq, Repr

/-- Single-step guarded operational semantics (fail-closed on policy violations). -/
inductive Step : ZabiGotState → Action → ZabiGotState → Prop where
  | populateOk (st : ZabiGotState) (slot : SlotId) (fp : FnPtr)
      (hPhase : st.phase = .populating)
      (hWritable : (st.perms .zedGot).w = true)
      (hBound : slot < st.slotCount)
      (hNonNull : fp ≠ 0) :
      Step st (.populateSlot slot fp) { st with got := updateGot st.got slot fp }
  | populateReject (st : ZabiGotState) (slot : SlotId) (fp : FnPtr)
      (hDeny : ¬(st.phase = .populating ∧ (st.perms .zedGot).w = true ∧
                 slot < st.slotCount ∧ fp ≠ 0)) :
      Step st (.populateSlot slot fp) st
  | sealOk (st : ZabiGotState)
      (hPhase : st.phase = .populating)
      (hResolved : allSlotsResolved st) :
      Step st .sealGot
        { st with perms := updatePerms st.perms .zedGot protRead, phase := .sealed }
  | sealReject (st : ZabiGotState)
      (hDeny : ¬(st.phase = .populating ∧ allSlotsResolved st)) :
      Step st .sealGot st
  | callGotStep (st : ZabiGotState) (slot : SlotId) :
      Step st (.callGot slot) st
  | writeGotOk (st : ZabiGotState) (slot : SlotId) (fp : FnPtr)
      (hWritable : (st.perms .zedGot).w = true) :
      Step st (.writeMem .zedGot slot fp) { st with got := updateGot st.got slot fp }
  | writeGotFault (st : ZabiGotState) (slot : SlotId) (fp : FnPtr)
      (hNotWritable : (st.perms .zedGot).w = false) :
      Step st (.writeMem .zedGot slot fp) st
  | writeOtherRegion (st : ZabiGotState) (r : Region) (slot : SlotId) (fp : FnPtr)
      (hNe : r ≠ .zedGot) :
      Step st (.writeMem r slot fp) st
  | mprotectOk (st : ZabiGotState) (r : Region) (newProt : Prot)
      (hWx : wxSafeBool newProt = true)
      (hGotNoExec : r = .zedGot → newProt.x = false)
      (hSealLock : r = .zedGot → st.phase = .sealed → newProt = protRead) :
      Step st (.mprotect r newProt) { st with perms := updatePerms st.perms r newProt }
  | mprotectReject (st : ZabiGotState) (r : Region) (newProt : Prot)
      (hDeny : ¬(wxSafeBool newProt = true ∧
                 (r = .zedGot → newProt.x = false) ∧
                 (r = .zedGot → st.phase = .sealed → newProt = protRead))) :
      Step st (.mprotect r newProt) st

inductive Trace : ZabiGotState → List Action → ZabiGotState → Prop where
  | nil (st : ZabiGotState) : Trace st [] st
  | cons {s₁ s₂ s₃ : ZabiGotState} {a : Action} {as : List Action}
      (hStep : Step s₁ a s₂) (hRest : Trace s₂ as s₃) :
      Trace s₁ (a :: as) s₃

def Reachable (n : Nat) (st : ZabiGotState) : Prop :=
  ∃ actions : List Action, Trace (initialState n) actions st

/-! ## Section 4: W^X Invariant Proofs -/

theorem protMask_protRead : protToMask protRead = 1 := rfl
theorem protMask_protRW   : protToMask protRW   = 3 := rfl
theorem protMask_protRX   : protToMask protRX   = 5 := rfl

theorem initialState_wx (n : Nat) : WxInvariant (initialState n) := by
  intro r
  cases r <;> simp [initialState, initialPerms, protRX, protRead, protRW, wxSafe]

theorem initialState_sealInvariant (n : Nat) : SealInvariant (initialState n) :=
  ⟨rfl, fun h => by cases h⟩

theorem initialState_invariant (n : Nat) : SystemInvariant (initialState n) :=
  ⟨initialState_wx n, initialState_sealInvariant n⟩

theorem step_preserves_wx {s₁ s₂ : ZabiGotState} {a : Action}
    (hInv : WxInvariant s₁) (hStep : Step s₁ a s₂) :
    WxInvariant s₂ := by
  cases hStep with
  | populateOk _ _ _ _ _ _ => exact hInv
  | populateReject _ _ _ => exact hInv
  | sealOk _ _ =>
      intro r
      by_cases hr : r = .zedGot
      · subst hr; simp [updatePerms, protRead, wxSafe]
      · simp [updatePerms, hr]; exact hInv r
  | sealReject _ => exact hInv
  | callGotStep _ => exact hInv
  | writeGotOk _ _ _ => exact hInv
  | writeGotFault _ _ _ => exact hInv
  | writeOtherRegion _ _ _ _ => exact hInv
  | mprotectOk r newProt hWx _ _ =>
      intro r'
      by_cases hr : r' = r
      · subst hr; simp [updatePerms]; exact (wxSafeBool_eq_true_iff newProt).mp hWx
      · simp [updatePerms, hr]; exact hInv r'
  | mprotectReject _ _ _ => exact hInv

theorem trace_preserves_wx {s₁ s₂ : ZabiGotState} {as : List Action}
    (hInv : WxInvariant s₁) (hTrace : Trace s₁ as s₂) :
    WxInvariant s₂ := by
  induction hTrace with
  | nil _ => exact hInv
  | cons hStep _ ih => exact ih (step_preserves_wx hInv hStep)

/-- Main W^X Theorem: No reachable state maps any region writable and executable. -/
theorem reachable_wx {n : Nat} {st : ZabiGotState} (hReach : Reachable n st) :
    WxInvariant st := by
  rcases hReach with ⟨_, hTrace⟩
  exact trace_preserves_wx (initialState_wx n) hTrace

/-! ## Section 5: Sealing Monotonicity & Post-Seal GOT Immutability -/

theorem step_preserves_sealInvariant {s₁ s₂ : ZabiGotState} {a : Action}
    (hSeal : SealInvariant s₁) (hStep : Step s₁ a s₂) :
    SealInvariant s₂ := by
  rcases hSeal with ⟨hNoExec, hLocked⟩
  cases hStep with
  | populateOk _ _ hPhase _ _ _ =>
      exact ⟨hNoExec, fun hSealed => by rw [hPhase] at hSealed; cases hSealed⟩
  | populateReject _ _ _ => exact ⟨hNoExec, hLocked⟩
  | sealOk _ hRes =>
      exact ⟨by simp [GotNonExec, updatePerms, protRead],
             fun _ => ⟨by simp [updatePerms], hRes⟩⟩
  | sealReject _ => exact ⟨hNoExec, hLocked⟩
  | callGotStep _ => exact ⟨hNoExec, hLocked⟩
  | writeGotOk _ _ hW =>
      refine ⟨hNoExec, fun hSealed => ?_⟩
      have hPerm := (hLocked hSealed).1
      rw [hPerm] at hW
      cases hW
  | writeGotFault _ _ _ => exact ⟨hNoExec, hLocked⟩
  | writeOtherRegion _ _ _ _ => exact ⟨hNoExec, hLocked⟩
  | mprotectOk r newProt _ hGotNoExec hSealLock =>
      constructor
      · by_cases hr : r = .zedGot
        · subst hr; simp [GotNonExec, updatePerms, hGotNoExec rfl]
        · have hne : Region.zedGot ≠ r := Ne.symm hr
          simp [GotNonExec, updatePerms, hne]; exact hNoExec
      · intro hSealed
        have ⟨hPerm, hRes⟩ := hLocked hSealed
        refine ⟨?_, hRes⟩
        by_cases hr : r = .zedGot
        · subst hr; simp [updatePerms, hSealLock rfl hSealed]
        · have hne : Region.zedGot ≠ r := Ne.symm hr
          simp [updatePerms, hne, hPerm]
  | mprotectReject _ _ _ => exact ⟨hNoExec, hLocked⟩

theorem step_preserves_invariant {s₁ s₂ : ZabiGotState} {a : Action}
    (hInv : SystemInvariant s₁) (hStep : Step s₁ a s₂) :
    SystemInvariant s₂ :=
  ⟨step_preserves_wx hInv.1 hStep, step_preserves_sealInvariant hInv.2 hStep⟩

theorem trace_preserves_invariant {s₁ s₂ : ZabiGotState} {as : List Action}
    (hInv : SystemInvariant s₁) (hTrace : Trace s₁ as s₂) :
    SystemInvariant s₂ := by
  induction hTrace with
  | nil _ => exact hInv
  | cons hStep _ ih => exact ih (step_preserves_invariant hInv hStep)

theorem reachable_invariant {n : Nat} {st : ZabiGotState} (hReach : Reachable n st) :
    SystemInvariant st := by
  rcases hReach with ⟨_, hTrace⟩
  exact trace_preserves_invariant (initialState_invariant n) hTrace

/-- `.zed_got` is never executable in any reachable state. -/
theorem reachable_got_never_exec {n : Nat} {st : ZabiGotState} (hReach : Reachable n st) :
    (st.perms .zedGot).x = false :=
  (reachable_invariant hReach).2.1

/-- Sealing monotonicity (single step): once sealed, the phase never reverts. -/
theorem step_sealed_monotone {s₁ s₂ : ZabiGotState} {a : Action}
    (hSealed : s₁.phase = .sealed) (hStep : Step s₁ a s₂) :
    s₂.phase = .sealed := by
  cases hStep with
  | populateOk _ _ hPhase _ _ _ => rw [hSealed] at hPhase; cases hPhase
  | populateReject _ _ _ => exact hSealed
  | sealOk _ _ => rfl
  | sealReject _ => exact hSealed
  | callGotStep _ => exact hSealed
  | writeGotOk _ _ _ => exact hSealed
  | writeGotFault _ _ _ => exact hSealed
  | writeOtherRegion _ _ _ _ => exact hSealed
  | mprotectOk _ _ _ _ _ => exact hSealed
  | mprotectReject _ _ _ => exact hSealed

/-- Core Immutability Theorem (single step):
    Once `.zed_got` is sealed under `SealInvariant`, no step can modify any GOT entry. -/
theorem step_sealed_got_immutable {s₁ s₂ : ZabiGotState} {a : Action}
    (hSeal : SealInvariant s₁) (hSealed : s₁.phase = .sealed)
    (hStep : Step s₁ a s₂) :
    s₂.got = s₁.got := by
  cases hStep with
  | populateOk _ _ hPhase _ _ _ => rw [hSealed] at hPhase; cases hPhase
  | populateReject _ _ _ => rfl
  | sealOk _ _ => rfl
  | sealReject _ => rfl
  | callGotStep _ => rfl
  | writeGotOk _ _ hW =>
      have hPerm := (hSeal.2 hSealed).1
      rw [hPerm] at hW
      cases hW
  | writeGotFault _ _ _ => rfl
  | writeOtherRegion _ _ _ _ => rfl
  | mprotectOk _ _ _ _ _ => rfl
  | mprotectReject _ _ _ => rfl

/-- Multi-step Sealing Monotonicity and GOT Immutability Theorem:
    Across any trace starting from a sealed state satisfying `SealInvariant`,
    `.zed_got` stays sealed, strictly `PROT_READ`, and every resolved function
    pointer is permanently immutable. -/
theorem trace_sealed_got_immutable {s₁ s₂ : ZabiGotState} {as : List Action}
    (hSeal : SealInvariant s₁) (hSealed : s₁.phase = .sealed)
    (hTrace : Trace s₁ as s₂) :
    s₂.phase = .sealed ∧ s₂.perms .zedGot = protRead ∧ s₂.got = s₁.got := by
  induction hTrace with
  | nil _ => exact ⟨hSealed, (hSeal.2 hSealed).1, rfl⟩
  | cons hStep _ ih =>
      have hSeal₂ := step_preserves_sealInvariant hSeal hStep
      have hSealed₂ := step_sealed_monotone hSealed hStep
      have hGotEq := step_sealed_got_immutable hSeal hSealed hStep
      have ⟨hPh₃, hPm₃, hGot₃⟩ := ih hSeal₂ hSealed₂
      exact ⟨hPh₃, hPm₃, hGot₃.trans hGotEq⟩

/-! ## Section 6: End-to-End Startup Population + `mprotect(PROT_READ)` Sealing -/

def populateActions (symtab : SlotId → FnPtr) : Nat → List Action
  | 0     => []
  | k + 1 => populateActions symtab k ++ [.populateSlot k (symtab k)]

theorem trace_append {s₁ s₂ s₃ : ZabiGotState} {a₁ a₂ : List Action}
    (h₁ : Trace s₁ a₁ s₂) (h₂ : Trace s₂ a₂ s₃) :
    Trace s₁ (a₁ ++ a₂) s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hStep _ ih => exact .cons hStep (ih h₂)

def populatedPrefixState (n k : Nat) (symtab : SlotId → FnPtr) : ZabiGotState :=
  { slotCount := n
    perms     := initialPerms
    phase     := .populating
    got       := fun i => if i < k then some (symtab i) else none }

theorem populatePrefix_trace (n k : Nat) (symtab : SlotId → FnPtr)
    (hk : k ≤ n) (hNonNull : ∀ i, i < n → symtab i ≠ 0) :
    Trace (initialState n) (populateActions symtab k) (populatedPrefixState n k symtab) := by
  induction k with
  | zero =>
      have hEq : populatedPrefixState n 0 symtab = initialState n := by
        simp [populatedPrefixState, initialState]
      rw [hEq]
      exact .nil _
  | succ k ih =>
      have hPrev := ih (Nat.le_of_succ_le hk)
      have hGotEq :
          updateGot (populatedPrefixState n k symtab).got k (symtab k) =
          (populatedPrefixState n (k + 1) symtab).got := by
        funext i
        simp only [updateGot, populatedPrefixState]
        by_cases hik : i = k
        · subst hik; simp
        · simp only [hik, ↓reduceIte]
          by_cases hlt : i < k
          · have hlt' : i < k + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt']
          · have hnotlt : ¬(i < k + 1) := fun h =>
              hlt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hik)
            simp [hlt, hnotlt]
      have hStEq :
          { populatedPrefixState n k symtab with
            got := updateGot (populatedPrefixState n k symtab).got k (symtab k) } =
          populatedPrefixState n (k + 1) symtab := by
        simp only [populatedPrefixState]
        exact congrArg (ZabiGotState.mk n initialPerms .populating) hGotEq
      have hStep :
          Step (populatedPrefixState n k symtab) (.populateSlot k (symtab k))
            (populatedPrefixState n (k + 1) symtab) := by
        rw [← hStEq]
        exact Step.populateOk (populatedPrefixState n k symtab) k (symtab k)
          rfl rfl hk (hNonNull k hk)
      exact trace_append hPrev (.cons hStep (.nil _))

/-- End-to-End ZABI v1 Startup & Post-Seal Theorem:
    Populating all `n` GOT slots from a non-null symbol table, sealing via
    `mprotect(.zed_got, PROT_READ)` (`Action.sealGot`), and executing ANY
    subsequent runtime trace guarantees global W^X, permanent `PROT_READ`
    sealing on `.zed_got`, and permanent immutability of every resolved pointer. -/
theorem startup_populate_seal_and_run_sound
    (n : Nat) (symtab : SlotId → FnPtr)
    (hNonNull : ∀ i, i < n → symtab i ≠ 0)
    (runtimeActions : List Action) :
    ∃ sealedSt : ZabiGotState,
      Trace (initialState n) (populateActions symtab n ++ [.sealGot]) sealedSt ∧
      ∀ finalSt : ZabiGotState,
        Trace sealedSt runtimeActions finalSt →
        WxInvariant finalSt ∧
        finalSt.phase = .sealed ∧
        finalSt.perms .zedGot = protRead ∧
        (∀ i, i < n → finalSt.got i = some (symtab i)) := by
  let popSt := populatedPrefixState n n symtab
  have hPop := populatePrefix_trace n n symtab (Nat.le_refl n) hNonNull
  have hRes : allSlotsResolved popSt := by
    intro i hi; change i < n at hi
    exact ⟨symtab i, by simp [popSt, populatedPrefixState, hi], hNonNull i hi⟩
  let sealedSt : ZabiGotState :=
    { popSt with perms := updatePerms popSt.perms .zedGot protRead, phase := .sealed }
  have hStartup : Trace (initialState n) (populateActions symtab n ++ [.sealGot]) sealedSt :=
    trace_append hPop (.cons (Step.sealOk popSt rfl hRes) (.nil _))
  refine ⟨sealedSt, hStartup, fun finalSt hRun => ?_⟩
  have hWx := trace_preserves_wx (initialState_wx n) (trace_append hStartup hRun)
  have hSealedInv := (trace_preserves_invariant (initialState_invariant n) hStartup).2
  have ⟨hPh, hPm, hGotEq⟩ := trace_sealed_got_immutable hSealedInv rfl hRun
  refine ⟨hWx, hPh, hPm, fun i hi => ?_⟩
  rw [hGotEq]; simp [sealedSt, popSt, populatedPrefixState, hi]

/-! ## Section 7: Negative-Control Counterexample Theorems -/

/-- Counterexample 1: Unguarded `mprotect` mapping `.heap` as `RWX` violates W^X. -/
theorem neg_control_unguarded_mprotect_violates_wx :
    ∃ st' : ZabiGotState,
      st' = { initialState 1 with perms := updatePerms (initialState 1).perms .heap protRWX } ∧
      ¬WxInvariant st' := by
  refine ⟨{ initialState 1 with perms := updatePerms (initialState 1).perms .heap protRWX }, rfl, ?_⟩
  intro hWx
  have hHeap := hWx .heap
  simp [updatePerms, protRWX, wxSafe] at hHeap

/-- Counterexample 2: Omitting `mprotect(.zed_got, PROT_READ)` leaves `.zed_got`
    writable, allowing a runtime write to hijack a resolved function pointer. -/
theorem neg_control_unsealed_got_allows_hijack :
    ∃ sPop sHijack : ZabiGotState,
      Step (initialState 1) (.populateSlot 0 0x401000) sPop ∧
      Step sPop (.writeMem .zedGot 0 0xdeadbeef) sHijack ∧
      sPop.got 0 = some 0x401000 ∧
      sHijack.got 0 = some 0xdeadbeef ∧
      sHijack.got 0 ≠ sPop.got 0 := by
  let sPop : ZabiGotState := { initialState 1 with got := updateGot (initialState 1).got 0 0x401000 }
  let sHijack : ZabiGotState := { sPop with got := updateGot sPop.got 0 0xdeadbeef }
  refine ⟨sPop, sHijack,
    Step.populateOk (initialState 1) 0 0x401000 rfl rfl (by decide) (by decide),
    Step.writeGotOk sPop 0 0xdeadbeef rfl, rfl, rfl, by decide⟩

/-- Counterexample 3: Remapping a sealed `.zed_got` back to `PROT_RW` breaks
    post-seal immutability by permitting a subsequent pointer overwrite. -/
theorem neg_control_remapping_sealed_got_breaks_immutability :
    ∃ sSealed sRemapped sHijack : ZabiGotState,
      sSealed.phase = .sealed ∧
      sSealed.perms .zedGot = protRead ∧
      sSealed.got 0 = some 0x401000 ∧
      sRemapped = { sSealed with perms := updatePerms sSealed.perms .zedGot protRW } ∧
      Step sRemapped (.writeMem .zedGot 0 0xbadc0de) sHijack ∧
      sHijack.got 0 ≠ sSealed.got 0 := by
  let sSealed : ZabiGotState :=
    { slotCount := 1
      perms     := updatePerms initialPerms .zedGot protRead
      phase     := .sealed
      got       := fun i => if i = 0 then some 0x401000 else none }
  let sRemapped : ZabiGotState :=
    { sSealed with perms := updatePerms sSealed.perms .zedGot protRW }
  let sHijack : ZabiGotState :=
    { sRemapped with got := updateGot sRemapped.got 0 0xbadc0de }
  refine ⟨sSealed, sRemapped, sHijack, rfl, rfl, rfl, rfl,
    Step.writeGotOk sRemapped 0 0xbadc0de (by simp [sRemapped, updatePerms, protRW]),
    by decide⟩

end ZedVerify.W101WxGotSealing
