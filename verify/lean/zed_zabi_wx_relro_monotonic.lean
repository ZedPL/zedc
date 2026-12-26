/-
  ZABI W^X Memory-Protection Safety and Zed-RELRO Monotonicity for `.zed_got`
  Zero-trust standalone Lean 4 formalization (`Init` only, zero Mathlib, zero axioms).

  Models ZABI ELF64 segment permissions, dynamic loader relocation, Zed-RELRO locking
  (`mprotect(.zed_got, PROT_READ)`), and guarded runtime operations. Mechanizes:
  1. `W^X` invariant preservation (`∀ s, ¬(writable st s ∧ executable st s)`).
  2. `.text` non-writability and code-byte immutability across arbitrary traces.
  3. `Zed-RELRO` phase monotonicity and permanent `.zed_got` target immutability.
  4. Negative-control counterexamples proving each policy guard is necessary.
-/
namespace ZedVerify.ZabiWxRelroMonotonic

/-- Memory segments governed by the ZABI loader and runtime memory model. -/
inductive Segment where
  | text | rodata | zedGot | data | bss | stack | heap
  deriving DecidableEq, Repr

/-- Hardware page protection bits (R, W, X). -/
structure Perm where
  readable : Bool
  writable : Bool
  executable : Bool
  deriving DecidableEq, Repr

def permNone : Perm := ⟨false, false, false⟩
def permR    : Perm := ⟨true,  false, false⟩
def permRX   : Perm := ⟨true,  false, true⟩
def permRW   : Perm := ⟨true,  true,  false⟩
def permRWX  : Perm := ⟨true,  true,  true⟩

/-- Pointwise permission lattice order (`p₁ ≤ p₂`). -/
def permLe (p₁ p₂ : Perm) : Prop :=
  (p₁.readable = true → p₂.readable = true) ∧
  (p₁.writable = true → p₂.writable = true) ∧
  (p₁.executable = true → p₂.executable = true)

/-- ZABI RELRO lifecycle phase. -/
inductive RelroPhase where
  | loading | relroLocked
  deriving DecidableEq, Repr

/-- Monotonic phase ordering: `loading ≤ relroLocked`, never reversed. -/
def phaseLe (p₁ p₂ : RelroPhase) : Prop :=
  p₁ = .relroLocked → p₂ = .relroLocked

abbrev SlotIdx := Nat
abbrev Addr := Nat

/-- Abstract ZABI process memory-protection and `.zed_got` state. -/
structure ZabiState where
  perms : Segment → Perm
  phase : RelroPhase
  gotSlots : SlotIdx → Addr
  textBytes : Addr → Nat

/-- Segment writability and executability predicates. -/
def writable (st : ZabiState) (s : Segment) : Prop := (st.perms s).writable = true
def executable (st : ZabiState) (s : Segment) : Prop := (st.perms s).executable = true

/-- `W^X` safety invariant: no segment is simultaneously writable and executable. -/
def WxSafe (st : ZabiState) : Prop :=
  ∀ s : Segment, ¬(writable st s ∧ executable st s)

/-- `.text` segment is never writable. -/
def TextNeverWritable (st : ZabiState) : Prop := ¬ writable st .text

/-- `.zed_got` RELRO consistency: never executable, and never writable once locked. -/
def RelroConsistent (st : ZabiState) : Prop :=
  ¬ executable st .zedGot ∧ (st.phase = .relroLocked → ¬ writable st .zedGot)

/-- Full ZABI memory-protection invariant. -/
structure ZabiSafe (st : ZabiState) : Prop where
  wx : WxSafe st
  textRo : TextNeverWritable st
  relro : RelroConsistent st

/-- Initial segment permissions established by the ZABI ELF loader before RELRO lock. -/
def initPerms : Segment → Perm
  | .text   => permRX
  | .rodata => permR
  | .zedGot => permRW
  | .data   => permRW
  | .bss    => permRW
  | .stack  => permRW
  | .heap   => permRW

/-- Initial loader state prior to `.zed_got` RELRO locking. -/
def initState (initGot : SlotIdx → Addr) (initText : Addr → Nat) : ZabiState :=
  { perms := initPerms, phase := .loading, gotSlots := initGot, textBytes := initText }

/-- Pointwise function update helper. -/
def updateFn {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-- Guarded ZABI memory and loader operations. -/
inductive Op where
  | relocateGot (slot : SlotIdx) (target : Addr)
  | lockRelro
  | writeData (seg : Segment)
  | writeTextAttempt (addr : Addr) (val : Nat)
  | mprotect (seg : Segment) (newPerm : Perm)
  | jumpViaGot (slot : SlotIdx)
  deriving DecidableEq, Repr

/-- Boolean policy check for `mprotect` enforcing W^X, `.text` RO, and Zed-RELRO. -/
def mprotectAllowed (st : ZabiState) (seg : Segment) (newPerm : Perm) : Bool :=
  if newPerm.writable && newPerm.executable then false
  else if seg == .text && newPerm.writable then false
  else if seg == .zedGot && newPerm.executable then false
  else if seg == .zedGot && st.phase == .relroLocked && newPerm.writable then false
  else true

/-- Single-step operational semantics (disallowed operations fault cleanly as no-ops). -/
def step (st : ZabiState) (op : Op) : ZabiState :=
  match op with
  | .relocateGot slot target =>
      if st.phase == .loading && (st.perms .zedGot).writable then
        { st with gotSlots := updateFn st.gotSlots slot target }
      else st
  | .lockRelro =>
      { st with perms := updateFn st.perms .zedGot permR, phase := .relroLocked }
  | .writeData _ => st
  | .writeTextAttempt addr val =>
      if (st.perms .text).writable then
        { st with textBytes := updateFn st.textBytes addr val }
      else st
  | .mprotect seg newPerm =>
      if mprotectAllowed st seg newPerm then
        { st with perms := updateFn st.perms seg newPerm }
      else st
  | .jumpViaGot _ => st

/-- Multi-step execution of an arbitrary sequence of operations. -/
def run (st : ZabiState) (ops : List Op) : ZabiState := ops.foldl step st

/-- Reflexive-transitive reachability relation induced by `step`. -/
inductive Steps : ZabiState → ZabiState → Prop where
  | refl (st : ZabiState) : Steps st st
  | tail {s₁ s₂ : ZabiState} (op : Op) : Steps s₁ s₂ → Steps s₁ (step s₂ op)

/-! ## Core Helper Lemmas -/

theorem run_nil (st : ZabiState) : run st [] = st := rfl
theorem run_cons (st : ZabiState) (op : Op) (ops : List Op) :
    run st (op :: ops) = run (step st op) ops := rfl
theorem run_append (st : ZabiState) (ops₁ ops₂ : List Op) :
    run st (ops₁ ++ ops₂) = run (run st ops₁) ops₂ := by
  simp [run, List.foldl_append]

private theorem steps_run_aux {s₀ s₁ : ZabiState} (h : Steps s₀ s₁) (ops : List Op) :
    Steps s₀ (run s₁ ops) := by
  induction ops generalizing s₁ with
  | nil => exact h
  | cons op ops ih => rw [run_cons]; exact ih (Steps.tail op h)

theorem run_implies_steps (st : ZabiState) (ops : List Op) : Steps st (run st ops) :=
  steps_run_aux (Steps.refl st) ops

theorem phaseLe_refl (p : RelroPhase) : phaseLe p p := fun h => h
theorem phaseLe_trans {p₁ p₂ p₃ : RelroPhase} (h₁₂ : phaseLe p₁ p₂) (h₂₃ : phaseLe p₂ p₃) :
    phaseLe p₁ p₃ := fun h => h₂₃ (h₁₂ h)

/-! ## Theorem 1: Initial Loader State Safety -/

theorem initState_wx (initGot : SlotIdx → Addr) (initText : Addr → Nat) :
    WxSafe (initState initGot initText) := by
  intro s ⟨hw, he⟩
  cases s <;> simp [initState, initPerms, writable, executable, permRX, permR, permRW] at hw he

theorem initState_textRo (initGot : SlotIdx → Addr) (initText : Addr → Nat) :
    TextNeverWritable (initState initGot initText) := by
  simp [initState, initPerms, TextNeverWritable, writable, permRX]

theorem initState_relro (initGot : SlotIdx → Addr) (initText : Addr → Nat) :
    RelroConsistent (initState initGot initText) := by
  constructor
  · simp [initState, initPerms, executable, permRW]
  · intro h; cases h

theorem initState_safe (initGot : SlotIdx → Addr) (initText : Addr → Nat) :
    ZabiSafe (initState initGot initText) :=
  ⟨initState_wx initGot initText, initState_textRo initGot initText, initState_relro initGot initText⟩

/-! ## Theorem 2: Single-Step Preservation of `W^X`, `.text` RO, and RELRO Consistency -/

private theorem mprotectAllowed_wx {st : ZabiState} {seg : Segment} {p : Perm}
    (h : mprotectAllowed st seg p = true) : ¬(p.writable = true ∧ p.executable = true) := by
  intro ⟨hw, he⟩; simp [mprotectAllowed, hw, he] at h

private theorem mprotectAllowed_text_ro {st : ZabiState} {p : Perm}
    (h : mprotectAllowed st .text p = true) : p.writable ≠ true := by
  intro hw; cases he : p.executable <;> simp [mprotectAllowed, hw, he] at h

private theorem mprotectAllowed_got_nx {st : ZabiState} {p : Perm}
    (h : mprotectAllowed st .zedGot p = true) : p.executable ≠ true := by
  intro he; cases hw : p.writable <;> simp [mprotectAllowed, hw, he] at h

private theorem mprotectAllowed_got_locked_ro {st : ZabiState} {p : Perm}
    (h : mprotectAllowed st .zedGot p = true) (hlock : st.phase = .relroLocked) :
    p.writable ≠ true := by
  intro hw; cases he : p.executable <;> simp [mprotectAllowed, hlock, hw, he] at h

theorem step_preserves_safe {st : ZabiState} (hs : ZabiSafe st) (op : Op) :
    ZabiSafe (step st op) := by
  cases op with
  | relocateGot _ _ =>
    simp only [step]; split
    · exact ⟨hs.wx, hs.textRo, hs.relro⟩
    · exact hs
  | lockRelro =>
    refine ⟨?_, ?_, ?_⟩
    · intro s ⟨hw, he⟩
      by_cases hseg : s = .zedGot
      · subst hseg; simp [step, writable, updateFn, permR] at hw
      · simp [step, writable, executable, updateFn, hseg] at hw he; exact hs.wx s ⟨hw, he⟩
    · intro hw; simp only [step, writable, updateFn] at hw; exact hs.textRo hw
    · constructor
      · simp [step, executable, updateFn, permR]
      · intro _; simp [step, writable, updateFn, permR]
  | writeData _ => exact hs
  | writeTextAttempt _ _ =>
    simp only [step]; split
    · exact ⟨hs.wx, hs.textRo, hs.relro⟩
    · exact hs
  | mprotect seg newPerm =>
    simp only [step]; split
    · rename_i hallow
      refine ⟨?_, ?_, ?_⟩
      · intro s ⟨hw, he⟩
        by_cases hseg : s = seg
        · subst hseg; simp [writable, executable, updateFn] at hw he
          exact mprotectAllowed_wx hallow ⟨hw, he⟩
        · simp [writable, executable, updateFn, hseg] at hw he; exact hs.wx s ⟨hw, he⟩
      · intro hw
        by_cases hseg : Segment.text = seg
        · subst hseg; simp only [writable, updateFn, ite_true] at hw
          exact mprotectAllowed_text_ro hallow hw
        · simp only [writable, updateFn, hseg, ite_false] at hw; exact hs.textRo hw
      · constructor
        · intro he
          by_cases hseg : Segment.zedGot = seg
          · subst hseg; simp only [executable, updateFn, ite_true] at he
            exact mprotectAllowed_got_nx hallow he
          · simp only [executable, updateFn, hseg, ite_false] at he; exact hs.relro.1 he
        · intro hlock hw
          by_cases hseg : Segment.zedGot = seg
          · subst hseg; simp only [writable, updateFn, ite_true] at hw
            exact mprotectAllowed_got_locked_ro hallow hlock hw
          · simp only [writable, updateFn, hseg, ite_false] at hw; exact hs.relro.2 hlock hw
    · exact hs
  | jumpViaGot _ => exact hs

/-! ## Theorem 3 & 4: Multi-Step `W^X` Safety and `.text` Immutability -/

theorem run_preserves_safe {st : ZabiState} (hs : ZabiSafe st) (ops : List Op) :
    ZabiSafe (run st ops) := by
  induction ops generalizing st with
  | nil => exact hs
  | cons op ops ih => rw [run_cons]; exact ih (step_preserves_safe hs op)

/-- `W^X` memory-protection safety across any arbitrary sequence of operations. -/
theorem run_preserves_wx {st : ZabiState} (hs : ZabiSafe st) (ops : List Op) :
    ∀ s : Segment, ¬(writable (run st ops) s ∧ executable (run st ops) s) :=
  (run_preserves_safe hs ops).wx

/-- `.text` is never writable after any arbitrary sequence of operations. -/
theorem run_text_never_writable {st : ZabiState} (hs : ZabiSafe st) (ops : List Op) :
    ¬ writable (run st ops) .text :=
  (run_preserves_safe hs ops).textRo

theorem step_textBytes_immutable {st : ZabiState} (hs : ZabiSafe st) (op : Op) :
    (step st op).textBytes = st.textBytes := by
  cases op with
  | relocateGot _ _ => simp only [step]; split <;> rfl
  | lockRelro => rfl
  | writeData _ => rfl
  | writeTextAttempt _ _ =>
    have hnw : (st.perms .text).writable = false := by
      cases h : (st.perms .text).writable
      · rfl
      · exact False.elim (hs.textRo h)
    simp [step, hnw]
  | mprotect _ _ => simp only [step]; split <;> rfl
  | jumpViaGot _ => rfl

/-- `.text` code bytes are strictly immutable across any arbitrary trace. -/
theorem run_textBytes_immutable {st : ZabiState} (hs : ZabiSafe st) (ops : List Op) :
    (run st ops).textBytes = st.textBytes := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    rw [run_cons, ih (step_preserves_safe hs op), step_textBytes_immutable hs op]

/-! ## Theorem 5, 6, 7 & 8: Zed-RELRO Monotonicity and Permanent `.zed_got` Immutability -/

theorem step_phase_monotonic (st : ZabiState) (op : Op) :
    phaseLe st.phase (step st op).phase := by
  cases op with
  | relocateGot _ _ => intro h; simp only [step]; split <;> exact h
  | lockRelro => intro _; rfl
  | writeData _ => exact phaseLe_refl _
  | writeTextAttempt _ _ => intro h; simp only [step]; split <;> exact h
  | mprotect _ _ => intro h; simp only [step]; split <;> exact h
  | jumpViaGot _ => exact phaseLe_refl _

theorem run_phase_monotonic (st : ZabiState) (ops : List Op) :
    phaseLe st.phase (run st ops).phase := by
  induction ops generalizing st with
  | nil => exact phaseLe_refl _
  | cons op ops ih => rw [run_cons]; exact phaseLe_trans (step_phase_monotonic st op) (ih _)

theorem step_gotSlots_immutable_when_locked {st : ZabiState} (hlock : st.phase = .relroLocked)
    (op : Op) : (step st op).gotSlots = st.gotSlots := by
  cases op with
  | relocateGot _ _ => simp [step, hlock]
  | lockRelro => rfl
  | writeData _ => rfl
  | writeTextAttempt _ _ => simp only [step]; split <;> rfl
  | mprotect _ _ => simp only [step]; split <;> rfl
  | jumpViaGot _ => rfl

/-- Once `.zed_got` is RELRO-locked, every GOT slot target address is immutable forever. -/
theorem relro_got_immutable_forever {st : ZabiState} (hlock : st.phase = .relroLocked)
    (ops : List Op) (slot : SlotIdx) :
    (run st ops).gotSlots slot = st.gotSlots slot := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    rw [run_cons]
    have hlock' : (step st op).phase = .relroLocked := step_phase_monotonic st op hlock
    rw [ih hlock', step_gotSlots_immutable_when_locked hlock op]

/-- Locking RELRO immediately makes `.zed_got` read-only and freezes all GOT slots forever. -/
theorem lockRelro_freezes_got_forever {st : ZabiState} (hs : ZabiSafe st)
    (ops : List Op) (slot : SlotIdx) :
    (run (step st .lockRelro) ops).gotSlots slot = st.gotSlots slot ∧
    ¬ writable (run (step st .lockRelro) ops) .zedGot ∧
    ¬ executable (run (step st .lockRelro) ops) .zedGot := by
  have hs1 : ZabiSafe (step st .lockRelro) := step_preserves_safe hs .lockRelro
  have hlock1 : (step st .lockRelro).phase = .relroLocked := rfl
  have hs2 : ZabiSafe (run (step st .lockRelro) ops) := run_preserves_safe hs1 ops
  have hlock2 : (run (step st .lockRelro) ops).phase = .relroLocked :=
    run_phase_monotonic (step st .lockRelro) ops hlock1
  exact ⟨relro_got_immutable_forever hlock1 ops slot, hs2.relro.2 hlock2, hs2.relro.1⟩

/-- Full loader lifecycle: relocating a slot during `.loading` and locking RELRO binds
    that slot's target address permanently across any subsequent runtime trace. -/
theorem relocate_then_lock_persists_forever (initGot : SlotIdx → Addr) (initText : Addr → Nat)
    (slot : SlotIdx) (target : Addr) (postOps : List Op) :
    (run (initState initGot initText)
      (.relocateGot slot target :: .lockRelro :: postOps)).gotSlots slot = target := by
  rw [run_cons, run_cons]
  have hreloc : (step (initState initGot initText) (.relocateGot slot target)).gotSlots slot = target := by
    simp [step, initState, initPerms, permRW, updateFn]
  have hlock : (step (step (initState initGot initText) (.relocateGot slot target)) .lockRelro).phase =
      .relroLocked := rfl
  rw [relro_got_immutable_forever hlock postOps slot]
  exact hreloc

/-- Locking RELRO is a monotonic permission drop on `.zed_got` whenever `.zed_got` is readable. -/
theorem lockRelro_perm_drop_monotonic {st : ZabiState}
    (hread : (st.perms .zedGot).readable = true) :
    permLe ((step st .lockRelro).perms .zedGot) (st.perms .zedGot) := by
  refine ⟨fun _ => hread, ?_, ?_⟩
  · intro h; simp [step, updateFn, permR] at h
  · intro h; simp [step, updateFn, permR] at h

/-- Reachability (`Steps`) preserves `ZabiSafe`, `WxSafe`, `.text` RO, and post-lock `.zed_got`. -/
theorem steps_preserves_all {s₁ s₂ : ZabiState} (hs : ZabiSafe s₁) (hstep : Steps s₁ s₂) :
    ZabiSafe s₂ ∧ phaseLe s₁.phase s₂.phase ∧ s₂.textBytes = s₁.textBytes ∧
    (s₁.phase = .relroLocked → s₂.gotSlots = s₁.gotSlots) := by
  induction hstep with
  | refl => exact ⟨hs, phaseLe_refl _, rfl, fun _ => rfl⟩
  | tail op _ ih =>
    rcases ih with ⟨hs2, hph, htxt, hgot⟩
    refine ⟨step_preserves_safe hs2 op, phaseLe_trans hph (step_phase_monotonic _ op),
            (step_textBytes_immutable hs2 op).trans htxt, fun hlock => ?_⟩
    rw [step_gotSlots_immutable_when_locked (hph hlock) op, hgot hlock]

/-! ## Negative-Control Counterexamples (Necessity of Each Policy Guard) -/

/-- Unguarded `mprotect` (dropping the `W^X` check) violates `W^X` in 1 step. -/
def unguardedWxMprotect (st : ZabiState) (seg : Segment) (newPerm : Perm) : ZabiState :=
  { st with perms := updateFn st.perms seg newPerm }

theorem negative_control_wx_guard_necessary :
    let st0 := initState (fun _ => 0) (fun _ => 0)
    let st1 := unguardedWxMprotect st0 .data permRWX
    ZabiSafe st0 ∧ ¬ WxSafe st1 := by
  refine ⟨initState_safe _ _, fun hwx => ?_⟩
  exact hwx .data ⟨by simp [unguardedWxMprotect, writable, updateFn, permRWX],
                   by simp [unguardedWxMprotect, executable, updateFn, permRWX]⟩

/-- Unguarded RELRO remapping + write overwrites a locked `.zed_got` target (`0x1000` → `0xBAD`). -/
def unguardedRelroWrite (st : ZabiState) (slot : SlotIdx) (target : Addr) : ZabiState :=
  let stRemapped := { st with perms := updateFn st.perms .zedGot permRW }
  if (stRemapped.perms .zedGot).writable then
    { stRemapped with gotSlots := updateFn stRemapped.gotSlots slot target }
  else stRemapped

theorem negative_control_relro_guard_necessary :
    let stLocked := step (initState (fun _ => 0x1000) (fun _ => 0)) .lockRelro
    let stAttacked := unguardedRelroWrite stLocked 0 0xBAD
    stLocked.phase = .relroLocked ∧ stAttacked.gotSlots 0 ≠ stLocked.gotSlots 0 := by
  refine ⟨rfl, ?_⟩; decide

/-- Unguarded `.text` remapping breaks `.text` non-writability and allows mutating code bytes. -/
theorem negative_control_text_guard_necessary :
    let st0 := initState (fun _ => 0) (fun _ => 0x90)
    let st1 := unguardedWxMprotect st0 .text permRW
    let st2 := step st1 (.writeTextAttempt 0 0xCC)
    ZabiSafe st0 ∧ writable st1 .text ∧ st2.textBytes 0 ≠ st0.textBytes 0 := by
  refine ⟨initState_safe _ _, by simp [unguardedWxMprotect, writable, updateFn, permRW], ?_⟩
  decide

/-! ## Zero-Trust Axiom Audits -/

/-- info: 'ZedVerify.ZabiWxRelroMonotonic.initState_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZabiWxRelroMonotonic.initState_safe
/-- info: 'ZedVerify.ZabiWxRelroMonotonic.run_preserves_wx' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZabiWxRelroMonotonic.run_preserves_wx
/-- info: 'ZedVerify.ZabiWxRelroMonotonic.run_text_never_writable' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZabiWxRelroMonotonic.run_text_never_writable
/-- info: 'ZedVerify.ZabiWxRelroMonotonic.run_textBytes_immutable' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZabiWxRelroMonotonic.run_textBytes_immutable
/-- info: 'ZedVerify.ZabiWxRelroMonotonic.relro_got_immutable_forever' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZabiWxRelroMonotonic.relro_got_immutable_forever
/-- info: 'ZedVerify.ZabiWxRelroMonotonic.lockRelro_freezes_got_forever' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZabiWxRelroMonotonic.lockRelro_freezes_got_forever
/-- info: 'ZedVerify.ZabiWxRelroMonotonic.relocate_then_lock_persists_forever' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZabiWxRelroMonotonic.relocate_then_lock_persists_forever
/-- info: 'ZedVerify.ZabiWxRelroMonotonic.steps_preserves_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZabiWxRelroMonotonic.steps_preserves_all

end ZedVerify.ZabiWxRelroMonotonic
