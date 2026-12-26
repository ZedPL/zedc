/-
  Zero-Trust Lean 4.36.0 Formal Safety Proof:
  ZedPL v0.9.1 ZABI v1 W^X Memory Protection & Zed-RELRO Monotonicity

  Repository: ZedPL/zedc (ZABI v1 dynamic libraries / modular backends / two-binary packaging)
  Module:     verify/lean/zabi_wx_relro_safety_proof.lean

  Standalone Lean 4 core (`Init` only, ZERO Mathlib imports), verified under
  `lean --trust=0 -DwarningAsError=true` with ZERO `sorry`, ZERO `admit`,
  ZERO `axiom`, ZERO `native_decide`, ZERO `partial`, ZERO `unsafe`,
  ZERO `opaque`, ZERO `implemented_by`, and ZERO warnings.

  Core properties mechanized:
  1. W^X invariant across all ZABI v1 segments and arbitrary execution traces.
  2. `.text` is never writable at any lifecycle state, and `.text` bytes are
     bit-for-bit immutable across arbitrary traces.
  3. `.zed_got` transitions monotonically `WritableInit -> ReadOnlyLocked`.
  4. Once `.zed_got` reaches `ReadOnlyLocked`, no mutation transition exists:
     neither GOT slot writes nor permission upgrades back to writable/executable
     can occur, and `.zed_got` remains permanently read-only and immutable.
  5. Negative-control counterexamples and loader rejection proofs showing that
     malformed segment permissions are rejected and that dropping any guard
     provably breaks W^X, `.text` immutability, or RELRO monotonicity.
-/

namespace ZedVerify.ZabiWxRelroSafetyProof

/-! ## Part 1: ZABI v1 Segments, Hardware Page Permissions, and Lifecycle States -/

/-- Memory segments of a ZABI v1 dynamic library / modular backend image
    in ZedPL v0.9.1 two-binary packaging. -/
inductive Segment where
  | text
  | rodata
  | zabiManifest
  | zedGot
  | data
  | bss
  | stack
  | heap
  deriving DecidableEq, Repr

/-- Hardware page protection bits `(R, W, X)`. -/
structure PagePerm where
  r : Bool
  w : Bool
  x : Bool
  deriving DecidableEq, Repr

def pNone : PagePerm := ⟨false, false, false⟩
def pR    : PagePerm := ⟨true,  false, false⟩
def pRX   : PagePerm := ⟨true,  false, true⟩
def pRW   : PagePerm := ⟨true,  true,  false⟩
def pRWX  : PagePerm := ⟨true,  true,  true⟩

/-- Propositional W^X policy: a page is never simultaneously writable and executable. -/
def wxValid (p : PagePerm) : Prop :=
  ¬(p.w = true ∧ p.x = true)

/-- Executable boolean W^X checker for the ZABI v1 loader. -/
def wxValidBool (p : PagePerm) : Bool :=
  !(p.w && p.x)

theorem wxValidBool_iff_wxValid (p : PagePerm) :
    wxValidBool p = true ↔ wxValid p := by
  cases p with
  | mk r w x =>
    cases w <;> cases x <;> simp [wxValidBool, wxValid]

/-- `.zed_got` RELRO state: starts writable during dynamic relocation, then locks read-only. -/
inductive GotState where
  | WritableInit
  | ReadOnlyLocked
  deriving DecidableEq, Repr

/-- Monotonicity order on `.zed_got`: `WritableInit ≤ ReadOnlyLocked`, never reversed. -/
def GotOrder (a b : GotState) : Prop :=
  a = .ReadOnlyLocked → b = .ReadOnlyLocked

theorem gotOrder_refl (a : GotState) : GotOrder a a := fun h => h

theorem gotOrder_trans {a b c : GotState}
    (h1 : GotOrder a b) (h2 : GotOrder b c) : GotOrder a c :=
  fun ha => h2 (h1 ha)

theorem gotOrder_antisymm {a b : GotState}
    (h1 : GotOrder a b) (h2 : GotOrder b a) : a = b := by
  cases a <;> cases b
  · rfl
  · exfalso
    have : GotState.WritableInit = GotState.ReadOnlyLocked := h2 rfl
    cases this
  · exfalso
    have : GotState.ReadOnlyLocked = GotState.WritableInit := (h1 rfl).symm
    cases this
  · rfl

/-- Full lifecycle phases of a ZABI v1 dynamic backend / library. -/
inductive LifecyclePhase where
  | Mapped
  | Relocating
  | RelroLocked
  | Running
  | Unloading
  deriving DecidableEq, Repr

/-- Canonical `.zed_got` protection state associated with each lifecycle phase. -/
def phaseGotState : LifecyclePhase → GotState
  | .Mapped      => .WritableInit
  | .Relocating  => .WritableInit
  | .RelroLocked => .ReadOnlyLocked
  | .Running     => .ReadOnlyLocked
  | .Unloading   => .ReadOnlyLocked

/-- Strictly monotonic numeric rank for lifecycle phases. -/
def phaseRank : LifecyclePhase → Nat
  | .Mapped      => 0
  | .Relocating  => 1
  | .RelroLocked => 2
  | .Running     => 3
  | .Unloading   => 4

/-! ## Part 2: ZABI v1 Loader Image Validation -/

/-- Initial permission policy enforced by the ZABI v1 loader on segment map. -/
def validInitialPerm (s : Segment) (p : PagePerm) : Bool :=
  match s with
  | .text         => p == pRX
  | .rodata       => p == pR
  | .zabiManifest => p == pR
  | .zedGot       => p == pRW
  | .data         => p == pRW
  | .bss          => p == pRW
  | .stack        => p == pRW
  | .heap         => p == pRW

/-- A ZABI v1 module image header declaring initial segment permissions. -/
structure ModuleImage where
  moduleId  : Nat
  initPerms : Segment → PagePerm

/-- Loader acceptance predicate for a ZABI v1 module image. -/
def imageValid (img : ModuleImage) : Prop :=
  ∀ s : Segment, validInitialPerm s (img.initPerms s) = true

/-- Canonical valid ZABI v1 segment mapping. -/
def canonicalPerms : Segment → PagePerm
  | .text         => pRX
  | .rodata       => pR
  | .zabiManifest => pR
  | .zedGot       => pRW
  | .data         => pRW
  | .bss          => pRW
  | .stack        => pRW
  | .heap         => pRW

theorem canonical_image_valid (mid : Nat) :
    imageValid ⟨mid, canonicalPerms⟩ := by
  intro s
  cases s <;> rfl

theorem validInitialPerm_implies_wx (s : Segment) (p : PagePerm)
    (h : validInitialPerm s p = true) : wxValid p := by
  cases s <;> simp [validInitialPerm] at h <;> subst h <;> simp [wxValid, pRX, pR, pRW]

/-! ## Part 3: Abstract Machine State, Safety Invariant, and Transition System -/

abbrev Addr := Nat
abbrev SlotIdx := Nat

/-- Runtime memory protection and contents state for a loaded ZABI v1 module. -/
structure ZabiState where
  phase    : LifecyclePhase
  gotState : GotState
  perms    : Segment → PagePerm
  textMem  : Addr → UInt8
  gotTable : SlotIdx → Addr
  dataMem  : Addr → UInt8

/-- Helper to update one segment's page permission. -/
def setPerm (perms : Segment → PagePerm) (target : Segment) (p : PagePerm) :
    Segment → PagePerm :=
  fun s => if s = target then p else perms s

/-- Helper to update one `.zed_got` slot. -/
def setGotSlot (tbl : SlotIdx → Addr) (idx : SlotIdx) (addr : Addr) :
    SlotIdx → Addr :=
  fun i => if i = idx then addr else tbl i

/-- Helper to update one `.data` byte. -/
def setDataByte (mem : Addr → UInt8) (a : Addr) (b : UInt8) : Addr → UInt8 :=
  fun x => if x = a then b else mem x

/-- Construct the initial runtime state from a validated `ModuleImage`. -/
def initState (img : ModuleImage) (text0 : Addr → UInt8)
    (got0 : SlotIdx → Addr) (data0 : Addr → UInt8) : ZabiState :=
  { phase    := .Mapped
    gotState := .WritableInit
    perms    := img.initPerms
    textMem  := text0
    gotTable := got0
    dataMem  := data0 }

/-- Master ZABI v1 W^X and Zed-RELRO safety invariant. -/
structure ZabiSafe (st : ZabiState) : Prop where
  wx                 : ∀ s : Segment, wxValid (st.perms s)
  textPermExact      : st.perms .text = pRX
  rodataPermExact    : st.perms .rodata = pR
  manifestPermExact  : st.perms .zabiManifest = pR
  gotNeverExecutable : (st.perms .zedGot).x = false
  gotPhaseSync       : st.gotState = phaseGotState st.phase
  gotPermInit        : st.gotState = .WritableInit → st.perms .zedGot = pRW
  gotPermLocked      : st.gotState = .ReadOnlyLocked → st.perms .zedGot = pR

/-- Actions permitted in the ZABI v1 loader and runtime transition model. -/
inductive Action where
  | beginRelocation
  | writeGotSlot (slot : SlotIdx) (target : Addr)
  | lockRelro
  | enterRuntime
  | writeData (addr : Addr) (val : UInt8)
  | guardedMprotect (seg : Segment) (newPerm : PagePerm)
  | beginUnload
  deriving DecidableEq, Repr

/-- Single-step operational semantics of ZABI v1 memory protection and RELRO lifecycle. -/
inductive Step : ZabiState → Action → ZabiState → Prop where
  | beginRelocation {st : ZabiState}
      (hPhase : st.phase = .Mapped) :
      Step st .beginRelocation { st with phase := .Relocating }

  | writeGotSlot {st : ZabiState} {slot : SlotIdx} {target : Addr}
      (hPhase : st.phase = .Relocating)
      (hGot   : st.gotState = .WritableInit)
      (hWrite : (st.perms .zedGot).w = true) :
      Step st (.writeGotSlot slot target)
        { st with gotTable := setGotSlot st.gotTable slot target }

  | lockRelro {st : ZabiState}
      (hPhase : st.phase = .Relocating)
      (hGot   : st.gotState = .WritableInit) :
      Step st .lockRelro
        { st with
          phase    := .RelroLocked
          gotState := .ReadOnlyLocked
          perms    := setPerm st.perms .zedGot pR }

  | enterRuntime {st : ZabiState}
      (hPhase : st.phase = .RelroLocked) :
      Step st .enterRuntime { st with phase := .Running }

  | writeData {st : ZabiState} {addr : Addr} {val : UInt8}
      (hPhase : st.phase = .Running)
      (hWrite : (st.perms .data).w = true) :
      Step st (.writeData addr val)
        { st with dataMem := setDataByte st.dataMem addr val }

  | guardedMprotect {st : ZabiState} {seg : Segment} {newPerm : PagePerm}
      (hNotText     : seg ≠ .text)
      (hNotRodata   : seg ≠ .rodata)
      (hNotManifest : seg ≠ .zabiManifest)
      (hNotGot      : seg ≠ .zedGot)
      (hWx          : wxValid newPerm)
      (hNoExec      : newPerm.x = false) :
      Step st (.guardedMprotect seg newPerm)
        { st with perms := setPerm st.perms seg newPerm }

  | beginUnload {st : ZabiState}
      (hPhase : st.phase = .Running) :
      Step st .beginUnload { st with phase := .Unloading }

/-- Reflexive-transitive reachability across arbitrary finite execution traces. -/
inductive Steps : ZabiState → ZabiState → Prop where
  | refl (st : ZabiState) : Steps st st
  | tail {s1 s2 s3 : ZabiState} {a : Action}
      (h12 : Steps s1 s2) (h23 : Step s2 a s3) : Steps s1 s3

/-! ## Part 4: Safety, Monotonicity, and Post-Lock Immutability Theorems -/

/-- Theorem 1: Any loader-validated `ModuleImage` initializes into a `ZabiSafe` state. -/
theorem init_preserves_safe (img : ModuleImage) (hValid : imageValid img)
    (text0 : Addr → UInt8) (got0 : SlotIdx → Addr) (data0 : Addr → UInt8) :
    ZabiSafe (initState img text0 got0 data0) := by
  have hText : img.initPerms .text = pRX := by
    have h := hValid .text
    simp [validInitialPerm] at h
    exact h
  have hRo : img.initPerms .rodata = pR := by
    have h := hValid .rodata
    simp [validInitialPerm] at h
    exact h
  have hMan : img.initPerms .zabiManifest = pR := by
    have h := hValid .zabiManifest
    simp [validInitialPerm] at h
    exact h
  have hGot : img.initPerms .zedGot = pRW := by
    have h := hValid .zedGot
    simp [validInitialPerm] at h
    exact h
  refine
    { wx := fun s => validInitialPerm_implies_wx s (img.initPerms s) (hValid s)
      textPermExact := hText
      rodataPermExact := hRo
      manifestPermExact := hMan
      gotNeverExecutable := by simp [initState, hGot, pRW]
      gotPhaseSync := rfl
      gotPermInit := fun _ => hGot
      gotPermLocked := fun h => by cases h }

/-- Theorem 2: Every valid single `Step` preserves the full `ZabiSafe` invariant. -/
theorem step_preserves_safe {st st' : ZabiState} {a : Action}
    (hSafe : ZabiSafe st) (hStep : Step st a st') : ZabiSafe st' := by
  cases hStep with
  | beginRelocation hPhase =>
    refine
      { wx := hSafe.wx
        textPermExact := hSafe.textPermExact
        rodataPermExact := hSafe.rodataPermExact
        manifestPermExact := hSafe.manifestPermExact
        gotNeverExecutable := hSafe.gotNeverExecutable
        gotPhaseSync := by
          have hs := hSafe.gotPhaseSync
          rw [hPhase] at hs
          exact hs
        gotPermInit := hSafe.gotPermInit
        gotPermLocked := hSafe.gotPermLocked }
  | writeGotSlot _ _ _ =>
    refine
      { wx := hSafe.wx
        textPermExact := hSafe.textPermExact
        rodataPermExact := hSafe.rodataPermExact
        manifestPermExact := hSafe.manifestPermExact
        gotNeverExecutable := hSafe.gotNeverExecutable
        gotPhaseSync := hSafe.gotPhaseSync
        gotPermInit := hSafe.gotPermInit
        gotPermLocked := hSafe.gotPermLocked }
  | lockRelro _ _ =>
    refine
      { wx := by
          intro s
          by_cases hs : s = .zedGot
          · subst hs
            simp [setPerm, wxValid, pR]
          · simp [setPerm, hs]
            exact hSafe.wx s
        textPermExact := by
          simp [setPerm]
          exact hSafe.textPermExact
        rodataPermExact := by
          simp [setPerm]
          exact hSafe.rodataPermExact
        manifestPermExact := by
          simp [setPerm]
          exact hSafe.manifestPermExact
        gotNeverExecutable := by
          simp [setPerm, pR]
        gotPhaseSync := rfl
        gotPermInit := fun h => by cases h
        gotPermLocked := fun _ => by simp [setPerm] }
  | enterRuntime hPhase =>
    refine
      { wx := hSafe.wx
        textPermExact := hSafe.textPermExact
        rodataPermExact := hSafe.rodataPermExact
        manifestPermExact := hSafe.manifestPermExact
        gotNeverExecutable := hSafe.gotNeverExecutable
        gotPhaseSync := by
          have hs := hSafe.gotPhaseSync
          rw [hPhase] at hs
          exact hs
        gotPermInit := hSafe.gotPermInit
        gotPermLocked := hSafe.gotPermLocked }
  | writeData _ _ =>
    refine
      { wx := hSafe.wx
        textPermExact := hSafe.textPermExact
        rodataPermExact := hSafe.rodataPermExact
        manifestPermExact := hSafe.manifestPermExact
        gotNeverExecutable := hSafe.gotNeverExecutable
        gotPhaseSync := hSafe.gotPhaseSync
        gotPermInit := hSafe.gotPermInit
        gotPermLocked := hSafe.gotPermLocked }
  | @guardedMprotect seg newPerm hNotText hNotRodata hNotManifest hNotGot hWx _ =>
    refine
      { wx := by
          intro s
          by_cases hs : s = seg
          · subst hs
            simp [setPerm]
            exact hWx
          · simp [setPerm, hs]
            exact hSafe.wx s
        textPermExact := by
          simp [setPerm, hNotText.symm]
          exact hSafe.textPermExact
        rodataPermExact := by
          simp [setPerm, hNotRodata.symm]
          exact hSafe.rodataPermExact
        manifestPermExact := by
          simp [setPerm, hNotManifest.symm]
          exact hSafe.manifestPermExact
        gotNeverExecutable := by
          simp [setPerm, hNotGot.symm]
          exact hSafe.gotNeverExecutable
        gotPhaseSync := hSafe.gotPhaseSync
        gotPermInit := fun h => by
          simp [setPerm, hNotGot.symm]
          exact hSafe.gotPermInit h
        gotPermLocked := fun h => by
          simp [setPerm, hNotGot.symm]
          exact hSafe.gotPermLocked h }
  | beginUnload hPhase =>
    refine
      { wx := hSafe.wx
        textPermExact := hSafe.textPermExact
        rodataPermExact := hSafe.rodataPermExact
        manifestPermExact := hSafe.manifestPermExact
        gotNeverExecutable := hSafe.gotNeverExecutable
        gotPhaseSync := by
          have hs := hSafe.gotPhaseSync
          rw [hPhase] at hs
          exact hs
        gotPermInit := hSafe.gotPermInit
        gotPermLocked := hSafe.gotPermLocked }

/-- Theorem 3: `ZabiSafe` is preserved across arbitrary multi-step execution traces. -/
theorem steps_preserve_safe {s1 s2 : ZabiState}
    (hSafe : ZabiSafe s1) (hSteps : Steps s1 s2) : ZabiSafe s2 := by
  induction hSteps with
  | refl => exact hSafe
  | tail _ hStep ih => exact step_preserves_safe ih hStep

/-- Theorem 4: `.text` is NEVER writable at any reachable lifecycle state. -/
theorem text_never_writable_reachable {img : ModuleImage} (hValid : imageValid img)
    (text0 : Addr → UInt8) (got0 : SlotIdx → Addr) (data0 : Addr → UInt8)
    {st : ZabiState} (hReach : Steps (initState img text0 got0 data0) st) :
    (st.perms .text).w = false := by
  have hSafe := steps_preserve_safe (init_preserves_safe img hValid text0 got0 data0) hReach
  rw [hSafe.textPermExact]
  rfl

/-- Theorem 5: W^X holds for every segment at every reachable lifecycle state. -/
theorem wx_holds_reachable {img : ModuleImage} (hValid : imageValid img)
    (text0 : Addr → UInt8) (got0 : SlotIdx → Addr) (data0 : Addr → UInt8)
    {st : ZabiState} (hReach : Steps (initState img text0 got0 data0) st) :
    ∀ s : Segment, wxValid (st.perms s) := by
  exact (steps_preserve_safe (init_preserves_safe img hValid text0 got0 data0) hReach).wx

/-- Theorem 6: `.text` machine code bytes are bit-for-bit immutable across all traces. -/
theorem text_bytes_immutable_step {s1 s2 : ZabiState} {a : Action}
    (hStep : Step s1 a s2) : s2.textMem = s1.textMem := by
  cases hStep <;> rfl

theorem text_bytes_immutable_reachable {s1 s2 : ZabiState}
    (hSteps : Steps s1 s2) : s2.textMem = s1.textMem := by
  induction hSteps with
  | refl => rfl
  | tail _ hStep ih => rw [text_bytes_immutable_step hStep, ih]

/-- Theorem 7: `.zed_got` transitions monotonically (`WritableInit -> ReadOnlyLocked`). -/
theorem step_got_monotonic {s1 s2 : ZabiState} {a : Action}
    (hStep : Step s1 a s2) : GotOrder s1.gotState s2.gotState := by
  cases hStep with
  | beginRelocation _ => exact gotOrder_refl _
  | writeGotSlot _ _ _ => exact gotOrder_refl _
  | lockRelro _ _ => intro _; rfl
  | enterRuntime _ => exact gotOrder_refl _
  | writeData _ _ => exact gotOrder_refl _
  | guardedMprotect _ _ _ _ _ _ => exact gotOrder_refl _
  | beginUnload _ => exact gotOrder_refl _

theorem steps_got_monotonic {s1 s2 : ZabiState}
    (hSteps : Steps s1 s2) : GotOrder s1.gotState s2.gotState := by
  induction hSteps with
  | refl => exact gotOrder_refl _
  | tail _ hStep ih => exact gotOrder_trans ih (step_got_monotonic hStep)

/-- Theorem 8: Lifecycle phase rank is monotonically non-decreasing across all traces. -/
theorem step_phase_monotonic {s1 s2 : ZabiState} {a : Action}
    (hStep : Step s1 a s2) : phaseRank s1.phase ≤ phaseRank s2.phase := by
  cases hStep with
  | beginRelocation hPhase => simp [hPhase, phaseRank]
  | writeGotSlot _ _ _ => exact Nat.le_refl _
  | lockRelro hPhase _ => simp [hPhase, phaseRank]
  | enterRuntime hPhase => simp [hPhase, phaseRank]
  | writeData _ _ => exact Nat.le_refl _
  | guardedMprotect _ _ _ _ _ _ => exact Nat.le_refl _
  | beginUnload hPhase => simp [hPhase, phaseRank]

theorem steps_phase_monotonic {s1 s2 : ZabiState}
    (hSteps : Steps s1 s2) : phaseRank s1.phase ≤ phaseRank s2.phase := by
  induction hSteps with
  | refl => exact Nat.le_refl _
  | tail _ hStep ih => exact Nat.le_trans ih (step_phase_monotonic hStep)

/-- Theorem 9: Once `.zed_got` is `ReadOnlyLocked`, NO `writeGotSlot` transition exists. -/
theorem no_got_write_after_lock {st : ZabiState}
    (hLocked : st.gotState = .ReadOnlyLocked) (slot : SlotIdx) (target : Addr) :
    ¬ ∃ st' : ZabiState, Step st (.writeGotSlot slot target) st' := by
  rintro ⟨st', hStep⟩
  cases hStep with
  | writeGotSlot _ hGot _ =>
    rw [hLocked] at hGot
    cases hGot

/-- Theorem 10: Once `.zed_got` is `ReadOnlyLocked`, NO transition can unlock it
    back to `WritableInit`. -/
theorem no_relro_unlock_step {st st' : ZabiState} {a : Action}
    (hLocked : st.gotState = .ReadOnlyLocked) (hStep : Step st a st') :
    st'.gotState = .ReadOnlyLocked :=
  step_got_monotonic hStep hLocked

/-- Theorem 11: Once `.zed_got` is `ReadOnlyLocked`, NO single step can mutate
    any `.zed_got` slot or make `.zed_got` writable. -/
theorem no_got_mutation_step_after_lock {st st' : ZabiState} {a : Action}
    (hSafe : ZabiSafe st) (hLocked : st.gotState = .ReadOnlyLocked)
    (hStep : Step st a st') :
    st'.gotTable = st.gotTable ∧
    st'.gotState = .ReadOnlyLocked ∧
    (st'.perms .zedGot).w = false := by
  have hSafe' := step_preserves_safe hSafe hStep
  have hLocked' := no_relro_unlock_step hLocked hStep
  have hPermRo : (st'.perms .zedGot).w = false := by
    rw [hSafe'.gotPermLocked hLocked']
    rfl
  cases hStep with
  | beginRelocation _ => exact ⟨rfl, hLocked', hPermRo⟩
  | writeGotSlot _ hGot _ =>
    rw [hLocked] at hGot
    cases hGot
  | lockRelro _ hGot =>
    rw [hLocked] at hGot
    cases hGot
  | enterRuntime _ => exact ⟨rfl, hLocked', hPermRo⟩
  | writeData _ _ => exact ⟨rfl, hLocked', hPermRo⟩
  | guardedMprotect _ _ _ _ _ _ => exact ⟨rfl, hLocked', hPermRo⟩
  | beginUnload _ => exact ⟨rfl, hLocked', hPermRo⟩

/-- Theorem 12: Post-lock permanent immutability — across ANY multi-step trace
    after `ReadOnlyLocked`, `.zed_got` entries, lock state, and read-only permission
    are permanently frozen. -/
theorem got_permanently_immutable_after_lock {s1 s2 : ZabiState}
    (hSafe : ZabiSafe s1) (hLocked : s1.gotState = .ReadOnlyLocked)
    (hSteps : Steps s1 s2) :
    s2.gotTable = s1.gotTable ∧
    s2.gotState = .ReadOnlyLocked ∧
    (s2.perms .zedGot).w = false := by
  induction hSteps with
  | refl =>
    have hPermRo : (s1.perms .zedGot).w = false := by
      rw [hSafe.gotPermLocked hLocked]
      rfl
    exact ⟨rfl, hLocked, hPermRo⟩
  | tail h12 h23 ih =>
    rcases ih with ⟨hTbl12, hLock12, _⟩
    have hSafe2 := steps_preserve_safe hSafe h12
    rcases no_got_mutation_step_after_lock hSafe2 hLock12 h23 with ⟨hTbl23, hLock23, hRo23⟩
    exact ⟨hTbl23.trans hTbl12, hLock23, hRo23⟩

/-- Theorem 13: End-to-end witness trace demonstrating that the full ZABI v1
    two-binary plugin lifecycle (`Mapped -> Relocating -> writeGotSlot -> lockRelro ->
    enterRuntime -> writeData -> beginUnload`) is reachable and preserves safety. -/
theorem end_to_end_lifecycle_reachable :
    let img : ModuleImage := ⟨1, canonicalPerms⟩
    let s0 := initState img (fun _ => 0xC3) (fun _ => 0) (fun _ => 0)
    ∃ sFinal : ZabiState,
      Steps s0 sFinal ∧
      sFinal.phase = .Unloading ∧
      sFinal.gotState = .ReadOnlyLocked ∧
      sFinal.gotTable 0 = 0x401000 ∧
      (sFinal.perms .text).w = false ∧
      (sFinal.perms .zedGot).w = false ∧
      ZabiSafe sFinal := by
  intro img s0
  have hValid : imageValid img := canonical_image_valid 1
  let s1 : ZabiState := { s0 with phase := .Relocating }
  let s2 : ZabiState := { s1 with gotTable := setGotSlot s1.gotTable 0 0x401000 }
  let s3 : ZabiState :=
    { s2 with
      phase := .RelroLocked
      gotState := .ReadOnlyLocked
      perms := setPerm s2.perms .zedGot pR }
  let s4 : ZabiState := { s3 with phase := .Running }
  let s5 : ZabiState := { s4 with dataMem := setDataByte s4.dataMem 8 0x2A }
  let s6 : ZabiState := { s5 with phase := .Unloading }
  have st01 : Step s0 .beginRelocation s1 := Step.beginRelocation rfl
  have st12 : Step s1 (.writeGotSlot 0 0x401000) s2 := Step.writeGotSlot rfl rfl rfl
  have st23 : Step s2 .lockRelro s3 := Step.lockRelro rfl rfl
  have st34 : Step s3 .enterRuntime s4 := Step.enterRuntime rfl
  have st45 : Step s4 (.writeData 8 0x2A) s5 := Step.writeData rfl rfl
  have st56 : Step s5 .beginUnload s6 := Step.beginUnload rfl
  have hReach : Steps s0 s6 :=
    Steps.tail
      (Steps.tail
        (Steps.tail
          (Steps.tail
            (Steps.tail
              (Steps.tail (Steps.refl s0) st01)
              st12)
            st23)
          st34)
        st45)
      st56
  have hSafe6 : ZabiSafe s6 :=
    steps_preserve_safe (init_preserves_safe img hValid _ _ _) hReach
  exact ⟨s6, hReach, rfl, rfl, rfl, rfl, rfl, hSafe6⟩

/-! ## Part 5: Negative-Control Counterexample & Loader Rejection Theorems -/

/-- Counterexample 1: A malformed ZABI v1 module requesting `RWX` on `.text`
    is provably rejected by `imageValid`. -/
theorem counterexample_rwx_text_image_rejected :
    let badImg : ModuleImage :=
      { moduleId  := 99
        initPerms := setPerm canonicalPerms .text pRWX }
    ¬ imageValid badImg := by
  intro badImg hValid
  have h := hValid .text
  simp [badImg, validInitialPerm, setPerm, pRWX, pRX] at h

/-- Counterexample 2: A malformed ZABI v1 module requesting `RX` (executable)
    on `.zed_got` is provably rejected by `imageValid`. -/
theorem counterexample_exec_got_image_rejected :
    let badImg : ModuleImage :=
      { moduleId  := 100
        initPerms := setPerm canonicalPerms .zedGot pRX }
    ¬ imageValid badImg := by
  intro badImg hValid
  have h := hValid .zedGot
  simp [badImg, validInitialPerm, setPerm, pRX, pRW] at h

/-- Counterexample 3: Without the W^X guard on `mprotect`, an unguarded
    `mprotect(.data, pRWX)` violates W^X safety. -/
def unguardedMprotect (st : ZabiState) (seg : Segment) (p : PagePerm) : ZabiState :=
  { st with perms := setPerm st.perms seg p }

theorem counterexample_unguarded_mprotect_breaks_wx :
    let s0 := initState ⟨2, canonicalPerms⟩ (fun _ => 0) (fun _ => 0) (fun _ => 0)
    let sBad := unguardedMprotect s0 .data pRWX
    ¬ (∀ s : Segment, wxValid (sBad.perms s)) := by
  intro s0 sBad hWx
  have hData := hWx .data
  simp [sBad, unguardedMprotect, setPerm, wxValid, pRWX] at hData

/-- Counterexample 4: Without the `.text` non-writable guard, an unguarded code write
    mutates `.text` bytes (`0xC3` -> `0x90`), violating code immutability. -/
def unguardedTextWrite (st : ZabiState) (a : Addr) (b : UInt8) : ZabiState :=
  { st with textMem := fun x => if x = a then b else st.textMem x }

theorem counterexample_unguarded_text_write_breaks_immutability :
    let s0 := initState ⟨3, canonicalPerms⟩ (fun _ => 0xC3) (fun _ => 0) (fun _ => 0)
    let sBad := unguardedTextWrite s0 0 0x90
    sBad.textMem 0 ≠ s0.textMem 0 := by
  decide

/-- Counterexample 5: Without the RELRO lock guard, an unguarded unlock
    (`ReadOnlyLocked -> WritableInit` + `mprotect(.zed_got, pRW)`) followed by a
    GOT overwrite violates both `GotOrder` monotonicity and post-lock GOT immutability. -/
def unguardedGotUnlockAndHijack (st : ZabiState) (slot : SlotIdx) (evilTarget : Addr) :
    ZabiState :=
  { st with
    gotState := .WritableInit
    perms    := setPerm st.perms .zedGot pRW
    gotTable := setGotSlot st.gotTable slot evilTarget }

theorem counterexample_unguarded_relro_unlock_breaks_monotonicity_and_immutability :
    let sLocked : ZabiState :=
      { phase    := .Running
        gotState := .ReadOnlyLocked
        perms    := setPerm canonicalPerms .zedGot pR
        textMem  := fun _ => 0xC3
        gotTable := fun _ => 0x401000
        dataMem  := fun _ => 0 }
    let sHijacked := unguardedGotUnlockAndHijack sLocked 0 0xDEAD
    ¬ GotOrder sLocked.gotState sHijacked.gotState ∧
    sHijacked.gotTable 0 ≠ sLocked.gotTable 0 := by
  constructor
  · intro hMono
    have h : GotState.WritableInit = GotState.ReadOnlyLocked := hMono rfl
    cases h
  · decide

end ZedVerify.ZabiWxRelroSafetyProof
