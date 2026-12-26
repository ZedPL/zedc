/-
  Zero-Trust Lean 4.36.0 Formal Safety Proof:
  ZedPL v0.9.1 ZABI v1 `.zed_got` Indirect-Call Slot & BTB Target Safety

  Repository: ZedPL/zedc (ZABI v1 dynamic libraries / modular backends)
  Module:     verify/lean/zabi_got_btb_safety_proof.lean

  Standalone Lean 4 core (`Init` only, ZERO Mathlib imports), verified under
  `lean --trust=0 -DwarningAsError=true` with ZERO `sorry`, ZERO `admit`,
  ZERO `axiom`, ZERO `native_decide`, ZERO `partial`, ZERO `unsafe`,
  ZERO `opaque`, ZERO `implemented_by`, and ZERO warnings.

  Core properties mechanized:
  1. Monotonic Zed-RELRO protection (`PROT_NONE -> PROT_RW -> PROT_READ`) and
     hardware `W^X` preservation across all `.zed_got` states.
  2. Manifest well-formedness (`SlotUnique`, `SymUnique`, non-null targets,
     architecture-matching CFI landing pads: `endbr64` on x86_64, `BTI c` on
     ARM64, landing-pad tag on RV64) establishes a unique manifest-verified
     function pointer for every symbol `i` and slot `i`.
  3. Eager `.zed_got` population followed by `s1_mprotect_ro` (`PROT_READ`)
     establishes `GotLockedInvariant`.
  4. Arbitrary post-lock runtime traces (`.data` writes, attempted `.zed_got`
     overwrites, attempted `mprotect` relaxation, BTB poisoning/evictions)
     preserve `GotLockedInvariant` and leave `.zed_got` bit-for-bit immutable.
  5. Every valid call site through slot `i` resolves architecturally to the
     unique manifest-verified function pointer for symbol `i`; BTB poisoning
     cannot redirect committed control flow (mispredictions are squashed),
     and unbound slots or symbol/type-hash mismatches fail closed (trap).
  6. Negative-control counterexamples proving that omitting `PROT_READ` locking,
     manifest slot uniqueness, or BTB-vs-GOT verification breaks target safety.
-/

namespace ZedVerify.ZabiGotBtbSafetyProof

/-! ## Section 1: Domain Types, Architectures, Page Permissions & Monotonic RELRO -/

abbrev SlotIdx    := Nat
abbrev SymId      := Nat
abbrev FuncPtr    := Nat
abbrev TypeHash   := Nat
abbrev CallSiteId := Nat

/-- Supported ZABI v1 native target architectures with indirect-call thunks. -/
inductive Arch where
  | x86_64
  | arm64
  | rv64
  deriving DecidableEq, Repr

/-- Hardware indirect-branch landing-pad markers enforced at callee entry. -/
inductive LandingPad where
  | endbr64
  | btiC
  | rvLpPad
  deriving DecidableEq, Repr

/-- Required indirect-branch landing pad for each ZABI v1 architecture. -/
def requiredLandingPad : Arch → LandingPad
  | .x86_64 => .endbr64
  | .arm64  => .btiC
  | .rv64   => .rvLpPad

/-- Hardware page protection bits `(R, W, X)`. -/
structure PagePerm where
  r : Bool
  w : Bool
  x : Bool
  deriving DecidableEq, Repr

/-- Strict `W^X` policy: a memory page is never simultaneously writable and executable. -/
def wxSafe (p : PagePerm) : Prop :=
  ¬(p.w = true ∧ p.x = true)

/-- `.zed_got` Zed-RELRO lifecycle protection states. -/
inductive GotProt where
  | protNone
  | protRW
  | protRead
  deriving DecidableEq, Repr

/-- Hardware `(R, W, X)` mapping for each `.zed_got` protection state. -/
def gotProtToPerm : GotProt → PagePerm
  | .protNone => ⟨false, false, false⟩
  | .protRW   => ⟨true,  true,  false⟩
  | .protRead => ⟨true,  false, false⟩

/-- Monotonic rank for Zed-RELRO transitions (`PROT_NONE -> PROT_RW -> PROT_READ`). -/
def protRank : GotProt → Nat
  | .protNone => 0
  | .protRW   => 1
  | .protRead => 2

/-- Monotonicity order on `.zed_got` page protection. -/
def ProtMono (a b : GotProt) : Prop :=
  protRank a ≤ protRank b

/-- Theorem 1: Every `.zed_got` protection state strictly satisfies `W^X`. -/
theorem gotProt_always_wxSafe (p : GotProt) : wxSafe (gotProtToPerm p) := by
  cases p <;> simp [wxSafe, gotProtToPerm]

/-- Theorem 2: `ProtMono` is a partial order (reflexive, transitive, antisymmetric). -/
theorem protMono_refl (p : GotProt) : ProtMono p p :=
  Nat.le_refl (protRank p)

theorem protMono_trans {a b c : GotProt}
    (h1 : ProtMono a b) (h2 : ProtMono b c) : ProtMono a c :=
  Nat.le_trans h1 h2

theorem protMono_antisymm {a b : GotProt}
    (h1 : ProtMono a b) (h2 : ProtMono b a) : a = b := by
  cases a <;> cases b <;> simp [ProtMono, protRank] at h1 h2 <;> rfl

/-- Theorem 3: `PROT_READ` is terminal under monotonic Zed-RELRO transitions. -/
theorem protRead_is_terminal (p : GotProt) (h : ProtMono .protRead p) :
    p = .protRead := by
  cases p
  · simp [ProtMono, protRank] at h
  · simp [ProtMono, protRank] at h
  · rfl

/-! ## Section 2: ZABI v1 Manifest Model & Target Uniqueness -/

/-- A single manifest-verified symbol binding for `.zed_got`. -/
structure ManifestEntry where
  slot       : SlotIdx
  symId      : SymId
  typeHash   : TypeHash
  funcPtr    : FuncPtr
  landingPad : LandingPad
  deriving DecidableEq, Repr

/-- Lookup a manifest entry by `.zed_got` slot index. -/
def lookupSlot : List ManifestEntry → SlotIdx → Option ManifestEntry
  | [],      _ => none
  | e :: es, i => if e.slot = i then some e else lookupSlot es i

/-- Lookup a manifest entry by symbol identifier. -/
def lookupSym : List ManifestEntry → SymId → Option ManifestEntry
  | [],      _ => none
  | e :: es, s => if e.symId = s then some e else lookupSym es s

/-- Pairwise distinctness of `.zed_got` slot indices across the manifest. -/
def SlotUnique : List ManifestEntry → Prop
  | []      => True
  | e :: es => (∀ e' ∈ es, e'.slot ≠ e.slot) ∧ SlotUnique es

/-- Pairwise distinctness of symbol identifiers across the manifest. -/
def SymUnique : List ManifestEntry → Prop
  | []      => True
  | e :: es => (∀ e' ∈ es, e'.symId ≠ e.symId) ∧ SymUnique es

/-- Every manifest target is non-null and carries the required architecture landing pad. -/
def ValidTargets (arch : Arch) (m : List ManifestEntry) : Prop :=
  ∀ e ∈ m, e.funcPtr ≠ 0 ∧ e.landingPad = requiredLandingPad arch

/-- Complete ZABI v1 manifest well-formedness predicate. -/
structure ManifestWellFormed (arch : Arch) (m : List ManifestEntry) : Prop where
  slotUnique   : SlotUnique m
  symUnique    : SymUnique m
  validTargets : ValidTargets arch m

theorem lookupSlot_some_mem {m : List ManifestEntry} {i : SlotIdx} {e : ManifestEntry}
    (h : lookupSlot m i = some e) : e ∈ m ∧ e.slot = i := by
  induction m with
  | nil => simp [lookupSlot] at h
  | cons hd tl ih =>
    simp only [lookupSlot] at h
    split at h
    · rename_i heq
      cases h
      exact ⟨List.Mem.head tl, heq⟩
    · have ⟨hmem, hslot⟩ := ih h
      exact ⟨List.Mem.tail hd hmem, hslot⟩

theorem lookupSlot_eq_some_of_mem {m : List ManifestEntry} {e : ManifestEntry}
    (hu : SlotUnique m) (hmem : e ∈ m) : lookupSlot m e.slot = some e := by
  induction m with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hu with ⟨hdisj, htl⟩
    cases hmem with
    | head =>
      simp [lookupSlot]
    | tail _ hmem_tl =>
      have hne : e.slot ≠ hd.slot := hdisj e hmem_tl
      have hne' : hd.slot ≠ e.slot := fun h => hne h.symm
      simp [lookupSlot, hne']
      exact ih htl hmem_tl

/-- Theorem 4: Under `SlotUnique`, `lookupSlot m i = some e` iff `e ∈ m ∧ e.slot = i`. -/
theorem lookupSlot_mem_iff {m : List ManifestEntry} (hu : SlotUnique m)
    (i : SlotIdx) (e : ManifestEntry) :
    lookupSlot m i = some e ↔ e ∈ m ∧ e.slot = i := by
  constructor
  · exact lookupSlot_some_mem
  · intro ⟨hmem, hslot⟩
    subst hslot
    exact lookupSlot_eq_some_of_mem hu hmem

/-- Theorem 5: Under `SlotUnique`, at most one manifest entry occupies any slot `i`. -/
theorem manifest_entry_unique_for_slot {m : List ManifestEntry} (hu : SlotUnique m)
    {e1 e2 : ManifestEntry} (h1 : e1 ∈ m) (h2 : e2 ∈ m) (hslot : e1.slot = e2.slot) :
    e1 = e2 := by
  have hl1 : lookupSlot m e1.slot = some e1 := lookupSlot_eq_some_of_mem hu h1
  have hl2 : lookupSlot m e2.slot = some e2 := lookupSlot_eq_some_of_mem hu h2
  rw [hslot] at hl1
  rw [hl1] at hl2
  cases hl2
  rfl

theorem lookupSym_eq_some_of_mem {m : List ManifestEntry} {e : ManifestEntry}
    (hu : SymUnique m) (hmem : e ∈ m) : lookupSym m e.symId = some e := by
  induction m with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hu with ⟨hdisj, htl⟩
    cases hmem with
    | head =>
      simp [lookupSym]
    | tail _ hmem_tl =>
      have hne : e.symId ≠ hd.symId := hdisj e hmem_tl
      have hne' : hd.symId ≠ e.symId := fun h => hne h.symm
      simp [lookupSym, hne']
      exact ih htl hmem_tl

/-- Theorem 6: Under `SymUnique`, every symbol `s` has a unique manifest-verified
    function pointer and `.zed_got` slot. -/
theorem manifest_funcPtr_unique_for_sym {m : List ManifestEntry} (hu : SymUnique m)
    {e1 e2 : ManifestEntry} (h1 : e1 ∈ m) (h2 : e2 ∈ m) (hsym : e1.symId = e2.symId) :
    e1 = e2 ∧ e1.funcPtr = e2.funcPtr ∧ e1.slot = e2.slot := by
  have hl1 : lookupSym m e1.symId = some e1 := lookupSym_eq_some_of_mem hu h1
  have hl2 : lookupSym m e2.symId = some e2 := lookupSym_eq_some_of_mem hu h2
  rw [hsym] at hl1
  rw [hl1] at hl2
  cases hl2
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 7: A well-formed manifest induces a bijection between each entry's slot
    and its symbol lookup. -/
theorem manifest_bijective_slot_sym {arch : Arch} {m : List ManifestEntry}
    (hwf : ManifestWellFormed arch m) {e : ManifestEntry} (hmem : e ∈ m) :
    lookupSlot m e.slot = some e ∧ lookupSym m e.symId = some e :=
  ⟨lookupSlot_eq_some_of_mem hwf.slotUnique hmem,
   lookupSym_eq_some_of_mem hwf.symUnique hmem⟩

/-! ## Section 3: `.zed_got` Runtime State, Initialization & Zed-RELRO Locking -/

/-- A materialized `.zed_got` slot entry stored in memory. -/
structure GotSlot where
  symId      : SymId
  typeHash   : TypeHash
  targetPtr  : FuncPtr
  landingPad : LandingPad
  deriving DecidableEq, Repr

/-- Convert a manifest entry into its expected `.zed_got` slot record. -/
def manifestToGotSlot (e : ManifestEntry) : GotSlot :=
  { symId      := e.symId
    typeHash   := e.typeHash
    targetPtr  := e.funcPtr
    landingPad := e.landingPad }

abbrev GotTable := SlotIdx → Option GotSlot
abbrev BtbTable := CallSiteId → Option FuncPtr

/-- Pointwise function update helper. -/
def updateFn {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-- Empty `.zed_got` table prior to relocation. -/
def emptyGot : GotTable := fun _ => none

/-- Write one manifest entry into `.zed_got` during the `PROT_RW` init window. -/
def writeGotEntry (got : GotTable) (e : ManifestEntry) : GotTable :=
  updateFn got e.slot (some (manifestToGotSlot e))

/-- Populate all manifest entries into `.zed_got` in manifest order. -/
def populateGot (got : GotTable) : List ManifestEntry → GotTable
  | []      => got
  | e :: es => populateGot (writeGotEntry got e) es

/-- Abstract runtime state covering `.zed_got`, page protection, BTB cache, and `.data`. -/
structure RuntimeState where
  arch           : Arch
  prot           : GotProt
  got            : GotTable
  btb            : BtbTable
  dataMem        : Nat → UInt8
  faultCount     : Nat
  btbSquashCount : Nat

/-- Complete eager loader sequence:
    `PROT_NONE -> PROT_RW` (populate `.zed_got`) -> `s1_mprotect_ro` (`PROT_READ`). -/
def initializeAndLock (arch : Arch) (m : List ManifestEntry)
    (btb0 : BtbTable) (data0 : Nat → UInt8) : RuntimeState :=
  let gotInitialized := populateGot emptyGot m
  { arch           := arch
    prot           := .protRead
    got            := gotInitialized
    btb            := btb0
    dataMem        := data0
    faultCount     := 0
    btbSquashCount := 0 }

/-- Core locked `.zed_got` safety invariant relative to manifest `m`. -/
structure GotLockedInvariant (m : List ManifestEntry) (st : RuntimeState) : Prop where
  isProtRead : st.prot = .protRead
  gotMatches : ∀ i : SlotIdx, st.got i = (lookupSlot m i).map manifestToGotSlot

theorem populateGot_preserves_unmentioned (m : List ManifestEntry) (got : GotTable)
    (i : SlotIdx) (hfresh : ∀ e ∈ m, e.slot ≠ i) :
    populateGot got m i = got i := by
  induction m generalizing got with
  | nil => rfl
  | cons hd tl ih =>
    simp only [populateGot]
    have hhd : hd.slot ≠ i := hfresh hd (List.Mem.head tl)
    have htl : ∀ e ∈ tl, e.slot ≠ i := fun e he => hfresh e (List.Mem.tail hd he)
    rw [ih (writeGotEntry got hd) htl]
    have hne : i ≠ hd.slot := fun h => hhd h.symm
    simp [writeGotEntry, updateFn, hne]

theorem populateGot_congr_at (m : List ManifestEntry) (i : SlotIdx)
    (g1 g2 : GotTable) (heq : g1 i = g2 i) :
    populateGot g1 m i = populateGot g2 m i := by
  induction m generalizing g1 g2 with
  | nil => exact heq
  | cons x xs ih =>
    simp only [populateGot]
    apply ih
    by_cases hix : i = x.slot
    · simp [writeGotEntry, updateFn, hix]
    · simp [writeGotEntry, updateFn, hix, heq]

/-- Theorem 8: Under `SlotUnique`, `populateGot emptyGot m` maps every slot `i`
    to the exact manifest-verified `.zed_got` entry (or `none` if unbound). -/
theorem populateGot_lookup_eq (m : List ManifestEntry) (hu : SlotUnique m) (i : SlotIdx) :
    populateGot emptyGot m i = (lookupSlot m i).map manifestToGotSlot := by
  induction m with
  | nil =>
    simp [populateGot, emptyGot, lookupSlot]
  | cons hd tl ih =>
    rcases hu with ⟨hdisj, htl⟩
    simp only [populateGot, lookupSlot]
    by_cases hslot : hd.slot = i
    · subst hslot
      have hfresh : ∀ e ∈ tl, e.slot ≠ hd.slot := hdisj
      rw [populateGot_preserves_unmentioned tl (writeGotEntry emptyGot hd) hd.slot hfresh]
      simp [writeGotEntry, updateFn]
    · have hne : i ≠ hd.slot := fun h => hslot h.symm
      simp only [hslot, ↓reduceIte]
      rw [populateGot_congr_at tl i (writeGotEntry emptyGot hd) emptyGot
            (by simp [writeGotEntry, updateFn, hne])]
      exact ih htl

/-- Theorem 9: `initializeAndLock` establishes `GotLockedInvariant` for any well-formed manifest. -/
theorem initializeAndLock_establishes_invariant (arch : Arch) (m : List ManifestEntry)
    (hwf : ManifestWellFormed arch m) (btb0 : BtbTable) (data0 : Nat → UInt8) :
    GotLockedInvariant m (initializeAndLock arch m btb0 data0) :=
  { isProtRead := rfl
    gotMatches := fun i => populateGot_lookup_eq m hwf.slotUnique i }

/-! ## Section 4: Post-Lock Execution Semantics & Trace Preservation -/

/-- Runtime actions modeled after `.zed_got` has been initialized and locked. -/
inductive RuntimeAction where
  | writeData (addr : Nat) (val : UInt8)
  | attemptGotOverwrite (slot : SlotIdx) (malicious : GotSlot)
  | attemptRelaxProt (newProt : GotProt)
  | poisonBtb (site : CallSiteId) (predictedTarget : FuncPtr)
  | clearBtb (site : CallSiteId)
  deriving DecidableEq, Repr

/-- Single-step hardware/OS transition enforcing `PROT_READ` and monotonic Zed-RELRO. -/
def step (st : RuntimeState) (act : RuntimeAction) : RuntimeState :=
  match act with
  | .writeData addr val =>
    { st with dataMem := updateFn st.dataMem addr val }
  | .attemptGotOverwrite slot malicious =>
    match st.prot with
    | .protRW =>
      { st with got := updateFn st.got slot (some malicious) }
    | .protNone =>
      { st with faultCount := st.faultCount + 1 }
    | .protRead =>
      { st with faultCount := st.faultCount + 1 }
  | .attemptRelaxProt newProt =>
    if protRank st.prot ≤ protRank newProt then
      { st with prot := newProt }
    else
      { st with faultCount := st.faultCount + 1 }
  | .poisonBtb site predictedTarget =>
    { st with btb := updateFn st.btb site (some predictedTarget) }
  | .clearBtb site =>
    { st with btb := updateFn st.btb site none }

/-- Execute an arbitrary finite trace of runtime actions. -/
def runTrace (st : RuntimeState) : List RuntimeAction → RuntimeState
  | []      => st
  | a :: as => runTrace (step st a) as

/-- Theorem 10: Every single step preserves Zed-RELRO protection monotonicity. -/
theorem step_prot_monotone (st : RuntimeState) (act : RuntimeAction) :
    ProtMono st.prot (step st act).prot := by
  cases act with
  | writeData _ _ => exact protMono_refl st.prot
  | attemptGotOverwrite _ _ =>
    cases h : st.prot <;> simp [step, h, protMono_refl]
  | attemptRelaxProt newProt =>
    simp only [step]
    split
    · rename_i hle
      exact hle
    · exact protMono_refl st.prot
  | poisonBtb _ _ => exact protMono_refl st.prot
  | clearBtb _ => exact protMono_refl st.prot

/-- Theorem 11: Any single step from a `GotLockedInvariant` state preserves
    `GotLockedInvariant`, `.zed_got` contents, `protRead`, and `arch`. -/
theorem step_preserves_locked_invariant {m : List ManifestEntry} {st : RuntimeState}
    (hinv : GotLockedInvariant m st) (act : RuntimeAction) :
    GotLockedInvariant m (step st act) ∧
    (step st act).got = st.got ∧
    (step st act).arch = st.arch := by
  have hprot : st.prot = .protRead := hinv.isProtRead
  cases act with
  | writeData _ _ =>
    exact ⟨{ isProtRead := hprot, gotMatches := hinv.gotMatches }, rfl, rfl⟩
  | attemptGotOverwrite _ _ =>
    dsimp only [step]
    rw [hprot]
    exact ⟨{ isProtRead := rfl, gotMatches := hinv.gotMatches }, rfl, rfl⟩
  | attemptRelaxProt newProt =>
    simp only [step]
    split
    · rename_i hle
      rw [hprot] at hle
      have heq : newProt = .protRead := protRead_is_terminal newProt hle
      subst heq
      exact ⟨{ isProtRead := rfl, gotMatches := hinv.gotMatches }, rfl, rfl⟩
    · exact ⟨{ isProtRead := hprot, gotMatches := hinv.gotMatches }, rfl, rfl⟩
  | poisonBtb _ _ =>
    exact ⟨{ isProtRead := hprot, gotMatches := hinv.gotMatches }, rfl, rfl⟩
  | clearBtb _ =>
    exact ⟨{ isProtRead := hprot, gotMatches := hinv.gotMatches }, rfl, rfl⟩

/-- Theorem 12: Any arbitrary multi-step trace preserves `GotLockedInvariant`,
    leaving `.zed_got` bit-for-bit immutable and locked `PROT_READ` forever. -/
theorem trace_preserves_locked_invariant {m : List ManifestEntry} {st : RuntimeState}
    (hinv : GotLockedInvariant m st) (trace : List RuntimeAction) :
    GotLockedInvariant m (runTrace st trace) ∧
    (runTrace st trace).got = st.got ∧
    (runTrace st trace).prot = .protRead ∧
    (runTrace st trace).arch = st.arch := by
  induction trace generalizing st with
  | nil =>
    exact ⟨hinv, rfl, hinv.isProtRead, rfl⟩
  | cons act rest ih =>
    have ⟨hinv1, hgot1, harch1⟩ := step_preserves_locked_invariant hinv act
    have ⟨hinv2, hgot2, hprot2, harch2⟩ := ih hinv1
    exact ⟨hinv2, Eq.trans hgot2 hgot1, hprot2, Eq.trans harch2 harch1⟩

/-- Theorem 13: Once locked `PROT_READ`, any attempted `.zed_got` overwrite always
    faults without mutating any slot. -/
theorem locked_got_overwrite_always_faults {st : RuntimeState}
    (hprot : st.prot = .protRead) (slot : SlotIdx) (malicious : GotSlot) :
    (step st (.attemptGotOverwrite slot malicious)).got = st.got ∧
    (step st (.attemptGotOverwrite slot malicious)).faultCount = st.faultCount + 1 := by
  simp [step, hprot]

/-! ## Section 5: Indirect-Call Resolution, BTB Squash & CFI Landing-Pad Safety -/

/-- A compiled `.zed_got` indirect call site in `.text`. -/
structure CallSite where
  siteId           : CallSiteId
  slot             : SlotIdx
  expectedSym      : SymId
  expectedTypeHash : TypeHash
  deriving DecidableEq, Repr

/-- Architectural outcome of an indirect call through `.zed_got[cs.slot]`. -/
inductive CallOutcome where
  | dispatch (target : FuncPtr) (lp : LandingPad) (btbHit : Bool)
  | trapUnboundSlot (slot : SlotIdx)
  | trapSymMismatch (expected actual : SymId)
  | trapTypeHashMismatch (expected actual : TypeHash)
  | trapLandingPadMismatch (expected actual : LandingPad)
  | trapNullTarget (slot : SlotIdx)
  deriving DecidableEq, Repr

/-- Extract the architecturally committed callee pointer (if the call did not trap). -/
def committedTarget : CallOutcome → Option FuncPtr
  | .dispatch ptr _ _ => some ptr
  | _                 => none

/-- Resolve an indirect call through `.zed_got[cs.slot]` with CFI landing-pad
    verification and BTB prediction validation (mispredictions are squashed and
    re-dispatched to the locked `.zed_got` target). -/
def resolveIndirectCall (st : RuntimeState) (cs : CallSite) : CallOutcome :=
  match st.got cs.slot with
  | none => .trapUnboundSlot cs.slot
  | some entry =>
    if entry.targetPtr == 0 then
      .trapNullTarget cs.slot
    else if entry.symId != cs.expectedSym then
      .trapSymMismatch cs.expectedSym entry.symId
    else if entry.typeHash != cs.expectedTypeHash then
      .trapTypeHashMismatch cs.expectedTypeHash entry.typeHash
    else if entry.landingPad != requiredLandingPad st.arch then
      .trapLandingPadMismatch (requiredLandingPad st.arch) entry.landingPad
    else
      let btbHit :=
        match st.btb cs.siteId with
        | some predicted => predicted == entry.targetPtr
        | none           => false
      .dispatch entry.targetPtr entry.landingPad btbHit

/-- Theorem 14 (Main Safety Theorem): Once initialized and locked `PROT_READ`,
    after any arbitrary runtime trace, every valid call site through slot `i`
    resolves to the unique manifest-verified function pointer for symbol `i`,
    with a valid non-null address and architecture-matching CFI landing pad. -/
theorem locked_call_resolves_to_unique_manifest_ptr
    (arch : Arch) (m : List ManifestEntry) (hwf : ManifestWellFormed arch m)
    (btb0 : BtbTable) (data0 : Nat → UInt8) (trace : List RuntimeAction)
    (e : ManifestEntry) (hmem : e ∈ m) (cs : CallSite)
    (hslot : cs.slot = e.slot)
    (hsym  : cs.expectedSym = e.symId)
    (htype : cs.expectedTypeHash = e.typeHash) :
    let st := runTrace (initializeAndLock arch m btb0 data0) trace
    committedTarget (resolveIndirectCall st cs) = some e.funcPtr ∧
    e.funcPtr ≠ 0 ∧
    e.landingPad = requiredLandingPad arch ∧
    (∀ e' ∈ m, e'.symId = e.symId → e'.funcPtr = e.funcPtr) ∧
    (∀ e' ∈ m, e'.slot = cs.slot → e'.funcPtr = e.funcPtr) := by
  intro st
  have hinit : GotLockedInvariant m (initializeAndLock arch m btb0 data0) :=
    initializeAndLock_establishes_invariant arch m hwf btb0 data0
  have ⟨hinv, _, _, harch⟩ := trace_preserves_locked_invariant hinit trace
  have htarget : e.funcPtr ≠ 0 ∧ e.landingPad = requiredLandingPad arch :=
    hwf.validTargets e hmem
  have hlookup : lookupSlot m cs.slot = some e := by
    rw [hslot]
    exact lookupSlot_eq_some_of_mem hwf.slotUnique hmem
  have hgot : st.got cs.slot = some (manifestToGotSlot e) := by
    rw [hinv.gotMatches cs.slot, hlookup]
    rfl
  have harch_eq : st.arch = arch := harch
  have hcomm : committedTarget (resolveIndirectCall st cs) = some e.funcPtr := by
    simp only [resolveIndirectCall, hgot, manifestToGotSlot, harch_eq]
    have hnz : (e.funcPtr == 0) = false := by
      cases h : (e.funcPtr == 0)
      · rfl
      · exfalso
        exact htarget.1 (beq_iff_eq.mp h)
    have hsym_f : (e.symId != cs.expectedSym) = false := by
      rw [hsym]
      simp
    have htype_f : (e.typeHash != cs.expectedTypeHash) = false := by
      rw [htype]
      simp
    have hlp_f : (e.landingPad != requiredLandingPad arch) = false := by
      rw [htarget.2]
      simp
    simp [hnz, hsym_f, htype_f, hlp_f, committedTarget]
  refine ⟨hcomm, htarget.1, htarget.2, ?_, ?_⟩
  · intro e' hmem' hsym'
    have ⟨_, hptr, _⟩ := manifest_funcPtr_unique_for_sym hwf.symUnique hmem' hmem hsym'
    exact hptr
  · intro e' hmem' hslot'
    rw [hslot] at hslot'
    have heq := manifest_entry_unique_for_slot hwf.slotUnique hmem' hmem hslot'
    rw [heq]

/-- Theorem 15 (BTB Poisoning Immunity): Poisoning or aliasing the BTB entry for
    any call site `cs` with an arbitrary `evilPtr` cannot change the committed
    target of `resolveIndirectCall`; whenever `evilPtr` differs from the locked
    `.zed_got` target, `btbHit` is `false` (hardware squashes the misprediction). -/
theorem btb_poisoning_cannot_redirect_call
    (st : RuntimeState) (cs : CallSite) (evilPtr : FuncPtr) :
    committedTarget (resolveIndirectCall (step st (.poisonBtb cs.siteId evilPtr)) cs) =
    committedTarget (resolveIndirectCall st cs) := by
  simp only [resolveIndirectCall, step]
  cases st.got cs.slot with
  | none => rfl
  | some entry =>
    by_cases h0 : (entry.targetPtr == 0) = true
    · simp [h0]
    · by_cases h1 : (entry.symId != cs.expectedSym) = true
      · simp [h0, h1]
      · by_cases h2 : (entry.typeHash != cs.expectedTypeHash) = true
        · simp [h0, h1, h2]
        · by_cases h3 : (entry.landingPad != requiredLandingPad st.arch) = true
          · simp [h0, h1, h2, h3]
          · simp [h0, h1, h2, h3, committedTarget]

theorem btb_poisoning_squashes_misprediction
    (arch : Arch) (m : List ManifestEntry) (hwf : ManifestWellFormed arch m)
    (st : RuntimeState) (hinv : GotLockedInvariant m st) (harch : st.arch = arch)
    (e : ManifestEntry) (hmem : e ∈ m) (cs : CallSite)
    (hslot : cs.slot = e.slot) (hsym : cs.expectedSym = e.symId)
    (htype : cs.expectedTypeHash = e.typeHash)
    (evilPtr : FuncPtr) (hne : evilPtr ≠ e.funcPtr) :
    resolveIndirectCall (step st (.poisonBtb cs.siteId evilPtr)) cs =
    .dispatch e.funcPtr (requiredLandingPad arch) false := by
  have htarget := hwf.validTargets e hmem
  have hlookup : lookupSlot m cs.slot = some e := by
    rw [hslot]
    exact lookupSlot_eq_some_of_mem hwf.slotUnique hmem
  have hgot : st.got cs.slot = some (manifestToGotSlot e) := by
    rw [hinv.gotMatches cs.slot, hlookup]
    rfl
  have hnz : (e.funcPtr == 0) = false := by
    cases h : (e.funcPtr == 0)
    · rfl
    · exfalso; exact htarget.1 (beq_iff_eq.mp h)
  have hne_beq : (evilPtr == e.funcPtr) = false := by
    cases h : (evilPtr == e.funcPtr)
    · rfl
    · exfalso; exact hne (beq_iff_eq.mp h)
  simp [resolveIndirectCall, step, hgot, manifestToGotSlot, harch,
        hnz, hsym, htype, htarget.2, updateFn, hne_beq]

/-- Theorem 16 (Fail-Closed Unbound Slot): Calling through any slot not declared
    in the manifest always traps and never commits a target pointer. -/
theorem unbound_slot_always_traps {m : List ManifestEntry} {st : RuntimeState}
    (hinv : GotLockedInvariant m st) (cs : CallSite)
    (hunbound : lookupSlot m cs.slot = none) :
    resolveIndirectCall st cs = .trapUnboundSlot cs.slot ∧
    committedTarget (resolveIndirectCall st cs) = none := by
  have hgot : st.got cs.slot = none := by
    rw [hinv.gotMatches cs.slot, hunbound]
    rfl
  simp [resolveIndirectCall, hgot, committedTarget]

/-- Theorem 17 (Fail-Closed Type-Hash Confusion): Calling a valid slot with a
    mismatched ZABI type hash always traps and never commits a target pointer. -/
theorem type_confusion_call_always_traps {arch : Arch} {m : List ManifestEntry}
    (hwf : ManifestWellFormed arch m) {st : RuntimeState}
    (hinv : GotLockedInvariant m st) {e : ManifestEntry} (hmem : e ∈ m)
    (cs : CallSite) (hslot : cs.slot = e.slot) (hsym : cs.expectedSym = e.symId)
    (htypeNe : e.typeHash ≠ cs.expectedTypeHash) :
    resolveIndirectCall st cs = .trapTypeHashMismatch cs.expectedTypeHash e.typeHash ∧
    committedTarget (resolveIndirectCall st cs) = none := by
  have htarget := hwf.validTargets e hmem
  have hlookup : lookupSlot m cs.slot = some e := by
    rw [hslot]
    exact lookupSlot_eq_some_of_mem hwf.slotUnique hmem
  have hgot : st.got cs.slot = some (manifestToGotSlot e) := by
    rw [hinv.gotMatches cs.slot, hlookup]
    rfl
  have hnz : (e.funcPtr == 0) = false := by
    cases h : (e.funcPtr == 0)
    · rfl
    · exfalso; exact htarget.1 (beq_iff_eq.mp h)
  have hne_bne : (e.typeHash != cs.expectedTypeHash) = true := by
    cases h : (e.typeHash != cs.expectedTypeHash)
    · exfalso
      have heq : e.typeHash = cs.expectedTypeHash := by
        simp [bne] at h
        exact h
      exact htypeNe heq
    · rfl
  simp [resolveIndirectCall, hgot, manifestToGotSlot, hnz, hsym, hne_bne, committedTarget]

/-- Theorem 18 (Cross-Callsite Determinism): Any two call sites targeting the same
    `.zed_got` slot with the same symbol and type hash resolve to the exact same
    committed target, regardless of distinct `siteId`s or distinct BTB entries. -/
theorem two_callsites_same_slot_resolve_identically
    (st : RuntimeState) (cs1 cs2 : CallSite)
    (hslot : cs1.slot = cs2.slot)
    (hsym  : cs1.expectedSym = cs2.expectedSym)
    (htype : cs1.expectedTypeHash = cs2.expectedTypeHash) :
    committedTarget (resolveIndirectCall st cs1) =
    committedTarget (resolveIndirectCall st cs2) := by
  simp only [resolveIndirectCall, hslot, hsym, htype]
  cases st.got cs2.slot with
  | none => rfl
  | some entry =>
    by_cases h0 : (entry.targetPtr == 0) = true
    · simp [h0]
    · by_cases h1 : (entry.symId != cs2.expectedSym) = true
      · simp [h0, h1]
      · by_cases h2 : (entry.typeHash != cs2.expectedTypeHash) = true
        · simp [h0, h1, h2]
        · by_cases h3 : (entry.landingPad != requiredLandingPad st.arch) = true
          · simp [h0, h1, h2, h3]
          · simp [h0, h1, h2, h3, committedTarget]

/-! ## Section 6: Negative-Control Counterexamples (Necessity of Each Guard) -/

/-- Theorem 19 (Negative Control 1): Omitting `PROT_READ` RELRO locking allows a
    single `attemptGotOverwrite` to hijack an indirect call to an attacker pointer. -/
theorem neg_unlocked_got_allows_hijack :
    ∃ (st : RuntimeState) (cs : CallSite) (verifiedPtr evilPtr : FuncPtr),
      st.prot = .protRW ∧
      evilPtr ≠ verifiedPtr ∧
      committedTarget (resolveIndirectCall st cs) = some verifiedPtr ∧
      committedTarget
        (resolveIndirectCall
          (step st (.attemptGotOverwrite cs.slot ⟨cs.expectedSym, cs.expectedTypeHash, evilPtr, .endbr64⟩))
          cs) = some evilPtr := by
  let cs : CallSite := ⟨1, 0, 42, 999⟩
  let st : RuntimeState :=
    { arch           := .x86_64
      prot           := .protRW
      got            := updateFn emptyGot 0 (some ⟨42, 999, 0x401000, .endbr64⟩)
      btb            := fun _ => none
      dataMem        := fun _ => 0
      faultCount     := 0
      btbSquashCount := 0 }
  refine ⟨st, cs, 0x401000, 0xDEAD0000, rfl, by decide, ?_, ?_⟩
  · simp [st, cs, resolveIndirectCall, updateFn, requiredLandingPad, committedTarget]
  · simp [st, cs, step, resolveIndirectCall, updateFn, requiredLandingPad, committedTarget]

/-- Theorem 20 (Negative Control 2): Omitting `SlotUnique` allows two distinct
    symbols in the manifest to collide on slot `0`, clobbering the first symbol's
    verified pointer during initialization. -/
theorem neg_duplicate_slot_breaks_uniqueness :
    ∃ (m : List ManifestEntry) (e1 e2 : ManifestEntry),
      e1 ∈ m ∧ e2 ∈ m ∧
      e1.slot = 0 ∧ e2.slot = 0 ∧
      e1.symId ≠ e2.symId ∧
      e1.funcPtr ≠ e2.funcPtr ∧
      populateGot emptyGot m 0 = some (manifestToGotSlot e2) ∧
      populateGot emptyGot m 0 ≠ some (manifestToGotSlot e1) := by
  let e1 : ManifestEntry := ⟨0, 10, 100, 0x401000, .endbr64⟩
  let e2 : ManifestEntry := ⟨0, 20, 200, 0x402000, .endbr64⟩
  refine ⟨[e1, e2], e1, e2, List.Mem.head _, List.Mem.tail _ (List.Mem.head _),
          rfl, rfl, by decide, by decide, ?_, ?_⟩
  · simp [e2, populateGot, writeGotEntry, updateFn, manifestToGotSlot]
  · simp [e1, e2, populateGot, writeGotEntry, updateFn, manifestToGotSlot]

/-- Naive unsafe resolver that blindly trusts the BTB prediction without checking `.zed_got`. -/
def unsafeResolveTrustingBtb (st : RuntimeState) (cs : CallSite) : Option FuncPtr :=
  match st.btb cs.siteId with
  | some predicted => some predicted
  | none           => committedTarget (resolveIndirectCall st cs)

/-- Theorem 21 (Negative Control 3): Even when `.zed_got` is locked `PROT_READ`,
    blindly trusting an unverified BTB prediction allows `poisonBtb` to redirect
    control flow to an arbitrary attacker pointer. -/
theorem neg_unverified_btb_allows_hijack :
    ∃ (m : List ManifestEntry) (st : RuntimeState) (cs : CallSite) (verifiedPtr evilPtr : FuncPtr),
      ManifestWellFormed .x86_64 m ∧
      GotLockedInvariant m st ∧
      evilPtr ≠ verifiedPtr ∧
      unsafeResolveTrustingBtb (step st (.poisonBtb cs.siteId evilPtr)) cs = some evilPtr ∧
      committedTarget (resolveIndirectCall (step st (.poisonBtb cs.siteId evilPtr)) cs) = some verifiedPtr := by
  let e : ManifestEntry := ⟨0, 7, 777, 0x401000, .endbr64⟩
  let m : List ManifestEntry := [e]
  let st : RuntimeState := initializeAndLock .x86_64 m (fun _ => none) (fun _ => 0)
  let cs : CallSite := ⟨3, 0, 7, 777⟩
  have hwf : ManifestWellFormed .x86_64 m :=
    { slotUnique := by
        show SlotUnique [e]
        exact ⟨(fun _ h => nomatch h), trivial⟩
      symUnique  := by
        show SymUnique [e]
        exact ⟨(fun _ h => nomatch h), trivial⟩
      validTargets := by
        intro x hx
        simp only [m, List.mem_singleton] at hx
        subst hx
        exact ⟨by decide, rfl⟩ }
  have hinv : GotLockedInvariant m st :=
    initializeAndLock_establishes_invariant .x86_64 m hwf (fun _ => none) (fun _ => 0)
  refine ⟨m, st, cs, 0x401000, 0xBAD00000, hwf, hinv, by decide, ?_, ?_⟩
  · simp [unsafeResolveTrustingBtb, step, cs, updateFn]
  · simp [st, m, e, cs, initializeAndLock, populateGot, writeGotEntry, step,
          resolveIndirectCall, updateFn, manifestToGotSlot, requiredLandingPad, committedTarget]

end ZedVerify.ZabiGotBtbSafetyProof
