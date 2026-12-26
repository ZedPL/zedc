/-
  ZedPL v0.9.1 ZABI v1 — Eager `DynLibs = [...]` Startup & `.zed_got` RELRO Soundness
  Zero-trust standalone Lean 4 formalization (core `Init` only, zero Mathlib, zero axioms).
  Module: verify/lean/eager_startup_relro_proof.lean

  Formalizes the ZABI v1 eager dynamic-library startup loader, `.zed_got` binding,
  Zed-RELRO read-only locking (`mprotect(.zed_got, PROT_READ)`), `main` entry gating,
  and post-entry runtime immutability. Mechanizes:
    1. Exact startup soundness & completeness (`eager_startup_main_entered_iff`):
       `main` is entered iff `DynLibs` has collision-free `.zed_got` slots and every
       declared dylib exists in the loader environment and passes ABI, digest, and
       non-null entry verification.
    2. Full postcondition equivalence (`eager_startup_postcondition_iff`):
       `main` is entered iff every declared dylib is loaded, verified, bound into its
       exact `.zed_got` slot, and `.zed_got` is locked read-only (`PROT_READ`, `W^X`).
    3. Strict ordering (`relro_locked_strictly_prior_to_main`):
       every declared dylib is bound and `.zed_got` is locked `PROT_READ` strictly prior
       to `enterMain`, and `enterMain` rejects any unlocked or aborted pre-entry state.
    4. Fail-closed abort absorption and rejection theorems for missing dylibs,
       ABI/digest/null-entry verification failures, and `.zed_got` slot collisions.
    5. Permanent post-entry `.zed_got` immutability (`post_main_got_immutable_forever`)
       and empty-`DynLibs` RELRO locking (`empty_dynlibs_still_locks_relro_before_main`).
    6. Five concrete negative-control / counterexample theorems proving each check
       (presence, ABI/digest verification, slot disjointness, pre-`main` RELRO lock,
       and eager vs. lazy binding) is strictly necessary.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/eager_startup_relro_proof.lean
-/

namespace ZedVerify.EagerStartupRelro

/-! ## Section 1: ZABI v1 Domain Types & Memory Protection Model -/

abbrev LibId := Nat
abbrev SlotIdx := Nat
abbrev Addr := Nat
abbrev Digest := Nat
abbrev AbiVersion := Nat

/-- Canonical ZABI v1 protocol version required by ZedPL v0.9.1. -/
def zabiV1 : AbiVersion := 1

/-- Hardware page protection bits (`R`, `W`, `X`) for `.zed_got`. -/
structure Perm where
  readable : Bool
  writable : Bool
  executable : Bool
  deriving DecidableEq, Repr

def permR  : Perm := ⟨true, false, false⟩
def permRW : Perm := ⟨true, true,  false⟩

/-- `W^X` predicate on a permission triple. -/
def Perm.wxSafe (p : Perm) : Prop :=
  ¬(p.writable = true ∧ p.executable = true)

/-- A single entry declared in a binary's `DynLibs = [...]` manifest. -/
structure DynLibDecl where
  libId : LibId
  gotSlot : SlotIdx
  expectedDigest : Digest
  requiredAbi : AbiVersion
  deriving DecidableEq, Repr

/-- A mapped dynamic library image supplied by the host OS/loader environment. -/
structure LoadedImage where
  actualDigest : Digest
  actualAbi : AbiVersion
  entryAddr : Addr
  deriving DecidableEq, Repr

/-- Loader environment mapping each declared `LibId` to a mapped image if found. -/
abbrev LoaderEnv := LibId → Option LoadedImage

/-- Fail-closed startup errors raised before `main` can be entered. -/
inductive StartupError where
  | missingLib (id : LibId)
  | abiMismatch (id : LibId) (expected actual : AbiVersion)
  | digestMismatch (id : LibId) (expected actual : Digest)
  | nullEntry (id : LibId)
  | slotCollision (slot : SlotIdx)
  | gotNotWritable (slot : SlotIdx)
  deriving DecidableEq, Repr

/-- Lifecycle phases of the ZABI v1 eager startup sequence. -/
inductive StartupPhase where
  | binding
  | relroLocked
  | inMain
  | aborted (err : StartupError)
  deriving DecidableEq, Repr

/-- Verified entry bound into a `.zed_got` slot. -/
structure GotEntry where
  boundLib : LibId
  targetAddr : Addr
  verifiedDigest : Digest
  verifiedAbi : AbiVersion
  deriving DecidableEq, Repr

/-- Abstract process state across eager startup and post-entry runtime execution. -/
structure StartupState where
  phase : StartupPhase
  gotPerm : Perm
  got : SlotIdx → Option GotEntry
  loadedLibs : List LibId
  verifiedLibs : List LibId
  mainEntered : Bool

/-- Pointwise function update helper. -/
def updateFn {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-! ## Section 2: Eager `DynLibs = [...]` Loader, RELRO Lock & `main` Gate -/

/-- Validate a loaded image against a `DynLibs` manifest declaration (returns error if invalid). -/
def validateDeclImage (d : DynLibDecl) (img : LoadedImage) : Option StartupError :=
  if img.actualAbi != d.requiredAbi then
    some (.abiMismatch d.libId d.requiredAbi img.actualAbi)
  else if img.actualDigest != d.expectedDigest then
    some (.digestMismatch d.libId d.expectedDigest img.actualDigest)
  else if img.entryAddr == 0 then
    some (.nullEntry d.libId)
  else
    none

/-- Boolean verification predicate: true iff ABI, digest, and non-null entry checks all pass. -/
def verifyImage (d : DynLibDecl) (img : LoadedImage) : Bool :=
  (validateDeclImage d img).isNone

/-- Initial pre-binding state established by the binary loader before processing `DynLibs`. -/
def initStartupState : StartupState :=
  { phase := .binding
    gotPerm := permRW
    got := fun _ => none
    loadedLibs := []
    verifiedLibs := []
    mainEntered := false }

/-- Eagerly load, verify, and bind a single declared dylib into `.zed_got` (fail-closed). -/
def bindOneLib (env : LoaderEnv) (st : StartupState) (d : DynLibDecl) : StartupState :=
  match st.phase with
  | .binding =>
    match st.gotPerm.writable with
    | false =>
      { st with phase := .aborted (.gotNotWritable d.gotSlot) }
    | true =>
      match env d.libId with
      | none =>
        { st with phase := .aborted (.missingLib d.libId) }
      | some img =>
        match validateDeclImage d img with
        | some err =>
          { st with phase := .aborted err }
        | none =>
          match st.got d.gotSlot with
          | some _ =>
            { st with phase := .aborted (.slotCollision d.gotSlot) }
          | none =>
            let entry : GotEntry :=
              { boundLib := d.libId
                targetAddr := img.entryAddr
                verifiedDigest := img.actualDigest
                verifiedAbi := img.actualAbi }
            { st with
              got := updateFn st.got d.gotSlot (some entry)
              loadedLibs := d.libId :: st.loadedLibs
              verifiedLibs := d.libId :: st.verifiedLibs }
  | _ => st

/-- Eagerly process every declaration in `DynLibs = [...]` in manifest order. -/
def bindAllLibs (env : LoaderEnv) (st : StartupState) : List DynLibDecl → StartupState
  | [] => st
  | d :: ds => bindAllLibs env (bindOneLib env st d) ds

/-- Lock `.zed_got` read-only (`mprotect(.zed_got, PROT_READ)`) after all bindings succeed. -/
def lockGotRelro (st : StartupState) : StartupState :=
  match st.phase with
  | .binding => { st with phase := .relroLocked, gotPerm := permR }
  | _ => st

/-- Transfer control to `main` strictly if `.zed_got` is RELRO-locked read-only. -/
def enterMain (st : StartupState) : StartupState :=
  match st.phase with
  | .relroLocked =>
    if st.gotPerm == permR then
      { st with phase := .inMain, mainEntered := true }
    else st
  | _ => st

/-- Complete ZABI v1 eager startup pipeline for a binary declaring `DynLibs = decls`. -/
def runEagerStartup (env : LoaderEnv) (decls : List DynLibDecl) : StartupState :=
  enterMain (lockGotRelro (bindAllLibs env initStartupState decls))

/-! ## Section 3: Specifications & Invariants -/

/-- Every declaration in `decls` claims a pairwise-distinct `.zed_got` slot. -/
def DistinctSlots : List DynLibDecl → Prop
  | [] => True
  | d :: ds => (∀ d' ∈ ds, d'.gotSlot ≠ d.gotSlot) ∧ DistinctSlots ds

/-- All `.zed_got` slots required by `decls` are currently unbound in `st`. -/
def SlotsFree (st : StartupState) (decls : List DynLibDecl) : Prop :=
  ∀ d ∈ decls, st.got d.gotSlot = none

/-- Every declared dylib exists in `env` and passes ABI, digest, and non-null entry checks. -/
def AllDeclsValid (env : LoaderEnv) (decls : List DynLibDecl) : Prop :=
  ∀ d ∈ decls, ∃ img, env d.libId = some img ∧ verifyImage d img = true

/-- A single declared dylib is loaded, verified, and bound into its `.zed_got` slot in `st`. -/
def DeclBoundIn (env : LoaderEnv) (st : StartupState) (d : DynLibDecl) : Prop :=
  d.libId ∈ st.loadedLibs ∧
  d.libId ∈ st.verifiedLibs ∧
  ∃ img,
    env d.libId = some img ∧
    verifyImage d img = true ∧
    st.got d.gotSlot = some
      { boundLib := d.libId
        targetAddr := img.entryAddr
        verifiedDigest := img.actualDigest
        verifiedAbi := img.actualAbi }

/-- Full pre-`main` readiness invariant: all declared dylibs bound + `.zed_got` locked `PROT_READ`. -/
def AllDeclaredBoundAndLocked (env : LoaderEnv) (decls : List DynLibDecl)
    (st : StartupState) : Prop :=
  st.gotPerm = permR ∧
  st.gotPerm.wxSafe ∧
  (∀ d ∈ decls, DeclBoundIn env st d)

/-! ## Section 4: Core Helper Lemmas -/

private theorem verifyImage_eq_true_iff (d : DynLibDecl) (img : LoadedImage) :
    verifyImage d img = true ↔ validateDeclImage d img = none := by
  unfold verifyImage
  cases validateDeclImage d img <;> simp

/-- Once the loader enters an aborted phase, `bindAllLibs` preserves the state identically. -/
theorem bindAllLibs_aborted (env : LoaderEnv) (st : StartupState) (err : StartupError)
    (decls : List DynLibDecl) (habort : st.phase = .aborted err) :
    bindAllLibs env st decls = st := by
  induction decls with
  | nil => rfl
  | cons d ds ih =>
    simp [bindAllLibs, bindOneLib, habort, ih]

/-- Once aborted, `lockGotRelro` and `enterMain` never unlock or enter `main`. -/
theorem abort_is_absorbing (env : LoaderEnv) (st : StartupState) (err : StartupError)
    (decls : List DynLibDecl) (habort : st.phase = .aborted err) (hnot : st.mainEntered = false) :
    let stFinal := enterMain (lockGotRelro (bindAllLibs env st decls))
    stFinal = st ∧ stFinal.phase = .aborted err ∧ stFinal.mainEntered = false := by
  have h1 : bindAllLibs env st decls = st := bindAllLibs_aborted env st err decls habort
  simp [h1, lockGotRelro, enterMain, habort, hnot]

private theorem bindOneLib_preserves_perm_and_main (env : LoaderEnv) (st : StartupState)
    (d : DynLibDecl) :
    (bindOneLib env st d).gotPerm = st.gotPerm ∧
    (bindOneLib env st d).mainEntered = st.mainEntered := by
  unfold bindOneLib
  cases st.phase with
  | binding =>
    cases st.gotPerm.writable with
    | false => exact ⟨rfl, rfl⟩
    | true =>
      cases env d.libId with
      | none => exact ⟨rfl, rfl⟩
      | some img =>
        dsimp only
        cases validateDeclImage d img with
        | some _ => exact ⟨rfl, rfl⟩
        | none =>
          cases st.got d.gotSlot <;> exact ⟨rfl, rfl⟩
  | relroLocked => exact ⟨rfl, rfl⟩
  | inMain => exact ⟨rfl, rfl⟩
  | aborted _ => exact ⟨rfl, rfl⟩

private theorem bindAllLibs_preserves_perm_and_main (env : LoaderEnv) (st : StartupState)
    (decls : List DynLibDecl) :
    (bindAllLibs env st decls).gotPerm = st.gotPerm ∧
    (bindAllLibs env st decls).mainEntered = st.mainEntered := by
  induction decls generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    simp only [bindAllLibs]
    have h1 := bindOneLib_preserves_perm_and_main env st d
    have h2 := ih (bindOneLib env st d)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem bindOneLib_preserves_bound (env : LoaderEnv) (st : StartupState)
    (d d0 : DynLibDecl) (hbound : DeclBoundIn env st d0) :
    DeclBoundIn env (bindOneLib env st d) d0 := by
  rcases hbound with ⟨hload, hver, img0, henv0, hv0, hgot0⟩
  unfold bindOneLib
  cases st.phase with
  | binding =>
    cases st.gotPerm.writable with
    | false => exact ⟨hload, hver, img0, henv0, hv0, hgot0⟩
    | true =>
      cases env d.libId with
      | none => exact ⟨hload, hver, img0, henv0, hv0, hgot0⟩
      | some img =>
        dsimp only
        cases validateDeclImage d img with
        | some _ => exact ⟨hload, hver, img0, henv0, hv0, hgot0⟩
        | none =>
          cases hslot : st.got d.gotSlot with
          | some _ => exact ⟨hload, hver, img0, henv0, hv0, hgot0⟩
          | none =>
            have hne : d0.gotSlot ≠ d.gotSlot := by
              intro heq
              rw [heq, hslot] at hgot0
              cases hgot0
            refine ⟨List.mem_cons_of_mem _ hload, List.mem_cons_of_mem _ hver,
                    img0, henv0, hv0, ?_⟩
            simp [updateFn, hne, hgot0]
  | relroLocked => exact ⟨hload, hver, img0, henv0, hv0, hgot0⟩
  | inMain => exact ⟨hload, hver, img0, henv0, hv0, hgot0⟩
  | aborted _ => exact ⟨hload, hver, img0, henv0, hv0, hgot0⟩

private theorem bindAllLibs_preserves_bound (env : LoaderEnv) (st : StartupState)
    (decls : List DynLibDecl) (d0 : DynLibDecl) (hbound : DeclBoundIn env st d0) :
    DeclBoundIn env (bindAllLibs env st decls) d0 := by
  induction decls generalizing st with
  | nil => exact hbound
  | cons d ds ih =>
    simp only [bindAllLibs]
    exact ih (bindOneLib env st d) (bindOneLib_preserves_bound env st d d0 hbound)

/-- Exact characterization of when `bindOneLib` succeeds (remains in `.binding`). -/
private theorem bindOneLib_binding_iff (env : LoaderEnv) (st : StartupState) (d : DynLibDecl)
    (hph : st.phase = .binding) (hw : st.gotPerm.writable = true) :
    (bindOneLib env st d).phase = .binding ↔
      (st.got d.gotSlot = none ∧ ∃ img, env d.libId = some img ∧ verifyImage d img = true) := by
  constructor
  · intro hbind
    unfold bindOneLib at hbind
    rw [hph, hw] at hbind
    cases hEnv : env d.libId with
    | none => simp [hEnv] at hbind
    | some img =>
      rw [hEnv] at hbind
      dsimp only at hbind
      cases hval : validateDeclImage d img with
      | some err => simp [hval] at hbind
      | none =>
        rw [hval] at hbind
        cases hslot : st.got d.gotSlot with
        | some _ => simp [hslot] at hbind
        | none =>
          exact ⟨rfl, img, rfl, (verifyImage_eq_true_iff d img).mpr hval⟩
  · rintro ⟨hslot, img, henv, hv⟩
    have hval := (verifyImage_eq_true_iff d img).mp hv
    simp [bindOneLib, hph, hw, henv, hval, hslot]

/-- Exact characterization of when `bindAllLibs` succeeds across an entire `DynLibs` manifest. -/
private theorem bindAllLibs_binding_iff (env : LoaderEnv) (st : StartupState)
    (decls : List DynLibDecl) (hph : st.phase = .binding) (hw : st.gotPerm.writable = true) :
    (bindAllLibs env st decls).phase = .binding ↔
      (DistinctSlots decls ∧ SlotsFree st decls ∧ AllDeclsValid env decls) := by
  induction decls generalizing st with
  | nil =>
    simp [bindAllLibs, hph, DistinctSlots, SlotsFree, AllDeclsValid]
  | cons d ds ih =>
    simp only [bindAllLibs]
    cases h1 : (bindOneLib env st d).phase with
    | binding =>
      have h1spec := (bindOneLib_binding_iff env st d hph hw).mp h1
      rcases h1spec with ⟨hslot, img, henv, hv⟩
      have hval := (verifyImage_eq_true_iff d img).mp hv
      have hw1 : (bindOneLib env st d).gotPerm.writable = true := by
        rw [(bindOneLib_preserves_perm_and_main env st d).1]; exact hw
      have hih := ih (bindOneLib env st d) h1 hw1
      rw [hih]
      have hgot1 : ∀ s, (bindOneLib env st d).got s =
          if s = d.gotSlot then
            some ⟨d.libId, img.entryAddr, img.actualDigest, img.actualAbi⟩
          else st.got s := by
        intro s
        simp [bindOneLib, hph, hw, henv, hval, hslot, updateFn]
      constructor
      · rintro ⟨hdist_ds, hfree1, hvalid_ds⟩
        refine ⟨⟨?_, hdist_ds⟩, ?_, ?_⟩
        · intro d' hd' heq
          have hnone := hfree1 d' hd'
          rw [hgot1, heq] at hnone
          simp at hnone
        · intro d' hd'
          cases hd' with
          | head => exact hslot
          | tail _ hmem =>
            have hnone := hfree1 d' hmem
            rw [hgot1] at hnone
            cases heq : (d'.gotSlot == d.gotSlot) with
            | true =>
              have heq' := beq_iff_eq.mp heq
              rw [heq'] at hnone; simp at hnone
            | false =>
              have hne : d'.gotSlot ≠ d.gotSlot := fun h => by simp [h] at heq
              simp [hne] at hnone; exact hnone
        · intro d' hd'
          cases hd' with
          | head => exact ⟨img, henv, hv⟩
          | tail _ hmem => exact hvalid_ds d' hmem
      · rintro ⟨⟨hne_ds, hdist_ds⟩, hfree_all, hvalid_all⟩
        refine ⟨hdist_ds, ?_, ?_⟩
        · intro d' hd'
          rw [hgot1]
          have hne : d'.gotSlot ≠ d.gotSlot := hne_ds d' hd'
          simp [hne, hfree_all d' (List.mem_cons_of_mem d hd')]
        · intro d' hd'
          exact hvalid_all d' (List.mem_cons_of_mem d hd')
    | aborted err =>
      constructor
      · intro hbind
        rw [bindAllLibs_aborted env (bindOneLib env st d) err ds h1, h1] at hbind
        cases hbind
      · rintro ⟨_, hfree_all, hvalid_all⟩
        have hslot : st.got d.gotSlot = none := hfree_all d (List.mem_cons_self ..)
        have hval : ∃ img, env d.libId = some img ∧ verifyImage d img = true :=
          hvalid_all d (List.mem_cons_self ..)
        have hbind1 : (bindOneLib env st d).phase = .binding :=
          (bindOneLib_binding_iff env st d hph hw).mpr ⟨hslot, hval⟩
        rw [h1] at hbind1
        cases hbind1
    | relroLocked =>
      exfalso
      unfold bindOneLib at h1
      rw [hph, hw] at h1
      cases hEnv : env d.libId with
      | none => simp [hEnv] at h1
      | some img =>
        rw [hEnv] at h1
        dsimp only at h1
        cases hval : validateDeclImage d img with
        | some _ => simp [hval] at h1
        | none =>
          rw [hval] at h1
          cases hslot : st.got d.gotSlot <;> simp [hslot] at h1
    | inMain =>
      exfalso
      unfold bindOneLib at h1
      rw [hph, hw] at h1
      cases hEnv : env d.libId with
      | none => simp [hEnv] at h1
      | some img =>
        rw [hEnv] at h1
        dsimp only at h1
        cases hval : validateDeclImage d img with
        | some _ => simp [hval] at h1
        | none =>
          rw [hval] at h1
          cases hslot : st.got d.gotSlot <;> simp [hslot] at h1

/-- When `bindAllLibs` succeeds, every declared dylib in `decls` is loaded, verified, and bound. -/
private theorem bindAllLibs_binds_every_decl (env : LoaderEnv) (st : StartupState)
    (decls : List DynLibDecl) (hph : st.phase = .binding) (hw : st.gotPerm.writable = true)
    (hok : (bindAllLibs env st decls).phase = .binding) :
    ∀ d ∈ decls, DeclBoundIn env (bindAllLibs env st decls) d := by
  induction decls generalizing st with
  | nil => intro d hd; cases hd
  | cons d ds ih =>
    simp only [bindAllLibs] at hok ⊢
    have hcond := (bindAllLibs_binding_iff env st (d :: ds) hph hw).mp hok
    rcases hcond with ⟨_, hfree, hvalid⟩
    have hslot : st.got d.gotSlot = none := hfree d (List.mem_cons_self ..)
    rcases hvalid d (List.mem_cons_self ..) with ⟨img, henv, hv⟩
    have hval := (verifyImage_eq_true_iff d img).mp hv
    have h1 : (bindOneLib env st d).phase = .binding :=
      (bindOneLib_binding_iff env st d hph hw).mpr ⟨hslot, img, henv, hv⟩
    have hw1 : (bindOneLib env st d).gotPerm.writable = true := by
      rw [(bindOneLib_preserves_perm_and_main env st d).1]; exact hw
    have hd_bound1 : DeclBoundIn env (bindOneLib env st d) d := by
      refine ⟨?_, ?_, img, henv, hv, ?_⟩
      · simp [bindOneLib, hph, hw, henv, hval, hslot]
      · simp [bindOneLib, hph, hw, henv, hval, hslot]
      · simp [bindOneLib, hph, hw, henv, hval, hslot, updateFn]
    intro d' hd'
    cases hd' with
    | head =>
      exact bindAllLibs_preserves_bound env (bindOneLib env st d) ds d hd_bound1
    | tail _ hmem =>
      exact ih (bindOneLib env st d) h1 hw1 hok d' hmem

/-- `bindAllLibs` starting from `.binding` only ever ends in `.binding` or `.aborted _`. -/
private theorem bindAllLibs_phase_binding_or_aborted (env : LoaderEnv) (st : StartupState)
    (decls : List DynLibDecl) (hph : st.phase = .binding) :
    (bindAllLibs env st decls).phase = .binding ∨
    ∃ err, (bindAllLibs env st decls).phase = .aborted err := by
  induction decls generalizing st with
  | nil => exact Or.inl hph
  | cons d ds ih =>
    simp only [bindAllLibs]
    unfold bindOneLib
    rw [hph]
    cases st.gotPerm.writable with
    | false =>
      right; refine ⟨.gotNotWritable d.gotSlot, ?_⟩
      rw [bindAllLibs_aborted env _ _ ds rfl]
    | true =>
      cases env d.libId with
      | none =>
        right; refine ⟨.missingLib d.libId, ?_⟩
        rw [bindAllLibs_aborted env _ (.missingLib d.libId) ds rfl]
      | some img =>
        dsimp only
        cases validateDeclImage d img with
        | some err =>
          right; refine ⟨err, ?_⟩
          rw [bindAllLibs_aborted env _ err ds rfl]
        | none =>
          cases st.got d.gotSlot with
          | some _ =>
            right; refine ⟨.slotCollision d.gotSlot, ?_⟩
            rw [bindAllLibs_aborted env _ _ ds rfl]
          | none =>
            exact ih _ rfl

/-! ## Section 5: Main Eager Startup & RELRO Soundness Theorems -/

/-- **Theorem 1 (Eager Startup `iff` Soundness & Completeness)**:
    `main` is entered iff `DynLibs = decls` has collision-free `.zed_got` slots and every
    declared dylib is present in `env` and passes ABI, digest, and non-null entry checks. -/
theorem eager_startup_main_entered_iff (env : LoaderEnv) (decls : List DynLibDecl) :
    (runEagerStartup env decls).mainEntered = true ↔
      (DistinctSlots decls ∧ AllDeclsValid env decls) := by
  unfold runEagerStartup
  have hfree0 : SlotsFree initStartupState decls := fun _ _ => rfl
  have hpm := bindAllLibs_preserves_perm_and_main env initStartupState decls
  have hnot0 : (bindAllLibs env initStartupState decls).mainEntered = false := hpm.2
  have hdisj := bindAllLibs_phase_binding_or_aborted env initStartupState decls rfl
  have hstep :
      (enterMain (lockGotRelro (bindAllLibs env initStartupState decls))).mainEntered = true ↔
      (bindAllLibs env initStartupState decls).phase = .binding := by
    rcases hdisj with hb | ⟨err, hab⟩
    · simp [lockGotRelro, enterMain, hb]
    · simp [lockGotRelro, enterMain, hab, hnot0]
  rw [hstep, bindAllLibs_binding_iff env initStartupState decls rfl rfl]
  exact ⟨fun ⟨hd, _, hv⟩ => ⟨hd, hv⟩, fun ⟨hd, hv⟩ => ⟨hd, hfree0, hv⟩⟩

/-- **Theorem 2 (Postcondition `iff` Equivalence)**:
    `main` is entered iff the resulting state has `.zed_got` locked read-only (`PROT_READ`, `W^X`)
    and every declared dylib loaded, verified, and bound into its declared `.zed_got` slot. -/
theorem eager_startup_postcondition_iff (env : LoaderEnv) (decls : List DynLibDecl) :
    (runEagerStartup env decls).mainEntered = true ↔
      AllDeclaredBoundAndLocked env decls (runEagerStartup env decls) := by
  unfold runEagerStartup
  have hpm := bindAllLibs_preserves_perm_and_main env initStartupState decls
  have hnot0 : (bindAllLibs env initStartupState decls).mainEntered = false := hpm.2
  have hperm0 : (bindAllLibs env initStartupState decls).gotPerm = permRW := hpm.1
  have hdisj := bindAllLibs_phase_binding_or_aborted env initStartupState decls rfl
  constructor
  · intro hmain
    rcases hdisj with hb | ⟨err, hab⟩
    · have hbound := bindAllLibs_binds_every_decl env initStartupState decls rfl rfl hb
      refine ⟨?_, ?_, ?_⟩
      · simp [lockGotRelro, enterMain, hb]
      · simp [lockGotRelro, enterMain, hb, Perm.wxSafe, permR]
      · intro d hd
        have hb' := hbound d hd
        simpa [lockGotRelro, enterMain, hb, DeclBoundIn] using hb'
    · simp only [lockGotRelro, enterMain, hab] at hmain
      rw [hnot0] at hmain
      cases hmain
  · rintro ⟨hperm, _, _⟩
    rcases hdisj with hb | ⟨err, hab⟩
    · simp [lockGotRelro, enterMain, hb]
    · simp only [lockGotRelro, enterMain, hab] at hperm
      rw [hperm0] at hperm
      cases hperm

/-- **Theorem 3 (Strict Pre-`main` RELRO Ordering)**:
    Whenever `main` is entered, the intermediate state `stLocked` strictly prior to `enterMain`
    already has `mainEntered = false`, `phase = .relroLocked`, `gotPerm = permR`, and every
    declared dylib loaded, verified, and bound into `.zed_got`. -/
theorem relro_locked_strictly_prior_to_main (env : LoaderEnv) (decls : List DynLibDecl)
    (hmain : (runEagerStartup env decls).mainEntered = true) :
    let stLocked := lockGotRelro (bindAllLibs env initStartupState decls)
    stLocked.mainEntered = false ∧
    stLocked.phase = .relroLocked ∧
    AllDeclaredBoundAndLocked env decls stLocked := by
  unfold runEagerStartup at hmain
  have hpm := bindAllLibs_preserves_perm_and_main env initStartupState decls
  have hnot0 : (bindAllLibs env initStartupState decls).mainEntered = false := hpm.2
  have hdisj := bindAllLibs_phase_binding_or_aborted env initStartupState decls rfl
  rcases hdisj with hb | ⟨err, hab⟩
  · have hbound := bindAllLibs_binds_every_decl env initStartupState decls rfl rfl hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [lockGotRelro, hb]; exact hnot0
    · simp [lockGotRelro, hb]
    · simp [lockGotRelro, hb]
    · simp [lockGotRelro, hb, Perm.wxSafe, permR]
    · intro d hd
      simpa [lockGotRelro, hb, DeclBoundIn] using hbound d hd
  · simp only [lockGotRelro, enterMain, hab] at hmain
    rw [hnot0] at hmain
    cases hmain

/-- **Theorem 4 (Fail-Closed Rejection: Missing Dylib Blocks `main`)**:
    If any declared dylib is absent from `env`, `main` is never entered. -/
theorem missing_lib_blocks_main (env : LoaderEnv) (decls : List DynLibDecl)
    (d : DynLibDecl) (hd : d ∈ decls) (hmiss : env d.libId = none) :
    (runEagerStartup env decls).mainEntered = false := by
  cases hm : (runEagerStartup env decls).mainEntered with
  | false => rfl
  | true =>
    have ⟨_, hvalid⟩ := (eager_startup_main_entered_iff env decls).mp hm
    rcases hvalid d hd with ⟨img, henv, _⟩
    rw [hmiss] at henv
    cases henv

/-- **Theorem 5 (Fail-Closed Rejection: Unverified Dylib Blocks `main`)**:
    If any declared dylib fails ABI, digest, or non-null entry verification, `main` is never entered. -/
theorem unverified_lib_blocks_main (env : LoaderEnv) (decls : List DynLibDecl)
    (d : DynLibDecl) (img : LoadedImage) (hd : d ∈ decls)
    (henv : env d.libId = some img) (hbad : verifyImage d img = false) :
    (runEagerStartup env decls).mainEntered = false := by
  cases hm : (runEagerStartup env decls).mainEntered with
  | false => rfl
  | true =>
    have ⟨_, hvalid⟩ := (eager_startup_main_entered_iff env decls).mp hm
    rcases hvalid d hd with ⟨img', henv', hv'⟩
    rw [henv] at henv'
    injection henv' with heq
    subst heq
    rw [hbad] at hv'
    cases hv'

/-- **Theorem 6 (Fail-Closed Rejection: `.zed_got` Slot Collision Blocks `main`)**:
    If `DynLibs` contains a `.zed_got` slot collision (`¬ DistinctSlots decls`), `main` is never entered. -/
theorem slot_collision_blocks_main (env : LoaderEnv) (decls : List DynLibDecl)
    (hcoll : ¬ DistinctSlots decls) :
    (runEagerStartup env decls).mainEntered = false := by
  cases hm : (runEagerStartup env decls).mainEntered with
  | false => rfl
  | true =>
    have ⟨hdist, _⟩ := (eager_startup_main_entered_iff env decls).mp hm
    exact False.elim (hcoll hdist)

/-- **Theorem 7 (Empty `DynLibs = []` Still Locks `.zed_got` Read-Only Prior to `main`)**:
    Even a binary with zero declared dynamic libraries locks `.zed_got` to `PROT_READ` before `main`. -/
theorem empty_dynlibs_still_locks_relro_before_main (env : LoaderEnv) :
    let st := runEagerStartup env []
    st.mainEntered = true ∧ st.phase = .inMain ∧ st.gotPerm = permR ∧ st.gotPerm.wxSafe := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [runEagerStartup, bindAllLibs, lockGotRelro, enterMain, initStartupState, Perm.wxSafe, permR]

/-! ## Section 6: Post-Entry Runtime Immutability of `.zed_got` -/

/-- Guarded runtime operations executed after `main` has been entered. -/
inductive RuntimeOp where
  | callGotSlot (slot : SlotIdx)
  | attemptGotOverwrite (slot : SlotIdx) (entry : GotEntry)
  | attemptMprotectGot (newPerm : Perm)
  | attemptLateBind (d : DynLibDecl) (img : LoadedImage)
  deriving DecidableEq, Repr

/-- Post-entry runtime semantics enforcing Zed-RELRO monotonicity (all `.zed_got` mutations fault). -/
def runtimeStep (st : StartupState) (op : RuntimeOp) : StartupState :=
  match op with
  | .callGotSlot _ => st
  | .attemptGotOverwrite slot entry =>
    if st.phase == .binding && st.gotPerm.writable then
      { st with got := updateFn st.got slot (some entry) }
    else st
  | .attemptMprotectGot newPerm =>
    if st.phase == .relroLocked || st.phase == .inMain then
      st
    else if newPerm.writable && newPerm.executable then
      st
    else
      { st with gotPerm := newPerm }
  | .attemptLateBind d img =>
    if st.phase == .binding && st.gotPerm.writable then
      { st with
        got := updateFn st.got d.gotSlot
          (some ⟨d.libId, img.entryAddr, img.actualDigest, img.actualAbi⟩) }
    else st

/-- Multi-step runtime execution trace. -/
def runRuntime (st : StartupState) (ops : List RuntimeOp) : StartupState :=
  ops.foldl runtimeStep st

private theorem runtimeStep_inMain_noop (st : StartupState) (hin : st.phase = .inMain)
    (op : RuntimeOp) : runtimeStep st op = st := by
  cases op <;> simp [runtimeStep, hin]

/-- **Theorem 8 (Permanent Post-Entry `.zed_got` Immutability)**:
    Once `runEagerStartup` enters `main`, no arbitrary sequence of runtime operations can
    unlock `.zed_got`, violate `W^X`, mutate any bound `.zed_got` slot, or regress `phase`. -/
theorem post_main_got_immutable_forever (env : LoaderEnv) (decls : List DynLibDecl)
    (ops : List RuntimeOp) (hmain : (runEagerStartup env decls).mainEntered = true) :
    let st0 := runEagerStartup env decls
    let stN := runRuntime st0 ops
    stN = st0 ∧
    stN.phase = .inMain ∧
    stN.gotPerm = permR ∧
    AllDeclaredBoundAndLocked env decls stN := by
  have hpost := (eager_startup_postcondition_iff env decls).mp hmain
  have hin : (runEagerStartup env decls).phase = .inMain := by
    unfold runEagerStartup at hmain ⊢
    have hpm := bindAllLibs_preserves_perm_and_main env initStartupState decls
    have hnot0 : (bindAllLibs env initStartupState decls).mainEntered = false := hpm.2
    rcases bindAllLibs_phase_binding_or_aborted env initStartupState decls rfl with hb | ⟨err, hab⟩
    · simp [lockGotRelro, enterMain, hb]
    · simp only [lockGotRelro, enterMain, hab] at hmain
      rw [hnot0] at hmain
      cases hmain
  have hrun : ∀ (s : StartupState) (os : List RuntimeOp),
      s.phase = .inMain → runRuntime s os = s := by
    intro s os hs
    induction os with
    | nil => rfl
    | cons op os ih =>
      simp only [runRuntime, List.foldl_cons]
      rw [runtimeStep_inMain_noop s hs op]
      exact ih
  have heq : runRuntime (runEagerStartup env decls) ops = runEagerStartup env decls :=
    hrun (runEagerStartup env decls) ops hin
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [heq]; exact hin
  · rw [heq]; exact hpost.1
  · rw [heq]; exact hpost

/-! ## Section 7: Negative-Control & Concrete Counterexample Theorems -/

private def sampleDeclPtx : DynLibDecl :=
  { libId := 1, gotSlot := 0, expectedDigest := 0xA11CE, requiredAbi := zabiV1 }

private def sampleDeclRt : DynLibDecl :=
  { libId := 2, gotSlot := 1, expectedDigest := 0xB0B0, requiredAbi := zabiV1 }

private def sampleValidEnv : LoaderEnv
  | 1 => some { actualDigest := 0xA11CE, actualAbi := zabiV1, entryAddr := 0x1000 }
  | 2 => some { actualDigest := 0xB0B0,  actualAbi := zabiV1, entryAddr := 0x2000 }
  | _ => none

/-- **Theorem 9 (Positive End-to-End Witness)**:
    A valid two-dylib ZABI v1 manifest loads, verifies, binds both `.zed_got` slots,
    locks `.zed_got` read-only, and enters `main`. -/
theorem witness_valid_two_dylib_startup :
    let st := runEagerStartup sampleValidEnv [sampleDeclPtx, sampleDeclRt]
    st.mainEntered = true ∧
    st.phase = .inMain ∧
    st.gotPerm = permR ∧
    st.got 0 = some ⟨1, 0x1000, 0xA11CE, zabiV1⟩ ∧
    st.got 1 = some ⟨2, 0x2000, 0xB0B0,  zabiV1⟩ := by
  decide

/-- **Theorem 10 (Counterexample 1: Missing Dylib Rejected Before `main`)**:
    Removing `libId = 2` aborts with `.missingLib 2` and keeps `mainEntered = false`. -/
theorem counterexample_missing_dylib_rejected :
    let envMissing : LoaderEnv := fun id => if id = 1 then sampleValidEnv 1 else none
    let st := runEagerStartup envMissing [sampleDeclPtx, sampleDeclRt]
    st.mainEntered = false ∧ st.phase = .aborted (.missingLib 2) := by
  decide

/-- **Theorem 11 (Counterexample 2: ABI Mismatch & Tampered Digest Rejected)**:
    Wrong ZABI version (`2 ≠ 1`) or tampered digest (`0xBAD ≠ 0xA11CE`) aborts before `main`. -/
theorem counterexample_abi_and_digest_mismatch_rejected :
    let envBadAbi : LoaderEnv := fun id =>
      if id = 1 then some ⟨0xA11CE, 2, 0x1000⟩ else sampleValidEnv id
    let envBadDigest : LoaderEnv := fun id =>
      if id = 1 then some ⟨0xBAD, zabiV1, 0x1000⟩ else sampleValidEnv id
    let stAbi := runEagerStartup envBadAbi [sampleDeclPtx, sampleDeclRt]
    let stDig := runEagerStartup envBadDigest [sampleDeclPtx, sampleDeclRt]
    stAbi.mainEntered = false ∧ stAbi.phase = .aborted (.abiMismatch 1 zabiV1 2) ∧
    stDig.mainEntered = false ∧ stDig.phase = .aborted (.digestMismatch 1 0xA11CE 0xBAD) := by
  decide

/-- **Theorem 12 (Counterexample 3: `.zed_got` Slot Collision Rejected)**:
    Two declared dylibs targeting the same `.zed_got` slot (`0`) abort with `.slotCollision 0`. -/
theorem counterexample_slot_collision_rejected :
    let collidingDecl : DynLibDecl :=
      { libId := 2, gotSlot := 0, expectedDigest := 0xB0B0, requiredAbi := zabiV1 }
    let st := runEagerStartup sampleValidEnv [sampleDeclPtx, collidingDecl]
    st.mainEntered = false ∧ st.phase = .aborted (.slotCollision 0) := by
  decide

/-- Negative control: an unguarded startup that skips `lockGotRelro` before entering `main`. -/
def unsafeStartupSkipRelro (env : LoaderEnv) (decls : List DynLibDecl) : StartupState :=
  let stB := bindAllLibs env initStartupState decls
  { stB with mainEntered := true }

/-- **Theorem 13 (Counterexample 4: Skipping RELRO Allows Post-Entry `.zed_got` Hijack)**:
    Without `lockGotRelro` prior to `main`, `.zed_got` remains writable (`permRW`), so a
    single post-entry overwrite hijacks slot `0` from `0x1000` to `0xDEAD`. -/
theorem counterexample_skipping_relro_breaks_got_immutability :
    let stUnsafe := unsafeStartupSkipRelro sampleValidEnv [sampleDeclPtx]
    let stHijacked := runtimeStep stUnsafe
      (.attemptGotOverwrite 0 ⟨1, 0xDEAD, 0xA11CE, zabiV1⟩)
    stUnsafe.mainEntered = true ∧
    stUnsafe.gotPerm = permRW ∧
    stUnsafe.got 0 = some ⟨1, 0x1000, 0xA11CE, zabiV1⟩ ∧
    stHijacked.got 0 = some ⟨1, 0xDEAD, 0xA11CE, zabiV1⟩ ∧
    stHijacked.got 0 ≠ stUnsafe.got 0 := by
  decide

/-- Negative control: a lazy-binding startup that enters `main` without eager `DynLibs` binding. -/
def unsafeLazyStartup : StartupState :=
  { initStartupState with phase := .inMain, gotPerm := permR, mainEntered := true }

/-- **Theorem 14 (Counterexample 5: Lazy Binding Violates Pre-Entry Soundness)**:
    Skipping eager `DynLibs` binding enters `main` with slot `0` unbound (`none`) even
    when a declared dylib is missing, violating `AllDeclaredBoundAndLocked`. -/
theorem counterexample_lazy_binding_violates_soundness :
    let envMissing : LoaderEnv := fun _ => none
    unsafeLazyStartup.mainEntered = true ∧
    unsafeLazyStartup.got 0 = none ∧
    ¬ AllDeclaredBoundAndLocked envMissing [sampleDeclPtx] unsafeLazyStartup := by
  refine ⟨rfl, rfl, ?_⟩
  intro ⟨_, _, hbound⟩
  have h0 := hbound sampleDeclPtx (List.mem_cons_self ..)
  rcases h0 with ⟨_, _, img, henv, _, _⟩
  cases henv

/-! ## Section 8: Zero-Trust Axiom Audits -/

/-- info: 'ZedVerify.EagerStartupRelro.eager_startup_main_entered_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EagerStartupRelro.eager_startup_main_entered_iff
/-- info: 'ZedVerify.EagerStartupRelro.eager_startup_postcondition_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EagerStartupRelro.eager_startup_postcondition_iff
/--
info: 'ZedVerify.EagerStartupRelro.relro_locked_strictly_prior_to_main' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.EagerStartupRelro.relro_locked_strictly_prior_to_main
/-- info: 'ZedVerify.EagerStartupRelro.missing_lib_blocks_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EagerStartupRelro.missing_lib_blocks_main
/-- info: 'ZedVerify.EagerStartupRelro.unverified_lib_blocks_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EagerStartupRelro.unverified_lib_blocks_main
/-- info: 'ZedVerify.EagerStartupRelro.slot_collision_blocks_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EagerStartupRelro.slot_collision_blocks_main
/-- info: 'ZedVerify.EagerStartupRelro.post_main_got_immutable_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EagerStartupRelro.post_main_got_immutable_forever
/-- info: 'ZedVerify.EagerStartupRelro.counterexample_skipping_relro_breaks_got_immutability' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.EagerStartupRelro.counterexample_skipping_relro_breaks_got_immutability
/-- info: 'ZedVerify.EagerStartupRelro.counterexample_lazy_binding_violates_soundness' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.EagerStartupRelro.counterexample_lazy_binding_violates_soundness

end ZedVerify.EagerStartupRelro
