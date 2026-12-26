/-
  Zero-Trust Lean 4 Formal Verification (`w100_lean_06_installer_atomic_switch`)
  Repository: ZedPL/zedc
  Module: verify/lean/installer_atomic_switch_proof.lean

  Atomic Directory/Rename Staging Invariant across `packaging/install.sh` (POSIX)
  and `packaging/install.ps1` (Windows) for ZedPL v0.9.1:
    - Strict zone separation between active installation paths (`bin`, `lib/zed`,
      `share/zed`, `lib/zed/backends`) and ephemeral scratch zones (`tmp`, `stage`,
      `backup`), including `STAGE_DIR` creation inside `NORM_INSTALL_DIR`.
    - Partial download, network error, missing checksum entry, SHA-256 mismatch,
      archive extraction/preflight failure, empty backend dynlib, or staged binary
      `--version` verification failure ALWAYS aborts before mutating any active file
      and leaves all existing toolchain binaries (`zedc`, `zedc-cross`, `zedi`,
      `zedsh`), runtime shims (`rt_shim.o`, `rt_shim.c`), and backend dynlibs
      (`libzed_*`) bit-for-bit unchanged while cleaning up all temp/staging state.
    - On POSIX (`install.sh`), atomic `rename(2)` (`mv -f`) from `STAGE_DIR` never
      exposes torn or partial byte images at any intermediate step `n`.
    - On Windows (`install.ps1`), the rollback-safe backup/swap/catch protocol
      restores every active artifact bit-for-bit if either the backup loop or the
      activation move loop fails at any intermediate step `k`.
    - Cross-installer semantic equivalence: `install.sh` and `install.ps1` induce
      identical final active filesystem states on both failure and success.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/installer_atomic_switch_proof.lean
-/

namespace ZedVerify.InstallerAtomicSwitch

/-! ## Part 1: Artifacts, Byte Images & Disjoint Filesystem Zones -/

/-- Exact byte payload of a binary, runtime shim, or backend dynamic library. -/
abbrev Bytes := List UInt8

/-- Toolchain executables installed by `install.sh` and `install.ps1`. -/
inductive ToolchainBin where
  | zedc
  | zedcCross
  | zedi
  | zedsh
  deriving DecidableEq, Repr

/-- Runtime shim artifacts installed alongside the toolchain. -/
inductive RtShim where
  | rtObj  -- lib/zed/rt_shim.o
  | rtC    -- share/zed/rt_shim.c
  deriving DecidableEq, Repr

/-- Any managed artifact in a ZedPL v0.9.1 installation. -/
inductive Artifact where
  | bin (b : ToolchainBin)
  | shim (r : RtShim)
  | backend (name : String)  -- lib/zed/backends/libzed_*
  deriving DecidableEq, Repr

/-- Target installer implementation. -/
inductive InstallerKind where
  | posixSh    -- packaging/install.sh
  | windowsPs1 -- packaging/install.ps1
  deriving DecidableEq, Repr

/-- Total map from managed artifacts to optional exact byte images. -/
abbrev ArtifactMap := Artifact → Option Bytes

/-- Empty artifact map (no files present in a zone). -/
def emptyMap : ArtifactMap := fun _ => none

/-- Point update on an `ArtifactMap`. -/
def updateMap (m : ArtifactMap) (k : Artifact) (v : Option Bytes) : ArtifactMap :=
  fun a => if a = k then v else m a

/-- Filesystem state partitioned into four disjoint directory zones:
    - `active`: live installation (`INSTALL_DIR`, `RT_LIB_DIR`, `RT_SHARE_DIR`, `BACKENDS_DIR`)
    - `tmp`: temporary download/extraction directory (`ZED_TMPDIR` / `$TmpDir`)
    - `stage`: staging directory (`STAGE_DIR` / `$StageDir`)
    - `backup`: rollback backup directory (`$StageDir\backup`, used by `install.ps1`) -/
structure FsState where
  active : ArtifactMap
  tmp    : ArtifactMap
  stage  : ArtifactMap
  backup : ArtifactMap

/-- Lookup an artifact's payload in an association list. -/
def lookupEntry : List (Artifact × Bytes) → Artifact → Option Bytes
  | [], _ => none
  | (k, v) :: rest, a => if a = k then some v else lookupEntry rest a

/-- Pairwise-distinct keys invariant for an artifact entry list. -/
inductive DistinctKeys : List (Artifact × Bytes) → Prop where
  | nil : DistinctKeys []
  | cons {k : Artifact} {v : Bytes} {rest : List (Artifact × Bytes)} :
      (∀ w, (k, w) ∉ rest) → DistinctKeys rest → DistinctKeys ((k, v) :: rest)

/-- `lookupEntry` returns `none` when a key does not appear in the entry list. -/
theorem lookupEntry_none_of_not_mem :
    ∀ {entries : List (Artifact × Bytes)} {a : Artifact},
      (∀ w, (a, w) ∉ entries) → lookupEntry entries a = none
  | [], _, _ => rfl
  | (k, v) :: rest, a, h => by
    have hne : a ≠ k := by
      intro heq
      subst heq
      exact h v (List.Mem.head rest)
    have hrest : ∀ w, (a, w) ∉ rest := by
      intro w hmem
      exact h w (List.Mem.tail (k, v) hmem)
    simp [lookupEntry, hne, lookupEntry_none_of_not_mem hrest]

/-- If `(k, v) ∈ entries` with distinct keys, then `lookupEntry entries k = some v`. -/
theorem lookupEntry_of_mem :
    ∀ {entries : List (Artifact × Bytes)} {k : Artifact} {v : Bytes},
      DistinctKeys entries → (k, v) ∈ entries → lookupEntry entries k = some v
  | [], _, _, _, hmem => nomatch hmem
  | (k', v') :: rest, k, v, .cons hnotmem hdist, hmem => by
    cases hmem with
    | head => simp [lookupEntry]
    | tail _ htail =>
      have hne : k ≠ k' := by
        intro heq
        subst heq
        exact hnotmem v htail
      simp [lookupEntry, hne, lookupEntry_of_mem hdist htail]

/-! ## Part 2: Cleanup Trap & Pre-Commit Pipeline Operations -/

/-- `cleanup_on_exit` (`install.sh` lines 36–39) / `finally` (`install.ps1` lines 346–351):
    deletes `tmp`, `stage`, and `backup` while never touching `active`. -/
def cleanupScratch (fs : FsState) : FsState :=
  { fs with tmp := emptyMap, stage := emptyMap, backup := emptyMap }

/-- Download outcome modeling full transfer, partial/truncated transfer, or network drop. -/
inductive DownloadOutcome where
  | ok (archiveBytes : Bytes) (expectedHash : Nat)
  | networkError
  | missingSumsFile
  | missingChecksumEntry
  deriving DecidableEq, Repr

/-- Deterministic digest model (parameterized hash function on raw byte sequences). -/
abbrev HashFn := Bytes → Nat

/-- Archive extraction & preflight outcome. -/
inductive PreflightOutcome where
  | ok (payload : List (Artifact × Bytes))
  | extractError
  | missingRequiredBin (b : ToolchainBin)
  | missingRtShim
  | missingRequiredBackends
  | emptyBackendDynlib (name : String)
  deriving DecidableEq, Repr

/-- Pre-switch `--version` verification outcome for staged binaries. -/
inductive VersionCheckOutcome where
  | allPassed
  | failedBin (b : ToolchainBin) (exitCode : Nat)
  deriving DecidableEq, Repr

/-- Commit-phase fault injection model (e.g., locked `.exe`/`.dll` on Windows). -/
inductive CommitFault where
  | noFault
  | failDuringBackup (atIndex : Nat)
  | failDuringMove (atIndex : Nat)
  deriving DecidableEq, Repr

/-- Structured installer abort reason. -/
inductive AbortReason where
  | downloadFailed
  | missingSums
  | missingChecksum
  | sha256Mismatch
  | preflightFailed
  | versionCheckFailed (b : ToolchainBin)
  | swapFailedRolledBack
  deriving DecidableEq, Repr

/-- Final installer execution result: final filesystem state and status. -/
inductive InstallResult where
  | installed (fs : FsState)
  | aborted (reason : AbortReason) (fs : FsState)

/-- Extract the final filesystem state from an `InstallResult`. -/
def InstallResult.state : InstallResult → FsState
  | .installed fs => fs
  | .aborted _ fs => fs

/-- Phase 1–3 helper: write extracted payload into `Zone.tmp`. -/
def extractToTmp (fs : FsState) : List (Artifact × Bytes) → FsState
  | [] => fs
  | (k, v) :: rest =>
    let fs' := { fs with tmp := updateMap fs.tmp k (some v) }
    extractToTmp fs' rest

/-- Phase 4: stage all extracted artifacts from payload into `Zone.stage`. -/
def stageEntries (fs : FsState) : List (Artifact × Bytes) → FsState
  | [] => fs
  | (k, v) :: rest =>
    let fs' := { fs with stage := updateMap fs.stage k (some v) }
    stageEntries fs' rest

/-- Theorem 1: `cleanupScratch` leaves every active toolchain binary, runtime shim,
    and backend dynlib bit-for-bit unchanged while clearing all scratch zones. -/
theorem cleanup_preserves_active_bit_for_bit (fs : FsState) :
    (∀ a : Artifact, (cleanupScratch fs).active a = fs.active a) ∧
    (∀ a : Artifact,
      (cleanupScratch fs).tmp a = none ∧
      (cleanupScratch fs).stage a = none ∧
      (cleanupScratch fs).backup a = none) := by
  exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Theorem 2: Extracting any payload into `Zone.tmp` preserves `active` bit-for-bit. -/
theorem extractToTmp_preserves_active (entries : List (Artifact × Bytes)) (fs : FsState) :
    ∀ a : Artifact, (extractToTmp fs entries).active a = fs.active a := by
  induction entries generalizing fs with
  | nil => intro _; rfl
  | cons entry rest ih =>
    cases entry with
    | mk k v => exact ih { fs with tmp := updateMap fs.tmp k (some v) }

/-- Theorem 3: Staging any payload into `Zone.stage` preserves `active` bit-for-bit. -/
theorem stageEntries_preserves_active (entries : List (Artifact × Bytes)) (fs : FsState) :
    ∀ a : Artifact, (stageEntries fs entries).active a = fs.active a := by
  induction entries generalizing fs with
  | nil => intro _; rfl
  | cons entry rest ih =>
    cases entry with
    | mk k v => exact ih { fs with stage := updateMap fs.stage k (some v) }

/-- Helper: `stageEntries` preserves `backup` untouched. -/
theorem stageEntries_preserves_backup (entries : List (Artifact × Bytes)) (fs : FsState) :
    ∀ a : Artifact, (stageEntries fs entries).backup a = fs.backup a := by
  induction entries generalizing fs with
  | nil => intro _; rfl
  | cons entry rest ih =>
    cases entry with
    | mk k v => exact ih { fs with stage := updateMap fs.stage k (some v) }

/-- Helper: `extractToTmp` preserves `backup` untouched. -/
theorem extractToTmp_preserves_backup (entries : List (Artifact × Bytes)) (fs : FsState) :
    ∀ a : Artifact, (extractToTmp fs entries).backup a = fs.backup a := by
  induction entries generalizing fs with
  | nil => intro _; rfl
  | cons entry rest ih =>
    cases entry with
    | mk k v => exact ih { fs with tmp := updateMap fs.tmp k (some v) }

/-- Theorem 4: `stageEntries` populates `Zone.stage` with exact payload bytes for every
    entry in a distinct-key payload. -/
theorem stageEntries_sets_stage :
    ∀ (entries : List (Artifact × Bytes)), DistinctKeys entries →
      ∀ (fs : FsState) (a : Artifact),
        (stageEntries fs entries).stage a =
          match lookupEntry entries a with
          | some v => some v
          | none => fs.stage a
  | [], _, _, _ => rfl
  | (k, v) :: rest, .cons hnotmem hdist, fs, a => by
    have ih := stageEntries_sets_stage rest hdist { fs with stage := updateMap fs.stage k (some v) } a
    simp only [stageEntries, lookupEntry]
    by_cases h : a = k
    · subst h
      rw [ih, lookupEntry_none_of_not_mem hnotmem]
      simp [updateMap]
    · simp only [h, ↓reduceIte]
      rw [ih]
      cases lookupEntry rest a with
      | some _ => rfl
      | none => simp [updateMap, h]

/-! ## Part 3: POSIX Atomic Rename (`install.sh`) & No-Torn-Bytes Invariant -/

/-- Single atomic POSIX `rename(2)` (`mv -f "${STAGE_DIR}/<art>" "<active>/<art>"`):
    replaces `active k` with the complete staged image in one atomic step and removes
    `k` from `stage`. -/
def posixRenameOne (fs : FsState) (k : Artifact) : FsState :=
  match fs.stage k with
  | some v =>
    { fs with
      active := updateMap fs.active k (some v)
      stage  := updateMap fs.stage k none }
  | none => fs

/-- Execute POSIX `mv -f` loop over a list of artifacts. -/
def posixCommitList (fs : FsState) : List (Artifact × Bytes) → FsState
  | [] => fs
  | (k, _) :: rest => posixCommitList (posixRenameOne fs k) rest

/-- Prefix execution of the first `n` atomic renames in `install.sh` (modeling an
    observer inspecting the filesystem at any intermediate step `n`). -/
def posixCommitPrefix (fs : FsState) : Nat → List (Artifact × Bytes) → FsState
  | 0, _ => fs
  | _, [] => fs
  | n + 1, (k, _) :: rest => posixCommitPrefix (posixRenameOne fs k) n rest

/-- Theorem 5 (POSIX No-Torn-Bytes Invariant): At EVERY intermediate step `n` during
    `install.sh`'s `mv -f` activation loop, every artifact `a` in `active` holds EITHER
    its exact pre-install byte image `fs.active a` OR its exact verified staged byte image
    `fs.stage a` — never a half-written or corrupted image. -/
theorem posix_atomic_rename_no_torn_bytes (n : Nat) (entries : List (Artifact × Bytes))
    (fs : FsState) (a : Artifact) :
    (posixCommitPrefix fs n entries).active a = fs.active a ∨
    (∃ v, fs.stage a = some v ∧ (posixCommitPrefix fs n entries).active a = some v) := by
  induction n generalizing entries fs with
  | zero => left; rfl
  | succ m ih =>
    cases entries with
    | nil => left; rfl
    | cons entry rest =>
      cases entry with
      | mk k _ =>
        simp only [posixCommitPrefix]
        have hstep := ih rest (posixRenameOne fs k)
        cases hsk : fs.stage k with
        | none =>
          have hren : posixRenameOne fs k = fs := by simp [posixRenameOne, hsk]
          rw [hren] at hstep ⊢
          exact hstep
        | some vk =>
          have hren : posixRenameOne fs k =
              { fs with active := updateMap fs.active k (some vk)
                        stage  := updateMap fs.stage k none } := by
            simp [posixRenameOne, hsk]
          rw [hren] at hstep ⊢
          rcases hstep with hsame | ⟨v, hst, hact⟩
          · by_cases hak : a = k
            · subst hak
              right
              refine ⟨vk, hsk, ?_⟩
              simpa [updateMap] using hsame
            · left
              simpa [updateMap, hak] using hsame
          · by_cases hak : a = k
            · subst hak
              simp [updateMap] at hst
            · right
              refine ⟨v, ?_, hact⟩
              simpa [updateMap, hak] using hst

/-- Theorem 6: Full POSIX commit activates every distinct staged entry with its exact
    verified bytes and preserves all non-payload active files bit-for-bit. -/
theorem posixCommitList_exact :
    ∀ (entries : List (Artifact × Bytes)), DistinctKeys entries →
      ∀ (fs : FsState) (a : Artifact),
        (∀ k v, (k, v) ∈ entries → fs.stage k = some v) →
        (posixCommitList fs entries).active a =
          match lookupEntry entries a with
          | some v => some v
          | none => fs.active a
  | [], _, _, _, _ => rfl
  | (k, v) :: rest, .cons hnotmem hdist, fs, a, hstaged => by
    have hsk : fs.stage k = some v := hstaged k v (List.Mem.head rest)
    have hrestStaged : ∀ k' v', (k', v') ∈ rest → (posixRenameOne fs k).stage k' = some v' := by
      intro k' v' hmem
      have hne : k' ≠ k := fun heq => hnotmem v' (heq ▸ hmem)
      simp [posixRenameOne, hsk, updateMap, hne, hstaged k' v' (List.Mem.tail (k, v) hmem)]
    have ih := posixCommitList_exact rest hdist (posixRenameOne fs k) a hrestStaged
    simp only [posixCommitList, lookupEntry]
    rw [ih]
    by_cases hak : a = k
    · subst hak
      rw [lookupEntry_none_of_not_mem hnotmem]
      simp [posixRenameOne, hsk, updateMap]
    · simp only [hak, ↓reduceIte]
      cases lookupEntry rest a with
      | some _ => rfl
      | none => simp [posixRenameOne, hsk, updateMap, hak]

/-! ## Part 4: Windows Rollback-Safe Swap (`install.ps1` lines 190–273) -/

/-- Back up one existing active artifact into `Zone.backup` (if present in `active`).
    Returns the updated state and whether `k` was added to `$BackedUp`. -/
def ps1BackupOne (fs : FsState) (k : Artifact) : FsState × Bool :=
  match fs.active k with
  | some oldBytes =>
    ({ fs with
        active := updateMap fs.active k none
        backup := updateMap fs.backup k (some oldBytes) }, true)
  | none => (fs, false)

/-- Run the backup loop over `entries`, optionally failing after `limit` steps.
    Returns `(state, backedUpKeys, succeeded)`. -/
def ps1BackupLoop (fs : FsState) (entries : List (Artifact × Bytes))
    (limit : Option Nat) (accBackedUp : List Artifact) : FsState × List Artifact × Bool :=
  match entries, limit with
  | [], _ => (fs, accBackedUp, true)
  | _, some 0 => (fs, accBackedUp, false)
  | (k, _) :: rest, some (n + 1) =>
    let (fs', didBackup) := ps1BackupOne fs k
    let nextAcc := if didBackup then k :: accBackedUp else accBackedUp
    ps1BackupLoop fs' rest (some n) nextAcc
  | (k, _) :: rest, none =>
    let (fs', didBackup) := ps1BackupOne fs k
    let nextAcc := if didBackup then k :: accBackedUp else accBackedUp
    ps1BackupLoop fs' rest none nextAcc

/-- Move staged artifacts into `active`, optionally failing after `limit` steps. -/
def ps1MoveLoop (fs : FsState) (entries : List (Artifact × Bytes))
    (limit : Option Nat) : FsState × Bool :=
  match entries, limit with
  | [], _ => (fs, true)
  | _, some 0 => (fs, false)
  | (k, _) :: rest, some (n + 1) =>
    ps1MoveLoop (posixRenameOne fs k) rest (some n)
  | (k, _) :: rest, none =>
    ps1MoveLoop (posixRenameOne fs k) rest none

/-- `catch` phase 1 (`install.ps1` lines 237–253): remove all target keys from `active`. -/
def ps1ClearTargets (fs : FsState) : List (Artifact × Bytes) → FsState
  | [] => fs
  | (k, _) :: rest =>
    ps1ClearTargets { fs with active := updateMap fs.active k none } rest

/-- `catch` phase 2 (`install.ps1` lines 254–271): restore every key in `backedUp`
    from `Zone.backup` back into `Zone.active`. -/
def ps1RestoreBackedUp (fs : FsState) : List Artifact → FsState
  | [] => fs
  | k :: rest =>
    let fs' :=
      match fs.backup k with
      | some oldBytes =>
        { fs with
          active := updateMap fs.active k (some oldBytes)
          backup := updateMap fs.backup k none }
      | none => fs
    ps1RestoreBackedUp fs' rest

/-- Complete rollback-safe swap in `install.ps1` with optional fault injection:
    - If backup fails mid-way, restore all already-backed-up items (untouched targets remain
      in `active` undisturbed).
    - If backup succeeds and move fails mid-way, clear all target slots and restore all
      backed-up items from `Zone.backup`. -/
def ps1CommitWithRollback (fs : FsState) (entries : List (Artifact × Bytes))
    (fault : CommitFault) : FsState × Bool :=
  let backupLimit := match fault with | .failDuringBackup k => some k | _ => none
  let (fsAfterBackup, backedUp, backupOk) := ps1BackupLoop fs entries backupLimit []
  if !backupOk then
    (ps1RestoreBackedUp fsAfterBackup backedUp, false)
  else
    let moveLimit := match fault with | .failDuringMove k => some k | _ => none
    let (fsAfterMove, moveOk) := ps1MoveLoop fsAfterBackup entries moveLimit
    if !moveOk then
      (ps1RestoreBackedUp (ps1ClearTargets fsAfterMove entries) backedUp, false)
    else
      (fsAfterMove, true)

/-- Helper: `ps1ClearTargets` sets `active a = none` if `a` is a key in `entries`,
    and preserves `active a` otherwise, while leaving `backup` untouched. -/
theorem ps1ClearTargets_spec (entries : List (Artifact × Bytes)) (fs : FsState) (a : Artifact) :
    (ps1ClearTargets fs entries).backup a = fs.backup a ∧
    (ps1ClearTargets fs entries).active a =
      if (lookupEntry entries a).isSome then none else fs.active a := by
  induction entries generalizing fs with
  | nil => exact ⟨rfl, rfl⟩
  | cons entry rest ih =>
    cases entry with
    | mk k _ =>
      have h := ih { fs with active := updateMap fs.active k none }
      constructor
      · exact h.1
      · simp only [ps1ClearTargets, lookupEntry]
        rw [h.2]
        by_cases hak : a = k
        · subst hak
          simp only [↓reduceIte, Option.isSome_some]
          cases (lookupEntry rest a).isSome <;> simp [updateMap]
        · simp only [hak, ↓reduceIte]
          cases (lookupEntry rest a).isSome
          · simp [updateMap, hak]
          · rfl

/-- Helper: `ps1RestoreBackedUp` restores every key in `backedUp` from `backup`,
    leaving all keys outside `backedUp` unchanged. -/
theorem ps1RestoreBackedUp_spec (backedUp : List Artifact) (fs : FsState) (a : Artifact)
    (hnodup : backedUp.Nodup) :
    (ps1RestoreBackedUp fs backedUp).active a =
      if a ∈ backedUp then
        match fs.backup a with
        | some oldBytes => some oldBytes
        | none => fs.active a
      else fs.active a := by
  induction backedUp generalizing fs with
  | nil => simp [ps1RestoreBackedUp]
  | cons k rest ih =>
    have hnotmem : k ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodupRest : rest.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [ps1RestoreBackedUp]
    cases hbk : fs.backup k with
    | none =>
      rw [ih fs hnodupRest]
      by_cases hak : a = k
      · subst hak; simp [hnotmem, hbk]
      · simp [hak]
    | some oldBytes =>
      rw [ih { fs with active := updateMap fs.active k (some oldBytes)
                       backup := updateMap fs.backup k none } hnodupRest]
      by_cases hak : a = k
      · subst hak; simp [hnotmem, hbk, updateMap]
      · simp [hak, updateMap]

/-- Backup-loop invariant linking `fs.active`, `fs.backup`, and `origActive`:
    - `backedUp` is duplicate-free;
    - no key in `backedUp` appears in `remaining`;
    - every key in `backedUp` has `fs.backup a = origActive a` (and is `some _`);
    - every key NOT in `backedUp` has `fs.backup a = none` and `fs.active a = origActive a`;
    - `fs.stage` is unchanged from `origStage`. -/
def BackupInv (origActive origStage : ArtifactMap) (remaining : List (Artifact × Bytes))
    (fs : FsState) (backedUp : List Artifact) : Prop :=
  backedUp.Nodup ∧
  (∀ a, a ∈ backedUp → ∀ v, (a, v) ∉ remaining) ∧
  (∀ a, a ∈ backedUp → fs.backup a = origActive a ∧ (origActive a).isSome = true) ∧
  (∀ a, a ∉ backedUp → fs.backup a = none ∧ fs.active a = origActive a) ∧
  (∀ a, fs.stage a = origStage a)

/-- Helper: single step of `ps1BackupOne` preserves `BackupInv`. -/
theorem ps1BackupOne_preserves_inv
    (origActive origStage : ArtifactMap) (k : Artifact) (v : Bytes)
    (rest : List (Artifact × Bytes)) (fs : FsState) (acc : List Artifact)
    (hnotmem : ∀ w, (k, w) ∉ rest)
    (hinv : BackupInv origActive origStage ((k, v) :: rest) fs acc) :
    BackupInv origActive origStage rest
      (ps1BackupOne fs k).1
      (if (ps1BackupOne fs k).2 then k :: acc else acc) := by
  rcases hinv with ⟨hnodup, hdisj, hbak, hother, hstage⟩
  have hkNotAcc : k ∉ acc := fun hm => hdisj k hm v (List.Mem.head rest)
  cases hact : fs.active k with
  | none =>
    simp only [ps1BackupOne, hact]
    refine ⟨hnodup, ?_, hbak, hother, hstage⟩
    intro a ha w hw
    exact hdisj a ha w (List.Mem.tail (k, v) hw)
  | some oldBytes =>
    simp only [ps1BackupOne, hact]
    have hfk : some oldBytes = origActive k := hact ▸ (hother k hkNotAcc).2
    refine ⟨List.nodup_cons.mpr ⟨hkNotAcc, hnodup⟩, ?_, ?_, ?_, hstage⟩
    · intro a ha w hw
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hnotmem w hw
      · exact hdisj a ha' w (List.Mem.tail (k, v) hw)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · rw [← hfk]
        exact ⟨by simp [updateMap], rfl⟩
      · have hne : a ≠ k := fun heq => hkNotAcc (heq ▸ ha')
        simpa [updateMap, hne] using hbak a ha'
    · intro a ha
      have hne : a ≠ k := fun heq => ha (heq ▸ List.Mem.head acc)
      have ha' : a ∉ acc := fun hm => ha (List.Mem.tail k hm)
      simpa [updateMap, hne] using hother a ha'

/-- Helper: `ps1BackupLoop` maintains `BackupInv` whether it finishes or stops at `limit`.
    When it finishes (`res.2.2 = true`), every key in `entries` with `origActive a = some _`
    is guaranteed to be in `res.2.1` (`backedUp`). -/
theorem ps1BackupLoop_spec
    (origActive origStage : ArtifactMap)
    (entries : List (Artifact × Bytes)) (hdist : DistinctKeys entries)
    (fs : FsState) (limit : Option Nat) (acc : List Artifact)
    (hinv : BackupInv origActive origStage entries fs acc) :
    let res := ps1BackupLoop fs entries limit acc
    (res.2.2 = true →
      BackupInv origActive origStage [] res.1 res.2.1 ∧
      ∀ a, (lookupEntry entries a).isSome = true →
        (origActive a).isSome = true → a ∈ res.2.1) ∧
    (res.2.2 = false →
      ∃ rem, BackupInv origActive origStage rem res.1 res.2.1) := by
  induction entries generalizing fs limit acc with
  | nil =>
    cases limit <;>
      exact ⟨fun _ => ⟨hinv, fun a h => by simp [lookupEntry] at h⟩,
             fun hf => by cases hf⟩
  | cons entry rest ih =>
    cases entry with
    | mk k v =>
      cases hdist with
      | cons hnotmem hdistRest =>
        have hstep := ps1BackupOne_preserves_inv origActive origStage k v rest fs acc hnotmem hinv
        have hmono : ∀ (l : List (Artifact × Bytes)) (s : FsState) (lim : Option Nat)
            (b : List Artifact) (x : Artifact),
            x ∈ b → x ∈ (ps1BackupLoop s l lim b).2.1 := by
          intro l
          induction l with
          | nil =>
            intro s lim b x hx
            cases lim <;> exact hx
          | cons e tl ih2 =>
            cases e with
            | mk k2 _ =>
              intro s lim b x hx
              cases lim with
              | none =>
                apply ih2
                split
                · exact List.Mem.tail k2 hx
                · exact hx
              | some n =>
                cases n with
                | zero => exact hx
                | succ m =>
                  apply ih2
                  split
                  · exact List.Mem.tail k2 hx
                  · exact hx
        cases limit with
        | none =>
          have h := ih hdistRest (ps1BackupOne fs k).1 none
            (if (ps1BackupOne fs k).2 then k :: acc else acc) hstep
          constructor
          · intro hok
            refine ⟨(h.1 hok).1, ?_⟩
            intro a hlu hsome
            by_cases hak : a = k
            · subst hak
              rcases hinv with ⟨_, hdisj, _, hother, _⟩
              have hkNotAcc : a ∉ acc := fun hm => hdisj a hm v (List.Mem.head rest)
              have hfk : fs.active a = origActive a := (hother a hkNotAcc).2
              cases hact : fs.active a with
              | none => rw [← hfk, hact] at hsome; cases hsome
              | some oldBytes =>
                apply hmono rest (ps1BackupOne fs a).1 none
                simp [hact]
            · have hluRest : (lookupEntry rest a).isSome = true := by
                simpa [lookupEntry, hak] using hlu
              exact (h.1 hok).2 a hluRest hsome
          · intro hfail
            exact h.2 hfail
        | some n =>
          cases n with
          | zero =>
            exact ⟨(fun hok => by cases hok), (fun _ => ⟨(k, v) :: rest, hinv⟩)⟩
          | succ m =>
            have h := ih hdistRest (ps1BackupOne fs k).1 (some m)
              (if (ps1BackupOne fs k).2 then k :: acc else acc) hstep
            constructor
            · intro hok
              refine ⟨(h.1 hok).1, ?_⟩
              intro a hlu hsome
              by_cases hak : a = k
              · subst hak
                rcases hinv with ⟨_, hdisj, _, hother, _⟩
                have hkNotAcc : a ∉ acc := fun hm => hdisj a hm v (List.Mem.head rest)
                have hfk : fs.active a = origActive a := (hother a hkNotAcc).2
                cases hact : fs.active a with
                | none => rw [← hfk, hact] at hsome; cases hsome
                | some oldBytes =>
                  apply hmono rest (ps1BackupOne fs a).1 (some m)
                  simp [hact]
              · have hluRest : (lookupEntry rest a).isSome = true := by
                  simpa [lookupEntry, hak] using hlu
                exact (h.1 hok).2 a hluRest hsome
            · intro hfail
              exact h.2 hfail

/-- Helper: `ps1MoveLoop` never modifies `backup`, and never modifies `active a` for
    any key `a` outside `entries`. -/
theorem ps1MoveLoop_preserves_backup_and_outside
    (entries : List (Artifact × Bytes)) (fs : FsState) (limit : Option Nat) (a : Artifact) :
    (ps1MoveLoop fs entries limit).1.backup a = fs.backup a ∧
    ((lookupEntry entries a).isSome = false →
      (ps1MoveLoop fs entries limit).1.active a = fs.active a) := by
  induction entries generalizing fs limit with
  | nil => cases limit <;> exact ⟨rfl, fun _ => rfl⟩
  | cons entry rest ih =>
    cases entry with
    | mk k _ =>
      have hbakOne : (posixRenameOne fs k).backup a = fs.backup a := by
        simp only [posixRenameOne]; cases fs.stage k <;> rfl
      cases limit with
      | none =>
        have h := ih (posixRenameOne fs k) none
        refine ⟨by simp only [ps1MoveLoop]; rw [h.1, hbakOne], ?_⟩
        intro hnot
        have hne : a ≠ k := fun heq => by subst heq; simp [lookupEntry] at hnot
        have hnotRest : (lookupEntry rest a).isSome = false := by
          simpa [lookupEntry, hne] using hnot
        simp only [ps1MoveLoop]
        rw [h.2 hnotRest]
        simp only [posixRenameOne]
        cases fs.stage k with
        | none => rfl
        | some _ => simp [updateMap, hne]
      | some n =>
        cases n with
        | zero => exact ⟨rfl, fun _ => rfl⟩
        | succ m =>
          have h := ih (posixRenameOne fs k) (some m)
          refine ⟨by simp only [ps1MoveLoop]; rw [h.1, hbakOne], ?_⟩
          intro hnot
          have hne : a ≠ k := fun heq => by subst heq; simp [lookupEntry] at hnot
          have hnotRest : (lookupEntry rest a).isSome = false := by
            simpa [lookupEntry, hne] using hnot
          simp only [ps1MoveLoop]
          rw [h.2 hnotRest]
          simp only [posixRenameOne]
          cases fs.stage k with
          | none => rfl
          | some _ => simp [updateMap, hne]

/-- Helper: `ps1MoveLoop` with `limit = none` coincides with `posixCommitList`. -/
theorem ps1MoveLoop_none_eq_posixCommit (entries : List (Artifact × Bytes)) (fs : FsState) :
    ps1MoveLoop fs entries none = (posixCommitList fs entries, true) := by
  induction entries generalizing fs with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | mk k _ => exact ih (posixRenameOne fs k)

/-- Helper: `ps1BackupLoop` with `limit = none` always succeeds (`res.2.2 = true`). -/
theorem ps1BackupLoop_none_ok (entries : List (Artifact × Bytes)) (fs : FsState)
    (acc : List Artifact) :
    (ps1BackupLoop fs entries none acc).2.2 = true := by
  induction entries generalizing fs acc with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | mk k _ => exact ih (ps1BackupOne fs k).1 (if (ps1BackupOne fs k).2 then k :: acc else acc)

/-- Helper: initial `BackupInv` holds when `backup` is empty and `acc = []`. -/
theorem backupInv_init (entries : List (Artifact × Bytes)) (fs : FsState)
    (hbakEmpty : ∀ a, fs.backup a = none) :
    BackupInv fs.active fs.stage entries fs [] :=
  ⟨List.nodup_nil, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm),
   (fun x _ => ⟨hbakEmpty x, rfl⟩), (fun _ => rfl)⟩

/-- Theorem 7 (Windows Backup-Phase Failure Rollback Exactness):
    If `install.ps1`'s backup loop fails at ANY index `k`, rolling back all backed-up
    items restores EVERY artifact in `active` bit-for-bit to `fs.active`. -/
theorem ps1_backup_failure_restore_exact
    (entries : List (Artifact × Bytes)) (hdist : DistinctKeys entries)
    (fs : FsState) (hbakEmpty : ∀ a, fs.backup a = none) (k : Nat) (a : Artifact) :
    let res := ps1CommitWithRollback fs entries (.failDuringBackup k)
    res.2 = false → res.1.active a = fs.active a := by
  have hinit := backupInv_init entries fs hbakEmpty
  have hloop := ps1BackupLoop_spec fs.active fs.stage entries hdist fs (some k) [] hinit
  simp only [ps1CommitWithRollback]
  cases hok : (ps1BackupLoop fs entries (some k) []).2.2 with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ps1MoveLoop_none_eq_posixCommit]
    simp
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    intro _
    rcases hloop.2 hok with ⟨rem, hnodup, _, hbak, hother, _⟩
    rw [ps1RestoreBackedUp_spec (ps1BackupLoop fs entries (some k) []).2.1
      (ps1BackupLoop fs entries (some k) []).1 a hnodup]
    by_cases ha : a ∈ (ps1BackupLoop fs entries (some k) []).2.1
    · simp only [ha, ↓reduceIte]
      have ⟨hba, hsome⟩ := hbak a ha
      rw [hba]
      cases hfa : fs.active a with
      | none => rw [hfa] at hsome; cases hsome
      | some oldBytes => rfl
    · simp only [ha, ↓reduceIte]
      exact (hother a ha).2

/-- Theorem 8 (Windows Move-Phase Failure Rollback Exactness):
    If `install.ps1`'s backup phase completes and the staged-to-active move loop fails
    at ANY index `k` (e.g. a locked `.exe` or `.dll` on Windows), the `catch` rollback
    handler (`ps1ClearTargets` + `ps1RestoreBackedUp`) restores EVERY artifact in `active`
    bit-for-bit to `fs.active` — restoring all pre-existing binaries/dynlibs and removing
    any newly-introduced artifacts that did not exist prior to the install. -/
theorem ps1_move_failure_rollback_exact
    (entries : List (Artifact × Bytes)) (hdist : DistinctKeys entries)
    (fs : FsState) (hbakEmpty : ∀ a, fs.backup a = none) (k : Nat) (a : Artifact) :
    let res := ps1CommitWithRollback fs entries (.failDuringMove k)
    res.2 = false → res.1.active a = fs.active a := by
  have hinit := backupInv_init entries fs hbakEmpty
  have hloop := ps1BackupLoop_spec fs.active fs.stage entries hdist fs none [] hinit
  have hblOk := ps1BackupLoop_none_ok entries fs []
  simp only [ps1CommitWithRollback]
  rw [hblOk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hmok : (ps1MoveLoop (ps1BackupLoop fs entries none []).1 entries (some k)).2 with
  | true =>
    simp
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    intro _
    rcases hloop.1 hblOk with ⟨⟨hnodup, _, hbak, hother, _⟩, hcov⟩
    have hmove := ps1MoveLoop_preserves_backup_and_outside entries
      (ps1BackupLoop fs entries none []).1 (some k) a
    have hclear := ps1ClearTargets_spec entries
      (ps1MoveLoop (ps1BackupLoop fs entries none []).1 entries (some k)).1 a
    rw [ps1RestoreBackedUp_spec (ps1BackupLoop fs entries none []).2.1
      (ps1ClearTargets (ps1MoveLoop (ps1BackupLoop fs entries none []).1 entries (some k)).1 entries)
      a hnodup]
    rw [hclear.1, hmove.1, hclear.2]
    by_cases ha : a ∈ (ps1BackupLoop fs entries none []).2.1
    · simp only [ha, ↓reduceIte]
      have ⟨hba, hsome⟩ := hbak a ha
      rw [hba]
      cases hfa : fs.active a with
      | none => rw [hfa] at hsome; cases hsome
      | some oldBytes => rfl
    · simp only [ha, ↓reduceIte]
      cases hlu : (lookupEntry entries a).isSome with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hmove.2 hlu]
        exact (hother a ha).2
      | true =>
        simp only [↓reduceIte]
        cases hfa : fs.active a with
        | none => rfl
        | some oldBytes =>
          exfalso
          have hmem : a ∈ (ps1BackupLoop fs entries none []).2.1 := hcov a hlu (by simp [hfa])
          exact ha hmem

/-! ## Part 5: End-to-End Unified Model for `install.sh` and `install.ps1` -/

/-- Complete execution environment for an installer run. -/
structure InstallRun where
  kind      : InstallerKind
  hashFn    : HashFn
  download  : DownloadOutcome
  preflight : PreflightOutcome
  verCheck  : VersionCheckOutcome
  fault     : CommitFault

/-- End-to-end 6-phase installer semantics modeling both `packaging/install.sh`
    and `packaging/install.ps1`, including `cleanup_on_exit` / `finally`. -/
def runInstaller (fs0 : FsState) (run : InstallRun) : InstallResult :=
  let fsInit : FsState := cleanupScratch fs0
  match run.download with
  | .networkError =>
    .aborted .downloadFailed (cleanupScratch fsInit)
  | .missingSumsFile =>
    .aborted .missingSums (cleanupScratch fsInit)
  | .missingChecksumEntry =>
    .aborted .missingChecksum (cleanupScratch fsInit)
  | .ok archiveBytes expectedHash =>
    if run.hashFn archiveBytes != expectedHash then
      .aborted .sha256Mismatch (cleanupScratch fsInit)
    else
      match run.preflight with
      | .extractError | .missingRequiredBin _ | .missingRtShim
      | .missingRequiredBackends | .emptyBackendDynlib _ =>
        .aborted .preflightFailed (cleanupScratch fsInit)
      | .ok payload =>
        let fsTmp := extractToTmp fsInit payload
        let fsStaged := stageEntries fsTmp payload
        match run.verCheck with
        | .failedBin b _ =>
          .aborted (.versionCheckFailed b) (cleanupScratch fsStaged)
        | .allPassed =>
          match run.kind with
          | .posixSh =>
            let fsCommitted := posixCommitList fsStaged payload
            .installed (cleanupScratch fsCommitted)
          | .windowsPs1 =>
            let (fsCommitted, ok) := ps1CommitWithRollback fsStaged payload run.fault
            if ok then
              .installed (cleanupScratch fsCommitted)
            else
              .aborted .swapFailedRolledBack (cleanupScratch fsCommitted)

/-- Theorem 9 (Partial / Corrupted Download SHA-256 Invariance):
    Whenever the downloaded archive's SHA-256 digest does not match `expectedHash`
    (including any truncated/partial download), BOTH `install.sh` and `install.ps1`
    abort with `.sha256Mismatch`, leave every active binary, runtime shim, and backend
    dynlib bit-for-bit unchanged, and clean up all scratch zones. -/
theorem sha256_mismatch_preserves_active
    (fs0 : FsState) (run : InstallRun) (archiveBytes : Bytes) (expectedHash : Nat)
    (hdl : run.download = .ok archiveBytes expectedHash)
    (hmismatch : run.hashFn archiveBytes ≠ expectedHash) :
    let res := runInstaller fs0 run
    (∃ fs1, res = .aborted .sha256Mismatch fs1 ∧
      (∀ a : Artifact, fs1.active a = fs0.active a) ∧
      (∀ a : Artifact, fs1.tmp a = none ∧ fs1.stage a = none ∧ fs1.backup a = none)) := by
  have hne : (run.hashFn archiveBytes != expectedHash) = true := by
    simp [bne, hmismatch]
  refine ⟨cleanupScratch (cleanupScratch fs0), ?_, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  simp [runInstaller, hdl, hne]

/-- Theorem 10 (Preflight Failure Invariance):
    Whenever archive extraction or preflight validation fails (missing required binary,
    missing `zedc-cross`, missing runtime shim, or empty backend dynlib), BOTH
    `install.sh` and `install.ps1` abort before staging/switching and leave every active
    file bit-for-bit unchanged with zero scratch debris. -/
theorem preflight_failure_preserves_active
    (fs0 : FsState) (run : InstallRun) (archiveBytes : Bytes) (expectedHash : Nat)
    (hdl : run.download = .ok archiveBytes expectedHash)
    (hmatch : run.hashFn archiveBytes = expectedHash)
    (hfail : ∀ payload, run.preflight ≠ .ok payload) :
    let res := runInstaller fs0 run
    (∃ fs1, res = .aborted .preflightFailed fs1 ∧
      (∀ a : Artifact, fs1.active a = fs0.active a) ∧
      (∀ a : Artifact, fs1.tmp a = none ∧ fs1.stage a = none ∧ fs1.backup a = none)) := by
  have heq : (run.hashFn archiveBytes != expectedHash) = false := by
    simp [bne, hmatch]
  cases hp : run.preflight with
  | ok payload => exact absurd hp (hfail payload)
  | extractError | missingRequiredBin _ | missingRtShim
  | missingRequiredBackends | emptyBackendDynlib _ =>
    refine ⟨cleanupScratch (cleanupScratch fs0), ?_, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    simp [runInstaller, hdl, heq, hp]

/-- Theorem 11 (Staged `--version` Verification Failure Invariance):
    If ANY staged binary fails `--version` pre-switch verification (e.g., glibc mismatch
    on Linux or non-zero exit code on Windows), BOTH `install.sh` and `install.ps1` abort
    with `.versionCheckFailed`, leave every active binary, runtime shim, and backend
    dynlib bit-for-bit unchanged, and clean up all scratch zones. -/
theorem version_check_failure_preserves_active
    (fs0 : FsState) (run : InstallRun) (archiveBytes : Bytes) (expectedHash : Nat)
    (payload : List (Artifact × Bytes)) (b : ToolchainBin) (code : Nat)
    (hdl : run.download = .ok archiveBytes expectedHash)
    (hmatch : run.hashFn archiveBytes = expectedHash)
    (hpre : run.preflight = .ok payload)
    (hver : run.verCheck = .failedBin b code) :
    let res := runInstaller fs0 run
    (∃ fs1, res = .aborted (.versionCheckFailed b) fs1 ∧
      (∀ a : Artifact, fs1.active a = fs0.active a) ∧
      (∀ a : Artifact, fs1.tmp a = none ∧ fs1.stage a = none ∧ fs1.backup a = none)) := by
  have heq : (run.hashFn archiveBytes != expectedHash) = false := by
    simp [bne, hmatch]
  let fsStaged := stageEntries (extractToTmp (cleanupScratch fs0) payload) payload
  refine ⟨cleanupScratch fsStaged, ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · simp [runInstaller, hdl, heq, hpre, hver, fsStaged]
  · intro a
    change (stageEntries (extractToTmp (cleanupScratch fs0) payload) payload).active a = fs0.active a
    rw [stageEntries_preserves_active, extractToTmp_preserves_active]
    rfl

/-- Theorem 12 (Master Universal Failure Preservation Theorem):
    For BOTH `install.sh` and `install.ps1`, for ANY initial filesystem `fs0` and ANY
    `InstallRun` (with distinct payload keys when preflight succeeds), whenever
    `runInstaller fs0 run` aborts for ANY reason (download error, partial download /
    SHA-256 mismatch, preflight failure, `--version` failure, or Windows mid-swap
    rollback), the resulting filesystem `fs1`:
      1. leaves EVERY toolchain binary, runtime shim, and backend dynlib in `active`
         bit-for-bit identical to `fs0.active`, and
      2. leaves `tmp`, `stage`, and `backup` completely empty. -/
theorem any_abort_preserves_active_bit_for_bit
    (fs0 : FsState) (run : InstallRun)
    (hdist : ∀ payload, run.preflight = .ok payload → DistinctKeys payload)
    (reason : AbortReason) (fs1 : FsState)
    (habort : runInstaller fs0 run = .aborted reason fs1) :
    (∀ a : Artifact, fs1.active a = fs0.active a) ∧
    (∀ a : Artifact, fs1.tmp a = none ∧ fs1.stage a = none ∧ fs1.backup a = none) := by
  unfold runInstaller at habort
  cases hdl : run.download with
  | networkError | missingSumsFile | missingChecksumEntry =>
    rw [hdl] at habort
    cases habort
    exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | ok archiveBytes expectedHash =>
    rw [hdl] at habort
    dsimp only at habort
    cases hhash : (run.hashFn archiveBytes != expectedHash) with
    | true =>
      rw [hhash] at habort
      simp only [↓reduceIte] at habort
      cases habort
      exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    | false =>
      rw [hhash] at habort
      simp only [Bool.false_eq_true, ↓reduceIte] at habort
      cases hpre : run.preflight with
      | extractError | missingRequiredBin _ | missingRtShim
      | missingRequiredBackends | emptyBackendDynlib _ =>
        rw [hpre] at habort
        cases habort
        exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      | ok payload =>
        rw [hpre] at habort
        dsimp only at habort
        cases hver : run.verCheck with
        | failedBin b code =>
          rw [hver] at habort
          cases habort
          refine ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
          intro a
          change (stageEntries (extractToTmp (cleanupScratch fs0) payload) payload).active a =
            fs0.active a
          rw [stageEntries_preserves_active, extractToTmp_preserves_active]
          rfl
        | allPassed =>
          rw [hver] at habort
          dsimp only at habort
          cases hkind : run.kind with
          | posixSh =>
            rw [hkind] at habort
            cases habort
          | windowsPs1 =>
            rw [hkind] at habort
            dsimp only at habort
            let fsStaged := stageEntries (extractToTmp (cleanupScratch fs0) payload) payload
            cases hok : (ps1CommitWithRollback fsStaged payload run.fault).2 with
            | true =>
              change (if (ps1CommitWithRollback fsStaged payload run.fault).2 = true then
                InstallResult.installed (cleanupScratch (ps1CommitWithRollback fsStaged payload run.fault).1)
                else InstallResult.aborted AbortReason.swapFailedRolledBack
                  (cleanupScratch (ps1CommitWithRollback fsStaged payload run.fault).1)) = _ at habort
              rw [hok] at habort
              simp at habort
            | false =>
              change (if (ps1CommitWithRollback fsStaged payload run.fault).2 = true then
                InstallResult.installed (cleanupScratch (ps1CommitWithRollback fsStaged payload run.fault).1)
                else InstallResult.aborted AbortReason.swapFailedRolledBack
                  (cleanupScratch (ps1CommitWithRollback fsStaged payload run.fault).1)) = _ at habort
              rw [hok] at habort
              simp only [Bool.false_eq_true, ↓reduceIte] at habort
              cases habort
              refine ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
              intro a
              have hbakEmpty : ∀ x, fsStaged.backup x = none := by
                intro x
                rw [stageEntries_preserves_backup, extractToTmp_preserves_backup]
                rfl
              have hactEq : fsStaged.active a = fs0.active a := by
                rw [stageEntries_preserves_active, extractToTmp_preserves_active]
                rfl
              have hdp : DistinctKeys payload := hdist payload hpre
              cases hflt : run.fault with
              | noFault =>
                exfalso
                have htrue : (ps1CommitWithRollback fsStaged payload .noFault).2 = true := by
                  simp only [ps1CommitWithRollback]
                  rw [ps1BackupLoop_none_ok]
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [ps1MoveLoop_none_eq_posixCommit]
                  simp
                rw [hflt] at hok
                exact Bool.false_ne_true (hok.symm.trans htrue)
              | failDuringBackup idx =>
                change (ps1CommitWithRollback fsStaged payload (.failDuringBackup idx)).1.active a =
                  fs0.active a
                rw [← hactEq]
                rw [hflt] at hok
                exact ps1_backup_failure_restore_exact payload hdp fsStaged hbakEmpty idx a hok
              | failDuringMove idx =>
                change (ps1CommitWithRollback fsStaged payload (.failDuringMove idx)).1.active a =
                  fs0.active a
                rw [← hactEq]
                rw [hflt] at hok
                exact ps1_move_failure_rollback_exact payload hdp fsStaged hbakEmpty idx a hok

/-- Theorem 13 (Successful Activation Exactness & Frame Condition):
    When all verification gates pass (download OK, SHA-256 matches, preflight OK with
    distinct payload keys, `--version` passes, no commit fault), BOTH `install.sh` and
    `install.ps1` succeed, install the exact verified bytes for every payload artifact,
    preserve every unrelated existing file in `active` bit-for-bit, and leave all scratch
    zones empty. -/
theorem successful_install_exact_and_clean
    (fs0 : FsState) (run : InstallRun) (archiveBytes : Bytes) (expectedHash : Nat)
    (payload : List (Artifact × Bytes)) (hdist : DistinctKeys payload)
    (hdl : run.download = .ok archiveBytes expectedHash)
    (hmatch : run.hashFn archiveBytes = expectedHash)
    (hpre : run.preflight = .ok payload)
    (hver : run.verCheck = .allPassed)
    (hfault : run.fault = .noFault) :
    ∃ fs1, runInstaller fs0 run = .installed fs1 ∧
      (∀ a : Artifact,
        fs1.active a =
          match lookupEntry payload a with
          | some v => some v
          | none => fs0.active a) ∧
      (∀ a : Artifact, fs1.tmp a = none ∧ fs1.stage a = none ∧ fs1.backup a = none) := by
  have heq : (run.hashFn archiveBytes != expectedHash) = false := by
    simp [bne, hmatch]
  let fsStaged := stageEntries (extractToTmp (cleanupScratch fs0) payload) payload
  have hstaged : ∀ k v, (k, v) ∈ payload → fsStaged.stage k = some v := by
    intro k v hmem
    have hset := stageEntries_sets_stage payload hdist (extractToTmp (cleanupScratch fs0) payload) k
    rw [hset, lookupEntry_of_mem hdist hmem]
  have hactInit : ∀ a, fsStaged.active a = fs0.active a := by
    intro a
    rw [stageEntries_preserves_active, extractToTmp_preserves_active]
    rfl
  cases hkind : run.kind with
  | posixSh =>
    refine ⟨cleanupScratch (posixCommitList fsStaged payload), ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · simp [runInstaller, hdl, heq, hpre, hver, hkind, fsStaged]
    · intro a
      change (posixCommitList fsStaged payload).active a = _
      rw [posixCommitList_exact payload hdist fsStaged a hstaged, hactInit a]
  | windowsPs1 =>
    have hbakEmpty : ∀ x, fsStaged.backup x = none := by
      intro x
      rw [stageEntries_preserves_backup, extractToTmp_preserves_backup]
      rfl
    have hinit := backupInv_init payload fsStaged hbakEmpty
    have hblOk := ps1BackupLoop_none_ok payload fsStaged []
    have hspec := (ps1BackupLoop_spec fsStaged.active fsStaged.stage payload hdist
      fsStaged none [] hinit).1 hblOk
    have hcommitEq : ps1CommitWithRollback fsStaged payload .noFault =
        (posixCommitList (ps1BackupLoop fsStaged payload none []).1 payload, true) := by
      simp only [ps1CommitWithRollback]
      rw [hblOk]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ps1MoveLoop_none_eq_posixCommit]
      simp
    refine ⟨cleanupScratch (posixCommitList (ps1BackupLoop fsStaged payload none []).1 payload),
      ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · simp only [runInstaller, hdl, heq, hpre, hver, hkind, hfault]
      change (if (ps1CommitWithRollback fsStaged payload .noFault).2 = true then
        InstallResult.installed (cleanupScratch (ps1CommitWithRollback fsStaged payload .noFault).1)
        else InstallResult.aborted AbortReason.swapFailedRolledBack
          (cleanupScratch (ps1CommitWithRollback fsStaged payload .noFault).1)) = _
      rw [hcommitEq]
      rfl
    · intro a
      have hblStaged : ∀ k v, (k, v) ∈ payload →
          (ps1BackupLoop fsStaged payload none []).1.stage k = some v := by
        intro k v hmem
        rw [hspec.1.2.2.2.2 k]
        exact hstaged k v hmem
      change (posixCommitList (ps1BackupLoop fsStaged payload none []).1 payload).active a = _
      rw [posixCommitList_exact payload hdist (ps1BackupLoop fsStaged payload none []).1 a hblStaged]
      cases hlu : lookupEntry payload a with
      | some v => rfl
      | none =>
        have haNotBacked : a ∉ (ps1BackupLoop fsStaged payload none []).2.1 := by
          intro hmem
          have hsub : ∀ (l : List (Artifact × Bytes)) (s : FsState) (b : List Artifact)
              (x : Artifact),
              x ∈ (ps1BackupLoop s l none b).2.1 → x ∈ b ∨ (lookupEntry l x).isSome = true := by
            intro l
            induction l with
            | nil => intro s b x hx; left; exact hx
            | cons e tl ih2 =>
              cases e with
              | mk k2 _ =>
                intro s b x hx
                rcases ih2 (ps1BackupOne s k2).1
                    (if (ps1BackupOne s k2).2 then k2 :: b else b) x hx with hin | htl
                · split at hin
                  · rcases List.mem_cons.mp hin with rfl | hb
                    · right; simp [lookupEntry]
                    · left; exact hb
                  · left; exact hin
                · right
                  simp only [lookupEntry]
                  by_cases hxk : x = k2
                  · simp [hxk]
                  · simp [hxk, htl]
          rcases hsub payload fsStaged [] a hmem with hnil | hsome
          · cases hnil
          · rw [hlu] at hsome; cases hsome
        rw [(hspec.1.2.2.2.1 a haNotBacked).2, hactInit a]

/-- Theorem 14 (Cross-Installer Semantic Equivalence):
    For any initial state `fs0`, any hash function, any download/preflight/version-check
    outcomes (with distinct payload keys on success), and fault-free commit:
    `install.sh` and `install.ps1` produce BIT-FOR-BIT IDENTICAL final `active` maps
    for EVERY toolchain binary, runtime shim, and backend dynlib. -/
theorem cross_installer_semantic_equivalence
    (fs0 : FsState) (hashFn : HashFn) (dl : DownloadOutcome)
    (pre : PreflightOutcome) (ver : VersionCheckOutcome)
    (hdist : ∀ payload, pre = .ok payload → DistinctKeys payload) :
    let resSh  := runInstaller fs0 ⟨.posixSh, hashFn, dl, pre, ver, .noFault⟩
    let resPs1 := runInstaller fs0 ⟨.windowsPs1, hashFn, dl, pre, ver, .noFault⟩
    ∀ a : Artifact, resSh.state.active a = resPs1.state.active a := by
  dsimp only
  intro a
  cases hSh : runInstaller fs0 ⟨.posixSh, hashFn, dl, pre, ver, .noFault⟩ with
  | aborted r1 fs1 =>
    have h1 := (any_abort_preserves_active_bit_for_bit fs0
      ⟨.posixSh, hashFn, dl, pre, ver, .noFault⟩ hdist r1 fs1 hSh).1 a
    cases hPs : runInstaller fs0 ⟨.windowsPs1, hashFn, dl, pre, ver, .noFault⟩ with
    | aborted r2 fs2 =>
      have h2 := (any_abort_preserves_active_bit_for_bit fs0
        ⟨.windowsPs1, hashFn, dl, pre, ver, .noFault⟩ hdist r2 fs2 hPs).1 a
      simp only [InstallResult.state]
      rw [h1, h2]
    | installed fs2 =>
      exfalso
      cases dl with
      | networkError | missingSumsFile | missingChecksumEntry =>
        simp [runInstaller] at hPs
      | ok arch exp =>
        by_cases hh : hashFn arch = exp
        · cases pre with
          | extractError | missingRequiredBin _ | missingRtShim
          | missingRequiredBackends | emptyBackendDynlib _ =>
            simp [runInstaller, bne, hh] at hPs
          | ok payload =>
            cases ver with
            | failedBin _ _ =>
              simp [runInstaller, bne, hh] at hPs
            | allPassed =>
              have hsucc := successful_install_exact_and_clean fs0
                ⟨.posixSh, hashFn, .ok arch exp, .ok payload, .allPassed, .noFault⟩
                arch exp payload (hdist payload rfl) rfl hh rfl rfl rfl
              rcases hsucc with ⟨_, hinst, _, _⟩
              rw [hinst] at hSh
              cases hSh
        · simp [runInstaller, bne, hh] at hPs
  | installed fs1 =>
    cases dl with
    | networkError | missingSumsFile | missingChecksumEntry =>
      simp [runInstaller] at hSh
    | ok arch exp =>
      by_cases hh : hashFn arch = exp
      · cases pre with
        | extractError | missingRequiredBin _ | missingRtShim
        | missingRequiredBackends | emptyBackendDynlib _ =>
          simp [runInstaller, bne, hh] at hSh
        | ok payload =>
          cases ver with
          | failedBin _ _ =>
            simp [runInstaller, bne, hh] at hSh
          | allPassed =>
            have h1 := successful_install_exact_and_clean fs0
              ⟨.posixSh, hashFn, .ok arch exp, .ok payload, .allPassed, .noFault⟩
              arch exp payload (hdist payload rfl) rfl hh rfl rfl rfl
            have h2 := successful_install_exact_and_clean fs0
              ⟨.windowsPs1, hashFn, .ok arch exp, .ok payload, .allPassed, .noFault⟩
              arch exp payload (hdist payload rfl) rfl hh rfl rfl rfl
            rcases h1 with ⟨fs1', hEq1, hSpec1, _⟩
            rcases h2 with ⟨fs2', hEq2, hSpec2, _⟩
            rw [hEq1] at hSh
            cases hSh
            rw [hEq2]
            simp only [InstallResult.state]
            rw [hSpec1 a, hSpec2 a]
      · simp [runInstaller, bne, hh] at hSh

/-! ## Part 6: Path Normalization & Staging-Directory Disjointness -/

/-- Normalized directory path represented as a list of non-empty path segments. -/
abbrev DirPath := List String

/-- Resolve prefix directory from `NORM_INSTALL_DIR` (`install.sh` lines 159–162,
    `install.ps1` lines 132–137): strips trailing `bin` segment when present. -/
def resolvePrefix (installDir : DirPath) : DirPath :=
  if installDir.getLast? = some "bin" then installDir.dropLast else installDir

/-- Staging directory placed inside `NORM_INSTALL_DIR` with a unique `.zedpl-stage.*` leaf. -/
def stageDirPath (installDir : DirPath) (nonce : String) : DirPath :=
  installDir ++ [".zedpl-stage." ++ nonce]

/-- Default backend dynlib directory (`<prefix>/lib/zed/backends`). -/
def defaultBackendsDir (installDir : DirPath) : DirPath :=
  resolvePrefix installDir ++ ["lib", "zed", "backends"]

/-- Executable basename string. -/
def binFileName : ToolchainBin → String
  | .zedc => "zedc"
  | .zedcCross => "zedc-cross"
  | .zedi => "zedi"
  | .zedsh => "zedsh"

/-- Helper: `getLast?` of `xs ++ [y]` is always `some y`. -/
theorem getLast?_append_singleton (xs : List String) (y : String) :
    (xs ++ [y]).getLast? = some y := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ => exact ih

/-- Helper: `getLast?` of `xs ++ ["lib", "zed", "backends"]` is `some "backends"`. -/
theorem getLast?_append_backends (xs : List String) :
    (xs ++ ["lib", "zed", "backends"]).getLast? = some "backends" := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ => exact ih

/-- Theorem 15 (Staging Directory Disjointness from Active Binaries & Backends):
    For ANY normalized `installDir`, ANY staging `nonce`, and ANY toolchain binary `b`:
    1. `stageDirPath installDir nonce` is strictly distinct from every active binary path
       `installDir ++ [binFileName b]` (because `.zedpl-stage.*` has length ≥ 13 while
       every binary name has length ≤ 10).
    2. `stageDirPath installDir nonce` is strictly distinct from `defaultBackendsDir installDir`
       (their leaf segments `.zedpl-stage.*` vs `"backends"` always differ in length). -/
theorem stage_dir_disjoint_from_active_paths (installDir : DirPath) (nonce : String)
    (b : ToolchainBin) :
    stageDirPath installDir nonce ≠ installDir ++ [binFileName b] ∧
    stageDirPath installDir nonce ≠ defaultBackendsDir installDir := by
  have hprefixLen : (".zedpl-stage." : String).length = 13 := rfl
  have hge : 13 ≤ (".zedpl-stage." ++ nonce).length := by
    rw [String.length_append, hprefixLen]
    omega
  constructor
  · intro heq
    have hleaf : ".zedpl-stage." ++ nonce = binFileName b :=
      (List.cons.inj (List.append_cancel_left heq)).1
    have hlen : (".zedpl-stage." ++ nonce).length = (binFileName b).length :=
      congrArg String.length hleaf
    cases b with
    | zedc =>
      have h4 : (binFileName .zedc).length = 4 := rfl
      omega
    | zedcCross =>
      have h10 : (binFileName .zedcCross).length = 10 := rfl
      omega
    | zedi =>
      have h4 : (binFileName .zedi).length = 4 := rfl
      omega
    | zedsh =>
      have h5 : (binFileName .zedsh).length = 5 := rfl
      omega
  · intro heq
    have hlast := congrArg List.getLast? heq
    simp only [stageDirPath, defaultBackendsDir, getLast?_append_singleton,
      getLast?_append_backends] at hlast
    have hleaf : ".zedpl-stage." ++ nonce = "backends" := Option.some.inj hlast
    have hlen : (".zedpl-stage." ++ nonce).length = ("backends" : String).length :=
      congrArg String.length hleaf
    have h8 : ("backends" : String).length = 8 := rfl
    omega

/-! ## Part 7: Fail-Closed Negative Controls (Concrete Kernel Witnesses) -/

/-- Simple deterministic polynomial byte digest for concrete kernel witnesses. -/
def toyHash : HashFn := fun bs =>
  bs.foldl (fun acc b => acc * 257 + b.toNat + 1) 0

/-- Pre-existing v0.9.0 toolchain installation in `active`. -/
def existingV090 : FsState :=
  { active := fun a =>
      match a with
      | .bin .zedc => some [0x7f, 0x45, 0x4c, 0x46, 0x01]
      | .bin .zedcCross => some [0x7f, 0x45, 0x4c, 0x46, 0x02]
      | .bin .zedi => some [0x7f, 0x45, 0x4c, 0x46, 0x03]
      | .bin .zedsh => some [0x7f, 0x45, 0x4c, 0x46, 0x04]
      | .backend "libzed_be_x86_64.so" => some [0x7f, 0x45, 0x4c, 0x46, 0x10]
      | _ => none
  , tmp := emptyMap
  , stage := emptyMap
  , backup := emptyMap }

/-- New v0.9.1 release payload. -/
def payloadV091 : List (Artifact × Bytes) :=
  [ (.bin .zedc, [0x7f, 0x45, 0x4c, 0x46, 0x91])
  , (.bin .zedcCross, [0x7f, 0x45, 0x4c, 0x46, 0x92])
  , (.bin .zedi, [0x7f, 0x45, 0x4c, 0x46, 0x93])
  , (.bin .zedsh, [0x7f, 0x45, 0x4c, 0x46, 0x94])
  , (.backend "libzed_be_x86_64.so", [0x7f, 0x45, 0x4c, 0x46, 0x95])
  , (.backend "libzed_be_aarch64.so", [0x7f, 0x45, 0x4c, 0x46, 0x96]) ]

/-- Negative Control 1 (Partial / Truncated Download): Dropping the final byte of the
    downloaded archive fails SHA-256 verification on BOTH `install.sh` and `install.ps1`
    and leaves existing `zedc` and `libzed_be_x86_64.so` bit-for-bit unchanged. -/
theorem neg_partial_download_leaves_existing_unchanged :
    let fullArchive : Bytes := [0x5a, 0x45, 0x44, 0x09, 0x01]
    let partialArchive : Bytes := [0x5a, 0x45, 0x44, 0x09]
    let expected := toyHash fullArchive
    let resSh := runInstaller existingV090
      ⟨.posixSh, toyHash, .ok partialArchive expected, .ok payloadV091, .allPassed, .noFault⟩
    let resPs1 := runInstaller existingV090
      ⟨.windowsPs1, toyHash, .ok partialArchive expected, .ok payloadV091, .allPassed, .noFault⟩
    resSh.state.active (.bin .zedc) = existingV090.active (.bin .zedc) ∧
    resSh.state.active (.backend "libzed_be_x86_64.so") =
      existingV090.active (.backend "libzed_be_x86_64.so") ∧
    resPs1.state.active (.bin .zedc) = existingV090.active (.bin .zedc) ∧
    resPs1.state.active (.backend "libzed_be_aarch64.so") = none := by
  decide

/-- Negative Control 2 (Failed `--version` Pre-Switch Check): When staged `zedc --version`
    exits with status 127 (e.g., glibc < 2.34 on Linux), BOTH installers abort and preserve
    every existing binary and backend dynlib bit-for-bit. -/
theorem neg_failed_version_check_leaves_existing_unchanged :
    let fullArchive : Bytes := [0x5a, 0x45, 0x44, 0x09, 0x01]
    let expected := toyHash fullArchive
    let resSh := runInstaller existingV090
      ⟨.posixSh, toyHash, .ok fullArchive expected, .ok payloadV091,
       .failedBin .zedc 127, .noFault⟩
    resSh.state.active (.bin .zedc) = some [0x7f, 0x45, 0x4c, 0x46, 0x01] ∧
    resSh.state.active (.bin .zedcCross) = some [0x7f, 0x45, 0x4c, 0x46, 0x02] ∧
    resSh.state.active (.backend "libzed_be_x86_64.so") = some [0x7f, 0x45, 0x4c, 0x46, 0x10] ∧
    resSh.state.active (.backend "libzed_be_aarch64.so") = none := by
  decide

/-- Negative Control 3 (Mid-Swap Windows Locked-File Failure): When `install.ps1` backs up
    all existing v0.9.0 files and moves 3 of 6 staged files before hitting a locked file at
    index 3, the rollback handler restores v0.9.0 bit-for-bit and removes the newly added
    `libzed_be_aarch64.so`. -/
theorem neg_windows_mid_swap_failure_rolls_back_bit_for_bit :
    let fullArchive : Bytes := [0x5a, 0x45, 0x44, 0x09, 0x01]
    let expected := toyHash fullArchive
    let resPs1 := runInstaller existingV090
      ⟨.windowsPs1, toyHash, .ok fullArchive expected, .ok payloadV091,
       .allPassed, .failDuringMove 3⟩
    resPs1.state.active (.bin .zedc) = some [0x7f, 0x45, 0x4c, 0x46, 0x01] ∧
    resPs1.state.active (.bin .zedi) = some [0x7f, 0x45, 0x4c, 0x46, 0x03] ∧
    resPs1.state.active (.backend "libzed_be_x86_64.so") = some [0x7f, 0x45, 0x4c, 0x46, 0x10] ∧
    resPs1.state.active (.backend "libzed_be_aarch64.so") = none := by
  decide

end ZedVerify.InstallerAtomicSwitch
