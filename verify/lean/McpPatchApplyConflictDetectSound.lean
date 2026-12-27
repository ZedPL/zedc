/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  MCP `patch_apply` Optimistic Concurrency Control (`mtime` + Content-Hash)
  Conflict Detection Preventing Silent Clobbering (CLAUDE_AUDIT D24)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/McpPatchApplyConflictDetectSound.lean
  Mirrors:
    - zed/selfhost/zedc/mcp_patch_rpc.zed (`apply_verified_patch`, `expect_hash` guard)
    - zed/selfhost/zedc_full/cli_stdio_frame.zed (`sync_existing_session_files`, `sync_one_mcp_file`)
    - zed/selfhost/zedc_full/cli_stdio_rpc.zed (`step_mcp_session_line_synced`, `persist_session_writes_checked`)
    - zed/selfhost/zedc/mcp_lsp_bridge.zed (`sync_virtual_disk_entry` mtime + content-hash sync)
    - zed/selfhost/zedc_full/tests/audit_claude_d24_d22_d23_mcp_sync_yaml_rtg_tests.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Primitive Domains, Collision-Free Hash Abstraction, & Association-List Store
    Part 2 — Disk World, Session Cache, Mtime+Hash Sync (`syncFileStrict`, `syncFileMtimeFast`),
             and Coherence Laws
    Part 3 — `PatchOp`, `PatchRequest`, Fail-Closed `patchApplyOcc` Semantics, & Atomic Rollback
    Part 4 — Core Invariants (`SessionValid`, `NoDup`, `DiskEntrySynced`), Preservation,
             and Cross-File Frame Isolation
    Part 5 — Main Soundness Theorems: No Silent Clobbering, Exact-Base Commit Soundness,
             Mtime Guard, Dry-Run/Rollback Safety, D24 5-Step Trace Preservation,
             and Master Soundness Theorem
    Part 6 — Negative-Control Counterexample & Refutation Theorems (4 concrete refutations)
    Part 7 — `#print axioms` Kernel Trust Verification
-/

namespace ZedVerify.McpPatchApplyConflictDetectSound

-- ============================================================================
-- Part 1: Primitive Domains, Hash Abstraction, & Association-List Store
-- ============================================================================

abbrev FilePath := Nat
abbrev Mtime := Nat
abbrev Digest := Nat
abbrev Content := List Nat
abbrev HashFn := Content → Digest

/-- Cryptographic collision-resistance abstraction (e.g., BLAKE3 injectivity). -/
def CollisionFree (H : HashFn) : Prop :=
  ∀ c₁ c₂ : Content, H c₁ = H c₂ → c₁ = c₂

/-- Association-list store mapping `FilePath` to values of type `α`. -/
abbrev Store (α : Type) := List (FilePath × α)

/-- Lookup the first entry for path `p`. -/
def lookup {α : Type} (p : FilePath) : Store α → Option α
  | [] => none
  | (q, v) :: rest => if p == q then some v else lookup p rest

/-- Remove all entries for path `p`. -/
def erase {α : Type} (p : FilePath) : Store α → Store α
  | [] => []
  | (q, v) :: rest => if p == q then erase p rest else (q, v) :: erase p rest

/-- Upsert `(p, v)` at the head after removing any prior binding for `p`. -/
def upsert {α : Type} (p : FilePath) (v : α) (s : Store α) : Store α :=
  (p, v) :: erase p s

/-- Structural invariant: no duplicate `FilePath` keys in the store. -/
def NoDup {α : Type} : Store α → Prop
  | [] => True
  | (p, _) :: rest => lookup p rest = none ∧ NoDup rest

theorem lookup_erase_eq {α : Type} (p : FilePath) (s : Store α) :
    lookup p (erase p s) = none := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk q v =>
      simp only [erase]
      by_cases h : p == q
      · simp [h, ih]
      · simp [h, lookup, ih]

theorem lookup_erase_ne {α : Type} {p q : FilePath} (hne : p ≠ q) (s : Store α) :
    lookup p (erase q s) = lookup p s := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk r v =>
      simp only [erase]
      by_cases hqr : (q == r) = true
      · have hqr' : q = r := beq_iff_eq.mp hqr
        subst hqr'
        have hpr : (p == q) = false := beq_false_of_ne hne
        simp [lookup, hpr, ih]
      · simp [hqr, lookup, ih]

theorem lookup_upsert_eq {α : Type} (p : FilePath) (v : α) (s : Store α) :
    lookup p (upsert p v s) = some v := by
  simp [upsert, lookup]

theorem lookup_upsert_ne {α : Type} {p q : FilePath} (hne : p ≠ q) (v : α) (s : Store α) :
    lookup p (upsert q v s) = lookup p s := by
  have hbeq : (p == q) = false := beq_false_of_ne hne
  simp [upsert, lookup, hbeq, lookup_erase_ne hne]

theorem noDup_erase {α : Type} (p : FilePath) (s : Store α) (h : NoDup s) :
    NoDup (erase p s) := by
  induction s with
  | nil => trivial
  | cons hd tl ih =>
    cases hd with
    | mk q v =>
      rcases h with ⟨hnot, htl⟩
      simp only [erase]
      by_cases hpq : (p == q) = true
      · simp [hpq, ih htl]
      · simp only [hpq]
        refine ⟨?_, ih htl⟩
        have hqp : q ≠ p := by
          intro heq
          subst heq
          simp at hpq
        rw [lookup_erase_ne hqp, hnot]

theorem noDup_upsert {α : Type} (p : FilePath) (v : α) (s : Store α) (h : NoDup s) :
    NoDup (upsert p v s) := by
  exact ⟨lookup_erase_eq p s, noDup_erase p s h⟩

-- ============================================================================
-- Part 2: Disk World, Session Cache, Mtime+Hash Sync, & Coherence
-- ============================================================================

/-- Ground-truth filesystem entry (`VirtualFileEntry` in `mcp_lsp_bridge.zed`). -/
structure DiskEntry where
  mtime   : Option Mtime
  content : Content
  deriving DecidableEq, Repr

/-- Session-cached file entry (`CachedDoc` + `disk_hashes` in `cli_stdio_frame.zed`). -/
structure CachedEntry where
  mtime   : Option Mtime
  digest  : Digest
  content : Content
  deriving DecidableEq, Repr

abbrev DiskWorld := Store DiskEntry

/-- Persistent MCP session state tracking cached file snapshots, revision counter, and write log. -/
structure SessionState where
  cache  : Store CachedEntry
  rev    : Nat
  writes : List (FilePath × Content)
  deriving DecidableEq, Repr

/-- An empty initial session state. -/
def SessionState.empty : SessionState :=
  { cache := [], rev := 0, writes := [] }

/-- Cached entry digest matches `H entry.content`. -/
def CacheEntryValid (H : HashFn) (e : CachedEntry) : Prop :=
  e.digest = H e.content

/-- Session invariant: unique keys and every cached digest equals `H content`. -/
def SessionValid (H : HashFn) (sess : SessionState) : Prop :=
  NoDup sess.cache ∧ ∀ p e, lookup p sess.cache = some e → CacheEntryValid H e

/-- Strict coherence at path `p`: if `p` exists on disk, session cache mirrors its exact
    `mtime`, `content`, and `H content`. -/
def DiskEntrySynced (H : HashFn) (disk : DiskWorld) (sess : SessionState) (p : FilePath) : Prop :=
  ∀ de, lookup p disk = some de →
    lookup p sess.cache = some { mtime := de.mtime, digest := H de.content, content := de.content }

/-- Filesystem mtime freshness assumption at `p`: whenever cached and disk both report
    the same concrete `mtime = some t`, their contents are identical (i.e., external edits
    strictly advance `mtime` or clear it to `none`). -/
def MtimeFresh (disk : DiskWorld) (sess : SessionState) (p : FilePath) : Prop :=
  ∀ ce de t,
    lookup p sess.cache = some ce →
    lookup p disk = some de →
    ce.mtime = some t →
    de.mtime = some t →
    ce.content = de.content

/-- Strict D24 disk-hash sync (`sync_existing_session_files` / `sync_one_mcp_file`):
    Always reads disk content, computes `dh = H de.content`, and reloads the session cache
    whenever the file is absent or its digest differs (and refreshes `mtime`). -/
def syncFileStrict (H : HashFn) (disk : DiskWorld) (sess : SessionState) (p : FilePath) :
    SessionState :=
  match lookup p disk with
  | none => sess
  | some de =>
    let dh := H de.content
    match lookup p sess.cache with
    | none =>
      { sess with cache := upsert p { mtime := de.mtime, digest := dh, content := de.content } sess.cache }
    | some ce =>
      if ce.digest == dh then
        { sess with cache := upsert p { ce with mtime := de.mtime } sess.cache }
      else
        { sess with cache := upsert p { mtime := de.mtime, digest := dh, content := de.content } sess.cache }

/-- Mtime fast-path predicate (`mtime_hit` in `sync_virtual_disk_entry`): true iff both
    disk and session cache report matching concrete `some t` mtimes. -/
def mtimeHitCheck (diskMtime : Option Mtime) (cached : Option CachedEntry) : Bool :=
  match cached, diskMtime with
  | some ce, some dmt =>
    match ce.mtime with
    | some cmt => cmt == dmt
    | none => false
  | _, _ => false

/-- Mtime-fast-path + content-hash fallback sync (`sync_virtual_disk_entry` in `mcp_lsp_bridge.zed`):
    Skips rehashing when `mtimeHitCheck` succeeds; otherwise falls back to `syncFileStrict`. -/
def syncFileMtimeFast (H : HashFn) (disk : DiskWorld) (sess : SessionState) (p : FilePath) :
    SessionState :=
  match lookup p disk with
  | none => sess
  | some de =>
    if mtimeHitCheck de.mtime (lookup p sess.cache) then
      sess
    else
      syncFileStrict H disk sess p

theorem syncFileStrict_preserves_valid
    (H : HashFn) (disk : DiskWorld) (sess : SessionState) (p : FilePath)
    (hvalid : SessionValid H sess) :
    SessionValid H (syncFileStrict H disk sess p) := by
  rcases hvalid with ⟨hnd, hent⟩
  unfold syncFileStrict
  cases hdisk : lookup p disk with
  | none => exact ⟨hnd, hent⟩
  | some de =>
    cases hcache : lookup p sess.cache with
    | none =>
      refine ⟨noDup_upsert p _ sess.cache hnd, ?_⟩
      intro q e hq
      by_cases hqp : q = p
      · subst hqp
        rw [lookup_upsert_eq] at hq
        cases hq
        rfl
      · rw [lookup_upsert_ne hqp] at hq
        exact hent q e hq
    | some ce =>
      by_cases hdig : (ce.digest == H de.content) = true
      · simp only [hdig, ↓reduceIte]
        refine ⟨noDup_upsert p _ sess.cache hnd, ?_⟩
        intro q e hq
        by_cases hqp : q = p
        · subst hqp
          rw [lookup_upsert_eq] at hq
          cases hq
          exact hent q ce hcache
        · rw [lookup_upsert_ne hqp] at hq
          exact hent q e hq
      · simp only [hdig, Bool.false_eq_true, ↓reduceIte]
        refine ⟨noDup_upsert p _ sess.cache hnd, ?_⟩
        intro q e hq
        by_cases hqp : q = p
        · subst hqp
          rw [lookup_upsert_eq] at hq
          cases hq
          rfl
        · rw [lookup_upsert_ne hqp] at hq
          exact hent q e hq

theorem syncFileMtimeFast_preserves_valid
    (H : HashFn) (disk : DiskWorld) (sess : SessionState) (p : FilePath)
    (hvalid : SessionValid H sess) :
    SessionValid H (syncFileMtimeFast H disk sess p) := by
  unfold syncFileMtimeFast
  cases lookup p disk with
  | none => exact hvalid
  | some de =>
    by_cases hhit : mtimeHitCheck de.mtime (lookup p sess.cache) = true
    · simp [hhit, hvalid]
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
      exact syncFileStrict_preserves_valid H disk sess p hvalid

/-- Under collision-free `H` and `SessionValid H sess`, `syncFileStrict` guarantees exact
    cache-disk coherence at `p` regardless of stale cache content or unchanged `mtime`. -/
theorem syncFileStrict_coherent
    (H : HashFn) (hcf : CollisionFree H)
    (disk : DiskWorld) (sess : SessionState) (p : FilePath)
    (hvalid : SessionValid H sess) :
    DiskEntrySynced H disk (syncFileStrict H disk sess p) p := by
  intro de hdisk
  unfold syncFileStrict
  rw [hdisk]
  cases hcache : lookup p sess.cache with
  | none =>
    simp [lookup_upsert_eq]
  | some ce =>
    by_cases hdig : (ce.digest == H de.content) = true
    · simp only [hdig, ↓reduceIte, lookup_upsert_eq]
      have hce_valid : ce.digest = H ce.content := hvalid.2 p ce hcache
      have hdig_eq : ce.digest = H de.content := beq_iff_eq.mp hdig
      have hcont_eq : ce.content = de.content := hcf ce.content de.content (hce_valid.symm.trans hdig_eq)
      cases ce with
      | mk cmt cdig ccont =>
        dsimp only at hdig_eq hcont_eq
        subst hdig_eq
        subst hcont_eq
        rfl
    · simp [hdig, lookup_upsert_eq]

/-- Under collision-free `H`, `SessionValid H sess`, and `MtimeFresh disk sess p`,
    `syncFileMtimeFast` also guarantees exact cache-disk coherence at `p`. -/
theorem syncFileMtimeFast_coherent_of_fresh
    (H : HashFn) (hcf : CollisionFree H)
    (disk : DiskWorld) (sess : SessionState) (p : FilePath)
    (hvalid : SessionValid H sess)
    (hfresh : MtimeFresh disk sess p) :
    DiskEntrySynced H disk (syncFileMtimeFast H disk sess p) p := by
  intro de hdisk
  unfold syncFileMtimeFast
  rw [hdisk]
  by_cases hhit : mtimeHitCheck de.mtime (lookup p sess.cache) = true
  · simp only [hhit, ↓reduceIte]
    unfold mtimeHitCheck at hhit
    cases hcache : lookup p sess.cache with
    | none => simp [hcache] at hhit
    | some ce =>
      cases hdm : de.mtime with
      | none => simp [hcache, hdm] at hhit
      | some dmt =>
        cases hcm : ce.mtime with
        | none => simp [hcache, hdm, hcm] at hhit
        | some cmt =>
          simp only [hcache, hdm, hcm] at hhit
          have hmt_eq : cmt = dmt := beq_iff_eq.mp hhit
          subst hmt_eq
          have hcont_eq : ce.content = de.content := hfresh ce de cmt hcache hdisk hcm hdm
          have hce_valid : ce.digest = H ce.content := hvalid.2 p ce hcache
          congr 1
          cases ce with
          | mk cmt' cdig ccont =>
            dsimp only at hcm hcont_eq hce_valid
            subst hcm
            subst hcont_eq
            subst hce_valid
            rfl
  · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
    exact syncFileStrict_coherent H hcf disk sess p hvalid de hdisk

theorem syncFileStrict_frame
    (H : HashFn) (disk : DiskWorld) (sess : SessionState) {p q : FilePath} (hne : q ≠ p) :
    lookup q (syncFileStrict H disk sess p).cache = lookup q sess.cache := by
  unfold syncFileStrict
  cases lookup p disk with
  | none => rfl
  | some de =>
    cases lookup p sess.cache with
    | none => exact lookup_upsert_ne hne _ sess.cache
    | some ce =>
      by_cases hdig : (ce.digest == H de.content) = true
      · simp [hdig, lookup_upsert_ne hne]
      · simp [hdig, lookup_upsert_ne hne]

theorem syncFileMtimeFast_frame
    (H : HashFn) (disk : DiskWorld) (sess : SessionState) {p q : FilePath} (hne : q ≠ p) :
    lookup q (syncFileMtimeFast H disk sess p).cache = lookup q sess.cache := by
  unfold syncFileMtimeFast
  cases lookup p disk with
  | none => rfl
  | some de =>
    by_cases hhit : mtimeHitCheck de.mtime (lookup p sess.cache) = true
    · simp [hhit]
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
      exact syncFileStrict_frame H disk sess hne

-- ============================================================================
-- Part 3: Patch Operations, OCC Requests, & Fail-Closed `patchApplyOcc`
-- ============================================================================

/-- First-order deterministic patch operations over byte/token lists. -/
inductive PatchOp where
  | replaceAll (newContent : Content)
  | appendSuffix (suffix : Content)
  | replacePrefix (oldPrefix newPrefix : Content)
  deriving DecidableEq, Repr

/-- Strips `pref` from the front of `xs`, returning `none` if `xs` does not start with `pref`. -/
def stripPrefix : Content → Content → Option Content
  | [], xs => some xs
  | a :: as, b :: bs => if a == b then stripPrefix as bs else none
  | _ :: _, [] => none

theorem stripPrefix_append (xs ys : Content) : stripPrefix xs (xs ++ ys) = some ys := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [stripPrefix, ih]

/-- Deterministic application of `PatchOp` to a file buffer. -/
def applyPatchOp (op : PatchOp) (src : Content) : Option Content :=
  match op with
  | PatchOp.replaceAll c => some c
  | PatchOp.appendSuffix suf => some (src ++ suf)
  | PatchOp.replacePrefix oldP newP =>
    match stripPrefix oldP src with
    | none => none
    | some rest => some (newP ++ rest)

/-- MCP `patch_apply` request carrying optional OCC guards (`expectHash`, `expectMtime`). -/
structure PatchRequest where
  target      : FilePath
  expectHash  : Option Digest
  expectMtime : Option Mtime
  op          : PatchOp
  dryRun      : Bool
  deriving DecidableEq, Repr

/-- Fail-closed rejection diagnostics for `patch_apply` OCC. -/
inductive PatchRejectReason where
  | fileNotFound
  | missingOccToken
  | staleMtime (expected : Mtime) (actual : Option Mtime)
  | staleHash (expected actual : Digest)
  | invalidEdit
  | persistFailed
  deriving DecidableEq, Repr

/-- Result of executing one `patch_apply` OCC step. -/
inductive PatchStepResult where
  | committed (disk' : DiskWorld) (sess' : SessionState) (oldHash newHash : Digest)
  | dryRunOk (oldHash newHash : Digest)
  | rejected (reason : PatchRejectReason)
  deriving DecidableEq, Repr

/-- Guard evaluator: checks `expectMtime` and `expectHash` against synced entry `ce`. -/
def checkOccGuards (requireHash : Bool) (req : PatchRequest) (ce : CachedEntry) :
    Option PatchRejectReason :=
  match req.expectMtime with
  | some expMt =>
    if ce.mtime != some expMt then
      some (PatchRejectReason.staleMtime expMt ce.mtime)
    else
      match req.expectHash with
      | none => if requireHash then some PatchRejectReason.missingOccToken else none
      | some expH => if expH != ce.digest then some (PatchRejectReason.staleHash expH ce.digest) else none
  | none =>
    match req.expectHash with
    | none => if requireHash then some PatchRejectReason.missingOccToken else none
    | some expH => if expH != ce.digest then some (PatchRejectReason.staleHash expH ce.digest) else none

/-- Post-guard apply/dryRun/atomic-persist phase. -/
def finishPatchApply
    (H : HashFn)
    (persistOk : Bool)
    (nextMtime : Option Mtime)
    (disk : DiskWorld)
    (sess1 : SessionState)
    (req : PatchRequest)
    (ce : CachedEntry) : PatchStepResult :=
  match applyPatchOp req.op ce.content with
  | none => PatchStepResult.rejected PatchRejectReason.invalidEdit
  | some patched =>
    let newHash := H patched
    if req.dryRun then
      PatchStepResult.dryRunOk ce.digest newHash
    else if !persistOk then
      PatchStepResult.rejected PatchRejectReason.persistFailed
    else
      let disk' := upsert req.target { mtime := nextMtime, content := patched } disk
      let ce' : CachedEntry := { mtime := nextMtime, digest := newHash, content := patched }
      let sess' : SessionState := {
        cache := upsert req.target ce' sess1.cache
        rev := sess1.rev + 1
        writes := sess1.writes ++ [(req.target, patched)]
      }
      PatchStepResult.committed disk' sess' ce.digest newHash

/-- Full fail-closed MCP `patch_apply` execution with optimistic concurrency control:
    1. Sync target file from `disk` (`syncFileStrict` when `useMtimeFast = false`,
       `syncFileMtimeFast` when `useMtimeFast = true`).
    2. Require target file to exist on disk & in synced cache.
    3. Validate `expectMtime` and `expectHash` via `checkOccGuards`.
    4. Apply patch, honor `dryRun`, and persist atomically via `finishPatchApply`. -/
def patchApplyOcc
    (H : HashFn)
    (requireHash : Bool)
    (useMtimeFast : Bool)
    (persistOk : Bool)
    (nextMtime : Option Mtime)
    (disk : DiskWorld)
    (sess : SessionState)
    (req : PatchRequest) : PatchStepResult :=
  let sess1 :=
    if useMtimeFast then
      syncFileMtimeFast H disk sess req.target
    else
      syncFileStrict H disk sess req.target
  match lookup req.target disk, lookup req.target sess1.cache with
  | none, _ => PatchStepResult.rejected PatchRejectReason.fileNotFound
  | _, none => PatchStepResult.rejected PatchRejectReason.fileNotFound
  | some _, some ce =>
    match checkOccGuards requireHash req ce with
    | some r => PatchStepResult.rejected r
    | none => finishPatchApply H persistOk nextMtime disk sess1 req ce

-- ============================================================================
-- Part 4: Core Invariants, Preservation, & Cross-File Frame Isolation
-- ============================================================================

theorem finishPatchApply_committed_inv
    {H : HashFn} {persistOk : Bool} {nextMtime : Option Mtime}
    {disk disk' : DiskWorld} {sess1 sess' : SessionState} {req : PatchRequest}
    {ce : CachedEntry} {oldH newH : Digest}
    (hres : finishPatchApply H persistOk nextMtime disk sess1 req ce =
            PatchStepResult.committed disk' sess' oldH newH) :
    ∃ patched : Content,
      applyPatchOp req.op ce.content = some patched ∧
      req.dryRun = false ∧
      persistOk = true ∧
      oldH = ce.digest ∧
      newH = H patched ∧
      disk' = upsert req.target { mtime := nextMtime, content := patched } disk ∧
      sess' = {
        cache := upsert req.target { mtime := nextMtime, digest := H patched, content := patched } sess1.cache
        rev := sess1.rev + 1
        writes := sess1.writes ++ [(req.target, patched)]
      } := by
  unfold finishPatchApply at hres
  cases hop : applyPatchOp req.op ce.content with
  | none => simp [hop] at hres
  | some patched =>
    simp only [hop] at hres
    cases hdry : req.dryRun with
    | true => simp [hdry] at hres
    | false =>
      simp only [hdry, Bool.false_eq_true, ↓reduceIte] at hres
      cases hpers : persistOk with
      | false => simp [hpers] at hres
      | true =>
        simp only [hpers, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        injection hres with hd hs ho hn
        exact ⟨patched, rfl, rfl, rfl, ho.symm, hn.symm, hd.symm, hs.symm⟩

/-- `patchApplyOcc` preserves `SessionValid H` and `NoDup` on both disk and session cache. -/
theorem patchApplyOcc_preserves_invariants
    (H : HashFn) (requireHash useMtimeFast persistOk : Bool)
    (nextMtime : Option Mtime) (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
    (hndDisk : NoDup disk) (hvalid : SessionValid H sess)
    {disk' : DiskWorld} {sess' : SessionState} {oldH newH : Digest}
    (hres : patchApplyOcc H requireHash useMtimeFast persistOk nextMtime disk sess req =
            PatchStepResult.committed disk' sess' oldH newH) :
    NoDup disk' ∧ SessionValid H sess' := by
  unfold patchApplyOcc at hres
  dsimp only at hres
  have hvalid1 : SessionValid H
      (if useMtimeFast = true then syncFileMtimeFast H disk sess req.target
       else syncFileStrict H disk sess req.target) := by
    cases useMtimeFast
    · exact syncFileStrict_preserves_valid H disk sess req.target hvalid
    · exact syncFileMtimeFast_preserves_valid H disk sess req.target hvalid
  generalize hsess1 :
      (if useMtimeFast = true then syncFileMtimeFast H disk sess req.target
       else syncFileStrict H disk sess req.target) = sess1 at hres hvalid1
  cases hdl : lookup req.target disk with
  | none => simp [hdl] at hres
  | some de =>
    cases hcl : lookup req.target sess1.cache with
    | none => simp [hdl, hcl] at hres
    | some ce =>
      simp only [hdl, hcl] at hres
      cases hguard : checkOccGuards requireHash req ce with
      | some r => simp [hguard] at hres
      | none =>
        simp only [hguard] at hres
        rcases finishPatchApply_committed_inv hres with
          ⟨patched, _, _, _, _, _, hdisk', hsess'⟩
        subst hdisk'
        subst hsess'
        refine ⟨noDup_upsert req.target _ disk hndDisk, noDup_upsert req.target _ sess1.cache hvalid1.1, ?_⟩
        intro q e hq
        by_cases hqt : q = req.target
        · subst hqt
          rw [lookup_upsert_eq] at hq
          cases hq
          rfl
        · rw [lookup_upsert_ne hqt] at hq
          exact hvalid1.2 q e hq

/-- Cross-file frame isolation: committing a patch to `req.target` never modifies any
    other file `q ≠ req.target` on disk or in session cache. -/
theorem patchApplyOcc_frame_isolation
    (H : HashFn) (requireHash useMtimeFast persistOk : Bool)
    (nextMtime : Option Mtime) (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
    {disk' : DiskWorld} {sess' : SessionState} {oldH newH : Digest}
    (hres : patchApplyOcc H requireHash useMtimeFast persistOk nextMtime disk sess req =
            PatchStepResult.committed disk' sess' oldH newH)
    {q : FilePath} (hne : q ≠ req.target) :
    lookup q disk' = lookup q disk ∧ lookup q sess'.cache = lookup q sess.cache := by
  unfold patchApplyOcc at hres
  dsimp only at hres
  have hframe1 : lookup q
      (if useMtimeFast = true then syncFileMtimeFast H disk sess req.target
       else syncFileStrict H disk sess req.target).cache = lookup q sess.cache := by
    cases useMtimeFast
    · exact syncFileStrict_frame H disk sess hne
    · exact syncFileMtimeFast_frame H disk sess hne
  generalize hsess1 :
      (if useMtimeFast = true then syncFileMtimeFast H disk sess req.target
       else syncFileStrict H disk sess req.target) = sess1 at hres hframe1
  cases hdl : lookup req.target disk with
  | none => simp [hdl] at hres
  | some de =>
    cases hcl : lookup req.target sess1.cache with
    | none => simp [hdl, hcl] at hres
    | some ce =>
      simp only [hdl, hcl] at hres
      cases hguard : checkOccGuards requireHash req ce with
      | some r => simp [hguard] at hres
      | none =>
        simp only [hguard] at hres
        rcases finishPatchApply_committed_inv hres with
          ⟨patched, _, _, _, _, _, hdisk', hsess'⟩
        subst hdisk'
        subst hsess'
        constructor
        · exact lookup_upsert_ne hne _ disk
        · rw [lookup_upsert_ne hne, hframe1]

/-- Post-commit coherence: immediately after a commit, `disk'` and `sess'.cache` are
    strictly synchronized at `req.target` with `digest = newH`. -/
theorem patchApplyOcc_post_commit_coherent
    (H : HashFn) (requireHash useMtimeFast persistOk : Bool)
    (nextMtime : Option Mtime) (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
    {disk' : DiskWorld} {sess' : SessionState} {oldH newH : Digest}
    (hres : patchApplyOcc H requireHash useMtimeFast persistOk nextMtime disk sess req =
            PatchStepResult.committed disk' sess' oldH newH) :
    DiskEntrySynced H disk' sess' req.target := by
  unfold patchApplyOcc at hres
  dsimp only at hres
  generalize hsess1 :
      (if useMtimeFast = true then syncFileMtimeFast H disk sess req.target
       else syncFileStrict H disk sess req.target) = sess1 at hres
  cases hdl : lookup req.target disk with
  | none => simp [hdl] at hres
  | some de =>
    cases hcl : lookup req.target sess1.cache with
    | none => simp [hdl, hcl] at hres
    | some ce =>
      simp only [hdl, hcl] at hres
      cases hguard : checkOccGuards requireHash req ce with
      | some r => simp [hguard] at hres
      | none =>
        simp only [hguard] at hres
        rcases finishPatchApply_committed_inv hres with
          ⟨patched, _, _, _, _, _, hdisk', hsess'⟩
        subst hdisk'
        subst hsess'
        intro de' hde'
        rw [lookup_upsert_eq] at hde'
        cases hde'
        rw [lookup_upsert_eq]

-- ============================================================================
-- Part 5: Main Soundness Theorems — No Silent Clobbering (CLAUDE_AUDIT D24)
-- ============================================================================

/-- **Core D24 Conflict Detection Theorem (Strict Content-Hash Mode)**:
    When `H` is collision-free and `patch_apply` runs with strict disk-hash sync
    (`useMtimeFast = false`), if an external editor modified `req.target` on disk
    to `extContent ≠ baseContent` (even if `mtime` was NOT updated!), any patch
    carrying the client's stale OCC token `expectHash = some (H baseContent)`
    MUST be rejected with `staleHash` (or `staleMtime` if an mtime guard also tripped)
    and can NEVER commit or overwrite disk. -/
theorem occ_hash_prevents_silent_clobber
    (H : HashFn) (hcf : CollisionFree H)
    (requireHash persistOk : Bool) (nextMtime : Option Mtime)
    (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
    (hvalid : SessionValid H sess)
    (baseContent extContent : Content) (de : DiskEntry)
    (hdisk : lookup req.target disk = some de)
    (hext : de.content = extContent)
    (hne : extContent ≠ baseContent)
    (hexp : req.expectHash = some (H baseContent)) :
    (∀ disk' sess' oldH newH,
      patchApplyOcc H requireHash false persistOk nextMtime disk sess req ≠
      PatchStepResult.committed disk' sess' oldH newH) ∧
    (req.expectMtime = none →
      patchApplyOcc H requireHash false persistOk nextMtime disk sess req =
      PatchStepResult.rejected (PatchRejectReason.staleHash (H baseContent) (H extContent))) := by
  have hsync : lookup req.target (syncFileStrict H disk sess req.target).cache =
      some { mtime := de.mtime, digest := H de.content, content := de.content } :=
    syncFileStrict_coherent H hcf disk sess req.target hvalid de hdisk
  have hdigest_ne : H baseContent ≠ H extContent := by
    intro heq
    exact hne (hcf baseContent extContent heq).symm
  have hne_bool : (H baseContent != H extContent) = true := by
    simp [bne_iff_ne, hdigest_ne]
  unfold patchApplyOcc
  simp only [Bool.false_eq_true, ↓reduceIte, hdisk, hsync, hext]
  constructor
  · intro disk' sess' oldH newH
    unfold checkOccGuards
    rw [hexp]
    cases req.expectMtime with
    | none =>
      simp [hne_bool]
    | some expMt =>
      by_cases hm : (de.mtime != some expMt) = true
      · simp [hm]
      · simp [hm, hne_bool]
  · intro hmtNone
    unfold checkOccGuards
    rw [hmtNone, hexp]
    simp [hne_bool]

/-- **Mtime-Accelerated Conflict Detection Theorem**:
    When `MtimeFresh disk sess req.target` holds (every external content change bumps or
    clears `mtime`), the mtime-fast-path (`useMtimeFast = true`, mirroring `mcp_lsp_bridge.zed`)
    is equally sound: external edits with `extContent ≠ baseContent` are guaranteed to be
    rejected with zero writes. -/
theorem occ_mtime_fast_prevents_silent_clobber_when_fresh
    (H : HashFn) (hcf : CollisionFree H)
    (requireHash persistOk : Bool) (nextMtime : Option Mtime)
    (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
    (hvalid : SessionValid H sess)
    (hfresh : MtimeFresh disk sess req.target)
    (baseContent extContent : Content) (de : DiskEntry)
    (hdisk : lookup req.target disk = some de)
    (hext : de.content = extContent)
    (hne : extContent ≠ baseContent)
    (hexp : req.expectHash = some (H baseContent)) :
    (∀ disk' sess' oldH newH,
      patchApplyOcc H requireHash true persistOk nextMtime disk sess req ≠
      PatchStepResult.committed disk' sess' oldH newH) ∧
    (req.expectMtime = none →
      patchApplyOcc H requireHash true persistOk nextMtime disk sess req =
      PatchStepResult.rejected (PatchRejectReason.staleHash (H baseContent) (H extContent))) := by
  have hsync : lookup req.target (syncFileMtimeFast H disk sess req.target).cache =
      some { mtime := de.mtime, digest := H de.content, content := de.content } :=
    syncFileMtimeFast_coherent_of_fresh H hcf disk sess req.target hvalid hfresh de hdisk
  have hdigest_ne : H baseContent ≠ H extContent := by
    intro heq
    exact hne (hcf baseContent extContent heq).symm
  have hne_bool : (H baseContent != H extContent) = true := by
    simp [bne_iff_ne, hdigest_ne]
  unfold patchApplyOcc
  simp only [↓reduceIte, hdisk, hsync, hext]
  constructor
  · intro disk' sess' oldH newH
    unfold checkOccGuards
    rw [hexp]
    cases req.expectMtime with
    | none =>
      simp [hne_bool]
    | some expMt =>
      by_cases hm : (de.mtime != some expMt) = true
      · simp [hm]
      · simp [hm, hne_bool]
  · intro hmtNone
    unfold checkOccGuards
    rw [hmtNone, hexp]
    simp [hne_bool]

/-- **Mtime Guard Soundness**:
    When `req.expectMtime = some expMt` and the live disk file's `mtime ≠ some expMt`,
    `patchApplyOcc` (strict sync mode) rejects with `staleMtime` even if content is identical. -/
theorem occ_mtime_guard_detects_drift
    (H : HashFn) (hcf : CollisionFree H)
    (requireHash persistOk : Bool) (nextMtime : Option Mtime)
    (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
    (hvalid : SessionValid H sess)
    (de : DiskEntry) (expMt : Mtime)
    (hdisk : lookup req.target disk = some de)
    (hexpMt : req.expectMtime = some expMt)
    (hmtNe : de.mtime ≠ some expMt) :
    patchApplyOcc H requireHash false persistOk nextMtime disk sess req =
      PatchStepResult.rejected (PatchRejectReason.staleMtime expMt de.mtime) := by
  have hsync : lookup req.target (syncFileStrict H disk sess req.target).cache =
      some { mtime := de.mtime, digest := H de.content, content := de.content } :=
    syncFileStrict_coherent H hcf disk sess req.target hvalid de hdisk
  have hmt_bool : (de.mtime != some expMt) = true := by
    simp [bne_iff_ne, hmtNe]
  unfold patchApplyOcc
  simp only [Bool.false_eq_true, ↓reduceIte, hdisk, hsync]
  unfold checkOccGuards
  rw [hexpMt]
  simp [hmt_bool]

/-- **Exact-Base Commit Soundness (Converse)**:
    Whenever `patchApplyOcc` (strict sync mode, collision-free `H`) commits with
    `req.expectHash = some (H baseContent)`, the live disk content immediately prior
    to commit was **provably identical** to `baseContent`, the newly written disk content
    is `applyPatchOp req.op baseContent = some patched`, and `sess'.rev = sess.rev + 1`. -/
theorem occ_commit_implies_exact_base_match
    (H : HashFn) (hcf : CollisionFree H)
    (requireHash persistOk : Bool) (nextMtime : Option Mtime)
    (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
    (hvalid : SessionValid H sess)
    (baseContent : Content)
    (hexp : req.expectHash = some (H baseContent))
    {disk' : DiskWorld} {sess' : SessionState} {oldH newH : Digest}
    (hres : patchApplyOcc H requireHash false persistOk nextMtime disk sess req =
            PatchStepResult.committed disk' sess' oldH newH) :
    ∃ (de : DiskEntry) (patched : Content),
      lookup req.target disk = some de ∧
      de.content = baseContent ∧
      applyPatchOp req.op baseContent = some patched ∧
      lookup req.target disk' = some { mtime := nextMtime, content := patched } ∧
      oldH = H baseContent ∧
      newH = H patched ∧
      sess'.rev = sess.rev + 1 := by
  unfold patchApplyOcc at hres
  simp only [Bool.false_eq_true, ↓reduceIte] at hres
  cases hdisk : lookup req.target disk with
  | none => simp [hdisk] at hres
  | some de =>
    have hsync : lookup req.target (syncFileStrict H disk sess req.target).cache =
        some { mtime := de.mtime, digest := H de.content, content := de.content } :=
      syncFileStrict_coherent H hcf disk sess req.target hvalid de hdisk
    simp only [hdisk, hsync] at hres
    cases hguard : checkOccGuards requireHash req
        { mtime := de.mtime, digest := H de.content, content := de.content } with
    | some r => simp [hguard] at hres
    | none =>
      simp only [hguard] at hres
      have hhash_eq : H baseContent = H de.content := by
        unfold checkOccGuards at hguard
        rw [hexp] at hguard
        cases hmt : req.expectMtime with
        | none =>
          simp only [hmt] at hguard
          by_cases hne : (H baseContent != H de.content) = true
          · simp [hne] at hguard
          · exact beq_iff_eq.mp (by simpa [bne] using hne)
        | some expMt =>
          simp only [hmt] at hguard
          by_cases hm : (de.mtime != some expMt) = true
          · simp [hm] at hguard
          · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hguard
            by_cases hne : (H baseContent != H de.content) = true
            · simp [hne] at hguard
            · exact beq_iff_eq.mp (by simpa [bne] using hne)
      have hbase : de.content = baseContent := (hcf baseContent de.content hhash_eq).symm
      rcases finishPatchApply_committed_inv hres with
        ⟨patched, hop, _, _, hold, hnew, hdisk', hsess'⟩
      have hrev1 : (syncFileStrict H disk sess req.target).rev = sess.rev := by
        unfold syncFileStrict
        rw [hdisk]
        cases lookup req.target sess.cache with
        | none => rfl
        | some ce =>
          by_cases hd : (ce.digest == H de.content) = true <;> simp [hd]
      refine ⟨de, patched, rfl, hbase, ?_, ?_, ?_, hnew, ?_⟩
      · simpa [hbase] using hop
      · rw [hdisk', lookup_upsert_eq]
      · rw [hold, hbase]
      · rw [hsess', hrev1]

/-- **Dry-Run & Persistence Rollback Zero-Write Safety**:
    When `req.dryRun = true` or `persistOk = false`, `patchApplyOcc` NEVER commits. -/
theorem occ_dryRun_and_rollback_zero_writes
    (H : HashFn) (requireHash useMtimeFast persistOk : Bool)
    (nextMtime : Option Mtime) (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
    (hno : req.dryRun = true ∨ persistOk = false) :
    ∀ disk' sess' oldH newH,
      patchApplyOcc H requireHash useMtimeFast persistOk nextMtime disk sess req ≠
      PatchStepResult.committed disk' sess' oldH newH := by
  intro disk' sess' oldH newH hres
  unfold patchApplyOcc at hres
  dsimp only at hres
  generalize hsess1 :
      (if useMtimeFast = true then syncFileMtimeFast H disk sess req.target
       else syncFileStrict H disk sess req.target) = sess1 at hres
  cases hdl : lookup req.target disk with
  | none => simp [hdl] at hres
  | some de =>
    cases hcl : lookup req.target sess1.cache with
    | none => simp [hdl, hcl] at hres
    | some ce =>
      simp only [hdl, hcl] at hres
      cases hguard : checkOccGuards requireHash req ce with
      | some r => simp [hguard] at hres
      | none =>
        simp only [hguard] at hres
        rcases finishPatchApply_committed_inv hres with
          ⟨_, _, hdryF, hpersT, _, _, _, _⟩
        cases hno with
        | inl hdryT => rw [hdryT] at hdryF; cases hdryF
        | inr hpersF => rw [hpersF] at hpersT; cases hpersT

/-- **D24 Exact 5-Step External-Edit Trace Preservation**:
    Models `test_d24_external_edit_sync_and_preserve`:
    1. Disk starts with `srcF`; session syncs `srcF`.
    2. External editor appends `srcG` on disk (`srcFG = srcF ++ srcG`, with `srcG ≠ []`).
    3. Direct stale `patch_apply` carrying `expectHash = some (H srcF)` is REJECTED with `staleHash`.
    4. Fresh `patch_apply` carrying `expectHash = some (H srcFG)` and `replacePrefix srcF srcF2`
       COMMITS `srcF2 ++ srcG`, strictly preserving the external edit `srcG`! -/
theorem d24_five_step_trace_preserves_external_edit
    (H : HashFn) (hcf : CollisionFree H)
    (p : FilePath) (srcF srcF2 srcG : Content)
    (hgNonEmpty : srcG ≠ []) :
    let disk1 : DiskWorld := upsert p { mtime := some 10, content := srcF } []
    let sess1 := syncFileStrict H disk1 SessionState.empty p
    let disk2 : DiskWorld := upsert p { mtime := some 10, content := srcF ++ srcG } disk1
    let reqStale : PatchRequest := {
      target := p
      expectHash := some (H srcF)
      expectMtime := none
      op := PatchOp.replacePrefix srcF srcF2
      dryRun := false
    }
    let reqFresh : PatchRequest := {
      target := p
      expectHash := some (H (srcF ++ srcG))
      expectMtime := none
      op := PatchOp.replacePrefix srcF srcF2
      dryRun := false
    }
    -- Step 3: Stale request is rejected fail-closed even when mtime stayed `some 10`!
    patchApplyOcc H true false true (some 11) disk2 sess1 reqStale =
      PatchStepResult.rejected (PatchRejectReason.staleHash (H srcF) (H (srcF ++ srcG))) ∧
    -- Step 4: Fresh request commits `srcF2 ++ srcG`, preserving external edit `srcG`!
    ∃ disk3 sess3,
      patchApplyOcc H true false true (some 11) disk2 sess1 reqFresh =
        PatchStepResult.committed disk3 sess3 (H (srcF ++ srcG)) (H (srcF2 ++ srcG)) ∧
      lookup p disk3 = some { mtime := some 11, content := srcF2 ++ srcG } := by
  dsimp only
  have hvalid0 : SessionValid H SessionState.empty := by
    exact ⟨trivial, fun _ _ h => by simp [SessionState.empty, lookup] at h⟩
  have hvalid1 : SessionValid H (syncFileStrict H (upsert p { mtime := some 10, content := srcF } []) SessionState.empty p) :=
    syncFileStrict_preserves_valid H _ _ p hvalid0
  have hne : srcF ++ srcG ≠ srcF := by
    intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_append] at hlen
    have hzero : srcG.length = 0 := by omega
    exact hgNonEmpty (List.eq_nil_of_length_eq_zero hzero)
  constructor
  · exact (occ_hash_prevents_silent_clobber H hcf true true (some 11)
      (upsert p { mtime := some 10, content := srcF ++ srcG } (upsert p { mtime := some 10, content := srcF } []))
      (syncFileStrict H (upsert p { mtime := some 10, content := srcF } []) SessionState.empty p)
      { target := p, expectHash := some (H srcF), expectMtime := none,
        op := PatchOp.replacePrefix srcF srcF2, dryRun := false }
      hvalid1 srcF (srcF ++ srcG) { mtime := some 10, content := srcF ++ srcG }
      (lookup_upsert_eq p _ _) rfl hne rfl).2 rfl
  · have hsync2 :
        lookup p (syncFileStrict H
          (upsert p { mtime := some 10, content := srcF ++ srcG } (upsert p { mtime := some 10, content := srcF } []))
          (syncFileStrict H (upsert p { mtime := some 10, content := srcF } []) SessionState.empty p) p).cache =
        some { mtime := some 10, digest := H (srcF ++ srcG), content := srcF ++ srcG } :=
      syncFileStrict_coherent H hcf _ _ p hvalid1
        { mtime := some 10, content := srcF ++ srcG } (lookup_upsert_eq p _ _)
    let disk2 : DiskWorld :=
      upsert p { mtime := some 10, content := srcF ++ srcG }
        (upsert p { mtime := some 10, content := srcF } [])
    let sess1 := syncFileStrict H (upsert p { mtime := some 10, content := srcF } []) SessionState.empty p
    let sess2 := syncFileStrict H disk2 sess1 p
    let disk3 : DiskWorld := upsert p { mtime := some 11, content := srcF2 ++ srcG } disk2
    let sess3 : SessionState := {
      cache := upsert p { mtime := some 11, digest := H (srcF2 ++ srcG), content := srcF2 ++ srcG } sess2.cache
      rev := sess2.rev + 1
      writes := sess2.writes ++ [(p, srcF2 ++ srcG)]
    }
    refine ⟨disk3, sess3, ?_, lookup_upsert_eq p _ disk2⟩
    unfold patchApplyOcc
    simp only [Bool.false_eq_true, ↓reduceIte, lookup_upsert_eq, hsync2]
    unfold checkOccGuards finishPatchApply applyPatchOp
    simp [stripPrefix_append, disk3, sess3, sess2, disk2, sess1]

/-- **Master Soundness Theorem (`mcp_patch_occ_master_soundness`)**:
    Unified zero-trust safety contract for MCP `patch_apply` optimistic concurrency control:
    1. **No Silent Clobbering**: Any external edit (`extContent ≠ baseContent`) causes a patch
       with `expectHash = some (H baseContent)` to be rejected fail-closed with zero writes.
    2. **Exact-Base Commit Soundness**: Any committed patch with `expectHash = some (H baseContent)`
       was applied to live disk content equal to `baseContent`, produces `patched`, and leaves
       disk and session cache strictly coherent at `req.target`.
    3. **Invariant Preservation & Frame Isolation**: Any committed patch preserves `NoDup disk'`
       and `SessionValid H sess'` and never alters any other file `q ≠ req.target`.
    4. **Dry-Run & Atomic Rollback Safety**: `dryRun = true` or `persistOk = false` never commits. -/
theorem mcp_patch_occ_master_soundness
    (H : HashFn) (hcf : CollisionFree H)
    (requireHash persistOk : Bool) (nextMtime : Option Mtime)
    (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
    (hndDisk : NoDup disk) (hvalid : SessionValid H sess) :
    -- (1) No silent clobbering under external edit
    (∀ baseContent extContent de,
      lookup req.target disk = some de →
      de.content = extContent →
      extContent ≠ baseContent →
      req.expectHash = some (H baseContent) →
      ∀ disk' sess' oldH newH,
        patchApplyOcc H requireHash false persistOk nextMtime disk sess req ≠
        PatchStepResult.committed disk' sess' oldH newH) ∧
    -- (2) Exact-base commit soundness + post-commit coherence
    (∀ baseContent disk' sess' oldH newH,
      req.expectHash = some (H baseContent) →
      patchApplyOcc H requireHash false persistOk nextMtime disk sess req =
        PatchStepResult.committed disk' sess' oldH newH →
      (∃ de patched,
        lookup req.target disk = some de ∧
        de.content = baseContent ∧
        applyPatchOp req.op baseContent = some patched ∧
        lookup req.target disk' = some { mtime := nextMtime, content := patched } ∧
        oldH = H baseContent ∧
        newH = H patched ∧
        sess'.rev = sess.rev + 1) ∧
      DiskEntrySynced H disk' sess' req.target) ∧
    -- (3) Invariant preservation & cross-file frame isolation
    (∀ disk' sess' oldH newH,
      patchApplyOcc H requireHash false persistOk nextMtime disk sess req =
        PatchStepResult.committed disk' sess' oldH newH →
      NoDup disk' ∧ SessionValid H sess' ∧
      ∀ q, q ≠ req.target →
        lookup q disk' = lookup q disk ∧ lookup q sess'.cache = lookup q sess.cache) ∧
    -- (4) Dry-run & rollback safety
    ((req.dryRun = true ∨ persistOk = false) →
      ∀ disk' sess' oldH newH,
        patchApplyOcc H requireHash false persistOk nextMtime disk sess req ≠
        PatchStepResult.committed disk' sess' oldH newH) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro baseContent extContent de hdisk hext hne hexp
    exact (occ_hash_prevents_silent_clobber H hcf requireHash persistOk nextMtime
      disk sess req hvalid baseContent extContent de hdisk hext hne hexp).1
  · intro baseContent disk' sess' oldH newH hexp hres
    exact ⟨occ_commit_implies_exact_base_match H hcf requireHash persistOk nextMtime
             disk sess req hvalid baseContent hexp hres,
           patchApplyOcc_post_commit_coherent H requireHash false persistOk nextMtime
             disk sess req hres⟩
  · intro disk' sess' oldH newH hres
    have hinv := patchApplyOcc_preserves_invariants H requireHash false persistOk nextMtime
      disk sess req hndDisk hvalid hres
    exact ⟨hinv.1, hinv.2, fun q hne =>
      patchApplyOcc_frame_isolation H requireHash false persistOk nextMtime disk sess req hres hne⟩
  · intro hno
    exact occ_dryRun_and_rollback_zero_writes H requireHash false persistOk nextMtime disk sess req hno

-- ============================================================================
-- Part 6: Negative-Control Counterexamples & Refutation Theorems
-- ============================================================================

/-- Concrete injective toy hash function (polynomial base-257 rolling encoding on small lists)
    used purely for decidable negative-control witnesses. -/
def toyHash : Content → Digest
  | [] => 1
  | b :: bs => b + 257 * toyHash bs

/-- Concrete colliding hash function (maps every buffer to `0`) for Negative Control 3. -/
def collidingHash : HashFn := fun _ => 0

/-- Broken pre-D24 patch apply that validates `expectHash` against the STALE session cache
    WITHOUT syncing from disk first (for Negative Control 4). -/
def patchApplyNoDiskSync
    (H : HashFn) (nextMtime : Option Mtime)
    (disk : DiskWorld) (sess : SessionState) (req : PatchRequest) : PatchStepResult :=
  match lookup req.target sess.cache with
  | none => PatchStepResult.rejected PatchRejectReason.fileNotFound
  | some ce =>
    match req.expectHash with
    | none => PatchStepResult.rejected PatchRejectReason.missingOccToken
    | some expH =>
      if expH != ce.digest then
        PatchStepResult.rejected (PatchRejectReason.staleHash expH ce.digest)
      else
        finishPatchApply H true nextMtime disk sess req ce

/-- **Negative Control 1**: Without an OCC token (`requireHash = false`, `expectHash = none`),
    an external edit `[1, 2, 99]` on disk IS silently clobbered by a `replaceAll [7]` patch. -/
theorem neg_control_1_missing_occ_token_clobbers_external_edit :
    ¬ (∀ (disk : DiskWorld) (sess : SessionState) (req : PatchRequest),
        req.expectHash = none →
        (∃ de, lookup req.target disk = some de ∧ de.content = [1, 2, 99]) →
        ∀ disk' sess' oldH newH,
          patchApplyOcc toyHash false false true (some 2) disk sess req ≠
          PatchStepResult.committed disk' sess' oldH newH) := by
  intro hall
  let disk : DiskWorld := [(0, { mtime := some 1, content := [1, 2, 99] })]
  let sess : SessionState := SessionState.empty
  let req : PatchRequest := {
    target := 0
    expectHash := none
    expectMtime := none
    op := PatchOp.replaceAll [7]
    dryRun := false
  }
  have h := hall disk sess req rfl ⟨{ mtime := some 1, content := [1, 2, 99] }, rfl, rfl⟩
  exact h
    [(0, { mtime := some 2, content := [7] })]
    { cache := [(0, { mtime := some 2, digest := toyHash [7], content := [7] })]
      rev := 1
      writes := [(0, [7])] }
    (toyHash [1, 2, 99])
    (toyHash [7])
    rfl

/-- **Negative Control 2**: When `MtimeFresh` is violated (same-second external edit leaving
    `mtime = some 100` unchanged), the mtime-fast-path (`useMtimeFast = true`) SILENTLY
    CLOBBERS the external edit `[1, 2, 99]` using a stale token `toyHash [1, 2]` — whereas
    D24 strict content-hash sync (`useMtimeFast = false`) REJECTS the exact same request! -/
theorem neg_control_2_same_mtime_defeats_mtime_fastpath_while_d24_rejects :
    let disk : DiskWorld := [(0, { mtime := some 100, content := [1, 2, 99] })]
    let sess : SessionState := {
      cache := [(0, { mtime := some 100, digest := toyHash [1, 2], content := [1, 2] })]
      rev := 0
      writes := []
    }
    let req : PatchRequest := {
      target := 0
      expectHash := some (toyHash [1, 2])
      expectMtime := some 100
      op := PatchOp.replaceAll [7]
      dryRun := false
    }
    -- Mtime-only fast-path fails to detect the same-mtime external edit and commits!
    (∃ disk' sess' oldH newH,
      patchApplyOcc toyHash true true true (some 101) disk sess req =
        PatchStepResult.committed disk' sess' oldH newH ∧
      lookup 0 disk' = some { mtime := some 101, content := [7] }) ∧
    -- D24 strict content-hash sync rejects the exact same state with `staleHash`!
    (patchApplyOcc toyHash true false true (some 101) disk sess req =
      PatchStepResult.rejected (PatchRejectReason.staleHash (toyHash [1, 2]) (toyHash [1, 2, 99]))) := by
  refine ⟨⟨_, _, _, _, rfl, rfl⟩, rfl⟩

/-- **Negative Control 3**: Dropping `CollisionFree H` (using `collidingHash`) allows a stale
    OCC token for `[1, 2]` to bypass `staleHash` and silently clobber external edit `[1, 2, 99]`,
    even with `requireHash = true` and `useMtimeFast = false`. -/
theorem neg_control_3_hash_collision_defeats_occ :
    ¬ (∀ (H : HashFn) (disk : DiskWorld) (sess : SessionState) (req : PatchRequest)
         (baseContent extContent : Content) (de : DiskEntry),
        lookup req.target disk = some de →
        de.content = extContent →
        extContent ≠ baseContent →
        req.expectHash = some (H baseContent) →
        ∀ disk' sess' oldH newH,
          patchApplyOcc H true false true (some 2) disk sess req ≠
          PatchStepResult.committed disk' sess' oldH newH) := by
  intro hall
  let disk : DiskWorld := [(0, { mtime := some 1, content := [1, 2, 99] })]
  let sess : SessionState := SessionState.empty
  let req : PatchRequest := {
    target := 0
    expectHash := some (collidingHash [1, 2])
    expectMtime := none
    op := PatchOp.replaceAll [7]
    dryRun := false
  }
  have hne : ([1, 2, 99] : Content) ≠ [1, 2] := by decide
  have h := hall collidingHash disk sess req [1, 2] [1, 2, 99]
    { mtime := some 1, content := [1, 2, 99] } rfl rfl hne rfl
  exact h
    [(0, { mtime := some 2, content := [7] })]
    { cache := [(0, { mtime := some 2, digest := 0, content := [7] })]
      rev := 1
      writes := [(0, [7])] }
    0 0 rfl

/-- **Negative Control 4**: Validating `expectHash` against the stale session cache WITHOUT
    syncing from disk first (the exact pre-D24 bug) silently clobbers external edit `[1, 2, 99]`
    even when `mtime` bumped from `some 10` to `some 20` and `toyHash` is collision-free. -/
theorem neg_control_4_no_disk_sync_clobbers_external_edit :
    let disk : DiskWorld := [(0, { mtime := some 20, content := [1, 2, 99] })]
    let sess : SessionState := {
      cache := [(0, { mtime := some 10, digest := toyHash [1, 2], content := [1, 2] })]
      rev := 0
      writes := []
    }
    let req : PatchRequest := {
      target := 0
      expectHash := some (toyHash [1, 2])
      expectMtime := none
      op := PatchOp.replaceAll [7]
      dryRun := false
    }
    -- Pre-D24 unsynced handler silently overwrites `[1, 2, 99]` with `[7]`!
    (∃ disk' sess' oldH newH,
      patchApplyNoDiskSync toyHash (some 21) disk sess req =
        PatchStepResult.committed disk' sess' oldH newH ∧
      lookup 0 disk' = some { mtime := some 21, content := [7] }) ∧
    -- D24 synced handler rejects with `staleHash`!
    (patchApplyOcc toyHash true false true (some 21) disk sess req =
      PatchStepResult.rejected (PatchRejectReason.staleHash (toyHash [1, 2]) (toyHash [1, 2, 99]))) := by
  refine ⟨⟨_, _, _, _, rfl, rfl⟩, rfl⟩

-- ============================================================================
-- Part 7: Kernel Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms mcp_patch_occ_master_soundness
#print axioms occ_mtime_fast_prevents_silent_clobber_when_fresh
#print axioms occ_mtime_guard_detects_drift
#print axioms d24_five_step_trace_preserves_external_edit
#print axioms neg_control_1_missing_occ_token_clobbers_external_edit
#print axioms neg_control_2_same_mtime_defeats_mtime_fastpath_while_d24_rejects
#print axioms neg_control_3_hash_collision_defeats_occ
#print axioms neg_control_4_no_disk_sync_clobbers_external_edit

end ZedVerify.McpPatchApplyConflictDetectSound
