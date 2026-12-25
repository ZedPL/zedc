/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex M5 Read-Error-Safe Config Backup-Before-Overwrite &
  Codex M9 `lsp_ast_match` JSON Schema / Parser Exact Correspondence
  (`zed/selfhost/zedc_full/mcp_install_ops.zed`,
   `zed/selfhost/zedc/mcp_ast_match_schema.zed`,
   `zed/selfhost/zedc/lsp_ast_match_parse.zed`,
   `zed/selfhost/driver/ast_match/model.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexM5M9BackupSchemaRoundtripSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Codex M5 — Atomic Read-Error-Safe Config Backup-Before-Overwrite**:
       - Explicit 3-way read classification (`cfgAbsent`, `cfgPresent`, `cfgReadErr`)
         preventing I/O read errors (e.g., `EACCES`) from being conflated with absent
         files and silently overwritten with an empty config `{}`.
       - Zero-Write Fail-Closed Guarantees: unreadable existing config, format/parse
         errors, up-to-date configs, and `--dry-run` executions emit literally ZERO
         write syscalls (`writeLog` unchanged and filesystem state identical).
       - Path Disjointness: `<cfg>.zed-backup` and `<cfg>.zed-backup.<hash>` are
         strictly distinct from `<cfg>` and from each other; backup creation never
         writes to `<cfg>`.
       - Fresh Verified Backup Invariant: on any verifying (non-stub) filesystem,
         stale prior backups whose contents differ from the live revision are never
         trusted; corrupted backup readbacks fail closed and block config replacement;
         and every `.installed` transition on a non-empty existing config certifies
         that an exact, readback-verified backup exists on disk and was written
         strictly before `<cfg>` was replaced.
       - Config Write Failure Classification: failing writes to `<cfg>` (e.g., `ENOSPC`)
         return `.failed` (never `.installed` or `.upToDate`) while keeping both the
         original `<cfg>` and its verified backup intact.

    2. **Codex M9 — `lsp_ast_match.where` JSON Schema / Parser Exact Correspondence**:
       - Exact 12-relation ordered bijection between `mcp_ast_match_schema.WHERE_RELATION_SPECS`
         and `lsp_ast_match_parse.WHERE_PRED_TABLE` with pairwise-distinct keys,
         exhaustive `WherePredKind` coverage, and substantive non-empty descriptions.
       - Symbol-key normalization (`normSymKey`) idempotence and `$`-prefix roundtrip.
       - Exact single-predicate and list-level serialize/parse roundtrip across all 12
         relations (`parseWhereVal (encodeWhereList ps) = .ok ps`).
       - Schema-to-Parser Soundness: EVERY JSON payload accepted by the emitted
         `where` JSON Schema parses cleanly via `parseWhereVal` without error.
       - Exact Biconditional Equivalence on single-property predicate objects:
         `schemaAcceptsWhereItem whereRelationSpecs v = true ↔ (parseOneWhere v).isOk = true`.
       - Live verification of all 3 concrete examples emitted by `write_where_examples`
         (including `[{"same_ast": ["$x", "$y"]}]` and the multi-clause `same_type` +
         `not_same_symbol` example).

    3. **End-to-End Composition (M5 + M9) & Constructive Negative Controls**:
       - Master composition theorem uniting M5 backup safety and M9 schema/parser
         correspondence.
       - Six constructive negative-control counterexamples proving what breaks when
         each M5 or M9 guard is omitted.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexM5M9BackupSchemaRoundtripSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/CodexM5M9BackupSchemaRoundtripSound.lean
-/

namespace ZedVerify.CodexM5M9BackupSchemaRoundtripSound

/-! ============================================================================
    Part 1: Codex M5 — Filesystem State Machine & Read-Error-Safe Backup Model
    ============================================================================ -/

/-- Filesystem path identifier. -/
abbrev Path := String

/-- UTF-8 file content payload. -/
abbrev Content := String

/-- State of a single filesystem path, explicitly distinguishing absent files
    from readable files and I/O read errors (e.g., `EACCES`, `EIO`). -/
inductive FsEntry where
  | absent
  | readable (content : Content)
  | unreadable (err : String)
  deriving DecidableEq, Repr

/-- Outcome of a single low-level write attempt. -/
inductive WriteOutcome where
  | ok
  | err (msg : String)
  deriving DecidableEq, Repr

/-- One recorded write attempt in the filesystem audit log. -/
structure WriteOp where
  path    : Path
  content : Content
  deriving DecidableEq, Repr

/-- Stateful filesystem model capturing file entries, chronological write-attempt log,
    per-path write failure injection, optional backup readback corruption, and
    the `statelessStub` flag mirroring `McpFsBridge`. -/
structure FsState where
  files           : Path → FsEntry
  writeLog        : List WriteOp
  writePolicy     : Path → Content → WriteOutcome
  corruptReadback : Option (Path × Content)
  statelessStub   : Bool

/-- Explicit 3-way classification of reading an existing config file,
    mirroring `ExistingConfigRead` in `zed/selfhost/zedc_full/mcp_install_ops.zed`. -/
inductive ExistingConfigRead where
  | cfgAbsent
  | cfgPresent (raw : Content)
  | cfgReadErr (err : String)
  deriving DecidableEq, Repr

/-- Reads `path` from `fs`, never conflating `.unreadable` with `.absent`. -/
def readExistingConfig (fs : FsState) (path : Path) : ExistingConfigRead :=
  match fs.files path with
  | .absent         => .cfgAbsent
  | .readable raw   => .cfgPresent raw
  | .unreadable err => .cfgReadErr err

/-- Primary backup path `<config_path>.zed-backup`. -/
def primaryBackupPath (cfg : Path) : Path :=
  cfg ++ ".zed-backup"

/-- Content-addressed revision backup path `<config_path>.zed-backup.<hash>`. -/
def revBackupPath (cfg : Path) (hashHex : String) : Path :=
  cfg ++ ".zed-backup." ++ hashHex

/-- Updates one entry in a filesystem map. -/
def updateFile (f : Path → FsEntry) (p : Path) (e : FsEntry) : Path → FsEntry :=
  fun q => if q == p then e else f q

/-- Low-level write primitive that ALWAYS logs the write attempt in `writeLog`
    (even when `writePolicy` rejects the write), enabling strict zero-write proofs. -/
def applyWrite (fs : FsState) (p : Path) (c : Content) : FsState × Except String Unit :=
  let log' := fs.writeLog ++ [⟨p, c⟩]
  match fs.writePolicy p c with
  | .err e =>
      ({ fs with writeLog := log' }, .error e)
  | .ok =>
      let stored : Content :=
        match fs.corruptReadback with
        | some (cp, bad) => if cp == p then bad else c
        | none => c
      ({ fs with files := updateFile fs.files p (.readable stored), writeLog := log' }, .ok ())

/-- Verifies backup file `bkp` holds exact content `raw` on verifying (non-stub)
    filesystems, mirroring `verify_backup_content`. -/
def verifyBackupContent (fs : FsState) (bkp : Path) (raw : Content) : Bool :=
  if fs.statelessStub then true
  else
    match fs.files bkp with
    | .readable txt => txt == raw
    | _             => false

/-- Writes `raw` to backup path `bkp` and verifies readback integrity,
    mirroring `write_and_verify_backup`. -/
def writeAndVerifyBackup (fs : FsState) (bkp : Path) (raw : Content) :
    FsState × Except String Path :=
  let (fs1, wr) := applyWrite fs bkp raw
  match wr with
  | .error e => (fs1, .error ("backup failed (" ++ bkp ++ "): " ++ e))
  | .ok () =>
      if verifyBackupContent fs1 bkp raw then
        (fs1, .ok bkp)
      else
        (fs1, .error ("backup verification failed (" ++ bkp ++ "): readback mismatch"))

/-- Plans the backup path for dry-run reporting without performing any writes,
    mirroring `planned_backup_path`. -/
def plannedBackupPath (H : Content → String) (fs : FsState) (cfg : Path) (raw : Content) : Path :=
  let bkp := primaryBackupPath cfg
  match fs.files bkp with
  | .absent => bkp
  | .readable prev => if prev == raw then bkp else revBackupPath cfg (H raw)
  | .unreadable _ => revBackupPath cfg (H raw)

/-- Ensures a verified backup of THIS exact revision `raw` exists before modifying `cfg`.
    Never trusts a stale or unreadable prior `<cfg>.zed-backup`; writes and verifies
    a fresh content-addressed revision backup instead.
    Mirrors `ensure_backup_before_write` in `mcp_install_ops.zed`. -/
def ensureBackupBeforeWrite
    (H : Content → String) (fs : FsState) (cfg : Path) (raw : Content) (hasCfg : Bool) :
    FsState × Except String Path :=
  if !hasCfg || raw == "" then
    (fs, .ok "")
  else
    let bkp := primaryBackupPath cfg
    match fs.files bkp with
    | .absent => writeAndVerifyBackup fs bkp raw
    | .readable prev =>
        if prev == raw then
          (fs, .ok bkp)
        else
          let revBkp := revBackupPath cfg (H raw)
          match fs.files revBkp with
          | .readable prevRev =>
              if prevRev == raw then
                (fs, .ok revBkp)
              else
                (fs, .error ("stale backup rejected (" ++ revBkp ++ "): content mismatch"))
          | .unreadable e =>
              (fs, .error ("backup unreadable (" ++ revBkp ++ "): " ++ e))
          | .absent =>
              writeAndVerifyBackup fs revBkp raw
    | .unreadable _ =>
        writeAndVerifyBackup fs (revBackupPath cfg (H raw)) raw

/-- Observable status returned by `processInstall`. -/
inductive InstallStatus where
  | installed
  | upToDate
  | wouldInstall
  | failed (reason : String)
  deriving DecidableEq, Repr

/-- Result record of `processInstall`. -/
structure InstallResult where
  status     : InstallStatus
  backupPath : Path
  deriving DecidableEq, Repr

/-- Applies installation (or dry-run planning) for one config file against `fs`,
    failing closed on read, upsert/parse, backup, or write errors.
    Mirrors `process_install_spec` in `mcp_install_ops.zed`. -/
def processInstall
    (H : Content → String)
    (upsert : Content → Bool → Except String (Content × Bool))
    (fs : FsState)
    (cfg : Path)
    (dryRun : Bool) : FsState × InstallResult :=
  match readExistingConfig fs cfg with
  | .cfgReadErr rerr =>
      (fs, ⟨.failed ("read failed: " ++ rerr), ""⟩)
  | rd =>
      let (hasCfg, raw) :=
        match rd with
        | .cfgPresent t => (true, t)
        | _             => (false, "")
      match upsert raw hasCfg with
      | .error msg =>
          (fs, ⟨.failed msg, ""⟩)
      | .ok (content, changed) =>
          if !changed then
            (fs, ⟨.upToDate, ""⟩)
          else if dryRun then
            let bkp := if hasCfg && raw != "" then plannedBackupPath H fs cfg raw else ""
            (fs, ⟨.wouldInstall, bkp⟩)
          else
            let (fs1, bkpRes) := ensureBackupBeforeWrite H fs cfg raw hasCfg
            match bkpRes with
            | .error berr =>
                (fs1, ⟨.failed berr, ""⟩)
            | .ok bkp =>
                let (fs2, wr) := applyWrite fs1 cfg content
                match wr with
                | .ok () =>
                    (fs2, ⟨.installed, bkp⟩)
                | .error werr =>
                    (fs2, ⟨.failed ("write failed: " ++ werr), bkp⟩)

/-! ============================================================================
    Part 2: Codex M5 — Positive Soundness & Preservation Theorems
    ============================================================================ -/

/-- Helper: appending a positive-length suffix strictly changes a string. -/
private theorem string_append_pos_ne (s suffix : String) (hpos : suffix.length > 0) :
    s ++ suffix ≠ s := by
  intro h
  have hlen : (s ++ suffix).length = s.length := congrArg String.length h
  rw [String.length_append] at hlen
  omega

/-- **Theorem M5.1 (Primary Backup Path Disjointness)**:
    `<cfg>.zed-backup` is strictly distinct from `<cfg>`. -/
theorem m5_primary_backup_path_ne_cfg (cfg : Path) :
    primaryBackupPath cfg ≠ cfg :=
  string_append_pos_ne cfg ".zed-backup" (by decide)

/-- **Theorem M5.2 (Revision Backup Path Disjointness from Config)**:
    `<cfg>.zed-backup.<hash>` is strictly distinct from `<cfg>`. -/
theorem m5_rev_backup_path_ne_cfg (cfg : Path) (h : String) :
    revBackupPath cfg h ≠ cfg := by
  unfold revBackupPath
  rw [String.append_assoc]
  apply string_append_pos_ne
  rw [String.length_append]
  have h12 : (".zed-backup.").length = 12 := by decide
  omega

/-- **Theorem M5.3 (Revision Backup Path Disjointness from Primary Backup)**:
    `<cfg>.zed-backup.<hash>` is strictly distinct from `<cfg>.zed-backup`. -/
theorem m5_rev_backup_path_ne_primary (cfg : Path) (h : String) :
    revBackupPath cfg h ≠ primaryBackupPath cfg := by
  unfold revBackupPath primaryBackupPath
  have hrew : cfg ++ ".zed-backup." ++ h = (cfg ++ ".zed-backup") ++ ("." ++ h) := by
    rw [String.append_assoc, String.append_assoc]
    congr 1
  rw [hrew]
  apply string_append_pos_ne
  rw [String.length_append]
  have h1 : (".").length = 1 := by decide
  omega

/-- Helper: `updateFile` preserves all paths distinct from `p`. -/
private theorem updateFile_ne (f : Path → FsEntry) (p q : Path) (e : FsEntry) (hne : q ≠ p) :
    updateFile f p e q = f q := by
  unfold updateFile
  have hbeq : (q == p) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Helper: `applyWrite` preserves `files q` for every `q ≠ p` and appends exactly
    one write operation `⟨p, c⟩` to `writeLog`. -/
private theorem applyWrite_frame (fs : FsState) (p q : Path) (c : Content) (hne : q ≠ p) :
    (applyWrite fs p c).1.files q = fs.files q ∧
    (applyWrite fs p c).1.writeLog = fs.writeLog ++ [⟨p, c⟩] ∧
    (applyWrite fs p c).1.statelessStub = fs.statelessStub := by
  unfold applyWrite
  cases hpol : fs.writePolicy p c with
  | err e => simp
  | ok =>
      refine ⟨?_, rfl, rfl⟩
      exact updateFile_ne fs.files p q _ hne

/-- **Theorem M5.4 (Read Error Fails Closed with Zero Writes)**:
    Whenever `cfg` is unreadable on disk (`fs.files cfg = .unreadable err`),
    `processInstall` fails closed with `.failed ("read failed: " ++ err)`,
    attempts literally ZERO writes (`fs'.writeLog = fs.writeLog`), and leaves
    the entire filesystem untouched (`fs' = fs`). -/
theorem m5_read_error_zero_writes
    (H : Content → String)
    (upsert : Content → Bool → Except String (Content × Bool))
    (fs : FsState) (cfg : Path) (dryRun : Bool) (err : String)
    (hUnreadable : fs.files cfg = .unreadable err) :
    processInstall H upsert fs cfg dryRun =
      (fs, ⟨.failed ("read failed: " ++ err), ""⟩) := by
  unfold processInstall readExistingConfig
  rw [hUnreadable]

/-- **Theorem M5.5 (Dry-Run Makes Zero Writes)**:
    Whenever `dryRun = true`, `processInstall` NEVER performs any write syscall
    and leaves `fs` completely unchanged. -/
theorem m5_dry_run_zero_writes
    (H : Content → String)
    (upsert : Content → Bool → Except String (Content × Bool))
    (fs : FsState) (cfg : Path) :
    (processInstall H upsert fs cfg true).1 = fs := by
  unfold processInstall readExistingConfig
  cases hf : fs.files cfg with
  | unreadable err => rfl
  | absent =>
      simp only
      cases hup : upsert "" false with
      | error msg => rfl
      | ok res =>
          cases res with
          | mk content changed =>
              cases changed <;> rfl
  | readable raw =>
      simp only
      cases hup : upsert raw true with
      | error msg => rfl
      | ok res =>
          cases res with
          | mk content changed =>
              cases changed <;> rfl

/-- **Theorem M5.6 (Upsert / Parse Failure Makes Zero Writes)**:
    Whenever `upsert` rejects the existing config (e.g., malformed JSON/TOML/YAML),
    `processInstall` fails closed with `.failed msg` and leaves `fs` untouched. -/
theorem m5_upsert_error_zero_writes
    (H : Content → String)
    (upsert : Content → Bool → Except String (Content × Bool))
    (fs : FsState) (cfg : Path) (dryRun : Bool) (raw : Content) (msg : String)
    (hPresent : fs.files cfg = .readable raw)
    (hErr : upsert raw true = .error msg) :
    processInstall H upsert fs cfg dryRun = (fs, ⟨.failed msg, ""⟩) := by
  unfold processInstall readExistingConfig
  rw [hPresent]
  simp [hErr]

/-- Helper: `writeAndVerifyBackup` on a path `bkp ≠ cfg` preserves `fs.files cfg`
    and only logs a write to `bkp`. -/
private theorem writeAndVerifyBackup_preserves_cfg
    (fs : FsState) (bkp cfg : Path) (raw : Content) (hne : bkp ≠ cfg) :
    (writeAndVerifyBackup fs bkp raw).1.files cfg = fs.files cfg ∧
    (writeAndVerifyBackup fs bkp raw).1.writeLog = fs.writeLog ++ [⟨bkp, raw⟩] := by
  unfold writeAndVerifyBackup
  have hfr := applyWrite_frame fs bkp cfg raw (Ne.symm hne)
  cases hwr : applyWrite fs bkp raw with
  | mk fs1 res =>
      simp only [hwr] at hfr
      cases res with
      | error e => exact ⟨hfr.1, hfr.2.1⟩
      | ok u =>
          cases u
          cases hv : verifyBackupContent fs1 bkp raw <;> simp [hv, hfr.1, hfr.2.1]

/-- **Theorem M5.7 (Backup Preparation Never Modifies Config File)**:
    For every filesystem state, `ensureBackupBeforeWrite` leaves `fs.files cfg`
    unchanged and every write it appends targets a path strictly distinct from `cfg`. -/
theorem m5_backup_never_touches_cfg
    (H : Content → String) (fs : FsState) (cfg : Path) (raw : Content) (hasCfg : Bool) :
    let fs1 := (ensureBackupBeforeWrite H fs cfg raw hasCfg).1
    fs1.files cfg = fs.files cfg ∧
    ∃ added : List WriteOp,
      fs1.writeLog = fs.writeLog ++ added ∧
      ∀ w ∈ added, w.path ≠ cfg := by
  unfold ensureBackupBeforeWrite
  cases hskip : (!hasCfg || raw == "") with
  | true =>
      exact ⟨rfl, [], by simp, by intro w hw; cases hw⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hpri : fs.files (primaryBackupPath cfg) with
      | absent =>
          have hne := m5_primary_backup_path_ne_cfg cfg
          have hpres := writeAndVerifyBackup_preserves_cfg fs (primaryBackupPath cfg) cfg raw hne
          refine ⟨hpres.1, [⟨primaryBackupPath cfg, raw⟩], hpres.2, ?_⟩
          intro w hw
          simp only [List.mem_singleton] at hw
          rw [hw]
          exact hne
      | unreadable _ =>
          have hne := m5_rev_backup_path_ne_cfg cfg (H raw)
          have hpres := writeAndVerifyBackup_preserves_cfg fs (revBackupPath cfg (H raw)) cfg raw hne
          refine ⟨hpres.1, [⟨revBackupPath cfg (H raw), raw⟩], hpres.2, ?_⟩
          intro w hw
          simp only [List.mem_singleton] at hw
          rw [hw]
          exact hne
      | readable prev =>
          simp only
          cases heq : (prev == raw) with
          | true =>
              simp only [↓reduceIte]
              exact ⟨trivial, [], by simp, by intro w hw; cases hw⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hrev : fs.files (revBackupPath cfg (H raw)) with
              | readable prevRev =>
                  simp only
                  cases heq2 : (prevRev == raw) with
                  | true =>
                      simp only [↓reduceIte]
                      exact ⟨trivial, [], by simp, by intro w hw; cases hw⟩
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact ⟨trivial, [], by simp, by intro w hw; cases hw⟩
              | unreadable _ =>
                  exact ⟨rfl, [], by simp, by intro w hw; cases hw⟩
              | absent =>
                  have hne := m5_rev_backup_path_ne_cfg cfg (H raw)
                  have hpres := writeAndVerifyBackup_preserves_cfg fs (revBackupPath cfg (H raw)) cfg raw hne
                  refine ⟨hpres.1, [⟨revBackupPath cfg (H raw), raw⟩], hpres.2, ?_⟩
                  intro w hw
                  simp only [List.mem_singleton] at hw
                  rw [hw]
                  exact hne

/-- Helper: if `writeAndVerifyBackup` succeeds on a verifying (non-stub) filesystem,
    then the resulting filesystem has `files bkp = .readable raw`. -/
private theorem writeAndVerifyBackup_ok_readable
    (fs : FsState) (bkp : Path) (raw : Content) (out : Path)
    (hNonStub : fs.statelessStub = false)
    (hOk : (writeAndVerifyBackup fs bkp raw).2 = .ok out) :
    out = bkp ∧ (writeAndVerifyBackup fs bkp raw).1.files bkp = .readable raw := by
  unfold writeAndVerifyBackup at hOk ⊢
  have hstub : (applyWrite fs bkp raw).1.statelessStub = false := by
    unfold applyWrite
    cases fs.writePolicy bkp raw <;> exact hNonStub
  cases hwr : applyWrite fs bkp raw with
  | mk fs1 res =>
      simp only [hwr] at hOk hstub ⊢
      cases res with
      | error e => simp at hOk
      | ok u =>
          by_cases hv : verifyBackupContent fs1 bkp raw = true
          · simp only [hv, ↓reduceIte, Except.ok.injEq] at hOk ⊢
            refine ⟨hOk.symm, ?_⟩
            unfold verifyBackupContent at hv
            rw [hstub] at hv
            simp only [Bool.false_eq_true, ↓reduceIte] at hv
            cases hfb : fs1.files bkp with
            | absent => simp [hfb] at hv
            | unreadable _ => simp [hfb] at hv
            | readable txt =>
                simp only [hfb, beq_iff_eq] at hv
                rw [hv]
          · simp [hv] at hOk

/-- **Theorem M5.8 (Fresh Verified Backup Postcondition)**:
    On any verifying filesystem (`fs.statelessStub = false`), whenever
    `ensureBackupBeforeWrite H fs cfg raw true` succeeds with `.ok bkp` on a
    non-empty existing config (`raw ≠ ""`), the returned backup path satisfies:
      1. `bkp ≠ cfg`, and
      2. `fs1.files bkp = .readable raw` (exact readback-verified revision on disk). -/
theorem m5_verified_backup_postcondition
    (H : Content → String) (fs : FsState) (cfg : Path) (raw : Content) (bkp : Path)
    (hNonStub : fs.statelessStub = false)
    (hNonEmpty : raw ≠ "")
    (hOk : (ensureBackupBeforeWrite H fs cfg raw true).2 = .ok bkp) :
    bkp ≠ cfg ∧ (ensureBackupBeforeWrite H fs cfg raw true).1.files bkp = .readable raw := by
  unfold ensureBackupBeforeWrite at hOk ⊢
  have hskip : (!true || raw == "") = false := by
    simp [beq_false_of_ne hNonEmpty]
  simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
  cases hpri : fs.files (primaryBackupPath cfg) with
  | absent =>
      simp only [hpri] at hOk ⊢
      have ⟨hout, hread⟩ := writeAndVerifyBackup_ok_readable fs (primaryBackupPath cfg) raw bkp hNonStub hOk
      rw [hout]
      exact ⟨m5_primary_backup_path_ne_cfg cfg, hread⟩
  | unreadable err =>
      simp only [hpri] at hOk ⊢
      have ⟨hout, hread⟩ :=
        writeAndVerifyBackup_ok_readable fs (revBackupPath cfg (H raw)) raw bkp hNonStub hOk
      rw [hout]
      exact ⟨m5_rev_backup_path_ne_cfg cfg (H raw), hread⟩
  | readable prev =>
      simp only [hpri] at hOk ⊢
      cases heq : (prev == raw) with
      | true =>
          simp only [heq, ↓reduceIte, Except.ok.injEq] at hOk ⊢
          rw [← hOk]
          have hpr : prev = raw := eq_of_beq heq
          rw [← hpr]
          exact ⟨m5_primary_backup_path_ne_cfg cfg, hpri⟩
      | false =>
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          cases hrev : fs.files (revBackupPath cfg (H raw)) with
          | readable prevRev =>
              simp only [hrev] at hOk ⊢
              cases heq2 : (prevRev == raw) with
              | true =>
                  simp only [heq2, ↓reduceIte, Except.ok.injEq] at hOk ⊢
                  rw [← hOk]
                  have hpr : prevRev = raw := eq_of_beq heq2
                  rw [← hpr] at hrev ⊢
                  exact ⟨m5_rev_backup_path_ne_cfg cfg (H prevRev), hrev⟩
              | false =>
                  simp [heq2] at hOk
          | unreadable err =>
              simp [hrev] at hOk
          | absent =>
              simp only [hrev] at hOk ⊢
              have ⟨hout, hread⟩ :=
                writeAndVerifyBackup_ok_readable fs (revBackupPath cfg (H raw)) raw bkp hNonStub hOk
              rw [hout]
              exact ⟨m5_rev_backup_path_ne_cfg cfg (H raw), hread⟩

/-- **Theorem M5.9 (Stale Prior Primary Backup Is Never Trusted)**:
    If `<cfg>.zed-backup` holds stale content `stale ≠ raw` for non-empty `raw`,
    then `ensureBackupBeforeWrite` NEVER returns `.ok (primaryBackupPath cfg)`.
    Any `.ok bkp` MUST be the content-addressed revision path `revBackupPath cfg (H raw)`. -/
theorem m5_stale_primary_backup_never_trusted
    (H : Content → String) (fs : FsState) (cfg : Path) (raw stale : Content) (bkp : Path)
    (hNonEmpty : raw ≠ "")
    (hStale : fs.files (primaryBackupPath cfg) = .readable stale)
    (hDiff : stale ≠ raw)
    (hOk : (ensureBackupBeforeWrite H fs cfg raw true).2 = .ok bkp) :
    bkp = revBackupPath cfg (H raw) ∧ bkp ≠ primaryBackupPath cfg := by
  unfold ensureBackupBeforeWrite at hOk
  have hskip : (!true || raw == "") = false := by
    simp [beq_false_of_ne hNonEmpty]
  have hbeq : (stale == raw) = false := beq_false_of_ne hDiff
  simp only [hskip, Bool.false_eq_true, ↓reduceIte, hStale, hbeq] at hOk
  cases hrev : fs.files (revBackupPath cfg (H raw)) with
  | readable prevRev =>
      simp only [hrev] at hOk
      by_cases heq2 : (prevRev == raw) = true
      · simp only [heq2, ↓reduceIte, Except.ok.injEq] at hOk
        rw [← hOk]
        exact ⟨rfl, m5_rev_backup_path_ne_primary cfg (H raw)⟩
      · simp [heq2] at hOk
  | unreadable _ =>
      simp [hrev] at hOk
  | absent =>
      simp only [hrev] at hOk
      unfold writeAndVerifyBackup at hOk
      cases hwr : applyWrite fs (revBackupPath cfg (H raw)) raw with
      | mk fs1 res =>
          simp only [hwr] at hOk
          cases res with
          | error e => simp at hOk
          | ok u =>
              by_cases hv : verifyBackupContent fs1 (revBackupPath cfg (H raw)) raw = true
              · simp only [hv, ↓reduceIte, Except.ok.injEq] at hOk
                rw [← hOk]
                exact ⟨rfl, m5_rev_backup_path_ne_primary cfg (H raw)⟩
              · simp [hv] at hOk

/-- **Theorem M5.10 (Corrupt Backup Readback Fails Closed and Blocks Config Overwrite)**:
    On a verifying filesystem (`fs.statelessStub = false`), if `<cfg>.zed-backup`
    is absent and writing it suffers readback corruption (`bad ≠ raw`), then
    `processInstall` fails closed with `"backup verification failed"` and NEVER
    writes to `cfg`, preserving `fs'.files cfg = .readable raw`. -/
theorem m5_corrupt_backup_blocks_cfg_overwrite
    (H : Content → String)
    (upsert : Content → Bool → Except String (Content × Bool))
    (fs : FsState) (cfg : Path) (raw newContent bad : Content)
    (hNonStub : fs.statelessStub = false)
    (hNonEmpty : raw ≠ "")
    (hCfg : fs.files cfg = .readable raw)
    (hNoBkp : fs.files (primaryBackupPath cfg) = .absent)
    (hBkpWriteOk : fs.writePolicy (primaryBackupPath cfg) raw = .ok)
    (hCorrupt : fs.corruptReadback = some (primaryBackupPath cfg, bad))
    (hBadDiff : bad ≠ raw)
    (hUpsert : upsert raw true = .ok (newContent, true)) :
    let (fs', res) := processInstall H upsert fs cfg false
    res.status = .failed ("backup verification failed (" ++ primaryBackupPath cfg ++ "): readback mismatch") ∧
    fs'.files cfg = .readable raw ∧
    ∀ w ∈ fs'.writeLog, w ∈ fs.writeLog ∨ w.path ≠ cfg := by
  unfold processInstall readExistingConfig
  rw [hCfg]
  simp only [hUpsert, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold ensureBackupBeforeWrite
  have hskip : (!true || raw == "") = false := by simp [beq_false_of_ne hNonEmpty]
  simp only [hskip, Bool.false_eq_true, ↓reduceIte, hNoBkp]
  unfold writeAndVerifyBackup applyWrite
  simp only [hBkpWriteOk, hCorrupt, beq_self_eq_true, ↓reduceIte]
  have hv : verifyBackupContent
      { files := updateFile fs.files (primaryBackupPath cfg) (.readable bad)
        writeLog := fs.writeLog ++ [⟨primaryBackupPath cfg, raw⟩]
        writePolicy := fs.writePolicy
        corruptReadback := some (primaryBackupPath cfg, bad)
        statelessStub := fs.statelessStub }
      (primaryBackupPath cfg) raw = false := by
    unfold verifyBackupContent updateFile
    simp [hNonStub, beq_false_of_ne hBadDiff]
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_, ?_⟩
  · rw [updateFile_ne fs.files (primaryBackupPath cfg) cfg (.readable bad)
          (Ne.symm (m5_primary_backup_path_ne_cfg cfg))]
    exact hCfg
  · intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hOld | hNew
    · exact Or.inl hOld
    · rw [hNew]
      exact Or.inr (m5_primary_backup_path_ne_cfg cfg)

/-- **Theorem M5.11 (Config Write Failure Returns `.failed` and Preserves Original Config)**:
    If writing `newContent` to `cfg` fails with `.err werr` (e.g., `ENOSPC`),
    `processInstall` returns `.failed ("write failed: " ++ werr)` (never `.installed`
    or `.upToDate`) and preserves `fs'.files cfg = .readable raw`. -/
theorem m5_config_write_failure_returns_failed
    (H : Content → String)
    (upsert : Content → Bool → Except String (Content × Bool))
    (fs : FsState) (cfg : Path) (raw newContent : Content) (bkp : Path) (werr : String)
    (hCfg : fs.files cfg = .readable raw)
    (hUpsert : upsert raw true = .ok (newContent, true))
    (hBkpOk : (ensureBackupBeforeWrite H fs cfg raw true).2 = .ok bkp)
    (hCfgWriteErr : (ensureBackupBeforeWrite H fs cfg raw true).1.writePolicy cfg newContent = .err werr) :
    let (fs', res) := processInstall H upsert fs cfg false
    res = ⟨.failed ("write failed: " ++ werr), bkp⟩ ∧
    fs'.files cfg = .readable raw := by
  have hpres := (m5_backup_never_touches_cfg H fs cfg raw true).1
  unfold processInstall readExistingConfig
  rw [hCfg]
  simp only [hUpsert, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hb : ensureBackupBeforeWrite H fs cfg raw true with
  | mk fs1 bres =>
      simp only [hb] at hBkpOk hCfgWriteErr hpres
      subst hBkpOk
      simp only
      unfold applyWrite
      rw [hCfgWriteErr]
      exact ⟨rfl, hpres.trans hCfg⟩

/-- **Theorem M5.12 (End-to-End M5 Atomic Backup-Before-Overwrite Preservation)**:
    On a verifying filesystem (`fs.statelessStub = false`), if `fs.files cfg = .readable raw`
    (`raw ≠ ""`) and `processInstall` succeeds with `.installed` and backup path `bkp`, then:
      1. `bkp ≠ cfg`,
      2. `fs'.files bkp = .readable raw` (exact pre-overwrite revision preserved on disk!),
      3. Every backup write logged during the call precedes the final write to `cfg`. -/
theorem m5_installed_preserves_verified_backup_and_order
    (H : Content → String)
    (upsert : Content → Bool → Except String (Content × Bool))
    (fs : FsState) (cfg : Path) (raw : Content) (fs' : FsState) (bkp : Path)
    (hNonStub : fs.statelessStub = false)
    (hNonEmpty : raw ≠ "")
    (hCfg : fs.files cfg = .readable raw)
    (hInst : processInstall H upsert fs cfg false = (fs', ⟨.installed, bkp⟩)) :
    bkp ≠ cfg ∧
    fs'.files bkp = .readable raw ∧
    ∃ bkpWrites : List WriteOp, ∃ newContent : Content,
      fs'.writeLog = fs.writeLog ++ bkpWrites ++ [⟨cfg, newContent⟩] ∧
      ∀ w ∈ bkpWrites, w.path ≠ cfg := by
  unfold processInstall readExistingConfig at hInst
  rw [hCfg] at hInst
  cases hup : upsert raw true with
  | error msg =>
      simp [hup] at hInst
  | ok pair =>
      cases pair with
      | mk newContent changed =>
          cases changed with
          | false => simp [hup] at hInst
          | true =>
              simp only [hup, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hInst
              have hBkpFrame := m5_backup_never_touches_cfg H fs cfg raw true
              cases hb : ensureBackupBeforeWrite H fs cfg raw true with
              | mk fs1 bres =>
                  simp only [hb] at hInst hBkpFrame
                  cases bres with
                  | error berr => simp at hInst
                  | ok bkp0 =>
                      have hBkpOk : (ensureBackupBeforeWrite H fs cfg raw true).2 = .ok bkp0 := by
                        rw [hb]
                      have ⟨hbNe, hbRead⟩ :=
                        m5_verified_backup_postcondition H fs cfg raw bkp0 hNonStub hNonEmpty hBkpOk
                      rw [hb] at hbRead
                      cases hw : applyWrite fs1 cfg newContent with
                      | mk fs2 wres =>
                          simp only [hw] at hInst
                          cases wres with
                          | error werr => simp at hInst
                          | ok u =>
                              simp only [Prod.mk.injEq, InstallResult.mk.injEq, true_and] at hInst
                              rcases hInst with ⟨hfs2, hbkpEq⟩
                              rw [← hfs2, ← hbkpEq]
                              have hfr := applyWrite_frame fs1 cfg bkp0 newContent hbNe
                              rw [hw] at hfr
                              rcases hBkpFrame.2 with ⟨added, hlog1, hnoCfg⟩
                              refine ⟨hbNe, hfr.1.trans hbRead, added, newContent, ?_, hnoCfg⟩
                              rw [hfr.2.1, hlog1]

/-! ============================================================================
    Part 3: Codex M9 — `lsp_ast_match` JSON Schema & 12-Relation Parser Model
    ============================================================================ -/

/-- All 12 cross-slot structural and semantic predicate kinds,
    mirroring `WherePredKind` in `zed/selfhost/driver/ast_match/model.zed`. -/
inductive WherePredKind where
  | sameSymbol
  | notSameSymbol
  | sameAst
  | notSameAst
  | sameDef
  | notSameDef
  | sameType
  | notSameType
  | subtype
  | disjointType
  | overlapsType
  | inScopeOf
  deriving DecidableEq, Repr

/-- Exhaustive ordered list of all 12 `WherePredKind` constructors. -/
def allWherePredKinds : List WherePredKind :=
  [ .sameSymbol, .notSameSymbol, .sameAst, .notSameAst
  , .sameDef, .notSameDef, .sameType, .notSameType
  , .subtype, .disjointType, .overlapsType, .inScopeOf ]

/-- Phase-2 semantic-need classification, mirroring `where_pred_needs_semantics`. -/
def wherePredNeedsSemantics : WherePredKind → Bool
  | .sameSymbol    => false
  | .notSameSymbol => false
  | .sameAst       => false
  | .notSameAst    => false
  | .sameDef       => true
  | .notSameDef    => true
  | .sameType      => true
  | .notSameType   => true
  | .subtype       => true
  | .disjointType  => true
  | .overlapsType  => true
  | .inScopeOf     => true

/-- Parsed cross-slot `where` predicate, mirroring `WherePred`. -/
structure WherePred where
  kind : WherePredKind
  lhs  : String
  rhs  : String
  deriving DecidableEq, Repr

/-- Structured pattern syntax error code (`E_PAT_SYNTAX`). -/
inductive PatErrorCode where
  | ePatSyntax
  deriving DecidableEq, Repr

/-- Ordered 12-entry `(json_key, WherePredKind)` table, mirroring
    `WHERE_PRED_TABLE` in `zed/selfhost/zedc/lsp_ast_match_parse.zed`. -/
def wherePredTable : List (String × WherePredKind) :=
  [ ("same_symbol",     .sameSymbol)
  , ("not_same_symbol", .notSameSymbol)
  , ("same_ast",        .sameAst)
  , ("not_same_ast",    .notSameAst)
  , ("same_def",        .sameDef)
  , ("not_same_def",    .notSameDef)
  , ("same_type",       .sameType)
  , ("not_same_type",   .notSameType)
  , ("subtype",         .subtype)
  , ("disjoint_type",   .disjointType)
  , ("overlaps_type",   .overlapsType)
  , ("in_scope_of",     .inScopeOf) ]

/-- Ordered 12-entry `(relation_key, description)` schema specification table,
    mirroring `WHERE_RELATION_SPECS` in `zed/selfhost/zedc/mcp_ast_match_schema.zed`. -/
def whereRelationSpecs : List (String × String) :=
  [ ("same_symbol",     "Slots bind the same identifier name.")
  , ("not_same_symbol", "Slots bind different identifier names.")
  , ("same_ast",        "Slots match structurally identical AST subtrees.")
  , ("not_same_ast",    "Slots match structurally distinct AST subtrees.")
  , ("same_def",        "Slots resolve to the same definition site.")
  , ("not_same_def",    "Slots resolve to different definition sites.")
  , ("same_type",       "Slots have the same inferred type.")
  , ("not_same_type",   "Slots have different inferred types.")
  , ("subtype",         "First slot's inferred type is a subtype of the second.")
  , ("disjoint_type",   "Slots have disjoint inferred types.")
  , ("overlaps_type",   "Slots have overlapping inferred types.")
  , ("in_scope_of",     "First slot occurs in lexical scope of the second.") ]

/-- Canonical JSON key for each `WherePredKind`. -/
def whereKindToKey : WherePredKind → String
  | .sameSymbol    => "same_symbol"
  | .notSameSymbol => "not_same_symbol"
  | .sameAst       => "same_ast"
  | .notSameAst    => "not_same_ast"
  | .sameDef       => "same_def"
  | .notSameDef    => "not_same_def"
  | .sameType      => "same_type"
  | .notSameType   => "not_same_type"
  | .subtype       => "subtype"
  | .disjointType  => "disjoint_type"
  | .overlapsType  => "overlaps_type"
  | .inScopeOf     => "in_scope_of"

/-- Normalizes a slot symbol name by stripping a single leading `'$'` if present,
    mirroring `norm_sym_key` in `zed/selfhost/driver/ast_match/model.zed`. -/
def normSymKey (raw : String) : String :=
  match raw.toList with
  | c :: rest => if c == '$' then String.ofList rest else raw
  | []        => raw

/-- Predicate asserting a slot name is already normalized (has no leading `'$'`). -/
def isNormalizedSym (s : String) : Prop :=
  match s.toList with
  | c :: _ => c ≠ '$'
  | []     => True

/-- Minimal self-contained JSON value AST for `lsp_ast_match` schema and parser proofs. -/
inductive JsonVal where
  | jNull
  | jBool (b : Bool)
  | jInt (n : Int)
  | jStr (s : String)
  | jArr (xs : List JsonVal)
  | jObj (fields : List (String × JsonVal))
  deriving Repr

/-- Looks up a key in a JSON object's field list. -/
def jsonGet (fields : List (String × JsonVal)) (key : String) : Option JsonVal :=
  match fields with
  | [] => none
  | (k, v) :: rest => if k == key then some v else jsonGet rest key

/-- Extracts a 2-element string array at `key` on object `fields` and normalizes
    both symbol names, mirroring `parse_sym_pair` in `lsp_ast_match_parse.zed`. -/
def parseSymPair (fields : List (String × JsonVal)) (key : String) : Option (String × String) :=
  match jsonGet fields key with
  | some (.jArr [.jStr a, .jStr b]) => some (normSymKey a, normSymKey b)
  | _ => none

/-- Scans `table` in order for the first matching `(key, kind)` with a valid 2-string
    operand array, mirroring the loop in `parse_one_where`. -/
def scanWhereTable (table : List (String × WherePredKind)) (fields : List (String × JsonVal)) :
    Option WherePred :=
  match table with
  | [] => none
  | (k, kind) :: rest =>
      match parseSymPair fields k with
      | some (a, b) => some ⟨kind, a, b⟩
      | none        => scanWhereTable rest fields

/-- Parses one JSON value in `"where"` into a `WherePred` or `E_PAT_SYNTAX`,
    mirroring `parse_one_where` in `lsp_ast_match_parse.zed`. -/
def parseOneWhere (v : JsonVal) : Except PatErrorCode WherePred :=
  match v with
  | .jObj fields =>
      match scanWhereTable wherePredTable fields with
      | some pred => .ok pred
      | none      => .error .ePatSyntax
  | _ => .error .ePatSyntax

/-- Parses a list of JSON `"where"` items in order, stopping on the first error. -/
def parseWhereItems : List JsonVal → Except PatErrorCode (List WherePred)
  | [] => .ok []
  | x :: xs =>
      match parseOneWhere x with
      | .error e => .error e
      | .ok p =>
          match parseWhereItems xs with
          | .error e => .error e
          | .ok ps   => .ok (p :: ps)

/-- Parses a top-level JSON `"where"` array into `List WherePred` or `E_PAT_SYNTAX`,
    mirroring `parse_where_val` in `lsp_ast_match_parse.zed`. -/
def parseWhereVal (v : JsonVal) : Except PatErrorCode (List WherePred) :=
  match v with
  | .jArr items => parseWhereItems items
  | _           => .error .ePatSyntax

/-- Encodes a `WherePred` into its canonical JSON object form
    `{ "<key>": ["$<lhs>", "$<rhs>"] }`. -/
def encodeWherePred (p : WherePred) : JsonVal :=
  .jObj [(whereKindToKey p.kind, .jArr [.jStr ("$" ++ p.lhs), .jStr ("$" ++ p.rhs)])]

/-- Encodes a list of `WherePred`s into its canonical JSON `"where"` array. -/
def encodeWhereList (ps : List WherePred) : JsonVal :=
  .jArr (ps.map encodeWherePred)

/-- Membership test for a key in the emitted schema `where.items.properties`. -/
def schemaHasRelKey (specs : List (String × String)) (key : String) : Bool :=
  specs.any (fun entry => entry.1 == key)

/-- Exact JSON Schema validator for a single item of `lsp_ast_match.where`:
    `type: "object"`, `additionalProperties: false`, `minProperties: 1`, `maxProperties: 1`,
    property key in `where.items.properties`, value is a `type: "array"` with
    `minItems: 2`, `maxItems: 2`, and `items.type: "string"`. -/
def schemaAcceptsWhereItem (specs : List (String × String)) (item : JsonVal) : Bool :=
  match item with
  | .jObj [(k, .jArr [.jStr _, .jStr _])] => schemaHasRelKey specs k
  | _ => false

/-- Exact JSON Schema validator for the top-level `lsp_ast_match.where` array. -/
def schemaAcceptsWhereVal (specs : List (String × String)) (v : JsonVal) : Bool :=
  match v with
  | .jArr items => items.all (schemaAcceptsWhereItem specs)
  | _           => false

/-- The 3 concrete examples emitted by `write_where_examples` in
    `zed/selfhost/zedc/mcp_ast_match_schema.zed`. -/
def emittedWhereExamples : List JsonVal :=
  [ .jArr [.jObj [("same_ast", .jArr [.jStr "$a", .jStr "$b"])]]
  , .jArr [.jObj [("same_ast", .jArr [.jStr "$x", .jStr "$y"])]]
  , .jArr [ .jObj [("same_type",       .jArr [.jStr "$lhs", .jStr "$rhs"])]
          , .jObj [("not_same_symbol", .jArr [.jStr "$lhs", .jStr "$rhs"])] ] ]

/-! ============================================================================
    Part 4: Codex M9 — Positive Schema/Parser Correspondence & Roundtrip Theorems
    ============================================================================ -/

/-- **Theorem M9.1 (Exact 12-Relation Cardinality)**:
    Both `wherePredTable` and `whereRelationSpecs` contain exactly 12 relations. -/
theorem m9_tables_length_12 :
    wherePredTable.length = 12 ∧ whereRelationSpecs.length = 12 := by
  decide

/-- **Theorem M9.2 (Exact Ordered Schema-to-Parser Key Correspondence)**:
    The JSON keys emitted in `mcp_ast_match_schema.WHERE_RELATION_SPECS` match
    `lsp_ast_match_parse.WHERE_PRED_TABLE` in exact 1-to-1 order. -/
theorem m9_schema_parser_exact_key_order :
    whereRelationSpecs.map Prod.fst = wherePredTable.map Prod.fst := by
  decide

/-- **Theorem M9.3 (Exhaustive & Duplicate-Free 12-Relation Coverage)**:
    Every `WherePredKind` appears in `wherePredTable`, all 12 JSON keys are pairwise
    distinct, and all 12 `WherePredKind`s are pairwise distinct. -/
theorem m9_parser_table_exhaustive_and_nodup :
    (∀ k : WherePredKind, k ∈ wherePredTable.map Prod.snd) ∧
    (wherePredTable.map Prod.fst).Nodup ∧
    (wherePredTable.map Prod.snd).Nodup := by
  refine ⟨?_, by decide, by decide⟩
  intro k
  cases k <;> decide

/-- **Theorem M9.4 (Substantive Schema Descriptions for All 12 Relations)**:
    Every relation in `whereRelationSpecs` carries a substantive description
    (`desc.length > 10`), matching `audit_codex_m9_schema_rtg_tests.zed`. -/
theorem m9_schema_descriptions_substantive :
    whereRelationSpecs.all (fun entry => decide (entry.2.length > 10)) = true := by
  decide

/-- **Theorem M9.5 (`normSymKey` Prefix-Strip & Idempotence)**:
    For every already-normalized slot name `s` (no leading `'$'`),
    `normSymKey ("$" ++ s) = s` and `normSymKey s = s`. -/
theorem m9_norm_sym_key_strip_and_idempotent (s : String) (hNorm : isNormalizedSym s) :
    normSymKey ("$" ++ s) = s ∧ normSymKey s = s := by
  have h1 : ("$" ++ s).toList = '$' :: s.toList := by
    rw [String.toList_append]
    rfl
  refine ⟨?_, ?_⟩
  · unfold normSymKey
    rw [h1]
    simp [String.ofList_toList]
  · unfold normSymKey
    unfold isNormalizedSym at hNorm
    cases htl : s.toList with
    | nil => rfl
    | cons c cs =>
        rw [htl] at hNorm
        simp [beq_false_of_ne hNorm]

/-- **Theorem M9.6 (Single-Predicate Roundtrip Across All 12 Relations)**:
    For EVERY `k : WherePredKind` and any normalized slot names `lhs`, `rhs`,
    encoding `⟨k, lhs, rhs⟩` to JSON and parsing it with `parseOneWhere`
    recovers `⟨k, lhs, rhs⟩` identically. -/
theorem m9_single_pred_roundtrip
    (k : WherePredKind) (lhs rhs : String)
    (hL : isNormalizedSym lhs) (hR : isNormalizedSym rhs) :
    parseOneWhere (encodeWherePred ⟨k, lhs, rhs⟩) = .ok ⟨k, lhs, rhs⟩ := by
  have hNormL := (m9_norm_sym_key_strip_and_idempotent lhs hL).1
  have hNormR := (m9_norm_sym_key_strip_and_idempotent rhs hR).1
  cases k <;>
    simp [encodeWherePred, whereKindToKey, parseOneWhere, scanWhereTable,
          wherePredTable, parseSymPair, jsonGet, hNormL, hNormR]

/-- **Theorem M9.7 (Single-Predicate Schema Acceptance)**:
    For EVERY `p : WherePred`, `encodeWherePred p` is accepted by the emitted
    `where.items` JSON Schema. -/
theorem m9_encoded_pred_schema_valid (p : WherePred) :
    schemaAcceptsWhereItem whereRelationSpecs (encodeWherePred p) = true := by
  cases p with
  | mk k lhs rhs =>
      cases k <;> rfl

/-- **Theorem M9.8 (List-Level `where` Array Roundtrip & Schema Acceptance)**:
    For EVERY list `ps : List WherePred` whose operands are normalized,
    `encodeWhereList ps` is accepted by `schemaAcceptsWhereVal` AND
    `parseWhereVal (encodeWhereList ps) = .ok ps`. -/
theorem m9_where_list_roundtrip (ps : List WherePred)
    (hNorm : ∀ p ∈ ps, isNormalizedSym p.lhs ∧ isNormalizedSym p.rhs) :
    schemaAcceptsWhereVal whereRelationSpecs (encodeWhereList ps) = true ∧
    parseWhereVal (encodeWhereList ps) = .ok ps := by
  induction ps with
  | nil =>
      exact ⟨rfl, rfl⟩
  | cons p rest ih =>
      have hp := hNorm p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, isNormalizedSym q.lhs ∧ isNormalizedSym q.rhs :=
        fun q hq => hNorm q (List.mem_cons_of_mem p hq)
      have ⟨ihSchema, ihParse⟩ := ih hrest
      have hOneSchema := m9_encoded_pred_schema_valid p
      have hOneParse := m9_single_pred_roundtrip p.kind p.lhs p.rhs hp.1 hp.2
      refine ⟨?_, ?_⟩
      · unfold schemaAcceptsWhereVal encodeWhereList at ihSchema ⊢
        simp [hOneSchema, ihSchema]
      · unfold parseWhereVal encodeWhereList at ihParse ⊢
        simp [parseWhereItems, hOneParse, ihParse]

/-- Helper: every key in `whereRelationSpecs` scans cleanly to a `WherePred` in `wherePredTable`. -/
private theorem scanWhereTable_single_schema_key (k a b : String)
    (hHas : schemaHasRelKey whereRelationSpecs k = true) :
    ∃ kind : WherePredKind,
      scanWhereTable wherePredTable [(k, .jArr [.jStr a, .jStr b])] =
        some ⟨kind, normSymKey a, normSymKey b⟩ := by
  unfold schemaHasRelKey whereRelationSpecs at hHas
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hHas
  rcases hHas with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact ⟨.sameSymbol,    rfl⟩
  · subst h; exact ⟨.notSameSymbol, rfl⟩
  · subst h; exact ⟨.sameAst,       rfl⟩
  · subst h; exact ⟨.notSameAst,    rfl⟩
  · subst h; exact ⟨.sameDef,       rfl⟩
  · subst h; exact ⟨.notSameDef,    rfl⟩
  · subst h; exact ⟨.sameType,      rfl⟩
  · subst h; exact ⟨.notSameType,   rfl⟩
  · subst h; exact ⟨.subtype,       rfl⟩
  · subst h; exact ⟨.disjointType,  rfl⟩
  · subst h; exact ⟨.overlapsType,  rfl⟩
  · subst h; exact ⟨.inScopeOf,     rfl⟩

/-- Helper: every entry in `wherePredTable` has its key in `whereRelationSpecs`. -/
private theorem wherePredTable_keys_in_schema :
    ∀ entry ∈ wherePredTable, schemaHasRelKey whereRelationSpecs entry.1 = true := by
  intro entry hmem
  simp only [wherePredTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; rfl)

/-- Helper: general inductive soundness from `scanWhereTable` on a single-property object
    to `schemaAcceptsWhereItem`. -/
private theorem scanWhereTable_single_implies_schema_gen
    (tbl : List (String × WherePredKind)) (k : String) (val : JsonVal) (pred : WherePred)
    (hSub : ∀ entry ∈ tbl, schemaHasRelKey whereRelationSpecs entry.1 = true)
    (hScan : scanWhereTable tbl [(k, val)] = some pred) :
    schemaAcceptsWhereItem whereRelationSpecs (.jObj [(k, val)]) = true := by
  induction tbl with
  | nil => simp [scanWhereTable] at hScan
  | cons hd tl ih =>
      rcases hd with ⟨tk, tkind⟩
      unfold scanWhereTable at hScan
      cases hpair : parseSymPair [(k, val)] tk with
      | none =>
          rw [hpair] at hScan
          exact ih (fun e he => hSub e (List.mem_cons_of_mem _ he)) hScan
      | some ab =>
          unfold parseSymPair jsonGet at hpair
          by_cases hkeq : (k == tk) = true
          · simp only [hkeq, ↓reduceIte] at hpair
            cases val with
            | jArr xs =>
                cases xs with
                | nil => simp at hpair
                | cons x1 xs1 =>
                    cases x1 <;> try (simp at hpair)
                    cases xs1 with
                    | nil => simp at hpair
                    | cons x2 xs2 =>
                        cases x2 <;> try (simp at hpair)
                        cases xs2 with
                        | cons _ _ => simp at hpair
                        | nil =>
                            unfold schemaAcceptsWhereItem
                            have heq : k = tk := eq_of_beq hkeq
                            rw [heq]
                            exact hSub (tk, tkind) (List.mem_cons_self ..)
            | _ => simp at hpair
          · simp [hkeq, jsonGet] at hpair

/-- **Theorem M9.9 (Exact Schema-Parser Biconditional on Single-Property Objects)**:
    For ANY single-property JSON object `v = .jObj [(k, val)]`, the emitted
    `where.items` JSON Schema accepts `v` IF AND ONLY IF `parseOneWhere v` succeeds. -/
theorem m9_single_key_exact_biconditional (k : String) (val : JsonVal) :
    schemaAcceptsWhereItem whereRelationSpecs (.jObj [(k, val)]) = true ↔
    (parseOneWhere (.jObj [(k, val)])).isOk = true := by
  constructor
  · intro hAcc
    unfold schemaAcceptsWhereItem at hAcc
    cases val with
    | jArr xs =>
        cases xs with
        | nil => simp at hAcc
        | cons x1 xs1 =>
            cases x1 <;> try (simp at hAcc)
            cases xs1 with
            | nil => simp at hAcc
            | cons x2 xs2 =>
                cases x2 <;> try (simp at hAcc)
                cases xs2 with
                | cons _ _ => simp at hAcc
                | nil =>
                    rename_i a b
                    have ⟨kind, hScan⟩ := scanWhereTable_single_schema_key k a b hAcc
                    simp [parseOneWhere, hScan, Except.isOk, Except.toBool]
    | _ => simp at hAcc
  · intro hOk
    unfold parseOneWhere at hOk
    cases hScan : scanWhereTable wherePredTable [(k, val)] with
    | none => simp [hScan, Except.isOk, Except.toBool] at hOk
    | some pred =>
        exact scanWhereTable_single_implies_schema_gen wherePredTable k val pred
          wherePredTable_keys_in_schema hScan

/-- **Theorem M9.10 (Schema-to-Parser Soundness for Full `"where"` Arrays)**:
    EVERY JSON value `v` accepted by `schemaAcceptsWhereVal whereRelationSpecs`
    parses cleanly via `parseWhereVal v = .ok ps` with exact item-count preservation. -/
theorem m9_schema_valid_implies_parser_accepts (v : JsonVal)
    (hAcc : schemaAcceptsWhereVal whereRelationSpecs v = true) :
    ∃ ps : List WherePred,
      parseWhereVal v = .ok ps ∧
      match v with
      | .jArr items => ps.length = items.length
      | _ => False := by
  cases v with
  | jNull | jBool _ | jInt _ | jStr _ | jObj _ =>
      simp [schemaAcceptsWhereVal] at hAcc
  | jArr items =>
      unfold schemaAcceptsWhereVal at hAcc
      unfold parseWhereVal
      induction items with
      | nil =>
          exact ⟨[], rfl, rfl⟩
      | cons x xs ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hAcc
          have ⟨hx, hxs⟩ := hAcc
          have ⟨ps, hParseRest, hLenRest⟩ := ih hxs
          cases x with
          | jObj fields =>
              cases fields with
              | nil => simp [schemaAcceptsWhereItem] at hx
              | cons pair rest =>
                  cases rest with
                  | cons _ _ => simp [schemaAcceptsWhereItem] at hx
                  | nil =>
                      cases pair with
                      | mk k val =>
                          have hOk := (m9_single_key_exact_biconditional k val).mp hx
                          cases hOne : parseOneWhere (.jObj [(k, val)]) with
                          | error e => simp [hOne, Except.isOk, Except.toBool] at hOk
                          | ok p =>
                              refine ⟨p :: ps, ?_, ?_⟩
                              · simp [parseWhereItems, hOne, hParseRest]
                              · simp [hLenRest]
          | _ => simp [schemaAcceptsWhereItem] at hx

/-- **Theorem M9.11 (All Emitted `where.examples` Roundtrip Live Handler)**:
    All 3 concrete examples emitted by `write_where_examples` in `mcp_ast_match_schema.zed`
    are schema-valid AND parse cleanly via `parseWhereVal` to the exact expected predicates. -/
theorem m9_emitted_examples_valid_and_roundtrip :
    emittedWhereExamples.all (schemaAcceptsWhereVal whereRelationSpecs) = true ∧
    emittedWhereExamples.map parseWhereVal =
      [ .ok [⟨.sameAst, "a", "b"⟩]
      , .ok [⟨.sameAst, "x", "y"⟩]
      , .ok [⟨.sameType, "lhs", "rhs"⟩, ⟨.notSameSymbol, "lhs", "rhs"⟩] ] :=
  ⟨rfl, rfl⟩

/-- **Theorem M9.12 (Syntactic vs. Semantic Phase-2 Partition)**:
    Across all 12 relations in `allWherePredKinds`, exactly 4 are pure Phase-1
    syntactic predicates and exactly 8 require Phase-2 semantic analysis. -/
theorem m9_semantic_phase_partition :
    (allWherePredKinds.filter (fun k => !wherePredNeedsSemantics k)).length = 4 ∧
    (allWherePredKinds.filter wherePredNeedsSemantics).length = 8 := by
  decide

/-! ============================================================================
    Part 5: End-to-End Composition Theorem (Codex M5 + M9)
    ============================================================================ -/

/-- **Theorem (Master Composition: Codex M5 Backup Safety + Codex M9 Schema/Parser Soundness)**:
    Simultaneously certifies:
      1. Unreadable configs fail closed with zero writes (`M5`),
      2. Exact 12-relation ordered correspondence between `WHERE_RELATION_SPECS` and
         `WHERE_PRED_TABLE` (`M9`),
      3. Every normalized `WherePred` list roundtrips cleanly through JSON encoding and
         `parseWhereVal` while satisfying the emitted JSON Schema (`M9`). -/
theorem codex_m5_m9_backup_schema_roundtrip_sound
    (H : Content → String)
    (upsert : Content → Bool → Except String (Content × Bool))
    (fsErr : FsState) (cfg : Path) (err : String)
    (hErr : fsErr.files cfg = .unreadable err)
    (ps : List WherePred)
    (hNorm : ∀ p ∈ ps, isNormalizedSym p.lhs ∧ isNormalizedSym p.rhs) :
    processInstall H upsert fsErr cfg false =
      (fsErr, ⟨.failed ("read failed: " ++ err), ""⟩) ∧
    whereRelationSpecs.map Prod.fst = wherePredTable.map Prod.fst ∧
    schemaAcceptsWhereVal whereRelationSpecs (encodeWhereList ps) = true ∧
    parseWhereVal (encodeWhereList ps) = .ok ps := by
  refine ⟨ m5_read_error_zero_writes H upsert fsErr cfg false err hErr
         , m9_schema_parser_exact_key_order
         , (m9_where_list_roundtrip ps hNorm).1
         , (m9_where_list_roundtrip ps hNorm).2 ⟩

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexamples (6 Bug Classes)
    ============================================================================ -/

/-- **Buggy Installer (Omits M5 Read-Error Classification)**:
    Treats unreadable files identically to absent files (`raw = ""`), overwriting
    the unreadable config with freshly generated JSON! -/
def buggyInstallFailOpenOnReadErr
    (upsert : Content → Bool → Except String (Content × Bool))
    (fs : FsState) (cfg : Path) : FsState × InstallResult :=
  let (hasCfg, raw) :=
    match fs.files cfg with
    | .readable t => (true, t)
    | _           => (false, "")
  match upsert raw hasCfg with
  | .error msg => (fs, ⟨.failed msg, ""⟩)
  | .ok (content, changed) =>
      if !changed then (fs, ⟨.upToDate, ""⟩)
      else
        let (fs1, wr) := applyWrite fs cfg content
        match wr with
        | .ok ()     => (fs1, ⟨.installed, ""⟩)
        | .error msg => (fs1, ⟨.failed msg, ""⟩)

/-- **Negative Control 1 (`M5` — Fail-Open Read Error Destructively Overwrites Config)**:
    On `/home/u/.claude.json` returning `EACCES`, `buggyInstallFailOpenOnReadErr`
    overwrites the file with `{"mcpServers":{"zed":{}}}`, whereas `processInstall`
    fails closed with ZERO writes. -/
theorem neg_ctrl_m5_fail_open_read_error_overwrites :
    let cfg := "/home/u/.claude.json"
    let fs : FsState :=
      { files := fun p => if p == cfg then .unreadable "EACCES" else .absent
        writeLog := []
        writePolicy := fun _ _ => .ok
        corruptReadback := none
        statelessStub := false }
    let upsert : Content → Bool → Except String (Content × Bool) :=
      fun _ _ => .ok ("{\"mcpServers\":{\"zed\":{}}}", true)
    let H : Content → String := fun _ => "0123456789ab"
    (buggyInstallFailOpenOnReadErr upsert fs cfg).2.status = .installed ∧
    (buggyInstallFailOpenOnReadErr upsert fs cfg).1.writeLog.length = 1 ∧
    (processInstall H upsert fs cfg false).2.status = .failed "read failed: EACCES" ∧
    (processInstall H upsert fs cfg false).1.writeLog = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Buggy Backup Checker (Omits M5 Stale-Backup Content Verification)**:
    Trusts any existing `.zed-backup` file without checking whether its contents
    match the current revision `raw`. -/
def buggyEnsureBackupTrustStale (fs : FsState) (cfg : Path) : Path :=
  let bkp := primaryBackupPath cfg
  match fs.files bkp with
  | .absent => bkp
  | _       => bkp

/-- **Negative Control 2 (`M5` — Trusting Stale Prior Backup Loses Live Revision)**:
    When `cfg` holds `v2-current` and `.zed-backup` holds `v1-stale`:
    - `buggyEnsureBackupTrustStale` returns `.zed-backup` (still holding `v1-stale`!),
    - `ensureBackupBeforeWrite` rejects the stale primary and writes a fresh
      verified revision backup `<cfg>.zed-backup.abcdef012345` holding `v2-current`. -/
theorem neg_ctrl_m5_trust_stale_backup_loses_revision :
    let cfg := "/home/u/.claude.json"
    let bkp := primaryBackupPath cfg
    let stale := "{\"theme\":\"v1-stale\"}"
    let cur := "{\"theme\":\"v2-current\"}"
    let H : Content → String := fun _ => "abcdef012345"
    let fs : FsState :=
      { files := fun p =>
          if p == cfg then .readable cur
          else if p == bkp then .readable stale
          else .absent
        writeLog := []
        writePolicy := fun _ _ => .ok
        corruptReadback := none
        statelessStub := false }
    let (fs1, res) := ensureBackupBeforeWrite H fs cfg cur true
    buggyEnsureBackupTrustStale fs cfg = bkp ∧
    fs.files bkp = .readable stale ∧
    res = .ok (revBackupPath cfg "abcdef012345") ∧
    fs1.files (revBackupPath cfg "abcdef012345") = .readable cur :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Buggy Backup Writer (Omits M5 Readback Integrity Verification)**:
    Writes backup and immediately returns `.ok bkp` without checking readback. -/
def buggyWriteBackupNoVerify (fs : FsState) (bkp : Path) (raw : Content) :
    FsState × Except String Path :=
  let (fs1, wr) := applyWrite fs bkp raw
  match wr with
  | .error e => (fs1, .error e)
  | .ok ()   => (fs1, .ok bkp)

/-- **Negative Control 3 (`M5` — Skipping Readback Check Accepts Corrupted Backup)**:
    When disk readback of `<cfg>.zed-backup` returns `{"corrupt":true}` instead of
    `{"theme":"fresh"}`:
    - `buggyWriteBackupNoVerify` blindly returns `.ok`,
    - `processInstall` fails closed with `"backup verification failed"` and leaves
      `cfg` untouched. -/
theorem neg_ctrl_m5_skip_readback_accepts_corrupt_backup :
    let cfg := "/home/u/.claude.json"
    let bkp := primaryBackupPath cfg
    let raw := "{\"theme\":\"fresh\"}"
    let corrupt := "{\"corrupt\":true}"
    let H : Content → String := fun _ => "fedcba987654"
    let upsert : Content → Bool → Except String (Content × Bool) :=
      fun _ _ => .ok ("{\"theme\":\"fresh\",\"mcpServers\":{}}", true)
    let fs : FsState :=
      { files := fun p => if p == cfg then .readable raw else .absent
        writeLog := []
        writePolicy := fun _ _ => .ok
        corruptReadback := some (bkp, corrupt)
        statelessStub := false }
    (buggyWriteBackupNoVerify fs bkp raw).2 = .ok bkp ∧
    (processInstall H upsert fs cfg false).2.status =
      .failed ("backup verification failed (" ++ bkp ++ "): readback mismatch") ∧
    (processInstall H upsert fs cfg false).1.files cfg = .readable raw :=
  ⟨rfl, rfl, rfl⟩

/-- **Buggy Legacy Schema Validator (Pre-M9 `items: { type: "string" }`)**:
    Accepts string arrays like `["same_ast($x,$y)"]` that the live parser rejects! -/
def buggyLegacyWhereSchemaAccepts (v : JsonVal) : Bool :=
  match v with
  | .jArr items => items.all (fun x => match x with | .jStr _ => true | _ => false)
  | _           => false

/-- **Negative Control 4 (`M9` — Legacy String Array Rejected by Both Schema & Parser)**:
    Payload `["same_ast($x,$y)"]` was accepted by the buggy pre-M9 string schema
    but rejected at runtime; under the M9 schema and parser, BOTH reject it with
    `false` / `.error .ePatSyntax`. -/
theorem neg_ctrl_m9_legacy_string_where_rejected :
    let payload := JsonVal.jArr [.jStr "same_ast($x,$y)"]
    buggyLegacyWhereSchemaAccepts payload = true ∧
    schemaAcceptsWhereVal whereRelationSpecs payload = false ∧
    parseWhereVal payload = .error .ePatSyntax :=
  ⟨rfl, rfl, rfl⟩

/-- **Negative Control 5 (`M9` — Unknown Relation Key Rejected by Both Schema & Parser)**:
    Payload `[{"bogus_rel": ["$x", "$y"]}]` is rejected by both the emitted M9
    schema (`additionalProperties: false`) and `parseWhereVal` with `.error .ePatSyntax`. -/
theorem neg_ctrl_m9_unknown_relation_rejected :
    let payload := JsonVal.jArr [.jObj [("bogus_rel", .jArr [.jStr "$x", .jStr "$y"])]]
    schemaAcceptsWhereVal whereRelationSpecs payload = false ∧
    parseWhereVal payload = .error .ePatSyntax :=
  ⟨rfl, rfl⟩

/-- **Negative Control 6 (`M9` — Wrong Operand Arity Rejected by Both Schema & Parser)**:
    Both arity-1 `[{"same_ast": ["$x"]}]` and arity-3 `[{"same_ast": ["$x", "$y", "$z"]}]`
    are rejected by the emitted M9 schema (`minItems: 2, maxItems: 2`) and by
    `parseWhereVal` with `.error .ePatSyntax`. -/
theorem neg_ctrl_m9_wrong_arity_rejected :
    let arity1 := JsonVal.jArr [.jObj [("same_ast", .jArr [.jStr "$x"])]]
    let arity3 := JsonVal.jArr [.jObj [("same_ast", .jArr [.jStr "$x", .jStr "$y", .jStr "$z"])]]
    schemaAcceptsWhereVal whereRelationSpecs arity1 = false ∧
    parseWhereVal arity1 = .error .ePatSyntax ∧
    schemaAcceptsWhereVal whereRelationSpecs arity3 = false ∧
    parseWhereVal arity3 = .error .ePatSyntax :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    Part 7: Zero-Trust Kernel Verification Audit (`#print axioms` on EVERY Theorem)
    ============================================================================ -/

#print axioms m5_primary_backup_path_ne_cfg
#print axioms m5_rev_backup_path_ne_cfg
#print axioms m5_rev_backup_path_ne_primary
#print axioms m5_read_error_zero_writes
#print axioms m5_dry_run_zero_writes
#print axioms m5_upsert_error_zero_writes
#print axioms m5_backup_never_touches_cfg
#print axioms m5_verified_backup_postcondition
#print axioms m5_stale_primary_backup_never_trusted
#print axioms m5_corrupt_backup_blocks_cfg_overwrite
#print axioms m5_config_write_failure_returns_failed
#print axioms m5_installed_preserves_verified_backup_and_order
#print axioms m9_tables_length_12
#print axioms m9_schema_parser_exact_key_order
#print axioms m9_parser_table_exhaustive_and_nodup
#print axioms m9_schema_descriptions_substantive
#print axioms m9_norm_sym_key_strip_and_idempotent
#print axioms m9_single_pred_roundtrip
#print axioms m9_encoded_pred_schema_valid
#print axioms m9_where_list_roundtrip
#print axioms m9_single_key_exact_biconditional
#print axioms m9_schema_valid_implies_parser_accepts
#print axioms m9_emitted_examples_valid_and_roundtrip
#print axioms m9_semantic_phase_partition
#print axioms codex_m5_m9_backup_schema_roundtrip_sound
#print axioms neg_ctrl_m5_fail_open_read_error_overwrites
#print axioms neg_ctrl_m5_trust_stale_backup_loses_revision
#print axioms neg_ctrl_m5_skip_readback_accepts_corrupt_backup
#print axioms neg_ctrl_m9_legacy_string_where_rejected
#print axioms neg_ctrl_m9_unknown_relation_rejected
#print axioms neg_ctrl_m9_wrong_arity_rejected

end ZedVerify.CodexM5M9BackupSchemaRoundtripSound
