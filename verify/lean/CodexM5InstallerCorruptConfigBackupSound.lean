/-
  CodexM5InstallerCorruptConfigBackupSound.lean

  Zero-trust Lean 4.36 formalization (`w71_lean_CodexM5InstallerCorruptConfigBackupSound`):
  Machine-checked soundness of the MCP config installer's corrupt/unreadable config
  backup-before-overwrite and fail-closed abort guarantees (mirroring
  `zed/selfhost/zedc_full/mcp_install_ops.zed`, `mcp_install_fmt.zed`, and
  `mcp_install_yaml_toml.zed`):

  1. Concrete operational model:
     - Byte-level file payloads (`Bytes := List UInt8`) and filesystem slots explicitly
       distinguishing `.absent`, `.readable bytes`, and `.unreadable errno`.
     - Stateful filesystem model (`Fs`) with chronological append-only write log,
       fault-injectable write oracle (`writeOracle`), and readback corruption oracle
       (`readbackCorrupt`).
     - Concrete JSON and TOML byte-level structural validators (`validateJsonBytes`,
       `validateTomlBytes`, `validateConfigBytes`) distinguishing well-formed configs
       from truncated, NUL-corrupted, or syntactically malformed payloads.
     - Backup-before-write protocol (`ensureBackup`) with primary `.bak` path,
       content-addressed revision `.bak.<tag>` fallback on stale/unreadable `.bak`,
       and mandatory readback verification before config replacement.
     - Unified installer transition (`installConfig`) supporting both strict
       `.abortFailClosed` and `.quarantineBackupAndReset` policies for malformed configs,
       plus `--dry-run` planning.

  2. Positive soundness theorems:
     - Path disjointness (`backupPath_ne_self`, `revBackupPath_ne_self`,
       `backupPath_ne_revBackupPath`).
     - Master original-bytes preservation invariant (`installConfig_preserves_orig_bytes`):
       for every format (`json`/`toml`), every parse outcome (`ok`/`malformed`), every
       policy (`abortFailClosed`/`quarantineBackupAndReset`), every `dryRun` flag, and
       every filesystem fault oracle, non-empty original bytes are ALWAYS preserved
       either in place at `cfgPath` or in a verified distinct `.bak` file.
     - Unreadable config fail-closed zero-write guarantee (`installConfig_unreadable_fail_closed`).
     - Malformed config fail-closed zero-write guarantee (`installConfig_malformed_abort_zero_writes`).
     - Malformed config quarantine `.bak` preservation (`installConfig_malformed_quarantine_preserves_bak`).
     - Strict backup-before-overwrite ordering (`installConfig_backup_precedes_config_write`).
     - Dry-run and up-to-date zero-write guarantees (`installConfig_dryRun_zero_writes`,
       `installConfig_upToDate_zero_writes`).
     - Stale `.bak` non-trust and non-clobbering (`ensureBackup_rejects_stale_bak`).
     - Corrupt readback fail-closed abort (`installConfig_corrupt_readback_fails_closed`).
     - Config write-failure double preservation (`installConfig_cfg_write_failure_safe`).
     - Unrelated path frame preservation (`installConfig_preserves_unrelated_paths`).
     - Concrete JSON and TOML malformed/valid byte validation and end-to-end installer
       soundness theorems.

  3. Fail-closed negative-control theorems (constructive counterexamples):
     - NC1: Conflating `.unreadable` with `.absent` silently overwrites an unreadable config.
     - NC2: Overwriting malformed JSON/TOML without backup permanently destroys original bytes.
     - NC3: Trusting a stale `.bak` without content comparison loses the live revision.
     - NC4: Skipping readback verification allows config replacement on corrupt backup writes.
     - NC5: Writing `cfgPath` before `.bak` loses original bytes on backup `ENOSPC` failure.

  4. Zero-trust kernel audits (`#guard_msgs in #print axioms ...`).

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexM5InstallerCorruptConfigBackupSound.lean
-/

namespace CodexM5InstallerCorruptConfigBackupSound

/-! ## Part 1: Concrete Operational Model -/

/-- Filesystem path identifier. -/
abbrev Path := String

/-- Raw byte sequence representing exact on-disk file contents. -/
abbrev Bytes := List UInt8

/-- Supported MCP configuration file formats covered by this formalization. -/
inductive ConfigFormat where
  | json : ConfigFormat
  | toml : ConfigFormat
  deriving DecidableEq, Repr

/-- Primary `.bak` path derived from a config path. -/
def backupPath (cfgPath : Path) : Path :=
  cfgPath ++ ".bak"

/-- Revision-tagged `.bak.<tag>` path used when the primary `.bak` is stale or unreadable. -/
def revBackupPath (cfgPath : Path) (revTag : String) : Path :=
  cfgPath ++ ".bak." ++ revTag

/-- Explicit 3-way classification of a filesystem path, preventing I/O read errors
    from ever being conflated with absent files. -/
inductive FsSlot where
  | absent     : FsSlot
  | readable   : Bytes → FsSlot
  | unreadable : String → FsSlot
  deriving DecidableEq, Repr

/-- Low-level write syscall result. -/
inductive IoResult where
  | ok  : IoResult
  | err : String → IoResult
  deriving DecidableEq, Repr

/-- One committed write event recorded in chronological order. -/
structure WriteEvent where
  path  : Path
  bytes : Bytes
  deriving DecidableEq, Repr

/-- Stateful filesystem model with exact per-path slots, chronological write log,
    fault-injectable write oracle, and readback corruption oracle. -/
structure Fs where
  slots           : Path → FsSlot
  writeLog        : List WriteEvent
  writeOracle     : Path → Bytes → IoResult
  readbackCorrupt : Option Path

/-- Reads the current slot at `p`. -/
def Fs.read (fs : Fs) (p : Path) : FsSlot :=
  fs.slots p

/-- Updates a single path slot in the filesystem map. -/
def Fs.setSlot (fs : Fs) (p : Path) (slot : FsSlot) : Path → FsSlot :=
  fun q => if q == p then slot else fs.slots q

/-- Attempts to write `b` to `p`, updating `slots` and appending to `writeLog` iff
    `writeOracle p b = .ok`. Failed writes leave `fs` completely unchanged. -/
def Fs.write (fs : Fs) (p : Path) (b : Bytes) : IoResult × Fs :=
  match fs.writeOracle p b with
  | .err msg => (.err msg, fs)
  | .ok =>
      let fs' : Fs :=
        { fs with
          slots    := fs.setSlot p (.readable b)
          writeLog := fs.writeLog ++ [{ path := p, bytes := b }] }
      (.ok, fs')

/-- Verifies readback integrity of backup path `bkp` against `expected` bytes.
    Returns `false` if `readbackCorrupt` marks `bkp` or if on-disk bytes differ. -/
def Fs.verifyBackupReadback (fs : Fs) (bkp : Path) (expected : Bytes) : Bool :=
  if fs.readbackCorrupt == some bkp then
    false
  else
    fs.slots bkp == .readable expected

/-- Result of attempting to write and readback-verify a backup file. -/
inductive BackupOutcome where
  | ok  : Path → Fs → BackupOutcome
  | err : String → Fs → BackupOutcome

/-- Extracts the resulting filesystem state from a `BackupOutcome`. -/
def BackupOutcome.fs : BackupOutcome → Fs
  | .ok _ fs => fs
  | .err _ fs => fs

/-- Writes `orig` to `bkp` and verifies readback before certifying backup success. -/
def writeAndVerifyBackup (fs : Fs) (bkp : Path) (orig : Bytes) : BackupOutcome :=
  match fs.write bkp orig with
  | (.err e, fs1) => .err ("backup write failed: " ++ e) fs1
  | (.ok, fs1) =>
      if fs1.verifyBackupReadback bkp orig then
        .ok bkp fs1
      else
        .err "backup readback verification failed" fs1

/-- Ensures revision backup `revBkp` holds exact `orig` bytes, rejecting stale or
    unreadable collisions at `revBkp`. -/
def ensureRevBackup (fs : Fs) (revBkp : Path) (orig : Bytes) : BackupOutcome :=
  match fs.read revBkp with
  | .absent => writeAndVerifyBackup fs revBkp orig
  | .readable prev =>
      if prev == orig then
        .ok revBkp fs
      else
        .err "stale revision backup content mismatch" fs
  | .unreadable e =>
      .err ("revision backup unreadable: " ++ e) fs

/-- Ensures a verified backup of `orig` exists before modifying `cfgPath`.
    Never trusts a stale or unreadable primary `.bak`; allocates a revision-tagged
    `.bak.<revTag>` backup instead. -/
def ensureBackup (fs : Fs) (cfgPath : Path) (orig : Bytes) (revTag : String) : BackupOutcome :=
  if orig.isEmpty then
    .ok "" fs
  else
    let bkp := backupPath cfgPath
    match fs.read bkp with
    | .absent => writeAndVerifyBackup fs bkp orig
    | .readable prev =>
        if prev == orig then
          .ok bkp fs
        else
          ensureRevBackup fs (revBackupPath cfgPath revTag) orig
    | .unreadable _ =>
        ensureRevBackup fs (revBackupPath cfgPath revTag) orig

/-- Result of parsing and transforming an existing JSON or TOML configuration. -/
inductive ParseTransformResult where
  | ok        : (newBytes : Bytes) → (changed : Bool) → ParseTransformResult
  | malformed : (reason : String) → ParseTransformResult
  deriving DecidableEq, Repr

/-- Policy governing how the installer handles syntactically malformed existing configs. -/
inductive CorruptPolicy where
  | abortFailClosed : CorruptPolicy
  | quarantineBackupAndReset : (freshBytes : Bytes) → CorruptPolicy
  deriving DecidableEq, Repr

/-- Terminal status returned by `installConfig`. -/
inductive InstallStatus where
  | installed           : (backupPath : Path) → InstallStatus
  | quarantinedAndReset : (backupPath : Path) → InstallStatus
  | createdFresh        : InstallStatus
  | upToDate            : InstallStatus
  | dryRun              : InstallStatus
  | abortedReadError    : (reason : String) → InstallStatus
  | abortedMalformed    : (reason : String) → InstallStatus
  | abortedBackupError  : (reason : String) → InstallStatus
  | abortedWriteError   : (backupPath : Path) → (reason : String) → InstallStatus
  deriving DecidableEq, Repr

/-- Combined result of running `installConfig`: terminal status and resulting filesystem. -/
structure InstallResult where
  status : InstallStatus
  fs     : Fs

/-- Core MCP config installer state-machine step. -/
def installConfig
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (policy : CorruptPolicy)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (dryRun : Bool)
    (fs : Fs) : InstallResult :=
  match fs.read cfgPath with
  | .unreadable e =>
      { status := .abortedReadError e, fs := fs }
  | .absent =>
      if dryRun then
        { status := .dryRun, fs := fs }
      else
        match fs.write cfgPath freshForAbsent with
        | (.ok, fs1) => { status := .createdFresh, fs := fs1 }
        | (.err werr, fs1) => { status := .abortedWriteError "" werr, fs := fs1 }
  | .readable orig =>
      match transform fmt orig with
      | .malformed reason =>
          match policy with
          | .abortFailClosed =>
              { status := .abortedMalformed reason, fs := fs }
          | .quarantineBackupAndReset freshBytes =>
              if dryRun then
                { status := .dryRun, fs := fs }
              else
                match ensureBackup fs cfgPath orig revTag with
                | .err berr fs1 =>
                    { status := .abortedBackupError berr, fs := fs1 }
                | .ok bkp fs1 =>
                    match fs1.write cfgPath freshBytes with
                    | (.ok, fs2) => { status := .quarantinedAndReset bkp, fs := fs2 }
                    | (.err werr, fs2) => { status := .abortedWriteError bkp werr, fs := fs2 }
      | .ok newBytes changed =>
          if !changed then
            { status := .upToDate, fs := fs }
          else if dryRun then
            { status := .dryRun, fs := fs }
          else
            match ensureBackup fs cfgPath orig revTag with
            | .err berr fs1 =>
                { status := .abortedBackupError berr, fs := fs1 }
            | .ok bkp fs1 =>
                match fs1.write cfgPath newBytes with
                | (.ok, fs2) => { status := .installed bkp, fs := fs2 }
                | (.err werr, fs2) => { status := .abortedWriteError bkp werr, fs := fs2 }

/-! ## Part 1B: Concrete Byte-Level JSON & TOML Structural Validators -/

/-- ASCII whitespace predicate on a single byte. -/
def isAsciiWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

/-- Strips leading ASCII whitespace bytes. -/
def trimLeftBytes : Bytes → Bytes
  | [] => []
  | b :: rest => if isAsciiWs b then trimLeftBytes rest else b :: rest

/-- Strips leading and trailing ASCII whitespace bytes. -/
def trimBytes (bs : Bytes) : Bytes :=
  (trimLeftBytes (trimLeftBytes bs).reverse).reverse

/-- Checks whether a byte sequence contains an embedded NUL byte (`0x00`). -/
def hasNulByte : Bytes → Bool
  | [] => false
  | b :: rest => (b == 0) || hasNulByte rest

/-- Balanced brace and string-quote scan for JSON object payloads. -/
def scanJsonBraces (bs : Bytes) (depth : Nat) (inStr : Bool) (esc : Bool) : Bool :=
  match bs with
  | [] => (!inStr) && (depth == 0)
  | b :: rest =>
      if inStr then
        if esc then
          scanJsonBraces rest depth true false
        else if b == 92 then -- '\\'
          scanJsonBraces rest depth true true
        else if b == 34 then -- '"'
          scanJsonBraces rest depth false false
        else
          scanJsonBraces rest depth true false
      else
        if b == 34 then -- '"'
          scanJsonBraces rest depth true false
        else if b == 123 then -- '{'
          scanJsonBraces rest (depth + 1) false false
        else if b == 125 then -- '}'
          match depth with
          | 0 => false
          | d + 1 => scanJsonBraces rest d false false
        else
          scanJsonBraces rest depth false false

/-- Concrete byte-level JSON object structural validator: rejects NUL bytes,
    non-object roots (e.g., arrays or scalars), unclosed strings, and unbalanced braces. -/
def validateJsonBytes (bs : Bytes) : Bool :=
  if hasNulByte bs then
    false
  else
    let tr := trimBytes bs
    match tr, tr.reverse with
    | 123 :: _, 125 :: _ => scanJsonBraces tr 0 false false
    | _, _ => false

/-- Splits a byte sequence on ASCII LF (`0x0A`). -/
def splitLinesBytesAux (acc : Bytes) : Bytes → List Bytes
  | [] => [acc.reverse]
  | b :: rest =>
      if b == 10 then
        acc.reverse :: splitLinesBytesAux [] rest
      else
        splitLinesBytesAux (b :: acc) rest

/-- Splits a byte sequence into lines separated by LF (`0x0A`). -/
def splitLinesBytes (bs : Bytes) : List Bytes :=
  splitLinesBytesAux [] bs

/-- Checks whether a byte list contains a target byte `target`. -/
def bytesContains (target : UInt8) : Bytes → Bool
  | [] => false
  | b :: rest => (b == target) || bytesContains target rest

/-- Checks whether a single trimmed TOML line is structurally well-formed:
    blank, `#` comment, balanced `[...]` table header, or `key = value` assignment. -/
def validateTomlLine (line : Bytes) : Bool :=
  let tr := trimBytes line
  match tr with
  | [] => true
  | 35 :: _ => true -- '#' comment
  | 91 :: _ => -- '[' table header must close with ']'
      match tr.reverse with
      | 93 :: _ => tr.length ≥ 3
      | _ => false
  | _ => bytesContains 61 tr -- '=' assignment

/-- Concrete byte-level TOML structural validator: rejects NUL bytes and any line
    that is neither blank, comment, closed `[...]` header, nor `key = value`. -/
def validateTomlBytes (bs : Bytes) : Bool :=
  if hasNulByte bs then
    false
  else
    (splitLinesBytes bs).all validateTomlLine

/-- Format-dispatched concrete structural validator for JSON and TOML configs. -/
def validateConfigBytes (fmt : ConfigFormat) (bs : Bytes) : Bool :=
  match fmt with
  | .json => validateJsonBytes bs
  | .toml => validateTomlBytes bs

/-- Converts an ASCII `String` into raw `Bytes` (`List UInt8`) for concrete witnesses. -/
def strToBytes (s : String) : Bytes :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Concrete format-aware transformer backed by `validateConfigBytes`. -/
def concreteTransform (patchedBytes : Bytes) (fmt : ConfigFormat) (orig : Bytes) :
    ParseTransformResult :=
  if validateConfigBytes fmt orig then
    if orig == patchedBytes then
      .ok orig false
    else
      .ok patchedBytes true
  else
    match fmt with
    | .json => .malformed "malformed JSON config"
    | .toml => .malformed "malformed TOML config"

/-! ## Part 2: Core Preservation Predicate & Positive Soundness Theorems -/

/-- Master safety predicate: original bytes `orig` remain readable either in place
    at `cfgPath` OR in a strictly distinct backup file `bkp ≠ cfgPath`. -/
def OrigBytesPreserved (fs : Fs) (cfgPath : Path) (orig : Bytes) : Prop :=
  fs.slots cfgPath = .readable orig ∨
  ∃ bkp : Path, bkp ≠ cfgPath ∧ fs.slots bkp = .readable orig

/-- Helper: `String.length` strictly increases when appending a non-empty suffix. -/
private theorem string_append_ne_self (s suf : String) (h : suf.length ≠ 0) :
    s ++ suf ≠ s := by
  intro heq
  have hlen : (s ++ suf).length = s.length := congrArg String.length heq
  rw [String.length_append] at hlen
  omega

/-- Theorem 1a: Primary `.bak` path is strictly distinct from `cfgPath`. -/
theorem backupPath_ne_self (cfgPath : Path) : backupPath cfgPath ≠ cfgPath := by
  unfold backupPath
  exact string_append_ne_self cfgPath ".bak" (by decide)

/-- Theorem 1b: Revision `.bak.<tag>` path is strictly distinct from `cfgPath`. -/
theorem revBackupPath_ne_self (cfgPath : Path) (revTag : String) :
    revBackupPath cfgPath revTag ≠ cfgPath := by
  unfold revBackupPath
  rw [String.append_assoc]
  apply string_append_ne_self
  rw [String.length_append]
  have h5 : (".bak.").length = 5 := by decide
  omega

/-- Theorem 1c: Primary `.bak` path is strictly distinct from revision `.bak.<tag>`. -/
theorem backupPath_ne_revBackupPath (cfgPath : Path) (revTag : String) :
    backupPath cfgPath ≠ revBackupPath cfgPath revTag := by
  intro heq
  have hlen : (backupPath cfgPath).length = (revBackupPath cfgPath revTag).length :=
    congrArg String.length heq
  unfold backupPath revBackupPath at hlen
  rw [String.length_append, String.length_append, String.length_append] at hlen
  have h4 : (".bak").length = 4 := by decide
  have h5 : (".bak.").length = 5 := by decide
  omega

/-- Helper: `setSlot` at `p` returns the new slot at `p`. -/
private theorem setSlot_self (fs : Fs) (p : Path) (slot : FsSlot) :
    fs.setSlot p slot p = slot := by
  unfold Fs.setSlot
  simp

/-- Helper: `setSlot` at `p` leaves any `q ≠ p` unchanged. -/
private theorem setSlot_other (fs : Fs) (p q : Path) (slot : FsSlot) (hne : q ≠ p) :
    fs.setSlot p slot q = fs.slots q := by
  unfold Fs.setSlot
  have hbeq : (q == p) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Helper: `writeAndVerifyBackup` never modifies any path other than `bkp`. -/
private theorem writeAndVerifyBackup_preserves_other
    (fs : Fs) (bkp q : Path) (orig : Bytes) (hne : q ≠ bkp) :
    (writeAndVerifyBackup fs bkp orig).fs.slots q = fs.slots q := by
  unfold writeAndVerifyBackup Fs.write
  cases fs.writeOracle bkp orig with
  | err e => rfl
  | ok =>
      dsimp only []
      split
      · exact setSlot_other fs bkp q (.readable orig) hne
      · exact setSlot_other fs bkp q (.readable orig) hne

/-- Helper: Whenever `writeAndVerifyBackup` succeeds at `bkp`, `fs1.slots bkp = .readable orig`. -/
private theorem writeAndVerifyBackup_ok_holds_orig
    (fs : Fs) (bkp pOut : Path) (orig : Bytes) (fs1 : Fs)
    (hok : writeAndVerifyBackup fs bkp orig = .ok pOut fs1) :
    pOut = bkp ∧ fs1.slots bkp = .readable orig := by
  unfold writeAndVerifyBackup Fs.write at hok
  cases h : fs.writeOracle bkp orig with
  | err e => simp [h] at hok
  | ok =>
      simp only [h] at hok
      split at hok
      · cases hok
        exact ⟨rfl, setSlot_self fs bkp (.readable orig)⟩
      · cases hok

/-- Helper: `ensureRevBackup` never modifies any path other than `revBkp`. -/
private theorem ensureRevBackup_preserves_other
    (fs : Fs) (revBkp q : Path) (orig : Bytes) (hne : q ≠ revBkp) :
    (ensureRevBackup fs revBkp orig).fs.slots q = fs.slots q := by
  unfold ensureRevBackup Fs.read
  cases fs.slots revBkp with
  | absent =>
      exact writeAndVerifyBackup_preserves_other fs revBkp q orig hne
  | readable prev =>
      dsimp only []
      split <;> rfl
  | unreadable _ =>
      rfl

/-- Helper: Whenever `ensureRevBackup` succeeds, the returned path is `revBkp` and
    holds `.readable orig`. -/
private theorem ensureRevBackup_ok_holds_orig
    (fs : Fs) (revBkp pOut : Path) (orig : Bytes) (fs1 : Fs)
    (hok : ensureRevBackup fs revBkp orig = .ok pOut fs1) :
    pOut = revBkp ∧ fs1.slots revBkp = .readable orig := by
  unfold ensureRevBackup Fs.read at hok
  cases h : fs.slots revBkp with
  | absent =>
      simp only [h] at hok
      exact writeAndVerifyBackup_ok_holds_orig fs revBkp pOut orig fs1 hok
  | readable prev =>
      simp only [h] at hok
      by_cases heq : (prev == orig) = true
      · simp only [heq, ↓reduceIte] at hok
        cases hok
        have hpeq : prev = orig := eq_of_beq heq
        subst hpeq
        exact ⟨rfl, h⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hok
        cases hok
  | unreadable _ =>
      simp only [h] at hok
      cases hok

/-- Helper: `ensureBackup` never modifies any path `q` distinct from `backupPath cfgPath`
    and `revBackupPath cfgPath revTag`. -/
private theorem ensureBackup_preserves_other
    (fs : Fs) (cfgPath q : Path) (orig : Bytes) (revTag : String)
    (hneBak : q ≠ backupPath cfgPath)
    (hneRev : q ≠ revBackupPath cfgPath revTag) :
    (ensureBackup fs cfgPath orig revTag).fs.slots q = fs.slots q := by
  unfold ensureBackup Fs.read
  by_cases hemp : orig.isEmpty = true
  · simp [hemp, BackupOutcome.fs]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    cases fs.slots (backupPath cfgPath) with
    | absent =>
        exact writeAndVerifyBackup_preserves_other fs (backupPath cfgPath) q orig hneBak
    | readable prev =>
        dsimp only []
        split
        · rfl
        · exact ensureRevBackup_preserves_other fs (revBackupPath cfgPath revTag) q orig hneRev
    | unreadable _ =>
        exact ensureRevBackup_preserves_other fs (revBackupPath cfgPath revTag) q orig hneRev

/-- Theorem 2: `ensureBackup` NEVER modifies `cfgPath` itself (whether it succeeds or fails). -/
theorem ensureBackup_preserves_cfgPath
    (fs : Fs) (cfgPath : Path) (orig : Bytes) (revTag : String) :
    (ensureBackup fs cfgPath orig revTag).fs.slots cfgPath = fs.slots cfgPath :=
  ensureBackup_preserves_other fs cfgPath cfgPath orig revTag
    (backupPath_ne_self cfgPath).symm
    (revBackupPath_ne_self cfgPath revTag).symm

/-- Theorem 3: Whenever `ensureBackup` succeeds on non-empty `orig`, the returned backup
    path `bkp` is strictly distinct from `cfgPath` and holds `.readable orig`. -/
theorem ensureBackup_ok_holds_orig
    (fs : Fs) (cfgPath : Path) (orig : Bytes) (revTag : String) (bkp : Path) (fs1 : Fs)
    (hne : orig ≠ [])
    (hok : ensureBackup fs cfgPath orig revTag = .ok bkp fs1) :
    bkp ≠ cfgPath ∧ fs1.slots bkp = .readable orig := by
  have hemp : orig.isEmpty = false := by
    cases orig with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => rfl
  unfold ensureBackup Fs.read at hok
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hok
  cases h : fs.slots (backupPath cfgPath) with
  | absent =>
      simp only [h] at hok
      have ⟨hp, hs⟩ := writeAndVerifyBackup_ok_holds_orig fs (backupPath cfgPath) bkp orig fs1 hok
      subst hp
      exact ⟨backupPath_ne_self cfgPath, hs⟩
  | readable prev =>
      simp only [h] at hok
      by_cases heq : (prev == orig) = true
      · simp only [heq, ↓reduceIte] at hok
        cases hok
        have hpeq : prev = orig := eq_of_beq heq
        subst hpeq
        exact ⟨backupPath_ne_self cfgPath, h⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hok
        have ⟨hp, hs⟩ :=
          ensureRevBackup_ok_holds_orig fs (revBackupPath cfgPath revTag) bkp orig fs1 hok
        subst hp
        exact ⟨revBackupPath_ne_self cfgPath revTag, hs⟩
  | unreadable _ =>
      simp only [h] at hok
      have ⟨hp, hs⟩ :=
        ensureRevBackup_ok_holds_orig fs (revBackupPath cfgPath revTag) bkp orig fs1 hok
      subst hp
      exact ⟨revBackupPath_ne_self cfgPath revTag, hs⟩

/-- Helper: `Fs.write` to `cfgPath` preserves any strictly distinct path `q`. -/
private theorem fs_write_preserves_distinct_slot
    (fs : Fs) (cfgPath q : Path) (newBytes : Bytes) (hne : q ≠ cfgPath) :
    (fs.write cfgPath newBytes).2.slots q = fs.slots q := by
  unfold Fs.write
  cases fs.writeOracle cfgPath newBytes with
  | err _ => rfl
  | ok => exact setSlot_other fs cfgPath q (.readable newBytes) hne

/-- Theorem 4 (Master Soundness Theorem):
    Whenever `cfgPath` holds non-empty readable bytes `orig`, `installConfig` ALWAYS
    preserves `orig` — either untouched in place at `cfgPath` or in a strictly distinct
    verified `.bak` / `.bak.<revTag>` file — across ALL formats (`json`/`toml`), ALL
    transformers, ALL corrupt policies, ALL `dryRun` settings, and ALL I/O fault oracles. -/
theorem installConfig_preserves_orig_bytes
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (policy : CorruptPolicy)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (dryRun : Bool)
    (fs : Fs)
    (orig : Bytes)
    (hread : fs.slots cfgPath = .readable orig)
    (hne : orig ≠ []) :
    OrigBytesPreserved
      (installConfig transform freshForAbsent policy fmt cfgPath revTag dryRun fs).fs
      cfgPath orig := by
  unfold installConfig Fs.read
  simp only [hread]
  cases htr : transform fmt orig with
  | malformed reason =>
      cases policy with
      | abortFailClosed =>
          exact Or.inl hread
      | quarantineBackupAndReset freshBytes =>
          cases dryRun with
          | true =>
              exact Or.inl hread
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hpres := ensureBackup_preserves_cfgPath fs cfgPath orig revTag
              cases hbkp : ensureBackup fs cfgPath orig revTag with
              | err berr fs1 =>
                  simp only [hbkp, BackupOutcome.fs] at hpres ⊢
                  exact Or.inl (hpres.trans hread)
              | ok bkp fs1 =>
                  have ⟨hbne, hbslot⟩ :=
                    ensureBackup_ok_holds_orig fs cfgPath orig revTag bkp fs1 hne hbkp
                  have hkeep := fs_write_preserves_distinct_slot fs1 cfgPath bkp freshBytes hbne
                  dsimp only []
                  cases hwr : fs1.write cfgPath freshBytes with
                  | mk ioRes fs2 =>
                      have hfs2 : fs2 = (fs1.write cfgPath freshBytes).2 := by rw [hwr]
                      cases ioRes with
                      | ok =>
                          refine Or.inr ⟨bkp, hbne, ?_⟩
                          dsimp only []
                          rw [hfs2, hkeep, hbslot]
                      | err werr =>
                          refine Or.inr ⟨bkp, hbne, ?_⟩
                          dsimp only []
                          rw [hfs2, hkeep, hbslot]
  | ok newBytes changed =>
      cases changed with
      | false =>
          exact Or.inl hread
      | true =>
          cases dryRun with
          | true =>
              exact Or.inl hread
          | false =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hpres := ensureBackup_preserves_cfgPath fs cfgPath orig revTag
              cases hbkp : ensureBackup fs cfgPath orig revTag with
              | err berr fs1 =>
                  simp only [hbkp, BackupOutcome.fs] at hpres ⊢
                  exact Or.inl (hpres.trans hread)
              | ok bkp fs1 =>
                  have ⟨hbne, hbslot⟩ :=
                    ensureBackup_ok_holds_orig fs cfgPath orig revTag bkp fs1 hne hbkp
                  have hkeep := fs_write_preserves_distinct_slot fs1 cfgPath bkp newBytes hbne
                  dsimp only []
                  cases hwr : fs1.write cfgPath newBytes with
                  | mk ioRes fs2 =>
                      have hfs2 : fs2 = (fs1.write cfgPath newBytes).2 := by rw [hwr]
                      cases ioRes with
                      | ok =>
                          refine Or.inr ⟨bkp, hbne, ?_⟩
                          dsimp only []
                          rw [hfs2, hkeep, hbslot]
                      | err werr =>
                          refine Or.inr ⟨bkp, hbne, ?_⟩
                          dsimp only []
                          rw [hfs2, hkeep, hbslot]

/-- Theorem 5 (Unreadable Config Fail-Closed Guarantee):
    Whenever `cfgPath` is unreadable (e.g., `EACCES` or `EIO`), `installConfig` ALWAYS
    aborts with `.abortedReadError e`, emits ZERO writes (`res.fs = fs`), and preserves
    the unreadable slot untouched. -/
theorem installConfig_unreadable_fail_closed
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (policy : CorruptPolicy)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (dryRun : Bool)
    (fs : Fs)
    (e : String)
    (hunread : fs.slots cfgPath = .unreadable e) :
    let res := installConfig transform freshForAbsent policy fmt cfgPath revTag dryRun fs
    res.status = .abortedReadError e ∧ res.fs = fs := by
  unfold installConfig Fs.read
  simp [hunread]

/-- Theorem 6 (Malformed Config Fail-Closed Zero-Write Guarantee):
    Under `.abortFailClosed`, whenever `cfgPath` contains malformed JSON or TOML bytes,
    `installConfig` aborts with `.abortedMalformed reason`, performs ZERO writes
    (`res.fs = fs`), and leaves the original bytes untouched in place. -/
theorem installConfig_malformed_abort_zero_writes
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (dryRun : Bool)
    (fs : Fs)
    (orig : Bytes)
    (reason : String)
    (hread : fs.slots cfgPath = .readable orig)
    (hmal : transform fmt orig = .malformed reason) :
    let res :=
      installConfig transform freshForAbsent .abortFailClosed fmt cfgPath revTag dryRun fs
    res.status = .abortedMalformed reason ∧
    res.fs = fs ∧
    res.fs.slots cfgPath = .readable orig := by
  unfold installConfig Fs.read
  simp [hread, hmal]

/-- Theorem 7 (Malformed Config Quarantine `.bak` Guarantee):
    Under `.quarantineBackupAndReset freshBytes` with `dryRun = false`, whenever `cfgPath`
    contains non-empty malformed JSON/TOML bytes, EITHER `installConfig` fails closed
    with `cfgPath` untouched (`res.fs.slots cfgPath = .readable orig`), OR it transitions
    with a strictly distinct verified backup path `bkp ≠ cfgPath` holding exact `orig`. -/
theorem installConfig_malformed_quarantine_preserves_bak
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent freshBytes : Bytes)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (fs : Fs)
    (orig : Bytes)
    (reason : String)
    (hread : fs.slots cfgPath = .readable orig)
    (hne : orig ≠ [])
    (hmal : transform fmt orig = .malformed reason) :
    let res :=
      installConfig transform freshForAbsent (.quarantineBackupAndReset freshBytes)
        fmt cfgPath revTag false fs
    (∃ berr, res.status = .abortedBackupError berr ∧ res.fs.slots cfgPath = .readable orig) ∨
    (∃ bkp, bkp ≠ cfgPath ∧ res.fs.slots bkp = .readable orig ∧
      (res.status = .quarantinedAndReset bkp ∨
       ∃ werr, res.status = .abortedWriteError bkp werr)) := by
  unfold installConfig Fs.read
  simp only [hread, hmal, Bool.false_eq_true, ↓reduceIte]
  have hpres := ensureBackup_preserves_cfgPath fs cfgPath orig revTag
  cases hbkp : ensureBackup fs cfgPath orig revTag with
  | err berr fs1 =>
      simp only [hbkp, BackupOutcome.fs] at hpres ⊢
      exact Or.inl ⟨berr, rfl, hpres.trans hread⟩
  | ok bkp fs1 =>
      have ⟨hbne, hbslot⟩ := ensureBackup_ok_holds_orig fs cfgPath orig revTag bkp fs1 hne hbkp
      have hkeep := fs_write_preserves_distinct_slot fs1 cfgPath bkp freshBytes hbne
      dsimp only []
      cases hwr : fs1.write cfgPath freshBytes with
      | mk ioRes fs2 =>
          have hfs2 : fs2 = (fs1.write cfgPath freshBytes).2 := by rw [hwr]
          cases ioRes with
          | ok =>
              refine Or.inr ⟨bkp, hbne, ?_, Or.inl rfl⟩
              dsimp only []
              rw [hfs2, hkeep, hbslot]
          | err werr =>
              refine Or.inr ⟨bkp, hbne, ?_, Or.inr ⟨werr, rfl⟩⟩
              dsimp only []
              rw [hfs2, hkeep, hbslot]

/-- Theorem 8 (Dry-Run Zero-Write Guarantee):
    When `dryRun = true`, `installConfig` NEVER modifies the filesystem or emits any
    write event (`res.fs = fs`), regardless of slot state, format, or policy. -/
theorem installConfig_dryRun_zero_writes
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (policy : CorruptPolicy)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (fs : Fs) :
    (installConfig transform freshForAbsent policy fmt cfgPath revTag true fs).fs = fs := by
  unfold installConfig Fs.read
  cases hslot : fs.slots cfgPath with
  | unreadable _ => simp
  | absent => simp
  | readable orig =>
      simp only []
      cases htr : transform fmt orig with
      | malformed _ =>
          cases policy <;> simp
      | ok _ changed =>
          cases changed <;> simp

/-- Theorem 9 (Up-To-Date Zero-Write Guarantee):
    When `transform` reports `changed = false`, `installConfig` returns `.upToDate`
    with ZERO filesystem mutations (`res.fs = fs`). -/
theorem installConfig_upToDate_zero_writes
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (policy : CorruptPolicy)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (dryRun : Bool)
    (fs : Fs)
    (orig newBytes : Bytes)
    (hread : fs.slots cfgPath = .readable orig)
    (htr : transform fmt orig = .ok newBytes false) :
    let res := installConfig transform freshForAbsent policy fmt cfgPath revTag dryRun fs
    res.status = .upToDate ∧ res.fs = fs := by
  unfold installConfig Fs.read
  simp [hread, htr]

/-- Theorem 10 (Stale `.bak` Non-Trust and Non-Clobbering):
    If `backupPath cfgPath` already exists with stale bytes `stale ≠ orig`,
    `ensureBackup` NEVER returns `backupPath cfgPath`, NEVER overwrites the stale
    backup at `backupPath cfgPath`, and instead routes to `revBackupPath cfgPath revTag`. -/
theorem ensureBackup_rejects_stale_bak
    (fs : Fs) (cfgPath : Path) (orig stale : Bytes) (revTag : String)
    (hneOrig : orig ≠ [])
    (hstale : fs.slots (backupPath cfgPath) = .readable stale)
    (hdiff : stale ≠ orig) :
    match ensureBackup fs cfgPath orig revTag with
    | .ok bkp fs1 =>
        bkp = revBackupPath cfgPath revTag ∧
        bkp ≠ backupPath cfgPath ∧
        fs1.slots (backupPath cfgPath) = .readable stale ∧
        fs1.slots bkp = .readable orig
    | .err _ fs1 =>
        fs1.slots (backupPath cfgPath) = .readable stale := by
  have hemp : orig.isEmpty = false := by
    cases orig with
    | nil => exact False.elim (hneOrig rfl)
    | cons _ _ => rfl
  have hbeq : (stale == orig) = false := beq_false_of_ne hdiff
  unfold ensureBackup Fs.read
  simp only [hemp, hstale, hbeq, Bool.false_eq_true, ↓reduceIte]
  have hnePath : backupPath cfgPath ≠ revBackupPath cfgPath revTag :=
    backupPath_ne_revBackupPath cfgPath revTag
  have hpres := ensureRevBackup_preserves_other fs (revBackupPath cfgPath revTag)
    (backupPath cfgPath) orig hnePath
  cases hrev : ensureRevBackup fs (revBackupPath cfgPath revTag) orig with
  | err e fs1 =>
      simp only [hrev, BackupOutcome.fs] at hpres
      exact hpres.trans hstale
  | ok bkp fs1 =>
      simp only [hrev, BackupOutcome.fs] at hpres
      have ⟨hp, hs⟩ :=
        ensureRevBackup_ok_holds_orig fs (revBackupPath cfgPath revTag) bkp orig fs1 hrev
      subst hp
      exact ⟨rfl, hnePath.symm, hpres.trans hstale, hs⟩

/-- Theorem 11 (Corrupt Readback Fail-Closed Abort):
    If `backupPath cfgPath` is initially absent and `fs.readbackCorrupt = some (backupPath cfgPath)`,
    then `installConfig` on any non-empty readable config that would modify `cfgPath`
    aborts with `.abortedBackupError` and leaves `cfgPath` untouched. -/
theorem installConfig_corrupt_readback_fails_closed
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (fs : Fs)
    (orig newBytes : Bytes)
    (hread : fs.slots cfgPath = .readable orig)
    (hne : orig ≠ [])
    (habs : fs.slots (backupPath cfgPath) = .absent)
    (hcor : fs.readbackCorrupt = some (backupPath cfgPath))
    (htr : transform fmt orig = .ok newBytes true) :
    let res :=
      installConfig transform freshForAbsent .abortFailClosed fmt cfgPath revTag false fs
    (∃ berr, res.status = .abortedBackupError berr) ∧
    res.fs.slots cfgPath = .readable orig := by
  have hemp : orig.isEmpty = false := by
    cases orig with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => rfl
  unfold installConfig Fs.read
  simp only [hread, htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold ensureBackup Fs.read writeAndVerifyBackup Fs.write Fs.verifyBackupReadback
  simp only [hemp, habs, Bool.false_eq_true, ↓reduceIte]
  cases fs.writeOracle (backupPath cfgPath) orig with
  | err e =>
      exact ⟨⟨"backup write failed: " ++ e, rfl⟩, hread⟩
  | ok =>
      simp only [hcor, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      refine ⟨⟨"backup readback verification failed", rfl⟩, ?_⟩
      rw [setSlot_other fs (backupPath cfgPath) cfgPath (.readable orig)
        (backupPath_ne_self cfgPath).symm]
      exact hread

/-- Theorem 12 (Config Write Failure Double Preservation):
    When backup succeeds at `bkp` and the subsequent write to `cfgPath` fails with `werr`,
    `installConfig` returns `.abortedWriteError bkp werr` AND preserves `orig` at BOTH
    `cfgPath` and `bkp`. -/
theorem installConfig_cfg_write_failure_safe
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (fs fs1 : Fs)
    (orig newBytes : Bytes)
    (bkp : Path)
    (werr : String)
    (hread : fs.slots cfgPath = .readable orig)
    (hne : orig ≠ [])
    (htr : transform fmt orig = .ok newBytes true)
    (hbkp : ensureBackup fs cfgPath orig revTag = .ok bkp fs1)
    (hfail : fs1.writeOracle cfgPath newBytes = .err werr) :
    let res :=
      installConfig transform freshForAbsent .abortFailClosed fmt cfgPath revTag false fs
    res.status = .abortedWriteError bkp werr ∧
    res.fs.slots cfgPath = .readable orig ∧
    res.fs.slots bkp = .readable orig := by
  have hpres := ensureBackup_preserves_cfgPath fs cfgPath orig revTag
  simp only [hbkp, BackupOutcome.fs] at hpres
  have ⟨_, hbslot⟩ := ensureBackup_ok_holds_orig fs cfgPath orig revTag bkp fs1 hne hbkp
  unfold installConfig Fs.read
  simp only [hread, htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbkp]
  unfold Fs.write
  simp only [hfail]
  exact ⟨trivial, hpres.trans hread, hbslot⟩

/-- Theorem 13 (Strict Backup-Before-Overwrite Ordering):
    Whenever `installConfig` commits an `.installed bkp` write on non-empty existing `orig`,
    `ensureBackup` succeeded with `bkp ≠ cfgPath` holding exact `orig` BEFORE `cfgPath`
    was touched, and the final `writeLog` appends the config write event strictly after
    `fs1.writeLog`. -/
theorem installConfig_backup_precedes_config_write
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (fmt : ConfigFormat)
    (cfgPath : Path)
    (revTag : String)
    (fs : Fs)
    (orig newBytes : Bytes)
    (bkp : Path)
    (hread : fs.slots cfgPath = .readable orig)
    (hne : orig ≠ [])
    (htr : transform fmt orig = .ok newBytes true)
    (hinst : (installConfig transform freshForAbsent .abortFailClosed
                fmt cfgPath revTag false fs).status = .installed bkp) :
    ∃ fs1 : Fs,
      ensureBackup fs cfgPath orig revTag = .ok bkp fs1 ∧
      bkp ≠ cfgPath ∧
      fs1.slots bkp = .readable orig ∧
      fs1.slots cfgPath = .readable orig ∧
      (installConfig transform freshForAbsent .abortFailClosed
        fmt cfgPath revTag false fs).fs.writeLog =
        fs1.writeLog ++ [{ path := cfgPath, bytes := newBytes }] := by
  have hpres := ensureBackup_preserves_cfgPath fs cfgPath orig revTag
  unfold installConfig Fs.read at hinst ⊢
  simp only [hread, htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hinst ⊢
  cases hbkp : ensureBackup fs cfgPath orig revTag with
  | err berr fs1 =>
      simp only [hbkp] at hinst
      cases hinst
  | ok bkp' fs1 =>
      simp only [hbkp, BackupOutcome.fs] at hinst hpres
      have ⟨hbne, hbslot⟩ :=
        ensureBackup_ok_holds_orig fs cfgPath orig revTag bkp' fs1 hne hbkp
      unfold Fs.write at hinst
      cases hor : fs1.writeOracle cfgPath newBytes with
      | err werr =>
          simp only [hor] at hinst
          cases hinst
      | ok =>
          simp only [hor] at hinst
          cases hinst
          refine ⟨fs1, rfl, hbne, hbslot, hpres.trans hread, ?_⟩
          simp only [Fs.write, hor]

/-- Theorem 14 (Unrelated Path Frame Preservation):
    `installConfig` NEVER modifies any filesystem path `q` distinct from `cfgPath`,
    `backupPath cfgPath`, and `revBackupPath cfgPath revTag`. -/
theorem installConfig_preserves_unrelated_paths
    (transform : ConfigFormat → Bytes → ParseTransformResult)
    (freshForAbsent : Bytes)
    (policy : CorruptPolicy)
    (fmt : ConfigFormat)
    (cfgPath q : Path)
    (revTag : String)
    (dryRun : Bool)
    (fs : Fs)
    (hneCfg : q ≠ cfgPath)
    (hneBak : q ≠ backupPath cfgPath)
    (hneRev : q ≠ revBackupPath cfgPath revTag) :
    (installConfig transform freshForAbsent policy fmt cfgPath revTag dryRun fs).fs.slots q =
      fs.slots q := by
  unfold installConfig Fs.read
  cases fs.slots cfgPath with
  | unreadable _ => rfl
  | absent =>
      cases dryRun with
      | true => rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h := fs_write_preserves_distinct_slot fs cfgPath q freshForAbsent hneCfg
          cases hwr : fs.write cfgPath freshForAbsent with
          | mk ioRes fs1 =>
              have hfs1 : fs1 = (fs.write cfgPath freshForAbsent).2 := by rw [hwr]
              cases ioRes <;> dsimp only [] <;> rw [hfs1, h]
  | readable orig =>
      dsimp only []
      cases transform fmt orig with
      | malformed _ =>
          dsimp only []
          cases policy with
          | abortFailClosed => rfl
          | quarantineBackupAndReset freshBytes =>
              dsimp only []
              cases dryRun with
              | true => rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hf := ensureBackup_preserves_other fs cfgPath q orig revTag hneBak hneRev
                  cases hbkp : ensureBackup fs cfgPath orig revTag with
                  | err _ fs1 =>
                      simp only [hbkp, BackupOutcome.fs] at hf ⊢
                      exact hf
                  | ok _ fs1 =>
                      simp only [hbkp, BackupOutcome.fs] at hf ⊢
                      have hw := fs_write_preserves_distinct_slot fs1 cfgPath q freshBytes hneCfg
                      cases hwr : fs1.write cfgPath freshBytes with
                      | mk ioRes fs2 =>
                          have hfs2 : fs2 = (fs1.write cfgPath freshBytes).2 := by rw [hwr]
                          cases ioRes <;> dsimp only [] <;> rw [hfs2, hw, hf]
      | ok newBytes changed =>
          dsimp only []
          cases changed with
          | false => rfl
          | true =>
              cases dryRun with
              | true => rfl
              | false =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hf := ensureBackup_preserves_other fs cfgPath q orig revTag hneBak hneRev
                  cases hbkp : ensureBackup fs cfgPath orig revTag with
                  | err _ fs1 =>
                      simp only [hbkp, BackupOutcome.fs] at hf ⊢
                      exact hf
                  | ok _ fs1 =>
                      simp only [hbkp, BackupOutcome.fs] at hf ⊢
                      have hw := fs_write_preserves_distinct_slot fs1 cfgPath q newBytes hneCfg
                      cases hwr : fs1.write cfgPath newBytes with
                      | mk ioRes fs2 =>
                          have hfs2 : fs2 = (fs1.write cfgPath newBytes).2 := by rw [hwr]
                          cases ioRes <;> dsimp only [] <;> rw [hfs2, hw, hf]

/-! ## Part 2B: Concrete JSON & TOML Structural Validation Theorems -/

/-- Theorem 15: Concrete JSON validator accepts well-formed JSON object configs and
    rejects truncated braces, non-object roots, and NUL-corrupted payloads. -/
theorem concrete_json_validation_sound :
    validateConfigBytes .json (strToBytes "{\"mcpServers\":{}}") = true ∧
    validateConfigBytes .json (strToBytes "{\"mcpServers\": {") = false ∧
    validateConfigBytes .json (strToBytes "[1, 2, 3]") = false ∧
    validateConfigBytes .json ([123, 0, 125]) = false := by
  decide

/-- Theorem 16: Concrete TOML validator accepts well-formed TOML configs and rejects
    unclosed table headers, bare garbage lines, and NUL-corrupted payloads. -/
theorem concrete_toml_validation_sound :
    validateConfigBytes .toml (strToBytes "[mcp_servers.zed]\ncommand = \"zed\"\n") = true ∧
    validateConfigBytes .toml (strToBytes "[mcp_servers.zed\ncommand = \"zed\"\n") = false ∧
    validateConfigBytes .toml (strToBytes "<<<corrupt>>>") = false ∧
    validateConfigBytes .toml ([91, 97, 93, 0]) = false := by
  decide

/-- Theorem 17 (End-to-End Concrete Malformed JSON & TOML Fail-Closed Check):
    Running `installConfig` with `concreteTransform` on truncated JSON or unclosed TOML
    under `.abortFailClosed` aborts with `.abortedMalformed`, emits zero writes, and
    preserves exact original bytes in place. -/
theorem concrete_malformed_json_and_toml_abort_sound :
    let jsonCorrupt := strToBytes "{\"mcpServers\": {"
    let tomlCorrupt := strToBytes "[mcp_servers.zed"
    let freshJson := strToBytes "{\"mcpServers\":{\"zed\":{}}}"
    let freshToml := strToBytes "[mcp_servers.zed]\ncommand = \"zed\"\n"
    let fsJson : Fs :=
      { slots := fun p => if p == "/etc/mcp.json" then .readable jsonCorrupt else .absent
        writeLog := []
        writeOracle := fun _ _ => .ok
        readbackCorrupt := none }
    let fsToml : Fs :=
      { slots := fun p => if p == "/etc/mcp.toml" then .readable tomlCorrupt else .absent
        writeLog := []
        writeOracle := fun _ _ => .ok
        readbackCorrupt := none }
    let rJson := installConfig (concreteTransform freshJson) freshJson .abortFailClosed
      .json "/etc/mcp.json" "abc123" false fsJson
    let rToml := installConfig (concreteTransform freshToml) freshToml .abortFailClosed
      .toml "/etc/mcp.toml" "def456" false fsToml
    rJson.status = .abortedMalformed "malformed JSON config" ∧
    rJson.fs.writeLog = [] ∧
    rJson.fs.slots "/etc/mcp.json" = .readable jsonCorrupt ∧
    rToml.status = .abortedMalformed "malformed TOML config" ∧
    rToml.fs.writeLog = [] ∧
    rToml.fs.slots "/etc/mcp.toml" = .readable tomlCorrupt := by
  decide

/-! ## Part 3: Fail-Closed Negative-Control Theorems (Constructive Counterexamples) -/

/-- Buggy Installer 1: Conflates `.unreadable` with `.absent` and overwrites the file. -/
def buggyInstallConflateUnreadable (freshBytes : Bytes) (cfgPath : Path) (fs : Fs) :
    InstallResult :=
  match fs.read cfgPath with
  | .readable _ => { status := .upToDate, fs := fs }
  | _ =>
      match fs.write cfgPath freshBytes with
      | (.ok, fs1) => { status := .createdFresh, fs := fs1 }
      | (.err e, fs1) => { status := .abortedWriteError "" e, fs := fs1 }

/-- Negative Control 1: Omitting the `.unreadable` fail-closed branch overwrites an
    unreadable config with fresh bytes and emits a destructive write, whereas
    `installConfig` aborts with `.abortedReadError` and zero writes. -/
theorem neg_control_conflate_unreadable_with_absent :
    let fresh := strToBytes "{}"
    let cfg := "/cfg/mcp.json"
    let fs0 : Fs :=
      { slots := fun p => if p == cfg then .unreadable "EACCES" else .absent
        writeLog := []
        writeOracle := fun _ _ => .ok
        readbackCorrupt := none }
    let good := installConfig (concreteTransform fresh) fresh .abortFailClosed
      .json cfg "r1" false fs0
    let bad := buggyInstallConflateUnreadable fresh cfg fs0
    good.status = .abortedReadError "EACCES" ∧
    good.fs.writeLog = [] ∧
    good.fs.slots cfg = .unreadable "EACCES" ∧
    bad.status = .createdFresh ∧
    bad.fs.writeLog.length = 1 ∧
    bad.fs.slots cfg = .readable fresh := by
  decide

/-- Buggy Installer 2: Overwrites malformed configs directly without writing `.bak`. -/
def buggyInstallOverwriteMalformedNoBackup (freshBytes : Bytes) (cfgPath : Path) (fs : Fs) :
    InstallResult :=
  match fs.write cfgPath freshBytes with
  | (.ok, fs1) => { status := .installed "", fs := fs1 }
  | (.err e, fs1) => { status := .abortedWriteError "" e, fs := fs1 }

/-- Negative Control 2: Overwriting malformed JSON without a `.bak` permanently loses
    the original bytes (`¬ OrigBytesPreserved`), whereas `installConfig` preserves them
    under BOTH `.abortFailClosed` and `.quarantineBackupAndReset`. -/
theorem neg_control_overwrite_malformed_without_backup :
    let orig := strToBytes "{\"broken\":"
    let fresh := strToBytes "{\"mcpServers\":{}}"
    let cfg := "/cfg/mcp.json"
    let fs0 : Fs :=
      { slots := fun p => if p == cfg then .readable orig else .absent
        writeLog := []
        writeOracle := fun _ _ => .ok
        readbackCorrupt := none }
    let goodAbort := installConfig (concreteTransform fresh) fresh .abortFailClosed
      .json cfg "r2" false fs0
    let goodQuar := installConfig (concreteTransform fresh) fresh
      (.quarantineBackupAndReset fresh) .json cfg "r2" false fs0
    let bad := buggyInstallOverwriteMalformedNoBackup fresh cfg fs0
    OrigBytesPreserved goodAbort.fs cfg orig ∧
    OrigBytesPreserved goodQuar.fs cfg orig ∧
    ¬ OrigBytesPreserved bad.fs cfg orig := by
  refine ⟨?_, ?_, ?_⟩
  · exact installConfig_preserves_orig_bytes _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  · exact installConfig_preserves_orig_bytes _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  · intro hpres
    rcases hpres with hcfg | ⟨bkp, hne, hbkp⟩
    · have : strToBytes "{\"mcpServers\":{}}" = strToBytes "{\"broken\":" := by
        simpa [buggyInstallOverwriteMalformedNoBackup, Fs.write, Fs.setSlot] using hcfg
      exact absurd this (by decide)
    · have hfalse : (bkp == "/cfg/mcp.json") = false := beq_false_of_ne hne
      simp [buggyInstallOverwriteMalformedNoBackup, Fs.write, Fs.setSlot, hfalse] at hbkp
      exact hne hbkp

/-- Buggy Installer 3: Trusts any existing `.bak` file without comparing its bytes to `orig`. -/
def buggyInstallTrustStaleBackup (newBytes : Bytes) (cfgPath : Path) (fs : Fs) :
    InstallResult :=
  let bkp := backupPath cfgPath
  match fs.read bkp with
  | .readable _ =>
      match fs.write cfgPath newBytes with
      | (.ok, fs1) => { status := .installed bkp, fs := fs1 }
      | (.err e, fs1) => { status := .abortedWriteError bkp e, fs := fs1 }
  | _ => { status := .abortedBackupError "no bak", fs := fs }

/-- Negative Control 3: Trusting a stale `.bak` containing old bytes `stale ≠ orig`
    permanently loses the live revision `orig` upon config overwrite
    (`¬ OrigBytesPreserved`), whereas `installConfig` writes `.bak.<revTag>` and
    preserves both `orig` and `stale`. -/
theorem neg_control_trust_stale_backup :
    let orig := strToBytes "{\"v\":2}"
    let stale := strToBytes "{\"v\":1}"
    let fresh := strToBytes "{\"v\":3}"
    let cfg := "/cfg/mcp.json"
    let fs0 : Fs :=
      { slots := fun p =>
          if p == cfg then .readable orig
          else if p == backupPath cfg then .readable stale
          else .absent
        writeLog := []
        writeOracle := fun _ _ => .ok
        readbackCorrupt := none }
    let good := installConfig (concreteTransform fresh) fresh .abortFailClosed
      .json cfg "rev2" false fs0
    let bad := buggyInstallTrustStaleBackup fresh cfg fs0
    good.status = .installed (revBackupPath cfg "rev2") ∧
    good.fs.slots (revBackupPath cfg "rev2") = .readable orig ∧
    good.fs.slots (backupPath cfg) = .readable stale ∧
    ¬ OrigBytesPreserved bad.fs cfg orig := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro hpres
  rcases hpres with hcfg | ⟨bkp, hne, hbkp⟩
  · have : strToBytes "{\"v\":3}" = strToBytes "{\"v\":2}" := by
      simpa [buggyInstallTrustStaleBackup, Fs.read, Fs.write, Fs.setSlot, backupPath] using hcfg
    exact absurd this (by decide)
  · have hfalse : (bkp == "/cfg/mcp.json") = false := beq_false_of_ne hne
    by_cases hbak : bkp = "/cfg/mcp.json.bak"
    · subst hbak
      have : strToBytes "{\"v\":1}" = strToBytes "{\"v\":2}" := by
        simpa [buggyInstallTrustStaleBackup, Fs.read, Fs.write, Fs.setSlot, backupPath] using hbkp
      exact absurd this (by decide)
    · simp [buggyInstallTrustStaleBackup, Fs.read, Fs.write, Fs.setSlot, backupPath,
        hfalse, hne, hbak] at hbkp

/-- Buggy Installer 4: Skips readback verification after writing `.bak`. -/
def buggyInstallSkipReadbackVerify (newBytes : Bytes) (cfgPath : Path) (fs : Fs) :
    InstallResult :=
  match fs.read cfgPath with
  | .readable orig =>
      let bkp := backupPath cfgPath
      match fs.write bkp orig with
      | (.ok, fs1) =>
          match fs1.write cfgPath newBytes with
          | (.ok, fs2) => { status := .installed bkp, fs := fs2 }
          | (.err e, fs2) => { status := .abortedWriteError bkp e, fs := fs2 }
      | (.err e, fs1) => { status := .abortedBackupError e, fs := fs1 }
  | _ => { status := .abortedReadError "missing", fs := fs }

/-- Negative Control 4: Skipping readback verification allows `cfgPath` to be overwritten
    even when `readbackCorrupt` flags `.bak`, whereas `installConfig` fails closed with
    `.abortedBackupError` and leaves `cfgPath` untouched. -/
theorem neg_control_skip_readback_verification :
    let orig := strToBytes "{\"mcpServers\":{}}"
    let fresh := strToBytes "{\"mcpServers\":{\"zed\":{}}}"
    let cfg := "/cfg/mcp.json"
    let fs0 : Fs :=
      { slots := fun p => if p == cfg then .readable orig else .absent
        writeLog := []
        writeOracle := fun _ _ => .ok
        readbackCorrupt := some (backupPath cfg) }
    let good := installConfig (concreteTransform fresh) fresh .abortFailClosed
      .json cfg "r4" false fs0
    let bad := buggyInstallSkipReadbackVerify fresh cfg fs0
    good.status = .abortedBackupError "backup readback verification failed" ∧
    good.fs.slots cfg = .readable orig ∧
    bad.status = .installed (backupPath cfg) ∧
    bad.fs.slots cfg = .readable fresh := by
  decide

/-- Buggy Installer 5: Writes `cfgPath` BEFORE writing `.bak`. -/
def buggyInstallWriteCfgBeforeBackup (newBytes : Bytes) (cfgPath : Path) (fs : Fs) :
    InstallResult :=
  match fs.read cfgPath with
  | .readable orig =>
      match fs.write cfgPath newBytes with
      | (.err e, fs1) => { status := .abortedWriteError "" e, fs := fs1 }
      | (.ok, fs1) =>
          let bkp := backupPath cfgPath
          match fs1.write bkp orig with
          | (.ok, fs2) => { status := .installed bkp, fs := fs2 }
          | (.err e, fs2) => { status := .abortedBackupError e, fs := fs2 }
  | _ => { status := .abortedReadError "missing", fs := fs }

/-- Negative Control 5: Writing `cfgPath` before `.bak` loses `orig` permanently when
    the `.bak` write fails (`ENOSPC`), whereas `installConfig` aborts before touching
    `cfgPath` and preserves `orig`. -/
theorem neg_control_write_config_before_backup :
    let orig := strToBytes "[mcp_servers.other]\ncommand = \"x\"\n"
    let fresh := strToBytes "[mcp_servers.zed]\ncommand = \"zed\"\n"
    let cfg := "/cfg/config.toml"
    let fs0 : Fs :=
      { slots := fun p => if p == cfg then .readable orig else .absent
        writeLog := []
        writeOracle := fun p _ => if p == backupPath cfg then .err "ENOSPC" else .ok
        readbackCorrupt := none }
    let good := installConfig (concreteTransform fresh) fresh .abortFailClosed
      .toml cfg "r5" false fs0
    let bad := buggyInstallWriteCfgBeforeBackup fresh cfg fs0
    good.status = .abortedBackupError "backup write failed: ENOSPC" ∧
    good.fs.slots cfg = .readable orig ∧
    good.fs.writeLog = [] ∧
    bad.status = .abortedBackupError "ENOSPC" ∧
    ¬ OrigBytesPreserved bad.fs cfg orig := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro hpres
  rcases hpres with hcfg | ⟨bkp, hne, hbkp⟩
  · have : strToBytes "[mcp_servers.zed]\ncommand = \"zed\"\n" =
           strToBytes "[mcp_servers.other]\ncommand = \"x\"\n" := by
      simpa [buggyInstallWriteCfgBeforeBackup, Fs.read, Fs.write, Fs.setSlot, backupPath] using hcfg
    exact absurd this (by decide)
  · have hfalse : (bkp == "/cfg/config.toml") = false := beq_false_of_ne hne
    simp [buggyInstallWriteCfgBeforeBackup, Fs.read, Fs.write, Fs.setSlot, backupPath,
      hfalse] at hbkp
    exact hne hbkp

end CodexM5InstallerCorruptConfigBackupSound

/-! ## Part 4: Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'CodexM5InstallerCorruptConfigBackupSound.backupPath_ne_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.backupPath_ne_self

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.revBackupPath_ne_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.revBackupPath_ne_self

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.ensureBackup_preserves_cfgPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.ensureBackup_preserves_cfgPath

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.ensureBackup_ok_holds_orig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.ensureBackup_ok_holds_orig

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_preserves_orig_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_preserves_orig_bytes

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_unreadable_fail_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_unreadable_fail_closed

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_malformed_abort_zero_writes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_malformed_abort_zero_writes

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_malformed_quarantine_preserves_bak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_malformed_quarantine_preserves_bak

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_dryRun_zero_writes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_dryRun_zero_writes

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_upToDate_zero_writes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_upToDate_zero_writes

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.ensureBackup_rejects_stale_bak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.ensureBackup_rejects_stale_bak

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_corrupt_readback_fails_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_corrupt_readback_fails_closed

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_cfg_write_failure_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_cfg_write_failure_safe

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_backup_precedes_config_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_backup_precedes_config_write

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.installConfig_preserves_unrelated_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.installConfig_preserves_unrelated_paths

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.concrete_json_validation_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.concrete_json_validation_sound

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.concrete_toml_validation_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.concrete_toml_validation_sound

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.concrete_malformed_json_and_toml_abort_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.concrete_malformed_json_and_toml_abort_sound

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.neg_control_conflate_unreadable_with_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.neg_control_conflate_unreadable_with_absent

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.neg_control_overwrite_malformed_without_backup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.neg_control_overwrite_malformed_without_backup

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.neg_control_trust_stale_backup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.neg_control_trust_stale_backup

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.neg_control_skip_readback_verification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.neg_control_skip_readback_verification

/--
info: 'CodexM5InstallerCorruptConfigBackupSound.neg_control_write_config_before_backup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexM5InstallerCorruptConfigBackupSound.neg_control_write_config_before_backup
