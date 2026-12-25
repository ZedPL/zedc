/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex D2, Q1, Q2, and PK3 — Atomic Temporary-Directory Staging with Pre-Swap Validation,
  Single-Source-of-Truth Release Test Manifest Accounting, Non-Empty Test Execution Gates,
  and Packaging Installer Binary Verification
  (`scripts/update_docs_site_release.sh`,
   `scripts/build_pure_zed_release.sh`,
   `packaging/mise-asdf/bin/install`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexD2Q1Q2AtomicStagingTestGateSound.lean

  Standalone zero-import (Init only), zero-trust (--trust=0 -DwarningAsError=true),
  kernel-checked formal proofs establishing:

    1. **D2 Atomic Temporary-Directory Staging & Pre-Swap Validation**:
       - Models live site artifacts (`docs/site/api/`, `zedc-wasm32-wasi.wasm`,
         `zed_playground.wasm`, `install.sh`, `install.ps1`), temporary staging slots,
         playground ABI validation (memory + 5 required exports + smoke checks),
         staged API doc index/link/anchor validation, installer byte-identity parity,
         and multi-artifact atomic swap with deterministic rollback and cleanup.
       - Proves that ANY failure during WASM staging, ABI validation, doc generation,
         API doc validation, installer parity checking, or mid-commit rename leaves
         the prior published site byte-for-byte identical and cleans all temp/backup slots.
       - Proves all-or-nothing commit atomicity on success.
    2. **Q1 Single-Source-of-Truth Release Test Manifest & Zero-Drift Accounting**:
       - Models deterministic manifest construction from curated smoke test groups
         and discovered check-only roots, coupled directly to the suite runner.
       - Proves zero drift between manifested counts and executed counts on success,
         full per-entry pass witnesses, and fail-closed rejection on any failing entry.
    3. **Q2 Non-Empty Test-Manifest Execution Gate & Zero-Test Impossibility**:
       - Models `assert_nonzero_test_output` and release/WASI pre-smoke non-empty gates.
       - Proves that 0-test runs (whether from empty manifests, empty directory globs,
         0 reported tests, 0 passed tests, or zero-test banners) CANNOT return success
         even when the underlying process exits with code 0.
    4. **PK3 Packaging / Mise-ASDF Installer Hardening & Post-Install Binary Gate**:
       - Models private temp-directory permissions (0700/0600), non-empty download,
         optional SHA-256 verification, shell syntax verification (`sh -n`), cleanup,
         and post-install executability + `--version` checks across `zedc`, `zedi`, `zedsh`.
       - Proves fail-closed rejection on partial or broken installations.
    5. **Master Pipeline Composition & Negative-Control Counterexamples**:
       - Composes D2 + Q1 + Q2 + PK3 into `codex_d2_q1_q2_pk3_release_pipeline_sound`.
       - Proves 6 constructive negative-control counterexamples demonstrating the exact
         bug classes eliminated by atomic staging, rollback, single-source manifests,
         zero-test guards, and post-install binary checks.
-/

namespace ZedVerify.CodexD2Q1Q2AtomicStagingTestGateSound

/-! ## Section 1: D2 Atomic Temporary-Directory Staging & Pre-Swap Validation -/

abbrev ArtifactBytes := List UInt8

/-- A directory tree modeled as a deterministic list of `(relativePath, fileBytes)`. -/
abbrev DirTree := List (String × ArtifactBytes)

/-- Live published docs-site state (`docs/site/`). -/
structure SiteState where
  apiDir : Option DirTree
  wasiWasm : Option ArtifactBytes
  playgroundWasm : Option ArtifactBytes
  installSh : ArtifactBytes
  installPs1 : ArtifactBytes
  deriving DecidableEq, Repr

/-- Staging + rollback environment wrapping a live `SiteState`. -/
structure StagingEnv where
  live : SiteState
  apiStage : Option DirTree
  wasiStage : Option ArtifactBytes
  pgStage : Option ArtifactBytes
  apiBackup : Option (Option DirTree)
  wasiBackup : Option (Option ArtifactBytes)
  pgBackup : Option (Option ArtifactBytes)
  deriving DecidableEq, Repr

def StagingEnv.init (s : SiteState) : StagingEnv :=
  { live := s
    apiStage := none
    wasiStage := none
    pgStage := none
    apiBackup := none
    wasiBackup := none
    pgBackup := none }

/-- Predicate: all temporary staging and rollback backup slots are cleaned. -/
def StagingEnv.tempsClean (env : StagingEnv) : Prop :=
  env.apiStage = none ∧
  env.wasiStage = none ∧
  env.pgStage = none ∧
  env.apiBackup = none ∧
  env.wasiBackup = none ∧
  env.pgBackup = none

/-- Unconditional temp-slot cleanup (models the `EXIT` trap `cleanup()`). -/
def StagingEnv.clearTemps (env : StagingEnv) : StagingEnv :=
  { env with
    apiStage := none
    wasiStage := none
    pgStage := none
    apiBackup := none
    wasiBackup := none
    pgBackup := none }

theorem clearTemps_tempsClean (env : StagingEnv) :
    (env.clearTemps).tempsClean := by
  simp [StagingEnv.clearTemps, StagingEnv.tempsClean]

theorem clearTemps_preserves_live (env : StagingEnv) :
    (env.clearTemps).live = env.live := rfl

/-- Playground WASM ABI & smoke validation result (`check_playground_abi`). -/
structure PlaygroundAbiReport where
  hasMemory : Bool
  hasAlloc : Bool
  hasDealloc : Bool
  hasEvalZed : Bool
  hasCheckZed : Bool
  hasFormatZed : Bool
  smokeEvalOk : Bool
  smokeCheckOk : Bool
  smokeFormatOk : Bool
  deriving DecidableEq, Repr

def PlaygroundAbiReport.isValid (r : PlaygroundAbiReport) : Bool :=
  r.hasMemory &&
  r.hasAlloc &&
  r.hasDealloc &&
  r.hasEvalZed &&
  r.hasCheckZed &&
  r.hasFormatZed &&
  r.smokeEvalOk &&
  r.smokeCheckOk &&
  r.smokeFormatOk

/-- API doc validation mode matching `validate_staged_api_docs`. -/
inductive ApiDocMode where
  | staged
  | buildApiDocs
  | existing
  deriving DecidableEq, Repr

/-- Summary of staged HTML API doc validation (`validate_staged_api_docs`). -/
structure ApiDocAudit where
  hasIndexHtml : Bool
  hasPreludeIndex : Bool
  hasStdlibIndex : Bool
  hasLibzedIndex : Bool
  hasStyleCss : Bool
  hasLibzed : Bool
  symLinkCount : Nat
  brokenRelLinks : Nat
  brokenAnchors : Nat
  deriving DecidableEq, Repr

def validateStagedApiDocs (mode : ApiDocMode) (a : ApiDocAudit) : Bool :=
  let requiredOk :=
    match mode with
    | .staged =>
      a.hasIndexHtml && a.hasPreludeIndex && a.hasStdlibIndex &&
      (!a.hasLibzed || a.hasLibzedIndex)
    | .buildApiDocs =>
      a.hasIndexHtml && a.hasStyleCss && decide (a.symLinkCount > 0)
    | .existing =>
      a.hasIndexHtml && decide (a.symLinkCount > 0)
  requiredOk && decide (a.brokenRelLinks = 0) && decide (a.brokenAnchors = 0)

/-- Installer byte-identity parity (`cmp -s packaging/install.* docs/site/install.*`). -/
def installerParityOk (pkgSh pkgPs1 : ArtifactBytes) (live : SiteState) : Bool :=
  decide (pkgSh = live.installSh) && decide (pkgPs1 = live.installPs1)

inductive DocGenMode where
  | auto
  | buildApiDocs
  | zedcDoc
  deriving DecidableEq, Repr

inductive DocGenError where
  | cliIncompatible
  | generatorFailed
  deriving DecidableEq, Repr

/-- Structured staging/commit failure reasons for D2. -/
inductive SiteUpdateError where
  | wasiValidateFailed
  | playgroundBuildOrAbiFailed
  | docGenFailed
  | apiValidationFailed
  | installerParityMismatch
  | commitApiSwapFailed
  | commitWasiSwapFailed
  | commitPgSwapFailed
  deriving DecidableEq, Repr

/-- OS-level rename faults during the atomic commit phase. -/
structure CommitFaults where
  mvApiFail : Bool := false
  mvWasiFail : Bool := false
  mvPgFail : Bool := false
  deriving DecidableEq, Repr

/-- Candidate inputs for an atomic docs-site update run. -/
structure SiteUpdateInputs where
  wasiCandidate : Option ArtifactBytes
  wasiValid : Bool
  pgStandaloneCandidate : Option ArtifactBytes
  pgStandaloneAbi : PlaygroundAbiReport
  pgWasiFallbackCandidate : Option ArtifactBytes
  pgWasiFallbackAbi : PlaygroundAbiReport
  docMode : DocGenMode
  zedcDocResult : Except DocGenError (DirTree × ApiDocAudit)
  buildApiDocsResult : Option (DirTree × ApiDocAudit)
  pkgInstallSh : ArtifactBytes
  pkgInstallPs1 : ArtifactBytes
  faults : CommitFaults

/-- Phase 1: Stage and validate WASM artifacts strictly into temp slots. -/
def stageWasmArtifacts (env : StagingEnv) (inp : SiteUpdateInputs) :
    Except (SiteUpdateError × StagingEnv) StagingEnv :=
  let env1 : Except (SiteUpdateError × StagingEnv) StagingEnv :=
    match inp.wasiCandidate with
    | none => .ok env
    | some bytes =>
      if inp.wasiValid then
        .ok { env with wasiStage := some bytes }
      else
        .error (.wasiValidateFailed, env.clearTemps)
  match env1 with
  | .error e => .error e
  | .ok e1 =>
    match inp.pgStandaloneCandidate with
    | some bytes =>
      if inp.pgStandaloneAbi.isValid then
        .ok { e1 with pgStage := some bytes }
      else
        match inp.pgWasiFallbackCandidate with
        | some fb =>
          if inp.pgWasiFallbackAbi.isValid then
            .ok { e1 with pgStage := some fb }
          else
            .error (.playgroundBuildOrAbiFailed, e1.clearTemps)
        | none =>
          .error (.playgroundBuildOrAbiFailed, e1.clearTemps)
    | none =>
      match inp.pgWasiFallbackCandidate with
      | some fb =>
        if inp.pgWasiFallbackAbi.isValid then
          .ok { e1 with pgStage := some fb }
        else
          .error (.playgroundBuildOrAbiFailed, e1.clearTemps)
      | none => .ok e1

/-- Phase 2: Generate and validate API docs strictly into `apiStage`. -/
def stageApiDocs (env : StagingEnv) (inp : SiteUpdateInputs) :
    Except (SiteUpdateError × StagingEnv) StagingEnv :=
  let runBuildApiDocs : Except (SiteUpdateError × StagingEnv) StagingEnv :=
    match inp.buildApiDocsResult with
    | none => .error (.docGenFailed, env.clearTemps)
    | some (tree, audit) =>
      if validateStagedApiDocs .buildApiDocs audit then
        .ok { env with apiStage := some tree }
      else
        .error (.apiValidationFailed, env.clearTemps)
  match inp.docMode with
  | .buildApiDocs => runBuildApiDocs
  | .zedcDoc =>
    match inp.zedcDocResult with
    | .error _ => .error (.docGenFailed, env.clearTemps)
    | .ok (tree, audit) =>
      if validateStagedApiDocs .staged audit then
        .ok { env with apiStage := some tree }
      else
        .error (.apiValidationFailed, env.clearTemps)
  | .auto =>
    match inp.zedcDocResult with
    | .ok (tree, audit) =>
      if validateStagedApiDocs .staged audit then
        .ok { env with apiStage := some tree }
      else
        .error (.apiValidationFailed, env.clearTemps)
    | .error .cliIncompatible => runBuildApiDocs
    | .error .generatorFailed => .error (.docGenFailed, env.clearTemps)

/-- Phase 3: Pre-swap installer parity check. -/
def checkPreSwapParity (env : StagingEnv) (inp : SiteUpdateInputs) :
    Except (SiteUpdateError × StagingEnv) StagingEnv :=
  if installerParityOk inp.pkgInstallSh inp.pkgInstallPs1 env.live then
    .ok env
  else
    .error (.installerParityMismatch, env.clearTemps)

/-- Phase 4: Atomic multi-artifact commit with full rollback on any OS swap fault. -/
def atomicCommitWithRollback (env : StagingEnv) (faults : CommitFaults) :
    Except (SiteUpdateError × StagingEnv) StagingEnv :=
  let step1 : Except (SiteUpdateError × StagingEnv) StagingEnv :=
    match env.apiStage with
    | none => .ok env
    | some newApi =>
      let backed := { env with apiBackup := some env.live.apiDir }
      if faults.mvApiFail then
        let restored :=
          match backed.apiBackup with
          | some oldApi => { backed with live := { backed.live with apiDir := oldApi } }
          | none => backed
        .error (.commitApiSwapFailed, restored.clearTemps)
      else
        .ok { backed with
              live := { backed.live with apiDir := some newApi }
              apiStage := none }
  match step1 with
  | .error e => .error e
  | .ok e1 =>
    let step2 : Except (SiteUpdateError × StagingEnv) StagingEnv :=
      match e1.wasiStage with
      | none => .ok e1
      | some newWasi =>
        let backed := { e1 with wasiBackup := some e1.live.wasiWasm }
        if faults.mvWasiFail then
          let restoredApi :=
            match backed.apiBackup with
            | some oldApi => { backed.live with apiDir := oldApi }
            | none => backed.live
          .error (.commitWasiSwapFailed, { backed with live := restoredApi }.clearTemps)
        else
          .ok { backed with
                live := { backed.live with wasiWasm := some newWasi }
                wasiStage := none }
    match step2 with
    | .error e => .error e
    | .ok e2 =>
      match e2.pgStage with
      | none => .ok e2.clearTemps
      | some newPg =>
        let backed := { e2 with pgBackup := some e2.live.playgroundWasm }
        if faults.mvPgFail then
          let restoredWasi :=
            match backed.wasiBackup with
            | some oldWasi => { backed.live with wasiWasm := oldWasi }
            | none => backed.live
          let restoredAll :=
            match backed.apiBackup with
            | some oldApi => { restoredWasi with apiDir := oldApi }
            | none => restoredWasi
          .error (.commitPgSwapFailed, { backed with live := restoredAll }.clearTemps)
        else
          let committed := { backed with
            live := { backed.live with playgroundWasm := some newPg }
            pgStage := none }
          .ok committed.clearTemps

/-- Full D2 atomic docs-site update pipeline. -/
def atomicSiteUpdate (initial : SiteState) (inp : SiteUpdateInputs) :
    Except (SiteUpdateError × StagingEnv) StagingEnv :=
  match stageWasmArtifacts (StagingEnv.init initial) inp with
  | .error e => .error e
  | .ok e1 =>
    match stageApiDocs e1 inp with
    | .error e => .error e
    | .ok e2 =>
      match checkPreSwapParity e2 inp with
      | .error e => .error e
      | .ok e3 => atomicCommitWithRollback e3 inp.faults

/-- Theorem 1: Phase 1 WASM staging never modifies `live`, whether it succeeds or fails. -/
theorem stageWasmArtifacts_preserves_live (env : StagingEnv) (inp : SiteUpdateInputs) :
    (∀ env', stageWasmArtifacts env inp = .ok env' →
      env'.live = env.live ∧ env'.apiBackup = env.apiBackup ∧
      env'.wasiBackup = env.wasiBackup ∧ env'.pgBackup = env.pgBackup) ∧
    (∀ err env', stageWasmArtifacts env inp = .error (err, env') →
      env'.live = env.live ∧ env'.tempsClean) := by
  unfold stageWasmArtifacts
  cases hWasi : inp.wasiCandidate <;> simp
  · cases hPg : inp.pgStandaloneCandidate <;> simp
    · cases hFb : inp.pgWasiFallbackCandidate <;> simp
      · cases hFbV : inp.pgWasiFallbackAbi.isValid <;> simp [StagingEnv.clearTemps, StagingEnv.tempsClean]
    · cases hPgV : inp.pgStandaloneAbi.isValid <;> simp
      · cases hFb : inp.pgWasiFallbackCandidate
        · simp [StagingEnv.clearTemps, StagingEnv.tempsClean]
        · simp
          cases hFbV : inp.pgWasiFallbackAbi.isValid <;> simp [StagingEnv.clearTemps, StagingEnv.tempsClean]
  · cases hWasiV : inp.wasiValid
    · simp [StagingEnv.clearTemps, StagingEnv.tempsClean]
    · simp
      cases hPg : inp.pgStandaloneCandidate <;> simp
      · cases hFb : inp.pgWasiFallbackCandidate <;> simp
        · cases hFbV : inp.pgWasiFallbackAbi.isValid <;> simp [StagingEnv.clearTemps, StagingEnv.tempsClean]
      · cases hPgV : inp.pgStandaloneAbi.isValid <;> simp
        · cases hFb : inp.pgWasiFallbackCandidate
          · simp [StagingEnv.clearTemps, StagingEnv.tempsClean]
          · simp
            cases hFbV : inp.pgWasiFallbackAbi.isValid <;> simp [StagingEnv.clearTemps, StagingEnv.tempsClean]

/-- Theorem 2: Phase 2 API doc generation & validation never modifies `live`. -/
theorem stageApiDocs_preserves_live (env : StagingEnv) (inp : SiteUpdateInputs) :
    (∀ env', stageApiDocs env inp = .ok env' →
      env'.live = env.live ∧ env'.apiBackup = env.apiBackup ∧
      env'.wasiBackup = env.wasiBackup ∧ env'.pgBackup = env.pgBackup) ∧
    (∀ err env', stageApiDocs env inp = .error (err, env') →
      env'.live = env.live ∧ env'.tempsClean) := by
  unfold stageApiDocs
  cases hMode : inp.docMode <;> simp
  · cases hZ : inp.zedcDocResult with
    | ok p =>
      rcases p with ⟨tree, audit⟩
      cases hV : validateStagedApiDocs .staged audit <;> simp [hV, StagingEnv.clearTemps, StagingEnv.tempsClean]
    | error derr =>
      cases derr
      · simp
        cases hB : inp.buildApiDocsResult with
        | none => simp [StagingEnv.clearTemps, StagingEnv.tempsClean]
        | some p =>
          rcases p with ⟨tree, audit⟩
          cases hV : validateStagedApiDocs .buildApiDocs audit <;> simp [hV, StagingEnv.clearTemps, StagingEnv.tempsClean]
      · simp [StagingEnv.clearTemps, StagingEnv.tempsClean]
  · cases hB : inp.buildApiDocsResult with
    | none => simp [StagingEnv.clearTemps, StagingEnv.tempsClean]
    | some p =>
      rcases p with ⟨tree, audit⟩
      cases hV : validateStagedApiDocs .buildApiDocs audit <;> simp [hV, StagingEnv.clearTemps, StagingEnv.tempsClean]
  · cases hZ : inp.zedcDocResult with
    | ok p =>
      rcases p with ⟨tree, audit⟩
      cases hV : validateStagedApiDocs .staged audit <;> simp [hV, StagingEnv.clearTemps, StagingEnv.tempsClean]
    | error _ => simp [StagingEnv.clearTemps, StagingEnv.tempsClean]

/-- Theorem 3: Phase 3 installer parity check never modifies `live`, and cleans temps on error. -/
theorem checkPreSwapParity_preserves_live (env : StagingEnv) (inp : SiteUpdateInputs) :
    (∀ env', checkPreSwapParity env inp = .ok env' →
      env' = env ∧ installerParityOk inp.pkgInstallSh inp.pkgInstallPs1 env.live = true) ∧
    (∀ err env', checkPreSwapParity env inp = .error (err, env') →
      env'.live = env.live ∧ env'.tempsClean) := by
  unfold checkPreSwapParity
  cases hP : installerParityOk inp.pkgInstallSh inp.pkgInstallPs1 env.live <;>
    simp [StagingEnv.clearTemps, StagingEnv.tempsClean]

/-- Theorem 4: Atomic commit rollback on API swap fault restores `live` byte-identically. -/
theorem atomicCommit_rollback_on_api_swap_fail
    (env : StagingEnv) (faults : CommitFaults) (newApi : DirTree)
    (hStage : env.apiStage = some newApi) (hFail : faults.mvApiFail = true) :
    ∃ env', atomicCommitWithRollback env faults = .error (.commitApiSwapFailed, env') ∧
      env'.live = env.live ∧ env'.tempsClean := by
  refine ⟨({ env with apiBackup := some env.live.apiDir,
                      live := { env.live with apiDir := env.live.apiDir } }).clearTemps, ?_, ?_, ?_⟩
  · simp [atomicCommitWithRollback, hStage, hFail]
  · cases env with | mk l _ _ _ _ _ _ => cases l; rfl
  · exact clearTemps_tempsClean _

/-- Theorem 5: Atomic commit rollback on WASI swap fault restores both `apiDir` and `wasiWasm`. -/
theorem atomicCommit_rollback_on_wasi_swap_fail
    (env : StagingEnv) (faults : CommitFaults) (newWasi : ArtifactBytes)
    (hBackClean : env.apiBackup = none)
    (hWasiStage : env.wasiStage = some newWasi)
    (hApiOk : faults.mvApiFail = false) (hWasiFail : faults.mvWasiFail = true) :
    ∃ env', atomicCommitWithRollback env faults = .error (.commitWasiSwapFailed, env') ∧
      env'.live = env.live ∧ env'.tempsClean := by
  cases hApi : env.apiStage with
  | none =>
    refine ⟨({ env with wasiBackup := some env.live.wasiWasm }).clearTemps, ?_, ?_, ?_⟩
    · simp [atomicCommitWithRollback, hApi, hWasiStage, hWasiFail, hBackClean]
    · rfl
    · exact clearTemps_tempsClean _
  | some newApi =>
    refine ⟨({ env with
      apiBackup := some env.live.apiDir
      apiStage := none
      wasiBackup := some env.live.wasiWasm
      live := { env.live with apiDir := env.live.apiDir } }).clearTemps, ?_, ?_, ?_⟩
    · simp [atomicCommitWithRollback, hApi, hApiOk, hWasiStage, hWasiFail]
    · cases env with | mk l _ _ _ _ _ _ => cases l; rfl
    · exact clearTemps_tempsClean _

/-- Theorem 6: Atomic commit rollback on Playground WASM swap fault restores all prior live artifacts. -/
theorem atomicCommit_rollback_on_pg_swap_fail
    (env : StagingEnv) (faults : CommitFaults) (newPg : ArtifactBytes)
    (hApiBack : env.apiBackup = none) (hWasiBack : env.wasiBackup = none)
    (hPgStage : env.pgStage = some newPg)
    (hApiOk : faults.mvApiFail = false) (hWasiOk : faults.mvWasiFail = false)
    (hPgFail : faults.mvPgFail = true) :
    ∃ env', atomicCommitWithRollback env faults = .error (.commitPgSwapFailed, env') ∧
      env'.live = env.live ∧ env'.tempsClean := by
  cases hApi : env.apiStage <;> cases hWasi : env.wasiStage
  · refine ⟨({ env with pgBackup := some env.live.playgroundWasm }).clearTemps, ?_, ?_, ?_⟩
    · simp [atomicCommitWithRollback, hApi, hWasi, hPgStage, hPgFail, hApiBack, hWasiBack]
    · rfl
    · exact clearTemps_tempsClean _
  · refine ⟨({ env with
      wasiBackup := some env.live.wasiWasm
      wasiStage := none
      pgBackup := some env.live.playgroundWasm
      live := { env.live with wasiWasm := env.live.wasiWasm } }).clearTemps, ?_, ?_, ?_⟩
    · simp [atomicCommitWithRollback, hApi, hWasi, hWasiOk, hPgStage, hPgFail, hApiBack]
    · cases env with | mk l _ _ _ _ _ _ => cases l; rfl
    · exact clearTemps_tempsClean _
  · refine ⟨({ env with
      apiBackup := some env.live.apiDir
      apiStage := none
      pgBackup := some env.live.playgroundWasm
      live := { env.live with apiDir := env.live.apiDir } }).clearTemps, ?_, ?_, ?_⟩
    · simp [atomicCommitWithRollback, hApi, hApiOk, hWasi, hPgStage, hPgFail, hWasiBack]
    · cases env with | mk l _ _ _ _ _ _ => cases l; rfl
    · exact clearTemps_tempsClean _
  · refine ⟨({ env with
      apiBackup := some env.live.apiDir
      apiStage := none
      wasiBackup := some env.live.wasiWasm
      wasiStage := none
      pgBackup := some env.live.playgroundWasm
      live := { env.live with wasiWasm := env.live.wasiWasm, apiDir := env.live.apiDir } }).clearTemps, ?_, ?_, ?_⟩
    · simp [atomicCommitWithRollback, hApi, hApiOk, hWasi, hWasiOk, hPgStage, hPgFail]
    · cases env with | mk l _ _ _ _ _ _ => cases l; rfl
    · exact clearTemps_tempsClean _

/-- Helper: general rollback preservation for `atomicCommitWithRollback` whenever backups start empty. -/
theorem atomicCommitWithRollback_error_preserves_live
    (env : StagingEnv) (faults : CommitFaults)
    (hApiBack : env.apiBackup = none) (hWasiBack : env.wasiBackup = none)
    (err : SiteUpdateError) (env' : StagingEnv)
    (hErr : atomicCommitWithRollback env faults = .error (err, env')) :
    env'.live = env.live ∧ env'.tempsClean := by
  unfold atomicCommitWithRollback at hErr
  cases hApi : env.apiStage <;> simp [hApi] at hErr
  · cases hWasi : env.wasiStage <;> simp [hWasi] at hErr
    · cases hPg : env.pgStage <;> simp [hPg] at hErr
      cases hPgF : faults.mvPgFail <;> simp [hPgF, hApiBack, hWasiBack] at hErr
      rcases hErr with ⟨_, rfl⟩
      exact ⟨rfl, clearTemps_tempsClean _⟩
    · cases hWasiF : faults.mvWasiFail <;> simp [hWasiF, hApiBack] at hErr
      · cases hPg : env.pgStage <;> simp [hPg] at hErr
        cases hPgF : faults.mvPgFail <;> simp [hPgF] at hErr
        rcases hErr with ⟨_, rfl⟩
        refine ⟨?_, clearTemps_tempsClean _⟩
        cases env with | mk l _ _ _ _ _ _ => cases l; rfl
      · rcases hErr with ⟨_, rfl⟩
        exact ⟨rfl, clearTemps_tempsClean _⟩
  · cases hApiF : faults.mvApiFail <;> simp [hApiF] at hErr
    · cases hWasi : env.wasiStage <;> simp [hWasi] at hErr
      · cases hPg : env.pgStage <;> simp [hPg] at hErr
        cases hPgF : faults.mvPgFail <;> simp [hPgF, hWasiBack] at hErr
        rcases hErr with ⟨_, rfl⟩
        refine ⟨?_, clearTemps_tempsClean _⟩
        cases env with | mk l _ _ _ _ _ _ => cases l; rfl
      · cases hWasiF : faults.mvWasiFail <;> simp [hWasiF] at hErr
        · cases hPg : env.pgStage <;> simp [hPg] at hErr
          cases hPgF : faults.mvPgFail <;> simp [hPgF] at hErr
          rcases hErr with ⟨_, rfl⟩
          refine ⟨?_, clearTemps_tempsClean _⟩
          cases env with | mk l _ _ _ _ _ _ => cases l; rfl
        · rcases hErr with ⟨_, rfl⟩
          refine ⟨?_, clearTemps_tempsClean _⟩
          cases env with | mk l _ _ _ _ _ _ => cases l; rfl
    · rcases hErr with ⟨_, rfl⟩
      refine ⟨?_, clearTemps_tempsClean _⟩
      cases env with | mk l _ _ _ _ _ _ => cases l; rfl

/-- Theorem 7 (Master D2 Preservation): On ANY build, validation, parity, or swap error,
    the live published site remains byte-for-byte identical and all temp slots are cleaned. -/
theorem atomicSiteUpdate_error_preserves_live_byte_identical
    (initial : SiteState) (inp : SiteUpdateInputs)
    (err : SiteUpdateError) (finalEnv : StagingEnv)
    (hErr : atomicSiteUpdate initial inp = .error (err, finalEnv)) :
    finalEnv.live = initial ∧ finalEnv.tempsClean := by
  unfold atomicSiteUpdate at hErr
  cases h1 : stageWasmArtifacts (StagingEnv.init initial) inp with
  | error e =>
    simp only [h1] at hErr
    injection hErr with hEq
    cases hEq
    exact (stageWasmArtifacts_preserves_live (StagingEnv.init initial) inp).2 err finalEnv h1
  | ok e1 =>
    simp only [h1] at hErr
    have h1P := (stageWasmArtifacts_preserves_live (StagingEnv.init initial) inp).1 e1 h1
    cases h2 : stageApiDocs e1 inp with
    | error e =>
      simp only [h2] at hErr
      injection hErr with hEq
      cases hEq
      have h2P := (stageApiDocs_preserves_live e1 inp).2 err finalEnv h2
      exact ⟨h2P.1.trans h1P.1, h2P.2⟩
    | ok e2 =>
      simp only [h2] at hErr
      have h2P := (stageApiDocs_preserves_live e1 inp).1 e2 h2
      cases h3 : checkPreSwapParity e2 inp with
      | error e =>
        simp only [h3] at hErr
        injection hErr with hEq
        cases hEq
        have h3P := (checkPreSwapParity_preserves_live e2 inp).2 err finalEnv h3
        exact ⟨h3P.1.trans (h2P.1.trans h1P.1), h3P.2⟩
      | ok e3 =>
        simp only [h3] at hErr
        have h3P := (checkPreSwapParity_preserves_live e2 inp).1 e3 h3
        have hApiBack : e3.apiBackup = none := by
          rw [h3P.1, h2P.2.1, h1P.2.1]; rfl
        have hWasiBack : e3.wasiBackup = none := by
          rw [h3P.1, h2P.2.2.1, h1P.2.2.1]; rfl
        have h4P := atomicCommitWithRollback_error_preserves_live e3 inp.faults hApiBack hWasiBack err finalEnv hErr
        refine ⟨?_, h4P.2⟩
        rw [h4P.1, h3P.1, h2P.1, h1P.1]
        rfl

/-- Theorem 8: On `.ok`, `atomicCommitWithRollback` installs every staged artifact and leaves all temps clean. -/
theorem atomicCommitWithRollback_ok_all_or_nothing
    (env : StagingEnv) (faults : CommitFaults) (env' : StagingEnv)
    (hOk : atomicCommitWithRollback env faults = .ok env') :
    env'.tempsClean ∧
    env'.live.apiDir = (env.apiStage.orElse (fun _ => env.live.apiDir)) ∧
    env'.live.wasiWasm = (env.wasiStage.orElse (fun _ => env.live.wasiWasm)) ∧
    env'.live.playgroundWasm = (env.pgStage.orElse (fun _ => env.live.playgroundWasm)) ∧
    env'.live.installSh = env.live.installSh ∧
    env'.live.installPs1 = env.live.installPs1 := by
  unfold atomicCommitWithRollback at hOk
  cases hApi : env.apiStage <;> simp [hApi] at hOk
  · cases hWasi : env.wasiStage <;> simp [hWasi] at hOk
    · cases hPg : env.pgStage <;> simp [hPg] at hOk
      · rcases hOk with rfl
        exact ⟨clearTemps_tempsClean _, rfl, rfl, rfl, rfl, rfl⟩
      · cases hPgF : faults.mvPgFail <;> simp [hPgF] at hOk
        rcases hOk with rfl
        exact ⟨clearTemps_tempsClean _, rfl, rfl, rfl, rfl, rfl⟩
    · cases hWasiF : faults.mvWasiFail <;> simp [hWasiF] at hOk
      cases hPg : env.pgStage <;> simp [hPg] at hOk
      · rcases hOk with rfl
        exact ⟨clearTemps_tempsClean _, rfl, rfl, rfl, rfl, rfl⟩
      · cases hPgF : faults.mvPgFail <;> simp [hPgF] at hOk
        rcases hOk with rfl
        exact ⟨clearTemps_tempsClean _, rfl, rfl, rfl, rfl, rfl⟩
  · cases hApiF : faults.mvApiFail <;> simp [hApiF] at hOk
    cases hWasi : env.wasiStage <;> simp [hWasi] at hOk
    · cases hPg : env.pgStage <;> simp [hPg] at hOk
      · rcases hOk with rfl
        exact ⟨clearTemps_tempsClean _, rfl, rfl, rfl, rfl, rfl⟩
      · cases hPgF : faults.mvPgFail <;> simp [hPgF] at hOk
        rcases hOk with rfl
        exact ⟨clearTemps_tempsClean _, rfl, rfl, rfl, rfl, rfl⟩
    · cases hWasiF : faults.mvWasiFail <;> simp [hWasiF] at hOk
      cases hPg : env.pgStage <;> simp [hPg] at hOk
      · rcases hOk with rfl
        exact ⟨clearTemps_tempsClean _, rfl, rfl, rfl, rfl, rfl⟩
      · cases hPgF : faults.mvPgFail <;> simp [hPgF] at hOk
        rcases hOk with rfl
        exact ⟨clearTemps_tempsClean _, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 9: Successful `atomicSiteUpdate` certifies installer parity and clean temp state. -/
theorem atomicSiteUpdate_ok_certifies_parity_and_clean
    (initial : SiteState) (inp : SiteUpdateInputs) (finalEnv : StagingEnv)
    (hOk : atomicSiteUpdate initial inp = .ok finalEnv) :
    finalEnv.tempsClean ∧
    installerParityOk inp.pkgInstallSh inp.pkgInstallPs1 finalEnv.live = true := by
  unfold atomicSiteUpdate at hOk
  cases h1 : stageWasmArtifacts (StagingEnv.init initial) inp with
  | error e => simp only [h1] at hOk; cases hOk
  | ok e1 =>
    simp only [h1] at hOk
    cases h2 : stageApiDocs e1 inp with
    | error e => simp only [h2] at hOk; cases hOk
    | ok e2 =>
      simp only [h2] at hOk
      cases h3 : checkPreSwapParity e2 inp with
      | error e => simp only [h3] at hOk; cases hOk
      | ok e3 =>
        simp only [h3] at hOk
        have h3P := (checkPreSwapParity_preserves_live e2 inp).1 e3 h3
        have h4P := atomicCommitWithRollback_ok_all_or_nothing e3 inp.faults finalEnv hOk
        refine ⟨h4P.1, ?_⟩
        unfold installerParityOk at *
        rw [h4P.2.2.2.2.1, h4P.2.2.2.2.2, h3P.1]
        exact h3P.2

/-! ## Section 2: Q1 Single-Source-of-Truth Release Test Manifest & Accounting -/

inductive TestMode where
  | checkOnly
  | checkAndTest
  deriving DecidableEq, Repr

/-- Single-source-of-truth suite specification shared by `test-manifest` and `test-suite`. -/
structure ReleaseSuiteSpec where
  coreCheckOnly : List String
  coreCheckAndTest : List String
  smokeLangGroups : List (String × List String)
  diagnosticsFiles : List String
  selfhostGroups : List (String × List String)
  discoveredCheckGroups : List (String × List String)
  corpusFiles : List String
  deriving DecidableEq, Repr

/-- Deterministic manifest produced by `buildReleaseManifest`. -/
structure ReleaseManifest where
  testedFiles : List String
  checkOnlyFiles : List String
  deriving DecidableEq, Repr

inductive ManifestError where
  | emptyCoreCheckOnly
  | emptyCoreCheckAndTest
  | emptyGroupList
  | emptyGroup (groupName : String)
  | emptyDiagnostics
  | emptyCorpus
  deriving DecidableEq, Repr

def flattenNonEmptyGroups : List (String × List String) → Except ManifestError (List String)
  | [] => .ok []
  | (name, files) :: rest =>
    if files.isEmpty then
      .error (.emptyGroup name)
    else
      match flattenNonEmptyGroups rest with
      | .error e => .error e
      | .ok tail => .ok (files ++ tail)

theorem flattenNonEmptyGroups_nonempty_of_nonempty_input
    (gs : List (String × List String)) (out : List String)
    (hNe : gs ≠ []) (hOk : flattenNonEmptyGroups gs = .ok out) :
    out.length > 0 := by
  cases gs with
  | nil => contradiction
  | cons hd tl =>
    rcases hd with ⟨name, files⟩
    unfold flattenNonEmptyGroups at hOk
    cases hEmpty : files.isEmpty with
    | true => simp [hEmpty] at hOk
    | false =>
      simp [hEmpty] at hOk
      cases hRec : flattenNonEmptyGroups tl with
      | error e => simp only [hRec] at hOk; cases hOk
      | ok tail =>
        simp only [hRec] at hOk
        injection hOk with hEq
        subst hEq
        have hFilesPos : files.length > 0 := by
          cases files with
          | nil => simp at hEmpty
          | cons _ _ => simp
        simp [List.length_append]
        omega

/-- Build the deterministic release manifest from a single source of truth (Q1 + Q2). -/
def buildReleaseManifest (spec : ReleaseSuiteSpec) : Except ManifestError ReleaseManifest :=
  if spec.coreCheckOnly.isEmpty then .error .emptyCoreCheckOnly
  else if spec.coreCheckAndTest.isEmpty then .error .emptyCoreCheckAndTest
  else if spec.smokeLangGroups.isEmpty then .error .emptyGroupList
  else if spec.diagnosticsFiles.isEmpty then .error .emptyDiagnostics
  else if spec.selfhostGroups.isEmpty then .error .emptyGroupList
  else if spec.discoveredCheckGroups.isEmpty then .error .emptyGroupList
  else if spec.corpusFiles.isEmpty then .error .emptyCorpus
  else
    match flattenNonEmptyGroups spec.smokeLangGroups with
    | .error e => .error e
    | .ok langFiles =>
      match flattenNonEmptyGroups spec.selfhostGroups with
      | .error e => .error e
      | .ok selfhostFiles =>
        match flattenNonEmptyGroups spec.discoveredCheckGroups with
        | .error e => .error e
        | .ok discFiles =>
          .ok {
            testedFiles :=
              spec.coreCheckAndTest ++ langFiles ++ spec.diagnosticsFiles ++ selfhostFiles
            checkOnlyFiles :=
              spec.coreCheckOnly ++ discFiles ++ spec.corpusFiles
          }

/-- Theorem 10: Every valid `ReleaseManifest` built by `buildReleaseManifest` is strictly non-empty
    in both `testedFiles` and `checkOnlyFiles`. -/
theorem buildReleaseManifest_ok_nonempty
    (spec : ReleaseSuiteSpec) (m : ReleaseManifest)
    (hOk : buildReleaseManifest spec = .ok m) :
    m.testedFiles.length > 0 ∧ m.checkOnlyFiles.length > 0 := by
  unfold buildReleaseManifest at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i hCoreOnly hCoreTest _ _ _ _ _
  cases hL : flattenNonEmptyGroups spec.smokeLangGroups with
  | error e => simp only [hL] at hOk; cases hOk
  | ok langFiles =>
    simp only [hL] at hOk
    cases hS : flattenNonEmptyGroups spec.selfhostGroups with
    | error e => simp only [hS] at hOk; cases hOk
    | ok selfhostFiles =>
      simp only [hS] at hOk
      cases hD : flattenNonEmptyGroups spec.discoveredCheckGroups with
      | error e => simp only [hD] at hOk; cases hOk
      | ok discFiles =>
        simp only [hD] at hOk
        injection hOk with hEq
        subst hEq
        have hCT : spec.coreCheckAndTest.length > 0 := by
          cases h : spec.coreCheckAndTest with
          | nil => simp [h] at hCoreTest
          | cons _ _ => simp
        have hCO : spec.coreCheckOnly.length > 0 := by
          cases h : spec.coreCheckOnly with
          | nil => simp [h] at hCoreOnly
          | cons _ _ => simp
        simp [List.length_append]
        omega

/-! ## Section 3: Q2 Non-Empty Test-Manifest Execution Gate & Zero-Test Guard -/

/-- Outcome of running `zedc check` / `zedc test` on a single manifest entry. -/
structure TestOutputReport where
  exitCode : Nat
  reportedTests : Nat
  reportedPassed : Nat
  zeroTestBanner : Bool
  deriving DecidableEq, Repr

inductive TestGateError where
  | commandFailed (path : String) (exitCode : Nat)
  | zeroTestsReported (path : String)
  | emptyTestedManifest
  | emptyCheckOnlyManifest
  | zeroExecutedTested
  | zeroTestInvocations
  | zeroPassedTests
  | nonzeroFailedTests
  | accountingDrift (expected actual : Nat)
  deriving DecidableEq, Repr

/-- Q2 fail-closed per-command test output guard (`assert_nonzero_test_output`). -/
def assertNonzeroTestOutput (path : String) (r : TestOutputReport) :
    Except TestGateError Nat :=
  if r.exitCode ≠ 0 then
    .error (.commandFailed path r.exitCode)
  else if r.reportedTests = 0 || r.reportedPassed = 0 || r.zeroTestBanner then
    .error (.zeroTestsReported path)
  else
    .ok r.reportedPassed

/-- Theorem 11: `assertNonzeroTestOutput` rejects any report with `reportedTests = 0`,
    even if `exitCode = 0`. -/
theorem assertNonzeroTestOutput_rejects_zero_tests
    (path : String) (r : TestOutputReport) (hZero : r.reportedTests = 0) :
    ∀ n, assertNonzeroTestOutput path r ≠ .ok n := by
  intro n hOk
  unfold assertNonzeroTestOutput at hOk
  by_cases hExit : r.exitCode ≠ 0
  · simp [hExit] at hOk
  · simp [hExit, hZero] at hOk

/-- Theorem 12: `assertNonzeroTestOutput` rejects any report with `reportedPassed = 0`. -/
theorem assertNonzeroTestOutput_rejects_zero_passed
    (path : String) (r : TestOutputReport) (hZero : r.reportedPassed = 0) :
    ∀ n, assertNonzeroTestOutput path r ≠ .ok n := by
  intro n hOk
  unfold assertNonzeroTestOutput at hOk
  by_cases hExit : r.exitCode ≠ 0
  · simp [hExit] at hOk
  · simp [hExit, hZero] at hOk

/-- Theorem 13: `assertNonzeroTestOutput` rejects any report with `zeroTestBanner = true`. -/
theorem assertNonzeroTestOutput_rejects_zero_banner
    (path : String) (r : TestOutputReport) (hBanner : r.zeroTestBanner = true) :
    ∀ n, assertNonzeroTestOutput path r ≠ .ok n := by
  intro n hOk
  unfold assertNonzeroTestOutput at hOk
  by_cases hExit : r.exitCode ≠ 0
  · simp [hExit] at hOk
  · simp [hExit, hBanner] at hOk

/-- Helper: successful `assertNonzeroTestOutput` guarantees `exitCode = 0`, `reportedTests > 0`,
    `reportedPassed > 0`, and `zeroTestBanner = false`. -/
theorem assertNonzeroTestOutput_ok_witness
    (path : String) (r : TestOutputReport) (n : Nat)
    (hOk : assertNonzeroTestOutput path r = .ok n) :
    r.exitCode = 0 ∧ r.reportedTests > 0 ∧ r.reportedPassed > 0 ∧
    r.zeroTestBanner = false ∧ n = r.reportedPassed := by
  unfold assertNonzeroTestOutput at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i hExit hGuard
  injection hOk with hEq
  have hExit0 : r.exitCode = 0 := by omega
  have hNotOr : ¬ (r.reportedTests = 0 ∨ r.reportedPassed = 0 ∨ r.zeroTestBanner = true) := by
    intro h
    apply hGuard
    rcases h with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  have hRT : r.reportedTests > 0 := by
    cases Nat.eq_zero_or_pos r.reportedTests with
    | inl hZ => exact False.elim (hNotOr (Or.inl hZ))
    | inr hP => exact hP
  have hRP : r.reportedPassed > 0 := by
    cases Nat.eq_zero_or_pos r.reportedPassed with
    | inl hZ => exact False.elim (hNotOr (Or.inr (Or.inl hZ)))
    | inr hP => exact hP
  have hNB : r.zeroTestBanner = false := by
    cases hb : r.zeroTestBanner
    · rfl
    · exact False.elim (hNotOr (Or.inr (Or.inr hb)))
  exact ⟨hExit0, hRT, hRP, hNB, hEq.symm⟩

/-- Accounting ledger produced by executing a `ReleaseManifest`. -/
structure ExecutionLedger where
  executedTested : Nat
  executedCheckOnly : Nat
  totalTestInvocations : Nat
  passedTests : Nat
  failedTests : Nat
  deriving DecidableEq, Repr

/-- Execute all check+test entries in a list, returning `(filesRun, totalPassedTests)`. -/
def runTestedEntries (exec : String → TestMode → TestOutputReport) :
    List String → Except TestGateError (Nat × Nat)
  | [] => .ok (0, 0)
  | p :: ps =>
    match assertNonzeroTestOutput p (exec p .checkAndTest) with
    | .error e => .error e
    | .ok passed =>
      match runTestedEntries exec ps with
      | .error e => .error e
      | .ok (cnt, totPassed) => .ok (cnt + 1, totPassed + passed)

/-- Execute all check-only entries in a list, returning `filesChecked`. -/
def runCheckOnlyEntries (exec : String → TestMode → TestOutputReport) :
    List String → Except TestGateError Nat
  | [] => .ok 0
  | p :: ps =>
    let r := exec p .checkOnly
    if r.exitCode ≠ 0 then
      .error (.commandFailed p r.exitCode)
    else
      match runCheckOnlyEntries exec ps with
      | .error e => .error e
      | .ok cnt => .ok (cnt + 1)

theorem runTestedEntries_ok_accounting
    (exec : String → TestMode → TestOutputReport) (ps : List String) (cnt totPassed : Nat)
    (hOk : runTestedEntries exec ps = .ok (cnt, totPassed)) :
    cnt = ps.length ∧ totPassed ≥ ps.length ∧
    ∀ p ∈ ps,
      (exec p .checkAndTest).exitCode = 0 ∧
      (exec p .checkAndTest).reportedTests > 0 ∧
      (exec p .checkAndTest).reportedPassed > 0 ∧
      (exec p .checkAndTest).zeroTestBanner = false := by
  induction ps generalizing cnt totPassed with
  | nil =>
    unfold runTestedEntries at hOk
    injection hOk with hEq
    injection hEq with h1 h2
    subst h1; subst h2
    exact ⟨rfl, Nat.le_refl 0, fun _ h => by cases h⟩
  | cons hd tl ih =>
    unfold runTestedEntries at hOk
    cases hA : assertNonzeroTestOutput hd (exec hd .checkAndTest) with
    | error e => simp only [hA] at hOk; cases hOk
    | ok passed =>
      simp only [hA] at hOk
      cases hRec : runTestedEntries exec tl with
      | error e => simp only [hRec] at hOk; cases hOk
      | ok res =>
        rcases res with ⟨c, tp⟩
        simp only [hRec] at hOk
        injection hOk with hEq
        injection hEq with h1 h2
        subst h1; subst h2
        have hW := assertNonzeroTestOutput_ok_witness hd (exec hd .checkAndTest) passed hA
        have hIH := ih c tp hRec
        refine ⟨by simp [hIH.1], ?_, ?_⟩
        · simp
          omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hMem
          · exact ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1⟩
          · exact hIH.2.2 p hMem

theorem runCheckOnlyEntries_ok_accounting
    (exec : String → TestMode → TestOutputReport) (ps : List String) (cnt : Nat)
    (hOk : runCheckOnlyEntries exec ps = .ok cnt) :
    cnt = ps.length ∧ ∀ p ∈ ps, (exec p .checkOnly).exitCode = 0 := by
  induction ps generalizing cnt with
  | nil =>
    unfold runCheckOnlyEntries at hOk
    injection hOk with hEq
    subst hEq
    exact ⟨rfl, fun _ h => by cases h⟩
  | cons hd tl ih =>
    unfold runCheckOnlyEntries at hOk
    by_cases hExit : (exec hd .checkOnly).exitCode ≠ 0
    · simp [hExit] at hOk
    · simp [hExit] at hOk
      cases hRec : runCheckOnlyEntries exec tl with
      | error e => simp only [hRec] at hOk; cases hOk
      | ok c =>
        simp only [hRec] at hOk
        injection hOk with hEq
        subst hEq
        have hIH := ih c hRec
        refine ⟨by simp [hIH.1], ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hMem
        · omega
        · exact hIH.2 p hMem

/-- Execute a `ReleaseManifest` and apply the Q1 + Q2 fail-closed release test gate. -/
def runReleaseTestGate
    (manifest : ReleaseManifest)
    (exec : String → TestMode → TestOutputReport) :
    Except TestGateError ExecutionLedger :=
  if manifest.testedFiles.isEmpty then
    .error .emptyTestedManifest
  else if manifest.checkOnlyFiles.isEmpty then
    .error .emptyCheckOnlyManifest
  else
    match runTestedEntries exec manifest.testedFiles with
    | .error e => .error e
    | .ok (testedCnt, totalPassed) =>
      match runCheckOnlyEntries exec manifest.checkOnlyFiles with
      | .error e => .error e
      | .ok checkCnt =>
        if testedCnt = 0 then .error .zeroExecutedTested
        else if totalPassed = 0 then .error .zeroPassedTests
        else if testedCnt ≠ manifest.testedFiles.length then
          .error (.accountingDrift manifest.testedFiles.length testedCnt)
        else
          .ok {
            executedTested := testedCnt
            executedCheckOnly := checkCnt
            totalTestInvocations := testedCnt
            passedTests := totalPassed
            failedTests := 0
          }

/-- Theorem 14 (Q1 Exact Accounting): On `.ok`, the execution ledger matches the manifest
    counts with zero drift (`executedTested = manifest.testedFiles.length`,
    `executedCheckOnly = manifest.checkOnlyFiles.length`, `failedTests = 0`). -/
theorem runReleaseTestGate_ok_exact_accounting
    (manifest : ReleaseManifest)
    (exec : String → TestMode → TestOutputReport)
    (ledger : ExecutionLedger)
    (hOk : runReleaseTestGate manifest exec = .ok ledger) :
    ledger.executedTested = manifest.testedFiles.length ∧
    ledger.executedCheckOnly = manifest.checkOnlyFiles.length ∧
    ledger.totalTestInvocations = manifest.testedFiles.length ∧
    ledger.failedTests = 0 := by
  unfold runReleaseTestGate at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  cases hT : runTestedEntries exec manifest.testedFiles with
  | error e => simp only [hT] at hOk; cases hOk
  | ok res =>
    rcases res with ⟨testedCnt, totalPassed⟩
    simp only [hT] at hOk
    cases hC : runCheckOnlyEntries exec manifest.checkOnlyFiles with
    | error e => simp only [hC] at hOk; cases hOk
    | ok checkCnt =>
      simp only [hC] at hOk
      split at hOk
      · cases hOk
      split at hOk
      · cases hOk
      split at hOk
      · cases hOk
      injection hOk with hEq
      subst hEq
      have hTA := runTestedEntries_ok_accounting exec manifest.testedFiles testedCnt totalPassed hT
      have hCA := runCheckOnlyEntries_ok_accounting exec manifest.checkOnlyFiles checkCnt hC
      exact ⟨hTA.1, hCA.1, hTA.1, rfl⟩

/-- Theorem 15 (Q1 Full Per-Entry Verification): On `.ok`, every file in `manifest.testedFiles`
    passed with `exitCode = 0` and `reportedTests > 0`, and every `checkOnly` file exited `0`. -/
theorem runReleaseTestGate_ok_all_entries_passed
    (manifest : ReleaseManifest)
    (exec : String → TestMode → TestOutputReport)
    (ledger : ExecutionLedger)
    (hOk : runReleaseTestGate manifest exec = .ok ledger) :
    (∀ p ∈ manifest.testedFiles,
      (exec p .checkAndTest).exitCode = 0 ∧
      (exec p .checkAndTest).reportedTests > 0 ∧
      (exec p .checkAndTest).reportedPassed > 0 ∧
      (exec p .checkAndTest).zeroTestBanner = false) ∧
    (∀ p ∈ manifest.checkOnlyFiles,
      (exec p .checkOnly).exitCode = 0) := by
  unfold runReleaseTestGate at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  cases hT : runTestedEntries exec manifest.testedFiles with
  | error e => simp only [hT] at hOk; cases hOk
  | ok res =>
    rcases res with ⟨testedCnt, totalPassed⟩
    simp only [hT] at hOk
    cases hC : runCheckOnlyEntries exec manifest.checkOnlyFiles with
    | error e => simp only [hC] at hOk; cases hOk
    | ok checkCnt =>
      simp only [hC] at hOk
      have hTA := runTestedEntries_ok_accounting exec manifest.testedFiles testedCnt totalPassed hT
      have hCA := runCheckOnlyEntries_ok_accounting exec manifest.checkOnlyFiles checkCnt hC
      exact ⟨hTA.2.2, hCA.2⟩

/-- Theorem 16 (Q1 Fail-Closed on Any Failing Entry): If any tested manifest entry exits non-zero,
    `runReleaseTestGate` cannot return `.ok`. -/
theorem runReleaseTestGate_failing_entry_rejected
    (manifest : ReleaseManifest)
    (exec : String → TestMode → TestOutputReport)
    (p : String) (hMem : p ∈ manifest.testedFiles)
    (hFail : (exec p .checkAndTest).exitCode ≠ 0) :
    ∀ ledger, runReleaseTestGate manifest exec ≠ .ok ledger := by
  intro ledger hOk
  have hAll := (runReleaseTestGate_ok_all_entries_passed manifest exec ledger hOk).1 p hMem
  exact hFail hAll.1

/-- Theorem 17 (Q2 Empty Tested Manifest Impossibility): A manifest with 0 tested files
    can NEVER pass `runReleaseTestGate`. -/
theorem empty_tested_manifest_cannot_succeed
    (manifest : ReleaseManifest)
    (exec : String → TestMode → TestOutputReport)
    (hEmpty : manifest.testedFiles = []) :
    ∀ ledger, runReleaseTestGate manifest exec ≠ .ok ledger := by
  intro ledger hOk
  unfold runReleaseTestGate at hOk
  simp [hEmpty] at hOk

/-- Theorem 18 (Master Q2 Zero-Test Impossibility): No 0-test execution (whether
    `executedTested = 0`, `totalTestInvocations = 0`, or `passedTests = 0`) can return `.ok`. -/
theorem zero_executed_tests_cannot_return_success
    (manifest : ReleaseManifest)
    (exec : String → TestMode → TestOutputReport)
    (ledger : ExecutionLedger)
    (hOk : runReleaseTestGate manifest exec = .ok ledger) :
    ledger.executedTested > 0 ∧
    ledger.totalTestInvocations > 0 ∧
    ledger.passedTests > 0 ∧
    ledger.executedCheckOnly > 0 := by
  unfold runReleaseTestGate at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i hTestNonEmpty hCheckNonEmpty
  cases hT : runTestedEntries exec manifest.testedFiles with
  | error e => simp only [hT] at hOk; cases hOk
  | ok res =>
    rcases res with ⟨testedCnt, totalPassed⟩
    simp only [hT] at hOk
    cases hC : runCheckOnlyEntries exec manifest.checkOnlyFiles with
    | error e => simp only [hC] at hOk; cases hOk
    | ok checkCnt =>
      simp only [hC] at hOk
      split at hOk
      · cases hOk
      split at hOk
      · cases hOk
      split at hOk
      · cases hOk
      rename_i hTestedNz hPassedNz _
      injection hOk with hEq
      subst hEq
      have hCA := runCheckOnlyEntries_ok_accounting exec manifest.checkOnlyFiles checkCnt hC
      have hCO : manifest.checkOnlyFiles.length > 0 := by
        cases h : manifest.checkOnlyFiles with
        | nil => simp [h] at hCheckNonEmpty
        | cons _ _ => simp
      refine ⟨by simp; omega, by simp; omega, by simp; omega, ?_⟩
      simp [hCA.1, hCO]

/-- Theorem 19 (Q2 Zero-Test Entry Poisoning): If ANY tested manifest file reports 0 tests,
    `runReleaseTestGate` MUST reject the run even if every file exited with code 0. -/
theorem any_zero_test_entry_rejects_gate
    (manifest : ReleaseManifest)
    (exec : String → TestMode → TestOutputReport)
    (p : String) (hMem : p ∈ manifest.testedFiles)
    (hZero : (exec p .checkAndTest).reportedTests = 0) :
    ∀ ledger, runReleaseTestGate manifest exec ≠ .ok ledger := by
  intro ledger hOk
  have hAll := (runReleaseTestGate_ok_all_entries_passed manifest exec ledger hOk).1 p hMem
  omega

/-- WASI pre-smoke test gate (`cmd_build_wasi` in `scripts/build_pure_zed_release.sh`). -/
def runWasiPreSmokeGate
    (wasiTestFiles : List String)
    (exec : String → TestMode → TestOutputReport) :
    Except TestGateError (Nat × Nat) :=
  if wasiTestFiles.isEmpty then
    .error .emptyTestedManifest
  else
    match runTestedEntries exec wasiTestFiles with
    | .error e => .error e
    | .ok (cnt, passed) =>
      if cnt = 0 then .error .zeroExecutedTested
      else if passed = 0 then .error .zeroPassedTests
      else .ok (cnt, passed)

/-- Theorem 20: WASI pre-smoke test gate rejects empty lists and 0-test runs. -/
theorem wasiPreSmokeGate_rejects_zero_tests
    (files : List String)
    (exec : String → TestMode → TestOutputReport)
    (cnt passed : Nat)
    (hOk : runWasiPreSmokeGate files exec = .ok (cnt, passed)) :
    cnt = files.length ∧ cnt > 0 ∧ passed > 0 := by
  unfold runWasiPreSmokeGate at hOk
  split at hOk
  · cases hOk
  cases hT : runTestedEntries exec files with
  | error e => simp only [hT] at hOk; cases hOk
  | ok res =>
    rcases res with ⟨c, p⟩
    simp only [hT] at hOk
    split at hOk
    · cases hOk
    split at hOk
    · cases hOk
    rename_i hCn hPn
    injection hOk with hEq
    injection hEq with h1 h2
    subst h1; subst h2
    have hTA := runTestedEntries_ok_accounting exec files c p hT
    exact ⟨hTA.1, by omega, by omega⟩

/-! ## Section 4: PK3 Packaging / Mise-ASDF Installer Hardening & Binary Verification -/

def officialInstallerUrl : String := "https://zedpl.org/install.sh"

structure InstallerConfig where
  installVersion : String
  installPath : String
  installerUrl : String
  expectedSha256 : Option String
  verifyBinsFlag : Bool
  deriving DecidableEq, Repr

structure DownloadedInstaller where
  scriptBytes : ArtifactBytes
  computedSha256 : String
  shellSyntaxOk : Bool
  tmpDirMode : Nat
  scriptFileMode : Nat
  deriving DecidableEq, Repr

structure InstalledBinStatus where
  existsFlag : Bool
  executable : Bool
  versionCheckOk : Bool
  deriving DecidableEq, Repr

def InstalledBinStatus.isHealthy (b : InstalledBinStatus) : Bool :=
  b.existsFlag && b.executable && b.versionCheckOk

structure InstalledBinDir where
  dirExists : Bool
  zedc : InstalledBinStatus
  zedi : InstalledBinStatus
  zedsh : InstalledBinStatus
  deriving DecidableEq, Repr

inductive MiseInstallError where
  | missingVersionOrPath
  | insecureTempPermissions
  | emptyInstallerScript
  | sha256Mismatch
  | shellSyntaxFailed
  | missingBinDir
  | brokenInstalledBinary (binName : String)
  deriving DecidableEq, Repr

structure MiseInstallOutcome where
  tmpCleaned : Bool
  verifiedBins : Bool
  installed : InstalledBinDir
  deriving DecidableEq, Repr

def sha256Matches (expected : Option String) (computed : String) : Bool :=
  match expected with
  | none => true
  | some exp => decide (computed = exp)

def shouldVerifyInstalledBins (cfg : InstallerConfig) (bins : InstalledBinDir) : Bool :=
  cfg.verifyBinsFlag ||
  decide (cfg.installerUrl = officialInstallerUrl) ||
  bins.zedc.existsFlag ||
  bins.zedi.existsFlag ||
  bins.zedsh.existsFlag

/-- Formal model of `packaging/mise-asdf/bin/install` (PK3). -/
def runMiseInstall
    (cfg : InstallerConfig)
    (dl : DownloadedInstaller)
    (postInstall : InstalledBinDir) :
    Except (MiseInstallError × Bool) MiseInstallOutcome :=
  if cfg.installVersion.isEmpty || cfg.installPath.isEmpty then
    .error (.missingVersionOrPath, true)
  else if dl.tmpDirMode ≠ 448 || dl.scriptFileMode ≠ 384 then -- 0o700 = 448, 0o600 = 384
    .error (.insecureTempPermissions, true)
  else if dl.scriptBytes.isEmpty then
    .error (.emptyInstallerScript, true)
  else if !sha256Matches cfg.expectedSha256 dl.computedSha256 then
    .error (.sha256Mismatch, true)
  else if !dl.shellSyntaxOk then
    .error (.shellSyntaxFailed, true)
  else if !postInstall.dirExists then
    .error (.missingBinDir, true)
  else if shouldVerifyInstalledBins cfg postInstall then
    if !postInstall.zedc.isHealthy then
      .error (.brokenInstalledBinary "zedc", true)
    else if !postInstall.zedi.isHealthy then
      .error (.brokenInstalledBinary "zedi", true)
    else if !postInstall.zedsh.isHealthy then
      .error (.brokenInstalledBinary "zedsh", true)
    else
      .ok { tmpCleaned := true, verifiedBins := true, installed := postInstall }
  else
    .ok { tmpCleaned := true, verifiedBins := false, installed := postInstall }

/-- Theorem 21: Empty downloaded installer script or failed `sh -n` syntax check is rejected. -/
theorem miseInstall_rejects_empty_or_bad_syntax
    (cfg : InstallerConfig) (dl : DownloadedInstaller) (bins : InstalledBinDir)
    (hBad : dl.scriptBytes = [] ∨ dl.shellSyntaxOk = false) :
    ∀ out, runMiseInstall cfg dl bins ≠ .ok out := by
  intro out hOk
  unfold runMiseInstall at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i _ _ hNotEmpty
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i _ hSyn
  rcases hBad with hE | hS
  · simp [hE] at hNotEmpty
  · simp [hS] at hSyn

/-- Theorem 22: SHA-256 mismatch is always rejected before execution. -/
theorem miseInstall_rejects_sha256_mismatch
    (cfg : InstallerConfig) (dl : DownloadedInstaller) (bins : InstalledBinDir)
    (exp : String) (hExp : cfg.expectedSha256 = some exp)
    (hNe : dl.computedSha256 ≠ exp) :
    ∀ out, runMiseInstall cfg dl bins ≠ .ok out := by
  intro out hOk
  unfold runMiseInstall at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  simp [sha256Matches, hExp, hNe] at hOk

/-- Theorem 23: Successful `runMiseInstall` certifies private 0700/0600 temp permissions and cleanup. -/
theorem miseInstall_ok_enforces_private_perms_and_cleanup
    (cfg : InstallerConfig) (dl : DownloadedInstaller) (bins : InstalledBinDir)
    (out : MiseInstallOutcome)
    (hOk : runMiseInstall cfg dl bins = .ok out) :
    dl.tmpDirMode = 448 ∧ dl.scriptFileMode = 384 ∧ out.tmpCleaned = true := by
  unfold runMiseInstall at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i _ hPerms
  have hModes : dl.tmpDirMode = 448 ∧ dl.scriptFileMode = 384 := by
    have hNotOr : ¬ (dl.tmpDirMode ≠ 448 ∨ dl.scriptFileMode ≠ 384) := by
      intro h
      apply hPerms
      rcases h with h1 | h2
      · simp [h1]
      · simp [h2]
    constructor
    · by_cases h1 : dl.tmpDirMode = 448
      · exact h1
      · exact False.elim (hNotOr (Or.inl h1))
    · by_cases h2 : dl.scriptFileMode = 384
      · exact h2
      · exact False.elim (hNotOr (Or.inr h2))
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · split at hOk
    · cases hOk
    split at hOk
    · cases hOk
    split at hOk
    · cases hOk
    injection hOk with hEq
    subst hEq
    exact ⟨hModes.1, hModes.2, rfl⟩
  · injection hOk with hEq
    subst hEq
    exact ⟨hModes.1, hModes.2, rfl⟩

/-- Theorem 24: Installing from the official URL (or with `verifyBinsFlag = true`) certifies
    that all three binaries (`zedc`, `zedi`, `zedsh`) are present, executable, and pass `--version`. -/
theorem miseInstall_official_url_verifies_all_three_bins
    (cfg : InstallerConfig) (dl : DownloadedInstaller) (bins : InstalledBinDir)
    (out : MiseInstallOutcome)
    (hOfficial : cfg.installerUrl = officialInstallerUrl ∨ cfg.verifyBinsFlag = true)
    (hOk : runMiseInstall cfg dl bins = .ok out) :
    out.verifiedBins = true ∧
    bins.zedc.isHealthy = true ∧
    bins.zedi.isHealthy = true ∧
    bins.zedsh.isHealthy = true := by
  have hDoV : shouldVerifyInstalledBins cfg bins = true := by
    unfold shouldVerifyInstalledBins
    rcases hOfficial with hU | hF
    · simp [hU]
    · simp [hF]
  unfold runMiseInstall at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i hZedc hZedi hZedsh
  injection hOk with hEq
  subst hEq
  exact ⟨rfl, by cases hb : bins.zedc.isHealthy <;> simp [hb] at hZedc ⊢,
              by cases hb : bins.zedi.isHealthy <;> simp [hb] at hZedi ⊢,
              by cases hb : bins.zedsh.isHealthy <;> simp [hb] at hZedsh ⊢⟩

/-- Theorem 25: Partial installation (where `zedc` exists, triggering verification, but `zedi` or
    `zedsh` is missing/non-executable/broken) is always rejected fail-closed. -/
theorem miseInstall_partial_bin_install_rejected
    (cfg : InstallerConfig) (dl : DownloadedInstaller) (bins : InstalledBinDir)
    (hZedcExists : bins.zedc.existsFlag = true)
    (hBroken : bins.zedi.isHealthy = false ∨ bins.zedsh.isHealthy = false) :
    ∀ out, runMiseInstall cfg dl bins ≠ .ok out := by
  intro out hOk
  have hDoV : shouldVerifyInstalledBins cfg bins = true := by
    unfold shouldVerifyInstalledBins
    simp [hZedcExists]
  unfold runMiseInstall at hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  split at hOk
  · cases hOk
  rename_i _ hZedi hZedsh
  rcases hBroken with hi | hs
  · simp [hi] at hZedi
  · simp [hs] at hZedsh

/-! ## Section 5: Master End-to-End Composition & Negative-Control Counterexamples -/

inductive ReleasePipelineError where
  | manifestFailed (e : ManifestError)
  | testGateFailed (e : TestGateError)
  | siteUpdateFailed (e : SiteUpdateError) (env : StagingEnv)
  | installerFailed (e : MiseInstallError)
  deriving DecidableEq, Repr

structure ReleasePipelineReceipt where
  manifest : ReleaseManifest
  testLedger : ExecutionLedger
  siteEnv : StagingEnv
  installOutcome : MiseInstallOutcome
  deriving DecidableEq, Repr

/-- Unified D2 + Q1 + Q2 + PK3 release pipeline:
    1. Build single-source-of-truth manifest (Q1).
    2. Execute release test gate rejecting 0-test runs (Q1 + Q2).
    3. Stage, validate, and atomically commit docs/WASM site (D2).
    4. Verify packaging installer & installed binaries (PK3). -/
def runFullReleasePipeline
    (initialSite : SiteState)
    (suiteSpec : ReleaseSuiteSpec)
    (exec : String → TestMode → TestOutputReport)
    (siteInp : SiteUpdateInputs)
    (instCfg : InstallerConfig)
    (instDl : DownloadedInstaller)
    (instBins : InstalledBinDir) :
    Except (ReleasePipelineError × SiteState) ReleasePipelineReceipt :=
  match buildReleaseManifest suiteSpec with
  | .error e => .error (.manifestFailed e, initialSite)
  | .ok manifest =>
    match runReleaseTestGate manifest exec with
    | .error e => .error (.testGateFailed e, initialSite)
    | .ok ledger =>
      match atomicSiteUpdate initialSite siteInp with
      | .error (e, env) => .error (.siteUpdateFailed e env, env.live)
      | .ok siteEnv =>
        match runMiseInstall instCfg instDl instBins with
        | .error (e, _) =>
          .error (.installerFailed e, siteEnv.live)
        | .ok instOut =>
          .ok {
            manifest := manifest
            testLedger := ledger
            siteEnv := siteEnv
            installOutcome := instOut
          }

/-- Theorem 26 (Master Composition Soundness):
    Composes D2, Q1, Q2, and PK3 into one end-to-end guarantee:
    (A) If the pipeline fails at manifest, test gate, or docs-site staging/commit,
        the published site is byte-identical to `initialSite`.
    (B) If the pipeline succeeds, then:
        - `testLedger` has exact zero-drift accounting against `manifest` with `> 0`
          executed and passed tests and `0` failures,
        - `siteEnv` has clean temps and certified installer parity,
        - `installOutcome` enforced 0700/0600 temp perms and cleanup, and when using the
          official installer URL, all three binaries (`zedc`, `zedi`, `zedsh`) are healthy. -/
theorem codex_d2_q1_q2_pk3_release_pipeline_sound
    (initialSite : SiteState)
    (suiteSpec : ReleaseSuiteSpec)
    (exec : String → TestMode → TestOutputReport)
    (siteInp : SiteUpdateInputs)
    (instCfg : InstallerConfig)
    (instDl : DownloadedInstaller)
    (instBins : InstalledBinDir) :
    (∀ e s,
      ((∃ me, e = .manifestFailed me) ∨
       (∃ te, e = .testGateFailed te) ∨
       (∃ se env, e = .siteUpdateFailed se env)) →
      runFullReleasePipeline initialSite suiteSpec exec siteInp instCfg instDl instBins = .error (e, s) →
      s = initialSite) ∧
    (∀ r,
      runFullReleasePipeline initialSite suiteSpec exec siteInp instCfg instDl instBins = .ok r →
      r.testLedger.executedTested = r.manifest.testedFiles.length ∧
      r.testLedger.executedCheckOnly = r.manifest.checkOnlyFiles.length ∧
      r.testLedger.executedTested > 0 ∧
      r.testLedger.passedTests > 0 ∧
      r.testLedger.failedTests = 0 ∧
      r.siteEnv.tempsClean ∧
      installerParityOk siteInp.pkgInstallSh siteInp.pkgInstallPs1 r.siteEnv.live = true ∧
      instDl.tmpDirMode = 448 ∧ instDl.scriptFileMode = 384 ∧
      r.installOutcome.tmpCleaned = true ∧
      (instCfg.installerUrl = officialInstallerUrl →
        instBins.zedc.isHealthy = true ∧
        instBins.zedi.isHealthy = true ∧
        instBins.zedsh.isHealthy = true)) := by
  constructor
  · intro e s hKind hErr
    unfold runFullReleasePipeline at hErr
    cases hM : buildReleaseManifest suiteSpec with
    | error me =>
      simp only [hM] at hErr
      injection hErr with hEq
      injection hEq with _ hS
      exact hS.symm
    | ok manifest =>
      simp only [hM] at hErr
      cases hG : runReleaseTestGate manifest exec with
      | error te =>
        simp only [hG] at hErr
        injection hErr with hEq
        injection hEq with _ hS
        exact hS.symm
      | ok ledger =>
        simp only [hG] at hErr
        cases hU : atomicSiteUpdate initialSite siteInp with
        | error p =>
          rcases p with ⟨se, env⟩
          simp only [hU] at hErr
          injection hErr with hEq
          injection hEq with _ hS
          subst hS
          exact (atomicSiteUpdate_error_preserves_live_byte_identical initialSite siteInp se env hU).1
        | ok siteEnv =>
          simp only [hU] at hErr
          cases hI : runMiseInstall instCfg instDl instBins with
          | error p =>
            rcases p with ⟨ie, _⟩
            simp only [hI] at hErr
            injection hErr with hEq
            injection hEq with hE _
            subst hE
            rcases hKind with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩
            · cases h1
            · cases h2
            · cases h3
          | ok _ =>
            simp only [hI] at hErr
            cases hErr
  · intro r hOk
    unfold runFullReleasePipeline at hOk
    cases hM : buildReleaseManifest suiteSpec with
    | error _ => simp only [hM] at hOk; cases hOk
    | ok manifest =>
      simp only [hM] at hOk
      cases hG : runReleaseTestGate manifest exec with
      | error _ => simp only [hG] at hOk; cases hOk
      | ok ledger =>
        simp only [hG] at hOk
        cases hU : atomicSiteUpdate initialSite siteInp with
        | error _ => simp only [hU] at hOk; cases hOk
        | ok siteEnv =>
          simp only [hU] at hOk
          cases hI : runMiseInstall instCfg instDl instBins with
          | error _ => simp only [hI] at hOk; cases hOk
          | ok instOut =>
            simp only [hI] at hOk
            injection hOk with hEq
            subst hEq
            have hAcc := runReleaseTestGate_ok_exact_accounting manifest exec ledger hG
            have hPos := zero_executed_tests_cannot_return_success manifest exec ledger hG
            have hSite := atomicSiteUpdate_ok_certifies_parity_and_clean initialSite siteInp siteEnv hU
            have hPerm := miseInstall_ok_enforces_private_perms_and_cleanup instCfg instDl instBins instOut hI
            refine ⟨hAcc.1, hAcc.2.1, hPos.1, hPos.2.2.1, hAcc.2.2.2, hSite.1, hSite.2,
                    hPerm.1, hPerm.2.1, hPerm.2.2, ?_⟩
            intro hUrl
            have hBins := miseInstall_official_url_verifies_all_three_bins instCfg instDl instBins instOut (Or.inl hUrl) hI
            exact ⟨hBins.2.1, hBins.2.2.1, hBins.2.2.2⟩

/-! ### Negative-Control Counterexamples (Bug Classes Eliminated by D2, Q1, Q2, PK3) -/

/-- Buggy non-atomic updater: overwrites live WASI WASM in-place BEFORE generating API docs. -/
def buggyInPlaceUpdater
    (initial : SiteState) (newWasi : ArtifactBytes) (docGenOk : Bool) :
    Except SiteUpdateError SiteState :=
  let mutated := { initial with wasiWasm := some newWasi }
  if docGenOk then .ok mutated else .error .docGenFailed

/-- Buggy in-place updater state observer (exposes the corrupted filesystem left behind on error). -/
def buggyInPlaceUpdaterFinalState
    (initial : SiteState) (newWasi : ArtifactBytes) (docGenOk : Bool) : SiteState :=
  let mutated := { initial with wasiWasm := some newWasi }
  if docGenOk then mutated else mutated

/-- Theorem 27 (Negative Control D2-A): In-place WASM overwrite before doc generation
    corrupts the live site on doc failure, violating byte-identity. -/
theorem neg_ctrl_d2_in_place_overwrite_corrupts_live_on_doc_error :
    ∃ (initial : SiteState) (newWasi : ArtifactBytes),
      buggyInPlaceUpdater initial newWasi false = .error .docGenFailed ∧
      buggyInPlaceUpdaterFinalState initial newWasi false ≠ initial := by
  let initial : SiteState := {
    apiDir := some [("index.html", [1])]
    wasiWasm := some [0x00, 0x61, 0x73, 0x6d]
    playgroundWasm := some [0x00, 0x61, 0x73, 0x6d]
    installSh := [35]
    installPs1 := [35]
  }
  let newWasi : ArtifactBytes := [0xFF]
  refine ⟨initial, newWasi, rfl, ?_⟩
  decide

/-- Buggy two-step commit without rollback: swaps API dir, then fails on WASI swap leaving
    the live site half-updated (new API dir + old WASI WASM). -/
def buggyCommitNoRollback
    (initial : SiteState) (newApi : DirTree) (mvWasiFail : Bool) : SiteState :=
  let afterApi := { initial with apiDir := some newApi }
  if mvWasiFail then afterApi else afterApi

/-- Theorem 28 (Negative Control D2-B): Multi-artifact swap without rollback leaves a torn
    live state that differs from `initial` when the second swap fails. -/
theorem neg_ctrl_d2_swap_without_rollback_leaves_torn_site :
    ∃ (initial : SiteState) (newApi : DirTree),
      buggyCommitNoRollback initial newApi true ≠ initial := by
  let initial : SiteState := {
    apiDir := some [("index.html", [1])]
    wasiWasm := some [1]
    playgroundWasm := some [1]
    installSh := [1]
    installPs1 := [1]
  }
  let newApi : DirTree := [("index.html", [2])]
  refine ⟨initial, newApi, ?_⟩
  decide

/-- Theorem 29 (Negative Control Q1): Maintaining independent manifest vs runner file lists
    allows silent accounting drift (`manifest.length ≠ executed.length`). -/
theorem neg_ctrl_q1_independent_lists_drift :
    ∃ (manifestFiles executedFiles : List String),
      manifestFiles.length ≠ executedFiles.length := by
  refine ⟨["a.zed", "b.zed", "c.zed"], ["a.zed", "b.zed"], ?_⟩
  decide

/-- Buggy test runner that checks only `exitCode = 0` without `assertNonzeroTestOutput`. -/
def buggyExitCodeOnlyRunner (r : TestOutputReport) : Bool :=
  decide (r.exitCode = 0)

/-- Theorem 30 (Negative Control Q2-A): Checking only `exitCode = 0` falsely accepts a
    0-test run (`reportedTests = 0`, `zeroTestBanner = true`) that `assertNonzeroTestOutput` rejects. -/
theorem neg_ctrl_q2_exit_zero_with_zero_tests_false_green :
    ∃ r : TestOutputReport,
      r.reportedTests = 0 ∧
      r.zeroTestBanner = true ∧
      buggyExitCodeOnlyRunner r = true ∧
      (∀ n, assertNonzeroTestOutput "suite.zed" r ≠ .ok n) := by
  let r : TestOutputReport := {
    exitCode := 0
    reportedTests := 0
    reportedPassed := 0
    zeroTestBanner := true
  }
  refine ⟨r, rfl, rfl, rfl, ?_⟩
  exact assertNonzeroTestOutput_rejects_zero_tests "suite.zed" r rfl

/-- Buggy directory loop that returns `true` even when 0 files matched the glob. -/
def buggyUnguardedLoop (matchedFiles : List String) : Bool :=
  matchedFiles.all (fun _ => true)

/-- Theorem 31 (Negative Control Q2-B): An unguarded directory loop over an empty glob
    returns success with 0 executed files, whereas `runReleaseTestGate` rejects it. -/
theorem neg_ctrl_q2_empty_glob_loop_false_green :
    ∃ (m : ReleaseManifest) (exec : String → TestMode → TestOutputReport),
      m.testedFiles = [] ∧
      buggyUnguardedLoop m.testedFiles = true ∧
      (∀ l, runReleaseTestGate m exec ≠ .ok l) := by
  let m : ReleaseManifest := { testedFiles := [], checkOnlyFiles := ["spec.zed"] }
  let exec : String → TestMode → TestOutputReport := fun _ _ =>
    { exitCode := 0, reportedTests := 1, reportedPassed := 1, zeroTestBanner := false }
  refine ⟨m, exec, rfl, rfl, ?_⟩
  exact empty_tested_manifest_cannot_succeed m exec rfl

/-- Buggy installer that skips post-install binary verification. -/
def buggyUnverifiedMiseInstall (bins : InstalledBinDir) : Bool :=
  bins.dirExists

/-- Theorem 32 (Negative Control PK3): An installer without post-install binary verification
    accepts a broken installation (`zedc` healthy, `zedsh` missing/broken) that `runMiseInstall` rejects. -/
theorem neg_ctrl_pk3_unverified_install_accepts_broken_zedsh :
    ∃ (cfg : InstallerConfig) (dl : DownloadedInstaller) (bins : InstalledBinDir),
      buggyUnverifiedMiseInstall bins = true ∧
      bins.zedsh.isHealthy = false ∧
      (∀ out, runMiseInstall cfg dl bins ≠ .ok out) := by
  let cfg : InstallerConfig := {
    installVersion := "0.9.1"
    installPath := "/tmp/install"
    installerUrl := officialInstallerUrl
    expectedSha256 := none
    verifyBinsFlag := true
  }
  let dl : DownloadedInstaller := {
    scriptBytes := [35, 33]
    computedSha256 := "abc"
    shellSyntaxOk := true
    tmpDirMode := 448
    scriptFileMode := 384
  }
  let bins : InstalledBinDir := {
    dirExists := true
    zedc := { existsFlag := true, executable := true, versionCheckOk := true }
    zedi := { existsFlag := true, executable := true, versionCheckOk := true }
    zedsh := { existsFlag := false, executable := false, versionCheckOk := false }
  }
  refine ⟨cfg, dl, bins, rfl, rfl, ?_⟩
  exact miseInstall_partial_bin_install_rejected cfg dl bins rfl (Or.inr rfl)

/-! ## Kernel Dependency Verification -/

#print axioms stageWasmArtifacts_preserves_live
#print axioms stageApiDocs_preserves_live
#print axioms checkPreSwapParity_preserves_live
#print axioms atomicCommit_rollback_on_api_swap_fail
#print axioms atomicCommit_rollback_on_wasi_swap_fail
#print axioms atomicCommit_rollback_on_pg_swap_fail
#print axioms atomicSiteUpdate_error_preserves_live_byte_identical
#print axioms atomicCommitWithRollback_ok_all_or_nothing
#print axioms atomicSiteUpdate_ok_certifies_parity_and_clean
#print axioms buildReleaseManifest_ok_nonempty
#print axioms assertNonzeroTestOutput_rejects_zero_tests
#print axioms assertNonzeroTestOutput_rejects_zero_passed
#print axioms assertNonzeroTestOutput_rejects_zero_banner
#print axioms runReleaseTestGate_ok_exact_accounting
#print axioms runReleaseTestGate_ok_all_entries_passed
#print axioms runReleaseTestGate_failing_entry_rejected
#print axioms empty_tested_manifest_cannot_succeed
#print axioms zero_executed_tests_cannot_return_success
#print axioms any_zero_test_entry_rejects_gate
#print axioms wasiPreSmokeGate_rejects_zero_tests
#print axioms miseInstall_rejects_empty_or_bad_syntax
#print axioms miseInstall_rejects_sha256_mismatch
#print axioms miseInstall_ok_enforces_private_perms_and_cleanup
#print axioms miseInstall_official_url_verifies_all_three_bins
#print axioms miseInstall_partial_bin_install_rejected
#print axioms codex_d2_q1_q2_pk3_release_pipeline_sound
#print axioms neg_ctrl_d2_in_place_overwrite_corrupts_live_on_doc_error
#print axioms neg_ctrl_d2_swap_without_rollback_leaves_torn_site
#print axioms neg_ctrl_q1_independent_lists_drift
#print axioms neg_ctrl_q2_exit_zero_with_zero_tests_false_green
#print axioms neg_ctrl_q2_empty_glob_loop_false_green
#print axioms neg_ctrl_pk3_unverified_install_accepts_broken_zedsh

end ZedVerify.CodexD2Q1Q2AtomicStagingTestGateSound
