/-
  Wave w92 — Zero-Trust Lean 4 Formal Soundness Proof (`w92_lean_02_e32_run_dispatch`)
  Repository: ZedPL/zedc
  Module: verify/lean/w92/ClaudeE32Stage1RunDispatchSound.lean

  Soundness of `zedc run` Stage1 Execution Dispatch & Exact POSIX `waitpid` Status Decoding:
  Formalizes the stage1 `zedc run` compilation-to-execution pipeline and POSIX `waitpid`
  wait-status decoding, proving:
    1. Strict fail-closed gate soundness: any program rejected for parse errors, unresolved
       symbols (`E_RES_UNRESOLVED`), type errors, missing `main` entry point, denied warnings,
       codegen failure, link failure, invalid CLI entry, or unsupported target NEVER invokes
       `exec_bin` (`invokedExecBin = false`, `countExecBin = 0`, nonzero exit status).
    2. Small-step operational semantics (`DispatchStep` / `DispatchSteps`) with an explicit
       inductive preservation invariant (`SafeDispatchInv`), proving across arbitrary
       multi-step executions that `exec_bin` is unreachable for any rejected program and is
       invoked at most once overall.
    3. Exact POSIX `<sys/wait.h>` status-word encoding and decoding (`WIFEXITED`,
       `WEXITSTATUS`, `WIFSIGNALED`, `WTERMSIG`, `WCOREDUMP`, `WIFSTOPPED`, `WSTOPSIG`),
       proving pairwise disjointness of exit/signal/stopped predicates, exact encode-decode
       round-trips, injectivity, disjoint codomains, and exact `128 + WTERMSIG` exit-code
       propagation bounded in `[0, 255]`.
    4. Big-step / small-step simulation connecting the executable dispatcher
       `dispatchStage1Run` to valid `DispatchSteps` derivations.
    5. Concrete executable witnesses (`decide`/`rfl`) and 8 constructive negative
       counterexample theorems demonstrating necessity of every gate and POSIX bitmask rule.

  Pure core Lean 4 (zero external imports, zero unfinished proofs, zero custom axioms).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/ClaudeE32Stage1RunDispatchSound.lean
-/

namespace ZedVerify.W92.ClaudeE32Stage1RunDispatchSound

/-! ============================================================================
    Section 1: Stage1 Program Model, Entry-Point Check & Fail-Closed Gate
    ============================================================================ -/

/-- Compiler pipeline stage associated with a diagnostic or rejection point. -/
inductive DiagStage where
  | cliArgs
  | target
  | parse
  | resolve
  | typeCheck
  | entryCheck
  | codegen
  | link
  deriving DecidableEq, Repr

/-- Top-level declaration summary inspected by the `zedc run` entry-point verifier. -/
inductive DeclKind where
  | fnDecl (name : String) (arity : Nat) (isExport : Bool)
  | typeDecl (name : String)
  | constDecl (name : String)
  deriving DecidableEq, Repr

/-- Returns `true` iff a top-level declaration is a valid `main` entry point (`main()` or `main(args)`). -/
def isMainEntryDecl : DeclKind → Bool
  | .fnDecl name arity _ => (name == "main") && (arity == 0 || arity == 1)
  | .typeDecl _          => false
  | .constDecl _         => false

/-- Returns `true` iff the declaration list contains at least one valid `main` entry point. -/
def hasMainDecl : List DeclKind → Bool
  | []      => false
  | d :: ds => isMainEntryDecl d || hasMainDecl ds

/-- Frontend and backend compilation artifacts of a candidate program passed to `zedc run`. -/
structure Stage1Program where
  entryFile         : String
  parseErrors       : List String
  unresolvedSymbols : List String
  typeErrors        : List String
  warnings          : List String
  decls             : List DeclKind
  codegenOk         : Bool
  linkOk            : Bool
  deriving DecidableEq, Repr

/-- Fail-closed verdict emitted by the stage1 pre-execution gate before `exec_bin`. -/
inductive RunGateVerdict where
  | rejectedParse          (errs : List String)
  | rejectedUnresolved     (syms : List String)
  | rejectedType           (errs : List String)
  | rejectedNoMain
  | rejectedWarningsDenied (ws : List String)
  | rejectedCodegen
  | rejectedLink
  | readyToExec            (binId : Nat)
  deriving DecidableEq, Repr

/-- Evaluates all stage1 pre-execution gates in strict compiler pipeline order:
    parse -> resolve -> typecheck -> main entry -> deny-warnings -> codegen -> link. -/
def evaluateStage1Gate (prog : Stage1Program) (denyWarnings : Bool) (binId : Nat) :
    RunGateVerdict :=
  if !prog.parseErrors.isEmpty then
    .rejectedParse prog.parseErrors
  else if !prog.unresolvedSymbols.isEmpty then
    .rejectedUnresolved prog.unresolvedSymbols
  else if !prog.typeErrors.isEmpty then
    .rejectedType prog.typeErrors
  else if !hasMainDecl prog.decls then
    .rejectedNoMain
  else if denyWarnings && !prog.warnings.isEmpty then
    .rejectedWarningsDenied prog.warnings
  else if !prog.codegenOk then
    .rejectedCodegen
  else if !prog.linkOk then
    .rejectedLink
  else
    .readyToExec binId

/-- Declarative specification of a stage1 program eligible for native `exec_bin` execution. -/
def ProgramValidForExec (prog : Stage1Program) (denyWarnings : Bool) : Prop :=
  prog.parseErrors = [] ∧
  prog.unresolvedSymbols = [] ∧
  prog.typeErrors = [] ∧
  hasMainDecl prog.decls = true ∧
  (denyWarnings = true → prog.warnings = []) ∧
  prog.codegenOk = true ∧
  prog.linkOk = true

/-- Helper: `xs.isEmpty = true ↔ xs = []`. -/
theorem list_isEmpty_eq_true_iff {α : Type} (xs : List α) :
    xs.isEmpty = true ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons _ _ => simp

/-- Helper: `xs.isEmpty = false ↔ xs ≠ []`. -/
theorem list_isEmpty_eq_false_iff {α : Type} (xs : List α) :
    xs.isEmpty = false ↔ xs ≠ [] := by
  cases xs with
  | nil => simp
  | cons _ _ => simp

/-- Theorem 1 (Stage1 Gate Characterization):
    `evaluateStage1Gate` returns `.readyToExec binId` if and only if `ProgramValidForExec` holds. -/
theorem evaluateStage1Gate_ready_iff (prog : Stage1Program) (denyWarnings : Bool) (binId : Nat) :
    evaluateStage1Gate prog denyWarnings binId = .readyToExec binId ↔
      ProgramValidForExec prog denyWarnings := by
  unfold evaluateStage1Gate ProgramValidForExec
  cases hp : prog.parseErrors with
  | cons e es =>
    simp
  | nil =>
    cases hu : prog.unresolvedSymbols with
    | cons u us =>
      simp
    | nil =>
      cases ht : prog.typeErrors with
      | cons t ts =>
        simp
      | nil =>
        cases hm : hasMainDecl prog.decls with
        | false =>
          simp
        | true =>
          cases hd : denyWarnings with
          | false =>
            cases hc : prog.codegenOk with
            | false => simp
            | true =>
              cases hl : prog.linkOk with
              | false => simp
              | true => simp
          | true =>
            cases hw : prog.warnings with
            | cons w ws =>
              simp
            | nil =>
              cases hc : prog.codegenOk with
              | false => simp
              | true =>
                cases hl : prog.linkOk with
                | false => simp
                | true => simp

/-- Theorem 2: Any program with parse errors is rejected at the parse gate. -/
theorem gate_rejects_parse_errors (prog : Stage1Program) (deny : Bool) (binId : Nat)
    (hne : prog.parseErrors ≠ []) :
    evaluateStage1Gate prog deny binId = .rejectedParse prog.parseErrors := by
  have his : prog.parseErrors.isEmpty = false := (list_isEmpty_eq_false_iff _).mpr hne
  simp [evaluateStage1Gate, his]

/-- Theorem 3: A parsed program with unresolved symbols is rejected at the resolve gate. -/
theorem gate_rejects_unresolved_symbols (prog : Stage1Program) (deny : Bool) (binId : Nat)
    (hparse : prog.parseErrors = []) (hne : prog.unresolvedSymbols ≠ []) :
    evaluateStage1Gate prog deny binId = .rejectedUnresolved prog.unresolvedSymbols := by
  have his : prog.unresolvedSymbols.isEmpty = false := (list_isEmpty_eq_false_iff _).mpr hne
  simp [evaluateStage1Gate, hparse, his]

/-- Theorem 4: A parsed, resolved program with type errors is rejected at the typecheck gate. -/
theorem gate_rejects_type_errors (prog : Stage1Program) (deny : Bool) (binId : Nat)
    (hparse : prog.parseErrors = []) (hunres : prog.unresolvedSymbols = [])
    (hne : prog.typeErrors ≠ []) :
    evaluateStage1Gate prog deny binId = .rejectedType prog.typeErrors := by
  have his : prog.typeErrors.isEmpty = false := (list_isEmpty_eq_false_iff _).mpr hne
  simp [evaluateStage1Gate, hparse, hunres, his]

/-- Theorem 5: A parsed, resolved, typechecked program without `main` is rejected at entry check. -/
theorem gate_rejects_no_main (prog : Stage1Program) (deny : Bool) (binId : Nat)
    (hparse : prog.parseErrors = []) (hunres : prog.unresolvedSymbols = [])
    (htype : prog.typeErrors = []) (hnomain : hasMainDecl prog.decls = false) :
    evaluateStage1Gate prog deny binId = .rejectedNoMain := by
  simp [evaluateStage1Gate, hparse, hunres, htype, hnomain]

/-- Theorem 6: A program with denied warnings is rejected before codegen/exec. -/
theorem gate_rejects_denied_warnings (prog : Stage1Program) (binId : Nat)
    (hparse : prog.parseErrors = []) (hunres : prog.unresolvedSymbols = [])
    (htype : prog.typeErrors = []) (hmain : hasMainDecl prog.decls = true)
    (hne : prog.warnings ≠ []) :
    evaluateStage1Gate prog true binId = .rejectedWarningsDenied prog.warnings := by
  have his : prog.warnings.isEmpty = false := (list_isEmpty_eq_false_iff _).mpr hne
  simp [evaluateStage1Gate, hparse, hunres, htype, hmain, his]

/-- Theorem 7: `hasMainDecl` is true iff there exists a valid `main` declaration in the list. -/
theorem hasMainDecl_iff_exists (decls : List DeclKind) :
    hasMainDecl decls = true ↔ ∃ d ∈ decls, isMainEntryDecl d = true := by
  induction decls with
  | nil => simp [hasMainDecl]
  | cons d ds ih =>
    simp only [hasMainDecl, Bool.or_eq_true, ih]
    constructor
    · intro h
      cases h with
      | inl hd => exact ⟨d, List.mem_cons_self .., hd⟩
      | inr hds =>
        rcases hds with ⟨x, hx, hmain⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hmain⟩
    · intro h
      rcases h with ⟨x, hx, hmain⟩
      cases hx with
      | head => exact Or.inl hmain
      | tail _ hmem => exact Or.inr ⟨x, hmem, hmain⟩

/-! ============================================================================
    Section 2: Exact POSIX `<sys/wait.h>` Wait-Status Encoding & Decoding
    ============================================================================ -/

/-- POSIX `<sys/wait.h>` bit-field constants matching Linux/macOS/BSD and `proc_unix.zed`. -/
def WAIT_SIG_MASK       : Nat := 127 -- 0x7f
def WAIT_CORE_BIT       : Nat := 128 -- 0x80
def WAIT_STOP_TAG       : Nat := 127 -- 0x7f
def WAIT_EXIT_DIV       : Nat := 256 -- 1 << 8
def WAIT_BYTE_MOD       : Nat := 256 -- 0xff + 1
def POSIX_SIG_EXIT_BASE : Nat := 128 -- 128 + WTERMSIG

/-- POSIX `WTERMSIG(wstatus)` = `wstatus & 0x7f`. -/
def posixTermSig (wstatus : Nat) : Nat := wstatus % 128

/-- POSIX `WEXITSTATUS(wstatus)` = `(wstatus >> 8) & 0xff`. -/
def posixExitCode (wstatus : Nat) : Nat := (wstatus / 256) % 256

/-- POSIX `WCOREDUMP(wstatus)` = `(wstatus & 0x80) != 0`. -/
def posixCoreDumped (wstatus : Nat) : Bool := (wstatus / 128) % 2 == 1

/-- POSIX `WSTOPSIG(wstatus)` = `(wstatus >> 8) & 0xff`. -/
def posixStopSig (wstatus : Nat) : Nat := (wstatus / 256) % 256

/-- POSIX `WIFEXITED(wstatus)` = `(wstatus & 0x7f) == 0 && (wstatus & 0x80) == 0`,
    i.e., low byte `wstatus & 0xff == 0` (exact canonical exited status). -/
def posixIfExited (wstatus : Nat) : Bool := (wstatus % 256) == 0

/-- POSIX `WIFSIGNALED(wstatus)` = `0 < (wstatus & 0x7f) < 0x7f`. -/
def posixIfSignaled (wstatus : Nat) : Bool :=
  let s := posixTermSig wstatus
  (s != 0) && (s != 127)

/-- POSIX `WIFSTOPPED(wstatus)` = `(wstatus & 0xff) == 0x7f`. -/
def posixIfStopped (wstatus : Nat) : Bool := (wstatus % 256) == 127

/-- Structured POSIX `waitpid` termination status. -/
inductive PosixWaitStatus where
  | exited     (code : Nat)
  | signaled   (sig : Nat) (coreDump : Bool)
  | stopped    (sig : Nat)
  | invalidRaw (raw : Nat)
  deriving DecidableEq, Repr

/-- Exact full POSIX `waitpid` status decoder covering exited, signaled (+ coredump),
    stopped, and invalid raw status words. -/
def decodePosixWaitStatus (wstatus : Nat) : PosixWaitStatus :=
  if posixIfExited wstatus then
    .exited (posixExitCode wstatus)
  else if posixIfSignaled wstatus then
    .signaled (posixTermSig wstatus) (posixCoreDumped wstatus)
  else if posixIfStopped wstatus then
    .stopped (posixStopSig wstatus)
  else
    .invalidRaw wstatus

/-- Simplified 2-way POSIX wait-status type matching `sys_linux_sandbox.zed:decode_wait_status`
    and `proc_unix.zed:decode_wait_status`. -/
inductive SimpleWaitStatus where
  | exited   (code : Nat)
  | signaled (sig : Nat)
  deriving DecidableEq, Repr

/-- 2-way wait decoder mirroring `zed/selfhost/rt/ffi_isolate_handle/sys_linux_sandbox.zed`. -/
def decodeWaitStatusSimple (wstatus : Nat) : SimpleWaitStatus :=
  let sig := wstatus % 128
  if sig == 0 then
    .exited ((wstatus / 256) % 256)
  else
    .signaled sig

/-- Encodes a normal exit code `code` into a canonical POSIX `wstatus` (`(code & 0xff) << 8`). -/
def encodeExitStatus (code : Nat) : Nat := (code % 256) * 256

/-- Encodes a terminating signal `sig` and optional core-dump flag into a POSIX `wstatus`. -/
def encodeSignalStatus (sig : Nat) (coreDump : Bool) : Nat :=
  (sig % 128) + (if coreDump then 128 else 0)

/-- Encodes a stopped signal `sig` into a canonical POSIX `wstatus` (`((sig & 0xff) << 8) | 0x7f`). -/
def encodeStoppedStatus (sig : Nat) : Nat := (sig % 256) * 256 + 127

/-- Maps a decoded `PosixWaitStatus` to a canonical POSIX 8-bit shell/driver exit code:
    - normal exit `c` -> `c % 256`
    - signaled `s`    -> `128 + (s % 128)` (standard POSIX `128 + WTERMSIG`)
    - stopped `s`     -> `128 + (s % 128)`
    - invalid raw     -> `1` (fail-closed) -/
def waitStatusToExitCode : PosixWaitStatus → Nat
  | .exited code    => code % 256
  | .signaled sig _ => 128 + (sig % 128)
  | .stopped sig    => 128 + (sig % 128)
  | .invalidRaw _   => 1

/-- Theorem 8 (POSIX Wait Predicate Mutual Exclusion):
    `WIFEXITED`, `WIFSIGNALED`, and `WIFSTOPPED` are pairwise mutually exclusive for every `Nat`. -/
theorem posix_predicates_pairwise_disjoint (wstatus : Nat) :
    ¬ (posixIfExited wstatus = true ∧ posixIfSignaled wstatus = true) ∧
    ¬ (posixIfExited wstatus = true ∧ posixIfStopped wstatus = true) ∧
    ¬ (posixIfSignaled wstatus = true ∧ posixIfStopped wstatus = true) := by
  unfold posixIfExited posixIfSignaled posixIfStopped posixTermSig
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    simp only [beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at h1 h2
    omega
  · intro ⟨h1, h2⟩
    simp only [beq_iff_eq] at h1 h2
    omega
  · intro ⟨h1, h2⟩
    simp only [beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at h1 h2
    omega

/-- Theorem 9 (Normal Exit Encoding Predicates):
    `encodeExitStatus code` satisfies `WIFEXITED`, `¬WIFSIGNALED`, `¬WIFSTOPPED`, and
    `WEXITSTATUS = code` for all `code < 256`. -/
theorem encode_exit_predicates (code : Nat) (hlt : code < 256) :
    posixIfExited (encodeExitStatus code) = true ∧
    posixIfSignaled (encodeExitStatus code) = false ∧
    posixIfStopped (encodeExitStatus code) = false ∧
    posixExitCode (encodeExitStatus code) = code := by
  unfold posixIfExited posixIfSignaled posixIfStopped posixTermSig posixExitCode encodeExitStatus
  have hmod : code % 256 = code := Nat.mod_eq_of_lt hlt
  rw [hmod]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp; omega
  · simp
  · omega

/-- Theorem 10 (Exact Normal Exit Round-Trip):
    For every `code < 256`, `decodePosixWaitStatus (encodeExitStatus code) = .exited code`. -/
theorem decode_encode_exit_exact (code : Nat) (hlt : code < 256) :
    decodePosixWaitStatus (encodeExitStatus code) = .exited code := by
  have ⟨hex, _, _, hcode⟩ := encode_exit_predicates code hlt
  simp [decodePosixWaitStatus, hex, hcode]

/-- Theorem 11 (Signal Termination Encoding Predicates):
    For every valid POSIX signal `1 ≤ sig ≤ 126` and `coreDump : Bool`,
    `encodeSignalStatus sig coreDump` satisfies `WIFSIGNALED`, `¬WIFEXITED`, `¬WIFSTOPPED`,
    `WTERMSIG = sig`, and `WCOREDUMP = coreDump`. -/
theorem encode_signal_predicates (sig : Nat) (hlo : 1 ≤ sig) (hhi : sig ≤ 126) (coreDump : Bool) :
    posixIfSignaled (encodeSignalStatus sig coreDump) = true ∧
    posixIfExited (encodeSignalStatus sig coreDump) = false ∧
    posixIfStopped (encodeSignalStatus sig coreDump) = false ∧
    posixTermSig (encodeSignalStatus sig coreDump) = sig ∧
    posixCoreDumped (encodeSignalStatus sig coreDump) = coreDump := by
  unfold posixIfSignaled posixIfExited posixIfStopped posixTermSig posixCoreDumped encodeSignalStatus
  have hmod : sig % 128 = sig := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  cases coreDump with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.and_eq_true, bne_iff_ne]; omega
    · simp only [beq_eq_false_iff_ne]; omega
    · simp only [beq_eq_false_iff_ne]; omega
    · omega
    · simp only [beq_eq_false_iff_ne]; omega
  | true =>
    simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.and_eq_true, bne_iff_ne]; omega
    · simp only [beq_eq_false_iff_ne]; omega
    · simp only [beq_eq_false_iff_ne]; omega
    · omega
    · simp only [beq_iff_eq]; omega

/-- Theorem 12 (Exact Signal Termination Round-Trip):
    For every `1 ≤ sig ≤ 126` and `coreDump : Bool`,
    `decodePosixWaitStatus (encodeSignalStatus sig coreDump) = .signaled sig coreDump`. -/
theorem decode_encode_signal_exact (sig : Nat) (hlo : 1 ≤ sig) (hhi : sig ≤ 126)
    (coreDump : Bool) :
    decodePosixWaitStatus (encodeSignalStatus sig coreDump) = .signaled sig coreDump := by
  have ⟨hsig, hex, _, hts, hcd⟩ := encode_signal_predicates sig hlo hhi coreDump
  simp [decodePosixWaitStatus, hex, hsig, hts, hcd]

/-- Theorem 13 (Stopped Process Encoding Predicates):
    For every `sig < 256`, `encodeStoppedStatus sig` satisfies `WIFSTOPPED`, `¬WIFEXITED`,
    `¬WIFSIGNALED`, and `WSTOPSIG = sig`. -/
theorem encode_stopped_predicates (sig : Nat) (hlt : sig < 256) :
    posixIfStopped (encodeStoppedStatus sig) = true ∧
    posixIfExited (encodeStoppedStatus sig) = false ∧
    posixIfSignaled (encodeStoppedStatus sig) = false ∧
    posixStopSig (encodeStoppedStatus sig) = sig := by
  unfold posixIfStopped posixIfExited posixIfSignaled posixTermSig posixStopSig encodeStoppedStatus
  have hmod : sig % 256 = sig := Nat.mod_eq_of_lt hlt
  rw [hmod]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [beq_iff_eq]; omega
  · simp only [beq_eq_false_iff_ne]; omega
  · simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]; right; omega
  · omega

/-- Theorem 14 (Exact Stopped Status Round-Trip):
    For every `sig < 256`, `decodePosixWaitStatus (encodeStoppedStatus sig) = .stopped sig`. -/
theorem decode_encode_stopped_exact (sig : Nat) (hlt : sig < 256) :
    decodePosixWaitStatus (encodeStoppedStatus sig) = .stopped sig := by
  have ⟨hstop, hex, hsig, hss⟩ := encode_stopped_predicates sig hlt
  simp [decodePosixWaitStatus, hex, hsig, hstop, hss]

/-- Theorem 15 (Simple 2-Way Runtime Decoder Exactness on Exits):
    Matches `proc_unix.zed` and `sys_linux_sandbox.zed` on canonical exit status words. -/
theorem decode_simple_encode_exit_exact (code : Nat) (hlt : code < 256) :
    decodeWaitStatusSimple (encodeExitStatus code) = .exited code := by
  unfold decodeWaitStatusSimple encodeExitStatus
  have hmod : code % 256 = code := Nat.mod_eq_of_lt hlt
  rw [hmod]
  have hz : (code * 256) % 128 = 0 := by omega
  simp [hz, hlt]

/-- Theorem 16 (Simple 2-Way Runtime Decoder Exactness on Signals):
    Matches `proc_unix.zed` and `sys_linux_sandbox.zed` on canonical signal status words. -/
theorem decode_simple_encode_signal_exact (sig : Nat) (hlo : 1 ≤ sig) (hhi : sig ≤ 127)
    (coreDump : Bool) :
    decodeWaitStatusSimple (encodeSignalStatus sig coreDump) = .signaled sig := by
  unfold decodeWaitStatusSimple encodeSignalStatus
  have hmod : sig % 128 = sig := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  cases coreDump with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hrem : sig % 128 = sig := Nat.mod_eq_of_lt (by omega)
    have hnz : sig ≠ 0 := by omega
    simp [hrem, hnz]
  | true =>
    simp only [↓reduceIte]
    have hrem : (sig + 128) % 128 = sig := by omega
    have hnz : sig ≠ 0 := by omega
    simp [hrem, hnz]

/-- Theorem 17 (Exact Exit-Code Mapping for Normal Exit):
    For `code < 256`, decoding and mapping `encodeExitStatus code` yields `code`. -/
theorem waitStatusToExitCode_encode_exit_exact (code : Nat) (hlt : code < 256) :
    waitStatusToExitCode (decodePosixWaitStatus (encodeExitStatus code)) = code := by
  rw [decode_encode_exit_exact code hlt]
  simp [waitStatusToExitCode, Nat.mod_eq_of_lt hlt]

/-- Theorem 18 (Exact Exit-Code Mapping for Signal Termination):
    For `1 ≤ sig ≤ 126`, decoding and mapping `encodeSignalStatus sig core` yields `128 + sig`. -/
theorem waitStatusToExitCode_encode_signal_exact (sig : Nat) (hlo : 1 ≤ sig) (hhi : sig ≤ 126)
    (coreDump : Bool) :
    waitStatusToExitCode (decodePosixWaitStatus (encodeSignalStatus sig coreDump)) = 128 + sig := by
  rw [decode_encode_signal_exact sig hlo hhi coreDump]
  simp [waitStatusToExitCode, Nat.mod_eq_of_lt (by omega : sig < 128)]

/-- Theorem 19 (POSIX Exit-Code 8-Bit Bound):
    `waitStatusToExitCode` always produces a valid POSIX 8-bit exit status (`< 256`). -/
theorem waitStatusToExitCode_bounded (ws : PosixWaitStatus) :
    waitStatusToExitCode ws < 256 := by
  cases ws with
  | exited code =>
    simp [waitStatusToExitCode]
    omega
  | signaled sig _ =>
    simp [waitStatusToExitCode]
    omega
  | stopped sig =>
    simp [waitStatusToExitCode]
    omega
  | invalidRaw _ =>
    simp [waitStatusToExitCode]

/-- Theorem 20 (Signaled Process Never Exits Zero):
    Any process terminated by a valid signal (`1 ≤ sig ≤ 126`) produces exit status `≥ 129`,
    never `0`. -/
theorem signaled_never_exits_zero (sig : Nat) (hlo : 1 ≤ sig) (hhi : sig ≤ 126) (coreDump : Bool) :
    129 ≤ waitStatusToExitCode (decodePosixWaitStatus (encodeSignalStatus sig coreDump)) ∧
    waitStatusToExitCode (decodePosixWaitStatus (encodeSignalStatus sig coreDump)) ≠ 0 := by
  rw [waitStatusToExitCode_encode_signal_exact sig hlo hhi coreDump]
  omega

/-- Theorem 21 (Normal Exit Zero iff Code Zero):
    For `code < 256`, the decoded exit status is `0` iff `code = 0`. -/
theorem encode_exit_zero_iff (code : Nat) (hlt : code < 256) :
    waitStatusToExitCode (decodePosixWaitStatus (encodeExitStatus code)) = 0 ↔ code = 0 := by
  rw [waitStatusToExitCode_encode_exit_exact code hlt]

/-- Theorem 22 (Encoding Injectivity & Disjoint Codomains):
    Canonical exit, signal, and stopped status words are injective within each class and
    pairwise disjoint across classes. -/
theorem posix_encode_injective_and_disjoint :
    (∀ c₁ c₂, c₁ < 256 → c₂ < 256 → encodeExitStatus c₁ = encodeExitStatus c₂ → c₁ = c₂) ∧
    (∀ s₁ s₂ b₁ b₂, 1 ≤ s₁ → s₁ ≤ 126 → 1 ≤ s₂ → s₂ ≤ 126 →
      encodeSignalStatus s₁ b₁ = encodeSignalStatus s₂ b₂ → s₁ = s₂ ∧ b₁ = b₂) ∧
    (∀ c s b, c < 256 → 1 ≤ s → s ≤ 126 → encodeExitStatus c ≠ encodeSignalStatus s b) ∧
    (∀ c s, c < 256 → s < 256 → encodeExitStatus c ≠ encodeStoppedStatus s) ∧
    (∀ s₁ b s₂, 1 ≤ s₁ → s₁ ≤ 126 → s₂ < 256 →
      encodeSignalStatus s₁ b ≠ encodeStoppedStatus s₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ h₁ h₂ heq
    have h := congrArg decodePosixWaitStatus heq
    rw [decode_encode_exit_exact c₁ h₁, decode_encode_exit_exact c₂ h₂] at h
    injection h
  · intro s₁ s₂ b₁ b₂ hlo₁ hhi₁ hlo₂ hhi₂ heq
    have h := congrArg decodePosixWaitStatus heq
    rw [decode_encode_signal_exact s₁ hlo₁ hhi₁ b₁,
        decode_encode_signal_exact s₂ hlo₂ hhi₂ b₂] at h
    injection h with hs hb
    exact ⟨hs, hb⟩
  · intro c s b hc hlo hhi heq
    have h := congrArg decodePosixWaitStatus heq
    rw [decode_encode_exit_exact c hc, decode_encode_signal_exact s hlo hhi b] at h
    cases h
  · intro c s hc hs heq
    have h := congrArg decodePosixWaitStatus heq
    rw [decode_encode_exit_exact c hc, decode_encode_stopped_exact s hs] at h
    cases h
  · intro s₁ b s₂ hlo hhi hs₂ heq
    have h := congrArg decodePosixWaitStatus heq
    rw [decode_encode_signal_exact s₁ hlo hhi b, decode_encode_stopped_exact s₂ hs₂] at h
    cases h

/-! ============================================================================
    Section 3: Stage1 `zedc run` Execution Dispatch & `exec_bin` Trace Model
    ============================================================================ -/

/-- CLI output presentation mode for `zedc run`. -/
inductive CliOutputMode where
  | print
  | silent
  | exitCode
  deriving DecidableEq, Repr

/-- Configuration for a single `zedc run` stage1 invocation. -/
structure RunDispatchConfig where
  entryValid      : Bool
  targetSupported : Bool
  denyWarnings    : Bool
  outputMode      : CliOutputMode
  deriving DecidableEq, Repr

/-- Observable side-effect events emitted by the stage1 `zedc run` driver. -/
inductive ExecEvent where
  | emitDiag   (stage : DiagStage) (msg : String)
  | compileObj (entryFile : String)
  | linkBin    (binId : Nat)
  | execBin    (binId : Nat)
  | waitChild  (binId : Nat) (rawWstatus : Nat)
  deriving DecidableEq, Repr

/-- Returns `true` iff an event is an `exec_bin` invocation. -/
def isExecBinEvent : ExecEvent → Bool
  | .execBin _ => true
  | _          => false

/-- Returns `true` iff `exec_bin` was invoked anywhere in `trace`. -/
def invokedExecBin : List ExecEvent → Bool
  | []      => false
  | e :: es => isExecBinEvent e || invokedExecBin es

/-- Counts exact number of `exec_bin` invocations in `trace`. -/
def countExecBin : List ExecEvent → Nat
  | []      => 0
  | e :: es => (if isExecBinEvent e then 1 else 0) + countExecBin es

/-- Helper: `invokedExecBin trace = true ↔ countExecBin trace > 0`. -/
theorem invokedExecBin_iff_count_pos (trace : List ExecEvent) :
    invokedExecBin trace = true ↔ 0 < countExecBin trace := by
  induction trace with
  | nil => simp [invokedExecBin, countExecBin]
  | cons e es ih =>
    cases h : isExecBinEvent e with
    | true =>
      simp only [invokedExecBin, countExecBin, h, Bool.true_or, ↓reduceIte, true_iff]
      omega
    | false => simp [invokedExecBin, countExecBin, h, ih]

/-- Helper: `invokedExecBin trace = false ↔ countExecBin trace = 0`. -/
theorem invokedExecBin_false_iff_count_zero (trace : List ExecEvent) :
    invokedExecBin trace = false ↔ countExecBin trace = 0 := by
  induction trace with
  | nil => simp [invokedExecBin, countExecBin]
  | cons e es ih =>
    cases h : isExecBinEvent e with
    | true => simp [invokedExecBin, countExecBin, h]
    | false => simp [invokedExecBin, countExecBin, h, ih]

/-- Helper: `countExecBin` distributes over list append. -/
theorem countExecBin_append (xs ys : List ExecEvent) :
    countExecBin (xs ++ ys) = countExecBin xs + countExecBin ys := by
  induction xs with
  | nil => simp [countExecBin]
  | cons e es ih =>
    simp [countExecBin, ih]
    omega

/-- Complete structured outcome of `dispatchStage1Run`. -/
structure DispatchOutcome where
  exitCode    : Nat
  trace       : List ExecEvent
  decodedWait : Option PosixWaitStatus
  rejectedAt  : Option DiagStage
  deriving DecidableEq, Repr

/-- Executable stage1 `zedc run` dispatcher.
    Validates CLI entry, target support, and all stage1 compilation gates strictly before
    invoking `exec_bin` and decoding the child's POSIX `waitpid` status word. -/
def dispatchStage1Run (cfg : RunDispatchConfig) (prog : Stage1Program) (binId : Nat)
    (childWstatus : Nat) : DispatchOutcome :=
  if !cfg.entryValid then
    { exitCode    := 2
      trace       := [.emitDiag .cliArgs "usage: zedc run [options] <file.zed>"]
      decodedWait := none
      rejectedAt  := some .cliArgs }
  else if !cfg.targetSupported then
    { exitCode    := 1
      trace       := [.emitDiag .target "error: unsupported target"]
      decodedWait := none
      rejectedAt  := some .target }
  else
    match evaluateStage1Gate prog cfg.denyWarnings binId with
    | .rejectedParse _ =>
      { exitCode    := 1
        trace       := [.emitDiag .parse "error: parse failed"]
        decodedWait := none
        rejectedAt  := some .parse }
    | .rejectedUnresolved _ =>
      { exitCode    := 1
        trace       := [.emitDiag .resolve "error: unresolved symbol (E_RES_UNRESOLVED)"]
        decodedWait := none
        rejectedAt  := some .resolve }
    | .rejectedType _ =>
      { exitCode    := 1
        trace       := [.emitDiag .typeCheck "error: type check failed"]
        decodedWait := none
        rejectedAt  := some .typeCheck }
    | .rejectedNoMain =>
      { exitCode    := 1
        trace       := [.emitDiag .entryCheck "error: missing `main` entry point"]
        decodedWait := none
        rejectedAt  := some .entryCheck }
    | .rejectedWarningsDenied _ =>
      { exitCode    := 1
        trace       := [.emitDiag .typeCheck "error: warnings denied"]
        decodedWait := none
        rejectedAt  := some .typeCheck }
    | .rejectedCodegen =>
      { exitCode    := 1
        trace       := [.compileObj prog.entryFile, .emitDiag .codegen "error: codegen failed"]
        decodedWait := none
        rejectedAt  := some .codegen }
    | .rejectedLink =>
      { exitCode    := 1
        trace       := [.compileObj prog.entryFile, .emitDiag .link "error: link failed"]
        decodedWait := none
        rejectedAt  := some .link }
    | .readyToExec bid =>
      let ws := decodePosixWaitStatus childWstatus
      let code := waitStatusToExitCode ws
      { exitCode    := code
        trace       := [.compileObj prog.entryFile, .linkBin bid, .execBin bid,
                        .waitChild bid childWstatus]
        decodedWait := some ws
        rejectedAt  := none }

/-! ============================================================================
    Section 4: Small-Step Operational Semantics & Multi-Step Preservation
    ============================================================================ -/

/-- Phase of the stage1 `zedc run` state machine. -/
inductive DispatchPhase where
  | init
  | argsChecked
  | targetChecked
  | parsed
  | resolved
  | typed
  | mainVerified
  | warningsVerified
  | compiled
  | linked    (binId : Nat)
  | executed  (binId : Nat) (rawWstatus : Nat)
  | haltedOk  (exitCode : Nat) (ws : PosixWaitStatus)
  | haltedErr (stage : DiagStage) (exitCode : Nat)
  deriving DecidableEq, Repr

/-- Runtime state of the small-step stage1 execution dispatcher. -/
structure DispatchState where
  phase     : DispatchPhase
  trace     : List ExecEvent
  execCount : Nat
  deriving DecidableEq, Repr

/-- Canonical initial state prior to any stage1 dispatch step. -/
def initDispatchState : DispatchState :=
  { phase := .init, trace := [], execCount := 0 }

/-- Small-step transition relation modeling stage1 `zedc run` one gate/action at a time. -/
inductive DispatchStep (cfg : RunDispatchConfig) (prog : Stage1Program) (binId : Nat)
    (childWstatus : Nat) : DispatchState → DispatchState → Prop where
  | argsOk {tr ec} (h : cfg.entryValid = true) :
      DispatchStep cfg prog binId childWstatus
        ⟨.init, tr, ec⟩ ⟨.argsChecked, tr, ec⟩
  | argsErr {tr ec} (h : cfg.entryValid = false) :
      DispatchStep cfg prog binId childWstatus
        ⟨.init, tr, ec⟩
        ⟨.haltedErr .cliArgs 2, tr ++ [.emitDiag .cliArgs "usage: zedc run [options] <file.zed>"], ec⟩
  | targetOk {tr ec} (h : cfg.targetSupported = true) :
      DispatchStep cfg prog binId childWstatus
        ⟨.argsChecked, tr, ec⟩ ⟨.targetChecked, tr, ec⟩
  | targetErr {tr ec} (h : cfg.targetSupported = false) :
      DispatchStep cfg prog binId childWstatus
        ⟨.argsChecked, tr, ec⟩
        ⟨.haltedErr .target 1, tr ++ [.emitDiag .target "error: unsupported target"], ec⟩
  | parseOk {tr ec} (h : prog.parseErrors = []) :
      DispatchStep cfg prog binId childWstatus
        ⟨.targetChecked, tr, ec⟩ ⟨.parsed, tr, ec⟩
  | parseErr {tr ec} (h : prog.parseErrors ≠ []) :
      DispatchStep cfg prog binId childWstatus
        ⟨.targetChecked, tr, ec⟩
        ⟨.haltedErr .parse 1, tr ++ [.emitDiag .parse "error: parse failed"], ec⟩
  | resolveOk {tr ec} (h : prog.unresolvedSymbols = []) :
      DispatchStep cfg prog binId childWstatus
        ⟨.parsed, tr, ec⟩ ⟨.resolved, tr, ec⟩
  | resolveErr {tr ec} (h : prog.unresolvedSymbols ≠ []) :
      DispatchStep cfg prog binId childWstatus
        ⟨.parsed, tr, ec⟩
        ⟨.haltedErr .resolve 1, tr ++ [.emitDiag .resolve "error: unresolved symbol (E_RES_UNRESOLVED)"], ec⟩
  | typeOk {tr ec} (h : prog.typeErrors = []) :
      DispatchStep cfg prog binId childWstatus
        ⟨.resolved, tr, ec⟩ ⟨.typed, tr, ec⟩
  | typeErr {tr ec} (h : prog.typeErrors ≠ []) :
      DispatchStep cfg prog binId childWstatus
        ⟨.resolved, tr, ec⟩
        ⟨.haltedErr .typeCheck 1, tr ++ [.emitDiag .typeCheck "error: type check failed"], ec⟩
  | mainOk {tr ec} (h : hasMainDecl prog.decls = true) :
      DispatchStep cfg prog binId childWstatus
        ⟨.typed, tr, ec⟩ ⟨.mainVerified, tr, ec⟩
  | mainErr {tr ec} (h : hasMainDecl prog.decls = false) :
      DispatchStep cfg prog binId childWstatus
        ⟨.typed, tr, ec⟩
        ⟨.haltedErr .entryCheck 1, tr ++ [.emitDiag .entryCheck "error: missing `main` entry point"], ec⟩
  | warnOk {tr ec} (h : cfg.denyWarnings = true → prog.warnings = []) :
      DispatchStep cfg prog binId childWstatus
        ⟨.mainVerified, tr, ec⟩ ⟨.warningsVerified, tr, ec⟩
  | warnErr {tr ec} (hd : cfg.denyWarnings = true) (hw : prog.warnings ≠ []) :
      DispatchStep cfg prog binId childWstatus
        ⟨.mainVerified, tr, ec⟩
        ⟨.haltedErr .typeCheck 1, tr ++ [.emitDiag .typeCheck "error: warnings denied"], ec⟩
  | codegenOk {tr ec} (h : prog.codegenOk = true) :
      DispatchStep cfg prog binId childWstatus
        ⟨.warningsVerified, tr, ec⟩
        ⟨.compiled, tr ++ [.compileObj prog.entryFile], ec⟩
  | codegenErr {tr ec} (h : prog.codegenOk = false) :
      DispatchStep cfg prog binId childWstatus
        ⟨.warningsVerified, tr, ec⟩
        ⟨.haltedErr .codegen 1, tr ++ [.compileObj prog.entryFile, .emitDiag .codegen "error: codegen failed"], ec⟩
  | linkOk {tr ec} (h : prog.linkOk = true) :
      DispatchStep cfg prog binId childWstatus
        ⟨.compiled, tr, ec⟩
        ⟨.linked binId, tr ++ [.linkBin binId], ec⟩
  | linkErr {tr ec} (h : prog.linkOk = false) :
      DispatchStep cfg prog binId childWstatus
        ⟨.compiled, tr, ec⟩
        ⟨.haltedErr .link 1, tr ++ [.emitDiag .link "error: link failed"], ec⟩
  | execBinStep {tr ec} :
      DispatchStep cfg prog binId childWstatus
        ⟨.linked binId, tr, ec⟩
        ⟨.executed binId childWstatus, tr ++ [.execBin binId], ec + 1⟩
  | waitDecodeStep {tr ec} :
      DispatchStep cfg prog binId childWstatus
        ⟨.executed binId childWstatus, tr, ec⟩
        ⟨.haltedOk (waitStatusToExitCode (decodePosixWaitStatus childWstatus))
                   (decodePosixWaitStatus childWstatus),
         tr ++ [.waitChild binId childWstatus], ec⟩

/-- Reflexive-transitive closure of `DispatchStep`. -/
inductive DispatchSteps (cfg : RunDispatchConfig) (prog : Stage1Program) (binId : Nat)
    (childWstatus : Nat) : DispatchState → DispatchState → Prop where
  | refl (s : DispatchState) :
      DispatchSteps cfg prog binId childWstatus s s
  | step {s₁ s₂ s₃ : DispatchState}
      (h12 : DispatchStep cfg prog binId childWstatus s₁ s₂)
      (h23 : DispatchSteps cfg prog binId childWstatus s₂ s₃) :
      DispatchSteps cfg prog binId childWstatus s₁ s₃

/-- Phase-indexed gate knowledge invariant preserved by every small-step transition. -/
def PhaseGateFacts (cfg : RunDispatchConfig) (prog : Stage1Program) (childWstatus : Nat) :
    DispatchPhase → Nat → Prop
  | .init, ec => ec = 0
  | .argsChecked, ec =>
      ec = 0 ∧ cfg.entryValid = true
  | .targetChecked, ec =>
      ec = 0 ∧ cfg.entryValid = true ∧ cfg.targetSupported = true
  | .parsed, ec =>
      ec = 0 ∧ cfg.entryValid = true ∧ cfg.targetSupported = true ∧ prog.parseErrors = []
  | .resolved, ec =>
      ec = 0 ∧ cfg.entryValid = true ∧ cfg.targetSupported = true ∧
      prog.parseErrors = [] ∧ prog.unresolvedSymbols = []
  | .typed, ec =>
      ec = 0 ∧ cfg.entryValid = true ∧ cfg.targetSupported = true ∧
      prog.parseErrors = [] ∧ prog.unresolvedSymbols = [] ∧ prog.typeErrors = []
  | .mainVerified, ec =>
      ec = 0 ∧ cfg.entryValid = true ∧ cfg.targetSupported = true ∧
      prog.parseErrors = [] ∧ prog.unresolvedSymbols = [] ∧ prog.typeErrors = [] ∧
      hasMainDecl prog.decls = true
  | .warningsVerified, ec =>
      ec = 0 ∧ cfg.entryValid = true ∧ cfg.targetSupported = true ∧
      prog.parseErrors = [] ∧ prog.unresolvedSymbols = [] ∧ prog.typeErrors = [] ∧
      hasMainDecl prog.decls = true ∧ (cfg.denyWarnings = true → prog.warnings = [])
  | .compiled, ec =>
      ec = 0 ∧ cfg.entryValid = true ∧ cfg.targetSupported = true ∧
      prog.parseErrors = [] ∧ prog.unresolvedSymbols = [] ∧ prog.typeErrors = [] ∧
      hasMainDecl prog.decls = true ∧ (cfg.denyWarnings = true → prog.warnings = []) ∧
      prog.codegenOk = true
  | .linked _, ec =>
      ec = 0 ∧ cfg.entryValid = true ∧ cfg.targetSupported = true ∧
      ProgramValidForExec prog cfg.denyWarnings
  | .executed _ rw, ec =>
      ec = 1 ∧ rw = childWstatus ∧ cfg.entryValid = true ∧ cfg.targetSupported = true ∧
      ProgramValidForExec prog cfg.denyWarnings
  | .haltedOk code ws, ec =>
      ec = 1 ∧ ws = decodePosixWaitStatus childWstatus ∧
      code = waitStatusToExitCode ws ∧ code < 256 ∧
      cfg.entryValid = true ∧ cfg.targetSupported = true ∧
      ProgramValidForExec prog cfg.denyWarnings
  | .haltedErr _ code, ec =>
      ec = 0 ∧ code ≠ 0 ∧ code < 256

/-- Global safety invariant for `DispatchState`:
    exact `execCount` tracking, `execCount ≤ 1`, and phase-indexed gate facts. -/
def SafeDispatchInv (cfg : RunDispatchConfig) (prog : Stage1Program) (childWstatus : Nat)
    (s : DispatchState) : Prop :=
  s.execCount = countExecBin s.trace ∧
  s.execCount ≤ 1 ∧
  PhaseGateFacts cfg prog childWstatus s.phase s.execCount

/-- Theorem 23 (Initial State Satisfies `SafeDispatchInv`). -/
theorem initDispatchState_safe (cfg : RunDispatchConfig) (prog : Stage1Program)
    (childWstatus : Nat) :
    SafeDispatchInv cfg prog childWstatus initDispatchState := by
  simp [SafeDispatchInv, initDispatchState, countExecBin, PhaseGateFacts]

/-- Theorem 24 (Single-Step Preservation of `SafeDispatchInv`):
    Every `DispatchStep` preserves `SafeDispatchInv`. -/
theorem step_preserves_SafeDispatchInv (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) {s₁ s₂ : DispatchState}
    (hinv : SafeDispatchInv cfg prog childWstatus s₁)
    (hstep : DispatchStep cfg prog binId childWstatus s₁ s₂) :
    SafeDispatchInv cfg prog childWstatus s₂ := by
  rcases hinv with ⟨hcnt, hle, hph⟩
  cases hstep <;> dsimp only [SafeDispatchInv, PhaseGateFacts] at hcnt hle hph ⊢
  case argsOk h =>
    exact ⟨hcnt, hle, hph, h⟩
  case argsErr _ =>
    refine ⟨?_, hle, hph, by omega, by omega⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case targetOk h =>
    rcases hph with ⟨hec, ha⟩
    exact ⟨hcnt, hle, hec, ha, h⟩
  case targetErr _ =>
    rcases hph with ⟨hec, _⟩
    refine ⟨?_, hle, hec, by omega, by omega⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case parseOk h =>
    rcases hph with ⟨hec, ha, ht⟩
    exact ⟨hcnt, hle, hec, ha, ht, h⟩
  case parseErr _ =>
    rcases hph with ⟨hec, _, _⟩
    refine ⟨?_, hle, hec, by omega, by omega⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case resolveOk h =>
    rcases hph with ⟨hec, ha, ht, hp⟩
    exact ⟨hcnt, hle, hec, ha, ht, hp, h⟩
  case resolveErr _ =>
    rcases hph with ⟨hec, _, _, _⟩
    refine ⟨?_, hle, hec, by omega, by omega⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case typeOk h =>
    rcases hph with ⟨hec, ha, ht, hp, hr⟩
    exact ⟨hcnt, hle, hec, ha, ht, hp, hr, h⟩
  case typeErr _ =>
    rcases hph with ⟨hec, _, _, _, _⟩
    refine ⟨?_, hle, hec, by omega, by omega⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case mainOk h =>
    rcases hph with ⟨hec, ha, ht, hp, hr, hty⟩
    exact ⟨hcnt, hle, hec, ha, ht, hp, hr, hty, h⟩
  case mainErr _ =>
    rcases hph with ⟨hec, _, _, _, _, _⟩
    refine ⟨?_, hle, hec, by omega, by omega⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case warnOk h =>
    rcases hph with ⟨hec, ha, ht, hp, hr, hty, hm⟩
    exact ⟨hcnt, hle, hec, ha, ht, hp, hr, hty, hm, h⟩
  case warnErr _ _ =>
    rcases hph with ⟨hec, _, _, _, _, _, _⟩
    refine ⟨?_, hle, hec, by omega, by omega⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case codegenOk h =>
    rcases hph with ⟨hec, ha, ht, hp, hr, hty, hm, hw⟩
    refine ⟨?_, hle, hec, ha, ht, hp, hr, hty, hm, hw, h⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case codegenErr _ =>
    rcases hph with ⟨hec, _, _, _, _, _, _, _⟩
    refine ⟨?_, hle, hec, by omega, by omega⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case linkOk h =>
    rcases hph with ⟨hec, ha, ht, hp, hr, hty, hm, hw, hcg⟩
    refine ⟨?_, hle, hec, ha, ht, ⟨hp, hr, hty, hm, hw, hcg, h⟩⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case linkErr _ =>
    rcases hph with ⟨hec, _, _, _, _, _, _, _, _⟩
    refine ⟨?_, hle, hec, by omega, by omega⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case execBinStep =>
    rcases hph with ⟨hec, ha, ht, hvalid⟩
    refine ⟨?_, by omega, by omega, rfl, ha, ht, hvalid⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]
  case waitDecodeStep =>
    rcases hph with ⟨hec, hrw, ha, ht, hvalid⟩
    refine ⟨?_, hle, hec, rfl, rfl, waitStatusToExitCode_bounded _, ha, ht, hvalid⟩
    simp [countExecBin_append, countExecBin, isExecBinEvent, hcnt]

/-- Theorem 25 (Multi-Step Preservation of `SafeDispatchInv`):
    Every state reachable from `initDispatchState` in any number of steps satisfies
    `SafeDispatchInv`. -/
theorem steps_preserves_SafeDispatchInv (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) {s₁ s₂ : DispatchState}
    (hinv : SafeDispatchInv cfg prog childWstatus s₁)
    (hsteps : DispatchSteps cfg prog binId childWstatus s₁ s₂) :
    SafeDispatchInv cfg prog childWstatus s₂ := by
  induction hsteps with
  | refl _ => exact hinv
  | step h12 _ ih =>
    exact ih (step_preserves_SafeDispatchInv cfg prog binId childWstatus hinv h12)

/-- Theorem 26 (Small-Step Gate Necessity for `exec_bin`):
    In any state reachable from `initDispatchState`, if `exec_bin` was ever invoked
    (`invokedExecBin s.trace = true`), then `cfg.entryValid = true`, `cfg.targetSupported = true`,
    and `ProgramValidForExec prog cfg.denyWarnings` ALL hold. -/
theorem reachable_exec_bin_requires_all_gates (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) {s : DispatchState}
    (hreach : DispatchSteps cfg prog binId childWstatus initDispatchState s)
    (hexec : invokedExecBin s.trace = true) :
    cfg.entryValid = true ∧ cfg.targetSupported = true ∧
      ProgramValidForExec prog cfg.denyWarnings := by
  have hinv := steps_preserves_SafeDispatchInv cfg prog binId childWstatus
    (initDispatchState_safe cfg prog childWstatus) hreach
  rcases hinv with ⟨hcnt, _, hph⟩
  have hpos : 0 < s.execCount := by
    rw [hcnt]
    exact (invokedExecBin_iff_count_pos s.trace).mp hexec
  cases hs : s.phase with
  | init => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | argsChecked => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | targetChecked => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | parsed => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | resolved => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | typed => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | mainVerified => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | warningsVerified => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | compiled => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | linked _ => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | haltedErr _ _ => rw [hs] at hph; simp [PhaseGateFacts] at hph; omega
  | executed _ _ =>
    rw [hs] at hph
    rcases hph with ⟨_, _, ha, ht, hvalid⟩
    exact ⟨ha, ht, hvalid⟩
  | haltedOk _ _ =>
    rw [hs] at hph
    rcases hph with ⟨_, _, _, _, ha, ht, hvalid⟩
    exact ⟨ha, ht, hvalid⟩

/-- Theorem 27 (Small-Step Unreachability of `exec_bin` for Parse-Rejected Programs). -/
theorem steps_parse_err_never_exec_bin (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) {s : DispatchState}
    (hreach : DispatchSteps cfg prog binId childWstatus initDispatchState s)
    (hparse : prog.parseErrors ≠ []) :
    invokedExecBin s.trace = false ∧ countExecBin s.trace = 0 := by
  have hnf : invokedExecBin s.trace = false := by
    cases h : invokedExecBin s.trace with
    | false => rfl
    | true =>
      have ⟨_, _, hvalid⟩ := reachable_exec_bin_requires_all_gates cfg prog binId childWstatus hreach h
      exact absurd hvalid.1 hparse
  exact ⟨hnf, (invokedExecBin_false_iff_count_zero s.trace).mp hnf⟩

/-- Theorem 28 (Small-Step Unreachability of `exec_bin` for Unresolved-Symbol Programs). -/
theorem steps_unresolved_never_exec_bin (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) {s : DispatchState}
    (hreach : DispatchSteps cfg prog binId childWstatus initDispatchState s)
    (hunres : prog.unresolvedSymbols ≠ []) :
    invokedExecBin s.trace = false ∧ countExecBin s.trace = 0 := by
  have hnf : invokedExecBin s.trace = false := by
    cases h : invokedExecBin s.trace with
    | false => rfl
    | true =>
      have ⟨_, _, hvalid⟩ := reachable_exec_bin_requires_all_gates cfg prog binId childWstatus hreach h
      exact absurd hvalid.2.1 hunres
  exact ⟨hnf, (invokedExecBin_false_iff_count_zero s.trace).mp hnf⟩

/-- Theorem 29 (Small-Step Unreachability of `exec_bin` for Type-Rejected Programs). -/
theorem steps_type_err_never_exec_bin (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) {s : DispatchState}
    (hreach : DispatchSteps cfg prog binId childWstatus initDispatchState s)
    (htype : prog.typeErrors ≠ []) :
    invokedExecBin s.trace = false ∧ countExecBin s.trace = 0 := by
  have hnf : invokedExecBin s.trace = false := by
    cases h : invokedExecBin s.trace with
    | false => rfl
    | true =>
      have ⟨_, _, hvalid⟩ := reachable_exec_bin_requires_all_gates cfg prog binId childWstatus hreach h
      exact absurd hvalid.2.2.1 htype
  exact ⟨hnf, (invokedExecBin_false_iff_count_zero s.trace).mp hnf⟩

/-- Theorem 30 (Small-Step Unreachability of `exec_bin` for No-Main Programs). -/
theorem steps_no_main_never_exec_bin (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) {s : DispatchState}
    (hreach : DispatchSteps cfg prog binId childWstatus initDispatchState s)
    (hnomain : hasMainDecl prog.decls = false) :
    invokedExecBin s.trace = false ∧ countExecBin s.trace = 0 := by
  have hnf : invokedExecBin s.trace = false := by
    cases h : invokedExecBin s.trace with
    | false => rfl
    | true =>
      have ⟨_, _, hvalid⟩ := reachable_exec_bin_requires_all_gates cfg prog binId childWstatus hreach h
      rw [hvalid.2.2.2.1] at hnomain
      cases hnomain
  exact ⟨hnf, (invokedExecBin_false_iff_count_zero s.trace).mp hnf⟩

/-- Theorem 31 (At-Most-Once `exec_bin` Execution Invariant):
    Across any reachable state, `exec_bin` is invoked at most once (`countExecBin ≤ 1`). -/
theorem steps_exec_bin_at_most_once (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) {s : DispatchState}
    (hreach : DispatchSteps cfg prog binId childWstatus initDispatchState s) :
    countExecBin s.trace ≤ 1 := by
  have ⟨hcnt, hle, _⟩ := steps_preserves_SafeDispatchInv cfg prog binId childWstatus
    (initDispatchState_safe cfg prog childWstatus) hreach
  omega

/-! ============================================================================
    Section 5: Direct Functional Soundness & Big-Step / Small-Step Simulation
    ============================================================================ -/

/-- Theorem 32 (Functional Non-Execution on Parse Errors):
    `dispatchStage1Run` never invokes `exec_bin` and exits nonzero on any parse error. -/
theorem dispatch_parse_err_no_exec_bin (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) (hparse : prog.parseErrors ≠ []) :
    let out := dispatchStage1Run cfg prog binId childWstatus
    invokedExecBin out.trace = false ∧ countExecBin out.trace = 0 ∧
      out.decodedWait = none ∧ out.exitCode ≠ 0 := by
  unfold dispatchStage1Run
  cases ha : cfg.entryValid with
  | false =>
    simp [invokedExecBin, countExecBin, isExecBinEvent]
  | true =>
    cases ht : cfg.targetSupported with
    | false =>
      simp [invokedExecBin, countExecBin, isExecBinEvent]
    | true =>
      rw [gate_rejects_parse_errors prog cfg.denyWarnings binId hparse]
      simp [invokedExecBin, countExecBin, isExecBinEvent]

/-- Theorem 33 (Functional Non-Execution on Unresolved Symbols):
    `dispatchStage1Run` never invokes `exec_bin` and exits nonzero on unresolved symbols. -/
theorem dispatch_unresolved_no_exec_bin (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) (hunres : prog.unresolvedSymbols ≠ []) :
    let out := dispatchStage1Run cfg prog binId childWstatus
    invokedExecBin out.trace = false ∧ countExecBin out.trace = 0 ∧
      out.decodedWait = none ∧ out.exitCode ≠ 0 := by
  cases hp : prog.parseErrors with
  | cons e es =>
    exact dispatch_parse_err_no_exec_bin cfg prog binId childWstatus (by rw [hp]; simp)
  | nil =>
    unfold dispatchStage1Run
    cases ha : cfg.entryValid with
    | false => simp [invokedExecBin, countExecBin, isExecBinEvent]
    | true =>
      cases ht : cfg.targetSupported with
      | false => simp [invokedExecBin, countExecBin, isExecBinEvent]
      | true =>
        rw [gate_rejects_unresolved_symbols prog cfg.denyWarnings binId hp hunres]
        simp [invokedExecBin, countExecBin, isExecBinEvent]

/-- Theorem 34 (Functional Non-Execution on Type Errors):
    `dispatchStage1Run` never invokes `exec_bin` and exits nonzero on any type error. -/
theorem dispatch_type_err_no_exec_bin (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) (htype : prog.typeErrors ≠ []) :
    let out := dispatchStage1Run cfg prog binId childWstatus
    invokedExecBin out.trace = false ∧ countExecBin out.trace = 0 ∧
      out.decodedWait = none ∧ out.exitCode ≠ 0 := by
  cases hp : prog.parseErrors with
  | cons e es =>
    exact dispatch_parse_err_no_exec_bin cfg prog binId childWstatus (by rw [hp]; simp)
  | nil =>
    cases hu : prog.unresolvedSymbols with
    | cons u us =>
      exact dispatch_unresolved_no_exec_bin cfg prog binId childWstatus (by rw [hu]; simp)
    | nil =>
      unfold dispatchStage1Run
      cases ha : cfg.entryValid with
      | false => simp [invokedExecBin, countExecBin, isExecBinEvent]
      | true =>
        cases ht : cfg.targetSupported with
        | false => simp [invokedExecBin, countExecBin, isExecBinEvent]
        | true =>
          rw [gate_rejects_type_errors prog cfg.denyWarnings binId hp hu htype]
          simp [invokedExecBin, countExecBin, isExecBinEvent]

/-- Theorem 35 (Functional Non-Execution on Missing `main`):
    `dispatchStage1Run` never invokes `exec_bin` and exits nonzero when no `main` exists. -/
theorem dispatch_no_main_no_exec_bin (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) (hnomain : hasMainDecl prog.decls = false) :
    let out := dispatchStage1Run cfg prog binId childWstatus
    invokedExecBin out.trace = false ∧ countExecBin out.trace = 0 ∧
      out.decodedWait = none ∧ out.exitCode ≠ 0 := by
  cases hp : prog.parseErrors with
  | cons e es =>
    exact dispatch_parse_err_no_exec_bin cfg prog binId childWstatus (by rw [hp]; simp)
  | nil =>
    cases hu : prog.unresolvedSymbols with
    | cons u us =>
      exact dispatch_unresolved_no_exec_bin cfg prog binId childWstatus (by rw [hu]; simp)
    | nil =>
      cases hty : prog.typeErrors with
      | cons t ts =>
        exact dispatch_type_err_no_exec_bin cfg prog binId childWstatus (by rw [hty]; simp)
      | nil =>
        unfold dispatchStage1Run
        cases ha : cfg.entryValid with
        | false => simp [invokedExecBin, countExecBin, isExecBinEvent]
        | true =>
          cases ht : cfg.targetSupported with
          | false => simp [invokedExecBin, countExecBin, isExecBinEvent]
          | true =>
            rw [gate_rejects_no_main prog cfg.denyWarnings binId hp hu hty hnomain]
            simp [invokedExecBin, countExecBin, isExecBinEvent]

/-- Theorem 36 (Exact Characterization of `exec_bin` Invocation):
    `dispatchStage1Run` invokes `exec_bin` if and only if CLI entry is valid, target is
    supported, and `ProgramValidForExec` holds. -/
theorem dispatch_invoked_exec_bin_iff (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) :
    invokedExecBin (dispatchStage1Run cfg prog binId childWstatus).trace = true ↔
      cfg.entryValid = true ∧ cfg.targetSupported = true ∧
        ProgramValidForExec prog cfg.denyWarnings := by
  unfold dispatchStage1Run
  cases ha : cfg.entryValid with
  | false =>
    simp [invokedExecBin, isExecBinEvent]
  | true =>
    cases ht : cfg.targetSupported with
    | false =>
      simp [invokedExecBin, isExecBinEvent]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      cases hgate : evaluateStage1Gate prog cfg.denyWarnings binId with
      | readyToExec bid =>
        have hvalid : ProgramValidForExec prog cfg.denyWarnings := by
          have hbid : bid = binId := by
            unfold evaluateStage1Gate at hgate
            split at hgate <;> try cases hgate
            split at hgate <;> try cases hgate
            split at hgate <;> try cases hgate
            split at hgate <;> try cases hgate
            split at hgate <;> try cases hgate
            split at hgate <;> try cases hgate
            split at hgate <;> try cases hgate
            rfl
          rw [hbid] at hgate
          exact (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mp hgate
        simp [invokedExecBin, isExecBinEvent, hvalid]
      | rejectedParse _ =>
        have hnot : ¬ ProgramValidForExec prog cfg.denyWarnings := by
          intro hvalid
          have h := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
          rw [h] at hgate; cases hgate
        simp [invokedExecBin, isExecBinEvent, hnot]
      | rejectedUnresolved _ =>
        have hnot : ¬ ProgramValidForExec prog cfg.denyWarnings := by
          intro hvalid
          have h := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
          rw [h] at hgate; cases hgate
        simp [invokedExecBin, isExecBinEvent, hnot]
      | rejectedType _ =>
        have hnot : ¬ ProgramValidForExec prog cfg.denyWarnings := by
          intro hvalid
          have h := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
          rw [h] at hgate; cases hgate
        simp [invokedExecBin, isExecBinEvent, hnot]
      | rejectedNoMain =>
        have hnot : ¬ ProgramValidForExec prog cfg.denyWarnings := by
          intro hvalid
          have h := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
          rw [h] at hgate; cases hgate
        simp [invokedExecBin, isExecBinEvent, hnot]
      | rejectedWarningsDenied _ =>
        have hnot : ¬ ProgramValidForExec prog cfg.denyWarnings := by
          intro hvalid
          have h := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
          rw [h] at hgate; cases hgate
        simp [invokedExecBin, isExecBinEvent, hnot]
      | rejectedCodegen =>
        have hnot : ¬ ProgramValidForExec prog cfg.denyWarnings := by
          intro hvalid
          have h := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
          rw [h] at hgate; cases hgate
        simp [invokedExecBin, isExecBinEvent, hnot]
      | rejectedLink =>
        have hnot : ¬ ProgramValidForExec prog cfg.denyWarnings := by
          intro hvalid
          have h := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
          rw [h] at hgate; cases hgate
        simp [invokedExecBin, isExecBinEvent, hnot]

/-- Theorem 37 (Valid Program Normal Exit Propagation):
    A valid program whose child exits with `code < 256` invokes `exec_bin` exactly once,
    decodes `some (.exited code)`, and returns `exitCode = code`. -/
theorem dispatch_valid_exit_propagation (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId code : Nat) (ha : cfg.entryValid = true) (ht : cfg.targetSupported = true)
    (hvalid : ProgramValidForExec prog cfg.denyWarnings) (hlt : code < 256) :
    let out := dispatchStage1Run cfg prog binId (encodeExitStatus code)
    countExecBin out.trace = 1 ∧
      out.decodedWait = some (.exited code) ∧
      out.exitCode = code ∧
      out.rejectedAt = none := by
  have hgate := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
  simp [dispatchStage1Run, ha, ht, hgate, countExecBin, isExecBinEvent,
        decode_encode_exit_exact code hlt, waitStatusToExitCode, Nat.mod_eq_of_lt hlt]

/-- Theorem 38 (Valid Program Signal Termination Propagation):
    A valid program whose child is killed by signal `1 ≤ sig ≤ 126` invokes `exec_bin`
    exactly once, decodes `some (.signaled sig coreDump)`, and returns `exitCode = 128 + sig`. -/
theorem dispatch_valid_signal_propagation (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId sig : Nat) (coreDump : Bool)
    (ha : cfg.entryValid = true) (ht : cfg.targetSupported = true)
    (hvalid : ProgramValidForExec prog cfg.denyWarnings)
    (hlo : 1 ≤ sig) (hhi : sig ≤ 126) :
    let out := dispatchStage1Run cfg prog binId (encodeSignalStatus sig coreDump)
    countExecBin out.trace = 1 ∧
      out.decodedWait = some (.signaled sig coreDump) ∧
      out.exitCode = 128 + sig ∧
      out.rejectedAt = none := by
  have hgate := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
  simp [dispatchStage1Run, ha, ht, hgate, countExecBin, isExecBinEvent,
        decode_encode_signal_exact sig hlo hhi coreDump, waitStatusToExitCode,
        Nat.mod_eq_of_lt (by omega : sig < 128)]

/-- Theorem 39 (Global 8-Bit Exit-Code Bound for `dispatchStage1Run`). -/
theorem dispatch_exitCode_always_bounded (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat) :
    (dispatchStage1Run cfg prog binId childWstatus).exitCode < 256 := by
  unfold dispatchStage1Run
  cases cfg.entryValid with
  | false => simp
  | true =>
    cases cfg.targetSupported with
    | false => simp
    | true =>
      cases evaluateStage1Gate prog cfg.denyWarnings binId with
      | rejectedParse _ => simp
      | rejectedUnresolved _ => simp
      | rejectedType _ => simp
      | rejectedNoMain => simp
      | rejectedWarningsDenied _ => simp
      | rejectedCodegen => simp
      | rejectedLink => simp
      | readyToExec _ =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact waitStatusToExitCode_bounded _

/-- Theorem 40 (Big-Step / Small-Step Simulation for Valid Execution):
    Every valid `dispatchStage1Run` execution corresponds to a complete 10-step
    `DispatchSteps` derivation from `initDispatchState` producing the exact same trace,
    decoded wait status, and exit code. -/
theorem dispatch_valid_simulates_steps (cfg : RunDispatchConfig) (prog : Stage1Program)
    (binId childWstatus : Nat)
    (ha : cfg.entryValid = true) (ht : cfg.targetSupported = true)
    (hvalid : ProgramValidForExec prog cfg.denyWarnings) :
    let out := dispatchStage1Run cfg prog binId childWstatus
    DispatchSteps cfg prog binId childWstatus initDispatchState
      ⟨.haltedOk out.exitCode (decodePosixWaitStatus childWstatus), out.trace, 1⟩ := by
  have hgate := (evaluateStage1Gate_ready_iff prog cfg.denyWarnings binId).mpr hvalid
  rcases hvalid with ⟨hp, hu, hty, hm, hw, hcg, hlk⟩
  simp only [dispatchStage1Run, ha, ht, hgate, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine DispatchSteps.step (DispatchStep.argsOk ha) ?_
  refine DispatchSteps.step (DispatchStep.targetOk ht) ?_
  refine DispatchSteps.step (DispatchStep.parseOk hp) ?_
  refine DispatchSteps.step (DispatchStep.resolveOk hu) ?_
  refine DispatchSteps.step (DispatchStep.typeOk hty) ?_
  refine DispatchSteps.step (DispatchStep.mainOk hm) ?_
  refine DispatchSteps.step (DispatchStep.warnOk hw) ?_
  refine DispatchSteps.step (DispatchStep.codegenOk hcg) ?_
  refine DispatchSteps.step (DispatchStep.linkOk hlk) ?_
  refine DispatchSteps.step DispatchStep.execBinStep ?_
  refine DispatchSteps.step DispatchStep.waitDecodeStep ?_
  simpa using DispatchSteps.refl _

/-! ============================================================================
    Section 6: Master Soundness Theorem
    ============================================================================ -/

/-- Theorem 41 (Master Soundness Theorem — E32 Stage1 `zedc run` Execution Dispatch):
    Combines fail-closed non-execution for all rejected programs, exact `exec_bin`
    necessity/uniqueness, exact POSIX `waitpid` decoding, and 8-bit exit-code bounds. -/
theorem claude_e32_stage1_run_dispatch_master_soundness
    (cfg : RunDispatchConfig) (prog : Stage1Program) (binId childWstatus : Nat) :
    (prog.parseErrors ≠ [] →
      invokedExecBin (dispatchStage1Run cfg prog binId childWstatus).trace = false) ∧
    (prog.unresolvedSymbols ≠ [] →
      invokedExecBin (dispatchStage1Run cfg prog binId childWstatus).trace = false) ∧
    (prog.typeErrors ≠ [] →
      invokedExecBin (dispatchStage1Run cfg prog binId childWstatus).trace = false) ∧
    (hasMainDecl prog.decls = false →
      invokedExecBin (dispatchStage1Run cfg prog binId childWstatus).trace = false) ∧
    (∀ c, c < 256 →
      waitStatusToExitCode (decodePosixWaitStatus (encodeExitStatus c)) = c) ∧
    (∀ s b, 1 ≤ s → s ≤ 126 →
      waitStatusToExitCode (decodePosixWaitStatus (encodeSignalStatus s b)) = 128 + s) ∧
    (dispatchStage1Run cfg prog binId childWstatus).exitCode < 256 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact (dispatch_parse_err_no_exec_bin cfg prog binId childWstatus h).1
  · intro h; exact (dispatch_unresolved_no_exec_bin cfg prog binId childWstatus h).1
  · intro h; exact (dispatch_type_err_no_exec_bin cfg prog binId childWstatus h).1
  · intro h; exact (dispatch_no_main_no_exec_bin cfg prog binId childWstatus h).1
  · intro c hc; exact waitStatusToExitCode_encode_exit_exact c hc
  · intro s b hlo hhi; exact waitStatusToExitCode_encode_signal_exact s hlo hhi b
  · exact dispatch_exitCode_always_bounded cfg prog binId childWstatus

/-! ============================================================================
    Section 7: Concrete Executable Witnesses (`decide` / `rfl`)
    ============================================================================ -/

def cfgStd : RunDispatchConfig :=
  { entryValid := true, targetSupported := true, denyWarnings := false, outputMode := .exitCode }

def cfgDenyWarn : RunDispatchConfig :=
  { entryValid := true, targetSupported := true, denyWarnings := true, outputMode := .exitCode }

def progValidMain : Stage1Program :=
  { entryFile         := "examples/hello.zed"
    parseErrors       := []
    unresolvedSymbols := []
    typeErrors        := []
    warnings          := []
    decls             := [.fnDecl "helper" 1 false, .fnDecl "main" 0 true]
    codegenOk         := true
    linkOk            := true }

def progParseErr : Stage1Program :=
  { progValidMain with parseErrors := ["unexpected token `;` at line 3"] }

def progUnresolvedErr : Stage1Program :=
  { progValidMain with unresolvedSymbols := ["E_RES_UNRESOLVED: missing_sym"] }

def progTypeErr : Stage1Program :=
  { progValidMain with typeErrors := ["expected int, found Utf8String"] }

def progNoMain : Stage1Program :=
  { progValidMain with decls := [.fnDecl "helper" 1 false, .constDecl "K"] }

def progMainBadArity : Stage1Program :=
  { progValidMain with decls := [.fnDecl "main" 2 true] }

def progWithWarning : Stage1Program :=
  { progValidMain with warnings := ["unused local variable `tmp`"] }

/-- Witness 1: Valid program exiting normally with status `0` (`wstatus = 0x0000`). -/
theorem witness_valid_exit_0 :
    let out := dispatchStage1Run cfgStd progValidMain 7 0x0000
    out.exitCode = 0 ∧ out.decodedWait = some (.exited 0) ∧
      invokedExecBin out.trace = true ∧ countExecBin out.trace = 1 := by
  decide

/-- Witness 2: Valid program exiting normally with status `42` (`wstatus = 0x2A00`). -/
theorem witness_valid_exit_42 :
    let out := dispatchStage1Run cfgStd progValidMain 7 0x2A00
    out.exitCode = 42 ∧ out.decodedWait = some (.exited 42) ∧
      invokedExecBin out.trace = true ∧ countExecBin out.trace = 1 := by
  decide

/-- Witness 3: Valid program killed by SIGKILL (`9`, `wstatus = 0x0009`) -> exit `137`. -/
theorem witness_valid_sigkill :
    let out := dispatchStage1Run cfgStd progValidMain 7 0x0009
    out.exitCode = 137 ∧ out.decodedWait = some (.signaled 9 false) ∧
      invokedExecBin out.trace = true := by
  decide

/-- Witness 4: Valid program killed by SIGSEGV + core dump (`11 | 0x80 = 0x008B`) -> exit `139`. -/
theorem witness_valid_sigsegv_coredump :
    let out := dispatchStage1Run cfgStd progValidMain 7 0x008B
    out.exitCode = 139 ∧ out.decodedWait = some (.signaled 11 true) ∧
      invokedExecBin out.trace = true := by
  decide

/-- Witness 5: Stopped child (`SIGSTOP = 19`, `wstatus = 0x137F`) -> `.stopped 19`, exit `147`. -/
theorem witness_valid_sigstop :
    let out := dispatchStage1Run cfgStd progValidMain 7 0x137F
    out.exitCode = 147 ∧ out.decodedWait = some (.stopped 19) ∧
      posixIfStopped 0x137F = true ∧ posixIfSignaled 0x137F = false := by
  decide

/-- Witness 6: Malformed raw wait word `0x00FF` fails closed to `.invalidRaw 0x00FF`, exit `1`. -/
theorem witness_malformed_wstatus_00ff :
    decodePosixWaitStatus 0x00FF = .invalidRaw 0x00FF ∧
      waitStatusToExitCode (decodePosixWaitStatus 0x00FF) = 1 := by
  decide

/-- Witness 7: Rejected parse, unresolved, type, no-main, and denied-warning programs
    NEVER invoke `exec_bin`. -/
theorem witness_all_rejected_never_exec_bin :
    invokedExecBin (dispatchStage1Run cfgStd progParseErr 7 0).trace = false ∧
    invokedExecBin (dispatchStage1Run cfgStd progUnresolvedErr 7 0).trace = false ∧
    invokedExecBin (dispatchStage1Run cfgStd progTypeErr 7 0).trace = false ∧
    invokedExecBin (dispatchStage1Run cfgStd progNoMain 7 0).trace = false ∧
    invokedExecBin (dispatchStage1Run cfgDenyWarn progWithWarning 7 0).trace = false ∧
    (dispatchStage1Run cfgStd progParseErr 7 0).rejectedAt = some .parse ∧
    (dispatchStage1Run cfgStd progUnresolvedErr 7 0).rejectedAt = some .resolve ∧
    (dispatchStage1Run cfgStd progTypeErr 7 0).rejectedAt = some .typeCheck ∧
    (dispatchStage1Run cfgStd progNoMain 7 0).rejectedAt = some .entryCheck := by
  decide

/-! ============================================================================
    Section 8: Negative Counterexample Theorems (Necessity of Every Gate & Mask)
    ============================================================================ -/

/-- Buggy dispatcher that omits the parse-error check before `exec_bin`. -/
def buggyDispatchSkipParse (cfg : RunDispatchConfig) (prog : Stage1Program) (binId : Nat)
    (childWstatus : Nat) : DispatchOutcome :=
  dispatchStage1Run cfg { prog with parseErrors := [] } binId childWstatus

/-- Buggy dispatcher that omits the unresolved-symbol check before `exec_bin`. -/
def buggyDispatchSkipUnresolved (cfg : RunDispatchConfig) (prog : Stage1Program) (binId : Nat)
    (childWstatus : Nat) : DispatchOutcome :=
  dispatchStage1Run cfg { prog with unresolvedSymbols := [] } binId childWstatus

/-- Buggy dispatcher that omits the type-error check before `exec_bin`. -/
def buggyDispatchSkipType (cfg : RunDispatchConfig) (prog : Stage1Program) (binId : Nat)
    (childWstatus : Nat) : DispatchOutcome :=
  dispatchStage1Run cfg { prog with typeErrors := [] } binId childWstatus

/-- Buggy dispatcher that omits the `main` entry-point check before `exec_bin`. -/
def buggyDispatchSkipNoMain (cfg : RunDispatchConfig) (prog : Stage1Program) (binId : Nat)
    (childWstatus : Nat) : DispatchOutcome :=
  dispatchStage1Run cfg { prog with decls := .fnDecl "main" 0 true :: prog.decls } binId childWstatus

/-- Buggy wait decoder that shifts right by 8 unconditionally without checking `WTERMSIG`. -/
def buggyWaitDecodeShiftOnly (wstatus : Nat) : Nat := (wstatus / 256) % 256

/-- Buggy wait decoder that masks `WTERMSIG` with `0xff` instead of `0x7f` (forgetting core bit). -/
def buggyWaitDecodeMaskFF (wstatus : Nat) : Nat := 128 + (wstatus % 256)

/-- Buggy wait decoder that treats `wstatus % 128 ≠ 0` as signaled without excluding `0x7f` (stopped). -/
def buggyWaitDecodeNoStopCheck (wstatus : Nat) : PosixWaitStatus :=
  let s := wstatus % 128
  if s == 0 then .exited ((wstatus / 256) % 256) else .signaled s ((wstatus / 128) % 2 == 1)

/-- Counterexample 1: Skipping the parse gate erroneously invokes `exec_bin` on `progParseErr`. -/
theorem counterexample_skip_parse_invokes_exec_bin :
    progParseErr.parseErrors ≠ [] ∧
      invokedExecBin (buggyDispatchSkipParse cfgStd progParseErr 1 0).trace = true := by
  decide

/-- Counterexample 2: Skipping the unresolved gate erroneously invokes `exec_bin` on
    `progUnresolvedErr`. -/
theorem counterexample_skip_unresolved_invokes_exec_bin :
    progUnresolvedErr.unresolvedSymbols ≠ [] ∧
      invokedExecBin (buggyDispatchSkipUnresolved cfgStd progUnresolvedErr 1 0).trace = true := by
  decide

/-- Counterexample 3: Skipping the typecheck gate erroneously invokes `exec_bin` on `progTypeErr`. -/
theorem counterexample_skip_type_invokes_exec_bin :
    progTypeErr.typeErrors ≠ [] ∧
      invokedExecBin (buggyDispatchSkipType cfgStd progTypeErr 1 0).trace = true := by
  decide

/-- Counterexample 4: Skipping the `main`-entry gate erroneously invokes `exec_bin` on `progNoMain`. -/
theorem counterexample_skip_no_main_invokes_exec_bin :
    hasMainDecl progNoMain.decls = false ∧
      invokedExecBin (buggyDispatchSkipNoMain cfgStd progNoMain 1 0).trace = true := by
  decide

/-- Counterexample 5: Naive `(wstatus >> 8) & 0xff` decoding misclassifies SIGKILL (`0x0009`)
    as exit status `0` (false success), whereas exact POSIX decoding yields `137`. -/
theorem counterexample_naive_shift_misclassifies_sigkill :
    buggyWaitDecodeShiftOnly 0x0009 = 0 ∧
      waitStatusToExitCode (decodePosixWaitStatus 0x0009) = 137 := by
  decide

/-- Counterexample 6: Masking `WTERMSIG` with `0xff` instead of `0x7f` corrupts SIGSEGV+coredump
    (`0x008B`) into exit code `267 ≥ 256`, whereas exact POSIX decoding yields `139 < 256`. -/
theorem counterexample_mask_ff_corrupts_coredump :
    buggyWaitDecodeMaskFF 0x008B = 267 ∧
      256 ≤ buggyWaitDecodeMaskFF 0x008B ∧
      waitStatusToExitCode (decodePosixWaitStatus 0x008B) = 139 := by
  decide

/-- Counterexample 7: Omitting the `WIFSTOPPED` (`0x7f`) exclusion misclassifies a `SIGSTOP`-stopped
    child (`0x137F`) as `.signaled 127 false` instead of `.stopped 19`. -/
theorem counterexample_no_stop_check_misclassifies_sigstop :
    buggyWaitDecodeNoStopCheck 0x137F = .signaled 127 false ∧
      decodePosixWaitStatus 0x137F = .stopped 19 := by
  decide

/-- Counterexample 8: A program defining only `main(a, b)` (invalid arity `2`) fails `hasMainDecl`
    and never invokes `exec_bin`. -/
theorem counterexample_wrong_main_arity_rejected :
    hasMainDecl progMainBadArity.decls = false ∧
      invokedExecBin (dispatchStage1Run cfgStd progMainBadArity 1 0).trace = false ∧
      (dispatchStage1Run cfgStd progMainBadArity 1 0).rejectedAt = some .entryCheck := by
  decide

end ZedVerify.W92.ClaudeE32Stage1RunDispatchSound
