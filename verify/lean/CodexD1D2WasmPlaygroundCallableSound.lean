/-
  Wave w72 — Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  CODEX D1/D2 — Playground WASM Export Callable Contract & Atomic API-Doc Directory Swap Protocol
  (`docs/site/runtime/playground_wasm.js`,
   `scripts/update_docs_site_release.sh`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexD1D2WasmPlaygroundCallableSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **CODEX D1 — Playground WASM Export & Callable Index Contract**:
       - Models WebAssembly module imports, linear memories, function table entries
         with callability metadata, and advertised exports (`WasmModule`, `WasmExport`,
         `WasmFuncEntry`, `WasmMemEntry`).
       - Enforces the exact D1 contract from `docs/site/runtime/playground_wasm.js`:
         zero unexpected imports (`imports = []`), duplicate-free export names,
         all 6 required playground ABI exports (`memory` as `.memory`; `alloc`,
         `dealloc`, `eval_zed`, `check_zed`, `format_zed` as `.func`), and
         in-bounds callable resolution for EVERY advertised export.
       - Proves that every advertised playground function export resolves to a valid,
         in-bounds, callable function index (`validateModuleContract_every_advertised_func_export_resolves`),
         and every required playground function and linear memory resolves cleanly.
       - Models the D1 artifact round-trip smoke gate (`format_zed`, `check_zed`,
         `eval_zed`, and negative `check_zed` rejecting `E_WASM_TRAP`), proving
         trap-freedom across all positive and negative smoke checks.

    2. **CODEX D2 — Atomic API-Doc Directory Swap & Partial-Tree Non-Exposure**:
       - Models the live site filesystem (`docs/site/api`, `docs/site/wasm/zed_playground.wasm`),
         private staging slots (`.api-stage.*`, `.zed_playground.stage.*`),
         rollback backup slots (`.api-old.*`, `.zed_playground.old.*`),
         failure quarantine slot (`.api-failed.*`), and `COMMIT_COMPLETE` flag.
       - Models every protocol step as a small-step transition system (`ProtocolStep`),
         proving the inductive invariant `SafePublishState` across arbitrary finite
         execution traces (`execTrace_never_exposes_partial_doc_tree`):
         NO partial (`DocTreeState.partialTree`) or unvalidated (`DocTreeState.complete _ false`)
         API-doc tree is EVER exposed in `liveApi` at any intermediate or final step,
         and `livePgWasm` always satisfies the D1 callable-export contract.
       - Proves all-or-nothing transaction commit on success and exact prior-state
         restoration with clean temporary/backup slots on any pre-commit abort
         (including mid-commit WASM swap failure after API directory swap).

    3. **Master Composition & Six Constructive Negative-Control Counterexamples**:
       - Composes D1 and D2 into `codex_d1_d2_playground_callable_and_atomic_doc_swap_sound`.
       - Proves 6 negative-control counterexample theorems showing that weakening any
         safety guard (out-of-bounds export index, non-callable function stub,
         unexpected WASI import, trapping negative check, in-place doc directory write,
         or unvalidated directory swap) immediately breaks safety.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexD1D2WasmPlaygroundCallableSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/CodexD1D2WasmPlaygroundCallableSound.lean
-/

namespace ZedVerify.CodexD1D2WasmPlaygroundCallableSound

/-! ## Section 1: CODEX D1 — WebAssembly Module, Export Table, and Callable Index Resolution -/

/-- WebAssembly external export/import descriptor kind. -/
inductive WasmExportKind where
  | func
  | memory
  | table
  | global
  deriving DecidableEq, Repr

/-- WebAssembly module import entry (`WebAssembly.Module.imports`). -/
structure WasmImport where
  modName : String
  fieldName : String
  kind : WasmExportKind
  deriving DecidableEq, Repr

/-- Defined function entry in a WebAssembly module's function index space. -/
structure WasmFuncEntry where
  paramCount : Nat
  resultCount : Nat
  callable : Bool
  deriving DecidableEq, Repr

/-- Defined linear memory entry in a WebAssembly module's memory index space. -/
structure WasmMemEntry where
  minPages : Nat
  live : Bool
  deriving DecidableEq, Repr

/-- Advertised WebAssembly export descriptor (`WebAssembly.Module.exports`). -/
structure WasmExport where
  name : String
  kind : WasmExportKind
  index : Nat
  deriving DecidableEq, Repr

/-- Self-contained model of a compiled `WebAssembly.Module` inspected by D1. -/
structure WasmModule where
  imports : List WasmImport
  funcs : List WasmFuncEntry
  memories : List WasmMemEntry
  exports : List WasmExport
  deriving DecidableEq, Repr

/-- Look up an advertised export by name. -/
def findExport (m : WasmModule) (name : String) : Option WasmExport :=
  m.exports.find? (fun e => e.name == name)

/-- Resolve a function index in a standalone (zero-import) module to a callable function entry. -/
def resolveCallableFunc (m : WasmModule) (idx : Nat) : Option WasmFuncEntry :=
  if m.imports.isEmpty then
    match m.funcs[idx]? with
    | some f => if f.callable then some f else none
    | none => none
  else
    none

/-- Resolve a memory index in a standalone (zero-import) module to a live linear memory. -/
def resolveLiveMemory (m : WasmModule) (idx : Nat) : Option WasmMemEntry :=
  if m.imports.isEmpty then
    match m.memories[idx]? with
    | some mem => if mem.live then some mem else none
    | none => none
  else
    none

/-- Exact 6 required playground ABI exports from `REQUIRED_PLAYGROUND_EXPORTS`
    in `docs/site/runtime/playground_wasm.js`. -/
def requiredPlaygroundExports : List (String × WasmExportKind) :=
  [ ("memory", .memory)
  , ("alloc", .func)
  , ("dealloc", .func)
  , ("eval_zed", .func)
  , ("check_zed", .func)
  , ("format_zed", .func)
  ]

/-- The 5 required callable playground function export names. -/
def requiredPlaygroundFnNames : List String :=
  ["alloc", "dealloc", "eval_zed", "check_zed", "format_zed"]

/-- Decidable check that all export names in a list are pairwise distinct. -/
def exportNamesUnique : List WasmExport → Bool
  | [] => true
  | e :: rest => !(rest.any (fun e' => e'.name == e.name)) && exportNamesUnique rest

/-- Decidable check that a single advertised export resolves to a valid target in `m`.
    Function exports MUST resolve to an in-bounds callable function index;
    memory exports MUST resolve to an in-bounds live memory index. -/
def exportTargetValid (m : WasmModule) (e : WasmExport) : Bool :=
  match e.kind with
  | .func => (resolveCallableFunc m e.index).isSome
  | .memory => (resolveLiveMemory m e.index).isSome
  | .table => true
  | .global => true

/-- Decidable check that a required `(name, kind)` pair is advertised with exact kind
    and resolves to a valid callable/live target. -/
def requiredExportSatisfied (m : WasmModule) (req : String × WasmExportKind) : Bool :=
  match findExport m req.1 with
  | some e => (e.kind == req.2) && exportTargetValid m e
  | none => false

/-- Complete D1 module-level ABI & callable-export contract (`validatePlaygroundWasmModule` +
    callable index-space verification). -/
def validateModuleContract (m : WasmModule) : Bool :=
  m.imports.isEmpty &&
  exportNamesUnique m.exports &&
  m.exports.all (exportTargetValid m) &&
  requiredPlaygroundExports.all (requiredExportSatisfied m)

/-! ### D1 Module Contract Soundness Theorems -/

theorem validateModuleContract_implies_zero_imports (m : WasmModule)
    (h : validateModuleContract m = true) :
    m.imports = [] := by
  unfold validateModuleContract at h
  simp only [Bool.and_eq_true] at h
  have hEmpty : m.imports.isEmpty = true := h.1.1.1
  cases himp : m.imports with
  | nil => rfl
  | cons x xs =>
    rw [himp] at hEmpty
    simp [List.isEmpty] at hEmpty

theorem resolveCallableFunc_some_iff (m : WasmModule) (idx : Nat) (f : WasmFuncEntry) :
    resolveCallableFunc m idx = some f ↔
      m.imports = [] ∧ idx < m.funcs.length ∧ m.funcs[idx]? = some f ∧ f.callable = true := by
  unfold resolveCallableFunc
  constructor
  · intro h
    split at h
    · rename_i hImp
      have hNil : m.imports = [] := by
        cases hm : m.imports with
        | nil => rfl
        | cons x xs => rw [hm] at hImp; simp [List.isEmpty] at hImp
      cases hget : m.funcs[idx]? with
      | none => rw [hget] at h; simp at h
      | some f' =>
        rw [hget] at h
        dsimp only at h
        split at h
        · rename_i hCall
          injection h with hEq
          subst hEq
          have hLt : idx < m.funcs.length := by
            by_cases hlt : idx < m.funcs.length
            · exact hlt
            · have hNone : m.funcs[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
              rw [hNone] at hget
              contradiction
          exact ⟨hNil, hLt, rfl, hCall⟩
        · contradiction
    · contradiction
  · rintro ⟨hNil, _, hGet, hCall⟩
    simp [hNil, hGet, hCall]

theorem resolveLiveMemory_some_iff (m : WasmModule) (idx : Nat) (mem : WasmMemEntry) :
    resolveLiveMemory m idx = some mem ↔
      m.imports = [] ∧ idx < m.memories.length ∧ m.memories[idx]? = some mem ∧ mem.live = true := by
  unfold resolveLiveMemory
  constructor
  · intro h
    split at h
    · rename_i hImp
      have hNil : m.imports = [] := by
        cases hm : m.imports with
        | nil => rfl
        | cons x xs => rw [hm] at hImp; simp [List.isEmpty] at hImp
      cases hget : m.memories[idx]? with
      | none => rw [hget] at h; simp at h
      | some mem' =>
        rw [hget] at h
        dsimp only at h
        split at h
        · rename_i hLive
          injection h with hEq
          subst hEq
          have hLt : idx < m.memories.length := by
            by_cases hlt : idx < m.memories.length
            · exact hlt
            · have hNone : m.memories[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
              rw [hNone] at hget
              contradiction
          exact ⟨hNil, hLt, rfl, hLive⟩
        · contradiction
    · contradiction
  · rintro ⟨hNil, _, hGet, hLive⟩
    simp [hNil, hGet, hLive]

/-- Core D1 Theorem 1: Every advertised function export in a validated playground module
    resolves to a valid, in-bounds, callable function index. -/
theorem validateModuleContract_every_advertised_func_export_resolves
    (m : WasmModule) (h : validateModuleContract m = true)
    (e : WasmExport) (he : e ∈ m.exports) (hk : e.kind = .func) :
    ∃ f : WasmFuncEntry,
      e.index < m.funcs.length ∧ m.funcs[e.index]? = some f ∧ f.callable = true := by
  unfold validateModuleContract at h
  simp only [Bool.and_eq_true] at h
  have hAll : m.exports.all (exportTargetValid m) = true := h.1.2
  rw [List.all_eq_true] at hAll
  have hValid : exportTargetValid m e = true := hAll e he
  unfold exportTargetValid at hValid
  rw [hk] at hValid
  cases hRes : resolveCallableFunc m e.index with
  | none => rw [hRes] at hValid; contradiction
  | some f =>
    have hSpec := (resolveCallableFunc_some_iff m e.index f).mp hRes
    exact ⟨f, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2⟩

/-- Core D1 Theorem 2: Every advertised memory export in a validated playground module
    resolves to a valid, in-bounds, live linear memory index. -/
theorem validateModuleContract_every_advertised_mem_export_resolves
    (m : WasmModule) (h : validateModuleContract m = true)
    (e : WasmExport) (he : e ∈ m.exports) (hk : e.kind = .memory) :
    ∃ mem : WasmMemEntry,
      e.index < m.memories.length ∧ m.memories[e.index]? = some mem ∧ mem.live = true := by
  unfold validateModuleContract at h
  simp only [Bool.and_eq_true] at h
  have hAll : m.exports.all (exportTargetValid m) = true := h.1.2
  rw [List.all_eq_true] at hAll
  have hValid : exportTargetValid m e = true := hAll e he
  unfold exportTargetValid at hValid
  rw [hk] at hValid
  cases hRes : resolveLiveMemory m e.index with
  | none => rw [hRes] at hValid; contradiction
  | some mem =>
    have hSpec := (resolveLiveMemory_some_iff m e.index mem).mp hRes
    exact ⟨mem, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2⟩

/-- Core D1 Theorem 3: Every required playground export `(name, kind)` is advertised
    with exact kind and resolves to its valid target. -/
theorem validateModuleContract_required_export_present
    (m : WasmModule) (h : validateModuleContract m = true)
    (req : String × WasmExportKind) (hreq : req ∈ requiredPlaygroundExports) :
    ∃ e : WasmExport,
      findExport m req.1 = some e ∧ e.kind = req.2 ∧ exportTargetValid m e = true := by
  unfold validateModuleContract at h
  simp only [Bool.and_eq_true] at h
  have hReqAll : requiredPlaygroundExports.all (requiredExportSatisfied m) = true := h.2
  rw [List.all_eq_true] at hReqAll
  have hSat : requiredExportSatisfied m req = true := hReqAll req hreq
  unfold requiredExportSatisfied at hSat
  cases hFind : findExport m req.1 with
  | none => rw [hFind] at hSat; contradiction
  | some e =>
    rw [hFind] at hSat
    simp only [Bool.and_eq_true, beq_iff_eq] at hSat
    exact ⟨e, rfl, hSat.1, hSat.2⟩

/-- Core D1 Theorem 4: Every required playground function (`alloc`, `dealloc`, `eval_zed`,
    `check_zed`, `format_zed`) resolves to a valid, in-bounds, callable function index. -/
theorem validateModuleContract_required_fn_callable
    (m : WasmModule) (h : validateModuleContract m = true)
    (fnName : String) (hfn : fnName ∈ requiredPlaygroundFnNames) :
    ∃ e : WasmExport, ∃ f : WasmFuncEntry,
      findExport m fnName = some e ∧
      e.kind = .func ∧
      e.index < m.funcs.length ∧
      m.funcs[e.index]? = some f ∧
      f.callable = true := by
  have hInReq : (fnName, WasmExportKind.func) ∈ requiredPlaygroundExports := by
    simp only [requiredPlaygroundFnNames, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨e, hFind, hKind, hValid⟩ :=
    validateModuleContract_required_export_present m h (fnName, .func) hInReq
  unfold exportTargetValid at hValid
  rw [hKind] at hValid
  cases hRes : resolveCallableFunc m e.index with
  | none => rw [hRes] at hValid; contradiction
  | some f =>
    have hSpec := (resolveCallableFunc_some_iff m e.index f).mp hRes
    exact ⟨e, f, hFind, hKind, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2⟩

/-- Core D1 Theorem 5: The required `"memory"` export resolves to a live linear memory. -/
theorem validateModuleContract_memory_live
    (m : WasmModule) (h : validateModuleContract m = true) :
    ∃ e : WasmExport, ∃ mem : WasmMemEntry,
      findExport m "memory" = some e ∧
      e.kind = .memory ∧
      e.index < m.memories.length ∧
      m.memories[e.index]? = some mem ∧
      mem.live = true := by
  have hInReq : ("memory", WasmExportKind.memory) ∈ requiredPlaygroundExports := by decide
  obtain ⟨e, hFind, hKind, hValid⟩ :=
    validateModuleContract_required_export_present m h ("memory", .memory) hInReq
  unfold exportTargetValid at hValid
  rw [hKind] at hValid
  cases hRes : resolveLiveMemory m e.index with
  | none => rw [hRes] at hValid; contradiction
  | some mem =>
    have hSpec := (resolveLiveMemory_some_iff m e.index mem).mp hRes
    exact ⟨e, mem, hFind, hKind, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2⟩

/-! ## Section 2: CODEX D1 — Smoke Round-Trip & Trap-Free Artifact Validation Gate -/

/-- Outcome of the 4-stage `validatePlaygroundWasmArtifact` smoke round-trip in
    `docs/site/runtime/playground_wasm.js`:
      1. `format_zed("main()->int=1+2;")`
      2. `check_zed(formatted)`
      3. `eval_zed(formatted)` == `"3"`
      4. `check_zed("x = 1 + \"oops\";")` cleanly rejects without `E_WASM_TRAP` -/
structure SmokeOutcome where
  formatOk : Bool
  formatTrapped : Bool
  formatCanonical : Bool
  checkOk : Bool
  checkTrapped : Bool
  checkDiagCount : Nat
  evalOk : Bool
  evalTrapped : Bool
  evalResultMatches : Bool
  negCheckOk : Bool
  negCheckTrapped : Bool
  negCheckDiagCount : Nat
  negCheckHasWasmTrapDiag : Bool
  deriving DecidableEq, Repr

/-- Decidable D1 smoke round-trip predicate rejecting traps on both positive and negative checks. -/
def smokeRoundTripValid (s : SmokeOutcome) : Bool :=
  s.formatOk && !s.formatTrapped && s.formatCanonical &&
  s.checkOk && !s.checkTrapped && (s.checkDiagCount == 0) &&
  s.evalOk && !s.evalTrapped && s.evalResultMatches &&
  !s.negCheckOk && !s.negCheckTrapped && (s.negCheckDiagCount > 0) && !s.negCheckHasWasmTrapDiag

/-- Full D1 candidate WASM promotion gate (`validatePlaygroundWasmArtifact`). -/
def validatePlaygroundArtifact (m : WasmModule) (s : SmokeOutcome) : Bool :=
  validateModuleContract m && smokeRoundTripValid s

theorem validatePlaygroundArtifact_trap_free (m : WasmModule) (s : SmokeOutcome)
    (h : validatePlaygroundArtifact m s = true) :
    s.formatTrapped = false ∧
    s.checkTrapped = false ∧
    s.evalTrapped = false ∧
    s.negCheckTrapped = false ∧
    s.negCheckHasWasmTrapDiag = false := by
  unfold validatePlaygroundArtifact smokeRoundTripValid at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hFT⟩, _⟩, _⟩, hCT⟩, _⟩, _⟩, hET⟩, _⟩, _⟩, hNT⟩, _⟩, hNTD⟩⟩
  exact ⟨hFT, hCT, hET, hNT, hNTD⟩

theorem validatePlaygroundArtifact_negative_check_clean (m : WasmModule) (s : SmokeOutcome)
    (h : validatePlaygroundArtifact m s = true) :
    s.negCheckOk = false ∧ s.negCheckDiagCount > 0 ∧ s.negCheckHasWasmTrapDiag = false := by
  unfold validatePlaygroundArtifact smokeRoundTripValid at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.2.1.1.1.2, h.2.1.2, h.2.2⟩

theorem validatePlaygroundArtifact_implies_all_exports_callable (m : WasmModule) (s : SmokeOutcome)
    (h : validatePlaygroundArtifact m s = true) :
    m.imports = [] ∧
    (∀ e ∈ m.exports, e.kind = .func →
      ∃ f, e.index < m.funcs.length ∧ m.funcs[e.index]? = some f ∧ f.callable = true) ∧
    (∀ fnName ∈ requiredPlaygroundFnNames,
      ∃ e f, findExport m fnName = some e ∧ e.kind = .func ∧
        e.index < m.funcs.length ∧ m.funcs[e.index]? = some f ∧ f.callable = true) := by
  have hMod : validateModuleContract m = true := by
    unfold validatePlaygroundArtifact at h
    exact (Bool.and_eq_true _ _).mp h |>.1
  exact ⟨ validateModuleContract_implies_zero_imports m hMod
        , fun e he hk => validateModuleContract_every_advertised_func_export_resolves m hMod e he hk
        , fun fn hfn => validateModuleContract_required_fn_callable m hMod fn hfn ⟩

/-! ## Section 3: CODEX D2 — Atomic API-Doc Directory Swap Protocol & Partial-Tree Non-Exposure -/

/-- State of an API documentation directory slot (`docs/site/api`, `.api-stage.*`, `.api-old.*`).
    - `absent`: directory does not exist.
    - `partialTree written total`: mid-generation partial tree (NEVER allowed in `liveApi`).
    - `complete genId validated`: complete generation tree `genId`, either unvalidated
      (`validated = false`) or having passed `validate_staged_api_docs` (`validated = true`). -/
inductive DocTreeState where
  | absent
  | partialTree (written : Nat) (total : Nat)
  | complete (genId : Nat) (validated : Bool)
  deriving DecidableEq, Repr

/-- Decidable predicate: a doc directory slot is clean for public exposure (either absent or
    a complete, validated tree — NEVER partial and NEVER unvalidated). -/
def DocTreeState.isCleanPublished : DocTreeState → Bool
  | .absent => true
  | .partialTree _ _ => false
  | .complete _ validated => validated

theorem DocTreeState.isCleanPublished_ne_partial (d : DocTreeState) (w t : Nat)
    (h : d.isCleanPublished = true) : d ≠ .partialTree w t := by
  intro heq
  rw [heq] at h
  contradiction

theorem DocTreeState.isCleanPublished_ne_unvalidated (d : DocTreeState) (g : Nat)
    (h : d.isCleanPublished = true) : d ≠ .complete g false := by
  intro heq
  rw [heq] at h
  contradiction

/-- Full filesystem state of `scripts/update_docs_site_release.sh` across live, staging,
    rollback-backup, and failure-quarantine slots. -/
structure SwapFsState where
  liveApi : DocTreeState
  stageApi : DocTreeState
  oldApi : DocTreeState
  failedApi : DocTreeState
  livePgWasm : Option WasmModule
  stagePgWasm : Option WasmModule
  oldPgWasm : Option WasmModule
  commitComplete : Bool
  deriving DecidableEq, Repr

/-- Initial state before a release update run, with all temporary/backup slots empty. -/
def SwapFsState.init (liveApi : DocTreeState) (livePg : Option WasmModule) : SwapFsState :=
  { liveApi := liveApi
    stageApi := .absent
    oldApi := .absent
    failedApi := .absent
    livePgWasm := livePg
    stagePgWasm := none
    oldPgWasm := none
    commitComplete := false }

/-- Predicate: all temporary staging, backup, and quarantine slots are empty. -/
def SwapFsState.tempsClean (st : SwapFsState) : Prop :=
  st.stageApi = .absent ∧
  st.oldApi = .absent ∧
  st.failedApi = .absent ∧
  st.stagePgWasm = none ∧
  st.oldPgWasm = none

/-- Helper: optional WASM module satisfies the D1 callable-export contract. -/
def optWasmValid : Option WasmModule → Bool
  | none => true
  | some m => validateModuleContract m

/-- Inductive safety invariant preserved at EVERY step of the D2 atomic swap protocol:
    1. `liveApi` is ALWAYS clean-published (never partial, never unvalidated).
    2. `oldApi` (rollback backup) is ALWAYS clean-published.
    3. `livePgWasm`, `stagePgWasm`, and `oldPgWasm` (whenever present) satisfy D1's
       `validateModuleContract` (zero imports + every advertised export callable). -/
def SafePublishState (st : SwapFsState) : Prop :=
  st.liveApi.isCleanPublished = true ∧
  st.oldApi.isCleanPublished = true ∧
  optWasmValid st.livePgWasm = true ∧
  optWasmValid st.stagePgWasm = true ∧
  optWasmValid st.oldPgWasm = true

/-- Small-step actions of the CODEX D2 atomic staging & swap protocol in
    `scripts/update_docs_site_release.sh`. -/
inductive ProtocolStep where
  /-- Write partial API doc files into private `API_STAGE` (never touches `liveApi`). -/
  | stageWritePartial (written : Nat) (total : Nat)
  /-- Finish generating all API doc files in `API_STAGE` (still unvalidated). -/
  | stageFinishDocs (genId : Nat)
  /-- Run `validate_staged_api_docs` on `API_STAGE` (requires non-empty HTML & zero broken links). -/
  | stageValidateDocs (auditOk : Bool)
  /-- Stage and validate candidate `zed_playground.wasm` via `validatePlaygroundArtifact`. -/
  | stageValidatePgWasm (cand : WasmModule) (smoke : SmokeOutcome)
  /-- Atomically swap validated `API_STAGE` into `liveApi`, backing up prior `liveApi` in `oldApi`. -/
  | atomicSwapApiDir (renameOk : Bool)
  /-- Atomically swap validated `PG_WASM_STAGE` into `livePgWasm`, backing up prior `livePgWasm`. -/
  | atomicSwapPgWasm (renameOk : Bool)
  /-- Mark `COMMIT_COMPLETE=1` and discard rollback backups. -/
  | markCommitComplete
  /-- Execute `EXIT`/`INT`/`TERM` `cleanup()` trap: delete staging slots and roll back if
      `COMMIT_COMPLETE == 0`. -/
  | cleanupTrap
  deriving DecidableEq, Repr

/-- Deterministic small-step operational semantics of `ProtocolStep`. -/
def execStep (st : SwapFsState) (step : ProtocolStep) : SwapFsState :=
  match step with
  | .stageWritePartial w t =>
    { st with stageApi := .partialTree w t }
  | .stageFinishDocs genId =>
    { st with stageApi := .complete genId false }
  | .stageValidateDocs auditOk =>
    match st.stageApi with
    | .complete genId false =>
      if auditOk then
        { st with stageApi := .complete genId true }
      else
        { st with stageApi := .absent }
    | _ => st
  | .stageValidatePgWasm cand smoke =>
    if validatePlaygroundArtifact cand smoke then
      { st with stagePgWasm := some cand }
    else
      { st with stagePgWasm := none }
  | .atomicSwapApiDir renameOk =>
    match st.stageApi with
    | .complete genId true =>
      if renameOk then
        { st with
          oldApi := st.liveApi
          liveApi := .complete genId true
          stageApi := .absent }
      else
        -- Rename failed: prior `liveApi` remains intact, `oldApi` cleared.
        { st with
          oldApi := .absent
          stageApi := .absent }
    | _ =>
      -- Pre-swap validation gate: refuse to swap absent, partial, or unvalidated stage!
      st
  | .atomicSwapPgWasm renameOk =>
    match st.stagePgWasm with
    | some cand =>
      if renameOk then
        { st with
          oldPgWasm := st.livePgWasm
          livePgWasm := some cand
          stagePgWasm := none }
      else
        -- Mid-commit WASM swap failed: immediately roll back `liveApi` from `oldApi` if present.
        let rolledApi :=
          match st.oldApi with
          | .absent => st.liveApi
          | prev => prev
        { st with
          liveApi := rolledApi
          oldApi := .absent
          stagePgWasm := none
          oldPgWasm := none }
    | none => st
  | .markCommitComplete =>
    { st with
      commitComplete := true
      oldApi := .absent
      failedApi := .absent
      oldPgWasm := none }
  | .cleanupTrap =>
    if st.commitComplete then
      { st with
        stageApi := .absent
        oldApi := .absent
        failedApi := .absent
        stagePgWasm := none
        oldPgWasm := none }
    else
      -- Rollback uncommitted transaction (`COMMIT_COMPLETE == 0`):
      -- restore `livePgWasm` from `oldPgWasm` and `liveApi` from `oldApi` (quarantining replaced dir).
      let restoredPg :=
        match st.oldPgWasm with
        | some prev => some prev
        | none => st.livePgWasm
      let restoredApi :=
        match st.oldApi with
        | .absent => st.liveApi
        | prev => prev
      { st with
        liveApi := restoredApi
        stageApi := .absent
        oldApi := .absent
        failedApi := .absent
        livePgWasm := restoredPg
        stagePgWasm := none
        oldPgWasm := none }

/-- Execute a finite trace of protocol steps. -/
def execTrace (st : SwapFsState) : List ProtocolStep → SwapFsState
  | [] => st
  | s :: rest => execTrace (execStep st s) rest

/-! ### D2 Inductive Safety & Trace Preservation Theorems -/

/-- Core D2 Theorem 1: Every single protocol step preserves `SafePublishState`. -/
theorem step_preserves_SafePublishState (st : SwapFsState) (step : ProtocolStep)
    (hSafe : SafePublishState st) :
    SafePublishState (execStep st step) := by
  rcases hSafe with ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
  cases step with
  | stageWritePartial w t =>
    exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
  | stageFinishDocs genId =>
    exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
  | stageValidateDocs auditOk =>
    dsimp only [execStep]
    cases st.stageApi with
    | absent => exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
    | partialTree _ _ => exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
    | complete g v =>
      cases v with
      | true => exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
      | false =>
        cases auditOk <;> exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
  | stageValidatePgWasm cand smoke =>
    dsimp only [execStep]
    split
    · rename_i hArt
      have hMod : validateModuleContract cand = true := by
        unfold validatePlaygroundArtifact at hArt
        exact (Bool.and_eq_true _ _).mp hArt |>.1
      exact ⟨hLiveApi, hOldApi, hLivePg, hMod, hOldPg⟩
    · exact ⟨hLiveApi, hOldApi, hLivePg, rfl, hOldPg⟩
  | atomicSwapApiDir renameOk =>
    dsimp only [execStep]
    cases st.stageApi with
    | absent => exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
    | partialTree _ _ => exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
    | complete g v =>
      cases v with
      | false => exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
      | true =>
        cases renameOk with
        | true => exact ⟨rfl, hLiveApi, hLivePg, hStagePg, hOldPg⟩
        | false => exact ⟨hLiveApi, rfl, hLivePg, hStagePg, hOldPg⟩
  | atomicSwapPgWasm renameOk =>
    dsimp only [execStep]
    cases hStPg : st.stagePgWasm with
    | none => exact ⟨hLiveApi, hOldApi, hLivePg, hStagePg, hOldPg⟩
    | some cand =>
      rw [hStPg] at hStagePg
      cases renameOk with
      | true => exact ⟨hLiveApi, hOldApi, hStagePg, rfl, hLivePg⟩
      | false =>
        have hRolled : (match st.oldApi with | .absent => st.liveApi | prev => prev).isCleanPublished = true := by
          cases hOld : st.oldApi with
          | absent => exact hLiveApi
          | partialTree _ _ => rw [hOld] at hOldApi; exact hOldApi
          | complete _ _ => rw [hOld] at hOldApi; exact hOldApi
        exact ⟨hRolled, rfl, hLivePg, rfl, rfl⟩
  | markCommitComplete =>
    exact ⟨hLiveApi, rfl, hLivePg, hStagePg, rfl⟩
  | cleanupTrap =>
    dsimp only [execStep]
    cases st.commitComplete with
    | true => exact ⟨hLiveApi, rfl, hLivePg, rfl, rfl⟩
    | false =>
      have hRestPg : optWasmValid (match st.oldPgWasm with | some prev => some prev | none => st.livePgWasm) = true := by
        cases hOldP : st.oldPgWasm with
        | none => exact hLivePg
        | some prev => rw [hOldP] at hOldPg; exact hOldPg
      have hRestApi : (match st.oldApi with | .absent => st.liveApi | prev => prev).isCleanPublished = true := by
        cases hOldA : st.oldApi with
        | absent => exact hLiveApi
        | partialTree _ _ => rw [hOldA] at hOldApi; exact hOldApi
        | complete _ _ => rw [hOldA] at hOldApi; exact hOldApi
      exact ⟨hRestApi, rfl, hRestPg, rfl, rfl⟩

/-- Core D2 Theorem 2: `SafePublishState` is preserved across ANY finite trace of protocol steps. -/
theorem execTrace_preserves_SafePublishState (st : SwapFsState) (steps : List ProtocolStep)
    (hSafe : SafePublishState st) :
    SafePublishState (execTrace st steps) := by
  induction steps generalizing st with
  | nil => exact hSafe
  | cons s rest ih =>
    exact ih (execStep st s) (step_preserves_SafePublishState st s hSafe)

/-- Core D2 Theorem 3 (No Partial or Unvalidated Doc Tree Ever Exposed):
    For ANY finite execution trace starting from a valid initial state, the published `liveApi`
    directory is NEVER a partial tree and NEVER an unvalidated tree. -/
theorem execTrace_never_exposes_partial_doc_tree
    (st : SwapFsState) (steps : List ProtocolStep) (hSafe : SafePublishState st) :
    (∀ w t : Nat, (execTrace st steps).liveApi ≠ .partialTree w t) ∧
    (∀ g : Nat, (execTrace st steps).liveApi ≠ .complete g false) := by
  have hFinal := execTrace_preserves_SafePublishState st steps hSafe
  have hClean : (execTrace st steps).liveApi.isCleanPublished = true := hFinal.1
  exact ⟨ fun w t => DocTreeState.isCleanPublished_ne_partial _ w t hClean
        , fun g => DocTreeState.isCleanPublished_ne_unvalidated _ g hClean ⟩

/-- Core D2 Theorem 4 (Published Playground WASM Always Callable Across Any Trace):
    For ANY finite execution trace starting from a valid initial state, if `livePgWasm = some m`,
    then `m` has zero imports and EVERY advertised function export in `m` resolves to a valid
    in-bounds callable index. -/
theorem execTrace_live_wasm_all_exports_callable
    (st : SwapFsState) (steps : List ProtocolStep) (hSafe : SafePublishState st)
    (m : WasmModule) (hLive : (execTrace st steps).livePgWasm = some m) :
    m.imports = [] ∧
    (∀ e ∈ m.exports, e.kind = .func →
      ∃ f, e.index < m.funcs.length ∧ m.funcs[e.index]? = some f ∧ f.callable = true) ∧
    (∀ fnName ∈ requiredPlaygroundFnNames,
      ∃ e f, findExport m fnName = some e ∧ e.kind = .func ∧
        e.index < m.funcs.length ∧ m.funcs[e.index]? = some f ∧ f.callable = true) := by
  have hFinal := execTrace_preserves_SafePublishState st steps hSafe
  have hOpt : optWasmValid (execTrace st steps).livePgWasm = true := hFinal.2.2.1
  rw [hLive] at hOpt
  have hMod : validateModuleContract m = true := hOpt
  exact ⟨ validateModuleContract_implies_zero_imports m hMod
        , fun e he hk => validateModuleContract_every_advertised_func_export_resolves m hMod e he hk
        , fun fn hfn => validateModuleContract_required_fn_callable m hMod fn hfn ⟩

/-! ### D2 Transaction Atomicity & Rollback Theorems -/

/-- Canonical happy-path release update trace (stage docs -> validate docs -> stage & validate
    WASM -> swap API dir -> swap WASM -> mark commit complete -> cleanup trap). -/
def releaseUpdateTrace (newGen : Nat) (cand : WasmModule) (smoke : SmokeOutcome)
    (docAuditOk : Bool) (apiSwapOk : Bool) (wasmSwapOk : Bool) : List ProtocolStep :=
  [ .stageWritePartial 1 3
  , .stageWritePartial 2 3
  , .stageFinishDocs newGen
  , .stageValidateDocs docAuditOk
  , .stageValidatePgWasm cand smoke
  , .atomicSwapApiDir apiSwapOk
  , .atomicSwapPgWasm wasmSwapOk
  , .markCommitComplete
  , .cleanupTrap
  ]

/-- Core D2 Theorem 5 (All-or-Nothing Commit on Success):
    When doc validation, WASM artifact validation, and both atomic renames succeed,
    the final state commits both `newGen` and `cand`, sets `commitComplete = true`,
    and leaves all temporary/backup slots clean. -/
theorem releaseUpdate_success_commits_atomically
    (priorApi : DocTreeState) (priorPg : Option WasmModule)
    (newGen : Nat) (cand : WasmModule) (smoke : SmokeOutcome)
    (hArt : validatePlaygroundArtifact cand smoke = true) :
    let final := execTrace (SwapFsState.init priorApi priorPg)
      (releaseUpdateTrace newGen cand smoke true true true)
    final.liveApi = .complete newGen true ∧
    final.livePgWasm = some cand ∧
    final.commitComplete = true ∧
    final.tempsClean := by
  simp [releaseUpdateTrace, execTrace, execStep, SwapFsState.init, SwapFsState.tempsClean, hArt]

/-- Core D2 Theorem 6 (Rollback on Mid-Commit WASM Rename Failure):
    If `atomicSwapApiDir` succeeds (moving `priorApi = .complete oldGen true` into `oldApi`
    and exposing `newGen`), and then `atomicSwapPgWasm` fails (`renameOk = false`) followed by
    `cleanupTrap` (without `markCommitComplete`), BOTH `liveApi` and `livePgWasm` are restored
    byte-for-byte to their exact prior values and all temporary/backup slots are cleaned. -/
theorem releaseUpdate_mid_commit_wasm_fail_rolls_back_exact
    (oldGen newGen : Nat) (priorPg : Option WasmModule)
    (cand : WasmModule) (smoke : SmokeOutcome)
    (hArt : validatePlaygroundArtifact cand smoke = true) :
    let abortTrace : List ProtocolStep :=
      [ .stageWritePartial 1 3
      , .stageFinishDocs newGen
      , .stageValidateDocs true
      , .stageValidatePgWasm cand smoke
      , .atomicSwapApiDir true
      , .atomicSwapPgWasm false
      , .cleanupTrap
      ]
    let final := execTrace (SwapFsState.init (.complete oldGen true) priorPg) abortTrace
    final.liveApi = .complete oldGen true ∧
    final.livePgWasm = priorPg ∧
    final.commitComplete = false ∧
    final.tempsClean := by
  simp [execTrace, execStep, SwapFsState.init, SwapFsState.tempsClean, hArt]

/-- Core D2 Theorem 7 (Pre-Swap Doc Validation Failure Leaves Live Site Untouched):
    If `validate_staged_api_docs` fails (`auditOk = false`), `liveApi` and `livePgWasm`
    remain identical to their initial state and `cleanupTrap` clears all temp slots. -/
theorem releaseUpdate_doc_audit_fail_preserves_live
    (priorApi : DocTreeState) (priorPg : Option WasmModule) (newGen : Nat) :
    let abortTrace : List ProtocolStep :=
      [ .stageWritePartial 1 3
      , .stageFinishDocs newGen
      , .stageValidateDocs false
      , .atomicSwapApiDir true
      , .cleanupTrap
      ]
    let final := execTrace (SwapFsState.init priorApi priorPg) abortTrace
    final.liveApi = priorApi ∧
    final.livePgWasm = priorPg ∧
    final.tempsClean := by
  simp [execTrace, execStep, SwapFsState.init, SwapFsState.tempsClean]

/-- Core D2 Theorem 8 (Pre-Swap WASM Validation Failure Leaves Live WASM Untouched):
    If `validatePlaygroundArtifact` fails, `stageValidatePgWasm` refuses to stage the candidate
    and `atomicSwapPgWasm` is a no-op, leaving `livePgWasm` identical to `priorPg`. -/
theorem releaseUpdate_wasm_audit_fail_preserves_live_wasm
    (priorApi : DocTreeState) (priorPg : Option WasmModule)
    (badCand : WasmModule) (smoke : SmokeOutcome)
    (hBad : validatePlaygroundArtifact badCand smoke = false) :
    let abortTrace : List ProtocolStep :=
      [ .stageValidatePgWasm badCand smoke
      , .atomicSwapPgWasm true
      , .cleanupTrap
      ]
    let final := execTrace (SwapFsState.init priorApi priorPg) abortTrace
    final.liveApi = priorApi ∧
    final.livePgWasm = priorPg ∧
    final.tempsClean := by
  simp [execTrace, execStep, SwapFsState.init, SwapFsState.tempsClean, hBad]

/-! ## Section 4: Master Composition Theorem (CODEX D1 + D2) -/

/-- Master Soundness Theorem uniting CODEX D1 and CODEX D2:
    Starting from any clean initial published state (`priorApi` clean-published,
    `priorPg` satisfying D1 if present):
    1. Across ANY arbitrary trace of protocol steps, no partial or unvalidated API-doc tree
       is ever exposed in `liveApi`, and any live playground WASM has zero imports and every
       advertised function export resolving to an in-bounds callable index.
    2. On a validated candidate `(cand, smoke)`, the full release update commits atomically
       with clean temp slots and guarantees every required playground export (`alloc`,
       `dealloc`, `eval_zed`, `check_zed`, `format_zed`, `memory`) resolves to a valid
       callable/live index with trap-free smoke checks. -/
theorem codex_d1_d2_playground_callable_and_atomic_doc_swap_sound
    (priorApi : DocTreeState) (priorPg : Option WasmModule)
    (hPriorApi : priorApi.isCleanPublished = true)
    (hPriorPg : optWasmValid priorPg = true)
    (steps : List ProtocolStep)
    (newGen : Nat) (cand : WasmModule) (smoke : SmokeOutcome)
    (hArt : validatePlaygroundArtifact cand smoke = true) :
    let st0 := SwapFsState.init priorApi priorPg
    let afterAny := execTrace st0 steps
    let afterCommit := execTrace st0 (releaseUpdateTrace newGen cand smoke true true true)
    -- (1) Trace-wide non-exposure of partial or unvalidated doc trees
    (∀ w t : Nat, afterAny.liveApi ≠ .partialTree w t) ∧
    (∀ g : Nat, afterAny.liveApi ≠ .complete g false) ∧
    -- (2) Atomic commit of validated doc tree and playground WASM with clean temp slots
    afterCommit.liveApi = .complete newGen true ∧
    afterCommit.livePgWasm = some cand ∧
    afterCommit.tempsClean ∧
    -- (3) Every advertised function export in the committed WASM resolves to a callable index
    cand.imports = [] ∧
    (∀ e ∈ cand.exports, e.kind = .func →
      ∃ f, e.index < cand.funcs.length ∧ cand.funcs[e.index]? = some f ∧ f.callable = true) ∧
    -- (4) Every required playground function resolves to a callable index
    (∀ fnName ∈ requiredPlaygroundFnNames,
      ∃ e f, findExport cand fnName = some e ∧ e.kind = .func ∧
        e.index < cand.funcs.length ∧ cand.funcs[e.index]? = some f ∧ f.callable = true) ∧
    -- (5) Trap-free smoke round-trip
    (smoke.formatTrapped = false ∧ smoke.checkTrapped = false ∧
     smoke.evalTrapped = false ∧ smoke.negCheckTrapped = false ∧
     smoke.negCheckHasWasmTrapDiag = false) := by
  have hSafe0 : SafePublishState (SwapFsState.init priorApi priorPg) :=
    ⟨hPriorApi, rfl, hPriorPg, rfl, rfl⟩
  have hNoPartial := execTrace_never_exposes_partial_doc_tree _ steps hSafe0
  have hCommit := releaseUpdate_success_commits_atomically priorApi priorPg newGen cand smoke hArt
  have hCall := validatePlaygroundArtifact_implies_all_exports_callable cand smoke hArt
  have hNoTrap := validatePlaygroundArtifact_trap_free cand smoke hArt
  exact ⟨ hNoPartial.1
        , hNoPartial.2
        , hCommit.1
        , hCommit.2.1
        , hCommit.2.2.2
        , hCall.1
        , hCall.2.1
        , hCall.2.2
        , hNoTrap ⟩

/-! ## Section 5: Concrete Decidable Witnesses & 6 Negative-Control Counterexample Theorems -/

/-- Concrete valid standalone `zed_playground.wasm` model with 0 imports, 1 live memory,
    5 callable required functions, and 1 additional callable helper export. -/
def validPlaygroundModule : WasmModule :=
  { imports := []
    funcs :=
      [ { paramCount := 1, resultCount := 1, callable := true } -- 0: alloc
      , { paramCount := 2, resultCount := 0, callable := true } -- 1: dealloc
      , { paramCount := 2, resultCount := 1, callable := true } -- 2: eval_zed
      , { paramCount := 2, resultCount := 1, callable := true } -- 3: check_zed
      , { paramCount := 2, resultCount := 1, callable := true } -- 4: format_zed
      , { paramCount := 0, resultCount := 1, callable := true } -- 5: abi_version
      ]
    memories :=
      [ { minPages := 16, live := true } ]
    exports :=
      [ { name := "memory", kind := .memory, index := 0 }
      , { name := "alloc", kind := .func, index := 0 }
      , { name := "dealloc", kind := .func, index := 1 }
      , { name := "eval_zed", kind := .func, index := 2 }
      , { name := "check_zed", kind := .func, index := 3 }
      , { name := "format_zed", kind := .func, index := 4 }
      , { name := "abi_version", kind := .func, index := 5 }
      ] }

/-- Concrete passing D1 smoke round-trip outcome. -/
def validSmokeOutcome : SmokeOutcome :=
  { formatOk := true
    formatTrapped := false
    formatCanonical := true
    checkOk := true
    checkTrapped := false
    checkDiagCount := 0
    evalOk := true
    evalTrapped := false
    evalResultMatches := true
    negCheckOk := false
    negCheckTrapped := false
    negCheckDiagCount := 1
    negCheckHasWasmTrapDiag := false }

/-- Positive Witness: `validPlaygroundModule` + `validSmokeOutcome` passes D1 validation and
    commits cleanly through the D2 atomic swap protocol. -/
theorem positive_witness_valid_playground_commits :
    validatePlaygroundArtifact validPlaygroundModule validSmokeOutcome = true ∧
    (execTrace (SwapFsState.init (.complete 1 true) none)
      (releaseUpdateTrace 2 validPlaygroundModule validSmokeOutcome true true true)).liveApi =
      .complete 2 true ∧
    (execTrace (SwapFsState.init (.complete 1 true) none)
      (releaseUpdateTrace 2 validPlaygroundModule validSmokeOutcome true true true)).livePgWasm =
      some validPlaygroundModule := by
  decide

/-- Negative Control 1 (Out-of-Bounds Export Index):
    A module advertising `eval_zed` at out-of-bounds index `99` fails callable resolution
    (`resolveCallableFunc = none`) and is strictly rejected by `validateModuleContract`. -/
def badModOutOfBoundsExport : WasmModule :=
  { validPlaygroundModule with
    exports :=
      [ { name := "memory", kind := .memory, index := 0 }
      , { name := "alloc", kind := .func, index := 0 }
      , { name := "dealloc", kind := .func, index := 1 }
      , { name := "eval_zed", kind := .func, index := 99 }
      , { name := "check_zed", kind := .func, index := 3 }
      , { name := "format_zed", kind := .func, index := 4 }
      ] }

theorem neg1_dangling_export_index_rejected :
    resolveCallableFunc badModOutOfBoundsExport 99 = none ∧
    validateModuleContract badModOutOfBoundsExport = false ∧
    validatePlaygroundArtifact badModOutOfBoundsExport validSmokeOutcome = false := by
  decide

/-- Negative Control 2 (Non-Callable Function Stub):
    A module advertising `check_zed` at in-bounds index `3` where `callable = false`
    fails callable resolution and is strictly rejected by `validateModuleContract`. -/
def badModNonCallableStub : WasmModule :=
  { validPlaygroundModule with
    funcs :=
      [ { paramCount := 1, resultCount := 1, callable := true }
      , { paramCount := 2, resultCount := 0, callable := true }
      , { paramCount := 2, resultCount := 1, callable := true }
      , { paramCount := 2, resultCount := 1, callable := false } -- non-callable stub!
      , { paramCount := 2, resultCount := 1, callable := true }
      , { paramCount := 0, resultCount := 1, callable := true }
      ] }

theorem neg2_noncallable_export_stub_rejected :
    resolveCallableFunc badModNonCallableStub 3 = none ∧
    validateModuleContract badModNonCallableStub = false ∧
    validatePlaygroundArtifact badModNonCallableStub validSmokeOutcome = false := by
  decide

/-- Negative Control 3 (Unexpected WASI Import):
    A module carrying an unexpected `wasi_snapshot_preview1.fd_write` import (which shifts
    the WASM function index space and breaks zero-import browser instantiation) is strictly
    rejected by `validateModuleContract`. -/
def badModUnexpectedImport : WasmModule :=
  { validPlaygroundModule with
    imports :=
      [ { modName := "wasi_snapshot_preview1", fieldName := "fd_write", kind := .func } ] }

theorem neg3_unexpected_wasi_import_rejected :
    validateModuleContract badModUnexpectedImport = false ∧
    validatePlaygroundArtifact badModUnexpectedImport validSmokeOutcome = false := by
  decide

/-- Negative Control 4 (Trapping Negative Smoke Check):
    A module passing `validateModuleContract` whose negative `check_zed` test triggers a
    WASM trap (`E_WASM_TRAP`) is strictly rejected by `validatePlaygroundArtifact`, proving
    the trap guard on negative checks cannot be weakened. -/
def badSmokeTrappedNegCheck : SmokeOutcome :=
  { validSmokeOutcome with
    negCheckTrapped := true
    negCheckHasWasmTrapDiag := true }

theorem neg4_trapping_negative_check_rejected :
    validateModuleContract validPlaygroundModule = true ∧
    smokeRoundTripValid badSmokeTrappedNegCheck = false ∧
    validatePlaygroundArtifact validPlaygroundModule badSmokeTrappedNegCheck = false := by
  decide

/-- Negative Control 5 (Weakened D2 Guard — Direct In-Place Doc Write):
    If the staging directory guard is weakened to write directly into `liveApi` instead of
    `stageApi`, a single write immediately exposes a partial doc tree in `liveApi` and
    violates `isCleanPublished`. -/
def brokenInPlaceDocWrite (st : SwapFsState) (written total : Nat) : SwapFsState :=
  { st with liveApi := .partialTree written total }

theorem neg5_in_place_doc_write_exposes_partial_tree :
    let st0 := SwapFsState.init (.complete 1 true) (some validPlaygroundModule)
    let stBroken := brokenInPlaceDocWrite st0 1 10
    st0.liveApi.isCleanPublished = true ∧
    stBroken.liveApi = .partialTree 1 10 ∧
    stBroken.liveApi.isCleanPublished = false := by
  decide

/-- Negative Control 6 (Weakened D2 Guard — Swapping Unvalidated Stage):
    If the pre-swap validation guard (`validated = true`) is weakened so `atomicSwapApiDir`
    swaps an unvalidated staged tree into `liveApi`, it immediately exposes `.complete 2 false`
    in `liveApi` and violates `isCleanPublished`. -/
def brokenUnvalidatedSwap (st : SwapFsState) : SwapFsState :=
  match st.stageApi with
  | .complete genId _ =>
    { st with oldApi := st.liveApi, liveApi := .complete genId false, stageApi := .absent }
  | _ => st

theorem neg6_unvalidated_swap_exposes_unvalidated_tree :
    let st0 := SwapFsState.init (.complete 1 true) (some validPlaygroundModule)
    let stStaged := execStep st0 (.stageFinishDocs 2)
    let stBroken := brokenUnvalidatedSwap stStaged
    stStaged.liveApi.isCleanPublished = true ∧
    stBroken.liveApi = .complete 2 false ∧
    stBroken.liveApi.isCleanPublished = false := by
  decide

end ZedVerify.CodexD1D2WasmPlaygroundCallableSound

/-! ## Section 6: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.validateModuleContract_every_advertised_func_export_resolves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.validateModuleContract_every_advertised_func_export_resolves

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.validateModuleContract_required_fn_callable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.validateModuleContract_required_fn_callable

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.validatePlaygroundArtifact_implies_all_exports_callable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.validatePlaygroundArtifact_implies_all_exports_callable

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.execTrace_never_exposes_partial_doc_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.execTrace_never_exposes_partial_doc_tree

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.execTrace_live_wasm_all_exports_callable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.execTrace_live_wasm_all_exports_callable

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.releaseUpdate_success_commits_atomically' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.releaseUpdate_success_commits_atomically

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.releaseUpdate_mid_commit_wasm_fail_rolls_back_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.releaseUpdate_mid_commit_wasm_fail_rolls_back_exact

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.codex_d1_d2_playground_callable_and_atomic_doc_swap_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.codex_d1_d2_playground_callable_and_atomic_doc_swap_sound

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.neg1_dangling_export_index_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.neg1_dangling_export_index_rejected

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.neg5_in_place_doc_write_exposes_partial_tree' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.neg5_in_place_doc_write_exposes_partial_tree

/-- info: 'ZedVerify.CodexD1D2WasmPlaygroundCallableSound.neg6_unvalidated_swap_exposes_unvalidated_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexD1D2WasmPlaygroundCallableSound.neg6_unvalidated_swap_exposes_unvalidated_tree
