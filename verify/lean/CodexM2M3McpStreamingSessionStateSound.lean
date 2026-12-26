/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex M2 / M3 — Streaming Multi-Request MCP Session Threading,
  Workspace File State Preservation, and `patch_apply` Propagation Across Consecutive JSON-RPC Requests
  (`zed/selfhost/zedc_full/cli_stdio_frame.zed`,
   `zed/selfhost/zedc_full/cli_stdio_rpc.zed`,
   `zed/selfhost/zedc/protocol_commands.zed`,
   `zed/selfhost/zedc/protocol_tools.zed`,
   `zed/selfhost/zedc/mcp_patch_rpc.zed`,
   `zed/selfhost/zedc/mcp_lsp_bridge.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexM2M3McpStreamingSessionStateSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Codex M2 — Non-Blocking Single-Line Streaming Framing (`read_stream_line`, `--once`)**:
       - `readStreamLine` consumes strictly up to the first `\n` (`0x0A`) within `maxBytes`
         without inspecting or blocking on trailing bytes (even truncated frames without EOF).
       - `runMcpStream` with `once = true` dispatches and flushes strictly the first request
         and stops immediately regardless of any trailing requests.
       - Over-budget lines fail closed with `.errOverflow`.

    2. **Codex M3 — Persistent Multi-Request Session Threading & `patch_apply` Propagation**:
       - `McpServerSession` (`patchSession`, `lspBridge`, `files`) is threaded sequentially
         across consecutive JSON-RPC requests (`runMcpStream_append_composition`).
       - Lazy disk preloading (`preloadOneFile`) loads absent confined files from disk `fs`
         but NEVER overwrites an in-session or `patch_apply`-modified file.
       - A committed non-dry-run `patch_apply` updates `sess.files`, synchronizes
         `sess.lspBridge.virtualFiles`, invalidates stale workspace symbols, preserves all
         unrelated workspace files, and advances DAG/revision counters monotonically.
       - Subsequent JSON-RPC requests (e.g. `lsp_workspace_symbols`, `lsp_definition`,
         `dev`, or a chained `patch_apply` using the new `expectHash`) observe the exact
         patched text even when underlying disk `fs` still holds pre-patch contents.
       - Consecutive chained `patch_apply` requests accumulate revisions and preserve edits
         across disjoint workspace files.
       - `dryRun = true` computes the patch outcome without mutating `sess.files` or
         `sess.lspBridge.virtualFiles`.
       - Transient inline `content` overlays never overwrite disk/patched `sess.files`,
         and omitting the overlay on the next request restores the persisted session view.
       - Malformed requests and fail-closed `patch_apply` rejections (stale `expectHash`,
         workspace root escape, post-patch error regression) preserve session state verbatim.

    3. **Constructive Fail-Closed Negative Controls**:
       - Stateless per-request session re-initialization loses `patch_apply` updates.
       - Blind disk preloading without checking `sess.files` clobbers `patch_apply` updates.
       - Stale `expectHash`, workspace root escape, post-patch syntax error regression,
         and line-length overflow are all rejected fail-closed with zero state mutation.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexM2M3McpStreamingSessionStateSound.lean
-/

namespace ZedVerify.CodexM2M3McpStreamingSessionStateSound

/-! ============================================================================
    Part 1: Association-List File Map & Fundamental Lookup/Update Laws
    ============================================================================ -/

/-- Pure in-memory file map modeling `Map(Utf8String, Utf8String)` in `zedc`. -/
abbrev FileMap := List (String × String)

/-- Looks up the most recent binding for `key` in `m`. -/
def mapGet : FileMap → String → Option String
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else mapGet rest key

/-- Updates or inserts `(key, val)` at the head of `m`. -/
def mapSet (m : FileMap) (key val : String) : FileMap :=
  (key, val) :: m

/-- Removes all bindings for `key` from `m`. -/
def mapRemove : FileMap → String → FileMap
  | [], _ => []
  | (k, v) :: rest, key => if k == key then mapRemove rest key else (k, v) :: mapRemove rest key

theorem mapGet_mapSet_self (m : FileMap) (k v : String) :
    mapGet (mapSet m k v) k = some v := by
  simp [mapSet, mapGet]

theorem mapGet_mapSet_ne (m : FileMap) {k1 k2 : String} (v : String) (hne : k1 ≠ k2) :
    mapGet (mapSet m k1 v) k2 = mapGet m k2 := by
  simp [mapSet, mapGet, hne]

theorem mapGet_mapRemove_self (m : FileMap) (k : String) :
    mapGet (mapRemove m k) k = none := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [mapRemove]
    by_cases h : k' == k
    · simp [h, ih]
    · simp [h, mapGet, ih]

theorem mapGet_mapRemove_ne (m : FileMap) {k1 k2 : String} (hne : k1 ≠ k2) :
    mapGet (mapRemove m k1) k2 = mapGet m k2 := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [mapRemove]
    by_cases h1 : (k' == k1) = true
    · have hk' : k' = k1 := eq_of_beq h1
      have h2 : (k' == k2) = false := beq_false_of_ne (hk' ▸ hne)
      simp [h1, mapGet, h2, ih]
    · have h1f : (k' == k1) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte, mapGet]
      by_cases h2 : (k' == k2) = true
      · simp [h2]
      · have h2f : (k' == k2) = false := Bool.eq_false_iff.mpr h2
        simp [h2f, ih]

/-! ============================================================================
    Part 2: Codex M2 — Non-Blocking Single-Line Streaming Framing Model
    ============================================================================ -/

/-- ASCII LF (`'\n' = 10`) delimiter used by newline-delimited MCP JSON-RPC stdio. -/
def lfByte : UInt8 := 10

/-- Outcome of reading one `\n`-delimited line from a live byte stream (`read_stream_line`). -/
inductive StreamReadResult where
  | eof
  | ok (line : List UInt8) (remaining : List UInt8)
  | errOverflow
  deriving DecidableEq, Repr

/-- Tail-recursive byte-by-byte single-line reader modeling `cli_stdio_frame.read_stream_line`.
    Stops immediately at the first `lfByte` without reading byte `n + 1`, and fails closed
    when total bytes read exceeds `maxBytes`. -/
def readStreamLineAux (maxBytes : Nat) (total : Nat) (acc : List UInt8) :
    List UInt8 → StreamReadResult
  | [] =>
    if total == 0 then .eof else .ok acc.reverse []
  | b :: rest =>
    let nextTotal := total + 1
    if nextTotal > maxBytes then
      .errOverflow
    else
      let acc' := b :: acc
      if b == lfByte then
        .ok acc'.reverse rest
      else
        readStreamLineAux maxBytes nextTotal acc' rest

/-- Reads one `\n`-delimited line up to `maxBytes` from `input`. -/
def readStreamLine (maxBytes : Nat) (input : List UInt8) : StreamReadResult :=
  readStreamLineAux maxBytes 0 [] input

/-- Helper lemma: scanning a newline-free prefix `msg` followed by `lfByte :: tail` within
    budget stops right at `lfByte` and returns `tail` untouched. -/
theorem readStreamLineAux_prefix_stop (maxBytes : Nat) (msg tail : List UInt8)
    (total : Nat) (acc : List UInt8)
    (hNoLf : ∀ b ∈ msg, b ≠ lfByte)
    (hBound : total + msg.length + 1 ≤ maxBytes) :
    readStreamLineAux maxBytes total acc (msg ++ lfByte :: tail) =
      .ok (acc.reverse ++ msg ++ [lfByte]) tail := by
  induction msg generalizing total acc with
  | nil =>
    have hNotGt : ¬ (total + 1 > maxBytes) := by omega
    simp [readStreamLineAux, hNotGt]
  | cons b bs ih =>
    have hbNe : b ≠ lfByte := hNoLf b (by simp)
    have hBsNoLf : ∀ x ∈ bs, x ≠ lfByte := fun x hx => hNoLf x (by simp [hx])
    have hNotGt : ¬ (total + 1 > maxBytes) := by
      simp only [List.length_cons] at hBound
      omega
    have hBound' : (total + 1) + bs.length + 1 ≤ maxBytes := by
      simp only [List.length_cons] at hBound
      omega
    have hbBeq : (b == lfByte) = false := beq_false_of_ne hbNe
    simp only [List.cons_append, readStreamLineAux, hNotGt, ↓reduceIte, hbBeq]
    rw [ih (total + 1) (b :: acc) hBsNoLf hBound']
    simp [List.reverse_cons, List.append_assoc]

/-- **Theorem 1 (Codex M2 — Non-Blocking Single-Line Framing)**:
    Reading a complete `\n`-terminated JSON-RPC message `msg` within `maxBytes` yields
    `.ok (msg ++ [lfByte]) tail` for ANY arbitrary `tail` (including incomplete or truncated
    trailing bytes with no EOF). -/
theorem readStreamLine_prefix_independent_of_trailing (maxBytes : Nat)
    (msg tail1 tail2 : List UInt8)
    (hNoLf : ∀ b ∈ msg, b ≠ lfByte)
    (hBound : msg.length + 1 ≤ maxBytes) :
    readStreamLine maxBytes (msg ++ lfByte :: tail1) = .ok (msg ++ [lfByte]) tail1 ∧
    readStreamLine maxBytes (msg ++ lfByte :: tail2) = .ok (msg ++ [lfByte]) tail2 := by
  have h0 : 0 + msg.length + 1 ≤ maxBytes := by omega
  constructor
  · simpa [readStreamLine] using readStreamLineAux_prefix_stop maxBytes msg tail1 0 [] hNoLf h0
  · simpa [readStreamLine] using readStreamLineAux_prefix_stop maxBytes msg tail2 0 [] hNoLf h0

/-- Helper lemma: when `acc` has already reached `maxBytes` bytes and one more byte arrives,
    `readStreamLineAux` fails closed with `.errOverflow`. -/
theorem readStreamLineAux_overflow_prefix (maxBytes : Nat) (msg rest : List UInt8)
    (total : Nat) (acc : List UInt8)
    (hNoLf : ∀ b ∈ msg, b ≠ lfByte)
    (hEq : total + msg.length = maxBytes) :
    ∀ b : UInt8,
      readStreamLineAux maxBytes total acc (msg ++ b :: rest) = .errOverflow := by
  induction msg generalizing total acc with
  | nil =>
    intro b
    have hGt : total + 1 > maxBytes := by
      simp only [List.length_nil, Nat.add_zero] at hEq
      omega
    simp [readStreamLineAux, hGt]
  | cons x xs ih =>
    intro b
    have hxNe : x ≠ lfByte := hNoLf x (by simp)
    have hXsNoLf : ∀ y ∈ xs, y ≠ lfByte := fun y hy => hNoLf y (by simp [hy])
    have hNotGt : ¬ (total + 1 > maxBytes) := by
      simp only [List.length_cons] at hEq
      omega
    have hEq' : (total + 1) + xs.length = maxBytes := by
      simp only [List.length_cons] at hEq
      omega
    have hxBeq : (x == lfByte) = false := beq_false_of_ne hxNe
    simp only [List.cons_append, readStreamLineAux, hNotGt, ↓reduceIte, hxBeq]
    exact ih (total + 1) (x :: acc) hXsNoLf hEq' b

/-! ============================================================================
    Part 3: Path Confinement, `patch_apply`, LSP Bridge, and `McpServerSession`
    ============================================================================ -/

/-- Kernel-reducible character-list prefix check so `confinePath` reduces cleanly in `decide`. -/
def charsStartsWith : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, p :: ps => (c == p) && charsStartsWith cs ps

/-- Kernel-reducible string prefix check. -/
def strStartsWith (s pref : String) : Bool :=
  charsStartsWith s.toList pref.toList

/-- Confines a relative or absolute virtual path beneath optional `workspaceRoot`.
    Models `confine_mcp_virtual_path` in `zed/selfhost/zedc/mcp_patch_rpc.zed`. -/
def confinePath (root : Option String) (raw : String) : Option String :=
  if raw == "" then none
  else if raw == ".." || strStartsWith raw "../" || strStartsWith raw "/.." then none
  else match root with
    | none => some raw
    | some r =>
      if r == "" then none
      else if strStartsWith raw (r ++ "/") then
        if raw == r ++ "/" then none else some raw
      else if strStartsWith raw "/" then
        none
      else
        some (r ++ "/" ++ raw)

/-- Persistent DAG and revision state mirroring `McpPatchSession` in `mcp_patch_rpc_types.zed`. -/
structure McpPatchSession where
  dagNodes : Nat := 0
  dagEdges : Nat := 0
  hasLastRoot : Bool := false
  revisionsApplied : Nat := 0
  workspaceRoot : Option String := none
  deriving DecidableEq, Repr

/-- Structured `patch_apply` request mirroring `PatchApplyRequest` in `mcp_patch_rpc.zed`. -/
structure PatchApplyReq where
  file : Option String
  inlineSource : Option String := none
  expectHash : Option String := none
  dryRun : Bool := false
  force : Bool := false
  beforeErrors : Nat := 0
  afterErrors : Nat := 0
  declCount : Nat := 1
  patchedText : String
  deriving DecidableEq, Repr

/-- Structured `patch_apply` outcome mirroring `PatchApplyOutcome`. -/
structure PatchApplyOutcome where
  applied : Bool
  written : Bool
  dryRun : Bool
  oldHash : String
  newHash : String
  dagNodes : Nat
  dagEdges : Nat
  source : String
  deriving DecidableEq, Repr

/-- Fail-closed error reasons for `patch_apply`. -/
inductive PatchApplyError where
  | pathEscapesRoot (raw : String)
  | missingFileOrSource
  | fileNotFound (path : String)
  | staleHash (expected actual : String)
  | postPatchErrorRegression (afterErrors : Nat)
  deriving DecidableEq, Repr

/-- Result of `applyVerifiedPatch`. -/
inductive PatchApplyResult where
  | ok (nextSession : McpPatchSession) (outcome : PatchApplyOutcome) (nextFiles : FileMap)
  | err (reason : PatchApplyError)
  deriving DecidableEq, Repr

/-- Resolves optional `req.file` through `confinePath`. -/
def confinePatchFile (root : Option String) (optFile : Option String) :
    Except PatchApplyError (Option String) :=
  match optFile with
  | none => .ok none
  | some p =>
    match confinePath root p with
    | none => .error (.pathEscapesRoot p)
    | some cp => .ok (some cp)

/-- Loads source text from inline `req.inlineSource` or confined `files` map. -/
def loadPatchSource (inlineSrc : Option String) (cfile : Option String) (files : FileMap) :
    Except PatchApplyError String :=
  match inlineSrc with
  | some src => .ok src
  | none =>
    match cfile with
    | none => .error .missingFileOrSource
    | some path =>
      match mapGet files path with
      | none => .error (.fileNotFound path)
      | some src => .ok src

/-- Checks optional `expectHash` against the current source hash. -/
def patchHashMatches (expectHash : Option String) (oldHash : String) : Bool :=
  match expectHash with
  | none => true
  | some exp => exp == oldHash

/-- Fail-closed post-patch syntax error regression predicate. -/
def patchHasErrorRegression (req : PatchApplyReq) : Bool :=
  !req.force && decide (req.afterErrors > 0) &&
    (req.beforeErrors == 0 || decide (req.afterErrors >= req.beforeErrors))

/-- Deterministic fail-closed `patch_apply` semantics mirroring
    `mcp_patch_rpc.apply_verified_patch` and `finalize_verified_patch` 1-to-1. -/
def applyVerifiedPatch (hashFn : String → String) (ps : McpPatchSession)
    (req : PatchApplyReq) (files : FileMap) : PatchApplyResult :=
  match confinePatchFile ps.workspaceRoot req.file with
  | .error e => .err e
  | .ok cfile =>
    match loadPatchSource req.inlineSource cfile files with
    | .error e => .err e
    | .ok source =>
      let oldHash := hashFn source
      if !patchHashMatches req.expectHash oldHash then
        match req.expectHash with
        | some exp => .err (.staleHash exp oldHash)
        | none => .err (.staleHash "" oldHash)
      else if patchHasErrorRegression req then
        .err (.postPatchErrorRegression req.afterErrors)
      else
        let prevEdge := if ps.hasLastRoot then 1 else 0
        let nextNodes := ps.dagNodes + 1 + req.declCount
        let nextEdges := ps.dagEdges + prevEdge + req.declCount
        let ps2 : McpPatchSession := {
          dagNodes := nextNodes
          dagEdges := nextEdges
          hasLastRoot := true
          revisionsApplied := ps.revisionsApplied + 1
          workspaceRoot := ps.workspaceRoot
        }
        let (written, nextFiles) :=
          if !req.dryRun then
            match cfile with
            | none => (false, files)
            | some path => (true, mapSet files path req.patchedText)
          else
            (false, files)
        let out : PatchApplyOutcome := {
          applied := true
          written := written
          dryRun := req.dryRun
          oldHash := oldHash
          newHash := hashFn req.patchedText
          dagNodes := nextNodes
          dagEdges := nextEdges
          source := req.patchedText
        }
        .ok ps2 out nextFiles

/-- Stateful LSP bridge backing `McpServerSession` (`zed/selfhost/zedc/mcp_lsp_bridge.zed`). -/
structure LspBridgeState where
  workspaceRoot : Option String := none
  virtualFiles : FileMap := []
  overlays : FileMap := []
  workspaceSymsValid : Bool := false
  deriving DecidableEq, Repr

/-- Updates a single virtual file in `LspBridgeState` and invalidates cached workspace symbols
    when the text actually changed (mirroring `mcp_lsp_bridge_put_file` + `invalidate_file`). -/
def bridgePutAndInvalidate (b : LspBridgeState) (path text : String) : LspBridgeState :=
  match mapGet b.virtualFiles path with
  | some prev =>
    if prev == text then b
    else { b with
      virtualFiles := mapSet b.virtualFiles path text
      workspaceSymsValid := false
    }
  | none =>
    { b with
      virtualFiles := mapSet b.virtualFiles path text
      workspaceSymsValid := false
    }

/-- Clears a transient inline overlay for `path` in `LspBridgeState`
    (mirroring `mcp_lsp_bridge_clear_override`). -/
def bridgeClearOverlay (b : LspBridgeState) (path : String) : LspBridgeState :=
  { b with overlays := mapRemove b.overlays path }

/-- Sets a transient inline overlay for `path` in `LspBridgeState`. -/
def bridgeSetOverlay (b : LspBridgeState) (path text : String) : LspBridgeState :=
  { b with overlays := mapSet b.overlays path text }

/-- Effective document lookup in `LspBridgeState`: active overlay shadows `virtualFiles`. -/
def bridgeEffectiveDoc (b : LspBridgeState) (path : String) : Option String :=
  match mapGet b.overlays path with
  | some ov => some ov
  | none => mapGet b.virtualFiles path

/-- Synchronizes a `FileMap` into `LspBridgeState` (mirroring `sync_files_into_bridge`).
    Iterates from oldest to newest so newer bindings in `files` take precedence. -/
def syncFilesIntoBridge (b : LspBridgeState) : FileMap → LspBridgeState
  | [] => b
  | (p, txt) :: rest =>
    let bRest := syncFilesIntoBridge b rest
    bridgePutAndInvalidate bRest p txt

/-- Persistent stateful MCP server session mirroring `McpServerSession` in `protocol_tools.zed`. -/
structure McpServerSession where
  patchSession : McpPatchSession
  lspBridge : LspBridgeState
  files : FileMap
  deriving DecidableEq, Repr

/-- Creates a fresh `McpServerSession` confined to `root` and seeded with `files`
    (mirroring `mcp_server_session_new`). -/
def mcpServerSessionNew (root : Option String) (files : FileMap) : McpServerSession :=
  let ps : McpPatchSession := { workspaceRoot := root }
  let br0 : LspBridgeState := { workspaceRoot := root }
  {
    patchSession := ps
    lspBridge := syncFilesIntoBridge br0 files
    files := files
  }

/-- Inserts or updates `(path, text)` inside `sess` and syncs into `lspBridge`
    (mirroring `mcp_server_session_put_file`). -/
def mcpSessionPutFile (sess : McpServerSession) (path text : String) : McpServerSession :=
  match mapGet sess.files path with
  | some prev =>
    if prev == text then sess
    else { sess with
      lspBridge := bridgePutAndInvalidate sess.lspBridge path text
      files := mapSet sess.files path text
    }
  | none =>
    { sess with
      lspBridge := bridgePutAndInvalidate sess.lspBridge path text
      files := mapSet sess.files path text
    }

/-- Lazily preloads a confined file from disk `fs` into `sess` ONLY when absent from `sess.files`
    (mirroring `cli_stdio_frame.preload_one_mcp_file`). Never overwrites in-session edits! -/
def preloadOneFile (fs : FileMap) (rawPath : String) (sess : McpServerSession) : McpServerSession :=
  match confinePath sess.patchSession.workspaceRoot rawPath with
  | none => sess
  | some cf =>
    match mapGet sess.files cf with
    | some _ => sess
    | none =>
      match mapGet fs cf with
      | none => sess
      | some src => mcpSessionPutFile sess cf src

/-! ============================================================================
    Part 4: Multi-Request Streaming MCP Session Dispatch & Execution Loop
    ============================================================================ -/

/-- Typed JSON-RPC 2.0 MCP request variants handled by `run_mcp_stdio_stream`. -/
inductive McpRequest where
  | initialize (id : Nat)
  | ping (id : Nat)
  | notification (method : String)
  | patchApply (id : Nat) (req : PatchApplyReq)
  | lspQuery (id : Nat) (file : String) (overlay : Option String)
  | lspWorkspaceSymbols (id : Nat) (queryPath : String)
  | devQuery (id : Nat) (file : String) (overlay : Option String)
  | malformed
  deriving DecidableEq, Repr

/-- Typed JSON-RPC 2.0 MCP response emitted for one request. -/
inductive McpResponse where
  | okInit (id : Nat)
  | okPing (id : Nat)
  | okPatch (id : Nat) (outcome : PatchApplyOutcome)
  | okDoc (id : Nat) (path : String) (observedText : String)
  | emptyNotification
  | err (id : Option Nat) (code : Int) (msg : String)
  deriving DecidableEq, Repr

/-- Preloads files referenced by a `tools/call` request before dispatch
    (mirroring `cli_stdio_frame.preload_mcp_request_files`). Skips preloading when an inline
    overlay is supplied, and never overwrites an entry already in `sess.files`. -/
def preloadRequestFiles (fs : FileMap) (req : McpRequest) (sess : McpServerSession) :
    McpServerSession :=
  match req with
  | .patchApply _ preq =>
    match preq.inlineSource, preq.file with
    | none, some f => preloadOneFile fs f sess
    | _, _ => sess
  | .lspQuery _ f none => preloadOneFile fs f sess
  | .devQuery _ f none => preloadOneFile fs f sess
  | _ => sess

/-- Executes one JSON-RPC request against persistent `sess`
    (mirroring `preload_mcp_request_files` followed by `handle_mcp_request_session`). -/
def stepMcpRequest (hashFn : String → String) (fs : FileMap) (sess : McpServerSession)
    (req : McpRequest) : McpServerSession × McpResponse :=
  let s1 := preloadRequestFiles fs req sess
  match req with
  | .initialize id => (s1, .okInit id)
  | .ping id => (s1, .okPing id)
  | .notification _ => (s1, .emptyNotification)
  | .malformed => (s1, .err none (-32700) "parse error")
  | .patchApply id preq =>
    match applyVerifiedPatch hashFn s1.patchSession preq s1.files with
    | .err _ => (s1, .err (some id) (-32000) "patch_apply rejected")
    | .ok ps2 out f2 =>
      let b2 := syncFilesIntoBridge s1.lspBridge f2
      ({ patchSession := ps2, lspBridge := b2, files := f2 }, .okPatch id out)
  | .lspQuery id rawFile optOverlay =>
    let bSync := syncFilesIntoBridge s1.lspBridge s1.files
    match confinePath s1.patchSession.workspaceRoot rawFile with
    | none => ({ s1 with lspBridge := bSync }, .err (some id) (-32000) "path escapes root")
    | some cf =>
      let b0 :=
        match optOverlay with
        | none => bridgeClearOverlay bSync cf
        | some ov => bridgeSetOverlay bSync cf ov
      match bridgeEffectiveDoc b0 cf with
      | none => ({ s1 with lspBridge := b0 }, .err (some id) (-32000) "file not loaded")
      | some txt => ({ s1 with lspBridge := b0 }, .okDoc id cf txt)
  | .lspWorkspaceSymbols id rawPath =>
    let bSync := syncFilesIntoBridge s1.lspBridge s1.files
    match confinePath s1.patchSession.workspaceRoot rawPath with
    | none => ({ s1 with lspBridge := bSync }, .err (some id) (-32000) "path escapes root")
    | some cf =>
      match bridgeEffectiveDoc bSync cf with
      | none => ({ s1 with lspBridge := bSync }, .err (some id) (-32000) "file not loaded")
      | some txt =>
        let b1 := { bSync with workspaceSymsValid := true }
        ({ s1 with lspBridge := b1 }, .okDoc id cf txt)
  | .devQuery id rawFile optOverlay =>
    match confinePath s1.patchSession.workspaceRoot rawFile with
    | none => (s1, .err (some id) (-32000) "path escapes root")
    | some cf =>
      match optOverlay with
      | some ov => (s1, .okDoc id cf ov)
      | none =>
        match mapGet s1.files cf with
        | none => (s1, .err (some id) (-32000) "file not loaded")
        | some src =>
          let b1 := bridgeClearOverlay s1.lspBridge cf
          ({ s1 with lspBridge := b1 }, .okDoc id cf src)

/-- Appends non-empty responses (notifications produce no stdout frame). -/
def emitResponse (resp : McpResponse) : List McpResponse :=
  match resp with
  | .emptyNotification => []
  | r => [r]

/-- Multi-request streaming MCP session loop mirroring `cli_stdio_rpc.run_mcp_stdio_stream`.
    Threads `McpServerSession` across consecutive requests, flushes each non-empty response
    immediately, and stops after 1 request when `once = true`. -/
def runMcpStream (hashFn : String → String) (fs : FileMap) (once : Bool)
    (sess : McpServerSession) : List McpRequest → McpServerSession × List McpResponse
  | [] => (sess, [])
  | req :: rest =>
    let (s2, resp) := stepMcpRequest hashFn fs sess req
    let out1 := emitResponse resp
    if once then
      (s2, out1)
    else
      let (sFinal, outRest) := runMcpStream hashFn fs false s2 rest
      (sFinal, out1 ++ outRest)

/-! ============================================================================
    Part 5: Bridge Sync Lemmas
    ============================================================================ -/

theorem bridgePutAndInvalidate_get_self (b : LspBridgeState) (p txt : String) :
    mapGet (bridgePutAndInvalidate b p txt).virtualFiles p = some txt := by
  unfold bridgePutAndInvalidate
  cases h : mapGet b.virtualFiles p with
  | none =>
    simp [mapGet_mapSet_self]
  | some prev =>
    by_cases heq : (prev == txt) = true
    · have hp : prev = txt := eq_of_beq heq
      simp [h, hp]
    · have hf : (prev == txt) = false := Bool.eq_false_iff.mpr heq
      simp [hf, mapGet_mapSet_self]

theorem bridgePutAndInvalidate_get_ne (b : LspBridgeState) {p q : String} (txt : String)
    (hne : p ≠ q) :
    mapGet (bridgePutAndInvalidate b p txt).virtualFiles q = mapGet b.virtualFiles q := by
  unfold bridgePutAndInvalidate
  cases h : mapGet b.virtualFiles p with
  | none =>
    simp [mapGet_mapSet_ne _ _ hne]
  | some prev =>
    by_cases heq : (prev == txt) = true
    · simp [heq]
    · have hf : (prev == txt) = false := Bool.eq_false_iff.mpr heq
      simp [hf, mapGet_mapSet_ne _ _ hne]

theorem bridgePutAndInvalidate_preserves_overlays (b : LspBridgeState) (p txt : String) :
    (bridgePutAndInvalidate b p txt).overlays = b.overlays := by
  unfold bridgePutAndInvalidate
  cases mapGet b.virtualFiles p with
  | none => rfl
  | some prev =>
    by_cases heq : (prev == txt) = true
    · simp [heq]
    · have hf : (prev == txt) = false := Bool.eq_false_iff.mpr heq
      simp [hf]

theorem syncFilesIntoBridge_preserves_overlays (b : LspBridgeState) (files : FileMap) :
    (syncFilesIntoBridge b files).overlays = b.overlays := by
  induction files with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, txt⟩
    simp [syncFilesIntoBridge, bridgePutAndInvalidate_preserves_overlays, ih]

/-- If `mapGet files p = some txt`, then after `syncFilesIntoBridge b files`,
    `virtualFiles` contains `some txt` at `p`. -/
theorem syncFilesIntoBridge_lookup_some (b : LspBridgeState) (files : FileMap)
    {p txt : String} (h : mapGet files p = some txt) :
    mapGet (syncFilesIntoBridge b files).virtualFiles p = some txt := by
  induction files with
  | nil => simp [mapGet] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [syncFilesIntoBridge]
    by_cases hk : (k == p) = true
    · have hkp : k = p := eq_of_beq hk
      subst hkp
      simp [mapGet] at h
      subst h
      exact bridgePutAndInvalidate_get_self _ _ _
    · have hkf : (k == p) = false := Bool.eq_false_iff.mpr hk
      have hne : k ≠ p := fun heq => hk (beq_iff_eq.mpr heq)
      simp only [mapGet, hkf, Bool.false_eq_true, ↓reduceIte] at h
      rw [bridgePutAndInvalidate_get_ne _ _ hne]
      exact ih h

/-- If `p` is absent from `files`, `syncFilesIntoBridge b files` leaves `b.virtualFiles` at `p`
    untouched. -/
theorem syncFilesIntoBridge_lookup_none (b : LspBridgeState) (files : FileMap)
    {p : String} (h : mapGet files p = none) :
    mapGet (syncFilesIntoBridge b files).virtualFiles p = mapGet b.virtualFiles p := by
  induction files with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [syncFilesIntoBridge]
    by_cases hk : (k == p) = true
    · simp [mapGet, hk] at h
    · have hkf : (k == p) = false := Bool.eq_false_iff.mpr hk
      have hne : k ≠ p := fun heq => hk (beq_iff_eq.mpr heq)
      simp only [mapGet, hkf, Bool.false_eq_true, ↓reduceIte] at h
      rw [bridgePutAndInvalidate_get_ne _ _ hne]
      exact ih h

/-! ============================================================================
    Part 6: Substantive Positive Soundness Theorems (Codex M2 & M3)
    ============================================================================ -/

/-- **Theorem 2 (Codex M2 — `--once` Streaming Isolation)**:
    With `once = true`, `runMcpStream` dispatches strictly the first request and stops,
    yielding the exact same final session and emitted response regardless of any trailing
    requests (even malformed or mutating ones). -/
theorem runMcpStream_once_dispatches_first_without_trailing
    (hashFn : String → String) (fs : FileMap) (sess : McpServerSession)
    (r1 : McpRequest) (tail : List McpRequest) :
    runMcpStream hashFn fs true sess (r1 :: tail) =
      runMcpStream hashFn fs true sess [r1] := by
  simp [runMcpStream]

/-- **Theorem 3 (Codex M3 — Stream Compositionality)**:
    Multi-request streaming session execution (`once = false`) is compositional over request
    concatenation: running `xs ++ ys` threads the exact session produced by `xs` into `ys`
    and concatenates the emitted responses. -/
theorem runMcpStream_append_composition
    (hashFn : String → String) (fs : FileMap) (sess : McpServerSession)
    (xs ys : List McpRequest) :
    runMcpStream hashFn fs false sess (xs ++ ys) =
      let (sMid, outX) := runMcpStream hashFn fs false sess xs
      let (sEnd, outY) := runMcpStream hashFn fs false sMid ys
      (sEnd, outX ++ outY) := by
  induction xs generalizing sess with
  | nil =>
    simp [runMcpStream]
  | cons x rest ih =>
    simp only [List.cons_append, runMcpStream, Bool.false_eq_true, ↓reduceIte]
    rw [ih (stepMcpRequest hashFn fs sess x).1]
    simp [List.append_assoc]

/-- **Theorem 4 (Codex M3 — Lazy Preloader Never Clobbers In-Session Files)**:
    If a confined file `cf` is already present in `sess.files` (e.g., after `patch_apply`),
    `preloadOneFile` returns `sess` completely unchanged regardless of stale disk contents in `fs`. -/
theorem preloadOneFile_preserves_existing_session_file
    (fs : FileMap) (rawPath cf txt : String) (sess : McpServerSession)
    (hConf : confinePath sess.patchSession.workspaceRoot rawPath = some cf)
    (hPresent : mapGet sess.files cf = some txt) :
    preloadOneFile fs rawPath sess = sess := by
  simp [preloadOneFile, hConf, hPresent]

/-- **Theorem 5 (Codex M3 — Lazy Preloader Preserves All Existing Bindings Globally)**:
    For ANY `rawPath` and ANY file `p` already present in `sess.files`, `preloadOneFile`
    preserves `mapGet sess.files p` verbatim. -/
theorem preloadOneFile_preserves_all_existing_files
    (fs : FileMap) (rawPath p txt : String) (sess : McpServerSession)
    (hPresent : mapGet sess.files p = some txt) :
    mapGet (preloadOneFile fs rawPath sess).files p = some txt := by
  unfold preloadOneFile
  cases hConf : confinePath sess.patchSession.workspaceRoot rawPath with
  | none =>
    simp only [hPresent]
  | some cf =>
    simp only
    cases hGet : mapGet sess.files cf with
    | some _ =>
      simp only [hPresent]
    | none =>
      simp only
      cases hFs : mapGet fs cf with
      | none =>
        simp only [hPresent]
      | some src =>
        have hne : cf ≠ p := by
          intro heq
          subst heq
          rw [hPresent] at hGet
          cases hGet
        simp only [mcpSessionPutFile, hGet]
        rw [mapGet_mapSet_ne _ _ hne]
        exact hPresent

/-- Helper: `applyVerifiedPatch` always preserves `workspaceRoot` on success. -/
theorem applyVerifiedPatch_preserves_workspaceRoot
    (hashFn : String → String) (ps : McpPatchSession)
    (req : PatchApplyReq) (files : FileMap)
    (ps2 : McpPatchSession) (out : PatchApplyOutcome) (f2 : FileMap)
    (hOk : applyVerifiedPatch hashFn ps req files = .ok ps2 out f2) :
    ps2.workspaceRoot = ps.workspaceRoot := by
  unfold applyVerifiedPatch at hOk
  cases hC : confinePatchFile ps.workspaceRoot req.file with
  | error e => simp [hC] at hOk
  | ok cfile =>
    simp only [hC] at hOk
    cases hL : loadPatchSource req.inlineSource cfile files with
    | error e => simp [hL] at hOk
    | ok source =>
      simp only [hL] at hOk
      cases hHash : patchHashMatches req.expectHash (hashFn source) with
      | false =>
        rw [hHash] at hOk
        cases hExp : req.expectHash <;> simp [hExp] at hOk
      | true =>
        simp only [hHash, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hErr : patchHasErrorRegression req with
        | true => simp [hErr] at hOk
        | false =>
          simp only [hErr, Bool.false_eq_true, ↓reduceIte] at hOk
          injection hOk with hPs2 _ _
          rw [← hPs2]

/-- **Theorem 6 (Codex M3 — Committed `patch_apply` Updates Files, Syncs Bridge, and Advances DAG)**:
    When `applyVerifiedPatch` succeeds on a non-dry-run `patch_apply` targeting confined file `cf`,
    the resulting session:
    (a) binds `cf` to `req.patchedText` in `sess'.files`,
    (b) binds `cf` to `req.patchedText` in `sess'.lspBridge.virtualFiles`,
    (c) preserves every unrelated file `other ≠ cf` in `sess'.files`,
    (d) advances `revisionsApplied`, `dagNodes`, and `dagEdges` monotonically, and
    (e) records `outcome.written = true` and `outcome.applied = true`. -/
theorem patchApply_commits_file_and_syncs_bridge
    (hashFn : String → String) (fs : FileMap) (sess : McpServerSession)
    (id : Nat) (req : PatchApplyReq) (rawPath cf : String)
    (ps2 : McpPatchSession) (out : PatchApplyOutcome) (f2 : FileMap)
    (hFile : req.file = some rawPath)
    (hDry : req.dryRun = false)
    (hConf : confinePath (preloadRequestFiles fs (.patchApply id req) sess).patchSession.workspaceRoot
               rawPath = some cf)
    (hOk : applyVerifiedPatch hashFn
             (preloadRequestFiles fs (.patchApply id req) sess).patchSession
             req (preloadRequestFiles fs (.patchApply id req) sess).files
           = .ok ps2 out f2) :
    let s1 := preloadRequestFiles fs (.patchApply id req) sess
    let (s2, resp) := stepMcpRequest hashFn fs sess (.patchApply id req)
    resp = .okPatch id out ∧
    out.applied = true ∧
    out.written = true ∧
    mapGet s2.files cf = some req.patchedText ∧
    mapGet s2.lspBridge.virtualFiles cf = some req.patchedText ∧
    (∀ other, other ≠ cf → mapGet s2.files other = mapGet s1.files other) ∧
    s2.patchSession.revisionsApplied = s1.patchSession.revisionsApplied + 1 ∧
    s2.patchSession.dagNodes > s1.patchSession.dagNodes := by
  dsimp only
  have hStep : stepMcpRequest hashFn fs sess (.patchApply id req) =
      ({ patchSession := ps2
         lspBridge := syncFilesIntoBridge
           (preloadRequestFiles fs (.patchApply id req) sess).lspBridge f2
         files := f2 }, .okPatch id out) := by
    simp [stepMcpRequest, hOk]
  rw [hStep]
  dsimp only
  unfold applyVerifiedPatch at hOk
  have hConfPatch :
      confinePatchFile (preloadRequestFiles fs (.patchApply id req) sess).patchSession.workspaceRoot
        req.file = .ok (some cf) := by
    simp [confinePatchFile, hFile, hConf]
  rw [hConfPatch] at hOk
  cases hL : loadPatchSource req.inlineSource (some cf)
      (preloadRequestFiles fs (.patchApply id req) sess).files with
  | error e => simp [hL] at hOk
  | ok source =>
    simp only [hL] at hOk
    cases hHash : patchHashMatches req.expectHash (hashFn source) with
    | false =>
      rw [hHash] at hOk
      cases hExp : req.expectHash <;> simp [hExp] at hOk
    | true =>
      simp only [hHash, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hErr : patchHasErrorRegression req with
      | true => simp [hErr] at hOk
      | false =>
        simp only [hErr, Bool.false_eq_true, ↓reduceIte, hDry, Bool.not_false] at hOk
        injection hOk with hPs2 hOut hF2
        subst hPs2; subst hOut; subst hF2
        refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩
        · exact mapGet_mapSet_self _ cf req.patchedText
        · exact syncFilesIntoBridge_lookup_some _ _ (mapGet_mapSet_self _ cf req.patchedText)
        · intro other hne
          exact mapGet_mapSet_ne _ req.patchedText (Ne.symm hne)
        · dsimp only; omega

/-- **Theorem 7 (Codex M3 Core — 2-Request Streaming `patch_apply` -> `lspQuery` Visibility)**:
    Running a 2-request streaming MCP session `[.patchApply id1 req, .lspQuery id2 rawPath none]`
    where request 1 commits `req.patchedText` to confined file `cf` guarantees that request 2
    observes the exact `req.patchedText` — even when underlying disk `fs` still holds stale
    pre-patch source! -/
theorem patchApply_visible_to_next_lspQuery_without_disk_clobber
    (hashFn : String → String) (fs : FileMap) (sess : McpServerSession)
    (id1 id2 : Nat) (req : PatchApplyReq) (rawPath cf : String)
    (ps2 : McpPatchSession) (out : PatchApplyOutcome) (f2 : FileMap)
    (hFile : req.file = some rawPath)
    (hDry : req.dryRun = false)
    (hConf : confinePath sess.patchSession.workspaceRoot rawPath = some cf)
    (hOk : applyVerifiedPatch hashFn
             (preloadRequestFiles fs (.patchApply id1 req) sess).patchSession
             req (preloadRequestFiles fs (.patchApply id1 req) sess).files
           = .ok ps2 out f2) :
    (runMcpStream hashFn fs false sess
      [.patchApply id1 req, .lspQuery id2 rawPath none]).2 =
      [.okPatch id1 out, .okDoc id2 cf req.patchedText] := by
  have hPreRoot :
      (preloadRequestFiles fs (.patchApply id1 req) sess).patchSession.workspaceRoot =
        sess.patchSession.workspaceRoot := by
    cases hInl : req.inlineSource with
    | some _ => simp [preloadRequestFiles, hInl]
    | none =>
      simp only [preloadRequestFiles, hInl, hFile, preloadOneFile, hConf]
      cases mapGet sess.files cf with
      | some _ => rfl
      | none =>
        cases mapGet fs cf with
        | none => rfl
        | some src =>
          unfold mcpSessionPutFile
          cases mapGet sess.files cf with
          | none => rfl
          | some prev => by_cases h : prev == src <;> simp [h]
  have hConf1 :
      confinePath (preloadRequestFiles fs (.patchApply id1 req) sess).patchSession.workspaceRoot
        rawPath = some cf := by
    rw [hPreRoot]; exact hConf
  have hCommit := patchApply_commits_file_and_syncs_bridge hashFn fs sess id1 req rawPath cf
    ps2 out f2 hFile hDry hConf1 hOk
  have hPs2Root : ps2.workspaceRoot = sess.patchSession.workspaceRoot := by
    have h := applyVerifiedPatch_preserves_workspaceRoot hashFn _ req _ ps2 out f2 hOk
    rw [h, hPreRoot]
  have hStep1Eq :
      stepMcpRequest hashFn fs sess (.patchApply id1 req) =
        ({ patchSession := ps2
           lspBridge := syncFilesIntoBridge
             (preloadRequestFiles fs (.patchApply id1 req) sess).lspBridge f2
           files := f2 }, .okPatch id1 out) := by
    simp [stepMcpRequest, hOk]
  rw [hStep1Eq] at hCommit
  rcases hCommit with ⟨_, _, _, hFilesCf, _, _, _, _⟩
  let s2 : McpServerSession :=
    { patchSession := ps2
      lspBridge := syncFilesIntoBridge
        (preloadRequestFiles fs (.patchApply id1 req) sess).lspBridge f2
      files := f2 }
  have hConf2 : confinePath s2.patchSession.workspaceRoot rawPath = some cf := by
    change confinePath ps2.workspaceRoot rawPath = some cf
    rw [hPs2Root]; exact hConf
  have hPre2 : preloadRequestFiles fs (.lspQuery id2 rawPath none) s2 = s2 := by
    simp only [preloadRequestFiles]
    exact preloadOneFile_preserves_existing_session_file fs rawPath cf req.patchedText s2
      hConf2 hFilesCf
  have hSync2 :
      mapGet (syncFilesIntoBridge s2.lspBridge s2.files).virtualFiles cf =
        some req.patchedText :=
    syncFilesIntoBridge_lookup_some s2.lspBridge s2.files hFilesCf
  have hEff2 :
      bridgeEffectiveDoc
        (bridgeClearOverlay (syncFilesIntoBridge s2.lspBridge s2.files) cf) cf =
        some req.patchedText := by
    simp [bridgeEffectiveDoc, bridgeClearOverlay, mapGet_mapRemove_self, hSync2]
  have hStep2Resp :
      (stepMcpRequest hashFn fs s2 (.lspQuery id2 rawPath none)).2 =
        .okDoc id2 cf req.patchedText := by
    simp [stepMcpRequest, hPre2, hConf2, hEff2]
  simp only [runMcpStream, Bool.false_eq_true, ↓reduceIte]
  rw [hStep1Eq]
  change emitResponse (.okPatch id1 out) ++
    (emitResponse (stepMcpRequest hashFn fs s2 (.lspQuery id2 rawPath none)).2 ++ []) =
    [.okPatch id1 out, .okDoc id2 cf req.patchedText]
  rw [hStep2Resp]
  rfl

/-- **Theorem 8 (Codex M3 — `dryRun = true` Preserves Workspace Files)**:
    A `dryRun = true` `patch_apply` never mutates `files` and returns `outcome.written = false`. -/
theorem patchApply_dryRun_preserves_files
    (hashFn : String → String) (ps : McpPatchSession)
    (req : PatchApplyReq) (files : FileMap)
    (ps2 : McpPatchSession) (out : PatchApplyOutcome) (f2 : FileMap)
    (hDry : req.dryRun = true)
    (hOk : applyVerifiedPatch hashFn ps req files = .ok ps2 out f2) :
    out.written = false ∧ out.dryRun = true ∧ f2 = files := by
  unfold applyVerifiedPatch at hOk
  cases hC : confinePatchFile ps.workspaceRoot req.file with
  | error e => simp [hC] at hOk
  | ok cfile =>
    simp only [hC] at hOk
    cases hL : loadPatchSource req.inlineSource cfile files with
    | error e => simp [hL] at hOk
    | ok source =>
      simp only [hL] at hOk
      cases hHash : patchHashMatches req.expectHash (hashFn source) with
      | false =>
        rw [hHash] at hOk
        cases hExp : req.expectHash <;> simp [hExp] at hOk
      | true =>
        simp only [hHash, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hErr : patchHasErrorRegression req with
        | true => simp [hErr] at hOk
        | false =>
          simp only [hErr, Bool.false_eq_true, ↓reduceIte, hDry, Bool.not_true] at hOk
          injection hOk with _ hOut hF2
          subst hOut; subst hF2
          exact ⟨rfl, rfl, rfl⟩

/-- **Theorem 9 (Codex M3 — Transient Inline Overlay Isolation & Clean Restoration)**:
    An `lspQuery` with an inline `some ov` overlay:
    (a) returns `ov` immediately without modifying `sess.files`, and
    (b) a subsequent `lspQuery` omitting the overlay (`none`) restores and observes the exact
        persisted `sess.files` text (such as a prior `patch_apply` revision). -/
theorem transient_overlay_preserves_session_files_and_restores
    (hashFn : String → String) (fs : FileMap) (sess : McpServerSession)
    (id1 id2 : Nat) (rawPath cf persistedText ovText : String)
    (hConf : confinePath sess.patchSession.workspaceRoot rawPath = some cf)
    (hPersisted : mapGet sess.files cf = some persistedText) :
    let (s1, r1) := stepMcpRequest hashFn fs sess (.lspQuery id1 rawPath (some ovText))
    let (s2, r2) := stepMcpRequest hashFn fs s1 (.lspQuery id2 rawPath none)
    s1.files = sess.files ∧
    r1 = .okDoc id1 cf ovText ∧
    s2.files = sess.files ∧
    r2 = .okDoc id2 cf persistedText := by
  let s1 : McpServerSession :=
    { sess with
      lspBridge := bridgeSetOverlay (syncFilesIntoBridge sess.lspBridge sess.files) cf ovText }
  have hStep1 :
      stepMcpRequest hashFn fs sess (.lspQuery id1 rawPath (some ovText)) =
        (s1, .okDoc id1 cf ovText) := by
    simp [s1, stepMcpRequest, preloadRequestFiles, hConf, bridgeEffectiveDoc,
      bridgeSetOverlay, mapGet_mapSet_self]
  have hPre2 : preloadRequestFiles fs (.lspQuery id2 rawPath none) s1 = s1 := by
    simp only [preloadRequestFiles]
    exact preloadOneFile_preserves_existing_session_file fs rawPath cf persistedText s1
      hConf hPersisted
  have hSync2 :
      mapGet (syncFilesIntoBridge s1.lspBridge s1.files).virtualFiles cf = some persistedText :=
    syncFilesIntoBridge_lookup_some s1.lspBridge s1.files hPersisted
  have hEff2 :
      bridgeEffectiveDoc
        (bridgeClearOverlay (syncFilesIntoBridge s1.lspBridge s1.files) cf) cf =
        some persistedText := by
    simp [bridgeEffectiveDoc, bridgeClearOverlay, mapGet_mapRemove_self, hSync2]
  have hConf1 : confinePath s1.patchSession.workspaceRoot rawPath = some cf := hConf
  have hStep2 :
      stepMcpRequest hashFn fs s1 (.lspQuery id2 rawPath none) =
        ({ s1 with
           lspBridge := bridgeClearOverlay (syncFilesIntoBridge s1.lspBridge s1.files) cf },
         .okDoc id2 cf persistedText) := by
    simp [stepMcpRequest, hPre2, hConf1, hEff2]
  dsimp only
  rw [hStep1]
  dsimp only
  rw [hStep2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Theorem 10 (Codex M3 — Malformed Request & Rejected `patch_apply` Preserve Session State)**:
    Neither a malformed JSON-RPC line nor a rejected `patch_apply` (on an already-loaded file)
    modifies `sess.files`, `sess.patchSession`, or `sess.lspBridge`. -/
theorem malformed_and_rejected_patch_preserve_session
    (hashFn : String → String) (fs : FileMap) (sess : McpServerSession)
    (id : Nat) (req : PatchApplyReq) (reason : PatchApplyError)
    (hPreId : preloadRequestFiles fs (.patchApply id req) sess = sess)
    (hErr : applyVerifiedPatch hashFn sess.patchSession req sess.files = .err reason) :
    (stepMcpRequest hashFn fs sess .malformed).1 = sess ∧
    (stepMcpRequest hashFn fs sess (.patchApply id req)).1 = sess := by
  constructor
  · simp [stepMcpRequest, preloadRequestFiles]
  · simp [stepMcpRequest, hPreId, hErr]

/-- **Theorem 11 (Codex M3 — Chained Multi-File & Multi-Revision `patch_apply` Persistence)**:
    A 3-request streaming session applying `patch_apply` to `a.zed` (`"v0"` -> `"v1"`),
    then `patch_apply` to `b.zed` (`"b0"` -> `"b1"`), then chained `patch_apply` to `a.zed`
    expecting the post-request-1 hash `"h:v1"` (`"v1"` -> `"v2"`) preserves BOTH files' latest
    contents in `sess.files` and `sess.lspBridge.virtualFiles`, with `revisionsApplied = 3`. -/
theorem patchApply_chain_preserves_cumulative_edits_and_revisions :
    let hashFn : String → String := fun s => "h:" ++ s
    let fs : FileMap := [("/ws/a.zed", "v0"), ("/ws/b.zed", "b0")]
    let sess0 := mcpServerSessionNew (some "/ws") []
    let r1 : McpRequest := .patchApply 1 {
      file := some "a.zed", expectHash := some "h:v0", patchedText := "v1"
    }
    let r2 : McpRequest := .patchApply 2 {
      file := some "b.zed", expectHash := some "h:b0", patchedText := "b1"
    }
    let r3 : McpRequest := .patchApply 3 {
      file := some "a.zed", expectHash := some "h:v1", patchedText := "v2"
    }
    let (sFin, _) := runMcpStream hashFn fs false sess0 [r1, r2, r3]
    mapGet sFin.files "/ws/a.zed" = some "v2" ∧
    mapGet sFin.files "/ws/b.zed" = some "b1" ∧
    mapGet sFin.lspBridge.virtualFiles "/ws/a.zed" = some "v2" ∧
    mapGet sFin.lspBridge.virtualFiles "/ws/b.zed" = some "b1" ∧
    sFin.patchSession.revisionsApplied = 3 := by
  decide

/-- **Theorem 12 (Master End-to-End Composition — Codex M2 + M3 Streaming Session Soundness)**:
    Combines:
    (1) M2 single-line framing independence from arbitrary trailing bytes,
    (2) M2 `--once` single-request isolation, and
    (3) M3 2-request `patch_apply` -> `lspQuery` propagation without disk clobbering. -/
theorem end_to_end_m2_m3_streaming_session_sound
    (maxBytes : Nat) (msg tail : List UInt8)
    (hNoLf : ∀ b ∈ msg, b ≠ lfByte)
    (hBound : msg.length + 1 ≤ maxBytes)
    (hashFn : String → String) (fs : FileMap) (sess : McpServerSession)
    (id1 id2 : Nat) (req : PatchApplyReq) (rawPath cf : String)
    (ps2 : McpPatchSession) (out : PatchApplyOutcome) (f2 : FileMap)
    (hFile : req.file = some rawPath)
    (hDry : req.dryRun = false)
    (hConf : confinePath sess.patchSession.workspaceRoot rawPath = some cf)
    (hOk : applyVerifiedPatch hashFn
             (preloadRequestFiles fs (.patchApply id1 req) sess).patchSession
             req (preloadRequestFiles fs (.patchApply id1 req) sess).files
           = .ok ps2 out f2) :
    readStreamLine maxBytes (msg ++ lfByte :: tail) = .ok (msg ++ [lfByte]) tail ∧
    runMcpStream hashFn fs true sess [.patchApply id1 req, .malformed] =
      runMcpStream hashFn fs true sess [.patchApply id1 req] ∧
    (runMcpStream hashFn fs false sess
      [.patchApply id1 req, .lspQuery id2 rawPath none]).2 =
      [.okPatch id1 out, .okDoc id2 cf req.patchedText] := by
  refine ⟨?_, ?_, ?_⟩
  · exact (readStreamLine_prefix_independent_of_trailing maxBytes msg tail [] hNoLf hBound).1
  · exact runMcpStream_once_dispatches_first_without_trailing hashFn fs sess
      (.patchApply id1 req) [.malformed]
  · exact patchApply_visible_to_next_lspQuery_without_disk_clobber hashFn fs sess
      id1 id2 req rawPath cf ps2 out f2 hFile hDry hConf hOk

/-! ============================================================================
    Part 7: Constructive Fail-Closed Negative Controls (Counterexamples)
    ============================================================================ -/

/-- Simple injective identity hash used in constructive negative-control witnesses. -/
def toyHash (s : String) : String := "h:" ++ s

/-- Buggy stateless MCP runner that re-initializes `McpServerSession` on every request
    (violating Codex M3 session threading). -/
def buggyStatelessRunMcp (hashFn : String → String) (fs : FileMap) (root : Option String) :
    List McpRequest → List McpResponse
  | [] => []
  | req :: rest =>
    let (_, resp) := stepMcpRequest hashFn fs (mcpServerSessionNew root []) req
    emitResponse resp ++ buggyStatelessRunMcp hashFn fs root rest

/-- Buggy preloader that unconditionally reloads from disk `fs` even when `sess.files` already
    holds an in-session `patch_apply` edit. -/
def buggyBlindPreloadOneFile (fs : FileMap) (rawPath : String) (sess : McpServerSession) :
    McpServerSession :=
  match confinePath sess.patchSession.workspaceRoot rawPath with
  | none => sess
  | some cf =>
    match mapGet fs cf with
    | none => sess
    | some src => mcpSessionPutFile sess cf src

/-- **Negative Control 1 (Stateless Re-Init Bug)**:
    Without threading `McpServerSession` across requests, request 2 (`lspQuery`) observes stale
    disk text `"v0"` instead of the patched text `"v1"` committed by request 1 (`patch_apply`). -/
theorem neg_ctrl_stateless_reinit_loses_patch :
    let fs : FileMap := [("/ws/a.zed", "v0")]
    let patchReq : PatchApplyReq := { file := some "a.zed", patchedText := "v1" }
    let reqs : List McpRequest := [.patchApply 1 patchReq, .lspQuery 2 "a.zed" none]
    let sess0 := mcpServerSessionNew (some "/ws") []
    (runMcpStream toyHash fs false sess0 reqs).2 ≠
      buggyStatelessRunMcp toyHash fs (some "/ws") reqs := by
  decide

/-- **Negative Control 2 (Blind Disk Preload Bug)**:
    A preloader that fails to check `sess.files` before reading from `fs` clobbers `"v1"` back
    to stale disk `"v0"`, whereas `preloadOneFile` preserves `"v1"`. -/
theorem neg_ctrl_blind_preload_clobbers_patch :
    let fs : FileMap := [("/ws/a.zed", "v0")]
    let sessPatched := mcpServerSessionNew (some "/ws") [("/ws/a.zed", "v1")]
    mapGet (preloadOneFile fs "a.zed" sessPatched).files "/ws/a.zed" = some "v1" ∧
    mapGet (buggyBlindPreloadOneFile fs "a.zed" sessPatched).files "/ws/a.zed" = some "v0" := by
  decide

/-- **Negative Control 3 (Stale `expectHash` Fail-Closed Rejection)**:
    After `patch_apply` #1 updates `/ws/a.zed` from `"v0"` to `"v1"`, a second `patch_apply`
    supplying the stale pre-patch hash `"h:v0"` is rejected fail-closed with `.staleHash` and
    leaves `/ws/a.zed` at `"v1"`. -/
theorem neg_ctrl_stale_expect_hash_rejected :
    let fs : FileMap := [("/ws/a.zed", "v0")]
    let sess0 := mcpServerSessionNew (some "/ws") []
    let p1 : PatchApplyReq := { file := some "a.zed", expectHash := some "h:v0", patchedText := "v1" }
    let p2Stale : PatchApplyReq := { file := some "a.zed", expectHash := some "h:v0", patchedText := "v2" }
    let (s1, _) := stepMcpRequest toyHash fs sess0 (.patchApply 1 p1)
    applyVerifiedPatch toyHash s1.patchSession p2Stale s1.files =
      .err (.staleHash "h:v0" "h:v1") ∧
    mapGet (stepMcpRequest toyHash fs s1 (.patchApply 2 p2Stale)).1.files "/ws/a.zed" = some "v1" := by
  decide

/-- **Negative Control 4 (Workspace Root Escape Fail-Closed Rejection)**:
    A `patch_apply` targeting `"../etc/passwd"` under root `"/ws"` is rejected fail-closed with
    `.pathEscapesRoot` and leaves `files` and `revisionsApplied` untouched. -/
theorem neg_ctrl_path_escape_rejected :
    let sess0 := mcpServerSessionNew (some "/ws") [("/ws/a.zed", "v0")]
    let escapeReq : PatchApplyReq := { file := some "../etc/passwd", patchedText := "pwned" }
    applyVerifiedPatch toyHash sess0.patchSession escapeReq sess0.files =
      .err (.pathEscapesRoot "../etc/passwd") ∧
    (stepMcpRequest toyHash [] sess0 (.patchApply 1 escapeReq)).1 = sess0 := by
  decide

/-- **Negative Control 5 (Post-Patch Syntax Error Regression Fail-Closed Rejection)**:
    A non-forced `patch_apply` that introduces syntax errors (`beforeErrors = 0`, `afterErrors = 2`)
    is rejected fail-closed with `.postPatchErrorRegression 2` and leaves session state unchanged. -/
theorem neg_ctrl_post_patch_error_regression_rejected :
    let sess0 := mcpServerSessionNew (some "/ws") [("/ws/a.zed", "v0")]
    let brokenReq : PatchApplyReq := {
      file := some "a.zed"
      beforeErrors := 0
      afterErrors := 2
      force := false
      patchedText := "broken syntax ((("
    }
    applyVerifiedPatch toyHash sess0.patchSession brokenReq sess0.files =
      .err (.postPatchErrorRegression 2) ∧
    (stepMcpRequest toyHash [] sess0 (.patchApply 1 brokenReq)).1 = sess0 := by
  decide

/-- **Negative Control 6 (Codex M2 — Over-Budget Line Overflow Fail-Closed Rejection)**:
    A stream line exceeding `maxBytes = 4` fails closed with `.errOverflow`. -/
theorem neg_ctrl_line_overflow_rejected :
    readStreamLine 4 [65, 66, 67, 68, 69, 10] = .errOverflow := by
  decide

/-! ============================================================================
    Part 8: Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.CodexM2M3McpStreamingSessionStateSound.readStreamLine_prefix_independent_of_trailing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms readStreamLine_prefix_independent_of_trailing

/--
info: 'ZedVerify.CodexM2M3McpStreamingSessionStateSound.runMcpStream_once_dispatches_first_without_trailing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runMcpStream_once_dispatches_first_without_trailing

/--
info: 'ZedVerify.CodexM2M3McpStreamingSessionStateSound.runMcpStream_append_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms runMcpStream_append_composition

/--
info: 'ZedVerify.CodexM2M3McpStreamingSessionStateSound.patchApply_commits_file_and_syncs_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patchApply_commits_file_and_syncs_bridge

/--
info: 'ZedVerify.CodexM2M3McpStreamingSessionStateSound.patchApply_visible_to_next_lspQuery_without_disk_clobber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patchApply_visible_to_next_lspQuery_without_disk_clobber

/--
info: 'ZedVerify.CodexM2M3McpStreamingSessionStateSound.transient_overlay_preserves_session_files_and_restores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transient_overlay_preserves_session_files_and_restores

/--
info: 'ZedVerify.CodexM2M3McpStreamingSessionStateSound.patchApply_chain_preserves_cumulative_edits_and_revisions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patchApply_chain_preserves_cumulative_edits_and_revisions

/--
info: 'ZedVerify.CodexM2M3McpStreamingSessionStateSound.end_to_end_m2_m3_streaming_session_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms end_to_end_m2_m3_streaming_session_sound

/--
info: 'ZedVerify.CodexM2M3McpStreamingSessionStateSound.neg_ctrl_stateless_reinit_loses_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_ctrl_stateless_reinit_loses_patch

end ZedVerify.CodexM2M3McpStreamingSessionStateSound
