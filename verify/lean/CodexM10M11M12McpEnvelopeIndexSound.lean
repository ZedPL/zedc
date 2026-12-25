/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex M10 / M11 / M12 — Strict JSON-RPC Envelope Separation,
  Workspace Document Union & Overlay Priority, and Non-Complete Cache Marking on Partial Failure
  (`zed/selfhost/zedc/lsp_json_lex.zed`,
   `zed/selfhost/zedc/lsp_commands.zed`,
   `zed/selfhost/zedc/mcp_lsp_bridge.zed`,
   `zed/selfhost/zedc/mcp_lsp_queries.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexM10M11M12McpEnvelopeIndexSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Codex M12 — Strict JSON-RPC 2.0 Envelope vs Params/Arguments Separation**:
       - Exact `RpcId` preservation (`rpcNull`, `rpcNum`, `rpcStr`): encode/decode roundtrip,
         pairwise disjointness, and zero `null`-to-`"0"` or numeric-to-string ID conflation.
       - Strict top-level envelope extraction: `"jsonrpc"`, `"id"`, and `"method"` are read
         strictly from the root JSON object, never from nested `"params"` or `"arguments"`.
       - Zero nested method/ID spoofing: arbitrary mutations inside `"params"` (including
         nested `"method": "shutdown"` or `"id": 999`) cannot alter top-level routing,
         request-vs-notification classification, or response ID echo.
       - Fail-closed rejection of non-object roots, invalid `"jsonrpc"` versions, missing or
         empty top-level `"method"`, and non-primitive `"id"` types (`bool`, `array`, `object`).

    2. **Codex M10.1 / M10.2 / M11 — Workspace Document Union & Overlay Priority**:
       - Bounded union collection preserves BOTH confined virtual/disk `.zed` files AND
         unsaved in-memory overlay documents without dropping either class.
       - Active unsaved overlays strictly shadow underlying virtual/disk text on the same URI.
       - Transient override lifecycle: applying an override exposes edited content immediately,
         clearing the override restores exact disk content, and unrelated URIs remain untouched.
       - Unconfined virtual paths are excluded fail-closed from both URI enumeration and
         effective document lookup.
       - Dependency overlay updates propagate immediately into the effective workspace view
         while preserving importing documents unchanged.

    3. **Codex M10.3 — Non-Complete Cache Marking on Partial Failure & Clean Retry Recovery**:
       - When any workspace file fails to parse/index, `workspaceSymsValid` MUST remain `false`,
         the failing URI is recorded in `parseErrors`, and `workspaceSymsError` is populated.
       - Partial failure does NOT abort indexing of healthy sibling files: valid files' symbols
         are still collected and memoized in the per-file hash cache.
       - Failing files are never poisoned into the per-file hash cache.
       - Because `workspaceSymsValid` stays `false` on partial failure, retrying after fixing the
         transient error re-indexes cleanly without manual flag invalidation and marks
         `workspaceSymsValid = true` once all files succeed.
       - Document mutation invalidates `workspaceSymsValid` and clears only the mutated URI's
         per-file cache entry.

    4. **End-to-End Composition & Constructive Negative Controls**:
       - Master composition theorem uniting M10, M11, and M12 invariants.
       - Six constructive negative-control counterexamples proving exact failure modes when
         each guard is removed.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexM10M11M12McpEnvelopeIndexSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/CodexM10M11M12McpEnvelopeIndexSound.lean
-/

namespace ZedVerify.CodexM10M11M12McpEnvelopeIndexSound

/-! ============================================================================
    Part 1: Codex M12 — Strict JSON-RPC 2.0 Envelope vs Params/Arguments Model
    ============================================================================ -/

/-- Recursive JSON value AST supporting nested objects and arrays (modeling `JsonDoc`). -/
inductive JsonVal where
  | jNull
  | jBool (b : Bool)
  | jNum (raw : String)
  | jStr (s : String)
  | jArr (elems : List JsonVal)
  | jObj (fields : List (String × JsonVal))

/-- Typed JSON-RPC 2.0 identifier mirroring `RpcId` in `zed/selfhost/zedc/lsp_json_lex.zed`. -/
inductive RpcId where
  | rpcNull
  | rpcNum (raw : String)
  | rpcStr (s : String)
  deriving DecidableEq, Repr

/-- Extracts a typed `RpcId` from a JSON value, rejecting booleans, arrays, and objects. -/
def rpcIdFromVal : JsonVal → Option RpcId
  | .jNull   => some .rpcNull
  | .jNum n  => some (.rpcNum n)
  | .jStr s  => some (.rpcStr s)
  | _        => none

/-- Encodes a typed `RpcId` back into its exact JSON AST representation. -/
def encodeRpcId : RpcId → JsonVal
  | .rpcNull  => .jNull
  | .rpcNum n => .jNum n
  | .rpcStr s => .jStr s

/-- Canonical wire serialization of an `RpcId`, preserving JSON type tags. -/
def renderRpcIdJson : RpcId → String
  | .rpcNull  => "null"
  | .rpcNum n => n
  | .rpcStr s => "\"" ++ s ++ "\""

/-- Top-level field lookup on an association list (never recurses into nested values). -/
def assocLookup (fields : List (String × JsonVal)) (key : String) : Option JsonVal :=
  match fields with
  | [] => none
  | (k, v) :: rest => if k == key then some v else assocLookup rest key

/-- Strict top-level field lookup on a `JsonVal`. -/
def lookupTopLevel (v : JsonVal) (key : String) : Option JsonVal :=
  match v with
  | .jObj fields => assocLookup fields key
  | _            => none

/-- Envelope ID classification distinguishing absent (notification), valid ID, and invalid type. -/
inductive EnvelopeIdField where
  | absent
  | present (id : RpcId)
  deriving DecidableEq, Repr

/-- Fail-closed JSON-RPC 2.0 envelope parse errors. -/
inductive RpcEnvelopeError where
  | notAnObject
  | invalidVersion
  | invalidIdType
  | missingOrEmptyMethod
  deriving DecidableEq, Repr

/-- Parsed JSON-RPC 2.0 envelope with strict separation between envelope metadata and `params`. -/
structure RpcEnvelope where
  idField : EnvelopeIdField
  method  : String
  params  : Option JsonVal

/-- JSON-RPC 2.0 response carrying an exact typed `RpcId`. -/
structure RpcResponse where
  id     : RpcId
  method : String
  isErr  : Bool
  deriving DecidableEq, Repr

/-- Parses a JSON-RPC 2.0 envelope strictly from top-level fields of `v`,
    mirroring `lsp_handle_message` and strict MCP JSON-RPC dispatch. -/
def parseRpcEnvelope (v : JsonVal) : Except RpcEnvelopeError RpcEnvelope :=
  match v with
  | .jObj fields =>
    match assocLookup fields "jsonrpc" with
    | some (.jStr "2.0") =>
      let idRes : Except RpcEnvelopeError EnvelopeIdField :=
        match assocLookup fields "id" with
        | none => .ok .absent
        | some idVal =>
          match rpcIdFromVal idVal with
          | some rid => .ok (.present rid)
          | none     => .error .invalidIdType
      match idRes with
      | .error e => .error e
      | .ok idField =>
        match assocLookup fields "method" with
        | some (.jStr m) =>
          if m.isEmpty then
            .error .missingOrEmptyMethod
          else
            .ok {
              idField := idField
              method  := m
              params  := assocLookup fields "params"
            }
        | _ => .error .missingOrEmptyMethod
    | _ => .error .invalidVersion
  | _ => .error .notAnObject

/-- Dispatches a parsed JSON-RPC 2.0 envelope: notifications emit `none`, requests echo exact `id`. -/
def dispatchRpcEnvelope (env : RpcEnvelope) : Option RpcResponse :=
  match env.idField with
  | .absent      => none
  | .present rid => some { id := rid, method := env.method, isErr := false }

/-- Replaces or appends `"params"` at the top level of a field list without touching other keys. -/
def setTopLevelField (fields : List (String × JsonVal)) (key : String) (val : JsonVal) :
    List (String × JsonVal) :=
  match fields with
  | [] => [(key, val)]
  | (k, v) :: rest =>
    if k == key then (k, val) :: rest
    else (k, v) :: setTopLevelField rest key val

/-! ### Part 1 Theorems: Strict Envelope Separation & ID Type Preservation (M12) -/

/-- **Theorem 1 (`M12` — `RpcId` Encode/Decode Exact Roundtrip)**:
    Every typed `RpcId` (`rpcNull`, `rpcNum`, `rpcStr`) survives JSON encoding and decoding
    without type loss or coercion. -/
theorem m12_rpc_id_roundtrip (rid : RpcId) :
    rpcIdFromVal (encodeRpcId rid) = some rid := by
  cases rid <;> rfl

/-- **Theorem 2 (`M12` — `encodeRpcId` Injectivity)**:
    Distinct `RpcId` values always encode to distinct JSON AST nodes. -/
theorem m12_encode_rpc_id_injective {a b : RpcId} (h : encodeRpcId a = encodeRpcId b) :
    a = b := by
  have ha := m12_rpc_id_roundtrip a
  have hb := m12_rpc_id_roundtrip b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

/-- **Theorem 3 (`M12` — Zero `null`-to-`"0"` and Numeric-to-String ID Conflation)**:
    Wire serialization of `rpcNull` is strictly distinct from numeric `0` and string `"0"`,
    and numeric `0` is strictly distinct from string `"0"`. -/
theorem m12_zero_null_to_zero_conflation :
    renderRpcIdJson .rpcNull ≠ renderRpcIdJson (.rpcNum "0") ∧
    renderRpcIdJson .rpcNull ≠ renderRpcIdJson (.rpcStr "0") ∧
    renderRpcIdJson (.rpcNum "0") ≠ renderRpcIdJson (.rpcStr "0") ∧
    rpcIdFromVal .jNull = some .rpcNull ∧
    rpcIdFromVal .jNull ≠ some (.rpcNum "0") := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · decide
  · decide
  · decide
  · intro h; cases h

/-- **Theorem 4 (`M12` — Numeric vs String Wire Disjointness for Arbitrary Non-Quoted Numbers)**:
    Any numeric `RpcId` whose raw representation does not start with `"` never collides
    on the wire with any string `RpcId`, and never collides with `rpcNull` when `n ≠ "null"`. -/
theorem m12_rpc_id_wire_disjoint (n s : String)
    (hNotNull : n ≠ "null")
    (hNoQuote : n ≠ "\"" ++ s ++ "\"") :
    renderRpcIdJson (.rpcNum n) ≠ renderRpcIdJson .rpcNull ∧
    renderRpcIdJson (.rpcNum n) ≠ renderRpcIdJson (.rpcStr s) := by
  exact ⟨hNotNull, hNoQuote⟩

/-- Helper lemma: updating key `k2` in an association list preserves lookup of any `k1 ≠ k2`. -/
theorem assocLookup_setTopLevelField_ne (fields : List (String × JsonVal))
    (k1 k2 : String) (val : JsonVal) (hne : k1 ≠ k2) :
    assocLookup (setTopLevelField fields k2 val) k1 = assocLookup fields k1 := by
  induction fields with
  | nil =>
    simp [setTopLevelField, assocLookup, Ne.symm hne]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hk2 : k = k2
    · subst hk2
      have hne' : (k == k1) = false := beq_false_of_ne (Ne.symm hne)
      simp [setTopLevelField, assocLookup, hne']
    · have hk2b : (k == k2) = false := beq_false_of_ne hk2
      simp only [setTopLevelField, hk2b, Bool.false_eq_true, ↓reduceIte, assocLookup]
      by_cases hk1 : k = k1
      · subst hk1
        simp
      · have hk1b : (k == k1) = false := beq_false_of_ne hk1
        simp [hk1b, ih]

/-- **Theorem 5 (`M12` — Zero Nested Method/ID Spoofing under Arbitrary `params` Mutation)**:
    Replacing `"params"` with ANY nested JSON payload (including spoofed `"method"`, `"id"`,
    or `"arguments": {"method": "shutdown", "id": 999}`) preserves exact envelope parsing
    outcome: both top-level `idField` and top-level `method` are completely invariant. -/
theorem m12_params_mutation_preserves_envelope_routing
    (fields : List (String × JsonVal)) (newParams : JsonVal) (env : RpcEnvelope)
    (hOk : parseRpcEnvelope (.jObj fields) = .ok env) :
    ∃ env',
      parseRpcEnvelope (.jObj (setTopLevelField fields "params" newParams)) = .ok env' ∧
      env'.idField = env.idField ∧
      env'.method = env.method := by
  have hJsonrpc : assocLookup (setTopLevelField fields "params" newParams) "jsonrpc" =
      assocLookup fields "jsonrpc" :=
    assocLookup_setTopLevelField_ne fields "jsonrpc" "params" newParams (by decide)
  have hId : assocLookup (setTopLevelField fields "params" newParams) "id" =
      assocLookup fields "id" :=
    assocLookup_setTopLevelField_ne fields "id" "params" newParams (by decide)
  have hMethod : assocLookup (setTopLevelField fields "params" newParams) "method" =
      assocLookup fields "method" :=
    assocLookup_setTopLevelField_ne fields "method" "params" newParams (by decide)
  simp only [parseRpcEnvelope, hJsonrpc, hId, hMethod] at hOk ⊢
  cases hVer : assocLookup fields "jsonrpc" with
  | none => simp [hVer] at hOk
  | some v =>
    cases v with
    | jStr s =>
      by_cases hs : s = "2.0"
      · subst hs
        cases hIdVal : assocLookup fields "id" with
        | none =>
          cases hM : assocLookup fields "method" with
          | none => simp [hVer, hIdVal, hM] at hOk
          | some mv =>
            cases mv with
            | jStr m =>
              by_cases hm : m.isEmpty = true
              · simp [hVer, hIdVal, hM, hm] at hOk
              · simp [hVer, hIdVal, hM, hm] at hOk
                subst hOk
                exact ⟨{ idField := .absent, method := m, params := assocLookup (setTopLevelField fields "params" newParams) "params" }, by simp [hm], rfl, rfl⟩
            | _ => simp [hVer, hIdVal, hM] at hOk
        | some iv =>
          cases hRid : rpcIdFromVal iv with
          | none => simp [hVer, hIdVal, hRid] at hOk
          | some rid =>
            cases hM : assocLookup fields "method" with
            | none => simp [hVer, hIdVal, hRid, hM] at hOk
            | some mv =>
              cases mv with
              | jStr m =>
                by_cases hm : m.isEmpty = true
                · simp [hVer, hIdVal, hRid, hM, hm] at hOk
                · simp [hVer, hIdVal, hRid, hM, hm] at hOk
                  subst hOk
                  exact ⟨{ idField := .present rid, method := m, params := assocLookup (setTopLevelField fields "params" newParams) "params" }, by simp [hRid, hm], rfl, rfl⟩
              | _ => simp [hVer, hIdVal, hRid, hM] at hOk
      · simp [hVer, hs] at hOk
    | _ => simp [hVer] at hOk

/-- **Theorem 6 (`M12` — Absent Top-Level Method Never Spoofed by Nested `params`/`arguments`)**:
    If a JSON-RPC object has no top-level `"method"` key, `parseRpcEnvelope` ALWAYS fails closed
    with `.error .missingOrEmptyMethod`, regardless of nested `"method"` fields inside `"params"`. -/
theorem m12_nested_method_cannot_spoof_missing_toplevel
    (idVal : Option JsonVal) (paramsVal : JsonVal)
    (hIdOk : ∀ iv, idVal = some iv → (rpcIdFromVal iv).isSome = true) :
    let baseFields : List (String × JsonVal) :=
      [("jsonrpc", .jStr "2.0"), ("params", paramsVal)]
    let fields := match idVal with
      | none => baseFields
      | some iv => ("id", iv) :: baseFields
    parseRpcEnvelope (.jObj fields) = .error .missingOrEmptyMethod := by
  cases idVal with
  | none =>
    simp [parseRpcEnvelope, assocLookup]
  | some iv =>
    have hSome := hIdOk iv rfl
    cases hRid : rpcIdFromVal iv with
    | none => simp [hRid] at hSome
    | some rid =>
      simp [parseRpcEnvelope, assocLookup, hRid]

/-- **Theorem 7 (`M12` — Absent Top-Level ID Remains Notification Despite Nested `params.id`)**:
    A valid JSON-RPC notification (no top-level `"id"`) is ALWAYS parsed with `idField = .absent`
    and dispatched to `none`, even when `"params"` contains nested `"id"` values. -/
theorem m12_notification_immune_to_nested_id (m : String) (hm : m.isEmpty = false)
    (paramsVal : JsonVal) :
    let msg := JsonVal.jObj [
      ("jsonrpc", .jStr "2.0"),
      ("method", .jStr m),
      ("params", paramsVal)
    ]
    ∃ env, parseRpcEnvelope msg = .ok env ∧
      env.idField = .absent ∧
      dispatchRpcEnvelope env = none := by
  refine ⟨{ idField := .absent, method := m, params := some paramsVal }, ?_, rfl, rfl⟩
  simp [parseRpcEnvelope, assocLookup, hm]

/-- **Theorem 8 (`M12` — Request Dispatch Preserves Exact `RpcId` Type and Method)**:
    For every valid JSON-RPC request with top-level `id = encodeRpcId rid` and non-empty `method`,
    parsing and dispatching echoes back the exact `rid` (same constructor and payload) and `method`. -/
theorem m12_request_preserves_exact_id_and_method (rid : RpcId) (m : String)
    (hm : m.isEmpty = false) (paramsVal : JsonVal) :
    let msg := JsonVal.jObj [
      ("jsonrpc", .jStr "2.0"),
      ("id", encodeRpcId rid),
      ("method", .jStr m),
      ("params", paramsVal)
    ]
    ∃ env resp,
      parseRpcEnvelope msg = .ok env ∧
      dispatchRpcEnvelope env = some resp ∧
      resp.id = rid ∧
      resp.method = m := by
  refine ⟨{ idField := .present rid, method := m, params := some paramsVal },
          { id := rid, method := m, isErr := false }, ?_, rfl, rfl, rfl⟩
  simp [parseRpcEnvelope, assocLookup, m12_rpc_id_roundtrip, hm]

/-- **Theorem 9 (`M12` — Non-Object Root & Bad Protocol Version Fail Closed)**:
    Non-object JSON roots and objects with wrong `"jsonrpc"` version are rejected fail-closed. -/
theorem m12_invalid_root_and_version_rejected (v : JsonVal) (badVer : String)
    (hNotObj : ∀ fs, v ≠ .jObj fs) (hBad : badVer ≠ "2.0") :
    parseRpcEnvelope v = .error .notAnObject ∧
    parseRpcEnvelope (.jObj [("jsonrpc", .jStr badVer), ("method", .jStr "ping")]) =
      .error .invalidVersion := by
  constructor
  · cases v with
    | jObj fs => exact absurd rfl (hNotObj fs)
    | _ => rfl
  · simp [parseRpcEnvelope, assocLookup, hBad]

/-! ============================================================================
    Part 2: Codex M10.1 / M10.2 / M11 — Workspace Document Union & Overlay Model
    ============================================================================ -/

/-- Canonical `file://` URI identifier. -/
abbrev Uri := String

/-- Workspace-relative or absolute file path. -/
abbrev DocPath := String

/-- UTF-8 source text of a `.zed` document. -/
abbrev Content := String

/-- Deterministic content hash (abstracted as `Nat` for pure kernel verification). -/
abbrev DocHash := Nat

/-- Cached open document or transient unsaved editor overlay (`CachedDoc`). -/
structure CachedDoc where
  text       : Content
  isOverride : Bool
  deriving DecidableEq, Repr

/-- Virtual/disk `.zed` workspace file entry (`VirtualFileEntry` + confinement verdict). -/
structure VirtualFile where
  path     : DocPath
  confined : Bool
  uri      : Uri
  text     : Content
  deriving DecidableEq, Repr

/-- Pure model of the document layer of `McpLspBridge`. -/
structure WorkspaceState where
  openUris     : List Uri
  docs         : Uri → Option CachedDoc
  virtualFiles : List VirtualFile

/-- Looks up the first confined virtual file matching `u`. -/
def lookupVirtual (vfs : List VirtualFile) (u : Uri) : Option Content :=
  match vfs with
  | [] => none
  | vf :: rest =>
    if vf.confined && vf.uri == u then some vf.text
    else lookupVirtual rest u

/-- Effective workspace text for `u`: active `docs` overlay takes strict precedence over `virtualFiles`. -/
def effectiveDocText (ws : WorkspaceState) (u : Uri) : Option Content :=
  match ws.docs u with
  | some c => some c.text
  | none   => lookupVirtual ws.virtualFiles u

/-- Inserts `u` into a deduplicated URI list if not already present. -/
def insertUniqueUri (uris : List Uri) (u : Uri) : List Uri :=
  if uris.contains u then uris else uris ++ [u]

/-- Collects all confined virtual file URIs into `acc` without duplicates. -/
def collectVirtualUris (acc : List Uri) (vfs : List VirtualFile) : List Uri :=
  match vfs with
  | [] => acc
  | vf :: rest =>
    let acc' := if vf.confined then insertUniqueUri acc vf.uri else acc
    collectVirtualUris acc' rest

/-- Builds the deduplicated UNION of open/overlay URIs and confined virtual `.zed` URIs,
    mirroring `collect_bounded_workspace_sources` in `zed/selfhost/zedc/mcp_lsp_queries.zed`. -/
def collectUnionUris (ws : WorkspaceState) : List Uri :=
  let base := ws.openUris.foldl insertUniqueUri []
  collectVirtualUris base ws.virtualFiles

/-- Applies an unsaved in-memory `content` override on `u` (mirroring `sync_with_override`). -/
def syncWithOverride (ws : WorkspaceState) (u : Uri) (txt : Content) : WorkspaceState :=
  { ws with
    openUris := insertUniqueUri ws.openUris u
    docs     := fun k => if k == u then some { text := txt, isOverride := true } else ws.docs k }

/-- Clears a transient in-memory override on `u`, restoring disk/virtual state
    (mirroring `mcp_lsp_bridge_clear_override` / `sync_from_virtual_file`). -/
def clearOverride (ws : WorkspaceState) (u : Uri) : WorkspaceState :=
  match ws.docs u with
  | some c =>
    if c.isOverride then
      { ws with
        openUris := ws.openUris.filter (fun x => x != u)
        docs     := fun k => if k == u then none else ws.docs k }
    else
      ws
  | none => ws

/-! ### Part 2 Theorems: Workspace Union Preservation & Overlay Priority (M10.1, M10.2, M11) -/

theorem mem_insertUniqueUri_iff (uris : List Uri) (u x : Uri) :
    x ∈ insertUniqueUri uris u ↔ x ∈ uris ∨ x = u := by
  unfold insertUniqueUri
  by_cases h : u ∈ uris
  · simp only [List.contains_iff_mem.mpr h, ↓reduceIte]
    constructor
    · intro hx; exact Or.inl hx
    · rintro (hx | rfl)
      · exact hx
      · exact h
  · simp [h]

theorem mem_insertUniqueUri_self (uris : List Uri) (u : Uri) :
    u ∈ insertUniqueUri uris u :=
  (mem_insertUniqueUri_iff uris u u).mpr (Or.inr rfl)

theorem mem_insertUniqueUri_of_mem (uris : List Uri) (u x : Uri) (hx : x ∈ uris) :
    x ∈ insertUniqueUri uris u :=
  (mem_insertUniqueUri_iff uris u x).mpr (Or.inl hx)

theorem mem_foldl_insertUniqueUri (acc xs : List Uri) (x : Uri) :
    x ∈ xs.foldl insertUniqueUri acc ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, mem_insertUniqueUri_iff, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

theorem mem_collectVirtualUris (acc : List Uri) (vfs : List VirtualFile) (x : Uri) :
    x ∈ collectVirtualUris acc vfs ↔
      x ∈ acc ∨ ∃ vf ∈ vfs, vf.confined = true ∧ vf.uri = x := by
  induction vfs generalizing acc with
  | nil => simp [collectVirtualUris]
  | cons vf rest ih =>
    simp only [collectVirtualUris]
    by_cases hc : vf.confined = true
    · simp only [hc, ↓reduceIte, ih, mem_insertUniqueUri_iff]
      constructor
      · rintro ((h | rfl) | ⟨vf', hmem, hconf, huri⟩)
        · exact Or.inl h
        · exact Or.inr ⟨vf, List.mem_cons_self, hc, rfl⟩
        · exact Or.inr ⟨vf', List.mem_cons_of_mem _ hmem, hconf, huri⟩
      · rintro (h | ⟨vf', hmem, hconf, huri⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hmem with rfl | htl
          · exact Or.inl (Or.inr huri.symm)
          · exact Or.inr ⟨vf', htl, hconf, huri⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro (h | ⟨vf', hmem, hconf, huri⟩)
        · exact Or.inl h
        · exact Or.inr ⟨vf', List.mem_cons_of_mem _ hmem, hconf, huri⟩
      · rintro (h | ⟨vf', hmem, hconf, huri⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd hconf hc
          · exact Or.inr ⟨vf', htl, hconf, huri⟩

/-- **Theorem 10 (`M10.1` — Exact Union Membership Characterization)**:
    A URI `u` belongs to `collectUnionUris ws` if and only if `u` is an open/overlay URI
    in `ws.openUris` OR `u` is the URI of a confined virtual file in `ws.virtualFiles`. -/
theorem m10_collect_union_uris_iff (ws : WorkspaceState) (u : Uri) :
    u ∈ collectUnionUris ws ↔
      u ∈ ws.openUris ∨ ∃ vf ∈ ws.virtualFiles, vf.confined = true ∧ vf.uri = u := by
  unfold collectUnionUris
  rw [mem_collectVirtualUris, mem_foldl_insertUniqueUri]
  simp

/-- **Theorem 11 (`M10.1` — Virtual File A + Unsaved Overlay B Both Preserved in Union)**:
    When virtual file A is confined (not in `docs`) and unsaved overlay B is in `docs`
    (not in `virtualFiles`), BOTH A and B appear in `collectUnionUris` and resolve to their
    exact texts via `effectiveDocText`. -/
theorem m10_union_preserves_virtual_a_and_overlay_b
    (ws : WorkspaceState) (uA uB : Uri) (txtA txtB : Content)
    (hA_virt : lookupVirtual ws.virtualFiles uA = some txtA)
    (hA_mem : ∃ vf ∈ ws.virtualFiles, vf.confined = true ∧ vf.uri = uA)
    (hA_not_open : ws.docs uA = none)
    (hB_open : uB ∈ ws.openUris)
    (hB_doc : ws.docs uB = some { text := txtB, isOverride := true }) :
    uA ∈ collectUnionUris ws ∧
    uB ∈ collectUnionUris ws ∧
    effectiveDocText ws uA = some txtA ∧
    effectiveDocText ws uB = some txtB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (m10_collect_union_uris_iff ws uA).mpr (Or.inr hA_mem)
  · exact (m10_collect_union_uris_iff ws uB).mpr (Or.inl hB_open)
  · simp [effectiveDocText, hA_not_open, hA_virt]
  · simp [effectiveDocText, hB_doc]

/-- **Theorem 12 (`M10.2` — Overlay Strictly Shadows Virtual/Disk Text)**:
    Whenever `ws.docs u` holds a cached/override document with text `edited`,
    `effectiveDocText ws u` returns `some edited` regardless of what is in `virtualFiles`. -/
theorem m10_overlay_priority_over_virtual (ws : WorkspaceState) (u : Uri) (c : CachedDoc)
    (hDoc : ws.docs u = some c) :
    effectiveDocText ws u = some c.text := by
  simp [effectiveDocText, hDoc]

/-- **Theorem 13 (`M10.2` — Transient Override Apply-Then-Clear Restores Exact Disk Content)**:
    Applying an unsaved override `edited` on `u` makes `edited` immediately visible;
    subsequently clearing the override restores the exact underlying virtual/disk text. -/
theorem m10_override_lifetime_restores_disk (ws : WorkspaceState) (u : Uri) (edited : Content) :
    let ws1 := syncWithOverride ws u edited
    let ws2 := clearOverride ws1 u
    effectiveDocText ws1 u = some edited ∧
    effectiveDocText ws2 u = lookupVirtual ws.virtualFiles u := by
  simp [syncWithOverride, clearOverride, effectiveDocText]

/-- **Theorem 14 (`M10.2` — Frame Preservation Across Override Apply and Clear)**:
    Applying or clearing an override on `u` leaves `effectiveDocText` on every other URI
    `u' ≠ u` completely unchanged. -/
theorem m10_override_frame_preservation (ws : WorkspaceState) (u u' : Uri) (edited : Content)
    (hne : u' ≠ u) :
    let ws1 := syncWithOverride ws u edited
    let ws2 := clearOverride ws1 u
    effectiveDocText ws1 u' = effectiveDocText ws u' ∧
    effectiveDocText ws2 u' = effectiveDocText ws u' := by
  simp [syncWithOverride, clearOverride, effectiveDocText, hne]

/-- Helper: if no virtual file for `u` is confined, `lookupVirtual` returns `none`. -/
theorem lookupVirtual_none_of_unconfined (vfs : List VirtualFile) (u : Uri)
    (hUnconf : ∀ vf ∈ vfs, vf.uri = u → vf.confined = false) :
    lookupVirtual vfs u = none := by
  induction vfs with
  | nil => rfl
  | cons vf rest ih =>
    simp only [lookupVirtual]
    by_cases hUri : vf.uri = u
    · have hc := hUnconf vf List.mem_cons_self hUri
      simp [hc, ih (fun vf' hm hu => hUnconf vf' (List.mem_cons_of_mem _ hm) hu)]
    · have hUriB : (vf.uri == u) = false := beq_false_of_ne hUri
      simp [hUriB, ih (fun vf' hm hu => hUnconf vf' (List.mem_cons_of_mem _ hm) hu)]

/-- **Theorem 15 (`M10` — Unconfined Virtual Files Excluded Fail-Closed)**:
    If `u` is not open in `ws` and every virtual file entry for `u` is unconfined (`confined = false`),
    then `u` is excluded from `collectUnionUris` and `effectiveDocText ws u = none`. -/
theorem m10_unconfined_virtual_excluded (ws : WorkspaceState) (u : Uri)
    (hNotOpenUri : u ∉ ws.openUris)
    (hNoDoc : ws.docs u = none)
    (hUnconf : ∀ vf ∈ ws.virtualFiles, vf.uri = u → vf.confined = false) :
    u ∉ collectUnionUris ws ∧ effectiveDocText ws u = none := by
  constructor
  · rw [m10_collect_union_uris_iff]
    rintro (hOpen | ⟨vf, hmem, hconf, huri⟩)
    · exact hNotOpenUri hOpen
    · have hf := hUnconf vf hmem huri
      rw [hf] at hconf
      cases hconf
  · simp [effectiveDocText, hNoDoc, lookupVirtual_none_of_unconfined ws.virtualFiles u hUnconf]

/-- **Theorem 16 (`M11` — Changed Dependency Overlay Propagates While Preserving Importer)**:
    Updating a dependency URI `depUri` from `v1` to `v2` via `syncWithOverride` makes `v2`
    immediately visible on `depUri`, preserves `mainUri`'s effective text, and keeps both URIs
    in the workspace union. -/
theorem m11_dependency_overlay_propagation (ws : WorkspaceState)
    (mainUri depUri : Uri) (v2 : Content)
    (hMainOpen : mainUri ∈ ws.openUris)
    (hNe : mainUri ≠ depUri) :
    let ws' := syncWithOverride ws depUri v2
    effectiveDocText ws' depUri = some v2 ∧
    effectiveDocText ws' mainUri = effectiveDocText ws mainUri ∧
    depUri ∈ collectUnionUris ws' ∧
    mainUri ∈ collectUnionUris ws' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [syncWithOverride, effectiveDocText]
  · simp [syncWithOverride, effectiveDocText, hNe]
  · rw [m10_collect_union_uris_iff]
    exact Or.inl (mem_insertUniqueUri_self ws.openUris depUri)
  · rw [m10_collect_union_uris_iff]
    exact Or.inl (mem_insertUniqueUri_of_mem ws.openUris depUri mainUri hMainOpen)

/-! ============================================================================
    Part 3: Codex M10.3 — Non-Complete Cache Marking on Partial Failure
    ============================================================================ -/

/-- Workspace symbol entry collected from a single `.zed` document. -/
structure SymEntry where
  name : String
  uri  : Uri
  deriving DecidableEq, Repr

/-- Result of fallible parse-only indexing for one document. -/
inductive ParseOutcome where
  | ok (syms : List SymEntry)
  | err (msg : String)
  deriving DecidableEq, Repr

/-- Per-file content-hash symbol cache (`workspace_sym_file_cache`). -/
abbrev FileSymCache := Uri → Option (DocHash × List SymEntry)

/-- Empty per-file symbol cache. -/
def emptyFileCache : FileSymCache := fun _ => none

/-- Updates a single URI entry in `FileSymCache`. -/
def setFileCache (fc : FileSymCache) (u : Uri) (entry : DocHash × List SymEntry) : FileSymCache :=
  fun k => if k == u then some entry else fc k

/-- Removes a single URI entry from `FileSymCache`. -/
def removeFileCache (fc : FileSymCache) (u : Uri) : FileSymCache :=
  fun k => if k == u then none else fc k

/-- Workspace symbol index cache state mirroring `McpLspBridge`'s symbol-cache fields. -/
structure IndexState where
  workspaceSyms      : List SymEntry
  workspaceSymsValid : Bool
  workspaceSymsError : Option String
  parseErrors        : List Uri
  fileCache          : FileSymCache

/-- Initial unvalidated index state. -/
def emptyIndexState : IndexState := {
  workspaceSyms      := []
  workspaceSymsValid := false
  workspaceSymsError := none
  parseErrors        := []
  fileCache          := emptyFileCache
}

/-- Resolves symbols for one URI `u`, reusing `prevCache` on exact content-hash hit
    and otherwise invoking fallible `parseFn`. -/
def resolveUriSyms (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (u : Uri) : DocHash × ParseOutcome :=
  let txt := (effectiveDocText ws u).getD ""
  let h := hashFn txt
  match prevCache u with
  | some (ch, csyms) =>
    if ch == h then (h, .ok csyms) else (h, parseFn u txt)
  | none =>
    (h, parseFn u txt)

/-- Accumulator for the workspace indexing loop (`ensure_workspace_symbols_checked`). -/
structure IndexLoopAcc where
  syms     : List SymEntry
  fcache   : FileSymCache
  errs     : List Uri
  firstErr : Option String

/-- Executes one step of the workspace indexing loop for URI `u`. -/
def indexLoopStep (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (acc : IndexLoopAcc) (u : Uri) : IndexLoopAcc :=
  match (resolveUriSyms ws prevCache hashFn parseFn u).2 with
  | .ok fsyms =>
    { acc with
      syms   := acc.syms ++ fsyms
      fcache := setFileCache acc.fcache u ((resolveUriSyms ws prevCache hashFn parseFn u).1, fsyms) }
  | .err em =>
    { acc with
      errs     := acc.errs ++ [u]
      firstErr := match acc.firstErr with | none => some em | prev => prev }

/-- Runs the workspace indexing loop across a list of URIs. -/
def runIndexLoop (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uris : List Uri) (init : IndexLoopAcc) : IndexLoopAcc :=
  uris.foldl (indexLoopStep ws prevCache hashFn parseFn) init

/-- Populates `IndexState` across `collectUnionUris ws`, mirroring `ensure_workspace_symbols_checked`:
    short-circuits when `workspaceSymsValid = true`, otherwise scans all union URIs and sets
    `workspaceSymsValid := st.errs.isEmpty`. -/
def ensureWorkspaceSymbols (ws : WorkspaceState) (idx : IndexState)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome) : IndexState :=
  if idx.workspaceSymsValid then
    idx
  else
    let init : IndexLoopAcc := {
      syms     := []
      fcache   := emptyFileCache
      errs     := []
      firstErr := none
    }
    let st := runIndexLoop ws idx.fileCache hashFn parseFn (collectUnionUris ws) init
    {
      workspaceSyms      := st.syms
      workspaceSymsValid := st.errs.isEmpty
      workspaceSymsError := st.firstErr
      parseErrors        := st.errs
      fileCache          := st.fcache
    }

/-- Invalidates workspace symbol validity and removes `u` from the per-file hash cache
    (mirroring `commit_doc_update` / `mcp_lsp_bridge_invalidate_file`). -/
def invalidateIndexForUri (idx : IndexState) (u : Uri) : IndexState :=
  { idx with
    workspaceSymsValid := false
    fileCache          := removeFileCache idx.fileCache u }

/-! ### Part 3 Theorems: Non-Complete Cache Marking & Recovery (M10.3) -/

/-- Helper: `errs` in `runIndexLoop` is monotonically non-decreasing (existing errors are preserved). -/
theorem runIndexLoop_errs_mono (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uris : List Uri) (acc : IndexLoopAcc) (u : Uri) (hIn : u ∈ acc.errs) :
    u ∈ (runIndexLoop ws prevCache hashFn parseFn uris acc).errs := by
  induction uris generalizing acc with
  | nil => exact hIn
  | cons hd tl ih =>
    apply ih
    unfold indexLoopStep
    cases (resolveUriSyms ws prevCache hashFn parseFn hd).2 with
    | ok _ => exact hIn
    | err _ => exact List.mem_append_left _ hIn

/-- Helper: `firstErr.isSome` is monotonically preserved through `runIndexLoop`. -/
theorem runIndexLoop_firstErr_mono (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uris : List Uri) (acc : IndexLoopAcc) (hSome : acc.firstErr.isSome = true) :
    (runIndexLoop ws prevCache hashFn parseFn uris acc).firstErr.isSome = true := by
  induction uris generalizing acc with
  | nil => exact hSome
  | cons hd tl ih =>
    apply ih
    unfold indexLoopStep
    cases (resolveUriSyms ws prevCache hashFn parseFn hd).2 with
    | ok _ => exact hSome
    | err _ =>
      cases hfe : acc.firstErr with
      | none => simp [hfe] at hSome
      | some _ => rfl

/-- Helper: `syms` in `runIndexLoop` is monotonically non-decreasing. -/
theorem runIndexLoop_syms_mono (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uris : List Uri) (acc : IndexLoopAcc) (s : SymEntry) (hIn : s ∈ acc.syms) :
    s ∈ (runIndexLoop ws prevCache hashFn parseFn uris acc).syms := by
  induction uris generalizing acc with
  | nil => exact hIn
  | cons hd tl ih =>
    apply ih
    unfold indexLoopStep
    cases (resolveUriSyms ws prevCache hashFn parseFn hd).2 with
    | ok _ => exact List.mem_append_left _ hIn
    | err _ => exact hIn

/-- Helper: if `u ∈ uris` fails to resolve, `u` is in the final `errs` and `firstErr.isSome = true`. -/
theorem runIndexLoop_records_error (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uris : List Uri) (acc : IndexLoopAcc) (u : Uri) (em : String)
    (hMem : u ∈ uris)
    (hErr : (resolveUriSyms ws prevCache hashFn parseFn u).2 = .err em) :
    u ∈ (runIndexLoop ws prevCache hashFn parseFn uris acc).errs ∧
    (runIndexLoop ws prevCache hashFn parseFn uris acc).firstErr.isSome = true := by
  induction uris generalizing acc with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hMem with rfl | htl
    · simp only [runIndexLoop, List.foldl_cons]
      constructor
      · apply runIndexLoop_errs_mono
        simp [indexLoopStep, hErr]
      · apply runIndexLoop_firstErr_mono
        simp only [indexLoopStep, hErr]
        cases acc.firstErr <;> rfl
    · exact ih _ htl

/-- Helper: if `u ∈ uris` succeeds with `fsyms`, every `s ∈ fsyms` appears in final `syms`. -/
theorem runIndexLoop_records_valid_syms (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uris : List Uri) (acc : IndexLoopAcc) (u : Uri) (fsyms : List SymEntry)
    (hMem : u ∈ uris)
    (hOk : (resolveUriSyms ws prevCache hashFn parseFn u).2 = .ok fsyms) :
    ∀ s ∈ fsyms, s ∈ (runIndexLoop ws prevCache hashFn parseFn uris acc).syms := by
  induction uris generalizing acc with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hMem with rfl | htl
    · intro s hs
      simp only [runIndexLoop, List.foldl_cons]
      apply runIndexLoop_syms_mono
      simp only [indexLoopStep, hOk]
      exact List.mem_append_right _ hs
    · exact ih _ htl

/-- Helper: if every `u ∈ uris` resolves to `.ok`, `errs` and `firstErr` are unchanged. -/
theorem runIndexLoop_all_ok_preserves_errs (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uris : List Uri) (acc : IndexLoopAcc)
    (hAllOk : ∀ u ∈ uris, ∃ syms, (resolveUriSyms ws prevCache hashFn parseFn u).2 = .ok syms) :
    (runIndexLoop ws prevCache hashFn parseFn uris acc).errs = acc.errs ∧
    (runIndexLoop ws prevCache hashFn parseFn uris acc).firstErr = acc.firstErr := by
  induction uris generalizing acc with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
    obtain ⟨syms, hHd⟩ := hAllOk hd List.mem_cons_self
    have hTl : ∀ u ∈ tl, ∃ syms', (resolveUriSyms ws prevCache hashFn parseFn u).2 = .ok syms' :=
      fun u hu => hAllOk u (List.mem_cons_of_mem _ hu)
    have hRes := ih (indexLoopStep ws prevCache hashFn parseFn acc hd) hTl
    simpa only [runIndexLoop, List.foldl_cons, indexLoopStep, hHd] using hRes

/-- Helper: if `u` resolves to `.err`, `runIndexLoop` never writes `u` into `fcache` when
    `acc.fcache u = none`. -/
theorem runIndexLoop_err_not_cached (ws : WorkspaceState) (prevCache : FileSymCache)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uris : List Uri) (acc : IndexLoopAcc) (u : Uri) (em : String)
    (hInitNone : acc.fcache u = none)
    (hErr : (resolveUriSyms ws prevCache hashFn parseFn u).2 = .err em) :
    (runIndexLoop ws prevCache hashFn parseFn uris acc).fcache u = none := by
  induction uris generalizing acc with
  | nil => exact hInitNone
  | cons hd tl ih =>
    apply ih
    unfold indexLoopStep
    by_cases hEq : hd = u
    · subst hEq
      simp [hErr, hInitNone]
    · cases (resolveUriSyms ws prevCache hashFn parseFn hd).2 with
      | ok _ =>
        have hNeB : (u == hd) = false := beq_false_of_ne (Ne.symm hEq)
        simp [setFileCache, hNeB, hInitNone]
      | err _ => exact hInitNone

/-- **Theorem 17 (`M10.3` — Partial Failure NEVER Marks `workspaceSymsValid = true`)**:
    Whenever indexing runs (`idx.workspaceSymsValid = false`) and ANY URI `uBad` in the
    workspace union fails to parse, the resulting index MUST have `workspaceSymsValid = false`,
    `uBad ∈ parseErrors`, and `workspaceSymsError.isSome = true`. -/
theorem m10_partial_failure_never_marks_valid (ws : WorkspaceState) (idx : IndexState)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uBad : Uri) (em : String)
    (hInvalid : idx.workspaceSymsValid = false)
    (hMem : uBad ∈ collectUnionUris ws)
    (hErr : (resolveUriSyms ws idx.fileCache hashFn parseFn uBad).2 = .err em) :
    let idx' := ensureWorkspaceSymbols ws idx hashFn parseFn
    idx'.workspaceSymsValid = false ∧
    uBad ∈ idx'.parseErrors ∧
    idx'.workspaceSymsError.isSome = true := by
  have ⟨hErrMem, hFirstErr⟩ :=
    runIndexLoop_records_error ws idx.fileCache hashFn parseFn (collectUnionUris ws)
      { syms := [], fcache := emptyFileCache, errs := [], firstErr := none } uBad em hMem hErr
  have hNonEmpty : (runIndexLoop ws idx.fileCache hashFn parseFn (collectUnionUris ws)
      { syms := [], fcache := emptyFileCache, errs := [], firstErr := none }).errs.isEmpty = false := by
    cases hList : (runIndexLoop ws idx.fileCache hashFn parseFn (collectUnionUris ws)
        { syms := [], fcache := emptyFileCache, errs := [], firstErr := none }).errs with
    | nil => rw [hList] at hErrMem; cases hErrMem
    | cons _ _ => rfl
  simp only [ensureWorkspaceSymbols, hInvalid, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hNonEmpty, hErrMem, hFirstErr⟩

/-- **Theorem 18 (`M10.3` — Partial Failure Still Retains Valid Sibling Symbols)**:
    Even when `uBad` fails to parse during workspace indexing, every healthy sibling file
    `uGood ∈ collectUnionUris ws` still has all of its symbols collected in `workspaceSyms`. -/
theorem m10_partial_failure_retains_valid_siblings (ws : WorkspaceState) (idx : IndexState)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uGood uBad : Uri) (goodSyms : List SymEntry) (em : String)
    (hInvalid : idx.workspaceSymsValid = false)
    (hGoodMem : uGood ∈ collectUnionUris ws)
    (hBadMem : uBad ∈ collectUnionUris ws)
    (hGoodOk : (resolveUriSyms ws idx.fileCache hashFn parseFn uGood).2 = .ok goodSyms)
    (hBadErr : (resolveUriSyms ws idx.fileCache hashFn parseFn uBad).2 = .err em) :
    let idx' := ensureWorkspaceSymbols ws idx hashFn parseFn
    idx'.workspaceSymsValid = false ∧
    (∀ s ∈ goodSyms, s ∈ idx'.workspaceSyms) := by
  have hNotValid := (m10_partial_failure_never_marks_valid ws idx hashFn parseFn uBad em
    hInvalid hBadMem hBadErr).1
  have hSyms := runIndexLoop_records_valid_syms ws idx.fileCache hashFn parseFn
    (collectUnionUris ws) { syms := [], fcache := emptyFileCache, errs := [], firstErr := none }
    uGood goodSyms hGoodMem hGoodOk
  refine ⟨hNotValid, ?_⟩
  simp only [ensureWorkspaceSymbols, hInvalid, Bool.false_eq_true, ↓reduceIte]
  exact hSyms

/-- **Theorem 19 (`M10.3` — Failing File Never Poisoned Into Per-File Hash Cache)**:
    A file that fails to parse during `ensureWorkspaceSymbols` has `fileCache uBad = none`
    in the resulting `IndexState`. -/
theorem m10_failed_file_never_cached (ws : WorkspaceState) (idx : IndexState)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uBad : Uri) (em : String)
    (hInvalid : idx.workspaceSymsValid = false)
    (hErr : (resolveUriSyms ws idx.fileCache hashFn parseFn uBad).2 = .err em) :
    (ensureWorkspaceSymbols ws idx hashFn parseFn).fileCache uBad = none := by
  simp only [ensureWorkspaceSymbols, hInvalid, Bool.false_eq_true, ↓reduceIte]
  exact runIndexLoop_err_not_cached ws idx.fileCache hashFn parseFn (collectUnionUris ws)
    { syms := [], fcache := emptyFileCache, errs := [], firstErr := none } uBad em rfl hErr

/-- **Theorem 20 (`M10.3` — All-Valid Workspace Marks Cache Valid with Zero Errors)**:
    When every URI in `collectUnionUris ws` succeeds, `ensureWorkspaceSymbols` marks
    `workspaceSymsValid = true`, `parseErrors = []`, and `workspaceSymsError = none`. -/
theorem m10_all_valid_marks_cache_valid (ws : WorkspaceState) (idx : IndexState)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (hInvalid : idx.workspaceSymsValid = false)
    (hAllOk : ∀ u ∈ collectUnionUris ws,
      ∃ syms, (resolveUriSyms ws idx.fileCache hashFn parseFn u).2 = .ok syms) :
    let idx' := ensureWorkspaceSymbols ws idx hashFn parseFn
    idx'.workspaceSymsValid = true ∧
    idx'.parseErrors = [] ∧
    idx'.workspaceSymsError = none := by
  have ⟨hErrs, hFirst⟩ := runIndexLoop_all_ok_preserves_errs ws idx.fileCache hashFn parseFn
    (collectUnionUris ws) { syms := [], fcache := emptyFileCache, errs := [], firstErr := none }
    hAllOk
  simp [ensureWorkspaceSymbols, hInvalid, hErrs, hFirst]

/-- **Theorem 21 (`M10.3` — Clean Retry Recovery Without Manual Flag Invalidation)**:
    If a transient error on `uBad` leaves `idx1 = ensureWorkspaceSymbols wsErr idx0 ...`,
    then fixing `wsErr` into `wsFixed` (without manually clearing `idx1.workspaceSymsValid`)
    and re-running `ensureWorkspaceSymbols wsFixed idx1 ...` recovers cleanly:
    `idx2.workspaceSymsValid = true`, `idx2.parseErrors = []`, and every symbol of `uBad`
    in `wsFixed` is now present in `idx2.workspaceSyms`. -/
theorem m10_retry_recovers_without_manual_invalidation
    (wsErr wsFixed : WorkspaceState) (idx0 : IndexState)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (uBad : Uri) (em : String) (recSyms : List SymEntry)
    (hInvalid0 : idx0.workspaceSymsValid = false)
    (hBadMemErr : uBad ∈ collectUnionUris wsErr)
    (hBadErr : (resolveUriSyms wsErr idx0.fileCache hashFn parseFn uBad).2 = .err em)
    (hBadMemFixed : uBad ∈ collectUnionUris wsFixed)
    (hAllOkFixed : ∀ u ∈ collectUnionUris wsFixed,
      ∃ syms, (resolveUriSyms wsFixed (ensureWorkspaceSymbols wsErr idx0 hashFn parseFn).fileCache
        hashFn parseFn u).2 = .ok syms)
    (hRecOk : (resolveUriSyms wsFixed (ensureWorkspaceSymbols wsErr idx0 hashFn parseFn).fileCache
      hashFn parseFn uBad).2 = .ok recSyms) :
    let idx1 := ensureWorkspaceSymbols wsErr idx0 hashFn parseFn
    let idx2 := ensureWorkspaceSymbols wsFixed idx1 hashFn parseFn
    idx1.workspaceSymsValid = false ∧
    idx2.workspaceSymsValid = true ∧
    idx2.parseErrors = [] ∧
    (∀ s ∈ recSyms, s ∈ idx2.workspaceSyms) := by
  have h1 := (m10_partial_failure_never_marks_valid wsErr idx0 hashFn parseFn uBad em
    hInvalid0 hBadMemErr hBadErr).1
  have ⟨h2Valid, h2Errs, _⟩ := m10_all_valid_marks_cache_valid wsFixed
    (ensureWorkspaceSymbols wsErr idx0 hashFn parseFn) hashFn parseFn h1 hAllOkFixed
  have h2Syms := runIndexLoop_records_valid_syms wsFixed
    (ensureWorkspaceSymbols wsErr idx0 hashFn parseFn).fileCache hashFn parseFn
    (collectUnionUris wsFixed)
    { syms := [], fcache := emptyFileCache, errs := [], firstErr := none }
    uBad recSyms hBadMemFixed hRecOk
  refine ⟨h1, h2Valid, h2Errs, ?_⟩
  rw [ensureWorkspaceSymbols, h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact h2Syms

/-- **Theorem 22 (`M10.3` — Valid Cache Hit Short-Circuits & Preserves State)**:
    When `idx.workspaceSymsValid = true`, `ensureWorkspaceSymbols` returns `idx` unchanged. -/
theorem m10_valid_cache_short_circuits (ws : WorkspaceState) (idx : IndexState)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (hValid : idx.workspaceSymsValid = true) :
    ensureWorkspaceSymbols ws idx hashFn parseFn = idx := by
  simp [ensureWorkspaceSymbols, hValid]

/-- **Theorem 23 (`M10.3` — Targeted URI Invalidation Clears Flag & Only Target File Cache)**:
    `invalidateIndexForUri idx u` resets `workspaceSymsValid = false`, removes `u` from
    `fileCache`, and preserves `fileCache` entries for every other URI `u' ≠ u`. -/
theorem m10_invalidate_uri_preserves_other_file_caches (idx : IndexState) (u u' : Uri)
    (hne : u' ≠ u) :
    let idx' := invalidateIndexForUri idx u
    idx'.workspaceSymsValid = false ∧
    idx'.fileCache u = none ∧
    idx'.fileCache u' = idx.fileCache u' := by
  have hneB : (u' == u) = false := beq_false_of_ne hne
  simp [invalidateIndexForUri, removeFileCache, hneB]

/-! ============================================================================
    Part 4: Master End-to-End Composition Theorem (Codex M10 + M11 + M12)
    ============================================================================ -/

/-- **Theorem 24 (`M10 + M11 + M12` — Master Composition Soundness Theorem)**:
    Simultaneously certifies:
    1. Strict JSON-RPC 2.0 envelope separation (exact `RpcId` preservation and immunity to
       nested `"method"` / `"id"` spoofing inside `"params"`),
    2. Workspace document union preservation (virtual file A + unsaved overlay B) with
       strict overlay priority and clean disk restoration on clear,
    3. Non-complete cache marking on partial parse failure with intact sibling indexing
       and clean retry recovery without manual cache invalidation. -/
theorem codex_m10_m11_m12_mcp_envelope_index_sound
    (rid : RpcId) (method : String) (hm : method.isEmpty = false)
    (spoofParams : JsonVal)
    (ws : WorkspaceState) (uA uB : Uri) (txtA txtB editedA : Content)
    (hA_virt : lookupVirtual ws.virtualFiles uA = some txtA)
    (hA_mem : ∃ vf ∈ ws.virtualFiles, vf.confined = true ∧ vf.uri = uA)
    (hA_not_open : ws.docs uA = none)
    (hB_open : uB ∈ ws.openUris)
    (hB_doc : ws.docs uB = some { text := txtB, isOverride := true })
    (wsErr wsFixed : WorkspaceState) (uBad : Uri) (em : String) (recSyms : List SymEntry)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome)
    (hBadMemErr : uBad ∈ collectUnionUris wsErr)
    (hBadErr : (resolveUriSyms wsErr emptyIndexState.fileCache hashFn parseFn uBad).2 = .err em)
    (hBadMemFixed : uBad ∈ collectUnionUris wsFixed)
    (hAllOkFixed : ∀ u ∈ collectUnionUris wsFixed,
      ∃ syms, (resolveUriSyms wsFixed
        (ensureWorkspaceSymbols wsErr emptyIndexState hashFn parseFn).fileCache
        hashFn parseFn u).2 = .ok syms)
    (hRecOk : (resolveUriSyms wsFixed
      (ensureWorkspaceSymbols wsErr emptyIndexState hashFn parseFn).fileCache
      hashFn parseFn uBad).2 = .ok recSyms) :
    -- (1) M12: Request envelope preserves exact RpcId & method despite spoofed params
    (∃ env resp,
      parseRpcEnvelope (.jObj [
        ("jsonrpc", .jStr "2.0"),
        ("id", encodeRpcId rid),
        ("method", .jStr method),
        ("params", spoofParams)
      ]) = .ok env ∧
      dispatchRpcEnvelope env = some resp ∧
      resp.id = rid ∧
      resp.method = method) ∧
    -- (2) M10.1 + M10.2: Union preserves virtual A and overlay B, and override restores disk
    (uA ∈ collectUnionUris ws ∧
      uB ∈ collectUnionUris ws ∧
      effectiveDocText ws uA = some txtA ∧
      effectiveDocText ws uB = some txtB ∧
      effectiveDocText (syncWithOverride ws uA editedA) uA = some editedA ∧
      effectiveDocText (clearOverride (syncWithOverride ws uA editedA) uA) uA = some txtA) ∧
    -- (3) M10.3: Partial error does not cache valid=true, and retry recovers cleanly
    (let idx1 := ensureWorkspaceSymbols wsErr emptyIndexState hashFn parseFn
      let idx2 := ensureWorkspaceSymbols wsFixed idx1 hashFn parseFn
      idx1.workspaceSymsValid = false ∧
      idx2.workspaceSymsValid = true ∧
      idx2.parseErrors = [] ∧
      (∀ s ∈ recSyms, s ∈ idx2.workspaceSyms)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact m12_request_preserves_exact_id_and_method rid method hm spoofParams
  · have ⟨hUA, hUB, hEffA, hEffB⟩ :=
      m10_union_preserves_virtual_a_and_overlay_b ws uA uB txtA txtB
        hA_virt hA_mem hA_not_open hB_open hB_doc
    have ⟨hOvA, hClrA⟩ := m10_override_lifetime_restores_disk ws uA editedA
    rw [hA_virt] at hClrA
    exact ⟨hUA, hUB, hEffA, hEffB, hOvA, hClrA⟩
  · exact m10_retry_recovers_without_manual_invalidation wsErr wsFixed emptyIndexState
      hashFn parseFn uBad em recSyms rfl hBadMemErr hBadErr hBadMemFixed hAllOkFixed hRecOk

/-! ============================================================================
    Part 5: Constructive Negative-Control Counterexamples & Impossibility Proofs
    ============================================================================ -/

/-- Buggy ID renderer that conflates `rpcNull` with `"0"`. -/
def buggyRenderRpcIdConflatingNull : RpcId → String
  | .rpcNull  => "0"
  | .rpcNum n => n
  | .rpcStr s => "\"" ++ s ++ "\""

/-- **Negative Control 1 (`M12` — Buggy `null`-to-`"0"` Serializer Loses Injectivity)**:
    A serializer mapping `rpcNull` to `"0"` collides on `rpcNull` vs `rpcNum "0"`,
    whereas strict `renderRpcIdJson` keeps them distinct. -/
theorem neg_ctrl_m12_buggy_null_to_zero_conflation :
    buggyRenderRpcIdConflatingNull .rpcNull = buggyRenderRpcIdConflatingNull (.rpcNum "0") ∧
    renderRpcIdJson .rpcNull ≠ renderRpcIdJson (.rpcNum "0") := by
  exact ⟨rfl, by decide⟩

/-- Buggy recursive field extractor that searches nested objects inside `"params"` / `"arguments"`. -/
def buggyRecursiveLookup (v : JsonVal) (key : String) : Option JsonVal :=
  match v with
  | .jObj fields =>
    match assocLookup fields key with
    | some found => some found
    | none =>
      let rec scanFields : List (String × JsonVal) → Option JsonVal
        | [] => none
        | (_, child) :: rest =>
          match buggyRecursiveLookup child key with
          | some found => some found
          | none       => scanFields rest
      scanFields fields
  | _ => none

/-- **Negative Control 2 (`M12` — Buggy Recursive Extractor Spoofed by Nested `params.arguments.method`)**:
    On a malformed message lacking a top-level `"method"` but carrying a nested
    `params.arguments.method = "shutdown"`, a naive recursive extractor is spoofed into
    returning `"shutdown"`, whereas strict `parseRpcEnvelope` rejects it fail-closed. -/
theorem neg_ctrl_m12_naive_recursive_method_spoof :
    let spoofMsg := JsonVal.jObj [
      ("jsonrpc", .jStr "2.0"),
      ("id", .jNum "7"),
      ("params", .jObj [
        ("arguments", .jObj [
          ("method", .jStr "shutdown")
        ])
      ])
    ]
    buggyRecursiveLookup spoofMsg "method" = some (.jStr "shutdown") ∧
    parseRpcEnvelope spoofMsg = .error .missingOrEmptyMethod := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 3 (`M12` — Non-Primitive `id` Types Rejected Fail-Closed)**:
    Boolean, array, and object `"id"` values are rejected with `.error .invalidIdType`
    (never silently coerced to `0` or dropped to notifications). -/
theorem neg_ctrl_m12_invalid_id_types_rejected :
    let mkMsg (idVal : JsonVal) := JsonVal.jObj [
      ("jsonrpc", .jStr "2.0"),
      ("id", idVal),
      ("method", .jStr "tools/list")
    ]
    parseRpcEnvelope (mkMsg (.jBool true)) = .error .invalidIdType ∧
    parseRpcEnvelope (mkMsg (.jArr [])) = .error .invalidIdType ∧
    parseRpcEnvelope (mkMsg (.jObj [])) = .error .invalidIdType := by
  exact ⟨rfl, rfl, rfl⟩

/-- Buggy workspace source lookup that reads ONLY `virtualFiles` and ignores `docs` overlays. -/
def buggyVirtualOnlyDocText (ws : WorkspaceState) (u : Uri) : Option Content :=
  lookupVirtual ws.virtualFiles u

/-- **Negative Control 4 (`M10.1 / M10.2` — Virtual-Only Lookup Loses Unsaved Overlay & Edits)**:
    Scanning only `virtualFiles` misses unsaved file B (`none`) and serves stale disk text
    for edited file A, whereas `effectiveDocText` sees both accurately. -/
theorem neg_ctrl_m10_virtual_only_misses_overlay_and_edits :
    let uA := "file:///ws/a.zed"
    let uB := "file:///ws/b.zed"
    let ws : WorkspaceState := {
      openUris     := [uA, uB]
      docs         := fun u =>
        if u == uA then some { text := "edited_alpha", isOverride := true }
        else if u == uB then some { text := "beta_fn", isOverride := true }
        else none
      virtualFiles := [{ path := "/ws/a.zed", confined := true, uri := uA, text := "disk_alpha" }]
    }
    buggyVirtualOnlyDocText ws uB = none ∧
    buggyVirtualOnlyDocText ws uA = some "disk_alpha" ∧
    effectiveDocText ws uB = some "beta_fn" ∧
    effectiveDocText ws uA = some "edited_alpha" := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Buggy workspace symbol indexer that unconditionally sets `workspaceSymsValid := true`
    even when `st.errs` is non-empty. -/
def buggyEnsureWorkspaceSymbolsAlwaysValid (ws : WorkspaceState) (idx : IndexState)
    (hashFn : Content → DocHash) (parseFn : Uri → Content → ParseOutcome) : IndexState :=
  if idx.workspaceSymsValid then
    idx
  else
    let init : IndexLoopAcc := {
      syms     := []
      fcache   := emptyFileCache
      errs     := []
      firstErr := none
    }
    let st := runIndexLoop ws idx.fileCache hashFn parseFn (collectUnionUris ws) init
    {
      workspaceSyms      := st.syms
      workspaceSymsValid := true
      workspaceSymsError := st.firstErr
      parseErrors        := st.errs
      fileCache          := st.fcache
    }

/-- **Negative Control 5 (`M10.3` — Unconditionally Marking Cache Valid Blocks Retry Recovery)**:
    When a buggy indexer marks `workspaceSymsValid = true` despite a parse error on `c.zed`,
    retrying after `c.zed` is fixed short-circuits and permanently loses `recovered_fn`,
    whereas strict `ensureWorkspaceSymbols` leaves `workspaceSymsValid = false` and recovers
    `recovered_fn` on retry. -/
theorem neg_ctrl_m10_buggy_always_valid_blocks_retry :
    let uA := "file:///ws/a.zed"
    let uC := "file:///ws/c.zed"
    let wsErr : WorkspaceState := {
      openUris := []
      docs := fun _ => none
      virtualFiles := [
        { path := "/ws/a.zed", confined := true, uri := uA, text := "good" },
        { path := "/ws/c.zed", confined := true, uri := uC, text := "broken" }
      ]
    }
    let wsFixed : WorkspaceState := {
      openUris := []
      docs := fun _ => none
      virtualFiles := [
        { path := "/ws/a.zed", confined := true, uri := uA, text := "good" },
        { path := "/ws/c.zed", confined := true, uri := uC, text := "recovered" }
      ]
    }
    let hashFn : Content → DocHash := fun s => s.length
    let parseFn : Uri → Content → ParseOutcome := fun u txt =>
      if txt == "good" then .ok [{ name := "good_fn", uri := u }]
      else if txt == "recovered" then .ok [{ name := "recovered_fn", uri := u }]
      else .err "syntax error"
    let buggy1 := buggyEnsureWorkspaceSymbolsAlwaysValid wsErr emptyIndexState hashFn parseFn
    let buggy2 := buggyEnsureWorkspaceSymbolsAlwaysValid wsFixed buggy1 hashFn parseFn
    let strict1 := ensureWorkspaceSymbols wsErr emptyIndexState hashFn parseFn
    let strict2 := ensureWorkspaceSymbols wsFixed strict1 hashFn parseFn
    buggy1.workspaceSymsValid = true ∧
    ({ name := "recovered_fn", uri := uC } : SymEntry) ∉ buggy2.workspaceSyms ∧
    strict1.workspaceSymsValid = false ∧
    strict2.workspaceSymsValid = true ∧
    ({ name := "recovered_fn", uri := uC } : SymEntry) ∈ strict2.workspaceSyms := by
  refine ⟨rfl, ?_, rfl, rfl, ?_⟩
  · decide
  · decide

/-- **Negative Control 6 (`M10` — Unconfined Escape Path Excluded from Union and Lookup)**:
    A virtual file outside the workspace root (`confined = false`) is absent from both
    `collectUnionUris` and `effectiveDocText`. -/
theorem neg_ctrl_m10_unconfined_escape_excluded :
    let uEsc := "file:///etc/secret.zed"
    let ws : WorkspaceState := {
      openUris     := []
      docs         := fun _ => none
      virtualFiles := [{ path := "/etc/secret.zed", confined := false, uri := uEsc, text := "secret" }]
    }
    uEsc ∉ collectUnionUris ws ∧ effectiveDocText ws uEsc = none := by
  exact ⟨by decide, rfl⟩

/-! ============================================================================
    Part 6: Zero-Trust Kernel Verification Audit (`#print axioms` on EVERY Theorem)
    ============================================================================ -/

#print axioms m12_rpc_id_roundtrip
#print axioms m12_encode_rpc_id_injective
#print axioms m12_zero_null_to_zero_conflation
#print axioms m12_rpc_id_wire_disjoint
#print axioms assocLookup_setTopLevelField_ne
#print axioms m12_params_mutation_preserves_envelope_routing
#print axioms m12_nested_method_cannot_spoof_missing_toplevel
#print axioms m12_notification_immune_to_nested_id
#print axioms m12_request_preserves_exact_id_and_method
#print axioms m12_invalid_root_and_version_rejected
#print axioms m10_collect_union_uris_iff
#print axioms m10_union_preserves_virtual_a_and_overlay_b
#print axioms m10_overlay_priority_over_virtual
#print axioms m10_override_lifetime_restores_disk
#print axioms m10_override_frame_preservation
#print axioms m10_unconfined_virtual_excluded
#print axioms m11_dependency_overlay_propagation
#print axioms m10_partial_failure_never_marks_valid
#print axioms m10_partial_failure_retains_valid_siblings
#print axioms m10_failed_file_never_cached
#print axioms m10_all_valid_marks_cache_valid
#print axioms m10_retry_recovers_without_manual_invalidation
#print axioms m10_valid_cache_short_circuits
#print axioms m10_invalidate_uri_preserves_other_file_caches
#print axioms codex_m10_m11_m12_mcp_envelope_index_sound
#print axioms neg_ctrl_m12_buggy_null_to_zero_conflation
#print axioms neg_ctrl_m12_naive_recursive_method_spoof
#print axioms neg_ctrl_m12_invalid_id_types_rejected
#print axioms neg_ctrl_m10_virtual_only_misses_overlay_and_edits
#print axioms neg_ctrl_m10_buggy_always_valid_blocks_retry
#print axioms neg_ctrl_m10_unconfined_escape_excluded

end ZedVerify.CodexM10M11M12McpEnvelopeIndexSound
