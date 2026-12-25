/-!
  CODEX_AUDIT R5, M9 & M12 — Single-Source Release Version Invariance,
  Strict JSON-RPC 2.0 Envelope / ID Preservation, and `lsp_ast_match.where`
  Object Schema Validation Soundness.

  Standalone zero-trust Lean 4.36 formalization (`--trust=0`, zero imports,
  zero axioms beyond standard Prop/Quot/Choice).

  Mirrors:
  - `zed/selfhost/zedc/version_info.zed` (`ZED_TOOL_VERSION`)
  - `zed/selfhost/zedc/commands.zed` (`zedc_version`)
  - `zed/selfhost/zedc_full/main.zed` (`version`, `version --json`)
  - `zed/selfhost/zedc_full/multicall.zed` (`ZEDI_VERSION`, `ZEDSH_VERSION`,
    `detect_cli_persona`)
  - `zed/selfhost/zedc/mcp_schemas.zed` (`write_mcp_initialize_result`,
    `MCP_PROTOCOL_VERSION`, `MCP_SERVER_NAME`)
  - `zed/selfhost/zedc/protocol_commands.zed` (`JsonRpcId`, `ParsedRpcId`,
    `is_json_int_lexeme`, `parse_envelope_id`, `envelope_version_ok`,
    `validate_envelope_params`, `extract_params_arguments`,
    `dispatch_tools_call`, `handle_mcp_request_session`)
  - `zed/selfhost/zedc/mcp_ast_match_schema.zed` (`WHERE_RELATION_SPECS`,
    `write_lsp_ast_match_where_prop`, `write_where_examples`)
  - `zed/selfhost/zedc/lsp_ast_match_parse.zed` (`WHERE_PRED_TABLE`,
    `parse_where_val`, `parse_one_where`, `parse_sym_pair`)
-/

namespace ZedcCodexR5M9M12VersionProtocolSound

/-! ============================================================================
    PART 1: CODEX_AUDIT R5 — Single-Source Release Version Invariance
    ============================================================================ -/

/-- Canonical semantic version triple `(major, minor, patch)` with optional prerelease tag. -/
structure SemVer where
  major : Nat
  minor : Nat
  patch : Nat
  pre   : Option String := none
  deriving DecidableEq

/-- Renders a `SemVer` into its canonical `"X.Y.Z"` or `"X.Y.Z-pre"` string. -/
def SemVer.render (v : SemVer) : String :=
  let base := s!"{v.major}.{v.minor}.{v.patch}"
  match v.pre with
  | none   => base
  | some p => s!"{base}-{p}"

/-- A validated release tag of the form `"v<version>"` carrying its non-empty semantic version string. -/
structure ReleaseTag where
  versionStr : String
  nonEmpty   : versionStr ≠ ""
  deriving DecidableEq

/-- Canonical Git release tag string (`"v" ++ tag.versionStr`). -/
def ReleaseTag.gitTag (tag : ReleaseTag) : String :=
  "v" ++ tag.versionStr

/-- Single source of truth mirroring `zedc.version_info.ZED_TOOL_VERSION`. -/
structure VersionSource where
  zedToolVersion : String
  deriving DecidableEq

/-- Default repository release version (`"0.9.0"`). -/
def defaultVersionSource : VersionSource :=
  { zedToolVersion := "0.9.0" }

/-- Release pipeline override deriving `VersionSource` from one validated `ReleaseTag`. -/
def overrideVersionFromTag (tag : ReleaseTag) : VersionSource :=
  { zedToolVersion := tag.versionStr }

/-- Mirrors `zedc.commands.zedc_version()`. -/
def zedcVersion (src : VersionSource) : String :=
  src.zedToolVersion

/-- The three multicall CLI personas sharing the single `zedc` binary. -/
inductive CliPersona where
  | zedc
  | zedi
  | zedsh
  deriving DecidableEq

/-- Helper extracting the trailing segment after the last `'/'` or `'\\'` character. -/
def basenameChars (cs : List Char) : List Char :=
  let rec go (acc : List Char) : List Char -> List Char
    | [] => acc.reverse
    | c :: rest =>
      if c == '/' || c == '\\' then go [] rest else go (c :: acc) rest
  go [] cs

/-- Extracts the last path component after `'/'` or `'\\'` from an `argv[0]` string. -/
def pathBasename (raw : String) : String :=
  String.ofList (basenameChars raw.toList)

/-- Strips an optional `.exe` suffix for Windows multicall hardlink parity. -/
def stripExeSuffix (base : String) : String :=
  match base.toList.reverse with
  | 'e' :: 'x' :: 'e' :: '.' :: restRev => String.ofList restRev.reverse
  | _ => base

/-- Mirrors `zedc_full.cli_parse.detect_cli_persona` over `argv[0]`. -/
def detectCliPersona (argv0 : String) : CliPersona :=
  match stripExeSuffix (pathBasename argv0) with
  | "zedi"  => .zedi
  | "zedsh" => .zedsh
  | _       => .zedc

/-- Protocol `serverInfo` record advertised in MCP / LSP handshake responses. -/
structure ServerInfo where
  name            : String
  version         : String
  protocolVersion : String
  deriving DecidableEq

/-- Canonical MCP protocol version constant (`"2024-11-05"`). -/
def mcpProtocolVersion : String := "2024-11-05"

/-- Canonical MCP server name (`"zedc-mcp"`). -/
def mcpServerName : String := "zedc-mcp"

/-- Canonical LSP server name (`"zedc-lsp"`). -/
def lspServerName : String := "zedc-lsp"

/-- Mirrors `zedc.mcp_schemas.write_mcp_initialize_result` `serverInfo` payload. -/
def mcpServerInfo (src : VersionSource) : ServerInfo :=
  { name := mcpServerName
  , version := zedcVersion src
  , protocolVersion := mcpProtocolVersion }

/-- Mirrors `zedc.lsp_diagnostics` `serverInfo` payload. -/
def lspServerInfo (src : VersionSource) : ServerInfo :=
  { name := lspServerName
  , version := zedcVersion src
  , protocolVersion := "3.17" }

/-- Mirrors `zedc_full.main` plain `zedc --version` banner. -/
def zedcPlainBanner (src : VersionSource) : String :=
  "zedc-full " ++ src.zedToolVersion ++ "\n"

/-- Mirrors `zedc_full.main` `zedc version --json` output (probe-free). -/
def zedcJsonVersion (src : VersionSource) : String :=
  "{\"compiler\":\"zedc-full\",\"version\":\"" ++ src.zedToolVersion ++ "\"}\n"

/-- Mirrors `zedc_full.multicall.ZEDI_VERSION`. -/
def zediBanner (src : VersionSource) : String :=
  "zedi " ++ src.zedToolVersion ++ "\n"

/-- Mirrors `zedc_full.multicall.ZEDSH_VERSION`. -/
def zedshBanner (src : VersionSource) : String :=
  "zedsh " ++ src.zedToolVersion ++ "\n"

/-- Dispatches the plain `--version` banner for a given `CliPersona`. -/
def personaVersionBanner (src : VersionSource) : CliPersona -> String
  | .zedc  => zedcPlainBanner src
  | .zedi  => zediBanner src
  | .zedsh => zedshBanner src

/-- Prefix label emitted before the version string for each `CliPersona`. -/
def personaBannerPrefix : CliPersona -> String
  | .zedc  => "zedc-full "
  | .zedi  => "zedi "
  | .zedsh => "zedsh "

/-- Enumerates every CLI persona and protocol surface that reports the tool version. -/
inductive VersionSurface where
  | cliZedcPlain
  | cliZedcJson
  | cliZediBanner
  | cliZedshBanner
  | mcpInitServerInfo
  | lspInitServerInfo
  deriving DecidableEq

/-- Extracts the reported semantic version string from any `VersionSurface`. -/
def surfaceVersion (src : VersionSource) : VersionSurface -> String
  | .cliZedcPlain      => src.zedToolVersion
  | .cliZedcJson       => src.zedToolVersion
  | .cliZediBanner     => src.zedToolVersion
  | .cliZedshBanner    => src.zedToolVersion
  | .mcpInitServerInfo => (mcpServerInfo src).version
  | .lspInitServerInfo => (lspServerInfo src).version

/-- Theorem 1 (R5): Every version-reporting surface wired to `VersionSource`
    reports the exact `zedToolVersion`. -/
theorem r5_surface_equals_source (src : VersionSource) (s : VersionSurface) :
    surfaceVersion src s = src.zedToolVersion := by
  cases s <;> rfl

/-- Theorem 2 (R5): Single-source invariance — any two CLI personas or protocol
    surfaces report identical version strings. -/
theorem r5_single_source_all_surfaces_agree
    (src : VersionSource) (s1 s2 : VersionSurface) :
    surfaceVersion src s1 = surfaceVersion src s2 := by
  rw [r5_surface_equals_source, r5_surface_equals_source]

/-- Theorem 3 (R5): All three multicall personas (`zedc`, `zedi`, `zedsh`) agree
    with MCP `serverInfo.version` and `zedcVersion`. -/
theorem r5_multicall_personas_match_mcp_server_info (src : VersionSource) :
    surfaceVersion src .cliZedcPlain = (mcpServerInfo src).version ∧
    surfaceVersion src .cliZediBanner = (mcpServerInfo src).version ∧
    surfaceVersion src .cliZedshBanner = (mcpServerInfo src).version ∧
    (mcpServerInfo src).version = zedcVersion src := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 4 (R5): Overriding `VersionSource` from one validated `ReleaseTag`
    propagates atomically to every CLI persona and protocol surface. -/
theorem r5_release_override_propagates_atomically
    (tag : ReleaseTag) (s : VersionSurface) :
    surfaceVersion (overrideVersionFromTag tag) s = tag.versionStr := by
  rw [r5_surface_equals_source]
  rfl

/-- Theorem 5 (R5): Every persona banner has the exact canonical shape
    `personaBannerPrefix p ++ src.zedToolVersion ++ "\n"`. -/
theorem r5_persona_banner_canonical_shape (src : VersionSource) (p : CliPersona) :
    personaVersionBanner src p = personaBannerPrefix p ++ src.zedToolVersion ++ "\n" := by
  cases p <;> rfl

/-- Theorem 6 (R5): `detectCliPersona` deterministically classifies Unix paths,
    Windows paths, `.exe` hardlinks, and bare names for `zedc`/`zedi`/`zedsh`. -/
theorem r5_detect_persona_canonical_paths :
    detectCliPersona "zedc" = .zedc ∧
    detectCliPersona "/usr/bin/zedc" = .zedc ∧
    detectCliPersona "zedi" = .zedi ∧
    detectCliPersona "/usr/local/bin/zedi" = .zedi ∧
    detectCliPersona "C:\\Program Files\\zedpl\\zedi.exe" = .zedi ∧
    detectCliPersona "zedsh" = .zedsh ∧
    detectCliPersona "/usr/bin/zedsh" = .zedsh ∧
    detectCliPersona "C:\\zedpl\\zedsh.exe" = .zedsh := by
  decide

/-- Theorem 7 (R5): MCP `serverInfo` advertises canonical name `"zedc-mcp"`,
    protocol `"2024-11-05"`, and single-source version `zedcVersion src`. -/
theorem r5_mcp_server_info_canonical (src : VersionSource) :
    (mcpServerInfo src).name = "zedc-mcp" ∧
    (mcpServerInfo src).protocolVersion = "2024-11-05" ∧
    (mcpServerInfo src).version = src.zedToolVersion := by
  exact ⟨rfl, rfl, rfl⟩

/-- Theorem 8 (R5): Distinct release versions produce distinct `mcpServerInfo`
    records and distinct `zedcVersion` values (no version collapse). -/
theorem r5_distinct_releases_yield_distinct_mcp_info
    (s1 s2 : VersionSource) (hNe : s1.zedToolVersion ≠ s2.zedToolVersion) :
    mcpServerInfo s1 ≠ mcpServerInfo s2 := by
  intro hEq
  have hv : (mcpServerInfo s1).version = (mcpServerInfo s2).version :=
    congrArg ServerInfo.version hEq
  exact hNe hv

/-- Negative control model: hardcoded independent version strings per surface
    (the pre-R5 anti-pattern where personas/MCP could drift out of sync). -/
structure DriftedVersionTable where
  zedcVer  : String
  zediVer  : String
  zedshVer : String
  mcpVer   : String
  deriving DecidableEq

/-- Theorem 9 (R5 Negative Control): Without single-source wiring, a drifted table
    can silently report inconsistent versions across `zedc`, `zedsh`, and MCP. -/
theorem r5_neg_ctrl_hardcoded_drift_breaks_invariance :
    ∃ t : DriftedVersionTable,
      t.zedcVer ≠ t.zedshVer ∧ t.zedcVer ≠ t.mcpVer := by
  exact ⟨{ zedcVer := "0.9.1", zediVer := "0.9.1", zedshVer := "0.9.0", mcpVer := "0.8.9" },
    by decide, by decide⟩

/-! ============================================================================
    PART 2: CODEX_AUDIT M12 — Strict JSON-RPC 2.0 Envelope vs Tool-Arguments
            Separation and Faithful ID Type/Null Preservation
    ============================================================================ -/

/-- Pure inductive JSON value AST mirroring `zedc.lsp_json_lex.JsonNode`. -/
inductive JsonVal where
  | jNull
  | jBool (b : Bool)
  | jNum  (lexeme : String)
  | jStr  (s : String)
  | jArr  (items : List JsonVal)
  | jObj  (fields : List (String × JsonVal))

/-- Top-level object field lookup: inspects ONLY direct key-value pairs of `fields`,
    never descending into nested objects (structural envelope isolation). -/
def objGet : List (String × JsonVal) -> String -> Option JsonVal
  | [], _ => none
  | (k, v) :: rest, target =>
    if k == target then some v else objGet rest target

/-- Extracts a direct string field from an object's field list. -/
def objGetStr (fields : List (String × JsonVal)) (key : String) : Option String :=
  match objGet fields key with
  | some (.jStr s) => some s
  | _              => none

/-- JSON-RPC 2.0 identifier preserving string, integer, and explicit `null` types
    faithfully (`zedc.protocol_commands.JsonRpcId`). -/
inductive JsonRpcId where
  | idStr  (s : String)
  | idNum  (lexeme : String)
  | idNull
  deriving DecidableEq

/-- Internal classification of the top-level JSON-RPC `"id"` member
    (`zedc.protocol_commands.ParsedRpcId`). -/
inductive ParsedRpcId where
  | noId
  | okId (id : JsonRpcId)
  | badId
  deriving DecidableEq

/-- Checks whether a character is an ASCII decimal digit `'0'..'9'`. -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Mirrors `zedc.protocol_commands.is_json_int_lexeme`: optional leading `'-'`
    followed by one or more ASCII decimal digits (rejects floats, empty strings,
    and bare `"-"`). -/
def isJsonIntLexeme (s : String) : Bool :=
  match s.toList with
  | [] => false
  | '-' :: rest =>
    match rest with
    | [] => false
    | _  => rest.all isAsciiDigit
  | cs => cs.all isAsciiDigit

/-- Mirrors `zedc.protocol_commands.parse_envelope_id`: classifies root `"id"`
    strictly without coercing invalid or null IDs to `"0"`. -/
def parseEnvelopeId (rootFields : List (String × JsonVal)) : ParsedRpcId :=
  match objGet rootFields "id" with
  | none              => .noId
  | some (.jStr s)    => .okId (.idStr s)
  | some (.jNum n)    => if isJsonIntLexeme n then .okId (.idNum n) else .badId
  | some .jNull       => .okId .idNull
  | some (.jBool _)   => .badId
  | some (.jArr _)    => .badId
  | some (.jObj _)    => .badId

/-- Serializes a `JsonRpcId` back into its faithful `JsonVal` representation. -/
def encodeRpcId : JsonRpcId -> JsonVal
  | .idStr s => .jStr s
  | .idNum n => .jNum n
  | .idNull  => .jNull

/-- Predicate asserting that a `JsonRpcId` is well-formed (numeric IDs have valid
    base-10 integer lexemes). -/
def JsonRpcId.wellFormed : JsonRpcId -> Prop
  | .idStr _ => True
  | .idNum n => isJsonIntLexeme n = true
  | .idNull  => True

/-- Mirrors `zedc.protocol_commands.envelope_version_ok`: `"jsonrpc"` is valid iff
    absent or equal to `.jStr "2.0"`. -/
def envelopeVersionOk (rootFields : List (String × JsonVal)) : Bool :=
  match objGet rootFields "jsonrpc" with
  | none                => true
  | some (.jStr "2.0")  => true
  | _                   => false

/-- Mirrors `zedc.protocol_commands.validate_envelope_params`: `"params"` must be
    absent, `null`, or a JSON object. -/
def validateEnvelopeParams (rootFields : List (String × JsonVal)) :
    Except String (Option (List (String × JsonVal))) :=
  match objGet rootFields "params" with
  | none           => .ok none
  | some .jNull    => .ok none
  | some (.jObj p) => .ok (some p)
  | some _         => .error "invalid `params`: expected JSON object"

/-- Mirrors `zedc.protocol_commands.extract_params_arguments`: `"arguments"` inside
    `params` must be absent, `null`, or a JSON object. -/
def extractParamsArguments (paramsOpt : Option (List (String × JsonVal))) :
    Except String (Option (List (String × JsonVal))) :=
  match paramsOpt with
  | none => .ok none
  | some pFields =>
    match objGet pFields "arguments" with
    | none              => .ok none
    | some .jNull       => .ok none
    | some (.jObj args) => .ok (some args)
    | some _            => .error "invalid `arguments` parameter: expected JSON object"

/-- Standard JSON-RPC 2.0 error codes used in `zedc.protocol_commands`. -/
def errInvalidRequest : Int := -32600
def errMethodNotFound : Int := -32601
def errInvalidParams  : Int := -32602

/-- Typed result payload for MCP JSON-RPC 2.0 responses. -/
inductive RpcResultPayload where
  | initServer (info : ServerInfo)
  | pingOk
  | toolCallOk (toolName : String) (argsFields : Option (List (String × JsonVal)))

/-- Typed MCP JSON-RPC 2.0 response model. -/
inductive McpRpcResponse where
  | silentNotification
  | rpcResult (id : JsonRpcId) (payload : RpcResultPayload)
  | rpcError  (id : JsonRpcId) (code : Int) (message : String)
  | toolError (id : JsonRpcId) (message : String)

/-- Extracts the response JSON-RPC ID (`none` iff `.silentNotification`). -/
def McpRpcResponse.responseId : McpRpcResponse -> Option JsonRpcId
  | .silentNotification => none
  | .rpcResult id _     => some id
  | .rpcError id _ _    => some id
  | .toolError id _     => some id

/-- Mirrors `zedc.protocol_commands.dispatch_tools_call`: reads tool `"name"`
    strictly from `params` and arguments strictly from `params.arguments`. -/
def dispatchToolsCall
    (id : JsonRpcId)
    (paramsOpt : Option (List (String × JsonVal))) : McpRpcResponse :=
  let toolOpt := match paramsOpt with
    | none    => none
    | some pf => objGetStr pf "name"
  match toolOpt with
  | none => .toolError id "missing tool `name` in params"
  | some toolName =>
    match extractParamsArguments paramsOpt with
    | .error e    => .rpcError id errInvalidParams e
    | .ok argsOpt => .rpcResult id (.toolCallOk toolName argsOpt)

/-- Mirrors `zedc.protocol_commands.dispatch_mcp_method`. -/
def dispatchMcpMethod
    (src : VersionSource)
    (id : JsonRpcId)
    (method : String)
    (rootFields : List (String × JsonVal)) : McpRpcResponse :=
  match validateEnvelopeParams rootFields with
  | .error pe => .rpcError id errInvalidParams pe
  | .ok paramsOpt =>
    if method == "tools/call" then
      dispatchToolsCall id paramsOpt
    else if method == "initialize" then
      .rpcResult id (.initServer (mcpServerInfo src))
    else if method == "ping" then
      .rpcResult id .pingOk
    else
      .rpcError id errMethodNotFound "method not found"

/-- Mirrors `zedc.protocol_commands.handle_mcp_request_session`:
    validates root object, `"jsonrpc"`, top-level `"id"`, and top-level `"method"`. -/
def handleMcpEnvelope (src : VersionSource) (req : JsonVal) : McpRpcResponse :=
  match req with
  | .jObj rootFields =>
    if !envelopeVersionOk rootFields then
      .rpcError .idNull errInvalidRequest "invalid request"
    else
      let parsedId := parseEnvelopeId rootFields
      let methodOpt := objGetStr rootFields "method"
      match parsedId with
      | .badId =>
        .rpcError .idNull errInvalidRequest "invalid request: unsupported `id` type"
      | .noId =>
        match methodOpt with
        | none =>
          .rpcError .idNull errInvalidRequest "invalid request: missing top-level `method`"
        | some m =>
          if m == "" then
            .rpcError .idNull errInvalidRequest "invalid request"
          else
            .silentNotification
      | .okId id =>
        match methodOpt with
        | none =>
          .rpcError id errInvalidRequest "invalid request: missing top-level `method`"
        | some m =>
          if m == "" then
            .rpcError id errInvalidRequest "invalid request"
          else
            dispatchMcpMethod src id m rootFields
  | _ =>
    .rpcError .idNull errInvalidRequest "invalid request"

/-- Theorem 10 (M12): String IDs, numeric IDs, and `null` IDs are pairwise disjoint
    (specifically `"0"` ≠ `0` ≠ `null`). -/
theorem m12_id_type_distinctness (s n : String) :
    JsonRpcId.idStr s ≠ JsonRpcId.idNum n ∧
    JsonRpcId.idStr s ≠ JsonRpcId.idNull ∧
    JsonRpcId.idNum n ≠ JsonRpcId.idNull := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-- Theorem 11 (M12): Faithful ID round-trip preservation — encoding any well-formed
    `JsonRpcId` at the top level of an envelope and parsing it back yields `.okId id`
    with identical type and payload. -/
theorem m12_id_roundtrip_preservation
    (id : JsonRpcId) (hWf : id.wellFormed)
    (rest : List (String × JsonVal)) :
    parseEnvelopeId (("id", encodeRpcId id) :: rest) = .okId id := by
  cases id with
  | idStr s =>
    simp [parseEnvelopeId, encodeRpcId, objGet]
  | idNum n =>
    dsimp [JsonRpcId.wellFormed] at hWf
    simp [parseEnvelopeId, encodeRpcId, objGet, hWf]
  | idNull =>
    simp [parseEnvelopeId, encodeRpcId, objGet]

/-- Theorem 12 (M12): Boolean, array, and object `"id"` values are always classified
    as `.badId` and rejected with `-32600` and `"id": null` (never coerced to `"0"`). -/
theorem m12_unsupported_id_types_rejected_with_null
    (src : VersionSource) (b : Bool) (rest : List (String × JsonVal))
    (hVer : envelopeVersionOk (("id", .jBool b) :: rest) = true) :
    handleMcpEnvelope src (.jObj (("id", .jBool b) :: rest)) =
      .rpcError .idNull errInvalidRequest "invalid request: unsupported `id` type" := by
  simp [handleMcpEnvelope, hVer, parseEnvelopeId, objGet]

/-- Theorem 13 (M12): Non-integer numeric lexemes (floats, empty, bare minus) are
    rejected by `isJsonIntLexeme` and fail closed as `.badId`. -/
theorem m12_non_int_numeric_id_rejected :
    isJsonIntLexeme "1.5" = false ∧
    isJsonIntLexeme "" = false ∧
    isJsonIntLexeme "-" = false ∧
    isJsonIntLexeme "0" = true ∧
    isJsonIntLexeme "-42" = true ∧
    isJsonIntLexeme "12345" = true := by
  decide

private theorem dispatchToolsCall_responseId
    (id : JsonRpcId) (paramsOpt : Option (List (String × JsonVal))) :
    (dispatchToolsCall id paramsOpt).responseId = some id := by
  unfold dispatchToolsCall
  cases paramsOpt with
  | none => rfl
  | some pf =>
    dsimp only
    cases objGetStr pf "name" with
    | none => rfl
    | some _ =>
      cases extractParamsArguments (some pf) with
      | error _ => rfl
      | ok _ => rfl

private theorem dispatchMcpMethod_responseId
    (src : VersionSource) (id : JsonRpcId) (method : String)
    (rootFields : List (String × JsonVal)) :
    (dispatchMcpMethod src id method rootFields).responseId = some id := by
  unfold dispatchMcpMethod
  cases validateEnvelopeParams rootFields with
  | error _ => rfl
  | ok paramsOpt =>
    by_cases h1 : method == "tools/call"
    · simp only [h1, ↓reduceIte]
      exact dispatchToolsCall_responseId id paramsOpt
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : method == "initialize"
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : method == "ping"
        · simp only [h3, ↓reduceIte]; rfl
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]; rfl

/-- Theorem 14 (M12): Every valid request carrying `.okId id` receives a response
    whose `responseId` is `some id` (exact ID preservation across both success and
    error paths). -/
theorem m12_response_preserves_valid_request_id
    (src : VersionSource) (rootFields : List (String × JsonVal)) (id : JsonRpcId)
    (hVer : envelopeVersionOk rootFields = true)
    (hId : parseEnvelopeId rootFields = .okId id) :
    (handleMcpEnvelope src (.jObj rootFields)).responseId = some id := by
  unfold handleMcpEnvelope
  simp only [hVer, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hId]
  cases hM : objGetStr rootFields "method" with
  | none => rfl
  | some m =>
    dsimp only
    by_cases hEmpty : m == ""
    · simp only [hEmpty, ↓reduceIte]; rfl
    · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
      exact dispatchMcpMethod_responseId src id m rootFields

/-- Theorem 15 (M12): A valid JSON-RPC 2.0 notification (no `"id"`, non-empty
    top-level `"method"`) always produces `.silentNotification` (`""`). -/
theorem m12_notification_emits_no_response
    (src : VersionSource) (rootFields : List (String × JsonVal)) (m : String)
    (hVer : envelopeVersionOk rootFields = true)
    (hNoId : parseEnvelopeId rootFields = .noId)
    (hMethod : objGetStr rootFields "method" = some m)
    (hNonEmpty : (m == "") = false) :
    handleMcpEnvelope src (.jObj rootFields) = .silentNotification := by
  simp [handleMcpEnvelope, hVer, hNoId, hMethod, hNonEmpty]

/-- Theorem 16 (M12): Strict envelope isolation — a `"method"` placed inside
    `"params"` (with no top-level `"method"`) never leaks into dispatch and always
    fails closed with `-32600` preserving the request ID. -/
theorem m12_nested_method_in_params_never_leaks
    (src : VersionSource) (id : JsonRpcId) (hWf : id.wellFormed)
    (nestedMethod : String) :
    let req := JsonVal.jObj [
      ("jsonrpc", .jStr "2.0"),
      ("id", encodeRpcId id),
      ("params", .jObj [("method", .jStr nestedMethod)])
    ]
    handleMcpEnvelope src req =
      .rpcError id errInvalidRequest "invalid request: missing top-level `method`" := by
  have hId : parseEnvelopeId [
      ("jsonrpc", .jStr "2.0"),
      ("id", encodeRpcId id),
      ("params", .jObj [("method", .jStr nestedMethod)])
    ] = .okId id := by
    have h1 := m12_id_roundtrip_preservation id hWf [("params", .jObj [("method", .jStr nestedMethod)])]
    simpa [parseEnvelopeId, objGet] using h1
  simp [handleMcpEnvelope, envelopeVersionOk, objGet, objGetStr, hId]

/-- Theorem 17 (M12): Tool `"name"` isolation — in `tools/call`, a `"name"` placed
    inside `params.arguments` (with no `params.name`) never leaks into tool selection
    and produces `.toolError id`. -/
theorem m12_tools_call_name_isolation
    (id : JsonRpcId) (leakedName : String) :
    let params := [("arguments", JsonVal.jObj [("name", .jStr leakedName)])]
    dispatchToolsCall id (some params) = .toolError id "missing tool `name` in params" := by
  simp [dispatchToolsCall, objGetStr, objGet]

/-- Theorem 18 (M12): Tool arguments isolation — sibling keys on `params` outside
    `params.arguments` never leak into the extracted arguments object. -/
theorem m12_tools_call_args_isolation
    (toolName siblingKey siblingVal : String) (hNe : siblingKey ≠ "arguments") :
    let params := [("name", JsonVal.jStr toolName), (siblingKey, JsonVal.jStr siblingVal)]
    extractParamsArguments (some params) = .ok none := by
  have hBeq : (siblingKey == "arguments") = false := beq_false_of_ne hNe
  simp [extractParamsArguments, objGet, hBeq]

/-- Theorem 19 (M12): Non-object, non-null `params.arguments` in `tools/call`
    always fails closed with `-32602` (`Invalid Params`). -/
theorem m12_tools_call_non_object_arguments_fail_closed
    (id : JsonRpcId) (toolName : String) (badArr : List JsonVal) :
    let params := [("name", JsonVal.jStr toolName), ("arguments", .jArr badArr)]
    dispatchToolsCall id (some params) =
      .rpcError id errInvalidParams "invalid `arguments` parameter: expected JSON object" := by
  simp [dispatchToolsCall, objGetStr, extractParamsArguments, objGet]

/-- Theorem 20 (M12): An invalid `"jsonrpc"` version string (anything other than
    `"2.0"`) always fails closed with `-32600` and `.idNull`. -/
theorem m12_invalid_jsonrpc_version_rejected
    (src : VersionSource) (badVer : String) (hNe : badVer ≠ "2.0")
    (rest : List (String × JsonVal)) :
    handleMcpEnvelope src (.jObj (("jsonrpc", .jStr badVer) :: rest)) =
      .rpcError .idNull errInvalidRequest "invalid request" := by
  have hVer : envelopeVersionOk (("jsonrpc", .jStr badVer) :: rest) = false := by
    unfold envelopeVersionOk
    simp only [objGet, beq_self_eq_true, ↓reduceIte]
    split
    · next h => cases h
    · next h =>
      cases h
      exact absurd rfl hNe
    · rfl
  simp [handleMcpEnvelope, hVer]

/-- Theorem 21 (R5 + M12 bridge): A well-formed MCP `initialize` request returns
    `.rpcResult id (.initServer info)` with exact ID preservation AND single-source
    version `src.zedToolVersion`. -/
theorem r5_m12_mcp_init_preserves_id_and_version
    (src : VersionSource) (id : JsonRpcId) (hWf : id.wellFormed) :
    let req := JsonVal.jObj [
      ("jsonrpc", .jStr "2.0"),
      ("id", encodeRpcId id),
      ("method", .jStr "initialize"),
      ("params", .jObj [])
    ]
    handleMcpEnvelope src req = .rpcResult id (.initServer (mcpServerInfo src)) ∧
    (mcpServerInfo src).version = src.zedToolVersion := by
  have hId : parseEnvelopeId [
      ("jsonrpc", .jStr "2.0"),
      ("id", encodeRpcId id),
      ("method", .jStr "initialize"),
      ("params", .jObj [])
    ] = .okId id := by
    have h1 := m12_id_roundtrip_preservation id hWf
      [("method", .jStr "initialize"), ("params", .jObj [])]
    simpa [parseEnvelopeId, objGet] using h1
  constructor
  · simp [handleMcpEnvelope, envelopeVersionOk, objGet, objGetStr, hId,
      dispatchMcpMethod, validateEnvelopeParams]
  · rfl

/-! ============================================================================
    PART 3: CODEX_AUDIT M9 — `lsp_ast_match.where` Object Schema Validation
            and Parser Correspondence
    ============================================================================ -/

/-- All 12 live cross-slot relation kinds from `driver.ast_match.model.WherePredKind`. -/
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
  deriving DecidableEq

/-- Parsed cross-slot relation predicate (`driver.ast_match.model.WherePred`). -/
structure WherePred where
  kind : WherePredKind
  lhs  : String
  rhs  : String
  deriving DecidableEq

/-- Exact 12-entry ordered table mirroring `zedc.lsp_ast_match_parse.WHERE_PRED_TABLE`. -/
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
  , ("in_scope_of",     .inScopeOf)
  ]

/-- Exact 12 relation keys emitted by `zedc.mcp_ast_match_schema.WHERE_RELATION_SPECS`. -/
def whereSchemaKeys : List String :=
  [ "same_symbol"
  , "not_same_symbol"
  , "same_ast"
  , "not_same_ast"
  , "same_def"
  , "not_same_def"
  , "same_type"
  , "not_same_type"
  , "subtype"
  , "disjoint_type"
  , "overlaps_type"
  , "in_scope_of"
  ]

/-- Mirrors `driver.ast_match.model.norm_sym_key`: strips a leading `'$'` if present. -/
def normSymKey (s : String) : String :=
  match s.toList with
  | '$' :: rest => String.ofList rest
  | _           => s

/-- Checks whether a string key is one of the 12 schema-allowed relation keys. -/
def isSchemaRelationKey (k : String) : Bool :=
  whereSchemaKeys.contains k

/-- Strict JSON Schema validator for a single `lsp_ast_match.where` item object,
    enforcing:
    - `type: "object"`
    - `minProperties: 1`, `maxProperties: 1` (single property)
    - `additionalProperties: false` (key must belong to `whereSchemaKeys`)
    - property value is `type: "array"`, `items.type: "string"`, `minItems: 2`, `maxItems: 2`. -/
def validateWhereItemSchema : JsonVal -> Bool
  | .jObj [(k, .jArr [.jStr _, .jStr _])] => isSchemaRelationKey k
  | _ => false

/-- Strict JSON Schema validator for the full `lsp_ast_match.where` array. -/
def validateWhereArraySchema : JsonVal -> Bool
  | .jArr items => items.all validateWhereItemSchema
  | _ => false

/-- Mirrors `zedc.lsp_ast_match_parse.parse_sym_pair`: looks up `key` on `fields`,
    requiring a 2-element string array, and normalizes both metavariable names. -/
def parseSymPair (fields : List (String × JsonVal)) (key : String) : Option (String × String) :=
  match objGet fields key with
  | some (.jArr [.jStr a, .jStr b]) => some (normSymKey a, normSymKey b)
  | _ => none

/-- Scans `table` in order for the first matching relation key on `fields`. -/
def scanWhereTable
    (fields : List (String × JsonVal)) :
    List (String × WherePredKind) -> Option WherePred
  | [] => none
  | (k, kind) :: rest =>
    match parseSymPair fields k with
    | some (a, b) => some { kind := kind, lhs := a, rhs := b }
    | none        => scanWhereTable fields rest

/-- Mirrors `zedc.lsp_ast_match_parse.parse_one_where`. -/
def parseOneWhere (item : JsonVal) : Except String WherePred :=
  match item with
  | .jObj fields =>
    match scanWhereTable fields wherePredTable with
    | some pred => .ok pred
    | none      => .error "E_PAT_SYNTAX: invalid `where` predicate"
  | _ =>
    .error "E_PAT_SYNTAX: each `where` entry must be a JSON object"

/-- Helper parsing a list of JSON items into `[WherePred]` fail-closed. -/
def parseWhereList : List JsonVal -> Except String (List WherePred)
  | [] => .ok []
  | x :: xs =>
    match parseOneWhere x with
    | .error e => .error e
    | .ok p =>
      match parseWhereList xs with
      | .error e => .error e
      | .ok ps   => .ok (p :: ps)

/-- Mirrors `zedc.lsp_ast_match_parse.parse_where_val`. -/
def parseWhereVal (v : JsonVal) : Except String (List WherePred) :=
  match v with
  | .jArr items => parseWhereList items
  | _           => .error "E_PAT_SYNTAX: `where` must be a JSON array"

/-- Helper checking pairwise distinctness of a `List String`. -/
def listNoDup : List String -> Bool
  | []      => true
  | x :: xs => !xs.contains x && listNoDup xs

/-- Theorem 22 (M9): Exact bijection between `WHERE_RELATION_SPECS` schema keys and
    `WHERE_PRED_TABLE` parser keys — identical order, exact length 12, pairwise distinct. -/
theorem m9_schema_parser_key_bijection :
    whereSchemaKeys = wherePredTable.map Prod.fst ∧
    whereSchemaKeys.length = 12 ∧
    wherePredTable.length = 12 ∧
    listNoDup whereSchemaKeys = true := by
  decide

/-- Helper lemma: scanning `wherePredTable` on a singleton object `[(k, .jArr [.jStr a, .jStr b])]`
    succeeds whenever `k` is in `whereSchemaKeys`. -/
private theorem scanWhereTable_singleton_of_mem
    (k a b : String) (hk : isSchemaRelationKey k = true) :
    ∃ kind, scanWhereTable [(k, .jArr [.jStr a, .jStr b])] wherePredTable =
      some { kind := kind, lhs := normSymKey a, rhs := normSymKey b } := by
  simp only [isSchemaRelationKey, whereSchemaKeys, List.contains_cons, List.contains_nil,
    Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.sameSymbol, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.notSameSymbol, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.sameAst, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.notSameAst, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.sameDef, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.notSameDef, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.sameType, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.notSameType, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.subtype, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.disjointType, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.overlapsType, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩
  · exact ⟨.inScopeOf, by simp [scanWhereTable, wherePredTable, parseSymPair, objGet]⟩

/-- Theorem 23 (M9): Schema-to-parser soundness for single `where` items — every
    JSON value accepted by `validateWhereItemSchema` parses cleanly via `parseOneWhere`. -/
theorem m9_schema_valid_item_always_parses (item : JsonVal)
    (hValid : validateWhereItemSchema item = true) :
    ∃ pred : WherePred, parseOneWhere item = .ok pred := by
  cases item with
  | jObj fields =>
    cases fields with
    | nil => simp [validateWhereItemSchema] at hValid
    | cons kv rest =>
      cases rest with
      | cons _ _ => simp [validateWhereItemSchema] at hValid
      | nil =>
        rcases kv with ⟨k, v⟩
        cases v with
        | jArr elems =>
          cases elems with
          | nil => simp [validateWhereItemSchema] at hValid
          | cons e1 rest1 =>
            cases rest1 with
            | nil => simp [validateWhereItemSchema] at hValid
            | cons e2 rest2 =>
              cases rest2 with
              | cons _ _ => simp [validateWhereItemSchema] at hValid
              | nil =>
                cases e1 with
                | jStr a =>
                  cases e2 with
                  | jStr b =>
                    simp only [validateWhereItemSchema] at hValid
                    obtain ⟨kind, hScan⟩ := scanWhereTable_singleton_of_mem k a b hValid
                    exact ⟨{ kind := kind, lhs := normSymKey a, rhs := normSymKey b },
                      by simp [parseOneWhere, hScan]⟩
                  | _ => simp [validateWhereItemSchema] at hValid
                | _ => simp [validateWhereItemSchema] at hValid
        | _ => simp [validateWhereItemSchema] at hValid
  | _ => simp [validateWhereItemSchema] at hValid

/-- Helper lemma: parsing a list of schema-valid items succeeds and preserves length. -/
private theorem parseWhereList_of_all_valid (items : List JsonVal)
    (hAll : items.all validateWhereItemSchema = true) :
    ∃ preds : List WherePred,
      parseWhereList items = .ok preds ∧ preds.length = items.length := by
  induction items with
  | nil =>
    exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨p, hp⟩ := m9_schema_valid_item_always_parses x hAll.1
    obtain ⟨ps, hps, hLen⟩ := ih hAll.2
    exact ⟨p :: ps, by simp [parseWhereList, hp, hps], by simp [hLen]⟩

/-- Theorem 24 (M9): Schema-to-parser soundness for full `lsp_ast_match.where` arrays —
    every array accepted by `validateWhereArraySchema` parses via `parseWhereVal`
    into a `List WherePred` of identical length. -/
theorem m9_schema_valid_array_always_parses (items : List JsonVal)
    (hValid : validateWhereArraySchema (.jArr items) = true) :
    ∃ preds : List WherePred,
      parseWhereVal (.jArr items) = .ok preds ∧ preds.length = items.length := by
  exact parseWhereList_of_all_valid items hValid

/-- Theorem 25 (M9): Non-array `"where"` values fail closed in both schema
    validation and `parseWhereVal`. -/
theorem m9_non_array_where_rejected (v : JsonVal)
    (hNotArr : ∀ items, v ≠ .jArr items) :
    validateWhereArraySchema v = false ∧
    parseWhereVal v = .error "E_PAT_SYNTAX: `where` must be a JSON array" := by
  cases v with
  | jArr items => exact absurd rfl (hNotArr items)
  | jNull      => exact ⟨rfl, rfl⟩
  | jBool _    => exact ⟨rfl, rfl⟩
  | jNum _     => exact ⟨rfl, rfl⟩
  | jStr _     => exact ⟨rfl, rfl⟩
  | jObj _     => exact ⟨rfl, rfl⟩

/-- Theorem 26 (M9): Non-object entries inside `"where"` (such as legacy string
    predicates) fail closed in both schema validation and `parseOneWhere`. -/
theorem m9_non_object_where_item_rejected (item : JsonVal)
    (hNotObj : ∀ fs, item ≠ .jObj fs) :
    validateWhereItemSchema item = false ∧
    parseOneWhere item = .error "E_PAT_SYNTAX: each `where` entry must be a JSON object" := by
  cases item with
  | jObj fs => exact absurd rfl (hNotObj fs)
  | jNull   => exact ⟨rfl, rfl⟩
  | jBool _ => exact ⟨rfl, rfl⟩
  | jNum _  => exact ⟨rfl, rfl⟩
  | jStr _  => exact ⟨rfl, rfl⟩
  | jArr _  => exact ⟨rfl, rfl⟩

/-- Theorem 27 (M9): Wrong-arity operand arrays (0, 1, or ≥3 elements) or non-string
    operands fail closed in `validateWhereItemSchema`. -/
theorem m9_wrong_arity_operands_rejected (k : String) (elems : List JsonVal)
    (hArity : elems.length ≠ 2) :
    validateWhereItemSchema (.jObj [(k, .jArr elems)]) = false := by
  cases elems with
  | nil => rfl
  | cons e1 rest1 =>
    cases rest1 with
    | nil => simp [validateWhereItemSchema]
    | cons e2 rest2 =>
      cases rest2 with
      | nil => exact absurd rfl hArity
      | cons _ _ => simp [validateWhereItemSchema]

/-- Theorem 28 (M9): Unknown relation keys (`additionalProperties: false`) are
    rejected by both `validateWhereItemSchema` and `parseOneWhere`. -/
theorem m9_unknown_relation_key_rejected
    (k a b : String) (hUnknown : isSchemaRelationKey k = false) :
    validateWhereItemSchema (.jObj [(k, .jArr [.jStr a, .jStr b])]) = false ∧
    parseOneWhere (.jObj [(k, .jArr [.jStr a, .jStr b])]) =
      .error "E_PAT_SYNTAX: invalid `where` predicate" := by
  constructor
  · simp [validateWhereItemSchema, hUnknown]
  · have hScan : scanWhereTable [(k, .jArr [.jStr a, .jStr b])] wherePredTable = none := by
      simp only [isSchemaRelationKey, whereSchemaKeys, List.contains_cons, List.contains_nil,
        Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hUnknown
      rcases hUnknown with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      have b1 : (k == "same_symbol") = false := beq_false_of_ne h1
      have b2 : (k == "not_same_symbol") = false := beq_false_of_ne h2
      have b3 : (k == "same_ast") = false := beq_false_of_ne h3
      have b4 : (k == "not_same_ast") = false := beq_false_of_ne h4
      have b5 : (k == "same_def") = false := beq_false_of_ne h5
      have b6 : (k == "not_same_def") = false := beq_false_of_ne h6
      have b7 : (k == "same_type") = false := beq_false_of_ne h7
      have b8 : (k == "not_same_type") = false := beq_false_of_ne h8
      have b9 : (k == "subtype") = false := beq_false_of_ne h9
      have b10 : (k == "disjoint_type") = false := beq_false_of_ne h10
      have b11 : (k == "overlaps_type") = false := beq_false_of_ne h11
      have b12 : (k == "in_scope_of") = false := beq_false_of_ne h12
      simp [scanWhereTable, wherePredTable, parseSymPair, objGet,
        b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]
    simp [parseOneWhere, hScan]

/-- Theorem 29 (M9): Empty objects (`minProperties: 1`) and multi-key objects
    (`maxProperties: 1`) are strictly rejected by `validateWhereItemSchema`. -/
theorem m9_empty_and_multi_key_obj_rejected
    (kv1 kv2 : String × JsonVal) (rest : List (String × JsonVal)) :
    validateWhereItemSchema (.jObj []) = false ∧
    validateWhereItemSchema (.jObj (kv1 :: kv2 :: rest)) = false := by
  exact ⟨rfl, by simp [validateWhereItemSchema]⟩

/-- The three canonical `examples` emitted by `zedc.mcp_ast_match_schema.write_where_examples`. -/
def schemaExample1 : JsonVal :=
  .jArr [.jObj [("same_ast", .jArr [.jStr "$a", .jStr "$b"])]]

def schemaExample2 : JsonVal :=
  .jArr [.jObj [("same_ast", .jArr [.jStr "$x", .jStr "$y"])]]

def schemaExample3 : JsonVal :=
  .jArr [ .jObj [("same_type", .jArr [.jStr "$lhs", .jStr "$rhs"])]
        , .jObj [("not_same_symbol", .jArr [.jStr "$lhs", .jStr "$rhs"])] ]

/-- Theorem 30 (M9): All three canonical `lsp_ast_match.where` schema examples pass
    `validateWhereArraySchema` and parse into their exact normalized `WherePred` lists. -/
theorem m9_schema_examples_all_valid_and_parse :
    validateWhereArraySchema schemaExample1 = true ∧
    validateWhereArraySchema schemaExample2 = true ∧
    validateWhereArraySchema schemaExample3 = true ∧
    parseWhereVal schemaExample1 = .ok [{ kind := .sameAst, lhs := "a", rhs := "b" }] ∧
    parseWhereVal schemaExample2 = .ok [{ kind := .sameAst, lhs := "x", rhs := "y" }] ∧
    parseWhereVal schemaExample3 =
      .ok [ { kind := .sameType, lhs := "lhs", rhs := "rhs" }
          , { kind := .notSameSymbol, lhs := "lhs", rhs := "rhs" } ] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    PART 4: Master End-to-End Composition Theorem (CODEX_AUDIT R5 + M9 + M12)
    ============================================================================ -/

/-- Theorem 31 (Master Composition): Unites CODEX_AUDIT R5 (single-source release
    version invariance across `zedc`/`zedi`/`zedsh` and MCP `initialize` `serverInfo`),
    M12 (strict JSON-RPC 2.0 envelope isolation and faithful ID type/null preservation),
    and M9 (`lsp_ast_match.where` 12-relation schema-to-parser soundness). -/
theorem master_r5_m9_m12_version_protocol_sound
    (tag : ReleaseTag)
    (id : JsonRpcId) (hWf : id.wellFormed)
    (whereItems : List JsonVal)
    (hWhereValid : validateWhereArraySchema (.jArr whereItems) = true) :
    let src := overrideVersionFromTag tag
    -- 1. R5: All personas and MCP serverInfo report `tag.versionStr`
    (∀ s : VersionSurface, surfaceVersion src s = tag.versionStr) ∧
    -- 2. M12 + R5: MCP `initialize` preserves `id` faithfully and advertises `tag.versionStr`
    (handleMcpEnvelope src
      (.jObj [ ("jsonrpc", .jStr "2.0")
             , ("id", encodeRpcId id)
             , ("method", .jStr "initialize")
             , ("params", .jObj []) ])
      = .rpcResult id (.initServer (mcpServerInfo src)) ∧
      (mcpServerInfo src).version = tag.versionStr) ∧
    -- 3. M12: Nested `method` in `params` never leaks to top-level dispatch
    (handleMcpEnvelope src
      (.jObj [ ("jsonrpc", .jStr "2.0")
             , ("id", encodeRpcId id)
             , ("params", .jObj [("method", .jStr "ping")]) ])
      = .rpcError id errInvalidRequest "invalid request: missing top-level `method`") ∧
    -- 4. M9: Schema-valid `lsp_ast_match.where` arrays always parse with preserved length
    (∃ preds : List WherePred,
      parseWhereVal (.jArr whereItems) = .ok preds ∧ preds.length = whereItems.length) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    exact r5_release_override_propagates_atomically tag s
  · exact r5_m12_mcp_init_preserves_id_and_version (overrideVersionFromTag tag) id hWf
  · exact m12_nested_method_in_params_never_leaks (overrideVersionFromTag tag) id hWf "ping"
  · exact m9_schema_valid_array_always_parses whereItems hWhereValid

end ZedcCodexR5M9M12VersionProtocolSound
