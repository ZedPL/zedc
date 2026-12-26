/-
  Wave 71 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CodexM10M12WorkspaceUnionAndEnvelopeSound.lean

  CODEX_AUDIT M10 & M12 — Union Workspace Indexing Monotonicity & Strict
  JSON-RPC 2.0 Envelope ID Preservation Without Argument Confusion.

  Formalizes the pure operational semantics of:
    - `zed/selfhost/zedc/mcp_lsp_bridge.zed` (`mcp_lsp_bridge_put_file`,
      `mcp_lsp_bridge_sync_document`, `mcp_lsp_bridge_clear_override`,
      `mcp_lsp_bridge_ensure_snapshot`)
    - `zed/selfhost/zedc/mcp_lsp_queries.zed` (`collect_bounded_workspace_sources`,
      `ensure_workspace_symbols_checked`)
    - `zed/selfhost/zedc/protocol_commands.zed` (`parse_envelope_id`,
      `envelope_version_ok`, `validate_envelope_params`, `extract_params_arguments`,
      `handle_mcp_request_with_root`)

  Proves:
    1. M10 Union Workspace Indexing:
       - `unionUris` contains every open/unsaved document URI and every virtual-file URI.
       - Monotonicity under fresh virtual-file addition (`m10_union_index_monotone_add_virtual`).
       - Monotonicity under fresh open/unsaved document addition (`m10_union_index_monotone_add_open`).
       - Active unsaved override precedence over virtual disk files (`m10_override_takes_precedence_over_virtual`).
       - Fail-closed partial-error propagation (`m10_partial_error_forbids_valid_flag`) and
         clean recovery (`m10_clean_workspace_sets_valid_flag`).
       - Negative controls proving non-union indexers drop unsaved docs and transient
         parse/snapshot errors never set `symsValid = true`.
    2. M12 Strict JSON-RPC 2.0 Envelope Parsing:
       - Faithful `RpcId` round-trip preservation and pairwise disjointness across
         `null`, string `"0"`, and integer `0` (`m12_id_roundtrip_preservation`).
       - Exact top-level request ID preservation across valid requests and errors,
         immune to nested `"id"` keys inside `params` or `params.arguments`
         (`m12_valid_request_preserves_exact_id`).
       - Silent notification handling when top-level `"id"` is absent, even with
         nested `"id"` inside `params` (`m12_notification_silent`).
       - Strict `tools/call` argument isolation: root-level or sibling `params` keys
         never leak into `params.arguments` (`m12_strict_tool_call_argument_isolation`).
       - Negative controls proving invalid ID types (`bool`/`float`/`array`/`object`),
         nested-only `"method"`, bad `"jsonrpc"` version, and non-object `params`/`arguments`
         all fail closed with `-32600` / `-32602` without argument confusion.
    3. End-to-End Combined Theorem (`codex_m10_m12_workspace_union_and_envelope_sound`)
       plus `#guard_msgs in #print axioms` zero-trust kernel-dependency verification.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexM10M12WorkspaceUnionAndEnvelopeSound.lean
-/

namespace ZedVerify.CodexM10M12WorkspaceUnionAndEnvelopeSound

/-! ## Part 1: CODEX_AUDIT M10 — Union Workspace Indexing & Monotonicity -/

abbrev DocUri := String
abbrev SymName := String

/-- Concrete document source state combining parsed symbols, parse status, and
    semantic snapshot error count (mirroring `DevSnapshot.error_count`). -/
structure DocSource where
  text : String
  parseOk : Bool
  snapshotErrors : Nat
  syms : List SymName
  deriving DecidableEq, Repr

/-- A document is clean iff it parsed cleanly and has zero snapshot errors. -/
def DocSource.isClean (d : DocSource) : Bool :=
  d.parseOk && decide (d.snapshotErrors = 0)

/-- An open/cached editor document entry in `McpLspBridge.docs`. -/
structure DocEntry where
  uri : DocUri
  doc : DocSource
  isOverride : Bool
  deriving DecidableEq, Repr

/-- Pure operational state of the MCP/LSP workspace bridge. -/
structure WorkspaceState where
  virtualFiles : List (DocUri × DocSource)
  openDocs : List DocEntry
  symsValid : Bool
  symsDirty : Bool
  deriving DecidableEq, Repr

/-- Result of indexing a workspace (`ensure_workspace_symbols_checked`). -/
structure IndexResult where
  indexedUris : List DocUri
  syms : List SymName
  errorUris : List DocUri
  symsValid : Bool
  deriving DecidableEq, Repr

/-- Association-list lookup by URI. -/
def lookupVirtual (vfs : List (DocUri × DocSource)) (u : DocUri) : Option DocSource :=
  match vfs with
  | [] => none
  | (k, v) :: rest => if k = u then some v else lookupVirtual rest u

/-- Open-document lookup by URI. -/
def lookupOpen (docs : List DocEntry) (u : DocUri) : Option DocEntry :=
  match docs with
  | [] => none
  | e :: rest => if e.uri = u then some e else lookupOpen rest u

/-- Effective document resolution for a URI:
    - If `u` is in `openDocs` with `isOverride = true`, the unsaved override always wins.
    - Otherwise, if `u` is in `virtualFiles`, the virtual file text is used.
    - Otherwise, if `u` is a non-override cached entry in `openDocs`, that cached doc is used. -/
def effectiveDoc (ws : WorkspaceState) (u : DocUri) : Option DocSource :=
  match lookupOpen ws.openDocs u with
  | some e =>
    if e.isOverride then some e.doc
    else match lookupVirtual ws.virtualFiles u with
      | some v => some v
      | none => some e.doc
  | none => lookupVirtual ws.virtualFiles u

/-- Deduplicated insertion of a URI into a list (preserves existing membership). -/
def insertUnique (us : List DocUri) (u : DocUri) : List DocUri :=
  if u ∈ us then us else us ++ [u]

/-- Collects all URIs from a list while deduplicating. -/
def collectUnique (acc : List DocUri) (xs : List DocUri) : List DocUri :=
  match xs with
  | [] => acc
  | x :: rest => collectUnique (insertUnique acc x) rest

/-- Union of open-document URIs and virtual-file URIs (mirroring
    `collect_bounded_workspace_sources`). -/
def unionUris (ws : WorkspaceState) : List DocUri :=
  let openUris := ws.openDocs.map DocEntry.uri
  let virtUris := ws.virtualFiles.map Prod.fst
  collectUnique (collectUnique [] openUris) virtUris

/-- Collects symbols from a list of URIs using `effectiveDoc`.
    Clean documents contribute their symbols; broken documents contribute no symbols. -/
def collectSyms (ws : WorkspaceState) (uris : List DocUri) : List SymName :=
  match uris with
  | [] => []
  | u :: rest =>
    let here := match effectiveDoc ws u with
      | some d => if d.isClean then d.syms else []
      | none => []
    here ++ collectSyms ws rest

/-- Collects URIs whose effective document fails parsing or has `snapshotErrors > 0`. -/
def collectErrors (ws : WorkspaceState) (uris : List DocUri) : List DocUri :=
  match uris with
  | [] => []
  | u :: rest =>
    let here := match effectiveDoc ws u with
      | some d => if d.isClean then [] else [u]
      | none => []
    here ++ collectErrors ws rest

/-- Full union workspace index computation (`ensure_workspace_symbols_checked`).
    Sets `symsValid = true` strictly when `errorUris = []`. -/
def indexWorkspace (ws : WorkspaceState) : IndexResult :=
  let uris := unionUris ws
  let syms := collectSyms ws uris
  let errs := collectErrors ws uris
  { indexedUris := uris
  , syms := syms
  , errorUris := errs
  , symsValid := errs.isEmpty }

/-- Adds/updates a virtual file (mirroring `mcp_lsp_bridge_put_file`), marking
    the workspace symbol cache invalid and dirty. -/
def putVirtualFile (ws : WorkspaceState) (u : DocUri) (src : DocSource) : WorkspaceState :=
  { ws with
    virtualFiles := (u, src) :: ws.virtualFiles
    symsValid := false
    symsDirty := true }

/-- Adds/updates an open document (mirroring `mcp_lsp_bridge_sync_document`),
    marking the workspace symbol cache invalid and dirty. -/
def putOpenDoc (ws : WorkspaceState) (e : DocEntry) : WorkspaceState :=
  { ws with
    openDocs := e :: ws.openDocs
    symsValid := false
    symsDirty := true }

/-- Clears the unsaved override flag on `u` (mirroring `mcp_lsp_bridge_clear_override`). -/
def clearOverride (ws : WorkspaceState) (u : DocUri) : WorkspaceState :=
  { ws with
    openDocs := ws.openDocs.map (fun e => if e.uri = u then { e with isOverride := false } else e)
    symsValid := false
    symsDirty := true }

/-! ### Helper Lemmas for Union Membership & Symbol Collection -/

theorem mem_insertUnique_iff (us : List DocUri) (u x : DocUri) :
    x ∈ insertUnique us u ↔ x ∈ us ∨ x = u := by
  unfold insertUnique
  by_cases h : u ∈ us
  · simp [h]
    intro hEq
    subst hEq
    exact h
  · simp [h]

theorem mem_collectUnique_iff (acc xs : List DocUri) (x : DocUri) :
    x ∈ collectUnique acc xs ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [collectUnique]
  | cons y ys ih =>
    simp only [collectUnique, ih, mem_insertUnique_iff, List.mem_cons]
    exact or_assoc

theorem mem_unionUris_iff (ws : WorkspaceState) (u : DocUri) :
    u ∈ unionUris ws ↔
      u ∈ ws.openDocs.map DocEntry.uri ∨ u ∈ ws.virtualFiles.map Prod.fst := by
  unfold unionUris
  rw [mem_collectUnique_iff, mem_collectUnique_iff]
  simp

theorem lookupVirtual_eq_none_of_not_mem (vfs : List (DocUri × DocSource)) (u : DocUri)
    (h : u ∉ vfs.map Prod.fst) : lookupVirtual vfs u = none := by
  induction vfs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : k ≠ u := Ne.symm h.1
    simp [lookupVirtual, hne, ih h.2]

theorem lookupOpen_eq_none_of_not_mem (docs : List DocEntry) (u : DocUri)
    (h : u ∉ docs.map DocEntry.uri) : lookupOpen docs u = none := by
  induction docs with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : e.uri ≠ u := Ne.symm h.1
    simp [lookupOpen, hne, ih h.2]

theorem mem_collectSyms_iff (ws : WorkspaceState) (uris : List DocUri) (s : SymName) :
    s ∈ collectSyms ws uris ↔
      ∃ u ∈ uris, ∃ d, effectiveDoc ws u = some d ∧ d.isClean = true ∧ s ∈ d.syms := by
  induction uris with
  | nil => simp [collectSyms]
  | cons u rest ih =>
    simp only [collectSyms, List.mem_append, ih, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases hEff : effectiveDoc ws u with
        | none => simp [hEff] at h1
        | some d =>
          simp [hEff] at h1
          cases hClean : d.isClean with
          | false => simp [hClean] at h1
          | true =>
            simp [hClean] at h1
            exact ⟨u, Or.inl rfl, d, hEff, hClean, h1⟩
      | inr h2 =>
        rcases h2 with ⟨u', hu', d, hEff, hClean, hs⟩
        exact ⟨u', Or.inr hu', d, hEff, hClean, hs⟩
    · intro h
      rcases h with ⟨u', hu', d, hEff, hClean, hs⟩
      cases hu' with
      | inl heq =>
        subst heq
        left
        simp [hEff, hClean, hs]
      | inr hrest =>
        right
        exact ⟨u', hrest, d, hEff, hClean, hs⟩

theorem mem_collectErrors_iff (ws : WorkspaceState) (uris : List DocUri) (u : DocUri) :
    u ∈ collectErrors ws uris ↔
      u ∈ uris ∧ ∃ d, effectiveDoc ws u = some d ∧ d.isClean = false := by
  induction uris with
  | nil => simp [collectErrors]
  | cons x rest ih =>
    simp only [collectErrors, List.mem_append, ih, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        cases hEff : effectiveDoc ws x with
        | none => simp [hEff] at h1
        | some d =>
          simp [hEff] at h1
          cases hClean : d.isClean with
          | true => simp [hClean] at h1
          | false =>
            simp [hClean] at h1
            subst h1
            exact ⟨Or.inl rfl, d, hEff, hClean⟩
      | inr h2 =>
        rcases h2 with ⟨hmem, d, hEff, hClean⟩
        exact ⟨Or.inr hmem, d, hEff, hClean⟩
    · intro h
      rcases h with ⟨hx, d, hEff, hClean⟩
      cases hx with
      | inl heq =>
        subst heq
        left
        simp [hEff, hClean]
      | inr hrest =>
        right
        exact ⟨hrest, d, hEff, hClean⟩

/-! ### M10 Positive Soundness Theorems -/

/-- Theorem 1 (M10): The union URI index includes every open/unsaved document URI
    and every virtual-file URI without dropping either source. -/
theorem m10_union_uris_contains_both (ws : WorkspaceState) (u : DocUri) :
    (u ∈ ws.openDocs.map DocEntry.uri → u ∈ (indexWorkspace ws).indexedUris) ∧
    (u ∈ ws.virtualFiles.map Prod.fst → u ∈ (indexWorkspace ws).indexedUris) := by
  constructor
  · intro h
    unfold indexWorkspace
    rw [mem_unionUris_iff]
    exact Or.inl h
  · intro h
    unfold indexWorkspace
    rw [mem_unionUris_iff]
    exact Or.inr h

/-- Theorem 2 (M10): Union workspace indexing is strictly monotone under adding a
    fresh virtual file `u` (not already present in `openDocs` or `virtualFiles`):
    1. Every previously indexed URI remains indexed.
    2. Every previously indexed symbol remains indexed.
    3. If `src` is clean, every symbol in `src.syms` is present in the new index. -/
theorem m10_union_index_monotone_add_virtual
    (ws : WorkspaceState) (u : DocUri) (src : DocSource)
    (hFreshOpen : u ∉ ws.openDocs.map DocEntry.uri)
    (hFreshVirt : u ∉ ws.virtualFiles.map Prod.fst) :
    let ws' := putVirtualFile ws u src
    (∀ x, x ∈ (indexWorkspace ws).indexedUris → x ∈ (indexWorkspace ws').indexedUris) ∧
    (∀ s, s ∈ (indexWorkspace ws).syms → s ∈ (indexWorkspace ws').syms) ∧
    (src.isClean = true → ∀ s ∈ src.syms, s ∈ (indexWorkspace ws').syms) := by
  intro ws'
  have hEffOther : ∀ x, x ≠ u → effectiveDoc ws' x = effectiveDoc ws x := by
    intro x hx
    have hne : u ≠ x := Ne.symm hx
    simp [ws', putVirtualFile, effectiveDoc, lookupVirtual, hne]
  have hEffNew : effectiveDoc ws' u = some src := by
    have hOpenNone : lookupOpen ws.openDocs u = none :=
      lookupOpen_eq_none_of_not_mem ws.openDocs u hFreshOpen
    simp [ws', putVirtualFile, effectiveDoc, hOpenNone, lookupVirtual]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold indexWorkspace at hx ⊢
    rw [mem_unionUris_iff] at hx ⊢
    cases hx with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      right
      simp [ws', putVirtualFile, h2]
  · intro s hs
    unfold indexWorkspace at hs ⊢
    rw [mem_collectSyms_iff] at hs ⊢
    rcases hs with ⟨x, hxUris, d, hEff, hClean, hSym⟩
    have hxNe : x ≠ u := by
      intro heq
      subst heq
      rw [mem_unionUris_iff] at hxUris
      cases hxUris with
      | inl h1 => exact hFreshOpen h1
      | inr h2 => exact hFreshVirt h2
    have hxUris' : x ∈ unionUris ws' := by
      rw [mem_unionUris_iff] at hxUris ⊢
      cases hxUris with
      | inl h1 => exact Or.inl h1
      | inr h2 => right; simp [ws', putVirtualFile, h2]
    exact ⟨x, hxUris', d, by rw [hEffOther x hxNe]; exact hEff, hClean, hSym⟩
  · intro hClean s hs
    unfold indexWorkspace
    rw [mem_collectSyms_iff]
    have huUris' : u ∈ unionUris ws' := by
      rw [mem_unionUris_iff]
      right
      simp [ws', putVirtualFile]
    exact ⟨u, huUris', src, hEffNew, hClean, hs⟩

/-- Theorem 3 (M10): Union workspace indexing is strictly monotone under adding a
    fresh open/unsaved document `e` (not already present in `openDocs` or `virtualFiles`):
    1. Every previously indexed URI remains indexed.
    2. Every previously indexed symbol remains indexed.
    3. If `e.doc` is clean, every symbol in `e.doc.syms` is present in the new index. -/
theorem m10_union_index_monotone_add_open
    (ws : WorkspaceState) (e : DocEntry)
    (hFreshOpen : e.uri ∉ ws.openDocs.map DocEntry.uri)
    (hFreshVirt : e.uri ∉ ws.virtualFiles.map Prod.fst) :
    let ws' := putOpenDoc ws e
    (∀ x, x ∈ (indexWorkspace ws).indexedUris → x ∈ (indexWorkspace ws').indexedUris) ∧
    (∀ s, s ∈ (indexWorkspace ws).syms → s ∈ (indexWorkspace ws').syms) ∧
    (e.doc.isClean = true → ∀ s ∈ e.doc.syms, s ∈ (indexWorkspace ws').syms) := by
  intro ws'
  have hEffOther : ∀ x, x ≠ e.uri → effectiveDoc ws' x = effectiveDoc ws x := by
    intro x hx
    have hne : e.uri ≠ x := Ne.symm hx
    simp [ws', putOpenDoc, effectiveDoc, lookupOpen, hne]
  have hEffNew : effectiveDoc ws' e.uri = some e.doc := by
    have hVirtNone : lookupVirtual ws.virtualFiles e.uri = none :=
      lookupVirtual_eq_none_of_not_mem ws.virtualFiles e.uri hFreshVirt
    cases hOv : e.isOverride with
    | true => simp [ws', putOpenDoc, effectiveDoc, lookupOpen, hOv]
    | false => simp [ws', putOpenDoc, effectiveDoc, lookupOpen, hOv, hVirtNone]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold indexWorkspace at hx ⊢
    rw [mem_unionUris_iff] at hx ⊢
    cases hx with
    | inl h1 => left; simp [ws', putOpenDoc, h1]
    | inr h2 => exact Or.inr h2
  · intro s hs
    unfold indexWorkspace at hs ⊢
    rw [mem_collectSyms_iff] at hs ⊢
    rcases hs with ⟨x, hxUris, d, hEff, hClean, hSym⟩
    have hxNe : x ≠ e.uri := by
      intro heq
      subst heq
      rw [mem_unionUris_iff] at hxUris
      cases hxUris with
      | inl h1 => exact hFreshOpen h1
      | inr h2 => exact hFreshVirt h2
    have hxUris' : x ∈ unionUris ws' := by
      rw [mem_unionUris_iff] at hxUris ⊢
      cases hxUris with
      | inl h1 => left; simp [ws', putOpenDoc, h1]
      | inr h2 => exact Or.inr h2
    exact ⟨x, hxUris', d, by rw [hEffOther x hxNe]; exact hEff, hClean, hSym⟩
  · intro hClean s hs
    unfold indexWorkspace
    rw [mem_collectSyms_iff]
    have huUris' : e.uri ∈ unionUris ws' := by
      rw [mem_unionUris_iff]
      left
      simp [ws', putOpenDoc]
    exact ⟨e.uri, huUris', e.doc, hEffNew, hClean, hs⟩

/-- Theorem 4 (M10): An active unsaved override (`isOverride = true`) on `u`
    takes precedence over virtual-file content AND survives subsequent virtual
    disk updates (`putVirtualFile`), while `putVirtualFile` still invalidates
    `symsValid`. -/
theorem m10_override_takes_precedence_over_virtual
    (ws : WorkspaceState) (u : DocUri) (e : DocEntry) (newDisk : DocSource)
    (hOpen : lookupOpen ws.openDocs u = some e)
    (hOv : e.isOverride = true) :
    let ws' := putVirtualFile ws u newDisk
    effectiveDoc ws' u = some e.doc ∧ ws'.symsValid = false ∧ ws'.symsDirty = true := by
  simp [putVirtualFile, effectiveDoc, hOpen, hOv]

/-- Theorem 5 (M10): Fail-closed partial-error propagation — if ANY document in
    `unionUris ws` has a parse error (`parseOk = false`) or semantic snapshot
    error (`snapshotErrors > 0`), then `indexWorkspace ws` records `u` in
    `errorUris` and strictly forbids `symsValid = true`. -/
theorem m10_partial_error_forbids_valid_flag
    (ws : WorkspaceState) (u : DocUri) (d : DocSource)
    (hIn : u ∈ unionUris ws)
    (hEff : effectiveDoc ws u = some d)
    (hBad : d.parseOk = false ∨ d.snapshotErrors > 0) :
    u ∈ (indexWorkspace ws).errorUris ∧ (indexWorkspace ws).symsValid = false := by
  have hNotClean : d.isClean = false := by
    unfold DocSource.isClean
    cases hBad with
    | inl hP => simp [hP]
    | inr hE =>
      have hNe : d.snapshotErrors ≠ 0 := Nat.ne_of_gt hE
      simp [hNe]
  have hErrMem : u ∈ collectErrors ws (unionUris ws) := by
    rw [mem_collectErrors_iff]
    exact ⟨hIn, d, hEff, hNotClean⟩
  have hNonEmpty : (collectErrors ws (unionUris ws)).isEmpty = false := by
    cases hL : collectErrors ws (unionUris ws) with
    | nil => rw [hL] at hErrMem; simp at hErrMem
    | cons _ _ => rfl
  exact ⟨hErrMem, hNonEmpty⟩

/-- Theorem 6 (M10): Clean workspace recovery — if every URI in `unionUris ws`
    resolves to a clean document, then `errorUris = []` and `symsValid = true`. -/
theorem m10_clean_workspace_sets_valid_flag
    (ws : WorkspaceState)
    (hAllClean : ∀ u ∈ unionUris ws, ∀ d, effectiveDoc ws u = some d → d.isClean = true) :
    (indexWorkspace ws).errorUris = [] ∧ (indexWorkspace ws).symsValid = true := by
  have hNil : collectErrors ws (unionUris ws) = [] := by
    cases hL : collectErrors ws (unionUris ws) with
    | nil => rfl
    | cons x xs =>
      have hx : x ∈ collectErrors ws (unionUris ws) := by rw [hL]; simp
      rw [mem_collectErrors_iff] at hx
      rcases hx with ⟨hxIn, d, hEff, hFalse⟩
      have hTrue := hAllClean x hxIn d hEff
      rw [hTrue] at hFalse
      contradiction
  exact ⟨hNil, by simp [indexWorkspace, hNil]⟩

/-! ### M10 Negative-Control Theorems -/

/-- Buggy non-union indexer that only indexes `virtualFiles` and ignores `openDocs`. -/
def buggyVirtualOnlySyms (ws : WorkspaceState) : List SymName :=
  collectSyms ws (collectUnique [] (ws.virtualFiles.map Prod.fst))

/-- Negative Control 1 (M10): A buggy virtual-only indexer violates monotonicity
    under open-document addition — adding unsaved `b.zed` (`beta_fn`) leaves it
    invisible to `buggyVirtualOnlySyms`, whereas `indexWorkspace` indexes both
    `alpha_fn` and `beta_fn` with `symsValid = true`. -/
theorem neg_m10_non_union_virtual_only_drops_unsaved :
    let docA : DocSource := ⟨"alpha_fn", true, 0, ["alpha_fn"]⟩
    let docB : DocSource := ⟨"beta_fn", true, 0, ["beta_fn"]⟩
    let ws0 : WorkspaceState :=
      putVirtualFile ⟨[], [], false, true⟩ "file:///ws/a.zed" docA
    let ws1 : WorkspaceState :=
      putOpenDoc ws0 ⟨"file:///ws/b.zed", docB, true⟩
    ("beta_fn" ∉ buggyVirtualOnlySyms ws1) ∧
    ("alpha_fn" ∈ (indexWorkspace ws1).syms) ∧
    ("beta_fn" ∈ (indexWorkspace ws1).syms) ∧
    ((indexWorkspace ws1).symsValid = true) := by
  decide

/-- Negative Control 2 (M10): A transient parse error or cached snapshot error
    (`snapshotErrors = 1`) forces `symsValid = false` while keeping healthy
    sibling symbols, and repairing the broken file restores `symsValid = true`. -/
theorem neg_m10_broken_doc_never_marks_valid_and_recovers :
    let docA : DocSource := ⟨"good_a", true, 0, ["good_a"]⟩
    let docBad : DocSource := ⟨"broken_c", false, 0, []⟩
    let docSnapErr : DocSource := ⟨"d_fn", true, 1, ["d_fn"]⟩
    let docFixed : DocSource := ⟨"recovered_c", true, 0, ["recovered_c"]⟩
    let wsA := putVirtualFile ⟨[], [], false, true⟩ "file:///ws/a.zed" docA
    let wsBad := putVirtualFile wsA "file:///ws/c.zed" docBad
    let wsSnapErr := putOpenDoc wsA ⟨"file:///ws/d.zed", docSnapErr, true⟩
    let wsFixed := putVirtualFile wsA "file:///ws/c.zed" docFixed
    (indexWorkspace wsBad).symsValid = false ∧
    "file:///ws/c.zed" ∈ (indexWorkspace wsBad).errorUris ∧
    "good_a" ∈ (indexWorkspace wsBad).syms ∧
    (indexWorkspace wsSnapErr).symsValid = false ∧
    "file:///ws/d.zed" ∈ (indexWorkspace wsSnapErr).errorUris ∧
    (indexWorkspace wsFixed).symsValid = true ∧
    "recovered_c" ∈ (indexWorkspace wsFixed).syms := by
  decide


/-! ## Part 2: CODEX_AUDIT M12 — Strict JSON-RPC 2.0 Envelope & ID Preservation -/

/-- Concrete JSON value model distinguishing integers from floats, strings,
    booleans, null, arrays, and objects (mirroring `zedc.lsp_json_lex` /
    `zedc.protocol_commands`). -/
inductive JsonVal where
  | jNull
  | jBool (b : Bool)
  | jInt (n : Int)
  | jFloat (raw : String)
  | jStr (s : String)
  | jArr (elems : List JsonVal)
  | jObj (fields : List (String × JsonVal))

/-- Exact JSON-RPC 2.0 request ID type (no lossy coercion of `null` or `0` to `"0"`). -/
inductive RpcId where
  | idNull
  | idStr (s : String)
  | idInt (n : Int)
  deriving DecidableEq, Repr

/-- Classification of the top-level `"id"` member in a JSON-RPC 2.0 envelope. -/
inductive IdParseResult where
  | absent
  | valid (id : RpcId)
  | invalid
  deriving DecidableEq, Repr

/-- Standard JSON-RPC 2.0 error codes used by `zedc.protocol_commands`. -/
inductive RpcErrorCode where
  | parseError      -- -32700
  | invalidRequest  -- -32600
  | methodNotFound  -- -32601
  | invalidParams   -- -32602
  deriving DecidableEq, Repr

/-- Structured JSON-RPC 2.0 dispatch response. -/
inductive RpcResponse where
  | noResponse
  | okResp (id : RpcId) (payload : JsonVal)
  | errResp (id : RpcId) (code : RpcErrorCode)

/-- Encode a canonical `RpcId` as a JSON value. -/
def RpcId.toJson : RpcId → JsonVal
  | .idNull => .jNull
  | .idStr s => .jStr s
  | .idInt n => .jInt n

/-- Strictly top-level object field lookup: inspects ONLY direct fields of
    `fields` and NEVER descends into nested `.jObj` values. -/
def objGet (fields : List (String × JsonVal)) (key : String) : Option JsonVal :=
  match fields with
  | [] => none
  | (k, v) :: rest => if k = key then some v else objGet rest key

/-- Strictly top-level string field lookup. -/
def objGetStr (fields : List (String × JsonVal)) (key : String) : Option String :=
  match objGet fields key with
  | some (.jStr s) => some s
  | _ => none

/-- Mirrors `zedc.protocol_commands.parse_envelope_id`:
    - Absent `"id"` -> `.absent` (notification candidate)
    - `null` -> `.valid .idNull`
    - string -> `.valid (.idStr s)`
    - integer -> `.valid (.idInt n)`
    - bool / float / array / object -> `.invalid` (rejected as `-32600`) -/
def parseEnvelopeId (rootFields : List (String × JsonVal)) : IdParseResult :=
  match objGet rootFields "id" with
  | none => .absent
  | some .jNull => .valid .idNull
  | some (.jStr s) => .valid (.idStr s)
  | some (.jInt n) => .valid (.idInt n)
  | some (.jBool _) => .invalid
  | some (.jFloat _) => .invalid
  | some (.jArr _) => .invalid
  | some (.jObj _) => .invalid

/-- Mirrors `zedc.protocol_commands.envelope_version_ok`:
    top-level `"jsonrpc"` must be the exact string `"2.0"`. -/
def envelopeVersionOk (rootFields : List (String × JsonVal)) : Bool :=
  match objGet rootFields "jsonrpc" with
  | some (.jStr "2.0") => true
  | _ => false

/-- Mirrors `zedc.protocol_commands.validate_envelope_params`:
    top-level `"params"` must be absent, `null`, or a JSON object `.jObj`. -/
def extractParamsObj (rootFields : List (String × JsonVal)) :
    Option (List (String × JsonVal)) :=
  match objGet rootFields "params" with
  | none => some []
  | some .jNull => some []
  | some (.jObj ps) => some ps
  | some _ => none

/-- Strictly extracts `(toolName, toolArgs)` from `params` ONLY for `tools/call`.
    - `name` MUST be a string directly inside `params` (never root).
    - `arguments` MUST be absent, `null`, or `.jObj` directly inside `params`
      (never falling back to root keys or sibling `params` keys). -/
def extractStrictToolCall (paramsFields : List (String × JsonVal)) :
    Option (String × List (String × JsonVal)) :=
  match objGetStr paramsFields "name" with
  | none => none
  | some toolName =>
    match objGet paramsFields "arguments" with
    | none => some (toolName, [])
    | some .jNull => some (toolName, [])
    | some (.jObj args) => some (toolName, args)
    | some _ => none

/-- Strict single-pass JSON-RPC 2.0 MCP envelope dispatcher mirroring
    `zedc.protocol_commands.handle_mcp_request_with_root`. -/
def dispatchEnvelope (env : JsonVal) : RpcResponse :=
  match env with
  | .jObj rootFields =>
    if !envelopeVersionOk rootFields then
      match parseEnvelopeId rootFields with
      | .valid id => .errResp id .invalidRequest
      | _ => .errResp .idNull .invalidRequest
    else
      match parseEnvelopeId rootFields with
      | .invalid => .errResp .idNull .invalidRequest
      | .absent =>
        match objGetStr rootFields "method" with
        | some m =>
          if m.isEmpty then .errResp .idNull .invalidRequest
          else .noResponse
        | none => .errResp .idNull .invalidRequest
      | .valid id =>
        match objGetStr rootFields "method" with
        | none => .errResp id .invalidRequest
        | some m =>
          if m.isEmpty then .errResp id .invalidRequest
          else
            match extractParamsObj rootFields with
            | none => .errResp id .invalidParams
            | some paramsFields =>
              if m = "ping" then
                .okResp id (.jObj [])
              else if m = "tools/call" then
                match extractStrictToolCall paramsFields with
                | none => .errResp id .invalidParams
                | some (toolName, toolArgs) =>
                  .okResp id (.jObj [("tool", .jStr toolName), ("args", .jObj toolArgs)])
              else
                .errResp id .methodNotFound
  | _ => .errResp .idNull .invalidRequest

/-- Extracts the response `RpcId` whenever a response is emitted. -/
def RpcResponse.respId : RpcResponse → Option RpcId
  | .noResponse => none
  | .okResp id _ => some id
  | .errResp id _ => some id

/-! ### M12 Positive Soundness Theorems -/

/-- Theorem 7 (M12): Faithful `RpcId` round-trip preservation & disjointness —
    encoding any `RpcId` at the top level of an envelope and parsing it back
    yields `.valid id` exactly, and `null`, `"0"`, and `0` are pairwise distinct. -/
theorem m12_id_roundtrip_preservation (id : RpcId) (rest : List (String × JsonVal)) :
    parseEnvelopeId (("id", id.toJson) :: rest) = .valid id ∧
    RpcId.idNull ≠ RpcId.idStr "0" ∧
    RpcId.idNull ≠ RpcId.idInt 0 ∧
    RpcId.idStr "0" ≠ RpcId.idInt 0 := by
  cases id with
  | idNull => simp [RpcId.toJson, parseEnvelopeId, objGet]
  | idStr s => simp [RpcId.toJson, parseEnvelopeId, objGet]
  | idInt n => simp [RpcId.toJson, parseEnvelopeId, objGet]

/-- Theorem 8 (M12): Universal request-ID preservation — for ANY root object
    carrying `"jsonrpc": "2.0"` and a valid top-level `id`, `dispatchEnvelope`
    ALWAYS emits a response whose `respId` is `some id` (whether `okResp` or
    `errResp`), regardless of any nested `"id"` keys inside `params` or
    `params.arguments`. -/
theorem m12_valid_request_preserves_exact_id
    (rootFields : List (String × JsonVal)) (id : RpcId)
    (hVer : envelopeVersionOk rootFields = true)
    (hId : parseEnvelopeId rootFields = .valid id) :
    (dispatchEnvelope (.jObj rootFields)).respId = some id := by
  unfold dispatchEnvelope
  simp only [hVer, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hId]
  cases hM : objGetStr rootFields "method" with
  | none => rfl
  | some m =>
    by_cases hEmpty : m.isEmpty = true
    · simp [hEmpty, RpcResponse.respId]
    · simp only [hEmpty]
      cases hP : extractParamsObj rootFields with
      | none => rfl
      | some ps =>
        by_cases hPing : m = "ping"
        · simp [hPing, RpcResponse.respId]
        · simp only [hPing, ↓reduceIte]
          by_cases hCall : m = "tools/call"
          · simp only [hCall, ↓reduceIte]
            cases hTC : extractStrictToolCall ps with
            | none => rfl
            | some pair => rfl
          · simp [hCall, RpcResponse.respId]

/-- Theorem 9 (M12): Strict notification silence — a valid JSON-RPC 2.0
    notification (absent top-level `"id"`, non-empty top-level `"method"`)
    always yields `.noResponse`, even if `params` contains a nested `"id"`. -/
theorem m12_notification_silent
    (rootFields : List (String × JsonVal)) (m : String)
    (hVer : envelopeVersionOk rootFields = true)
    (hAbsent : parseEnvelopeId rootFields = .absent)
    (hMethod : objGetStr rootFields "method" = some m)
    (hNonEmpty : m.isEmpty = false) :
    dispatchEnvelope (.jObj rootFields) = .noResponse := by
  simp [dispatchEnvelope, hVer, hAbsent, hMethod, hNonEmpty]

/-- Theorem 10 (M12): Strict `tools/call` argument isolation (no argument confusion) —
    for a `tools/call` envelope with top-level `id`, `params.name = toolName`,
    and `params.arguments = .jObj args`, adding arbitrary conflicting keys
    (`"name"`, `"query"`, `"file"`, `"id"`, `"method"`) at root (after the
    canonical envelope fields) or as sibling keys inside `params` (after `"name"`
    and `"arguments"`) NEVER alters the dispatched `id`, `toolName`, or `args`. -/
theorem m12_strict_tool_call_argument_isolation
    (id : RpcId) (toolName : String)
    (args : List (String × JsonVal))
    (rootNoise : List (String × JsonVal))
    (paramNoise : List (String × JsonVal)) :
    let env := JsonVal.jObj
      ([ ("jsonrpc", .jStr "2.0")
       , ("id", id.toJson)
       , ("method", .jStr "tools/call")
       , ("params", .jObj
           ([ ("name", .jStr toolName)
            , ("arguments", .jObj args) ] ++ paramNoise)) ] ++ rootNoise)
    dispatchEnvelope env =
      .okResp id (.jObj [("tool", .jStr toolName), ("args", .jObj args)]) := by
  cases id with
  | idNull =>
    simp [RpcId.toJson, dispatchEnvelope, envelopeVersionOk, parseEnvelopeId,
          objGet, objGetStr, extractParamsObj, extractStrictToolCall]
  | idStr s =>
    simp [RpcId.toJson, dispatchEnvelope, envelopeVersionOk, parseEnvelopeId,
          objGet, objGetStr, extractParamsObj, extractStrictToolCall]
  | idInt n =>
    simp [RpcId.toJson, dispatchEnvelope, envelopeVersionOk, parseEnvelopeId,
          objGet, objGetStr, extractParamsObj, extractStrictToolCall]

/-! ### M12 Fail-Closed Negative-Control Theorems -/

/-- Negative Control 3 (M12): Unsupported `"id"` types (boolean, float, array,
    object) are ALWAYS rejected with `.errResp .idNull .invalidRequest` (`-32600`),
    never coerced to `"0"`. -/
theorem neg_m12_invalid_id_types_rejected
    (b : Bool) (flt : String) (arr : List JsonVal) (obj : List (String × JsonVal)) :
    dispatchEnvelope (.jObj [("jsonrpc", .jStr "2.0"), ("id", .jBool b), ("method", .jStr "ping")])
      = .errResp .idNull .invalidRequest ∧
    dispatchEnvelope (.jObj [("jsonrpc", .jStr "2.0"), ("id", .jFloat flt), ("method", .jStr "ping")])
      = .errResp .idNull .invalidRequest ∧
    dispatchEnvelope (.jObj [("jsonrpc", .jStr "2.0"), ("id", .jArr arr), ("method", .jStr "ping")])
      = .errResp .idNull .invalidRequest ∧
    dispatchEnvelope (.jObj [("jsonrpc", .jStr "2.0"), ("id", .jObj obj), ("method", .jStr "ping")])
      = .errResp .idNull .invalidRequest := by
  simp [dispatchEnvelope, envelopeVersionOk, parseEnvelopeId, objGet]

/-- Negative Control 4 (M12): Nested-only `"method"` inside `params` or
    `params.arguments` MUST be rejected as `.invalidRequest` (`-32600`) while
    preserving the top-level request `id` (or `idNull` if top-level `id` is
    absent, ignoring any nested `"id"`). -/
theorem neg_m12_nested_method_only_rejected
    (id : RpcId) (nestedMethod : String) (nestedId : Int) :
    let envWithId := JsonVal.jObj
      [ ("jsonrpc", .jStr "2.0")
      , ("id", id.toJson)
      , ("params", .jObj [("method", .jStr nestedMethod), ("id", .jInt nestedId)]) ]
    let envNoId := JsonVal.jObj
      [ ("jsonrpc", .jStr "2.0")
      , ("params", .jObj [("method", .jStr nestedMethod), ("id", .jInt nestedId)]) ]
    dispatchEnvelope envWithId = .errResp id .invalidRequest ∧
    dispatchEnvelope envNoId = .errResp .idNull .invalidRequest := by
  cases id with
  | idNull =>
    simp [RpcId.toJson, dispatchEnvelope, envelopeVersionOk, parseEnvelopeId, objGet, objGetStr]
  | idStr s =>
    simp [RpcId.toJson, dispatchEnvelope, envelopeVersionOk, parseEnvelopeId, objGet, objGetStr]
  | idInt n =>
    simp [RpcId.toJson, dispatchEnvelope, envelopeVersionOk, parseEnvelopeId, objGet, objGetStr]

/-- Negative Control 5 (M12): Anti-argument-confusion —
    (a) Root-level `"query"` does NOT leak into empty `params.arguments: {}`.
    (b) Non-object `params.arguments` (e.g. `.jStr "bad"`) fails closed with `.invalidParams` (`-32602`)
        preserving exact request `id`.
    (c) Non-object `params` (e.g. `.jArr [.jInt 1]`) fails closed with `.invalidParams` (`-32602`)
        preserving exact request `id`.
    (d) Wrong `"jsonrpc"` version (`"1.0"`) or non-object root (`.jArr [...]`) fails closed
        with `.invalidRequest` (`-32600`). -/
theorem neg_m12_argument_confusion_and_malformed_envelopes_rejected :
    let reqRootLeak := JsonVal.jObj
      [ ("jsonrpc", .jStr "2.0")
      , ("id", .jInt 43)
      , ("method", .jStr "tools/call")
      , ("query", .jStr "leaked_root_sym")
      , ("params", .jObj [("name", .jStr "lsp_workspace_symbols"), ("arguments", .jObj [])]) ]
    let reqBadArgs := JsonVal.jObj
      [ ("jsonrpc", .jStr "2.0")
      , ("id", .jInt 45)
      , ("method", .jStr "tools/call")
      , ("params", .jObj [("name", .jStr "lsp_workspace_symbols"), ("arguments", .jStr "bad")]) ]
    let reqBadParams := JsonVal.jObj
      [ ("jsonrpc", .jStr "2.0")
      , ("id", .jInt 46)
      , ("method", .jStr "ping")
      , ("params", .jArr [.jInt 1, .jInt 2]) ]
    let reqBadVer := JsonVal.jObj
      [ ("jsonrpc", .jStr "1.0")
      , ("id", .jInt 44)
      , ("method", .jStr "ping") ]
    dispatchEnvelope reqRootLeak =
      .okResp (.idInt 43) (.jObj [("tool", .jStr "lsp_workspace_symbols"), ("args", .jObj [])]) ∧
    dispatchEnvelope reqBadArgs = .errResp (.idInt 45) .invalidParams ∧
    dispatchEnvelope reqBadParams = .errResp (.idInt 46) .invalidParams ∧
    dispatchEnvelope reqBadVer = .errResp (.idInt 44) .invalidRequest ∧
    dispatchEnvelope (.jArr [.jInt 1, .jInt 2]) = .errResp .idNull .invalidRequest := by
  simp [dispatchEnvelope, envelopeVersionOk, parseEnvelopeId,
        objGet, objGetStr, extractParamsObj, extractStrictToolCall]


/-! ## Part 3: Master End-to-End Composition Theorem (M10 + M12) -/

/-- Master Theorem (CODEX_AUDIT M10 + M12):
    1. Adding a fresh virtual document preserves all existing indexed URIs and
       symbols and adds all symbols of the new clean document.
    2. Adding a fresh open/unsaved document preserves all existing indexed URIs
       and symbols and adds all symbols of the new clean document.
    3. Any strict JSON-RPC 2.0 `tools/call` envelope preserves the exact top-level
       `RpcId` and isolates `params.arguments` from root/sibling noise keys. -/
theorem codex_m10_m12_workspace_union_and_envelope_sound
    (ws : WorkspaceState)
    (uVirt : DocUri) (srcVirt : DocSource)
    (hFVOpen : uVirt ∉ ws.openDocs.map DocEntry.uri)
    (hFVVirt : uVirt ∉ ws.virtualFiles.map Prod.fst)
    (eOpen : DocEntry)
    (hFOOpen : eOpen.uri ∉ ws.openDocs.map DocEntry.uri)
    (hFOVirt : eOpen.uri ∉ ws.virtualFiles.map Prod.fst)
    (id : RpcId) (toolName : String)
    (args rootNoise paramNoise : List (String × JsonVal)) :
    (∀ s, s ∈ (indexWorkspace ws).syms →
          s ∈ (indexWorkspace (putVirtualFile ws uVirt srcVirt)).syms) ∧
    (∀ s, s ∈ (indexWorkspace ws).syms →
          s ∈ (indexWorkspace (putOpenDoc ws eOpen)).syms) ∧
    (let env := JsonVal.jObj
        ([ ("jsonrpc", .jStr "2.0")
         , ("id", id.toJson)
         , ("method", .jStr "tools/call")
         , ("params", .jObj
             ([ ("name", .jStr toolName)
              , ("arguments", .jObj args) ] ++ paramNoise)) ] ++ rootNoise)
     dispatchEnvelope env =
       .okResp id (.jObj [("tool", .jStr toolName), ("args", .jObj args)]) ∧
     (dispatchEnvelope env).respId = some id) := by
  have hVirt := m10_union_index_monotone_add_virtual ws uVirt srcVirt hFVOpen hFVVirt
  have hOpen := m10_union_index_monotone_add_open ws eOpen hFOOpen hFOVirt
  have hEnv := m12_strict_tool_call_argument_isolation id toolName args rootNoise paramNoise
  refine ⟨hVirt.2.1, hOpen.2.1, ?_⟩
  refine ⟨hEnv, ?_⟩
  rw [hEnv]
  rfl


/-! ## Part 4: Zero-Trust Axiom Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CodexM10M12WorkspaceUnionAndEnvelopeSound.m10_union_index_monotone_add_virtual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms m10_union_index_monotone_add_virtual

/-- info: 'ZedVerify.CodexM10M12WorkspaceUnionAndEnvelopeSound.m10_union_index_monotone_add_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms m10_union_index_monotone_add_open

/-- info: 'ZedVerify.CodexM10M12WorkspaceUnionAndEnvelopeSound.m10_partial_error_forbids_valid_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms m10_partial_error_forbids_valid_flag

/-- info: 'ZedVerify.CodexM10M12WorkspaceUnionAndEnvelopeSound.m12_valid_request_preserves_exact_id' depends on axioms: [propext] -/
#guard_msgs in #print axioms m12_valid_request_preserves_exact_id

/-- info: 'ZedVerify.CodexM10M12WorkspaceUnionAndEnvelopeSound.m12_strict_tool_call_argument_isolation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms m12_strict_tool_call_argument_isolation

/-- info: 'ZedVerify.CodexM10M12WorkspaceUnionAndEnvelopeSound.codex_m10_m12_workspace_union_and_envelope_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms codex_m10_m12_workspace_union_and_envelope_sound

end ZedVerify.CodexM10M12WorkspaceUnionAndEnvelopeSound
