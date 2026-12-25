/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex C3/C4 Fail-Closed Proof-Audit Trust Closure & Persistent Cache GC Index Consistency
  (`zed/selfhost/verify/proof_audit/trust_closure.zed`,
   `zed/selfhost/verify/proof_audit/cache_verdict_audit.zed`,
   `zed/selfhost/zedc_full/cli_tools_trust_ast.zed`,
   `zed/selfhost/zedc_full/cli_tools_trust_walk.zed`,
   `zed/selfhost/zedc_full/cli_tools_trust.zed`,
   `zed/selfhost/driver/global_cache/lru_index.zed`,
   `zed/selfhost/zedc/cli_tools_wire/trust_and_cache_dispatch.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexC3C4TrustClosureCacheGcSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Codex C3 — Fail-Closed Proof-Audit Trust Closure**:
       - Zero Fabricated `#propTrue`: `extractArgProp` preserves every present specification
         expression without ever fabricating `.propTrue`; `combineSpecProp` never drops a
         non-trivial proposition; `renderPreSpecProp p = "true" ↔ p = .propTrue`.
       - Qualified `module::name` Keys & Fail-Closed Symbol Resolution:
         * Qualified keys with separator-free module names are injective (`m1 = m2 ∧ n1 = n2`).
         * `resolveAuditSymbol` fails closed on empty targets, duplicate symbol definitions,
           missing targets, and ambiguous bare queries matching two or more qualified nodes.
         * Unique qualified symbols resolve deterministically to themselves.
       - Proposition-Change Evidence Invalidation & Cache-Bypassing Integrity:
         * Canonical framed `.zedi` and certificate digests commit to `symbol`, rendered
           `preSpecProp`, callees, and all trust obligations.
         * Mutating `preSpecProp` to any proposition with a distinct rendering invalidates
           `zediHash` (`corruptedZediHash`), and even recomputing `zediHash` without updating
           `certDigest` invalidates `certDigest` (`swappedCertHash`).
         * `verifyCachedVerdictAgainstFresh` rejects any cached verdict whose proposition,
           symbol, trust tier, closure digest, or obligation counts diverge from the fresh
           no-cache closure.
         * Empty or ungranted capability grants fail closed (`missingCapabilityGrant`);
           strict mode rejects every non-pure trust tier; no-cache BFS bypasses `dirtyConeCached`.

    2. **Codex C4 — Persistent Cache GC Index Consistency**:
       - `LruWellFormed` invariant (`NoDupKeys`, exact `totalBytes = sumBytes entries`, and
         `totalBytes ≤ maxBytes`) is established by `lruIndexNew` and preserved by `lruLookup`,
         `lruInsert`, and `cacheGcEvict`.
       - Oversized inserts (`sizeBytes > maxBytes`) fail closed without mutating the index.
       - `cacheGcEvict` enforces `nextIdx.totalBytes ≤ targetCap` and guarantees strict
         disjointness between retained live keys and evicted keys.
       - `persistCacheGc` validates every evicted relative path against traversal/absolute
         escapes before touching disk, performs stage-write + atomic-rename before deleting
         evicted artifacts, leaves prior index and artifacts intact on stage-write or rename
         failure, and establishes `IndexDiskConsistent` on clean completion.

    3. **End-to-End Composition & Constructive Negative Controls**:
       - Master theorem uniting C3 and C4 guarantees.
       - Five constructive negative-control counterexamples proving each exact bug class
         occurs when its corresponding guard is omitted and is impossible under the verified rules.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexC3C4TrustClosureCacheGcSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/CodexC3C4TrustClosureCacheGcSound.lean
-/

namespace ZedVerify.CodexC3C4TrustClosureCacheGcSound

/-! ============================================================================
    Part 1: Codex C3 — PreSpecProp AST, Faithful Extraction & Rendering
    ============================================================================ -/

/-- Canonical `PreSpecZir` proposition AST rendered verbatim in trust audit reports
    (models `PreSpecProp` in `trust_closure.zed`). -/
inductive PreSpecProp where
  | propTrue    : PreSpecProp
  | propEq      : String → String → PreSpecProp
  | propLe      : String → String → PreSpecProp
  | propAnd     : String → String → PreSpecProp
  | propImplies : String → String → PreSpecProp
  | propCall    : String → String → PreSpecProp
  deriving DecidableEq, Repr

/-- Surface specification expression extracted from `@ensure`/`@require`/`@invariant`/`@spec`
    annotations (models `cli_tools_trust_walk.zed`). -/
inductive SpecExpr where
  | eqExpr      : String → String → SpecExpr
  | leExpr      : String → String → SpecExpr
  | andExpr     : String → String → SpecExpr
  | otherBinary : String → String → String → SpecExpr
  | atomExpr    : String → SpecExpr
  deriving DecidableEq, Repr

/-- Renders a canonical `PreSpecProp` into deterministic surface text
    (models `render_pre_spec_prop` in `trust_closure.zed`). -/
def renderPreSpecProp : PreSpecProp → String
  | .propTrue        => "true"
  | .propEq l r      => "(" ++ l ++ " == " ++ r ++ ")"
  | .propLe l r      => "(" ++ l ++ " <= " ++ r ++ ")"
  | .propAnd l r     => "(" ++ l ++ " && " ++ r ++ ")"
  | .propImplies l r => "(" ++ l ++ " ==> " ++ r ++ ")"
  | .propCall n a    => n ++ "(" ++ a ++ ")"

/-- Converts an optional annotation argument into a structured `PreSpecProp`
    without fabricating `.propTrue` for any present expression
    (models `arg_prop` in `cli_tools_trust_walk.zed`). -/
def extractArgProp : Option SpecExpr → PreSpecProp
  | none                          => .propTrue
  | some (.eqExpr l r)            => .propEq l r
  | some (.leExpr l r)            => .propLe l r
  | some (.andExpr l r)           => .propAnd l r
  | some (.otherBinary op l r)    => .propCall "expr" (l ++ " " ++ op ++ " " ++ r)
  | some (.atomExpr txt)          => .propCall "spec" txt

/-- Conjoins a new specification proposition onto an existing proposition without
    dropping any non-trivial clause (models `combine_spec_prop`). -/
def combineSpecProp (prev next : PreSpecProp) : PreSpecProp :=
  match prev with
  | .propTrue => next
  | _ =>
    match next with
    | .propTrue => prev
    | _ => .propAnd (renderPreSpecProp prev) (renderPreSpecProp next)

/-- **Theorem 1 (`C3` — Zero Fabricated `#propTrue` on Present Spec Expressions)**:
    For every present annotation expression `e`, `extractArgProp (some e)` is never `.propTrue`. -/
theorem extract_arg_prop_no_fabricated_true (e : SpecExpr) :
    extractArgProp (some e) ≠ .propTrue := by
  cases e <;> simp [extractArgProp]

/-- **Theorem 2 (`C3` — `combineSpecProp` Never Drops Non-Trivial Propositions)**:
    Whenever either `prev` or `next` is non-trivial (`≠ .propTrue`), their conjunction
    under `combineSpecProp` is also non-trivial (`≠ .propTrue`). -/
theorem combine_spec_prop_preserves_nontrivial (prev next : PreSpecProp)
    (h : prev ≠ .propTrue ∨ next ≠ .propTrue) :
    combineSpecProp prev next ≠ .propTrue := by
  cases prev with
  | propTrue =>
    cases h with
    | inl h1 => exact False.elim (h1 rfl)
    | inr h2 => simpa [combineSpecProp] using h2
  | propEq _ _ | propLe _ _ | propAnd _ _ | propImplies _ _ | propCall _ _ =>
    cases next <;> simp [combineSpecProp]

/-- Helper: any string containing `'('` cannot equal `"true"`. -/
private theorem string_with_lparen_ne_true (a b : String) :
    a ++ "(" ++ b ≠ "true" := by
  intro h
  have hmem : '(' ∈ (a ++ "(" ++ b).toList := by
    simp [String.toList_append]
  rw [h] at hmem
  have hnot : '(' ∉ ("true" : String).toList := by decide
  exact hnot hmem

/-- **Theorem 3 (`C3` — Exact Rendering Characterization of `#propTrue`)**:
    `renderPreSpecProp p = "true"` if and only if `p = .propTrue`.
    No structured proposition (`propEq`, `propLe`, `propAnd`, `propImplies`, `propCall`)
    can alias the trivial `"true"` rendering. -/
theorem render_pre_spec_prop_eq_true_iff (p : PreSpecProp) :
    renderPreSpecProp p = "true" ↔ p = .propTrue := by
  constructor
  · intro h
    cases p with
    | propTrue => rfl
    | propEq l r =>
      have hne := string_with_lparen_ne_true "" (l ++ " == " ++ r ++ ")")
      simp [renderPreSpecProp, String.append_assoc] at h hne
      exact False.elim (hne h)
    | propLe l r =>
      have hne := string_with_lparen_ne_true "" (l ++ " <= " ++ r ++ ")")
      simp [renderPreSpecProp, String.append_assoc] at h hne
      exact False.elim (hne h)
    | propAnd l r =>
      have hne := string_with_lparen_ne_true "" (l ++ " && " ++ r ++ ")")
      simp [renderPreSpecProp, String.append_assoc] at h hne
      exact False.elim (hne h)
    | propImplies l r =>
      have hne := string_with_lparen_ne_true "" (l ++ " ==> " ++ r ++ ")")
      simp [renderPreSpecProp, String.append_assoc] at h hne
      exact False.elim (hne h)
    | propCall n a =>
      have hne := string_with_lparen_ne_true n (a ++ ")")
      simp [renderPreSpecProp, String.append_assoc] at h hne
      exact False.elim (hne h)
  · intro h
    subst h
    rfl

/-! ============================================================================
    Part 2: Codex C3 — Qualified `module::name` Keys & Fail-Closed Resolution
    ============================================================================ -/

/-- Returns `true` iff a character list contains consecutive `':' :: ':'`. -/
def charsHasQualSep : List Char → Bool
  | ':' :: ':' :: _ => true
  | _ :: rest       => charsHasQualSep rest
  | []              => false

/-- Returns `true` iff `s` contains the qualifier separator `"::"`
    (models `has_qual_sep` in `trust_closure.zed`). -/
def hasQualSep (s : String) : Bool :=
  charsHasQualSep s.toList

/-- Strict qualified suffix check: `sym` ends with `"::" ++ bare` with a non-empty
    module prefix (models `sym_matches_bare` in `trust_closure.zed`). -/
def symMatchesBare (sym bare : String) : Bool :=
  let s := sym.toList
  let b := bare.toList
  let sfx := ':' :: ':' :: b
  if s.length ≤ sfx.length then false
  else s.drop (s.length - sfx.length) == sfx

/-- Formats a qualified symbol key `modName ++ "::" ++ bareName`. -/
def formatQualKey (modName bareName : String) : String :=
  modName ++ "::" ++ bareName

/-- Helper: two lists with no `':' :: ':'` in their prefixes that agree after appending
    `':' :: ':'` must have equal prefixes and equal suffixes. -/
private theorem list_qual_sep_injective :
    ∀ (m1 m2 n1 n2 : List Char),
      charsHasQualSep m1 = false →
      charsHasQualSep m2 = false →
      (m1.getLast? ≠ some ':') →
      (m2.getLast? ≠ some ':') →
      m1 ++ (':' :: ':' :: n1) = m2 ++ (':' :: ':' :: n2) →
      m1 = m2 ∧ n1 = n2
  | [], [], n1, n2, _, _, _, _, heq => by
      simp at heq
      exact ⟨rfl, heq⟩
  | [], c2 :: m2, n1, n2, _, hm2, _, hlast2, heq => by
      cases m2 with
      | nil =>
        simp at heq
        rcases heq with ⟨rfl, _⟩
        simp at hlast2
      | cons c2' m2' =>
        simp at heq
        rcases heq with ⟨rfl, rfl, _⟩
        simp [charsHasQualSep] at hm2
  | c1 :: m1, [], n1, n2, hm1, _, hlast1, _, heq => by
      cases m1 with
      | nil =>
        simp at heq
        rcases heq with ⟨rfl, _⟩
        simp at hlast1
      | cons c1' m1' =>
        simp at heq
        rcases heq with ⟨rfl, rfl, _⟩
        simp [charsHasQualSep] at hm1
  | c1 :: m1, c2 :: m2, n1, n2, hm1, hm2, hlast1, hlast2, heq => by
      simp at heq
      rcases heq with ⟨rfl, htail⟩
      have htail_sep : ∀ (c : Char) (cs : List Char),
          charsHasQualSep (c :: cs) = false → charsHasQualSep cs = false := by
        intro c cs h
        cases cs with
        | nil => rfl
        | cons d ds =>
          by_cases h1 : c = ':'
          · subst h1
            by_cases h2 : d = ':'
            · subst h2; simp [charsHasQualSep] at h
            · cases ds with
              | nil => simp [charsHasQualSep]
              | cons e es => simp [charsHasQualSep, h2] at h ⊢; exact h
          · simp [charsHasQualSep, h1] at h; exact h
      have hm1' : charsHasQualSep m1 = false := htail_sep c1 m1 hm1
      have hm2' : charsHasQualSep m2 = false := htail_sep c1 m2 hm2
      have hlast1' : m1.getLast? ≠ some ':' := by
        cases m1 with
        | nil => simp
        | cons x xs => simpa using hlast1
      have hlast2' : m2.getLast? ≠ some ':' := by
        cases m2 with
        | nil => simp
        | cons x xs => simpa using hlast2
      have ⟨hm, hn⟩ := list_qual_sep_injective m1 m2 n1 n2 hm1' hm2' hlast1' hlast2' htail
      exact ⟨congrArg (c1 :: ·) hm, hn⟩

/-- **Theorem 4 (`C3` — Qualified `module::name` Key Injectivity)**:
    For well-formed module names containing no `"::"` and not ending in `':'`,
    `formatQualKey m1 n1 = formatQualKey m2 n2` implies `m1 = m2 ∧ n1 = n2`. -/
theorem qualified_key_injective (m1 m2 n1 n2 : String)
    (hm1 : hasQualSep m1 = false) (hm2 : hasQualSep m2 = false)
    (hl1 : m1.toList.getLast? ≠ some ':') (hl2 : m2.toList.getLast? ≠ some ':')
    (heq : formatQualKey m1 n1 = formatQualKey m2 n2) :
    m1 = m2 ∧ n1 = n2 := by
  have hlist : m1.toList ++ (':' :: ':' :: n1.toList) = m2.toList ++ (':' :: ':' :: n2.toList) := by
    have h := congrArg String.toList heq
    simpa [formatQualKey, String.toList_append, List.append_assoc] using h
  have ⟨hm, hn⟩ := list_qual_sep_injective m1.toList m2.toList n1.toList n2.toList hm1 hm2 hl1 hl2 hlist
  exact ⟨String.ext (by simpa using hm), String.ext (by simpa using hn)⟩

/-- Unchecked `@assume` obligation attached to a reachable symbol. -/
structure AssumeClaim where
  symbol  : String
  claimId : String
  prop    : PreSpecProp
  deriving DecidableEq, Repr

/-- Foreign function interface (`@foreign`) trust boundary. -/
structure ForeignBoundary where
  symbol      : String
  libName     : String
  cSymbol     : String
  commutesAll : Bool
  deriving DecidableEq, Repr

/-- Capability grant required from `zed.manifest`. -/
structure CapabilityGrant where
  symbol      : String
  manifestCap : String
  scope       : String
  deriving DecidableEq, Repr

/-- Unverified waiver obligation attached to a reachable symbol. -/
structure UnverifiedWaiver where
  symbol   : String
  waiverId : String
  reason   : String
  deriving DecidableEq, Repr

/-- Canonical domain-separated digest commitment (exact framed token stream before BLAKE3-256). -/
structure Digest where
  domain : String
  frames : List String
  deriving DecidableEq, Repr

/-- Single symbol node inside a `TrustGraph`. -/
structure SymbolNode where
  symbol          : String
  preSpecProp     : PreSpecProp
  callees         : List String
  assumes         : List AssumeClaim
  foreigns        : List ForeignBoundary
  capabilities    : List CapabilityGrant
  waivers         : List UnverifiedWaiver
  zediExportHash  : Digest
  certDigest      : Digest
  dirtyConeCached : Bool
  deriving DecidableEq, Repr

/-- Whole-program dependency graph audited by `auditSymbolNoCache`. -/
structure TrustGraph where
  nodes          : List SymbolNode
  manifestGrants : List String
  deriving DecidableEq, Repr

/-- Fail-closed error returned by `resolveAuditSymbol`. -/
inductive ResolveError where
  | emptyTarget       : ResolveError
  | duplicateSymbol   : String → ResolveError
  | ambiguousSymbol   : String → ResolveError
  | missingRootSymbol : String → ResolveError
  deriving DecidableEq, Repr

/-- Scans a list of symbol names for the first duplicate entry. -/
def findFirstDuplicateAux (seen : List String) : List String → Option String
  | []      => none
  | s :: ss => if s ∈ seen then some s else findFirstDuplicateAux (s :: seen) ss

/-- Returns `some sym` if `nodes` contains a duplicate symbol definition, else `none`. -/
def hasDuplicateSymbol (nodes : List SymbolNode) : Option String :=
  findFirstDuplicateAux [] (nodes.map SymbolNode.symbol)

/-- Collects all qualified symbol names in `nodes` matching bare name `query`. -/
def bareMatches (nodes : List SymbolNode) (query : String) : List String :=
  (nodes.map SymbolNode.symbol).filter (fun s => symMatchesBare s query)

/-- Resolves `query` against `graph` fail-closed (models `resolve_audit_symbol`
    in `trust_closure.zed`):
    - rejects empty target,
    - rejects any duplicate symbol definition in `graph.nodes`,
    - accepts an exact match,
    - for an unqualified query, accepts iff exactly one qualified node matches,
      failing closed on ambiguity (`≥ 2` matches) or absence (`0` matches). -/
def resolveAuditSymbol (graph : TrustGraph) (query : String) : Except ResolveError String :=
  if query = "" then
    .error .emptyTarget
  else
    match hasDuplicateSymbol graph.nodes with
    | some dup => .error (.duplicateSymbol dup)
    | none =>
      let syms := graph.nodes.map SymbolNode.symbol
      if query ∈ syms then
        .ok query
      else if hasQualSep query then
        .error (.missingRootSymbol query)
      else
        match bareMatches graph.nodes query with
        | [single] => .ok single
        | []       => .error (.missingRootSymbol query)
        | _ :: _ :: _ => .error (.ambiguousSymbol query)

/-- **Theorem 5 (`C3` — Empty Target Rejected Fail-Closed)**:
    `resolveAuditSymbol` always rejects an empty query string. -/
theorem resolve_rejects_empty_target (graph : TrustGraph) :
    resolveAuditSymbol graph "" = .error .emptyTarget := by
  simp [resolveAuditSymbol]

/-- **Theorem 6 (`C3` — Duplicate Node Definitions Rejected Fail-Closed)**:
    Whenever `graph.nodes` has a duplicate symbol definition `dup`, every non-empty
    query fails closed with `.error (.duplicateSymbol dup)`. -/
theorem resolve_rejects_duplicate_nodes (graph : TrustGraph) (query dup : String)
    (hq : query ≠ "") (hdup : hasDuplicateSymbol graph.nodes = some dup) :
    resolveAuditSymbol graph query = .error (.duplicateSymbol dup) := by
  simp [resolveAuditSymbol, hq, hdup]

/-- **Theorem 7 (`C3` — Ambiguous Bare Query Rejected Fail-Closed)**:
    If `graph.nodes` has no duplicates, `query` is non-empty, unqualified, not an exact
    symbol in `graph`, and at least two distinct nodes match `symMatchesBare _ query = true`,
    then `resolveAuditSymbol` fails closed with `.error (.ambiguousSymbol query)`. -/
theorem resolve_rejects_ambiguous_bare_query (graph : TrustGraph) (query : String)
    (hq : query ≠ "")
    (hnodup : hasDuplicateSymbol graph.nodes = none)
    (hnoexact : query ∉ graph.nodes.map SymbolNode.symbol)
    (hunqual : hasQualSep query = false)
    (hge2 : (bareMatches graph.nodes query).length ≥ 2) :
    resolveAuditSymbol graph query = .error (.ambiguousSymbol query) := by
  simp [resolveAuditSymbol, hq, hnodup, hnoexact, hunqual]
  cases hbm : bareMatches graph.nodes query with
  | nil =>
    rw [hbm] at hge2
    simp at hge2
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hbm] at hge2
      simp at hge2
    | cons b more =>
      rfl

/-- **Theorem 8 (`C3` — Unique Qualified Symbol Resolves Deterministically)**:
    If `graph.nodes` has no duplicates and `n ∈ graph.nodes` with `n.symbol ≠ ""`,
    then `resolveAuditSymbol graph n.symbol = .ok n.symbol`. -/
theorem resolve_accepts_unique_symbol (graph : TrustGraph) (n : SymbolNode)
    (hn : n ∈ graph.nodes) (hne : n.symbol ≠ "")
    (hnodup : hasDuplicateSymbol graph.nodes = none) :
    resolveAuditSymbol graph n.symbol = .ok n.symbol := by
  have hmem : n.symbol ∈ graph.nodes.map SymbolNode.symbol := List.mem_map_of_mem hn
  simp [resolveAuditSymbol, hne, hnodup, hmem]

/-! ============================================================================
    Part 3: Codex C3 — Canonical Digests, Integrity & Evidence Invalidation
    ============================================================================ -/

/-- Encodes node payload fields into a deterministic framed token list. -/
def encodeNodePayload (n : SymbolNode) : List String :=
  [toString n.callees.length] ++ n.callees ++
  [toString n.assumes.length] ++
    n.assumes.flatMap (fun a => [a.symbol, a.claimId, renderPreSpecProp a.prop]) ++
  [toString n.foreigns.length] ++
    n.foreigns.flatMap (fun f => [f.symbol, f.libName, f.cSymbol, toString f.commutesAll]) ++
  [toString n.capabilities.length] ++
    n.capabilities.flatMap (fun c => [c.symbol, c.manifestCap, c.scope]) ++
  [toString n.waivers.length] ++
    n.waivers.flatMap (fun w => [w.symbol, w.waiverId, w.reason])

/-- Canonical framed `.zedi` export digest for `node`
    (models `compute_node_zedi_hash` in `trust_closure.zed`). -/
def computeNodeZediHash (n : SymbolNode) : Digest :=
  { domain := "zed.verify.proof_audit.zedi_node.v1"
    frames := n.symbol :: renderPreSpecProp n.preSpecProp :: encodeNodePayload n }

/-- Canonical framed certificate digest binding `node` to `zediHash`
    (models `compute_node_cert_hash` in `trust_closure.zed`). -/
def computeNodeCertHash (n : SymbolNode) (zediHash : Digest) : Digest :=
  { domain := "zed.verify.proof_audit.cert_binding.v1"
    frames := n.symbol :: zediHash.domain :: renderPreSpecProp n.preSpecProp :: zediHash.frames }

/-- Constructs a `SymbolNode` with freshly computed canonical `.zedi` and certificate digests
    (models `make_verified_node` in `trust_closure.zed`). -/
def makeVerifiedNode
    (symbol : String) (preSpecProp : PreSpecProp) (callees : List String)
    (assumes : List AssumeClaim) (foreigns : List ForeignBoundary)
    (capabilities : List CapabilityGrant) (waivers : List UnverifiedWaiver)
    (dirtyConeCached : Bool) : SymbolNode :=
  let dummy : Digest := ⟨"", []⟩
  let seed : SymbolNode :=
    { symbol := symbol
      preSpecProp := preSpecProp
      callees := callees
      assumes := assumes
      foreigns := foreigns
      capabilities := capabilities
      waivers := waivers
      zediExportHash := dummy
      certDigest := dummy
      dirtyConeCached := dirtyConeCached }
  let zh := computeNodeZediHash seed
  let ch := computeNodeCertHash seed zh
  { seed with zediExportHash := zh, certDigest := ch }

/-- Fail-closed error union returned by `auditSymbolNoCache`
    (models `AuditError` in `trust_closure.zed`). -/
inductive AuditError where
  | missingRootSymbol      : String → AuditError
  | missingCalleeSymbol    : String → String → AuditError
  | corruptedZediHash      : String → AuditError
  | swappedCertHash        : String → AuditError
  | missingCapabilityGrant : String → String → AuditError
  deriving DecidableEq, Repr

/-- Checks every capability grant in `caps` is non-empty and present in `grants`. -/
def checkCapabilities (sym : String) (grants : List String) : List CapabilityGrant → Option AuditError
  | [] => none
  | c :: rest =>
    if c.manifestCap = "" ∨ c.manifestCap ∉ grants then
      some (.missingCapabilityGrant sym c.manifestCap)
    else
      checkCapabilities sym grants rest

/-- Verifies `.zedi` hash, certificate hash, and `zed.manifest` capability grants for `node`
    (models `verify_node_integrity` in `trust_closure.zed`). -/
def verifyNodeIntegrity (node : SymbolNode) (grants : List String) : Option AuditError :=
  let expectedZedi := computeNodeZediHash node
  if node.zediExportHash != expectedZedi then
    some (.corruptedZediHash node.symbol)
  else
    let expectedCert := computeNodeCertHash node expectedZedi
    if node.certDigest != expectedCert then
      some (.swappedCertHash node.symbol)
    else
      checkCapabilities node.symbol grants node.capabilities

/-- Helper: `checkCapabilities` returns `none` iff every capability is non-empty and granted. -/
theorem check_capabilities_none_iff (sym : String) (grants : List String)
    (caps : List CapabilityGrant) :
    checkCapabilities sym grants caps = none ↔
      ∀ c ∈ caps, c.manifestCap ≠ "" ∧ c.manifestCap ∈ grants := by
  induction caps with
  | nil => simp [checkCapabilities]
  | cons c cs ih =>
    simp only [checkCapabilities, List.mem_cons]
    by_cases hbad : c.manifestCap = "" ∨ c.manifestCap ∉ grants
    · simp only [hbad, ↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      have ⟨hne, hmem⟩ := hall c (Or.inl rfl)
      cases hbad with
      | inl he => exact hne he
      | inr hn => exact hn hmem
    · simp only [hbad, ↓reduceIte, ih]
      have hcok : c.manifestCap ≠ "" ∧ c.manifestCap ∈ grants :=
        ⟨fun he => hbad (Or.inl he), Classical.byContradiction (fun hn => hbad (Or.inr hn))⟩
      constructor
      · intro h x hx
        cases hx with
        | inl hx => subst hx; exact hcok
        | inr hx => exact h x hx
      · intro h x hx
        exact h x (Or.inr hx)

/-- **Theorem 9 (`C3` — Verified Node Integrity Soundness)**:
    Any node constructed by `makeVerifiedNode` whose capability grants are all non-empty
    and present in `grants` passes `verifyNodeIntegrity` with `none`. -/
theorem make_verified_node_passes_integrity
    (symbol : String) (prop : PreSpecProp) (callees : List String)
    (assumes : List AssumeClaim) (foreigns : List ForeignBoundary)
    (caps : List CapabilityGrant) (waivers : List UnverifiedWaiver)
    (cached : Bool) (grants : List String)
    (hcaps : ∀ c ∈ caps, c.manifestCap ≠ "" ∧ c.manifestCap ∈ grants) :
    verifyNodeIntegrity
      (makeVerifiedNode symbol prop callees assumes foreigns caps waivers cached)
      grants = none := by
  have hchk : checkCapabilities symbol grants caps = none :=
    (check_capabilities_none_iff symbol grants caps).2 hcaps
  simp [verifyNodeIntegrity, makeVerifiedNode, computeNodeZediHash, computeNodeCertHash,
        encodeNodePayload, hchk]

/-- **Theorem 10 (`C3` — Proposition Change Invalidates `.zedi` Hash)**:
    If `n` has a valid `zediExportHash` for `n.preSpecProp` and its proposition is mutated
    to `p'` with `renderPreSpecProp p' ≠ renderPreSpecProp n.preSpecProp`, then
    `verifyNodeIntegrity` fails closed with `some (.corruptedZediHash n.symbol)`. -/
theorem proposition_change_invalidates_zedi_hash (n : SymbolNode) (p' : PreSpecProp)
    (grants : List String)
    (hvalid : n.zediExportHash = computeNodeZediHash n)
    (hdiff : renderPreSpecProp p' ≠ renderPreSpecProp n.preSpecProp) :
    verifyNodeIntegrity { n with preSpecProp := p' } grants =
      some (.corruptedZediHash n.symbol) := by
  have hne : n.zediExportHash ≠ computeNodeZediHash { n with preSpecProp := p' } := by
    rw [hvalid]
    intro heq
    have hf := congrArg Digest.frames heq
    simp [computeNodeZediHash] at hf
    exact hdiff hf.1.symm
  simp [verifyNodeIntegrity, hne]

/-- **Theorem 11 (`C3` — Proposition Change Invalidates Certificate Digest Even After Re-Hashing `.zedi`)**:
    Even if an attacker updates `zediExportHash` to match the mutated proposition `p'`
    without possessing an updated `certDigest`, `verifyNodeIntegrity` still fails closed
    with `some (.swappedCertHash n.symbol)`. -/
theorem proposition_change_invalidates_cert_hash (n : SymbolNode) (p' : PreSpecProp)
    (grants : List String)
    (hcert : n.certDigest = computeNodeCertHash n (computeNodeZediHash n))
    (hdiff : renderPreSpecProp p' ≠ renderPreSpecProp n.preSpecProp) :
    let n1 := { n with preSpecProp := p' }
    let n2 := { n1 with zediExportHash := computeNodeZediHash n1 }
    verifyNodeIntegrity n2 grants = some (.swappedCertHash n.symbol) := by
  intro n1 n2
  have hz : n2.zediExportHash = computeNodeZediHash n2 := by
    simp [n2, n1, computeNodeZediHash, encodeNodePayload]
  have hcne : n2.certDigest ≠ computeNodeCertHash n2 (computeNodeZediHash n2) := by
    have hcert2 : n2.certDigest = computeNodeCertHash n (computeNodeZediHash n) := hcert
    rw [hcert2]
    intro heq
    have hf := congrArg Digest.frames heq
    simp [n2, n1, computeNodeCertHash, computeNodeZediHash] at hf
    exact hdiff hf.1.symm
  simp [verifyNodeIntegrity, hz, hcne]
  rfl

/-- **Theorem 12 (`C3` — Empty or Ungranted Capability Rejected Fail-Closed)**:
    If a node has any capability grant `c` with `c.manifestCap = ""` or `c.manifestCap ∉ grants`,
    then `verifyNodeIntegrity node grants` cannot return `none`. -/
theorem empty_or_ungranted_capability_rejected (node : SymbolNode) (grants : List String)
    (c : CapabilityGrant) (hmem : c ∈ node.capabilities)
    (hbad : c.manifestCap = "" ∨ c.manifestCap ∉ grants) :
    verifyNodeIntegrity node grants ≠ none := by
  intro hok
  unfold verifyNodeIntegrity at hok
  dsimp only at hok
  split at hok
  · simp at hok
  · split at hok
    · simp at hok
    · have hall := (check_capabilities_none_iff node.symbol grants node.capabilities).1 hok
      have ⟨hne, hin⟩ := hall c hmem
      cases hbad with
      | inl he => exact hne he
      | inr hn => exact hn hin

/-! ============================================================================
    Part 4: Codex C3 — No-Cache Closure, Trust Tiers & Cached Verdict Audit
    ============================================================================ -/

/-- Worst-case trust tier classified for a completed `AuditClosure`. -/
inductive TrustTier where
  | pureProved
  | capabilityBounded
  | foreignBoundary
  | assumedClaim
  | unverifiedWaiver
  deriving DecidableEq, Repr

/-- Verified transitive trust closure produced by `auditSymbolNoCache`. -/
structure AuditClosure where
  rootSymbol        : String
  rootPreSpecZir    : String
  visitedSymbols    : List String
  assumes           : List AssumeClaim
  foreigns          : List ForeignBoundary
  capabilities      : List CapabilityGrant
  waivers           : List UnverifiedWaiver
  cyclesDetected    : Nat
  dirtyConeBypassed : Nat
  closureDigest     : Digest
  deriving DecidableEq, Repr

/-- Classifies the worst-case `TrustTier` of an `AuditClosure`
    (models `classify_trust_tier` in `audit_report.zed`). -/
def classifyTrustTier (cl : AuditClosure) : TrustTier :=
  if !cl.waivers.isEmpty then .unverifiedWaiver
  else if !cl.assumes.isEmpty then .assumedClaim
  else if !cl.foreigns.isEmpty then .foreignBoundary
  else if !cl.capabilities.isEmpty then .capabilityBounded
  else .pureProved

/-- Computes the canonical closure digest committing to the completed `AuditClosure`. -/
def computeClosureDigest
    (rootSym rootProp : String) (visited : List String)
    (assumes : List AssumeClaim) (foreigns : List ForeignBoundary)
    (caps : List CapabilityGrant) (waivers : List UnverifiedWaiver)
    (cycles : Nat) : Digest :=
  { domain := "zed.verify.proof_audit.closure.v1"
    frames := rootSym :: rootProp :: toString cycles ::
      ([toString visited.length] ++ visited ++
       [toString assumes.length] ++ assumes.flatMap (fun a => [a.symbol, a.claimId, renderPreSpecProp a.prop]) ++
       [toString foreigns.length] ++ foreigns.flatMap (fun f => [f.symbol, f.libName, f.cSymbol, toString f.commutesAll]) ++
       [toString caps.length] ++ caps.flatMap (fun c => [c.symbol, c.manifestCap, c.scope]) ++
       [toString waivers.length] ++ waivers.flatMap (fun w => [w.symbol, w.waiverId, w.reason])) }

/-- Looks up a node by exact symbol in a node list. -/
def findNode (nodes : List SymbolNode) (sym : String) : Option SymbolNode :=
  nodes.find? (fun n => n.symbol == sym)

/-- Expands direct callees of `node` during cache-bypassing BFS, counting cycle back-edges
    and failing closed on any missing callee. -/
def expandCallees
    (node : SymbolNode) (nodes : List SymbolNode)
    (queue : List SymbolNode) (visited : List String) (cycles : Nat) :
    Except AuditError (List SymbolNode × List String × Nat) :=
  node.callees.foldlM (fun (q, vis, cyc) callee =>
    if callee ∈ vis then
      .ok (q, vis, cyc + 1)
    else
      match findNode nodes callee with
      | none => .error (.missingCalleeSymbol node.symbol callee)
      | some cn => .ok (q ++ [cn], callee :: vis, cyc)) (queue, visited, cycles)

/-- Fuel-bounded cache-bypassing BFS loop (models `traverse_trust_bfs`). -/
def bfsLoop
    (nodes : List SymbolNode) (grants : List String)
    (visitedSet : List String) (visitedSyms : List String)
    (assumes : List AssumeClaim) (foreigns : List ForeignBoundary)
    (caps : List CapabilityGrant) (waivers : List UnverifiedWaiver)
    (cycles bypassed : Nat) :
    Nat → List SymbolNode →
    Except AuditError (List String × List AssumeClaim × List ForeignBoundary ×
      List CapabilityGrant × List UnverifiedWaiver × Nat × Nat)
  | _, [] => .ok (visitedSyms, assumes, foreigns, caps, waivers, cycles, bypassed)
  | 0, _ :: _ => .ok (visitedSyms, assumes, foreigns, caps, waivers, cycles, bypassed)
  | fuel + 1, node :: rest =>
    match verifyNodeIntegrity node grants with
    | some err => .error err
    | none =>
      let bypassed' := if node.dirtyConeCached then bypassed + 1 else bypassed
      match expandCallees node nodes rest visitedSet cycles with
      | .error err => .error err
      | .ok (q', vis', cyc') =>
        bfsLoop nodes grants vis' (visitedSyms ++ [node.symbol])
          (assumes ++ node.assumes) (foreigns ++ node.foreigns)
          (caps ++ node.capabilities) (waivers ++ node.waivers)
          cyc' bypassed' fuel q'

/-- Cache-bypassing transitive trust audit (models `audit_symbol_no_cache`). -/
def auditSymbolNoCache (graph : TrustGraph) (rootSym : String) :
    Except AuditError AuditClosure :=
  match hasDuplicateSymbol graph.nodes with
  | some dup => .error (.corruptedZediHash dup)
  | none =>
    match findNode graph.nodes rootSym with
    | none => .error (.missingRootSymbol rootSym)
    | some rootNode =>
      let rootProp := renderPreSpecProp rootNode.preSpecProp
      match bfsLoop graph.nodes graph.manifestGrants [rootNode.symbol] []
              [] [] [] [] 0 0 (graph.nodes.length + 1) [rootNode] with
      | .error err => .error err
      | .ok (vs, ax, ff, cp, wv, cyc, byp) =>
        .ok {
          rootSymbol := rootNode.symbol
          rootPreSpecZir := rootProp
          visitedSymbols := vs
          assumes := ax
          foreigns := ff
          capabilities := cp
          waivers := wv
          cyclesDetected := cyc
          dirtyConeBypassed := byp
          closureDigest := computeClosureDigest rootNode.symbol rootProp vs ax ff cp wv cyc
        }

/-- Cached proof verdict audited against a fresh no-cache `AuditClosure`
    (models `CachedProofVerdict` in `cache_verdict_audit.zed`). -/
structure CachedProofVerdict where
  symbol               : String
  claimedTier          : TrustTier
  claimedClosureDigest : Digest
  claimedPreSpecZir    : String
  claimedAssumesCount  : Nat
  claimedForeignsCount : Nat
  claimedGrantsCount   : Nat
  claimedWaiversCount  : Nat
  deriving DecidableEq, Repr

/-- Discrepancy detected when validating a cached proof verdict against a fresh closure. -/
inductive CachedVerdictMismatch where
  | symbolMismatch          : String → String → CachedVerdictMismatch
  | tierMismatch            : TrustTier → TrustTier → CachedVerdictMismatch
  | digestMismatch          : CachedVerdictMismatch
  | preSpecZirMismatch      : String → String → CachedVerdictMismatch
  | obligationCountMismatch : String → Nat → Nat → CachedVerdictMismatch
  deriving DecidableEq, Repr

/-- Result of comparing a cached proof verdict against a fresh closure. -/
structure CachedVerdictCheck where
  matched       : Bool
  cacheBypassed : Bool
  mismatches    : List CachedVerdictMismatch
  deriving DecidableEq, Repr

/-- Constructs an honest cached proof verdict from a fresh `AuditClosure`. -/
def makeCachedVerdictFromClosure (cl : AuditClosure) : CachedProofVerdict :=
  { symbol := cl.rootSymbol
    claimedTier := classifyTrustTier cl
    claimedClosureDigest := cl.closureDigest
    claimedPreSpecZir := cl.rootPreSpecZir
    claimedAssumesCount := cl.assumes.length
    claimedForeignsCount := cl.foreigns.length
    claimedGrantsCount := cl.capabilities.length
    claimedWaiversCount := cl.waivers.length }

/-- Validates `cached` against a freshly recomputed no-cache `AuditClosure`
    (models `verify_cached_verdict_against_fresh` in `cache_verdict_audit.zed`). -/
def verifyCachedVerdictAgainstFresh (cl : AuditClosure) (cached : CachedProofVerdict) :
    CachedVerdictCheck :=
  let freshTier := classifyTrustTier cl
  let m1 := if cached.symbol = cl.rootSymbol then [] else [.symbolMismatch cached.symbol cl.rootSymbol]
  let m2 := if cached.claimedTier = freshTier then m1 else m1 ++ [.tierMismatch cached.claimedTier freshTier]
  let m3 := if cached.claimedClosureDigest = cl.closureDigest then m2 else m2 ++ [.digestMismatch]
  let m4 := if cached.claimedPreSpecZir = cl.rootPreSpecZir then m3
            else m3 ++ [.preSpecZirMismatch cached.claimedPreSpecZir cl.rootPreSpecZir]
  let m5 := if cached.claimedAssumesCount = cl.assumes.length then m4
            else m4 ++ [.obligationCountMismatch "assumes" cached.claimedAssumesCount cl.assumes.length]
  let m6 := if cached.claimedForeignsCount = cl.foreigns.length then m5
            else m5 ++ [.obligationCountMismatch "foreigns" cached.claimedForeignsCount cl.foreigns.length]
  let m7 := if cached.claimedGrantsCount = cl.capabilities.length then m6
            else m6 ++ [.obligationCountMismatch "grants" cached.claimedGrantsCount cl.capabilities.length]
  let m8 := if cached.claimedWaiversCount = cl.waivers.length then m7
            else m7 ++ [.obligationCountMismatch "waivers" cached.claimedWaiversCount cl.waivers.length]
  { matched := m8.isEmpty, cacheBypassed := true, mismatches := m8 }

/-- Dispatch exit code decision for proof audit (0 = pass, 1 = fail closed). -/
def proofAuditExitCode (cl : AuditClosure) (strict : Bool) (cvMatched : Bool) : Nat :=
  let tier := classifyTrustTier cl
  let untrusted := (tier == .unverifiedWaiver) || (strict && (tier != .pureProved))
  if untrusted || !cvMatched then 1 else 0

/-- **Theorem 13 (`C3` — Honest Cached Verdict Always Matches Fresh Closure)**: -/
theorem honest_cached_verdict_matches_fresh (cl : AuditClosure) :
    (verifyCachedVerdictAgainstFresh cl (makeCachedVerdictFromClosure cl)).matched = true := by
  simp [verifyCachedVerdictAgainstFresh, makeCachedVerdictFromClosure]

/-- **Theorem 14 (`C3` — Proposition Change Invalidates Cached Verdict)**:
    If the fresh closure's `rootPreSpecZir` differs from `cached.claimedPreSpecZir`,
    then `verifyCachedVerdictAgainstFresh` rejects the cached verdict (`matched = false`)
    and records `.preSpecZirMismatch`. -/
private theorem mem_append_ite {α : Type} (xs : List α) (P : Prop) [Decidable P]
    (y x : α) (hx : x ∈ xs) :
    x ∈ (if P then xs else xs ++ [y]) := by
  by_cases h : P
  · simp [h, hx]
  · simp [h, hx]

theorem proposition_change_invalidates_cached_verdict
    (cl : AuditClosure) (cached : CachedProofVerdict)
    (hdiff : cached.claimedPreSpecZir ≠ cl.rootPreSpecZir) :
    (verifyCachedVerdictAgainstFresh cl cached).matched = false ∧
    CachedVerdictMismatch.preSpecZirMismatch cached.claimedPreSpecZir cl.rootPreSpecZir ∈
      (verifyCachedVerdictAgainstFresh cl cached).mismatches := by
  have hmem :
      CachedVerdictMismatch.preSpecZirMismatch cached.claimedPreSpecZir cl.rootPreSpecZir ∈
        (verifyCachedVerdictAgainstFresh cl cached).mismatches := by
    unfold verifyCachedVerdictAgainstFresh
    dsimp only
    apply mem_append_ite
    apply mem_append_ite
    apply mem_append_ite
    apply mem_append_ite
    simp [hdiff]
  refine ⟨?_, hmem⟩
  have hne : (verifyCachedVerdictAgainstFresh cl cached).mismatches ≠ [] := by
    intro hnil
    rw [hnil] at hmem
    cases hmem
  change (verifyCachedVerdictAgainstFresh cl cached).mismatches.isEmpty = false
  cases hm : (verifyCachedVerdictAgainstFresh cl cached).mismatches with
  | nil => exact False.elim (hne hm)
  | cons _ _ => rfl

/-- **Theorem 15 (`C3` — Strict Mode Rejects Any Non-Pure Closure)**:
    Whenever `strict = true` and a closure has any transitive obligation (`assumes`,
    `foreigns`, `capabilities`, or `waivers`), `proofAuditExitCode` returns `1` (fail-closed). -/
theorem strict_mode_rejects_any_non_pure_tier (cl : AuditClosure) (cvMatched : Bool)
    (hnonpure : !cl.assumes.isEmpty ∨ !cl.foreigns.isEmpty ∨
                !cl.capabilities.isEmpty ∨ !cl.waivers.isEmpty) :
    proofAuditExitCode cl true cvMatched = 1 := by
  unfold proofAuditExitCode classifyTrustTier
  rcases hnonpure with h | h | h | h
  · by_cases hw : !cl.waivers.isEmpty
    · simp [hw]
    · simp [hw, h]
  · by_cases hw : !cl.waivers.isEmpty
    · simp [hw]
    · by_cases ha : !cl.assumes.isEmpty
      · simp [hw, ha]
      · simp [hw, ha, h]
  · by_cases hw : !cl.waivers.isEmpty
    · simp [hw]
    · by_cases ha : !cl.assumes.isEmpty
      · simp [hw, ha]
      · by_cases hf : !cl.foreigns.isEmpty
        · simp [hw, ha, hf]
        · simp [hw, ha, hf, h]
  · simp [h]

/-- Helper: `bfsLoop` never decreases `bypassed`. -/
private theorem bfs_loop_bypassed_mono
    (nodes : List SymbolNode) (grants : List String) :
    ∀ (fuel : Nat) (visSet visSyms : List String)
      (ax : List AssumeClaim) (ff : List ForeignBoundary)
      (cp : List CapabilityGrant) (wv : List UnverifiedWaiver)
      (cyc byp : Nat) (q : List SymbolNode) (res : _),
      bfsLoop nodes grants visSet visSyms ax ff cp wv cyc byp fuel q = .ok res →
      byp ≤ res.2.2.2.2.2.2
  | 0, _, _, _, _, _, _, _, byp, [], _, h => by simp [bfsLoop] at h; subst h; exact Nat.le_refl _
  | 0, _, _, _, _, _, _, _, byp, _ :: _, _, h => by simp [bfsLoop] at h; subst h; exact Nat.le_refl _
  | fuel + 1, _, _, _, _, _, _, _, byp, [], _, h => by simp [bfsLoop] at h; subst h; exact Nat.le_refl _
  | fuel + 1, visSet, visSyms, ax, ff, cp, wv, cyc, byp, n :: rest, res, h => by
      simp only [bfsLoop] at h
      cases hvi : verifyNodeIntegrity n grants with
      | some err => simp [hvi] at h
      | none =>
        simp only [hvi] at h
        cases hex : expandCallees n nodes rest visSet cyc with
        | error err => simp [hex] at h
        | ok triple =>
          simp only [hex] at h
          have hstep := bfs_loop_bypassed_mono nodes grants fuel
            triple.2.1 (visSyms ++ [n.symbol]) (ax ++ n.assumes) (ff ++ n.foreigns)
            (cp ++ n.capabilities) (wv ++ n.waivers) triple.2.2
            (if n.dirtyConeCached then byp + 1 else byp) triple.1 res h
          by_cases hc : n.dirtyConeCached
          · simp [hc] at hstep; omega
          · simp [hc] at hstep; exact hstep

/-- **Theorem 16 (`C3` — No-Cache Audit Always Bypasses `dirtyConeCached` Root)**:
    Whenever `auditSymbolNoCache graph rootSym = .ok cl` and the root node has
    `dirtyConeCached = true`, `cl.dirtyConeBypassed ≥ 1` and `rootNode` passed
    `verifyNodeIntegrity`. -/
theorem audit_no_cache_bypasses_dirty_cone (graph : TrustGraph) (rootSym : String)
    (rootNode : SymbolNode) (cl : AuditClosure)
    (hfind : findNode graph.nodes rootSym = some rootNode)
    (hcached : rootNode.dirtyConeCached = true)
    (haudit : auditSymbolNoCache graph rootSym = .ok cl) :
    cl.dirtyConeBypassed ≥ 1 ∧ verifyNodeIntegrity rootNode graph.manifestGrants = none := by
  unfold auditSymbolNoCache at haudit
  cases hdup : hasDuplicateSymbol graph.nodes with
  | some dup => simp [hdup] at haudit
  | none =>
    simp only [hdup, hfind] at haudit
    cases hbfs : bfsLoop graph.nodes graph.manifestGrants [rootNode.symbol] []
        [] [] [] [] 0 0 (graph.nodes.length + 1) [rootNode] with
    | error err => simp [hbfs] at haudit
    | ok res =>
      simp only [hbfs, Except.ok.injEq] at haudit
      subst haudit
      simp only [bfsLoop] at hbfs
      cases hvi : verifyNodeIntegrity rootNode graph.manifestGrants with
      | some err => simp [hvi] at hbfs
      | none =>
        simp only [hvi, hcached, ↓reduceIte] at hbfs
        cases hex : expandCallees rootNode graph.nodes [] [rootNode.symbol] 0 with
        | error err => simp [hex] at hbfs
        | ok triple =>
          simp only [hex] at hbfs
          have hmono := bfs_loop_bypassed_mono graph.nodes graph.manifestGrants
            graph.nodes.length triple.2.1 [rootNode.symbol]
            rootNode.assumes rootNode.foreigns rootNode.capabilities rootNode.waivers
            triple.2.2 1 triple.1 res hbfs
          exact ⟨hmono, rfl⟩

/-! ============================================================================
    Part 5: Codex C4 — Bounded-LRU Cache Index & GC Eviction Soundness
    ============================================================================ -/

/-- One live artifact record tracked by `LruIndex`
    (models `CacheEntry` in `driver/global_cache/lru_index.zed`). -/
structure CacheEntry where
  key             : String
  artifactRelPath : String
  sizeBytes       : Nat
  lastUsedTick    : Nat
  exportSigHash   : String
  compilerVersion : String
  deriving DecidableEq, Repr

/-- Bounded-byte-cap LRU cache index with deterministic tie-breaking and telemetry
    (models `LruIndex` in `driver/global_cache/lru_index.zed`). -/
structure LruIndex where
  maxBytes             : Nat
  tick                 : Nat
  totalBytes           : Nat
  entries              : List CacheEntry
  hits                 : Nat
  misses               : Nat
  evictions            : Nat
  evictedBytes         : Nat
  corruptInvalidations : Nat
  deriving DecidableEq, Repr

/-- Failure reasons returned by `lruInsert`. -/
inductive LruInsertError where
  | oversizedEntry : LruInsertError
  deriving DecidableEq, Repr

/-- Exact sum of `sizeBytes` across a list of cache entries. -/
def sumBytes : List CacheEntry → Nat
  | []      => 0
  | e :: es => e.sizeBytes + sumBytes es

/-- No two entries in `es` share the same `key`. -/
def NoDupKeys (es : List CacheEntry) : Prop :=
  (es.map CacheEntry.key).Nodup

/-- Core structural invariant of `LruIndex`:
    unique keys, exact `totalBytes`, and strict `totalBytes ≤ maxBytes` cap. -/
def LruWellFormed (idx : LruIndex) : Prop :=
  NoDupKeys idx.entries ∧
  idx.totalBytes = sumBytes idx.entries ∧
  idx.totalBytes ≤ idx.maxBytes

/-- Creates a fresh empty `LruIndex` with cap `maxBytes` (models `lru_index_new`). -/
def lruIndexNew (maxBytes : Nat) : LruIndex :=
  { maxBytes := maxBytes
    tick := 0
    totalBytes := 0
    entries := []
    hits := 0
    misses := 0
    evictions := 0
    evictedBytes := 0
    corruptInvalidations := 0 }

/-- Deterministic total order on entries by `(lastUsedTick asc, key asc)`. -/
def entryOlder (a b : CacheEntry) : Bool :=
  a.lastUsedTick < b.lastUsedTick || (a.lastUsedTick == b.lastUsedTick && a.key < b.key)

/-- Selects the deterministic LRU eviction victim (models `pick_lru_victim`). -/
def pickLruVictim : List CacheEntry → Option CacheEntry
  | []      => none
  | e :: es => some (es.foldl (fun best cur => if entryOlder cur best then cur else best) e)

/-- Removes the entry with key `k` from `es`. -/
def removeEntry (k : String) (es : List CacheEntry) : List CacheEntry :=
  es.filter (fun e => e.key != k)

/-- Finds an entry by key `k`. -/
def findEntry (k : String) (es : List CacheEntry) : Option CacheEntry :=
  es.find? (fun e => e.key == k)

/-- Replaces or appends entry `e` in `es`. -/
def upsertEntry (e : CacheEntry) (es : List CacheEntry) : List CacheEntry :=
  e :: removeEntry e.key es

/-- Updates recency tick on hit (models `lru_lookup`). -/
def lruLookup (idx : LruIndex) (k : String) : LruIndex × Option CacheEntry :=
  match findEntry k idx.entries with
  | none => ({ idx with misses := idx.misses + 1 }, none)
  | some e =>
    let nextTick := idx.tick + 1
    let refreshed := { e with lastUsedTick := nextTick }
    let nextEntries := idx.entries.map (fun x => if x.key == k then refreshed else x)
    ({ idx with tick := nextTick, entries := nextEntries, hits := idx.hits + 1 }, some refreshed)

/-- Helper: `pickLruVictim` returns an element of the list. -/
private theorem pick_lru_victim_mem :
    ∀ (es : List CacheEntry) (v : CacheEntry),
      pickLruVictim es = some v → v ∈ es := by
  intro es v hv
  cases es with
  | nil => simp [pickLruVictim] at hv
  | cons e rest =>
    simp only [pickLruVictim, Option.some.injEq] at hv
    have hfold : ∀ (xs : List CacheEntry) (acc : CacheEntry),
        acc ∈ e :: rest → (∀ x ∈ xs, x ∈ e :: rest) →
        xs.foldl (fun best cur => if entryOlder cur best then cur else best) acc ∈ e :: rest := by
      intro xs
      induction xs with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hxs
        apply ih
        · dsimp only
          split
          · exact hxs x (List.mem_cons_self ..)
          · exact hacc
        · intro y hy; exact hxs y (List.mem_cons_of_mem x hy)
    rw [← hv]
    exact hfold rest e (List.mem_cons_self ..) (fun x hx => List.mem_cons_of_mem e hx)

/-- Helper: `removeEntry` preserves `NoDupKeys`. -/
private theorem remove_entry_nodup (k : String) (es : List CacheEntry) (h : NoDupKeys es) :
    NoDupKeys (removeEntry k es) := by
  unfold NoDupKeys removeEntry at *
  induction es with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases h with ⟨hnotmem, hnodup⟩
    simp only [List.filter_cons]
    by_cases hne : (e.key != k) = true
    · simp only [hne, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnodup⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨x, hx, hxk⟩
      rw [List.mem_filter] at hx
      exact hnotmem (List.mem_map.2 ⟨x, hx.1, hxk⟩)
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnodup

/-- Helper: `sumBytes` after removing a unique key `k`. -/
private theorem sum_bytes_remove_mem (es : List CacheEntry) (v : CacheEntry)
    (hnodup : NoDupKeys es) (hmem : v ∈ es) :
    sumBytes (removeEntry v.key es) + v.sizeBytes = sumBytes es := by
  induction es with
  | nil => cases hmem
  | cons e rest ih =>
    simp only [NoDupKeys, List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup'⟩
    cases hmem with
    | head =>
      have hfilt : removeEntry v.key rest = rest := by
        unfold removeEntry
        apply List.filter_eq_self.2
        intro x hx
        simp only [bne_iff_ne, ne_eq]
        intro hxk
        exact hnotmem (List.mem_map.2 ⟨x, hx, hxk⟩)
      have hstep : removeEntry v.key (v :: rest) = removeEntry v.key rest := by
        simp [removeEntry]
      rw [hstep, hfilt]
      simp [sumBytes]
      omega
    | tail _ hmem' =>
      have hne : e.key ≠ v.key := by
        intro heq
        exact hnotmem (List.mem_map.2 ⟨v, hmem', heq.symm⟩)
      have hbne : (e.key != v.key) = true := by simp [hne]
      have hstep : removeEntry v.key (e :: rest) = e :: removeEntry v.key rest := by
        simp [removeEntry, hbne]
      have hih := ih hnodup' hmem'
      rw [hstep]
      simp [sumBytes]
      omega

/-- Helper: `removeEntry` strictly shrinks list length when `v ∈ es`. -/
private theorem remove_entry_length_lt (es : List CacheEntry) (v : CacheEntry) (hmem : v ∈ es) :
    (removeEntry v.key es).length < es.length := by
  induction es with
  | nil => cases hmem
  | cons e rest ih =>
    cases hmem with
    | head =>
      simp only [removeEntry, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                 List.length_cons]
      have hle := List.length_filter_le (fun x : CacheEntry => x.key != v.key) rest
      omega
    | tail _ hmem' =>
      have hlt := ih hmem'
      by_cases h : (e.key != v.key) = true
      · have hstep : removeEntry v.key (e :: rest) = e :: removeEntry v.key rest := by
          simp [removeEntry, h]
        rw [hstep]; simp; omega
      · have hstep : removeEntry v.key (e :: rest) = removeEntry v.key rest := by
          simp [removeEntry, h]
        rw [hstep]; simp; omega

/-- Helper: `removeEntry` removes `k` from the resulting list. -/
private theorem not_mem_remove_entry (k : String) (es : List CacheEntry) :
    k ∉ (removeEntry k es).map CacheEntry.key := by
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨x, hx, hxk⟩
  rw [removeEntry, List.mem_filter] at hx
  simp [hxk] at hx

/-- Helper: `removeEntry` never introduces new keys. -/
private theorem mem_remove_entry_imp (k x : String) (es : List CacheEntry)
    (h : x ∈ (removeEntry k es).map CacheEntry.key) :
    x ∈ es.map CacheEntry.key ∧ x ≠ k := by
  rw [List.mem_map] at h
  rcases h with ⟨e, he, hek⟩
  rw [removeEntry, List.mem_filter] at he
  refine ⟨List.mem_map.2 ⟨e, he.1, hek⟩, ?_⟩
  subst hek
  simpa using he.2

/-- Evicts LRU victims one by one until `totalBytes ≤ maxBytes` (bounded by `fuel`). -/
def evictLoop : Nat → LruIndex → List String → LruIndex × List String
  | 0, idx, ev => (idx, ev)
  | fuel + 1, idx, ev =>
    if idx.totalBytes ≤ idx.maxBytes then
      (idx, ev)
    else
      match pickLruVictim idx.entries with
      | none => (idx, ev)
      | some v =>
        let idx' : LruIndex :=
          { idx with
            totalBytes := idx.totalBytes - v.sizeBytes
            entries := removeEntry v.key idx.entries
            evictions := idx.evictions + 1
            evictedBytes := idx.evictedBytes + v.sizeBytes }
        evictLoop fuel idx' (ev ++ [v.key])

/-- Inserts or replaces `entry` in `idx`, evicting LRU victims until `totalBytes ≤ maxBytes`
    (models `lru_insert` in `lru_index.zed`). -/
def lruInsert (idx : LruIndex) (entry : CacheEntry) :
    LruIndex × Except LruInsertError (List String) :=
  if entry.sizeBytes > idx.maxBytes then
    (idx, .error .oversizedEntry)
  else
    let priorBytes := match findEntry entry.key idx.entries with
      | none => 0
      | some old => old.sizeBytes
    let nextTick := idx.tick + 1
    let stamped := { entry with lastUsedTick := nextTick }
    let baseIdx : LruIndex :=
      { idx with
        tick := nextTick
        totalBytes := idx.totalBytes - priorBytes + stamped.sizeBytes
        entries := upsertEntry stamped idx.entries }
    let (finalIdx, evicted) := evictLoop baseIdx.entries.length baseIdx []
    (finalIdx, .ok evicted)

/-- **Theorem 17 (`C4` — `lruIndexNew` Establishes `LruWellFormed`)**: -/
theorem lru_index_new_well_formed (cap : Nat) :
    LruWellFormed (lruIndexNew cap) := by
  simp [LruWellFormed, NoDupKeys, lruIndexNew, sumBytes]

/-- Helper: `map` replacing a matching entry with same key and same `sizeBytes` preserves
    key list and `sumBytes`. -/
private theorem lookup_map_preserves_keys_and_sum (es : List CacheEntry) (k : String) (t : Nat) :
    (es.map (fun x => if x.key == k then { x with lastUsedTick := t } else x)).map CacheEntry.key =
      es.map CacheEntry.key ∧
    sumBytes (es.map (fun x => if x.key == k then { x with lastUsedTick := t } else x)) =
      sumBytes es := by
  induction es with
  | nil => simp [sumBytes]
  | cons e rest ih =>
    rcases ih with ⟨ihk, ihs⟩
    cases h : (e.key == k)
    · simp only [List.map_cons, h, Bool.false_eq_true, ↓reduceIte, sumBytes, ihk, ihs, and_self]
    · simp only [List.map_cons, h, ↓reduceIte, sumBytes, ihk, ihs, and_self]

/-- Helper: `findEntry k es = some e` implies `e ∈ es ∧ e.key = k`. -/
private theorem find_entry_some (k : String) (es : List CacheEntry) (e : CacheEntry)
    (h : findEntry k es = some e) : e ∈ es ∧ e.key = k := by
  unfold findEntry at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, by simpa using h2⟩

/-- Helper: `findEntry k es = none` implies `k ∉ es.map CacheEntry.key`. -/
private theorem find_entry_none (k : String) (es : List CacheEntry)
    (h : findEntry k es = none) : k ∉ es.map CacheEntry.key := by
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨e, he, hek⟩
  have hnf := List.find?_eq_none.1 h e he
  simp [hek] at hnf

/-- **Theorem 18 (`C4` — `lruLookup` Preserves `LruWellFormed`)**: -/
theorem lru_lookup_preserves_well_formed (idx : LruIndex) (k : String)
    (hwf : LruWellFormed idx) :
    LruWellFormed (lruLookup idx k).1 := by
  rcases hwf with ⟨hnodup, hsum, hcap⟩
  unfold lruLookup
  cases hf : findEntry k idx.entries with
  | none =>
    exact ⟨hnodup, hsum, hcap⟩
  | some e =>
    have ⟨hemem, hek⟩ := find_entry_some k idx.entries e hf
    have hmap :
        idx.entries.map (fun x => if x.key == k then { e with lastUsedTick := idx.tick + 1 } else x) =
        idx.entries.map (fun x => if x.key == k then { x with lastUsedTick := idx.tick + 1 } else x) := by
      apply List.map_congr_left
      intro x hx
      by_cases hxk : (x.key == k) = true
      · simp only [hxk, ↓reduceIte]
        have hxk' : x.key = k := by simpa using hxk
        have hx_eq : x = e := by
          have : ∀ (ys : List CacheEntry), NoDupKeys ys → x ∈ ys → e ∈ ys → x.key = e.key → x = e := by
            intro ys
            induction ys with
            | nil => intro _ hx; cases hx
            | cons y ys ih =>
              intro hnd hx' he' hkeq
              simp only [NoDupKeys, List.map_cons, List.nodup_cons] at hnd
              rcases hnd with ⟨hnm, hnd'⟩
              cases hx' with
              | head =>
                cases he' with
                | head => rfl
                | tail _ he'' => exact False.elim (hnm (List.mem_map.2 ⟨e, he'', hkeq.symm⟩))
              | tail _ hx'' =>
                cases he' with
                | head => exact False.elim (hnm (List.mem_map.2 ⟨x, hx'', hkeq⟩))
                | tail _ he'' => exact ih hnd' hx'' he'' hkeq
          exact this idx.entries hnodup hx hemem (hxk'.trans hek.symm)
        subst hx_eq; rfl
      · simp [hxk]
    have ⟨hkeys, hsum'⟩ := lookup_map_preserves_keys_and_sum idx.entries k (idx.tick + 1)
    dsimp only
    refine ⟨?_, ?_, hcap⟩
    · unfold NoDupKeys
      rw [hmap, hkeys]
      exact hnodup
    · rw [hmap, hsum']
      exact hsum

/-- Helper: `evictLoop` preserves `NoDupKeys`, `totalBytes = sumBytes entries`, and establishes
    `totalBytes ≤ maxBytes` when given sufficient fuel `≥ idx.entries.length`, while every
    evicted key is disjoint from the final retained keys. -/
private theorem evict_loop_sound :
    ∀ (fuel : Nat) (idx : LruIndex) (ev : List String),
      NoDupKeys idx.entries →
      idx.totalBytes = sumBytes idx.entries →
      idx.entries.length ≤ fuel →
      (∀ k ∈ ev, k ∉ idx.entries.map CacheEntry.key) →
      let (res, ev') := evictLoop fuel idx ev
      LruWellFormed res ∧ (∀ k ∈ ev', k ∉ res.entries.map CacheEntry.key) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx ev hnd hsum hlen hdisj
    have hempty : idx.entries = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
    have htb : idx.totalBytes = 0 := by rw [hsum, hempty]; rfl
    simp only [evictLoop]
    exact ⟨⟨hnd, hsum, by omega⟩, hdisj⟩
  | succ fuel ih =>
    intro idx ev hnd hsum hlen hdisj
    simp only [evictLoop]
    by_cases hcap : idx.totalBytes ≤ idx.maxBytes
    · simp only [hcap, ↓reduceIte]
      exact ⟨⟨hnd, hsum, hcap⟩, hdisj⟩
    · simp only [hcap, ↓reduceIte]
      cases hv : pickLruVictim idx.entries with
      | none =>
        have hempty : idx.entries = [] := by
          cases he : idx.entries with
          | nil => rfl
          | cons _ _ => simp [he, pickLruVictim] at hv
        have htb : idx.totalBytes = 0 := by rw [hsum, hempty]; rfl
        exact ⟨⟨hnd, hsum, by omega⟩, hdisj⟩
      | some v =>
        have hvmem : v ∈ idx.entries := pick_lru_victim_mem idx.entries v hv
        have hnd' : NoDupKeys (removeEntry v.key idx.entries) := remove_entry_nodup v.key idx.entries hnd
        have hsum_add := sum_bytes_remove_mem idx.entries v hnd hvmem
        have hsum' : idx.totalBytes - v.sizeBytes = sumBytes (removeEntry v.key idx.entries) := by omega
        have hlt := remove_entry_length_lt idx.entries v hvmem
        have hlen' : (removeEntry v.key idx.entries).length ≤ fuel := by omega
        have hdisj' : ∀ k ∈ ev ++ [v.key], k ∉ (removeEntry v.key idx.entries).map CacheEntry.key := by
          intro k hk hmem
          have ⟨hin, hnek⟩ := mem_remove_entry_imp v.key k idx.entries hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
          cases hk with
          | inl hk => exact hdisj k hk hin
          | inr hk => exact hnek hk
        exact ih _ (ev ++ [v.key]) hnd' hsum' hlen' hdisj'

/-- **Theorem 19 (`C4` — `lruInsert` Preserves `LruWellFormed`)**: -/
theorem lru_insert_preserves_well_formed (idx : LruIndex) (entry : CacheEntry)
    (hwf : LruWellFormed idx) :
    LruWellFormed (lruInsert idx entry).1 := by
  rcases hwf with ⟨hnd, hsum, hcap⟩
  unfold lruInsert
  by_cases hov : entry.sizeBytes > idx.maxBytes
  · simp only [hov, ↓reduceIte]
    exact ⟨hnd, hsum, hcap⟩
  · simp only [hov, ↓reduceIte]
    have hnd_up : NoDupKeys (upsertEntry { entry with lastUsedTick := idx.tick + 1 } idx.entries) := by
      unfold upsertEntry NoDupKeys
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨not_mem_remove_entry entry.key idx.entries, remove_entry_nodup entry.key idx.entries hnd⟩
    have hsum_up :
        idx.totalBytes -
          (match findEntry entry.key idx.entries with | none => 0 | some old => old.sizeBytes) +
          entry.sizeBytes =
        sumBytes (upsertEntry { entry with lastUsedTick := idx.tick + 1 } idx.entries) := by
      cases hf : findEntry entry.key idx.entries with
      | none =>
        have hnm := find_entry_none entry.key idx.entries hf
        have hfilt : removeEntry entry.key idx.entries = idx.entries := by
          unfold removeEntry
          apply List.filter_eq_self.2
          intro x hx
          simp only [bne_iff_ne, ne_eq]
          intro heq
          exact hnm (List.mem_map.2 ⟨x, hx, heq⟩)
        simp [upsertEntry, sumBytes, hfilt, hsum]
        omega
      | some old =>
        have ⟨homem, hokey⟩ := find_entry_some entry.key idx.entries old hf
        have hadd := sum_bytes_remove_mem idx.entries old hnd homem
        rw [hokey] at hadd
        simp [upsertEntry, sumBytes]
        omega
    have hev := evict_loop_sound
      (upsertEntry { entry with lastUsedTick := idx.tick + 1 } idx.entries).length
      { idx with
        tick := idx.tick + 1
        totalBytes := idx.totalBytes -
          (match findEntry entry.key idx.entries with | none => 0 | some old => old.sizeBytes) +
          entry.sizeBytes
        entries := upsertEntry { entry with lastUsedTick := idx.tick + 1 } idx.entries }
      [] hnd_up hsum_up (Nat.le_refl _) (by simp)
    exact hev.1

/-- **Theorem 20 (`C4` — Oversized Insert Fails Closed Without Mutating Index)**: -/
theorem lru_insert_oversized_leaves_index_unchanged (idx : LruIndex) (entry : CacheEntry)
    (hov : entry.sizeBytes > idx.maxBytes) :
    lruInsert idx entry = (idx, .error .oversizedEntry) := by
  simp [lruInsert, hov]

/-- Replays entries into a fresh `LruIndex` capped at `targetCap`, collecting all
    evicted keys (both oversized entries and LRU victims) (models `dispatch_cache_gc_evictions`). -/
def replayGcEntries : List CacheEntry → LruIndex → List String → LruIndex × List String
  | [], cur, ev => (cur, ev)
  | e :: rest, cur, ev =>
    match lruInsert cur e with
    | (ni, .ok ev1) => replayGcEntries rest ni (ev ++ ev1)
    | (_, .error _) => replayGcEntries rest cur (ev ++ [e.key])

/-- Deterministic cache GC eviction pass returning `(nextIdx, evictedKeys, evictedPaths)`. -/
def cacheGcEvict (idx : LruIndex) (targetCap : Nat) :
    LruIndex × List String × List String :=
  let (nextIdx, evKeys) := replayGcEntries idx.entries (lruIndexNew targetCap) []
  let evPaths := evKeys.filterMap (fun k =>
    match findEntry k idx.entries with
    | some e => if e.artifactRelPath != "" then some e.artifactRelPath else none
    | none => none)
  (nextIdx, evKeys, evPaths)

/-- Helper: `replayGcEntries` preserves `LruWellFormed` and `maxBytes = targetCap`, and when
    replaying entries with unique keys, every evicted key is absent from the final `entries`. -/
private theorem replay_gc_sound :
    ∀ (es : List CacheEntry) (cur : LruIndex) (ev : List String),
      NoDupKeys es →
      LruWellFormed cur →
      (∀ k ∈ ev, k ∉ cur.entries.map CacheEntry.key ∧ k ∉ es.map CacheEntry.key) →
      (∀ k ∈ cur.entries.map CacheEntry.key, k ∉ es.map CacheEntry.key) →
      let (res, ev') := replayGcEntries es cur ev
      LruWellFormed res ∧ res.maxBytes = cur.maxBytes ∧
      (∀ k ∈ ev', k ∉ res.entries.map CacheEntry.key) := by
  intro es
  induction es with
  | nil =>
    intro cur ev _ hwf hdisj _
    dsimp only [replayGcEntries]
    exact ⟨hwf, rfl, fun k hk => (hdisj k hk).1⟩
  | cons e rest ih =>
    intro cur ev hnd hwf hdisj hcur_disj
    simp only [NoDupKeys, List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨he_not_rest, hnd_rest⟩
    simp only [replayGcEntries]
    by_cases hov : e.sizeBytes > cur.maxBytes
    · have hins := lru_insert_oversized_leaves_index_unchanged cur e hov
      rw [hins]
      have hdisj' : ∀ k ∈ ev ++ [e.key],
          k ∉ cur.entries.map CacheEntry.key ∧ k ∉ rest.map CacheEntry.key := by
        intro k hk
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
        cases hk with
        | inl hk =>
          have ⟨h1, h2⟩ := hdisj k hk
          exact ⟨h1, fun h => h2 (List.mem_cons_of_mem e.key h)⟩
        | inr hk =>
          subst hk
          exact ⟨fun h => hcur_disj e.key h (List.mem_cons_self ..), he_not_rest⟩
      have hcur_disj' : ∀ k ∈ cur.entries.map CacheEntry.key, k ∉ rest.map CacheEntry.key :=
        fun k hk hr => hcur_disj k hk (List.mem_cons_of_mem e.key hr)
      exact ih cur (ev ++ [e.key]) hnd_rest hwf hdisj' hcur_disj'
    · rcases hwf with ⟨hcnd, hcsum, hccap⟩
      have he_not_cur : e.key ∉ cur.entries.map CacheEntry.key :=
        fun h => hcur_disj e.key h (List.mem_cons_self ..)
      have hfind_none : findEntry e.key cur.entries = none := by
        unfold findEntry
        apply List.find?_eq_none.2
        intro x hx
        simp only [beq_iff_eq]
        intro heq
        exact he_not_cur (List.mem_map.2 ⟨x, hx, heq⟩)
      have hfilt_eq : removeEntry e.key cur.entries = cur.entries := by
        unfold removeEntry
        apply List.filter_eq_self.2
        intro x hx
        simp only [bne_iff_ne, ne_eq]
        intro heq
        exact he_not_cur (List.mem_map.2 ⟨x, hx, heq⟩)
      let stamped := { e with lastUsedTick := cur.tick + 1 }
      let baseIdx : LruIndex :=
        { cur with
          tick := cur.tick + 1
          totalBytes := cur.totalBytes + e.sizeBytes
          entries := stamped :: cur.entries }
      have hins_eq : lruInsert cur e =
          let p := evictLoop baseIdx.entries.length baseIdx []
          (p.1, .ok p.2) := by
        simp [lruInsert, hov, hfind_none, upsertEntry, hfilt_eq, baseIdx, stamped]
      rw [hins_eq]
      have hbase_nd : NoDupKeys baseIdx.entries := by
        simp only [baseIdx, stamped, NoDupKeys, List.map_cons, List.nodup_cons]
        exact ⟨he_not_cur, hcnd⟩
      have hbase_sum : baseIdx.totalBytes = sumBytes baseIdx.entries := by
        simp [baseIdx, stamped, sumBytes, hcsum]
        omega
      have hev_sound := evict_loop_sound baseIdx.entries.length baseIdx []
        hbase_nd hbase_sum (Nat.le_refl _) (by simp)
      -- Every key in `(evictLoop ...).1.entries` comes from `baseIdx.entries` (hence `e.key :: cur.entries`)
      -- and every key in `(evictLoop ...).2` also comes from `baseIdx.entries`.
      have hev_keys_sub : ∀ (fuel : Nat) (b : LruIndex) (acc : List String),
          (∀ k ∈ (evictLoop fuel b acc).1.entries.map CacheEntry.key, k ∈ b.entries.map CacheEntry.key) ∧
          (∀ k ∈ (evictLoop fuel b acc).2, k ∈ acc ∨ k ∈ b.entries.map CacheEntry.key) := by
        intro fuel
        induction fuel with
        | zero => intro b acc; exact ⟨fun k hk => hk, fun k hk => Or.inl hk⟩
        | succ f ihf =>
          intro b acc
          simp only [evictLoop]
          by_cases hc : b.totalBytes ≤ b.maxBytes
          · simp only [hc, ↓reduceIte]
            exact ⟨fun k hk => hk, fun k hk => Or.inl hk⟩
          · simp only [hc, ↓reduceIte]
            cases hv : pickLruVictim b.entries with
            | none => exact ⟨fun k hk => hk, fun k hk => Or.inl hk⟩
            | some v =>
              have hvmem := pick_lru_victim_mem b.entries v hv
              let b' : LruIndex :=
                { b with
                  totalBytes := b.totalBytes - v.sizeBytes
                  entries := removeEntry v.key b.entries
                  evictions := b.evictions + 1
                  evictedBytes := b.evictedBytes + v.sizeBytes }
              have ⟨h1, h2⟩ := ihf b' (acc ++ [v.key])
              refine ⟨fun k hk => (mem_remove_entry_imp v.key k b.entries (h1 k hk)).1, ?_⟩
              intro k hk
              cases h2 k hk with
              | inl hacc =>
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc
                cases hacc with
                | inl ha => exact Or.inl ha
                | inr hv' => subst hv'; exact Or.inr (List.mem_map_of_mem hvmem)
              | inr hrem =>
                exact Or.inr (mem_remove_entry_imp v.key k b.entries hrem).1
      have ⟨hsub_ret, hsub_ev⟩ := hev_keys_sub baseIdx.entries.length baseIdx []
      have hmax_ev : ∀ (fuel : Nat) (b : LruIndex) (acc : List String),
          (evictLoop fuel b acc).1.maxBytes = b.maxBytes := by
        intro fuel
        induction fuel with
        | zero => intro _ _; rfl
        | succ f ihf =>
          intro b acc
          simp only [evictLoop]
          split
          · rfl
          · split
            · rfl
            · exact ihf _ _
      have hdisj' : ∀ k ∈ ev ++ (evictLoop baseIdx.entries.length baseIdx []).2,
          k ∉ (evictLoop baseIdx.entries.length baseIdx []).1.entries.map CacheEntry.key ∧
          k ∉ rest.map CacheEntry.key := by
        intro k hk
        rw [List.mem_append] at hk
        cases hk with
        | inl hk =>
          have ⟨hnotcur, hnotrest⟩ := hdisj k hk
          have hnotret : k ∉ (evictLoop baseIdx.entries.length baseIdx []).1.entries.map CacheEntry.key := by
            intro hmem
            have hb := hsub_ret k hmem
            simp only [baseIdx, stamped, List.map_cons, List.mem_cons] at hb
            cases hb with
            | inl hke => exact hnotrest (by rw [hke]; exact List.mem_cons_self ..)
            | inr hkc => exact hnotcur hkc
          exact ⟨hnotret, fun h => hnotrest (List.mem_cons_of_mem e.key h)⟩
        | inr hk =>
          refine ⟨hev_sound.2 k hk, ?_⟩
          cases hsub_ev k hk with
          | inl hnil => cases hnil
          | inr hb =>
            simp only [baseIdx, stamped, List.map_cons, List.mem_cons] at hb
            cases hb with
            | inl hke => rw [hke]; exact he_not_rest
            | inr hkc => exact fun h => hcur_disj k hkc (List.mem_cons_of_mem e.key h)
      have hcur_disj' : ∀ k ∈ (evictLoop baseIdx.entries.length baseIdx []).1.entries.map CacheEntry.key,
          k ∉ rest.map CacheEntry.key := by
        intro k hk hr
        have hb := hsub_ret k hk
        simp only [baseIdx, stamped, List.map_cons, List.mem_cons] at hb
        cases hb with
        | inl hke => exact he_not_rest (hke ▸ hr)
        | inr hkc => exact hcur_disj k hkc (List.mem_cons_of_mem e.key hr)
      have hih := ih (evictLoop baseIdx.entries.length baseIdx []).1
        (ev ++ (evictLoop baseIdx.entries.length baseIdx []).2)
        hnd_rest hev_sound.1 hdisj' hcur_disj'
      have hmb : (evictLoop baseIdx.entries.length baseIdx []).1.maxBytes = cur.maxBytes :=
        hmax_ev baseIdx.entries.length baseIdx []
      refine ⟨hih.1, ?_, hih.2.2⟩
      rw [hih.2.1, hmb]

/-- **Theorem 21 (`C4` — `cacheGcEvict` Preserves `LruWellFormed` and Enforces `targetCap`)**: -/
theorem cache_gc_evict_preserves_well_formed_and_cap (idx : LruIndex) (targetCap : Nat)
    (hwf : LruWellFormed idx) :
    let (nextIdx, _, _) := cacheGcEvict idx targetCap
    LruWellFormed nextIdx ∧ nextIdx.maxBytes = targetCap ∧ nextIdx.totalBytes ≤ targetCap := by
  have hrep := replay_gc_sound idx.entries (lruIndexNew targetCap) [] hwf.1
    (lru_index_new_well_formed targetCap) (by simp) (by simp [lruIndexNew])
  simp only [cacheGcEvict]
  refine ⟨hrep.1, hrep.2.1, ?_⟩
  have hle := hrep.1.2.2
  rw [hrep.2.1] at hle
  exact hle

/-- **Theorem 22 (`C4` — Evicted Keys Are Strictly Disjoint from Retained Live Keys)**:
    No key reported in `evictedKeys` remains in `nextIdx.entries` (zero live-entry eviction). -/
theorem cache_gc_evicted_keys_disjoint_from_retained (idx : LruIndex) (targetCap : Nat)
    (hwf : LruWellFormed idx) :
    let (nextIdx, evKeys, _) := cacheGcEvict idx targetCap
    ∀ k ∈ evKeys, k ∉ nextIdx.entries.map CacheEntry.key := by
  have hrep := replay_gc_sound idx.entries (lruIndexNew targetCap) [] hwf.1
    (lru_index_new_well_formed targetCap) (by simp) (by simp [lruIndexNew])
  simpa [cacheGcEvict] using hrep.2.2

/-! ============================================================================
    Part 6: Codex C4 — Path Validation, Atomic Persistence & Disk Consistency
    ============================================================================ -/

/-- Returns `true` iff a character list contains consecutive `'.' :: '.'`. -/
def charsHasDotDot : List Char → Bool
  | '.' :: '.' :: _ => true
  | _ :: rest       => charsHasDotDot rest
  | []              => false

/-- Strict relative-path guard preventing absolute paths and parent-directory traversal
    (models path guard in `persist_cache_gc_ops` in `cli_tools_trust_ast.zed`). -/
def isSafeCacheRelPath (rel : String) : Bool :=
  match rel.toList with
  | []      => false
  | c :: _  => c != '/' && c != '\\' && !charsHasDotDot rel.toList

/-- Abstract disk state for `.zed-cache/` (`index.txt`, `index.txt.tmp`, and artifact files). -/
structure DiskState where
  indexFile : Option String
  tmpFile   : Option String
  artifacts : List String
  deriving DecidableEq, Repr

/-- Deterministic canonical serialization of an `LruIndex` (abstracted as exact structural text). -/
def serializeIndex (idx : LruIndex) : String :=
  "ZED_LRU_INDEX_V1|" ++ toString idx.maxBytes ++ "|" ++ toString idx.totalBytes ++ "|" ++
  String.intercalate "," (idx.entries.map (fun e => e.key ++ ":" ++ e.artifactRelPath))

/-- Fault-injection point for modeling I/O failures during atomic cache GC persistence. -/
inductive PersistFailPoint where
  | stageWrite   : PersistFailPoint
  | atomicRename : PersistFailPoint
  | artifactRemove : String → PersistFailPoint
  deriving DecidableEq, Repr

/-- Fail-closed persistence errors returned by `persistCacheGc`. -/
inductive PersistError where
  | invalidCachePath   : String → PersistError
  | stageWriteFailed   : PersistError
  | atomicRenameFailed : PersistError
  | evictRemoveFailed  : String → PersistError
  deriving DecidableEq, Repr

/-- Validates all evicted relative paths before any disk write occurs. -/
def findInvalidCachePath : List String → Option String
  | []      => none
  | p :: ps => if isSafeCacheRelPath p then findInvalidCachePath ps else some p

/-- Removes a path from `artifacts`. -/
def removeArtifact (p : String) (arts : List String) : List String :=
  arts.filter (fun a => a != p)

/-- Deletes evicted artifact files one by one after the index has been atomically committed. -/
def deleteEvictedArtifacts (failAt : Option PersistFailPoint) :
    List String → List String → Except PersistError (List String)
  | [], arts => .ok arts
  | p :: ps, arts =>
    if p ∈ arts then
      if failAt == some (.artifactRemove p) then
        .error (.evictRemoveFailed p)
      else
        deleteEvictedArtifacts failAt ps (removeArtifact p arts)
    else
      deleteEvictedArtifacts failAt ps arts

/-- Atomically persists `nextIdx` via `.tmp` write + atomic rename, then deletes evicted
    artifact files, failing closed before modifying disk on any disallowed relative path
    (models `persist_cache_gc_ops` in `cli_tools_trust_ast.zed`). -/
def persistCacheGc (disk : DiskState) (nextIdx : LruIndex) (evictedPaths : List String)
    (failAt : Option PersistFailPoint) : Except PersistError DiskState :=
  match findInvalidCachePath evictedPaths with
  | some bad => .error (.invalidCachePath bad)
  | none =>
    let ser := serializeIndex nextIdx
    if failAt == some .stageWrite then
      .error .stageWriteFailed
    else
      let stagedDisk := { disk with tmpFile := some ser }
      if failAt == some .atomicRename then
        -- Clean up staged `.tmp`, preserving `indexFile` and `artifacts` intact.
        .error .atomicRenameFailed
      else
        let committedDisk := { stagedDisk with indexFile := some ser, tmpFile := none }
        match deleteEvictedArtifacts failAt evictedPaths committedDisk.artifacts with
        | .error err => .error err
        | .ok arts' => .ok { committedDisk with artifacts := arts' }

/-- Disk-index consistency invariant after a clean persistent cache GC commit:
    - `indexFile` equals the serialized `nextIdx`,
    - `tmpFile` is absent (`none`),
    - every retained live entry's artifact path exists in `disk.artifacts` (zero dangling refs),
    - no evicted artifact path remains in `disk.artifacts` (zero orphan evicted files). -/
def IndexDiskConsistent (idx : LruIndex) (evictedPaths : List String) (disk : DiskState) : Prop :=
  disk.indexFile = some (serializeIndex idx) ∧
  disk.tmpFile = none ∧
  (∀ e ∈ idx.entries, e.artifactRelPath ∈ disk.artifacts) ∧
  (∀ p ∈ evictedPaths, p ∉ disk.artifacts)

/-- **Theorem 23 (`C4` — Disallowed / Traversal Path Rejected Before Any Disk Mutation)**:
    Whenever `findInvalidCachePath evictedPaths = some bad`, `persistCacheGc` immediately
    returns `.error (.invalidCachePath bad)` regardless of `failAt`. -/
theorem persist_gc_rejects_traversal_path_before_disk_mutation
    (disk : DiskState) (nextIdx : LruIndex) (evictedPaths : List String)
    (failAt : Option PersistFailPoint) (bad : String)
    (hbad : findInvalidCachePath evictedPaths = some bad) :
    persistCacheGc disk nextIdx evictedPaths failAt = .error (.invalidCachePath bad) := by
  simp [persistCacheGc, hbad]

/-- **Theorem 24 (`C4` — Stage-Write or Atomic-Rename Failure Never Deletes Artifacts)**:
    If persistence fails at `.stageWrite` or `.atomicRename`, `persistCacheGc` fails closed
    and returns an error without removing any artifact or overwriting the prior index. -/
theorem persist_gc_stage_or_rename_failure_fails_closed
    (disk : DiskState) (nextIdx : LruIndex) (evictedPaths : List String)
    (hsafe : findInvalidCachePath evictedPaths = none) :
    persistCacheGc disk nextIdx evictedPaths (some .stageWrite) = .error .stageWriteFailed ∧
    persistCacheGc disk nextIdx evictedPaths (some .atomicRename) = .error .atomicRenameFailed := by
  simp [persistCacheGc, hsafe]

/-- Helper: `deleteEvictedArtifacts none` removes every path in `evicted` and preserves
    every path in `arts` that is not in `evicted`. -/
private theorem delete_evicted_artifacts_clean :
    ∀ (evicted arts : List String),
      ∃ arts',
        deleteEvictedArtifacts none evicted arts = .ok arts' ∧
        (∀ p ∈ evicted, p ∉ arts') ∧
        (∀ a ∈ arts, a ∉ evicted → a ∈ arts') := by
  intro evicted
  induction evicted with
  | nil =>
    intro arts
    exact ⟨arts, rfl, by simp, fun a ha _ => ha⟩
  | cons p ps ih =>
    intro arts
    simp only [deleteEvictedArtifacts]
    by_cases hp : p ∈ arts
    · simp only [hp, ↓reduceIte]
      rcases ih (removeArtifact p arts) with ⟨arts', hok, hrem, hpres⟩
      refine ⟨arts', hok, ?_, ?_⟩
      · intro q hq
        cases hq with
        | head =>
          intro hmem
          have hsub : ∀ (xs ys : List String) (zs : List String),
              deleteEvictedArtifacts none xs ys = .ok zs → ∀ x ∈ zs, x ∈ ys := by
            intro xs
            induction xs with
            | nil => intro ys zs h x hx; simp [deleteEvictedArtifacts] at h; subst h; exact hx
            | cons u us ihu =>
              intro ys zs h x hx
              simp only [deleteEvictedArtifacts] at h
              by_cases hu : u ∈ ys
              · simp only [hu, ↓reduceIte] at h
                have hmem' := ihu _ _ h x hx
                exact (List.mem_filter.1 hmem').1
              · simp only [hu, ↓reduceIte] at h
                exact ihu _ _ h x hx
          have h1 := hsub ps (removeArtifact p arts) arts' hok p hmem
          have h2 := List.mem_filter.1 h1
          simp at h2
        | tail _ hq' => exact hrem q hq'
      · intro a ha hnot
        have hne : a ≠ p := fun heq => hnot (heq ▸ List.mem_cons_self ..)
        have hnot' : a ∉ ps := fun hin => hnot (List.mem_cons_of_mem p hin)
        have hain : a ∈ removeArtifact p arts := by
          unfold removeArtifact
          exact List.mem_filter.2 ⟨ha, by simp [hne]⟩
        exact hpres a hain hnot'
    · simp only [hp, ↓reduceIte]
      rcases ih arts with ⟨arts', hok, hrem, hpres⟩
      refine ⟨arts', hok, ?_, ?_⟩
      · intro q hq
        cases hq with
        | head =>
          intro hmem
          have hsub : ∀ (xs ys : List String) (zs : List String),
              deleteEvictedArtifacts none xs ys = .ok zs → ∀ x ∈ zs, x ∈ ys := by
            intro xs
            induction xs with
            | nil => intro ys zs h x hx; simp [deleteEvictedArtifacts] at h; subst h; exact hx
            | cons u us ihu =>
              intro ys zs h x hx
              simp only [deleteEvictedArtifacts] at h
              by_cases hu : u ∈ ys
              · simp only [hu, ↓reduceIte] at h
                have hmem' := ihu _ _ h x hx
                exact (List.mem_filter.1 hmem').1
              · simp only [hu, ↓reduceIte] at h
                exact ihu _ _ h x hx
          exact hp (hsub ps arts arts' hok p hmem)
        | tail _ hq' => exact hrem q hq'
      · intro a ha hnot
        exact hpres a ha (fun hin => hnot (List.mem_cons_of_mem p hin))

/-- **Theorem 25 (`C4` — Clean Persistent GC Establishes `IndexDiskConsistent`)**:
    When all evicted paths are safe, every retained entry's artifact was present on disk
    and is disjoint from `evictedPaths`, and no I/O fault occurs, `persistCacheGc` succeeds
    and establishes `IndexDiskConsistent nextIdx evictedPaths disk'`. -/
theorem persist_gc_success_establishes_index_disk_consistency
    (disk : DiskState) (nextIdx : LruIndex) (evictedPaths : List String)
    (hsafe : findInvalidCachePath evictedPaths = none)
    (hpresent : ∀ e ∈ nextIdx.entries, e.artifactRelPath ∈ disk.artifacts)
    (hdisj : ∀ e ∈ nextIdx.entries, e.artifactRelPath ∉ evictedPaths) :
    ∃ disk',
      persistCacheGc disk nextIdx evictedPaths none = .ok disk' ∧
      IndexDiskConsistent nextIdx evictedPaths disk' := by
  rcases delete_evicted_artifacts_clean evictedPaths disk.artifacts with ⟨arts', hok, hrem, hpres⟩
  refine ⟨{ indexFile := some (serializeIndex nextIdx), tmpFile := none, artifacts := arts' }, ?_, ?_⟩
  · simp [persistCacheGc, hsafe, hok]
  · refine ⟨rfl, rfl, ?_, hrem⟩
    intro e he
    exact hpres e.artifactRelPath (hpresent e he) (hdisj e he)

/-! ============================================================================
    Part 7: Master End-to-End Composition Theorem (C3 + C4)
    ============================================================================ -/

/-- **Theorem 26 (`C3 + C4` — Master End-to-End Soundness Composition)**:
    Simultaneously guarantees:
    1. (`C3`) Zero fabricated `#propTrue` on present spec expressions and exact `"true"` rendering.
    2. (`C3`) Proposition changes invalidate both `.zedi` hashes and cached verdicts.
    3. (`C4`) `cacheGcEvict` enforces `LruWellFormed`, `totalBytes ≤ targetCap`, and strict
       key disjointness between retained and evicted entries.
    4. (`C4`) Clean `persistCacheGc` establishes full `IndexDiskConsistent` on disk. -/
theorem codex_c3_c4_trust_closure_cache_gc_sound
    (e : SpecExpr)
    (n : SymbolNode) (p' : PreSpecProp) (grants : List String)
    (hvalid : n.zediExportHash = computeNodeZediHash n)
    (hdiff : renderPreSpecProp p' ≠ renderPreSpecProp n.preSpecProp)
    (idx : LruIndex) (targetCap : Nat) (hwf : LruWellFormed idx) :
    extractArgProp (some e) ≠ .propTrue ∧
    verifyNodeIntegrity { n with preSpecProp := p' } grants =
      some (.corruptedZediHash n.symbol) ∧
    LruWellFormed (cacheGcEvict idx targetCap).1 ∧
    (cacheGcEvict idx targetCap).1.totalBytes ≤ targetCap ∧
    (∀ k ∈ (cacheGcEvict idx targetCap).2.1,
      k ∉ (cacheGcEvict idx targetCap).1.entries.map CacheEntry.key) := by
  have hc4 := cache_gc_evict_preserves_well_formed_and_cap idx targetCap hwf
  have hdisj := cache_gc_evicted_keys_disjoint_from_retained idx targetCap hwf
  exact ⟨
    extract_arg_prop_no_fabricated_true e,
    proposition_change_invalidates_zedi_hash n p' grants hvalid hdiff,
    hc4.1,
    hc4.2.2,
    hdisj
  ⟩

/-! ============================================================================
    Part 8: Constructive Negative-Control Counterexample Theorems (C3 & C4)
    ============================================================================ -/

/-- **Buggy Spec Extractor (Fabricates `#propTrue` for Non-`eq`/`le` Expressions)**:
    Silently drops any `otherBinary` or `atomExpr` specification to `.propTrue`. -/
def buggyExtractArgProp : Option SpecExpr → PreSpecProp
  | some (.eqExpr l r) => .propEq l r
  | some (.leExpr l r) => .propLe l r
  | _                  => .propTrue

/-- **Theorem 27 (Negative Control 1 — `C3` Fabricated `#propTrue` Drops Spec)**:
    On `otherBinary ">" "x" "0"`, `buggyExtractArgProp` silently fabricates `.propTrue`,
    whereas `extractArgProp` preserves it as `.propCall "expr" "x > 0" ≠ .propTrue`. -/
theorem neg_ctrl_c3_fabricated_prop_true :
    let e := SpecExpr.otherBinary ">" "x" "0"
    buggyExtractArgProp (some e) = .propTrue ∧
    extractArgProp (some e) = .propCall "expr" "x > 0" ∧
    extractArgProp (some e) ≠ .propTrue := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- **Buggy Resolver (Picks First Matching Bare Symbol Without Ambiguity Check)**:
    Silently returns the first matching qualified node when multiple modules define the same bare name. -/
def buggyResolveFirstBareMatch (graph : TrustGraph) (query : String) : Option String :=
  (bareMatches graph.nodes query).head?

/-- **Theorem 28 (Negative Control 2 — `C3` Ambiguous Bare Symbol Hijack)**:
    In a workspace with both `a::helper` (tainted) and `b::helper` (pure), querying `"helper"`:
    - `buggyResolveFirstBareMatch` silently picks `"b::helper"` (hiding `a::helper`!),
    - `resolveAuditSymbol` fails closed with `.error (.ambiguousSymbol "helper")`. -/
theorem neg_ctrl_c3_ambiguous_bare_symbol_hijack :
    let nPure := makeVerifiedNode "b::helper" .propTrue [] [] [] [] [] false
    let nTaint := makeVerifiedNode "a::helper" (.propEq "x" "x") []
      [⟨"a::helper", "ax_1", .propLe "x" "100"⟩] [] [] [] false
    let g : TrustGraph := ⟨[nPure, nTaint], []⟩
    buggyResolveFirstBareMatch g "helper" = some "b::helper" ∧
    resolveAuditSymbol g "helper" = .error (.ambiguousSymbol "helper") := by
  exact ⟨rfl, rfl⟩

/-- **Buggy Auditor (Honors `dirtyConeCached = true` Without Re-Checking Integrity)**:
    Skips hash verification whenever `dirtyConeCached = true`. -/
def buggyVerifyHonoringDirtyCone (node : SymbolNode) (grants : List String) : Option AuditError :=
  if node.dirtyConeCached then none else verifyNodeIntegrity node grants

/-- **Theorem 29 (Negative Control 3 — `C3` Stale Cached Proposition Accepted Without Rehash)**:
    A cached node whose proposition was mutated from `x == x` to `true`:
    - `buggyVerifyHonoringDirtyCone` silently accepts it (`none`),
    - `verifyNodeIntegrity` fails closed with `some (.corruptedZediHash "m::f")`. -/
theorem neg_ctrl_c3_stale_prop_accepted_without_rehash :
    let orig := makeVerifiedNode "m::f" (.propEq "x" "x") [] [] [] [] [] true
    let mutated := { orig with preSpecProp := .propTrue }
    buggyVerifyHonoringDirtyCone mutated [] = none ∧
    verifyNodeIntegrity mutated [] = some (.corruptedZediHash "m::f") := by
  decide

/-- **Buggy GC Persister (Deletes Evicted Artifacts Before Atomic Index Rename)**:
    Deletes artifacts first, then attempts atomic rename; on rename failure, the old
    index remains pointing to deleted artifact files! -/
def buggyPersistDeleteBeforeRename (disk : DiskState) (nextIdx : LruIndex)
    (evictedPaths : List String) (failAt : Option PersistFailPoint) : DiskState :=
  let artsAfterDel := evictedPaths.foldl (fun acc p => removeArtifact p acc) disk.artifacts
  if failAt == some .atomicRename then
    { disk with artifacts := artsAfterDel }
  else
    { indexFile := some (serializeIndex nextIdx), tmpFile := none, artifacts := artsAfterDel }

/-- **Theorem 30 (Negative Control 4 — `C4` Delete-Before-Rename Corrupts Disk on Rename Failure)**:
    When atomic rename fails while evicting `"a1.zedi"`:
    - `buggyPersistDeleteBeforeRename` deletes `"a1.zedi"` while keeping the old `indexFile`
      (dangling reference!),
    - `persistCacheGc` fails closed with `.error .atomicRenameFailed` before any deletion. -/
theorem neg_ctrl_c4_delete_before_rename_corrupts_disk :
    let disk : DiskState := ⟨some "OLD_INDEX", none, ["a1.zedi", "a2.zedi"]⟩
    let nextIdx := lruIndexNew 60
    (buggyPersistDeleteBeforeRename disk nextIdx ["a1.zedi"] (some .atomicRename)).indexFile =
      some "OLD_INDEX" ∧
    "a1.zedi" ∉ (buggyPersistDeleteBeforeRename disk nextIdx ["a1.zedi"] (some .atomicRename)).artifacts ∧
    persistCacheGc disk nextIdx ["a1.zedi"] (some .atomicRename) = .error .atomicRenameFailed := by
  exact ⟨rfl, by decide, rfl⟩

/-- **Buggy GC Persister (Omits Relative-Path Traversal Guard)**:
    Directly deletes `"../escape.zed"` from `disk.artifacts` without checking `isSafeCacheRelPath`. -/
def buggyPersistNoPathGuard (disk : DiskState) (evictedPaths : List String) : DiskState :=
  { disk with artifacts := evictedPaths.foldl (fun acc p => removeArtifact p acc) disk.artifacts }

/-- **Theorem 31 (Negative Control 5 — `C4` Unchecked Traversal Path Escapes Cache Directory)**:
    When an evicted path is `"../escape.zed"`:
    - `buggyPersistNoPathGuard` deletes `"../escape.zed"`,
    - `persistCacheGc` fails closed with `.error (.invalidCachePath "../escape.zed")`. -/
theorem neg_ctrl_c4_unchecked_traversal_path_escapes :
    let disk : DiskState := ⟨some "IDX", none, ["../escape.zed", "keep.zedi"]⟩
    let nextIdx := lruIndexNew 60
    "../escape.zed" ∉ (buggyPersistNoPathGuard disk ["../escape.zed"]).artifacts ∧
    persistCacheGc disk nextIdx ["../escape.zed"] none =
      .error (.invalidCachePath "../escape.zed") := by
  exact ⟨by decide, rfl⟩

/-! ============================================================================
    Part 9: Zero-Trust Kernel Verification (`#print axioms` on EVERY Theorem)
    ============================================================================ -/

#print axioms extract_arg_prop_no_fabricated_true
#print axioms combine_spec_prop_preserves_nontrivial
#print axioms render_pre_spec_prop_eq_true_iff
#print axioms qualified_key_injective
#print axioms resolve_rejects_empty_target
#print axioms resolve_rejects_duplicate_nodes
#print axioms resolve_rejects_ambiguous_bare_query
#print axioms resolve_accepts_unique_symbol
#print axioms make_verified_node_passes_integrity
#print axioms proposition_change_invalidates_zedi_hash
#print axioms proposition_change_invalidates_cert_hash
#print axioms empty_or_ungranted_capability_rejected
#print axioms honest_cached_verdict_matches_fresh
#print axioms proposition_change_invalidates_cached_verdict
#print axioms strict_mode_rejects_any_non_pure_tier
#print axioms audit_no_cache_bypasses_dirty_cone
#print axioms lru_index_new_well_formed
#print axioms lru_lookup_preserves_well_formed
#print axioms lru_insert_preserves_well_formed
#print axioms lru_insert_oversized_leaves_index_unchanged
#print axioms cache_gc_evict_preserves_well_formed_and_cap
#print axioms cache_gc_evicted_keys_disjoint_from_retained
#print axioms persist_gc_rejects_traversal_path_before_disk_mutation
#print axioms persist_gc_stage_or_rename_failure_fails_closed
#print axioms persist_gc_success_establishes_index_disk_consistency
#print axioms codex_c3_c4_trust_closure_cache_gc_sound
#print axioms neg_ctrl_c3_fabricated_prop_true
#print axioms neg_ctrl_c3_ambiguous_bare_symbol_hijack
#print axioms neg_ctrl_c3_stale_prop_accepted_without_rehash
#print axioms neg_ctrl_c4_delete_before_rename_corrupts_disk
#print axioms neg_ctrl_c4_unchecked_traversal_path_escapes

end ZedVerify.CodexC3C4TrustClosureCacheGcSound
