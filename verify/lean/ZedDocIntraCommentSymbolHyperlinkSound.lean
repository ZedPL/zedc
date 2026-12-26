/-
  Wave 68 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ZedDocIntraCommentSymbolHyperlinkSound.lean
  Zed Doc Intra-Comment `[symbol]` / `[param]` Hyperlink Soundness & Determinism:
  Proves lexical-scope resolution soundness and link-determinism for `[symbol]`
  and `[param]` intra-doc hyperlinks across LSP F12 goto-definition, LSP hover
  tooltips, and HTML documentation site emission:
    1. Lexical-scope resolution soundness (`resolveLexical_sound`)
    2. Strict lexical precedence & `//!` module-doc / `[Mod.sym]` param isolation
    3. Declaration-order invariance (`resolveLexical_perm_invariant`) and
       disjoint-span cursor uniqueness (`findLinkAt_unique`)
    4. Exact cross-channel parity across LSP F12, LSP hover, and HTML emission
    5. Code-span immunity, unsafe-scheme fail-closed rejection, and `--deny-warnings`
    6. Executable positive witness + 4 negative/determinism controls (`by decide`)
  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/ZedDocIntraCommentSymbolHyperlinkSound.lean
-/

namespace ZedVerify.ZedDocIntraCommentSymbolHyperlinkSound

/-! ## Section 1: Core Data Model — Paths, Spans, Scopes, and Doc Tokens -/
abbrev Ident   := Nat
abbrev FileId  := Nat
abbrev ByteOff := Nat
abbrev ItemId  := Nat
abbrev Anchor  := Nat
abbrev SigHash := Nat
/-- Byte-accurate half-open span `[startPos, endPos)` in a UTF-8 source buffer. -/
structure Span where
  startPos : ByteOff
  endPos   : ByteOff
  deriving DecidableEq, Repr
def Span.contains (s : Span) (pos : ByteOff) : Bool := decide (s.startPos ≤ pos ∧ pos < s.endPos)
def Span.disjoint (a b : Span) : Prop := a.endPos ≤ b.startPos ∨ b.endPos ≤ a.startPos
/-- Unqualified `[sym]`/`[param]` or module-qualified `[Mod.sym]` reference path. -/
inductive SymPath where
  | unqualified (name : Ident)
  | qualified   (modId : Ident) (name : Ident)
  deriving DecidableEq, Repr
inductive DocCommentKind where | itemDoc | moduleDoc deriving DecidableEq, Repr
inductive SymKind where | param | fnDecl | structDecl | enumDecl | modDecl deriving DecidableEq, Repr
inductive ScopeLayer where | paramScope | localModScope | importScope deriving DecidableEq, Repr
/-- Canonical symbol definition shared by LSP (`DocSymDef`) and HTML doc-site index. -/
structure SymDef where
  path      : SymPath
  kind      : SymKind
  ownerItem : ItemId
  fileId    : FileId
  defSpan   : Span
  anchorId  : Anchor
  sigHash   : SigHash
  deriving DecidableEq, Repr
/-- Three-tier lexical scope environment for resolving intra-doc hyperlinks. -/
structure LexicalEnv where
  itemOwner   : ItemId
  itemParams  : List SymDef
  localModule : List SymDef
  imports     : List SymDef
  deriving DecidableEq, Repr
/-- Parsed token in a Zed doc comment (`///` or `//!`). -/
inductive DocToken where
  | plainText      (len : Nat)
  | inlineCode     (raw : SymPath)
  | fencedCode     (raw : SymPath)
  | explicitMdLink (label : Nat) (safeScheme : Bool)
  | intraLink      (span : Span) (target : SymPath)
  deriving DecidableEq, Repr

/-! ## Section 2: Unified Lexical-Scope Resolver, LSP Channels, and HTML Emitter -/
def lookupByPath : List SymDef → SymPath → Option SymDef
  | [], _      => none
  | d :: ds, p => if d.path == p then some d else lookupByPath ds p
def SymPath.isUnqualified : SymPath → Bool
  | .unqualified _ => true
  | .qualified _ _ => false
/-- Module-level and import-level lookup (`localModule` shadows `imports`). -/
def resolveModOrImport (env : LexicalEnv) (p : SymPath) : Option (ScopeLayer × SymDef) :=
  match lookupByPath env.localModule p with
  | some d => some (.localModScope, d)
  | none   => match lookupByPath env.imports p with
    | some d => some (.importScope, d)
    | none   => none
/-- Unified lexical-scope resolver shared by LSP F12/hover and HTML doc emission.
    Precedence: (1) `itemParams` (ONLY for `///` `itemDoc` + unqualified paths),
    (2) `localModule`, (3) `imports`. -/
def resolveLexical (ck : DocCommentKind) (env : LexicalEnv) (p : SymPath) :
    Option (ScopeLayer × SymDef) :=
  match ck, p with
  | .itemDoc, .unqualified _ => match lookupByPath env.itemParams p with
    | some d => some (.paramScope, d)
    | none   => resolveModOrImport env p
  | _, _ => resolveModOrImport env p
def findLinkAt : List DocToken → ByteOff → Option (Span × SymPath)
  | [], _ => none
  | .intraLink sp p :: rest, pos => if sp.contains pos then some (sp, p) else findLinkAt rest pos
  | _ :: rest, pos => findLinkAt rest pos
structure LspGotoTarget where
  fileId : FileId
  span   : Span
  layer  : ScopeLayer
  deriving DecidableEq, Repr
structure LspHoverCard where
  symPath : SymPath
  kind    : SymKind
  sigHash : SigHash
  layer   : ScopeLayer
  deriving DecidableEq, Repr
def lspGotoAt (ck : DocCommentKind) (env : LexicalEnv) (toks : List DocToken)
    (pos : ByteOff) : Option LspGotoTarget :=
  match findLinkAt toks pos with
  | none        => none
  | some (_, p) => match resolveLexical ck env p with
    | none            => none
    | some (layer, d) => some { fileId := d.fileId, span := d.defSpan, layer := layer }
def lspHoverAt (ck : DocCommentKind) (env : LexicalEnv) (toks : List DocToken)
    (pos : ByteOff) : Option LspHoverCard :=
  match findLinkAt toks pos with
  | none        => none
  | some (_, p) => match resolveLexical ck env p with
    | none            => none
    | some (layer, d) => some { symPath := d.path, kind := d.kind, sigHash := d.sigHash, layer := layer }
inductive HtmlNode where
  | escapedText
  | codeLiteral
  | externalAnchor (label : Nat)
  | unsafeDiag     (label : Nat)
  | paramAnchor    (ownerItem : ItemId) (anchorId : Anchor) (sigHash : SigHash)
  | symAnchor      (fileId : FileId) (anchorId : Anchor) (sigHash : SigHash)
  | brokenLinkDiag (span : Span) (target : SymPath)
  deriving DecidableEq, Repr
def emitHtmlToken (ck : DocCommentKind) (env : LexicalEnv) : DocToken → HtmlNode
  | .plainText _         => .escapedText
  | .inlineCode _        => .codeLiteral
  | .fencedCode _        => .codeLiteral
  | .explicitMdLink l ok => if ok then .externalAnchor l else .unsafeDiag l
  | .intraLink sp p      => match resolveLexical ck env p with
    | some (.paramScope, d) => .paramAnchor d.ownerItem d.anchorId d.sigHash
    | some (_, d)           => .symAnchor d.fileId d.anchorId d.sigHash
    | none                  => .brokenLinkDiag sp p
def emitHtmlDoc (ck : DocCommentKind) (env : LexicalEnv) (toks : List DocToken) : List HtmlNode :=
  toks.map (emitHtmlToken ck env)
def HtmlNode.isDiagnostic : HtmlNode → Bool
  | .brokenLinkDiag _ _ => true
  | .unsafeDiag _       => true
  | _                   => false
def hasBrokenLinks (nodes : List HtmlNode) : Bool := nodes.any HtmlNode.isDiagnostic
def cliExitCode (denyWarnings : Bool) (nodes : List HtmlNode) : Nat :=
  if denyWarnings && hasBrokenLinks nodes then 1 else 0

/-! ## Section 3: Well-Formedness Predicates (Unique Paths & Disjoint Link Spans) -/
def NoDupPaths : List SymDef → Prop
  | []      => True
  | d :: ds => (∀ d' ∈ ds, d'.path ≠ d.path) ∧ NoDupPaths ds
structure EnvWF (env : LexicalEnv) : Prop where
  paramsNoDup    : NoDupPaths env.itemParams
  localNoDup     : NoDupPaths env.localModule
  importsNoDup   : NoDupPaths env.imports
  paramsValid    : ∀ d ∈ env.itemParams,
    d.kind = .param ∧ d.ownerItem = env.itemOwner ∧ d.path.isUnqualified = true
  localNonParam  : ∀ d ∈ env.localModule, d.kind ≠ .param
  importNonParam : ∀ d ∈ env.imports, d.kind ≠ .param
def SameDefSet (xs ys : List SymDef) : Prop := ∀ d, d ∈ xs ↔ d ∈ ys
structure SameEnvLayers (e1 e2 : LexicalEnv) : Prop where
  sameOwner   : e1.itemOwner = e2.itemOwner
  sameParams  : SameDefSet e1.itemParams e2.itemParams
  sameLocal   : SameDefSet e1.localModule e2.localModule
  sameImports : SameDefSet e1.imports e2.imports
def SpanDisjointFromAll (sp : Span) : List DocToken → Prop
  | []                       => True
  | .intraLink sp' _ :: rest => sp.disjoint sp' ∧ SpanDisjointFromAll sp rest
  | _ :: rest                => SpanDisjointFromAll sp rest
def DisjointLinkSpans : List DocToken → Prop
  | []                      => True
  | .intraLink sp _ :: rest => SpanDisjointFromAll sp rest ∧ DisjointLinkSpans rest
  | _ :: rest               => DisjointLinkSpans rest

/-! ## Section 4: Lexical-Scope Resolution Soundness & Precedence Theorems -/
theorem lookupByPath_sound {defs : List SymDef} {p : SymPath} {d : SymDef}
    (h : lookupByPath defs p = some d) : d ∈ defs ∧ d.path = p := by
  induction defs with
  | nil => simp [lookupByPath] at h
  | cons hd tl ih =>
    simp only [lookupByPath] at h
    cases hEq : (hd.path == p) with
    | true => simp [hEq] at h; subst h; exact ⟨List.Mem.head _, eq_of_beq hEq⟩
    | false => simp [hEq] at h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.Mem.tail _ hm, hp⟩
theorem lookupByPath_none_iff {defs : List SymDef} {p : SymPath} :
    lookupByPath defs p = none ↔ ∀ d ∈ defs, d.path ≠ p := by
  induction defs with
  | nil => simp [lookupByPath]
  | cons hd tl ih =>
    simp only [lookupByPath]
    cases hEq : (hd.path == p) with
    | true =>
      have hp : hd.path = p := eq_of_beq hEq
      simp only [↓reduceIte]
      exact ⟨(fun h => nomatch h), (fun hAll => absurd hp (hAll hd (List.Mem.head _)))⟩
    | false =>
      have hne : hd.path ≠ p := fun h => by subst h; simp at hEq
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      refine ⟨fun hAll d hMem => ?_, fun hAll d hTl => hAll d (List.Mem.tail _ hTl)⟩
      cases hMem with | head => exact hne | tail _ hTl => exact hAll d hTl
theorem lookupByPath_unique_mem {defs : List SymDef} {p : SymPath} {d : SymDef}
    (hnd : NoDupPaths defs) (hMem : d ∈ defs) (hPath : d.path = p) :
    lookupByPath defs p = some d := by
  induction defs with
  | nil => cases hMem
  | cons hd tl ih =>
    obtain ⟨hNotIn, hTlNd⟩ := hnd
    simp only [lookupByPath]
    cases hMem with
    | head => simp [beq_iff_eq.mpr hPath]
    | tail _ hTl =>
      have hne : hd.path ≠ p := fun hEq => hNotIn d hTl (hPath.trans hEq.symm)
      simp [beq_false_of_ne hne, ih hTlNd hTl]
theorem resolveModOrImport_sound {env : LexicalEnv} {p : SymPath}
    {layer : ScopeLayer} {d : SymDef} (h : resolveModOrImport env p = some (layer, d)) :
    d.path = p ∧ layer ≠ .paramScope ∧
    (layer = .localModScope → d ∈ env.localModule) ∧
    (layer = .importScope → d ∈ env.imports ∧ lookupByPath env.localModule p = none) := by
  unfold resolveModOrImport at h
  cases hL : lookupByPath env.localModule p with
  | some dl =>
    simp [hL] at h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨hm, hp⟩ := lookupByPath_sound hL
    exact ⟨hp, (fun h => nomatch h), (fun _ => hm), (fun h => nomatch h)⟩
  | none =>
    cases hI : lookupByPath env.imports p with
    | some di =>
      simp [hL, hI] at h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨hm, hp⟩ := lookupByPath_sound hI
      exact ⟨hp, (fun h => nomatch h), (fun h => nomatch h), (fun _ => ⟨hm, rfl⟩)⟩
    | none => simp [hL, hI] at h
/-- Main Soundness Theorem: every resolved target belongs to its reported scope
    layer, matches `p`, and obeys strict lexical precedence. -/
theorem resolveLexical_sound {ck : DocCommentKind} {env : LexicalEnv}
    {p : SymPath} {layer : ScopeLayer} {d : SymDef}
    (h : resolveLexical ck env p = some (layer, d)) :
    d.path = p ∧
    (layer = .paramScope → ck = .itemDoc ∧ p.isUnqualified = true ∧ d ∈ env.itemParams) ∧
    (layer = .localModScope → d ∈ env.localModule ∧
      (ck = .itemDoc → p.isUnqualified = true → lookupByPath env.itemParams p = none)) ∧
    (layer = .importScope → d ∈ env.imports ∧ lookupByPath env.localModule p = none ∧
      (ck = .itemDoc → p.isUnqualified = true → lookupByPath env.itemParams p = none)) := by
  unfold resolveLexical at h
  cases ck with
  | itemDoc =>
    cases p with
    | unqualified n =>
      cases hP : lookupByPath env.itemParams (.unqualified n) with
      | some dp =>
        simp [hP] at h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨hm, hp⟩ := lookupByPath_sound hP
        exact ⟨hp, (fun _ => ⟨rfl, rfl, hm⟩), (fun h => nomatch h), (fun h => nomatch h)⟩
      | none =>
        simp [hP] at h
        obtain ⟨hp, hNe, hLoc, hImp⟩ := resolveModOrImport_sound h
        exact ⟨hp, (fun hEq => absurd hEq hNe), (fun hEq => ⟨hLoc hEq, fun _ _ => rfl⟩),
               (fun hEq => ⟨(hImp hEq).1, (hImp hEq).2, fun _ _ => rfl⟩)⟩
    | qualified m n =>
      obtain ⟨hp, hNe, hLoc, hImp⟩ := resolveModOrImport_sound h
      exact ⟨hp, (fun hEq => absurd hEq hNe), (fun hEq => ⟨hLoc hEq, fun _ hU => nomatch hU⟩),
             (fun hEq => ⟨(hImp hEq).1, (hImp hEq).2, fun _ hU => nomatch hU⟩)⟩
  | moduleDoc =>
    obtain ⟨hp, hNe, hLoc, hImp⟩ := resolveModOrImport_sound h
    exact ⟨hp, (fun hEq => absurd hEq hNe), (fun hEq => ⟨hLoc hEq, fun hCk => nomatch hCk⟩),
           (fun hEq => ⟨(hImp hEq).1, (hImp hEq).2, fun hCk => nomatch hCk⟩)⟩
theorem param_shadows_local_and_import (env : LexicalEnv) (n : Ident) (d : SymDef)
    (hP : lookupByPath env.itemParams (.unqualified n) = some d) :
    resolveLexical .itemDoc env (.unqualified n) = some (.paramScope, d) := by
  simp [resolveLexical, hP]
theorem moduleDoc_never_captures_param (env : LexicalEnv) (ps' : List SymDef) (p : SymPath) :
    resolveLexical .moduleDoc { env with itemParams := ps' } p =
    resolveLexical .moduleDoc env p := by simp [resolveLexical, resolveModOrImport]
theorem qualified_path_bypasses_param (ck : DocCommentKind) (env : LexicalEnv)
    (ps' : List SymDef) (m n : Ident) :
    resolveLexical ck { env with itemParams := ps' } (.qualified m n) =
    resolveLexical ck env (.qualified m n) := by cases ck <;> simp [resolveLexical, resolveModOrImport]

/-! ## Section 5: Link-Determinism (Declaration-Order Invariance & Cursor Uniqueness) -/
theorem lookupByPath_perm_invariant {xs ys : List SymDef} {p : SymPath}
    (hys : NoDupPaths ys) (hSame : SameDefSet xs ys) : lookupByPath xs p = lookupByPath ys p := by
  cases hx : lookupByPath xs p with
  | some d =>
    obtain ⟨hMemX, hPath⟩ := lookupByPath_sound hx
    exact (lookupByPath_unique_mem hys ((hSame d).mp hMemX) hPath).symm
  | none =>
    have hNoneX := lookupByPath_none_iff.mp hx
    exact (lookupByPath_none_iff.mpr fun d hMemY => hNoneX d ((hSame d).mpr hMemY)).symm
/-- Link-Determinism Theorem: reordered well-formed scope layers produce bit-identical
    resolution results for every doc comment kind and symbol path. -/
theorem resolveLexical_perm_invariant {e1 e2 : LexicalEnv}
    (hwf2 : EnvWF e2) (hSame : SameEnvLayers e1 e2) (ck : DocCommentKind) (p : SymPath) :
    resolveLexical ck e1 p = resolveLexical ck e2 p := by
  have hP := lookupByPath_perm_invariant hwf2.paramsNoDup hSame.sameParams (p := p)
  have hL := lookupByPath_perm_invariant hwf2.localNoDup hSame.sameLocal (p := p)
  have hI := lookupByPath_perm_invariant hwf2.importsNoDup hSame.sameImports (p := p)
  cases ck <;> cases p <;> simp [resolveLexical, resolveModOrImport, hP, hL, hI]
theorem disjoint_not_both_contains {a b : Span} {pos : ByteOff}
    (hDisj : a.disjoint b) (ha : a.contains pos = true) : b.contains pos = false := by
  unfold Span.disjoint at hDisj
  simp only [Span.contains, decide_eq_true_eq, decide_eq_false_iff_not] at ha ⊢
  rcases ha with ⟨hA1, hA2⟩; intro ⟨hB1, hB2⟩
  rcases hDisj with h1 | h2
  · exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le hA2 h1) hB1
  · exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le hB2 h2) hA1
theorem spanDisjoint_mem {sp sp' : Span} {p : SymPath} {toks : List DocToken}
    (hDisj : SpanDisjointFromAll sp toks) (hMem : DocToken.intraLink sp' p ∈ toks) :
    sp.disjoint sp' := by
  induction toks with
  | nil => cases hMem
  | cons tok rest ih =>
    cases tok with
    | intraLink _ _ =>
      obtain ⟨h1, h2⟩ := hDisj
      cases hMem with | head => exact h1 | tail _ hTl => exact ih h2 hTl
    | _ => cases hMem with | tail _ h => exact ih hDisj h
/-- Cursor Uniqueness Theorem: under disjoint link spans, any cursor position inside
    an `intraLink sp p` token resolves deterministically to `(sp, p)`. -/
theorem findLinkAt_unique {toks : List DocToken} {sp : Span} {p : SymPath} {pos : ByteOff}
    (hDisj : DisjointLinkSpans toks) (hMem : DocToken.intraLink sp p ∈ toks)
    (hIn : sp.contains pos = true) : findLinkAt toks pos = some (sp, p) := by
  induction toks with
  | nil => cases hMem
  | cons tok rest ih =>
    cases tok with
    | intraLink sp' _ =>
      obtain ⟨hDisjRest, hRest⟩ := hDisj
      cases hMem with
      | head => simp [findLinkAt, hIn]
      | tail _ hTl =>
        have hSym : sp.disjoint sp' := (spanDisjoint_mem hDisjRest hTl).elim Or.inr Or.inl
        simp [findLinkAt, disjoint_not_both_contains hSym hIn, ih hRest hTl]
    | _ => cases hMem with | tail _ h => exact ih hDisj h

/-! ## Section 6: Cross-Channel Parity (LSP F12 ↔ LSP Hover ↔ HTML) & Gate Safety -/
/-- LSP F12 goto-definition and LSP hover succeed on the exact same cursor positions
    and agree on the resolved scope layer. -/
theorem lsp_goto_hover_exact_parity (ck : DocCommentKind) (env : LexicalEnv)
    (toks : List DocToken) (pos : ByteOff) :
    (lspGotoAt ck env toks pos).isSome = (lspHoverAt ck env toks pos).isSome ∧
    ∀ g h, lspGotoAt ck env toks pos = some g →
           lspHoverAt ck env toks pos = some h → g.layer = h.layer := by
  unfold lspGotoAt lspHoverAt
  cases hF : findLinkAt toks pos with
  | none => simp
  | some sp_p =>
    rcases sp_p with ⟨sp, p⟩
    cases hR : resolveLexical ck env p with
    | none => simp [hR]
    | some ld => rcases ld with ⟨layer, d⟩; simp [hR]
/-- Cross-Channel Target Agreement: for every `intraLink sp p` in `toks` and cursor
    `pos` inside `sp` (under disjoint spans), LSP F12, LSP hover, and HTML emission
    agree on the exact target symbol or jointly fail closed. -/
theorem lsp_html_target_agreement {ck : DocCommentKind} {env : LexicalEnv}
    {toks : List DocToken} {sp : Span} {p : SymPath} {pos : ByteOff}
    (hDisj : DisjointLinkSpans toks) (hMem : DocToken.intraLink sp p ∈ toks)
    (hIn : sp.contains pos = true) :
    match resolveLexical ck env p with
    | some (.paramScope, d) =>
      lspGotoAt ck env toks pos = some { fileId := d.fileId, span := d.defSpan, layer := .paramScope } ∧
      lspHoverAt ck env toks pos = some { symPath := d.path, kind := d.kind, sigHash := d.sigHash, layer := .paramScope } ∧
      emitHtmlToken ck env (.intraLink sp p) = .paramAnchor d.ownerItem d.anchorId d.sigHash
    | some (layer, d) =>
      lspGotoAt ck env toks pos = some { fileId := d.fileId, span := d.defSpan, layer := layer } ∧
      lspHoverAt ck env toks pos = some { symPath := d.path, kind := d.kind, sigHash := d.sigHash, layer := layer } ∧
      emitHtmlToken ck env (.intraLink sp p) = .symAnchor d.fileId d.anchorId d.sigHash
    | none =>
      lspGotoAt ck env toks pos = none ∧ lspHoverAt ck env toks pos = none ∧
      emitHtmlToken ck env (.intraLink sp p) = .brokenLinkDiag sp p := by
  have hHit := findLinkAt_unique hDisj hMem hIn
  cases hRes : resolveLexical ck env p with
  | none => simp [lspGotoAt, lspHoverAt, emitHtmlToken, hHit, hRes]
  | some ld => rcases ld with ⟨layer, d⟩; cases layer <;> simp [lspGotoAt, lspHoverAt, emitHtmlToken, hHit, hRes]
theorem html_emission_perm_invariant {e1 e2 : LexicalEnv}
    (hwf2 : EnvWF e2) (hSame : SameEnvLayers e1 e2)
    (ck : DocCommentKind) (toks : List DocToken) :
    emitHtmlDoc ck e1 toks = emitHtmlDoc ck e2 toks := by
  unfold emitHtmlDoc
  induction toks with
  | nil => rfl
  | cons tok rest ih =>
    simp only [List.map_cons, ih]
    cases tok with
    | intraLink sp p => simp [emitHtmlToken, resolveLexical_perm_invariant hwf2 hSame ck p]
    | _              => rfl
theorem code_spans_never_link (ck : DocCommentKind) (env : LexicalEnv) (p : SymPath) :
    emitHtmlToken ck env (.inlineCode p) = .codeLiteral ∧
    emitHtmlToken ck env (.fencedCode p) = .codeLiteral ∧
    (emitHtmlToken ck env (.inlineCode p)).isDiagnostic = false ∧
    (emitHtmlToken ck env (.fencedCode p)).isDiagnostic = false := by simp [emitHtmlToken, HtmlNode.isDiagnostic]
theorem unsafe_scheme_fail_closed (ck : DocCommentKind) (env : LexicalEnv) (lbl : Nat) :
    emitHtmlToken ck env (.explicitMdLink lbl false) = .unsafeDiag lbl ∧
    (emitHtmlToken ck env (.explicitMdLink lbl false)).isDiagnostic = true := by simp [emitHtmlToken, HtmlNode.isDiagnostic]
theorem deny_warnings_blocks_unresolved {ck : DocCommentKind} {env : LexicalEnv}
    {toks : List DocToken} {sp : Span} {p : SymPath}
    (hMem : DocToken.intraLink sp p ∈ toks) (hUnres : resolveLexical ck env p = none) :
    cliExitCode true (emitHtmlDoc ck env toks) = 1 := by
  have hNode : HtmlNode.brokenLinkDiag sp p ∈ emitHtmlDoc ck env toks :=
    List.mem_map.mpr ⟨.intraLink sp p, hMem, by simp [emitHtmlToken, hUnres]⟩
  have hAny : hasBrokenLinks (emitHtmlDoc ck env toks) = true :=
    List.any_eq_true.mpr ⟨.brokenLinkDiag sp p, hNode, rfl⟩
  simp [cliExitCode, hAny]

/-! ## Section 7: Executable Positive Witness & Fail-Closed Negative Controls -/
private def defParamX : SymDef :=
  { path := .unqualified 10, kind := .param, ownerItem := 7, fileId := 1, defSpan := ⟨20, 21⟩, anchorId := 701, sigHash := 1001 }
private def defLocalX : SymDef :=
  { path := .unqualified 10, kind := .fnDecl, ownerItem := 2, fileId := 1, defSpan := ⟨5, 6⟩, anchorId := 201, sigHash := 2002 }
private def defLocalBar : SymDef :=
  { path := .unqualified 20, kind := .structDecl, ownerItem := 3, fileId := 1, defSpan := ⟨40, 43⟩, anchorId := 301, sigHash := 3003 }
private def defImportModHelper : SymDef :=
  { path := .qualified 99 30, kind := .fnDecl, ownerItem := 8, fileId := 2, defSpan := ⟨100, 106⟩, anchorId := 801, sigHash := 4004 }
private def witnessEnvA : LexicalEnv :=
  { itemOwner := 7, itemParams := [defParamX], localModule := [defLocalX, defLocalBar], imports := [defImportModHelper] }
private def witnessEnvB : LexicalEnv :=
  { itemOwner := 7, itemParams := [defParamX], localModule := [defLocalBar, defLocalX], imports := [defImportModHelper] }
private def witnessTokensOk : List DocToken :=
  [ .plainText 4, .intraLink ⟨4, 7⟩ (.unqualified 10), .inlineCode (.unqualified 999)
  , .intraLink ⟨15, 27⟩ (.qualified 99 30), .explicitMdLink 1 true ]
theorem witness_positive_item_doc_ok :
    lspGotoAt .itemDoc witnessEnvA witnessTokensOk 5 = some { fileId := 1, span := ⟨20, 21⟩, layer := .paramScope } ∧
    lspHoverAt .itemDoc witnessEnvA witnessTokensOk 5 = some { symPath := .unqualified 10, kind := .param, sigHash := 1001, layer := .paramScope } ∧
    lspGotoAt .itemDoc witnessEnvA witnessTokensOk 18 = some { fileId := 2, span := ⟨100, 106⟩, layer := .importScope } ∧
    emitHtmlDoc .itemDoc witnessEnvA witnessTokensOk =
      [ .escapedText, .paramAnchor 7 701 1001, .codeLiteral, .symAnchor 2 801 4004, .externalAnchor 1 ] ∧
    cliExitCode true (emitHtmlDoc .itemDoc witnessEnvA witnessTokensOk) = 0 := by decide
theorem negative_control_module_doc_bypasses_param :
    lspGotoAt .moduleDoc witnessEnvA witnessTokensOk 5 = some { fileId := 1, span := ⟨5, 6⟩, layer := .localModScope } ∧
    emitHtmlToken .moduleDoc witnessEnvA (.intraLink ⟨4, 7⟩ (.unqualified 10)) = .symAnchor 1 201 2002 := by decide
theorem negative_control_unresolved_symbol_fail_closed :
    let toks := [DocToken.intraLink ⟨0, 9⟩ (.unqualified 777)]
    lspGotoAt .itemDoc witnessEnvA toks 3 = none ∧ lspHoverAt .itemDoc witnessEnvA toks 3 = none ∧
    emitHtmlDoc .itemDoc witnessEnvA toks = [.brokenLinkDiag ⟨0, 9⟩ (.unqualified 777)] ∧
    cliExitCode true (emitHtmlDoc .itemDoc witnessEnvA toks) = 1 := by decide
theorem negative_control_unsafe_scheme_fail_closed :
    let toks := [DocToken.explicitMdLink 42 false]
    emitHtmlDoc .itemDoc witnessEnvA toks = [.unsafeDiag 42] ∧
    cliExitCode true (emitHtmlDoc .itemDoc witnessEnvA toks) = 1 := by decide
theorem control_reordered_scope_identical :
    emitHtmlDoc .itemDoc witnessEnvA witnessTokensOk = emitHtmlDoc .itemDoc witnessEnvB witnessTokensOk ∧
    lspGotoAt .moduleDoc witnessEnvA witnessTokensOk 5 = lspGotoAt .moduleDoc witnessEnvB witnessTokensOk 5 := by decide

end ZedVerify.ZedDocIntraCommentSymbolHyperlinkSound
