/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex F3/F4/F5/F6 Elaboration Tolerance, Honest Telemetry Separation,
  UTF-8 + Escape Round-Trip Preservation, and Integer `div` vs Fractional `/` with `#divByZero`
  (`zed/selfhost/zedc_full/pipeline_bridge.zed`,
   `zed/selfhost/zedc_full/full_pipeline.zed`,
   `zed/selfhost/zedc_full/query_pattern_norm.zed`,
   `zed/selfhost/zedc_full/ws_eval_val.zed`,
   `zed/selfhost/zedc_full/ws_eval_ops.zed`,
   `zed/selfhost/check/ops.zed`,
   `zed/selfhost/check/obligations/surface_wf.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexF3F4F5F6ElabUtf8DivSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Codex F3 — Per-Expression Span-Scoped Elaboration Tolerance (Zero File-Wide Masking)**:
       - `collectGenSpans` extracts ONLY exact `(fileId, startByte, endByte)` spans of
         `#loop` / `#for` AST expressions.
       - `finishCheckedElab` tolerates `#unsupportedExpr(kind, sp)` as a warning iff
         `kind == "expression"` AND `sp ∈ genSpans`.
       - Every wrong-kind `#unsupportedExpr`, every unrelated-span `#unsupportedExpr`, and every
         other `ElabError` (`.invalidLiteral`, `.unresolvedBinding`, `.ambientStdioCapability`,
         `.untypecheckedInput`, `.zirError`) ALWAYS fails closed with `.hardError`.
       - `countCheckedErrors` suppresses ONLY `E_UNKNOWN_FIELD` diagnostics anchored on verified
         generation-loop field projection spans (`lfSpans`); every genuine error strictly
         increments the error count.
    2. **Codex F4 — Honest Telemetry Separation & Real Teardown / Identity Binding**:
       - Interpreter execution (`evalInterpHonest`) and native ZIR execution
         (`evalNativeWithTeardown`) produce strictly separated `TelemetryRecord` states:
         interpreter runs never fabricate `verifiedZir = true`, synthetic ZIR node counts,
         or hardcoded `liveObjectsAfter = some 0`.
       - Native ZIR teardown enforces `liveAfter == 0`, rejecting any leak (`liveAfter > 0`)
         fail-closed with `"Perceus heap leak detected"`.
       - Module-bound evaluation identities `(entryMod, engine, result)` strictly separate
         distinct modules returning the same integer as well as distinct execution engines.
    3. **Codex F5 — Intact Multi-Byte UTF-8 + Escape Round-Trip & String/Comment-Safe Normalization**:
       - Exact RFC 3629 UTF-8 scalar encoder and strict decoder (rejecting overlong sequences,
         surrogates `0xD800..0xDFFF`, invalid continuation bytes, and values `> 0x10FFFF`)
         proved to satisfy universal scalar and stream round-trip preservation for ALL valid
         Unicode scalar values (1-, 2-, 3-, and 4-byte encodings).
       - String literal escape encoder/decoder proved to satisfy universal round-trip
         preservation, leave multi-byte UTF-8 scalars intact, and preserve backslashes on
         unrecognized escape sequences (e.g., `\d`, `\s`, `\w`, `\/`, `\é`).
       - Lexically-scoped AST match pattern normalizer proved to rewrite `$name:kind` to
         `${name:kind}` ONLY in code regions, leaving quoted strings, line comments, and
         nested block comments verbatim, and satisfying idempotence.
    4. **Codex F6 — Exact Distinction Between Integer `div` and Fractional `/` with `#divByZero`**:
       - Static typing (`synthDivOp`) and runtime evaluation (`evalDivOp`) strictly separate
         integer Euclidean `div`/`mod` from exact fractional `/` over rationals (`RatVal`).
       - `/` on integers is rejected both statically (`none`) and dynamically (`.typeError`),
         even when the denominator divides the numerator evenly (e.g., `6 / 2`).
       - `div` on reals is rejected both statically and dynamically.
       - Division by zero in both `div` and `/` yields `.divByZero` (`#divByZero`), while
         non-zero `div` satisfies the exact Euclidean division law and non-zero `/` satisfies
         exact rational multiplicative inversion `q * b = a`.
       - Full type safety (progress + preservation + `#divByZero` guard soundness): well-typed
         operations never hit `.typeError`, preserve result types, and never yield `.divByZero`
         when the divisor is statically proven non-zero.
    5. **End-to-End Composition & Constructive Negative-Control Counterexamples**:
       - Master theorem composing F3, F4, F5, and F6 soundness guarantees.
       - Constructive negative-control proofs showing the exact bug classes that occur when
         each guard is omitted.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexF3F4F5F6ElabUtf8DivSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/CodexF3F4F5F6ElabUtf8DivSound.lean
-/

namespace ZedVerify.CodexF3F4F5F6ElabUtf8DivSound

/-! ============================================================================
    Part 1: Codex F3 — Per-Expression Span-Scoped Elaboration Tolerance
    ============================================================================ -/

/-- Exact source span `(fileId, startByte, endByte)` matching `pipeline_bridge.zed`. -/
structure Span where
  fileId : Nat
  startByte : Nat
  endByte : Nat
  deriving DecidableEq, Repr

/-- AST expression kinds relevant to generation-loop span collection. -/
inductive AstExprKind where
  | lit
  | var
  | binOp
  | matchExpr
  | loopExpr
  | forExpr
  | loopFieldProj
  | other
  deriving DecidableEq, Repr

/-- Arena AST node carrying its expression ID, kind, and exact source span. -/
structure AstNode where
  eid : Nat
  kind : AstExprKind
  span : Span
  deriving DecidableEq, Repr

/-- Diagnostic severity level. -/
inductive DiagSeverity where
  | error
  | warning
  deriving DecidableEq, Repr

/-- Diagnostic code classification. -/
inductive DiagCode where
  | unknownField
  | typeMismatch
  | unresolvedName
  | other
  deriving DecidableEq, Repr

/-- Type-checker diagnostic document anchored at a primary source span. -/
structure DiagDoc where
  severity : DiagSeverity
  code : DiagCode
  primarySpan : Span
  deriving DecidableEq, Repr

/-- Elaboration error taxonomy mirroring `check.elab.ElabError`. -/
inductive ElabError where
  | unsupportedExpr (kind : String) (sp : Span)
  | invalidLiteral (kind : String) (sp : Span)
  | unresolvedBinding (sym : String) (sp : Span)
  | ambientStdioCapability (name : String) (sp : Span)
  | untypecheckedInput (cnt : Nat)
  | zirError (msg : String)
  deriving DecidableEq, Repr

/-- Outcome of `finishCheckedElab`: full ZIR, span-scoped warning, or fail-closed hard error. -/
inductive ElabOutcome where
  | elaborated (funcs : Nat) (nodes : Nat)
  | toleratedGenWarning (kind : String) (sp : Span)
  | hardError (err : ElabError)
  deriving DecidableEq, Repr

/-- Collects exact spans of `#loop` and `#for` expressions (`collect_gen_expr_spans`). -/
def collectGenSpans (ast : List AstNode) : List Span :=
  ast.foldr (fun nd acc =>
    match nd.kind with
    | .loopExpr | .forExpr => nd.span :: acc
    | _ => acc) []

/-- Collects exact spans of generation-loop field projections (`collect_loop_field_spans`). -/
def collectLoopFieldSpans (ast : List AstNode) : List Span :=
  ast.foldr (fun nd acc =>
    match nd.kind with
    | .loopFieldProj => nd.span :: acc
    | _ => acc) []

/-- Exact `(kind, span)` gate mirroring `pipeline_bridge.is_gen_unsupported_expr`. -/
def isGenUnsupportedExpr (genSpans : List Span) (kind : String) (sp : Span) : Bool :=
  (kind == "expression") && genSpans.contains sp

/-- Span-scoped elaboration finalizer mirroring `full_pipeline.finish_checked_elab`. -/
def finishCheckedElab
    (genSpans : List Span)
    (elabRes : Except ElabError (Nat × Nat)) : ElabOutcome :=
  match elabRes with
  | .ok (funcs, nodes) => .elaborated funcs nodes
  | .error e =>
    match e with
    | .unsupportedExpr kind sp =>
      if isGenUnsupportedExpr genSpans kind sp then
        .toleratedGenWarning kind sp
      else
        .hardError (.unsupportedExpr kind sp)
    | other => .hardError other

/-- Predicate identifying the sole tolerated `E_UNKNOWN_FIELD` stub diagnostic at a verified
    loop-field projection span. -/
def isToleratedLoopFieldDiag (lfSpans : List Span) (d : DiagDoc) : Bool :=
  (d.code == .unknownField) && lfSpans.contains d.primarySpan

/-- Counts genuine `#error` diagnostics mirroring `pipeline_bridge.count_checked_errors`. -/
def countCheckedErrors (diags : List DiagDoc) (lfSpans : List Span) : Nat :=
  diags.foldr (fun d acc =>
    if d.severity == .error && !isToleratedLoopFieldDiag lfSpans d then
      acc + 1
    else
      acc) 0

/-- **F3 Theorem 1**: Every span in `collectGenSpans ast` originates from an AST node in `ast`
    whose kind is strictly `.loopExpr` or `.forExpr`. -/
theorem gen_spans_only_from_loop_or_for (ast : List AstNode) (sp : Span)
    (h : sp ∈ collectGenSpans ast) :
    ∃ nd ∈ ast, nd.span = sp ∧ (nd.kind = .loopExpr ∨ nd.kind = .forExpr) := by
  induction ast with
  | nil =>
    simp [collectGenSpans] at h
  | cons hd tl ih =>
    simp only [collectGenSpans, List.foldr_cons] at h
    cases hk : hd.kind <;> simp [hk] at h
    · exact let ⟨nd, hmem, hsp, hkind⟩ := ih h
            ⟨nd, List.mem_cons_of_mem hd hmem, hsp, hkind⟩
    · exact let ⟨nd, hmem, hsp, hkind⟩ := ih h
            ⟨nd, List.mem_cons_of_mem hd hmem, hsp, hkind⟩
    · exact let ⟨nd, hmem, hsp, hkind⟩ := ih h
            ⟨nd, List.mem_cons_of_mem hd hmem, hsp, hkind⟩
    · exact let ⟨nd, hmem, hsp, hkind⟩ := ih h
            ⟨nd, List.mem_cons_of_mem hd hmem, hsp, hkind⟩
    · rcases h with rfl | htl
      · exact ⟨hd, List.mem_cons_self, rfl, Or.inl hk⟩
      · exact let ⟨nd, hmem, hsp, hkind⟩ := ih htl
              ⟨nd, List.mem_cons_of_mem hd hmem, hsp, hkind⟩
    · rcases h with rfl | htl
      · exact ⟨hd, List.mem_cons_self, rfl, Or.inr hk⟩
      · exact let ⟨nd, hmem, hsp, hkind⟩ := ih htl
              ⟨nd, List.mem_cons_of_mem hd hmem, hsp, hkind⟩
    · exact let ⟨nd, hmem, hsp, hkind⟩ := ih h
            ⟨nd, List.mem_cons_of_mem hd hmem, hsp, hkind⟩
    · exact let ⟨nd, hmem, hsp, hkind⟩ := ih h
            ⟨nd, List.mem_cons_of_mem hd hmem, hsp, hkind⟩

/-- **F3 Theorem 2**: Tolerating an elaboration error as a warning requires BOTH
    `e = .unsupportedExpr "expression" sp` AND exact membership `sp ∈ genSpans`. -/
theorem tolerated_elab_requires_exact_kind_and_gen_span
    (genSpans : List Span) (e : ElabError) (kind : String) (sp : Span)
    (h : finishCheckedElab genSpans (.error e) = .toleratedGenWarning kind sp) :
    e = .unsupportedExpr "expression" sp ∧ kind = "expression" ∧ sp ∈ genSpans := by
  cases e with
  | unsupportedExpr k s =>
    cases hcond : isGenUnsupportedExpr genSpans k s
    · simp [finishCheckedElab, hcond] at h
    · simp [finishCheckedElab, hcond] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [isGenUnsupportedExpr, Bool.and_eq_true, beq_iff_eq,
                 List.contains_eq_mem, decide_eq_true_eq] at hcond
      exact ⟨by rw [hcond.1], hcond.1, hcond.2⟩
  | invalidLiteral _ _ => simp [finishCheckedElab] at h
  | unresolvedBinding _ _ => simp [finishCheckedElab] at h
  | ambientStdioCapability _ _ => simp [finishCheckedElab] at h
  | untypecheckedInput _ => simp [finishCheckedElab] at h
  | zirError _ => simp [finishCheckedElab] at h

/-- **F3 Theorem 3**: Any `#unsupportedExpr` with `kind ≠ "expression"` ALWAYS fails closed,
    even when its span coincides with a `#loop`/`#for` span in `genSpans`. -/
theorem non_expression_unsupported_never_masked
    (genSpans : List Span) (kind : String) (sp : Span) (hk : kind ≠ "expression") :
    finishCheckedElab genSpans (.error (.unsupportedExpr kind sp)) =
      .hardError (.unsupportedExpr kind sp) := by
  have hbeq : (kind == "expression") = false := beq_false_of_ne hk
  simp [finishCheckedElab, isGenUnsupportedExpr, hbeq]

/-- **F3 Theorem 4 (Zero File-Wide Masking)**: Any `#unsupportedExpr` whose span is NOT in
    `genSpans` ALWAYS fails closed, even when `genSpans` is non-empty (other loops exist in the
    same file). -/
theorem unrelated_span_never_masked
    (genSpans : List Span) (kind : String) (sp : Span) (hnot : sp ∉ genSpans) :
    finishCheckedElab genSpans (.error (.unsupportedExpr kind sp)) =
      .hardError (.unsupportedExpr kind sp) := by
  simp [finishCheckedElab, isGenUnsupportedExpr, hnot]

/-- **F3 Theorem 5**: Non-`unsupportedExpr` elaboration errors ALWAYS fail closed regardless of
    `genSpans`. -/
theorem non_unsupported_elab_errors_always_hard (genSpans : List Span) (e : ElabError)
    (hne : ∀ k s, e ≠ .unsupportedExpr k s) :
    finishCheckedElab genSpans (.error e) = .hardError e := by
  cases e with
  | unsupportedExpr k s => exact False.elim (hne k s rfl)
  | invalidLiteral _ _ => rfl
  | unresolvedBinding _ _ => rfl
  | ambientStdioCapability _ _ => rfl
  | untypecheckedInput _ => rfl
  | zirError _ => rfl

/-- **F3 Theorem 6**: Every genuine `#error` diagnostic (either `code ≠ .unknownField` or
    `primarySpan ∉ lfSpans`) forces `countCheckedErrors > 0` (zero silent suppression). -/
theorem checked_error_count_preserves_genuine_errors
    (diags : List DiagDoc) (lfSpans : List Span) (d : DiagDoc)
    (hmem : d ∈ diags) (hsev : d.severity = .error)
    (hgen : d.code ≠ .unknownField ∨ d.primarySpan ∉ lfSpans) :
    0 < countCheckedErrors diags lfSpans := by
  induction diags with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [countCheckedErrors, List.foldr_cons]
      have hnt : isToleratedLoopFieldDiag lfSpans d = false := by
        simp only [isToleratedLoopFieldDiag, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
                   List.contains_eq_mem, decide_eq_false_iff_not]
        exact hgen
      simp [hsev, hnt]
    · have htl_pos : 0 < countCheckedErrors tl lfSpans := ih htl
      have hstep : countCheckedErrors (hd :: tl) lfSpans =
          if hd.severity == .error && !isToleratedLoopFieldDiag lfSpans hd then
            countCheckedErrors tl lfSpans + 1
          else
            countCheckedErrors tl lfSpans := rfl
      rw [hstep]
      split <;> omega

/-- Buggy file-wide masking elaborator: hides ANY `#unsupportedExpr` whenever the file contains
    at least one `#loop`/`#for` anywhere (`!genSpans.isEmpty`). -/
def buggyFileWideMaskElab
    (genSpans : List Span)
    (elabRes : Except ElabError (Nat × Nat)) : ElabOutcome :=
  match elabRes with
  | .ok (funcs, nodes) => .elaborated funcs nodes
  | .error e =>
    match e with
    | .unsupportedExpr kind sp =>
      if !genSpans.isEmpty then .toleratedGenWarning kind sp
      else .hardError (.unsupportedExpr kind sp)
    | other => .hardError other

/-- **Negative Control 1 (`F3` — File-Wide Masking Hides Unrelated Errors)**:
    When a file contains a loop at `(0, 10, 42)` and an unrelated unsupported expression at
    `(0, 100, 120)` (or a wrong-kind error `"unsupported match pattern"` at `(0, 10, 42)`):
    - `buggyFileWideMaskElab` silently masks BOTH as `.toleratedGenWarning`.
    - `finishCheckedElab` rejects BOTH with `.hardError`. -/
theorem neg_ctrl_f3_file_wide_masking_hides_real_error :
    let loopSp : Span := ⟨0, 10, 42⟩
    let otherSp : Span := ⟨0, 100, 120⟩
    let genSpans : List Span := [loopSp]
    let eUnrel : ElabError := .unsupportedExpr "expression" otherSp
    let eWrongKind : ElabError := .unsupportedExpr "unsupported match pattern" loopSp
    buggyFileWideMaskElab genSpans (.error eUnrel) = .toleratedGenWarning "expression" otherSp ∧
    finishCheckedElab genSpans (.error eUnrel) = .hardError eUnrel ∧
    buggyFileWideMaskElab genSpans (.error eWrongKind) =
      .toleratedGenWarning "unsupported match pattern" loopSp ∧
    finishCheckedElab genSpans (.error eWrongKind) = .hardError eWrongKind := by
  decide

/-! ============================================================================
    Part 2: Codex F4 — Honest Telemetry Separation & Zero-Leak Teardown
    ============================================================================ -/

/-- Execution engine backing evaluation telemetry (`"interp"` vs `"native_zir"`). -/
inductive ExecEngine where
  | interp
  | nativeZir
  deriving DecidableEq, Repr

/-- Module-bound evaluation identity tuple hashed into `EvalSummary.address_hex`. -/
structure EvalIdentity where
  entryMod : String
  engine : ExecEngine
  result : Int
  deriving DecidableEq, Repr

/-- Compilation and evaluation telemetry record separating interpreter runs from native ZIR
    verified runs. -/
structure TelemetryRecord where
  engine : ExecEngine
  elabFuncs : Nat
  elabNodes : Nat
  verifiedZir : Bool
  liveObjectsAfter : Option Nat
  identity : EvalIdentity
  deriving DecidableEq, Repr

/-- Zero-leak Perceus teardown gate mirroring `full_pipeline.eval_verified_graph_i64`. -/
def checkZeroLeaks (liveAfter : Nat) : Except String Unit :=
  if liveAfter == 0 then .ok () else .error "Perceus heap leak detected"

/-- Native ZIR evaluation telemetry constructor enforcing real zero-leak teardown. -/
def evalNativeWithTeardown
    (entryMod : String) (result : Int) (elabFuncs elabNodes liveAfter : Nat) :
    Except String TelemetryRecord :=
  match checkZeroLeaks liveAfter with
  | .error msg => .error msg
  | .ok () =>
    .ok {
      engine := .nativeZir
      elabFuncs := elabFuncs
      elabNodes := elabNodes
      verifiedZir := true
      liveObjectsAfter := some liveAfter
      identity := ⟨entryMod, .nativeZir, result⟩
    }

/-- Pure value-semantic interpreter telemetry constructor (`"interp"`): never fabricates a
    synthetic ZIR graph or fake `liveObjectsAfter = some 0`. -/
def evalInterpHonest (entryMod : String) (result : Int) : TelemetryRecord :=
  {
    engine := .interp
    elabFuncs := 0
    elabNodes := 0
    verifiedZir := false
    liveObjectsAfter := none
    identity := ⟨entryMod, .interp, result⟩
  }

/-- Canonical F4 honest telemetry separation invariant. -/
def honestTelemetryInvariant (t : TelemetryRecord) : Prop :=
  (t.engine = .interp →
    t.verifiedZir = false ∧ t.liveObjectsAfter = none ∧ t.elabNodes = 0) ∧
  (t.engine = .nativeZir →
    t.verifiedZir = true ∧ t.liveObjectsAfter = some 0) ∧
  t.identity.engine = t.engine

/-- **F4 Theorem 7**: Pure interpreter evaluation ALWAYS satisfies `honestTelemetryInvariant`. -/
theorem eval_interp_honest_satisfies_invariant (entryMod : String) (result : Int) :
    honestTelemetryInvariant (evalInterpHonest entryMod result) := by
  simp [honestTelemetryInvariant, evalInterpHonest]

/-- **F4 Theorem 8**: Every successful native ZIR evaluation satisfies `honestTelemetryInvariant`
    AND certifies `liveAfter = 0`. -/
theorem eval_native_teardown_satisfies_invariant
    (entryMod : String) (result : Int) (ef en liveAfter : Nat) (t : TelemetryRecord)
    (hok : evalNativeWithTeardown entryMod result ef en liveAfter = .ok t) :
    honestTelemetryInvariant t ∧ liveAfter = 0 := by
  by_cases hzero : liveAfter = 0
  · subst hzero
    simp [evalNativeWithTeardown, checkZeroLeaks] at hok
    subst hok
    exact ⟨by simp [honestTelemetryInvariant], rfl⟩
  · have hne : (liveAfter == 0) = false := beq_false_of_ne hzero
    simp [evalNativeWithTeardown, checkZeroLeaks, hne] at hok

/-- **F4 Theorem 9**: Any non-zero Perceus live object count (`liveAfter > 0`) fails closed. -/
theorem eval_native_rejects_any_leak
    (entryMod : String) (result : Int) (ef en liveAfter : Nat) (hle : 0 < liveAfter) :
    evalNativeWithTeardown entryMod result ef en liveAfter =
      .error "Perceus heap leak detected" := by
  have hne : (liveAfter == 0) = false := beq_false_of_ne (Nat.ne_of_gt hle)
  simp [evalNativeWithTeardown, checkZeroLeaks, hne]

/-- **F4 Theorem 10**: Distinct modules returning the exact same integer yield strictly distinct
    evaluation identities. -/
theorem eval_identity_separates_distinct_modules
    (m1 m2 : String) (r : Int) (hne : m1 ≠ m2) :
    (evalInterpHonest m1 r).identity ≠ (evalInterpHonest m2 r).identity := by
  intro heq
  apply hne
  exact congrArg EvalIdentity.entryMod heq

/-- **F4 Theorem 11**: Interpreter telemetry and native ZIR telemetry NEVER collide on identity
    or `verifiedZir` status. -/
theorem eval_identity_separates_engines
    (m1 m2 : String) (r1 r2 : Int) (ef en live : Nat) (tn : TelemetryRecord)
    (hok : evalNativeWithTeardown m2 r2 ef en live = .ok tn) :
    (evalInterpHonest m1 r1).identity ≠ tn.identity ∧
    (evalInterpHonest m1 r1).verifiedZir ≠ tn.verifiedZir := by
  obtain ⟨_, hzero⟩ := eval_native_teardown_satisfies_invariant m2 r2 ef en live tn hok
  subst hzero
  simp [evalNativeWithTeardown, checkZeroLeaks] at hok
  subst hok
  constructor
  · intro heq
    have h1 := congrArg EvalIdentity.engine heq
    simp [evalInterpHonest] at h1
  · simp [evalInterpHonest]

/-- Buggy F4 interpreter telemetry: fabricates a synthetic 1-node constant ZIR graph, hardcodes
    `liveObjectsAfter = some 0`, and drops `entryMod` from the identity. -/
def buggySynthGraphTelemetry (_entryMod : String) (result : Int) : TelemetryRecord :=
  {
    engine := .interp
    elabFuncs := 1
    elabNodes := 1
    verifiedZir := true
    liveObjectsAfter := some 0
    identity := ⟨"<synthetic>", .interp, result⟩
  }

/-- **Negative Control 2 (`F4` — Synthetic Graph Telemetry Violates Honesty & Conflates Modules)**:
    - `buggySynthGraphTelemetry` violates `honestTelemetryInvariant` and collapses `"mod_a"` and
      `"mod_b"` to the same identity.
    - `evalInterpHonest` separates them and preserves `honestTelemetryInvariant`. -/
theorem neg_ctrl_f4_synth_graph_violates_honest_telemetry :
    ¬ honestTelemetryInvariant (buggySynthGraphTelemetry "mod_a" 1) ∧
    (buggySynthGraphTelemetry "mod_a" 1).identity =
      (buggySynthGraphTelemetry "mod_b" 1).identity ∧
    (evalInterpHonest "mod_a" 1).identity ≠ (evalInterpHonest "mod_b" 1).identity ∧
    evalNativeWithTeardown "mod_a" 1 1 4 1 = .error "Perceus heap leak detected" := by
  refine ⟨?_, rfl, by decide, rfl⟩
  intro h
  have hfalse := (h.1 rfl).1
  simp [buggySynthGraphTelemetry] at hfalse

/-! ============================================================================
    Part 3: Codex F5 — Multi-Byte UTF-8 + Escape Round-Trip & Pattern Normalization
    ============================================================================ -/

/-- RFC 3629 Unicode scalar validity predicate: `0 <= cp <= 0x10FFFF` excluding UTF-16 surrogates
    `0xD800..0xDFFF`. -/
def isValidScalar (cp : Nat) : Bool :=
  (cp ≤ 0x10FFFF) && !(0xD800 ≤ cp && cp ≤ 0xDFFF)

/-- RFC 3629 UTF-8 scalar encoder mapping a Unicode scalar codepoint to its canonical 1..4 byte
    sequence. -/
def utf8EncodeScalar (cp : Nat) : List Nat :=
  if cp ≤ 0x7F then
    [cp]
  else if cp ≤ 0x7FF then
    [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp ≤ 0xFFFF then
    [0xE0 + cp / 4096, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
  else
    [0xF0 + cp / 262144, 0x80 + (cp / 4096) % 64, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]

/-- Checks whether byte `b` is a valid UTF-8 continuation byte `10xxxxxx` (`0x80..0xBF`). -/
def isUtf8Cont (b : Nat) : Bool :=
  0x80 ≤ b && b ≤ 0xBF

/-- Strict RFC 3629 UTF-8 single-scalar decoder rejecting overlong sequences, UTF-16 surrogates,
    invalid continuation bytes, and values exceeding `0x10FFFF`. -/
def utf8DecodeScalar (bs : List Nat) : Option (Nat × List Nat) :=
  match bs with
  | [] => none
  | b0 :: rest =>
    if b0 ≤ 0x7F then
      some (b0, rest)
    else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
      match rest with
      | b1 :: tail =>
        if isUtf8Cont b1 then
          some ((b0 - 0xC0) * 64 + (b1 - 0x80), tail)
        else none
      | _ => none
    else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: tail =>
        if isUtf8Cont b1 && isUtf8Cont b2 then
          let cp := (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
          if 0x800 ≤ cp && !(0xD800 ≤ cp && cp ≤ 0xDFFF) then
            some (cp, tail)
          else none
        else none
      | _ => none
    else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: tail =>
        if isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 then
          let cp :=
            (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
          if 0x10000 ≤ cp && cp ≤ 0x10FFFF then
            some (cp, tail)
          else none
        else none
      | _ => none
    else
      none

/-- Encodes a sequence of Unicode scalars into a flat UTF-8 byte stream. -/
def utf8EncodeScalars (cps : List Nat) : List Nat :=
  cps.foldr (fun cp acc => utf8EncodeScalar cp ++ acc) []

/-- Fuel-bounded strict UTF-8 byte-stream decoder (structurally recursive on fuel). -/
def utf8DecodeAllFuel : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match utf8DecodeScalar bs with
    | none => none
    | some (cp, rest) =>
      match utf8DecodeAllFuel fuel rest with
      | none => none
      | some cps => some (cp :: cps)

/-- Strict UTF-8 stream decoder using `bs.length` as exact fuel (every scalar consumes >= 1 byte). -/
def utf8DecodeAll (bs : List Nat) : Option (List Nat) :=
  utf8DecodeAllFuel bs.length bs

/-- **F5 Theorem 12 (Universal RFC 3629 Scalar Round-Trip)**:
    For EVERY valid Unicode scalar `cp` (1-, 2-, 3-, or 4-byte) and ANY trailing bytes `rest`,
    `utf8DecodeScalar (utf8EncodeScalar cp ++ rest) = some (cp, rest)`. -/
theorem utf8_scalar_roundtrip (cp : Nat) (rest : List Nat) (hvalid : isValidScalar cp = true) :
    utf8DecodeScalar (utf8EncodeScalar cp ++ rest) = some (cp, rest) := by
  simp only [isValidScalar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not] at hvalid
  rcases hvalid with ⟨hmax, hnosur⟩
  by_cases h1 : cp ≤ 0x7F
  · simp [utf8EncodeScalar, utf8DecodeScalar, h1]
  · by_cases h2 : cp ≤ 0x7FF
    · have hb0_lo : 0xC2 ≤ 0xC0 + cp / 64 := by omega
      have hb0_hi : 0xC0 + cp / 64 ≤ 0xDF := by omega
      have hnot1 : ¬ (0xC0 + cp / 64 ≤ 0x7F) := by omega
      have hc1 : isUtf8Cont (0x80 + cp % 64) = true := by
        simp [isUtf8Cont]; omega
      simp [utf8EncodeScalar, utf8DecodeScalar, h1, h2, hnot1, hb0_lo, hb0_hi, hc1]
      omega
    · by_cases h3 : cp ≤ 0xFFFF
      · have hnot1 : ¬ (0xE0 + cp / 4096 ≤ 0x7F) := by omega
        have hnot2 : ¬ (0xC2 ≤ 0xE0 + cp / 4096 ∧ 0xE0 + cp / 4096 ≤ 0xDF) := by omega
        have hb0_lo : 0xE0 ≤ 0xE0 + cp / 4096 := by omega
        have hb0_hi : 0xE0 + cp / 4096 ≤ 0xEF := by omega
        have hc1 : isUtf8Cont (0x80 + (cp / 64) % 64) = true := by
          simp [isUtf8Cont]; omega
        have hc2 : isUtf8Cont (0x80 + cp % 64) = true := by
          simp [isUtf8Cont]; omega
        simp [utf8EncodeScalar, utf8DecodeScalar, h1, h2, h3, hnot1, hnot2,
              hb0_lo, hb0_hi, hc1, hc2]
        omega
      · have hnot1 : ¬ (0xF0 + cp / 262144 ≤ 0x7F) := by omega
        have hnot2 : ¬ (0xC2 ≤ 0xF0 + cp / 262144 ∧ 0xF0 + cp / 262144 ≤ 0xDF) := by omega
        have hnot3 : ¬ (0xE0 ≤ 0xF0 + cp / 262144 ∧ 0xF0 + cp / 262144 ≤ 0xEF) := by omega
        have hb0_lo : 0xF0 ≤ 0xF0 + cp / 262144 := by omega
        have hb0_hi : 0xF0 + cp / 262144 ≤ 0xF4 := by omega
        have hc1 : isUtf8Cont (0x80 + (cp / 4096) % 64) = true := by
          simp [isUtf8Cont]; omega
        have hc2 : isUtf8Cont (0x80 + (cp / 64) % 64) = true := by
          simp [isUtf8Cont]; omega
        have hc3 : isUtf8Cont (0x80 + cp % 64) = true := by
          simp [isUtf8Cont]; omega
        simp [utf8EncodeScalar, utf8DecodeScalar, h1, h2, h3, hnot1, hnot2, hnot3,
              hb0_lo, hb0_hi, hc1, hc2, hc3]
        omega

/-- Helper: every encoded UTF-8 scalar has length at least 1. -/
theorem utf8_encode_scalar_nonempty (cp : Nat) : 1 ≤ (utf8EncodeScalar cp).length := by
  unfold utf8EncodeScalar
  by_cases h1 : cp ≤ 0x7F
  · simp [h1]
  · by_cases h2 : cp ≤ 0x7FF
    · simp [h1, h2]
    · by_cases h3 : cp ≤ 0xFFFF
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

/-- Helper: `utf8DecodeAllFuel` succeeds with any sufficient fuel `fuel ≥ (utf8EncodeScalars cps).length`. -/
theorem utf8_decode_all_fuel_roundtrip (cps : List Nat)
    (hall : ∀ cp ∈ cps, isValidScalar cp = true) :
    ∀ fuel, (utf8EncodeScalars cps).length ≤ fuel →
      utf8DecodeAllFuel fuel (utf8EncodeScalars cps) = some cps := by
  induction cps with
  | nil =>
    intro fuel _
    simp [utf8EncodeScalars, utf8DecodeAllFuel]
  | cons hd tl ih =>
    intro fuel hfuel
    have hstep : utf8EncodeScalars (hd :: tl) = utf8EncodeScalar hd ++ utf8EncodeScalars tl := rfl
    rw [hstep] at hfuel ⊢
    have hhd : isValidScalar hd = true := hall hd List.mem_cons_self
    have htl : ∀ cp ∈ tl, isValidScalar cp = true :=
      fun cp hm => hall cp (List.mem_cons_of_mem hd hm)
    have hlen1 : 1 ≤ (utf8EncodeScalar hd).length := utf8_encode_scalar_nonempty hd
    have hlen_sum : (utf8EncodeScalar hd ++ utf8EncodeScalars tl).length =
        (utf8EncodeScalar hd).length + (utf8EncodeScalars tl).length :=
      List.length_append
    cases fuel with
    | zero =>
      rw [hlen_sum] at hfuel
      omega
    | succ fuel' =>
      have hne : utf8EncodeScalar hd ++ utf8EncodeScalars tl ≠ [] := by
        intro hnil
        have : (utf8EncodeScalar hd ++ utf8EncodeScalars tl).length = 0 := by rw [hnil]; rfl
        omega
      cases hcons : utf8EncodeScalar hd ++ utf8EncodeScalars tl with
      | nil => exact False.elim (hne hcons)
      | cons b bs =>
        simp only [utf8DecodeAllFuel]
        rw [← hcons, utf8_scalar_roundtrip hd (utf8EncodeScalars tl) hhd]
        have hfuel' : (utf8EncodeScalars tl).length ≤ fuel' := by
          rw [hlen_sum] at hfuel
          omega
        dsimp only
        rw [ih htl fuel' hfuel']

/-- **F5 Theorem 13 (Universal Multi-Byte UTF-8 Stream Round-Trip)**:
    Encoding ANY list of valid Unicode scalars (ASCII, Latin `é`, CJK `日本語`, emoji `🚀✨`)
    to UTF-8 bytes and decoding recovers the exact original scalar list. -/
theorem utf8_multibyte_stream_roundtrip (cps : List Nat)
    (hall : ∀ cp ∈ cps, isValidScalar cp = true) :
    utf8DecodeAll (utf8EncodeScalars cps) = some cps :=
  utf8_decode_all_fuel_roundtrip cps hall (utf8EncodeScalars cps).length (Nat.le_refl _)

/-- **F5 Theorem 14 (Exact RFC 3629 Multi-Byte Lengths)**:
    `é` (`0xE9`) encodes to 2 bytes, `日` (`0x65E5`) encodes to 3 bytes, and `🚀` (`0x1F680`)
    encodes to 4 bytes; `"café"` encodes to 5 bytes. -/
theorem utf8_multibyte_exact_lengths :
    (utf8EncodeScalar 0xE9).length = 2 ∧
    (utf8EncodeScalar 0x65E5).length = 3 ∧
    (utf8EncodeScalar 0x1F680).length = 4 ∧
    (utf8EncodeScalars [0x63, 0x61, 0x66, 0xE9]).length = 5 := by
  decide

/-- String literal escape token AST mirroring `ws_eval_val.decode_ws_string_lit`. -/
inductive EscToken where
  | plain (cp : Nat)
  | escNewline      -- `\n` (0x0A)
  | escCR           -- `\r` (0x0D)
  | escTab          -- `\t` (0x09)
  | escBackslash    -- `\\` (0x5C)
  | escQuote        -- `\"` (0x22)
  | escDollar       -- `\$` (0x24)
  | escNull         -- `\0` (0x00)
  | unicodeEsc (cp : Nat) -- `\u{...}`
  | unknownEsc (cp : Nat) -- unrecognized `\X` -> preserves `\` + `X`
  deriving DecidableEq, Repr

/-- Decodes one string literal escape token into its Unicode scalar sequence. -/
def decodeEscToken : EscToken → List Nat
  | .plain cp => [cp]
  | .escNewline => [0x0A]
  | .escCR => [0x0D]
  | .escTab => [0x09]
  | .escBackslash => [0x5C]
  | .escQuote => [0x22]
  | .escDollar => [0x24]
  | .escNull => [0x00]
  | .unicodeEsc cp => [cp]
  | .unknownEsc cp => [0x5C, cp]

/-- Decodes a full tokenized string literal body. -/
def decodeEscSeq (toks : List EscToken) : List Nat :=
  toks.foldr (fun t acc => decodeEscToken t ++ acc) []

/-- Canonical string literal encoder for any Unicode scalar: escapes control/delimiter scalars
    and preserves all multi-byte UTF-8 scalars (`cp ≥ 0x80`) intact as `.plain cp`. -/
def escapeScalar (cp : Nat) : EscToken :=
  if cp == 0x0A then .escNewline
  else if cp == 0x0D then .escCR
  else if cp == 0x09 then .escTab
  else if cp == 0x5C then .escBackslash
  else if cp == 0x22 then .escQuote
  else if cp == 0x24 then .escDollar
  else if cp == 0x00 then .escNull
  else .plain cp

/-- Encodes a sequence of Unicode scalars into string-literal escape tokens. -/
def encodeEscSeq (cps : List Nat) : List EscToken :=
  cps.map escapeScalar

/-- **F5 Theorem 15 (Universal Escape Round-Trip Preservation)**:
    For EVERY sequence of Unicode scalars `cps`, encoding into escape tokens and decoding
    recovers `cps` verbatim. -/
theorem escape_decode_encode_roundtrip (cps : List Nat) :
    decodeEscSeq (encodeEscSeq cps) = cps := by
  induction cps with
  | nil => rfl
  | cons cp tl ih =>
    simp only [encodeEscSeq, List.map_cons, decodeEscSeq, List.foldr_cons]
    have h1 : decodeEscToken (escapeScalar cp) = [cp] := by
      unfold escapeScalar
      split <;> rename_i h0
      · simp only [beq_iff_eq] at h0; subst h0; rfl
      · split <;> rename_i h1
        · simp only [beq_iff_eq] at h1; subst h1; rfl
        · split <;> rename_i h2
          · simp only [beq_iff_eq] at h2; subst h2; rfl
          · split <;> rename_i h3
            · simp only [beq_iff_eq] at h3; subst h3; rfl
            · split <;> rename_i h4
              · simp only [beq_iff_eq] at h4; subst h4; rfl
              · split <;> rename_i h5
                · simp only [beq_iff_eq] at h5; subst h5; rfl
                · split <;> rename_i h6
                  · simp only [beq_iff_eq] at h6; subst h6; rfl
                  · rfl
    rw [h1]
    exact congrArg (cp :: ·) ih

/-- **F5 Theorem 16 (Multi-Byte UTF-8 Scalars Stay Intact Under Escaping)**:
    Every multi-byte Unicode scalar (`cp ≥ 0x80`) encodes directly to `.plain cp` without
    corruption or byte splitting. -/
theorem escape_preserves_multibyte_intact (cp : Nat) (hmb : 0x80 ≤ cp) :
    escapeScalar cp = .plain cp := by
  have h0 : (cp == 0x0A) = false := beq_false_of_ne (by omega)
  have h1 : (cp == 0x0D) = false := beq_false_of_ne (by omega)
  have h2 : (cp == 0x09) = false := beq_false_of_ne (by omega)
  have h3 : (cp == 0x5C) = false := beq_false_of_ne (by omega)
  have h4 : (cp == 0x22) = false := beq_false_of_ne (by omega)
  have h5 : (cp == 0x24) = false := beq_false_of_ne (by omega)
  have h6 : (cp == 0x00) = false := beq_false_of_ne (by omega)
  simp [escapeScalar, h0, h1, h2, h3, h4, h5, h6]

/-- **F5 Theorem 17 (Unrecognized Escapes Preserve Leading Backslash)**:
    Decoding `.unknownEsc cp` (e.g., `\d`, `\s`, `\w`, `\/`, `\é`) ALWAYS emits `[0x5C, cp]`. -/
theorem unknown_escape_preserves_backslash (cp : Nat) :
    decodeEscToken (.unknownEsc cp) = [0x5C, cp] := rfl

/-- Valid AST match pattern capture kinds (`expr`, `ident`, `lit`, `stmt`). -/
inductive PatKind where
  | kExpr
  | kIdent
  | kLit
  | kStmt
  deriving DecidableEq, Repr

/-- Token inside a pattern source stream. -/
inductive PatTok where
  | scalar (cp : Nat)
  | shorthand (name : String) (kind : PatKind)
  | braced (name : String) (kind : PatKind)
  | unknownShorthand (name : String) (rawKind : String)
  | bareVar (name : String)
  deriving DecidableEq, Repr

/-- Lexically classified region of a pattern string (`normalize_ast_match_pattern_utf8`). -/
inductive LexRegion where
  | code (toks : List PatTok)
  | quotedStr (toks : List PatTok)
  | lineComment (toks : List PatTok)
  | blockComment (depth : Nat) (toks : List PatTok)
  deriving DecidableEq, Repr

/-- Normalizes one token in code position: rewrites ONLY `.shorthand name kind` to `.braced`. -/
def normalizeCodeTok : PatTok → PatTok
  | .shorthand name kind => .braced name kind
  | other => other

/-- Lexically-scoped pattern normalizer: rewrites shorthand ONLY inside `.code`, leaving
    `.quotedStr`, `.lineComment`, and `.blockComment` 100% verbatim. -/
def normalizeRegion : LexRegion → LexRegion
  | .code toks => .code (toks.map normalizeCodeTok)
  | .quotedStr toks => .quotedStr toks
  | .lineComment toks => .lineComment toks
  | .blockComment d toks => .blockComment d toks

/-- Normalizes a full lexically segmented pattern stream. -/
def normalizeRegions (rs : List LexRegion) : List LexRegion :=
  rs.map normalizeRegion

/-- **F5 Theorem 18 (Quoted Strings & Comments Are Never Rewritten)**:
    `normalizeRegion` is the exact identity on `.quotedStr`, `.lineComment`, and `.blockComment`. -/
theorem normalize_leaves_strings_and_comments_verbatim
    (toks : List PatTok) (d : Nat) :
    normalizeRegion (.quotedStr toks) = .quotedStr toks ∧
    normalizeRegion (.lineComment toks) = .lineComment toks ∧
    normalizeRegion (.blockComment d toks) = .blockComment d toks :=
  ⟨rfl, rfl, rfl⟩

/-- **F5 Theorem 19 (Idempotence of Pattern Normalization)**:
    Running `normalizeRegions` twice yields the exact same result as running it once. -/
theorem normalize_idempotent (rs : List LexRegion) :
    normalizeRegions (normalizeRegions rs) = normalizeRegions rs := by
  have htok : ∀ t, normalizeCodeTok (normalizeCodeTok t) = normalizeCodeTok t := by
    intro t; cases t <;> rfl
  have hreg : ∀ r, normalizeRegion (normalizeRegion r) = normalizeRegion r := by
    intro r
    cases r with
    | code toks =>
      simp only [normalizeRegion, List.map_map]
      congr 1
      induction toks with
      | nil => rfl
      | cons hd tl ih => simp [htok hd, ih]
    | quotedStr _ => rfl
    | lineComment _ => rfl
    | blockComment _ _ => rfl
  simp only [normalizeRegions, List.map_map]
  induction rs with
  | nil => rfl
  | cons hd tl ih => simp [hreg hd, ih]

/-- Buggy F5 byte-truncating UTF-8 decoder that masks every byte to 7-bit ASCII. -/
def buggyAsciiTruncateDecode (bs : List Nat) : List Nat :=
  bs.map (fun b => b % 128)

/-- Buggy F5 escape decoder that drops the backslash on unrecognized escapes (`\d` -> `d`). -/
def buggyStripUnknownEscape : EscToken → List Nat
  | .unknownEsc cp => [cp]
  | other => decodeEscToken other

/-- Buggy F5 non-lexed pattern normalizer that rewrites `$name:kind` even inside quoted strings. -/
def buggyUnlexedNormalizeRegion : LexRegion → LexRegion
  | .code toks => .code (toks.map normalizeCodeTok)
  | .quotedStr toks => .quotedStr (toks.map normalizeCodeTok)
  | .lineComment toks => .lineComment (toks.map normalizeCodeTok)
  | .blockComment d toks => .blockComment d (toks.map normalizeCodeTok)

/-- **Negative Control 3 (`F5` — Byte Truncation, Backslash Stripping, and String Rewriting)**:
    Demonstrates all three F5 bug classes and proves the verified rules eliminate each one:
    1. `buggyAsciiTruncateDecode` corrupts `é` (`0xE9`), whereas `utf8DecodeAll` preserves `[0xE9]`.
    2. `buggyStripUnknownEscape` strips `\` from `\d` (`0x64`), whereas `decodeEscToken` keeps `[0x5C, 0x64]`.
    3. `buggyUnlexedNormalizeRegion` rewrites `$x:expr` inside a quoted string, whereas
       `normalizeRegion` leaves `.quotedStr [.shorthand "x" .kExpr]` verbatim. -/
theorem neg_ctrl_f5_corrupt_utf8_escape_and_string_norm :
    buggyAsciiTruncateDecode (utf8EncodeScalars [0xE9]) ≠ [0xE9] ∧
    utf8DecodeAll (utf8EncodeScalars [0xE9]) = some [0xE9] ∧
    buggyStripUnknownEscape (.unknownEsc 0x64) = [0x64] ∧
    decodeEscToken (.unknownEsc 0x64) = [0x5C, 0x64] ∧
    buggyUnlexedNormalizeRegion (.quotedStr [.shorthand "x" .kExpr]) =
      .quotedStr [.braced "x" .kExpr] ∧
    normalizeRegion (.quotedStr [.shorthand "x" .kExpr]) =
      .quotedStr [.shorthand "x" .kExpr] := by
  decide

/-! ============================================================================
    Part 4: Codex F6 — Exact Integer `div` vs Fractional `/` with `#divByZero`
    ============================================================================ -/

/-- Division/modulo operator taxonomy mirroring `syntax.ast.expr_ops.BinOp`. -/
inductive DivOp where
  | intDiv     -- `div` (Euclidean integer division)
  | intMod     -- `mod` (Euclidean integer modulo)
  | realSlash  -- `/`   (exact fractional / real division)
  deriving DecidableEq, Repr

/-- Static scalar type domain. -/
inductive ScalarTy where
  | tInt
  | tReal
  | tBool
  deriving DecidableEq, Repr

/-- Synthesized result type tracking whether `#divByZero` remains in the failure union. -/
structure ResultTy where
  core : ScalarTy
  mayDivByZero : Bool
  deriving DecidableEq, Repr

/-- Exact rational value (`num / den` with strictly positive denominator `den > 0`). -/
structure RatVal where
  num : Int
  den : Nat
  denPos : 0 < den
  deriving Repr

/-- Exact mathematical equality of two rational values via cross-multiplication. -/
def ratEq (a b : RatVal) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Exact rational multiplication. -/
def ratMul (a b : RatVal) : RatVal :=
  {
    num := a.num * b.num
    den := a.den * b.den
    denPos := Nat.mul_pos a.denPos b.denPos
  }

/-- Exact rational division `a / b` given `b.num ≠ 0` (preserving `den > 0` via sign normalization). -/
def ratDiv (a b : RatVal) (hb : b.num ≠ 0) : RatVal :=
  let sgn : Int := if b.num < 0 then -1 else 1
  {
    num := sgn * a.num * (b.den : Int)
    den := a.den * b.num.natAbs
    denPos := Nat.mul_pos a.denPos (Int.natAbs_pos.mpr hb)
  }

/-- Runtime scalar values for F6 operator evaluation. -/
inductive RuntimeVal where
  | vInt (n : Int)
  | vRat (q : RatVal)
  | vBool (b : Bool)
  deriving Repr

/-- Runtime evaluation outcome for division/modulo operators. -/
inductive EvalOutcomeF6 where
  | ok (v : RuntimeVal)
  | divByZero
  | typeError (msg : String)
  deriving Repr

/-- Static typing relation between a runtime value and a `ScalarTy`. -/
def valHasTy : RuntimeVal → ScalarTy → Prop
  | .vInt _, .tInt => True
  | .vRat _, .tReal => True
  | .vBool _, .tBool => True
  | _, _ => False

/-- Runtime non-zero predicate matching static relational/guard proofs (`#divByZero` stripping). -/
def isNonZeroDivisor (op : DivOp) : RuntimeVal → Prop
  | .vInt b => match op with
    | .intMod => 0 < b
    | _ => b ≠ 0
  | .vRat q => q.num ≠ 0
  | .vBool _ => False

/-- Static type synthesis for `div`, `mod`, and `/` (`check/ops.zed` + `surface_wf.zed`).
    Strictly forbids `/` on integers and `div`/`mod` on reals, and attaches `#divByZero`
    (`mayDivByZero = true`) whenever the divisor is not statically proven non-zero. -/
def synthDivOp (op : DivOp) (lhs rhs : ScalarTy) (divisorProvenNonZero : Bool) :
    Option ResultTy :=
  match op, lhs, rhs with
  | .intDiv, .tInt, .tInt => some ⟨.tInt, !divisorProvenNonZero⟩
  | .intMod, .tInt, .tInt => some ⟨.tInt, !divisorProvenNonZero⟩
  | .realSlash, .tReal, .tReal => some ⟨.tReal, !divisorProvenNonZero⟩
  | _, _, _ => none

/-- Runtime semantics for `div`, `mod`, and `/` (`ws_eval_ops.apply_ws_binary`).
    - `/` on integers ALWAYS fails closed with `.typeError`.
    - `div` uses Euclidean integer division and yields `.divByZero` iff `b = 0`.
    - `mod` uses Euclidean integer modulo and yields `.divByZero` iff `b ≤ 0`.
    - `/` on rationals yields `.divByZero` iff `b.num = 0`, else exact fractional `ratDiv`. -/
def evalDivOp (op : DivOp) (lhs rhs : RuntimeVal) : EvalOutcomeF6 :=
  match op, lhs, rhs with
  | .intDiv, .vInt a, .vInt b =>
    if b = 0 then .divByZero else .ok (.vInt (Int.ediv a b))
  | .intMod, .vInt a, .vInt b =>
    if b ≤ 0 then .divByZero else .ok (.vInt (Int.emod a b))
  | .realSlash, .vRat a, .vRat b =>
    if h : b.num = 0 then .divByZero else .ok (.vRat (ratDiv a b h))
  | .realSlash, .vInt _, .vInt _ =>
    .typeError "`/` requires real operands; use `div` for integer division"
  | _, _, _ =>
    .typeError "operator operand type mismatch"

/-- **F6 Theorem 20 (Static Rejection of `/` on Integers)**:
    Fractional `/` on `(.tInt, .tInt)` is ALWAYS rejected statically regardless of non-zero proof. -/
theorem slash_illegal_on_ints_static (nz : Bool) :
    synthDivOp .realSlash .tInt .tInt nz = none := rfl

/-- **F6 Theorem 21 (Runtime Fail-Closed Rejection of `/` on Integers)**:
    Fractional `/` on any two integers `(a, b)` — even exact multiples like `6 / 2` — ALWAYS
    returns `.typeError`. -/
theorem slash_illegal_on_ints_runtime (a b : Int) :
    evalDivOp .realSlash (.vInt a) (.vInt b) =
      .typeError "`/` requires real operands; use `div` for integer division" := rfl

/-- **F6 Theorem 22 (Rejection of Integer `div` on Reals)**:
    Integer `div` on reals is rejected both statically and at runtime. -/
theorem int_div_illegal_on_reals (nz : Bool) (a b : RatVal) :
    synthDivOp .intDiv .tReal .tReal nz = none ∧
    evalDivOp .intDiv (.vRat a) (.vRat b) = .typeError "operator operand type mismatch" :=
  ⟨rfl, rfl⟩

/-- **F6 Theorem 23 (Integer `div` by Zero Yields `#divByZero`)**:
    Evaluating `a div 0` ALWAYS yields `.divByZero`. -/
theorem int_div_by_zero_yields_divByZero (a : Int) :
    evalDivOp .intDiv (.vInt a) (.vInt 0) = .divByZero := rfl

/-- **F6 Theorem 24 (Fractional `/` by Zero Yields `#divByZero`)**:
    Evaluating `a / b` whenever `b.num = 0` ALWAYS yields `.divByZero`. -/
theorem real_slash_by_zero_yields_divByZero (a b : RatVal) (hz : b.num = 0) :
    evalDivOp .realSlash (.vRat a) (.vRat b) = .divByZero := by
  simp [evalDivOp, hz]

/-- **F6 Theorem 25 (Exact Euclidean Division Law for `div` and `mod`)**:
    For all integers `a, b` with `b ≠ 0`, `Int.ediv` and `Int.emod` satisfy
    `b * (a.ediv b) + a.emod b = a`, `0 ≤ a.emod b`, and `a.emod b < b.natAbs`,
    matching the Zed runtime witnesses `7 div 2 = 3`, `-7 div 2 = -4`, and `-7 mod 5 = 3`. -/
theorem int_div_euclidean_identity (a b : Int) (hb : b ≠ 0) :
    (b * Int.ediv a b + Int.emod a b = a) ∧
    (0 ≤ Int.emod a b) ∧
    (Int.emod a b < (b.natAbs : Int)) ∧
    (Int.ediv 7 2 = 3) ∧
    (Int.ediv (-7) 2 = -4) ∧
    (Int.emod (-7) 5 = 3) := by
  refine ⟨Int.mul_ediv_add_emod a b, Int.emod_nonneg a hb, Int.emod_lt a hb,
          by decide, by decide, by decide⟩

/-- Helper: sign-normalized product `(if b < 0 then -1 else 1) * b = (b.natAbs : Int)`. -/
private theorem sgn_mul_self_eq_natAbs (b : Int) :
    (if b < 0 then (-1 : Int) else 1) * b = (b.natAbs : Int) := by
  split <;> rename_i h
  · omega
  · omega

/-- **F6 Theorem 26 (Exact Fractional Inversion for `/`)**:
    For any rationals `a, b` with `b.num ≠ 0`, `evalDivOp .realSlash (.vRat a) (.vRat b)` returns
    `.ok (.vRat q)` satisfying exact rational inversion `ratEq (ratMul q b) a` (proving `/` is
    exact fractional division, never integer truncation). -/
theorem real_slash_exact_inverse (a b : RatVal) (hb : b.num ≠ 0) :
    ∃ q : RatVal,
      evalDivOp .realSlash (.vRat a) (.vRat b) = .ok (.vRat q) ∧
      ratEq (ratMul q b) a := by
  refine ⟨ratDiv a b hb, by simp [evalDivOp, hb], ?_⟩
  unfold ratEq ratMul ratDiv
  dsimp only
  have hsgn : (if b.num < 0 then (-1 : Int) else 1) * b.num = (b.num.natAbs : Int) :=
    sgn_mul_self_eq_natAbs b.num
  have hcast : ((a.den * b.num.natAbs * b.den : Nat) : Int) =
      (a.den : Int) * (b.num.natAbs : Int) * (b.den : Int) := by
    simp [Int.natCast_mul]
  rw [hcast, ← hsgn]
  have hcomm :
      ((if b.num < 0 then (-1 : Int) else 1) * a.num * (b.den : Int) * b.num) * (a.den : Int) =
      a.num * ((a.den : Int) * ((if b.num < 0 then (-1 : Int) else 1) * b.num) * (b.den : Int)) := by
    have h1 : ∀ x y z w u : Int, x * y * z * w * u = y * (u * (x * w) * z) := by
      intro x y z w u
      calc
        x * y * z * w * u = (x * w) * (y * z * u) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm y, Int.mul_assoc,
              Int.mul_comm w, ← Int.mul_assoc, ← Int.mul_assoc]
          ac_rfl
        _ = y * (u * (x * w) * z) := by ac_rfl
    exact h1 _ _ _ _ _
  exact hcomm

/-- **F6 Theorem 27 (Full Type Safety + `#divByZero` Guard Soundness)**:
    Whenever `synthDivOp op ty1 ty2 nz = some rty`, `valHasTy v1 ty1`, `valHasTy v2 ty2`, and
    `(nz = true → isNonZeroDivisor op v2)`:
    1. `evalDivOp op v1 v2` NEVER produces `.typeError`.
    2. If `evalDivOp op v1 v2 = .ok v`, then `valHasTy v rty.core`.
    3. If `evalDivOp op v1 v2 = .divByZero`, then `rty.mayDivByZero = true` (so a statically
       proven non-zero divisor NEVER traps with `#divByZero`). -/
theorem type_safety_div_op_with_divByZero
    (op : DivOp) (ty1 ty2 : ScalarTy) (nz : Bool) (rty : ResultTy)
    (v1 v2 : RuntimeVal)
    (hsyn : synthDivOp op ty1 ty2 nz = some rty)
    (ht1 : valHasTy v1 ty1) (ht2 : valHasTy v2 ty2)
    (hnz : nz = true → isNonZeroDivisor op v2) :
    (∀ msg, evalDivOp op v1 v2 ≠ .typeError msg) ∧
    (∀ v, evalDivOp op v1 v2 = .ok v → valHasTy v rty.core) ∧
    (evalDivOp op v1 v2 = .divByZero → rty.mayDivByZero = true) := by
  cases op <;> cases ty1 <;> cases ty2 <;> simp [synthDivOp] at hsyn
  · -- .intDiv, .tInt, .tInt
    subst hsyn
    cases v1 <;> simp [valHasTy] at ht1
    cases v2 <;> simp [valHasTy] at ht2
    rename_i a b
    by_cases hb : b = 0
    · subst hb
      have hnzf : nz = false := by
        cases nz with
        | false => rfl
        | true =>
          have hcontra := hnz rfl
          simp [isNonZeroDivisor] at hcontra
      simp [evalDivOp, hnzf]
    · simp [evalDivOp, hb, valHasTy]
  · -- .intMod, .tInt, .tInt
    subst hsyn
    cases v1 <;> simp [valHasTy] at ht1
    cases v2 <;> simp [valHasTy] at ht2
    rename_i a b
    by_cases hb : b ≤ 0
    · have hnzf : nz = false := by
        cases nz with
        | false => rfl
        | true =>
          have hcontra := hnz rfl
          simp [isNonZeroDivisor] at hcontra
          omega
      simp [evalDivOp, hb, hnzf]
    · simp [evalDivOp, hb, valHasTy]
  · -- .realSlash, .tReal, .tReal
    subst hsyn
    cases v1 <;> simp [valHasTy] at ht1
    cases v2 <;> simp [valHasTy] at ht2
    rename_i a b
    by_cases hb : b.num = 0
    · have hnzf : nz = false := by
        cases nz with
        | false => rfl
        | true =>
          have hcontra := hnz rfl
          simp [isNonZeroDivisor] at hcontra
          exact False.elim (hcontra hb)
      simp [evalDivOp, hb, hnzf]
    · simp [evalDivOp, hb, valHasTy]

/-- Buggy F6 evaluator that conflates fractional `/` on integers with truncating `Int.ediv`. -/
def buggyConflateSlashEval (op : DivOp) (lhs rhs : RuntimeVal) : EvalOutcomeF6 :=
  match op, lhs, rhs with
  | .realSlash, .vInt a, .vInt b =>
    if b = 0 then .divByZero else .ok (.vInt (Int.ediv a b))
  | _, _, _ => evalDivOp op lhs rhs

/-- **Negative Control 4 (`F6` — Conflating `/` with Integer `div` Breaks Exactness)**:
    - `buggyConflateSlashEval` silently evaluates `7 / 2` to integer `3` (where `3 * 2 = 6 ≠ 7`,
      violating fractional inversion!) and `6 / 2` to integer `3`.
    - `evalDivOp` fails closed with `.typeError` on both `7 / 2` and `6 / 2`, while `7 div 2`
      produces `.ok (.vInt 3)` and exact rational `(7/1) / (2/1)` produces `7/2` whose product
      with `2/1` equals `7/1`. -/
theorem neg_ctrl_f6_conflating_slash_with_int_div :
    let r7 : RatVal := ⟨7, 1, by decide⟩
    let r2 : RatVal := ⟨2, 1, by decide⟩
    (match buggyConflateSlashEval .realSlash (.vInt 7) (.vInt 2) with
      | .ok (.vInt n) => n = 3 ∧ n * 2 ≠ 7
      | _ => False) ∧
    (evalDivOp .realSlash (.vInt 7) (.vInt 2) =
      .typeError "`/` requires real operands; use `div` for integer division") ∧
    (evalDivOp .realSlash (.vInt 6) (.vInt 2) =
      .typeError "`/` requires real operands; use `div` for integer division") ∧
    (match evalDivOp .intDiv (.vInt 7) (.vInt 2) with
      | .ok (.vInt n) => n = 3
      | _ => False) ∧
    (∃ q, evalDivOp .realSlash (.vRat r7) (.vRat r2) = .ok (.vRat q) ∧
          ratEq (ratMul q r2) r7) := by
  refine ⟨⟨rfl, by decide⟩, rfl, rfl, rfl,
          real_slash_exact_inverse ⟨7, 1, by decide⟩ ⟨2, 1, by decide⟩ (by decide)⟩

/-! ============================================================================
    Part 5: End-to-End Composition Theorem (F3 + F4 + F5 + F6)
    ============================================================================ -/

/-- **Master Composition Theorem (`CODEX_AUDIT.md` F3 + F4 + F5 + F6)**:
    Composes all four verified invariants simultaneously:
    1. **F3**: Every unrelated-span elaboration error fails closed (zero file-wide masking).
    2. **F4**: Interpreter telemetry satisfies `honestTelemetryInvariant` and native teardown
       rejects any leak (`liveAfter > 0`).
    3. **F5**: Every valid Unicode scalar stream round-trips losslessly through UTF-8 and
       escape encoding, and pattern normalization leaves quoted strings verbatim.
    4. **F6**: Integer `/` fails closed while well-typed `div`/`mod`/`/` preserve types and
       enforce `#divByZero` guard soundness. -/
theorem codex_f3_f4_f5_f6_elab_utf8_div_sound
    -- F3 inputs
    (genSpans : List Span) (badKind : String) (badSp : Span) (hnot : badSp ∉ genSpans)
    -- F4 inputs
    (entryMod : String) (resVal : Int) (ef en liveLeak : Nat) (hleak : 0 < liveLeak)
    -- F5 inputs
    (cps : List Nat) (hvalid : ∀ cp ∈ cps, isValidScalar cp = true) (strToks : List PatTok)
    -- F6 inputs
    (ia ib : Int)
    (op : DivOp) (ty1 ty2 : ScalarTy) (nz : Bool) (rty : ResultTy) (v1 v2 : RuntimeVal)
    (hsyn : synthDivOp op ty1 ty2 nz = some rty)
    (ht1 : valHasTy v1 ty1) (ht2 : valHasTy v2 ty2)
    (hnz : nz = true → isNonZeroDivisor op v2) :
    -- F3 conclusion
    finishCheckedElab genSpans (.error (.unsupportedExpr badKind badSp)) =
      .hardError (.unsupportedExpr badKind badSp) ∧
    -- F4 conclusion
    honestTelemetryInvariant (evalInterpHonest entryMod resVal) ∧
    evalNativeWithTeardown entryMod resVal ef en liveLeak =
      .error "Perceus heap leak detected" ∧
    -- F5 conclusion
    utf8DecodeAll (utf8EncodeScalars cps) = some cps ∧
    decodeEscSeq (encodeEscSeq cps) = cps ∧
    normalizeRegion (.quotedStr strToks) = .quotedStr strToks ∧
    -- F6 conclusion
    evalDivOp .realSlash (.vInt ia) (.vInt ib) =
      .typeError "`/` requires real operands; use `div` for integer division" ∧
    (∀ msg, evalDivOp op v1 v2 ≠ .typeError msg) ∧
    (∀ v, evalDivOp op v1 v2 = .ok v → valHasTy v rty.core) ∧
    (evalDivOp op v1 v2 = .divByZero → rty.mayDivByZero = true) := by
  have hts := type_safety_div_op_with_divByZero op ty1 ty2 nz rty v1 v2 hsyn ht1 ht2 hnz
  exact ⟨unrelated_span_never_masked genSpans badKind badSp hnot,
         eval_interp_honest_satisfies_invariant entryMod resVal,
         eval_native_rejects_any_leak entryMod resVal ef en liveLeak hleak,
         utf8_multibyte_stream_roundtrip cps hvalid,
         escape_decode_encode_roundtrip cps,
         rfl,
         slash_illegal_on_ints_runtime ia ib,
         hts.1, hts.2.1, hts.2.2⟩

/-! ============================================================================
    Part 6: Zero-Trust Kernel Foundations Audit (`#print axioms` on EVERY Theorem)
    ============================================================================ -/

#print axioms gen_spans_only_from_loop_or_for
#print axioms tolerated_elab_requires_exact_kind_and_gen_span
#print axioms non_expression_unsupported_never_masked
#print axioms unrelated_span_never_masked
#print axioms non_unsupported_elab_errors_always_hard
#print axioms checked_error_count_preserves_genuine_errors
#print axioms neg_ctrl_f3_file_wide_masking_hides_real_error
#print axioms eval_interp_honest_satisfies_invariant
#print axioms eval_native_teardown_satisfies_invariant
#print axioms eval_native_rejects_any_leak
#print axioms eval_identity_separates_distinct_modules
#print axioms eval_identity_separates_engines
#print axioms neg_ctrl_f4_synth_graph_violates_honest_telemetry
#print axioms utf8_scalar_roundtrip
#print axioms utf8_encode_scalar_nonempty
#print axioms utf8_decode_all_fuel_roundtrip
#print axioms utf8_multibyte_stream_roundtrip
#print axioms utf8_multibyte_exact_lengths
#print axioms escape_decode_encode_roundtrip
#print axioms escape_preserves_multibyte_intact
#print axioms unknown_escape_preserves_backslash
#print axioms normalize_leaves_strings_and_comments_verbatim
#print axioms normalize_idempotent
#print axioms neg_ctrl_f5_corrupt_utf8_escape_and_string_norm
#print axioms slash_illegal_on_ints_static
#print axioms slash_illegal_on_ints_runtime
#print axioms int_div_illegal_on_reals
#print axioms int_div_by_zero_yields_divByZero
#print axioms real_slash_by_zero_yields_divByZero
#print axioms int_div_euclidean_identity
#print axioms real_slash_exact_inverse
#print axioms type_safety_div_op_with_divByZero
#print axioms neg_ctrl_f6_conflating_slash_with_int_div
#print axioms codex_f3_f4_f5_f6_elab_utf8_div_sound

end ZedVerify.CodexF3F4F5F6ElabUtf8DivSound
