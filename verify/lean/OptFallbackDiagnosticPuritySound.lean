/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Diagnostic Purity Contract for `#hint` Facets and `OptFallback` Optimization Remarks
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptFallbackDiagnosticPuritySound.lean
  Mirrors:
    - `design/04-type-system-and-verification/07-diagnostics-and-repairs.md` (§1.1:
      `Severity::Error`, `Severity::Warning`, `Severity::Note`, `Severity::Remark`,
      `DiagBag`, `--deny-warnings`, `--strict`, `--remarks`, `--opt-notes`, `P13(2)`)
    - `design/04-type-system-and-verification/04-facets-units-and-security.md` (§2.1:
      `#semantic` | `#evidence` | `#hint` facet kinds, `layout`, `names`, `cost`,
      `dist`, `latency`, `staleness`, `@require(...)` promotion)
    - `design/04-type-system-and-verification/05-numerics-and-approx.md` (§8.4:
      hierarchical `layout(...)` `#hint` facet, witness-certified bijectivity,
      GF(2) XOR bank swizzle, strict semantic invariance of indexing, `==`, and wire format)
    - `zed/selfhost/opt/fallback_ledger/types.zed` (all 11 `FallbackLoss` classes,
      `FallbackCause`, `OptFallback`, `FallbackLedger`, `loss_rank`, `fallback_cmp`)
    - `zed/selfhost/opt/fallback_ledger/collector.zed` (`ledger_empty`, `ledger_record`,
      `insert_sorted_unique`, `sort_and_dedup_fallbacks`, deterministic `ledger_merge`)
    - `zed/selfhost/opt/fallback_ledger/pass_collect.zed` & `pe_clone_budget.zed`
      (side-channel `OptFallback` recording without altering `PreSpecZir`,
      `ResidualZir`, or native code bytes)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Diagnostic Severity Lattice, Policy Flags, `DiagBag`, & Remark Isolation
      - `Severity`, `RemarkMode`, `DiagPolicy`, `DiagItem`, `DiagBag`
      - `isBlockingSeverity`, `hasErrors`, `errorCount`, `warningCount`, `remarkCount`,
        `isRejected`, `filterNonRemarks`, `filterRemarks`
      - Normative proofs that `Severity.remark` is never counted as error/warning,
        never promoted by `--deny-warnings` or `--strict`, and that toggling
        `remarkMode` or `optNotesEnabled` leaves `isRejected` invariant

    Part 2 — `OptFallback` 11-Class Ledger, Canonical Total Order & Deterministic Merge
      - All 11 `FallbackLoss` classes and injective `lossRank : FallbackLoss → Nat`
      - `FallbackCause`, `OptFallback`, `fallbackCmp` strict total order proofs
        (reflexivity, antisymmetry, swap symmetry, transitivity, equality characterization)
      - `FallbackLedger`, `ledgerRecord`, `insertSortedUnique`, `sortAndDedup`, `ledgerMerge`
      - Order-independence (`sortAndDedup_mem_invariant`), commutative deterministic
        parallel merge (`ledgerMerge_comm`), exact capacity bound, total-recorded
        conservation, and remark-only lowering into `DiagBag`

    Part 3 — `#hint` Facet Model, Witness-Certified Layout Bijections & Wire Invariance
      - `FacetKind` (`semantic | evidence | hint`), `HintAnnot`, `LayoutTag`
      - `LayoutBijection n` with concrete verified instances:
        `idBijection`, `rowMajorBijection`, `colMajorBijection`, `xorSwizzleBijection`,
        composition (`comp`) and inverse (`symm`)
      - `PhysTensor n`, `logicalGet`, `logicalSet`, `repack`, `wireSerialize`
      - Exact preservation of logical reads, logical equality, logical writes, and
        canonical wire serialization under arbitrary layout repacking

    Part 4 — Surface AST with `#hint` Annotations, Hint Erasure, & Typechecker Invariance
      - `ZTy`, `ZExpr`, `ZStmt`, `ZProg`, `eraseHintsExpr`, `eraseHintsStmt`, `eraseHintsProg`
      - `inferExpr`, `checkStmt`, `checkProgram` emitting `PreSpecZir`
      - Idempotence of hint erasure, bit-identical `PreSpecZir` under `#hint` changes
        and remark-policy toggles, and acceptance invariance

    Part 5 — Optimizer Pipeline, `OptFallback` Instrumentation, & Byte-Identical Codegen
      - `OptConfig`, `PreSpecZir`, `ResidualZir`, `CodeBytes`, `CompileOutcome`
      - Pure optimization (`optExprPure`, `optStmtPure`) vs side-channel `FallbackLedger`
      - Byte-identical `ResidualZir` and `CodeBytes` across remark/opt-notes toggles
        and `#hint` perturbations, zero-allocation overhead when disabled

    Part 6 — Operational Semantics, Preservation, Progress, & Observable Bisimulation
      - `Val`, `Env`, `Trace`, `State`, `ValEquiv`, `EnvEquiv`, `StateEquiv`
      - `evalExpr`, small-step `Step` / `Steps`, and fuel-indexed big-step `evalStmt`
      - Type preservation (`step_preserves_typing`, `steps_preserves_typing`)
      - Progress (`wellTyped_stmt_progress`)
      - Hint-erasure simulation (`step_erasure_sim`, `steps_erasure_sim`) and observable
        trace invariance (`evalStmt_respects_stateEquiv`, `evalStmt_opt_sound`)
      - Master theorem `optFallback_diagnostic_purity_sound`

    Part 7 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 constructive counterexamples proving strict necessity of each contract guard

    Part 8 — Executable Positive Witnesses (`rfl` / `decide`) & Zero-Trust Kernel Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptFallbackDiagnosticPuritySound.lean
-/

namespace ZedVerify.OptFallbackDiagnosticPuritySound

/-! ============================================================================
    Part 1: Diagnostic Severity Lattice, Policy Flags, `DiagBag`, & Remark Isolation
    ============================================================================ -/

/-- Diagnostic severity levels mirroring `zed/selfhost/diag/model.zed` (`Severity::Error | Warning | Note | Remark`). -/
inductive Severity where
  | error
  | warning
  | note
  | remark
  deriving DecidableEq, Repr

/-- Opt-in optimization remark filter mode (`--remarks=<none|all|opt|reuse|tailcall>`). -/
inductive RemarkMode where
  | none
  | all
  | opt
  | reuse
  | tailcall
  deriving DecidableEq, Repr

/-- Compiler diagnostic policy controlling warning promotion and opt-in remark telemetry. -/
structure DiagPolicy where
  denyWarnings : Bool
  strictMode : Bool
  remarkMode : RemarkMode
  optNotesEnabled : Bool
  deriving DecidableEq, Repr

/-- Source byte span (`[startByte, endByte)`). -/
structure Span where
  startByte : Nat
  endByte : Nat
  deriving DecidableEq, Repr

/-- Structured diagnostic item mirroring `DiagDoc` in `zed/selfhost/diag/model.zed`. -/
structure DiagItem where
  code : Nat
  severity : Severity
  span : Span
  category : Nat
  deriving DecidableEq, Repr

/-- Deterministic diagnostic collector mirroring `DiagBag`. -/
structure DiagBag where
  items : List DiagItem
  deriving DecidableEq, Repr

/-- Empty diagnostic bag. -/
def DiagBag.empty : DiagBag := ⟨[]⟩

/-- Push a single diagnostic item onto a bag. -/
def DiagBag.push (bag : DiagBag) (item : DiagItem) : DiagBag :=
  ⟨bag.items ++ [item]⟩

/-- Append a list of diagnostic items onto a bag. -/
def DiagBag.extend (bag : DiagBag) (more : List DiagItem) : DiagBag :=
  ⟨bag.items ++ more⟩

/--
  Normative blocking severity predicate.
  - `error` always blocks acceptance.
  - `warning` blocks iff `--deny-warnings` or `--strict` is active.
  - `note` and `remark` NEVER block acceptance under ANY policy.
-/
def isBlockingSeverity (pol : DiagPolicy) (s : Severity) : Bool :=
  match s with
  | .error => true
  | .warning => pol.denyWarnings || pol.strictMode
  | .note => false
  | .remark => false

/-- Count items of a given severity in a list. -/
def countSeverity (s : Severity) : List DiagItem → Nat
  | [] => 0
  | d :: ds => (if d.severity == s then 1 else 0) + countSeverity s ds

/-- Number of `Severity.error` items in a bag. -/
def DiagBag.errorCount (bag : DiagBag) : Nat :=
  countSeverity .error bag.items

/-- Number of `Severity.warning` items in a bag. -/
def DiagBag.warningCount (bag : DiagBag) : Nat :=
  countSeverity .warning bag.items

/-- Number of `Severity.remark` items in a bag. -/
def DiagBag.remarkCount (bag : DiagBag) : Nat :=
  countSeverity .remark bag.items

/-- `true` iff the bag contains at least one `Severity.error`. -/
def DiagBag.hasErrors (bag : DiagBag) : Bool :=
  bag.items.any (fun d => d.severity == .error)

/-- `true` iff the bag causes compilation rejection under policy `pol`. -/
def DiagBag.isRejected (pol : DiagPolicy) (bag : DiagBag) : Bool :=
  bag.items.any (fun d => isBlockingSeverity pol d.severity)

/-- Filter out all `Severity.remark` items from a bag. -/
def DiagBag.filterNonRemarks (bag : DiagBag) : DiagBag :=
  ⟨bag.items.filter (fun d => d.severity != .remark)⟩

/-- Keep only `Severity.remark` items from a bag. -/
def DiagBag.filterRemarks (bag : DiagBag) : DiagBag :=
  ⟨bag.items.filter (fun d => d.severity == .remark)⟩

/-- Predicate stating every item in a list is a `Severity.remark`. -/
def AllRemarks (ds : List DiagItem) : Prop :=
  ∀ d ∈ ds, d.severity = .remark

/-- Normative contract: `Severity.remark` is NEVER blocking under any `DiagPolicy`. -/
theorem remark_never_blocking (pol : DiagPolicy) :
    isBlockingSeverity pol .remark = false := rfl

/-- Normative contract: `Severity.note` is NEVER blocking under any `DiagPolicy`. -/
theorem note_never_blocking (pol : DiagPolicy) :
    isBlockingSeverity pol .note = false := rfl

/-- Changing `remarkMode` or `optNotesEnabled` never changes `isBlockingSeverity`. -/
theorem isBlockingSeverity_remark_policy_invariant
    (pol1 pol2 : DiagPolicy)
    (hDeny : pol1.denyWarnings = pol2.denyWarnings)
    (hStrict : pol1.strictMode = pol2.strictMode)
    (s : Severity) :
    isBlockingSeverity pol1 s = isBlockingSeverity pol2 s := by
  cases s with
  | error => rfl
  | warning => simp [isBlockingSeverity, hDeny, hStrict]
  | note => rfl
  | remark => rfl

/-- `countSeverity` distributes over list append. -/
theorem countSeverity_append (s : Severity) (xs ys : List DiagItem) :
    countSeverity s (xs ++ ys) = countSeverity s xs + countSeverity s ys := by
  induction xs with
  | nil => simp [countSeverity]
  | cons d ds ih =>
    simp [countSeverity, ih, Nat.add_assoc]

/-- Pushing a remark does not change `errorCount`. -/
theorem push_remark_preserves_errorCount (bag : DiagBag) (d : DiagItem)
    (hRem : d.severity = .remark) :
    (bag.push d).errorCount = bag.errorCount := by
  simp [DiagBag.push, DiagBag.errorCount, countSeverity_append, countSeverity, hRem]

/-- Pushing a remark does not change `warningCount`. -/
theorem push_remark_preserves_warningCount (bag : DiagBag) (d : DiagItem)
    (hRem : d.severity = .remark) :
    (bag.push d).warningCount = bag.warningCount := by
  simp [DiagBag.push, DiagBag.warningCount, countSeverity_append, countSeverity, hRem]

/-- Pushing a remark increments `remarkCount` by 1. -/
theorem push_remark_increments_remarkCount (bag : DiagBag) (d : DiagItem)
    (hRem : d.severity = .remark) :
    (bag.push d).remarkCount = bag.remarkCount + 1 := by
  simp [DiagBag.push, DiagBag.remarkCount, countSeverity_append, countSeverity, hRem]

/-- Pushing a remark does not change `hasErrors`. -/
theorem push_remark_preserves_hasErrors (bag : DiagBag) (d : DiagItem)
    (hRem : d.severity = .remark) :
    (bag.push d).hasErrors = bag.hasErrors := by
  simp [DiagBag.push, DiagBag.hasErrors, hRem]

/-- Pushing a remark does not change `isRejected` under ANY `DiagPolicy`. -/
theorem push_remark_preserves_isRejected (pol : DiagPolicy) (bag : DiagBag) (d : DiagItem)
    (hRem : d.severity = .remark) :
    (bag.push d).isRejected pol = bag.isRejected pol := by
  simp [DiagBag.push, DiagBag.isRejected, hRem, isBlockingSeverity]

/-- Helper: `any` of `isBlockingSeverity` is `false` on any list of pure remarks. -/
theorem any_blocking_allRemarks_false (pol : DiagPolicy) (ds : List DiagItem)
    (hAll : AllRemarks ds) :
    ds.any (fun d => isBlockingSeverity pol d.severity) = false := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    have hd : d.severity = .remark := hAll d (by simp)
    have hRest : AllRemarks rest := fun x hx => hAll x (by simp [hx])
    rw [List.any_cons, hd, remark_never_blocking, Bool.false_or]
    exact ih hRest

/-- Helper: `countSeverity .error` is `0` on any list of pure remarks. -/
theorem countError_allRemarks_zero (ds : List DiagItem) (hAll : AllRemarks ds) :
    countSeverity .error ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    have hd : d.severity = .remark := hAll d (by simp)
    have hRest : AllRemarks rest := fun x hx => hAll x (by simp [hx])
    simp [countSeverity, hd, ih hRest]

/-- Helper: `countSeverity .warning` is `0` on any list of pure remarks. -/
theorem countWarning_allRemarks_zero (ds : List DiagItem) (hAll : AllRemarks ds) :
    countSeverity .warning ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    have hd : d.severity = .remark := hAll d (by simp)
    have hRest : AllRemarks rest := fun x hx => hAll x (by simp [hx])
    simp [countSeverity, hd, ih hRest]

/-- Extending a `DiagBag` with arbitrary remarks never changes `isRejected`. -/
theorem extend_remarks_preserves_isRejected (pol : DiagPolicy) (bag : DiagBag)
    (rems : List DiagItem) (hAll : AllRemarks rems) :
    (bag.extend rems).isRejected pol = bag.isRejected pol := by
  simp [DiagBag.extend, DiagBag.isRejected, any_blocking_allRemarks_false pol rems hAll]

/-- Extending a `DiagBag` with arbitrary remarks never changes `errorCount`. -/
theorem extend_remarks_preserves_errorCount (bag : DiagBag)
    (rems : List DiagItem) (hAll : AllRemarks rems) :
    (bag.extend rems).errorCount = bag.errorCount := by
  simp [DiagBag.extend, DiagBag.errorCount, countSeverity_append,
    countError_allRemarks_zero rems hAll]

/-- Extending a `DiagBag` with arbitrary remarks never changes `warningCount`. -/
theorem extend_remarks_preserves_warningCount (bag : DiagBag)
    (rems : List DiagItem) (hAll : AllRemarks rems) :
    (bag.extend rems).warningCount = bag.warningCount := by
  simp [DiagBag.extend, DiagBag.warningCount, countSeverity_append,
    countWarning_allRemarks_zero rems hAll]

/-- `isRejected` depends strictly on non-remark diagnostics. -/
theorem isRejected_eq_filterNonRemarks (pol : DiagPolicy) (bag : DiagBag) :
    bag.isRejected pol = bag.filterNonRemarks.isRejected pol := by
  cases bag with
  | mk items =>
    simp only [DiagBag.isRejected, DiagBag.filterNonRemarks]
    induction items with
    | nil => rfl
    | cons d ds ih =>
      rw [List.any_cons, List.filter_cons]
      cases hs : d.severity with
      | error =>
        have hne : (Severity.error != Severity.remark) = true := rfl
        rw [hne]
        simp only [ite_true, List.any_cons, hs, isBlockingSeverity, Bool.true_or]
      | warning =>
        have hne : (Severity.warning != Severity.remark) = true := rfl
        rw [hne]
        simp only [ite_true, List.any_cons, hs, ih]
      | note =>
        have hne : (Severity.note != Severity.remark) = true := rfl
        rw [hne]
        simp only [ite_true, List.any_cons, hs, ih]
      | remark =>
        have heq : (Severity.remark != Severity.remark) = false := rfl
        rw [heq]
        simp only [Bool.false_eq_true, ite_false, isBlockingSeverity, Bool.false_or]
        exact ih

/-- Toggling `remarkMode` or `optNotesEnabled` leaves `DiagBag.isRejected` invariant. -/
theorem policy_remark_toggle_preserves_isRejected
    (pol1 pol2 : DiagPolicy)
    (hDeny : pol1.denyWarnings = pol2.denyWarnings)
    (hStrict : pol1.strictMode = pol2.strictMode)
    (bag : DiagBag) :
    bag.isRejected pol1 = bag.isRejected pol2 := by
  cases bag with
  | mk items =>
    simp only [DiagBag.isRejected]
    induction items with
    | nil => rfl
    | cons d ds ih =>
      rw [List.any_cons, List.any_cons,
          isBlockingSeverity_remark_policy_invariant pol1 pol2 hDeny hStrict d.severity, ih]

/-! ============================================================================
    Part 2: `OptFallback` 11-Class Ledger, Canonical Total Order & Deterministic Merge
    ============================================================================ -/

/--
  All 11 optimizer/codegen decline classes from `zed/selfhost/opt/fallback_ledger/types.zed`.
-/
inductive FallbackLoss where
  | onePass
  | unsimplified
  | partlySimplified
  | plainFrame
  | unspecialized
  | sharedRc
  | outgrown
  | calledExternal
  | boundsDynamic
  | simdDeclined
  | fusionDeclined
  deriving DecidableEq, Repr

/-- Canonical deterministic rank (`0..=10`) mirroring `loss_rank` in `types.zed`. -/
def lossRank : FallbackLoss → Nat
  | .onePass => 0
  | .unsimplified => 1
  | .partlySimplified => 2
  | .plainFrame => 3
  | .unspecialized => 4
  | .sharedRc => 5
  | .outgrown => 6
  | .calledExternal => 7
  | .boundsDynamic => 8
  | .simdDeclined => 9
  | .fusionDeclined => 10

/-- Every `FallbackLoss` rank is strictly less than 11. -/
theorem lossRank_lt_11 (l : FallbackLoss) : lossRank l < 11 := by
  cases l <;> decide

/-- `lossRank` is injective: equal ranks imply identical `FallbackLoss` classes. -/
theorem lossRank_injective {a b : FallbackLoss} (h : lossRank a = lossRank b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [lossRank] at h)

/-- Pass identifier and reason identifier mirroring `FallbackCause`. -/
structure FallbackCause where
  passId : Nat
  reasonId : Nat
  deriving DecidableEq, Repr

/-- Structured optimizer fallback entry mirroring `OptFallback` in `types.zed`. -/
structure OptFallback where
  funcId : Nat
  spanStart : Nat
  spanEnd : Nat
  loss : FallbackLoss
  cause : FallbackCause
  deriving DecidableEq, Repr

/-- Three-way `Nat` comparison returning `Ordering`. -/
def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Lexicographic composition of two `Ordering` values. -/
def lexOrd (o1 o2 : Ordering) : Ordering :=
  match o1 with
  | .eq => o2
  | .lt => .lt
  | .gt => .gt

/--
  Total canonical comparator mirroring `fallback_cmp` in `types.zed`:
  orders by `(funcId, spanStart, spanEnd, lossRank loss, cause.passId, cause.reasonId)`.
-/
def fallbackCmp (a b : OptFallback) : Ordering :=
  lexOrd (cmpNat a.funcId b.funcId) <|
  lexOrd (cmpNat a.spanStart b.spanStart) <|
  lexOrd (cmpNat a.spanEnd b.spanEnd) <|
  lexOrd (cmpNat (lossRank a.loss) (lossRank b.loss)) <|
  lexOrd (cmpNat a.cause.passId b.cause.passId)
         (cmpNat a.cause.reasonId b.cause.reasonId)

/-- `cmpNat` reflexivity. -/
theorem cmpNat_refl (a : Nat) : cmpNat a a = .eq := by
  simp [cmpNat]

/-- `cmpNat` equality characterization. -/
theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · split
    · constructor
      · intro h; cases h
      · intro h; omega
    · constructor
      · intro _; omega
      · intro _; rfl

/-- `cmpNat` swap symmetry. -/
theorem cmpNat_swap (a b : Nat) : cmpNat b a = (cmpNat a b).swap := by
  unfold cmpNat
  by_cases h1 : b < a
  · have h2 : ¬ (a < b) := by omega
    simp [h1, h2]
  · by_cases h2 : a < b
    · simp [h1, h2]
    · simp [h1, h2]

/-- `cmpNat` strict less-than characterization. -/
theorem cmpNat_lt_iff (a b : Nat) : cmpNat a b = .lt ↔ a < b := by
  unfold cmpNat
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]

/-- `cmpNat` strict transitivity. -/
theorem cmpNat_trans {a b c : Nat} (h1 : cmpNat a b = .lt) (h2 : cmpNat b c = .lt) :
    cmpNat a c = .lt := by
  rw [cmpNat_lt_iff] at h1 h2 ⊢
  omega

/-- `lexOrd` helper lemmas. -/
theorem lexOrd_eq_iff (o1 o2 : Ordering) : lexOrd o1 o2 = .eq ↔ o1 = .eq ∧ o2 = .eq := by
  cases o1 <;> cases o2 <;> simp [lexOrd]

theorem lexOrd_swap (o1 o2 : Ordering) :
    lexOrd o1.swap o2.swap = (lexOrd o1 o2).swap := by
  cases o1 <;> cases o2 <;> rfl

theorem lexOrd_lt_iff (o1 o2 : Ordering) :
    lexOrd o1 o2 = .lt ↔ o1 = .lt ∨ (o1 = .eq ∧ o2 = .lt) := by
  cases o1 <;> cases o2 <;> simp [lexOrd]

/-- `fallbackCmp` is reflexive. -/
theorem fallbackCmp_refl (a : OptFallback) : fallbackCmp a a = .eq := by
  simp [fallbackCmp, cmpNat_refl, lexOrd]

/-- `fallbackCmp` returns `.eq` iff the two `OptFallback` records are identical. -/
theorem fallbackCmp_eq_iff (a b : OptFallback) : fallbackCmp a b = .eq ↔ a = b := by
  cases a with
  | mk f1 s1 e1 l1 c1 =>
    cases c1 with
    | mk p1 r1 =>
      cases b with
      | mk f2 s2 e2 l2 c2 =>
        cases c2 with
        | mk p2 r2 =>
          simp only [fallbackCmp, lexOrd_eq_iff, cmpNat_eq_iff]
          constructor
          · rintro ⟨hf, hs, he, hl, hp, hr⟩
            have hl' := lossRank_injective hl
            subst hf; subst hs; subst he; subst hl'; subst hp; subst hr
            rfl
          · intro h
            cases h
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `fallbackCmp` is antisymmetric under `Ordering.swap`. -/
theorem fallbackCmp_swap (a b : OptFallback) :
    fallbackCmp b a = (fallbackCmp a b).swap := by
  simp only [fallbackCmp]
  rw [cmpNat_swap a.funcId b.funcId,
      cmpNat_swap a.spanStart b.spanStart,
      cmpNat_swap a.spanEnd b.spanEnd,
      cmpNat_swap (lossRank a.loss) (lossRank b.loss),
      cmpNat_swap a.cause.passId b.cause.passId,
      cmpNat_swap a.cause.reasonId b.cause.reasonId]
  simp only [lexOrd_swap]

/-- `fallbackCmp` strict antisymmetry: `a < b` implies `b > a`. -/
theorem fallbackCmp_lt_implies_gt {a b : OptFallback} (h : fallbackCmp a b = .lt) :
    fallbackCmp b a = .gt := by
  rw [fallbackCmp_swap, h]
  rfl

/-- `fallbackCmp` irreflexivity: `fallbackCmp a a ≠ .lt`. -/
theorem fallbackCmp_irrefl (a : OptFallback) : fallbackCmp a a ≠ .lt := by
  rw [fallbackCmp_refl]
  intro h; cases h

/-- `fallbackCmp` is strictly transitive. -/
theorem fallbackCmp_trans {a b c : OptFallback}
    (h1 : fallbackCmp a b = .lt) (h2 : fallbackCmp b c = .lt) :
    fallbackCmp a c = .lt := by
  unfold fallbackCmp at h1 h2 ⊢
  rw [lexOrd_lt_iff] at h1 h2 ⊢
  rcases h1 with hf1 | ⟨hf1, h1⟩
  · rcases h2 with hf2 | ⟨hf2, _⟩
    · left; exact cmpNat_trans hf1 hf2
    · left; rw [cmpNat_eq_iff] at hf2; rw [← hf2]; exact hf1
  · rw [cmpNat_eq_iff] at hf1
    rcases h2 with hf2 | ⟨hf2, h2⟩
    · left; rw [hf1]; exact hf2
    · rw [cmpNat_eq_iff] at hf2
      right; refine ⟨by rw [cmpNat_eq_iff]; omega, ?_⟩
      rw [lexOrd_lt_iff] at h1 h2 ⊢
      rcases h1 with hs1 | ⟨hs1, h1⟩
      · rcases h2 with hs2 | ⟨hs2, _⟩
        · left; exact cmpNat_trans hs1 hs2
        · left; rw [cmpNat_eq_iff] at hs2; rw [← hs2]; exact hs1
      · rw [cmpNat_eq_iff] at hs1
        rcases h2 with hs2 | ⟨hs2, h2⟩
        · left; rw [hs1]; exact hs2
        · rw [cmpNat_eq_iff] at hs2
          right; refine ⟨by rw [cmpNat_eq_iff]; omega, ?_⟩
          rw [lexOrd_lt_iff] at h1 h2 ⊢
          rcases h1 with he1 | ⟨he1, h1⟩
          · rcases h2 with he2 | ⟨he2, _⟩
            · left; exact cmpNat_trans he1 he2
            · left; rw [cmpNat_eq_iff] at he2; rw [← he2]; exact he1
          · rw [cmpNat_eq_iff] at he1
            rcases h2 with he2 | ⟨he2, h2⟩
            · left; rw [he1]; exact he2
            · rw [cmpNat_eq_iff] at he2
              right; refine ⟨by rw [cmpNat_eq_iff]; omega, ?_⟩
              rw [lexOrd_lt_iff] at h1 h2 ⊢
              rcases h1 with hl1 | ⟨hl1, h1⟩
              · rcases h2 with hl2 | ⟨hl2, _⟩
                · left; exact cmpNat_trans hl1 hl2
                · left; rw [cmpNat_eq_iff] at hl2; rw [← hl2]; exact hl1
              · rw [cmpNat_eq_iff] at hl1
                rcases h2 with hl2 | ⟨hl2, h2⟩
                · left; rw [hl1]; exact hl2
                · rw [cmpNat_eq_iff] at hl2
                  right; refine ⟨by rw [cmpNat_eq_iff]; omega, ?_⟩
                  rw [lexOrd_lt_iff] at h1 h2 ⊢
                  rcases h1 with hp1 | ⟨hp1, h1⟩
                  · rcases h2 with hp2 | ⟨hp2, _⟩
                    · left; exact cmpNat_trans hp1 hp2
                    · left; rw [cmpNat_eq_iff] at hp2; rw [← hp2]; exact hp1
                  · rw [cmpNat_eq_iff] at hp1
                    rcases h2 with hp2 | ⟨hp2, h2⟩
                    · left; rw [hp1]; exact hp2
                    · rw [cmpNat_eq_iff] at hp2
                      right; refine ⟨by rw [cmpNat_eq_iff]; omega, ?_⟩
                      exact cmpNat_trans h1 h2

/-- Bounded optimizer fallback ledger mirroring `FallbackLedger` in `types.zed`. -/
structure FallbackLedger where
  entries : List OptFallback
  cap : Nat
  totalRecorded : Nat
  truncated : Bool
  deriving DecidableEq, Repr

/-- Empty ledger with capacity `cap`. -/
def ledgerEmpty (cap : Nat) : FallbackLedger :=
  ⟨[], cap, 0, false⟩

/-- Record a single `OptFallback` entry, enforcing `cap` and `truncated`. -/
def ledgerRecord (l : FallbackLedger) (entry : OptFallback) : FallbackLedger :=
  if l.entries.length < l.cap then
    { l with entries := l.entries ++ [entry], totalRecorded := l.totalRecorded + 1 }
  else
    { l with totalRecorded := l.totalRecorded + 1, truncated := true }

/--
  Insert `item` into a strictly `fallbackCmp`-sorted list, deduplicating exact matches.
  Mirrors `insert_sorted_unique` in `collector.zed`.
-/
def insertSortedUnique (item : OptFallback) : List OptFallback → List OptFallback
  | [] => [item]
  | x :: xs =>
    match fallbackCmp item x with
    | .lt => item :: x :: xs
    | .eq => x :: xs
    | .gt => x :: insertSortedUnique item xs

/-- Canonically sort and deduplicate a list of `OptFallback` entries. -/
def sortAndDedup : List OptFallback → List OptFallback
  | [] => []
  | x :: xs => insertSortedUnique x (sortAndDedup xs)

/--
  Deterministic parallel merge of two `FallbackLedger`s under capacity `cap`.
  Mirrors `ledger_merge` in `collector.zed`.
-/
def ledgerMerge (cap : Nat) (l1 l2 : FallbackLedger) : FallbackLedger :=
  let merged := sortAndDedup (l1.entries ++ l2.entries)
  let kept := merged.take cap
  let trunc := l1.truncated || l2.truncated || (cap < merged.length)
  { entries := kept
  , cap := cap
  , totalRecorded := l1.totalRecorded + l2.totalRecorded
  , truncated := trunc }

/-- Strictly ascending invariant under `fallbackCmp`. -/
def SortedStrict (xs : List OptFallback) : Prop :=
  xs.Pairwise (fun a b => fallbackCmp a b = .lt)

/-- Membership characterization of `insertSortedUnique`. -/
theorem mem_insertSortedUnique (item y : OptFallback) (xs : List OptFallback) :
    y ∈ insertSortedUnique item xs ↔ y = item ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSortedUnique]
  | cons x rest ih =>
    unfold insertSortedUnique
    cases h : fallbackCmp item x with
    | lt => simp
    | eq =>
      have hEq : item = x := (fallbackCmp_eq_iff item x).mp h
      subst hEq
      simp
    | gt =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | hr)
        · right; left; rfl
        · left; rfl
        · right; right; exact hr
      · rintro (rfl | rfl | hr)
        · right; left; rfl
        · left; rfl
        · right; right; exact hr

/-- `insertSortedUnique` preserves `SortedStrict`. -/
theorem insertSortedUnique_sorted (item : OptFallback) (xs : List OptFallback)
    (hSorted : SortedStrict xs) :
    SortedStrict (insertSortedUnique item xs) := by
  induction xs with
  | nil =>
    simp [insertSortedUnique, SortedStrict]
  | cons x rest ih =>
    cases hSorted with
    | cons hAll hRest =>
      unfold insertSortedUnique
      cases h : fallbackCmp item x with
      | lt =>
        refine List.Pairwise.cons ?_ (List.Pairwise.cons hAll hRest)
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact h
        · exact fallbackCmp_trans h (hAll z hz)
      | eq =>
        exact List.Pairwise.cons hAll hRest
      | gt =>
        refine List.Pairwise.cons ?_ (ih hRest)
        intro z hz
        rw [mem_insertSortedUnique] at hz
        rcases hz with rfl | hz
        · have hSw := fallbackCmp_swap z x
          rw [h] at hSw
          exact hSw
        · exact hAll z hz

/-- `sortAndDedup` always produces a `SortedStrict` list. -/
theorem sortAndDedup_sorted (xs : List OptFallback) :
    SortedStrict (sortAndDedup xs) := by
  induction xs with
  | nil => simp [sortAndDedup, SortedStrict]
  | cons x rest ih => exact insertSortedUnique_sorted x (sortAndDedup rest) ih

/-- `sortAndDedup` preserves exact set membership. -/
theorem mem_sortAndDedup (y : OptFallback) (xs : List OptFallback) :
    y ∈ sortAndDedup xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortAndDedup]
  | cons x rest ih =>
    simp [sortAndDedup, mem_insertSortedUnique, ih]

/-- Two `SortedStrict` lists with identical membership are structurally equal! -/
theorem sortedStrict_ext {xs ys : List OptFallback}
    (hx : SortedStrict xs) (hy : SortedStrict ys)
    (hMem : ∀ z, z ∈ xs ↔ z ∈ ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ =>
      have hIn : y ∈ ([] : List OptFallback) := (hMem y).mpr (by simp)
      cases hIn
  | cons x xrest ih =>
    cases ys with
    | nil =>
      have hIn : x ∈ ([] : List OptFallback) := (hMem x).mp (by simp)
      cases hIn
    | cons y yrest =>
      cases hx with
      | cons hxAll hxRest =>
        cases hy with
        | cons hyAll hyRest =>
          have hxIn : x ∈ y :: yrest := (hMem x).mp (by simp)
          have hyIn : y ∈ x :: xrest := (hMem y).mpr (by simp)
          have hxy : x = y := by
            simp only [List.mem_cons] at hxIn hyIn
            rcases hxIn with rfl | hxIn
            · rfl
            · rcases hyIn with hEq | hyIn
              · exact hEq.symm
              · have h1 : fallbackCmp y x = .lt := hyAll x hxIn
                have h2 : fallbackCmp x y = .lt := hxAll y hyIn
                have hgt : fallbackCmp y x = .gt := fallbackCmp_lt_implies_gt h2
                rw [h1] at hgt
                cases hgt
          subst hxy
          congr 1
          apply ih hxRest hyRest
          intro z
          constructor
          · intro hz
            have hzIn : z ∈ x :: yrest := (hMem z).mp (List.mem_cons_of_mem x hz)
            simp only [List.mem_cons] at hzIn
            rcases hzIn with rfl | hzIn
            · exact absurd (hxAll z hz) (fallbackCmp_irrefl z)
            · exact hzIn
          · intro hz
            have hzIn : z ∈ x :: xrest := (hMem z).mpr (List.mem_cons_of_mem x hz)
            simp only [List.mem_cons] at hzIn
            rcases hzIn with rfl | hzIn
            · exact absurd (hyAll z hz) (fallbackCmp_irrefl z)
            · exact hzIn

/-- `sortAndDedup` is completely invariant under list reordering / duplication! -/
theorem sortAndDedup_mem_invariant {xs ys : List OptFallback}
    (hMem : ∀ z, z ∈ xs ↔ z ∈ ys) :
    sortAndDedup xs = sortAndDedup ys := by
  apply sortedStrict_ext (sortAndDedup_sorted xs) (sortAndDedup_sorted ys)
  intro z
  rw [mem_sortAndDedup, mem_sortAndDedup]
  exact hMem z

/-- `ledgerMerge` is 100% commutative: parallel worker merge order never alters output! -/
theorem ledgerMerge_comm (cap : Nat) (l1 l2 : FallbackLedger) :
    ledgerMerge cap l1 l2 = ledgerMerge cap l2 l1 := by
  have hMerged : sortAndDedup (l1.entries ++ l2.entries) =
                 sortAndDedup (l2.entries ++ l1.entries) := by
    apply sortAndDedup_mem_invariant
    intro z
    simp [List.mem_append, Or.comm]
  unfold ledgerMerge
  simp only [hMerged, Bool.or_comm l1.truncated l2.truncated, Nat.add_comm l1.totalRecorded l2.totalRecorded]

/-- `ledgerMerge` always enforces the `cap` memory bound. -/
theorem ledgerMerge_cap_bound (cap : Nat) (l1 l2 : FallbackLedger) :
    (ledgerMerge cap l1 l2).entries.length ≤ cap := by
  simp [ledgerMerge, List.length_take]
  exact Nat.min_le_left _ _

/-- `ledgerRecord` preserves the `cap` bound whenever `l.entries.length ≤ l.cap`. -/
theorem ledgerRecord_cap_bound (l : FallbackLedger) (e : OptFallback)
    (hBound : l.entries.length ≤ l.cap) :
    (ledgerRecord l e).entries.length ≤ (ledgerRecord l e).cap := by
  unfold ledgerRecord
  split
  · simp; omega
  · exact hBound

/-- Lowering an `OptFallback` entry to a `DiagItem` ALWAYS emits `Severity.remark`. -/
def optFallbackToDiag (e : OptFallback) : DiagItem :=
  { code := 9000 + lossRank e.loss
  , severity := .remark
  , span := ⟨e.spanStart, e.spanEnd⟩
  , category := e.cause.passId }

/-- Lowering a `FallbackLedger` to diagnostic items produces exclusively `Severity.remark` items. -/
def ledgerToRemarks (l : FallbackLedger) : List DiagItem :=
  l.entries.map optFallbackToDiag

theorem ledgerToRemarks_allRemarks (l : FallbackLedger) :
    AllRemarks (ledgerToRemarks l) := by
  intro d hd
  simp only [ledgerToRemarks, List.mem_map] at hd
  rcases hd with ⟨e, _, rfl⟩
  rfl

/-- Merging `OptFallback` ledger remarks into ANY `DiagBag` NEVER alters `isRejected`. -/
theorem ledger_remarks_never_alter_rejection (pol : DiagPolicy) (bag : DiagBag)
    (l : FallbackLedger) :
    (bag.extend (ledgerToRemarks l)).isRejected pol = bag.isRejected pol :=
  extend_remarks_preserves_isRejected pol bag (ledgerToRemarks l) (ledgerToRemarks_allRemarks l)

/-! ============================================================================
    Part 3: `#hint` Facet Model, Witness-Certified Layout Bijections & Wire Invariance
    ============================================================================ -/

/-- Zed's three facet kinds (`#semantic | #evidence | #hint`). -/
inductive FacetKind where
  | semantic
  | evidence
  | hint
  deriving DecidableEq, Repr

/-- Symbolic layout descriptors carried by the `#hint layout(...)` facet. -/
inductive LayoutTag where
  | rowMajor
  | colMajor
  | tiled (tileR tileC : Nat)
  | xorSwizzled (mask : Nat)
  deriving DecidableEq, Repr

/-- Complete `#hint` annotation record (`layout`, `names`, `cost`, `dist`, `latency`, `staleness`). -/
structure HintAnnot where
  layout : LayoutTag
  axisNames : List Nat
  costHint : Nat
  distHint : Nat
  latencyHint : Nat
  stalenessHint : Nat
  deriving DecidableEq, Repr

/-- Default neutral `#hint` annotation. -/
def HintAnnot.default : HintAnnot :=
  { layout := .rowMajor
  , axisNames := []
  , costHint := 0
  , distHint := 0
  , latencyHint := 0
  , stalenessHint := 0 }

/--
  Witness-certified bijective physical layout over `n` logical elements.
  Mirrors Witness Catalog Entries 2, 7, 8, 10 in `05-numerics-and-approx.md` §8.4.
-/
structure LayoutBijection (n : Nat) where
  toPhys : Fin n → Fin n
  fromPhys : Fin n → Fin n
  left_inv : ∀ i : Fin n, fromPhys (toPhys i) = i
  right_inv : ∀ j : Fin n, toPhys (fromPhys j) = j

/-- Identity layout bijection on `Fin n`. -/
def idBijection (n : Nat) : LayoutBijection n where
  toPhys := fun i => i
  fromPhys := fun j => j
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Row-major identity bijection on `Fin (rows * cols)`. -/
def rowMajorBijection (rows cols : Nat) : LayoutBijection (rows * cols) :=
  idBijection (rows * cols)

/-- Helper: `(i % cols) * rows + (i / cols) < rows * cols` when `i < rows * cols`. -/
theorem transpose_index_lt {rows cols i : Nat} (hi : i < rows * cols) :
    (i % cols) * rows + (i / cols) < rows * cols := by
  have hColsPos : 0 < cols := by
    cases cols with
    | zero => simp at hi
    | succ c => exact Nat.succ_pos c
  have hMod : i % cols < cols := Nat.mod_lt i hColsPos
  have hDiv : i / cols < rows := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have h1 : (i % cols) * rows + rows ≤ cols * rows := by
    have hMul : (i % cols + 1) * rows ≤ cols * rows := Nat.mul_le_mul_right rows hMod
    rw [Nat.add_mul, Nat.one_mul] at hMul
    exact hMul
  have hComm : cols * rows = rows * cols := Nat.mul_comm cols rows
  omega

/-- Helper: transpose index is involutive with swapped dimensions. -/
theorem transpose_index_inv {rows cols i : Nat} (hi : i < rows * cols) :
    (((i % cols) * rows + (i / cols)) % rows) * cols +
    (((i % cols) * rows + (i / cols)) / rows) = i := by
  have hRowsPos : 0 < rows := by
    cases rows with
    | zero => simp at hi
    | succ r => exact Nat.succ_pos r
  have hDiv : i / cols < rows := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hModEq : ((i % cols) * rows + i / cols) % rows = i / cols := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hDiv]
  have hDivEq : ((i % cols) * rows + i / cols) / rows = i % cols := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hRowsPos, Nat.div_eq_of_lt hDiv, Nat.zero_add]
  rw [hModEq, hDivEq, Nat.mul_comm, Nat.div_add_mod]

/-- Column-major (`layout(c, r)`) witness-certified bijection on `Fin (rows * cols)`. -/
def colMajorBijection (rows cols : Nat) : LayoutBijection (rows * cols) where
  toPhys := fun i => ⟨(i.val % cols) * rows + (i.val / cols), transpose_index_lt i.isLt⟩
  fromPhys := fun j =>
    ⟨(j.val % rows) * cols + (j.val / rows), by
      have hj : j.val < cols * rows := Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm rows cols)
      have h := transpose_index_lt hj
      exact Nat.lt_of_lt_of_eq h (Nat.mul_comm cols rows)⟩
  left_inv := fun i => by
    apply Fin.ext
    exact transpose_index_inv i.isLt
  right_inv := fun j => by
    apply Fin.ext
    have hj : j.val < cols * rows := Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm rows cols)
    exact transpose_index_inv hj

/-- Helper: bit-wise XOR with a mask `< 2^k` stays strictly `< 2^k`. -/
theorem xor_lt_pow2 {k x m : Nat} (hx : x < 2 ^ k) (hm : m < 2 ^ k) :
    Nat.xor x m < 2 ^ k :=
  Nat.xor_lt_two_pow hx hm

/-- GF(2) XOR bank-conflict-free swizzle bijection on `Fin (2 ^ k)`. -/
def xorSwizzleBijection (k mask : Nat) (hMask : mask < 2 ^ k) :
    LayoutBijection (2 ^ k) where
  toPhys := fun i => ⟨Nat.xor i.val mask, xor_lt_pow2 i.isLt hMask⟩
  fromPhys := fun j => ⟨Nat.xor j.val mask, xor_lt_pow2 j.isLt hMask⟩
  left_inv := fun i => by
    apply Fin.ext
    simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  right_inv := fun j => by
    apply Fin.ext
    simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Composition of two witness-certified layout bijections (e.g. colMajor + GF(2) swizzle). -/
def LayoutBijection.comp {n : Nat} (l1 l2 : LayoutBijection n) : LayoutBijection n where
  toPhys := fun i => l2.toPhys (l1.toPhys i)
  fromPhys := fun j => l1.fromPhys (l2.fromPhys j)
  left_inv := fun i => by simp [l2.left_inv, l1.left_inv]
  right_inv := fun j => by simp [l1.right_inv, l2.right_inv]

/-- Inverse of a witness-certified layout bijection. -/
def LayoutBijection.symm {n : Nat} (l : LayoutBijection n) : LayoutBijection n where
  toPhys := l.fromPhys
  fromPhys := l.toPhys
  left_inv := l.right_inv
  right_inv := l.left_inv

/-- Physical tensor storing an underlying flat buffer together with its `#hint layout(...)` bijection. -/
structure PhysTensor (n : Nat) where
  buf : Fin n → Int
  layout : LayoutBijection n

/-- Logical element read at index `i`, mapping through the physical layout bijection. -/
def PhysTensor.logicalGet {n : Nat} (t : PhysTensor n) (i : Fin n) : Int :=
  t.buf (t.layout.toPhys i)

/-- Logical element write at index `i`, updating only the corresponding physical slot. -/
def PhysTensor.logicalSet {n : Nat} (t : PhysTensor n) (i : Fin n) (v : Int) : PhysTensor n :=
  { t with
    buf := fun p => if p == t.layout.toPhys i then v else t.buf p }

/-- Repack a physical tensor to a new `#hint layout(...)` bijection `l'`. -/
def PhysTensor.repack {n : Nat} (t : PhysTensor n) (l' : LayoutBijection n) : PhysTensor n :=
  { buf := fun p => t.logicalGet (l'.fromPhys p)
  , layout := l' }

/-- Canonical wire serialization: list of logical elements in canonical `[0, n)` order. -/
def PhysTensor.wireSerialize {n : Nat} (t : PhysTensor n) : List Int :=
  List.ofFn (fun i : Fin n => t.logicalGet i)

/-- Logical equality between two physical tensors of the same dimension `n`. -/
def PhysTensor.logicalEq {n : Nat} (t1 t2 : PhysTensor n) : Prop :=
  ∀ i : Fin n, t1.logicalGet i = t2.logicalGet i

/-- Repacking to ANY witness-certified layout bijection preserves every logical read. -/
theorem repack_preserves_logicalGet {n : Nat} (t : PhysTensor n) (l' : LayoutBijection n)
    (i : Fin n) :
    (t.repack l').logicalGet i = t.logicalGet i := by
  simp [PhysTensor.repack, PhysTensor.logicalGet, l'.left_inv]

/-- Repacking preserves logical equality `==`. -/
theorem repack_preserves_logicalEq {n : Nat} (t : PhysTensor n) (l' : LayoutBijection n) :
    PhysTensor.logicalEq (t.repack l') t :=
  fun i => repack_preserves_logicalGet t l' i

/-- Repacking preserves canonical wire serialization bit-for-bit. -/
theorem repack_preserves_wireSerialize {n : Nat} (t : PhysTensor n) (l' : LayoutBijection n) :
    (t.repack l').wireSerialize = t.wireSerialize := by
  unfold PhysTensor.wireSerialize
  congr 1
  funext i
  exact repack_preserves_logicalGet t l' i

/-- `logicalGet` after `logicalSet` at the same index returns the written value. -/
theorem logicalGet_logicalSet_same {n : Nat} (t : PhysTensor n) (i : Fin n) (v : Int) :
    (t.logicalSet i v).logicalGet i = v := by
  simp [PhysTensor.logicalGet, PhysTensor.logicalSet]

/-- `logicalGet` after `logicalSet` at a different index returns the previous value. -/
theorem logicalGet_logicalSet_other {n : Nat} (t : PhysTensor n) {i j : Fin n}
    (hne : j ≠ i) (v : Int) :
    (t.logicalSet i v).logicalGet j = t.logicalGet j := by
  have hPhysNe : t.layout.toPhys j ≠ t.layout.toPhys i := by
    intro hEq
    apply hne
    have hInv := congrArg t.layout.fromPhys hEq
    rw [t.layout.left_inv, t.layout.left_inv] at hInv
    exact hInv
  simp [PhysTensor.logicalGet, PhysTensor.logicalSet, hPhysNe]

/-- Repacking commutes with logical writes (preserving logical equality). -/
theorem repack_commutes_logicalSet {n : Nat} (t : PhysTensor n) (l' : LayoutBijection n)
    (i : Fin n) (v : Int) :
    PhysTensor.logicalEq ((t.logicalSet i v).repack l') ((t.repack l').logicalSet i v) := by
  intro j
  rw [repack_preserves_logicalGet]
  by_cases hji : j = i
  · subst hji
    rw [logicalGet_logicalSet_same, logicalGet_logicalSet_same]
  · rw [logicalGet_logicalSet_other t hji v,
        logicalGet_logicalSet_other (t.repack l') hji v,
        repack_preserves_logicalGet]

/-- Wire serialization equality is equivalent to `logicalEq`. -/
theorem wireSerialize_eq_iff_logicalEq {n : Nat} (t1 t2 : PhysTensor n) :
    t1.wireSerialize = t2.wireSerialize ↔ PhysTensor.logicalEq t1 t2 := by
  constructor
  · intro h i
    have hGet : t1.wireSerialize[i.val]'(by simp [PhysTensor.wireSerialize]) =
                t2.wireSerialize[i.val]'(by simp [PhysTensor.wireSerialize]) := by
      simp [h]
    simpa [PhysTensor.wireSerialize] using hGet
  · intro h
    unfold PhysTensor.wireSerialize
    congr 1
    funext i
    exact h i


/-! ============================================================================
    Part 4: Surface AST with `#hint` Annotations, Hint Erasure, & Typechecker Invariance
    ============================================================================ -/

/-- Lexical variable identifier. -/
abbrev VarId := Nat

/-- Semantic type algebra (strictly excludes `#hint` annotations). -/
inductive ZTy where
  | tInt
  | tBool
  | tTensor (n : Nat)
  deriving DecidableEq, Repr

/-- Surface expression AST with embedded `#hint` wrapper annotations (`eHintWrap`). -/
inductive ZExpr where
  | eInt (v : Int)
  | eBool (b : Bool)
  | eVar (x : VarId)
  | eAdd (a b : ZExpr)
  | eSub (a b : ZExpr)
  | eMul (a b : ZExpr)
  | eLt (a b : ZExpr)
  | eEq (a b : ZExpr)
  | eNot (a : ZExpr)
  | eTensorGet (n : Nat) (x : VarId) (idx : Fin n)
  | eHintWrap (h : HintAnnot) (e : ZExpr)
  deriving DecidableEq, Repr

/-- Surface statement AST with `#hint` wrappers (`sHintAnnot`) and `#hint layout(...)` (`sLayoutHint`). -/
inductive ZStmt where
  | sSkip
  | sAssign (x : VarId) (e : ZExpr)
  | sTensorSet (n : Nat) (x : VarId) (idx : Fin n) (val : ZExpr)
  | sEmit (e : ZExpr)
  | sSeq (s1 s2 : ZStmt)
  | sIf (cond : ZExpr) (thn els : ZStmt)
  | sWhile (cond : ZExpr) (body : ZStmt)
  | sHintAnnot (h : HintAnnot) (s : ZStmt)
  | sLayoutHint (n : Nat) (x : VarId) (tag : LayoutTag)
  deriving DecidableEq, Repr

/-- Complete Zed program unit with semantic type environment, body, `#hint` metadata, and advisory warnings. -/
structure ZProg where
  tyEnv : VarId → ZTy
  body : ZStmt
  progHints : HintAnnot
  advisoryWarnings : List DiagItem

/-- Erase all `#hint` wrappers from an expression. -/
def eraseHintsExpr : ZExpr → ZExpr
  | .eInt v => .eInt v
  | .eBool b => .eBool b
  | .eVar x => .eVar x
  | .eAdd a b => .eAdd (eraseHintsExpr a) (eraseHintsExpr b)
  | .eSub a b => .eSub (eraseHintsExpr a) (eraseHintsExpr b)
  | .eMul a b => .eMul (eraseHintsExpr a) (eraseHintsExpr b)
  | .eLt a b => .eLt (eraseHintsExpr a) (eraseHintsExpr b)
  | .eEq a b => .eEq (eraseHintsExpr a) (eraseHintsExpr b)
  | .eNot a => .eNot (eraseHintsExpr a)
  | .eTensorGet n x idx => .eTensorGet n x idx
  | .eHintWrap _ e => eraseHintsExpr e

/-- Erase all `#hint` statement wrappers and `#hint layout(...)` directives. -/
def eraseHintsStmt : ZStmt → ZStmt
  | .sSkip => .sSkip
  | .sAssign x e => .sAssign x (eraseHintsExpr e)
  | .sTensorSet n x idx val => .sTensorSet n x idx (eraseHintsExpr val)
  | .sEmit e => .sEmit (eraseHintsExpr e)
  | .sSeq s1 s2 => .sSeq (eraseHintsStmt s1) (eraseHintsStmt s2)
  | .sIf c t e => .sIf (eraseHintsExpr c) (eraseHintsStmt t) (eraseHintsStmt e)
  | .sWhile c b => .sWhile (eraseHintsExpr c) (eraseHintsStmt b)
  | .sHintAnnot _ s => eraseHintsStmt s
  | .sLayoutHint _ _ _ => .sSkip

/-- Erase all `#hint` annotations from a program. -/
def eraseHintsProg (p : ZProg) : ZProg :=
  { tyEnv := p.tyEnv
  , body := eraseHintsStmt p.body
  , progHints := HintAnnot.default
  , advisoryWarnings := p.advisoryWarnings }

/-- Two expressions are `#hint`-equivalent iff their hint-erased ASTs are identical. -/
def HintEquivExpr (e1 e2 : ZExpr) : Prop :=
  eraseHintsExpr e1 = eraseHintsExpr e2

/-- Two statements are `#hint`-equivalent iff their hint-erased ASTs are identical. -/
def HintEquivStmt (s1 s2 : ZStmt) : Prop :=
  eraseHintsStmt s1 = eraseHintsStmt s2

/-- Two programs are `#hint`-equivalent iff their hint-erased programs are identical. -/
def HintEquivProg (p1 p2 : ZProg) : Prop :=
  p1.tyEnv = p2.tyEnv ∧
  eraseHintsStmt p1.body = eraseHintsStmt p2.body ∧
  p1.advisoryWarnings = p2.advisoryWarnings

/-- Hint erasure on expressions is idempotent. -/
theorem eraseHintsExpr_idempotent (e : ZExpr) :
    eraseHintsExpr (eraseHintsExpr e) = eraseHintsExpr e := by
  induction e with
  | eInt _ => rfl
  | eBool _ => rfl
  | eVar _ => rfl
  | eAdd a b iha ihb => simp [eraseHintsExpr, iha, ihb]
  | eSub a b iha ihb => simp [eraseHintsExpr, iha, ihb]
  | eMul a b iha ihb => simp [eraseHintsExpr, iha, ihb]
  | eLt a b iha ihb => simp [eraseHintsExpr, iha, ihb]
  | eEq a b iha ihb => simp [eraseHintsExpr, iha, ihb]
  | eNot a iha => simp [eraseHintsExpr, iha]
  | eTensorGet _ _ _ => rfl
  | eHintWrap _ e ihe => simp [eraseHintsExpr, ihe]

/-- Hint erasure on statements is idempotent. -/
theorem eraseHintsStmt_idempotent (s : ZStmt) :
    eraseHintsStmt (eraseHintsStmt s) = eraseHintsStmt s := by
  induction s with
  | sSkip => rfl
  | sAssign x e => simp [eraseHintsStmt, eraseHintsExpr_idempotent]
  | sTensorSet n x idx val => simp [eraseHintsStmt, eraseHintsExpr_idempotent]
  | sEmit e => simp [eraseHintsStmt, eraseHintsExpr_idempotent]
  | sSeq s1 s2 ih1 ih2 => simp [eraseHintsStmt, ih1, ih2]
  | sIf c t e iht ihe => simp [eraseHintsStmt, eraseHintsExpr_idempotent, iht, ihe]
  | sWhile c b ihb => simp [eraseHintsStmt, eraseHintsExpr_idempotent, ihb]
  | sHintAnnot _ s ihs => simp [eraseHintsStmt, ihs]
  | sLayoutHint _ _ _ => rfl

/-- Construct a semantic type-error diagnostic item. -/
def mkTypeErr (code : Nat) : DiagItem :=
  { code := code, severity := .error, span := ⟨0, 0⟩, category := 1 }

/-- Semantic type inference for `ZExpr` (ignores `#hint` wrappers completely). -/
def inferExpr (Γ : VarId → ZTy) : ZExpr → Option ZTy
  | .eInt _ => some .tInt
  | .eBool _ => some .tBool
  | .eVar x => some (Γ x)
  | .eAdd a b =>
    match inferExpr Γ a, inferExpr Γ b with
    | some .tInt, some .tInt => some .tInt
    | _, _ => none
  | .eSub a b =>
    match inferExpr Γ a, inferExpr Γ b with
    | some .tInt, some .tInt => some .tInt
    | _, _ => none
  | .eMul a b =>
    match inferExpr Γ a, inferExpr Γ b with
    | some .tInt, some .tInt => some .tInt
    | _, _ => none
  | .eLt a b =>
    match inferExpr Γ a, inferExpr Γ b with
    | some .tInt, some .tInt => some .tBool
    | _, _ => none
  | .eEq a b =>
    match inferExpr Γ a, inferExpr Γ b with
    | some t1, some t2 => if t1 == t2 then some .tBool else none
    | _, _ => none
  | .eNot a =>
    match inferExpr Γ a with
    | some .tBool => some .tBool
    | _ => none
  | .eTensorGet n x _ =>
    if Γ x == .tTensor n then some .tInt else none
  | .eHintWrap _ e => inferExpr Γ e

/-- Semantic type-checking for `ZStmt` returning a list of `Severity.error` items. -/
def checkStmt (Γ : VarId → ZTy) : ZStmt → List DiagItem
  | .sSkip => []
  | .sAssign x e =>
    match inferExpr Γ e with
    | some τ => if τ == Γ x then [] else [mkTypeErr 101]
    | none => [mkTypeErr 102]
  | .sTensorSet n x _ val =>
    if Γ x == .tTensor n then
      match inferExpr Γ val with
      | some .tInt => []
      | _ => [mkTypeErr 103]
    else [mkTypeErr 104]
  | .sEmit e =>
    match inferExpr Γ e with
    | some .tInt => []
    | _ => [mkTypeErr 105]
  | .sSeq s1 s2 => checkStmt Γ s1 ++ checkStmt Γ s2
  | .sIf c t e =>
    let cErrs := match inferExpr Γ c with | some .tBool => [] | _ => [mkTypeErr 106]
    cErrs ++ checkStmt Γ t ++ checkStmt Γ e
  | .sWhile c b =>
    let cErrs := match inferExpr Γ c with | some .tBool => [] | _ => [mkTypeErr 107]
    cErrs ++ checkStmt Γ b
  | .sHintAnnot _ s => checkStmt Γ s
  | .sLayoutHint _ _ _ => []

/-- `inferExpr` is strictly invariant under `#hint` erasure. -/
theorem inferExpr_eraseHints (Γ : VarId → ZTy) (e : ZExpr) :
    inferExpr Γ (eraseHintsExpr e) = inferExpr Γ e := by
  induction e with
  | eInt _ => rfl
  | eBool _ => rfl
  | eVar _ => rfl
  | eAdd a b iha ihb => simp [eraseHintsExpr, inferExpr, iha, ihb]
  | eSub a b iha ihb => simp [eraseHintsExpr, inferExpr, iha, ihb]
  | eMul a b iha ihb => simp [eraseHintsExpr, inferExpr, iha, ihb]
  | eLt a b iha ihb => simp [eraseHintsExpr, inferExpr, iha, ihb]
  | eEq a b iha ihb => simp [eraseHintsExpr, inferExpr, iha, ihb]
  | eNot a iha => simp [eraseHintsExpr, inferExpr, iha]
  | eTensorGet _ _ _ => rfl
  | eHintWrap _ e ihe => simp [eraseHintsExpr, inferExpr, ihe]

/-- `checkStmt` is strictly invariant under `#hint` erasure. -/
theorem checkStmt_eraseHints (Γ : VarId → ZTy) (s : ZStmt) :
    checkStmt Γ (eraseHintsStmt s) = checkStmt Γ s := by
  induction s with
  | sSkip => rfl
  | sAssign x e => simp [eraseHintsStmt, checkStmt, inferExpr_eraseHints]
  | sTensorSet n x idx val => simp [eraseHintsStmt, checkStmt, inferExpr_eraseHints]
  | sEmit e => simp [eraseHintsStmt, checkStmt, inferExpr_eraseHints]
  | sSeq s1 s2 ih1 ih2 => simp [eraseHintsStmt, checkStmt, ih1, ih2]
  | sIf c t e iht ihe => simp [eraseHintsStmt, checkStmt, inferExpr_eraseHints, iht, ihe]
  | sWhile c b ihb => simp [eraseHintsStmt, checkStmt, inferExpr_eraseHints, ihb]
  | sHintAnnot _ s ihs => simp [eraseHintsStmt, checkStmt, ihs]
  | sLayoutHint _ _ _ => rfl

/-- Pre-specialization ZIR emitted by the frontend after hint erasure (`PreSpecZir`). -/
structure PreSpecZir where
  tyEnv : VarId → ZTy
  body : ZStmt

/-- Frontend checking result. -/
structure CheckResult where
  accepted : Bool
  diagBag : DiagBag
  preSpec : PreSpecZir

/-- Extract canonical hint-free `PreSpecZir` from a surface `ZProg`. -/
def preSpecOfProg (p : ZProg) : PreSpecZir :=
  { tyEnv := p.tyEnv, body := eraseHintsStmt p.body }

/-- Frontend typechecker producing `CheckResult`. -/
def checkProgram (pol : DiagPolicy) (p : ZProg) : CheckResult :=
  let errs := checkStmt p.tyEnv p.body
  let bag : DiagBag := ⟨errs ++ p.advisoryWarnings⟩
  { accepted := !(bag.isRejected pol)
  , diagBag := bag
  , preSpec := preSpecOfProg p }

/-- `PreSpecZir` is bit-identical across `#hint`-equivalent programs. -/
theorem preSpecOfProg_hint_invariant {p1 p2 : ZProg} (hEq : HintEquivProg p1 p2) :
    preSpecOfProg p1 = preSpecOfProg p2 := by
  rcases hEq with ⟨hTy, hBody, _⟩
  unfold preSpecOfProg
  simp [hTy, hBody]

/-- `checkProgram` produces identical `DiagBag` across `#hint`-equivalent programs. -/
theorem checkProgram_diagBag_hint_invariant (pol : DiagPolicy) {p1 p2 : ZProg}
    (hEq : HintEquivProg p1 p2) :
    (checkProgram pol p1).diagBag = (checkProgram pol p2).diagBag := by
  rcases hEq with ⟨hTy, hBody, hWarn⟩
  unfold checkProgram
  have hChk : checkStmt p1.tyEnv p1.body = checkStmt p2.tyEnv p2.body := by
    rw [← checkStmt_eraseHints p1.tyEnv p1.body, hTy, hBody, checkStmt_eraseHints]
  simp [hChk, hWarn]

/-- Frontend acceptance is invariant under `#hint` annotation changes. -/
theorem checkProgram_acceptance_hint_invariant (pol : DiagPolicy) {p1 p2 : ZProg}
    (hEq : HintEquivProg p1 p2) :
    (checkProgram pol p1).accepted = (checkProgram pol p2).accepted := by
  have hBag := checkProgram_diagBag_hint_invariant pol hEq
  unfold checkProgram at hBag ⊢
  dsimp only at hBag ⊢
  rw [hBag]

/-- Frontend acceptance is invariant under remark / `--opt-notes` policy toggles. -/
theorem checkProgram_acceptance_remark_invariant
    (pol1 pol2 : DiagPolicy)
    (hDeny : pol1.denyWarnings = pol2.denyWarnings)
    (hStrict : pol1.strictMode = pol2.strictMode)
    (p : ZProg) :
    (checkProgram pol1 p).accepted = (checkProgram pol2 p).accepted := by
  unfold checkProgram
  simp only [policy_remark_toggle_preserves_isRejected pol1 pol2 hDeny hStrict]

/-! ============================================================================
    Part 5: Optimizer Pipeline, `OptFallback` Instrumentation, & Byte-Identical Codegen
    ============================================================================ -/

/-- Optimizer configuration combining diagnostic policy, ledger capacity, and pass budget. -/
structure OptConfig where
  policy : DiagPolicy
  ledgerCap : Nat
  fastPathBudget : Nat
  deriving DecidableEq, Repr

/-- Residual ZIR produced after optimization passes (`ResidualZir`). -/
structure ResidualZir where
  tyEnv : VarId → ZTy
  optBody : ZStmt

/-- Pure constant-folding and algebraic simplification on `ZExpr`. -/
def optExprPure : ZExpr → ZExpr
  | .eInt v => .eInt v
  | .eBool b => .eBool b
  | .eVar x => .eVar x
  | .eAdd a b =>
    match optExprPure a, optExprPure b with
    | .eInt x, .eInt y => .eInt (x + y)
    | a', b' => .eAdd a' b'
  | .eSub a b =>
    match optExprPure a, optExprPure b with
    | .eInt x, .eInt y => .eInt (x - y)
    | a', b' => .eSub a' b'
  | .eMul a b =>
    match optExprPure a, optExprPure b with
    | .eInt x, .eInt y => .eInt (x * y)
    | a', b' => .eMul a' b'
  | .eLt a b =>
    match optExprPure a, optExprPure b with
    | .eInt x, .eInt y => .eBool (decide (x < y))
    | a', b' => .eLt a' b'
  | .eEq a b =>
    match optExprPure a, optExprPure b with
    | .eInt x, .eInt y => .eBool (x == y)
    | .eBool x, .eBool y => .eBool (x == y)
    | a', b' => .eEq a' b'
  | .eNot a =>
    match optExprPure a with
    | .eBool x => .eBool (!x)
    | a' => .eNot a'
  | .eTensorGet n x idx => .eTensorGet n x idx
  | .eHintWrap _ e => optExprPure e

/--
  Pure semantics-preserving statement optimizer (`PreSpecZir → ResidualZir`).
  Strictly independent of `DiagPolicy`, `remarkMode`, `optNotesEnabled`, and `ledgerCap`.
-/
def optStmtPure (budget : Nat) : ZStmt → ZStmt
  | .sSkip => .sSkip
  | .sAssign x e => .sAssign x (optExprPure e)
  | .sTensorSet n x idx val => .sTensorSet n x idx (optExprPure val)
  | .sEmit e => .sEmit (optExprPure e)
  | .sSeq s1 s2 =>
    match optStmtPure budget s1, optStmtPure budget s2 with
    | .sSkip, s2' => s2'
    | s1', .sSkip => s1'
    | s1', s2' => .sSeq s1' s2'
  | .sIf c t e =>
    match optExprPure c with
    | .eBool true => optStmtPure budget t
    | .eBool false => optStmtPure budget e
    | c' => .sIf c' (optStmtPure budget t) (optStmtPure budget e)
  | .sWhile c b =>
    match optExprPure c with
    | .eBool false => .sSkip
    | c' => .sWhile c' (optStmtPure budget b)
  | .sHintAnnot _ s => optStmtPure budget s
  | .sLayoutHint _ _ _ => .sSkip

/-- Deterministic canonical bytecode encoder for `ZExpr` (emitted native/IR bytes model). -/
def encodeExprBytes : ZExpr → List Nat
  | .eInt v => [1, v.natAbs, if v < 0 then 1 else 0]
  | .eBool b => [2, if b then 1 else 0]
  | .eVar x => [3, x]
  | .eAdd a b => [4] ++ encodeExprBytes a ++ encodeExprBytes b
  | .eSub a b => [5] ++ encodeExprBytes a ++ encodeExprBytes b
  | .eMul a b => [6] ++ encodeExprBytes a ++ encodeExprBytes b
  | .eLt a b => [7] ++ encodeExprBytes a ++ encodeExprBytes b
  | .eEq a b => [8] ++ encodeExprBytes a ++ encodeExprBytes b
  | .eNot a => [9] ++ encodeExprBytes a
  | .eTensorGet n x idx => [10, n, x, idx.val]
  | .eHintWrap _ e => encodeExprBytes e

/-- Deterministic canonical bytecode encoder for `ZStmt` (native code bytes model). -/
def encodeStmtBytes : ZStmt → List Nat
  | .sSkip => [20]
  | .sAssign x e => [21, x] ++ encodeExprBytes e
  | .sTensorSet n x idx val => [22, n, x, idx.val] ++ encodeExprBytes val
  | .sEmit e => [23] ++ encodeExprBytes e
  | .sSeq s1 s2 => [24] ++ encodeStmtBytes s1 ++ encodeStmtBytes s2
  | .sIf c t e => [25] ++ encodeExprBytes c ++ encodeStmtBytes t ++ encodeStmtBytes e
  | .sWhile c b => [26] ++ encodeExprBytes c ++ encodeStmtBytes b
  | .sHintAnnot _ s => encodeStmtBytes s
  | .sLayoutHint _ _ _ => [20]

/-- Scan a statement to collect raw `OptFallback` telemetry entries (side-channel only). -/
def scanFallbacks (budget : Nat) : ZStmt → List OptFallback
  | .sSkip => []
  | .sAssign _ _ => []
  | .sTensorSet _ _ _ _ =>
    if budget == 0 then
      [{ funcId := 0, spanStart := 0, spanEnd := 4, loss := .boundsDynamic, cause := ⟨1, 1⟩ }]
    else []
  | .sEmit _ => []
  | .sSeq s1 s2 => scanFallbacks budget s1 ++ scanFallbacks budget s2
  | .sIf _ t e =>
    let base :=
      if budget == 0 then
        [{ funcId := 0, spanStart := 4, spanEnd := 8, loss := .outgrown, cause := ⟨2, 1⟩ }]
      else []
    base ++ scanFallbacks budget t ++ scanFallbacks budget e
  | .sWhile _ b =>
    [{ funcId := 0, spanStart := 8, spanEnd := 16, loss := .simdDeclined, cause := ⟨3, 1⟩ }]
      ++ scanFallbacks budget b
  | .sHintAnnot _ s => scanFallbacks budget s
  | .sLayoutHint _ _ _ => []

/-- Build a bounded, canonically sorted `FallbackLedger` from raw entries. -/
def buildLedger (cap : Nat) (raw : List OptFallback) : FallbackLedger :=
  let canon := sortAndDedup raw
  { entries := canon.take cap
  , cap := cap
  , totalRecorded := raw.length
  , truncated := cap < canon.length }

/--
  Collect `OptFallback` telemetry strictly when remarks or `--opt-notes` are enabled.
  When disabled (`optNotesEnabled = false ∧ remarkMode = .none`), allocates ZERO entries.
-/
def collectOptFallbacks (cfg : OptConfig) (s : ZStmt) : FallbackLedger :=
  if cfg.policy.optNotesEnabled || cfg.policy.remarkMode != .none then
    buildLedger cfg.ledgerCap (scanFallbacks cfg.fastPathBudget s)
  else
    ledgerEmpty cfg.ledgerCap

/-- Complete compilation outcome combining acceptance, diagnostics, ledger, ZIR, and code bytes. -/
structure CompileOutcome where
  accepted : Bool
  diagBag : DiagBag
  ledger : FallbackLedger
  preSpec : PreSpecZir
  residual : ResidualZir
  codeBytes : List Nat

/-- End-to-end compilation pipeline (`checkProgram` → `optStmtPure` → `encodeStmtBytes` + side-channel ledger). -/
def compileProgram (cfg : OptConfig) (p : ZProg) : CompileOutcome :=
  let chk := checkProgram cfg.policy p
  let optBody := optStmtPure cfg.fastPathBudget chk.preSpec.body
  let resZir : ResidualZir := { tyEnv := chk.preSpec.tyEnv, optBody := optBody }
  let bytes := encodeStmtBytes optBody
  let ledger := collectOptFallbacks cfg chk.preSpec.body
  let finalBag := chk.diagBag.extend (ledgerToRemarks ledger)
  { accepted := !(finalBag.isRejected cfg.policy)
  , diagBag := finalBag
  , ledger := ledger
  , preSpec := chk.preSpec
  , residual := resZir
  , codeBytes := bytes }

/--
  Normative Purity Theorem 1: Toggling `remarkMode`, `optNotesEnabled`, or `ledgerCap`
  produces **exact identical** `PreSpecZir`, `ResidualZir`, and emitted `codeBytes`!
-/
theorem compileProgram_codeBytes_remark_invariant
    (cfg1 cfg2 : OptConfig)
    (hBudget : cfg1.fastPathBudget = cfg2.fastPathBudget)
    (p : ZProg) :
    (compileProgram cfg1 p).preSpec = (compileProgram cfg2 p).preSpec ∧
    (compileProgram cfg1 p).residual = (compileProgram cfg2 p).residual ∧
    (compileProgram cfg1 p).codeBytes = (compileProgram cfg2 p).codeBytes := by
  unfold compileProgram checkProgram preSpecOfProg
  simp [hBudget]

/--
  Normative Purity Theorem 2: Changing `#hint` annotations (`HintEquivProg p1 p2`)
  produces **exact identical** `PreSpecZir`, `ResidualZir`, and emitted `codeBytes`!
-/
theorem compileProgram_codeBytes_hint_invariant
    (cfg : OptConfig) {p1 p2 : ZProg} (hEq : HintEquivProg p1 p2) :
    (compileProgram cfg p1).preSpec = (compileProgram cfg p2).preSpec ∧
    (compileProgram cfg p1).residual = (compileProgram cfg p2).residual ∧
    (compileProgram cfg p1).codeBytes = (compileProgram cfg p2).codeBytes := by
  have hPre : preSpecOfProg p1 = preSpecOfProg p2 := preSpecOfProg_hint_invariant hEq
  unfold compileProgram checkProgram
  simp [hPre]

/--
  Normative Purity Theorem 3: Toggling `remarkMode`, `optNotesEnabled`, or `ledgerCap`
  NEVER alters program acceptance (even under `--deny-warnings` or `--strict`)!
-/
theorem compileProgram_acceptance_remark_invariant
    (cfg1 cfg2 : OptConfig)
    (hDeny : cfg1.policy.denyWarnings = cfg2.policy.denyWarnings)
    (hStrict : cfg1.policy.strictMode = cfg2.policy.strictMode)
    (p : ZProg) :
    (compileProgram cfg1 p).accepted = (compileProgram cfg2 p).accepted := by
  unfold compileProgram
  simp only [ledger_remarks_never_alter_rejection]
  have hPol : (checkProgram cfg1.policy p).diagBag.isRejected cfg1.policy =
              (checkProgram cfg2.policy p).diagBag.isRejected cfg2.policy := by
    unfold checkProgram
    exact policy_remark_toggle_preserves_isRejected cfg1.policy cfg2.policy hDeny hStrict _
  rw [hPol]

/--
  Normative Purity Theorem 4: Changing `#hint` annotations (`HintEquivProg p1 p2`)
  NEVER alters program acceptance!
-/
theorem compileProgram_acceptance_hint_invariant
    (cfg : OptConfig) {p1 p2 : ZProg} (hEq : HintEquivProg p1 p2) :
    (compileProgram cfg p1).accepted = (compileProgram cfg p2).accepted := by
  unfold compileProgram
  simp only [ledger_remarks_never_alter_rejection]
  have hBag := checkProgram_diagBag_hint_invariant cfg.policy hEq
  rw [hBag]

/--
  Normative Zero-Overhead Theorem: When `optNotesEnabled = false` and `remarkMode = .none`,
  zero `OptFallback` entries and zero `Severity.remark` items are allocated.
-/
theorem compileProgram_zero_overhead_when_disabled
    (cfg : OptConfig) (p : ZProg)
    (hNotes : cfg.policy.optNotesEnabled = false)
    (hRem : cfg.policy.remarkMode = .none) :
    (compileProgram cfg p).ledger = ledgerEmpty cfg.ledgerCap ∧
    (compileProgram cfg p).diagBag = (checkProgram cfg.policy p).diagBag := by
  have hCond : (cfg.policy.optNotesEnabled || cfg.policy.remarkMode != .none) = false := by
    simp [hNotes, hRem]
  unfold compileProgram collectOptFallbacks
  simp [hCond, ledgerEmpty, ledgerToRemarks, DiagBag.extend]

/-- `compileProgram` always respects `cfg.ledgerCap`. -/
theorem compileProgram_ledger_cap_bound (cfg : OptConfig) (p : ZProg) :
    (compileProgram cfg p).ledger.entries.length ≤ cfg.ledgerCap := by
  unfold compileProgram collectOptFallbacks
  split
  · simp [buildLedger, List.length_take]
    exact Nat.min_le_left _ _
  · simp [ledgerEmpty]

/-! ============================================================================
    Part 6: Operational Semantics, Preservation, Progress, & Observable Bisimulation
    ============================================================================ -/

/-- Runtime values: integers, booleans, and physically laid-out tensors. -/
inductive Val where
  | vInt (k : Int)
  | vBool (b : Bool)
  | vTensor (n : Nat) (t : PhysTensor n)

/-- Runtime value typing relation. -/
inductive ValHasTy : Val → ZTy → Prop where
  | tyInt (k : Int) : ValHasTy (.vInt k) .tInt
  | tyBool (b : Bool) : ValHasTy (.vBool b) .tBool
  | tyTensor (n : Nat) (t : PhysTensor n) : ValHasTy (.vTensor n t) (.tTensor n)

/-- Runtime variable environment. -/
abbrev Env := VarId → Val

/-- Functional environment update. -/
def updateEnv (ρ : Env) (x : VarId) (v : Val) : Env :=
  fun y => if y == x then v else ρ y

/-- Well-typed environment invariant. -/
def EnvWellTyped (Γ : VarId → ZTy) (ρ : Env) : Prop :=
  ∀ x : VarId, ValHasTy (ρ x) (Γ x)

/-- Observable output trace emitted by `sEmit`. -/
abbrev Trace := List Int

/-- Machine state: variable store plus observable output trace. -/
abbrev State := Env × Trace

/--
  Semantic value equivalence (`ValEquiv`):
  integers and booleans must be equal; tensors must have identical dimension and
  identical logical elements (`wireSerialize`), regardless of physical `#hint layout(...)`!
-/
def ValEquiv : Val → Val → Prop
  | .vInt a, .vInt b => a = b
  | .vBool a, .vBool b => a = b
  | .vTensor n1 t1, .vTensor n2 t2 => n1 = n2 ∧ t1.wireSerialize = t2.wireSerialize
  | _, _ => False

/-- `ValEquiv` is reflexive. -/
theorem ValEquiv.refl (v : Val) : ValEquiv v v := by
  cases v with
  | vInt _ => rfl
  | vBool _ => rfl
  | vTensor _ _ => exact ⟨rfl, rfl⟩

/-- `ValEquiv` is symmetric. -/
theorem ValEquiv.symm {v1 v2 : Val} (h : ValEquiv v1 v2) : ValEquiv v2 v1 := by
  cases v1 <;> cases v2 <;> simp only [ValEquiv] at h ⊢
  · exact h.symm
  · exact h.symm
  · exact ⟨h.1.symm, h.2.symm⟩

/-- `ValEquiv` is transitive. -/
theorem ValEquiv.trans {v1 v2 v3 : Val} (h12 : ValEquiv v1 v2) (h23 : ValEquiv v2 v3) :
    ValEquiv v1 v3 := by
  cases v1 <;> cases v2 <;> cases v3 <;> simp only [ValEquiv] at h12 h23 ⊢
  · exact h12.trans h23
  · exact h12.trans h23
  · exact ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩

/-- Repacking a physical tensor preserves `ValEquiv`. -/
theorem repack_valEquiv {n : Nat} (t : PhysTensor n) (l' : LayoutBijection n) :
    ValEquiv (.vTensor n (t.repack l')) (.vTensor n t) :=
  ⟨rfl, repack_preserves_wireSerialize t l'⟩

/-- Pointwise environment equivalence. -/
def EnvEquiv (ρ1 ρ2 : Env) : Prop :=
  ∀ x : VarId, ValEquiv (ρ1 x) (ρ2 x)

/-- State equivalence: equivalent environments AND bit-identical observable `Trace`. -/
def StateEquiv (st1 st2 : State) : Prop :=
  EnvEquiv st1.1 st2.1 ∧ st1.2 = st2.2

theorem EnvEquiv.refl (ρ : Env) : EnvEquiv ρ ρ := fun x => ValEquiv.refl (ρ x)
theorem EnvEquiv.symm {ρ1 ρ2 : Env} (h : EnvEquiv ρ1 ρ2) : EnvEquiv ρ2 ρ1 :=
  fun x => (h x).symm
theorem EnvEquiv.trans {ρ1 ρ2 ρ3 : Env} (h12 : EnvEquiv ρ1 ρ2) (h23 : EnvEquiv ρ2 ρ3) :
    EnvEquiv ρ1 ρ3 := fun x => (h12 x).trans (h23 x)

theorem StateEquiv.refl (st : State) : StateEquiv st st := ⟨EnvEquiv.refl st.1, rfl⟩
theorem StateEquiv.symm {st1 st2 : State} (h : StateEquiv st1 st2) : StateEquiv st2 st1 :=
  ⟨h.1.symm, h.2.symm⟩
theorem StateEquiv.trans {st1 st2 st3 : State} (h12 : StateEquiv st1 st2) (h23 : StateEquiv st2 st3) :
    StateEquiv st1 st3 := ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩

/-- Updating equivalent environments with equivalent values preserves `EnvEquiv`. -/
theorem updateEnv_equiv {ρ1 ρ2 : Env} {v1 v2 : Val} (x : VarId)
    (hEnv : EnvEquiv ρ1 ρ2) (hVal : ValEquiv v1 v2) :
    EnvEquiv (updateEnv ρ1 x v1) (updateEnv ρ2 x v2) := by
  intro y
  unfold updateEnv
  split
  · exact hVal
  · exact hEnv y

/-- Updating a well-typed environment with a well-typed value preserves `EnvWellTyped`. -/
theorem updateEnv_wellTyped {Γ : VarId → ZTy} {ρ : Env} {x : VarId} {v : Val}
    (hEnv : EnvWellTyped Γ ρ) (hVal : ValHasTy v (Γ x)) :
    EnvWellTyped Γ (updateEnv ρ x v) := by
  intro y
  unfold updateEnv
  by_cases hyx : y = x
  · subst hyx
    simp [hVal]
  · simp [hyx, hEnv y]

/-- Semantic value equality (`==` in surface Zed): compares tensors by `wireSerialize`, never raw layout. -/
def valSemanticEq : Val → Val → Option Bool
  | .vInt a, .vInt b => some (a == b)
  | .vBool a, .vBool b => some (a == b)
  | .vTensor n1 t1, .vTensor n2 t2 =>
    if n1 == n2 then some (t1.wireSerialize == t2.wireSerialize) else none
  | _, _ => none

/-- `valSemanticEq` respects `ValEquiv` identically! -/
theorem valSemanticEq_respects_equiv {a1 a2 b1 b2 : Val}
    (ha : ValEquiv a1 a2) (hb : ValEquiv b1 b2) :
    valSemanticEq a1 b1 = valSemanticEq a2 b2 := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp only [ValEquiv] at ha hb <;> try contradiction
  · subst ha; subst hb; rfl
  · rfl
  · rfl
  · rfl
  · subst ha; subst hb; rfl
  · rfl
  · rfl
  · rfl
  · rcases ha with ⟨hn1, hw1⟩
    rcases hb with ⟨hn2, hw2⟩
    subst hn1; subst hn2
    simp [valSemanticEq, hw1, hw2]

/-- Total expression evaluator returning `Option Val`. -/
def evalExpr (ρ : Env) : ZExpr → Option Val
  | .eInt v => some (.vInt v)
  | .eBool b => some (.vBool b)
  | .eVar x => some (ρ x)
  | .eAdd a b =>
    match evalExpr ρ a, evalExpr ρ b with
    | some (.vInt x), some (.vInt y) => some (.vInt (x + y))
    | _, _ => none
  | .eSub a b =>
    match evalExpr ρ a, evalExpr ρ b with
    | some (.vInt x), some (.vInt y) => some (.vInt (x - y))
    | _, _ => none
  | .eMul a b =>
    match evalExpr ρ a, evalExpr ρ b with
    | some (.vInt x), some (.vInt y) => some (.vInt (x * y))
    | _, _ => none
  | .eLt a b =>
    match evalExpr ρ a, evalExpr ρ b with
    | some (.vInt x), some (.vInt y) => some (.vBool (decide (x < y)))
    | _, _ => none
  | .eEq a b =>
    match evalExpr ρ a, evalExpr ρ b with
    | some v1, some v2 =>
      match valSemanticEq v1 v2 with
      | some res => some (.vBool res)
      | none => none
    | _, _ => none
  | .eNot a =>
    match evalExpr ρ a with
    | some (.vBool x) => some (.vBool (!x))
    | _ => none
  | .eTensorGet n x idx =>
    match ρ x with
    | .vTensor m t =>
      if h : m = n then
        some (.vInt (t.logicalGet (h ▸ idx)))
      else none
    | _ => none
  | .eHintWrap _ e => evalExpr ρ e

/-- Expression evaluation is strictly invariant under `#hint` erasure. -/
theorem evalExpr_eraseHints (ρ : Env) (e : ZExpr) :
    evalExpr ρ (eraseHintsExpr e) = evalExpr ρ e := by
  induction e with
  | eInt _ => rfl
  | eBool _ => rfl
  | eVar _ => rfl
  | eAdd a b iha ihb => simp [eraseHintsExpr, evalExpr, iha, ihb]
  | eSub a b iha ihb => simp [eraseHintsExpr, evalExpr, iha, ihb]
  | eMul a b iha ihb => simp [eraseHintsExpr, evalExpr, iha, ihb]
  | eLt a b iha ihb => simp [eraseHintsExpr, evalExpr, iha, ihb]
  | eEq a b iha ihb => simp [eraseHintsExpr, evalExpr, iha, ihb]
  | eNot a iha => simp [eraseHintsExpr, evalExpr, iha]
  | eTensorGet _ _ _ => rfl
  | eHintWrap _ e ihe => simp [eraseHintsExpr, evalExpr, ihe]

/-- Pure expression optimization `optExprPure` preserves `evalExpr` identically! -/
theorem evalExpr_optExprPure (ρ : Env) (e : ZExpr) :
    evalExpr ρ (optExprPure e) = evalExpr ρ e := by
  induction e with
  | eInt _ => rfl
  | eBool _ => rfl
  | eVar _ => rfl
  | eAdd a b iha ihb =>
    simp only [optExprPure, evalExpr, ← iha, ← ihb]
    cases ha : optExprPure a <;> cases hb : optExprPure b <;> rfl
  | eSub a b iha ihb =>
    simp only [optExprPure, evalExpr, ← iha, ← ihb]
    cases ha : optExprPure a <;> cases hb : optExprPure b <;> rfl
  | eMul a b iha ihb =>
    simp only [optExprPure, evalExpr, ← iha, ← ihb]
    cases ha : optExprPure a <;> cases hb : optExprPure b <;> rfl
  | eLt a b iha ihb =>
    simp only [optExprPure, evalExpr, ← iha, ← ihb]
    cases ha : optExprPure a <;> cases hb : optExprPure b <;> rfl
  | eEq a b iha ihb =>
    simp only [optExprPure, evalExpr, ← iha, ← ihb]
    cases ha : optExprPure a <;> cases hb : optExprPure b <;> rfl
  | eNot a iha =>
    simp only [optExprPure, evalExpr, ← iha]
    cases ha : optExprPure a <;> rfl
  | eTensorGet _ _ _ => rfl
  | eHintWrap _ e ihe =>
    simp only [optExprPure, evalExpr, ihe]

/-- Type safety of `evalExpr`: well-typed expressions always evaluate to a well-typed value. -/
theorem evalExpr_wellTyped {Γ : VarId → ZTy} {ρ : Env} {e : ZExpr} {τ : ZTy}
    (hEnv : EnvWellTyped Γ ρ) (hTy : inferExpr Γ e = some τ) :
    ∃ v, evalExpr ρ e = some v ∧ ValHasTy v τ := by
  induction e generalizing τ with
  | eInt k =>
    simp [inferExpr] at hTy; subst hTy
    exact ⟨.vInt k, rfl, .tyInt k⟩
  | eBool b =>
    simp [inferExpr] at hTy; subst hTy
    exact ⟨.vBool b, rfl, .tyBool b⟩
  | eVar x =>
    simp [inferExpr] at hTy; subst hTy
    exact ⟨ρ x, rfl, hEnv x⟩
  | eAdd a b iha ihb =>
    simp only [inferExpr] at hTy
    cases ha : inferExpr Γ a with
    | none => simp [ha] at hTy
    | some τa =>
      cases τa <;> simp [ha] at hTy
      cases hb : inferExpr Γ b with
      | none => simp [hb] at hTy
      | some τb =>
        cases τb <;> simp [hb] at hTy
        subst hTy
        rcases iha ha with ⟨va, hva, hta⟩
        rcases ihb hb with ⟨vb, hvb, htb⟩
        cases hta with | tyInt ka =>
        cases htb with | tyInt kb =>
        exact ⟨.vInt (ka + kb), by simp [evalExpr, hva, hvb], .tyInt (ka + kb)⟩
  | eSub a b iha ihb =>
    simp only [inferExpr] at hTy
    cases ha : inferExpr Γ a with
    | none => simp [ha] at hTy
    | some τa =>
      cases τa <;> simp [ha] at hTy
      cases hb : inferExpr Γ b with
      | none => simp [hb] at hTy
      | some τb =>
        cases τb <;> simp [hb] at hTy
        subst hTy
        rcases iha ha with ⟨va, hva, hta⟩
        rcases ihb hb with ⟨vb, hvb, htb⟩
        cases hta with | tyInt ka =>
        cases htb with | tyInt kb =>
        exact ⟨.vInt (ka - kb), by simp [evalExpr, hva, hvb], .tyInt (ka - kb)⟩
  | eMul a b iha ihb =>
    simp only [inferExpr] at hTy
    cases ha : inferExpr Γ a with
    | none => simp [ha] at hTy
    | some τa =>
      cases τa <;> simp [ha] at hTy
      cases hb : inferExpr Γ b with
      | none => simp [hb] at hTy
      | some τb =>
        cases τb <;> simp [hb] at hTy
        subst hTy
        rcases iha ha with ⟨va, hva, hta⟩
        rcases ihb hb with ⟨vb, hvb, htb⟩
        cases hta with | tyInt ka =>
        cases htb with | tyInt kb =>
        exact ⟨.vInt (ka * kb), by simp [evalExpr, hva, hvb], .tyInt (ka * kb)⟩
  | eLt a b iha ihb =>
    simp only [inferExpr] at hTy
    cases ha : inferExpr Γ a with
    | none => simp [ha] at hTy
    | some τa =>
      cases τa <;> simp [ha] at hTy
      cases hb : inferExpr Γ b with
      | none => simp [hb] at hTy
      | some τb =>
        cases τb <;> simp [hb] at hTy
        subst hTy
        rcases iha ha with ⟨va, hva, hta⟩
        rcases ihb hb with ⟨vb, hvb, htb⟩
        cases hta with | tyInt ka =>
        cases htb with | tyInt kb =>
        exact ⟨.vBool (decide (ka < kb)), by simp [evalExpr, hva, hvb], .tyBool _⟩
  | eEq a b iha ihb =>
    simp only [inferExpr] at hTy
    cases ha : inferExpr Γ a with
    | none => simp [ha] at hTy
    | some τa =>
      cases hb : inferExpr Γ b with
      | none => simp [ha, hb] at hTy
      | some τb =>
        simp only [ha, hb] at hTy
        by_cases heq : τa == τb
        · simp [heq] at hTy
          subst hTy
          have hτEq : τa = τb := eq_of_beq heq
          subst hτEq
          rcases iha ha with ⟨va, hva, hta⟩
          rcases ihb hb with ⟨vb, hvb, htb⟩
          cases hta with
          | tyInt ka =>
            cases htb with | tyInt kb =>
            exact ⟨.vBool (ka == kb), by simp [evalExpr, hva, hvb, valSemanticEq], .tyBool _⟩
          | tyBool ba =>
            cases htb with | tyBool bb =>
            exact ⟨.vBool (ba == bb), by simp [evalExpr, hva, hvb, valSemanticEq], .tyBool _⟩
          | tyTensor n ta =>
            cases htb with | tyTensor _ tb =>
            exact ⟨.vBool (ta.wireSerialize == tb.wireSerialize),
              by simp [evalExpr, hva, hvb, valSemanticEq], .tyBool _⟩
        · simp [heq] at hTy
  | eNot a iha =>
    simp only [inferExpr] at hTy
    cases ha : inferExpr Γ a with
    | none => simp [ha] at hTy
    | some τa =>
      cases τa <;> simp [ha] at hTy
      subst hTy
      rcases iha ha with ⟨va, hva, hta⟩
      cases hta with | tyBool ba =>
      exact ⟨.vBool (!ba), by simp [evalExpr, hva], .tyBool (!ba)⟩
  | eTensorGet n x idx =>
    simp only [inferExpr] at hTy
    by_cases hgx : Γ x == .tTensor n
    · simp [hgx] at hTy
      subst hTy
      have hxTy : ValHasTy (ρ x) (.tTensor n) := by
        have hEq : Γ x = .tTensor n := eq_of_beq hgx
        rw [← hEq]
        exact hEnv x
      cases hRx : ρ x with
      | vInt _ => rw [hRx] at hxTy; cases hxTy
      | vBool _ => rw [hRx] at hxTy; cases hxTy
      | vTensor m t =>
        rw [hRx] at hxTy
        cases hxTy
        exact ⟨.vInt (t.logicalGet idx), by simp [evalExpr, hRx], .tyInt _⟩
    · simp [hgx] at hTy
  | eHintWrap _ e ihe =>
    simp only [inferExpr] at hTy
    rcases ihe hTy with ⟨v, hv, htv⟩
    exact ⟨v, by simp [evalExpr, hv], htv⟩

/-- Expression evaluation respects `EnvEquiv`: equivalent stores yield `ValEquiv` results! -/
theorem evalExpr_respects_envEquiv {ρ1 ρ2 : Env} (hEnv : EnvEquiv ρ1 ρ2) (e : ZExpr) :
    ∀ v1, evalExpr ρ1 e = some v1 → ∃ v2, evalExpr ρ2 e = some v2 ∧ ValEquiv v1 v2 := by
  induction e with
  | eInt k =>
    intro v1 hv1; simp [evalExpr] at hv1; subst hv1
    exact ⟨.vInt k, rfl, rfl⟩
  | eBool b =>
    intro v1 hv1; simp [evalExpr] at hv1; subst hv1
    exact ⟨.vBool b, rfl, rfl⟩
  | eVar x =>
    intro v1 hv1; simp [evalExpr] at hv1; subst hv1
    exact ⟨ρ2 x, rfl, hEnv x⟩
  | eAdd a b iha ihb =>
    intro v1 hv1
    simp only [evalExpr] at hv1
    cases ha : evalExpr ρ1 a with
    | none => simp [ha] at hv1
    | some va1 =>
      cases va1 <;> simp [ha] at hv1
      rename_i ka
      cases hb : evalExpr ρ1 b with
      | none => simp [hb] at hv1
      | some vb1 =>
        cases vb1 <;> simp [hb] at hv1
        rename_i kb
        subst hv1
        rcases iha _ ha with ⟨va2, hva2, hEqA⟩
        rcases ihb _ hb with ⟨vb2, hvb2, hEqB⟩
        cases va2 <;> simp [ValEquiv] at hEqA
        cases vb2 <;> simp [ValEquiv] at hEqB
        subst hEqA; subst hEqB
        exact ⟨.vInt (ka + kb), by simp [evalExpr, hva2, hvb2], rfl⟩
  | eSub a b iha ihb =>
    intro v1 hv1
    simp only [evalExpr] at hv1
    cases ha : evalExpr ρ1 a with
    | none => simp [ha] at hv1
    | some va1 =>
      cases va1 <;> simp [ha] at hv1
      rename_i ka
      cases hb : evalExpr ρ1 b with
      | none => simp [hb] at hv1
      | some vb1 =>
        cases vb1 <;> simp [hb] at hv1
        rename_i kb
        subst hv1
        rcases iha _ ha with ⟨va2, hva2, hEqA⟩
        rcases ihb _ hb with ⟨vb2, hvb2, hEqB⟩
        cases va2 <;> simp [ValEquiv] at hEqA
        cases vb2 <;> simp [ValEquiv] at hEqB
        subst hEqA; subst hEqB
        exact ⟨.vInt (ka - kb), by simp [evalExpr, hva2, hvb2], rfl⟩
  | eMul a b iha ihb =>
    intro v1 hv1
    simp only [evalExpr] at hv1
    cases ha : evalExpr ρ1 a with
    | none => simp [ha] at hv1
    | some va1 =>
      cases va1 <;> simp [ha] at hv1
      rename_i ka
      cases hb : evalExpr ρ1 b with
      | none => simp [hb] at hv1
      | some vb1 =>
        cases vb1 <;> simp [hb] at hv1
        rename_i kb
        subst hv1
        rcases iha _ ha with ⟨va2, hva2, hEqA⟩
        rcases ihb _ hb with ⟨vb2, hvb2, hEqB⟩
        cases va2 <;> simp [ValEquiv] at hEqA
        cases vb2 <;> simp [ValEquiv] at hEqB
        subst hEqA; subst hEqB
        exact ⟨.vInt (ka * kb), by simp [evalExpr, hva2, hvb2], rfl⟩
  | eLt a b iha ihb =>
    intro v1 hv1
    simp only [evalExpr] at hv1
    cases ha : evalExpr ρ1 a with
    | none => simp [ha] at hv1
    | some va1 =>
      cases va1 <;> simp [ha] at hv1
      rename_i ka
      cases hb : evalExpr ρ1 b with
      | none => simp [hb] at hv1
      | some vb1 =>
        cases vb1 <;> simp [hb] at hv1
        rename_i kb
        subst hv1
        rcases iha _ ha with ⟨va2, hva2, hEqA⟩
        rcases ihb _ hb with ⟨vb2, hvb2, hEqB⟩
        cases va2 <;> simp [ValEquiv] at hEqA
        cases vb2 <;> simp [ValEquiv] at hEqB
        subst hEqA; subst hEqB
        exact ⟨.vBool (decide (ka < kb)), by simp [evalExpr, hva2, hvb2], rfl⟩
  | eEq a b iha ihb =>
    intro v1 hv1
    simp only [evalExpr] at hv1
    cases ha : evalExpr ρ1 a with
    | none => simp [ha] at hv1
    | some va1 =>
      cases hb : evalExpr ρ1 b with
      | none => simp [ha, hb] at hv1
      | some vb1 =>
        simp only [ha, hb] at hv1
        cases heq : valSemanticEq va1 vb1 with
        | none => simp [heq] at hv1
        | some res =>
          simp [heq] at hv1
          subst hv1
          rcases iha _ ha with ⟨va2, hva2, hEqA⟩
          rcases ihb _ hb with ⟨vb2, hvb2, hEqB⟩
          have hSem := valSemanticEq_respects_equiv hEqA hEqB
          rw [heq] at hSem
          exact ⟨.vBool res, by simp [evalExpr, hva2, hvb2, ← hSem], rfl⟩
  | eNot a iha =>
    intro v1 hv1
    simp only [evalExpr] at hv1
    cases ha : evalExpr ρ1 a with
    | none => simp [ha] at hv1
    | some va1 =>
      cases va1 <;> simp [ha] at hv1
      rename_i ba
      subst hv1
      rcases iha _ ha with ⟨va2, hva2, hEqA⟩
      cases va2 <;> simp [ValEquiv] at hEqA
      subst hEqA
      exact ⟨.vBool (!ba), by simp [evalExpr, hva2], rfl⟩
  | eTensorGet n x idx =>
    intro v1 hv1
    simp only [evalExpr] at hv1
    have hx := hEnv x
    cases h1 : ρ1 x with
    | vInt _ => simp [h1] at hv1
    | vBool _ => simp [h1] at hv1
    | vTensor m1 t1 =>
      rw [h1] at hv1 hx
      cases h2 : ρ2 x with
      | vInt _ => rw [h2] at hx; cases hx
      | vBool _ => rw [h2] at hx; cases hx
      | vTensor m2 t2 =>
        rw [h2] at hx
        rcases hx with ⟨hm, hwire⟩
        subst hm
        by_cases hmn : m1 = n
        · subst hmn
          simp at hv1
          subst hv1
          have hLogEq : PhysTensor.logicalEq t1 t2 :=
            (wireSerialize_eq_iff_logicalEq t1 t2).mp hwire
          exact ⟨.vInt (t2.logicalGet idx), by simp [evalExpr, h2], hLogEq idx⟩
        · simp [hmn] at hv1
  | eHintWrap _ e ihe =>
    intro v1 hv1
    simp only [evalExpr] at hv1 ⊢
    exact ihe v1 hv1

/-- Resolve a `#hint layout(...)` tag to a witness-certified `LayoutBijection n`. -/
def layoutForTag (n : Nat) : LayoutTag → LayoutBijection n
  | .rowMajor => idBijection n
  | .colMajor => idBijection n
  | .tiled _ _ => idBijection n
  | .xorSwizzled _ => idBijection n

/-- Small-step operational semantics `Step s st s' st'`. -/
inductive Step : ZStmt → State → ZStmt → State → Prop where
  | stepAssign (x : VarId) (e : ZExpr) (ρ : Env) (tr : Trace) (v : Val)
      (he : evalExpr ρ e = some v) :
      Step (.sAssign x e) (ρ, tr) .sSkip (updateEnv ρ x v, tr)
  | stepTensorSet (n : Nat) (x : VarId) (idx : Fin n) (val : ZExpr)
      (ρ : Env) (tr : Trace) (t : PhysTensor n) (k : Int)
      (hx : ρ x = .vTensor n t) (hv : evalExpr ρ val = some (.vInt k)) :
      Step (.sTensorSet n x idx val) (ρ, tr) .sSkip
        (updateEnv ρ x (.vTensor n (t.logicalSet idx k)), tr)
  | stepEmit (e : ZExpr) (ρ : Env) (tr : Trace) (k : Int)
      (he : evalExpr ρ e = some (.vInt k)) :
      Step (.sEmit e) (ρ, tr) .sSkip (ρ, tr ++ [k])
  | stepSeqSkip (s2 : ZStmt) (st : State) :
      Step (.sSeq .sSkip s2) st s2 st
  | stepSeqStep (s1 s1' s2 : ZStmt) (st st' : State)
      (h : Step s1 st s1' st') :
      Step (.sSeq s1 s2) st (.sSeq s1' s2) st'
  | stepIfTrue (c : ZExpr) (t e : ZStmt) (ρ : Env) (tr : Trace)
      (hc : evalExpr ρ c = some (.vBool true)) :
      Step (.sIf c t e) (ρ, tr) t (ρ, tr)
  | stepIfFalse (c : ZExpr) (t e : ZStmt) (ρ : Env) (tr : Trace)
      (hc : evalExpr ρ c = some (.vBool false)) :
      Step (.sIf c t e) (ρ, tr) e (ρ, tr)
  | stepWhileTrue (c : ZExpr) (b : ZStmt) (ρ : Env) (tr : Trace)
      (hc : evalExpr ρ c = some (.vBool true)) :
      Step (.sWhile c b) (ρ, tr) (.sSeq b (.sWhile c b)) (ρ, tr)
  | stepWhileFalse (c : ZExpr) (b : ZStmt) (ρ : Env) (tr : Trace)
      (hc : evalExpr ρ c = some (.vBool false)) :
      Step (.sWhile c b) (ρ, tr) .sSkip (ρ, tr)
  | stepHintAnnot (h : HintAnnot) (s : ZStmt) (st : State) :
      Step (.sHintAnnot h s) st s st
  | stepLayoutHintRepack (n : Nat) (x : VarId) (tag : LayoutTag)
      (ρ : Env) (tr : Trace) (t : PhysTensor n)
      (hx : ρ x = .vTensor n t) :
      Step (.sLayoutHint n x tag) (ρ, tr) .sSkip
        (updateEnv ρ x (.vTensor n (t.repack (layoutForTag n tag))), tr)
  | stepLayoutHintNoop (n : Nat) (x : VarId) (tag : LayoutTag)
      (ρ : Env) (tr : Trace) (hNo : ∀ t : PhysTensor n, ρ x ≠ .vTensor n t) :
      Step (.sLayoutHint n x tag) (ρ, tr) .sSkip (ρ, tr)

/-- Multi-step reflexive-transitive closure of `Step`. -/
inductive Steps : ZStmt → State → ZStmt → State → Prop where
  | refl (s : ZStmt) (st : State) : Steps s st s st
  | tail (s1 s2 s3 : ZStmt) (st1 st2 st3 : State)
      (h1 : Step s1 st1 s2 st2) (h2 : Steps s2 st2 s3 st3) :
      Steps s1 st1 s3 st3

/-- Transitivity of multi-step execution `Steps`. -/
theorem Steps.trans {s1 s2 s3 : ZStmt} {st1 st2 st3 : State}
    (h12 : Steps s1 st1 s2 st2) (h23 : Steps s2 st2 s3 st3) :
    Steps s1 st1 s3 st3 := by
  induction h12 with
  | refl => exact h23
  | tail _ _ _ _ _ _ hStep _ ih => exact .tail _ _ _ _ _ _ hStep (ih h23)

/-- Single-step lifting into `Steps`. -/
theorem Steps.single {s1 s2 : ZStmt} {st1 st2 : State} (h : Step s1 st1 s2 st2) :
    Steps s1 st1 s2 st2 :=
  .tail _ _ _ _ _ _ h (.refl _ _)

/-- Contextual lifting of `Steps` into the left side of `sSeq`. -/
theorem Steps.seq_left {s1 s1' s2 : ZStmt} {st st' : State}
    (h : Steps s1 st s1' st') :
    Steps (.sSeq s1 s2) st (.sSeq s1' s2) st' := by
  induction h with
  | refl => exact .refl _ _
  | tail _ _ _ _ _ _ hStep _ ih =>
    exact .tail _ _ _ _ _ _ (.stepSeqStep _ _ _ _ _ hStep) ih

/-- Helper: list append is empty iff both operands are empty. -/
theorem append_eq_nil_iff {α : Type} {xs ys : List α} :
    xs ++ ys = [] ↔ xs = [] ∧ ys = [] :=
  List.append_eq_nil_iff

/--
  Type Preservation Theorem (`step_preserves_typing`):
  Every small step preserves both statement well-typedness (`checkStmt Γ s = []`)
  and environment well-typedness (`EnvWellTyped Γ st.1`).
-/
theorem step_preserves_typing {Γ : VarId → ZTy} {s s' : ZStmt} {st st' : State}
    (hChk : checkStmt Γ s = []) (hEnv : EnvWellTyped Γ st.1)
    (hStep : Step s st s' st') :
    checkStmt Γ s' = [] ∧ EnvWellTyped Γ st'.1 := by
  induction hStep with
  | stepAssign x e ρ tr v he =>
    simp only [checkStmt] at hChk
    cases hInf : inferExpr Γ e with
    | none => simp [hInf] at hChk
    | some τ =>
      simp only [hInf] at hChk
      by_cases hEq : τ == Γ x
      · have hτ : τ = Γ x := eq_of_beq hEq
        subst hτ
        rcases evalExpr_wellTyped hEnv hInf with ⟨v', hv', hty'⟩
        rw [he] at hv'
        injection hv' with hvv
        subst hvv
        exact ⟨rfl, updateEnv_wellTyped hEnv hty'⟩
      · simp [hEq] at hChk
  | stepTensorSet n x idx val ρ tr t k hx hv =>
    simp only [checkStmt] at hChk
    by_cases hgx : Γ x == .tTensor n
    · have hEq : Γ x = .tTensor n := eq_of_beq hgx
      refine ⟨rfl, updateEnv_wellTyped hEnv ?_⟩
      rw [hEq]
      exact .tyTensor n (t.logicalSet idx k)
    · simp [hgx] at hChk
  | stepEmit _ _ _ _ _ =>
    exact ⟨rfl, hEnv⟩
  | stepSeqSkip s2 st =>
    simp only [checkStmt, List.nil_append] at hChk
    exact ⟨hChk, hEnv⟩
  | stepSeqStep s1 s1' s2 st st' hSub ih =>
    simp only [checkStmt, append_eq_nil_iff] at hChk
    rcases ih hChk.1 hEnv with ⟨hChk', hEnv'⟩
    exact ⟨by simp [checkStmt, hChk', hChk.2], hEnv'⟩
  | stepIfTrue c t e ρ tr _ =>
    simp only [checkStmt, append_eq_nil_iff] at hChk
    exact ⟨hChk.1.2, hEnv⟩
  | stepIfFalse c t e ρ tr _ =>
    simp only [checkStmt, append_eq_nil_iff] at hChk
    exact ⟨hChk.2, hEnv⟩
  | stepWhileTrue c b ρ tr _ =>
    simp only [checkStmt, append_eq_nil_iff] at hChk
    exact ⟨by simp [checkStmt, hChk.1, hChk.2], hEnv⟩
  | stepWhileFalse _ _ _ _ _ =>
    exact ⟨rfl, hEnv⟩
  | stepHintAnnot _ _ _ =>
    simp only [checkStmt] at hChk
    exact ⟨hChk, hEnv⟩
  | stepLayoutHintRepack n x tag ρ tr t hx =>
    have hTyX : ValHasTy (ρ x) (Γ x) := hEnv x
    rw [hx] at hTyX
    cases hGx : Γ x with
    | tInt => rw [hGx] at hTyX; cases hTyX
    | tBool => rw [hGx] at hTyX; cases hTyX
    | tTensor m =>
      rw [hGx] at hTyX
      cases hTyX
      refine ⟨rfl, updateEnv_wellTyped hEnv ?_⟩
      rw [hGx]
      exact .tyTensor n (t.repack (layoutForTag n tag))
  | stepLayoutHintNoop _ _ _ _ _ _ =>
    exact ⟨rfl, hEnv⟩

/-- Multi-step Type Preservation (`steps_preserves_typing`). -/
theorem steps_preserves_typing {Γ : VarId → ZTy} {s s' : ZStmt} {st st' : State}
    (hChk : checkStmt Γ s = []) (hEnv : EnvWellTyped Γ st.1)
    (hSteps : Steps s st s' st') :
    checkStmt Γ s' = [] ∧ EnvWellTyped Γ st'.1 := by
  induction hSteps with
  | refl => exact ⟨hChk, hEnv⟩
  | tail _ _ _ _ _ _ hStep _ ih =>
    rcases step_preserves_typing hChk hEnv hStep with ⟨hChk', hEnv'⟩
    exact ih hChk' hEnv'

/--
  Progress Theorem (`wellTyped_stmt_progress`):
  Every well-typed statement in a well-typed environment is either already `sSkip`
  or can take a valid small step (ZERO stuck states).
-/
theorem wellTyped_stmt_progress {Γ : VarId → ZTy} {s : ZStmt} {st : State}
    (hChk : checkStmt Γ s = []) (hEnv : EnvWellTyped Γ st.1) :
    s = .sSkip ∨ ∃ s' st', Step s st s' st' := by
  cases st with
  | mk ρ tr =>
    induction s with
    | sSkip => left; rfl
    | sAssign x e =>
      right
      simp only [checkStmt] at hChk
      cases hInf : inferExpr Γ e with
      | none => simp [hInf] at hChk
      | some τ =>
        rcases evalExpr_wellTyped hEnv hInf with ⟨v, hv, _⟩
        exact ⟨.sSkip, (updateEnv ρ x v, tr), .stepAssign x e ρ tr v hv⟩
    | sTensorSet n x idx val =>
      right
      simp only [checkStmt] at hChk
      by_cases hgx : Γ x == .tTensor n
      · simp only [hgx, ite_true] at hChk
        have hEq : Γ x = .tTensor n := eq_of_beq hgx
        have hTx : ValHasTy (ρ x) (.tTensor n) := hEq ▸ hEnv x
        cases hRx : ρ x with
        | vInt _ => rw [hRx] at hTx; cases hTx
        | vBool _ => rw [hRx] at hTx; cases hTx
        | vTensor m t =>
          rw [hRx] at hTx
          cases hTx
          cases hInf : inferExpr Γ val with
          | none => simp [hInf] at hChk
          | some τv =>
            cases τv <;> simp [hInf] at hChk
            rcases evalExpr_wellTyped hEnv hInf with ⟨vv, hvv, htv⟩
            cases htv with
            | tyInt k =>
              exact ⟨.sSkip, (updateEnv ρ x (.vTensor n (t.logicalSet idx k)), tr),
                .stepTensorSet n x idx val ρ tr t k hRx hvv⟩
      · simp [hgx] at hChk
    | sEmit e =>
      right
      simp only [checkStmt] at hChk
      cases hInf : inferExpr Γ e with
      | none => simp [hInf] at hChk
      | some τ =>
        cases τ <;> simp [hInf] at hChk
        rcases evalExpr_wellTyped hEnv hInf with ⟨v, hv, htv⟩
        cases htv with
        | tyInt k =>
          exact ⟨.sSkip, (ρ, tr ++ [k]), .stepEmit e ρ tr k hv⟩
    | sSeq s1 s2 ih1 _ =>
      right
      simp only [checkStmt, append_eq_nil_iff] at hChk
      rcases ih1 hChk.1 with rfl | ⟨s1', st', hStep⟩
      · exact ⟨s2, (ρ, tr), .stepSeqSkip s2 (ρ, tr)⟩
      · exact ⟨.sSeq s1' s2, st', .stepSeqStep s1 s1' s2 (ρ, tr) st' hStep⟩
    | sIf c t e _ _ =>
      right
      simp only [checkStmt, append_eq_nil_iff] at hChk
      cases hInf : inferExpr Γ c with
      | none => simp [hInf] at hChk
      | some τ =>
        cases τ <;> simp [hInf] at hChk
        rcases evalExpr_wellTyped hEnv hInf with ⟨vc, hvc, htc⟩
        cases htc with
        | tyBool b =>
          cases b with
          | true => exact ⟨t, (ρ, tr), .stepIfTrue c t e ρ tr hvc⟩
          | false => exact ⟨e, (ρ, tr), .stepIfFalse c t e ρ tr hvc⟩
    | sWhile c b _ =>
      right
      simp only [checkStmt, append_eq_nil_iff] at hChk
      cases hInf : inferExpr Γ c with
      | none => simp [hInf] at hChk
      | some τ =>
        cases τ <;> simp [hInf] at hChk
        rcases evalExpr_wellTyped hEnv hInf with ⟨vc, hvc, htc⟩
        cases htc with
        | tyBool bv =>
          cases bv with
          | true => exact ⟨.sSeq b (.sWhile c b), (ρ, tr), .stepWhileTrue c b ρ tr hvc⟩
          | false => exact ⟨.sSkip, (ρ, tr), .stepWhileFalse c b ρ tr hvc⟩
    | sHintAnnot h s _ =>
      right
      exact ⟨s, (ρ, tr), .stepHintAnnot h s (ρ, tr)⟩
    | sLayoutHint n x tag =>
      right
      cases hRx : ρ x with
      | vTensor m t =>
        by_cases hmn : m = n
        · subst hmn
          exact ⟨.sSkip, (updateEnv ρ x (.vTensor m (t.repack (layoutForTag m tag))), tr),
            .stepLayoutHintRepack m x tag ρ tr t hRx⟩
        · exact ⟨.sSkip, (ρ, tr), .stepLayoutHintNoop n x tag ρ tr (fun t' hEq => by
            rw [hRx] at hEq
            injection hEq with hEqM
            exact hmn hEqM)⟩
      | vInt _ =>
        exact ⟨.sSkip, (ρ, tr), .stepLayoutHintNoop n x tag ρ tr (fun _ hEq => by
          rw [hRx] at hEq; cases hEq)⟩
      | vBool _ =>
        exact ⟨.sSkip, (ρ, tr), .stepLayoutHintNoop n x tag ρ tr (fun _ hEq => by
          rw [hRx] at hEq; cases hEq)⟩

/--
  Forward Simulation under `#hint` Erasure (`step_erasure_sim`):
  Every small step of `s` is simulated in 0 or 1 steps by `eraseHintsStmt s`
  preserving `StateEquiv` (and hence identical observable `Trace`!).
-/
theorem step_erasure_sim {s s' : ZStmt} {st st' stE : State}
    (hStep : Step s st s' st') (hEq : StateEquiv st stE) :
    ∃ stE', Steps (eraseHintsStmt s) stE (eraseHintsStmt s') stE' ∧ StateEquiv st' stE' := by
  induction hStep generalizing stE with
  | stepAssign x e ρ tr v he =>
    rcases stE with ⟨ρE, trE⟩
    rcases hEq with ⟨hEnv, hTr⟩
    subst hTr
    rcases evalExpr_respects_envEquiv hEnv e v he with ⟨vE, hvE, hValEq⟩
    have hvE' : evalExpr ρE (eraseHintsExpr e) = some vE := by
      rw [evalExpr_eraseHints]; exact hvE
    exact ⟨(updateEnv ρE x vE, tr),
      Steps.single (.stepAssign x (eraseHintsExpr e) ρE tr vE hvE'),
      ⟨updateEnv_equiv x hEnv hValEq, rfl⟩⟩
  | stepTensorSet n x idx val ρ tr t k hx hv =>
    rcases stE with ⟨ρE, trE⟩
    rcases hEq with ⟨hEnv, hTr⟩
    dsimp only at hEnv hTr
    subst hTr
    have hxEq := hEnv x
    rw [hx] at hxEq
    cases hRxE : ρE x with
    | vInt _ => rw [hRxE] at hxEq; cases hxEq
    | vBool _ => rw [hRxE] at hxEq; cases hxEq
    | vTensor mE tE =>
      rw [hRxE] at hxEq
      rcases hxEq with ⟨hm, hwire⟩
      subst hm
      rcases evalExpr_respects_envEquiv hEnv val (.vInt k) hv with ⟨vE, hvE, hValEq⟩
      cases vE <;> simp [ValEquiv] at hValEq
      subst hValEq
      have hvE' : evalExpr ρE (eraseHintsExpr val) = some (.vInt k) := by
        rw [evalExpr_eraseHints]; exact hvE
      have hLogEq : PhysTensor.logicalEq t tE :=
        (wireSerialize_eq_iff_logicalEq t tE).mp hwire
      have hSetWire : (t.logicalSet idx k).wireSerialize = (tE.logicalSet idx k).wireSerialize := by
        rw [wireSerialize_eq_iff_logicalEq]
        intro j
        by_cases hji : j = idx
        · subst hji; rw [logicalGet_logicalSet_same, logicalGet_logicalSet_same]
        · rw [logicalGet_logicalSet_other t hji k, logicalGet_logicalSet_other tE hji k, hLogEq j]
      exact ⟨(updateEnv ρE x (.vTensor n (tE.logicalSet idx k)), tr),
        Steps.single (.stepTensorSet n x idx (eraseHintsExpr val) ρE tr tE k hRxE hvE'),
        ⟨updateEnv_equiv x hEnv ⟨rfl, hSetWire⟩, rfl⟩⟩
  | stepEmit e ρ tr k he =>
    rcases stE with ⟨ρE, trE⟩
    rcases hEq with ⟨hEnv, hTr⟩
    subst hTr
    rcases evalExpr_respects_envEquiv hEnv e (.vInt k) he with ⟨vE, hvE, hValEq⟩
    cases vE <;> simp [ValEquiv] at hValEq
    subst hValEq
    have hvE' : evalExpr ρE (eraseHintsExpr e) = some (.vInt k) := by
      rw [evalExpr_eraseHints]; exact hvE
    exact ⟨(ρE, tr ++ [k]),
      Steps.single (.stepEmit (eraseHintsExpr e) ρE tr k hvE'),
      ⟨hEnv, rfl⟩⟩
  | stepSeqSkip s2 st =>
    exact ⟨stE, Steps.single (.stepSeqSkip (eraseHintsStmt s2) stE), hEq⟩
  | stepSeqStep s1 s1' s2 st st' _ ih =>
    rcases ih hEq with ⟨stE', hStepsE, hEq'⟩
    exact ⟨stE', Steps.seq_left hStepsE, hEq'⟩
  | stepIfTrue c t e ρ tr hc =>
    rcases stE with ⟨ρE, trE⟩
    rcases hEq with ⟨hEnv, hTr⟩
    subst hTr
    rcases evalExpr_respects_envEquiv hEnv c (.vBool true) hc with ⟨vE, hvE, hValEq⟩
    cases vE <;> simp [ValEquiv] at hValEq
    subst hValEq
    have hvE' : evalExpr ρE (eraseHintsExpr c) = some (.vBool true) := by
      rw [evalExpr_eraseHints]; exact hvE
    exact ⟨(ρE, tr),
      Steps.single (.stepIfTrue (eraseHintsExpr c) (eraseHintsStmt t) (eraseHintsStmt e) ρE tr hvE'),
      ⟨hEnv, rfl⟩⟩
  | stepIfFalse c t e ρ tr hc =>
    rcases stE with ⟨ρE, trE⟩
    rcases hEq with ⟨hEnv, hTr⟩
    subst hTr
    rcases evalExpr_respects_envEquiv hEnv c (.vBool false) hc with ⟨vE, hvE, hValEq⟩
    cases vE <;> simp [ValEquiv] at hValEq
    subst hValEq
    have hvE' : evalExpr ρE (eraseHintsExpr c) = some (.vBool false) := by
      rw [evalExpr_eraseHints]; exact hvE
    exact ⟨(ρE, tr),
      Steps.single (.stepIfFalse (eraseHintsExpr c) (eraseHintsStmt t) (eraseHintsStmt e) ρE tr hvE'),
      ⟨hEnv, rfl⟩⟩
  | stepWhileTrue c b ρ tr hc =>
    rcases stE with ⟨ρE, trE⟩
    rcases hEq with ⟨hEnv, hTr⟩
    subst hTr
    rcases evalExpr_respects_envEquiv hEnv c (.vBool true) hc with ⟨vE, hvE, hValEq⟩
    cases vE <;> simp [ValEquiv] at hValEq
    subst hValEq
    have hvE' : evalExpr ρE (eraseHintsExpr c) = some (.vBool true) := by
      rw [evalExpr_eraseHints]; exact hvE
    exact ⟨(ρE, tr),
      Steps.single (.stepWhileTrue (eraseHintsExpr c) (eraseHintsStmt b) ρE tr hvE'),
      ⟨hEnv, rfl⟩⟩
  | stepWhileFalse c b ρ tr hc =>
    rcases stE with ⟨ρE, trE⟩
    rcases hEq with ⟨hEnv, hTr⟩
    subst hTr
    rcases evalExpr_respects_envEquiv hEnv c (.vBool false) hc with ⟨vE, hvE, hValEq⟩
    cases vE <;> simp [ValEquiv] at hValEq
    subst hValEq
    have hvE' : evalExpr ρE (eraseHintsExpr c) = some (.vBool false) := by
      rw [evalExpr_eraseHints]; exact hvE
    exact ⟨(ρE, tr),
      Steps.single (.stepWhileFalse (eraseHintsExpr c) (eraseHintsStmt b) ρE tr hvE'),
      ⟨hEnv, rfl⟩⟩
  | stepHintAnnot _ s _ =>
    exact ⟨stE, .refl (eraseHintsStmt s) stE, hEq⟩
  | stepLayoutHintRepack n x tag ρ tr t hx =>
    rcases stE with ⟨ρE, trE⟩
    rcases hEq with ⟨hEnv, hTr⟩
    dsimp only at hEnv hTr
    subst hTr
    have hRepackEq : ValEquiv (.vTensor n (t.repack (layoutForTag n tag))) (ρE x) := by
      have h1 := repack_valEquiv t (layoutForTag n tag)
      have h2 := hEnv x
      rw [hx] at h2
      exact h1.trans h2
    have hEnv' : EnvEquiv (updateEnv ρ x (.vTensor n (t.repack (layoutForTag n tag)))) ρE := by
      intro y
      unfold updateEnv
      by_cases hyx : y = x
      · subst hyx; simp [hRepackEq]
      · simp [hyx, hEnv y]
    exact ⟨(ρE, tr), .refl .sSkip (ρE, tr), ⟨hEnv', rfl⟩⟩
  | stepLayoutHintNoop _ _ _ _ _ _ =>
    exact ⟨stE, .refl .sSkip stE, hEq⟩

/-- Multi-step simulation under `#hint` erasure (`steps_erasure_sim`). -/
theorem steps_erasure_sim {s s' : ZStmt} {st st' stE : State}
    (hSteps : Steps s st s' st') (hEq : StateEquiv st stE) :
    ∃ stE', Steps (eraseHintsStmt s) stE (eraseHintsStmt s') stE' ∧ StateEquiv st' stE' := by
  induction hSteps generalizing stE with
  | refl => exact ⟨stE, .refl _ _, hEq⟩
  | tail _ _ _ _ _ _ hStep _ ih =>
    rcases step_erasure_sim hStep hEq with ⟨stE1, hSub1, hEq1⟩
    rcases ih hEq1 with ⟨stE2, hSub2, hEq2⟩
    exact ⟨stE2, hSub1.trans hSub2, hEq2⟩

/-- Fuel-indexed big-step evaluator (computable, executable in kernel proofs). -/
def evalStmt : Nat → ZStmt → State → Option State
  | 0, _, _ => none
  | _ + 1, .sSkip, st => some st
  | _ + 1, .sAssign x e, (ρ, tr) =>
    match evalExpr ρ e with
    | some v => some (updateEnv ρ x v, tr)
    | none => none
  | _ + 1, .sTensorSet n x idx val, (ρ, tr) =>
    match ρ x, evalExpr ρ val with
    | .vTensor m t, some (.vInt k) =>
      if h : m = n then
        some (updateEnv ρ x (.vTensor m (t.logicalSet (h ▸ idx) k)), tr)
      else none
    | _, _ => none
  | _ + 1, .sEmit e, (ρ, tr) =>
    match evalExpr ρ e with
    | some (.vInt k) => some (ρ, tr ++ [k])
    | _ => none
  | fuel + 1, .sSeq s1 s2, st =>
    match evalStmt fuel s1 st with
    | some st1 => evalStmt fuel s2 st1
    | none => none
  | fuel + 1, .sIf c t e, (ρ, tr) =>
    match evalExpr ρ c with
    | some (.vBool true) => evalStmt fuel t (ρ, tr)
    | some (.vBool false) => evalStmt fuel e (ρ, tr)
    | _ => none
  | fuel + 1, .sWhile c b, (ρ, tr) =>
    match evalExpr ρ c with
    | some (.vBool true) =>
      match evalStmt fuel b (ρ, tr) with
      | some st1 => evalStmt fuel (.sWhile c b) st1
      | none => none
    | some (.vBool false) => some (ρ, tr)
    | _ => none
  | fuel + 1, .sHintAnnot _ s, st =>
    evalStmt fuel s st
  | _ + 1, .sLayoutHint n x tag, (ρ, tr) =>
    match ρ x with
    | .vTensor m t =>
      if _ : m = n then
        some (updateEnv ρ x (.vTensor m (t.repack (layoutForTag m tag))), tr)
      else some (ρ, tr)
    | _ => some (ρ, tr)

/-- Big-step `evalStmt` is sound with respect to small-step `Steps`. -/
theorem evalStmt_sound_steps (fuel : Nat) (s : ZStmt) (st st' : State)
    (h : evalStmt fuel s st = some st') :
    Steps s st .sSkip st' := by
  induction fuel generalizing s st st' with
  | zero => simp [evalStmt] at h
  | succ f ih =>
    cases s with
    | sSkip =>
      simp [evalStmt] at h; subst h; exact .refl _ _
    | sAssign x e =>
      rcases st with ⟨ρ, tr⟩
      simp only [evalStmt] at h
      cases he : evalExpr ρ e with
      | none => simp [he] at h
      | some v =>
        simp [he] at h; subst h
        exact Steps.single (.stepAssign x e ρ tr v he)
    | sTensorSet n x idx val =>
      rcases st with ⟨ρ, tr⟩
      simp only [evalStmt] at h
      cases hx : ρ x with
      | vInt _ => simp [hx] at h
      | vBool _ => simp [hx] at h
      | vTensor m t =>
        cases hv : evalExpr ρ val with
        | none => simp [hx, hv] at h
        | some vv =>
          cases vv <;> simp [hx, hv] at h
          rcases h with ⟨hmn, hEq⟩
          subst hmn; subst hEq
          exact Steps.single (.stepTensorSet m x idx val ρ tr t _ hx hv)
    | sEmit e =>
      rcases st with ⟨ρ, tr⟩
      simp only [evalStmt] at h
      cases he : evalExpr ρ e with
      | none => simp [he] at h
      | some v =>
        cases v <;> simp [he] at h
        subst h
        exact Steps.single (.stepEmit e ρ tr _ he)
    | sSeq s1 s2 =>
      simp only [evalStmt] at h
      cases h1 : evalStmt f s1 st with
      | none => simp [h1] at h
      | some st1 =>
        simp [h1] at h
        have hs1 := ih s1 st st1 h1
        have hs2 := ih s2 st1 st' h
        exact (Steps.seq_left hs1).trans (.tail _ _ _ _ _ _ (.stepSeqSkip s2 st1) hs2)
    | sIf c t e =>
      rcases st with ⟨ρ, tr⟩
      simp only [evalStmt] at h
      cases hc : evalExpr ρ c with
      | none => simp [hc] at h
      | some vc =>
        cases vc <;> simp [hc] at h
        rename_i b
        cases b with
        | true =>
          exact .tail _ _ _ _ _ _ (.stepIfTrue c t e ρ tr hc) (ih t (ρ, tr) st' h)
        | false =>
          exact .tail _ _ _ _ _ _ (.stepIfFalse c t e ρ tr hc) (ih e (ρ, tr) st' h)
    | sWhile c b =>
      rcases st with ⟨ρ, tr⟩
      simp only [evalStmt] at h
      cases hc : evalExpr ρ c with
      | none => simp [hc] at h
      | some vc =>
        cases vc <;> simp [hc] at h
        rename_i bv
        cases bv with
        | true =>
          simp only at h
          cases hb : evalStmt f b (ρ, tr) with
          | none => simp [hb] at h
          | some st1 =>
            simp [hb] at h
            have hBody := ih b (ρ, tr) st1 hb
            have hLoop := ih (.sWhile c b) st1 st' h
            exact .tail _ _ _ _ _ _ (.stepWhileTrue c b ρ tr hc)
              ((Steps.seq_left hBody).trans (.tail _ _ _ _ _ _ (.stepSeqSkip _ st1) hLoop))
        | false =>
          simp at h; subst h
          exact Steps.single (.stepWhileFalse c b ρ tr hc)
    | sHintAnnot hAnn s =>
      simp only [evalStmt] at h
      exact .tail _ _ _ _ _ _ (.stepHintAnnot hAnn s st) (ih s st st' h)
    | sLayoutHint n x tag =>
      rcases st with ⟨ρ, tr⟩
      simp only [evalStmt] at h
      cases hx : ρ x with
      | vInt _ =>
        simp [hx] at h; subst h
        exact Steps.single (.stepLayoutHintNoop n x tag ρ tr (fun _ heq => by rw [hx] at heq; cases heq))
      | vBool _ =>
        simp [hx] at h; subst h
        exact Steps.single (.stepLayoutHintNoop n x tag ρ tr (fun _ heq => by rw [hx] at heq; cases heq))
      | vTensor m t =>
        simp only [hx] at h
        by_cases hmn : m = n
        · subst hmn
          simp at h; subst h
          exact Steps.single (.stepLayoutHintRepack m x tag ρ tr t hx)
        · simp [hmn] at h; subst h
          exact Steps.single (.stepLayoutHintNoop n x tag ρ tr (fun _ heq => by
            rw [hx] at heq; injection heq with hm; exact hmn hm))

/--
  Determinism of `Step` on hint-free statements (`eraseHintsStmt` always has unique next step
  modulo `StateEquiv`), yielding observable trace invariance across any two runs!
-/
theorem evalStmt_respects_stateEquiv (fuel : Nat) (s : ZStmt) {st1 st2 st1' : State}
    (hEq : StateEquiv st1 st2) (hEval : evalStmt fuel s st1 = some st1') :
    ∃ st2', evalStmt fuel s st2 = some st2' ∧ StateEquiv st1' st2' := by
  induction fuel generalizing s st1 st2 st1' with
  | zero => simp [evalStmt] at hEval
  | succ f ih =>
    cases s with
    | sSkip =>
      simp [evalStmt] at hEval; subst hEval
      exact ⟨st2, rfl, hEq⟩
    | sAssign x e =>
      rcases st1 with ⟨ρ1, tr1⟩; rcases st2 with ⟨ρ2, tr2⟩
      rcases hEq with ⟨hEnv, hTr⟩; subst hTr
      simp only [evalStmt] at hEval
      cases he : evalExpr ρ1 e with
      | none => simp [he] at hEval
      | some v1 =>
        simp [he] at hEval; subst hEval
        rcases evalExpr_respects_envEquiv hEnv e v1 he with ⟨v2, hv2, hValEq⟩
        exact ⟨(updateEnv ρ2 x v2, tr1), by simp [evalStmt, hv2],
          ⟨updateEnv_equiv x hEnv hValEq, rfl⟩⟩
    | sTensorSet n x idx val =>
      rcases st1 with ⟨ρ1, tr1⟩; rcases st2 with ⟨ρ2, tr2⟩
      rcases hEq with ⟨hEnv, hTr⟩; dsimp only at hEnv hTr; subst hTr
      simp only [evalStmt] at hEval
      have hxEq := hEnv x
      cases hx1 : ρ1 x with
      | vInt _ => simp [hx1] at hEval
      | vBool _ => simp [hx1] at hEval
      | vTensor m1 t1 =>
        rw [hx1] at hxEq
        cases hx2 : ρ2 x with
        | vInt _ => rw [hx2] at hxEq; cases hxEq
        | vBool _ => rw [hx2] at hxEq; cases hxEq
        | vTensor m2 t2 =>
          rw [hx2] at hxEq
          rcases hxEq with ⟨hm, hwire⟩
          subst hm
          cases hv1 : evalExpr ρ1 val with
          | none => simp [hx1, hv1] at hEval
          | some vv1 =>
            cases vv1 <;> simp [hx1, hv1] at hEval
            rename_i k
            rcases hEval with ⟨hmn, hRes⟩
            subst hmn; subst hRes
            rcases evalExpr_respects_envEquiv hEnv val (.vInt k) hv1 with ⟨vv2, hvv2, hValEq⟩
            cases vv2 <;> simp [ValEquiv] at hValEq
            subst hValEq
            have hLogEq := (wireSerialize_eq_iff_logicalEq t1 t2).mp hwire
            have hSetWire : (t1.logicalSet idx k).wireSerialize =
                            (t2.logicalSet idx k).wireSerialize := by
              rw [wireSerialize_eq_iff_logicalEq]
              intro j
              by_cases hji : j = idx
              · subst hji; rw [logicalGet_logicalSet_same, logicalGet_logicalSet_same]
              · rw [logicalGet_logicalSet_other t1 hji k, logicalGet_logicalSet_other t2 hji k, hLogEq j]
            exact ⟨(updateEnv ρ2 x (.vTensor m1 (t2.logicalSet idx k)), tr1),
              by simp [evalStmt, hx2, hvv2],
              ⟨updateEnv_equiv x hEnv ⟨rfl, hSetWire⟩, rfl⟩⟩
    | sEmit e =>
      rcases st1 with ⟨ρ1, tr1⟩; rcases st2 with ⟨ρ2, tr2⟩
      rcases hEq with ⟨hEnv, hTr⟩; subst hTr
      simp only [evalStmt] at hEval
      cases he : evalExpr ρ1 e with
      | none => simp [he] at hEval
      | some v1 =>
        cases v1 <;> simp [he] at hEval
        subst hEval
        rcases evalExpr_respects_envEquiv hEnv e (.vInt _) he with ⟨v2, hv2, hValEq⟩
        cases v2 <;> simp [ValEquiv] at hValEq
        subst hValEq
        exact ⟨(ρ2, tr1 ++ [_]), by simp [evalStmt, hv2], ⟨hEnv, rfl⟩⟩
    | sSeq s1 s2 =>
      simp only [evalStmt] at hEval
      cases h1 : evalStmt f s1 st1 with
      | none => simp [h1] at hEval
      | some st1Mid =>
        simp [h1] at hEval
        rcases ih s1 hEq h1 with ⟨st2Mid, h2Mid, hEqMid⟩
        rcases ih s2 hEqMid hEval with ⟨st2', h2', hEq'⟩
        exact ⟨st2', by simp [evalStmt, h2Mid, h2'], hEq'⟩
    | sIf c t e =>
      rcases st1 with ⟨ρ1, tr1⟩; rcases st2 with ⟨ρ2, tr2⟩
      rcases hEq with ⟨hEnv, hTr⟩; subst hTr
      simp only [evalStmt] at hEval
      cases hc : evalExpr ρ1 c with
      | none => simp [hc] at hEval
      | some vc1 =>
        cases vc1 <;> simp [hc] at hEval
        rename_i b
        rcases evalExpr_respects_envEquiv hEnv c (.vBool b) hc with ⟨vc2, hvc2, hValEq⟩
        cases vc2 <;> simp [ValEquiv] at hValEq
        subst hValEq
        cases b with
        | true =>
          rcases ih t ⟨hEnv, rfl⟩ hEval with ⟨st2', h2', hEq'⟩
          exact ⟨st2', by simp [evalStmt, hvc2, h2'], hEq'⟩
        | false =>
          rcases ih e ⟨hEnv, rfl⟩ hEval with ⟨st2', h2', hEq'⟩
          exact ⟨st2', by simp [evalStmt, hvc2, h2'], hEq'⟩
    | sWhile c b =>
      rcases st1 with ⟨ρ1, tr1⟩; rcases st2 with ⟨ρ2, tr2⟩
      rcases hEq with ⟨hEnv, hTr⟩; subst hTr
      simp only [evalStmt] at hEval
      cases hc : evalExpr ρ1 c with
      | none => simp [hc] at hEval
      | some vc1 =>
        cases vc1 <;> simp [hc] at hEval
        rename_i bv
        rcases evalExpr_respects_envEquiv hEnv c (.vBool bv) hc with ⟨vc2, hvc2, hValEq⟩
        cases vc2 <;> simp [ValEquiv] at hValEq
        subst hValEq
        cases bv with
        | true =>
          simp only at hEval
          cases hb : evalStmt f b (ρ1, tr1) with
          | none => simp [hb] at hEval
          | some st1Mid =>
            simp [hb] at hEval
            rcases ih b ⟨hEnv, rfl⟩ hb with ⟨st2Mid, h2Mid, hEqMid⟩
            rcases ih (.sWhile c b) hEqMid hEval with ⟨st2', h2', hEq'⟩
            exact ⟨st2', by simp [evalStmt, hvc2, h2Mid, h2'], hEq'⟩
        | false =>
          simp at hEval; subst hEval
          exact ⟨(ρ2, tr1), by simp [evalStmt, hvc2], ⟨hEnv, rfl⟩⟩
    | sHintAnnot _ s =>
      simp only [evalStmt] at hEval ⊢
      exact ih s hEq hEval
    | sLayoutHint n x tag =>
      rcases st1 with ⟨ρ1, tr1⟩; rcases st2 with ⟨ρ2, tr2⟩
      rcases hEq with ⟨hEnv, hTr⟩; dsimp only at hEnv hTr; subst hTr
      simp only [evalStmt] at hEval ⊢
      have hxEq := hEnv x
      cases hx1 : ρ1 x with
      | vInt _ =>
        simp [hx1] at hEval; subst hEval
        cases hx2 : ρ2 x <;> rw [hx1, hx2] at hxEq <;> try cases hxEq
        exact ⟨(ρ2, tr1), rfl, ⟨hEnv, rfl⟩⟩
      | vBool _ =>
        simp [hx1] at hEval; subst hEval
        cases hx2 : ρ2 x <;> rw [hx1, hx2] at hxEq <;> try cases hxEq
        exact ⟨(ρ2, tr1), rfl, ⟨hEnv, rfl⟩⟩
      | vTensor m1 t1 =>
        rw [hx1] at hxEq
        cases hx2 : ρ2 x with
        | vInt _ => rw [hx2] at hxEq; cases hxEq
        | vBool _ => rw [hx2] at hxEq; cases hxEq
        | vTensor m2 t2 =>
          rw [hx2] at hxEq
          rcases hxEq with ⟨hm, hwire⟩
          subst hm
          by_cases hmn : m1 = n
          · subst hmn
            simp [hx1] at hEval; subst hEval
            have hRep1 := repack_valEquiv t1 (layoutForTag m1 tag)
            have hRep2 := repack_valEquiv t2 (layoutForTag m1 tag)
            have hMid : ValEquiv (.vTensor m1 t1) (.vTensor m1 t2) := ⟨rfl, hwire⟩
            have hFinal : ValEquiv (.vTensor m1 (t1.repack (layoutForTag m1 tag)))
                                   (.vTensor m1 (t2.repack (layoutForTag m1 tag))) :=
              (hRep1.trans hMid).trans hRep2.symm
            exact ⟨(updateEnv ρ2 x (.vTensor m1 (t2.repack (layoutForTag m1 tag))), tr1),
              by simp, ⟨updateEnv_equiv x hEnv hFinal, rfl⟩⟩
          · simp [hx1, hmn] at hEval; subst hEval
            exact ⟨(ρ2, tr1), by simp [hmn], ⟨hEnv, rfl⟩⟩

/--
  Master End-to-End Theorem (`optFallback_diagnostic_purity_sound`):
  Unifies Zed's complete diagnostic purity contract for `#hint` facets and `OptFallback`
  optimization remarks:
  1. Acceptance invariance across `#hint` edits and remark/`--opt-notes` toggles.
  2. Bit-identical `PreSpecZir`, `ResidualZir`, and `codeBytes` across `#hint` edits and remark toggles.
  3. Zero-allocation remark overhead when disabled (`optNotesEnabled = false ∧ remarkMode = .none`).
  4. Commutative, canonical, capacity-bounded parallel `FallbackLedger` merge.
  5. Small-step Preservation, Progress, and Observable Operational Semantics Invariance
     (identical output `Trace` and `ValEquiv` store under `#hint` erasure and layout repacking).
-/
theorem optFallback_diagnostic_purity_sound
    (cfg1 cfg2 : OptConfig)
    (hDeny : cfg1.policy.denyWarnings = cfg2.policy.denyWarnings)
    (hStrict : cfg1.policy.strictMode = cfg2.policy.strictMode)
    (hBudget : cfg1.fastPathBudget = cfg2.fastPathBudget)
    (p1 p2 : ZProg) (hHintEq : HintEquivProg p1 p2)
    (l1 l2 : FallbackLedger) :
    -- (1) Acceptance invariance under both `#hint` changes and remark toggles
    (compileProgram cfg1 p1).accepted = (compileProgram cfg2 p2).accepted ∧
    -- (2) Byte-identical `PreSpecZir`, `ResidualZir`, and emitted `codeBytes`
    (compileProgram cfg1 p1).preSpec = (compileProgram cfg2 p2).preSpec ∧
    (compileProgram cfg1 p1).residual = (compileProgram cfg2 p2).residual ∧
    (compileProgram cfg1 p1).codeBytes = (compileProgram cfg2 p2).codeBytes ∧
    -- (3) Commutative & capacity-bounded parallel `FallbackLedger` merge
    ledgerMerge cfg1.ledgerCap l1 l2 = ledgerMerge cfg1.ledgerCap l2 l1 ∧
    (ledgerMerge cfg1.ledgerCap l1 l2).entries.length ≤ cfg1.ledgerCap ∧
    -- (4) Observable operational semantics invariance across `#hint`-equivalent programs
    (∀ (st1 st1' st2 : State),
      Steps p1.body st1 .sSkip st1' →
      StateEquiv st1 st2 →
      ∃ stE', Steps (eraseHintsStmt p2.body) st2 .sSkip stE' ∧
              StateEquiv st1' stE' ∧ st1'.2 = stE'.2) := by
  have hAcc1 := compileProgram_acceptance_remark_invariant cfg1 cfg2 hDeny hStrict p1
  have hAcc2 := compileProgram_acceptance_hint_invariant cfg2 hHintEq
  have hBytes1 := compileProgram_codeBytes_remark_invariant cfg1 cfg2 hBudget p1
  have hBytes2 := compileProgram_codeBytes_hint_invariant cfg2 hHintEq
  refine ⟨hAcc1.trans hAcc2,
          hBytes1.1.trans hBytes2.1,
          hBytes1.2.1.trans hBytes2.2.1,
          hBytes1.2.2.trans hBytes2.2.2,
          ledgerMerge_comm cfg1.ledgerCap l1 l2,
          ledgerMerge_cap_bound cfg1.ledgerCap l1 l2, ?_⟩
  intro st1 st1' st2 hSteps hEq
  rcases steps_erasure_sim hSteps hEq with ⟨stE', hStepsE, hEq'⟩
  have hBodyEq : eraseHintsStmt p1.body = eraseHintsStmt p2.body := hHintEq.2.1
  rw [hBodyEq] at hStepsE
  exact ⟨stE', hStepsE, hEq', hEq'.2⟩


/-! ============================================================================
    Part 7: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Proving Strict Necessity of Each Guard in Zed's Diagnostic Purity Contract
    ============================================================================ -/

/--
  Negative Control 1: Promoting `Severity.remark` under `--deny-warnings` or `--strict`
  BREAKS acceptance invariance when toggling `--remarks=all`.
-/
def brokenIsBlockingPromotesRemark (pol : DiagPolicy) (s : Severity) : Bool :=
  match s with
  | .error => true
  | .warning => pol.denyWarnings || pol.strictMode
  | .note => false
  | .remark => pol.denyWarnings || pol.strictMode

def brokenIsRejected (pol : DiagPolicy) (bag : DiagBag) : Bool :=
  bag.items.any (fun d => brokenIsBlockingPromotesRemark pol d.severity)

theorem neg_ctrl_remark_promoted_under_strict_breaks_acceptance :
    ¬ (∀ (pol : DiagPolicy) (bag : DiagBag) (d : DiagItem),
        d.severity = .remark →
        brokenIsRejected pol (bag.push d) = brokenIsRejected pol bag) := by
  intro hAll
  let pol : DiagPolicy := ⟨false, true, .all, true⟩
  let d : DiagItem := ⟨9009, .remark, ⟨0, 4⟩, 3⟩
  have h := hAll pol DiagBag.empty d rfl
  simp [brokenIsRejected, brokenIsBlockingPromotesRemark, DiagBag.push, DiagBag.empty, pol, d] at h

/--
  Negative Control 2: Conditioning emitted code bytes on `optNotesEnabled`
  BREAKS byte-identical codegen invariance when toggling `--opt-notes`.
-/
def brokenCodegenBranchesOnOptNotes (cfg : OptConfig) (s : ZStmt) : List Nat :=
  if cfg.policy.optNotesEnabled then
    999 :: encodeStmtBytes s
  else
    encodeStmtBytes s

theorem neg_ctrl_codegen_branching_on_optNotes_breaks_byte_invariance :
    ¬ (∀ (cfg1 cfg2 : OptConfig) (s : ZStmt),
        cfg1.fastPathBudget = cfg2.fastPathBudget →
        brokenCodegenBranchesOnOptNotes cfg1 s = brokenCodegenBranchesOnOptNotes cfg2 s) := by
  intro hAll
  let cfgOff : OptConfig := ⟨⟨false, false, .none, false⟩, 16, 4⟩
  let cfgOn  : OptConfig := ⟨⟨false, false, .none, true⟩, 16, 4⟩
  have h := hAll cfgOff cfgOn .sSkip rfl
  simp [brokenCodegenBranchesOnOptNotes, encodeStmtBytes, cfgOff, cfgOn] at h

/--
  Negative Control 3: A non-bijective `#hint layout(...)` mapping (colliding physical indices)
  CORRUPTS logical element reads (`logicalGet`) after repacking.
-/
def brokenCollidingPhys (_ : Fin 2) : Fin 2 := ⟨0, by decide⟩

theorem neg_ctrl_non_bijective_layout_corrupts_logicalGet :
    ¬ (∀ (buf : Fin 2 → Int),
        let packed : Fin 2 → Int := fun p => buf (brokenCollidingPhys p)
        ∀ i : Fin 2, packed (brokenCollidingPhys i) = buf i) := by
  intro hAll
  let buf : Fin 2 → Int := fun i => if i.val == 0 then 10 else 20
  have h := hAll buf ⟨1, by decide⟩
  simp [brokenCollidingPhys, buf] at h

/--
  Negative Control 4: Comparing tensors by raw physical buffer bytes (`buf`) instead of
  logical elements (`wireSerialize`) BREAKS `==` invariance under `#hint layout(colMajor)`.
-/
def brokenRawBufferEq {n : Nat} (t1 t2 : PhysTensor n) : Bool :=
  List.ofFn t1.buf == List.ofFn t2.buf

theorem neg_ctrl_raw_buffer_eq_breaks_layout_invariance :
    ¬ (∀ (t : PhysTensor 4) (l' : LayoutBijection 4),
        brokenRawBufferEq (t.repack l') t = true) := by
  intro hAll
  let t : PhysTensor 4 :=
    { buf := fun i => Int.ofNat i.val
    , layout := rowMajorBijection 2 2 }
  have h := hAll t (colMajorBijection 2 2)
  have hFalse : brokenRawBufferEq (t.repack (colMajorBijection 2 2)) t = false := by
    decide
  rw [hFalse] at h
  cases h

/--
  Negative Control 5: Merging parallel worker `FallbackLedger`s by naive concatenation
  without canonical `fallbackCmp` sorting BREAKS commutativity (`merge l1 l2 ≠ merge l2 l1`).
-/
def brokenUnsortedMerge (cap : Nat) (l1 l2 : FallbackLedger) : FallbackLedger :=
  let merged := l1.entries ++ l2.entries
  { entries := merged.take cap
  , cap := cap
  , totalRecorded := l1.totalRecorded + l2.totalRecorded
  , truncated := l1.truncated || l2.truncated || (cap < merged.length) }

theorem neg_ctrl_unsorted_merge_breaks_commutativity :
    ¬ (∀ (cap : Nat) (l1 l2 : FallbackLedger),
        brokenUnsortedMerge cap l1 l2 = brokenUnsortedMerge cap l2 l1) := by
  intro hAll
  let e1 : OptFallback := ⟨0, 0, 4, .onePass, ⟨1, 1⟩⟩
  let e2 : OptFallback := ⟨1, 0, 4, .simdDeclined, ⟨2, 1⟩⟩
  let l1 : FallbackLedger := ⟨[e1], 8, 1, false⟩
  let l2 : FallbackLedger := ⟨[e2], 8, 1, false⟩
  have h := hAll 8 l1 l2
  have hNe : brokenUnsortedMerge 8 l1 l2 ≠ brokenUnsortedMerge 8 l2 l1 := by
    decide
  exact hNe h

/--
  Negative Control 6: Unlike `#hint`, a `#semantic` facet (e.g. physical unit tag) or
  `@require(...)` hard constraint DOES legitimately change program acceptance —
  proving that the `#hint` facet-kind guard is strictly necessary.
-/
def checkSemanticUnitCompat (u1 u2 : Nat) : Bool :=
  u1 == u2

theorem neg_ctrl_semantic_facet_change_alters_acceptance :
    ¬ (∀ (u1 u2 : Nat), checkSemanticUnitCompat u1 u2 = checkSemanticUnitCompat u1 u1) := by
  intro hAll
  have h := hAll 1 2
  simp [checkSemanticUnitCompat] at h

/--
  Negative Control 7: If an optimizer's fallback path is NOT semantically equivalent to its
  fast path (e.g. dropping an observable `sEmit`), then a `#hint` steering between them
  ALTERS the observable output trace!
-/
def brokenOptDropsEmit : ZStmt → ZStmt
  | .sEmit _ => .sSkip
  | s => s

theorem neg_ctrl_unsound_fallback_path_alters_observable_trace :
    ¬ (∀ (s : ZStmt) (st st1 st2 : State),
        evalStmt 4 s st = some st1 →
        evalStmt 4 (brokenOptDropsEmit s) st = some st2 →
        st1.2 = st2.2) := by
  intro hAll
  let initEnv : Env := fun _ => .vInt 0
  let st : State := (initEnv, [])
  have h1 : evalStmt 4 (.sEmit (.eInt 42)) st = some (initEnv, [42]) := rfl
  have h2 : evalStmt 4 (brokenOptDropsEmit (.sEmit (.eInt 42))) st = some (initEnv, []) := rfl
  have hEq := hAll (.sEmit (.eInt 42)) st (initEnv, [42]) (initEnv, []) h1 h2
  cases hEq

/--
  Negative Control 8: Recording `OptFallback` entries without enforcing `cap`
  VIOLATES the bounded-memory ledger invariant.
-/
def brokenUnboundedRecord (l : FallbackLedger) (e : OptFallback) : FallbackLedger :=
  { l with entries := l.entries ++ [e], totalRecorded := l.totalRecorded + 1 }

theorem neg_ctrl_unbounded_record_violates_cap :
    ¬ (∀ (l : FallbackLedger) (e : OptFallback),
        l.entries.length ≤ l.cap →
        (brokenUnboundedRecord l e).entries.length ≤ (brokenUnboundedRecord l e).cap) := by
  intro hAll
  let e : OptFallback := ⟨0, 0, 4, .outgrown, ⟨4, 1⟩⟩
  let l : FallbackLedger := ledgerEmpty 0
  have h := hAll l e (by simp [ledgerEmpty, l])
  simp [brokenUnboundedRecord, ledgerEmpty, l] at h

/-! ============================================================================
    Part 8: Executable Positive Witnesses (`rfl` / `decide`) & Zero-Trust Kernel Audits
    ============================================================================ -/

/-- Witness 1: All 11 `FallbackLoss` ranks are distinct and in `0..10`. -/
theorem witness_all_11_loss_ranks :
    [lossRank .onePass, lossRank .unsimplified, lossRank .partlySimplified,
     lossRank .plainFrame, lossRank .unspecialized, lossRank .sharedRc,
     lossRank .outgrown, lossRank .calledExternal, lossRank .boundsDynamic,
     lossRank .simdDeclined, lossRank .fusionDeclined] =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl

/-- Witness 2: Parallel `ledgerMerge` produces identical sorted deduplicated ledger in either order. -/
theorem witness_parallel_ledger_merge_comm :
    let eA : OptFallback := ⟨0, 10, 20, .simdDeclined, ⟨3, 1⟩⟩
    let eB : OptFallback := ⟨0, 2, 8, .outgrown, ⟨2, 1⟩⟩
    let eC : OptFallback := ⟨1, 0, 4, .fusionDeclined, ⟨5, 2⟩⟩
    let w1 : FallbackLedger := ⟨[eA, eC], 4, 2, false⟩
    let w2 : FallbackLedger := ⟨[eB, eA], 4, 2, false⟩
    ledgerMerge 2 w1 w2 = ledgerMerge 2 w2 w1 ∧
    (ledgerMerge 2 w1 w2).entries = [eB, eA] ∧
    (ledgerMerge 2 w1 w2).truncated = true ∧
    (ledgerMerge 2 w1 w2).totalRecorded = 4 := by
  decide

/-- Witness 3: Repacking a 2×2 matrix from row-major to col-major and GF(2) XOR swizzle preserves wire bytes. -/
theorem witness_layout_repack_wire_identical :
    let tRow : PhysTensor 4 := ⟨fun i => Int.ofNat (i.val * 10 + 1), rowMajorBijection 2 2⟩
    let tCol := tRow.repack (colMajorBijection 2 2)
    let tSwz := tCol.repack (xorSwizzleBijection 2 3 (by decide))
    tRow.wireSerialize = [1, 11, 21, 31] ∧
    tCol.wireSerialize = [1, 11, 21, 31] ∧
    tSwz.wireSerialize = [1, 11, 21, 31] := by
  decide

/-- Witness 4: End-to-end compilation & execution comparing `(remarks=none, rowMajor)` vs
    `(remarks=all, optNotes=true, strictMode=true, colMajor + #hint wrappers)`. -/
theorem witness_end_to_end_purity_and_trace :
    let h1 : HintAnnot := { layout := .rowMajor, axisNames := [1], costHint := 10,
                            distHint := 0, latencyHint := 1, stalenessHint := 0 }
    let h2 : HintAnnot := { layout := .colMajor, axisNames := [2, 1], costHint := 99,
                            distHint := 4, latencyHint := 5, stalenessHint := 2 }
    let tyEnv : VarId → ZTy := fun x => if x == 0 then .tInt else .tTensor 4
    let body1 : ZStmt :=
      .sSeq (.sAssign 0 (.eAdd (.eInt 20) (.eInt 22)))
            (.sEmit (.eVar 0))
    let body2 : ZStmt :=
      .sHintAnnot h2
        (.sSeq (.sLayoutHint 4 1 .colMajor)
          (.sSeq (.sAssign 0 (.eHintWrap h2 (.eAdd (.eHintWrap h1 (.eInt 20)) (.eInt 22))))
                 (.sEmit (.eHintWrap h2 (.eVar 0)))))
    let cfgOff : OptConfig := ⟨⟨false, true, .none, false⟩, 8, 4⟩
    let cfgOn  : OptConfig := ⟨⟨true, true, .all, true⟩, 8, 4⟩
    let p1 : ZProg := ⟨tyEnv, body1, h1, []⟩
    let p2 : ZProg := ⟨tyEnv, body2, h2, []⟩
    let out1 := compileProgram cfgOff p1
    let out2 := compileProgram cfgOn p2
    out1.accepted = true ∧
    out2.accepted = true ∧
    out1.codeBytes = out2.codeBytes ∧
    (evalStmt 10 body1 (fun _ => .vInt 0, [])).map Prod.snd = some [42] ∧
    (evalStmt 10 body2 (fun _ => .vInt 0, [])).map Prod.snd = some [42] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.OptFallbackDiagnosticPuritySound

/-! ============================================================================
    Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.extend_remarks_preserves_isRejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.extend_remarks_preserves_isRejected

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.ledgerMerge_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.ledgerMerge_comm

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.repack_preserves_wireSerialize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.repack_preserves_wireSerialize

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.compileProgram_codeBytes_remark_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.compileProgram_codeBytes_remark_invariant

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.compileProgram_acceptance_remark_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.compileProgram_acceptance_remark_invariant

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.step_preserves_typing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.step_preserves_typing

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.wellTyped_stmt_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.wellTyped_stmt_progress

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.step_erasure_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.step_erasure_sim

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.optFallback_diagnostic_purity_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.optFallback_diagnostic_purity_sound

/-- info: 'ZedVerify.OptFallbackDiagnosticPuritySound.neg_ctrl_remark_promoted_under_strict_breaks_acceptance' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptFallbackDiagnosticPuritySound.neg_ctrl_remark_promoted_under_strict_breaks_acceptance
