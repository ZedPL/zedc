/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Type-Aware `--fix-plan` Fallback Generation & In-Memory Checker Gate
  Guaranteeing Zero Ill-Typed Repairs (Issue #19)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/VerifiedFixPlanTypeSoundFallback.lean
  Mirrors:
    - zed/selfhost/check/match_repairs.zed (`default_fallback_for_expected`)
    - zed/selfhost/check/repairs.zed (`synthesize_failure_repairs`, `verify_repair`, `push_verified`)
    - zed/selfhost/check/failure.zed (`emit_subtype_failure`)
    - zed/selfhost/diag/repair.zed (`RepairSafety`, `TextEdit`, `RepairOption`, `repair_safety_le`)
    - zed/selfhost/diag/fix_plan.zed (`FixPlanEntry`, `DiagnosticFixPlan`, `project_one_diag`,
        `fix_plan_from_diagnostics`)
    - zed/selfhost/zedc/mcp_patch_rpc.zed (`select_verified_repair`, `apply_and_format_repair`)
    - design/04-type-system-and-verification/07-diagnostics-and-repairs.md (§4.3)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Primitive Domains, `RepairSafety` 7-Tier Lattice, & Type / Fallback Expression AST
    Part 2 — Type-Aware Fallback Expression Synthesis (`synthFallback` & `synthFallbackAvoiding`),
             Soundness, Completeness on Inhabited Types, & Forbidden-Atom Avoidance
    Part 3 — Text Edits, Span Validation, Content-Digest Binding, & Machine-Applicability (`A1-19`)
    Part 4 — Abstract In-Memory Compiler / Checker Gate (`InMemoryCheckerEnv`, `verifyRepairInMemory`)
    Part 5 — Verified `--fix-plan` Projection Pipeline (`buildVerifiedFixPlan`, `A1-19`, `A1-20`)
    Part 6 — Zero-Ill-Typed-Repairs Soundness, Headline Bounds, Safety Monotonicity,
             Accounting Conservation, Determinism, & Master Soundness Theorem
    Part 7 — Negative-Control Counterexample & Refutation Theorems (6 concrete refutations)
    Part 8 — `#print axioms` Kernel Trust Verification
-/

namespace ZedVerify.VerifiedFixPlanTypeSoundFallback

-- ============================================================================
-- Part 1: Primitive Domains, `RepairSafety` Lattice, & Type / Fallback AST
-- ============================================================================

abbrev AtomTag := String
abbrev TypeName := String
abbrev DiagCode := String
abbrev FileId := Nat
abbrev Digest := Nat

/-- Closed 7-variant semantic safety classification for verified surface repairs
    (`design/04-07 §4.3`, mirroring `zed/selfhost/diag/repair.zed`). -/
inductive RepairSafety where
  | formatOnly
  | behaviorPreserving
  | localControlOrFallback
  | apiChanging
  | capabilityOrTargetChanging
  | precisionOrOrderRelaxing
  | proofWaiver
  deriving DecidableEq, Repr

/-- Integer rank `0..=6` matching `repair_safety_rank` in `zed/selfhost/diag/repair.zed`. -/
def safetyRank : RepairSafety → Nat
  | .formatOnly => 0
  | .behaviorPreserving => 1
  | .localControlOrFallback => 2
  | .apiChanging => 3
  | .capabilityOrTargetChanging => 4
  | .precisionOrOrderRelaxing => 5
  | .proofWaiver => 6

/-- Total order predicate `a ≤ b` on `RepairSafety` (`repair_safety_le`). -/
def safetyLe (a b : RepairSafety) : Bool :=
  decide (safetyRank a ≤ safetyRank b)

theorem safetyRank_injective (a b : RepairSafety) (h : safetyRank a = safetyRank b) : a = b := by
  cases a <;> cases b <;> simp [safetyRank] at h <;> rfl

theorem safetyLe_refl (a : RepairSafety) : safetyLe a a = true := by
  simp [safetyLe]

theorem safetyLe_trans {a b c : RepairSafety}
    (hab : safetyLe a b = true) (hbc : safetyLe b c = true) : safetyLe a c = true := by
  simp only [safetyLe, decide_eq_true_eq] at *
  exact Nat.le_trans hab hbc

theorem safetyLe_antisymm {a b : RepairSafety}
    (hab : safetyLe a b = true) (hba : safetyLe b a = true) : a = b := by
  simp only [safetyLe, decide_eq_true_eq] at *
  exact safetyRank_injective a b (Nat.le_antisymm hab hba)

theorem safetyLe_total (a b : RepairSafety) : safetyLe a b = true ∨ safetyLe b a = true := by
  simp only [safetyLe, decide_eq_true_eq]
  exact Nat.le_total (safetyRank a) (safetyRank b)

/-- Closed integer range `[lo..=hi]` representing refined Zed integer types `int[lo..=hi]`. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Decidable range membership `lo ≤ n ∧ n ≤ hi`. -/
def IntRange.contains (r : IntRange) (n : Int) : Bool :=
  decide (r.lo ≤ n ∧ n ≤ r.hi)

/-- Core Zed type AST relevant to type-aware fallback literal synthesis.
    Tuples of arbitrary arity are represented via nested `pair` types. -/
inductive ZedTy where
  | unit
  | bool
  | boolLit (b : Bool)
  | int (r : IntRange)
  | rat
  | float
  | utf8String
  | array (elem : ZedTy) (fixedLen : Option Nat)
  | pair (fst snd : ZedTy)
  | atom (tag : AtomTag)
  | union (lhs rhs : ZedTy)
  | opaqueTy (name : TypeName)
  | never
  deriving DecidableEq, Repr

/-- Surface fallback expressions emitted by repair synthesizers. -/
inductive FallbackExpr where
  | unitLit
  | boolLit (b : Bool)
  | intLit (n : Int)
  | ratZero
  | floatZero
  | strEmpty
  | arrayLit (elems : List FallbackExpr)
  | pairLit (fst snd : FallbackExpr)
  | atomLit (tag : AtomTag)
  | ellipsisPlaceholder
  deriving Repr

-- Surface syntax renderer for fallback expressions.
mutual
  /-- Renders a `FallbackExpr` to Zed surface syntax. -/
  def renderFallback : FallbackExpr → String
    | .unitLit => "()"
    | .boolLit true => "true"
    | .boolLit false => "false"
    | .intLit n => toString n
    | .ratZero => "0r"
    | .floatZero => "0.0"
    | .strEmpty => "\"\""
    | .arrayLit es => "[" ++ renderFallbackList es ++ "]"
    | .pairLit a b => "(" ++ renderFallback a ++ ", " ++ renderFallback b ++ ")"
    | .atomLit tag => "#" ++ tag
    | .ellipsisPlaceholder => "..."

  /-- Renders a comma-separated list of `FallbackExpr` values. -/
  def renderFallbackList : List FallbackExpr → String
    | [] => ""
    | [e] => renderFallback e
    | e :: es => renderFallback e ++ ", " ++ renderFallbackList es
end

/-- Typing judgment `HasType e ty` for fallback expressions against Zed types.
    Note: `ellipsisPlaceholder`, `opaqueTy`, and `never` have NO typing rules. -/
inductive HasType : FallbackExpr → ZedTy → Prop where
  | unit : HasType .unitLit .unit
  | bool (b : Bool) : HasType (.boolLit b) .bool
  | boolLit (b : Bool) : HasType (.boolLit b) (.boolLit b)
  | int (n : Int) (r : IntRange) (hlo : r.lo ≤ n) (hhi : n ≤ r.hi) :
      HasType (.intLit n) (.int r)
  | rat : HasType .ratZero .rat
  | float : HasType .floatZero .float
  | utf8String : HasType .strEmpty .utf8String
  | arrayDyn (es : List FallbackExpr) (elem : ZedTy)
      (hall : ∀ e ∈ es, HasType e elem) :
      HasType (.arrayLit es) (.array elem none)
  | arrayFixed (es : List FallbackExpr) (elem : ZedTy) (k : Nat)
      (hlen : es.length = k) (hall : ∀ e ∈ es, HasType e elem) :
      HasType (.arrayLit es) (.array elem (some k))
  | pair {a b : FallbackExpr} {t1 t2 : ZedTy}
      (ha : HasType a t1) (hb : HasType b t2) :
      HasType (.pairLit a b) (.pair t1 t2)
  | atom (tag : AtomTag) : HasType (.atomLit tag) (.atom tag)
  | unionLeft {e : FallbackExpr} {lhs rhs : ZedTy} (h : HasType e lhs) :
      HasType e (.union lhs rhs)
  | unionRight {e : FallbackExpr} {lhs rhs : ZedTy} (h : HasType e rhs) :
      HasType e (.union lhs rhs)

-- Forbidden-atom occurrence predicate on fallback expressions.
mutual
  /-- Returns `true` iff `e` mentions any atom tag in `forbidden`. -/
  def usesForbiddenAtom (forbidden : List AtomTag) : FallbackExpr → Bool
    | .atomLit tag => forbidden.contains tag
    | .arrayLit es => usesForbiddenAtomList forbidden es
    | .pairLit a b => usesForbiddenAtom forbidden a || usesForbiddenAtom forbidden b
    | _ => false

  /-- Returns `true` iff any expression in `es` mentions an atom tag in `forbidden`. -/
  def usesForbiddenAtomList (forbidden : List AtomTag) : List FallbackExpr → Bool
    | [] => false
    | e :: es => usesForbiddenAtom forbidden e || usesForbiddenAtomList forbidden es
end

theorem usesForbiddenAtomList_eq_false_iff (forbidden : List AtomTag) (es : List FallbackExpr) :
    usesForbiddenAtomList forbidden es = false ↔
      ∀ e ∈ es, usesForbiddenAtom forbidden e = false := by
  induction es with
  | nil => simp [usesForbiddenAtomList]
  | cons x xs ih =>
      simp [usesForbiddenAtomList, Bool.or_eq_false_iff, ih]

theorem usesForbiddenAtomList_replicate_false (forbidden : List AtomTag) (k : Nat)
    (e : FallbackExpr) (h : usesForbiddenAtom forbidden e = false) :
    usesForbiddenAtomList forbidden (List.replicate k e) = false := by
  rw [usesForbiddenAtomList_eq_false_iff]
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  exact h

/-- Decidable executable type-checker for fallback expressions against `ZedTy`. -/
def checkFallbackExpr : FallbackExpr → ZedTy → Bool
  | .unitLit, .unit => true
  | .boolLit _, .bool => true
  | .boolLit b1, .boolLit b2 => b1 == b2
  | .intLit n, .int r => r.contains n
  | .ratZero, .rat => true
  | .floatZero, .float => true
  | .strEmpty, .utf8String => true
  | .arrayLit es, .array elem none => checkFallbackAll es elem
  | .arrayLit es, .array elem (some k) => (es.length == k) && checkFallbackAll es elem
  | .pairLit a b, .pair t1 t2 => checkFallbackExpr a t1 && checkFallbackExpr b t2
  | .atomLit t1, .atom t2 => t1 == t2
  | e, .union lhs rhs => checkFallbackExpr e lhs || checkFallbackExpr e rhs
  | _, _ => false
where
  checkFallbackAll : List FallbackExpr → ZedTy → Bool
    | [], _ => true
    | e :: es, ty => checkFallbackExpr e ty && checkFallbackAll es ty

theorem checkFallbackAll_eq_true_iff (es : List FallbackExpr) (elem : ZedTy) :
    checkFallbackExpr.checkFallbackAll es elem = true ↔
      ∀ e ∈ es, checkFallbackExpr e elem = true := by
  induction es with
  | nil => simp [checkFallbackExpr.checkFallbackAll]
  | cons x xs ih =>
      simp [checkFallbackExpr.checkFallbackAll, ih]

theorem checkFallbackExpr_sound : ∀ (e : FallbackExpr) (ty : ZedTy),
    checkFallbackExpr e ty = true → HasType e ty := by
  intro e ty
  induction ty generalizing e with
  | unit =>
      cases e <;> simp [checkFallbackExpr]
      exact HasType.unit
  | bool =>
      cases e <;> simp [checkFallbackExpr]
      exact HasType.bool _
  | boolLit b =>
      cases e <;> simp [checkFallbackExpr]
      intro h; subst h; exact HasType.boolLit _
  | int r =>
      cases e <;> simp [checkFallbackExpr, IntRange.contains]
      intro hlo hhi; exact HasType.int _ r hlo hhi
  | rat =>
      cases e <;> simp [checkFallbackExpr]
      exact HasType.rat
  | float =>
      cases e <;> simp [checkFallbackExpr]
      exact HasType.float
  | utf8String =>
      cases e <;> simp [checkFallbackExpr]
      exact HasType.utf8String
  | array elem fixedLen ih =>
      cases fixedLen with
      | none =>
          cases e <;> simp [checkFallbackExpr]
          case arrayLit es =>
            intro hall
            rw [checkFallbackAll_eq_true_iff] at hall
            exact HasType.arrayDyn es elem (fun y hy => ih y (hall y hy))
      | some k =>
          cases e <;> simp [checkFallbackExpr]
          case arrayLit es =>
            intro hlen hall
            rw [checkFallbackAll_eq_true_iff] at hall
            exact HasType.arrayFixed es elem k hlen (fun y hy => ih y (hall y hy))
  | pair t1 t2 ih1 ih2 =>
      cases e <;> simp [checkFallbackExpr]
      case pairLit a b =>
        intro ha hb
        exact HasType.pair (ih1 a ha) (ih2 b hb)
  | atom tag =>
      cases e <;> simp [checkFallbackExpr]
      intro h; subst h; exact HasType.atom _
  | union lhs rhs ihl ihr =>
      intro h
      cases e <;> simp [checkFallbackExpr] at h
      all_goals
        cases h with
        | inl hl => exact HasType.unionLeft (ihl _ hl)
        | inr hr => exact HasType.unionRight (ihr _ hr)
  | opaqueTy _ =>
      cases e <;> simp [checkFallbackExpr]
  | never =>
      cases e <;> simp [checkFallbackExpr]

theorem checkFallbackExpr_complete : ∀ {e : FallbackExpr} {ty : ZedTy},
    HasType e ty → checkFallbackExpr e ty = true := by
  intro e ty h
  induction h with
  | unit => simp [checkFallbackExpr]
  | bool _ => simp [checkFallbackExpr]
  | boolLit _ => simp [checkFallbackExpr]
  | int _ _ hlo hhi => simp [checkFallbackExpr, IntRange.contains, hlo, hhi]
  | rat => simp [checkFallbackExpr]
  | float => simp [checkFallbackExpr]
  | utf8String => simp [checkFallbackExpr]
  | arrayDyn es elem _ ih =>
      simp only [checkFallbackExpr]
      exact (checkFallbackAll_eq_true_iff es elem).mpr ih
  | arrayFixed es elem k hlen _ ih =>
      simp only [checkFallbackExpr, Bool.and_eq_true, beq_iff_eq]
      exact ⟨hlen, (checkFallbackAll_eq_true_iff es elem).mpr ih⟩
  | pair _ _ iha ihb =>
      simp only [checkFallbackExpr, Bool.and_eq_true]
      exact ⟨iha, ihb⟩
  | atom _ => simp [checkFallbackExpr]
  | unionLeft _ ih =>
      cases e <;> simp [checkFallbackExpr, ih]
  | unionRight _ ih =>
      cases e <;> simp [checkFallbackExpr, ih]

theorem checkFallbackExpr_iff_hasType (e : FallbackExpr) (ty : ZedTy) :
    checkFallbackExpr e ty = true ↔ HasType e ty :=
  ⟨checkFallbackExpr_sound e ty, checkFallbackExpr_complete⟩

-- ============================================================================
-- Part 2: Type-Aware Fallback Expression Synthesis (`synthFallback`)
-- ============================================================================

/-- Type-aware fallback literal synthesizer (Issue #19 fix replacing naive `_ -> "0"`).
    Returns `some e` ONLY when `e` is guaranteed to inhabit `ty` without using any
    atom tag in `forbidden`, and `none` when no such fallback exists. -/
def synthFallbackAvoiding (forbidden : List AtomTag) : ZedTy → Option FallbackExpr
  | .unit => some .unitLit
  | .bool => some (.boolLit false)
  | .boolLit b => some (.boolLit b)
  | .int r =>
      if r.lo ≤ 0 ∧ 0 ≤ r.hi then
        some (.intLit 0)
      else if r.lo ≤ r.hi then
        some (.intLit r.lo)
      else
        none
  | .rat => some .ratZero
  | .float => some .floatZero
  | .utf8String => some .strEmpty
  | .array _ none => some (.arrayLit [])
  | .array _ (some 0) => some (.arrayLit [])
  | .array elem (some (k + 1)) =>
      match synthFallbackAvoiding forbidden elem with
      | some e => some (.arrayLit (List.replicate (k + 1) e))
      | none => none
  | .pair t1 t2 =>
      match synthFallbackAvoiding forbidden t1, synthFallbackAvoiding forbidden t2 with
      | some a, some b => some (.pairLit a b)
      | _, _ => none
  | .atom tag =>
      if forbidden.contains tag then none else some (.atomLit tag)
  | .union lhs rhs =>
      match synthFallbackAvoiding forbidden lhs with
      | some e => some e
      | none => synthFallbackAvoiding forbidden rhs
  | .opaqueTy _ => none
  | .never => none

/-- Unconstrained type-aware fallback synthesizer (`forbidden = []`). -/
def synthFallback (ty : ZedTy) : Option FallbackExpr :=
  synthFallbackAvoiding [] ty

/-- Mutual soundness + forbidden-atom avoidance theorem for `synthFallbackAvoiding`. -/
theorem synthFallbackAvoiding_sound (forbidden : List AtomTag) :
    ∀ (ty : ZedTy) (e : FallbackExpr),
      synthFallbackAvoiding forbidden ty = some e →
      HasType e ty ∧ usesForbiddenAtom forbidden e = false := by
  intro ty
  induction ty with
  | unit =>
      intro e h
      simp [synthFallbackAvoiding] at h
      subst h
      exact ⟨HasType.unit, rfl⟩
  | bool =>
      intro e h
      simp [synthFallbackAvoiding] at h
      subst h
      exact ⟨HasType.bool false, rfl⟩
  | boolLit b =>
      intro e h
      simp [synthFallbackAvoiding] at h
      subst h
      exact ⟨HasType.boolLit b, rfl⟩
  | int r =>
      intro e h
      simp only [synthFallbackAvoiding] at h
      split at h
      · next h0 =>
          injection h with he; subst he
          exact ⟨HasType.int 0 r h0.1 h0.2, rfl⟩
      · split at h
        · next hle =>
            injection h with he; subst he
            exact ⟨HasType.int r.lo r (Int.le_refl r.lo) hle, rfl⟩
        · cases h
  | rat =>
      intro e h
      simp [synthFallbackAvoiding] at h
      subst h
      exact ⟨HasType.rat, rfl⟩
  | float =>
      intro e h
      simp [synthFallbackAvoiding] at h
      subst h
      exact ⟨HasType.float, rfl⟩
  | utf8String =>
      intro e h
      simp [synthFallbackAvoiding] at h
      subst h
      exact ⟨HasType.utf8String, rfl⟩
  | array elem fixedLen ih =>
      intro e h
      cases fixedLen with
      | none =>
          simp [synthFallbackAvoiding] at h
          subst h
          refine ⟨HasType.arrayDyn [] elem (by intro x hx; cases hx), rfl⟩
      | some k =>
          cases k with
          | zero =>
              simp [synthFallbackAvoiding] at h
              subst h
              refine ⟨HasType.arrayFixed [] elem 0 rfl (by intro x hx; cases hx), rfl⟩
          | succ m =>
              simp only [synthFallbackAvoiding] at h
              cases hrec : synthFallbackAvoiding forbidden elem with
              | none => rw [hrec] at h; cases h
              | some e0 =>
                  rw [hrec] at h
                  injection h with he; subst he
                  have ⟨hty0, hforb0⟩ := ih e0 hrec
                  refine ⟨HasType.arrayFixed _ elem (m + 1) List.length_replicate ?_, ?_⟩
                  · intro x hx
                    rw [List.eq_of_mem_replicate hx]
                    exact hty0
                  · exact usesForbiddenAtomList_replicate_false forbidden (m + 1) e0 hforb0
  | pair t1 t2 ih1 ih2 =>
      intro e h
      simp only [synthFallbackAvoiding] at h
      cases h1 : synthFallbackAvoiding forbidden t1 with
      | none => rw [h1] at h; cases h
      | some a =>
          rw [h1] at h
          cases h2 : synthFallbackAvoiding forbidden t2 with
          | none => rw [h2] at h; cases h
          | some b =>
              rw [h2] at h
              injection h with he; subst he
              have ⟨ha, hfa⟩ := ih1 a h1
              have ⟨hb, hfb⟩ := ih2 b h2
              exact ⟨HasType.pair ha hb, by simp [usesForbiddenAtom, hfa, hfb]⟩
  | atom tag =>
      intro e h
      simp only [synthFallbackAvoiding] at h
      cases hc : forbidden.contains tag with
      | true => rw [hc] at h; simp at h
      | false =>
          rw [hc] at h; simp at h; subst h
          exact ⟨HasType.atom tag, hc⟩
  | union lhs rhs ihl ihr =>
      intro e h
      simp only [synthFallbackAvoiding] at h
      cases hl : synthFallbackAvoiding forbidden lhs with
      | some e0 =>
          rw [hl] at h
          injection h with he; subst he
          have ⟨hty0, hf0⟩ := ihl e0 hl
          exact ⟨HasType.unionLeft hty0, hf0⟩
      | none =>
          rw [hl] at h
          have ⟨hty1, hf1⟩ := ihr e h
          exact ⟨HasType.unionRight hty1, hf1⟩
  | opaqueTy _ =>
      intro e h; simp [synthFallbackAvoiding] at h
  | never =>
      intro e h; simp [synthFallbackAvoiding] at h

/-- Core soundness theorem for `synthFallback`: every synthesized fallback is well-typed. -/
theorem synthFallback_sound (ty : ZedTy) (e : FallbackExpr)
    (h : synthFallback ty = some e) : HasType e ty :=
  (synthFallbackAvoiding_sound [] ty e h).1

/-- Executable checker agrees with `synthFallback` on every synthesized fallback. -/
theorem synthFallback_check_true (ty : ZedTy) (e : FallbackExpr)
    (h : synthFallback ty = some e) : checkFallbackExpr e ty = true :=
  checkFallbackExpr_complete (synthFallback_sound ty e h)

/-- `ellipsisPlaceholder` (`"..."`) is never well-typed for any `ZedTy`. -/
theorem ellipsis_never_hasType : ∀ (ty : ZedTy), ¬ HasType .ellipsisPlaceholder ty := by
  intro ty h
  induction ty with
  | union lhs rhs ihl ihr =>
      cases h with
      | unionLeft hl => exact ihl hl
      | unionRight hr => exact ihr hr
  | _ => cases h

/-- `synthFallbackAvoiding` never emits the invalid `"..."` ellipsis placeholder. -/
theorem synthFallbackAvoiding_never_ellipsis (forbidden : List AtomTag) (ty : ZedTy)
    (e : FallbackExpr) (h : synthFallbackAvoiding forbidden ty = some e) :
    e ≠ .ellipsisPlaceholder := by
  intro heq
  subst heq
  exact ellipsis_never_hasType ty (synthFallbackAvoiding_sound forbidden ty .ellipsisPlaceholder h).1

/-- Canonical zero preference: whenever `0 ∈ [lo..=hi]`, `synthFallback` chooses `0`. -/
theorem synthFallback_int_prefers_zero (r : IntRange) (hlo : r.lo ≤ 0) (hhi : 0 ≤ r.hi) :
    synthFallback (.int r) = some (.intLit 0) := by
  simp [synthFallback, synthFallbackAvoiding, hlo, hhi]

/-- Completeness of `synthFallbackAvoiding`: if ANY well-typed fallback avoiding `forbidden`
    exists for `ty`, then `synthFallbackAvoiding forbidden ty` succeeds with `some e'`. -/
theorem synthFallbackAvoiding_complete (forbidden : List AtomTag) {e : FallbackExpr} {ty : ZedTy}
    (hty : HasType e ty) (hforb : usesForbiddenAtom forbidden e = false) :
    ∃ e', synthFallbackAvoiding forbidden ty = some e' ∧
      HasType e' ty ∧ usesForbiddenAtom forbidden e' = false := by
  induction hty with
  | unit =>
      exact ⟨.unitLit, rfl, HasType.unit, rfl⟩
  | bool _ =>
      exact ⟨.boolLit false, rfl, HasType.bool false, rfl⟩
  | boolLit b =>
      exact ⟨.boolLit b, rfl, HasType.boolLit b, rfl⟩
  | int n r hlo hhi =>
      have hle : r.lo ≤ r.hi := Int.le_trans hlo hhi
      by_cases h0 : r.lo ≤ 0 ∧ 0 ≤ r.hi
      · exact ⟨.intLit 0, by simp [synthFallbackAvoiding, h0], HasType.int 0 r h0.1 h0.2, rfl⟩
      · exact ⟨.intLit r.lo, by simp [synthFallbackAvoiding, h0, hle],
          HasType.int r.lo r (Int.le_refl r.lo) hle, rfl⟩
  | rat =>
      exact ⟨.ratZero, rfl, HasType.rat, rfl⟩
  | float =>
      exact ⟨.floatZero, rfl, HasType.float, rfl⟩
  | utf8String =>
      exact ⟨.strEmpty, rfl, HasType.utf8String, rfl⟩
  | arrayDyn es elem _ _ =>
      exact ⟨.arrayLit [], rfl, HasType.arrayDyn [] elem (by intro x hx; cases hx), rfl⟩
  | arrayFixed es elem k hlen hall ih =>
      cases k with
      | zero =>
          exact ⟨.arrayLit [], rfl, HasType.arrayFixed [] elem 0 rfl (by intro x hx; cases hx), rfl⟩
      | succ m =>
          cases es with
          | nil => simp at hlen
          | cons e0 rest =>
              have hf0 : usesForbiddenAtom forbidden e0 = false := by
                simp [usesForbiddenAtom, usesForbiddenAtomList] at hforb
                exact hforb.1
              have ⟨e', hsynth, hty', hf'⟩ := ih e0 (List.Mem.head _) hf0
              refine ⟨.arrayLit (List.replicate (m + 1) e'), ?_, ?_, ?_⟩
              · simp [synthFallbackAvoiding, hsynth]
              · exact HasType.arrayFixed _ elem (m + 1) List.length_replicate
                  (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hty')
              · exact usesForbiddenAtomList_replicate_false forbidden (m + 1) e' hf'
  | pair _ _ iha ihb =>
      simp [usesForbiddenAtom, Bool.or_eq_false_iff] at hforb
      have ⟨a', hsa, hta, hfa⟩ := iha hforb.1
      have ⟨b', hsb, htb, hfb⟩ := ihb hforb.2
      exact ⟨.pairLit a' b', by simp [synthFallbackAvoiding, hsa, hsb],
        HasType.pair hta htb, by simp [usesForbiddenAtom, hfa, hfb]⟩
  | atom tag =>
      simp only [usesForbiddenAtom] at hforb
      exact ⟨.atomLit tag, by simp only [synthFallbackAvoiding, hforb]; rfl, HasType.atom tag, hforb⟩
  | unionLeft _ ih =>
      have ⟨e', hs', hty', hf'⟩ := ih hforb
      exact ⟨e', by simp [synthFallbackAvoiding, hs'], HasType.unionLeft hty', hf'⟩
  | @unionRight _ lhs rhs _ ih =>
      cases hl : synthFallbackAvoiding forbidden lhs with
      | some eL =>
          have ⟨htyL, hfL⟩ := synthFallbackAvoiding_sound forbidden lhs eL hl
          exact ⟨eL, by simp [synthFallbackAvoiding, hl], HasType.unionLeft htyL, hfL⟩
      | none =>
          have ⟨e', hs', hty', hf'⟩ := ih hforb
          exact ⟨e', by simp [synthFallbackAvoiding, hl, hs'], HasType.unionRight hty', hf'⟩

/-- Empty forbidden list always yields `usesForbiddenAtom [] e = false`. -/
theorem usesForbiddenAtom_nil_hasType {e : FallbackExpr} {ty : ZedTy} (h : HasType e ty) :
    usesForbiddenAtom [] e = false := by
  induction h with
  | arrayDyn es elem _ ih =>
      simp only [usesForbiddenAtom]
      rw [usesForbiddenAtomList_eq_false_iff]
      exact ih
  | arrayFixed es elem k _ _ ih =>
      simp only [usesForbiddenAtom]
      rw [usesForbiddenAtomList_eq_false_iff]
      exact ih
  | pair _ _ iha ihb =>
      simp [usesForbiddenAtom, iha, ihb]
  | atom _ => rfl
  | unionLeft _ ih => exact ih
  | unionRight _ ih => exact ih
  | _ => rfl

/-- Every inhabited type has a synthesized well-typed fallback; every uninhabited type yields `none`. -/
theorem synthFallback_complete_inhabited (ty : ZedTy) (hinh : ∃ e, HasType e ty) :
    ∃ e', synthFallback ty = some e' ∧ HasType e' ty := by
  rcases hinh with ⟨e, hty⟩
  have hforb : usesForbiddenAtom [] e = false := usesForbiddenAtom_nil_hasType hty
  have ⟨e', hs', hty', _⟩ := synthFallbackAvoiding_complete [] hty hforb
  exact ⟨e', hs', hty'⟩

theorem synthFallback_uninhabited_none (ty : ZedTy) (huninh : ¬ ∃ e, HasType e ty) :
    synthFallback ty = none := by
  cases h : synthFallback ty with
  | none => rfl
  | some e => exact absurd ⟨e, synthFallback_sound ty e h⟩ huninh

-- ============================================================================
-- Part 3: Text Edits, Span Validation, Content-Digest Binding, & `A1-19`
-- ============================================================================

/-- Byte-offset span in a specific source file (`span.types.Span`). -/
structure Span where
  file : FileId
  startPos : Nat
  endPos : Nat
  deriving DecidableEq, Repr

/-- Single machine-applicable UTF-8 text replacement (`diag.repair.TextEdit`). -/
structure TextEdit where
  span : Span
  replacement : String
  deriving DecidableEq, Repr

/-- Candidate repair option bound to a `RepairSafety` tier and expected unit digest
    (`diag.repair.RepairOption` + `design/04-07 §4.3` content-digest requirement). -/
structure RepairOption where
  description : String
  edits : List TextEdit
  safety : RepairSafety
  expectedDigest : Digest
  deriving DecidableEq, Repr

/-- `A1-19`: A repair is machine-applicable iff it carries at least one edit. -/
def isMachineApplicable (opt : RepairOption) : Bool :=
  !opt.edits.isEmpty

/-- Single-span validity check mirroring `verify_edits_against_source` in `check/repairs.zed`. -/
def spanValid (srcLen : Nat) (file : FileId) (isCharBoundary : Nat → Bool) (sp : Span) : Bool :=
  (sp.file == file) &&
  decide (sp.startPos ≤ sp.endPos) &&
  decide (sp.endPos ≤ srcLen) &&
  isCharBoundary sp.startPos &&
  isCharBoundary sp.endPos

/-- Two spans are non-overlapping iff one ends at or before the other begins. -/
def spansDisjoint (a b : Span) : Bool :=
  decide (a.endPos ≤ b.startPos ∨ b.endPos ≤ a.startPos)

/-- Checks that `sp` is disjoint from every edit span in `rest`. -/
def disjointFromAll (sp : Span) : List TextEdit → Bool
  | [] => true
  | e :: rest => spansDisjoint sp e.span && disjointFromAll sp rest

/-- Checks pairwise non-overlapping across an edit list. -/
def editsNonOverlapping : List TextEdit → Bool
  | [] => true
  | e :: rest => disjointFromAll e.span rest && editsNonOverlapping rest

/-- Full edit-batch validity against `(srcLen, file, isCharBoundary)`. -/
def editsValidForSource (srcLen : Nat) (file : FileId) (isCharBoundary : Nat → Bool)
    (edits : List TextEdit) : Bool :=
  edits.all (fun e => spanValid srcLen file isCharBoundary e.span) && editsNonOverlapping edits

/-- Content-digest match check (`design/04-07 §4.3`). -/
def digestMatches (unitDigest : Digest) (opt : RepairOption) : Bool :=
  opt.expectedDigest == unitDigest

theorem spanValid_implies_bounds {srcLen : Nat} {file : FileId} {cb : Nat → Bool} {sp : Span}
    (h : spanValid srcLen file cb sp = true) :
    sp.file = file ∧ sp.startPos ≤ sp.endPos ∧ sp.endPos ≤ srcLen ∧
      cb sp.startPos = true ∧ cb sp.endPos = true := by
  simp only [spanValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

-- ============================================================================
-- Part 4: Abstract In-Memory Compiler / Checker Gate (`InMemoryCheckerEnv`)
-- ============================================================================

/-- Compilation unit snapshot being checked by `zedc check --fix-plan`. -/
structure SourceUnit where
  file : FileId
  text : String
  byteLen : Nat
  digest : Digest
  isCharBoundary : Nat → Bool

/-- Outcome of running the in-memory parser + type-checker on a candidate patched unit. -/
inductive CheckOutcome where
  | wellTyped (remainingDiags : Nat)
  | parseError (msg : String)
  | typeError (msg : String)
  deriving DecidableEq, Repr

/-- Abstract in-memory patch applier & type-checker environment with soundness obligations. -/
structure InMemoryCheckerEnv where
  applyEdits : SourceUnit → List TextEdit → Option String
  checkSource : String → CheckOutcome
  IsWellTypedSource : String → Prop
  checker_sound : ∀ src n, checkSource src = .wellTyped n → IsWellTypedSource src
  apply_requires_valid : ∀ unit edits patched,
    applyEdits unit edits = some patched →
    editsValidForSource unit.byteLen unit.file unit.isCharBoundary edits = true

/-- Typed rejection reason emitted when the in-memory checker gate blocks a repair. -/
inductive GateRejectReason where
  | emptyEdits
  | staleDigest
  | invalidEdits
  | applyFailed
  | parseFailed (msg : String)
  | typeCheckFailed (msg : String)
  | diagRegression (beforeCount afterCount : Nat)
  deriving DecidableEq, Repr

/-- Verdict of the in-memory checker gate for a single candidate `RepairOption`. -/
inductive GateVerdict where
  | admitted (patched : String) (remainingDiags : Nat)
  | rejected (reason : GateRejectReason)
  deriving DecidableEq, Repr

/-- In-memory checker gate (`Issue #19` & `design/04-07 §4.3`):
    A candidate repair is admitted ONLY if:
      1. It is machine-applicable (non-empty edits, `A1-19`),
      2. Its expected digest matches the current unit digest,
      3. All edit spans are valid and non-overlapping against the source,
      4. In-memory patch application succeeds, AND
      5. The in-memory parser + type-checker accepts the patched source as `.wellTyped rem`
         with `rem ≤ baselineDiags` (zero parse errors, zero ill-typed expressions, no regression). -/
def verifyRepairInMemory (env : InMemoryCheckerEnv) (unit : SourceUnit) (baselineDiags : Nat)
    (opt : RepairOption) : GateVerdict :=
  if !isMachineApplicable opt then
    .rejected .emptyEdits
  else if !digestMatches unit.digest opt then
    .rejected .staleDigest
  else if !editsValidForSource unit.byteLen unit.file unit.isCharBoundary opt.edits then
    .rejected .invalidEdits
  else
    match env.applyEdits unit opt.edits with
    | none => .rejected .applyFailed
    | some patched =>
        match env.checkSource patched with
        | .parseError msg => .rejected (.parseFailed msg)
        | .typeError msg => .rejected (.typeCheckFailed msg)
        | .wellTyped rem =>
            if rem ≤ baselineDiags then
              .admitted patched rem
            else
              .rejected (.diagRegression baselineDiags rem)

/-- Soundness of the in-memory checker gate: every admitted verdict witnesses
    full validity, exact digest match, clean patch application, well-typedness,
    and non-increasing diagnostic count. -/
theorem verifyRepairInMemory_admitted_sound (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (opt : RepairOption) (patched : String) (rem : Nat)
    (h : verifyRepairInMemory env unit baselineDiags opt = .admitted patched rem) :
    isMachineApplicable opt = true ∧
    opt.expectedDigest = unit.digest ∧
    editsValidForSource unit.byteLen unit.file unit.isCharBoundary opt.edits = true ∧
    env.applyEdits unit opt.edits = some patched ∧
    env.checkSource patched = .wellTyped rem ∧
    rem ≤ baselineDiags ∧
    env.IsWellTypedSource patched := by
  unfold verifyRepairInMemory at h
  by_cases happ : isMachineApplicable opt = true
  · simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hdig : digestMatches unit.digest opt = true
    · simp only [hdig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hval : editsValidForSource unit.byteLen unit.file unit.isCharBoundary opt.edits = true
      · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hap : env.applyEdits unit opt.edits with
        | none => rw [hap] at h; cases h
        | some p =>
            rw [hap] at h
            dsimp only at h
            cases hchk : env.checkSource p with
            | parseError msg => rw [hchk] at h; cases h
            | typeError msg => rw [hchk] at h; cases h
            | wellTyped r =>
                rw [hchk] at h
                dsimp only at h
                by_cases hle : r ≤ baselineDiags
                · simp only [hle, ↓reduceIte] at h
                  injection h with hp hr
                  subst hp; subst hr
                  have hdigEq : opt.expectedDigest = unit.digest := by
                    simp only [digestMatches, beq_iff_eq] at hdig
                    exact hdig
                  exact ⟨happ, hdigEq, hval, rfl, hchk, hle, env.checker_sound p r hchk⟩
                · simp only [hle, ↓reduceIte] at h
                  cases h
      · have hvalf : editsValidForSource unit.byteLen unit.file unit.isCharBoundary opt.edits = false :=
          Bool.eq_false_iff.mpr hval
        simp only [hvalf, Bool.not_false, ↓reduceIte] at h
        cases h
    · have hdigf : digestMatches unit.digest opt = false := Bool.eq_false_iff.mpr hdig
      simp only [hdigf, Bool.not_false, ↓reduceIte] at h
      cases h
  · have happf : isMachineApplicable opt = false := Bool.eq_false_iff.mpr happ
    simp only [happf, Bool.not_false, ↓reduceIte] at h
    cases h

-- ============================================================================
-- Part 5: Verified `--fix-plan` Projection Pipeline (`buildVerifiedFixPlan`)
-- ============================================================================

/-- Diagnostic document carrying candidate repairs (`diag.model.DiagDoc`). -/
structure DiagDoc where
  code : DiagCode
  headline : String
  repairs : List RepairOption
  deriving DecidableEq, Repr

/-- Single verified eligible repair entry in a `VerifiedFixPlan`
    (mirrors `FixPlanEntry` in `zed/selfhost/diag/fix_plan.zed` plus verification witness). -/
structure FixPlanEntry where
  diagIndex : Nat
  code : DiagCode
  headlineIndex : Nat
  repairIndex : Nat
  repair : RepairOption
  verifiedPatched : String
  postDiagCount : Nat
  deriving DecidableEq, Repr

/-- Projected verified fix plan under a `RepairSafety` ceiling and in-memory checker gate
    (mirrors `DiagnosticFixPlan` in `zed/selfhost/diag/fix_plan.zed`). -/
structure VerifiedFixPlan where
  maxSafety : RepairSafety
  entries : List FixPlanEntry
  headlines : List String
  skippedSafety : Nat
  rejectedByGate : Nat
  diagnosticsWithoutRepairs : Nat
  deriving DecidableEq, Repr

/-- Internal accumulator state for projecting one diagnostic's repairs. -/
structure DiagProjState where
  entries : List FixPlanEntry
  headlines : List String
  skippedSafety : Nat
  rejectedByGate : Nat
  hasApplicable : Bool
  headlineSlot : Option Nat
  deriving DecidableEq, Repr

/-- Processes one diagnostic's repair list in input order, applying:
    - `A1-19` machine-applicability filtering,
    - `maxSafety` ceiling check,
    - `Issue #19` in-memory checker gate (`verifyRepairInMemory`), and
    - `A1-20` lazy per-diagnostic deduplicated headline insertion. -/
def projectRepairsLoop (env : InMemoryCheckerEnv) (unit : SourceUnit) (baselineDiags : Nat)
    (diag : DiagDoc) (diagIndex : Nat) (maxSafety : RepairSafety) :
    Nat → List RepairOption → DiagProjState → DiagProjState
  | _, [], st => st
  | ri, rep :: rest, st =>
      let st' :=
        if !isMachineApplicable rep then
          st
        else
          let stApp := { st with hasApplicable := true }
          if !safetyLe rep.safety maxSafety then
            { stApp with skippedSafety := stApp.skippedSafety + 1 }
          else
            match verifyRepairInMemory env unit baselineDiags rep with
            | .rejected _ =>
                { stApp with rejectedByGate := stApp.rejectedByGate + 1 }
            | .admitted patched rem =>
                let (hlIdx, headlines') :=
                  match stApp.headlineSlot with
                  | some idx => (idx, stApp.headlines)
                  | none => (stApp.headlines.length, stApp.headlines ++ [diag.headline])
                let entry : FixPlanEntry := {
                  diagIndex := diagIndex
                  code := diag.code
                  headlineIndex := hlIdx
                  repairIndex := ri
                  repair := rep
                  verifiedPatched := patched
                  postDiagCount := rem
                }
                { stApp with
                  entries := stApp.entries ++ [entry]
                  headlines := headlines'
                  headlineSlot := some hlIdx
                }
      projectRepairsLoop env unit baselineDiags diag diagIndex maxSafety (ri + 1) rest st'

/-- Internal accumulator state across the full diagnostic batch. -/
structure BatchProjState where
  entries : List FixPlanEntry
  headlines : List String
  skippedSafety : Nat
  rejectedByGate : Nat
  noRepairs : Nat
  deriving DecidableEq, Repr

/-- Folds `projectRepairsLoop` over a batch of diagnostics in input order. -/
def projectDiagsLoop (env : InMemoryCheckerEnv) (unit : SourceUnit) (baselineDiags : Nat)
    (maxSafety : RepairSafety) :
    Nat → List DiagDoc → BatchProjState → BatchProjState
  | _, [], st => st
  | di, diag :: rest, st =>
      let initOne : DiagProjState := {
        entries := st.entries
        headlines := st.headlines
        skippedSafety := st.skippedSafety
        rejectedByGate := st.rejectedByGate
        hasApplicable := false
        headlineSlot := none
      }
      let outOne := projectRepairsLoop env unit baselineDiags diag di maxSafety 0 diag.repairs initOne
      let nextBatch : BatchProjState := {
        entries := outOne.entries
        headlines := outOne.headlines
        skippedSafety := outOne.skippedSafety
        rejectedByGate := outOne.rejectedByGate
        noRepairs := if outOne.hasApplicable then st.noRepairs else st.noRepairs + 1
      }
      projectDiagsLoop env unit baselineDiags maxSafety (di + 1) rest nextBatch

/-- Top-level verified `--fix-plan` constructor (`zedc check --fix-plan --max-safety <tier>`). -/
def buildVerifiedFixPlan (env : InMemoryCheckerEnv) (unit : SourceUnit) (baselineDiags : Nat)
    (diags : List DiagDoc) (maxSafety : RepairSafety) : VerifiedFixPlan :=
  let init : BatchProjState := {
    entries := []
    headlines := []
    skippedSafety := 0
    rejectedByGate := 0
    noRepairs := 0
  }
  let fin := projectDiagsLoop env unit baselineDiags maxSafety 0 diags init
  { maxSafety := maxSafety
    entries := fin.entries
    headlines := fin.headlines
    skippedSafety := fin.skippedSafety
    rejectedByGate := fin.rejectedByGate
    diagnosticsWithoutRepairs := fin.noRepairs
  }

/-- Synthesizes a type-aware `else <pat> -> <fallback>` repair option using
    `synthFallbackAvoiding`, returning `none` if `expectedTy` has no valid fallback
    outside `unhandledTags` (never emitting `"0"` or `"..."` on uninhabited/incompatible types). -/
def synthesizeTypeAwareElseRepair (insertSpan : Span) (unitDigest : Digest)
    (patStr : String) (unhandledTags : List AtomTag) (expectedTy : ZedTy) : Option RepairOption :=
  match synthFallbackAvoiding unhandledTags expectedTy with
  | none => none
  | some expr =>
      let rhs := renderFallback expr
      some {
        description := "handle `" ++ patStr ++ "` with `else " ++ patStr ++ " -> " ++ rhs ++ "`"
        edits := [{ span := insertSpan, replacement := " else " ++ patStr ++ " -> " ++ rhs }]
        safety := .localControlOrFallback
        expectedDigest := unitDigest
      }

theorem synthesizeTypeAwareElseRepair_sound (insertSpan : Span) (unitDigest : Digest)
    (patStr : String) (unhandledTags : List AtomTag) (expectedTy : ZedTy) (opt : RepairOption)
    (h : synthesizeTypeAwareElseRepair insertSpan unitDigest patStr unhandledTags expectedTy = some opt) :
    isMachineApplicable opt = true ∧
    opt.safety = .localControlOrFallback ∧
    opt.expectedDigest = unitDigest ∧
    ∃ expr, synthFallbackAvoiding unhandledTags expectedTy = some expr ∧
      HasType expr expectedTy ∧
      usesForbiddenAtom unhandledTags expr = false := by
  unfold synthesizeTypeAwareElseRepair at h
  cases hs : synthFallbackAvoiding unhandledTags expectedTy with
  | none => rw [hs] at h; cases h
  | some expr =>
      rw [hs] at h
      injection h with hopt; subst hopt
      have ⟨hty, hf⟩ := synthFallbackAvoiding_sound unhandledTags expectedTy expr hs
      exact ⟨rfl, rfl, rfl, expr, rfl, hty, hf⟩

-- ============================================================================
-- Part 6: Soundness, Headline Bounds, Accounting Conservation, & Master Theorem
-- ============================================================================

/-- Entry-level soundness invariant maintained by every entry in a `VerifiedFixPlan`. -/
def EntrySound (env : InMemoryCheckerEnv) (unit : SourceUnit) (baselineDiags : Nat)
    (maxSafety : RepairSafety) (headlinesLen : Nat) (e : FixPlanEntry) : Prop :=
  isMachineApplicable e.repair = true ∧
  safetyLe e.repair.safety maxSafety = true ∧
  e.repair.expectedDigest = unit.digest ∧
  editsValidForSource unit.byteLen unit.file unit.isCharBoundary e.repair.edits = true ∧
  env.applyEdits unit e.repair.edits = some e.verifiedPatched ∧
  env.checkSource e.verifiedPatched = .wellTyped e.postDiagCount ∧
  e.postDiagCount ≤ baselineDiags ∧
  env.IsWellTypedSource e.verifiedPatched ∧
  e.headlineIndex < headlinesLen

theorem entrySound_mono_headlines {env : InMemoryCheckerEnv} {unit : SourceUnit}
    {baselineDiags : Nat} {maxSafety : RepairSafety} {n m : Nat} {e : FixPlanEntry}
    (h : EntrySound env unit baselineDiags maxSafety n e) (hnm : n ≤ m) :
    EntrySound env unit baselineDiags maxSafety m e :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, Nat.lt_of_lt_of_le h.2.2.2.2.2.2.2.2 hnm⟩

/-- Loop invariant for `projectRepairsLoop`: all entries are sound, headlines never shrink,
    and `headlineSlot` (when `some idx`) is always in bounds of `headlines`. -/
def DiagProjInv (env : InMemoryCheckerEnv) (unit : SourceUnit) (baselineDiags : Nat)
    (maxSafety : RepairSafety) (st : DiagProjState) : Prop :=
  (∀ e ∈ st.entries, EntrySound env unit baselineDiags maxSafety st.headlines.length e) ∧
  (∀ idx, st.headlineSlot = some idx → idx < st.headlines.length)

theorem projectRepairsLoop_preserves_inv (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (diag : DiagDoc) (diagIndex : Nat) (maxSafety : RepairSafety) :
    ∀ (ri : Nat) (reps : List RepairOption) (st : DiagProjState),
      DiagProjInv env unit baselineDiags maxSafety st →
      DiagProjInv env unit baselineDiags maxSafety
        (projectRepairsLoop env unit baselineDiags diag diagIndex maxSafety ri reps st) := by
  intro ri reps
  induction reps generalizing ri with
  | nil =>
      intro st hinv
      simpa [projectRepairsLoop] using hinv
  | cons rep rest ih =>
      intro st hinv
      simp only [projectRepairsLoop]
      apply ih (ri + 1)
      by_cases happ : isMachineApplicable rep = true
      · simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hsaf : safetyLe rep.safety maxSafety = true
        · simp only [hsaf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hgate : verifyRepairInMemory env unit baselineDiags rep with
          | rejected _ =>
              exact hinv
          | admitted patched rem =>
              have hgs := verifyRepairInMemory_admitted_sound env unit baselineDiags rep patched rem hgate
              cases hslot : st.headlineSlot with
              | some idx =>
                  have hidx : idx < st.headlines.length := hinv.2 idx hslot
                  constructor
                  · intro e he
                    simp only [List.mem_append, List.mem_singleton] at he
                    cases he with
                    | inl hold => exact hinv.1 e hold
                    | inr hnew =>
                        subst hnew
                        exact ⟨hgs.1, hsaf, hgs.2.1, hgs.2.2.1, hgs.2.2.2.1,
                          hgs.2.2.2.2.1, hgs.2.2.2.2.2.1, hgs.2.2.2.2.2.2, hidx⟩
                  · intro idx' h'
                    simp only [Option.some.injEq] at h'
                    subst h'
                    exact hidx
              | none =>
                  have hlen : (st.headlines ++ [diag.headline]).length = st.headlines.length + 1 := by
                    simp
                  constructor
                  · intro e he
                    simp only [List.mem_append, List.mem_singleton] at he
                    cases he with
                    | inl hold =>
                        exact entrySound_mono_headlines (hinv.1 e hold) (by rw [hlen]; exact Nat.le_succ _)
                    | inr hnew =>
                        subst hnew
                        exact ⟨hgs.1, hsaf, hgs.2.1, hgs.2.2.1, hgs.2.2.2.1,
                          hgs.2.2.2.2.1, hgs.2.2.2.2.2.1, hgs.2.2.2.2.2.2,
                          by rw [hlen]; exact Nat.lt_succ_self _⟩
                  · intro idx' h'
                    simp only [Option.some.injEq] at h'
                    subst h'
                    rw [hlen]; exact Nat.lt_succ_self _
        · have hsaff : safetyLe rep.safety maxSafety = false := Bool.eq_false_iff.mpr hsaf
          simp only [hsaff, Bool.not_false, ↓reduceIte]
          exact hinv
      · have happf : isMachineApplicable rep = false := Bool.eq_false_iff.mpr happ
        simp only [happf, Bool.not_false, ↓reduceIte]
        exact hinv

/-- Batch-level loop invariant for `projectDiagsLoop`. -/
def BatchProjInv (env : InMemoryCheckerEnv) (unit : SourceUnit) (baselineDiags : Nat)
    (maxSafety : RepairSafety) (st : BatchProjState) : Prop :=
  ∀ e ∈ st.entries, EntrySound env unit baselineDiags maxSafety st.headlines.length e

theorem projectDiagsLoop_preserves_inv (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (maxSafety : RepairSafety) :
    ∀ (di : Nat) (diags : List DiagDoc) (st : BatchProjState),
      BatchProjInv env unit baselineDiags maxSafety st →
      BatchProjInv env unit baselineDiags maxSafety
        (projectDiagsLoop env unit baselineDiags maxSafety di diags st) := by
  intro di diags
  induction diags generalizing di with
  | nil =>
      intro st hinv
      simpa [projectDiagsLoop] using hinv
  | cons d rest ih =>
      intro st hinv
      simp only [projectDiagsLoop]
      apply ih (di + 1)
      have hinit : DiagProjInv env unit baselineDiags maxSafety
          { entries := st.entries, headlines := st.headlines,
            skippedSafety := st.skippedSafety, rejectedByGate := st.rejectedByGate,
            hasApplicable := false, headlineSlot := none } :=
        ⟨hinv, fun _ h => by cases h⟩
      exact (projectRepairsLoop_preserves_inv env unit baselineDiags d di maxSafety 0 d.repairs _ hinit).1

/-- **Main Soundness Theorem (Zero Ill-Typed Repairs in `--fix-plan`)**:
    Every entry in `buildVerifiedFixPlan` is machine-applicable, respects `maxSafety`,
    matches `unit.digest`, has valid non-overlapping spans, applies cleanly to `unit`,
    passes the in-memory type-checker with non-increasing diagnostics, satisfies
    `env.IsWellTypedSource`, and has an in-bounds deduplicated headline index (`A1-20`). -/
theorem fixPlan_zero_ill_typed_repairs (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (diags : List DiagDoc) (maxSafety : RepairSafety) :
    let plan := buildVerifiedFixPlan env unit baselineDiags diags maxSafety
    ∀ e ∈ plan.entries,
      isMachineApplicable e.repair = true ∧
      safetyLe e.repair.safety plan.maxSafety = true ∧
      e.repair.expectedDigest = unit.digest ∧
      editsValidForSource unit.byteLen unit.file unit.isCharBoundary e.repair.edits = true ∧
      env.applyEdits unit e.repair.edits = some e.verifiedPatched ∧
      env.checkSource e.verifiedPatched = .wellTyped e.postDiagCount ∧
      e.postDiagCount ≤ baselineDiags ∧
      env.IsWellTypedSource e.verifiedPatched ∧
      e.headlineIndex < plan.headlines.length := by
  have hinit : BatchProjInv env unit baselineDiags maxSafety
      { entries := [], headlines := [], skippedSafety := 0, rejectedByGate := 0, noRepairs := 0 } := by
    intro e he; cases he
  exact projectDiagsLoop_preserves_inv env unit baselineDiags maxSafety 0 diags _ hinit

/-- Counts machine-applicable repairs in a single repair list. -/
def countApplicableRepairs : List RepairOption → Nat
  | [] => 0
  | r :: rs => (if isMachineApplicable r then 1 else 0) + countApplicableRepairs rs

/-- Counts total machine-applicable repairs across a batch of diagnostics. -/
def countApplicableInDiags : List DiagDoc → Nat
  | [] => 0
  | d :: ds => countApplicableRepairs d.repairs + countApplicableInDiags ds

theorem projectRepairsLoop_accounting (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (diag : DiagDoc) (diagIndex : Nat) (maxSafety : RepairSafety) :
    ∀ (ri : Nat) (reps : List RepairOption) (st : DiagProjState),
      let out := projectRepairsLoop env unit baselineDiags diag diagIndex maxSafety ri reps st
      out.entries.length + out.skippedSafety + out.rejectedByGate =
        st.entries.length + st.skippedSafety + st.rejectedByGate + countApplicableRepairs reps := by
  intro ri reps
  induction reps generalizing ri with
  | nil =>
      intro st
      simp [projectRepairsLoop, countApplicableRepairs]
  | cons rep rest ih =>
      intro st
      simp only [projectRepairsLoop, countApplicableRepairs]
      rw [ih (ri + 1)]
      by_cases happ : isMachineApplicable rep = true
      · simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hsaf : safetyLe rep.safety maxSafety = true
        · simp only [hsaf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hgate : verifyRepairInMemory env unit baselineDiags rep with
          | rejected _ =>
              simp only []
              omega
          | admitted patched rem =>
              simp only [List.length_append, List.length_singleton]
              omega
        · have hsaff : safetyLe rep.safety maxSafety = false := Bool.eq_false_iff.mpr hsaf
          simp only [hsaff, Bool.not_false, ↓reduceIte]
          omega
      · have happf : isMachineApplicable rep = false := Bool.eq_false_iff.mpr happ
        simp only [happf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        omega

theorem projectDiagsLoop_accounting (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (maxSafety : RepairSafety) :
    ∀ (di : Nat) (diags : List DiagDoc) (st : BatchProjState),
      let out := projectDiagsLoop env unit baselineDiags maxSafety di diags st
      out.entries.length + out.skippedSafety + out.rejectedByGate =
        st.entries.length + st.skippedSafety + st.rejectedByGate + countApplicableInDiags diags := by
  intro di diags
  induction diags generalizing di with
  | nil =>
      intro st
      simp [projectDiagsLoop, countApplicableInDiags]
  | cons d rest ih =>
      intro st
      simp only [projectDiagsLoop, countApplicableInDiags]
      rw [ih (di + 1)]
      dsimp only
      have h1 := projectRepairsLoop_accounting env unit baselineDiags d di maxSafety 0 d.repairs
        { entries := st.entries, headlines := st.headlines,
          skippedSafety := st.skippedSafety, rejectedByGate := st.rejectedByGate,
          hasApplicable := false, headlineSlot := none }
      dsimp only at h1
      omega

/-- **Accounting Conservation Theorem (Zero Silent Drops)**:
    Every machine-applicable repair across `diags` is accounted for in exactly one bucket:
    admitted (`entries.length`), excluded by safety ceiling (`skippedSafety`), or
    rejected by the in-memory checker gate (`rejectedByGate`). -/
theorem fixPlan_accounting_conservation (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (diags : List DiagDoc) (maxSafety : RepairSafety) :
    let plan := buildVerifiedFixPlan env unit baselineDiags diags maxSafety
    plan.entries.length + plan.skippedSafety + plan.rejectedByGate =
      countApplicableInDiags diags := by
  have h := projectDiagsLoop_accounting env unit baselineDiags maxSafety 0 diags
    { entries := [], headlines := [], skippedSafety := 0, rejectedByGate := 0, noRepairs := 0 }
  simpa [buildVerifiedFixPlan] using h

/-- **Headline Deduplication Bound (`A1-20`)**:
    Each diagnostic pushes at most one headline into `plan.headlines`. -/
theorem projectRepairsLoop_headlines_bound (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (diag : DiagDoc) (diagIndex : Nat) (maxSafety : RepairSafety) :
    ∀ (ri : Nat) (reps : List RepairOption) (st : DiagProjState),
      let out := projectRepairsLoop env unit baselineDiags diag diagIndex maxSafety ri reps st
      out.headlines.length ≤ st.headlines.length + (if st.headlineSlot.isSome then 0 else 1) := by
  intro ri reps
  induction reps generalizing ri with
  | nil =>
      intro st
      simp only [projectRepairsLoop]
      omega
  | cons rep rest ih =>
      intro st
      simp only [projectRepairsLoop]
      by_cases happ : isMachineApplicable rep = true
      · simp only [happ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hsaf : safetyLe rep.safety maxSafety = true
        · simp only [hsaf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hgate : verifyRepairInMemory env unit baselineDiags rep with
          | rejected _ =>
              exact ih (ri + 1) _
          | admitted patched rem =>
              cases hslot : st.headlineSlot with
              | some idx =>
                  have hrec := ih (ri + 1)
                    { st with
                      hasApplicable := true
                      entries := st.entries ++ [{
                        diagIndex := diagIndex, code := diag.code,
                        headlineIndex := idx, repairIndex := ri, repair := rep,
                        verifiedPatched := patched, postDiagCount := rem }]
                      headlineSlot := some idx }
                  simpa [hslot] using hrec
              | none =>
                  have hrec := ih (ri + 1)
                    { st with
                      hasApplicable := true
                      entries := st.entries ++ [{
                        diagIndex := diagIndex, code := diag.code,
                        headlineIndex := st.headlines.length, repairIndex := ri, repair := rep,
                        verifiedPatched := patched, postDiagCount := rem }]
                      headlines := st.headlines ++ [diag.headline]
                      headlineSlot := some st.headlines.length }
                  simp only [Option.isSome_some, ↓reduceIte, List.length_append,
                    List.length_singleton, Nat.add_zero] at hrec
                  simpa [hslot] using hrec
        · have hsaff : safetyLe rep.safety maxSafety = false := Bool.eq_false_iff.mpr hsaf
          simp only [hsaff, Bool.not_false, ↓reduceIte]
          exact ih (ri + 1) _
      · have happf : isMachineApplicable rep = false := Bool.eq_false_iff.mpr happ
        simp only [happf, Bool.not_false, ↓reduceIte]
        exact ih (ri + 1) _

theorem projectDiagsLoop_headlines_bound (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (maxSafety : RepairSafety) :
    ∀ (di : Nat) (diags : List DiagDoc) (st : BatchProjState),
      (projectDiagsLoop env unit baselineDiags maxSafety di diags st).headlines.length ≤
        st.headlines.length + diags.length := by
  intro di diags
  induction diags generalizing di with
  | nil =>
      intro st
      simp [projectDiagsLoop]
  | cons d rest ih =>
      intro st
      simp only [projectDiagsLoop, List.length_cons]
      have htail := ih (di + 1)
        { entries := (projectRepairsLoop env unit baselineDiags d di maxSafety 0 d.repairs
            { entries := st.entries, headlines := st.headlines,
              skippedSafety := st.skippedSafety, rejectedByGate := st.rejectedByGate,
              hasApplicable := false, headlineSlot := none }).entries
          headlines := (projectRepairsLoop env unit baselineDiags d di maxSafety 0 d.repairs
            { entries := st.entries, headlines := st.headlines,
              skippedSafety := st.skippedSafety, rejectedByGate := st.rejectedByGate,
              hasApplicable := false, headlineSlot := none }).headlines
          skippedSafety := (projectRepairsLoop env unit baselineDiags d di maxSafety 0 d.repairs
            { entries := st.entries, headlines := st.headlines,
              skippedSafety := st.skippedSafety, rejectedByGate := st.rejectedByGate,
              hasApplicable := false, headlineSlot := none }).skippedSafety
          rejectedByGate := (projectRepairsLoop env unit baselineDiags d di maxSafety 0 d.repairs
            { entries := st.entries, headlines := st.headlines,
              skippedSafety := st.skippedSafety, rejectedByGate := st.rejectedByGate,
              hasApplicable := false, headlineSlot := none }).rejectedByGate
          noRepairs := if (projectRepairsLoop env unit baselineDiags d di maxSafety 0 d.repairs
            { entries := st.entries, headlines := st.headlines,
              skippedSafety := st.skippedSafety, rejectedByGate := st.rejectedByGate,
              hasApplicable := false, headlineSlot := none }).hasApplicable
            then st.noRepairs else st.noRepairs + 1 }
      dsimp only at htail
      have hone := projectRepairsLoop_headlines_bound env unit baselineDiags d di maxSafety 0 d.repairs
        { entries := st.entries, headlines := st.headlines,
          skippedSafety := st.skippedSafety, rejectedByGate := st.rejectedByGate,
          hasApplicable := false, headlineSlot := none }
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hone
      omega

/-- `A1-20` deduplication bound: `plan.headlines.length ≤ diags.length`. -/
theorem fixPlan_headlines_dedup_bound (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (diags : List DiagDoc) (maxSafety : RepairSafety) :
    (buildVerifiedFixPlan env unit baselineDiags diags maxSafety).headlines.length ≤ diags.length := by
  have h := projectDiagsLoop_headlines_bound env unit baselineDiags maxSafety 0 diags
    { entries := [], headlines := [], skippedSafety := 0, rejectedByGate := 0, noRepairs := 0 }
  simpa [buildVerifiedFixPlan] using h

/-- **Safety Ceiling Monotonicity**:
    A repair eligible under `s1` remains eligible under any relaxed ceiling `s2` with `s1 ≤ s2`. -/
theorem repair_eligibility_monotone {rep : RepairOption} {s1 s2 : RepairSafety}
    (hs : safetyLe s1 s2 = true) (h1 : safetyLe rep.safety s1 = true) :
    safetyLe rep.safety s2 = true :=
  safetyLe_trans h1 hs

/-- **Pure Functional Determinism**:
    Identical inputs produce bit-for-bit identical `VerifiedFixPlan` outputs. -/
theorem fixPlan_deterministic (env : InMemoryCheckerEnv) (unit : SourceUnit)
    (baselineDiags : Nat) (diags : List DiagDoc) (maxSafety : RepairSafety) :
    buildVerifiedFixPlan env unit baselineDiags diags maxSafety =
      buildVerifiedFixPlan env unit baselineDiags diags maxSafety :=
  rfl

/-- **Master Soundness Theorem (`Issue #19`)**:
    Combines:
      (1) Type-aware fallback synthesis soundness, forbidden-atom avoidance, and non-ellipsis,
      (2) Completeness of fallback synthesis on all inhabited types,
      (3) Zero ill-typed repairs, digest binding, safety ceiling, and headline bounds (`A1-20`)
          in `buildVerifiedFixPlan`,
      (4) Accounting conservation (`entries + skippedSafety + rejectedByGate = applicable`),
      (5) Deduplicated headline cardinality bound (`headlines.length ≤ diags.length`). -/
theorem verified_fixplan_master_soundness
    (env : InMemoryCheckerEnv) (unit : SourceUnit) (baselineDiags : Nat)
    (diags : List DiagDoc) (maxSafety : RepairSafety) :
    (∀ (forb : List AtomTag) (ty : ZedTy) (e : FallbackExpr),
        synthFallbackAvoiding forb ty = some e →
        HasType e ty ∧ usesForbiddenAtom forb e = false ∧ e ≠ .ellipsisPlaceholder) ∧
    (∀ (ty : ZedTy), (∃ e, HasType e ty) →
        ∃ e', synthFallback ty = some e' ∧ HasType e' ty) ∧
    ((∀ e ∈ (buildVerifiedFixPlan env unit baselineDiags diags maxSafety).entries,
        isMachineApplicable e.repair = true ∧
        safetyLe e.repair.safety (buildVerifiedFixPlan env unit baselineDiags diags maxSafety).maxSafety = true ∧
        e.repair.expectedDigest = unit.digest ∧
        editsValidForSource unit.byteLen unit.file unit.isCharBoundary e.repair.edits = true ∧
        env.applyEdits unit e.repair.edits = some e.verifiedPatched ∧
        env.checkSource e.verifiedPatched = .wellTyped e.postDiagCount ∧
        e.postDiagCount ≤ baselineDiags ∧
        env.IsWellTypedSource e.verifiedPatched ∧
        e.headlineIndex < (buildVerifiedFixPlan env unit baselineDiags diags maxSafety).headlines.length) ∧
      ((buildVerifiedFixPlan env unit baselineDiags diags maxSafety).entries.length +
        (buildVerifiedFixPlan env unit baselineDiags diags maxSafety).skippedSafety +
        (buildVerifiedFixPlan env unit baselineDiags diags maxSafety).rejectedByGate =
        countApplicableInDiags diags) ∧
      ((buildVerifiedFixPlan env unit baselineDiags diags maxSafety).headlines.length ≤ diags.length)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro forb ty e hs
    have ⟨hty, hf⟩ := synthFallbackAvoiding_sound forb ty e hs
    exact ⟨hty, hf, synthFallbackAvoiding_never_ellipsis forb ty e hs⟩
  · exact synthFallback_complete_inhabited
  · exact ⟨fixPlan_zero_ill_typed_repairs env unit baselineDiags diags maxSafety,
           fixPlan_accounting_conservation env unit baselineDiags diags maxSafety,
           fixPlan_headlines_dedup_bound env unit baselineDiags diags maxSafety⟩

-- ============================================================================
-- Part 7: Negative-Control Counterexample & Refutation Theorems
-- ============================================================================

/-- **Negative Control 1**: Naive `#int(_) -> "0"` fallback is ILL-TYPED for positive
    refined integer type `int[1..=10]`, whereas `synthFallback` produces `1` which typechecks. -/
theorem neg_control_naive_zero_ill_typed_for_positive_int :
    let posRange : IntRange := { lo := 1, hi := 10 }
    ¬ HasType (.intLit 0) (.int posRange) ∧
    synthFallback (.int posRange) = some (.intLit 1) ∧
    HasType (.intLit 1) (.int posRange) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases h with
    | int _ _ hlo _ =>
        dsimp only at hlo
        omega
  · rfl
  · exact HasType.int 1 { lo := 1, hi := 10 } (by decide) (by decide)

/-- **Negative Control 2**: Naive `#array(_, _) -> "[]"` fallback is ILL-TYPED for fixed-length
    array `[bool; 3]`, whereas `synthFallback` produces `[false, false, false]` which typechecks. -/
theorem neg_control_naive_empty_array_ill_typed_for_fixed_array :
    let ty := ZedTy.array .bool (some 3)
    ¬ HasType (.arrayLit []) ty ∧
    synthFallback ty = some (.arrayLit [.boolLit false, .boolLit false, .boolLit false]) ∧
    HasType (.arrayLit [.boolLit false, .boolLit false, .boolLit false]) ty := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases h with
    | arrayFixed _ _ _ hlen _ => simp at hlen
  · rfl
  · exact HasType.arrayFixed _ .bool 3 rfl (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact HasType.bool false)

/-- **Negative Control 3**: Naive `" else #divByZero -> ..."` placeholder (`ellipsisPlaceholder`)
    is NEVER well-typed for any type, and `checkFallbackExpr` returns `false`. -/
theorem neg_control_ellipsis_placeholder_never_well_typed :
    (∀ ty : ZedTy, ¬ HasType .ellipsisPlaceholder ty) ∧
    checkFallbackExpr .ellipsisPlaceholder (.int { lo := 0, hi := 10 }) = false := by
  exact ⟨ellipsis_never_hasType, by simp [checkFallbackExpr]⟩

/-- **Negative Control 4**: Uninhabited / opaque types (`never`, `opaqueTy "Handle"`, empty range
    `int[5..=2]`) have NO well-typed fallback expression; refutes any total fallback generator. -/
theorem neg_control_uninhabited_types_have_no_fallback :
    (¬ ∃ e, HasType e .never) ∧
    (¬ ∃ e, HasType e (.opaqueTy "Handle")) ∧
    (¬ ∃ e, HasType e (.int { lo := 5, hi := 2 })) ∧
    synthFallback .never = none ∧
    synthFallback (.opaqueTy "Handle") = none ∧
    synthFallback (.int { lo := 5, hi := 2 }) = none := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · rintro ⟨e, h⟩; cases h
  · rintro ⟨e, h⟩; cases h
  · rintro ⟨e, h⟩
    cases h with
    | int n _ hlo hhi =>
        dsimp only at hlo hhi
        omega
  · simp [synthFallback, synthFallbackAvoiding]

/-- **Negative Control 5**: An ungated fix-plan admits an ill-typed repair (or stale-digest repair),
    whereas `buildVerifiedFixPlan` rejects BOTH with `entries = []` and `rejectedByGate = 2`. -/
theorem neg_control_gate_rejects_ill_typed_and_stale_repairs :
    let unit : SourceUnit := {
      file := 0
      text := "f(x) = 1 / x"
      byteLen := 12
      digest := 42
      isCharBoundary := fun _ => true
    }
    let env : InMemoryCheckerEnv := {
      applyEdits := fun u eds =>
        if editsValidForSource u.byteLen u.file u.isCharBoundary eds then
          match eds with
          | [e] => some e.replacement
          | _ => none
        else none
      checkSource := fun s =>
        if s == "GOOD_TYPED_CODE" then .wellTyped 0 else .typeError "type mismatch: expected int[1..=10], found 0"
      IsWellTypedSource := fun s => s = "GOOD_TYPED_CODE"
      checker_sound := fun s n h => by
        by_cases heq : s = "GOOD_TYPED_CODE"
        · exact heq
        · simp [heq] at h
      apply_requires_valid := fun u eds p h => by
        by_cases hv : editsValidForSource u.byteLen u.file u.isCharBoundary eds = true
        · exact hv
        · simp [hv] at h
    }
    let badTypedRepair : RepairOption := {
      description := "naive zero fallback"
      edits := [{ span := { file := 0, startPos := 12, endPos := 12 }, replacement := " else #divByZero -> 0" }]
      safety := .localControlOrFallback
      expectedDigest := 42
    }
    let staleRepair : RepairOption := {
      description := "stale digest repair"
      edits := [{ span := { file := 0, startPos := 0, endPos := 12 }, replacement := "GOOD_TYPED_CODE" }]
      safety := .localControlOrFallback
      expectedDigest := 999
    }
    let diag : DiagDoc := {
      code := "E_UNHANDLED_FAILURE"
      headline := "unhandled #divByZero"
      repairs := [badTypedRepair, staleRepair]
    }
    let plan := buildVerifiedFixPlan env unit 1 [diag] .localControlOrFallback
    plan.entries = [] ∧ plan.rejectedByGate = 2 ∧ plan.headlines = [] := by
  decide

/-- **Negative Control 6**: Forbidden-atom avoidance prevents re-introducing the unhandled
    failure atom `#divByZero` in `(#divByZero | int[0..=100])`, whereas unconstrained
    `synthFallback` picks `#divByZero`. -/
theorem neg_control_avoiding_prevents_reintroducing_unhandled_atom :
    let ty := ZedTy.union (.atom "divByZero") (.int { lo := 0, hi := 100 })
    synthFallback ty = some (.atomLit "divByZero") ∧
    usesForbiddenAtom ["divByZero"] (.atomLit "divByZero") = true ∧
    synthFallbackAvoiding ["divByZero"] ty = some (.intLit 0) ∧
    usesForbiddenAtom ["divByZero"] (.intLit 0) = false ∧
    HasType (.intLit 0) ty := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact HasType.unionRight (HasType.int 0 { lo := 0, hi := 100 } (by decide) (by decide))

-- ============================================================================
-- Part 8: `#print axioms` Kernel Trust Verification
-- ============================================================================

#print axioms ZedVerify.VerifiedFixPlanTypeSoundFallback.verified_fixplan_master_soundness
#print axioms ZedVerify.VerifiedFixPlanTypeSoundFallback.fixPlan_zero_ill_typed_repairs
#print axioms ZedVerify.VerifiedFixPlanTypeSoundFallback.synthFallbackAvoiding_sound
#print axioms ZedVerify.VerifiedFixPlanTypeSoundFallback.synthFallback_complete_inhabited
#print axioms ZedVerify.VerifiedFixPlanTypeSoundFallback.fixPlan_accounting_conservation

end ZedVerify.VerifiedFixPlanTypeSoundFallback
