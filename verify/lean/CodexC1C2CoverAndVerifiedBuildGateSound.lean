/-
  Wave 73 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CodexC1C2CoverAndVerifiedBuildGateSound.lean

  CODEX C1/C2 Coverage Reporting Soundness (Real Executed-Hit Accounting) &
  Verified-Build Fail-Closed Gate Soundness:
  Formalizes and machine-proves the two coupled release-integrity guarantees of
  the pure-Zed self-hosted compiler (`zed/selfhost/zedc_full/cover_inv.zed`,
  `zed/selfhost/zedc_full/cover_eval.zed`, `zed/selfhost/zedc_full/cover_runner.zed`,
  `zed/selfhost/zedc_full/verified_dispatch_guard.zed`, and
  `zed/selfhost/zedc_full/pipeline_wire.zed`):

    1. **CODEX C2 — Real Executed-Hit Coverage Accounting**:
       - Models static function/branch inventories (`CoverInventory`), dynamic
         instrumented execution events (`ExecEvent`), trace recording
         (`recordCovHit`, `runExecTrace`), and report finalization
         (`finalizeCoverReport`, `checkMinCoverageGate`).
       - Proves zero trace pollution when `track = false` (such as constant
         initialization `cov_init_consts` and test harness expression evaluation).
       - Proves strict inventory containment (no phantom/out-of-inventory IDs can
         inflate coverage counts).
       - Proves real executed-hit soundness: every reported visited function and
         taken branch is witnessed by an actual instrumented execution event in
         the trace, and zero execution yields zero hits (never a 100% stub).
       - Proves exact partition conservation (`executed + unvisited = total_funcs`,
         `taken + untaken = total_branches`), 100% percentage upper bounds,
         trace monotonicity across appended test runs, and fail-closed
         `--min-coverage <0..100>` enforcement.
    2. **CODEX C1 — Verified-Build Fail-Closed Gate**:
       - Models normalized target capability (`TargetTriple`, `isVerifiedTarget`),
         verification dispatch flags (`VerifiedBuildFlags`), IR provenance
         (`IrProvenance`), and full staged pipeline execution
         (`resolve -> check -> elab -> zir/lower -> validate_module -> Perceus RC -> codegen`).
       - Proves fail-closed rejection BEFORE any compile or output write on
         unsupported targets when verification/report flags are requested.
       - Proves that under `--verified-only`, any emitted output artifact is
         produced EXCLUSIVELY from type-checked, IR-validated, Perceus-verified
         IR (`isFullyVerifiedIr = true`, `fallbackLedgerLen = 0`, `usedFallback = false`)
         — never from unverified fallback code, and completely invariant to
         arbitrary fallback compiler payloads.
    3. **Master C1 + C2 Release Gate Composition**:
       - Composes verified-build gating (C1) and real executed-hit coverage gating
         (C2) into `codex_c1_c2_release_gate_sound`.
    4. **Concrete Positive Witnesses & 5 Negative-Control Counterexample Theorems**:
       - Positive witnesses for exact 50% real coverage accounting and verified
         `x86_64-linux` artifact emission.
       - 5 negative-control counterexamples proving elimination of: (1) stub 100%
         coverage masking unvisited code, (2) constant-init trace pollution,
         (3) phantom out-of-inventory hit inflation, (4) unverified fallback
         emission on type-check/IR-verify failure, and (5) unsupported target
         silent downgrade.
    5. **Zero-Trust Kernel Axiom Audits** via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexC1C2CoverAndVerifiedBuildGateSound.lean
-/

namespace ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound

/-! ## Section 1: Decidable Set-List Utilities & Membership Lemmas -/

/-- Insert an element into a `List Nat` only if not already present (preserves uniqueness). -/
def insertUnique (xs : List Nat) (x : Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

theorem mem_insertUnique_iff (xs : List Nat) (x y : Nat) :
    y ∈ insertUnique xs x ↔ y = x ∨ y ∈ xs := by
  unfold insertUnique
  by_cases h : xs.contains x = true
  · simp only [h, ↓reduceIte]
    have hx : x ∈ xs := List.mem_of_elem_eq_true h
    constructor
    · intro hy; exact Or.inr hy
    · intro hxy
      rcases hxy with rfl | hy
      · exact hx
      · exact hy
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]

theorem mem_insertUnique_of_mem {xs : List Nat} {x y : Nat} (hy : y ∈ xs) :
    y ∈ insertUnique xs x :=
  (mem_insertUnique_iff xs x y).mpr (Or.inr hy)

theorem mem_insertUnique_self (xs : List Nat) (x : Nat) :
    x ∈ insertUnique xs x :=
  (mem_insertUnique_iff xs x x).mpr (Or.inl rfl)

theorem contains_eq_true_iff_mem (xs : List Nat) (x : Nat) :
    xs.contains x = true ↔ x ∈ xs := by
  simp

theorem countP_add_countP_not {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p + xs.countP (fun a => !(p a)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases h : p a <;> simp [h] <;> omega

theorem countP_le_length {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p ≤ xs.length := by
  have h := countP_add_countP_not p xs
  omega

theorem countP_mono {α : Type} {p q : α → Bool} (xs : List α)
    (himp : ∀ a, a ∈ xs → p a = true → q a = true) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    have ih' := ih (fun b hb hp => himp b (List.mem_cons_of_mem a hb) hp)
    cases hp : p a
    · cases hq : q a <;> simp [hp, hq] <;> omega
    · have hq : q a = true := himp a (List.mem_cons_self ..) hp
      simp [hp, hq]
      omega

theorem filter_length_eq_countP {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases h : p a <;> simp [h, ih]

/-- Floor percentage `executed * 100 / total`, returning `100` when `total = 0`
    (matching `finalize_cover_report` in `zed/selfhost/zedc_full/cover_runner.zed`). -/
def floorPct (hit total : Nat) : Nat :=
  if total == 0 then 100 else (hit * 100) / total

theorem floorPct_le_100 {hit total : Nat} (hle : hit ≤ total) :
    floorPct hit total ≤ 100 := by
  unfold floorPct
  cases h : (total == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < total := by
      cases total with
      | zero => simp at h
      | succ n => exact Nat.succ_pos n
    have hmul : hit * 100 ≤ total * 100 := Nat.mul_le_mul_right 100 hle
    have hdiv : (hit * 100) / total ≤ (total * 100) / total := Nat.div_le_div_right hmul
    rw [Nat.mul_div_cancel_left 100 hpos] at hdiv
    exact hdiv
  · simp

theorem floorPct_mono {h1 h2 total : Nat} (hle : h1 ≤ h2) :
    floorPct h1 total ≤ floorPct h2 total := by
  unfold floorPct
  cases (total == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right 100 hle)
  · simp

theorem floorPct_zero_hit_pos_total {total : Nat} (hpos : 0 < total) :
    floorPct 0 total = 0 := by
  unfold floorPct
  have hne : (total == 0) = false := by
    cases total with
    | zero => omega
    | succ _ => rfl
  simp [hne]

/-! ## Section 2: CODEX C2 — Static Inventory, Instrumented Events & Real Hit Accounting -/

/-- Canonical non-test function identifier (`mod_name.fn_name`). -/
abbrev FnId := Nat

/-- Canonical branch key (`mod_name:if:eid:T/F` or `mod_name:m:eid`). -/
abbrev BranchId := Nat

/-- Canonical expression node identifier (`ExprId`). -/
abbrev ExprId := Nat

/-- Static coverage inventory built before executing tests (`cover_inv.zed`).
    Non-test functions (`fnIds`) exclude 0-arg `test_*` functions. -/
structure CoverInventory where
  fnIds     : List FnId
  branchIds : List BranchId
  bodyToFn  : ExprId → Option FnId

/-- Decidable membership in the static non-test function inventory. -/
def CoverInventory.isKnownFn (inv : CoverInventory) (f : FnId) : Bool :=
  inv.fnIds.contains f

/-- Decidable membership in the static branch inventory. -/
def CoverInventory.isKnownBranch (inv : CoverInventory) (b : BranchId) : Bool :=
  inv.branchIds.contains b

/-- Dynamic execution events emitted by the iterative continuation evaluator (`cover_eval.zed`). -/
inductive ExecEvent where
  | fnEntry (eid : ExprId)       -- Entering an expression frame `#cExpr(eid)`
  | ifBranch (bid : BranchId)    -- Taking an `if` branch (`:T` or `:F`) in `#cIf`
  | matchBranch (bid : BranchId) -- Taking a `match` arm in `#cExpr(eid)`
  | constInitStep (eid : ExprId) -- Top-level constant initialization (non-tracked)
  | nonInstrumentedStep          -- Other continuation frame (`#cBind`, `#cDrop`, etc.)
  deriving DecidableEq, Repr

/-- Dynamic coverage trace accumulated across executed tests (`CoverTrace`). -/
structure CoverTrace where
  visitedFns  : List FnId
  hitBranches : List BranchId
  deriving DecidableEq, Repr

/-- Empty initial coverage trace before any test executes. -/
def CoverTrace.empty : CoverTrace :=
  { visitedFns := [], hitBranches := [] }

/-- Subsumption order on coverage traces: every hit in `t1` is preserved in `t2`. -/
def CoverTrace.Subset (t1 t2 : CoverTrace) : Prop :=
  (∀ f, f ∈ t1.visitedFns → f ∈ t2.visitedFns) ∧
  (∀ b, b ∈ t1.hitBranches → b ∈ t2.hitBranches)

/-- Inventory containment invariant: every recorded hit in `tr` belongs to `inv`. -/
def CoverTrace.WithinInventory (inv : CoverInventory) (tr : CoverTrace) : Prop :=
  (∀ f, f ∈ tr.visitedFns → f ∈ inv.fnIds) ∧
  (∀ b, b ∈ tr.hitBranches → b ∈ inv.branchIds)

theorem CoverTrace.empty_withinInventory (inv : CoverInventory) :
    CoverTrace.empty.WithinInventory inv := by
  unfold CoverTrace.WithinInventory
  exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Real dynamic hit recorder modeling `record_cov_hit` in `cover_eval.zed`.
    Only records hits when `track = true` AND the target exists in `inv`. -/
def recordCovHit (inv : CoverInventory) (track : Bool) (ev : ExecEvent) (tr : CoverTrace) :
    CoverTrace :=
  if !track then
    tr
  else
    match ev with
    | .fnEntry eid =>
      match inv.bodyToFn eid with
      | some f =>
        if inv.isKnownFn f then
          { tr with visitedFns := insertUnique tr.visitedFns f }
        else
          tr
      | none => tr
    | .ifBranch bid =>
      if inv.isKnownBranch bid then
        { tr with hitBranches := insertUnique tr.hitBranches bid }
      else
        tr
    | .matchBranch bid =>
      if inv.isKnownBranch bid then
        { tr with hitBranches := insertUnique tr.hitBranches bid }
      else
        tr
    | .constInitStep _ => tr
    | .nonInstrumentedStep => tr

/-- Executes a sequence of evaluator events, threading the coverage trace (`cov_run_machine`). -/
def runExecTrace (inv : CoverInventory) (track : Bool) (evs : List ExecEvent)
    (tr : CoverTrace) : CoverTrace :=
  evs.foldl (fun acc ev => recordCovHit inv track ev acc) tr

theorem runExecTrace_nil (inv : CoverInventory) (track : Bool) (tr : CoverTrace) :
    runExecTrace inv track [] tr = tr :=
  rfl

theorem runExecTrace_cons (inv : CoverInventory) (track : Bool)
    (ev : ExecEvent) (evs : List ExecEvent) (tr : CoverTrace) :
    runExecTrace inv track (ev :: evs) tr =
      runExecTrace inv track evs (recordCovHit inv track ev tr) :=
  rfl

theorem runExecTrace_append (inv : CoverInventory) (track : Bool)
    (evs1 evs2 : List ExecEvent) (tr : CoverTrace) :
    runExecTrace inv track (evs1 ++ evs2) tr =
      runExecTrace inv track evs2 (runExecTrace inv track evs1 tr) := by
  unfold runExecTrace
  exact List.foldl_append

/-- Theorem 1 (C2 Zero-Pollution Invariant): Running the evaluator with `track = false`
    (e.g. `cov_init_consts` or evaluating inline-test input/expected expressions) NEVER
    mutates the coverage trace. -/
theorem runExecTrace_track_false_noop (inv : CoverInventory) (evs : List ExecEvent)
    (tr : CoverTrace) :
    runExecTrace inv false evs tr = tr := by
  induction evs generalizing tr with
  | nil => rfl
  | cons ev rest ih =>
    rw [runExecTrace_cons]
    have hstep : recordCovHit inv false ev tr = tr := rfl
    rw [hstep]
    exact ih tr

/-- Single-step monotonicity of `recordCovHit`. -/
theorem recordCovHit_subset (inv : CoverInventory) (track : Bool)
    (ev : ExecEvent) (tr : CoverTrace) :
    CoverTrace.Subset tr (recordCovHit inv track ev tr) := by
  cases track
  · exact ⟨fun _ h => h, fun _ h => h⟩
  · cases ev with
    | fnEntry eid =>
      unfold recordCovHit
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hfn : inv.bodyToFn eid with
      | none => exact ⟨fun _ h => h, fun _ h => h⟩
      | some f =>
        dsimp only
        cases hkn : inv.isKnownFn f
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun _ h => h, fun _ h => h⟩
        · simp only [↓reduceIte]
          exact ⟨fun y hy => mem_insertUnique_of_mem hy, fun _ h => h⟩
    | ifBranch bid =>
      unfold recordCovHit
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hkn : inv.isKnownBranch bid
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ h => h, fun _ h => h⟩
      · simp only [↓reduceIte]
        exact ⟨fun _ h => h, fun y hy => mem_insertUnique_of_mem hy⟩
    | matchBranch bid =>
      unfold recordCovHit
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hkn : inv.isKnownBranch bid
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ h => h, fun _ h => h⟩
      · simp only [↓reduceIte]
        exact ⟨fun _ h => h, fun y hy => mem_insertUnique_of_mem hy⟩
    | constInitStep _ => exact ⟨fun _ h => h, fun _ h => h⟩
    | nonInstrumentedStep => exact ⟨fun _ h => h, fun _ h => h⟩

/-- Theorem 2 (C2 Trace Monotonicity): Executing additional events monotonically preserves
    all previously visited functions and hit branches. -/
theorem runExecTrace_subset (inv : CoverInventory) (track : Bool)
    (evs : List ExecEvent) (tr : CoverTrace) :
    CoverTrace.Subset tr (runExecTrace inv track evs tr) := by
  induction evs generalizing tr with
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | cons ev rest ih =>
    rw [runExecTrace_cons]
    have h1 := recordCovHit_subset inv track ev tr
    have h2 := ih (recordCovHit inv track ev tr)
    exact ⟨fun f hf => h2.1 f (h1.1 f hf), fun b hb => h2.2 b (h1.2 b hb)⟩

/-- Single-step preservation of inventory containment. -/
theorem recordCovHit_withinInventory (inv : CoverInventory) (track : Bool)
    (ev : ExecEvent) (tr : CoverTrace) (hinv : tr.WithinInventory inv) :
    (recordCovHit inv track ev tr).WithinInventory inv := by
  cases track
  · exact hinv
  · cases ev with
    | fnEntry eid =>
      unfold recordCovHit
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hfn : inv.bodyToFn eid with
      | none => exact hinv
      | some f =>
        dsimp only
        cases hkn : inv.isKnownFn f
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hinv
        · simp only [↓reduceIte]
          refine ⟨fun y hy => ?_, hinv.2⟩
          rcases (mem_insertUnique_iff tr.visitedFns f y).mp hy with rfl | hy'
          · exact (contains_eq_true_iff_mem inv.fnIds y).mp hkn
          · exact hinv.1 y hy'
    | ifBranch bid =>
      unfold recordCovHit
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hkn : inv.isKnownBranch bid
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hinv
      · simp only [↓reduceIte]
        refine ⟨hinv.1, fun y hy => ?_⟩
        rcases (mem_insertUnique_iff tr.hitBranches bid y).mp hy with rfl | hy'
        · exact (contains_eq_true_iff_mem inv.branchIds y).mp hkn
        · exact hinv.2 y hy'
    | matchBranch bid =>
      unfold recordCovHit
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hkn : inv.isKnownBranch bid
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hinv
      · simp only [↓reduceIte]
        refine ⟨hinv.1, fun y hy => ?_⟩
        rcases (mem_insertUnique_iff tr.hitBranches bid y).mp hy with rfl | hy'
        · exact (contains_eq_true_iff_mem inv.branchIds y).mp hkn
        · exact hinv.2 y hy'
    | constInitStep _ => exact hinv
    | nonInstrumentedStep => exact hinv

/-- Theorem 3 (C2 Inventory Containment): Every recorded visited function and hit branch
    in any execution trace belongs to the static inventory `inv` (no phantom hit inflation). -/
theorem runExecTrace_withinInventory (inv : CoverInventory) (track : Bool)
    (evs : List ExecEvent) (tr : CoverTrace) (hinv : tr.WithinInventory inv) :
    (runExecTrace inv track evs tr).WithinInventory inv := by
  induction evs generalizing tr with
  | nil => exact hinv
  | cons ev rest ih =>
    rw [runExecTrace_cons]
    exact ih (recordCovHit inv track ev tr) (recordCovHit_withinInventory inv track ev tr hinv)

/-- Exact provenance predicate: `f` was actually executed in `evs` via a known body entry. -/
def fnExecutedIn (inv : CoverInventory) (evs : List ExecEvent) (f : FnId) : Prop :=
  ∃ eid, ExecEvent.fnEntry eid ∈ evs ∧ inv.bodyToFn eid = some f ∧ inv.isKnownFn f = true

/-- Exact provenance predicate: `b` was actually taken in `evs` via an `if` or `match` arm. -/
def branchExecutedIn (inv : CoverInventory) (evs : List ExecEvent) (b : BranchId) : Prop :=
  (ExecEvent.ifBranch b ∈ evs ∨ ExecEvent.matchBranch b ∈ evs) ∧ inv.isKnownBranch b = true

/-- Single-step provenance for visited functions. -/
theorem recordCovHit_visited_fn_provenance (inv : CoverInventory) (ev : ExecEvent)
    (tr : CoverTrace) (f : FnId)
    (hmem : f ∈ (recordCovHit inv true ev tr).visitedFns) :
    f ∈ tr.visitedFns ∨
      (∃ eid, ev = .fnEntry eid ∧ inv.bodyToFn eid = some f ∧ inv.isKnownFn f = true) := by
  cases ev with
  | fnEntry eid =>
    unfold recordCovHit at hmem
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    cases hfn : inv.bodyToFn eid with
    | none =>
      simp only [hfn] at hmem
      exact Or.inl hmem
    | some g =>
      simp only [hfn] at hmem
      cases hkn : inv.isKnownFn g with
      | false =>
        simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hmem
        exact Or.inl hmem
      | true =>
        simp only [hkn, ↓reduceIte] at hmem
        rcases (mem_insertUnique_iff tr.visitedFns g f).mp hmem with rfl | hprev
        · exact Or.inr ⟨eid, rfl, hfn, hkn⟩
        · exact Or.inl hprev
  | ifBranch bid =>
    unfold recordCovHit at hmem
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    cases hkn : inv.isKnownBranch bid <;> simp [hkn] at hmem <;> exact Or.inl hmem
  | matchBranch bid =>
    unfold recordCovHit at hmem
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    cases hkn : inv.isKnownBranch bid <;> simp [hkn] at hmem <;> exact Or.inl hmem
  | constInitStep _ => exact Or.inl hmem
  | nonInstrumentedStep => exact Or.inl hmem

/-- Single-step provenance for hit branches. -/
theorem recordCovHit_hit_branch_provenance (inv : CoverInventory) (ev : ExecEvent)
    (tr : CoverTrace) (b : BranchId)
    (hmem : b ∈ (recordCovHit inv true ev tr).hitBranches) :
    b ∈ tr.hitBranches ∨
      ((ev = .ifBranch b ∨ ev = .matchBranch b) ∧ inv.isKnownBranch b = true) := by
  cases ev with
  | fnEntry eid =>
    unfold recordCovHit at hmem
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    cases hfn : inv.bodyToFn eid with
    | none => simp [hfn] at hmem; exact Or.inl hmem
    | some g =>
      simp only [hfn] at hmem
      cases hkn : inv.isKnownFn g <;> simp [hkn] at hmem <;> exact Or.inl hmem
  | ifBranch bid =>
    unfold recordCovHit at hmem
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    cases hkn : inv.isKnownBranch bid with
    | false => simp [hkn] at hmem; exact Or.inl hmem
    | true =>
      simp only [hkn, ↓reduceIte] at hmem
      rcases (mem_insertUnique_iff tr.hitBranches bid b).mp hmem with rfl | hprev
      · exact Or.inr ⟨Or.inl rfl, hkn⟩
      · exact Or.inl hprev
  | matchBranch bid =>
    unfold recordCovHit at hmem
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    cases hkn : inv.isKnownBranch bid with
    | false => simp [hkn] at hmem; exact Or.inl hmem
    | true =>
      simp only [hkn, ↓reduceIte] at hmem
      rcases (mem_insertUnique_iff tr.hitBranches bid b).mp hmem with rfl | hprev
      · exact Or.inr ⟨Or.inr rfl, hkn⟩
      · exact Or.inl hprev
  | constInitStep _ => exact Or.inl hmem
  | nonInstrumentedStep => exact Or.inl hmem

/-- Multi-step provenance for visited functions (generalized over initial trace `tr`). -/
theorem runExecTrace_visited_fn_provenance_gen (inv : CoverInventory)
    (evs : List ExecEvent) (tr : CoverTrace) (f : FnId)
    (hmem : f ∈ (runExecTrace inv true evs tr).visitedFns) :
    f ∈ tr.visitedFns ∨ fnExecutedIn inv evs f := by
  induction evs generalizing tr with
  | nil => exact Or.inl hmem
  | cons ev rest ih =>
    rw [runExecTrace_cons] at hmem
    rcases ih (recordCovHit inv true ev tr) hmem with hstep | ⟨eid, hev, hmap, hkn⟩
    · rcases recordCovHit_visited_fn_provenance inv ev tr f hstep with hprev | ⟨eid, rfl, hmap, hkn⟩
      · exact Or.inl hprev
      · exact Or.inr ⟨eid, List.mem_cons_self .., hmap, hkn⟩
    · exact Or.inr ⟨eid, List.mem_cons_of_mem ev hev, hmap, hkn⟩

/-- Multi-step provenance for hit branches (generalized over initial trace `tr`). -/
theorem runExecTrace_hit_branch_provenance_gen (inv : CoverInventory)
    (evs : List ExecEvent) (tr : CoverTrace) (b : BranchId)
    (hmem : b ∈ (runExecTrace inv true evs tr).hitBranches) :
    b ∈ tr.hitBranches ∨ branchExecutedIn inv evs b := by
  induction evs generalizing tr with
  | nil => exact Or.inl hmem
  | cons ev rest ih =>
    rw [runExecTrace_cons] at hmem
    rcases ih (recordCovHit inv true ev tr) hmem with hstep | ⟨hev, hkn⟩
    · rcases recordCovHit_hit_branch_provenance inv ev tr b hstep with hprev | ⟨hev, hkn⟩
      · exact Or.inl hprev
      · rcases hev with rfl | rfl
        · exact Or.inr ⟨Or.inl (List.mem_cons_self ..), hkn⟩
        · exact Or.inr ⟨Or.inr (List.mem_cons_self ..), hkn⟩
    · rcases hev with hif | hmatch
      · exact Or.inr ⟨Or.inl (List.mem_cons_of_mem ev hif), hkn⟩
      · exact Or.inr ⟨Or.inr (List.mem_cons_of_mem ev hmatch), hkn⟩

/-- Theorem 4 (C2 Real Executed-Hit Soundness — Functions):
    Every function marked visited in a run from `CoverTrace.empty` was genuinely executed
    by a `.fnEntry` event in `evs` (no fabricated or stub hits). -/
theorem visited_fn_implies_executed (inv : CoverInventory) (evs : List ExecEvent) (f : FnId)
    (hmem : f ∈ (runExecTrace inv true evs CoverTrace.empty).visitedFns) :
    fnExecutedIn inv evs f := by
  rcases runExecTrace_visited_fn_provenance_gen inv evs CoverTrace.empty f hmem with hempty | hexec
  · exact nomatch hempty
  · exact hexec

/-- Theorem 5 (C2 Real Executed-Hit Soundness — Branches):
    Every branch marked hit in a run from `CoverTrace.empty` was genuinely taken by an
    `.ifBranch` or `.matchBranch` event in `evs`. -/
theorem hit_branch_implies_executed (inv : CoverInventory) (evs : List ExecEvent) (b : BranchId)
    (hmem : b ∈ (runExecTrace inv true evs CoverTrace.empty).hitBranches) :
    branchExecutedIn inv evs b := by
  rcases runExecTrace_hit_branch_provenance_gen inv evs CoverTrace.empty b hmem with hempty | hexec
  · exact nomatch hempty
  · exact hexec

/-- Theorem 6 (C2 Completeness of Real Hit Recording — Functions):
    If a known function body `eid` is actually entered in `evs`, then `f` is guaranteed
    to be recorded in `visitedFns`. -/
theorem executed_fn_implies_visited (inv : CoverInventory) (evs : List ExecEvent)
    (tr : CoverTrace) (f : FnId) (hexec : fnExecutedIn inv evs f) :
    f ∈ (runExecTrace inv true evs tr).visitedFns := by
  rcases hexec with ⟨eid, hmem, hmap, hkn⟩
  induction evs generalizing tr with
  | nil => exact nomatch hmem
  | cons ev rest ih =>
    rw [runExecTrace_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hrec : f ∈ (recordCovHit inv true (.fnEntry eid) tr).visitedFns := by
        unfold recordCovHit
        simp [hmap, hkn, mem_insertUnique_self]
      exact (runExecTrace_subset inv true rest _).1 f hrec
    · exact ih (recordCovHit inv true ev tr) hrest

/-- Theorem 7 (C2 Completeness of Real Hit Recording — Branches):
    If a known branch `b` is actually taken in `evs`, then `b` is guaranteed to be
    recorded in `hitBranches`. -/
theorem executed_branch_implies_hit (inv : CoverInventory) (evs : List ExecEvent)
    (tr : CoverTrace) (b : BranchId) (hexec : branchExecutedIn inv evs b) :
    b ∈ (runExecTrace inv true evs tr).hitBranches := by
  rcases hexec with ⟨hev, hkn⟩
  induction evs generalizing tr with
  | nil => rcases hev with h | h <;> exact nomatch h
  | cons ev rest ih =>
    rw [runExecTrace_cons]
    rcases hev with hif | hmatch
    · rcases List.mem_cons.mp hif with rfl | hrest
      · have hrec : b ∈ (recordCovHit inv true (.ifBranch b) tr).hitBranches := by
          unfold recordCovHit
          simp [hkn, mem_insertUnique_self]
        exact (runExecTrace_subset inv true rest _).2 b hrec
      · exact ih (recordCovHit inv true ev tr) (Or.inl hrest)
    · rcases List.mem_cons.mp hmatch with rfl | hrest
      · have hrec : b ∈ (recordCovHit inv true (.matchBranch b) tr).hitBranches := by
          unfold recordCovHit
          simp [hkn, mem_insertUnique_self]
        exact (runExecTrace_subset inv true rest _).2 b hrec
      · exact ih (recordCovHit inv true ev tr) (Or.inr hrest)

/-! ## Section 3: CODEX C2 — Report Finalization, Conservation & Fail-Closed Threshold Gate -/

/-- Finalized function/branch coverage report mirroring `CoverReport` in `cover_runner.zed`. -/
structure CoverReport where
  totalFuncs      : Nat
  executedFuncs   : Nat
  unvisitedFuncs  : List FnId
  totalBranches   : Nat
  takenBranches   : Nat
  untakenBranches : Nat
  funcPct         : Nat
  branchPct       : Nat
  overallPct      : Nat
  deriving DecidableEq, Repr

/-- Finalizes a `CoverReport` from static inventory `inv` and dynamic trace `tr`. -/
def finalizeCoverReport (inv : CoverInventory) (tr : CoverTrace) : CoverReport :=
  let execFns := inv.fnIds.countP (fun f => tr.visitedFns.contains f)
  let unvisFns := inv.fnIds.filter (fun f => !(tr.visitedFns.contains f))
  let takenBr := inv.branchIds.countP (fun b => tr.hitBranches.contains b)
  let tf := inv.fnIds.length
  let tb := inv.branchIds.length
  { totalFuncs      := tf
    executedFuncs   := execFns
    unvisitedFuncs  := unvisFns
    totalBranches   := tb
    takenBranches   := takenBr
    untakenBranches := tb - takenBr
    funcPct         := floorPct execFns tf
    branchPct       := floorPct takenBr tb
    overallPct      := floorPct (execFns + takenBr) (tf + tb) }

/-- Theorem 8 (C2 Exact Partition Conservation):
    `executedFuncs + unvisitedFuncs.length = totalFuncs` and
    `takenBranches + untakenBranches = totalBranches`. -/
theorem finalizeCoverReport_conservation (inv : CoverInventory) (tr : CoverTrace) :
    let rep := finalizeCoverReport inv tr
    rep.executedFuncs + rep.unvisitedFuncs.length = rep.totalFuncs ∧
    rep.takenBranches + rep.untakenBranches = rep.totalBranches := by
  dsimp only [finalizeCoverReport]
  constructor
  · rw [filter_length_eq_countP]
    exact countP_add_countP_not (fun f => tr.visitedFns.contains f) inv.fnIds
  · have hle : inv.branchIds.countP (fun b => tr.hitBranches.contains b) ≤ inv.branchIds.length :=
      countP_le_length _ _
    omega

/-- Theorem 9 (C2 Percentage Upper Bounds):
    All three reported percentages (`funcPct`, `branchPct`, `overallPct`) are bounded by `100`. -/
theorem finalizeCoverReport_pct_le_100 (inv : CoverInventory) (tr : CoverTrace) :
    let rep := finalizeCoverReport inv tr
    rep.funcPct ≤ 100 ∧ rep.branchPct ≤ 100 ∧ rep.overallPct ≤ 100 := by
  dsimp only [finalizeCoverReport]
  have hf : inv.fnIds.countP (fun f => tr.visitedFns.contains f) ≤ inv.fnIds.length :=
    countP_le_length _ _
  have hb : inv.branchIds.countP (fun b => tr.hitBranches.contains b) ≤ inv.branchIds.length :=
    countP_le_length _ _
  exact ⟨floorPct_le_100 hf, floorPct_le_100 hb, floorPct_le_100 (Nat.add_le_add hf hb)⟩

/-- Theorem 10 (C2 Monotonicity Across Trace Growth):
    Whenever trace `t1 ⊆ t2`, `executedFuncs`, `takenBranches`, and all floor percentages
    are monotonically non-decreasing, while `unvisitedFuncs.length` and `untakenBranches`
    are antitone. -/
theorem finalizeCoverReport_monotone (inv : CoverInventory) {t1 t2 : CoverTrace}
    (hsub : CoverTrace.Subset t1 t2) :
    let r1 := finalizeCoverReport inv t1
    let r2 := finalizeCoverReport inv t2
    r1.executedFuncs ≤ r2.executedFuncs ∧
    r1.takenBranches ≤ r2.takenBranches ∧
    r2.unvisitedFuncs.length ≤ r1.unvisitedFuncs.length ∧
    r2.untakenBranches ≤ r1.untakenBranches ∧
    r1.funcPct ≤ r2.funcPct ∧
    r1.branchPct ≤ r2.branchPct ∧
    r1.overallPct ≤ r2.overallPct := by
  have hf : inv.fnIds.countP (fun f => t1.visitedFns.contains f) ≤
      inv.fnIds.countP (fun f => t2.visitedFns.contains f) := by
    apply countP_mono
    intro f _ h1
    exact (contains_eq_true_iff_mem t2.visitedFns f).mpr
      (hsub.1 f ((contains_eq_true_iff_mem t1.visitedFns f).mp h1))
  have hb : inv.branchIds.countP (fun b => t1.hitBranches.contains b) ≤
      inv.branchIds.countP (fun b => t2.hitBranches.contains b) := by
    apply countP_mono
    intro b _ h1
    exact (contains_eq_true_iff_mem t2.hitBranches b).mpr
      (hsub.2 b ((contains_eq_true_iff_mem t1.hitBranches b).mp h1))
  have hcons1 := finalizeCoverReport_conservation inv t1
  have hcons2 := finalizeCoverReport_conservation inv t2
  dsimp only [finalizeCoverReport] at hcons1 hcons2 ⊢
  refine ⟨hf, hb, ?_, ?_, floorPct_mono hf, floorPct_mono hb, floorPct_mono (Nat.add_le_add hf hb)⟩
  · omega
  · omega

/-- Theorem 11 (C2 Unexecuted Function Reported Unvisited):
    Any function in `inv.fnIds` that was never executed in `evs` is guaranteed to appear
    in `unvisitedFuncs` of the finalized report. -/
theorem unexecuted_fn_in_unvisitedFuncs (inv : CoverInventory) (evs : List ExecEvent)
    (f : FnId) (hknown : f ∈ inv.fnIds) (hnot : ¬ fnExecutedIn inv evs f) :
    f ∈ (finalizeCoverReport inv (runExecTrace inv true evs CoverTrace.empty)).unvisitedFuncs := by
  dsimp only [finalizeCoverReport]
  rw [List.mem_filter]
  refine ⟨hknown, ?_⟩
  cases hc : (runExecTrace inv true evs CoverTrace.empty).visitedFns.contains f
  · rfl
  · exfalso
    have hmem := (contains_eq_true_iff_mem _ f).mp hc
    exact hnot (visited_fn_implies_executed inv evs f hmem)

/-- Theorem 12 (C2 Zero Execution Yields Zero Hits):
    When no instrumented events execute (`evs = []`), `executedFuncs = 0`, `takenBranches = 0`,
    and if `inv` is non-empty, `overallPct = 0` (never a hardcoded 100% stub). -/
theorem zero_exec_yields_zero_hits (inv : CoverInventory) :
    let rep := finalizeCoverReport inv (runExecTrace inv true [] CoverTrace.empty)
    rep.executedFuncs = 0 ∧
    rep.takenBranches = 0 ∧
    (0 < inv.fnIds.length + inv.branchIds.length → rep.overallPct = 0) := by
  have hfn : inv.fnIds.countP (fun f => ([] : List FnId).contains f) = 0 := by
    simp
  have hbr : inv.branchIds.countP (fun b => ([] : List BranchId).contains b) = 0 := by
    simp
  dsimp only [finalizeCoverReport, runExecTrace, CoverTrace.empty, List.foldl]
  refine ⟨hfn, hbr, fun hpos => ?_⟩
  rw [hfn, hbr]
  exact floorPct_zero_hit_pos_total hpos

/-- Outcome of the fail-closed `--min-coverage <0..100>` CLI threshold gate. -/
inductive CoverGateOutcome where
  | pass
  | failInvalidThreshold (minCov : Nat)
  | failBelowThreshold (actualPct minCov : Nat)
  deriving DecidableEq, Repr

/-- Fail-closed `--min-coverage` gate (`cover_runner.zed`):
    rejects out-of-range thresholds (`> 100`) and reports with `overallPct < minCov`. -/
def checkMinCoverageGate (rep : CoverReport) (minCov : Nat) : CoverGateOutcome :=
  if minCov > 100 then
    .failInvalidThreshold minCov
  else if rep.overallPct < minCov then
    .failBelowThreshold rep.overallPct minCov
  else
    .pass

/-- Exit code mapping for the coverage gate (`0` on pass, `1` on fail). -/
def CoverGateOutcome.exitCode : CoverGateOutcome → Nat
  | .pass => 0
  | .failInvalidThreshold _ => 1
  | .failBelowThreshold _ _ => 1

/-- Theorem 13 (C2 Fail-Closed Threshold Gate Soundness):
    `checkMinCoverageGate rep minCov = .pass` iff `minCov ≤ 100` and `minCov ≤ rep.overallPct`. -/
theorem checkMinCoverageGate_pass_iff (rep : CoverReport) (minCov : Nat) :
    checkMinCoverageGate rep minCov = .pass ↔ minCov ≤ 100 ∧ minCov ≤ rep.overallPct := by
  unfold checkMinCoverageGate
  split
  · rename_i hgt
    constructor
    · intro h; cases h
    · intro ⟨hle, _⟩; omega
  · rename_i hnotgt
    split
    · rename_i hlt
      constructor
      · intro h; cases h
      · intro ⟨_, hle⟩; omega
    · rename_i hnotlt
      constructor
      · intro _; omega
      · intro _; rfl

/-! ## Section 4: CODEX C1 — Verified-Build Fail-Closed Gate & IR Provenance -/

/-- Normalized compilation targets mirroring `FullTarget` in `target_types.zed`. -/
inductive TargetTriple where
  | x64LinuxElf
  | arm64LinuxElf
  | riscv64LinuxElf
  | wasm32Wasi
  | x64WinPe
  | arm64MacMachO
  deriving DecidableEq, Repr

/-- Verification pipeline capability (`target_verification_capability` in
    `verified_dispatch_guard.zed`): currently verified exclusively for `x86_64-linux`. -/
def isVerifiedTarget : TargetTriple → Bool
  | .x64LinuxElf => true
  | _ => false

/-- Verification and proof-report CLI flags (`VerifiedFlagSet`). -/
structure VerifiedBuildFlags where
  verifiedOnly   : Bool
  pipelineReport : Bool
  proofReport    : Bool
  deriving DecidableEq, Repr

/-- Returns `true` iff any strict verification or report flag was requested. -/
def requiresVerifiedGate (fl : VerifiedBuildFlags) : Bool :=
  fl.verifiedOnly || fl.pipelineReport || fl.proofReport

/-- Exact IR provenance tag attached to every emitted compilation artifact. -/
inductive IrProvenance where
  | verifiedCheckedIr (typeChecked irValidated perceusVerified : Bool)
  | unverifiedFallbackIr (reasonCode : Nat)
  deriving DecidableEq, Repr

/-- Strict predicate certifying an artifact's IR passed type-checking, IR validation
    (`validate_module`), and Perceus RC verification. -/
def isFullyVerifiedIr : IrProvenance → Bool
  | .verifiedCheckedIr true true true => true
  | _ => false

/-- Emitted build artifact carrying its IR provenance, object/binary bytes, and fallback count. -/
structure EmittedArtifact where
  irSource          : IrProvenance
  bytes             : List Nat
  fallbackLedgerLen : Nat
  deriving DecidableEq, Repr

/-- Staged compiler pipeline results (`resolve -> check -> elab -> zir/lower -> opt ->
    verify [validate_module + Perceus RC] -> codegen/x64_full`), plus an optional
    unverified fallback payload modeling `fallback_fn`. -/
structure PipelineStageResults where
  resolveOk     : Bool
  typeCheckOk   : Bool
  elabOk        : Bool
  zirLowerOk    : Bool
  irVerifyOk    : Bool
  perceusRcOk   : Bool
  codegenBytes  : List Nat
  fallbackBytes : List Nat
  deriving DecidableEq, Repr

/-- Fail-closed error taxonomy for the verified-build gate. -/
inductive BuildGateError where
  | unsupportedVerifiedTarget (t : TargetTriple)
  | resolveFailed
  | typeCheckFailed
  | elabFailed
  | zirLowerFailed
  | irVerifyFailed
  | perceusRcFailed
  | emptyVerifiedCodegen
  deriving DecidableEq, Repr

/-- Structured outcome of the canonical verified-build gate. -/
structure BuildGateOutcome where
  exitCode        : Nat
  wroteOutput     : Bool
  usedFallback    : Bool
  emittedArtifact : Option EmittedArtifact
  error           : Option BuildGateError
  deriving DecidableEq, Repr

/-- Helper constructor for a fail-closed rejection (zero output written, zero fallback). -/
def BuildGateOutcome.reject (e : BuildGateError) : BuildGateOutcome :=
  { exitCode        := 1
    wroteOutput     := false
    usedFallback    := false
    emittedArtifact := none
    error           := some e }

/-- Canonical fail-closed verified-build gate modeling `verified_dispatch_guard.zed` +
    `pipeline_wire.zed`:
    1. If any verification/report flag is requested on an unsupported target, fails closed
       BEFORE any compilation or output write.
    2. If all verified stages succeed (`resolve`, `typeCheck`, `elab`, `zirLower`,
       `irVerify`, `perceusRc`) and verified codegen produces non-empty bytes, emits
       an artifact tagged `.verifiedCheckedIr true true true` with `fallbackLedgerLen = 0`.
    3. If ANY verified stage fails:
       - Under `verifiedOnly = true`: FAILS CLOSED (never invokes fallback, never writes output).
       - Under `verifiedOnly = false` (standard non-strict build): may use fallback only when
         `!st.fallbackBytes.isEmpty`, explicitly tagging `.unverifiedFallbackIr` and recording
         `fallbackLedgerLen = 1` + `usedFallback = true`. -/
def runVerifiedBuildGate (target : TargetTriple) (fl : VerifiedBuildFlags)
    (st : PipelineStageResults) : BuildGateOutcome :=
  if requiresVerifiedGate fl && !isVerifiedTarget target then
    BuildGateOutcome.reject (.unsupportedVerifiedTarget target)
  else if !st.resolveOk then
    BuildGateOutcome.reject .resolveFailed
  else if !st.typeCheckOk then
    BuildGateOutcome.reject .typeCheckFailed
  else if !st.elabOk then
    if fl.verifiedOnly then
      BuildGateOutcome.reject .elabFailed
    else if st.fallbackBytes.isEmpty then
      BuildGateOutcome.reject .elabFailed
    else
      { exitCode        := 0
        wroteOutput     := true
        usedFallback    := true
        emittedArtifact := some {
          irSource          := .unverifiedFallbackIr 1
          bytes             := st.fallbackBytes
          fallbackLedgerLen := 1 }
        error           := none }
  else if !st.zirLowerOk then
    if fl.verifiedOnly then
      BuildGateOutcome.reject .zirLowerFailed
    else if st.fallbackBytes.isEmpty then
      BuildGateOutcome.reject .zirLowerFailed
    else
      { exitCode        := 0
        wroteOutput     := true
        usedFallback    := true
        emittedArtifact := some {
          irSource          := .unverifiedFallbackIr 2
          bytes             := st.fallbackBytes
          fallbackLedgerLen := 1 }
        error           := none }
  else if !st.irVerifyOk then
    BuildGateOutcome.reject .irVerifyFailed
  else if !st.perceusRcOk then
    BuildGateOutcome.reject .perceusRcFailed
  else if st.codegenBytes.isEmpty then
    BuildGateOutcome.reject .emptyVerifiedCodegen
  else
    { exitCode        := 0
      wroteOutput     := true
      usedFallback    := false
      emittedArtifact := some {
        irSource          := .verifiedCheckedIr st.typeCheckOk st.irVerifyOk st.perceusRcOk
        bytes             := st.codegenBytes
        fallbackLedgerLen := 0 }
      error           := none }

/-- Theorem 14 (C1 Unsupported Target Fail-Closed Before Compile):
    Whenever any verification/report flag is requested on a non-verified target,
    `runVerifiedBuildGate` fails closed with `wroteOutput = false`, `emittedArtifact = none`,
    `usedFallback = false`, and `exitCode = 1`. -/
theorem verified_gate_unsupported_target_fails_closed
    (target : TargetTriple) (fl : VerifiedBuildFlags) (st : PipelineStageResults)
    (hreq : requiresVerifiedGate fl = true) (hunsup : isVerifiedTarget target = false) :
    runVerifiedBuildGate target fl st = BuildGateOutcome.reject (.unsupportedVerifiedTarget target) := by
  unfold runVerifiedBuildGate
  simp [hreq, hunsup]

/-- Theorem 15 (C1 Type-Check Failure Always Fails Closed):
    Even regardless of `verifiedOnly` or `fallbackBytes`, a type-check failure (`typeCheckOk = false`)
    NEVER emits an output artifact or fallback code. -/
theorem build_gate_typecheck_fail_never_emits
    (target : TargetTriple) (fl : VerifiedBuildFlags) (st : PipelineStageResults)
    (htc : st.typeCheckOk = false) :
    let out := runVerifiedBuildGate target fl st
    out.wroteOutput = false ∧ out.emittedArtifact = none ∧
    out.usedFallback = false ∧ out.exitCode = 1 := by
  unfold runVerifiedBuildGate
  by_cases h1 : requiresVerifiedGate fl && !isVerifiedTarget target
  · simp [h1, BuildGateOutcome.reject]
  · by_cases h2 : !st.resolveOk
    · simp [h1, h2, BuildGateOutcome.reject]
    · simp [h1, h2, htc, BuildGateOutcome.reject]

/-- Theorem 16 (C1 IR-Verify or Perceus Failure Always Fails Closed):
    When `verifiedOnly = true`, any failure in IR validation (`irVerifyOk = false`) or
    Perceus RC verification (`perceusRcOk = false`) fails closed with zero output written. -/
theorem verified_only_ir_or_perceus_fail_never_emits
    (target : TargetTriple) (fl : VerifiedBuildFlags) (st : PipelineStageResults)
    (hvo : fl.verifiedOnly = true)
    (hfail : st.irVerifyOk = false ∨ st.perceusRcOk = false) :
    let out := runVerifiedBuildGate target fl st
    out.wroteOutput = false ∧ out.emittedArtifact = none ∧
    out.usedFallback = false ∧ out.exitCode = 1 := by
  unfold runVerifiedBuildGate
  by_cases h1 : requiresVerifiedGate fl && !isVerifiedTarget target
  · simp [h1, BuildGateOutcome.reject]
  · by_cases h2 : !st.resolveOk
    · simp [h1, h2, BuildGateOutcome.reject]
    · by_cases h3 : !st.typeCheckOk
      · simp [h1, h2, h3, BuildGateOutcome.reject]
      · by_cases h4 : !st.elabOk
        · simp [h1, h2, h3, h4, hvo, BuildGateOutcome.reject]
        · by_cases h5 : !st.zirLowerOk
          · simp [h1, h2, h3, h4, h5, hvo, BuildGateOutcome.reject]
          · rcases hfail with hir | hrc
            · simp [h1, h2, h3, h4, h5, hir, BuildGateOutcome.reject]
            · by_cases h6 : !st.irVerifyOk
              · simp [h1, h2, h3, h4, h5, h6, BuildGateOutcome.reject]
              · simp [h1, h2, h3, h4, h5, h6, hrc, BuildGateOutcome.reject]

/-- Theorem 17 (C1 Strict Verified-Only Output Soundness — No Unverified Fallback Ever):
    Under `fl.verifiedOnly = true`, if `runVerifiedBuildGate` writes any output artifact, then:
    1. The target is verified (`isVerifiedTarget target = true`),
    2. Every verification stage succeeded (`resolveOk`, `typeCheckOk`, `elabOk`, `zirLowerOk`,
       `irVerifyOk`, `perceusRcOk`),
    3. `usedFallback = false` and `exitCode = 0`, and
    4. The emitted artifact has `isFullyVerifiedIr art.irSource = true`, `fallbackLedgerLen = 0`,
       and `art.bytes = st.codegenBytes` (non-empty). -/
theorem verified_only_output_implies_verified_ir
    (target : TargetTriple) (fl : VerifiedBuildFlags) (st : PipelineStageResults)
    (hvo : fl.verifiedOnly = true)
    (hwrote : (runVerifiedBuildGate target fl st).wroteOutput = true) :
    isVerifiedTarget target = true ∧
    st.resolveOk = true ∧
    st.typeCheckOk = true ∧
    st.elabOk = true ∧
    st.zirLowerOk = true ∧
    st.irVerifyOk = true ∧
    st.perceusRcOk = true ∧
    (runVerifiedBuildGate target fl st).usedFallback = false ∧
    (runVerifiedBuildGate target fl st).exitCode = 0 ∧
    ∃ art,
      (runVerifiedBuildGate target fl st).emittedArtifact = some art ∧
      isFullyVerifiedIr art.irSource = true ∧
      art.fallbackLedgerLen = 0 ∧
      art.bytes = st.codegenBytes ∧
      art.bytes.isEmpty = false := by
  have hreq : requiresVerifiedGate fl = true := by
    unfold requiresVerifiedGate
    simp [hvo]
  unfold runVerifiedBuildGate at hwrote ⊢
  cases ht : isVerifiedTarget target
  · simp [hreq, ht, BuildGateOutcome.reject] at hwrote
  · cases hr : st.resolveOk
    · simp [hreq, ht, hr, BuildGateOutcome.reject] at hwrote
    · cases htc : st.typeCheckOk
      · simp [hreq, ht, hr, htc, BuildGateOutcome.reject] at hwrote
      · cases hel : st.elabOk
        · simp [hreq, ht, hr, htc, hel, hvo, BuildGateOutcome.reject] at hwrote
        · cases hzl : st.zirLowerOk
          · simp [hreq, ht, hr, htc, hel, hzl, hvo, BuildGateOutcome.reject] at hwrote
          · cases hir : st.irVerifyOk
            · simp [hreq, ht, hr, htc, hel, hzl, hir, BuildGateOutcome.reject] at hwrote
            · cases hrc : st.perceusRcOk
              · simp [hreq, ht, hr, htc, hel, hzl, hir, hrc, BuildGateOutcome.reject] at hwrote
              · cases hcb : st.codegenBytes.isEmpty
                · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
                  · simp [hreq]
                  · simp [hreq]
                  · refine ⟨{ irSource := .verifiedCheckedIr true true true
                              bytes := st.codegenBytes
                              fallbackLedgerLen := 0 }, ?_, rfl, rfl, rfl, hcb⟩
                    simp [hreq]
                · simp [hreq, ht, hr, htc, hel, hzl, hir, hrc, hcb, BuildGateOutcome.reject] at hwrote

/-- Theorem 18 (C1 Absolute Fallback Non-Interference Under `--verified-only`):
    Under `fl.verifiedOnly = true`, `runVerifiedBuildGate` NEVER uses fallback AND is
    strictly invariant to arbitrary modifications of `st.fallbackBytes`. -/
theorem verified_only_fallback_noninterference
    (target : TargetTriple) (fl : VerifiedBuildFlags) (st : PipelineStageResults)
    (fb' : List Nat) (hvo : fl.verifiedOnly = true) :
    (runVerifiedBuildGate target fl st).usedFallback = false ∧
    runVerifiedBuildGate target fl { st with fallbackBytes := fb' } =
      runVerifiedBuildGate target fl st := by
  unfold runVerifiedBuildGate
  cases (requiresVerifiedGate fl && !isVerifiedTarget target)
  · cases st.resolveOk
    · simp [BuildGateOutcome.reject]
    · cases st.typeCheckOk
      · simp [BuildGateOutcome.reject]
      · cases st.elabOk
        · simp [hvo, BuildGateOutcome.reject]
        · cases st.zirLowerOk
          · simp [hvo, BuildGateOutcome.reject]
          · cases st.irVerifyOk
            · simp [BuildGateOutcome.reject]
            · cases st.perceusRcOk
              · simp [BuildGateOutcome.reject]
              · cases st.codegenBytes.isEmpty <;>
                  simp [BuildGateOutcome.reject]
  · simp [BuildGateOutcome.reject]

/-! ## Section 5: Master C1 + C2 Combined Release Gate Composition -/

/-- Combined CODEX C1/C2 release gate requiring BOTH:
    - C1 verified-build gate passing under `--verified-only`, AND
    - C2 real executed-hit coverage gate passing `minCov`. -/
structure ReleaseGateResult where
  accepted    : Bool
  buildOut    : BuildGateOutcome
  coverReport : CoverReport
  coverGate   : CoverGateOutcome
  deriving DecidableEq, Repr

/-- Evaluates the combined CODEX C1 + C2 release gate. -/
def runCodexC1C2ReleaseGate
    (target : TargetTriple) (fl : VerifiedBuildFlags) (st : PipelineStageResults)
    (inv : CoverInventory) (evs : List ExecEvent) (minCov : Nat) : ReleaseGateResult :=
  let bOut := runVerifiedBuildGate target fl st
  let tr := runExecTrace inv true evs CoverTrace.empty
  let rep := finalizeCoverReport inv tr
  let cGate := checkMinCoverageGate rep minCov
  { accepted    := fl.verifiedOnly && bOut.wroteOutput && (cGate == .pass)
    buildOut    := bOut
    coverReport := rep
    coverGate   := cGate }

/-- Theorem 19 (Master Combined CODEX C1/C2 Soundness Theorem):
    Whenever `runCodexC1C2ReleaseGate` accepts a build, BOTH guarantees hold simultaneously:
    1. (C1) The emitted output artifact came strictly from type-checked, IR-validated,
       Perceus-verified IR on a verified target with `usedFallback = false` and
       `fallbackLedgerLen = 0`.
    2. (C2) Every visited function and taken branch in the coverage trace is backed by a
       real executed event in `evs`, exact function/branch conservation holds, and
       `minCov ≤ rep.overallPct ≤ 100`. -/
theorem codex_c1_c2_release_gate_sound
    (target : TargetTriple) (fl : VerifiedBuildFlags) (st : PipelineStageResults)
    (inv : CoverInventory) (evs : List ExecEvent) (minCov : Nat)
    (hacc : (runCodexC1C2ReleaseGate target fl st inv evs minCov).accepted = true) :
    let res := runCodexC1C2ReleaseGate target fl st inv evs minCov
    let tr := runExecTrace inv true evs CoverTrace.empty
    -- (C1) Verified-build fail-closed guarantees
    (isVerifiedTarget target = true ∧
     st.typeCheckOk = true ∧
     st.irVerifyOk = true ∧
     st.perceusRcOk = true ∧
     res.buildOut.usedFallback = false ∧
     ∃ art, res.buildOut.emittedArtifact = some art ∧
       isFullyVerifiedIr art.irSource = true ∧ art.fallbackLedgerLen = 0) ∧
    -- (C2) Real executed-hit coverage accounting guarantees
    ((∀ f, f ∈ tr.visitedFns → fnExecutedIn inv evs f) ∧
     (∀ b, b ∈ tr.hitBranches → branchExecutedIn inv evs b) ∧
     res.coverReport.executedFuncs + res.coverReport.unvisitedFuncs.length =
       res.coverReport.totalFuncs ∧
     res.coverReport.takenBranches + res.coverReport.untakenBranches =
       res.coverReport.totalBranches ∧
     minCov ≤ res.coverReport.overallPct ∧
     res.coverReport.overallPct ≤ 100) := by
  dsimp only [runCodexC1C2ReleaseGate] at hacc ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hacc
  rcases hacc with ⟨⟨hvo, hwrote⟩, hcpass⟩
  have hbuild := verified_only_output_implies_verified_ir target fl st hvo hwrote
  have hcons := finalizeCoverReport_conservation inv (runExecTrace inv true evs CoverTrace.empty)
  have hpct := finalizeCoverReport_pct_le_100 inv (runExecTrace inv true evs CoverTrace.empty)
  have hthr := (checkMinCoverageGate_pass_iff _ minCov).mp hcpass
  rcases hbuild with ⟨ht, _, htc, _, _, hir, hrc, hfb, _, ⟨art, hart, hver, hled, _, _⟩⟩
  refine ⟨⟨ht, htc, hir, hrc, hfb, ⟨art, hart, hver, hled⟩⟩, ?_⟩
  exact ⟨fun f hf => visited_fn_implies_executed inv evs f hf,
         fun b hb => hit_branch_implies_executed inv evs b hb,
         hcons.1, hcons.2, hthr.2, hpct.2.2⟩

/-! ## Section 6: Concrete Positive Witnesses & 5 Negative-Control Counterexample Theorems -/

/-- Sample static inventory with 2 non-test functions (`10`, `20`) and 2 branches (`100`, `101`). -/
def sampleInv : CoverInventory :=
  { fnIds     := [10, 20]
    branchIds := [100, 101]
    bodyToFn  := fun eid =>
      if eid == 1 then some 10
      else if eid == 2 then some 20
      else none }

/-- Positive Witness 1 (C2): Executing function `10` (via `eid = 1`) and branch `100`
    yields exact 50% function, 50% branch, and 50% overall coverage, reports `[20]` as
    unvisited, passes `--min-coverage 50`, and fails closed at `--min-coverage 51`. -/
def witnessEventsHalf : List ExecEvent :=
  [.fnEntry 1, .ifBranch 100, .nonInstrumentedStep]

theorem witness_pos1_exact_half_coverage_and_threshold :
    let tr := runExecTrace sampleInv true witnessEventsHalf CoverTrace.empty
    let rep := finalizeCoverReport sampleInv tr
    rep.executedFuncs = 1 ∧
    rep.unvisitedFuncs = [20] ∧
    rep.takenBranches = 1 ∧
    rep.untakenBranches = 1 ∧
    rep.funcPct = 50 ∧
    rep.branchPct = 50 ∧
    rep.overallPct = 50 ∧
    checkMinCoverageGate rep 50 = .pass ∧
    checkMinCoverageGate rep 51 = .failBelowThreshold 50 51 := by
  decide

/-- Positive Witness 2 (C1): A fully verified `x86_64-linux` build under `--verified-only`
    emits a verified artifact with `fallbackLedgerLen = 0` and `usedFallback = false`. -/
def strictFlags : VerifiedBuildFlags :=
  { verifiedOnly := true, pipelineReport := true, proofReport := false }

def goodVerifiedStages : PipelineStageResults :=
  { resolveOk := true, typeCheckOk := true, elabOk := true, zirLowerOk := true
    irVerifyOk := true, perceusRcOk := true
    codegenBytes := [0x7F, 0x45, 0x4C, 0x46]
    fallbackBytes := [0xDE, 0xAD] }

theorem witness_pos2_verified_build_emits_verified_artifact :
    let out := runVerifiedBuildGate .x64LinuxElf strictFlags goodVerifiedStages
    out.exitCode = 0 ∧
    out.wroteOutput = true ∧
    out.usedFallback = false ∧
    out.emittedArtifact = some {
      irSource := .verifiedCheckedIr true true true
      bytes := [0x7F, 0x45, 0x4C, 0x46]
      fallbackLedgerLen := 0 } := by
  decide

/-- Negative Control 1 (C2 — Stub 100% Coverage Lie):
    A buggy stub coverage reporter that fabricates 100% coverage even when ZERO events
    execute passes `--min-coverage 80`, whereas real executed-hit accounting (`finalizeCoverReport`)
    reports `0%`, lists both functions `[10, 20]` as unvisited, and fails closed! -/
def buggyStubCoverReport (inv : CoverInventory) : CoverReport :=
  { totalFuncs := inv.fnIds.length, executedFuncs := inv.fnIds.length, unvisitedFuncs := []
    totalBranches := inv.branchIds.length, takenBranches := inv.branchIds.length, untakenBranches := 0
    funcPct := 100, branchPct := 100, overallPct := 100 }

theorem neg_ctrl1_stub_100pct_diverges_from_real_zero_exec :
    let realRep := finalizeCoverReport sampleInv (runExecTrace sampleInv true [] CoverTrace.empty)
    let stubRep := buggyStubCoverReport sampleInv
    realRep.overallPct = 0 ∧
    realRep.unvisitedFuncs = [10, 20] ∧
    checkMinCoverageGate realRep 80 = .failBelowThreshold 0 80 ∧
    checkMinCoverageGate stubRep 80 = .pass ∧
    realRep ≠ stubRep := by
  decide

/-- Negative Control 2 (C2 — Constant-Init Trace Pollution):
    A buggy evaluator that runs constant initialization with `track = true` pollutes the
    trace with a hit on function `10` even before any test runs, whereas `track = false`
    (`runExecTrace sampleInv false`) preserves `executedFuncs = 0`. -/
def constInitEvents : List ExecEvent :=
  [.fnEntry 1, .ifBranch 100]

theorem neg_ctrl2_const_init_track_false_prevents_pollution :
    let cleanRep := finalizeCoverReport sampleInv (runExecTrace sampleInv false constInitEvents CoverTrace.empty)
    let pollutedRep := finalizeCoverReport sampleInv (runExecTrace sampleInv true constInitEvents CoverTrace.empty)
    cleanRep.executedFuncs = 0 ∧
    cleanRep.takenBranches = 0 ∧
    pollutedRep.executedFuncs = 1 ∧
    pollutedRep.takenBranches = 1 ∧
    cleanRep ≠ pollutedRep := by
  decide

/-- Negative Control 3 (C2 — Phantom Out-of-Inventory Hit Inflation):
    An inventory mapping `eid = 99` to an out-of-inventory function `999` (`999 ∉ [10, 20]`)
    must NOT be recorded by `recordCovHit`, whereas a buggy unchecked recorder inflates
    `visitedFns` with `999`. -/
def invWithPhantom : CoverInventory :=
  { fnIds     := [10, 20]
    branchIds := [100, 101]
    bodyToFn  := fun eid => if eid == 99 then some 999 else none }

def buggyUncheckedRecordHit (inv : CoverInventory) (ev : ExecEvent) (tr : CoverTrace) : CoverTrace :=
  match ev with
  | .fnEntry eid =>
    match inv.bodyToFn eid with
    | some f => { tr with visitedFns := insertUnique tr.visitedFns f }
    | none => tr
  | _ => tr

theorem neg_ctrl3_phantom_id_rejected_by_recordCovHit :
    let safeTr := recordCovHit invWithPhantom true (.fnEntry 99) CoverTrace.empty
    let buggyTr := buggyUncheckedRecordHit invWithPhantom (.fnEntry 99) CoverTrace.empty
    safeTr.visitedFns = [] ∧
    buggyTr.visitedFns = [999] ∧
    safeTr ≠ buggyTr := by
  decide

/-- Negative Control 4 (C1 — Unverified Fallback Leak on Elaboration/IR Failure):
    When `elabOk = false` and `fallbackBytes` is non-empty, a non-strict build emits
    `.unverifiedFallbackIr 1` (`usedFallback = true`), whereas `--verified-only` fails
    closed (`wroteOutput = false`, `emittedArtifact = none`, `exitCode = 1`). -/
def nonStrictFlags : VerifiedBuildFlags :=
  { verifiedOnly := false, pipelineReport := false, proofReport := false }

def elabFailStages : PipelineStageResults :=
  { goodVerifiedStages with elabOk := false }

theorem neg_ctrl4_verified_only_blocks_unverified_fallback_leak :
    let strictOut := runVerifiedBuildGate .x64LinuxElf strictFlags elabFailStages
    let laxOut := runVerifiedBuildGate .x64LinuxElf nonStrictFlags elabFailStages
    strictOut.wroteOutput = false ∧
    strictOut.emittedArtifact = none ∧
    strictOut.usedFallback = false ∧
    strictOut.exitCode = 1 ∧
    laxOut.wroteOutput = true ∧
    laxOut.usedFallback = true ∧
    strictOut ≠ laxOut := by
  decide

/-- Negative Control 5 (C1 — Unsupported Target Rejected Before Compile):
    Requesting `--verified-only` on `.wasm32Wasi` fails closed with
    `.unsupportedVerifiedTarget .wasm32Wasi` (`wroteOutput = false`, `exitCode = 1`),
    even when all stage flags are `true`, whereas an unguarded build would emit bytes. -/
theorem neg_ctrl5_unsupported_target_rejected_before_compile :
    let strictWasi := runVerifiedBuildGate .wasm32Wasi strictFlags goodVerifiedStages
    let laxWasi := runVerifiedBuildGate .wasm32Wasi nonStrictFlags goodVerifiedStages
    strictWasi = BuildGateOutcome.reject (.unsupportedVerifiedTarget .wasm32Wasi) ∧
    strictWasi.wroteOutput = false ∧
    strictWasi.exitCode = 1 ∧
    laxWasi.wroteOutput = true ∧
    strictWasi ≠ laxWasi := by
  decide

end ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound

/-! ## Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.runExecTrace_track_false_noop' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.runExecTrace_track_false_noop

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.runExecTrace_withinInventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.runExecTrace_withinInventory

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.visited_fn_implies_executed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.visited_fn_implies_executed

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.hit_branch_implies_executed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.hit_branch_implies_executed

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.finalizeCoverReport_conservation' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.finalizeCoverReport_conservation

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.finalizeCoverReport_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.finalizeCoverReport_monotone

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.verified_only_output_implies_verified_ir' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.verified_only_output_implies_verified_ir

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.verified_only_fallback_noninterference' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.verified_only_fallback_noninterference

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.codex_c1_c2_release_gate_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.codex_c1_c2_release_gate_sound

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.neg_ctrl1_stub_100pct_diverges_from_real_zero_exec' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.neg_ctrl1_stub_100pct_diverges_from_real_zero_exec

/-- info: 'ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.neg_ctrl4_verified_only_blocks_unverified_fallback_leak' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexC1C2CoverAndVerifiedBuildGateSound.neg_ctrl4_verified_only_blocks_unverified_fallback_leak
