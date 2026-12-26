/-
  Wave 61 — Stage 1 S7 Lexical Block Duplicate-Binding Rejection (`E_RES_DUPLICATE`)
  & S12 Unified Static-Check Gate Equivalence Across `check` / `emit-obj` / `build`
  (`verify/lean/Stage1S7S12DupBindAndEmitGateSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 formal soundness model proof of the Zed
  compiler passes and invariants corresponding to:
  - `CLAUDE_AUDIT S7`: Single-write lexical block scopes rejecting duplicate
    bindings (`E_RES_DUPLICATE`) across plain `x = e`, dot-exposed `.x = e`,
    destructured `(a, b) = e` / `(.a, .b) = e`, and loop `initial` bindings in
    the same lexical block, while permitting inner-block shadowing, sibling
    branches / match arms, wildcard `_`, and loop primed next-state updates `x'`
    (which are governed separately by single-mutation-per-iteration
    `E_DUPLICATE_NEXT_STATE_ASSIGN`).
    Aligned with:
      * `zed/selfhost/syntax/ast/decl.zed` (`StmtBind`, `StmtInitial`)
      * `zed/selfhost/syntax/ast/decl_annot.zed` (`BindTarget = #name | #wild`)
      * `zed/selfhost/syntax/ast/gen_keys.zed` (`InitTarget`)
      * `zed/selfhost/syntax/ast/gen.zed` (`primed_base_of`)
      * `zed/selfhost/stage1_driver/parse_stmt_lhs.zed` (`ParsedBindLhs`, `ParsedInitLhs`)
      * `zed/selfhost/resolve/scope_stack.zed` (`ScopeStack`, `scope_stack_define`,
        `scope_stack_push_scope`, `scope_stack_pop_scope`, `scope_stack_lookup`)
      * `zed/selfhost/driver/diag_bridge.zed` (`E_RES_DUPLICATE`)
      * `zed/selfhost/stage1_driver/static_check.zed` & `static_check_aux.zed`
      * `zed/selfhost/stage1_driver/lower_util.zed` (`assign_primed_var`, `bind_one_target`)
      * `zed/tests/port_rust_suites/errors_diags_repair/reject/res_duplicate_def.zed`
  - `CLAUDE_AUDIT S12`: Unified fail-closed static-check gate ensuring `check`,
    `emit-obj` (plus `emit-arm64`, `emit-riscv64`, `emit-wasm`), and `build`
    enforce the exact same static acceptance predicate (`build_workspace_env` ->
    `run_workspace_static_checks` -> `lower_workspace_fns`) before any backend
    optimization or object emission.
    Aligned with:
      * `zed/selfhost/stage1_driver/compiler_static_gate.zed` (`run_workspace_static_checks`)
      * `zed/selfhost/stage1_driver/static_taint_pure_ws.zed` (`run_workspace_static_checks_ws`)
      * `zed/selfhost/stage1_driver/compiler.zed` (`check_workspace_with_warnings`,
        `compile_workspace_target`, `compile_workspace_to_*`)
      * `zed/selfhost/stage1_driver/main.zed` (`run_check_opts`, `run_emit_target_opts`,
        `run_build_opts`)
      * `zed/selfhost/stage1_driver/tests/audit_s12_s8_s16_gate_diags_rtg_tests.zed`

  Zero external dependencies (pure Lean 4.36 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`, or `Lean.ofReduceBool`.
  Verified under `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.

  Contents:
  1. Core identifiers, primed classification, binding targets, and structured AST.
  2. `ScopeStack` undo-trail model (mirroring `resolve/scope_stack.zed`) with
     push/pop roundtrip, frame isolation, and duplicate-binding rejection proofs.
  3. S7 single-write lexical block duplicate-binding checker (`checkExprDup`,
     `checkStmtDup`, `checkStmtsDup`, `checkFnDup`), declarative soundness
     predicate `BlockSingleWriteSound`, and universal positive/negative theorems.
  4. S12 unified static-check gate model (`runWorkspaceStaticChecks`,
     `runUnifiedStaticGate`, `runCheck`, `runEmitObj`, `runBuild`), cross-mode
     static-gate equivalence theorems, `--deny-warnings` monotonicity, end-to-end
     S7 + S12 composition, and pre-S12 legacy bypass refutation.
  5. Concrete executable `decide` positive witnesses and negative counterexamples
     for every S7 and S12 bug class.
-/

namespace ZedVerify.Stage1S7S12DupBindAndEmitGateSound

/-! ## 1. Core Identifiers, Primed Classification, Binding Targets, and AST -/

/-- Interned symbol identifier (mirrors `SymId.raw`). -/
abbrev SymId := Nat

/-- Monotonically allocated lexical binding identifier (mirrors `BindingId.raw`). -/
abbrev BindingId := Nat

/-- Surface identifier classification distinguishing plain lexical names (`x`)
    from loop primed next-state names (`x'`, where `primed_base_of "x'" = some "x"`). -/
inductive Ident where
  | plain (sym : SymId)
  | primed (base : SymId)
  deriving DecidableEq, Repr

/-- Mirrors `syntax.ast.gen.primed_base_of`: returns `some base` for `x'`,
    and `none` for plain identifiers `x`. -/
def primedBase : Ident → Option SymId
  | .plain _ => none
  | .primed b => some b

/-- Returns `true` iff the identifier is a primed next-state name `x'`. -/
def isPrimed : Ident → Bool
  | .plain _ => false
  | .primed _ => true

theorem primedBase_plain (s : SymId) : primedBase (.plain s) = none := rfl
theorem primedBase_primed (b : SymId) : primedBase (.primed b) = some b := rfl
theorem isPrimed_iff_primedBase_isSome (id : Ident) :
    isPrimed id = (primedBase id).isSome := by
  cases id <;> rfl

/-- Left-hand-side binding target in a `#bind` statement or `match` arm pattern.
    Mirrors `BindTarget = #name(SymId) | #wild` paired with per-target
    `DotBindMeta` exposure (`exposed = true` for `.x`, `false` for `x`).
    Note: `parse_stmt_lhs.zed` already rejects `._` at parse time, so `.wild`
    never carries dot exposure. -/
inductive BindTarget where
  | wild
  | name (id : Ident) (exposed : Bool)
  deriving DecidableEq, Repr

/-- Convenience constructor for a plain binding target `x`. -/
def BindTarget.plain (s : SymId) : BindTarget := .name (.plain s) false

/-- Convenience constructor for a dot-exposed binding target `.x`. -/
def BindTarget.dot (s : SymId) : BindTarget := .name (.plain s) true

/-- Convenience constructor for a primed next-state target `x'`. -/
def BindTarget.primed (b : SymId) : BindTarget := .name (.primed b) false

/-- Loop `initial` statement target.
    Mirrors `syntax.ast.gen_keys.InitTarget = #typed | #names | #frameBoundary | #indexed`
    paired with dot-exposure metadata from `ParsedInitLhs`. -/
inductive InitTarget where
  | typed (sym : SymId) (exposed : Bool)
  | names (syms : List (SymId × Bool))
  | frameBoundary
  | indexed
  deriving DecidableEq, Repr

/-- Extracts the ordered list of plain `SymId`s introduced by a single `BindTarget`
    into the current lexical block (`_` and primed `x'` introduce none). -/
def BindTarget.boundPlainNames : BindTarget → List SymId
  | .wild => []
  | .name (.plain s) _ => [s]
  | .name (.primed _) _ => []

/-- Extracts all plain `SymId`s introduced by a target list `(a, .b, _, x')`. -/
def bindTargetsPlainNames : List BindTarget → List SymId
  | [] => []
  | t :: ts => t.boundPlainNames ++ bindTargetsPlainNames ts

/-- Extracts all plain `SymId`s introduced by a loop `InitTarget`. -/
def InitTarget.boundPlainNames : InitTarget → List SymId
  | .typed s _ => [s]
  | .names ps => ps.map Prod.fst
  | .frameBoundary => []
  | .indexed => []

/- Structured lexical expression and statement AST covering every lexical
   scope boundary in Zed: nested blocks, `if`/`else` branches, `loop` bodies
   with `initial` and primed `x'` updates, `match` arms, and `lambda` bodies. -/
mutual
  inductive Expr where
    | lit (val : Nat)
    | var (id : Ident)
    | block (stmts : List Stmt) (tail : Option Expr)
    | ifExpr (cond : Expr) (thenBr : Expr) (elseBr : Option Expr)
    | loopExpr (stepVar : Option SymId) (stmts : List Stmt)
    | matchExpr (scrut : Expr) (arms : List (List BindTarget × Expr))
    | lambda (params : List SymId) (body : Expr)

  inductive Stmt where
    | bind (targets : List BindTarget) (rhs : Expr)
    | initial (target : InitTarget) (rhs : Expr)
    | expr (e : Expr)
    | ret (e : Expr)
end

/-- Top-level function declaration with parameter names and body expression. -/
structure FnDecl where
  name : SymId
  params : List SymId
  body : Expr

/-- Pairwise-distinct list predicate (`NoDups xs`) with zero external dependencies. -/
inductive NoDups : List SymId → Prop where
  | nil : NoDups []
  | cons {x : SymId} {xs : List SymId} (hNotMem : x ∉ xs) (hRest : NoDups xs) :
      NoDups (x :: xs)

theorem noDups_append {xs ys : List SymId}
    (hx : NoDups xs) (hy : NoDups ys) (hdisj : ∀ a, a ∈ xs → a ∉ ys) :
    NoDups (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | @cons x xs' hNotMem _ ih =>
    apply NoDups.cons
    · intro hMem
      cases List.mem_append.mp hMem with
      | inl hInXs => exact hNotMem hInXs
      | inr hInYs => exact hdisj x (List.Mem.head xs') hInYs
    · apply ih
      intro a ha
      exact hdisj a (List.Mem.tail x ha)

theorem noDups_tail {x : SymId} {xs : List SymId} (h : NoDups (x :: xs)) : NoDups xs := by
  cases h with
  | cons _ hRest => exact hRest

theorem noDups_head_not_mem {x : SymId} {xs : List SymId} (h : NoDups (x :: xs)) : x ∉ xs := by
  cases h with
  | cons hNotMem _ => exact hNotMem

/-! ## 2. `ScopeStack` Undo-Trail Model (Mirroring `resolve/scope_stack.zed`) -/

/-- Single active binding entry stored in a symbol's per-name scope stack.
    Mirrors `resolve.scope_stack.ScopeBindingEntry`. -/
structure ScopeBindingEntry where
  depth : Nat
  id : BindingId
  deriving DecidableEq, Repr

/-- Association-list map from `SymId` to its per-symbol binding stack. -/
abbrev ScopeBindings := List (SymId × List ScopeBindingEntry)

/-- Looks up the per-symbol binding stack for `sym` (empty list if absent). -/
def getSymStack (m : ScopeBindings) (sym : SymId) : List ScopeBindingEntry :=
  match m with
  | [] => []
  | (k, v) :: rest => if k == sym then v else getSymStack rest sym

/-- Updates the per-symbol binding stack for `sym`. -/
def setSymStack (m : ScopeBindings) (sym : SymId) (stk : List ScopeBindingEntry) : ScopeBindings :=
  (sym, stk) :: m

theorem getSymStack_set_eq (m : ScopeBindings) (sym : SymId) (stk : List ScopeBindingEntry) :
    getSymStack (setSymStack m sym stk) sym = stk := by
  simp [setSymStack, getSymStack]

theorem getSymStack_set_ne (m : ScopeBindings) (s1 s2 : SymId) (stk : List ScopeBindingEntry)
    (hne : s1 ≠ s2) :
    getSymStack (setSymStack m s1 stk) s2 = getSymStack m s2 := by
  have hbeq : (s1 == s2) = false := beq_false_of_ne hne
  simp [setSymStack, getSymStack, hbeq]

/-- Backwards-compatible `O(1)`-lookup lexical scope stack with append-only undo
    trail. Mirrors `zed/selfhost/resolve/scope_stack.zed::ScopeStack`.
    Here `trail` and `scopeMarks` are stored head-is-top (stack order) so pop
    operations are direct structural pattern matches. -/
structure ScopeStack where
  bindings : ScopeBindings
  trail : List SymId
  scopeMarks : List Nat
  nextId : BindingId
  deriving DecidableEq, Repr

/-- Error returned by `scopeStackDefine` when `sym` is already bound at the
    current lexical depth (`#errDuplicateBinding(sym)` -> `E_RES_DUPLICATE`). -/
inductive ScopeErr where
  | errDuplicateBinding (sym : SymId)
  deriving DecidableEq, Repr

/-- Creates a `ScopeStack` with one root scope frame (`depth = 1`).
    Mirrors `scope_stack_new`. -/
def scopeStackNew : ScopeStack :=
  { bindings := [], trail := [], scopeMarks := [0], nextId := 0 }

/-- Current lexical nesting depth (`>= 1` for well-formed stacks).
    Mirrors `scope_stack_depth`. -/
def scopeStackDepth (st : ScopeStack) : Nat :=
  st.scopeMarks.length

/-- Enters a nested lexical scope by recording the current trail length.
    Mirrors `scope_stack_push_scope`. -/
def scopeStackPush (st : ScopeStack) : ScopeStack :=
  { st with scopeMarks := st.trail.length :: st.scopeMarks }

/-- Unwinds `n` trail entries from `(trail, bindings)` during `scopeStackPop`. -/
def unwindTrail : Nat → List SymId → ScopeBindings → (List SymId × ScopeBindings)
  | 0, tr, bm => (tr, bm)
  | _ + 1, [], bm => ([], bm)
  | n + 1, sym :: trRest, bm =>
    let stk := getSymStack bm sym
    let bm' := match stk with
      | [] => bm
      | _ :: stkRest => setSymStack bm sym stkRest
    unwindTrail n trRest bm'

/-- Exits the innermost lexical scope while preserving the root frame.
    Mirrors `scope_stack_pop_scope`. -/
def scopeStackPop (st : ScopeStack) : ScopeStack :=
  match st.scopeMarks with
  | [] => st
  | [_] => st
  | mark :: restMarks =>
    let steps := st.trail.length - mark
    let (tr', bm') := unwindTrail steps st.trail st.bindings
    { st with bindings := bm', trail := tr', scopeMarks := restMarks }

/-- Binds `sym` in the current innermost scope.
    Mirrors `scope_stack_define`: returns `Except.error (.errDuplicateBinding sym)`
    without mutating `st` if `sym` is already bound at `scopeStackDepth st`. -/
def scopeStackDefine (st : ScopeStack) (sym : SymId) : Except ScopeErr (ScopeStack × BindingId) :=
  let depth := scopeStackDepth st
  let curStk := getSymStack st.bindings sym
  let dup := match curStk with
    | top :: _ => top.depth == depth
    | [] => false
  if dup then
    .error (.errDuplicateBinding sym)
  else
    let id := st.nextId
    let entry : ScopeBindingEntry := { depth := depth, id := id }
    let nextSt : ScopeStack :=
      { bindings := setSymStack st.bindings sym (entry :: curStk)
        trail := sym :: st.trail
        scopeMarks := st.scopeMarks
        nextId := st.nextId + 1 }
    .ok (nextSt, id)

/-- Resolves `sym` from innermost to outermost scope.
    Mirrors `scope_stack_lookup`. -/
def scopeStackLookup (st : ScopeStack) (sym : SymId) : Option BindingId :=
  match getSymStack st.bindings sym with
  | top :: _ => some top.id
  | [] => none

/-- Defines a sequence of symbols in the current scope of `st`. -/
def scopeStackDefineList (st : ScopeStack) : List SymId → Except ScopeErr ScopeStack
  | [] => .ok st
  | s :: ss =>
    match scopeStackDefine st s with
    | .error e => .error e
    | .ok (st', _) => scopeStackDefineList st' ss

/-- Theorem: `scopeStackDefine` rejects with `errDuplicateBinding sym` whenever
    the top binding for `sym` is at the current lexical depth. -/
theorem scopeStackDefine_rejects_same_depth (st : ScopeStack) (sym : SymId)
    (top : ScopeBindingEntry) (rest : List ScopeBindingEntry)
    (hStk : getSymStack st.bindings sym = top :: rest)
    (hDepth : top.depth = scopeStackDepth st) :
    scopeStackDefine st sym = .error (.errDuplicateBinding sym) := by
  simp [scopeStackDefine, hStk, hDepth]

/-- Theorem: `scopeStackDefine` succeeds and shadows an outer binding whenever
    the top binding for `sym` has strictly smaller depth (`top.depth < scopeStackDepth st`). -/
theorem scopeStackDefine_allows_outer_shadow (st : ScopeStack) (sym : SymId)
    (top : ScopeBindingEntry) (rest : List ScopeBindingEntry)
    (hStk : getSymStack st.bindings sym = top :: rest)
    (hOuter : top.depth < scopeStackDepth st) :
    ∃ st' id, scopeStackDefine st sym = .ok (st', id) ∧
      scopeStackLookup st' sym = some id ∧
      id = st.nextId := by
  have hNe : top.depth ≠ scopeStackDepth st := Nat.ne_of_lt hOuter
  have hBeq : (top.depth == scopeStackDepth st) = false := beq_false_of_ne hNe
  let entry : ScopeBindingEntry := { depth := scopeStackDepth st, id := st.nextId }
  let nextSt : ScopeStack :=
    { bindings := setSymStack st.bindings sym (entry :: top :: rest)
      trail := sym :: st.trail
      scopeMarks := st.scopeMarks
      nextId := st.nextId + 1 }
  refine ⟨nextSt, st.nextId, ?_, ?_, rfl⟩
  · simp [scopeStackDefine, hStk, hBeq, nextSt, entry]
  · simp [scopeStackLookup, nextSt, entry, getSymStack_set_eq]

/-- Theorem: Pushing a nested scope increases `scopeStackDepth` by 1. -/
theorem scopeStackPush_depth (st : ScopeStack) :
    scopeStackDepth (scopeStackPush st) = scopeStackDepth st + 1 := by
  simp [scopeStackDepth, scopeStackPush]

/-- Theorem: Pushing a scope, defining a single shadowing binding `sym` inside
    the inner scope, and popping the scope restores the exact outer `lookup`
    for EVERY symbol `q` (both `q = sym` and `q ≠ sym`) and restores depth! -/
theorem scopeStack_push_define_pop_restores_lookup
    (st : ScopeStack) (sym : SymId)
    (hNonEmpty : st.scopeMarks ≠ [])
    (hNotAtInner : ∀ top rest, getSymStack st.bindings sym = top :: rest →
      top.depth ≠ scopeStackDepth st + 1) :
    ∃ st1 id,
      scopeStackDefine (scopeStackPush st) sym = .ok (st1, id) ∧
      scopeStackDepth (scopeStackPop st1) = scopeStackDepth st ∧
      (∀ q : SymId, scopeStackLookup (scopeStackPop st1) q = scopeStackLookup st q) := by
  cases hMarks : st.scopeMarks with
  | nil => exact absurd hMarks hNonEmpty
  | cons m ms =>
    have hDepthEq : scopeStackDepth st + 1 = ms.length + 2 := by
      simp [scopeStackDepth, hMarks]
    have hDupFalse : (match getSymStack st.bindings sym with
        | top :: _ => top.depth == ms.length + 2
        | [] => false) = false := by
      cases hStk : getSymStack st.bindings sym with
      | nil => rfl
      | cons top rest =>
        have hNe := hNotAtInner top rest hStk
        rw [hDepthEq] at hNe
        exact beq_false_of_ne hNe
    let st1 : ScopeStack :=
      { bindings := setSymStack st.bindings sym
          ({ depth := ms.length + 2, id := st.nextId } :: getSymStack st.bindings sym)
        trail := sym :: st.trail
        scopeMarks := st.trail.length :: m :: ms
        nextId := st.nextId + 1 }
    have hDef : scopeStackDefine (scopeStackPush st) sym = .ok (st1, st.nextId) := by
      simp [scopeStackDefine, scopeStackPush, scopeStackDepth, hMarks, hDupFalse, st1]
    refine ⟨st1, st.nextId, hDef, ?_, ?_⟩
    · simp [scopeStackPop, scopeStackDepth, hMarks, unwindTrail, getSymStack_set_eq, st1]
    · intro q
      by_cases hq : sym = q
      · subst hq
        simp [scopeStackPop, scopeStackLookup, unwindTrail, getSymStack_set_eq, st1]
      · simp [scopeStackPop, scopeStackLookup, unwindTrail, getSymStack_set_eq,
              getSymStack_set_ne _ _ _ _ hq, st1]

/-- Theorem: Defining the same symbol twice consecutively in the same scope
    always fails with `errDuplicateBinding sym`. -/
theorem scopeStackDefine_twice_same_scope_fails (st : ScopeStack) (sym : SymId)
    (st1 : ScopeStack) (id1 : BindingId)
    (h1 : scopeStackDefine st sym = .ok (st1, id1)) :
    scopeStackDefine st1 sym = .error (.errDuplicateBinding sym) := by
  unfold scopeStackDefine at h1
  dsimp only at h1
  cases hDup : (match getSymStack st.bindings sym with
      | top :: _ => top.depth == scopeStackDepth st
      | [] => false) with
  | true =>
    rw [hDup] at h1
    simp at h1
  | false =>
    rw [hDup] at h1
    simp at h1
    rcases h1 with ⟨rfl, _⟩
    simp [scopeStackDefine, scopeStackDepth, getSymStack_set_eq]

/-! ## 3. S7 Single-Write Lexical Block Duplicate-Binding Checker -/

/-- Diagnostic errors emitted by the S7 lexical-block duplicate-binding and
    loop next-state checker. -/
inductive DupErr where
  | eResDuplicate (sym : SymId)
  | eDuplicateNextStateAssign (base : SymId)
  | ePrimedOutsideLoop (base : SymId)
  | ePrimedStepVar (base : SymId)
  | eUnknownLoopState (base : SymId)
  | eDuplicateParam (sym : SymId)
  deriving DecidableEq, Repr

/-- Per-lexical-block checking state.
    - `scopeBound`: plain `SymId`s bound in the CURRENT lexical block only
      (reset to `[]` whenever entering a nested block, branch, loop, match arm,
      or lambda — enabling inner-block shadowing while forbidding same-block
      duplicate writes across plain `x`, dot-exposed `.x`, destructured `(a, b)`,
      and loop `initial`).
    - `inLoop`: whether we are inside a `loop` body (for primed `x'` updates).
    - `stepVar`: optional immutable loop induction variable `i` in `loop i { ... }`.
    - `loopVars`: loop state variables declared via `initial` in the enclosing loop.
    - `primedWritten`: loop state variables already updated via `x' = ...` in the
      current iteration (enforcing `E_DUPLICATE_NEXT_STATE_ASSIGN` separately from
      `E_RES_DUPLICATE`). -/
structure BlockState where
  scopeBound : List SymId
  inLoop : Bool
  stepVar : Option SymId
  loopVars : List SymId
  primedWritten : List SymId
  deriving DecidableEq, Repr

/-- Fresh root block state outside any loop. -/
def BlockState.empty : BlockState :=
  { scopeBound := []
    inLoop := false
    stepVar := none
    loopVars := []
    primedWritten := [] }

/-- Enters a fresh inner lexical block while preserving enclosing loop context
    (so primed `x' = ...` inside an `if` branch of a `loop` still sees `loopVars`
    and `primedWritten`, while plain/dot bindings in the inner block may freely
    shadow outer names). -/
def BlockState.enterInnerBlock (st : BlockState) : BlockState :=
  { st with scopeBound := [] }

/-- Enters a fresh `loop` lexical scope with optional immutable step variable `sv`. -/
def BlockState.enterLoop (sv : Option SymId) : BlockState :=
  { scopeBound := match sv with | some s => [s] | none => []
    inLoop := true
    stepVar := sv
    loopVars := []
    primedWritten := [] }

/-- Enters a fresh `lambda` lexical scope (detached from any enclosing loop). -/
def BlockState.enterLambda (params : List SymId) : BlockState :=
  { scopeBound := params
    inLoop := false
    stepVar := none
    loopVars := []
    primedWritten := [] }

/-- Checks that a parameter list (function or lambda) has no duplicate names,
    emitting `eDuplicateParam` on collision. -/
def checkParamsNoDup (seen : List SymId) : List SymId → Except DupErr (List SymId)
  | [] => .ok seen
  | p :: ps =>
    if p ∈ seen then
      .error (.eDuplicateParam p)
    else
      checkParamsNoDup (p :: seen) ps

/-- Records one primed next-state update `base' = rhs`.
    Mirrors `stage1_driver/lower_util.zed::assign_primed_var`:
    never emits `eResDuplicate` against `scopeBound` (so `initial x = 0; x' = 1;`
    is valid), while enforcing `inLoop`, non-step-var, single-mutation-per-iteration
    (`eDuplicateNextStateAssign`), and declared `loopVars`. -/
def assignPrimed (st : BlockState) (base : SymId) : Except DupErr BlockState :=
  if !st.inLoop then
    .error (.ePrimedOutsideLoop base)
  else if st.stepVar == some base then
    .error (.ePrimedStepVar base)
  else if base ∈ st.primedWritten then
    .error (.eDuplicateNextStateAssign base)
  else if base ∉ st.loopVars then
    .error (.eUnknownLoopState base)
  else
    .ok { st with primedWritten := base :: st.primedWritten }

/-- Binds one single `BindTarget` into `st`:
    - `.wild` (`_`): no-op (never inserts into `scopeBound`, never duplicates).
    - `.name (.primed base) _`: delegates to `assignPrimed` (never collides with
      plain/initial `base` in `scopeBound` for `E_RES_DUPLICATE`).
    - `.name (.plain s) _exposed`: rejects with `eResDuplicate s` if `s ∈ st.scopeBound`
      (regardless of whether plain `x` or dot-exposed `.x`), else inserts `s`. -/
def bindOneTarget (st : BlockState) : BindTarget → Except DupErr BlockState
  | .wild => .ok st
  | .name (.primed base) _ => assignPrimed st base
  | .name (.plain s) _ =>
    if s ∈ st.scopeBound then
      .error (.eResDuplicate s)
    else
      .ok { st with scopeBound := s :: st.scopeBound }

/-- Binds a list of targets `(a, .b, _)` left-to-right into `st`. -/
def bindTargetList (st : BlockState) : List BindTarget → Except DupErr BlockState
  | [] => .ok st
  | t :: ts =>
    match bindOneTarget st t with
    | .error e => .error e
    | .ok st' => bindTargetList st' ts

/-- Binds a single loop `initial` symbol `s` into both `scopeBound` and `loopVars`,
    rejecting with `eResDuplicate s` if `s` is already bound in the current block. -/
def bindOneInitial (st : BlockState) (s : SymId) : Except DupErr BlockState :=
  if s ∈ st.scopeBound then
    .error (.eResDuplicate s)
  else
    .ok { st with scopeBound := s :: st.scopeBound, loopVars := s :: st.loopVars }

/-- Binds a list of `(SymId × Bool)` targets in an `initial (a, .b) = e` statement. -/
def bindInitialList (st : BlockState) : List (SymId × Bool) → Except DupErr BlockState
  | [] => .ok st
  | (s, _) :: rest =>
    match bindOneInitial st s with
    | .error e => .error e
    | .ok st' => bindInitialList st' rest

/-- Binds a loop `InitTarget` into `st`. -/
def bindInitTarget (st : BlockState) : InitTarget → Except DupErr BlockState
  | .typed s _ => bindOneInitial st s
  | .names ps => bindInitialList st ps
  | .frameBoundary => .ok st
  | .indexed => .ok st

/- Mutually recursive S7 duplicate-binding and lexical-scope checker over
   `Expr`, `Stmt`, `List Stmt`, and `match` arms. Total well-founded recursion
   on `sizeOf` (zero `partial`). -/
mutual
  def checkExprDup (st : BlockState) (e : Expr) : Except DupErr Unit :=
    match e with
    | .lit _ => .ok ()
    | .var _ => .ok ()
    | .block stmts tail =>
      match checkStmtsDup st.enterInnerBlock stmts with
      | .error er => .error er
      | .ok stEnd =>
        match tail with
        | none => .ok ()
        | some te => checkExprDup stEnd te
    | .ifExpr cond thenBr elseBr =>
      match checkExprDup st cond with
      | .error er => .error er
      | .ok () =>
        match checkExprDup st.enterInnerBlock thenBr with
        | .error er => .error er
        | .ok () =>
          match elseBr with
          | none => .ok ()
          | some eb => checkExprDup st.enterInnerBlock eb
    | .loopExpr stepVar stmts =>
      match checkStmtsDup (BlockState.enterLoop stepVar) stmts with
      | .error er => .error er
      | .ok _ => .ok ()
    | .matchExpr scrut arms =>
      match checkExprDup st scrut with
      | .error er => .error er
      | .ok () => checkArmsDup st arms
    | .lambda params body =>
      match checkParamsNoDup [] params with
      | .error er => .error er
      | .ok _ => checkExprDup (BlockState.enterLambda params) body
  termination_by sizeOf e

  def checkStmtDup (st : BlockState) (s : Stmt) : Except DupErr BlockState :=
    match s with
    | .bind targets rhs =>
      match checkExprDup st rhs with
      | .error er => .error er
      | .ok () => bindTargetList st targets
    | .initial target rhs =>
      match checkExprDup st rhs with
      | .error er => .error er
      | .ok () => bindInitTarget st target
    | .expr e =>
      match checkExprDup st e with
      | .error er => .error er
      | .ok () => .ok st
    | .ret e =>
      match checkExprDup st e with
      | .error er => .error er
      | .ok () => .ok st
  termination_by sizeOf s

  def checkStmtsDup (st : BlockState) (stmts : List Stmt) : Except DupErr BlockState :=
    match stmts with
    | [] => .ok st
    | s :: ss =>
      match checkStmtDup st s with
      | .error er => .error er
      | .ok st' => checkStmtsDup st' ss
  termination_by sizeOf stmts

  def checkArmsDup (st : BlockState) (arms : List (List BindTarget × Expr)) : Except DupErr Unit :=
    match arms with
    | [] => .ok ()
    | (patTargets, body) :: rest =>
      match bindTargetList st.enterInnerBlock patTargets with
      | .error er => .error er
      | .ok stArm =>
        match checkExprDup stArm body with
        | .error er => .error er
        | .ok () => checkArmsDup st rest
  termination_by sizeOf arms
end

/-- Checks a top-level function declaration for duplicate parameters and S7
    lexical-block duplicate bindings throughout its body. -/
def checkFnDup (fn : FnDecl) : Except DupErr Unit :=
  match checkParamsNoDup [] fn.params with
  | .error e => .error e
  | .ok _ =>
    let st0 : BlockState := { BlockState.empty with scopeBound := fn.params }
    match fn.body with
    | .block stmts tail =>
      match checkStmtsDup st0 stmts with
      | .error e => .error e
      | .ok stEnd =>
        match tail with
        | none => .ok ()
        | some te => checkExprDup stEnd te
    | e => checkExprDup st0 e

/-! ### 3.1 Declarative Single-Write Lexical Block Specification -/

/-- Extracts all plain `SymId`s directly bound by a single statement in the
    current lexical block (plain `x`, dot-exposed `.x`, destructured `(a, b)`,
    loop `initial`; ignores `_`, primed `x'`, and nested sub-blocks). -/
def Stmt.directPlainNames : Stmt → List SymId
  | .bind targets _ => bindTargetsPlainNames targets
  | .initial target _ => target.boundPlainNames
  | .expr _ => []
  | .ret _ => []

/-- Extracts all plain `SymId`s directly bound by a flat statement sequence in
    a single lexical block. -/
def stmtsDirectPlainNames : List Stmt → List SymId
  | [] => []
  | s :: ss => s.directPlainNames ++ stmtsDirectPlainNames ss

/- Declarative single-write lexical block invariant: EVERY lexical block
   anywhere in an `Expr`, `Stmt`, `List Stmt`, or `match` arm list has
   pairwise-distinct direct plain/dot-exposed/destructured/`initial` bound
   names (and every `lambda` has pairwise-distinct parameters). -/
mutual
  inductive ExprSingleWriteSound : Expr → Prop where
    | lit (v : Nat) : ExprSingleWriteSound (.lit v)
    | var (id : Ident) : ExprSingleWriteSound (.var id)
    | block {stmts : List Stmt} {tail : Option Expr}
        (hNoDups : NoDups (stmtsDirectPlainNames stmts))
        (hStmts : StmtsSingleWriteSound stmts)
        (hTail : ∀ te, tail = some te → ExprSingleWriteSound te) :
        ExprSingleWriteSound (.block stmts tail)
    | ifExpr {c t : Expr} {eb : Option Expr}
        (hc : ExprSingleWriteSound c)
        (ht : ExprSingleWriteSound t)
        (he : ∀ e, eb = some e → ExprSingleWriteSound e) :
        ExprSingleWriteSound (.ifExpr c t eb)
    | loopExpr {sv : Option SymId} {stmts : List Stmt}
        (hNoDups : NoDups ((match sv with | some s => [s] | none => []) ++ stmtsDirectPlainNames stmts))
        (hStmts : StmtsSingleWriteSound stmts) :
        ExprSingleWriteSound (.loopExpr sv stmts)
    | matchExpr {scrut : Expr} {arms : List (List BindTarget × Expr)}
        (hScrut : ExprSingleWriteSound scrut)
        (hArms : ArmsSingleWriteSound arms) :
        ExprSingleWriteSound (.matchExpr scrut arms)
    | lambda {params : List SymId} {body : Expr}
        (hParams : NoDups params)
        (hBody : ExprSingleWriteSound body) :
        ExprSingleWriteSound (.lambda params body)

  inductive StmtSingleWriteSound : Stmt → Prop where
    | bind {targets : List BindTarget} {rhs : Expr}
        (hTargets : NoDups (bindTargetsPlainNames targets))
        (hRhs : ExprSingleWriteSound rhs) :
        StmtSingleWriteSound (.bind targets rhs)
    | initial {target : InitTarget} {rhs : Expr}
        (hTarget : NoDups target.boundPlainNames)
        (hRhs : ExprSingleWriteSound rhs) :
        StmtSingleWriteSound (.initial target rhs)
    | expr {e : Expr} (he : ExprSingleWriteSound e) :
        StmtSingleWriteSound (.expr e)
    | ret {e : Expr} (he : ExprSingleWriteSound e) :
        StmtSingleWriteSound (.ret e)

  inductive StmtsSingleWriteSound : List Stmt → Prop where
    | nil : StmtsSingleWriteSound []
    | cons {s : Stmt} {ss : List Stmt}
        (hs : StmtSingleWriteSound s) (hss : StmtsSingleWriteSound ss) :
        StmtsSingleWriteSound (s :: ss)

  inductive ArmsSingleWriteSound : List (List BindTarget × Expr) → Prop where
    | nil : ArmsSingleWriteSound []
    | cons {pat : List BindTarget} {body : Expr} {rest : List (List BindTarget × Expr)}
        (hPat : NoDups (bindTargetsPlainNames pat))
        (hBody : ExprSingleWriteSound body)
        (hRest : ArmsSingleWriteSound rest) :
        ArmsSingleWriteSound ((pat, body) :: rest)
end

/-- Top-level function single-write soundness predicate. -/
def FnSingleWriteSound (fn : FnDecl) : Prop :=
  NoDups fn.params ∧
  match fn.body with
  | .block stmts tail =>
    NoDups (fn.params ++ stmtsDirectPlainNames stmts) ∧
    StmtsSingleWriteSound stmts ∧
    (∀ te, tail = some te → ExprSingleWriteSound te)
  | e => ExprSingleWriteSound e

/-! ### 3.2 Core S7 Soundness Lemmas and Universal Theorems -/

/-- Helper: checking `checkParamsNoDup` guarantees `NoDups` of the parameter list
    and disjointness from `seen`. -/
theorem checkParamsNoDup_sound (seen ps res : List SymId)
    (hSeen : NoDups seen)
    (hOk : checkParamsNoDup seen ps = .ok res) :
    NoDups ps ∧ (∀ x, x ∈ ps → x ∉ seen) := by
  induction ps generalizing seen with
  | nil =>
    exact ⟨NoDups.nil, fun _ h => nomatch h⟩
  | cons p ps' ih =>
    unfold checkParamsNoDup at hOk
    split at hOk
    · cases hOk
    · rename_i hNotInSeen
      have hSeen' : NoDups (p :: seen) := NoDups.cons hNotInSeen hSeen
      have ⟨hPs', hDisj'⟩ := ih (p :: seen) hSeen' hOk
      constructor
      · apply NoDups.cons
        · intro hInPs'
          exact hDisj' p hInPs' (List.Mem.head seen)
        · exact hPs'
      · intro x hx
        cases hx with
        | head => exact hNotInSeen
        | tail _ hInPs' =>
          intro hInSeen
          exact hDisj' x hInPs' (List.Mem.tail p hInSeen)

/-- Wildcard `_` never modifies `scopeBound` and never fails. -/
theorem bindOneTarget_wild (st : BlockState) :
    bindOneTarget st .wild = .ok st := rfl

/-- Primed `x'` never emits `eResDuplicate` (even when `x ∈ st.scopeBound`),
    and whenever it succeeds it preserves `scopeBound` verbatim. -/
theorem bindOneTarget_primed_preserves_scopeBound (st st' : BlockState) (b : SymId) (exp : Bool)
    (hOk : bindOneTarget st (.name (.primed b) exp) = .ok st') :
    st'.scopeBound = st.scopeBound := by
  simp only [bindOneTarget, assignPrimed] at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · cases hOk; rfl

/-- Plain `x` (`exposed = false`) and dot-exposed `.x` (`exposed = true`) have
    identical `bindOneTarget` behavior. -/
theorem bindOneTarget_exposure_invariant (st : BlockState) (s : SymId) :
    bindOneTarget st (.plain s) = bindOneTarget st (.dot s) := rfl

/-- Any duplicate plain or dot-exposed binding of `s ∈ st.scopeBound` is
    immediately rejected with `eResDuplicate s`. -/
theorem bindOneTarget_rejects_mem (st : BlockState) (s : SymId) (exp : Bool)
    (hMem : s ∈ st.scopeBound) :
    bindOneTarget st (.name (.plain s) exp) = .error (.eResDuplicate s) := by
  simp [bindOneTarget, hMem]

/-- Exact characterization of `bindOneTarget` on `scopeBound` and `NoDups`. -/
theorem bindOneTarget_sound (st st' : BlockState) (t : BindTarget)
    (hSeen : NoDups st.scopeBound)
    (hOk : bindOneTarget st t = .ok st') :
    NoDups st'.scopeBound ∧
    NoDups t.boundPlainNames ∧
    (∀ x, x ∈ t.boundPlainNames → x ∉ st.scopeBound) ∧
    (∀ x, x ∈ st'.scopeBound ↔ x ∈ t.boundPlainNames ∨ x ∈ st.scopeBound) := by
  cases t with
  | wild =>
    cases hOk
    refine ⟨hSeen, NoDups.nil, (fun _ h => nomatch h), ?_⟩
    intro x; simp [BindTarget.boundPlainNames]
  | name id exp =>
    cases id with
    | primed b =>
      have hEq := bindOneTarget_primed_preserves_scopeBound st st' b exp hOk
      rw [hEq]
      refine ⟨hSeen, NoDups.nil, (fun _ h => nomatch h), ?_⟩
      intro x; simp [BindTarget.boundPlainNames]
    | plain s =>
      simp only [bindOneTarget] at hOk
      split at hOk
      · cases hOk
      · rename_i hNotMem
        cases hOk
        refine ⟨NoDups.cons hNotMem hSeen,
                NoDups.cons (fun h => nomatch h) NoDups.nil, ?_, ?_⟩
        · intro x hx
          cases hx with
          | head => exact hNotMem
          | tail _ h => exact nomatch h
        · intro x
          simp [BindTarget.boundPlainNames]

/-- Full soundness of `bindTargetList`: if `bindTargetList st targets = .ok st'`,
    then `st'.scopeBound` remains duplicate-free, all newly bound plain names are
    pairwise distinct and disjoint from `st.scopeBound`, and `st'.scopeBound`
    contains exactly `bindTargetsPlainNames targets ∪ st.scopeBound`. -/
theorem bindTargetList_sound (st st' : BlockState) (targets : List BindTarget)
    (hSeen : NoDups st.scopeBound)
    (hOk : bindTargetList st targets = .ok st') :
    NoDups st'.scopeBound ∧
    NoDups (bindTargetsPlainNames targets) ∧
    (∀ x, x ∈ bindTargetsPlainNames targets → x ∉ st.scopeBound) ∧
    (∀ x, x ∈ st'.scopeBound ↔ x ∈ bindTargetsPlainNames targets ∨ x ∈ st.scopeBound) := by
  induction targets generalizing st with
  | nil =>
    cases hOk
    refine ⟨hSeen, NoDups.nil, (fun _ h => nomatch h), ?_⟩
    intro x; simp [bindTargetsPlainNames]
  | cons t ts ih =>
    simp only [bindTargetList] at hOk
    cases h1 : bindOneTarget st t with
    | error e => rw [h1] at hOk; cases hOk
    | ok st1 =>
      rw [h1] at hOk
      have ⟨hSeen1, hNoDupsT, hDisjT, hMem1⟩ := bindOneTarget_sound st st1 t hSeen h1
      have ⟨hSeen', hNoDupsTs, hDisjTs, hMem'⟩ := ih st1 hSeen1 hOk
      refine ⟨hSeen', ?_, ?_, ?_⟩
      · apply noDups_append hNoDupsT hNoDupsTs
        intro a ha haTs
        exact hDisjTs a haTs ((hMem1 a).mpr (Or.inl ha))
      · intro x hx
        cases List.mem_append.mp hx with
        | inl hxT => exact hDisjT x hxT
        | inr hxTs =>
          intro hInSt
          exact hDisjTs x hxTs ((hMem1 x).mpr (Or.inr hInSt))
      · intro x
        rw [hMem' x, bindTargetsPlainNames, List.mem_append]
        constructor
        · intro h
          cases h with
          | inl hTs => exact Or.inl (Or.inr hTs)
          | inr hSt1 =>
            cases (hMem1 x).mp hSt1 with
            | inl hT => exact Or.inl (Or.inl hT)
            | inr hSt => exact Or.inr hSt
        · intro h
          cases h with
          | inl hEither =>
            cases hEither with
            | inl hT => exact Or.inr ((hMem1 x).mpr (Or.inl hT))
            | inr hTs => exact Or.inl hTs
          | inr hSt => exact Or.inr ((hMem1 x).mpr (Or.inr hSt))

/-- Soundness of `bindInitialList` for loop `initial (a, .b) = e`. -/
theorem bindInitialList_sound (st st' : BlockState) (ps : List (SymId × Bool))
    (hSeen : NoDups st.scopeBound)
    (hOk : bindInitialList st ps = .ok st') :
    NoDups st'.scopeBound ∧
    NoDups (ps.map Prod.fst) ∧
    (∀ x, x ∈ ps.map Prod.fst → x ∉ st.scopeBound) ∧
    (∀ x, x ∈ st'.scopeBound ↔ x ∈ ps.map Prod.fst ∨ x ∈ st.scopeBound) := by
  induction ps generalizing st with
  | nil =>
    cases hOk
    refine ⟨hSeen, NoDups.nil, (fun _ h => nomatch h), ?_⟩
    intro x; simp
  | cons p rest ih =>
    rcases p with ⟨s, exp⟩
    simp only [bindInitialList] at hOk
    cases h1 : bindOneInitial st s with
    | error e => rw [h1] at hOk; cases hOk
    | ok st1 =>
      rw [h1] at hOk
      simp only [bindOneInitial] at h1
      split at h1
      · cases h1
      · rename_i hNotMem
        cases h1
        have hSeen1 : NoDups (s :: st.scopeBound) := NoDups.cons hNotMem hSeen
        have ⟨hSeen', hNoDupsRest, hDisjRest, hMem'⟩ :=
          ih { st with scopeBound := s :: st.scopeBound, loopVars := s :: st.loopVars } hSeen1 hOk
        refine ⟨hSeen', ?_, ?_, ?_⟩
        · apply NoDups.cons
          · intro hInRest
            exact hDisjRest s hInRest (List.Mem.head st.scopeBound)
          · exact hNoDupsRest
        · intro x hx
          cases hx with
          | head => exact hNotMem
          | tail _ hInRest =>
            intro hInSt
            exact hDisjRest x hInRest (List.Mem.tail s hInSt)
        · intro x
          rw [hMem' x]
          simp only [List.map_cons, List.mem_cons]
          constructor
          · intro h
            cases h with
            | inl hR => exact Or.inl (Or.inr hR)
            | inr hS1 =>
              cases hS1 with
              | inl hEq => exact Or.inl (Or.inl hEq)
              | inr hSt => exact Or.inr hSt
          · intro h
            cases h with
            | inl hEither =>
              cases hEither with
              | inl hEq => exact Or.inr (Or.inl hEq)
              | inr hR => exact Or.inl hR
            | inr hSt => exact Or.inr (Or.inr hSt)

/-- Full soundness of `bindInitTarget` for every `InitTarget` constructor. -/
theorem bindInitTarget_sound (st st' : BlockState) (target : InitTarget)
    (hSeen : NoDups st.scopeBound)
    (hOk : bindInitTarget st target = .ok st') :
    NoDups st'.scopeBound ∧
    NoDups target.boundPlainNames ∧
    (∀ x, x ∈ target.boundPlainNames → x ∉ st.scopeBound) ∧
    (∀ x, x ∈ st'.scopeBound ↔ x ∈ target.boundPlainNames ∨ x ∈ st.scopeBound) := by
  cases target with
  | typed s exp =>
    simp only [bindInitTarget, bindOneInitial] at hOk
    split at hOk
    · cases hOk
    · rename_i hNotMem
      cases hOk
      refine ⟨NoDups.cons hNotMem hSeen,
              NoDups.cons (fun h => nomatch h) NoDups.nil, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact hNotMem
        | tail _ h => exact nomatch h
      · intro x
        simp [InitTarget.boundPlainNames]
  | names ps =>
    exact bindInitialList_sound st st' ps hSeen hOk
  | frameBoundary =>
    cases hOk
    refine ⟨hSeen, NoDups.nil, (fun _ h => nomatch h), ?_⟩
    intro x; simp [InitTarget.boundPlainNames]
  | indexed =>
    cases hOk
    refine ⟨hSeen, NoDups.nil, (fun _ h => nomatch h), ?_⟩
    intro x; simp [InitTarget.boundPlainNames]

/- Master mutual-induction soundness theorem for S7:
   Whenever `checkExprDup` / `checkStmtDup` / `checkStmtsDup` / `checkArmsDup`
   succeeds from any duplicate-free `BlockState`, the entire AST satisfies the
   declarative `SingleWriteSound` invariant at every lexical scope boundary! -/
mutual
  theorem checkExprDup_sound (st : BlockState) (e : Expr)
      (hSeen : NoDups st.scopeBound)
      (hOk : checkExprDup st e = .ok ()) :
      ExprSingleWriteSound e := by
    cases e with
    | lit v => exact ExprSingleWriteSound.lit v
    | var id => exact ExprSingleWriteSound.var id
    | block stmts tail =>
      unfold checkExprDup at hOk
      cases hSt : checkStmtsDup st.enterInnerBlock stmts with
      | error er => rw [hSt] at hOk; cases hOk
      | ok stEnd =>
        rw [hSt] at hOk
        have ⟨hSeenEnd, hNoDupsStmts, _, _, hSoundStmts⟩ :=
          checkStmtsDup_sound st.enterInnerBlock stEnd stmts NoDups.nil hSt
        apply ExprSingleWriteSound.block hNoDupsStmts hSoundStmts
        intro te hTail
        rw [hTail] at hOk
        exact checkExprDup_sound stEnd te hSeenEnd hOk
    | ifExpr cond thenBr elseBr =>
      unfold checkExprDup at hOk
      cases hc : checkExprDup st cond with
      | error er => rw [hc] at hOk; cases hOk
      | ok u =>
        rw [hc] at hOk
        cases ht : checkExprDup st.enterInnerBlock thenBr with
        | error er => rw [ht] at hOk; cases hOk
        | ok u2 =>
          rw [ht] at hOk
          apply ExprSingleWriteSound.ifExpr
            (checkExprDup_sound st cond hSeen hc)
            (checkExprDup_sound st.enterInnerBlock thenBr NoDups.nil ht)
          intro eb hElse
          rw [hElse] at hOk
          exact checkExprDup_sound st.enterInnerBlock eb NoDups.nil hOk
    | loopExpr stepVar stmts =>
      unfold checkExprDup at hOk
      cases hSt : checkStmtsDup (BlockState.enterLoop stepVar) stmts with
      | error er => rw [hSt] at hOk; cases hOk
      | ok stEnd =>
        have hLoopInitNoDups : NoDups (BlockState.enterLoop stepVar).scopeBound := by
          cases stepVar with
          | none => exact NoDups.nil
          | some s => exact NoDups.cons (fun h => nomatch h) NoDups.nil
        have ⟨_, hNoDupsStmts, hDisj, _, hSoundStmts⟩ :=
          checkStmtsDup_sound (BlockState.enterLoop stepVar) stEnd stmts hLoopInitNoDups hSt
        apply ExprSingleWriteSound.loopExpr _ hSoundStmts
        apply noDups_append hLoopInitNoDups hNoDupsStmts
        intro a ha haStmts
        exact hDisj a haStmts ha
    | matchExpr scrut arms =>
      unfold checkExprDup at hOk
      cases hs : checkExprDup st scrut with
      | error er => rw [hs] at hOk; cases hOk
      | ok u =>
        rw [hs] at hOk
        exact ExprSingleWriteSound.matchExpr
          (checkExprDup_sound st scrut hSeen hs)
          (checkArmsDup_sound st arms hOk)
    | lambda params body =>
      unfold checkExprDup at hOk
      cases hp : checkParamsNoDup [] params with
      | error er => rw [hp] at hOk; cases hOk
      | ok res =>
        rw [hp] at hOk
        have ⟨hParamsNoDups, _⟩ := checkParamsNoDup_sound [] params res NoDups.nil hp
        exact ExprSingleWriteSound.lambda hParamsNoDups
          (checkExprDup_sound (BlockState.enterLambda params) body hParamsNoDups hOk)
  termination_by sizeOf e

  theorem checkStmtDup_sound (st st' : BlockState) (s : Stmt)
      (hSeen : NoDups st.scopeBound)
      (hOk : checkStmtDup st s = .ok st') :
      NoDups st'.scopeBound ∧
      NoDups s.directPlainNames ∧
      (∀ x, x ∈ s.directPlainNames → x ∉ st.scopeBound) ∧
      (∀ x, x ∈ st'.scopeBound ↔ x ∈ s.directPlainNames ∨ x ∈ st.scopeBound) ∧
      StmtSingleWriteSound s := by
    cases s with
    | bind targets rhs =>
      unfold checkStmtDup at hOk
      cases hr : checkExprDup st rhs with
      | error er => rw [hr] at hOk; cases hOk
      | ok u =>
        rw [hr] at hOk
        have hRhs := checkExprDup_sound st rhs hSeen hr
        have ⟨hSeen', hNoDupsT, hDisjT, hMem'⟩ := bindTargetList_sound st st' targets hSeen hOk
        exact ⟨hSeen', hNoDupsT, hDisjT, hMem', StmtSingleWriteSound.bind hNoDupsT hRhs⟩
    | initial target rhs =>
      unfold checkStmtDup at hOk
      cases hr : checkExprDup st rhs with
      | error er => rw [hr] at hOk; cases hOk
      | ok u =>
        rw [hr] at hOk
        have hRhs := checkExprDup_sound st rhs hSeen hr
        have ⟨hSeen', hNoDupsT, hDisjT, hMem'⟩ := bindInitTarget_sound st st' target hSeen hOk
        exact ⟨hSeen', hNoDupsT, hDisjT, hMem', StmtSingleWriteSound.initial hNoDupsT hRhs⟩
    | expr e =>
      unfold checkStmtDup at hOk
      cases he : checkExprDup st e with
      | error er => rw [he] at hOk; cases hOk
      | ok u =>
        rw [he] at hOk
        cases hOk
        have hE := checkExprDup_sound st e hSeen he
        refine ⟨hSeen, NoDups.nil, (fun _ h => nomatch h), ?_, StmtSingleWriteSound.expr hE⟩
        intro x; simp [Stmt.directPlainNames]
    | ret e =>
      unfold checkStmtDup at hOk
      cases he : checkExprDup st e with
      | error er => rw [he] at hOk; cases hOk
      | ok u =>
        rw [he] at hOk
        cases hOk
        have hE := checkExprDup_sound st e hSeen he
        refine ⟨hSeen, NoDups.nil, (fun _ h => nomatch h), ?_, StmtSingleWriteSound.ret hE⟩
        intro x; simp [Stmt.directPlainNames]
  termination_by sizeOf s

  theorem checkStmtsDup_sound (st st' : BlockState) (stmts : List Stmt)
      (hSeen : NoDups st.scopeBound)
      (hOk : checkStmtsDup st stmts = .ok st') :
      NoDups st'.scopeBound ∧
      NoDups (stmtsDirectPlainNames stmts) ∧
      (∀ x, x ∈ stmtsDirectPlainNames stmts → x ∉ st.scopeBound) ∧
      (∀ x, x ∈ st'.scopeBound ↔ x ∈ stmtsDirectPlainNames stmts ∨ x ∈ st.scopeBound) ∧
      StmtsSingleWriteSound stmts := by
    cases stmts with
    | nil =>
      unfold checkStmtsDup at hOk
      cases hOk
      refine ⟨hSeen, NoDups.nil, (fun _ h => nomatch h), ?_, StmtsSingleWriteSound.nil⟩
      intro x; simp [stmtsDirectPlainNames]
    | cons s ss =>
      unfold checkStmtsDup at hOk
      cases h1 : checkStmtDup st s with
      | error er => rw [h1] at hOk; cases hOk
      | ok st1 =>
        rw [h1] at hOk
        have ⟨hSeen1, hNoDupsS, hDisjS, hMem1, hSoundS⟩ := checkStmtDup_sound st st1 s hSeen h1
        have ⟨hSeen', hNoDupsSs, hDisjSs, hMem', hSoundSs⟩ := checkStmtsDup_sound st1 st' ss hSeen1 hOk
        refine ⟨hSeen', ?_, ?_, ?_, StmtsSingleWriteSound.cons hSoundS hSoundSs⟩
        · apply noDups_append hNoDupsS hNoDupsSs
          intro a ha haSs
          exact hDisjSs a haSs ((hMem1 a).mpr (Or.inl ha))
        · intro x hx
          cases List.mem_append.mp hx with
          | inl hxS => exact hDisjS x hxS
          | inr hxSs =>
            intro hInSt
            exact hDisjSs x hxSs ((hMem1 x).mpr (Or.inr hInSt))
        · intro x
          rw [hMem' x, stmtsDirectPlainNames, List.mem_append]
          constructor
          · intro h
            cases h with
            | inl hSs => exact Or.inl (Or.inr hSs)
            | inr hSt1 =>
              cases (hMem1 x).mp hSt1 with
              | inl hS => exact Or.inl (Or.inl hS)
              | inr hSt => exact Or.inr hSt
          · intro h
            cases h with
            | inl hEither =>
              cases hEither with
              | inl hS => exact Or.inr ((hMem1 x).mpr (Or.inl hS))
              | inr hSs => exact Or.inl hSs
            | inr hSt => exact Or.inr ((hMem1 x).mpr (Or.inr hSt))
  termination_by sizeOf stmts

  theorem checkArmsDup_sound (st : BlockState) :
      (arms : List (List BindTarget × Expr)) →
      checkArmsDup st arms = .ok () →
      ArmsSingleWriteSound arms
    | [], _ => ArmsSingleWriteSound.nil
    | (pat, body) :: rest, hOk => by
      unfold checkArmsDup at hOk
      cases hp : bindTargetList st.enterInnerBlock pat with
      | error er => rw [hp] at hOk; cases hOk
      | ok stArm =>
        rw [hp] at hOk
        dsimp only at hOk
        cases hb : checkExprDup stArm body with
        | error er => rw [hb] at hOk; cases hOk
        | ok u =>
          rw [hb] at hOk
          dsimp only at hOk
          have ⟨hSeenArm, hNoDupsPat, _, _⟩ :=
            bindTargetList_sound st.enterInnerBlock stArm pat NoDups.nil hp
          exact ArmsSingleWriteSound.cons
            hNoDupsPat
            (checkExprDup_sound stArm body hSeenArm hb)
            (checkArmsDup_sound st rest hOk)
  termination_by arms => sizeOf arms
end

/-- Top-level S7 soundness theorem: if `checkFnDup fn = .ok ()`, then `fn`
    satisfies `FnSingleWriteSound fn` across its parameters and every lexical
    block in its body. -/
theorem checkFnDup_sound (fn : FnDecl) (hOk : checkFnDup fn = .ok ()) :
    FnSingleWriteSound fn := by
  unfold checkFnDup at hOk
  cases hp : checkParamsNoDup [] fn.params with
  | error er => rw [hp] at hOk; cases hOk
  | ok res =>
    rw [hp] at hOk
    dsimp only at hOk
    have ⟨hParamsNoDups, _⟩ := checkParamsNoDup_sound [] fn.params res NoDups.nil hp
    refine ⟨hParamsNoDups, ?_⟩
    cases hBody : fn.body with
    | block stmts tail =>
      rw [hBody] at hOk
      dsimp only at hOk
      let st0 : BlockState := { BlockState.empty with scopeBound := fn.params }
      cases hSt : checkStmtsDup st0 stmts with
      | error er => rw [hSt] at hOk; cases hOk
      | ok stEnd =>
        rw [hSt] at hOk
        dsimp only at hOk
        have ⟨hSeenEnd, hNoDupsStmts, hDisj, _, hSoundStmts⟩ :=
          checkStmtsDup_sound st0 stEnd stmts hParamsNoDups hSt
        refine ⟨?_, hSoundStmts, ?_⟩
        · apply noDups_append hParamsNoDups hNoDupsStmts
          intro a ha haStmts
          exact hDisj a haStmts ha
        · intro te hTail
          rw [hTail] at hOk
          exact checkExprDup_sound stEnd te hSeenEnd hOk
    | lit v => exact ExprSingleWriteSound.lit v
    | var id => exact ExprSingleWriteSound.var id
    | ifExpr c t eb =>
      rw [hBody] at hOk
      exact checkExprDup_sound { BlockState.empty with scopeBound := fn.params }
        (.ifExpr c t eb) hParamsNoDups hOk
    | loopExpr sv stmts =>
      rw [hBody] at hOk
      exact checkExprDup_sound { BlockState.empty with scopeBound := fn.params }
        (.loopExpr sv stmts) hParamsNoDups hOk
    | matchExpr sc arms =>
      rw [hBody] at hOk
      exact checkExprDup_sound { BlockState.empty with scopeBound := fn.params }
        (.matchExpr sc arms) hParamsNoDups hOk
    | lambda ps b =>
      rw [hBody] at hOk
      exact checkExprDup_sound { BlockState.empty with scopeBound := fn.params }
        (.lambda ps b) hParamsNoDups hOk

/-! ### 3.3 Universal Symbolic Rejection & Acceptance Theorems for Every S7 Case -/

/-- Universal S7 rejection: plain `x = 1; x = 2;` in the same block is ALWAYS
    rejected with `eResDuplicate x` for EVERY `x : SymId`. -/
theorem s7_rejects_plain_plain (x : SymId) :
    checkExprDup BlockState.empty
      (.block [.bind [.plain x] (.lit 1), .bind [.plain x] (.lit 2)] (some (.var (.plain x))))
      = .error (.eResDuplicate x) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty, BindTarget.plain]

/-- Universal S7 rejection: plain `x = 1;` followed by dot-exposed `.x = 2;` in
    the same block is ALWAYS rejected with `eResDuplicate x` for EVERY `x`. -/
theorem s7_rejects_plain_dot (x : SymId) :
    checkExprDup BlockState.empty
      (.block [.bind [.plain x] (.lit 1), .bind [.dot x] (.lit 2)] none)
      = .error (.eResDuplicate x) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty, BindTarget.plain, BindTarget.dot]

/-- Universal S7 rejection: dot-exposed `.x = 1;` followed by plain `x = 2;` in
    the same block is ALWAYS rejected with `eResDuplicate x` for EVERY `x`. -/
theorem s7_rejects_dot_plain (x : SymId) :
    checkExprDup BlockState.empty
      (.block [.bind [.dot x] (.lit 1), .bind [.plain x] (.lit 2)] none)
      = .error (.eResDuplicate x) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty, BindTarget.plain, BindTarget.dot]

/-- Universal S7 rejection: dot-exposed `.x = 1; .x = 2;` in the same block is
    ALWAYS rejected with `eResDuplicate x` for EVERY `x`. -/
theorem s7_rejects_dot_dot (x : SymId) :
    checkExprDup BlockState.empty
      (.block [.bind [.dot x] (.lit 1), .bind [.dot x] (.lit 2)] none)
      = .error (.eResDuplicate x) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty, BindTarget.dot]

/-- Universal S7 rejection: intra-tuple destructuring `(a, a) = e` (for any
    exposure combination `e1, e2`) is ALWAYS rejected with `eResDuplicate a`. -/
theorem s7_rejects_destructure_self (a : SymId) (e1 e2 : Bool) :
    checkExprDup BlockState.empty
      (.block [.bind [.name (.plain a) e1, .name (.plain a) e2] (.lit 0)] none)
      = .error (.eResDuplicate a) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty]

/-- Universal S7 rejection: `a = 1; (a, b) = e;` in the same block is ALWAYS
    rejected with `eResDuplicate a` for EVERY `a, b : SymId`. -/
theorem s7_rejects_bind_then_destructure (a b : SymId) :
    checkExprDup BlockState.empty
      (.block [.bind [.plain a] (.lit 1), .bind [.plain a, .plain b] (.lit 2)] none)
      = .error (.eResDuplicate a) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty, BindTarget.plain]

/-- Universal S7 rejection: duplicate loop `initial x = 0; initial .x = 1;` is
    ALWAYS rejected with `eResDuplicate x` for EVERY `x : SymId`. -/
theorem s7_rejects_dup_loop_initial (x : SymId) :
    checkExprDup BlockState.empty
      (.loopExpr none [.initial (.typed x false) (.lit 0), .initial (.typed x true) (.lit 1)])
      = .error (.eResDuplicate x) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindInitTarget, bindOneInitial,
        BlockState.enterLoop]

/-- Universal S7 rejection: loop `initial .x = 0;` followed by plain `x = 1;`
    in the same loop block is ALWAYS rejected with `eResDuplicate x`. -/
theorem s7_rejects_loop_initial_then_bind (x : SymId) :
    checkExprDup BlockState.empty
      (.loopExpr none [.initial (.typed x true) (.lit 0), .bind [.plain x] (.lit 1)])
      = .error (.eResDuplicate x) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindInitTarget, bindOneInitial,
        bindTargetList, bindOneTarget, BlockState.enterLoop, BindTarget.plain]

/-- Universal S7 positive: inner-block shadowing `x = 1; y = { x = 2; x }; x`
    is ALWAYS accepted for EVERY distinct `x ≠ y`. -/
theorem s7_allows_inner_block_shadowing (x y : SymId) (hne : y ≠ x) :
    checkExprDup BlockState.empty
      (.block
        [ .bind [.plain x] (.lit 1)
        , .bind [.plain y] (.block [.bind [.plain x] (.lit 2)] (some (.var (.plain x)))) ]
        (some (.var (.plain x))))
      = .ok () := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty, BindTarget.plain, hne]

/-- Universal S7 positive: sibling `if`/`else` branches both binding `x` are
    ALWAYS accepted for EVERY `x : SymId`. -/
theorem s7_allows_sibling_if_branches (x : SymId) :
    checkExprDup BlockState.empty
      (.ifExpr (.lit 1)
        (.block [.bind [.plain x] (.lit 10)] (some (.var (.plain x))))
        (some (.block [.bind [.plain x] (.lit 20)] (some (.var (.plain x))))))
      = .ok () := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty, BindTarget.plain]

/-- Universal S7 positive: multiple wildcards `_ = 1; _ = 2; (_, _) = 3;` in
    the same block are ALWAYS accepted. -/
theorem s7_allows_multiple_wildcards :
    checkExprDup BlockState.empty
      (.block
        [ .bind [.wild] (.lit 1)
        , .bind [.wild] (.lit 2)
        , .bind [.wild, .wild] (.lit 3) ]
        none)
      = .ok () := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty]

/-- Universal S7 positive: loop `initial .x = 0;` followed by primed update
    `x' = x;` is ALWAYS accepted for EVERY `x ≠ stepVar`. -/
theorem s7_allows_loop_initial_then_primed (sv x : SymId) (hne : x ≠ sv) :
    checkExprDup BlockState.empty
      (.loopExpr (some sv)
        [ .initial (.typed x true) (.lit 0)
        , .bind [.primed x] (.var (.plain x)) ])
      = .ok () := by
  have hBeq : (some sv == some x) = false := by
    apply beq_false_of_ne
    intro h
    cases h
    exact hne rfl
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindInitTarget, bindOneInitial,
        bindTargetList, bindOneTarget, assignPrimed, BlockState.enterLoop,
        BindTarget.primed, hne, hBeq]

/-- Universal S7 negative control: duplicate primed next-state update
    `x' = 1; x' = 2;` in the same loop iteration is rejected with
    `eDuplicateNextStateAssign x` (NOT `eResDuplicate`). -/
theorem s7_rejects_dup_primed_update (sv x : SymId) (hne : x ≠ sv) :
    checkExprDup BlockState.empty
      (.loopExpr (some sv)
        [ .initial (.typed x true) (.lit 0)
        , .bind [.primed x] (.lit 1)
        , .bind [.primed x] (.lit 2) ])
      = .error (.eDuplicateNextStateAssign x) := by
  have hBeq : (some sv == some x) = false := by
    apply beq_false_of_ne
    intro h
    cases h
    exact hne rfl
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindInitTarget, bindOneInitial,
        bindTargetList, bindOneTarget, assignPrimed, BlockState.enterLoop,
        BindTarget.primed, hne, hBeq]

/-! ## 4. S12 Unified Static-Check Gate Equivalence (`check` / `emit-obj` / `build`) -/

/-- Canonical diagnostic codes enforced by the unified stage1 static-check gate.
    Covers S7 (`eResDuplicate`) plus every S12 regression class verified in
    `zed/selfhost/stage1_driver/tests/audit_s12_s8_s16_gate_diags_rtg_tests.zed`. -/
inductive StaticDiagCode where
  | eResDuplicate (sym : SymId)
  | eDuplicateNextStateAssign (base : SymId)
  | ePrimedOutsideLoop (base : SymId)
  | ePrimedStepVar (base : SymId)
  | eUnknownLoopState (base : SymId)
  | eDuplicateParam (sym : SymId)
  | eTaintParamViolation
  | eTaintSinkViolation
  | eObligationRefuted
  | eWhereRefinementUnproved
  | eBranchShapeMismatch
  | eUnhandledFailure
  | eCapabilityDenied
  | eUnitMismatch
  | eCryptosafeViolation
  | eImportedRangeViolation
  | eMultipleBareExpressions
  | eDotExposedUnboundBlock
  | eParseOrEnvErr
  | eLowerErr
  | eIrValidateErr
  | eBackendErr
  | eDeniedWarnings
  deriving DecidableEq, Repr

/-- Maps S7 `DupErr` to its canonical `StaticDiagCode`. -/
def DupErr.toDiagCode : DupErr → StaticDiagCode
  | .eResDuplicate s => .eResDuplicate s
  | .eDuplicateNextStateAssign b => .eDuplicateNextStateAssign b
  | .ePrimedOutsideLoop b => .ePrimedOutsideLoop b
  | .ePrimedStepVar b => .ePrimedStepVar b
  | .eUnknownLoopState b => .eUnknownLoopState b
  | .eDuplicateParam s => .eDuplicateParam s

/-- Exhaustive compilation target architectures supported by `stage1`
    (mirrors `TargetArch` in `zed/selfhost/stage1_driver/main.zed`). -/
inductive TargetArch where
  | x64
  | arm64
  | riscv64
  | wasm32
  deriving DecidableEq, Repr

/-- Parsed unit inside a workspace, carrying its top-level functions. -/
structure WorkspaceUnit where
  unitName : SymId
  fns : List FnDecl

/-- Abstract workspace input to the stage1 compiler pipeline, modeling:
    - `units`: topologically ordered parsed units (each checked by S7 `checkFnDup`).
    - `envErr`: result of `build_workspace_env` (parse / import graph / top-level symbols).
    - `staticWsErr`: remaining checks in `run_workspace_static_checks_ws` (taint,
      `@pure`, `@cryptosafe`, obligations, `where` refinements, branch shape, units).
    - `unhandledDivModErr`: result of `check_workspace_unhandled_div_mod` (`E_UNHANDLED_FAILURE`).
    - `importedRangeErr`: result of `run_workspace_imported_range_checks`.
    - `lowerErr`: result of `lower_workspace_fns`.
    - `irValidateErr`: result of `ir_validate` (checked in both `validate_checked_workspace_ir`
      and `compile_one_verified`).
    - `backendErr`: target-specific backend/reloc/ELF/Wasm emission failure (if any).
    - `hasWarnings`: whether parser/lint warnings were collected (`--deny-warnings`). -/
structure Workspace where
  units : List WorkspaceUnit
  envErr : Option StaticDiagCode := none
  staticWsErr : Option StaticDiagCode := none
  unhandledDivModErr : Option StaticDiagCode := none
  importedRangeErr : Option StaticDiagCode := none
  lowerErr : Option StaticDiagCode := none
  irValidateErr : Option StaticDiagCode := none
  backendErr : TargetArch → Option StaticDiagCode := fun _ => none
  hasWarnings : Bool := false

/-- Runs S7 duplicate-binding checks across all functions in a single unit. -/
def checkUnitFnsDup : List FnDecl → Except StaticDiagCode Unit
  | [] => .ok ()
  | fn :: rest =>
    match checkFnDup fn with
    | .error e => .error e.toDiagCode
    | .ok () => checkUnitFnsDup rest

/-- Runs S7 duplicate-binding checks across all units of a workspace. -/
def runWorkspaceDupCheck : List WorkspaceUnit → Except StaticDiagCode Unit
  | [] => .ok ()
  | u :: us =>
    match checkUnitFnsDup u.fns with
    | .error e => .error e
    | .ok () => runWorkspaceDupCheck us

/-- Exact model of `compiler_static_gate.zed::run_workspace_static_checks`:
    1. S7 lexical-block duplicate-binding rejection across all workspace units.
    2. `run_workspace_static_checks_ws` (taint, `@pure`, `@cryptosafe`, obligations,
       `where` refinements, branch shape, units, bare expressions).
    3. `check_workspace_unhandled_div_mod` (`E_UNHANDLED_FAILURE`).
    4. `run_workspace_imported_range_checks` (cross-module imported ranges). -/
def runWorkspaceStaticChecks (ws : Workspace) : Except StaticDiagCode Unit :=
  match runWorkspaceDupCheck ws.units with
  | .error e => .error e
  | .ok () =>
    match ws.staticWsErr with
    | some e => .error e
    | none =>
      match ws.unhandledDivModErr with
      | some e => .error e
      | none =>
        match ws.importedRangeErr with
        | some e => .error e
        | none => .ok ()

/-- The unified front-end + static-check + lowering + IR-validation gate shared
    by `check`, `emit-obj` (all 4 targets), and `build`:
      `build_workspace_env` -> `run_workspace_static_checks` ->
      `lower_workspace_fns` -> `ir_validate`. -/
def runUnifiedStaticGate (ws : Workspace) : Except StaticDiagCode Unit :=
  match ws.envErr with
  | some e => .error e
  | none =>
    match runWorkspaceStaticChecks ws with
    | .error e => .error e
    | .ok () =>
      match ws.lowerErr with
      | some e => .error e
      | none =>
        match ws.irValidateErr with
        | some e => .error e
        | none => .ok ()

/-- The single canonical static acceptance predicate for a workspace `ws`. -/
def StaticAccepted (ws : Workspace) : Prop :=
  runUnifiedStaticGate ws = .ok ()

/-- Output summary of `stage1 check`. -/
structure CheckOutput where
  unitCount : Nat
  deriving DecidableEq, Repr

/-- Output artifact of `stage1 emit-obj` / `emit-arm64` / `emit-riscv64` / `emit-wasm` / `build`. -/
structure EmitOutput where
  arch : TargetArch
  unitCount : Nat
  deriving DecidableEq, Repr

/-- Models `stage1 check` (`main.zed::run_check_opts` -> `compiler.zed::check_workspace_with_warnings`):
    runs `runUnifiedStaticGate`, plus optional `--deny-warnings`. -/
def runCheck (denyWarnings : Bool) (ws : Workspace) : Except StaticDiagCode CheckOutput :=
  match runUnifiedStaticGate ws with
  | .error e => .error e
  | .ok () =>
    if denyWarnings && ws.hasWarnings then
      .error .eDeniedWarnings
    else
      .ok { unitCount := ws.units.length }

/-- Models `stage1 emit-obj` / `emit-arm64` / `emit-riscv64` / `emit-wasm`
    (`main.zed::run_emit_target_opts` -> `compiler.zed::compile_workspace_target`):
    runs `runUnifiedStaticGate` BEFORE any optimization or target object emission! -/
def runEmitObj (arch : TargetArch) (ws : Workspace) : Except StaticDiagCode EmitOutput :=
  match runUnifiedStaticGate ws with
  | .error e => .error e
  | .ok () =>
    match ws.backendErr arch with
    | some e => .error e
    | none => .ok { arch := arch, unitCount := ws.units.length }

/-- Models `stage1 build` (`main.zed::run_build_opts`):
    enforces `--deny-warnings` if set, then runs `compile_for_arch` (`runEmitObj`). -/
def runBuild (arch : TargetArch) (denyWarnings : Bool) (ws : Workspace) :
    Except StaticDiagCode EmitOutput :=
  if denyWarnings && ws.hasWarnings then
    .error .eDeniedWarnings
  else
    runEmitObj arch ws

/-- Models the pre-S12 buggy emitter that bypassed `runWorkspaceStaticChecks`
    and went straight from `build_workspace_env` to `lower_workspace_fns` + codegen. -/
def legacyEmitObjBypassGate (arch : TargetArch) (ws : Workspace) :
    Except StaticDiagCode EmitOutput :=
  match ws.envErr with
  | some e => .error e
  | none =>
    match ws.lowerErr with
    | some e => .error e
    | none =>
      match ws.irValidateErr with
      | some e => .error e
      | none =>
        match ws.backendErr arch with
        | some e => .error e
        | none => .ok { arch := arch, unitCount := ws.units.length }

/-! ### 4.1 S12 Unified Static-Gate Equivalence & Fail-Closed Theorems -/

/-- Theorem (S12 Fail-Closed Rejection): If the unified static gate rejects `ws`
    with diagnostic `e`, then `check`, `emit-obj` (all 4 targets), and `build`
    (with `denyWarnings = false`) ALL reject with the EXACT same diagnostic `e`! -/
theorem s12_static_gate_rejection_identical (ws : Workspace) (e : StaticDiagCode)
    (hRej : runUnifiedStaticGate ws = .error e) :
    runCheck false ws = .error e ∧
    (∀ arch : TargetArch, runEmitObj arch ws = .error e) ∧
    (∀ arch : TargetArch, runBuild arch false ws = .error e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [runCheck, hRej]
  · intro arch; simp [runEmitObj, hRej]
  · intro arch; simp [runBuild, runEmitObj, hRej]

/-- Theorem (S12 Static-Check Stage Rejection): If `ws.envErr = none` and
    `runWorkspaceStaticChecks ws = .error e`, then `check`, `emit-obj` (all 4
    targets), and `build` ALL reject with the exact error `e`. -/
theorem s12_workspace_static_checks_rejection_identical (ws : Workspace) (e : StaticDiagCode)
    (hEnv : ws.envErr = none)
    (hStatic : runWorkspaceStaticChecks ws = .error e) :
    runCheck false ws = .error e ∧
    (∀ arch : TargetArch, runEmitObj arch ws = .error e) ∧
    (∀ arch : TargetArch, runBuild arch false ws = .error e) := by
  have hGate : runUnifiedStaticGate ws = .error e := by
    simp [runUnifiedStaticGate, hEnv, hStatic]
  exact s12_static_gate_rejection_identical ws e hGate

/-- Theorem: Acceptance by `check` implies `StaticAccepted ws`. -/
theorem check_ok_implies_staticAccepted (denyW : Bool) (ws : Workspace) (out : CheckOutput)
    (hOk : runCheck denyW ws = .ok out) :
    StaticAccepted ws := by
  unfold runCheck at hOk
  cases hG : runUnifiedStaticGate ws with
  | error e => rw [hG] at hOk; cases hOk
  | ok u => exact hG

/-- Theorem: Acceptance by `emit-obj` (for ANY target architecture) implies
    `StaticAccepted ws`. -/
theorem emitObj_ok_implies_staticAccepted (arch : TargetArch) (ws : Workspace) (out : EmitOutput)
    (hOk : runEmitObj arch ws = .ok out) :
    StaticAccepted ws := by
  unfold runEmitObj at hOk
  cases hG : runUnifiedStaticGate ws with
  | error e => rw [hG] at hOk; cases hOk
  | ok u => exact hG

/-- Theorem: Acceptance by `build` (for ANY target architecture and warning
    policy) implies `StaticAccepted ws`. -/
theorem build_ok_implies_staticAccepted (arch : TargetArch) (denyW : Bool) (ws : Workspace)
    (out : EmitOutput) (hOk : runBuild arch denyW ws = .ok out) :
    StaticAccepted ws := by
  unfold runBuild at hOk
  split at hOk
  · cases hOk
  · exact emitObj_ok_implies_staticAccepted arch ws out hOk

/-- Main S12 Equivalence Theorem: Assuming target backend emission does not
    independently fail (`ws.backendErr arch = none`), `check`, `emit-obj`, and
    `build` (for EVERY target architecture `x64`/`arm64`/`riscv64`/`wasm32`)
    enforce the EXACT SAME static acceptance predicate `StaticAccepted ws`! -/
theorem s12_check_emitObj_build_static_equiv (ws : Workspace) (arch : TargetArch)
    (hBackend : ws.backendErr arch = none) :
    ((runCheck false ws).isOk = true ↔ StaticAccepted ws) ∧
    ((runEmitObj arch ws).isOk = true ↔ StaticAccepted ws) ∧
    ((runBuild arch false ws).isOk = true ↔ StaticAccepted ws) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      cases hC : runCheck false ws with
      | error e => rw [hC] at h; cases h
      | ok out => exact check_ok_implies_staticAccepted false ws out hC
    · intro hAcc
      simp [runCheck, StaticAccepted] at hAcc ⊢
      rw [hAcc]; rfl
  · constructor
    · intro h
      cases hE : runEmitObj arch ws with
      | error e => rw [hE] at h; cases h
      | ok out => exact emitObj_ok_implies_staticAccepted arch ws out hE
    · intro hAcc
      simp [runEmitObj, StaticAccepted] at hAcc ⊢
      rw [hAcc, hBackend]; rfl
  · constructor
    · intro h
      cases hB : runBuild arch false ws with
      | error e => rw [hB] at h; cases h
      | ok out => exact build_ok_implies_staticAccepted arch false ws out hB
    · intro hAcc
      simp [runBuild, runEmitObj, StaticAccepted] at hAcc ⊢
      rw [hAcc, hBackend]; rfl

/-- Corollary: `check`, `emit-obj`, and `build` have identical acceptance
    booleans across all 4 target architectures whenever backend emission is clean. -/
theorem s12_all_modes_coextensive (ws : Workspace) (a1 a2 : TargetArch)
    (hb1 : ws.backendErr a1 = none) (hb2 : ws.backendErr a2 = none) :
    (runCheck false ws).isOk = (runEmitObj a1 ws).isOk ∧
    (runEmitObj a1 ws).isOk = (runEmitObj a2 ws).isOk ∧
    (runEmitObj a1 ws).isOk = (runBuild a1 false ws).isOk := by
  cases hG : runUnifiedStaticGate ws with
  | error e =>
    simp [runCheck, runEmitObj, runBuild, Except.isOk, Except.toBool, hG]
  | ok u =>
    simp [runCheck, runEmitObj, runBuild, Except.isOk, Except.toBool, hG, hb1, hb2]

/-- Theorem: `--deny-warnings` is strictly monotonic — `build --deny-warnings`
    can only reject MORE workspaces, never accept one rejected by `emit-obj` or
    `check`. -/
theorem s12_build_denyWarnings_monotonic (ws : Workspace) (arch : TargetArch)
    (out : EmitOutput) (hOk : runBuild arch true ws = .ok out) :
    runBuild arch false ws = .ok out ∧
    runEmitObj arch ws = .ok out ∧
    StaticAccepted ws := by
  unfold runBuild at hOk
  split at hOk
  · cases hOk
  · exact ⟨by simp [runBuild, hOk], hOk, emitObj_ok_implies_staticAccepted arch ws out hOk⟩

/-! ### 4.2 End-to-End S7 + S12 Composition Theorem -/

/-- Helper: `checkUnitFnsDup` passing implies every function in the unit
    satisfies `FnSingleWriteSound`. -/
theorem checkUnitFnsDup_sound (fns : List FnDecl)
    (hOk : checkUnitFnsDup fns = .ok ()) :
    ∀ fn, fn ∈ fns → FnSingleWriteSound fn := by
  induction fns with
  | nil => intro fn h; exact nomatch h
  | cons f fs ih =>
    unfold checkUnitFnsDup at hOk
    cases hf : checkFnDup f with
    | error e => rw [hf] at hOk; cases hOk
    | ok u =>
      rw [hf] at hOk
      intro fn hMem
      cases hMem with
      | head => exact checkFnDup_sound f hf
      | tail _ hInFs => exact ih hOk fn hInFs

/-- Helper: `runWorkspaceDupCheck` passing implies every function in every unit
    of the workspace satisfies `FnSingleWriteSound`. -/
theorem runWorkspaceDupCheck_sound (units : List WorkspaceUnit)
    (hOk : runWorkspaceDupCheck units = .ok ()) :
    ∀ u, u ∈ units → ∀ fn, fn ∈ u.fns → FnSingleWriteSound fn := by
  induction units with
  | nil => intro u h; exact nomatch h
  | cons u us ih =>
    unfold runWorkspaceDupCheck at hOk
    cases hu : checkUnitFnsDup u.fns with
    | error e => rw [hu] at hOk; cases hOk
    | ok uOk =>
      rw [hu] at hOk
      intro u' hMem fn hFn
      cases hMem with
      | head => exact checkUnitFnsDup_sound u.fns hu fn hFn
      | tail _ hInUs => exact ih hOk u' hInUs fn hFn

/-- End-to-end S7 + S12 Soundness Composition:
    Whenever `StaticAccepted ws` holds — and hence whenever ANY of `check`,
    `emit-obj` (x64/arm64/riscv64/wasm32), or `build` accepts `ws` — EVERY
    function in EVERY unit of `ws` is guaranteed to satisfy `FnSingleWriteSound`
    (zero same-block duplicate plain, dot-exposed, destructured, or `initial`
    bindings anywhere in the workspace)! -/
theorem s7_s12_end_to_end_sound (ws : Workspace) (hAcc : StaticAccepted ws) :
    ∀ u, u ∈ ws.units → ∀ fn, fn ∈ u.fns → FnSingleWriteSound fn := by
  unfold StaticAccepted runUnifiedStaticGate at hAcc
  cases hEnv : ws.envErr with
  | some e => rw [hEnv] at hAcc; cases hAcc
  | none =>
    rw [hEnv] at hAcc
    unfold runWorkspaceStaticChecks at hAcc
    cases hDup : runWorkspaceDupCheck ws.units with
    | error e => rw [hDup] at hAcc; cases hAcc
    | ok uOk => exact runWorkspaceDupCheck_sound ws.units hDup

/-- Corollary for `emit-obj` across all 4 target architectures. -/
theorem emitObj_guarantees_s7_single_write (arch : TargetArch) (ws : Workspace)
    (out : EmitOutput) (hOk : runEmitObj arch ws = .ok out) :
    ∀ u, u ∈ ws.units → ∀ fn, fn ∈ u.fns → FnSingleWriteSound fn :=
  s7_s12_end_to_end_sound ws (emitObj_ok_implies_staticAccepted arch ws out hOk)

/-- Corollary for `build` across all 4 target architectures and warning modes. -/
theorem build_guarantees_s7_single_write (arch : TargetArch) (denyW : Bool) (ws : Workspace)
    (out : EmitOutput) (hOk : runBuild arch denyW ws = .ok out) :
    ∀ u, u ∈ ws.units → ∀ fn, fn ∈ u.fns → FnSingleWriteSound fn :=
  s7_s12_end_to_end_sound ws (build_ok_implies_staticAccepted arch denyW ws out hOk)

/-! ### 4.3 Refutation of Pre-S12 Legacy Gate Bypass -/

/-- Universal S12 bug-class theorem: for ANY static diagnostic `e` reported by
    `run_workspace_static_checks_ws` (e.g., `E_TAINT_PARAM_VIOLATION`,
    `E_OBLIGATION_REFUTED`, `E_WHERE_REFINEMENT_UNPROVED`, `E_BRANCH_SHAPE_MISMATCH`),
    the pre-S12 `legacyEmitObjBypassGate` unsafely emits object bytes while
    `check`, unified `emit-obj`, and `build` all fail closed with `.error e`! -/
theorem s12_legacy_bypass_diverges (e : StaticDiagCode) (arch : TargetArch) :
    let ws : Workspace := { units := [], staticWsErr := some e }
    (legacyEmitObjBypassGate arch ws = .ok { arch := arch, unitCount := 0 }) ∧
    (runCheck false ws = .error e) ∧
    (runEmitObj arch ws = .error e) ∧
    (runBuild arch false ws = .error e) := by
  simp [legacyEmitObjBypassGate, runCheck, runEmitObj, runBuild,
        runUnifiedStaticGate, runWorkspaceStaticChecks, runWorkspaceDupCheck]

/-! ## 5. Concrete Constructive Positive Witnesses & Negative Counterexamples -/

/-- Concrete S7 negative counterexample 1 (mirrors `res_duplicate_def.zed`):
    `bad_dup(x) { v = x + 1; v = x + 2; v }` -> `E_RES_DUPLICATE(v)`. -/
theorem cex_s7_res_duplicate_def :
    checkFnDup
      { name := 100
        params := [1]
        body := .block
          [ .bind [.plain 2] (.var (.plain 1))
          , .bind [.plain 2] (.var (.plain 1)) ]
          (some (.var (.plain 2))) }
      = .error (.eResDuplicate 2) := by
  simp [checkFnDup, checkParamsNoDup, checkStmtsDup, checkStmtDup, checkExprDup,
        bindTargetList, bindOneTarget, BlockState.empty, BindTarget.plain]

/-- Concrete S7 negative counterexample 2: plain `x = 1;` followed by
    dot-exposed `.x = 2;` -> `E_RES_DUPLICATE(x)`. -/
theorem cex_s7_plain_then_dot_exposed :
    checkExprDup BlockState.empty
      (.block [.bind [.plain 10] (.lit 1), .bind [.dot 10] (.lit 2)] none)
      = .error (.eResDuplicate 10) :=
  s7_rejects_plain_dot 10

/-- Concrete S7 negative counterexample 3: dot-exposed `.x = 1;` followed by
    plain `x = 2;` -> `E_RES_DUPLICATE(x)`. -/
theorem cex_s7_dot_exposed_then_plain :
    checkExprDup BlockState.empty
      (.block [.bind [.dot 10] (.lit 1), .bind [.plain 10] (.lit 2)] none)
      = .error (.eResDuplicate 10) :=
  s7_rejects_dot_plain 10

/-- Concrete S7 negative counterexample 4: destructuring `(a, .a) = p;`
    -> `E_RES_DUPLICATE(a)`. -/
theorem cex_s7_destructure_dup_same_stmt :
    checkExprDup BlockState.empty
      (.block [.bind [.plain 10, .dot 10] (.lit 0)] none)
      = .error (.eResDuplicate 10) :=
  s7_rejects_destructure_self 10 false true

/-- Concrete S7 negative counterexample 5: `(a, b) = p; .b = 2;`
    -> `E_RES_DUPLICATE(b)`. -/
theorem cex_s7_destructure_then_dot_dup :
    checkExprDup BlockState.empty
      (.block [.bind [.plain 10, .plain 11] (.lit 0), .bind [.dot 11] (.lit 2)] none)
      = .error (.eResDuplicate 11) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindTargetList, bindOneTarget,
        BlockState.enterInnerBlock, BlockState.empty, BindTarget.plain, BindTarget.dot]

/-- Concrete S7 negative counterexample 6: loop `initial .acc = 0; acc = 1;`
    -> `E_RES_DUPLICATE(acc)`. -/
theorem cex_s7_loop_initial_then_plain_dup :
    checkExprDup BlockState.empty
      (.loopExpr (some 1)
        [ .initial (.typed 2 true) (.lit 0)
        , .bind [.plain 2] (.lit 1) ])
      = .error (.eResDuplicate 2) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindInitTarget, bindOneInitial,
        bindTargetList, bindOneTarget, BlockState.enterLoop, BindTarget.plain]

/-- Concrete S7 negative counterexample 7: loop `initial (a, .a) = (0, 1);`
    -> `E_RES_DUPLICATE(a)`. -/
theorem cex_s7_loop_initial_names_dup :
    checkExprDup BlockState.empty
      (.loopExpr none [.initial (.names [(5, false), (5, true)]) (.lit 0)])
      = .error (.eResDuplicate 5) := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindInitTarget, bindInitialList,
        bindOneInitial, BlockState.enterLoop]

/-- Concrete S7 negative counterexample 8: rebinding function parameter `x`
    directly in the top-level function body block -> `E_RES_DUPLICATE(x)`. -/
theorem cex_s7_rebind_fn_param_in_body :
    checkFnDup
      { name := 101
        params := [1]
        body := .block [.bind [.plain 1] (.lit 99)] (some (.var (.plain 1))) }
      = .error (.eResDuplicate 1) := by
  simp [checkFnDup, checkParamsNoDup, checkStmtsDup, checkStmtDup, checkExprDup,
        bindTargetList, bindOneTarget, BlockState.empty, BindTarget.plain]

/-- Concrete S7 positive witness 1: inner-block shadowing of outer local and
    parameter (`x = 1; y = { x = 2; x }; x`) is ACCEPTED. -/
theorem witness_s7_inner_block_shadowing_ok :
    checkFnDup
      { name := 200
        params := [1]
        body := .block
          [ .bind [.plain 2] (.block [.bind [.plain 1] (.lit 2)] (some (.var (.plain 1)))) ]
          (some (.var (.plain 2))) }
      = .ok () := by
  simp [checkFnDup, checkParamsNoDup, checkStmtsDup, checkStmtDup, checkExprDup,
        bindTargetList, bindOneTarget, BlockState.enterInnerBlock, BlockState.empty,
        BindTarget.plain]

/-- Concrete S7 positive witness 2: sibling `if`/`else` branches and `match`
    arms binding the same name `x` are ACCEPTED. -/
theorem witness_s7_sibling_branches_and_match_arms_ok :
    checkExprDup BlockState.empty
      (.block
        [ .bind [.plain 1]
            (.ifExpr (.lit 1)
              (.block [.bind [.plain 1] (.lit 10)] (some (.var (.plain 1))))
              (some (.block [.bind [.plain 1] (.lit 20)] (some (.var (.plain 1))))))
        , .expr
            (.matchExpr (.var (.plain 1))
              [ ([.plain 1], .var (.plain 1))
              , ([.plain 1], .lit 0) ]) ]
        none)
      = .ok () := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, checkArmsDup,
        bindTargetList, bindOneTarget, BlockState.enterInnerBlock, BlockState.empty,
        BindTarget.plain]

/-- Concrete S7 positive witness 3: wildcards `_` and primed loop next-state
    updates `x'` with `initial .x = 0;` are ACCEPTED. -/
theorem witness_s7_wildcards_and_loop_primed_ok :
    checkExprDup BlockState.empty
      (.loopExpr (some 1)
        [ .initial (.typed 2 true) (.lit 0)
        , .bind [.wild] (.lit 1)
        , .bind [.wild, .wild] (.lit 2)
        , .bind [.primed 2] (.var (.plain 2)) ])
      = .ok () := by
  simp [checkExprDup, checkStmtsDup, checkStmtDup, bindInitTarget, bindOneInitial,
        bindTargetList, bindOneTarget, assignPrimed, BlockState.enterLoop,
        BindTarget.primed]

/-- Concrete `ScopeStack` witness: push inner scope, shadow `x = 7`, pop scope,
    and verify outer binding of `x` is restored while same-depth duplicate is
    rejected with `errDuplicateBinding 7`. -/
theorem witness_scope_stack_shadow_pop_and_dup :
    (let s0 := scopeStackNew
     match scopeStackDefine s0 7 with
     | .ok (s1, idOuter) =>
       match scopeStackDefine s1 7 with
       | .error (.errDuplicateBinding 7) =>
         let s2 := scopeStackPush s1
         match scopeStackDefine s2 7 with
         | .ok (s3, idInner) =>
           let s4 := scopeStackPop s3
           scopeStackLookup s3 7 == some idInner &&
           scopeStackLookup s4 7 == some idOuter &&
           idInner != idOuter
         | .error _ => false
       | _ => false
     | .error _ => false) = true := by
  decide

/-- Concrete S12 negative counterexample 1: workspace with S7 `E_RES_DUPLICATE`
    is rejected identically by `check`, `emit-obj` (all 4 targets), and `build`,
    while `legacyEmitObjBypassGate` would have unsafely emitted object bytes! -/
theorem cex_s12_dup_binding_all_modes_reject :
    let badFn : FnDecl :=
      { name := 100
        params := [1]
        body := .block
          [ .bind [.plain 2] (.lit 1)
          , .bind [.dot 2] (.lit 2) ]
          none }
    let ws : Workspace := { units := [{ unitName := 0, fns := [badFn] }] }
    runCheck false ws = .error (.eResDuplicate 2) ∧
    runEmitObj .x64 ws = .error (.eResDuplicate 2) ∧
    runEmitObj .arm64 ws = .error (.eResDuplicate 2) ∧
    runEmitObj .riscv64 ws = .error (.eResDuplicate 2) ∧
    runEmitObj .wasm32 ws = .error (.eResDuplicate 2) ∧
    runBuild .x64 false ws = .error (.eResDuplicate 2) ∧
    legacyEmitObjBypassGate .x64 ws = .ok { arch := .x64, unitCount := 1 } := by
  simp [runCheck, runEmitObj, runBuild, legacyEmitObjBypassGate,
        runUnifiedStaticGate, runWorkspaceStaticChecks, runWorkspaceDupCheck,
        checkUnitFnsDup, checkFnDup, checkParamsNoDup, checkStmtsDup, checkStmtDup,
        checkExprDup, bindTargetList, bindOneTarget, BlockState.empty,
        BindTarget.plain, BindTarget.dot, DupErr.toDiagCode]

/-- Concrete S12 negative counterexample 2 (mirrors `test_s12_static_gate_rejects`):
    `E_TAINT_PARAM_VIOLATION`, `E_OBLIGATION_REFUTED`, `E_WHERE_REFINEMENT_UNPROVED`,
    `E_BRANCH_SHAPE_MISMATCH`, and `E_UNHANDLED_FAILURE` are ALL rejected
    identically by `check`, `emit-obj` (x64/arm64/riscv64/wasm32), and `build`. -/
theorem cex_s12_all_six_static_diag_classes_rejected_identically :
    let wsTaint  : Workspace := { units := [], staticWsErr := some .eTaintParamViolation }
    let wsOblig  : Workspace := { units := [], staticWsErr := some .eObligationRefuted }
    let wsWhere  : Workspace := { units := [], staticWsErr := some .eWhereRefinementUnproved }
    let wsShape  : Workspace := { units := [], staticWsErr := some .eBranchShapeMismatch }
    let wsDiv    : Workspace := { units := [], unhandledDivModErr := some .eUnhandledFailure }
    let wsImpRng : Workspace := { units := [], importedRangeErr := some .eImportedRangeViolation }
    runCheck false wsTaint  = .error .eTaintParamViolation ∧
    runEmitObj .x64 wsTaint = .error .eTaintParamViolation ∧
    runBuild .arm64 false wsTaint = .error .eTaintParamViolation ∧
    runCheck false wsOblig  = .error .eObligationRefuted ∧
    runEmitObj .riscv64 wsOblig = .error .eObligationRefuted ∧
    runCheck false wsWhere  = .error .eWhereRefinementUnproved ∧
    runEmitObj .wasm32 wsWhere = .error .eWhereRefinementUnproved ∧
    runCheck false wsShape  = .error .eBranchShapeMismatch ∧
    runEmitObj .x64 wsShape = .error .eBranchShapeMismatch ∧
    runCheck false wsDiv    = .error .eUnhandledFailure ∧
    runEmitObj .x64 wsDiv   = .error .eUnhandledFailure ∧
    runBuild .x64 false wsDiv = .error .eUnhandledFailure ∧
    runCheck false wsImpRng = .error .eImportedRangeViolation ∧
    runEmitObj .x64 wsImpRng = .error .eImportedRangeViolation := by
  simp [runCheck, runEmitObj, runBuild, runUnifiedStaticGate,
        runWorkspaceStaticChecks, runWorkspaceDupCheck]

/-- Concrete S12 positive witness: a valid workspace passing S7 and all static
    checks is accepted by `check`, `emit-obj` (all 4 targets), and `build`. -/
theorem witness_s12_valid_workspace_all_modes_accept :
    let okFn : FnDecl :=
      { name := 300
        params := [1]
        body := .block
          [ .bind [.plain 2] (.block [.bind [.plain 1] (.lit 5)] (some (.var (.plain 1))))
          , .bind [.wild] (.lit 0) ]
          (some (.var (.plain 2))) }
    let ws : Workspace := { units := [{ unitName := 0, fns := [okFn] }] }
    (runCheck false ws).isOk = true ∧
    (runEmitObj .x64 ws).isOk = true ∧
    (runEmitObj .arm64 ws).isOk = true ∧
    (runEmitObj .riscv64 ws).isOk = true ∧
    (runEmitObj .wasm32 ws).isOk = true ∧
    (runBuild .x64 false ws).isOk = true := by
  simp [runCheck, runEmitObj, runBuild, runUnifiedStaticGate,
        runWorkspaceStaticChecks, runWorkspaceDupCheck, checkUnitFnsDup,
        checkFnDup, checkParamsNoDup, checkStmtsDup, checkStmtDup, checkExprDup,
        bindTargetList, bindOneTarget, BlockState.enterInnerBlock, BlockState.empty,
        BindTarget.plain, Except.isOk, Except.toBool]

end ZedVerify.Stage1S7S12DupBindAndEmitGateSound
