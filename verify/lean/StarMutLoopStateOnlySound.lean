/-
  Wave 86 — S88: `x*.m()` Mutation Restriction Exclusively to Loop `initial` State Bindings
  Zero-trust Lean 4.36.0 formal soundness proof (`lean --trust=0 -DwarningAsError=true`).

  Mirrors:
    - `zed/selfhost/check/gen/mut_while_check.zed` (`E_MUT_NON_STATE`, S88)
    - `zed/selfhost/check/gen/mut_while_aux.zed` (`ckmw_peel_mut_root`, `ckmw_collect_init_names`,
      `ckmw_remove_targets`, `ckmw_remove_pat_names`)
    - `design/03-core-calculus-and-semantics/04-generations-and-recursion.md` (§4.1)

  Summary of formal results:
    1. Concrete AST (`Expr`, `Stmt`, `StmtList`, `OptExpr`) modeling receiver projections
       (`field`, `safeField`, `index`, `annotated`, `withFacet`, `withoutFacet`), mutating
       method calls (`x*.m(a)`), ordinary local bindings (`x = e`), primed state updates
       (`x' = e`), loop initializers (`initial x = e`), `loop` (`inherit_outer = false`),
       `for` (`inherit_outer = true` minus loop binder), `lambda` (empty state scope),
       and `match` (pattern binder shadowing).
    2. Receiver root peeling (`peelMutRoot`) and root-to-leaf place-path extraction
       (`extractPlacePath`) with idempotence, non-wrapper termination, and lens round-trip proofs.
    3. Exact S88 static checker (`checkExpr`, `checkStmts`) and structural well-scopedness
       judgment (`S88Valid`, `S88ValidStmts`), proved sound AND complete:
         `checkExpr st e = [] ↔ S88Valid st e`.
    4. Concrete operational semantics (`evalExpr`, `evalStmts`) with separated immutable
       ordinary bindings (`Store.ord`) and loop initial-state generation slots (`Store.slots`),
       plus an unguarded buggy evaluator (`evalMutCallUnguarded`) for contrast.
    5. Dynamic soundness theorems:
       - Progress (no stuck non-state mutation): `checkExpr st e = []` and `ExactScopeAligned st s`
         implies `evalExpr fuel s e ≠ .stuckNonStateMut r`.
       - Ordinary-binding immutability: `evalExpr fuel s e = .ok v s'` implies `s'.ord = s.ord`.
       - Exclusive loop-state mutation: any slot modified by `evalExpr` is in `st` (`inScope k st = true`),
         and `ExactScopeAligned st s'` is preserved.
    6. Six concrete negative-control counterexample/refutation theorems proving every S88 guard
       is strictly necessary, plus positive-control acceptance theorems and a `#print axioms` audit.
-/

namespace ZedVerify.StarMutLoopStateOnlySound

-- ============================================================================
-- Part 1: Identifiers, Loop-State Scope, Diagnostics, and Concrete AST
-- ============================================================================

/-- Variable identifier (`0` is reserved for wildcard `_` / empty name, matching `ckmw_is_wild`). -/
abbrev VarId := Nat

/-- Record field identifier. -/
abbrev FieldId := Nat

/-- Method identifier. -/
abbrev MethodId := Nat

/-- Wildcard / empty identifier (`_`), never admitted as a mutable loop-state variable. -/
def wildVar : VarId := 0

/-- Active set of declared loop `initial` state variables in lexical scope (`SSet`). -/
abbrev StateScope := List VarId

/-- Membership test for active loop-state scope. -/
def inScope (x : VarId) (st : StateScope) : Bool :=
  st.any (fun y => y == x)

/-- Insert a non-wildcard declared `initial` state variable into scope (`ckmw_collect_init_names`). -/
def addState (x : VarId) (st : StateScope) : StateScope :=
  if x == wildVar then st else x :: st

/-- Remove a shadowed non-wildcard ordinary binding from active loop-state scope (`ckmw_remove_targets`). -/
def removeVar (x : VarId) (st : StateScope) : StateScope :=
  if x == wildVar then st else st.filter (fun y => y != x)

/-- S88 diagnostic payload (`E_MUT_NON_STATE`). -/
inductive MutDiag where
  /-- `x*.m(...)` where peeled root `x` is not an active loop `initial` state variable. -/
  | nonStateVar (recv : VarId) (meth : MethodId)
  /-- `e*.m(...)` where peeled receiver `e` is not an identifier (e.g., literal or compound expr). -/
  | nonNameReceiver (meth : MethodId)
  deriving DecidableEq, Repr

-- Mutual concrete AST modeling Zed expressions, statements, statement lists, and optional expressions.
mutual
  /-- Zed expression AST relevant to S88 (`*.` receivers, control flow, scoping, and loops). -/
  inductive Expr where
    | lit (n : Int)
    | name (x : VarId)
    | field (recv : Expr) (f : FieldId)
    | safeField (recv : Expr) (f : FieldId)
    | index (recv : Expr) (idx : Expr)
    | annotated (inner : Expr)
    | withFacet (base : Expr) (arg : Expr)
    | withoutFacet (base : Expr)
    | binAdd (lhs rhs : Expr)
    | methodCall (recv : Expr) (m : MethodId) (arg : Expr)
    | mutMethodCall (recv : Expr) (m : MethodId) (arg : Expr)
    | ifExpr (cond thn els : Expr)
    | block (stmts : StmtList) (tail : OptExpr)
    | loopExpr (stepVar : Option VarId) (stmts : StmtList) (tail : OptExpr)
    | forExpr (binder : VarId) (iter : Expr) (guard : OptExpr) (stmts : StmtList) (tail : OptExpr)
    | lambda (param : VarId) (body : Expr)
    | matchExpr (scrut : Expr) (armPat : VarId) (armGuard : OptExpr) (armBody : Expr)
    deriving DecidableEq, Repr

  /-- Zed statement AST (`bind`, `primedBind`, `initial`, `whileStmt`, `exprStmt`). -/
  inductive Stmt where
    /-- Ordinary immutable local binding `x = rhs;` (shadows any outer loop state `x`). -/
    | bind (target : VarId) (rhs : Expr)
    /-- Primed next-generation update `x' = rhs;` (does NOT shadow `x` in `StateScope`). -/
    | primedBind (target : VarId) (rhs : Expr)
    /-- Loop state initializer `initial x = rhs;` (RHS checked in `outer_st`; adds `x` to loop `inits`). -/
    | initial (target : VarId) (rhs : Expr)
    /-- Loop guard `while cond;`. -/
    | whileStmt (cond : Expr)
    /-- Expression statement `e;`. -/
    | exprStmt (e : Expr)
    deriving DecidableEq, Repr

  /-- Statement sequence inside a block or loop body. -/
  inductive StmtList where
    | nil
    | cons (hd : Stmt) (tl : StmtList)
    deriving DecidableEq, Repr

  /-- Optional expression (block tail or guard). -/
  inductive OptExpr where
    | none
    | some (e : Expr)
    deriving DecidableEq, Repr
end

-- ============================================================================
-- Part 2: Scope Algebra Lemmas
-- ============================================================================

theorem inScope_nil (x : VarId) : inScope x [] = false := rfl

theorem inScope_cons (x y : VarId) (st : StateScope) :
    inScope x (y :: st) = ((y == x) || inScope x st) := rfl

theorem inScope_addState_self {x : VarId} (hx : x ≠ wildVar) (st : StateScope) :
    inScope x (addState x st) = true := by
  unfold addState
  have hbeq : (x == wildVar) = false := beq_false_of_ne hx
  simp [hbeq, inScope_cons]

theorem inScope_addState_wild (st : StateScope) :
    addState wildVar st = st := by
  simp [addState]

theorem inScope_addState_mono {x y : VarId} {st : StateScope}
    (h : inScope x st = true) : inScope x (addState y st) = true := by
  unfold addState
  split
  · exact h
  · simp [inScope_cons, h]

theorem inScope_filter_ne (x y : VarId) (st : StateScope) :
    inScope x (st.filter (fun z => z != y)) = ((x != y) && inScope x st) := by
  induction st with
  | nil => simp [inScope]
  | cons z zs ih =>
    by_cases hzy : z = y
    · subst hzy
      have hne : (z != z) = false := by simp
      simp only [List.filter, hne, inScope_cons]
      rw [ih]
      by_cases hxz : x = z
      · subst hxz; simp
      · have hzx : (z == x) = false := beq_false_of_ne (Ne.symm hxz)
        have hxz' : (x != z) = true := by simp [bne, beq_false_of_ne hxz]
        simp [hzx, hxz']
    · have hne : (z != y) = true := by simp [bne, beq_false_of_ne hzy]
      simp only [List.filter, hne, inScope_cons]
      rw [ih]
      by_cases hzx : z = x
      · subst hzx
        have hzy' : (z != y) = true := by simp [bne, beq_false_of_ne hzy]
        simp [hzy']
      · have hzx' : (z == x) = false := beq_false_of_ne hzx
        simp [hzx']

theorem inScope_removeVar_self {x : VarId} (hx : x ≠ wildVar) (st : StateScope) :
    inScope x (removeVar x st) = false := by
  unfold removeVar
  have hbeq : (x == wildVar) = false := beq_false_of_ne hx
  simp [hbeq, inScope_filter_ne]

theorem inScope_removeVar_ne {x y : VarId} (hxy : x ≠ y) (st : StateScope) :
    inScope x (removeVar y st) = inScope x st := by
  unfold removeVar
  split
  · rfl
  · have hne : (x != y) = true := by simp [bne, beq_false_of_ne hxy]
    simp [inScope_filter_ne, hne]

-- ============================================================================
-- Part 3: Receiver Root Peeling (`ckmw_peel_mut_root`) & Place-Path Lens Extraction
-- ============================================================================

/-- One projection hop peeled from a `*.` receiver chain (`PlaceStep`). -/
inductive PlaceHop where
  | field (f : FieldId)
  | safeField (f : FieldId)
  | index (idx : Expr)
  | annotated
  | withFacet (arg : Expr)
  | withoutFacet
  deriving DecidableEq, Repr

/-- Peels projection, facet, and annotation wrappers from a `*.` receiver (`ckmw_peel_mut_root`). -/
def peelMutRoot : Expr → Expr
  | .annotated e => peelMutRoot e
  | .field r _ => peelMutRoot r
  | .safeField r _ => peelMutRoot r
  | .index r _ => peelMutRoot r
  | .withFacet b _ => peelMutRoot b
  | .withoutFacet b => peelMutRoot b
  | e => e

/-- Returns `true` iff `e` is a projection/facet/annotation wrapper peeled by `peelMutRoot`. -/
def isPeelableWrapper : Expr → Bool
  | .annotated _ => true
  | .field _ _ => true
  | .safeField _ _ => true
  | .index _ _ => true
  | .withFacet _ _ => true
  | .withoutFacet _ => true
  | _ => false

/-- Extracts `(root, rootToLeafHops)` from a `*.` receiver (`extract_mut_place_path`). -/
def extractPlacePath : Expr → Expr × List PlaceHop
  | .annotated e =>
    let (r, hs) := extractPlacePath e
    (r, hs ++ [.annotated])
  | .field r f =>
    let (root, hs) := extractPlacePath r
    (root, hs ++ [.field f])
  | .safeField r f =>
    let (root, hs) := extractPlacePath r
    (root, hs ++ [.safeField f])
  | .index r idx =>
    let (root, hs) := extractPlacePath r
    (root, hs ++ [.index idx])
  | .withFacet b arg =>
    let (root, hs) := extractPlacePath b
    (root, hs ++ [.withFacet arg])
  | .withoutFacet b =>
    let (root, hs) := extractPlacePath b
    (root, hs ++ [.withoutFacet])
  | e => (e, [])

/-- Reconstructs the receiver expression from `(root, rootToLeafHops)`. -/
def rebuildPlacePath (root : Expr) : List PlaceHop → Expr
  | [] => root
  | .annotated :: hs => rebuildPlacePath (.annotated root) hs
  | .field f :: hs => rebuildPlacePath (.field root f) hs
  | .safeField f :: hs => rebuildPlacePath (.safeField root f) hs
  | .index idx :: hs => rebuildPlacePath (.index root idx) hs
  | .withFacet arg :: hs => rebuildPlacePath (.withFacet root arg) hs
  | .withoutFacet :: hs => rebuildPlacePath (.withoutFacet root) hs

theorem rebuildPlacePath_append (root : Expr) (hs1 hs2 : List PlaceHop) :
    rebuildPlacePath root (hs1 ++ hs2) = rebuildPlacePath (rebuildPlacePath root hs1) hs2 := by
  induction hs1 generalizing root with
  | nil => rfl
  | cons h hs ih =>
    cases h <;> simp [rebuildPlacePath, ih]

/-- `peelMutRoot` always terminates at a non-wrapper root expression. -/
theorem peelMutRoot_not_wrapper : ∀ e : Expr, isPeelableWrapper (peelMutRoot e) = false
  | .annotated inner => peelMutRoot_not_wrapper inner
  | .field r _ => peelMutRoot_not_wrapper r
  | .safeField r _ => peelMutRoot_not_wrapper r
  | .index r _ => peelMutRoot_not_wrapper r
  | .withFacet b _ => peelMutRoot_not_wrapper b
  | .withoutFacet b => peelMutRoot_not_wrapper b
  | .lit _ => rfl
  | .name _ => rfl
  | .binAdd _ _ => rfl
  | .methodCall _ _ _ => rfl
  | .mutMethodCall _ _ _ => rfl
  | .ifExpr _ _ _ => rfl
  | .block _ _ => rfl
  | .loopExpr _ _ _ => rfl
  | .forExpr _ _ _ _ _ => rfl
  | .lambda _ _ => rfl
  | .matchExpr _ _ _ _ => rfl

/-- `peelMutRoot` is idempotent: peeling twice equals peeling once. -/
theorem peelMutRoot_idempotent : ∀ e : Expr, peelMutRoot (peelMutRoot e) = peelMutRoot e
  | .annotated inner => peelMutRoot_idempotent inner
  | .field r _ => peelMutRoot_idempotent r
  | .safeField r _ => peelMutRoot_idempotent r
  | .index r _ => peelMutRoot_idempotent r
  | .withFacet b _ => peelMutRoot_idempotent b
  | .withoutFacet b => peelMutRoot_idempotent b
  | .lit _ => rfl
  | .name _ => rfl
  | .binAdd _ _ => rfl
  | .methodCall _ _ _ => rfl
  | .mutMethodCall _ _ _ => rfl
  | .ifExpr _ _ _ => rfl
  | .block _ _ => rfl
  | .loopExpr _ _ _ => rfl
  | .forExpr _ _ _ _ _ => rfl
  | .lambda _ _ => rfl
  | .matchExpr _ _ _ _ => rfl

/-- `extractPlacePath` finds the exact same root as `peelMutRoot`. -/
theorem extractPlacePath_root_eq_peelMutRoot : ∀ e : Expr, (extractPlacePath e).1 = peelMutRoot e
  | .annotated inner => by simpa [extractPlacePath, peelMutRoot] using extractPlacePath_root_eq_peelMutRoot inner
  | .field r _ => by simpa [extractPlacePath, peelMutRoot] using extractPlacePath_root_eq_peelMutRoot r
  | .safeField r _ => by simpa [extractPlacePath, peelMutRoot] using extractPlacePath_root_eq_peelMutRoot r
  | .index r _ => by simpa [extractPlacePath, peelMutRoot] using extractPlacePath_root_eq_peelMutRoot r
  | .withFacet b _ => by simpa [extractPlacePath, peelMutRoot] using extractPlacePath_root_eq_peelMutRoot b
  | .withoutFacet b => by simpa [extractPlacePath, peelMutRoot] using extractPlacePath_root_eq_peelMutRoot b
  | .lit _ => rfl
  | .name _ => rfl
  | .binAdd _ _ => rfl
  | .methodCall _ _ _ => rfl
  | .mutMethodCall _ _ _ => rfl
  | .ifExpr _ _ _ => rfl
  | .block _ _ => rfl
  | .loopExpr _ _ _ => rfl
  | .forExpr _ _ _ _ _ => rfl
  | .lambda _ _ => rfl
  | .matchExpr _ _ _ _ => rfl

/-- Lens round-trip law: rebuilding the extracted place path recovers the exact receiver expression. -/
theorem rebuildPlacePath_extractPlacePath :
    ∀ e : Expr, rebuildPlacePath (extractPlacePath e).1 (extractPlacePath e).2 = e
  | .annotated inner => by
    simpa [extractPlacePath, rebuildPlacePath_append, rebuildPlacePath] using
      rebuildPlacePath_extractPlacePath inner
  | .field r f => by
    simpa [extractPlacePath, rebuildPlacePath_append, rebuildPlacePath] using
      rebuildPlacePath_extractPlacePath r
  | .safeField r f => by
    simpa [extractPlacePath, rebuildPlacePath_append, rebuildPlacePath] using
      rebuildPlacePath_extractPlacePath r
  | .index r idx => by
    simpa [extractPlacePath, rebuildPlacePath_append, rebuildPlacePath] using
      rebuildPlacePath_extractPlacePath r
  | .withFacet b arg => by
    simpa [extractPlacePath, rebuildPlacePath_append, rebuildPlacePath] using
      rebuildPlacePath_extractPlacePath b
  | .withoutFacet b => by
    simpa [extractPlacePath, rebuildPlacePath_append, rebuildPlacePath] using
      rebuildPlacePath_extractPlacePath b
  | .lit _ => rfl
  | .name _ => rfl
  | .binAdd _ _ => rfl
  | .methodCall _ _ _ => rfl
  | .mutMethodCall _ _ _ => rfl
  | .ifExpr _ _ _ => rfl
  | .block _ _ => rfl
  | .loopExpr _ _ _ => rfl
  | .forExpr _ _ _ _ _ => rfl
  | .lambda _ _ => rfl
  | .matchExpr _ _ _ _ => rfl

-- ============================================================================
-- Part 4: S88 Static Checker (`mut_while_check.zed` Formal Model)
-- ============================================================================

/-- Collects all non-wildcard `initial` state variable names declared in a loop body. -/
def collectInitNames : StmtList → StateScope → StateScope
  | .nil, acc => acc
  | .cons (.initial x _) tl, acc => collectInitNames tl (addState x acc)
  | .cons _ tl, acc => collectInitNames tl acc

/-- Computes the active `StateScope` remaining after executing `ss` (applying `bind` shadowing). -/
def afterStmtsScope (st : StateScope) : StmtList → StateScope
  | .nil => st
  | .cons (.bind x _) tl => afterStmtsScope (removeVar x st) tl
  | .cons _ tl => afterStmtsScope st tl

theorem inScope_collectInitNames_mono {x : VarId} :
    ∀ (ss : StmtList) {acc : StateScope},
      inScope x acc = true → inScope x (collectInitNames ss acc) = true
  | .nil, _, h => h
  | .cons (.initial _ _) tl, _, h => inScope_collectInitNames_mono tl (inScope_addState_mono h)
  | .cons (.bind _ _) tl, _, h => inScope_collectInitNames_mono tl h
  | .cons (.primedBind _ _) tl, _, h => inScope_collectInitNames_mono tl h
  | .cons (.whileStmt _) tl, _, h => inScope_collectInitNames_mono tl h
  | .cons (.exprStmt _) tl, _, h => inScope_collectInitNames_mono tl h

/-- Single-call S88 receiver check (`step_expr` `#mutMethodCall` arm). -/
def checkMutReceiver (st : StateScope) (recv : Expr) (m : MethodId) : List MutDiag :=
  match peelMutRoot recv with
  | .name x => if inScope x st then [] else [.nonStateVar x m]
  | _ => [.nonNameReceiver m]

-- Mutual S88 checker mirroring `zed/selfhost/check/gen/mut_while_check.zed`:
-- - `loopExpr`: `inherit_outer = false` (`initial` RHS checked under `outer_st`; body under `inits`).
-- - `forExpr`: `inherit_outer = true` minus `binder`.
-- - `lambda`: resets state scope to `[]` (`∅`).
-- - `matchExpr`: shadows `armPat` in guard and body.
-- - `bind x rhs`: shadows `x` in subsequent statements; `primedBind x rhs` preserves `st`.
mutual
  /-- Checks expression `e` under active loop-state scope `st`. -/
  def checkExpr (st : StateScope) : Expr → List MutDiag
    | .lit _ => []
    | .name _ => []
    | .field r _ => checkExpr st r
    | .safeField r _ => checkExpr st r
    | .index r idx => checkExpr st r ++ checkExpr st idx
    | .annotated inner => checkExpr st inner
    | .withFacet b arg => checkExpr st b ++ checkExpr st arg
    | .withoutFacet b => checkExpr st b
    | .binAdd lhs rhs => checkExpr st lhs ++ checkExpr st rhs
    | .methodCall r _ arg => checkExpr st r ++ checkExpr st arg
    | .mutMethodCall r m arg =>
      checkMutReceiver st r m ++ checkExpr st r ++ checkExpr st arg
    | .ifExpr c t e => checkExpr st c ++ checkExpr st t ++ checkExpr st e
    | .block ss tail =>
      checkStmts st false ss ++ checkOptExpr (afterStmtsScope st ss) tail
    | .loopExpr _ ss tail =>
      let inits := collectInitNames ss []
      checkInitRhs st ss ++ checkStmts inits true ss ++
        checkOptExpr (afterStmtsScope inits ss) tail
    | .forExpr binder iter guard ss tail =>
      let fs := removeVar binder st
      let inits := collectInitNames ss fs
      checkExpr st iter ++ checkOptExpr fs guard ++ checkInitRhs fs ss ++
        checkStmts inits true ss ++ checkOptExpr (afterStmtsScope inits ss) tail
    | .lambda _ body => checkExpr [] body
    | .matchExpr scrut pat guard body =>
      let st1 := removeVar pat st
      checkExpr st scrut ++ checkOptExpr st1 guard ++ checkExpr st1 body

  /-- Checks an optional expression under `st`. -/
  def checkOptExpr (st : StateScope) : OptExpr → List MutDiag
    | .none => []
    | .some e => checkExpr st e

  /-- Checks all `initial` RHS expressions in `ss` under `outerSt`. -/
  def checkInitRhs (outerSt : StateScope) : StmtList → List MutDiag
    | .nil => []
    | .cons (.initial _ rhs) tl => checkExpr outerSt rhs ++ checkInitRhs outerSt tl
    | .cons _ tl => checkInitRhs outerSt tl

  /-- Checks statement sequence `ss` under `st`; when `skipInit = true`, skips `initial` statements. -/
  def checkStmts (st : StateScope) (skipInit : Bool) : StmtList → List MutDiag
    | .nil => []
    | .cons (.bind x rhs) tl =>
      checkExpr st rhs ++ checkStmts (removeVar x st) skipInit tl
    | .cons (.primedBind _ rhs) tl =>
      checkExpr st rhs ++ checkStmts st skipInit tl
    | .cons (.initial _ rhs) tl =>
      (if skipInit then [] else checkExpr st rhs) ++ checkStmts st skipInit tl
    | .cons (.whileStmt c) tl =>
      checkExpr st c ++ checkStmts st skipInit tl
    | .cons (.exprStmt e) tl =>
      checkExpr st e ++ checkStmts st skipInit tl
end

-- ============================================================================
-- Part 5: Structural S88 Well-Scopedness Judgment & Exact Checker Equivalence
-- ============================================================================

/-- Declarative specification of S88: every `*.` receiver peels to an active loop `initial` name. -/
def MutReceiverValid (st : StateScope) (recv : Expr) : Prop :=
  ∃ x : VarId, peelMutRoot recv = .name x ∧ inScope x st = true

theorem checkMutReceiver_nil_iff (st : StateScope) (recv : Expr) (m : MethodId) :
    checkMutReceiver st recv m = [] ↔ MutReceiverValid st recv := by
  unfold checkMutReceiver MutReceiverValid
  cases h : peelMutRoot recv with
  | name x =>
    by_cases hin : inScope x st = true
    · simp [hin]
    · have hfalse : inScope x st = false := Bool.eq_false_iff.mpr hin
      simp [hfalse]
  | _ =>
    simp

-- Mutual declarative S88 well-scopedness predicates on AST nodes.
mutual
  /-- Structural S88 well-scopedness for an expression under `st`. -/
  def S88Valid (st : StateScope) : Expr → Prop
    | .lit _ => True
    | .name _ => True
    | .field r _ => S88Valid st r
    | .safeField r _ => S88Valid st r
    | .index r idx => S88Valid st r ∧ S88Valid st idx
    | .annotated inner => S88Valid st inner
    | .withFacet b arg => S88Valid st b ∧ S88Valid st arg
    | .withoutFacet b => S88Valid st b
    | .binAdd lhs rhs => S88Valid st lhs ∧ S88Valid st rhs
    | .methodCall r _ arg => S88Valid st r ∧ S88Valid st arg
    | .mutMethodCall r _ arg =>
      MutReceiverValid st r ∧ S88Valid st r ∧ S88Valid st arg
    | .ifExpr c t e => S88Valid st c ∧ S88Valid st t ∧ S88Valid st e
    | .block ss tail =>
      S88ValidStmts st false ss ∧ S88ValidOpt (afterStmtsScope st ss) tail
    | .loopExpr _ ss tail =>
      let inits := collectInitNames ss []
      S88ValidInitRhs st ss ∧ S88ValidStmts inits true ss ∧
        S88ValidOpt (afterStmtsScope inits ss) tail
    | .forExpr binder iter guard ss tail =>
      let fs := removeVar binder st
      let inits := collectInitNames ss fs
      S88Valid st iter ∧ S88ValidOpt fs guard ∧ S88ValidInitRhs fs ss ∧
        S88ValidStmts inits true ss ∧ S88ValidOpt (afterStmtsScope inits ss) tail
    | .lambda _ body => S88Valid [] body
    | .matchExpr scrut pat guard body =>
      let st1 := removeVar pat st
      S88Valid st scrut ∧ S88ValidOpt st1 guard ∧ S88Valid st1 body

  /-- Structural S88 well-scopedness for an optional expression. -/
  def S88ValidOpt (st : StateScope) : OptExpr → Prop
    | .none => True
    | .some e => S88Valid st e

  /-- Structural S88 well-scopedness for `initial` RHS expressions under `outerSt`. -/
  def S88ValidInitRhs (outerSt : StateScope) : StmtList → Prop
    | .nil => True
    | .cons (.initial _ rhs) tl => S88Valid outerSt rhs ∧ S88ValidInitRhs outerSt tl
    | .cons _ tl => S88ValidInitRhs outerSt tl

  /-- Structural S88 well-scopedness for a statement list under `st`. -/
  def S88ValidStmts (st : StateScope) (skipInit : Bool) : StmtList → Prop
    | .nil => True
    | .cons (.bind x rhs) tl =>
      S88Valid st rhs ∧ S88ValidStmts (removeVar x st) skipInit tl
    | .cons (.primedBind _ rhs) tl =>
      S88Valid st rhs ∧ S88ValidStmts st skipInit tl
    | .cons (.initial _ rhs) tl =>
      (skipInit = true ∨ S88Valid st rhs) ∧ S88ValidStmts st skipInit tl
    | .cons (.whileStmt c) tl =>
      S88Valid st c ∧ S88ValidStmts st skipInit tl
    | .cons (.exprStmt e) tl =>
      S88Valid st e ∧ S88ValidStmts st skipInit tl
end

-- Exact Soundness and Completeness of the S88 static checker (`checkExpr st e = [] ↔ S88Valid st e`).
mutual
  /-- Soundness and completeness of `checkExpr` with respect to `S88Valid`. -/
  theorem checkExpr_nil_iff_S88Valid (st : StateScope) :
      ∀ e : Expr, checkExpr st e = [] ↔ S88Valid st e
    | .lit _ => by simp [checkExpr, S88Valid]
    | .name _ => by simp [checkExpr, S88Valid]
    | .field r _ => by
      simpa [checkExpr, S88Valid] using checkExpr_nil_iff_S88Valid st r
    | .safeField r _ => by
      simpa [checkExpr, S88Valid] using checkExpr_nil_iff_S88Valid st r
    | .index r idx => by
      simp [checkExpr, S88Valid, checkExpr_nil_iff_S88Valid st r, checkExpr_nil_iff_S88Valid st idx]
    | .annotated inner => by
      simpa [checkExpr, S88Valid] using checkExpr_nil_iff_S88Valid st inner
    | .withFacet b arg => by
      simp [checkExpr, S88Valid, checkExpr_nil_iff_S88Valid st b, checkExpr_nil_iff_S88Valid st arg]
    | .withoutFacet b => by
      simpa [checkExpr, S88Valid] using checkExpr_nil_iff_S88Valid st b
    | .binAdd lhs rhs => by
      simp [checkExpr, S88Valid, checkExpr_nil_iff_S88Valid st lhs, checkExpr_nil_iff_S88Valid st rhs]
    | .methodCall r _ arg => by
      simp [checkExpr, S88Valid, checkExpr_nil_iff_S88Valid st r, checkExpr_nil_iff_S88Valid st arg]
    | .mutMethodCall r m arg => by
      simp [checkExpr, S88Valid, checkMutReceiver_nil_iff st r m,
        checkExpr_nil_iff_S88Valid st r, checkExpr_nil_iff_S88Valid st arg]
    | .ifExpr c t e => by
      simp [checkExpr, S88Valid, checkExpr_nil_iff_S88Valid st c, checkExpr_nil_iff_S88Valid st t,
        checkExpr_nil_iff_S88Valid st e]
    | .block ss tail => by
      simp [checkExpr, S88Valid, checkStmts_nil_iff_S88ValidStmts st false ss,
        checkOptExpr_nil_iff_S88ValidOpt (afterStmtsScope st ss) tail]
    | .loopExpr _ ss tail => by
      simp [checkExpr, S88Valid, checkInitRhs_nil_iff_S88ValidInitRhs st ss,
        checkStmts_nil_iff_S88ValidStmts (collectInitNames ss []) true ss,
        checkOptExpr_nil_iff_S88ValidOpt (afterStmtsScope (collectInitNames ss []) ss) tail]
    | .forExpr binder iter guard ss tail => by
      simp [checkExpr, S88Valid, checkExpr_nil_iff_S88Valid st iter,
        checkOptExpr_nil_iff_S88ValidOpt (removeVar binder st) guard,
        checkInitRhs_nil_iff_S88ValidInitRhs (removeVar binder st) ss,
        checkStmts_nil_iff_S88ValidStmts (collectInitNames ss (removeVar binder st)) true ss,
        checkOptExpr_nil_iff_S88ValidOpt (afterStmtsScope (collectInitNames ss (removeVar binder st)) ss) tail]
    | .lambda _ body => by
      simpa [checkExpr, S88Valid] using checkExpr_nil_iff_S88Valid [] body
    | .matchExpr scrut pat guard body => by
      simp [checkExpr, S88Valid, checkExpr_nil_iff_S88Valid st scrut,
        checkOptExpr_nil_iff_S88ValidOpt (removeVar pat st) guard,
        checkExpr_nil_iff_S88Valid (removeVar pat st) body]

  /-- Soundness and completeness of `checkOptExpr` with respect to `S88ValidOpt`. -/
  theorem checkOptExpr_nil_iff_S88ValidOpt (st : StateScope) :
      ∀ oe : OptExpr, checkOptExpr st oe = [] ↔ S88ValidOpt st oe
    | .none => by simp [checkOptExpr, S88ValidOpt]
    | .some e => by
      simpa [checkOptExpr, S88ValidOpt] using checkExpr_nil_iff_S88Valid st e

  /-- Soundness and completeness of `checkInitRhs` with respect to `S88ValidInitRhs`. -/
  theorem checkInitRhs_nil_iff_S88ValidInitRhs (outerSt : StateScope) :
      ∀ ss : StmtList, checkInitRhs outerSt ss = [] ↔ S88ValidInitRhs outerSt ss
    | .nil => by simp [checkInitRhs, S88ValidInitRhs]
    | .cons (.initial _ rhs) tl => by
      simp [checkInitRhs, S88ValidInitRhs, checkExpr_nil_iff_S88Valid outerSt rhs,
        checkInitRhs_nil_iff_S88ValidInitRhs outerSt tl]
    | .cons (.bind _ _) tl => by
      simpa [checkInitRhs, S88ValidInitRhs] using checkInitRhs_nil_iff_S88ValidInitRhs outerSt tl
    | .cons (.primedBind _ _) tl => by
      simpa [checkInitRhs, S88ValidInitRhs] using checkInitRhs_nil_iff_S88ValidInitRhs outerSt tl
    | .cons (.whileStmt _) tl => by
      simpa [checkInitRhs, S88ValidInitRhs] using checkInitRhs_nil_iff_S88ValidInitRhs outerSt tl
    | .cons (.exprStmt _) tl => by
      simpa [checkInitRhs, S88ValidInitRhs] using checkInitRhs_nil_iff_S88ValidInitRhs outerSt tl

  /-- Soundness and completeness of `checkStmts` with respect to `S88ValidStmts`. -/
  theorem checkStmts_nil_iff_S88ValidStmts (st : StateScope) (skipInit : Bool) :
      ∀ ss : StmtList, checkStmts st skipInit ss = [] ↔ S88ValidStmts st skipInit ss
    | .nil => by simp [checkStmts, S88ValidStmts]
    | .cons (.bind x rhs) tl => by
      simp [checkStmts, S88ValidStmts, checkExpr_nil_iff_S88Valid st rhs,
        checkStmts_nil_iff_S88ValidStmts (removeVar x st) skipInit tl]
    | .cons (.primedBind _ rhs) tl => by
      simp [checkStmts, S88ValidStmts, checkExpr_nil_iff_S88Valid st rhs,
        checkStmts_nil_iff_S88ValidStmts st skipInit tl]
    | .cons (.initial _ rhs) tl => by
      cases skipInit
      · simp [checkStmts, S88ValidStmts,   checkExpr_nil_iff_S88Valid st rhs,
          checkStmts_nil_iff_S88ValidStmts st false tl]
      · simp [checkStmts, S88ValidStmts,
          checkStmts_nil_iff_S88ValidStmts st true tl]
    | .cons (.whileStmt c) tl => by
      simp [checkStmts, S88ValidStmts, checkExpr_nil_iff_S88Valid st c,
        checkStmts_nil_iff_S88ValidStmts st skipInit tl]
    | .cons (.exprStmt e) tl => by
      simp [checkStmts, S88ValidStmts, checkExpr_nil_iff_S88Valid st e,
        checkStmts_nil_iff_S88ValidStmts st skipInit tl]
end

-- ============================================================================
-- Part 6: Operational Semantics, Immutability, and No-Stuck-Mutation Soundness
-- ============================================================================

/-- Environment map from `VarId` to integer carrier value. -/
abbrev ValEnv := VarId → Option Int

/-- Update a `ValEnv` at key `x` with value `v`. -/
def envSet (env : ValEnv) (x : VarId) (v : Int) : ValEnv :=
  fun y => if y = x then some v else env y

/-- Clear (shadow) key `x` in a `ValEnv` (no-op for `wildVar`). -/
def envClear (env : ValEnv) (x : VarId) : ValEnv :=
  if x == wildVar then env else fun y => if y = x then none else env y

/-- Empty environment. -/
def envEmpty : ValEnv := fun _ => none

/--
  Lexical scope-exit slot merger:
  - Keys outside `orig`'s domain remain `none` (inner `initial`s never escape).
  - Keys in `orig`'s domain keep their updated value from `cur` if unshadowed, or restore `orig` if shadowed.
-/
def mergeExitSlots (orig cur : ValEnv) : ValEnv :=
  fun x =>
    match orig x with
    | none => none
    | some v0 =>
      match cur x with
      | some v1 => some v1
      | none => some v0

/-- Runtime store strictly separating immutable ordinary bindings from mutable loop `initial` slots. -/
structure Store where
  /-- Ordinary immutable bindings (`x = e`, function params, `for`/`match` binders). -/
  ord   : ValEnv
  /-- Active loop `initial` state generation slots (`initial x = e`). -/
  slots : ValEnv

/-- Exact domain alignment between static `StateScope` and runtime `Store.slots`. -/
def ExactScopeAligned (st : StateScope) (s : Store) : Prop :=
  ∀ x : VarId, (∃ v, s.slots x = some v) ↔ inScope x st = true

/-- Pure method transition function `(methodId, curVal, argVal) ↦ nextVal`. -/
def applyMethod (m : MethodId) (cur arg : Int) : Int :=
  match m with
  | 0 => cur + arg      -- e.g., `bump(d)` / `push(v)`
  | 1 => cur + 1        -- e.g., `inc()`
  | _ => cur - arg      -- e.g., `sub(d)`

/-- Evaluation outcome for the strict S88 operational semantics. -/
inductive EvalOutcome where
  | ok (val : Int) (st : Store)
  | stuckNonStateMut (diag : MutDiag)
  | outOfFuel

/-- Read a variable: active loop slot takes precedence over ordinary binding (matching lexical scope). -/
def readVar (s : Store) (x : VarId) : Int :=
  match s.slots x with
  | some v => v
  | none =>
    match s.ord x with
    | some v => v
    | none => 0

theorem exactScopeAligned_empty (ord : ValEnv) :
    ExactScopeAligned [] { ord := ord, slots := envEmpty } := by
  intro x
  simp [envEmpty, inScope]

theorem exactScopeAligned_envClear {st : StateScope} {s : Store}
    (h : ExactScopeAligned st s) (x : VarId) (ord' : ValEnv) :
    ExactScopeAligned (removeVar x st) { ord := ord', slots := envClear s.slots x } := by
  intro y
  by_cases hx : x = wildVar
  · subst hx
    simpa [envClear, removeVar] using h y
  · have hbeq : (x == wildVar) = false := beq_false_of_ne hx
    by_cases hyx : y = x
    · subst hyx
      simp [envClear, hbeq, inScope_removeVar_self hx]
    · simp only [envClear, hbeq, Bool.false_eq_true, ↓reduceIte, hyx,
        inScope_removeVar_ne hyx]
      exact h y

theorem exactScopeAligned_envSet_in_scope {st : StateScope} {s : Store}
    (h : ExactScopeAligned st s) {x : VarId} (hx : inScope x st = true) (v : Int) :
    ExactScopeAligned st { ord := s.ord, slots := envSet s.slots x v } := by
  intro y
  by_cases hyx : y = x
  · subst hyx
    simp [envSet, hx]
  · simp [envSet, hyx, h y]

theorem exactScopeAligned_addState {st : StateScope} {s : Store}
    (h : ExactScopeAligned st s) (x : VarId) (v : Int) :
    ExactScopeAligned (addState x st)
      { ord := s.ord, slots := if x == wildVar then s.slots else envSet s.slots x v } := by
  intro y
  by_cases hx : x = wildVar
  · subst hx
    simpa [addState] using h y
  · have hbeq : (x == wildVar) = false := beq_false_of_ne hx
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, addState, inScope_cons]
    by_cases hyx : y = x
    · subst hyx
      simp [envSet]
    · have hxy : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
      simp [envSet, hyx, hxy, h y]

theorem exactScopeAligned_mergeExitSlots {st : StateScope} {s : Store}
    (h : ExactScopeAligned st s) (cur : ValEnv) (ord' : ValEnv) :
    ExactScopeAligned st { ord := ord', slots := mergeExitSlots s.slots cur } := by
  intro y
  rw [← h y]
  cases hs : s.slots y with
  | none =>
    simp [mergeExitSlots, hs]
  | some v0 =>
    cases hc : cur y with
    | none => simp [mergeExitSlots, hs, hc]
    | some v1 => simp [mergeExitSlots, hs, hc]

-- Fuel-indexed strict operational semantics enforcing S88:
-- - `mutMethodCall recv m arg` checks `peelMutRoot recv`:
--   - If `.name x` and `s.slots x = some cur`, updates ONLY `s.slots` at `x` (`s.ord` untouched).
--   - If `.name x` and `s.slots x = none`, halts with `EvalOutcome.stuckNonStateMut (.nonStateVar x m)`.
--   - If non-name, halts with `EvalOutcome.stuckNonStateMut (.nonNameReceiver m)`.
-- - Every lexical block/loop/for/match restores `ord` and merges `slots` via `mergeExitSlots` on exit.
mutual
  /-- Evaluates expression `e` with fuel and strict S88 store separation. -/
  def evalExpr : Nat → Store → Expr → EvalOutcome
    | 0, _, _ => .outOfFuel
    | _ + 1, s, .lit n => .ok n s
    | _ + 1, s, .name x => .ok (readVar s x) s
    | f + 1, s, .field r _ => evalExpr f s r
    | f + 1, s, .safeField r _ => evalExpr f s r
    | f + 1, s, .index r idx =>
      match evalExpr f s r with
      | .ok rv s1 =>
        match evalExpr f s1 idx with
        | .ok iv s2 => .ok (rv + iv) s2
        | other => other
      | other => other
    | f + 1, s, .annotated inner => evalExpr f s inner
    | f + 1, s, .withFacet b arg =>
      match evalExpr f s b with
      | .ok bv s1 =>
        match evalExpr f s1 arg with
        | .ok _ s2 => .ok bv s2
        | other => other
      | other => other
    | f + 1, s, .withoutFacet b => evalExpr f s b
    | f + 1, s, .binAdd lhs rhs =>
      match evalExpr f s lhs with
      | .ok lv s1 =>
        match evalExpr f s1 rhs with
        | .ok rv s2 => .ok (lv + rv) s2
        | other => other
      | other => other
    | f + 1, s, .methodCall r m arg =>
      match evalExpr f s r with
      | .ok rv s1 =>
        match evalExpr f s1 arg with
        | .ok av s2 => .ok (applyMethod m rv av) s2
        | other => other
      | other => other
    | f + 1, s, .mutMethodCall r m arg =>
      match evalExpr f s r with
      | .ok _ s1 =>
        match evalExpr f s1 arg with
        | .ok av s2 =>
          match peelMutRoot r with
          | .name x =>
            match s2.slots x with
            | some cur =>
              let nxt := applyMethod m cur av
              .ok nxt { ord := s2.ord, slots := envSet s2.slots x nxt }
            | none => .stuckNonStateMut (.nonStateVar x m)
          | _ => .stuckNonStateMut (.nonNameReceiver m)
        | other => other
      | other => other
    | f + 1, s, .ifExpr c t e =>
      match evalExpr f s c with
      | .ok cv s1 =>
        if cv != 0 then evalExpr f s1 t else evalExpr f s1 e
      | other => other
    | f + 1, s, .block ss tail =>
      match evalStmts f s false ss with
      | .ok _ s1 =>
        match evalOptExpr f s1 tail with
        | .ok v s2 => .ok v { ord := s.ord, slots := mergeExitSlots s.slots s2.slots }
        | other => other
      | other => other
    | f + 1, s, .loopExpr _ ss tail =>
      match evalInitRhs f s ss with
      | .ok _ sAfterInit =>
        match buildInitSlots f s envEmpty ss with
        | .ok _ innerSlots =>
          let innerStore : Store := { ord := sAfterInit.ord, slots := innerSlots.slots }
          match evalStmts f innerStore true ss with
          | .ok _ sBody =>
            match evalOptExpr f sBody tail with
            | .ok v _ => .ok v { ord := s.ord, slots := sAfterInit.slots }
            | other => other
          | other => other
        | other => other
      | other => other
    | f + 1, s, .forExpr binder iter guard ss tail =>
      match evalExpr f s iter with
      | .ok iv s1 =>
        let fsStore : Store := { ord := envSet s1.ord binder iv, slots := envClear s1.slots binder }
        match evalOptExpr f fsStore guard with
        | .ok _ s2 =>
          match buildInitSlots f s2 s2.slots ss with
          | .ok _ s3 =>
            match evalStmts f s3 true ss with
            | .ok _ s4 =>
              match evalOptExpr f s4 tail with
              | .ok v s5 => .ok v { ord := s.ord, slots := mergeExitSlots s1.slots s5.slots }
              | other => other
            | other => other
          | other => other
        | other => other
      | other => other
    | _ + 1, s, .lambda _ _ =>
      .ok 0 s
    | f + 1, s, .matchExpr scrut pat guard body =>
      match evalExpr f s scrut with
      | .ok sv s1 =>
        let armStore : Store := { ord := envSet s1.ord pat sv, slots := envClear s1.slots pat }
        match evalOptExpr f armStore guard with
        | .ok _ s2 =>
          match evalExpr f s2 body with
          | .ok v s3 => .ok v { ord := s.ord, slots := mergeExitSlots s1.slots s3.slots }
          | other => other
        | other => other
      | other => other

  /-- Evaluates an optional expression. -/
  def evalOptExpr : Nat → Store → OptExpr → EvalOutcome
    | 0, _, _ => .outOfFuel
    | _ + 1, s, .none => .ok 0 s
    | f + 1, s, .some e => evalExpr f s e

  /-- Evaluates `initial` RHS expressions in outer scope. -/
  def evalInitRhs : Nat → Store → StmtList → EvalOutcome
    | 0, _, _ => .outOfFuel
    | _ + 1, s, .nil => .ok 0 s
    | f + 1, s, .cons (.initial _ rhs) tl =>
      match evalExpr f s rhs with
      | .ok _ s1 => evalInitRhs f s1 tl
      | other => other
    | f + 1, s, .cons _ tl => evalInitRhs f s tl

  /-- Evaluates `initial` statements to populate the loop's initial-state generation slots. -/
  def buildInitSlots : Nat → Store → ValEnv → StmtList → EvalOutcome
    | 0, _, _, _ => .outOfFuel
    | _ + 1, s, acc, .nil => .ok 0 { ord := s.ord, slots := acc }
    | f + 1, s, acc, .cons (.initial x rhs) tl =>
      match evalExpr f s rhs with
      | .ok v s1 =>
        let acc1 := if x == wildVar then acc else envSet acc x v
        buildInitSlots f s1 acc1 tl
      | other => other
    | f + 1, s, acc, .cons _ tl => buildInitSlots f s acc tl

  /-- Evaluates statement sequence `ss`; when `skipInit = true`, skips `initial` statements. -/
  def evalStmts : Nat → Store → Bool → StmtList → EvalOutcome
    | 0, _, _, _ => .outOfFuel
    | _ + 1, s, _, .nil => .ok 0 s
    | f + 1, s, skipInit, .cons (.bind x rhs) tl =>
      match evalExpr f s rhs with
      | .ok v s1 =>
        let s2 : Store := { ord := envSet s1.ord x v, slots := envClear s1.slots x }
        evalStmts f s2 skipInit tl
      | other => other
    | f + 1, s, skipInit, .cons (.primedBind x rhs) tl =>
      match evalExpr f s rhs with
      | .ok v s1 =>
        let slots' := match s1.slots x with
          | some _ => envSet s1.slots x v
          | none => s1.slots
        evalStmts f { ord := s1.ord, slots := slots' } skipInit tl
      | other => other
    | f + 1, s, skipInit, .cons (.initial _ rhs) tl =>
      if skipInit then
        evalStmts f s true tl
      else
        match evalExpr f s rhs with
        | .ok _ s1 => evalStmts f s1 false tl
        | other => other
    | f + 1, s, skipInit, .cons (.whileStmt c) tl =>
      match evalExpr f s c with
      | .ok _ s1 => evalStmts f s1 skipInit tl
      | other => other
    | f + 1, s, skipInit, .cons (.exprStmt e) tl =>
      match evalExpr f s e with
      | .ok _ s1 => evalStmts f s1 skipInit tl
      | other => other
end

/-- Evaluates a lambda body invoked with argument `argVal` under empty loop-state slots (`slots = envEmpty`). -/
def evalLambdaApply (fuel : Nat) (capturedOrd : ValEnv) (param : VarId) (body : Expr) (argVal : Int) :
    EvalOutcome :=
  evalExpr fuel { ord := envSet capturedOrd param argVal, slots := envEmpty } body

/--
  Buggy pre-S88 evaluator for `mutMethodCall` that falls back to mutating `s.ord` in place
  when `s.slots x = none`. Used in Negative Control 1 to prove S88 prevents silent clobbering
  of ordinary immutable bindings.
-/
def evalMutCallUnguarded (s : Store) (r : Expr) (m : MethodId) (argVal : Int) : Store :=
  match peelMutRoot r with
  | .name x =>
    match s.slots x with
    | some cur => { ord := s.ord, slots := envSet s.slots x (applyMethod m cur argVal) }
    | none =>
      match s.ord x with
      | some cur => { ord := envSet s.ord x (applyMethod m cur argVal), slots := s.slots }
      | none => s
  | _ => s

-- ============================================================================
-- Part 7: Core Dynamic Soundness Proofs (Progress, Immutability, Scope Preservation)
-- ============================================================================

/--
  Combined dynamic invariant proved simultaneously by induction on `fuel`:
  1. **No Stuck Non-State Mutation**: Under `S88Valid st e` and `ExactScopeAligned st s`,
     evaluation never produces `EvalOutcome.stuckNonStateMut`.
  2. **Ordinary-Binding Immutability**: For `evalExpr`, `s'.ord = s.ord`.
  3. **Exclusive Loop-State Mutation & Domain Preservation**:
     `ExactScopeAligned st s'` is preserved (and `ExactScopeAligned (afterStmtsScope st ss) s'`
     holds after `evalStmts`).
-/
theorem eval_soundness_bundle :
    ∀ fuel : Nat,
      (∀ (st : StateScope) (s : Store) (e : Expr),
        S88Valid st e → ExactScopeAligned st s →
        (∀ d, evalExpr fuel s e ≠ .stuckNonStateMut d) ∧
        (∀ v s', evalExpr fuel s e = .ok v s' →
          s'.ord = s.ord ∧ ExactScopeAligned st s')) ∧
      (∀ (st : StateScope) (s : Store) (oe : OptExpr),
        S88ValidOpt st oe → ExactScopeAligned st s →
        (∀ d, evalOptExpr fuel s oe ≠ .stuckNonStateMut d) ∧
        (∀ v s', evalOptExpr fuel s oe = .ok v s' →
          s'.ord = s.ord ∧ ExactScopeAligned st s')) ∧
      (∀ (outerSt : StateScope) (s : Store) (ss : StmtList),
        S88ValidInitRhs outerSt ss → ExactScopeAligned outerSt s →
        (∀ d, evalInitRhs fuel s ss ≠ .stuckNonStateMut d) ∧
        (∀ v s', evalInitRhs fuel s ss = .ok v s' →
          s'.ord = s.ord ∧ ExactScopeAligned outerSt s')) ∧
      (∀ (outerSt accSt : StateScope) (s : Store) (acc : ValEnv) (ss : StmtList),
        S88ValidInitRhs outerSt ss → ExactScopeAligned outerSt s →
        ExactScopeAligned accSt { ord := s.ord, slots := acc } →
        (∀ d, buildInitSlots fuel s acc ss ≠ .stuckNonStateMut d) ∧
        (∀ v s', buildInitSlots fuel s acc ss = .ok v s' →
          s'.ord = s.ord ∧ ExactScopeAligned (collectInitNames ss accSt) s')) ∧
      (∀ (st : StateScope) (s : Store) (skipInit : Bool) (ss : StmtList),
        S88ValidStmts st skipInit ss → ExactScopeAligned st s →
        (∀ d, evalStmts fuel s skipInit ss ≠ .stuckNonStateMut d) ∧
        (∀ v s', evalStmts fuel s skipInit ss = .ok v s' →
          ExactScopeAligned (afterStmtsScope st ss) s')) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · intro _ _ _ _ _
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · intro _ _ _ _ _
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · intro _ _ _ _ _ _ _ _
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · intro _ _ _ _ _ _
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | succ f ih =>
    rcases ih with ⟨ihE, ihO, ihI, ihB, ihS⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    -- 1. evalExpr (f + 1)
    · intro st s e hval halign
      cases e with
      | lit n =>
        exact ⟨(fun _ h => by cases h), (fun v s' h => by cases h; exact ⟨rfl, halign⟩)⟩
      | name x =>
        exact ⟨(fun _ h => by cases h), (fun v s' h => by cases h; exact ⟨rfl, halign⟩)⟩
      | field r _ =>
        exact ihE st s r hval halign
      | safeField r _ =>
        exact ihE st s r hval halign
      | index r idx =>
        rcases hval with ⟨hr, hi⟩
        have ⟨hns1, hok1⟩ := ihE st s r hr halign
        cases h1 : evalExpr f s r with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok rv s1 =>
          have ⟨hord1, hal1⟩ := hok1 rv s1 h1
          have ⟨hns2, hok2⟩ := ihE st s1 idx hi hal1
          cases h2 : evalExpr f s1 idx with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalExpr, h1, h2] at h),
                   (fun _ _ h => by simp [evalExpr, h1, h2] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns2 d h2)
          | ok iv s2 =>
            have ⟨hord2, hal2⟩ := hok2 iv s2 h2
            refine ⟨(fun _ h => by simp [evalExpr, h1, h2] at h), ?_⟩
            intro v s' h
            simp [evalExpr, h1, h2] at h
            rcases h with ⟨_, rfl⟩
            exact ⟨hord2.trans hord1, hal2⟩
      | annotated inner =>
        exact ihE st s inner hval halign
      | withFacet b arg =>
        rcases hval with ⟨hb, ha⟩
        have ⟨hns1, hok1⟩ := ihE st s b hb halign
        cases h1 : evalExpr f s b with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok bv s1 =>
          have ⟨hord1, hal1⟩ := hok1 bv s1 h1
          have ⟨hns2, hok2⟩ := ihE st s1 arg ha hal1
          cases h2 : evalExpr f s1 arg with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalExpr, h1, h2] at h),
                   (fun _ _ h => by simp [evalExpr, h1, h2] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns2 d h2)
          | ok av s2 =>
            have ⟨hord2, hal2⟩ := hok2 av s2 h2
            refine ⟨(fun _ h => by simp [evalExpr, h1, h2] at h), ?_⟩
            intro v s' h
            simp [evalExpr, h1, h2] at h
            rcases h with ⟨_, rfl⟩
            exact ⟨hord2.trans hord1, hal2⟩
      | withoutFacet b =>
        exact ihE st s b hval halign
      | binAdd lhs rhs =>
        rcases hval with ⟨hl, hr⟩
        have ⟨hns1, hok1⟩ := ihE st s lhs hl halign
        cases h1 : evalExpr f s lhs with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok lv s1 =>
          have ⟨hord1, hal1⟩ := hok1 lv s1 h1
          have ⟨hns2, hok2⟩ := ihE st s1 rhs hr hal1
          cases h2 : evalExpr f s1 rhs with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalExpr, h1, h2] at h),
                   (fun _ _ h => by simp [evalExpr, h1, h2] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns2 d h2)
          | ok rv s2 =>
            have ⟨hord2, hal2⟩ := hok2 rv s2 h2
            refine ⟨(fun _ h => by simp [evalExpr, h1, h2] at h), ?_⟩
            intro v s' h
            simp [evalExpr, h1, h2] at h
            rcases h with ⟨_, rfl⟩
            exact ⟨hord2.trans hord1, hal2⟩
      | methodCall r m arg =>
        rcases hval with ⟨hr, ha⟩
        have ⟨hns1, hok1⟩ := ihE st s r hr halign
        cases h1 : evalExpr f s r with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok rv s1 =>
          have ⟨hord1, hal1⟩ := hok1 rv s1 h1
          have ⟨hns2, hok2⟩ := ihE st s1 arg ha hal1
          cases h2 : evalExpr f s1 arg with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalExpr, h1, h2] at h),
                   (fun _ _ h => by simp [evalExpr, h1, h2] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns2 d h2)
          | ok av s2 =>
            have ⟨hord2, hal2⟩ := hok2 av s2 h2
            refine ⟨(fun _ h => by simp [evalExpr, h1, h2] at h), ?_⟩
            intro v s' h
            simp [evalExpr, h1, h2] at h
            rcases h with ⟨_, rfl⟩
            exact ⟨hord2.trans hord1, hal2⟩
      | mutMethodCall r m arg =>
        rcases hval with ⟨⟨x, hpeel, hxin⟩, hr, ha⟩
        have ⟨hns1, hok1⟩ := ihE st s r hr halign
        cases h1 : evalExpr f s r with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok rv s1 =>
          have ⟨hord1, hal1⟩ := hok1 rv s1 h1
          have ⟨hns2, hok2⟩ := ihE st s1 arg ha hal1
          cases h2 : evalExpr f s1 arg with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalExpr, h1, h2] at h),
                   (fun _ _ h => by simp [evalExpr, h1, h2] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns2 d h2)
          | ok av s2 =>
            have ⟨hord2, hal2⟩ := hok2 av s2 h2
            have ⟨cur, hslot⟩ := (hal2 x).mpr hxin
            refine ⟨?_, ?_⟩
            · intro d h
              simp [evalExpr, h1, h2, hpeel, hslot] at h
            · intro v s' h
              simp [evalExpr, h1, h2, hpeel, hslot] at h
              rcases h with ⟨_, rfl⟩
              exact ⟨hord2.trans hord1, exactScopeAligned_envSet_in_scope hal2 hxin _⟩
      | ifExpr c t e =>
        rcases hval with ⟨hc, ht, he⟩
        have ⟨hns1, hok1⟩ := ihE st s c hc halign
        cases h1 : evalExpr f s c with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok cv s1 =>
          have ⟨hord1, hal1⟩ := hok1 cv s1 h1
          by_cases hcv : (cv != 0) = true
          · have ⟨hns2, hok2⟩ := ihE st s1 t ht hal1
            refine ⟨(fun d h => by simp [evalExpr, h1, hcv] at h; exact hns2 d h), ?_⟩
            intro v s' h
            simp [evalExpr, h1, hcv] at h
            have ⟨hord2, hal2⟩ := hok2 v s' h
            exact ⟨hord2.trans hord1, hal2⟩
          · have hcvf : (cv != 0) = false := Bool.eq_false_iff.mpr hcv
            have ⟨hns2, hok2⟩ := ihE st s1 e he hal1
            refine ⟨(fun d h => by simp [evalExpr, h1, hcvf] at h; exact hns2 d h), ?_⟩
            intro v s' h
            simp [evalExpr, h1, hcvf] at h
            have ⟨hord2, hal2⟩ := hok2 v s' h
            exact ⟨hord2.trans hord1, hal2⟩
      | block ss tail =>
        rcases hval with ⟨hss, htail⟩
        have ⟨hns1, hok1⟩ := ihS st s false ss hss halign
        cases h1 : evalStmts f s false ss with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok _ s1 =>
          have hal1 := hok1 _ s1 h1
          have ⟨hns2, _⟩ := ihO (afterStmtsScope st ss) s1 tail htail hal1
          cases h2 : evalOptExpr f s1 tail with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalExpr, h1, h2] at h),
                   (fun _ _ h => by simp [evalExpr, h1, h2] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns2 d h2)
          | ok v s2 =>
            refine ⟨(fun _ h => by simp [evalExpr, h1, h2] at h), ?_⟩
            intro v' s' h
            simp [evalExpr, h1, h2] at h
            rcases h with ⟨_, rfl⟩
            exact ⟨rfl, exactScopeAligned_mergeExitSlots halign s2.slots s.ord⟩
      | loopExpr _ ss tail =>
        rcases hval with ⟨hinit, hbody, htail⟩
        have ⟨hns1, hok1⟩ := ihI st s ss hinit halign
        cases h1 : evalInitRhs f s ss with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok _ sAfterInit =>
          have ⟨_, hal1⟩ := hok1 _ sAfterInit h1
          have ⟨hns2, hok2⟩ := ihB st [] s envEmpty ss hinit halign (exactScopeAligned_empty s.ord)
          cases h2 : buildInitSlots f s envEmpty ss with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalExpr, h1, h2] at h),
                   (fun _ _ h => by simp [evalExpr, h1, h2] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns2 d h2)
          | ok _ innerSlots =>
            have ⟨_, halInner⟩ := hok2 _ innerSlots h2
            have halInner' : ExactScopeAligned (collectInitNames ss [])
                { ord := sAfterInit.ord, slots := innerSlots.slots } := by
              intro x; exact halInner x
            have ⟨hns3, hok3⟩ := ihS (collectInitNames ss [])
              { ord := sAfterInit.ord, slots := innerSlots.slots } true ss hbody halInner'
            cases h3 : evalStmts f { ord := sAfterInit.ord, slots := innerSlots.slots } true ss with
            | outOfFuel =>
              exact ⟨(fun _ h => by simp [evalExpr, h1, h2, h3] at h),
                     (fun _ _ h => by simp [evalExpr, h1, h2, h3] at h)⟩
            | stuckNonStateMut d => exact False.elim (hns3 d h3)
            | ok _ sBody =>
              have halBody := hok3 _ sBody h3
              have ⟨hns4, _⟩ := ihO (afterStmtsScope (collectInitNames ss []) ss) sBody tail htail halBody
              cases h4 : evalOptExpr f sBody tail with
              | outOfFuel =>
                exact ⟨(fun _ h => by simp [evalExpr, h1, h2, h3, h4] at h),
                       (fun _ _ h => by simp [evalExpr, h1, h2, h3, h4] at h)⟩
              | stuckNonStateMut d => exact False.elim (hns4 d h4)
              | ok v _ =>
                refine ⟨(fun _ h => by simp [evalExpr, h1, h2, h3, h4] at h), ?_⟩
                intro v' s' h
                simp [evalExpr, h1, h2, h3, h4] at h
                rcases h with ⟨_, rfl⟩
                exact ⟨rfl, hal1⟩
      | forExpr binder iter guard ss tail =>
        rcases hval with ⟨hiter, hguard, hinit, hbody, htail⟩
        have ⟨hns1, hok1⟩ := ihE st s iter hiter halign
        cases h1 : evalExpr f s iter with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok iv s1 =>
          have ⟨_, hal1⟩ := hok1 iv s1 h1
          let fsStore : Store := { ord := envSet s1.ord binder iv, slots := envClear s1.slots binder }
          have halFs : ExactScopeAligned (removeVar binder st) fsStore :=
            exactScopeAligned_envClear hal1 binder (envSet s1.ord binder iv)
          have ⟨hns2, hok2⟩ := ihO (removeVar binder st) fsStore guard hguard halFs
          cases h2 : evalOptExpr f fsStore guard with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalExpr, h1, fsStore, h2] at h),
                   (fun _ _ h => by simp [evalExpr, h1, fsStore, h2] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns2 d h2)
          | ok _ s2 =>
            have ⟨_, hal2⟩ := hok2 _ s2 h2
            have ⟨hns3, hok3⟩ := ihB (removeVar binder st) (removeVar binder st)
              s2 s2.slots ss hinit hal2 hal2
            cases h3 : buildInitSlots f s2 s2.slots ss with
            | outOfFuel =>
              exact ⟨(fun _ h => by simp [evalExpr, h1, fsStore, h2, h3] at h),
                     (fun _ _ h => by simp [evalExpr, h1, fsStore, h2, h3] at h)⟩
            | stuckNonStateMut d => exact False.elim (hns3 d h3)
            | ok _ s3 =>
              have ⟨_, hal3⟩ := hok3 _ s3 h3
              have ⟨hns4, hok4⟩ := ihS (collectInitNames ss (removeVar binder st)) s3 true ss hbody hal3
              cases h4 : evalStmts f s3 true ss with
              | outOfFuel =>
                exact ⟨(fun _ h => by simp [evalExpr, h1, fsStore, h2, h3, h4] at h),
                       (fun _ _ h => by simp [evalExpr, h1, fsStore, h2, h3, h4] at h)⟩
              | stuckNonStateMut d => exact False.elim (hns4 d h4)
              | ok _ s4 =>
                have hal4 := hok4 _ s4 h4
                have ⟨hns5, _⟩ := ihO (afterStmtsScope (collectInitNames ss (removeVar binder st)) ss)
                  s4 tail htail hal4
                cases h5 : evalOptExpr f s4 tail with
                | outOfFuel =>
                  exact ⟨(fun _ h => by simp [evalExpr, h1, fsStore, h2, h3, h4, h5] at h),
                         (fun _ _ h => by simp [evalExpr, h1, fsStore, h2, h3, h4, h5] at h)⟩
                | stuckNonStateMut d => exact False.elim (hns5 d h5)
                | ok v s5 =>
                  refine ⟨(fun _ h => by simp [evalExpr, h1, fsStore, h2, h3, h4, h5] at h), ?_⟩
                  intro v' s' h
                  simp [evalExpr, h1, fsStore, h2, h3, h4, h5] at h
                  rcases h with ⟨_, rfl⟩
                  exact ⟨rfl, exactScopeAligned_mergeExitSlots hal1 s5.slots s.ord⟩
      | lambda _ _ =>
        exact ⟨(fun _ h => by cases h), (fun v s' h => by cases h; exact ⟨rfl, halign⟩)⟩
      | matchExpr scrut pat guard body =>
        rcases hval with ⟨hscrut, hguard, hbody⟩
        have ⟨hns1, hok1⟩ := ihE st s scrut hscrut halign
        cases h1 : evalExpr f s scrut with
        | outOfFuel =>
          exact ⟨(fun _ h => by simp [evalExpr, h1] at h),
                 (fun _ _ h => by simp [evalExpr, h1] at h)⟩
        | stuckNonStateMut d => exact False.elim (hns1 d h1)
        | ok sv s1 =>
          have ⟨_, hal1⟩ := hok1 sv s1 h1
          let armStore : Store := { ord := envSet s1.ord pat sv, slots := envClear s1.slots pat }
          have halArm : ExactScopeAligned (removeVar pat st) armStore :=
            exactScopeAligned_envClear hal1 pat (envSet s1.ord pat sv)
          have ⟨hns2, hok2⟩ := ihO (removeVar pat st) armStore guard hguard halArm
          cases h2 : evalOptExpr f armStore guard with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalExpr, h1, armStore, h2] at h),
                   (fun _ _ h => by simp [evalExpr, h1, armStore, h2] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns2 d h2)
          | ok _ s2 =>
            have ⟨_, hal2⟩ := hok2 _ s2 h2
            have ⟨hns3, _⟩ := ihE (removeVar pat st) s2 body hbody hal2
            cases h3 : evalExpr f s2 body with
            | outOfFuel =>
              exact ⟨(fun _ h => by simp [evalExpr, h1, armStore, h2, h3] at h),
                     (fun _ _ h => by simp [evalExpr, h1, armStore, h2, h3] at h)⟩
            | stuckNonStateMut d => exact False.elim (hns3 d h3)
            | ok v s3 =>
              refine ⟨(fun _ h => by simp [evalExpr, h1, armStore, h2, h3] at h), ?_⟩
              intro v' s' h
              simp [evalExpr, h1, armStore, h2, h3] at h
              rcases h with ⟨_, rfl⟩
              exact ⟨rfl, exactScopeAligned_mergeExitSlots hal1 s3.slots s.ord⟩
    -- 2. evalOptExpr (f + 1)
    · intro st s oe hval halign
      cases oe with
      | none =>
        exact ⟨(fun _ h => by cases h), (fun v s' h => by cases h; exact ⟨rfl, halign⟩)⟩
      | some e =>
        exact ihE st s e hval halign
    -- 3. evalInitRhs (f + 1)
    · intro outerSt s ss hval halign
      cases ss with
      | nil =>
        exact ⟨(fun _ h => by cases h), (fun v s' h => by cases h; exact ⟨rfl, halign⟩)⟩
      | cons hd tl =>
        cases hd with
        | initial _ rhs =>
          rcases hval with ⟨hrhs, htl⟩
          have ⟨hns1, hok1⟩ := ihE outerSt s rhs hrhs halign
          cases h1 : evalExpr f s rhs with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalInitRhs, h1] at h),
                   (fun _ _ h => by simp [evalInitRhs, h1] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns1 d h1)
          | ok rv s1 =>
            have ⟨hord1, hal1⟩ := hok1 rv s1 h1
            have ⟨hns2, hok2⟩ := ihI outerSt s1 tl htl hal1
            refine ⟨(fun d h => by simp [evalInitRhs, h1] at h; exact hns2 d h), ?_⟩
            intro v s' h
            simp [evalInitRhs, h1] at h
            have ⟨hord2, hal2⟩ := hok2 v s' h
            exact ⟨hord2.trans hord1, hal2⟩
        | bind _ _ => exact ihI outerSt s tl hval halign
        | primedBind _ _ => exact ihI outerSt s tl hval halign
        | whileStmt _ => exact ihI outerSt s tl hval halign
        | exprStmt _ => exact ihI outerSt s tl hval halign
    -- 4. buildInitSlots (f + 1)
    · intro outerSt accSt s acc ss hval halign hacc
      cases ss with
      | nil =>
        refine ⟨(fun _ h => by cases h), ?_⟩
        intro v s' h
        cases h
        exact ⟨rfl, hacc⟩
      | cons hd tl =>
        cases hd with
        | initial x rhs =>
          rcases hval with ⟨hrhs, htl⟩
          have ⟨hns1, hok1⟩ := ihE outerSt s rhs hrhs halign
          cases h1 : evalExpr f s rhs with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [buildInitSlots, h1] at h),
                   (fun _ _ h => by simp [buildInitSlots, h1] at h)⟩
          | stuckNonStateMut d => exact False.elim (hns1 d h1)
          | ok rv s1 =>
            have ⟨hord1, hal1⟩ := hok1 rv s1 h1
            let acc1 := if x == wildVar then acc else envSet acc x rv
            have hacc1 : ExactScopeAligned (addState x accSt) { ord := s1.ord, slots := acc1 } := by
              have htmp := exactScopeAligned_addState hacc x rv
              intro y; exact htmp y
            have ⟨hns2, hok2⟩ := ihB outerSt (addState x accSt) s1 acc1 tl htl hal1 hacc1
            refine ⟨(fun d h => by simp only [buildInitSlots, h1] at h; exact hns2 d h), ?_⟩
            intro v s' h
            simp only [buildInitSlots, h1] at h
            have ⟨hord2, hal2⟩ := hok2 v s' h
            exact ⟨hord2.trans hord1, hal2⟩
        | bind _ _ => exact ihB outerSt accSt s acc tl hval halign hacc
        | primedBind _ _ => exact ihB outerSt accSt s acc tl hval halign hacc
        | whileStmt _ => exact ihB outerSt accSt s acc tl hval halign hacc
        | exprStmt _ => exact ihB outerSt accSt s acc tl hval halign hacc
    -- 5. evalStmts (f + 1)
    · intro st s skipInit ss hval halign
      cases ss with
      | nil =>
        exact ⟨(fun _ h => by cases h), (fun v s' h => by cases h; exact halign)⟩
      | cons hd tl =>
        cases hd with
        | bind x rhs =>
          rcases hval with ⟨hrhs, htl⟩
          have ⟨hns1, hok1⟩ := ihE st s rhs hrhs halign
          cases h1 : evalExpr f s rhs with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalStmts, h1] at h),
                   (fun _ _ h => by simp [evalStmts, h1] at h)⟩
          | stuckNonStateMut d' => exact False.elim (hns1 d' h1)
          | ok rv s1 =>
            have ⟨_, hal1⟩ := hok1 rv s1 h1
            have hal2 := exactScopeAligned_envClear hal1 x (envSet s1.ord x rv)
            have ⟨hns2, hok2⟩ := ihS (removeVar x st)
              { ord := envSet s1.ord x rv, slots := envClear s1.slots x } skipInit tl htl hal2
            refine ⟨(fun d h => by simp [evalStmts, h1] at h; exact hns2 d h), ?_⟩
            intro v s' h
            simp [evalStmts, h1] at h
            exact hok2 v s' h
        | primedBind x rhs =>
          rcases hval with ⟨hrhs, htl⟩
          have ⟨hns1, hok1⟩ := ihE st s rhs hrhs halign
          cases h1 : evalExpr f s rhs with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalStmts, h1] at h),
                   (fun _ _ h => by simp [evalStmts, h1] at h)⟩
          | stuckNonStateMut d' => exact False.elim (hns1 d' h1)
          | ok rv s1 =>
            have ⟨_, hal1⟩ := hok1 rv s1 h1
            have hal2 : ExactScopeAligned st
                { ord := s1.ord,
                  slots := match s1.slots x with | some _ => envSet s1.slots x rv | none => s1.slots } := by
              cases hsx : s1.slots x with
              | none => exact hal1
              | some cur =>
                have hxin : inScope x st = true := (hal1 x).mp ⟨cur, hsx⟩
                exact exactScopeAligned_envSet_in_scope hal1 hxin rv
            have ⟨hns2, hok2⟩ := ihS st _ skipInit tl htl hal2
            refine ⟨(fun d h => by simp [evalStmts, h1] at h; exact hns2 d h), ?_⟩
            intro v s' h
            simp [evalStmts, h1] at h
            exact hok2 v s' h
        | initial _ rhs =>
          rcases hval with ⟨hskipOrRhs, htl⟩
          cases skipInit with
          | true =>
            exact ihS st s true tl htl halign
          | false =>
            have hrhs : S88Valid st rhs := by
              rcases hskipOrRhs with hbot | hr
              · cases hbot
              · exact hr
            have ⟨hns1, hok1⟩ := ihE st s rhs hrhs halign
            cases h1 : evalExpr f s rhs with
            | outOfFuel =>
              exact ⟨(fun _ h => by simp [evalStmts, h1] at h),
                     (fun _ _ h => by simp [evalStmts, h1] at h)⟩
            | stuckNonStateMut d' => exact False.elim (hns1 d' h1)
            | ok rv s1 =>
              have ⟨_, hal1⟩ := hok1 rv s1 h1
              have ⟨hns2, hok2⟩ := ihS st s1 false tl htl hal1
              refine ⟨(fun d h => by simp [evalStmts, h1] at h; exact hns2 d h), ?_⟩
              intro v s' h
              simp [evalStmts, h1] at h
              exact hok2 v s' h
        | whileStmt c =>
          rcases hval with ⟨hc, htl⟩
          have ⟨hns1, hok1⟩ := ihE st s c hc halign
          cases h1 : evalExpr f s c with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalStmts, h1] at h),
                   (fun _ _ h => by simp [evalStmts, h1] at h)⟩
          | stuckNonStateMut d' => exact False.elim (hns1 d' h1)
          | ok cv s1 =>
            have ⟨_, hal1⟩ := hok1 cv s1 h1
            have ⟨hns2, hok2⟩ := ihS st s1 skipInit tl htl hal1
            refine ⟨(fun d h => by simp [evalStmts, h1] at h; exact hns2 d h), ?_⟩
            intro v s' h
            simp [evalStmts, h1] at h
            exact hok2 v s' h
        | exprStmt e =>
          rcases hval with ⟨he, htl⟩
          have ⟨hns1, hok1⟩ := ihE st s e he halign
          cases h1 : evalExpr f s e with
          | outOfFuel =>
            exact ⟨(fun _ h => by simp [evalStmts, h1] at h),
                   (fun _ _ h => by simp [evalStmts, h1] at h)⟩
          | stuckNonStateMut d' => exact False.elim (hns1 d' h1)
          | ok ev s1 =>
            have ⟨_, hal1⟩ := hok1 ev s1 h1
            have ⟨hns2, hok2⟩ := ihS st s1 skipInit tl htl hal1
            refine ⟨(fun d h => by simp [evalStmts, h1] at h; exact hns2 d h), ?_⟩
            intro v s' h
            simp [evalStmts, h1] at h
            exact hok2 v s' h

/-- **S88 Progress**: Any S88-checked expression never gets stuck on a non-state `*.` mutation. -/
theorem s88_no_stuck_non_state_mut {fuel : Nat} {st : StateScope} {s : Store} {e : Expr}
    (hchk : checkExpr st e = []) (halign : ExactScopeAligned st s) (d : MutDiag) :
    evalExpr fuel s e ≠ .stuckNonStateMut d :=
  ((eval_soundness_bundle fuel).1 st s e
    ((checkExpr_nil_iff_S88Valid st e).mp hchk) halign).1 d

/-- **Ordinary-Binding Immutability**: Evaluating any S88-checked expression leaves `s.ord` identical. -/
theorem s88_ordinary_bindings_immutable {fuel : Nat} {st : StateScope} {s : Store} {e : Expr}
    {v : Int} {s' : Store}
    (hchk : checkExpr st e = []) (halign : ExactScopeAligned st s)
    (heval : evalExpr fuel s e = .ok v s') :
    s'.ord = s.ord :=
  (((eval_soundness_bundle fuel).1 st s e
    ((checkExpr_nil_iff_S88Valid st e).mp hchk) halign).2 v s' heval).1

/--
  **Exclusive Loop-State Mutation**: After evaluating an S88-checked expression, every variable `k`
  outside `st` has `s'.slots k = none` (only declared loop `initial` state bindings can be mutated).
-/
theorem s88_non_state_slots_untouched {fuel : Nat} {st : StateScope} {s : Store} {e : Expr}
    {v : Int} {s' : Store}
    (hchk : checkExpr st e = []) (halign : ExactScopeAligned st s)
    (heval : evalExpr fuel s e = .ok v s')
    {k : VarId} (hk : inScope k st = false) :
    s'.slots k = none := by
  have hal' := (((eval_soundness_bundle fuel).1 st s e
    ((checkExpr_nil_iff_S88Valid st e).mp hchk) halign).2 v s' heval).2
  cases hsk : s'.slots k with
  | none => rfl
  | some val =>
    have hin : inScope k st = true := (hal' k).mp ⟨val, hsk⟩
    rw [hk] at hin
    cases hin

/-- **Lambda Boundary Isolation**: Invoking a S88-checked lambda body never gets stuck and never mutates `ord`. -/
theorem s88_lambda_body_sound {fuel : Nat} {st : StateScope} {param : VarId} {body : Expr}
    {capturedOrd : ValEnv} {argVal : Int}
    (hchk : checkExpr st (.lambda param body) = []) :
    (∀ d, evalLambdaApply fuel capturedOrd param body argVal ≠ .stuckNonStateMut d) ∧
    (∀ v s', evalLambdaApply fuel capturedOrd param body argVal = .ok v s' →
      s'.ord = envSet capturedOrd param argVal ∧ ∀ k, s'.slots k = none) := by
  have hbody : checkExpr [] body = [] := hchk
  have halign : ExactScopeAligned [] { ord := envSet capturedOrd param argVal, slots := envEmpty } :=
    exactScopeAligned_empty _
  refine ⟨fun d => s88_no_stuck_non_state_mut hbody halign d, ?_⟩
  intro v s' hev
  refine ⟨s88_ordinary_bindings_immutable hbody halign hev, ?_⟩
  intro k
  exact s88_non_state_slots_untouched hbody halign hev (inScope_nil k)

-- ============================================================================
-- Part 8: Master Soundness Theorem
-- ============================================================================

/--
  **Master Soundness Theorem (`S88` — `x*.m()` Restricted Exclusively to Loop `initial` State)**:
  Combines:
  1. Receiver root-peeling idempotence & lens round-trip fidelity,
  2. Exact equivalence between the S88 static checker and declarative well-scopedness,
  3. Dynamic progress (zero `stuckNonStateMut` runtime errors),
  4. Ordinary-binding immutability (`s'.ord = s.ord`),
  5. Exclusive loop-state mutation (`inScope k st = false → s'.slots k = none`), and
  6. Lambda closure-boundary isolation.
-/
theorem star_mut_loop_state_only_master_soundness :
    (∀ e : Expr, peelMutRoot (peelMutRoot e) = peelMutRoot e ∧
      isPeelableWrapper (peelMutRoot e) = false ∧
      (extractPlacePath e).1 = peelMutRoot e ∧
      rebuildPlacePath (extractPlacePath e).1 (extractPlacePath e).2 = e) ∧
    (∀ (st : StateScope) (e : Expr), checkExpr st e = [] ↔ S88Valid st e) ∧
    (∀ (fuel : Nat) (st : StateScope) (s : Store) (e : Expr),
      checkExpr st e = [] → ExactScopeAligned st s →
      (∀ d, evalExpr fuel s e ≠ .stuckNonStateMut d) ∧
      (∀ v s', evalExpr fuel s e = .ok v s' →
        s'.ord = s.ord ∧
        ExactScopeAligned st s' ∧
        ∀ k, inScope k st = false → s'.slots k = none)) ∧
    (∀ (fuel : Nat) (st : StateScope) (param : VarId) (body : Expr)
       (capturedOrd : ValEnv) (argVal : Int),
      checkExpr st (.lambda param body) = [] →
      ∀ d, evalLambdaApply fuel capturedOrd param body argVal ≠ .stuckNonStateMut d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    exact ⟨peelMutRoot_idempotent e, peelMutRoot_not_wrapper e,
      extractPlacePath_root_eq_peelMutRoot e, rebuildPlacePath_extractPlacePath e⟩
  · exact checkExpr_nil_iff_S88Valid
  · intro fuel st s e hchk halign
    refine ⟨fun d => s88_no_stuck_non_state_mut hchk halign d, ?_⟩
    intro v s' hev
    have hbundle := ((eval_soundness_bundle fuel).1 st s e
      ((checkExpr_nil_iff_S88Valid st e).mp hchk) halign).2 v s' hev
    exact ⟨hbundle.1, hbundle.2,
      fun k hk => s88_non_state_slots_untouched hchk halign hev hk⟩
  · intro fuel st param body capturedOrd argVal hchk
    exact (s88_lambda_body_sound hchk).1

-- ============================================================================
-- Part 9: Positive Controls & Concrete Negative-Control Counterexamples
-- ============================================================================

private def varX : VarId := 1
private def varGrid : VarId := 2
private def varJ : VarId := 3
private def fldF : FieldId := 10
private def methBump : MethodId := 0

/--
  **Positive Control 1**: Direct loop `initial` state mutation `loop { initial x = 10; x*.bump(5); x }`
  is accepted by S88 (`checkExpr [] = []`) and evaluates cleanly to `15` while leaving `ord` untouched.
-/
theorem pos_control_1_loop_initial_state_accepted :
    let prog : Expr :=
      .loopExpr none
        (.cons (.initial varX (.lit 10))
          (.cons (.exprStmt (.mutMethodCall (.name varX) methBump (.lit 5))) .nil))
        (.some (.name varX))
    let s0 : Store := { ord := envSet envEmpty varX 999, slots := envEmpty }
    checkExpr [] prog = [] ∧
    (∃ s', evalExpr 10 s0 prog = .ok 15 s' ∧ s'.ord varX = some 999) := by
  refine ⟨rfl, ?_⟩
  exact ⟨_, rfl, rfl⟩

/--
  **Positive Control 2**: Nested place-path mutation inside a `for` loop inheriting outer `loop`
  `initial` state (`loop { initial grid = 10; for j in 0 { grid[j].f*.bump(2); } }`), plus
  primed update `x' = ...` preserving `x` in `StateScope`, are both accepted by S88.
-/
theorem pos_control_2_for_inherits_nested_place_path_and_primed_preserves_scope :
    let forProg : Expr :=
      .loopExpr none
        (.cons (.initial varGrid (.lit 10))
          (.cons (.exprStmt
            (.forExpr varJ (.lit 0) .none
              (.cons (.exprStmt (.mutMethodCall (.field (.index (.name varGrid) (.name varJ)) fldF)
                methBump (.lit 2))) .nil)
              .none)) .nil))
        (.some (.name varGrid))
    let primedProg : Expr :=
      .loopExpr none
        (.cons (.initial varX (.lit 1))
          (.cons (.primedBind varX (.lit 2))
            (.cons (.exprStmt (.mutMethodCall (.name varX) methBump (.lit 3))) .nil)))
        (.some (.name varX))
    checkExpr [] forProg = [] ∧ checkExpr [] primedProg = [] := by
  exact ⟨rfl, rfl⟩

/--
  **Negative Control 1 (`E_MUT_NON_STATE` on Ordinary Binding)**:
  `{ x = 10; x*.bump(5); x }` outside any loop is rejected by `checkExpr []` with
  `[.nonStateVar varX methBump]`, fails `S88Valid`, gets stuck in strict semantics, and
  demonstrates that an unguarded evaluator silently clobbers the immutable ordinary binding `x`.
-/
theorem neg_control_1_ordinary_binding_rejected :
    let prog : Expr :=
      .block
        (.cons (.bind varX (.lit 10))
          (.cons (.exprStmt (.mutMethodCall (.name varX) methBump (.lit 5))) .nil))
        (.some (.name varX))
    let s0 : Store := { ord := envEmpty, slots := envEmpty }
    let sOrd : Store := { ord := envSet envEmpty varX 10, slots := envEmpty }
    checkExpr [] prog = [.nonStateVar varX methBump] ∧
    ¬ S88Valid [] prog ∧
    evalExpr 10 s0 prog = .stuckNonStateMut (.nonStateVar varX methBump) ∧
    (evalMutCallUnguarded sOrd (.name varX) methBump 5).ord varX = some 15 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro hval
  have hnil := (checkExpr_nil_iff_S88Valid [] _).mpr hval
  cases hnil

/--
  **Negative Control 2 (`E_MUT_NON_STATE` on Shadowed Loop State)**:
  Inside `loop { initial x = 10; x = 42; x*.bump(5); }`, the ordinary binding `x = 42`
  shadows the loop `initial` state `x` (`removeVar`). Subsequent `x*.bump(5)` is rejected with
  `[.nonStateVar varX methBump]`, fails `S88Valid`, and gets stuck in strict semantics.
-/
theorem neg_control_2_shadowed_loop_state_rejected :
    let prog : Expr :=
      .loopExpr none
        (.cons (.initial varX (.lit 10))
          (.cons (.bind varX (.lit 42))
            (.cons (.exprStmt (.mutMethodCall (.name varX) methBump (.lit 5))) .nil)))
        .none
    let s0 : Store := { ord := envEmpty, slots := envEmpty }
    checkExpr [] prog = [.nonStateVar varX methBump] ∧
    ¬ S88Valid [] prog ∧
    evalExpr 12 s0 prog = .stuckNonStateMut (.nonStateVar varX methBump) := by
  refine ⟨rfl, ?_, rfl⟩
  intro hval
  have hnil := (checkExpr_nil_iff_S88Valid [] _).mpr hval
  cases hnil

/--
  **Negative Control 3 (`E_MUT_NON_STATE` Across Lambda Closure Boundary)**:
  Inside `loop { initial x = 10; (j -> x*.bump(j)); }`, the lambda resets `StateScope` to `[]`,
  so capturing and mutating enclosing loop state `x` is rejected with `[.nonStateVar varX methBump]`,
  and invoking the lambda under strict semantics gets stuck.
-/
theorem neg_control_3_lambda_capture_boundary_rejected :
    let lamBody : Expr := .mutMethodCall (.name varX) methBump (.name varJ)
    let prog : Expr :=
      .loopExpr none
        (.cons (.initial varX (.lit 10))
          (.cons (.exprStmt (.lambda varJ lamBody)) .nil))
        .none
    checkExpr [] prog = [.nonStateVar varX methBump] ∧
    ¬ S88Valid [] prog ∧
    evalLambdaApply 10 (envSet envEmpty varX 10) varJ lamBody 5 =
      .stuckNonStateMut (.nonStateVar varX methBump) := by
  refine ⟨rfl, ?_, rfl⟩
  intro hval
  have hnil := (checkExpr_nil_iff_S88Valid [] _).mpr hval
  cases hnil

/--
  **Negative Control 4 (`E_MUT_NON_STATE` in Inner `loop` Attempting Outer `loop` State)**:
  An inner `loop` (`inherit_outer = false`) does NOT inherit the outer `loop`'s `initial x`,
  so `loop { initial x = 10; loop { x*.bump(1); }; }` is rejected with `[.nonStateVar varX methBump]`
  and gets stuck in strict semantics (unlike `for`, which inherits outer loop state).
-/
theorem neg_control_4_inner_loop_outer_state_rejected :
    let innerLoop : Expr :=
      .loopExpr none
        (.cons (.exprStmt (.mutMethodCall (.name varX) methBump (.lit 1))) .nil)
        .none
    let prog : Expr :=
      .loopExpr none
        (.cons (.initial varX (.lit 10))
          (.cons (.exprStmt innerLoop) .nil))
        .none
    let s0 : Store := { ord := envEmpty, slots := envEmpty }
    checkExpr [] prog = [.nonStateVar varX methBump] ∧
    ¬ S88Valid [] prog ∧
    evalExpr 12 s0 prog = .stuckNonStateMut (.nonStateVar varX methBump) := by
  refine ⟨rfl, ?_, rfl⟩
  intro hval
  have hnil := (checkExpr_nil_iff_S88Valid [] _).mpr hval
  cases hnil

/--
  **Negative Control 5 (`E_MUT_NON_STATE` on Non-Name Receiver & Self-Mutating `initial` RHS)**:
  (a) `(1 + 2).f*.bump(1)` peels to non-name `.binAdd (.lit 1) (.lit 2)` and is rejected with
      `[.nonNameReceiver methBump]`.
  (b) `loop { initial x = x*.bump(1); }` checks the `initial` RHS under `outer_st = []`
      (NOT `inits`), rejecting it with `[.nonStateVar varX methBump]`.
-/
theorem neg_control_5_non_name_receiver_and_init_rhs_rejected :
    let nonNameProg : Expr :=
      .mutMethodCall (.field (.binAdd (.lit 1) (.lit 2)) fldF) methBump (.lit 1)
    let selfInitProg : Expr :=
      .loopExpr none
        (.cons (.initial varX (.mutMethodCall (.name varX) methBump (.lit 1))) .nil)
        .none
    let s0 : Store := { ord := envEmpty, slots := envEmpty }
    checkExpr [varX] nonNameProg = [.nonNameReceiver methBump] ∧
    evalExpr 10 { ord := envEmpty, slots := envSet envEmpty varX 10 } nonNameProg =
      .stuckNonStateMut (.nonNameReceiver methBump) ∧
    checkExpr [] selfInitProg = [.nonStateVar varX methBump] ∧
    evalExpr 10 s0 selfInitProg = .stuckNonStateMut (.nonStateVar varX methBump) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/--
  **Negative Control 6 (`E_MUT_NON_STATE` on `match` Pattern & `for` Binder Shadowing)**:
  (a) `match 0 { x -> x*.bump(1) }` inside a loop with `initial x` shadows `x` via the pattern binder.
  (b) `for x in 0 { x*.bump(1); }` inside a loop with `initial x` shadows `x` via the `for` binder.
  Both are rejected with `[.nonStateVar varX methBump]` and fail `S88Valid`.
-/
theorem neg_control_6_match_pattern_and_for_binder_shadow_rejected :
    let matchProg : Expr :=
      .loopExpr none
        (.cons (.initial varX (.lit 10))
          (.cons (.exprStmt
            (.matchExpr (.lit 0) varX .none (.mutMethodCall (.name varX) methBump (.lit 1))))
            .nil))
        .none
    let forShadowProg : Expr :=
      .loopExpr none
        (.cons (.initial varX (.lit 10))
          (.cons (.exprStmt
            (.forExpr varX (.lit 0) .none
              (.cons (.exprStmt (.mutMethodCall (.name varX) methBump (.lit 1))) .nil)
              .none))
            .nil))
        .none
    checkExpr [] matchProg = [.nonStateVar varX methBump] ∧
    ¬ S88Valid [] matchProg ∧
    checkExpr [] forShadowProg = [.nonStateVar varX methBump] ∧
    ¬ S88Valid [] forShadowProg := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro hval
    have hnil := (checkExpr_nil_iff_S88Valid [] _).mpr hval
    cases hnil
  · intro hval
    have hnil := (checkExpr_nil_iff_S88Valid [] _).mpr hval
    cases hnil

-- ============================================================================
-- Part 10: Kernel Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms star_mut_loop_state_only_master_soundness
#print axioms checkExpr_nil_iff_S88Valid
#print axioms s88_no_stuck_non_state_mut
#print axioms s88_ordinary_bindings_immutable
#print axioms s88_non_state_slots_untouched
#print axioms s88_lambda_body_sound
#print axioms pos_control_1_loop_initial_state_accepted
#print axioms pos_control_2_for_inherits_nested_place_path_and_primed_preserves_scope
#print axioms neg_control_1_ordinary_binding_rejected
#print axioms neg_control_2_shadowed_loop_state_rejected
#print axioms neg_control_3_lambda_capture_boundary_rejected
#print axioms neg_control_4_inner_loop_outer_state_rejected
#print axioms neg_control_5_non_name_receiver_and_init_rhs_rejected
#print axioms neg_control_6_match_pattern_and_for_binder_shadow_rejected

end ZedVerify.StarMutLoopStateOnlySound
