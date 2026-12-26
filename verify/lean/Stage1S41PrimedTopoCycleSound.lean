/-
  Wave 61 — CLAUDE_AUDIT S41: Complete Expression Primed-Read Extraction &
  Topological Order / Cycle Rejection (`E_CYCLE_PRIMED_UPDATE`)
  (`verify/lean/Stage1S41PrimedTopoCycleSound.lean`).

  MECHANIZED MODEL PROOF NOTICE (per `CLAUDE_AUDIT L1`):
  This file is a standalone, zero-trust mechanized Lean 4.36.0 model proof of the
  Stage 1 primed-read extraction and loop-body topological scheduling / cycle
  rejection pass (`E_CYCLE_PRIMED_UPDATE`). It models the AST forms, dependency
  extraction, Kahn/DFS topological ordering, and loop-step execution semantics of
  the real self-hosted Zed compiler implementation inspected in:
    - `zed/selfhost/stage1_driver/lower_compat.zed`
        (`collect_primed_reads_expr`, `topo_order_loop_body_stmts`,
         `has_loop_frame_self_cycle`)
    - `zed/selfhost/stage1_driver/lower_steps_ctrl.zed`
        (`step_eval_loop`)
    - `zed/selfhost/stage1_driver/lower_eval_step.zed`
        (in-loop `#block` statement ordering)
    - `zed/selfhost/syntax/ast/expr.zed`
        (`Expr`, `ExprMatch`, `ExprBlock`, `ExprLoop`, `ExprFor`, `ExprWith`,
         `ExprLambda`, `ExprElse`, `ExprStringInterp`, etc.)

  Verified properties and ruled-out bug classes:
  1. Complete `collectPrimedReadsExpr` over ALL AST forms — including `match`
     (scrutinee, arm guards, arm bodies), `block` (inner statements and tail),
     `loop` (nested loop body), `for` (generator iterators, guard, body),
     `with` (base and field updates), `lambda` (captured body), and `else`
     (both base and recovery arms) — proved both sound and complete against
     the inductive occurrence relation `OccursPrimedInExpr`.
  2. Loop-step expression evaluation congruence (`evalExpr_env_congruence`) and
     def-before-use definedness (`evalExpr_defined_of_reads_defined`): if all
     extracted primed reads are defined in the current-step environment,
     evaluation never faults on a primed use-before-def.
  3. Complete statement-level primed dependency graph including direct
     self-dependencies (`widx == i`, fixing the `widx != i` omission and the
     `if !deps.any_fwd` self-cycle bypass in `lower_compat.zed:256,265`).
  4. Kahn (`kahnTopoSort`) and 3-color DFS (`dfsTopoSort`) topological
     schedulers returning `TopoResult` (`.ok ord | .errCycle`), replacing the
     silent fallback `if ord.out.len == n then ord.out else stmts` in
     `lower_compat.zed:294` with fail-closed `E_CYCLE_PRIMED_UPDATE` rejection:
       - Soundness: `.ok ord` always yields a valid topological order
         (`IsTopoOrder g ord`).
       - Cycle rejection: any cycle (`HasCycle g`) forces both Kahn and DFS to
         return `.errCycle` (`E_CYCLE_PRIMED_UPDATE`).
       - Completeness: every well-formed acyclic graph succeeds in Kahn
         (`kahnTopoSort_complete_of_acyclic`), giving the full biconditional
         `kahnTopoSort g = .errCycle ↔ HasCycle g`.
  5. End-to-end loop-step execution soundness: every valid topological order
     executes def-before-use with zero primed lookup faults
     (`execLoopStep_topo_def_before_use`), and every cyclic loop body fails
     closed in both Kahn and DFS (`runLoopStep_rejects_cycle`).
  6. Rich positive soundness examples and negative counterexample theorems
     ruling out every S41 bug class: hidden primed reads in `match` body,
     `match` guard, `block`, `loop`, `for`, `with`, `lambda`, and `else` arms;
     direct self-cycle (`x' = x' + 1`) vs. valid unprimed update (`x' = x + 1`);
     mutual 2-cycle (`a' <-> b'`); hidden cycle through `match`/`block`;
     mixed acyclic stem + 3-cycle + tail; diamond DAG; and multi-target tuple
     bindings.

  Zero external imports (pure Lean 4.36.0 `Init`), zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `implemented_by`, zero `extern`, zero
  `partial`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace ZedVerify.Stage1S41PrimedTopoCycleSound

/-! === PART 1: IDENTIFIERS, COMPLETE SURFACE AST, AND STATEMENTS === -/

abbrev SymId := Nat
abbrev StmtIdx := Nat

/-- Variable reference distinguishing previous-step unprimed `x` from
    current-step primed `x'` (mirroring `syntax.ast.gen.primed_base_of`). -/
inductive VarRef where
  | unprimed (s : SymId)
  | primed (s : SymId)
  deriving Repr, DecidableEq

/-- Arithmetic binary operators for loop-step expressions. -/
inductive BinOp where
  | add
  | sub
  | mul
  deriving Repr, DecidableEq

mutual
  /-- Complete surface expression AST covering all forms in
      `zed/selfhost/syntax/ast/expr.zed`, including the six S41 forms
      (`matchExpr`, `block`, `loopExpr`, `forExpr`, `withExpr`, `lambda`)
      and `elseChain` with arms. -/
  inductive Expr where
    | lit (v : Int)
    | var (r : VarRef)
    | unary (e : Expr)
    | binary (op : BinOp) (lhs rhs : Expr)
    | ifElse (cond thenBr : Expr) (elseBr : OptExpr)
    | elseChain (base : Expr) (arms : ExprList)
    | call (callee : Expr) (args : ExprList)
    | methodCall (recv : Expr) (args : ExprList)
    | field (recv : Expr) (fld : SymId)
    | index (recv idx : Expr)
    | tuple (elems : ExprList)
    | array (elems : ExprList)
    | record (fields : FieldList)
    | stringInterp (holes : ExprList)
    | matchExpr (scrutinee : Expr) (arms : MatchArmList)
    | block (stmts : StmtList) (tail : OptExpr)
    | loopExpr (body : Expr)
    | forExpr (iters : ExprList) (guard : OptExpr) (body : Expr)
    | withExpr (base : Expr) (updates : FieldList)
    | lambda (params : List SymId) (body : Expr)
    deriving Repr

  inductive OptExpr where
    | none
    | some (e : Expr)
    deriving Repr

  inductive ExprList where
    | nil
    | cons (hd : Expr) (tl : ExprList)
    deriving Repr

  inductive FieldList where
    | nil
    | cons (name : SymId) (val : Expr) (tl : FieldList)
    deriving Repr

  inductive MatchArmList where
    | nil
    | cons (patTag : Int) (guard : OptExpr) (body : Expr) (tl : MatchArmList)
    deriving Repr

  /-- Loop-body / block statement (`#bind` with one or more targets, or `#expr`). -/
  inductive Stmt where
    | bind (targets : List VarRef) (value : Expr)
    | exprStmt (e : Expr)
    deriving Repr

  inductive StmtList where
    | nil
    | cons (hd : Stmt) (tl : StmtList)
    deriving Repr
end

/-! === PART 2: COMPLETE PRIMED-READ EXTRACTION VS. LEGACY EXTRACTOR === -/

mutual
  /-- Complete primed-read extractor (`collect_primed_reads_expr`) covering every
      AST constructor in `Expr`, `OptExpr`, `ExprList`, `FieldList`,
      `MatchArmList`, `Stmt`, and `StmtList`. -/
  def collectPrimedReadsExpr : Expr → List SymId
    | .lit _ => []
    | .var (.unprimed _) => []
    | .var (.primed s) => [s]
    | .unary e => collectPrimedReadsExpr e
    | .binary _ l r => collectPrimedReadsExpr l ++ collectPrimedReadsExpr r
    | .ifElse c t oe =>
        collectPrimedReadsExpr c ++ collectPrimedReadsExpr t ++ collectPrimedReadsOpt oe
    | .elseChain base arms =>
        collectPrimedReadsExpr base ++ collectPrimedReadsExprList arms
    | .call callee args =>
        collectPrimedReadsExpr callee ++ collectPrimedReadsExprList args
    | .methodCall recv args =>
        collectPrimedReadsExpr recv ++ collectPrimedReadsExprList args
    | .field recv _ => collectPrimedReadsExpr recv
    | .index recv idx => collectPrimedReadsExpr recv ++ collectPrimedReadsExpr idx
    | .tuple es => collectPrimedReadsExprList es
    | .array es => collectPrimedReadsExprList es
    | .record fs => collectPrimedReadsFieldList fs
    | .stringInterp hs => collectPrimedReadsExprList hs
    | .matchExpr scr arms =>
        collectPrimedReadsExpr scr ++ collectPrimedReadsMatchArms arms
    | .block stmts tail =>
        collectPrimedReadsStmtList stmts ++ collectPrimedReadsOpt tail
    | .loopExpr body => collectPrimedReadsExpr body
    | .forExpr iters guard body =>
        collectPrimedReadsExprList iters ++ collectPrimedReadsOpt guard ++ collectPrimedReadsExpr body
    | .withExpr base updates =>
        collectPrimedReadsExpr base ++ collectPrimedReadsFieldList updates
    | .lambda _ body => collectPrimedReadsExpr body

  def collectPrimedReadsOpt : OptExpr → List SymId
    | .none => []
    | .some e => collectPrimedReadsExpr e

  def collectPrimedReadsExprList : ExprList → List SymId
    | .nil => []
    | .cons hd tl => collectPrimedReadsExpr hd ++ collectPrimedReadsExprList tl

  def collectPrimedReadsFieldList : FieldList → List SymId
    | .nil => []
    | .cons _ val tl => collectPrimedReadsExpr val ++ collectPrimedReadsFieldList tl

  def collectPrimedReadsMatchArms : MatchArmList → List SymId
    | .nil => []
    | .cons _ guard body tl =>
        collectPrimedReadsOpt guard ++ collectPrimedReadsExpr body ++ collectPrimedReadsMatchArms tl

  def collectPrimedReadsStmt : Stmt → List SymId
    | .bind _ val => collectPrimedReadsExpr val
    | .exprStmt e => collectPrimedReadsExpr e

  def collectPrimedReadsStmtList : StmtList → List SymId
    | .nil => []
    | .cons hd tl => collectPrimedReadsStmt hd ++ collectPrimedReadsStmtList tl
end

mutual
  /-- Legacy incomplete extractor mirroring `lower_compat.zed:184-217` before S41:
      omits `match`, `block`, `loop`, `for`, `with`, `lambda`, `record`, and
      `else` handler arms (`_ -> (rest, out)`). Used exclusively for negative
      separation counterexamples. -/
  def collectPrimedReadsExprLegacy : Expr → List SymId
    | .lit _ => []
    | .var (.unprimed _) => []
    | .var (.primed s) => [s]
    | .unary e => collectPrimedReadsExprLegacy e
    | .binary _ l r => collectPrimedReadsExprLegacy l ++ collectPrimedReadsExprLegacy r
    | .ifElse c t oe =>
        collectPrimedReadsExprLegacy c ++ collectPrimedReadsExprLegacy t ++ collectPrimedReadsOptLegacy oe
    | .elseChain base _ => collectPrimedReadsExprLegacy base
    | .call callee args =>
        collectPrimedReadsExprLegacy callee ++ collectPrimedReadsExprListLegacy args
    | .methodCall recv args =>
        collectPrimedReadsExprLegacy recv ++ collectPrimedReadsExprListLegacy args
    | .field recv _ => collectPrimedReadsExprLegacy recv
    | .index recv idx => collectPrimedReadsExprLegacy recv ++ collectPrimedReadsExprLegacy idx
    | .tuple es => collectPrimedReadsExprListLegacy es
    | .array es => collectPrimedReadsExprListLegacy es
    | .stringInterp hs => collectPrimedReadsExprListLegacy hs
    | .record _ => []
    | .matchExpr _ _ => []
    | .block _ _ => []
    | .loopExpr _ => []
    | .forExpr _ _ _ => []
    | .withExpr _ _ => []
    | .lambda _ _ => []

  def collectPrimedReadsOptLegacy : OptExpr → List SymId
    | .none => []
    | .some e => collectPrimedReadsExprLegacy e

  def collectPrimedReadsExprListLegacy : ExprList → List SymId
    | .nil => []
    | .cons hd tl => collectPrimedReadsExprLegacy hd ++ collectPrimedReadsExprListLegacy tl
end

/- Semantic inductive specification of "primed identifier `x'` syntactically
   occurs anywhere inside an expression / sub-AST node". -/
mutual
  inductive OccursPrimedInExpr (x : SymId) : Expr → Prop where
    | varPrimed : OccursPrimedInExpr x (.var (.primed x))
    | unary {e} : OccursPrimedInExpr x e → OccursPrimedInExpr x (.unary e)
    | binaryL {op l r} : OccursPrimedInExpr x l → OccursPrimedInExpr x (.binary op l r)
    | binaryR {op l r} : OccursPrimedInExpr x r → OccursPrimedInExpr x (.binary op l r)
    | ifCond {c t oe} : OccursPrimedInExpr x c → OccursPrimedInExpr x (.ifElse c t oe)
    | ifThen {c t oe} : OccursPrimedInExpr x t → OccursPrimedInExpr x (.ifElse c t oe)
    | ifElseBr {c t oe} : OccursPrimedInOpt x oe → OccursPrimedInExpr x (.ifElse c t oe)
    | elseBase {b as} : OccursPrimedInExpr x b → OccursPrimedInExpr x (.elseChain b as)
    | elseArms {b as} : OccursPrimedInExprList x as → OccursPrimedInExpr x (.elseChain b as)
    | callCallee {f as} : OccursPrimedInExpr x f → OccursPrimedInExpr x (.call f as)
    | callArgs {f as} : OccursPrimedInExprList x as → OccursPrimedInExpr x (.call f as)
    | methodRecv {r as} : OccursPrimedInExpr x r → OccursPrimedInExpr x (.methodCall r as)
    | methodArgs {r as} : OccursPrimedInExprList x as → OccursPrimedInExpr x (.methodCall r as)
    | fieldRecv {r f} : OccursPrimedInExpr x r → OccursPrimedInExpr x (.field r f)
    | indexRecv {r i} : OccursPrimedInExpr x r → OccursPrimedInExpr x (.index r i)
    | indexIdx {r i} : OccursPrimedInExpr x i → OccursPrimedInExpr x (.index r i)
    | tupleElem {es} : OccursPrimedInExprList x es → OccursPrimedInExpr x (.tuple es)
    | arrayElem {es} : OccursPrimedInExprList x es → OccursPrimedInExpr x (.array es)
    | recordFld {fs} : OccursPrimedInFieldList x fs → OccursPrimedInExpr x (.record fs)
    | stringInterpHole {hs} : OccursPrimedInExprList x hs → OccursPrimedInExpr x (.stringInterp hs)
    | matchScr {s as} : OccursPrimedInExpr x s → OccursPrimedInExpr x (.matchExpr s as)
    | matchArms {s as} : OccursPrimedInMatchArms x as → OccursPrimedInExpr x (.matchExpr s as)
    | blockStmts {ss t} : OccursPrimedInStmtList x ss → OccursPrimedInExpr x (.block ss t)
    | blockTail {ss t} : OccursPrimedInOpt x t → OccursPrimedInExpr x (.block ss t)
    | loopBody {b} : OccursPrimedInExpr x b → OccursPrimedInExpr x (.loopExpr b)
    | forIters {is g b} : OccursPrimedInExprList x is → OccursPrimedInExpr x (.forExpr is g b)
    | forGuard {is g b} : OccursPrimedInOpt x g → OccursPrimedInExpr x (.forExpr is g b)
    | forBody {is g b} : OccursPrimedInExpr x b → OccursPrimedInExpr x (.forExpr is g b)
    | withBase {b us} : OccursPrimedInExpr x b → OccursPrimedInExpr x (.withExpr b us)
    | withUpdates {b us} : OccursPrimedInFieldList x us → OccursPrimedInExpr x (.withExpr b us)
    | lambdaBody {ps b} : OccursPrimedInExpr x b → OccursPrimedInExpr x (.lambda ps b)

  inductive OccursPrimedInOpt (x : SymId) : OptExpr → Prop where
    | some {e} : OccursPrimedInExpr x e → OccursPrimedInOpt x (.some e)

  inductive OccursPrimedInExprList (x : SymId) : ExprList → Prop where
    | head {hd tl} : OccursPrimedInExpr x hd → OccursPrimedInExprList x (.cons hd tl)
    | tail {hd tl} : OccursPrimedInExprList x tl → OccursPrimedInExprList x (.cons hd tl)

  inductive OccursPrimedInFieldList (x : SymId) : FieldList → Prop where
    | head {n v tl} : OccursPrimedInExpr x v → OccursPrimedInFieldList x (.cons n v tl)
    | tail {n v tl} : OccursPrimedInFieldList x tl → OccursPrimedInFieldList x (.cons n v tl)

  inductive OccursPrimedInMatchArms (x : SymId) : MatchArmList → Prop where
    | guard {tag g b tl} : OccursPrimedInOpt x g → OccursPrimedInMatchArms x (.cons tag g b tl)
    | body {tag g b tl} : OccursPrimedInExpr x b → OccursPrimedInMatchArms x (.cons tag g b tl)
    | tail {tag g b tl} : OccursPrimedInMatchArms x tl → OccursPrimedInMatchArms x (.cons tag g b tl)

  inductive OccursPrimedInStmt (x : SymId) : Stmt → Prop where
    | bindVal {ts v} : OccursPrimedInExpr x v → OccursPrimedInStmt x (.bind ts v)
    | exprVal {e} : OccursPrimedInExpr x e → OccursPrimedInStmt x (.exprStmt e)

  inductive OccursPrimedInStmtList (x : SymId) : StmtList → Prop where
    | head {hd tl} : OccursPrimedInStmt x hd → OccursPrimedInStmtList x (.cons hd tl)
    | tail {hd tl} : OccursPrimedInStmtList x tl → OccursPrimedInStmtList x (.cons hd tl)
end

mutual
  /-- Theorem 1 (Soundness of `collectPrimedReadsExpr`): every symbol returned by
      `collectPrimedReadsExpr e` genuinely occurs primed in `e`. -/
  theorem collectPrimedReadsExpr_sound (x : SymId) :
      ∀ (e : Expr), x ∈ collectPrimedReadsExpr e → OccursPrimedInExpr x e
    | .lit _, h => by simp [collectPrimedReadsExpr] at h
    | .var (.unprimed _), h => by simp [collectPrimedReadsExpr] at h
    | .var (.primed s), h => by
        simp [collectPrimedReadsExpr] at h
        subst h; exact .varPrimed
    | .unary e, h => .unary (collectPrimedReadsExpr_sound x e h)
    | .binary _ l r, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with hl | hr
        · exact .binaryL (collectPrimedReadsExpr_sound x l hl)
        · exact .binaryR (collectPrimedReadsExpr_sound x r hr)
    | .ifElse c t oe, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with (hc | ht) | hoe
        · exact .ifCond (collectPrimedReadsExpr_sound x c hc)
        · exact .ifThen (collectPrimedReadsExpr_sound x t ht)
        · exact .ifElseBr (collectPrimedReadsOpt_sound x oe hoe)
    | .elseChain b as, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with hb | has
        · exact .elseBase (collectPrimedReadsExpr_sound x b hb)
        · exact .elseArms (collectPrimedReadsExprList_sound x as has)
    | .call f as, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with hf | has
        · exact .callCallee (collectPrimedReadsExpr_sound x f hf)
        · exact .callArgs (collectPrimedReadsExprList_sound x as has)
    | .methodCall r as, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with hr | has
        · exact .methodRecv (collectPrimedReadsExpr_sound x r hr)
        · exact .methodArgs (collectPrimedReadsExprList_sound x as has)
    | .field r _, h => .fieldRecv (collectPrimedReadsExpr_sound x r h)
    | .index r i, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with hr | hi
        · exact .indexRecv (collectPrimedReadsExpr_sound x r hr)
        · exact .indexIdx (collectPrimedReadsExpr_sound x i hi)
    | .tuple es, h => .tupleElem (collectPrimedReadsExprList_sound x es h)
    | .array es, h => .arrayElem (collectPrimedReadsExprList_sound x es h)
    | .record fs, h => .recordFld (collectPrimedReadsFieldList_sound x fs h)
    | .stringInterp hs, h => .stringInterpHole (collectPrimedReadsExprList_sound x hs h)
    | .matchExpr s as, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with hs | has
        · exact .matchScr (collectPrimedReadsExpr_sound x s hs)
        · exact .matchArms (collectPrimedReadsMatchArms_sound x as has)
    | .block ss t, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with hss | ht
        · exact .blockStmts (collectPrimedReadsStmtList_sound x ss hss)
        · exact .blockTail (collectPrimedReadsOpt_sound x t ht)
    | .loopExpr b, h => .loopBody (collectPrimedReadsExpr_sound x b h)
    | .forExpr is g b, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with (his | hg) | hb
        · exact .forIters (collectPrimedReadsExprList_sound x is his)
        · exact .forGuard (collectPrimedReadsOpt_sound x g hg)
        · exact .forBody (collectPrimedReadsExpr_sound x b hb)
    | .withExpr b us, h => by
        simp only [collectPrimedReadsExpr, List.mem_append] at h
        rcases h with hb | hus
        · exact .withBase (collectPrimedReadsExpr_sound x b hb)
        · exact .withUpdates (collectPrimedReadsFieldList_sound x us hus)
    | .lambda _ b, h => .lambdaBody (collectPrimedReadsExpr_sound x b h)

  theorem collectPrimedReadsOpt_sound (x : SymId) :
      ∀ (oe : OptExpr), x ∈ collectPrimedReadsOpt oe → OccursPrimedInOpt x oe
    | .none, h => by simp [collectPrimedReadsOpt] at h
    | .some e, h => .some (collectPrimedReadsExpr_sound x e h)

  theorem collectPrimedReadsExprList_sound (x : SymId) :
      ∀ (es : ExprList), x ∈ collectPrimedReadsExprList es → OccursPrimedInExprList x es
    | .nil, h => by simp [collectPrimedReadsExprList] at h
    | .cons hd tl, h => by
        simp only [collectPrimedReadsExprList, List.mem_append] at h
        rcases h with hhd | htl
        · exact .head (collectPrimedReadsExpr_sound x hd hhd)
        · exact .tail (collectPrimedReadsExprList_sound x tl htl)

  theorem collectPrimedReadsFieldList_sound (x : SymId) :
      ∀ (fs : FieldList), x ∈ collectPrimedReadsFieldList fs → OccursPrimedInFieldList x fs
    | .nil, h => by simp [collectPrimedReadsFieldList] at h
    | .cons _ v tl, h => by
        simp only [collectPrimedReadsFieldList, List.mem_append] at h
        rcases h with hv | htl
        · exact .head (collectPrimedReadsExpr_sound x v hv)
        · exact .tail (collectPrimedReadsFieldList_sound x tl htl)

  theorem collectPrimedReadsMatchArms_sound (x : SymId) :
      ∀ (as : MatchArmList), x ∈ collectPrimedReadsMatchArms as → OccursPrimedInMatchArms x as
    | .nil, h => by simp [collectPrimedReadsMatchArms] at h
    | .cons _ g b tl, h => by
        simp only [collectPrimedReadsMatchArms, List.mem_append] at h
        rcases h with (hg | hb) | htl
        · exact .guard (collectPrimedReadsOpt_sound x g hg)
        · exact .body (collectPrimedReadsExpr_sound x b hb)
        · exact .tail (collectPrimedReadsMatchArms_sound x tl htl)

  theorem collectPrimedReadsStmt_sound (x : SymId) :
      ∀ (s : Stmt), x ∈ collectPrimedReadsStmt s → OccursPrimedInStmt x s
    | .bind _ v, h => .bindVal (collectPrimedReadsExpr_sound x v h)
    | .exprStmt e, h => .exprVal (collectPrimedReadsExpr_sound x e h)

  theorem collectPrimedReadsStmtList_sound (x : SymId) :
      ∀ (ss : StmtList), x ∈ collectPrimedReadsStmtList ss → OccursPrimedInStmtList x ss
    | .nil, h => by simp [collectPrimedReadsStmtList] at h
    | .cons hd tl, h => by
        simp only [collectPrimedReadsStmtList, List.mem_append] at h
        rcases h with hhd | htl
        · exact .head (collectPrimedReadsStmt_sound x hd hhd)
        · exact .tail (collectPrimedReadsStmtList_sound x tl htl)
end

mutual
  /-- Theorem 2 (Completeness of `collectPrimedReadsExpr`): every primed variable
      occurring anywhere in `e` — including inside `match`, `block`, `loop`,
      `for`, `with`, `lambda`, `record`, and `else` arms — is extracted. -/
  theorem collectPrimedReadsExpr_complete {x : SymId} :
      ∀ {e : Expr}, OccursPrimedInExpr x e → x ∈ collectPrimedReadsExpr e
    | _, .varPrimed => by simp [collectPrimedReadsExpr]
    | .unary _, .unary h => by simp only [collectPrimedReadsExpr]; exact collectPrimedReadsExpr_complete h
    | _, .binaryL h => List.mem_append_left _ (collectPrimedReadsExpr_complete h)
    | _, .binaryR h => List.mem_append_right _ (collectPrimedReadsExpr_complete h)
    | _, .ifCond h =>
        List.mem_append_left _ (List.mem_append_left _ (collectPrimedReadsExpr_complete h))
    | _, .ifThen h =>
        List.mem_append_left _ (List.mem_append_right _ (collectPrimedReadsExpr_complete h))
    | _, .ifElseBr h =>
        List.mem_append_right _ (collectPrimedReadsOpt_complete h)
    | _, .elseBase h => List.mem_append_left _ (collectPrimedReadsExpr_complete h)
    | _, .elseArms h => List.mem_append_right _ (collectPrimedReadsExprList_complete h)
    | _, .callCallee h => List.mem_append_left _ (collectPrimedReadsExpr_complete h)
    | _, .callArgs h => List.mem_append_right _ (collectPrimedReadsExprList_complete h)
    | _, .methodRecv h => List.mem_append_left _ (collectPrimedReadsExpr_complete h)
    | _, .methodArgs h => List.mem_append_right _ (collectPrimedReadsExprList_complete h)
    | .field _ _, .fieldRecv h => by simp only [collectPrimedReadsExpr]; exact collectPrimedReadsExpr_complete h
    | _, .indexRecv h => List.mem_append_left _ (collectPrimedReadsExpr_complete h)
    | _, .indexIdx h => List.mem_append_right _ (collectPrimedReadsExpr_complete h)
    | _, .tupleElem h => collectPrimedReadsExprList_complete h
    | _, .arrayElem h => collectPrimedReadsExprList_complete h
    | _, .recordFld h => collectPrimedReadsFieldList_complete h
    | _, .stringInterpHole h => collectPrimedReadsExprList_complete h
    | _, .matchScr h => List.mem_append_left _ (collectPrimedReadsExpr_complete h)
    | _, .matchArms h => List.mem_append_right _ (collectPrimedReadsMatchArms_complete h)
    | _, .blockStmts h => List.mem_append_left _ (collectPrimedReadsStmtList_complete h)
    | _, .blockTail h => List.mem_append_right _ (collectPrimedReadsOpt_complete h)
    | .loopExpr _, .loopBody h => by simp only [collectPrimedReadsExpr]; exact collectPrimedReadsExpr_complete h
    | _, .forIters h =>
        List.mem_append_left _ (List.mem_append_left _ (collectPrimedReadsExprList_complete h))
    | _, .forGuard h =>
        List.mem_append_left _ (List.mem_append_right _ (collectPrimedReadsOpt_complete h))
    | _, .forBody h =>
        List.mem_append_right _ (collectPrimedReadsExpr_complete h)
    | _, .withBase h => List.mem_append_left _ (collectPrimedReadsExpr_complete h)
    | _, .withUpdates h => List.mem_append_right _ (collectPrimedReadsFieldList_complete h)
    | .lambda _ _, .lambdaBody h => by simp only [collectPrimedReadsExpr]; exact collectPrimedReadsExpr_complete h

  theorem collectPrimedReadsOpt_complete {x : SymId} :
      ∀ {oe : OptExpr}, OccursPrimedInOpt x oe → x ∈ collectPrimedReadsOpt oe
    | _, .some h => collectPrimedReadsExpr_complete h

  theorem collectPrimedReadsExprList_complete {x : SymId} :
      ∀ {es : ExprList}, OccursPrimedInExprList x es → x ∈ collectPrimedReadsExprList es
    | _, .head h => List.mem_append_left _ (collectPrimedReadsExpr_complete h)
    | _, .tail h => List.mem_append_right _ (collectPrimedReadsExprList_complete h)

  theorem collectPrimedReadsFieldList_complete {x : SymId} :
      ∀ {fs : FieldList}, OccursPrimedInFieldList x fs → x ∈ collectPrimedReadsFieldList fs
    | _, .head h => List.mem_append_left _ (collectPrimedReadsExpr_complete h)
    | _, .tail h => List.mem_append_right _ (collectPrimedReadsFieldList_complete h)

  theorem collectPrimedReadsMatchArms_complete {x : SymId} :
      ∀ {as : MatchArmList}, OccursPrimedInMatchArms x as → x ∈ collectPrimedReadsMatchArms as
    | _, .guard h =>
        List.mem_append_left _ (List.mem_append_left _ (collectPrimedReadsOpt_complete h))
    | _, .body h =>
        List.mem_append_left _ (List.mem_append_right _ (collectPrimedReadsExpr_complete h))
    | _, .tail h =>
        List.mem_append_right _ (collectPrimedReadsMatchArms_complete h)

  theorem collectPrimedReadsStmt_complete {x : SymId} :
      ∀ {s : Stmt}, OccursPrimedInStmt x s → x ∈ collectPrimedReadsStmt s
    | _, .bindVal h => collectPrimedReadsExpr_complete h
    | _, .exprVal h => collectPrimedReadsExpr_complete h

  theorem collectPrimedReadsStmtList_complete {x : SymId} :
      ∀ {ss : StmtList}, OccursPrimedInStmtList x ss → x ∈ collectPrimedReadsStmtList ss
    | _, .head h => List.mem_append_left _ (collectPrimedReadsStmt_complete h)
    | _, .tail h => List.mem_append_right _ (collectPrimedReadsStmtList_complete h)
end

/-- Theorem 3 (Exact Soundness & Completeness Characterization):
    `x ∈ collectPrimedReadsExpr e ↔ OccursPrimedInExpr x e`. -/
theorem collectPrimedReadsExpr_iff_occurs (x : SymId) (e : Expr) :
    x ∈ collectPrimedReadsExpr e ↔ OccursPrimedInExpr x e :=
  ⟨collectPrimedReadsExpr_sound x e, collectPrimedReadsExpr_complete⟩

/-! === PART 3: LOOP-STEP EVALUATION, CONGRUENCE & DEF-BEFORE-USE DEFINEDNESS === -/

abbrev Env := List (SymId × Int)

def lookupEnv : Env → SymId → Option Int
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupEnv rest x

def evalBinOp : BinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

def extendUnprimedParams (env : Env) : List SymId → Env
  | [] => env
  | p :: ps => extendUnprimedParams ((p, 0) :: env) ps

def bindTargets (prevEnv nextEnv : Env) (v : Int) : List VarRef → Env × Env
  | [] => (prevEnv, nextEnv)
  | .unprimed s :: rest => bindTargets ((s, v) :: prevEnv) nextEnv v rest
  | .primed s :: rest => bindTargets prevEnv ((s, v) :: nextEnv) v rest

mutual
  /-- Deterministic loop-step expression evaluator separating previous-step
      unprimed state (`prevEnv`) from current-step primed state (`nextEnv`).
      Reading an undefined primed variable `x'` returns `none` (use-before-def). -/
  def evalExpr (prevEnv nextEnv : Env) : Expr → Option Int
    | .lit v => some v
    | .var (.unprimed s) => lookupEnv prevEnv s
    | .var (.primed s) => lookupEnv nextEnv s
    | .unary e => (evalExpr prevEnv nextEnv e).map (fun v => -v)
    | .binary op l r =>
        match evalExpr prevEnv nextEnv l, evalExpr prevEnv nextEnv r with
        | some lv, some rv => some (evalBinOp op lv rv)
        | _, _ => none
    | .ifElse c t oe =>
        match evalExpr prevEnv nextEnv c with
        | none => none
        | some cv =>
            if cv != 0 then evalExpr prevEnv nextEnv t
            else evalOptExpr prevEnv nextEnv oe
    | .elseChain base arms =>
        match evalExpr prevEnv nextEnv base with
        | none => none
        | some bv =>
            if bv != 0 then some bv
            else evalElseArms prevEnv nextEnv arms
    | .call callee args =>
        match evalExpr prevEnv nextEnv callee, evalExprListSum prevEnv nextEnv args with
        | some fv, some av => some (fv + av)
        | _, _ => none
    | .methodCall recv args =>
        match evalExpr prevEnv nextEnv recv, evalExprListSum prevEnv nextEnv args with
        | some rv, some av => some (rv + av)
        | _, _ => none
    | .field recv _ => evalExpr prevEnv nextEnv recv
    | .index recv idx =>
        match evalExpr prevEnv nextEnv recv, evalExpr prevEnv nextEnv idx with
        | some rv, some iv => some (rv + iv)
        | _, _ => none
    | .tuple es => evalExprListSum prevEnv nextEnv es
    | .array es => evalExprListSum prevEnv nextEnv es
    | .record fs => evalFieldListSum prevEnv nextEnv fs
    | .stringInterp hs => evalExprListSum prevEnv nextEnv hs
    | .matchExpr scr arms =>
        match evalExpr prevEnv nextEnv scr with
        | none => none
        | some sv => evalMatchArms prevEnv nextEnv sv arms
    | .block stmts tail =>
        match evalStmtList prevEnv nextEnv stmts with
        | none => none
        | some (p', n') => evalOptExpr p' n' tail
    | .loopExpr body => evalExpr prevEnv nextEnv body
    | .forExpr iters guard body =>
        match evalExprListSum prevEnv nextEnv iters,
              evalOptExpr prevEnv nextEnv guard,
              evalExpr prevEnv nextEnv body with
        | some iv, some gv, some bv => some (iv + gv + bv)
        | _, _, _ => none
    | .withExpr base updates =>
        match evalExpr prevEnv nextEnv base, evalFieldListSum prevEnv nextEnv updates with
        | some bv, some uv => some (bv + uv)
        | _, _ => none
    | .lambda params body =>
        evalExpr (extendUnprimedParams prevEnv params) nextEnv body

  def evalElseArms (prevEnv nextEnv : Env) : ExprList → Option Int
    | .nil => some 0
    | .cons a _ => evalExpr prevEnv nextEnv a

  def evalOptExpr (prevEnv nextEnv : Env) : OptExpr → Option Int
    | .none => some 0
    | .some e => evalExpr prevEnv nextEnv e

  def evalExprListSum (prevEnv nextEnv : Env) : ExprList → Option Int
    | .nil => some 0
    | .cons hd tl =>
        match evalExpr prevEnv nextEnv hd, evalExprListSum prevEnv nextEnv tl with
        | some hv, some tv => some (hv + tv)
        | _, _ => none

  def evalFieldListSum (prevEnv nextEnv : Env) : FieldList → Option Int
    | .nil => some 0
    | .cons _ val tl =>
        match evalExpr prevEnv nextEnv val, evalFieldListSum prevEnv nextEnv tl with
        | some vv, some tv => some (vv + tv)
        | _, _ => none

  def evalGuardOpt (prevEnv nextEnv : Env) : OptExpr → Option Bool
    | .none => some true
    | .some ge => (evalExpr prevEnv nextEnv ge).map (fun gv => gv != 0)

  def evalMatchArms (prevEnv nextEnv : Env) (sv : Int) : MatchArmList → Option Int
    | .nil => some sv
    | .cons tag guard body tl =>
        if sv == tag then
          match evalGuardOpt prevEnv nextEnv guard with
          | none => none
          | some true => evalExpr prevEnv nextEnv body
          | some false => evalMatchArms prevEnv nextEnv sv tl
        else
          evalMatchArms prevEnv nextEnv sv tl

  def evalStmt (prevEnv nextEnv : Env) : Stmt → Option (Env × Env)
    | .bind targets val =>
        match evalExpr prevEnv nextEnv val with
        | none => none
        | some v => some (bindTargets prevEnv nextEnv v targets)
    | .exprStmt e =>
        match evalExpr prevEnv nextEnv e with
        | none => none
        | some _ => some (prevEnv, nextEnv)

  def evalStmtList (prevEnv nextEnv : Env) : StmtList → Option (Env × Env)
    | .nil => some (prevEnv, nextEnv)
    | .cons hd tl =>
        match evalStmt prevEnv nextEnv hd with
        | none => none
        | some (p', n') => evalStmtList p' n' tl
end

/-- Two primed environments agree on every symbol in `xs`. -/
def EnvsAgreeOn (e1 e2 : Env) (xs : List SymId) : Prop :=
  ∀ x, x ∈ xs → lookupEnv e1 x = lookupEnv e2 x

private theorem envsAgreeOn_append_left {e1 e2 : Env} {xs ys : List SymId}
    (h : EnvsAgreeOn e1 e2 (xs ++ ys)) : EnvsAgreeOn e1 e2 xs :=
  fun x hx => h x (List.mem_append_left ys hx)

private theorem envsAgreeOn_append_right {e1 e2 : Env} {xs ys : List SymId}
    (h : EnvsAgreeOn e1 e2 (xs ++ ys)) : EnvsAgreeOn e1 e2 ys :=
  fun x hx => h x (List.mem_append_right xs hx)

private theorem lookupEnv_bindTargets_eq (p1 p2 n1 n2 : Env) (v : Int) :
    ∀ (ts : List VarRef),
      (p1 = p2) →
      (bindTargets p1 n1 v ts).1 = (bindTargets p2 n2 v ts).1
  | [], hp => hp
  | .unprimed s :: rest, hp =>
      lookupEnv_bindTargets_eq ((s, v) :: p1) ((s, v) :: p2) n1 n2 v rest (by rw [hp])
  | .primed s :: rest, hp =>
      lookupEnv_bindTargets_eq p1 p2 ((s, v) :: n1) ((s, v) :: n2) v rest hp

private theorem envsAgreeOn_bindTargets (p1 p2 n1 n2 : Env) (v : Int) (xs : List SymId) :
    ∀ (ts : List VarRef),
      EnvsAgreeOn n1 n2 xs →
      EnvsAgreeOn (bindTargets p1 n1 v ts).2 (bindTargets p2 n2 v ts).2 xs
  | [], h => h
  | .unprimed s :: rest, h =>
      envsAgreeOn_bindTargets ((s, v) :: p1) ((s, v) :: p2) n1 n2 v xs rest h
  | .primed s :: rest, h => by
      apply envsAgreeOn_bindTargets p1 p2 ((s, v) :: n1) ((s, v) :: n2) v xs rest
      intro x hx
      simp only [lookupEnv]
      by_cases hEq : (s == x) = true
      · simp [hEq]
      · simp [hEq, h x hx]

mutual
  /-- Theorem 4 (Primed-Environment Congruence): `evalExpr` depends on `nextEnv`
      ONLY through the symbols returned by `collectPrimedReadsExpr e`. -/
  theorem evalExpr_env_congruence (prevEnv n1 n2 : Env) :
      ∀ (e : Expr),
        EnvsAgreeOn n1 n2 (collectPrimedReadsExpr e) →
        evalExpr prevEnv n1 e = evalExpr prevEnv n2 e
    | .lit _, _ => rfl
    | .var (.unprimed _), _ => rfl
    | .var (.primed s), h => h s (by simp [collectPrimedReadsExpr])
    | .unary e, h => by
        simp only [evalExpr]
        rw [evalExpr_env_congruence prevEnv n1 n2 e h]
    | .binary op l r, h => by
        simp only [evalExpr]
        rw [evalExpr_env_congruence prevEnv n1 n2 l (envsAgreeOn_append_left h)]
        rw [evalExpr_env_congruence prevEnv n1 n2 r (envsAgreeOn_append_right h)]
    | .ifElse c t oe, h => by
        simp only [evalExpr]
        have hc := envsAgreeOn_append_left (envsAgreeOn_append_left h)
        have ht := envsAgreeOn_append_right (envsAgreeOn_append_left h)
        have hoe := envsAgreeOn_append_right h
        rw [evalExpr_env_congruence prevEnv n1 n2 c hc]
        cases evalExpr prevEnv n2 c with
        | none => rfl
        | some cv =>
            simp only []
            split
            · exact evalExpr_env_congruence prevEnv n1 n2 t ht
            · exact evalOptExpr_env_congruence prevEnv n1 n2 oe hoe
    | .elseChain base arms, h => by
        simp only [evalExpr]
        have hb := envsAgreeOn_append_left h
        have ha := envsAgreeOn_append_right h
        rw [evalExpr_env_congruence prevEnv n1 n2 base hb]
        cases evalExpr prevEnv n2 base with
        | none => rfl
        | some bv =>
            simp only []
            split
            · rfl
            · exact evalElseArms_env_congruence prevEnv n1 n2 arms ha
    | .call f args, h => by
        simp only [evalExpr]
        rw [evalExpr_env_congruence prevEnv n1 n2 f (envsAgreeOn_append_left h)]
        rw [evalExprListSum_env_congruence prevEnv n1 n2 args (envsAgreeOn_append_right h)]
    | .methodCall r args, h => by
        simp only [evalExpr]
        rw [evalExpr_env_congruence prevEnv n1 n2 r (envsAgreeOn_append_left h)]
        rw [evalExprListSum_env_congruence prevEnv n1 n2 args (envsAgreeOn_append_right h)]
    | .field r _, h => evalExpr_env_congruence prevEnv n1 n2 r h
    | .index r i, h => by
        simp only [evalExpr]
        rw [evalExpr_env_congruence prevEnv n1 n2 r (envsAgreeOn_append_left h)]
        rw [evalExpr_env_congruence prevEnv n1 n2 i (envsAgreeOn_append_right h)]
    | .tuple es, h => evalExprListSum_env_congruence prevEnv n1 n2 es h
    | .array es, h => evalExprListSum_env_congruence prevEnv n1 n2 es h
    | .record fs, h => evalFieldListSum_env_congruence prevEnv n1 n2 fs h
    | .stringInterp hs, h => evalExprListSum_env_congruence prevEnv n1 n2 hs h
    | .matchExpr scr arms, h => by
        simp only [evalExpr]
        rw [evalExpr_env_congruence prevEnv n1 n2 scr (envsAgreeOn_append_left h)]
        cases evalExpr prevEnv n2 scr with
        | none => rfl
        | some sv =>
            exact evalMatchArms_env_congruence prevEnv n1 n2 sv arms (envsAgreeOn_append_right h)
    | .block stmts tail, h => by
        simp only [evalExpr]
        have hss := envsAgreeOn_append_left h
        have ht := envsAgreeOn_append_right h
        have hBlock := evalStmtList_env_congruence prevEnv n1 n2 stmts (collectPrimedReadsOpt tail) hss ht
        cases h1 : evalStmtList prevEnv n1 stmts with
        | none =>
            cases h2 : evalStmtList prevEnv n2 stmts with
            | none => rfl
            | some pn2 => rw [h1, h2] at hBlock; exact False.elim hBlock
        | some pn1 =>
            cases h2 : evalStmtList prevEnv n2 stmts with
            | none => rw [h1, h2] at hBlock; exact False.elim hBlock
            | some pn2 =>
                rcases pn1 with ⟨p1, n1'⟩
                rcases pn2 with ⟨p2, n2'⟩
                rw [h1, h2] at hBlock
                obtain ⟨hpEq, hnAgree⟩ := hBlock
                subst hpEq
                exact evalOptExpr_env_congruence p1 n1' n2' tail hnAgree
    | .loopExpr body, h => evalExpr_env_congruence prevEnv n1 n2 body h
    | .forExpr iters guard body, h => by
        simp only [evalExpr]
        have his := envsAgreeOn_append_left (envsAgreeOn_append_left h)
        have hg := envsAgreeOn_append_right (envsAgreeOn_append_left h)
        have hb := envsAgreeOn_append_right h
        rw [evalExprListSum_env_congruence prevEnv n1 n2 iters his]
        rw [evalOptExpr_env_congruence prevEnv n1 n2 guard hg]
        rw [evalExpr_env_congruence prevEnv n1 n2 body hb]
    | .withExpr base updates, h => by
        simp only [evalExpr]
        rw [evalExpr_env_congruence prevEnv n1 n2 base (envsAgreeOn_append_left h)]
        rw [evalFieldListSum_env_congruence prevEnv n1 n2 updates (envsAgreeOn_append_right h)]
    | .lambda params body, h =>
        evalExpr_env_congruence (extendUnprimedParams prevEnv params) n1 n2 body h

  theorem evalElseArms_env_congruence (prevEnv n1 n2 : Env) :
      ∀ (arms : ExprList),
        EnvsAgreeOn n1 n2 (collectPrimedReadsExprList arms) →
        evalElseArms prevEnv n1 arms = evalElseArms prevEnv n2 arms
    | .nil, _ => rfl
    | .cons a _, h => evalExpr_env_congruence prevEnv n1 n2 a (envsAgreeOn_append_left h)

  theorem evalOptExpr_env_congruence (prevEnv n1 n2 : Env) :
      ∀ (oe : OptExpr),
        EnvsAgreeOn n1 n2 (collectPrimedReadsOpt oe) →
        evalOptExpr prevEnv n1 oe = evalOptExpr prevEnv n2 oe
    | .none, _ => rfl
    | .some e, h => evalExpr_env_congruence prevEnv n1 n2 e h

  theorem evalExprListSum_env_congruence (prevEnv n1 n2 : Env) :
      ∀ (es : ExprList),
        EnvsAgreeOn n1 n2 (collectPrimedReadsExprList es) →
        evalExprListSum prevEnv n1 es = evalExprListSum prevEnv n2 es
    | .nil, _ => rfl
    | .cons hd tl, h => by
        simp only [evalExprListSum]
        rw [evalExpr_env_congruence prevEnv n1 n2 hd (envsAgreeOn_append_left h)]
        rw [evalExprListSum_env_congruence prevEnv n1 n2 tl (envsAgreeOn_append_right h)]

  theorem evalFieldListSum_env_congruence (prevEnv n1 n2 : Env) :
      ∀ (fs : FieldList),
        EnvsAgreeOn n1 n2 (collectPrimedReadsFieldList fs) →
        evalFieldListSum prevEnv n1 fs = evalFieldListSum prevEnv n2 fs
    | .nil, _ => rfl
    | .cons _ val tl, h => by
        simp only [evalFieldListSum]
        rw [evalExpr_env_congruence prevEnv n1 n2 val (envsAgreeOn_append_left h)]
        rw [evalFieldListSum_env_congruence prevEnv n1 n2 tl (envsAgreeOn_append_right h)]

  theorem evalGuardOpt_env_congruence (prevEnv n1 n2 : Env) :
      ∀ (g : OptExpr),
        EnvsAgreeOn n1 n2 (collectPrimedReadsOpt g) →
        evalGuardOpt prevEnv n1 g = evalGuardOpt prevEnv n2 g
    | .none, _ => rfl
    | .some ge, h => by
        simp only [evalGuardOpt]
        rw [evalExpr_env_congruence prevEnv n1 n2 ge h]

  theorem evalMatchArms_env_congruence (prevEnv n1 n2 : Env) (sv : Int) :
      ∀ (arms : MatchArmList),
        EnvsAgreeOn n1 n2 (collectPrimedReadsMatchArms arms) →
        evalMatchArms prevEnv n1 sv arms = evalMatchArms prevEnv n2 sv arms
    | .nil, _ => rfl
    | .cons tag guard body tl, h => by
        simp only [evalMatchArms]
        have hg := envsAgreeOn_append_left (envsAgreeOn_append_left h)
        have hb := envsAgreeOn_append_right (envsAgreeOn_append_left h)
        have htl := envsAgreeOn_append_right h
        split
        · rw [evalGuardOpt_env_congruence prevEnv n1 n2 guard hg]
          cases evalGuardOpt prevEnv n2 guard with
          | none => rfl
          | some b =>
              cases b with
              | true => exact evalExpr_env_congruence prevEnv n1 n2 body hb
              | false => exact evalMatchArms_env_congruence prevEnv n1 n2 sv tl htl
        · exact evalMatchArms_env_congruence prevEnv n1 n2 sv tl htl

  theorem evalStmt_env_congruence (prevEnv n1 n2 : Env) (s : Stmt) (extra : List SymId)
      (hs : EnvsAgreeOn n1 n2 (collectPrimedReadsStmt s))
      (hext : EnvsAgreeOn n1 n2 extra) :
      match evalStmt prevEnv n1 s, evalStmt prevEnv n2 s with
      | none, none => True
      | some (p1, n1'), some (p2, n2') => p1 = p2 ∧ EnvsAgreeOn n1' n2' extra
      | _, _ => False := by
    cases s with
    | bind targets val =>
        simp only [evalStmt]
        rw [evalExpr_env_congruence prevEnv n1 n2 val hs]
        cases evalExpr prevEnv n2 val with
        | none => trivial
        | some v =>
            exact ⟨lookupEnv_bindTargets_eq prevEnv prevEnv n1 n2 v targets rfl,
                   envsAgreeOn_bindTargets prevEnv prevEnv n1 n2 v extra targets hext⟩
    | exprStmt e =>
        simp only [evalStmt]
        rw [evalExpr_env_congruence prevEnv n1 n2 e hs]
        cases evalExpr prevEnv n2 e with
        | none => trivial
        | some _ => exact ⟨rfl, hext⟩

  theorem evalStmtList_env_congruence (prevEnv n1 n2 : Env) :
      ∀ (ss : StmtList) (extra : List SymId),
        EnvsAgreeOn n1 n2 (collectPrimedReadsStmtList ss) →
        EnvsAgreeOn n1 n2 extra →
        match evalStmtList prevEnv n1 ss, evalStmtList prevEnv n2 ss with
        | none, none => True
        | some (p1, n1'), some (p2, n2') => p1 = p2 ∧ EnvsAgreeOn n1' n2' extra
        | _, _ => False
    | .nil, _, _, hext => ⟨rfl, hext⟩
    | .cons hd tl, extra, hss, hext => by
        simp only [evalStmtList]
        have hhd := envsAgreeOn_append_left hss
        have htl := envsAgreeOn_append_right hss
        have hComb : EnvsAgreeOn n1 n2 (collectPrimedReadsStmtList tl ++ extra) := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact htl x h1
          · exact hext x h2
        have hStep := evalStmt_env_congruence prevEnv n1 n2 hd (collectPrimedReadsStmtList tl ++ extra) hhd hComb
        cases h1 : evalStmt prevEnv n1 hd with
        | none =>
            cases h2 : evalStmt prevEnv n2 hd with
            | none => trivial
            | some pn2 => rw [h1, h2] at hStep; exact False.elim hStep
        | some pn1 =>
            cases h2 : evalStmt prevEnv n2 hd with
            | none => rw [h1, h2] at hStep; exact False.elim hStep
            | some pn2 =>
                rcases pn1 with ⟨p1, n1'⟩
                rcases pn2 with ⟨p2, n2'⟩
                rw [h1, h2] at hStep
                obtain ⟨hpEq, hnAgree⟩ := hStep
                subst hpEq
                exact evalStmtList_env_congruence p1 n1' n2' tl extra
                  (envsAgreeOn_append_left hnAgree) (envsAgreeOn_append_right hnAgree)
end

/-- Total previous-step environment (all unprimed loop variables initialized). -/
def PrevEnvTotal (prevEnv : Env) : Prop := ∀ s, (lookupEnv prevEnv s).isSome

private theorem prevEnvTotal_cons (prevEnv : Env) (k : SymId) (v : Int)
    (h : PrevEnvTotal prevEnv) : PrevEnvTotal ((k, v) :: prevEnv) := by
  intro s
  simp only [lookupEnv]
  split
  · rfl
  · exact h s

private theorem prevEnvTotal_extendUnprimed (prevEnv : Env) (h : PrevEnvTotal prevEnv) :
    ∀ (ps : List SymId), PrevEnvTotal (extendUnprimedParams prevEnv ps)
  | [] => h
  | p :: ps => prevEnvTotal_extendUnprimed ((p, 0) :: prevEnv) (prevEnvTotal_cons prevEnv p 0 h) ps

private theorem bindTargets_preserves_total_and_defined (prevEnv nextEnv : Env) (v : Int)
    (hPrev : PrevEnvTotal prevEnv) (xs : List SymId)
    (hNext : ∀ x, x ∈ xs → (lookupEnv nextEnv x).isSome) :
    ∀ (ts : List VarRef),
      PrevEnvTotal (bindTargets prevEnv nextEnv v ts).1 ∧
      (∀ x, x ∈ xs → (lookupEnv (bindTargets prevEnv nextEnv v ts).2 x).isSome)
  | [] => ⟨hPrev, hNext⟩
  | .unprimed s :: rest =>
      bindTargets_preserves_total_and_defined ((s, v) :: prevEnv) nextEnv v
        (prevEnvTotal_cons prevEnv s v hPrev) xs hNext rest
  | .primed s :: rest => by
      apply bindTargets_preserves_total_and_defined prevEnv ((s, v) :: nextEnv) v hPrev xs _ rest
      intro x hx
      simp only [lookupEnv]
      split
      · rfl
      · exact hNext x hx

mutual
  /-- Theorem 5 (Def-Before-Use Definedness): if every unprimed variable is bound
      in `prevEnv` and every primed variable extracted by `collectPrimedReadsExpr e`
      is bound in `nextEnv`, then `evalExpr prevEnv nextEnv e` succeeds (`isSome`). -/
  theorem evalExpr_defined_of_reads_defined (prevEnv nextEnv : Env) (hPrev : PrevEnvTotal prevEnv) :
      ∀ (e : Expr),
        (∀ x, x ∈ collectPrimedReadsExpr e → (lookupEnv nextEnv x).isSome) →
        (evalExpr prevEnv nextEnv e).isSome
    | .lit _, _ => rfl
    | .var (.unprimed s), _ => hPrev s
    | .var (.primed s), hNext => hNext s (by simp [collectPrimedReadsExpr])
    | .unary e, hNext => by
        simp only [evalExpr]
        have he := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev e hNext
        cases h : evalExpr prevEnv nextEnv e <;> simp [h] at he ⊢
    | .binary _ l r, hNext => by
        simp only [evalExpr]
        have hl := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev l
          (fun x hx => hNext x (List.mem_append_left _ hx))
        have hr := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev r
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalExpr prevEnv nextEnv l <;> cases h2 : evalExpr prevEnv nextEnv r <;>
          simp [h1, h2] at hl hr ⊢
    | .ifElse c t oe, hNext => by
        simp only [evalExpr]
        have hc := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev c
          (fun x hx => hNext x (List.mem_append_left _ (List.mem_append_left _ hx)))
        have ht := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev t
          (fun x hx => hNext x (List.mem_append_left _ (List.mem_append_right _ hx)))
        have hoe := evalOptExpr_defined_of_reads_defined prevEnv nextEnv hPrev oe
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalExpr prevEnv nextEnv c with
        | none => simp [h1] at hc
        | some cv =>
            simp only []
            split
            · exact ht
            · exact hoe
    | .elseChain base arms, hNext => by
        simp only [evalExpr]
        have hb := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev base
          (fun x hx => hNext x (List.mem_append_left _ hx))
        cases h1 : evalExpr prevEnv nextEnv base with
        | none => simp [h1] at hb
        | some bv =>
            simp only []
            split
            · rfl
            · exact evalElseArms_defined_of_reads_defined prevEnv nextEnv hPrev arms
                (fun x hx => hNext x (List.mem_append_right _ hx))
    | .call f args, hNext => by
        simp only [evalExpr]
        have hf := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev f
          (fun x hx => hNext x (List.mem_append_left _ hx))
        have ha := evalExprListSum_defined_of_reads_defined prevEnv nextEnv hPrev args
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalExpr prevEnv nextEnv f <;> cases h2 : evalExprListSum prevEnv nextEnv args <;>
          simp [h1, h2] at hf ha ⊢
    | .methodCall r args, hNext => by
        simp only [evalExpr]
        have hr := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev r
          (fun x hx => hNext x (List.mem_append_left _ hx))
        have ha := evalExprListSum_defined_of_reads_defined prevEnv nextEnv hPrev args
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalExpr prevEnv nextEnv r <;> cases h2 : evalExprListSum prevEnv nextEnv args <;>
          simp [h1, h2] at hr ha ⊢
    | .field r _, hNext => evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev r hNext
    | .index r i, hNext => by
        simp only [evalExpr]
        have hr := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev r
          (fun x hx => hNext x (List.mem_append_left _ hx))
        have hi := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev i
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalExpr prevEnv nextEnv r <;> cases h2 : evalExpr prevEnv nextEnv i <;>
          simp [h1, h2] at hr hi ⊢
    | .tuple es, hNext => evalExprListSum_defined_of_reads_defined prevEnv nextEnv hPrev es hNext
    | .array es, hNext => evalExprListSum_defined_of_reads_defined prevEnv nextEnv hPrev es hNext
    | .record fs, hNext => evalFieldListSum_defined_of_reads_defined prevEnv nextEnv hPrev fs hNext
    | .stringInterp hs, hNext => evalExprListSum_defined_of_reads_defined prevEnv nextEnv hPrev hs hNext
    | .matchExpr scr arms, hNext => by
        simp only [evalExpr]
        have hs := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev scr
          (fun x hx => hNext x (List.mem_append_left _ hx))
        cases h1 : evalExpr prevEnv nextEnv scr with
        | none => simp [h1] at hs
        | some sv =>
            exact evalMatchArms_defined_of_reads_defined prevEnv nextEnv hPrev sv arms
              (fun x hx => hNext x (List.mem_append_right _ hx))
    | .block stmts tail, hNext => by
        simp only [evalExpr]
        have hSt := evalStmtList_defined_of_reads_defined prevEnv nextEnv hPrev stmts
          (collectPrimedReadsOpt tail)
          (fun x hx => hNext x (List.mem_append_left _ hx))
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalStmtList prevEnv nextEnv stmts with
        | none => rw [h1] at hSt; exact False.elim hSt
        | some pn =>
            rw [h1] at hSt
            exact evalOptExpr_defined_of_reads_defined pn.1 pn.2 hSt.1 tail hSt.2
    | .loopExpr body, hNext => evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev body hNext
    | .forExpr iters guard body, hNext => by
        simp only [evalExpr]
        have his := evalExprListSum_defined_of_reads_defined prevEnv nextEnv hPrev iters
          (fun x hx => hNext x (List.mem_append_left _ (List.mem_append_left _ hx)))
        have hg := evalOptExpr_defined_of_reads_defined prevEnv nextEnv hPrev guard
          (fun x hx => hNext x (List.mem_append_left _ (List.mem_append_right _ hx)))
        have hb := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev body
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalExprListSum prevEnv nextEnv iters <;>
        cases h2 : evalOptExpr prevEnv nextEnv guard <;>
        cases h3 : evalExpr prevEnv nextEnv body <;>
          simp [h1, h2, h3] at his hg hb ⊢
    | .withExpr base updates, hNext => by
        simp only [evalExpr]
        have hb := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev base
          (fun x hx => hNext x (List.mem_append_left _ hx))
        have hu := evalFieldListSum_defined_of_reads_defined prevEnv nextEnv hPrev updates
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalExpr prevEnv nextEnv base <;> cases h2 : evalFieldListSum prevEnv nextEnv updates <;>
          simp [h1, h2] at hb hu ⊢
    | .lambda params body, hNext =>
        evalExpr_defined_of_reads_defined (extendUnprimedParams prevEnv params) nextEnv
          (prevEnvTotal_extendUnprimed prevEnv hPrev params) body hNext

  theorem evalElseArms_defined_of_reads_defined (prevEnv nextEnv : Env) (hPrev : PrevEnvTotal prevEnv) :
      ∀ (arms : ExprList),
        (∀ x, x ∈ collectPrimedReadsExprList arms → (lookupEnv nextEnv x).isSome) →
        (evalElseArms prevEnv nextEnv arms).isSome
    | .nil, _ => rfl
    | .cons a _, hNext =>
        evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev a
          (fun x hx => hNext x (List.mem_append_left _ hx))

  theorem evalOptExpr_defined_of_reads_defined (prevEnv nextEnv : Env) (hPrev : PrevEnvTotal prevEnv) :
      ∀ (oe : OptExpr),
        (∀ x, x ∈ collectPrimedReadsOpt oe → (lookupEnv nextEnv x).isSome) →
        (evalOptExpr prevEnv nextEnv oe).isSome
    | .none, _ => rfl
    | .some e, hNext => evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev e hNext

  theorem evalExprListSum_defined_of_reads_defined (prevEnv nextEnv : Env) (hPrev : PrevEnvTotal prevEnv) :
      ∀ (es : ExprList),
        (∀ x, x ∈ collectPrimedReadsExprList es → (lookupEnv nextEnv x).isSome) →
        (evalExprListSum prevEnv nextEnv es).isSome
    | .nil, _ => rfl
    | .cons hd tl, hNext => by
        simp only [evalExprListSum]
        have hhd := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev hd
          (fun x hx => hNext x (List.mem_append_left _ hx))
        have htl := evalExprListSum_defined_of_reads_defined prevEnv nextEnv hPrev tl
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalExpr prevEnv nextEnv hd <;> cases h2 : evalExprListSum prevEnv nextEnv tl <;>
          simp [h1, h2] at hhd htl ⊢

  theorem evalFieldListSum_defined_of_reads_defined (prevEnv nextEnv : Env) (hPrev : PrevEnvTotal prevEnv) :
      ∀ (fs : FieldList),
        (∀ x, x ∈ collectPrimedReadsFieldList fs → (lookupEnv nextEnv x).isSome) →
        (evalFieldListSum prevEnv nextEnv fs).isSome
    | .nil, _ => rfl
    | .cons _ val tl, hNext => by
        simp only [evalFieldListSum]
        have hv := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev val
          (fun x hx => hNext x (List.mem_append_left _ hx))
        have htl := evalFieldListSum_defined_of_reads_defined prevEnv nextEnv hPrev tl
          (fun x hx => hNext x (List.mem_append_right _ hx))
        cases h1 : evalExpr prevEnv nextEnv val <;> cases h2 : evalFieldListSum prevEnv nextEnv tl <;>
          simp [h1, h2] at hv htl ⊢

  theorem evalGuardOpt_defined_of_reads_defined (prevEnv nextEnv : Env) (hPrev : PrevEnvTotal prevEnv) :
      ∀ (g : OptExpr),
        (∀ x, x ∈ collectPrimedReadsOpt g → (lookupEnv nextEnv x).isSome) →
        (evalGuardOpt prevEnv nextEnv g).isSome
    | .none, _ => rfl
    | .some ge, hNext => by
        simp only [evalGuardOpt]
        have hge := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev ge hNext
        cases h1 : evalExpr prevEnv nextEnv ge <;> simp [h1] at hge ⊢

  theorem evalMatchArms_defined_of_reads_defined (prevEnv nextEnv : Env)
      (hPrev : PrevEnvTotal prevEnv) (sv : Int) :
      ∀ (arms : MatchArmList),
        (∀ x, x ∈ collectPrimedReadsMatchArms arms → (lookupEnv nextEnv x).isSome) →
        (evalMatchArms prevEnv nextEnv sv arms).isSome
    | .nil, _ => rfl
    | .cons tag guard body tl, hNext => by
        simp only [evalMatchArms]
        have hg := evalGuardOpt_defined_of_reads_defined prevEnv nextEnv hPrev guard
          (fun x hx => hNext x (List.mem_append_left _ (List.mem_append_left _ hx)))
        have hb := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev body
          (fun x hx => hNext x (List.mem_append_left _ (List.mem_append_right _ hx)))
        have htl := evalMatchArms_defined_of_reads_defined prevEnv nextEnv hPrev sv tl
          (fun x hx => hNext x (List.mem_append_right _ hx))
        split
        · cases h1 : evalGuardOpt prevEnv nextEnv guard with
          | none => simp [h1] at hg
          | some b =>
              cases b with
              | true => exact hb
              | false => exact htl
        · exact htl

  theorem evalStmtList_defined_of_reads_defined (prevEnv nextEnv : Env) (hPrev : PrevEnvTotal prevEnv) :
      ∀ (ss : StmtList) (extra : List SymId),
        (∀ x, x ∈ collectPrimedReadsStmtList ss → (lookupEnv nextEnv x).isSome) →
        (∀ x, x ∈ extra → (lookupEnv nextEnv x).isSome) →
        match evalStmtList prevEnv nextEnv ss with
        | none => False
        | some (p', n') => PrevEnvTotal p' ∧ (∀ x, x ∈ extra → (lookupEnv n' x).isSome)
    | .nil, _, _, hExtra => ⟨hPrev, hExtra⟩
    | .cons hd tl, extra, hss, hExtra => by
        simp only [evalStmtList]
        have hhd := fun x hx => hss x (List.mem_append_left _ hx)
        have htl := fun x hx => hss x (List.mem_append_right _ hx)
        cases hd with
        | bind targets val =>
            simp only [evalStmt]
            have hv := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev val hhd
            cases h1 : evalExpr prevEnv nextEnv val with
            | none => simp [h1] at hv
            | some v =>
                have hComb : ∀ x, x ∈ collectPrimedReadsStmtList tl ++ extra → (lookupEnv nextEnv x).isSome := by
                  intro x hx
                  rcases List.mem_append.mp hx with h2 | h3
                  · exact htl x h2
                  · exact hExtra x h3
                have hBT := bindTargets_preserves_total_and_defined prevEnv nextEnv v hPrev
                  (collectPrimedReadsStmtList tl ++ extra) hComb targets
                exact evalStmtList_defined_of_reads_defined _ _ hBT.1 tl extra
                  (fun x hx => hBT.2 x (List.mem_append_left _ hx))
                  (fun x hx => hBT.2 x (List.mem_append_right _ hx))
        | exprStmt e =>
            simp only [evalStmt]
            have he := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev e hhd
            cases h1 : evalExpr prevEnv nextEnv e with
            | none => simp [h1] at he
            | some _ =>
                exact evalStmtList_defined_of_reads_defined prevEnv nextEnv hPrev tl extra htl hExtra
end

/-! === PART 4: PRIMED-DEPENDENCY GRAPH, CYCLES, AND SELF-CYCLE ANALYSIS === -/

/-- Primed target symbols written by a loop-body statement (mirroring `wmap`
    population in `lower_compat.zed:224-239`). -/
def stmtPrimedWrites : Stmt → List SymId
  | .bind targets _ =>
      targets.filterMap (fun r => match r with | .primed s => some s | .unprimed _ => none)
  | .exprStmt _ => []

/-- Primed symbols read by a loop-body statement (using complete S41 extraction). -/
def stmtPrimedReads (s : Stmt) : List SymId :=
  collectPrimedReadsStmt s

/-- Write map: maps each primed symbol `s` to the first statement index writing `s'`. -/
def findWriterIdxAux (stmts : List Stmt) (s : SymId) (idx : Nat) : Option StmtIdx :=
  match stmts with
  | [] => none
  | st :: rest =>
      if s ∈ stmtPrimedWrites st then some idx
      else findWriterIdxAux rest s (idx + 1)

def findWriterIdx (stmts : List Stmt) (s : SymId) : Option StmtIdx :=
  findWriterIdxAux stmts s 0

/-- Directed dependency graph over loop-body statement indices `0 ..< n`. -/
structure LoopDepGraph where
  nodes : List StmtIdx
  deps : StmtIdx → List StmtIdx

/-- Builds the complete primed-dependency graph for `stmts` (INCLUDING self-edges
    `widx == i`, fixing the `widx != i` self-cycle omission in `lower_compat.zed:256`). -/
def buildLoopDepGraph (stmts : List Stmt) : LoopDepGraph where
  nodes := List.range stmts.length
  deps i :=
    match stmts[i]? with
    | none => []
    | some st => (stmtPrimedReads st).filterMap (findWriterIdx stmts)

/-- Legacy dependency graph builder mirroring `lower_compat.zed:184-265`:
    uses incomplete `collectPrimedReadsExprLegacy` AND drops self-edges `widx == i`. -/
def buildLoopDepGraphLegacy (stmts : List Stmt) : LoopDepGraph where
  nodes := List.range stmts.length
  deps i :=
    match stmts[i]? with
    | none => []
    | some st =>
        let rds := match st with
          | .bind _ v => collectPrimedReadsExprLegacy v
          | .exprStmt e => collectPrimedReadsExprLegacy e
        (rds.filterMap (findWriterIdx stmts)).filter (· != i)

/-- `DepEdge g d u`: statement `u` reads a primed variable written by statement `d`,
    so `d` MUST execute strictly before `u`. -/
def DepEdge (g : LoopDepGraph) (d u : StmtIdx) : Prop := d ∈ g.deps u

def GraphClosed (g : LoopDepGraph) : Prop :=
  ∀ u, u ∈ g.nodes → ∀ d, d ∈ g.deps u → d ∈ g.nodes

private theorem findWriterIdxAux_lt (stmts : List Stmt) (s : SymId) :
    ∀ (idx w : Nat), findWriterIdxAux stmts s idx = some w → w < idx + stmts.length := by
  induction stmts with
  | nil => intro idx w h; simp [findWriterIdxAux] at h
  | cons hd tl ih =>
      intro idx w h
      simp only [findWriterIdxAux] at h
      split at h
      · injection h with hEq; subst hEq; simp only [List.length_cons]; omega
      · have hlt := ih (idx + 1) w h
        simp; omega

private theorem findWriterIdxAux_ge (stmts : List Stmt) (s : SymId) :
    ∀ (idx w : Nat), findWriterIdxAux stmts s idx = some w → idx ≤ w := by
  induction stmts with
  | nil => intro idx w h; simp [findWriterIdxAux] at h
  | cons hd tl ih =>
      intro idx w h
      simp only [findWriterIdxAux] at h
      split at h
      · injection h with hEq; subst hEq; omega
      · have hge := ih (idx + 1) w h; omega

private theorem findWriterIdxAux_spec (stmts : List Stmt) (s : SymId) :
    ∀ (idx w : Nat),
      findWriterIdxAux stmts s idx = some w →
      ∃ st, stmts[w - idx]? = some st ∧ s ∈ stmtPrimedWrites st := by
  induction stmts with
  | nil => intro idx w h; simp [findWriterIdxAux] at h
  | cons hd tl ih =>
      intro idx w h
      simp only [findWriterIdxAux] at h
      split at h
      · rename_i hMem
        injection h with hEq; subst hEq
        exact ⟨hd, by simp, hMem⟩
      · have hge := findWriterIdxAux_ge tl s (idx + 1) w h
        obtain ⟨st, hGet, hMem⟩ := ih (idx + 1) w h
        have hSub : w - idx = (w - (idx + 1)) + 1 := by omega
        exact ⟨st, by rw [hSub]; simpa using hGet, hMem⟩

/-- Theorem 6: `buildLoopDepGraph stmts` is always closed and has duplicate-free nodes. -/
theorem buildLoopDepGraph_wf (stmts : List Stmt) :
    (buildLoopDepGraph stmts).nodes.Nodup ∧ GraphClosed (buildLoopDepGraph stmts) := by
  refine ⟨List.nodup_range, ?_⟩
  intro u _ d hd
  simp only [buildLoopDepGraph, List.mem_range] at hd ⊢
  cases hGet : stmts[u]? with
  | none => rw [hGet] at hd; simp at hd
  | some st =>
      rw [hGet] at hd
      obtain ⟨s, _, hw⟩ := List.mem_filterMap.mp hd
      have hlt := findWriterIdxAux_lt stmts s 0 d hw
      omega

/-- Non-empty directed dependency path from `a` to `b`. -/
inductive DepPath (g : LoopDepGraph) : StmtIdx → StmtIdx → Prop where
  | single {a b : StmtIdx} : DepEdge g a b → DepPath g a b
  | step {a b c : StmtIdx} : DepEdge g a b → DepPath g b c → DepPath g a c

def HasCycle (g : LoopDepGraph) : Prop := ∃ u, u ∈ g.nodes ∧ DepPath g u u
def IsAcyclic (g : LoopDepGraph) : Prop := ¬ HasCycle g

def Precedes (ord : List StmtIdx) (a b : StmtIdx) : Prop :=
  ∃ (i j : Nat), i < j ∧ ord[i]? = some a ∧ ord[j]? = some b

/-- Valid topological execution order for `g`: duplicate-free, covers every
    statement index in `g.nodes`, and places every dependency strictly before
    every dependent statement. -/
def IsTopoOrder (g : LoopDepGraph) (ord : List StmtIdx) : Prop :=
  ord.Nodup ∧
  (∀ u, u ∈ ord ↔ u ∈ g.nodes) ∧
  (∀ u, u ∈ g.nodes → ∀ d, d ∈ g.deps u → Precedes ord d u)

/-- Theorem 7: Directed dependency paths are transitive. -/
theorem depPath_trans {g : LoopDepGraph} {a b c : StmtIdx}
    (h1 : DepPath g a b) (h2 : DepPath g b c) : DepPath g a c := by
  induction h1 with
  | single he => exact .step he h2
  | step he _ ih => exact .step he (ih h2)

private theorem nodup_getElem?_inj {α : Type} :
    ∀ (xs : List α) {i j : Nat} {x : α}, xs.Nodup → xs[i]? = some x → xs[j]? = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | _ :: _, 0, _ + 1, _, hNd, hi, hj => by
      simp only [List.nodup_cons] at hNd
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      simp only [List.getElem?_cons_succ] at hj
      subst hi; exact absurd (List.mem_of_getElem? hj) hNd.1
  | _ :: _, _ + 1, 0, _, hNd, hi, hj => by
      simp only [List.nodup_cons] at hNd
      simp only [List.getElem?_cons_succ] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; exact absurd (List.mem_of_getElem? hi) hNd.1
  | _ :: as, _ + 1, _ + 1, _, hNd, hi, hj =>
      congrArg Nat.succ (nodup_getElem?_inj as (List.nodup_cons.mp hNd).2 hi hj)

/-- Theorem 8: Strict precedence is transitive on duplicate-free schedules. -/
theorem precedes_trans_nodup {ord : List StmtIdx} {a b c : StmtIdx}
    (hNd : ord.Nodup) (hab : Precedes ord a b) (hbc : Precedes ord b c) : Precedes ord a c := by
  obtain ⟨i, j, hij, hi, hj⟩ := hab
  obtain ⟨j', k, hjk, hj', hk⟩ := hbc
  have hEq : j = j' := nodup_getElem?_inj ord hNd hj hj'
  subst hEq
  exact ⟨i, k, Nat.lt_trans hij hjk, hi, hk⟩

/-- Theorem 9: Strict precedence is irreflexive on duplicate-free schedules. -/
theorem precedes_irrefl_nodup {ord : List StmtIdx} {u : StmtIdx}
    (hNd : ord.Nodup) : ¬ Precedes ord u u := by
  rintro ⟨i, j, hij, hi, hj⟩
  have hEq : i = j := nodup_getElem?_inj ord hNd hi hj
  omega

private theorem depPath_source_mem {g : LoopDepGraph} {a b : StmtIdx}
    (hClosed : GraphClosed g) (hPath : DepPath g a b) (hb : b ∈ g.nodes) : a ∈ g.nodes := by
  induction hPath with
  | single he => exact hClosed _ hb _ he
  | step he _ ih => exact hClosed _ (ih hb) _ he

/-- Theorem 10: Every directed dependency path strictly respects topological order. -/
theorem topoOrder_depPath_precedes {g : LoopDepGraph} {ord : List StmtIdx} {a b : StmtIdx}
    (hClosed : GraphClosed g) (hTopo : IsTopoOrder g ord)
    (hPath : DepPath g a b) (hb : b ∈ g.nodes) : Precedes ord a b := by
  induction hPath with
  | single he => exact hTopo.2.2 _ hb _ he
  | step he hRest ih =>
      have hMidMem : _ ∈ g.nodes := depPath_source_mem hClosed hRest hb
      exact precedes_trans_nodup hTopo.1 (hTopo.2.2 _ hMidMem _ he) (ih hb)

/-- Theorem 11 (No Cycle Admits a Topological Order): if `IsTopoOrder g ord`,
    then `g` is acyclic (`IsAcyclic g`). -/
theorem topoOrder_implies_acyclic {g : LoopDepGraph} {ord : List StmtIdx}
    (hClosed : GraphClosed g) (hTopo : IsTopoOrder g ord) : IsAcyclic g := by
  rintro ⟨u, hu, hCycle⟩
  exact precedes_irrefl_nodup hTopo.1 (topoOrder_depPath_precedes hClosed hTopo hCycle hu)

/-- Theorem 12 (Self-Cycle Lemma): a direct self-dependency `x' = ... x' ...`
    (`DepEdge g u u`) immediately witnesses `HasCycle g`. -/
theorem selfLoop_implies_hasCycle {g : LoopDepGraph} {u : StmtIdx}
    (hu : u ∈ g.nodes) (hSelf : DepEdge g u u) : HasCycle g :=
  ⟨u, hu, .single hSelf⟩

/-- Theorem 13 (Mutual 2-Cycle Lemma): mutually dependent primed updates
    `u <-> v` immediately witness `HasCycle g`. -/
theorem mutualCycle_implies_hasCycle {g : LoopDepGraph} {u v : StmtIdx}
    (hu : u ∈ g.nodes) (huv : DepEdge g u v) (hvu : DepEdge g v u) : HasCycle g :=
  ⟨u, hu, .step huv (.single hvu)⟩

/-- Theorem 14 (Why `lower_compat.zed:265`'s `if !deps.any_fwd` Short-Circuit
    Misses 1-Cycles): any strictly-decreasing path `a -> ... -> b` with `a > b`
    contains a forward edge `d > u`, whereas a 1-cycle `u -> u` has `d = u`. -/
theorem depPath_strict_increase_has_fwd_edge {g : LoopDepGraph} {a b : StmtIdx}
    (hPath : DepPath g a b) (hGt : a > b) : ∃ d u, DepEdge g d u ∧ d > u := by
  induction hPath with
  | single he => exact ⟨_, _, he, hGt⟩
  | @step x y z he _ ih =>
      by_cases hxy : x > y
      · exact ⟨x, y, he, hxy⟩
      · exact ih (Nat.lt_of_lt_of_le hGt (Nat.le_of_not_lt hxy))

/-! === PART 5: KAHN & 3-COLOR DFS TOPOLOGICAL SCHEDULERS (`E_CYCLE_PRIMED_UPDATE`) === -/

/-- Outcome of topological scheduling: either a valid statement execution order,
    or fail-closed rejection with `E_CYCLE_PRIMED_UPDATE`. -/
inductive TopoResult where
  | ok (order : List StmtIdx)
  | errCycle
  deriving Repr, DecidableEq

/-- A statement `u` is ready when all of its dependencies are already in `done`. -/
def isReady (g : LoopDepGraph) (done : List StmtIdx) (u : StmtIdx) : Bool :=
  (g.deps u).all (fun d => done.contains d)

/-- Kahn-style deterministic topological scheduler (mirroring `lower_compat.zed:266-294`,
    but rejecting cycles fail-closed with `.errCycle` instead of falling back to `stmts`). -/
def kahnLoop (g : LoopDepGraph) : Nat → List StmtIdx → List StmtIdx → TopoResult
  | 0, rem, acc => if rem.isEmpty then .ok acc else .errCycle
  | fuel + 1, rem, acc =>
      if rem.isEmpty then .ok acc
      else
        match rem.find? (isReady g acc) with
        | none => .errCycle
        | some u => kahnLoop g fuel (rem.filter (· != u)) (acc ++ [u])

def kahnTopoSort (g : LoopDepGraph) : TopoResult :=
  kahnLoop g g.nodes.length g.nodes []

private theorem mem_filter_ne_iff {α : Type} [DecidableEq α] (xs : List α) (u x : α) :
    x ∈ xs.filter (· != u) ↔ x ∈ xs ∧ x ≠ u := by
  simp [List.mem_filter]

private theorem nodup_filter_ne {α : Type} [DecidableEq α] {xs : List α} (hNd : xs.Nodup) (u : α) :
    (xs.filter (· != u)).Nodup :=
  List.Pairwise.filter _ hNd

private theorem length_filter_ne_lt {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (u : α), u ∈ xs → (xs.filter (· != u)).length < xs.length
  | [], _, h => by cases h
  | a :: as, u, h => by
      simp only [List.filter_cons]
      by_cases hau : a = u
      · subst hau
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hLe := List.length_filter_le (· != a) as
        omega
      · have hBne : (a != u) = true := bne_iff_ne.mpr hau
        simp only [hBne, ↓reduceIte, List.length_cons]
        have hIn : u ∈ as := by
          cases h with
          | head => exact absurd rfl hau
          | tail _ ht => exact ht
        have hLt := length_filter_ne_lt as u hIn
        omega

private theorem getElem?_append_left_some {α : Type} {xs ys : List α} {i : Nat} {a : α}
    (hi : xs[i]? = some a) : (xs ++ ys)[i]? = some a := by
  have hLt : i < xs.length :=
    match Nat.lt_or_ge i xs.length with
    | .inl h => h
    | .inr h => by
        rw [List.getElem?_eq_none h] at hi
        cases hi
  rw [List.getElem?_append_left hLt]
  exact hi

private theorem getElem?_append_single_end {α : Type} (xs : List α) (u : α) :
    (xs ++ [u])[xs.length]? = some u := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem precedes_append_right {ord : List StmtIdx} {a b : StmtIdx} (tail : List StmtIdx)
    (h : Precedes ord a b) : Precedes (ord ++ tail) a b := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, getElem?_append_left_some hi, getElem?_append_left_some hj⟩

private theorem mem_iff_exists_getElem? {α : Type} {xs : List α} {x : α} :
    x ∈ xs ↔ ∃ i, i < xs.length ∧ xs[i]? = some x := by
  constructor
  · intro h
    induction xs with
    | nil => cases h
    | cons a as ih =>
        cases h with
        | head => exact ⟨0, by simp, rfl⟩
        | tail _ ht =>
            obtain ⟨i, hi, hGet⟩ := ih ht
            exact ⟨i + 1, by simp; omega, by simpa using hGet⟩
  · rintro ⟨_, _, hGet⟩
    exact List.mem_of_getElem? hGet

private theorem precedes_of_mem_append_single {acc : List StmtIdx} {d u : StmtIdx}
    (hd : d ∈ acc) : Precedes (acc ++ [u]) d u := by
  obtain ⟨i, hi, hGet⟩ := mem_iff_exists_getElem?.mp hd
  exact ⟨i, acc.length, hi, getElem?_append_left_some hGet, getElem?_append_single_end acc u⟩

private theorem nodup_append_single {α : Type} {xs : List α} {u : α}
    (hNd : xs.Nodup) (hNotIn : u ∉ xs) : (xs ++ [u]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hNd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  intro hEq; subst hEq
  exact hNotIn ha

private theorem kahnLoop_sound (g : LoopDepGraph) :
    ∀ (fuel : Nat) (rem acc ord : List StmtIdx),
      rem.Nodup →
      acc.Nodup →
      (∀ x, x ∈ rem → x ∉ acc) →
      (∀ x, x ∈ rem ∨ x ∈ acc ↔ x ∈ g.nodes) →
      (∀ u, u ∈ acc → ∀ d, d ∈ g.deps u → Precedes acc d u) →
      kahnLoop g fuel rem acc = .ok ord →
      IsTopoOrder g ord
  | 0, rem, acc, ord, _, hAccNd, _, hPart, hPrec, hRun => by
      simp only [kahnLoop] at hRun
      split at hRun
      · rename_i hEmpty
        injection hRun with hEq; subst hEq
        have hRemNil : rem = [] := List.isEmpty_iff.mp hEmpty
        subst hRemNil
        refine ⟨hAccNd, ?_, ?_⟩
        · intro u; simpa using hPart u
        · intro u hu d hd
          have huAcc : u ∈ acc := (hPart u).mpr hu |>.resolve_left (by simp)
          exact hPrec u huAcc d hd
      · cases hRun
  | fuel + 1, rem, acc, ord, hRemNd, hAccNd, hDisj, hPart, hPrec, hRun => by
      simp only [kahnLoop] at hRun
      split at hRun
      · rename_i hEmpty
        injection hRun with hEq; subst hEq
        have hRemNil : rem = [] := List.isEmpty_iff.mp hEmpty
        subst hRemNil
        refine ⟨hAccNd, ?_, ?_⟩
        · intro u; simpa using hPart u
        · intro u hu d hd
          have huAcc : u ∈ acc := (hPart u).mpr hu |>.resolve_left (by simp)
          exact hPrec u huAcc d hd
      · cases hFind : rem.find? (isReady g acc) with
        | none => rw [hFind] at hRun; cases hRun
        | some u =>
            rw [hFind] at hRun
            have huRem : u ∈ rem := List.mem_of_find?_eq_some hFind
            have huReady : isReady g acc u = true := List.find?_some hFind
            have huNotAcc : u ∉ acc := hDisj u huRem
            apply kahnLoop_sound g fuel (rem.filter (· != u)) (acc ++ [u]) ord
              (nodup_filter_ne hRemNd u)
              (nodup_append_single hAccNd huNotAcc)
              _ _ _ hRun
            · intro x hx
              rw [mem_filter_ne_iff] at hx
              intro hxAcc
              simp only [List.mem_append, List.mem_singleton] at hxAcc
              rcases hxAcc with h1 | h2
              · exact hDisj x hx.1 h1
              · exact hx.2 h2
            · intro x
              constructor
              · intro hx
                rcases hx with h1 | h2
                · rw [mem_filter_ne_iff] at h1
                  exact (hPart x).mp (Or.inl h1.1)
                · simp only [List.mem_append, List.mem_singleton] at h2
                  rcases h2 with h2a | h2b
                  · exact (hPart x).mp (Or.inr h2a)
                  · subst h2b; exact (hPart x).mp (Or.inl huRem)
              · intro hx
                rcases (hPart x).mpr hx with h1 | h2
                · by_cases hxu : x = u
                  · subst hxu; exact Or.inr (by simp)
                  · exact Or.inl ((mem_filter_ne_iff rem u x).mpr ⟨h1, hxu⟩)
                · exact Or.inr (List.mem_append_left [u] h2)
            · intro v hv d hd
              simp only [List.mem_append, List.mem_singleton] at hv
              rcases hv with hvAcc | hvu
              · exact precedes_append_right [u] (hPrec v hvAcc d hd)
              · subst hvu
                have hdInAcc : d ∈ acc := by
                  unfold isReady at huReady
                  have hAll := List.all_eq_true.mp huReady d hd
                  exact List.contains_iff_mem.mp hAll
                exact precedes_of_mem_append_single hdInAcc

/-- Theorem 15 (Kahn Soundness): whenever `kahnTopoSort g = .ok ord` on a
    duplicate-free node list, `ord` is a valid topological order. -/
theorem kahnTopoSort_sound (g : LoopDepGraph) (ord : List StmtIdx)
    (hNd : g.nodes.Nodup) (hRun : kahnTopoSort g = .ok ord) :
    IsTopoOrder g ord :=
  kahnLoop_sound g g.nodes.length g.nodes [] ord hNd List.nodup_nil
    (fun _ _ h => by cases h)
    (fun x => by simp)
    (fun _ h => by cases h)
    hRun

/-- Theorem 16 (Kahn Fail-Closed Cycle Rejection): for ANY cyclic closed graph,
    `kahnTopoSort g` MUST return `.errCycle` (`E_CYCLE_PRIMED_UPDATE`). -/
theorem kahnTopoSort_rejects_cycle (g : LoopDepGraph)
    (hNd : g.nodes.Nodup) (hClosed : GraphClosed g) (hCyc : HasCycle g) :
    kahnTopoSort g = .errCycle := by
  cases hRun : kahnTopoSort g with
  | errCycle => rfl
  | ok ord =>
      have hTopo := kahnTopoSort_sound g ord hNd hRun
      exact absurd hCyc (topoOrder_implies_acyclic hClosed hTopo)

/-! ### Completeness of Kahn on Every Acyclic Graph -/

private theorem walk_no_ready_in_rem (g : LoopDepGraph) (rem acc : List StmtIdx)
    (hClosed : GraphClosed g)
    (hPart : ∀ x, x ∈ rem ∨ x ∈ acc ↔ x ∈ g.nodes)
    (hNoReady : ∀ u, u ∈ rem → isReady g acc u = false) :
    ∀ u, u ∈ rem → ∃ d, d ∈ rem ∧ DepEdge g d u := by
  intro u hu
  have hFalse := hNoReady u hu
  unfold isReady at hFalse
  rw [List.all_eq_false] at hFalse
  obtain ⟨d, hdMem, hdNotAcc⟩ := hFalse
  have huNodes : u ∈ g.nodes := (hPart u).mp (Or.inl hu)
  have hdNodes : d ∈ g.nodes := hClosed u huNodes d hdMem
  rcases (hPart d).mpr hdNodes with hdRem | hdAcc
  · exact ⟨d, hdRem, hdMem⟩
  · have hCont : acc.contains d = true := List.contains_iff_mem.mpr hdAcc
    exact absurd hCont hdNotAcc

private theorem pigeonhole_dup_of_decEq {α : Type} [DecidableEq α] :
    ∀ (visited xs : List α),
      (∀ a, a ∈ visited → a ∈ xs) →
      xs.length < visited.length →
      ¬ visited.Nodup
  | [], _, _, hLt, _ => by simp at hLt
  | v :: vs, xs, hSub, hLt, hNd => by
      rw [List.nodup_cons] at hNd
      have hvIn : v ∈ xs := hSub v (List.mem_cons_self ..)
      have hSub' : ∀ a, a ∈ vs → a ∈ xs.filter (· != v) := by
        intro a ha
        rw [mem_filter_ne_iff]
        refine ⟨hSub a (List.mem_cons_of_mem v ha), ?_⟩
        intro hEq; subst hEq; exact hNd.1 ha
      have hLenLt : (xs.filter (· != v)).length < xs.length := length_filter_ne_lt xs v hvIn
      have hLt' : (xs.filter (· != v)).length < vs.length := by
        simp only [List.length_cons] at hLt
        omega
      exact pigeonhole_dup_of_decEq vs (xs.filter (· != v)) hSub' hLt' hNd.2

private theorem backward_walk_finds_cycle (g : LoopDepGraph) (rem : List StmtIdx)
    (hSub : ∀ x, x ∈ rem → x ∈ g.nodes)
    (hStep : ∀ u, u ∈ rem → ∃ d, d ∈ rem ∧ DepEdge g d u) :
    ∀ (k : Nat) (cur : StmtIdx) (trail : List StmtIdx),
      cur ∈ rem →
      trail.Nodup →
      (∀ x, x ∈ trail → x ∈ rem) →
      (∀ x, x ∈ trail → DepPath g cur x) →
      trail.length + k = rem.length + 1 →
      HasCycle g
  | 0, _, trail, _, hNd, hTrSub, _, hEq => by
      have hLt : rem.length < trail.length := by omega
      exact absurd hNd (pigeonhole_dup_of_decEq trail rem hTrSub hLt)
  | k + 1, cur, trail, hCurRem, hNd, hTrSub, hPaths, hEq => by
      by_cases hCurIn : cur ∈ trail
      · exact ⟨cur, hSub cur hCurRem, hPaths cur hCurIn⟩
      · obtain ⟨d, hdRem, hdEdge⟩ := hStep cur hCurRem
        have hNd' : (cur :: trail).Nodup := List.nodup_cons.mpr ⟨hCurIn, hNd⟩
        have hTrSub' : ∀ x, x ∈ cur :: trail → x ∈ rem := by
          intro x hx
          cases hx with
          | head => exact hCurRem
          | tail _ ht => exact hTrSub x ht
        have hPaths' : ∀ x, x ∈ cur :: trail → DepPath g d x := by
          intro x hx
          cases hx with
          | head => exact .single hdEdge
          | tail _ ht => exact .step hdEdge (hPaths x ht)
        exact backward_walk_finds_cycle g rem hSub hStep k d (cur :: trail)
          hdRem hNd' hTrSub' hPaths' (by simp; omega)

private theorem kahnLoop_errCycle_implies_hasCycle (g : LoopDepGraph) (hClosed : GraphClosed g) :
    ∀ (fuel : Nat) (rem acc : List StmtIdx),
      rem.length ≤ fuel →
      (∀ x, x ∈ rem ∨ x ∈ acc ↔ x ∈ g.nodes) →
      kahnLoop g fuel rem acc = .errCycle →
      HasCycle g
  | 0, rem, _, hFuel, _, hRun => by
      have hNil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hNil
      simp [kahnLoop] at hRun
  | fuel + 1, rem, acc, hFuel, hPart, hRun => by
      simp only [kahnLoop] at hRun
      split at hRun
      · cases hRun
      · rename_i hNotEmpty
        cases hFind : rem.find? (isReady g acc) with
        | none =>
            have hNoReady : ∀ u, u ∈ rem → isReady g acc u = false := by
              intro u hu
              cases hR : isReady g acc u with
              | false => rfl
              | true =>
                  have hNone := List.find?_eq_none.mp hFind u hu
                  exact absurd hR hNone
            have hStep := walk_no_ready_in_rem g rem acc hClosed hPart hNoReady
            have hSub : ∀ x, x ∈ rem → x ∈ g.nodes := fun x hx => (hPart x).mp (Or.inl hx)
            cases hRem : rem with
            | nil => rw [hRem] at hNotEmpty; simp at hNotEmpty
            | cons r0 rs =>
                rw [hRem] at hStep hSub
                exact backward_walk_finds_cycle g (r0 :: rs) hSub hStep
                  ((r0 :: rs).length + 1) r0 [] (List.mem_cons_self ..) List.nodup_nil
                  (fun _ h => by cases h) (fun _ h => by cases h) (by simp)
        | some u =>
            rw [hFind] at hRun
            have huRem : u ∈ rem := List.mem_of_find?_eq_some hFind
            have hLenLt : (rem.filter (· != u)).length < rem.length := length_filter_ne_lt rem u huRem
            apply kahnLoop_errCycle_implies_hasCycle g hClosed fuel
              (rem.filter (· != u)) (acc ++ [u]) (by omega) _ hRun
            intro x
            constructor
            · intro hx
              rcases hx with h1 | h2
              · rw [mem_filter_ne_iff] at h1
                exact (hPart x).mp (Or.inl h1.1)
              · simp only [List.mem_append, List.mem_singleton] at h2
                rcases h2 with h2a | h2b
                · exact (hPart x).mp (Or.inr h2a)
                · subst h2b; exact (hPart x).mp (Or.inl huRem)
            · intro hx
              rcases (hPart x).mpr hx with h1 | h2
              · by_cases hxu : x = u
                · subst hxu; exact Or.inr (by simp)
                · exact Or.inl ((mem_filter_ne_iff rem u x).mpr ⟨h1, hxu⟩)
              · exact Or.inr (List.mem_append_left [u] h2)

/-- Theorem 17 (Kahn Completeness on Every Acyclic Graph): every well-formed
    acyclic dependency graph succeeds in `kahnTopoSort` and produces a valid
    topological order. -/
theorem kahnTopoSort_complete_of_acyclic (g : LoopDepGraph)
    (hNd : g.nodes.Nodup) (hClosed : GraphClosed g) (hAcyc : IsAcyclic g) :
    ∃ ord, kahnTopoSort g = .ok ord ∧ IsTopoOrder g ord := by
  cases hRun : kahnTopoSort g with
  | ok ord => exact ⟨ord, rfl, kahnTopoSort_sound g ord hNd hRun⟩
  | errCycle =>
      have hCyc := kahnLoop_errCycle_implies_hasCycle g hClosed g.nodes.length g.nodes []
        (Nat.le_refl _) (fun x => by simp) hRun
      exact absurd hCyc hAcyc

/-- Theorem 18 (Exact Kahn Cycle-Detection Biconditional): on any well-formed
    dependency graph, `kahnTopoSort g = .errCycle ↔ HasCycle g`. -/
theorem kahnTopoSort_errCycle_iff_hasCycle (g : LoopDepGraph)
    (hNd : g.nodes.Nodup) (hClosed : GraphClosed g) :
    kahnTopoSort g = .errCycle ↔ HasCycle g := by
  constructor
  · intro hErr
    exact kahnLoop_errCycle_implies_hasCycle g hClosed g.nodes.length g.nodes []
      (Nat.le_refl _) (fun x => by simp) hErr
  · exact kahnTopoSort_rejects_cycle g hNd hClosed

/-! ### 3-Color DFS Topological Scheduler (`dfsTopoSort`) -/

/- DFS post-order topological sort (dependencies visited before dependents).
   Returns `.errCycle` (`E_CYCLE_PRIMED_UPDATE`) whenever a back-edge hits an
   ancestor in `visiting` (gray set). -/
mutual
  def dfsVisit (g : LoopDepGraph) :
      Nat → List StmtIdx → List StmtIdx → StmtIdx → TopoResult
    | 0, _, _, _ => .errCycle
    | fuel + 1, visiting, done, u =>
        if done.contains u then .ok done
        else if visiting.contains u then .errCycle
        else
          match dfsVisitList g fuel (u :: visiting) done (g.deps u) with
          | .errCycle => .errCycle
          | .ok done' => .ok (done' ++ [u])

  def dfsVisitList (g : LoopDepGraph) :
      Nat → List StmtIdx → List StmtIdx → List StmtIdx → TopoResult
    | _, _, done, [] => .ok done
    | 0, _, _, _ :: _ => .errCycle
    | fuel + 1, visiting, done, u :: us =>
        match dfsVisit g fuel visiting done u with
        | .errCycle => .errCycle
        | .ok done' => dfsVisitList g fuel visiting done' us
end

/-- Top-level 3-color DFS topological sort over `g.nodes`. -/
def dfsTopoSort (g : LoopDepGraph) : TopoResult :=
  dfsVisitList g (2 * (g.nodes.length + 1) * (g.nodes.length + 1) + 4) [] [] g.nodes

/-- Invariant maintained by `done` during DFS post-order accumulation:
    every node in `done` is in `g.nodes`, `done` is duplicate-free, and for
    every `v ∈ done` all dependencies of `v` already precede `v` in `done`. -/
def DfsDoneInv (g : LoopDepGraph) (done : List StmtIdx) : Prop :=
  done.Nodup ∧
  (∀ x, x ∈ done → x ∈ g.nodes) ∧
  (∀ v, v ∈ done → ∀ d, d ∈ g.deps v → Precedes done d v)

private theorem dfs_mem_of_ext {d1 d2 : List StmtIdx} (hExt : ∃ suf, d2 = d1 ++ suf)
    {x : StmtIdx} (hx : x ∈ d1) : x ∈ d2 := by
  obtain ⟨suf, rfl⟩ := hExt
  exact List.mem_append_left suf hx

private theorem dfs_ext_trans {d1 d2 d3 : List StmtIdx}
    (h12 : ∃ s1, d2 = d1 ++ s1) (h23 : ∃ s2, d3 = d2 ++ s2) : ∃ s3, d3 = d1 ++ s3 := by
  obtain ⟨s1, rfl⟩ := h12
  obtain ⟨s2, rfl⟩ := h23
  exact ⟨s1 ++ s2, by rw [List.append_assoc]⟩

mutual
  private theorem dfsVisit_sound (g : LoopDepGraph) (hClosed : GraphClosed g) :
      ∀ (fuel : Nat) (visiting done res : List StmtIdx) (u : StmtIdx),
        u ∈ g.nodes →
        DfsDoneInv g done →
        (∀ x, x ∈ visiting → x ∉ done) →
        dfsVisit g fuel visiting done u = .ok res →
        DfsDoneInv g res ∧ (∃ suf, res = done ++ suf) ∧ u ∈ res ∧
        (∀ x, x ∈ visiting → x ∉ res)
    | 0, _, _, _, _, _, _, _, hRun => by simp [dfsVisit] at hRun
    | fuel + 1, visiting, done, res, u, huNodes, hInv, hVisDisj, hRun => by
        simp only [dfsVisit] at hRun
        by_cases hInDone : done.contains u = true
        · simp only [hInDone, ↓reduceIte] at hRun
          injection hRun with hEq; subst hEq
          have huDone : u ∈ done := List.contains_iff_mem.mp hInDone
          exact ⟨hInv, ⟨[], by simp⟩, huDone, hVisDisj⟩
        · simp only [hInDone, Bool.false_eq_true, ↓reduceIte] at hRun
          by_cases hInVis : visiting.contains u = true
          · simp only [hInVis, ↓reduceIte] at hRun; cases hRun
          · simp only [hInVis, Bool.false_eq_true, ↓reduceIte] at hRun
            cases hSub : dfsVisitList g fuel (u :: visiting) done (g.deps u) with
            | errCycle => rw [hSub] at hRun; cases hRun
            | ok done' =>
                rw [hSub] at hRun
                injection hRun with hEq; subst hEq
                have huNotDone : u ∉ done := fun hMem => hInDone (List.contains_iff_mem.mpr hMem)
                have hVisDisj' : ∀ x, x ∈ u :: visiting → x ∉ done := by
                  intro x hx
                  cases hx with
                  | head => exact huNotDone
                  | tail _ ht => exact hVisDisj x ht
                have hDepsNodes : ∀ d, d ∈ g.deps u → d ∈ g.nodes := hClosed u huNodes
                obtain ⟨hInv', hExt', hDepsIn, hVisDisj''⟩ :=
                  dfsVisitList_sound g hClosed fuel (u :: visiting) done done' (g.deps u)
                    hDepsNodes hInv hVisDisj' hSub
                have huNotDone' : u ∉ done' := hVisDisj'' u (List.mem_cons_self ..)
                have hInvRes : DfsDoneInv g (done' ++ [u]) := by
                  refine ⟨nodup_append_single hInv'.1 huNotDone', ?_, ?_⟩
                  · intro x hx
                    simp only [List.mem_append, List.mem_singleton] at hx
                    rcases hx with hx1 | hx2
                    · exact hInv'.2.1 x hx1
                    · subst hx2; exact huNodes
                  · intro v hv d hd
                    simp only [List.mem_append, List.mem_singleton] at hv
                    rcases hv with hv1 | hv2
                    · exact precedes_append_right [u] (hInv'.2.2 v hv1 d hd)
                    · subst hv2
                      exact precedes_of_mem_append_single (hDepsIn d hd)
                have hExtRes : ∃ suf, done' ++ [u] = done ++ suf :=
                  dfs_ext_trans hExt' ⟨[u], rfl⟩
                have hVisRes : ∀ x, x ∈ visiting → x ∉ done' ++ [u] := by
                  intro x hx hxMem
                  simp only [List.mem_append, List.mem_singleton] at hxMem
                  rcases hxMem with h1 | h2
                  · exact hVisDisj'' x (List.mem_cons_of_mem u hx) h1
                  · subst h2
                    exact hInVis (List.contains_iff_mem.mpr hx)
                exact ⟨hInvRes, hExtRes, by simp, hVisRes⟩

  private theorem dfsVisitList_sound (g : LoopDepGraph) (hClosed : GraphClosed g) :
      ∀ (fuel : Nat) (visiting done res : List StmtIdx) (us : List StmtIdx),
        (∀ u, u ∈ us → u ∈ g.nodes) →
        DfsDoneInv g done →
        (∀ x, x ∈ visiting → x ∉ done) →
        dfsVisitList g fuel visiting done us = .ok res →
        DfsDoneInv g res ∧ (∃ suf, res = done ++ suf) ∧
        (∀ u, u ∈ us → u ∈ res) ∧ (∀ x, x ∈ visiting → x ∉ res)
    | _, _, done, res, [], _, hInv, hVisDisj, hRun => by
        simp only [dfsVisitList] at hRun
        injection hRun with hEq; subst hEq
        exact ⟨hInv, ⟨[], by simp⟩, (fun _ h => by cases h), hVisDisj⟩
    | 0, _, _, _, _ :: _, _, _, _, hRun => by simp [dfsVisitList] at hRun
    | fuel + 1, visiting, done, res, u :: us, hUsNodes, hInv, hVisDisj, hRun => by
        simp only [dfsVisitList] at hRun
        cases h1 : dfsVisit g fuel visiting done u with
        | errCycle => rw [h1] at hRun; cases hRun
        | ok done' =>
            rw [h1] at hRun
            have huNode : u ∈ g.nodes := hUsNodes u (List.mem_cons_self ..)
            have hRestNodes : ∀ v, v ∈ us → v ∈ g.nodes :=
              fun v hv => hUsNodes v (List.mem_cons_of_mem u hv)
            obtain ⟨hInv1, hExt1, huIn1, hVis1⟩ :=
              dfsVisit_sound g hClosed fuel visiting done done' u huNode hInv hVisDisj h1
            obtain ⟨hInv2, hExt2, hUsIn2, hVis2⟩ :=
              dfsVisitList_sound g hClosed fuel visiting done' res us hRestNodes hInv1 hVis1 hRun
            refine ⟨hInv2, dfs_ext_trans hExt1 hExt2, ?_, hVis2⟩
            intro v hv
            cases hv with
            | head => exact dfs_mem_of_ext hExt2 huIn1
            | tail _ ht => exact hUsIn2 v ht
end

/-- Theorem 19 (3-Color DFS Soundness): whenever `dfsTopoSort g = .ok ord` on a
    closed graph, `ord` is a valid topological order. -/
theorem dfsTopoSort_sound (g : LoopDepGraph) (ord : List StmtIdx)
    (hClosed : GraphClosed g) (hRun : dfsTopoSort g = .ok ord) :
    IsTopoOrder g ord := by
  have hInit : DfsDoneInv g [] :=
    ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨hInv, _, hCovers, _⟩ :=
    dfsVisitList_sound g hClosed _ [] [] ord g.nodes (fun _ h => h) hInit
      (fun _ h => by cases h) hRun
  refine ⟨hInv.1, ?_, ?_⟩
  · intro u
    exact ⟨hInv.2.1 u, hCovers u⟩
  · intro u hu d hd
    exact hInv.2.2 u (hCovers u hu) d hd

/-- Theorem 20 (3-Color DFS Fail-Closed Cycle Rejection): for ANY cyclic closed
    graph, `dfsTopoSort g` MUST return `.errCycle` (`E_CYCLE_PRIMED_UPDATE`). -/
theorem dfsTopoSort_rejects_cycle (g : LoopDepGraph)
    (hClosed : GraphClosed g) (hCyc : HasCycle g) :
    dfsTopoSort g = .errCycle := by
  cases hRun : dfsTopoSort g with
  | errCycle => rfl
  | ok ord =>
      have hTopo := dfsTopoSort_sound g ord hClosed hRun
      exact absurd hCyc (topoOrder_implies_acyclic hClosed hTopo)

/-! === PART 6: END-TO-END LOOP-STEP EXECUTION SOUNDNESS === -/

/-- Executes a single statement `st` in a loop step, keeping `prevEnv` fixed
    across top-level statements and updating `nextEnv` with any primed targets. -/
def execLoopStmt (prevEnv nextEnv : Env) : Stmt → Option Env
  | .bind targets val =>
      match evalExpr prevEnv nextEnv val with
      | none => none
      | some v => some (bindTargets prevEnv nextEnv v targets).2
  | .exprStmt e =>
      match evalExpr prevEnv nextEnv e with
      | none => none
      | some _ => some nextEnv

/-- Executes loop-body statements `stmts` along a scheduled order `ord`. -/
def execLoopStepAlongOrder (stmts : List Stmt) (prevEnv : Env) (nextEnv : Env) :
    List StmtIdx → Option Env
  | [] => some nextEnv
  | idx :: rest =>
      match stmts[idx]? with
      | none => none
      | some st =>
          match execLoopStmt prevEnv nextEnv st with
          | none => none
          | some nextEnv' => execLoopStepAlongOrder stmts prevEnv nextEnv' rest

/-- Full Stage 1 S41 loop-step pipeline (Kahn): extract complete primed reads,
    build dependency graph (including self-edges), run Kahn topological sort,
    reject cycles fail-closed with `none`, and execute in topological order. -/
def runLoopStepKahn (stmts : List Stmt) (prevEnv : Env) : Option Env :=
  match kahnTopoSort (buildLoopDepGraph stmts) with
  | .errCycle => none
  | .ok ord => execLoopStepAlongOrder stmts prevEnv [] ord

/-- Full Stage 1 S41 loop-step pipeline (3-color DFS). -/
def runLoopStepDfs (stmts : List Stmt) (prevEnv : Env) : Option Env :=
  match dfsTopoSort (buildLoopDepGraph stmts) with
  | .errCycle => none
  | .ok ord => execLoopStepAlongOrder stmts prevEnv [] ord

/-- Legacy buggy loop-step pipeline mirroring `lower_compat.zed:184-297`:
    uses `buildLoopDepGraphLegacy` AND falls back to source order on cycle. -/
def runLoopStepLegacy (stmts : List Stmt) (prevEnv : Env) : Option Env :=
  let ord := match kahnTopoSort (buildLoopDepGraphLegacy stmts) with
    | .ok o => o
    | .errCycle => List.range stmts.length
  execLoopStepAlongOrder stmts prevEnv [] ord

/-- Every primed variable read anywhere in `stmts` has a writer in `stmts`, and
    every primed variable is written by at most one statement (unique writer). -/
def LoopBodyWellFormed (stmts : List Stmt) : Prop :=
  (∀ (i : Nat) (st : Stmt), stmts[i]? = some st →
    ∀ x, x ∈ stmtPrimedReads st → (findWriterIdx stmts x).isSome) ∧
  (∀ (i j : Nat) (st1 st2 : Stmt) (x : SymId),
    stmts[i]? = some st1 → stmts[j]? = some st2 →
    x ∈ stmtPrimedWrites st1 → x ∈ stmtPrimedWrites st2 → i = j)

private theorem bindTargets_preserves_defined_primed (prevEnv nextEnv : Env) (v : Int) (x : SymId) :
    ∀ (ts : List VarRef),
      (lookupEnv nextEnv x).isSome →
      (lookupEnv (bindTargets prevEnv nextEnv v ts).2 x).isSome
  | [], h => h
  | .unprimed _ :: rest, h => bindTargets_preserves_defined_primed _ nextEnv v x rest h
  | .primed s :: rest, h => by
      apply bindTargets_preserves_defined_primed prevEnv ((s, v) :: nextEnv) v x rest
      simp only [lookupEnv]
      split
      · rfl
      · exact h

private theorem bindTargets_defines_primed (prevEnv nextEnv : Env) (v : Int) (x : SymId) :
    ∀ (ts : List VarRef),
      (.primed x) ∈ ts →
      (lookupEnv (bindTargets prevEnv nextEnv v ts).2 x).isSome
  | [], h => by cases h
  | .unprimed _ :: rest, h => by
      cases h with
      | tail _ ht => exact bindTargets_defines_primed _ nextEnv v x rest ht
  | .primed s :: rest, h => by
      cases h with
      | head =>
          exact bindTargets_preserves_defined_primed prevEnv ((x, v) :: nextEnv) v x rest
            (by simp [lookupEnv])
      | tail _ ht =>
          exact bindTargets_defines_primed prevEnv ((s, v) :: nextEnv) v x rest ht

private theorem mem_stmtPrimedWrites_iff (targets : List VarRef) (v : Expr) (x : SymId) :
    x ∈ stmtPrimedWrites (.bind targets v) ↔ (.primed x) ∈ targets := by
  simp only [stmtPrimedWrites, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hMap⟩
    cases r with
    | unprimed _ => cases hMap
    | primed s => injection hMap with hEq; subst hEq; exact hr
  · intro hIn
    exact ⟨.primed x, hIn, rfl⟩

private theorem execLoopStepAlongOrder_sound (stmts : List Stmt) (prevEnv : Env)
    (hPrev : PrevEnvTotal prevEnv) (hWf : LoopBodyWellFormed stmts) :
    ∀ (done rest : List StmtIdx) (nextEnv : Env),
      IsTopoOrder (buildLoopDepGraph stmts) (done ++ rest) →
      (∀ (w : Nat) (st : Stmt) (x : SymId), w ∈ done → stmts[w]? = some st → x ∈ stmtPrimedWrites st →
        (lookupEnv nextEnv x).isSome) →
      (execLoopStepAlongOrder stmts prevEnv nextEnv rest).isSome
  | _, [], _, _, _ => rfl
  | done, u :: rest, nextEnv, hTopo, hDef => by
      have huInOrd : u ∈ done ++ u :: rest := by simp
      have huInNodes : u ∈ (buildLoopDepGraph stmts).nodes := (hTopo.2.1 u).mp huInOrd
      have huLt : u < stmts.length := List.mem_range.mp huInNodes
      obtain ⟨st, hSt⟩ : ∃ st, stmts[u]? = some st := by
        cases hG : stmts[u]? with
        | none =>
            have hGe : stmts.length ≤ u := List.getElem?_eq_none_iff.mp hG
            exact absurd huLt (Nat.not_lt.mpr hGe)
        | some s => exact ⟨s, rfl⟩
      have hReadsDef : ∀ x, x ∈ stmtPrimedReads st → (lookupEnv nextEnv x).isSome := by
        intro x hx
        have hWriterSome := hWf.1 u st hSt x hx
        cases hW : findWriterIdx stmts x with
        | none => rw [hW] at hWriterSome; cases hWriterSome
        | some w =>
            have hDep : w ∈ (buildLoopDepGraph stmts).deps u := by
              simp only [buildLoopDepGraph, hSt, List.mem_filterMap]
              exact ⟨x, hx, hW⟩
            have hPrec : Precedes (done ++ u :: rest) w u := hTopo.2.2 u huInNodes w hDep
            obtain ⟨iw, iu, hLtIdx, hGetW, hGetU⟩ := hPrec
            have hGetUDone : (done ++ u :: rest)[done.length]? = some u := by
              rw [List.getElem?_append_right (Nat.le_refl _)]
              simp
            have hIuEq : iu = done.length := nodup_getElem?_inj (done ++ u :: rest) hTopo.1 hGetU hGetUDone
            subst hIuEq
            have hGetWLeft : done[iw]? = some w := by
              rw [List.getElem?_append_left hLtIdx] at hGetW
              exact hGetW
            have hwDone : w ∈ done := List.mem_of_getElem? hGetWLeft
            obtain ⟨stw, hStw, hxWr⟩ := findWriterIdxAux_spec stmts x 0 w hW
            simp only [Nat.sub_zero] at hStw
            exact hDef w stw x hwDone hStw hxWr
      simp only [execLoopStepAlongOrder, hSt]
      cases st with
      | exprStmt e =>
          simp only [execLoopStmt]
          have he := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev e hReadsDef
          cases hEv : evalExpr prevEnv nextEnv e with
          | none => simp [hEv] at he
          | some _ =>
              have hEqAssoc : (done ++ [u]) ++ rest = done ++ u :: rest := by simp
              apply execLoopStepAlongOrder_sound stmts prevEnv hPrev hWf (done ++ [u]) rest nextEnv
                (hEqAssoc ▸ hTopo)
              intro w stw x hwDone' hStw hxWr
              simp only [List.mem_append, List.mem_singleton] at hwDone'
              rcases hwDone' with h1 | h2
              · exact hDef w stw x h1 hStw hxWr
              · subst h2
                rw [hSt] at hStw; injection hStw with hEqSt; subst hEqSt
                simp [stmtPrimedWrites] at hxWr
      | bind targets val =>
          simp only [execLoopStmt]
          have hv := evalExpr_defined_of_reads_defined prevEnv nextEnv hPrev val hReadsDef
          cases hEv : evalExpr prevEnv nextEnv val with
          | none => simp [hEv] at hv
          | some v =>
              have hEqAssoc : (done ++ [u]) ++ rest = done ++ u :: rest := by simp
              apply execLoopStepAlongOrder_sound stmts prevEnv hPrev hWf (done ++ [u]) rest
                (bindTargets prevEnv nextEnv v targets).2 (hEqAssoc ▸ hTopo)
              intro w stw x hwDone' hStw hxWr
              simp only [List.mem_append, List.mem_singleton] at hwDone'
              rcases hwDone' with h1 | h2
              · exact bindTargets_preserves_defined_primed prevEnv nextEnv v x targets
                  (hDef w stw x h1 hStw hxWr)
              · subst h2
                rw [hSt] at hStw; injection hStw with hEqSt; subst hEqSt
                have hInTargets : (.primed x) ∈ targets := (mem_stmtPrimedWrites_iff targets val x).mp hxWr
                exact bindTargets_defines_primed prevEnv nextEnv v x targets hInTargets

/-- Theorem 21 (End-to-End Def-Before-Use Soundness): for any well-formed loop
    body `stmts` with a valid topological order `ord` (e.g. from `kahnTopoSort`
    or `dfsTopoSort`), executing `stmts` along `ord` NEVER faults on a primed
    use-before-def (`isSome`). -/
theorem execLoopStep_topo_def_before_use (stmts : List Stmt) (prevEnv : Env) (ord : List StmtIdx)
    (hPrev : PrevEnvTotal prevEnv)
    (hWf : LoopBodyWellFormed stmts)
    (hTopo : IsTopoOrder (buildLoopDepGraph stmts) ord) :
    (execLoopStepAlongOrder stmts prevEnv [] ord).isSome :=
  execLoopStepAlongOrder_sound stmts prevEnv hPrev hWf [] ord [] hTopo (fun _ _ _ h => by cases h)

/-- Theorem 22 (End-to-End Acyclic Loop Step Succeeds in Kahn): every
    well-formed acyclic loop body succeeds under `runLoopStepKahn`. -/
theorem runLoopStepKahn_succeeds_of_acyclic (stmts : List Stmt) (prevEnv : Env)
    (hPrev : PrevEnvTotal prevEnv)
    (hWf : LoopBodyWellFormed stmts)
    (hAcyc : IsAcyclic (buildLoopDepGraph stmts)) :
    (runLoopStepKahn stmts prevEnv).isSome := by
  have hGwf := buildLoopDepGraph_wf stmts
  obtain ⟨ord, hKahn, hTopo⟩ := kahnTopoSort_complete_of_acyclic _ hGwf.1 hGwf.2 hAcyc
  unfold runLoopStepKahn
  rw [hKahn]
  exact execLoopStep_topo_def_before_use stmts prevEnv ord hPrev hWf hTopo

/-- Theorem 23 (End-to-End Cyclic Loop Step Fails Closed in Both Kahn & DFS):
    every cyclic loop body is rejected fail-closed (`none` / `E_CYCLE_PRIMED_UPDATE`)
    by BOTH `runLoopStepKahn` and `runLoopStepDfs`. -/
theorem runLoopStep_rejects_cycle (stmts : List Stmt) (prevEnv : Env)
    (hCyc : HasCycle (buildLoopDepGraph stmts)) :
    runLoopStepKahn stmts prevEnv = none ∧ runLoopStepDfs stmts prevEnv = none := by
  have hGwf := buildLoopDepGraph_wf stmts
  have hK := kahnTopoSort_rejects_cycle _ hGwf.1 hGwf.2 hCyc
  have hD := dfsTopoSort_rejects_cycle _ hGwf.2 hCyc
  simp [runLoopStepKahn, runLoopStepDfs, hK, hD]

/-! === PART 7: POSITIVE SOUNDNESS & NEGATIVE COUNTEREXAMPLES (ALL S41 BUG CLASSES) === -/

section Counterexamples

def symA : SymId := 1
def symB : SymId := 2
def symC : SymId := 3
def symD : SymId := 4
def symX : SymId := 5
def symFlag : SymId := 6
def symTmp : SymId := 7
def symField : SymId := 8
def symZ : SymId := 9

def basePrevEnv : Env :=
  [(symA, 1), (symB, 2), (symC, 3), (symD, 4), (symX, 10), (symFlag, 1), (symTmp, 0), (symZ, 0)]

/-- **Bug Class 1a (`match` arm body hidden primed read):**
    `s0: b' = match flag { 1 => a' + 1 }`; `s1: a' = 10`.
    Legacy extractor misses `a'` inside `match`, leaves source order `[0, 1]`,
    and crashes (`none`); S41 reorders to `[1, 0]` and computes `b' = 11`. -/
def progMatchBody : List Stmt :=
  [ .bind [.primed symB]
      (.matchExpr (.var (.unprimed symFlag))
        (.cons 1 .none (.binary .add (.var (.primed symA)) (.lit 1)) .nil))
  , .bind [.primed symA] (.lit 10) ]

theorem neg_bug1a_match_body_legacy_fails_s41_succeeds :
    collectPrimedReadsExprLegacy
      (.matchExpr (.var (.unprimed symFlag))
        (.cons 1 .none (.binary .add (.var (.primed symA)) (.lit 1)) .nil)) = [] ∧
    runLoopStepLegacy progMatchBody basePrevEnv = none ∧
    kahnTopoSort (buildLoopDepGraph progMatchBody) = .ok [1, 0] ∧
    dfsTopoSort (buildLoopDepGraph progMatchBody) = .ok [1, 0] ∧
    (runLoopStepKahn progMatchBody basePrevEnv).bind (fun e => lookupEnv e symB) = some 11 ∧
    (runLoopStepDfs progMatchBody basePrevEnv).bind (fun e => lookupEnv e symB) = some 11 := by
  decide

/-- **Bug Class 1b (`match` arm guard hidden primed read):**
    `s0: b' = match flag { 1 if a' => 42 }`; `s1: a' = 5`. -/
def progMatchGuard : List Stmt :=
  [ .bind [.primed symB]
      (.matchExpr (.var (.unprimed symFlag))
        (.cons 1 (.some (.var (.primed symA))) (.lit 42) .nil))
  , .bind [.primed symA] (.lit 5) ]

theorem neg_bug1b_match_guard_legacy_fails_s41_succeeds :
    runLoopStepLegacy progMatchGuard basePrevEnv = none ∧
    kahnTopoSort (buildLoopDepGraph progMatchGuard) = .ok [1, 0] ∧
    dfsTopoSort (buildLoopDepGraph progMatchGuard) = .ok [1, 0] ∧
    (runLoopStepKahn progMatchGuard basePrevEnv).bind (fun e => lookupEnv e symB) = some 42 := by
  decide

/-- **Bug Class 1c (`block` inner statement & tail hidden primed read):**
    `s0: b' = { tmp = a' * 2; tmp + 1 }`; `s1: a' = 7`. -/
def progBlock : List Stmt :=
  [ .bind [.primed symB]
      (.block
        (.cons (.bind [.unprimed symTmp] (.binary .mul (.var (.primed symA)) (.lit 2))) .nil)
        (.some (.binary .add (.var (.unprimed symTmp)) (.lit 1))))
  , .bind [.primed symA] (.lit 7) ]

theorem neg_bug1c_block_legacy_fails_s41_succeeds :
    runLoopStepLegacy progBlock basePrevEnv = none ∧
    kahnTopoSort (buildLoopDepGraph progBlock) = .ok [1, 0] ∧
    dfsTopoSort (buildLoopDepGraph progBlock) = .ok [1, 0] ∧
    (runLoopStepKahn progBlock basePrevEnv).bind (fun e => lookupEnv e symB) = some 15 := by
  decide

/-- **Bug Class 1d (nested `loop` hidden primed read):**
    `s0: b' = loop { a' + 3 }`; `s1: a' = 4`. -/
def progLoop : List Stmt :=
  [ .bind [.primed symB] (.loopExpr (.binary .add (.var (.primed symA)) (.lit 3)))
  , .bind [.primed symA] (.lit 4) ]

theorem neg_bug1d_loop_legacy_fails_s41_succeeds :
    runLoopStepLegacy progLoop basePrevEnv = none ∧
    kahnTopoSort (buildLoopDepGraph progLoop) = .ok [1, 0] ∧
    dfsTopoSort (buildLoopDepGraph progLoop) = .ok [1, 0] ∧
    (runLoopStepKahn progLoop basePrevEnv).bind (fun e => lookupEnv e symB) = some 7 := by
  decide

/-- **Bug Class 1e (`for` iter/guard/body hidden primed read):**
    `s0: b' = for _ in [a'] where a' { a' + 1 }`; `s1: a' = 3`. -/
def progFor : List Stmt :=
  [ .bind [.primed symB]
      (.forExpr (.cons (.var (.primed symA)) .nil)
                (.some (.var (.primed symA)))
                (.binary .add (.var (.primed symA)) (.lit 1)))
  , .bind [.primed symA] (.lit 3) ]

theorem neg_bug1e_for_legacy_fails_s41_succeeds :
    runLoopStepLegacy progFor basePrevEnv = none ∧
    kahnTopoSort (buildLoopDepGraph progFor) = .ok [1, 0] ∧
    dfsTopoSort (buildLoopDepGraph progFor) = .ok [1, 0] ∧
    (runLoopStepKahn progFor basePrevEnv).bind (fun e => lookupEnv e symB) = some 10 := by
  decide

/-- **Bug Class 1f (`with` base/updates hidden primed read):**
    `s0: b' = x with { f = a' + 2 }`; `s1: a' = 6`. -/
def progWith : List Stmt :=
  [ .bind [.primed symB]
      (.withExpr (.var (.unprimed symX))
                 (.cons symField (.binary .add (.var (.primed symA)) (.lit 2)) .nil))
  , .bind [.primed symA] (.lit 6) ]

theorem neg_bug1f_with_legacy_fails_s41_succeeds :
    runLoopStepLegacy progWith basePrevEnv = none ∧
    kahnTopoSort (buildLoopDepGraph progWith) = .ok [1, 0] ∧
    dfsTopoSort (buildLoopDepGraph progWith) = .ok [1, 0] ∧
    (runLoopStepKahn progWith basePrevEnv).bind (fun e => lookupEnv e symB) = some 18 := by
  decide

/-- **Bug Class 1g (`lambda` body hidden primed read):**
    `s0: b' = (z -> z + a')`; `s1: a' = 8`. -/
def progLambda : List Stmt :=
  [ .bind [.primed symB] (.lambda [symZ] (.binary .add (.var (.unprimed symZ)) (.var (.primed symA))))
  , .bind [.primed symA] (.lit 8) ]

theorem neg_bug1g_lambda_legacy_fails_s41_succeeds :
    runLoopStepLegacy progLambda basePrevEnv = none ∧
    kahnTopoSort (buildLoopDepGraph progLambda) = .ok [1, 0] ∧
    dfsTopoSort (buildLoopDepGraph progLambda) = .ok [1, 0] ∧
    (runLoopStepKahn progLambda basePrevEnv).bind (fun e => lookupEnv e symB) = some 8 := by
  decide

/-- **Bug Class 1h (`else` recovery arm hidden primed read):**
    `s0: b' = 0 else #err -> a'`; `s1: a' = 9`.
    Mirrors `lower_compat.zed:205` where `#else(ee)` pushed `ee.expr` but dropped `ee.arms`. -/
def progElseArm : List Stmt :=
  [ .bind [.primed symB] (.elseChain (.lit 0) (.cons (.var (.primed symA)) .nil))
  , .bind [.primed symA] (.lit 9) ]

theorem neg_bug1h_else_arm_legacy_fails_s41_succeeds :
    runLoopStepLegacy progElseArm basePrevEnv = none ∧
    kahnTopoSort (buildLoopDepGraph progElseArm) = .ok [1, 0] ∧
    dfsTopoSort (buildLoopDepGraph progElseArm) = .ok [1, 0] ∧
    (runLoopStepKahn progElseArm basePrevEnv).bind (fun e => lookupEnv e symB) = some 9 := by
  decide

/-- **Bug Class 2 (Direct Self-Cycle `x' = x' + 1` vs. Valid Unprimed `x' = x + 1`):**
    Legacy `widx != i` drops the self-edge and claims `.ok [0]`, while S41
    proves `HasCycle` and rejects with `.errCycle` (`E_CYCLE_PRIMED_UPDATE`). -/
def progSelfCycle : List Stmt :=
  [ .bind [.primed symX] (.binary .add (.var (.primed symX)) (.lit 1)) ]

def progValidUnprimedSelfUpdate : List Stmt :=
  [ .bind [.primed symX] (.binary .add (.var (.unprimed symX)) (.lit 1)) ]

theorem neg_bug2_self_cycle_rejected_vs_unprimed_valid :
    kahnTopoSort (buildLoopDepGraphLegacy progSelfCycle) = .ok [0] ∧
    HasCycle (buildLoopDepGraph progSelfCycle) ∧
    kahnTopoSort (buildLoopDepGraph progSelfCycle) = .errCycle ∧
    dfsTopoSort (buildLoopDepGraph progSelfCycle) = .errCycle ∧
    runLoopStepKahn progSelfCycle basePrevEnv = none ∧
    kahnTopoSort (buildLoopDepGraph progValidUnprimedSelfUpdate) = .ok [0] ∧
    (runLoopStepKahn progValidUnprimedSelfUpdate basePrevEnv).bind (fun e => lookupEnv e symX) = some 11 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  exact selfLoop_implies_hasCycle (u := 0) (by decide) (by unfold DepEdge; decide)

/-- **Bug Class 3 (Mutual 2-Cycle `a' = b' + 1; b' = a' + 1`):**
    Both Kahn and DFS reject fail-closed with `.errCycle` (`E_CYCLE_PRIMED_UPDATE`). -/
def progMutualCycle : List Stmt :=
  [ .bind [.primed symA] (.binary .add (.var (.primed symB)) (.lit 1))
  , .bind [.primed symB] (.binary .add (.var (.primed symA)) (.lit 1)) ]

theorem neg_bug3_mutual_cycle_rejected :
    HasCycle (buildLoopDepGraph progMutualCycle) ∧
    kahnTopoSort (buildLoopDepGraph progMutualCycle) = .errCycle ∧
    dfsTopoSort (buildLoopDepGraph progMutualCycle) = .errCycle ∧
    runLoopStepKahn progMutualCycle basePrevEnv = none ∧
    runLoopStepDfs progMutualCycle basePrevEnv = none := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  exact mutualCycle_implies_hasCycle (u := 0) (v := 1) (by decide)
    (by unfold DepEdge; decide) (by unfold DepEdge; decide)

/-- **Bug Class 4 (Hidden Mutual Cycle inside `match` + `block`):**
    Legacy misses BOTH edges and reports `.ok [0, 1]`; S41 extracts both edges,
    proves `HasCycle`, and rejects fail-closed with `.errCycle`. -/
def progHiddenCycle : List Stmt :=
  [ .bind [.primed symA]
      (.matchExpr (.var (.unprimed symFlag))
        (.cons 1 .none (.binary .add (.var (.primed symB)) (.lit 1)) .nil))
  , .bind [.primed symB]
      (.block .nil (.some (.binary .mul (.var (.primed symA)) (.lit 2)))) ]

theorem neg_bug4_hidden_match_block_cycle_rejected :
    kahnTopoSort (buildLoopDepGraphLegacy progHiddenCycle) = .ok [0, 1] ∧
    HasCycle (buildLoopDepGraph progHiddenCycle) ∧
    kahnTopoSort (buildLoopDepGraph progHiddenCycle) = .errCycle ∧
    dfsTopoSort (buildLoopDepGraph progHiddenCycle) = .errCycle := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact mutualCycle_implies_hasCycle (u := 0) (v := 1) (by decide)
    (by unfold DepEdge; decide) (by unfold DepEdge; decide)

/-- **Bug Class 5 (Mixed Acyclic Stem + 3-Cycle + Dependent Tail):**
    Neither Kahn nor DFS returns a partial schedule; both reject fail-closed. -/
def progStemCycleTail : List Stmt :=
  [ .bind [.primed symX] (.lit 5)
  , .bind [.primed symA] (.binary .add (.var (.primed symB)) (.var (.primed symX)))
  , .bind [.primed symB] (.binary .add (.var (.primed symC)) (.lit 1))
  , .bind [.primed symC] (.binary .add (.var (.primed symA)) (.lit 1))
  , .bind [.primed symD] (.binary .mul (.var (.primed symA)) (.lit 2)) ]

theorem neg_bug5_stem_cycle_tail_rejected :
    HasCycle (buildLoopDepGraph progStemCycleTail) ∧
    kahnTopoSort (buildLoopDepGraph progStemCycleTail) = .errCycle ∧
    dfsTopoSort (buildLoopDepGraph progStemCycleTail) = .errCycle ∧
    runLoopStepKahn progStemCycleTail basePrevEnv = none ∧
    runLoopStepDfs progStemCycleTail basePrevEnv = none := by
  have h12 : DepEdge (buildLoopDepGraph progStemCycleTail) 2 1 := by unfold DepEdge; decide
  have h23 : DepEdge (buildLoopDepGraph progStemCycleTail) 3 2 := by unfold DepEdge; decide
  have h31 : DepEdge (buildLoopDepGraph progStemCycleTail) 1 3 := by unfold DepEdge; decide
  exact ⟨⟨1, by decide, .step h31 (.step h23 (.single h12))⟩,
    by decide, by decide, by decide, by decide⟩

/-- **Positive Soundness (Diamond DAG with Mixed S41 AST Forms):**
    `s0: d' = b' + c'`, `s1: c' = { a' * 5 }`, `s2: b' = match flag { 1 => a' + 4 }`, `s3: a' = 3`.
    Both Kahn and DFS succeed and agree on `a' = 3, b' = 7, c' = 15, d' = 22`. -/
def progDiamondS41 : List Stmt :=
  [ .bind [.primed symD] (.binary .add (.var (.primed symB)) (.var (.primed symC)))
  , .bind [.primed symC] (.block .nil (.some (.binary .mul (.var (.primed symA)) (.lit 5))))
  , .bind [.primed symB]
      (.matchExpr (.var (.unprimed symFlag))
        (.cons 1 .none (.binary .add (.var (.primed symA)) (.lit 4)) .nil))
  , .bind [.primed symA] (.lit 3) ]

theorem pos_diamond_s41_kahn_and_dfs_agree :
    kahnTopoSort (buildLoopDepGraph progDiamondS41) = .ok [3, 1, 2, 0] ∧
    dfsTopoSort (buildLoopDepGraph progDiamondS41) = .ok [3, 2, 1, 0] ∧
    (runLoopStepKahn progDiamondS41 basePrevEnv).bind (fun e => lookupEnv e symD) = some 22 ∧
    (runLoopStepDfs progDiamondS41 basePrevEnv).bind (fun e => lookupEnv e symD) = some 22 := by
  decide

/-- **Positive Soundness (Multi-Target Tuple Destructuring `(a', b') = ...`):**
    `s0: c' = b' + 1`; `s1: (a', b') = 20`. Write map resolves `b'` to `s1`. -/
def progTupleBind : List Stmt :=
  [ .bind [.primed symC] (.binary .add (.var (.primed symB)) (.lit 1))
  , .bind [.primed symA, .primed symB] (.lit 20) ]

theorem pos_tuple_bind_def_before_use :
    kahnTopoSort (buildLoopDepGraph progTupleBind) = .ok [1, 0] ∧
    dfsTopoSort (buildLoopDepGraph progTupleBind) = .ok [1, 0] ∧
    (runLoopStepKahn progTupleBind basePrevEnv).bind (fun e => lookupEnv e symC) = some 21 := by
  decide

end Counterexamples

/-! === PART 8: MASTER S41 SOUNDNESS THEOREM === -/

/-- Master Theorem (CLAUDE_AUDIT S41 End-to-End Soundness):
    1. `collectPrimedReadsExpr` is exact (sound and complete) across all AST forms.
    2. For every well-formed loop body, `kahnTopoSort` rejects cycles iff `HasCycle`
       holds, and every acyclic loop body executes def-before-use without primed
       lookup faults.
    3. Both `kahnTopoSort` and `dfsTopoSort` reject every cycle fail-closed
       (`E_CYCLE_PRIMED_UPDATE`). -/
theorem stage1_s41_primed_topo_cycle_master :
    (∀ x e, x ∈ collectPrimedReadsExpr e ↔ OccursPrimedInExpr x e) ∧
    (∀ stmts, kahnTopoSort (buildLoopDepGraph stmts) = .errCycle ↔
        HasCycle (buildLoopDepGraph stmts)) ∧
    (∀ stmts prevEnv,
        PrevEnvTotal prevEnv →
        LoopBodyWellFormed stmts →
        IsAcyclic (buildLoopDepGraph stmts) →
        (runLoopStepKahn stmts prevEnv).isSome) ∧
    (∀ stmts prevEnv,
        HasCycle (buildLoopDepGraph stmts) →
        runLoopStepKahn stmts prevEnv = none ∧ runLoopStepDfs stmts prevEnv = none) := by
  refine ⟨collectPrimedReadsExpr_iff_occurs, ?_, ?_, ?_⟩
  · intro stmts
    have hwf := buildLoopDepGraph_wf stmts
    exact kahnTopoSort_errCycle_iff_hasCycle _ hwf.1 hwf.2
  · intro stmts prevEnv hPrev hWf hAcyc
    exact runLoopStepKahn_succeeds_of_acyclic stmts prevEnv hPrev hWf hAcyc
  · intro stmts prevEnv hCyc
    exact runLoopStep_rejects_cycle stmts prevEnv hCyc

end ZedVerify.Stage1S41PrimedTopoCycleSound
