/-
  Wave 65 — Stage 1 S75 Loop-Body Exposed-Local Arity & Trailing Statement-`if`
  Separation Soundness (`verify/lean/Stage1S75LoopBodyExposedLocalAritySound.lean`).

  Self-contained, zero-trust Lean 4.36 formal soundness model of `CLAUDE_AUDIT S75`
  in the Zed self-hosted Stage 1 loop lowering pipeline (`lower_compat.zed`,
  `lower_steps_loop.zed`, `lower_loop_util.zed`). Separating statement-level
  trailing `if`-statements from value-producing loop body results ensures
  multi-word struct/tuple locals are never injected as 1-word `#any` loop-carried
  header state, and an arity gate blocks multi-word `#any` downgrade even under
  value-producing tails or dot-exposed bindings.

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Stage1S75LoopBodyExposedLocalAritySound

/-! ## 1. Identifiers, Stage 1 Types, and Flattened Word Arity -/

abbrev VarId := Nat

/-- Stage 1 static types supporting arbitrary-arity tuples and structs. -/
inductive S1Type where
  | any | int | bool
  | tuplePair (fst snd : S1Type)
  | structNil
  | structCons (fieldId : Nat) (fieldTy : S1Type) (rest : S1Type)
  deriving Repr, DecidableEq

/-- Flattened 64-bit word arity allocated for a value of type `ty`. -/
def wordArity : S1Type → Nat
  | .any | .int | .bool => 1
  | .tuplePair a b => wordArity a + wordArity b
  | .structNil => 0
  | .structCons _ fTy rest => wordArity fTy + wordArity rest

def isMultiWord (ty : S1Type) : Bool := decide (wordArity ty > 1)

theorem wordArity_any : wordArity .any = 1 := rfl
theorem isMultiWord_any : isMultiWord .any = false := rfl
theorem isMultiWord_iff (ty : S1Type) : isMultiWord ty = true ↔ wordArity ty > 1 := by
  simp [isMultiWord]

theorem wordArity_ne_any_of_multiWord {ty : S1Type} (h : isMultiWord ty = true) :
    wordArity .any ≠ wordArity ty := by
  have hgt : wordArity ty > 1 := (isMultiWord_iff ty).mp h
  simp only [wordArity]; omega

/-! ## 2. Trailing Loop Expressions & Statement-Level Classification -/

/-- Recursive model of a loop's trailing AST expression (`lif.tail`). -/
inductive TailExpr where
  | unitStmt
  | varRef (v : VarId)
  | litInt (n : Int)
  | mkPair (lhs rhs : TailExpr)
  | ifOneArm (cond : TailExpr) (thenReads : List VarId)
  | ifTwoArm (cond : TailExpr) (thenBr elseBr : TailExpr)
  | seqBlockNone (stmtReads : List VarId)
  | seqBlockTail (stmtReads : List VarId) (tail : TailExpr)
  deriving Repr, DecidableEq

/-- Classifies statement-level trailing expressions vs. value-producing tails. -/
def isStatementLevel : TailExpr → Bool
  | .unitStmt | .ifOneArm _ _ | .seqBlockNone _ => true
  | .varRef _ | .litInt _ | .mkPair _ _ => false
  | .ifTwoArm _ thenBr elseBr => isStatementLevel thenBr && isStatementLevel elseBr
  | .seqBlockTail _ t => isStatementLevel t

/-- Collects all variable IDs referenced anywhere inside a `TailExpr`. -/
def readsOf : TailExpr → List VarId
  | .unitStmt | .litInt _ => []
  | .varRef v => [v]
  | .mkPair l r => readsOf l ++ readsOf r
  | .ifOneArm cond thenReads => readsOf cond ++ thenReads
  | .ifTwoArm cond thenBr elseBr => readsOf cond ++ readsOf thenBr ++ readsOf elseBr
  | .seqBlockNone stmtReads => stmtReads
  | .seqBlockTail stmtReads t => stmtReads ++ readsOf t

def optReadsOf : Option TailExpr → List VarId
  | none => []
  | some t => readsOf t

/-! ## 3. Loop AST, Header State, and Flattened Backedge Arity Semantics -/

structure InitSlot where
  var : VarId
  ty : S1Type
  exposed : Bool
  deriving Repr, DecidableEq

structure BodyBind where
  var : VarId
  ty : S1Type
  exposed : Bool
  isPrimed : Bool
  deriving Repr, DecidableEq

structure LoopAst where
  inits : List InitSlot
  bodyBinds : List BodyBind
  rawTail : Option TailExpr
  deriving Repr, DecidableEq

structure LoweredLoop where
  slots : List InitSlot
  bodyTail : Option TailExpr
  exitTail : Option TailExpr
  deriving Repr, DecidableEq

inductive LowerErr where
  | multiWordAnyRejected (v : VarId) (arity : Nat)
  deriving Repr, DecidableEq

inductive InjectResult where
  | ok (slots : List InitSlot) | err (e : LowerErr)
  deriving Repr, DecidableEq

inductive LowerResult where
  | ok (loop : LoweredLoop) | err (e : LowerErr)
  deriving Repr, DecidableEq

inductive BackedgeResult where
  | ok (flatWords : Nat) | arityMismatch (v : VarId) (headerWords bodyWords : Nat)
  deriving Repr, DecidableEq

def findBodyBind (binds : List BodyBind) (v : VarId) : Option BodyBind :=
  binds.find? (fun b => b.var == v)

def hasSlot (slots : List InitSlot) (v : VarId) : Bool :=
  slots.any (fun s => s.var == v)

def totalFlatWords : List InitSlot → Nat
  | [] => 0
  | s :: ss => wordArity s.ty + totalFlatWords ss

def slotArityConsistent (binds : List BodyBind) (s : InitSlot) : Bool :=
  match findBodyBind binds s.var with
  | none => true
  | some b => decide (wordArity s.ty = wordArity b.ty)

def headerArityConsistent (binds : List BodyBind) (slots : List InitSlot) : Bool :=
  slots.all (slotArityConsistent binds)

/-- No multi-word body local is injected as a 1-word `#any` header slot. -/
def noMultiWordAnySlot (binds : List BodyBind) (slots : List InitSlot) : Bool :=
  slots.all fun s =>
    match findBodyBind binds s.var with
    | none => true
    | some b => !(isMultiWord b.ty && decide (s.ty = .any))

/-- Executable backedge phi-width checker modeling `build_next_loop_vregs`. -/
def stepLoopBackedge (binds : List BodyBind) : List InitSlot → BackedgeResult
  | [] => .ok 0
  | s :: ss =>
      let hw := wordArity s.ty
      match findBodyBind binds s.var with
      | some b =>
          let bw := wordArity b.ty
          if hw == bw then
            match stepLoopBackedge binds ss with
            | .ok rest => .ok (hw + rest)
            | .arityMismatch v h w => .arityMismatch v h w
          else .arityMismatch s.var hw bw
      | none =>
          match stepLoopBackedge binds ss with
          | .ok rest => .ok (hw + rest)
          | .arityMismatch v h w => .arityMismatch v h w

/-- Soundness bridge: `headerArityConsistent` guarantees `stepLoopBackedge`
    succeeds with exact total flattened word count `totalFlatWords slots`. -/
theorem stepLoopBackedge_of_consistent
    (binds : List BodyBind) (slots : List InitSlot)
    (h : headerArityConsistent binds slots = true) :
    stepLoopBackedge binds slots = .ok (totalFlatWords slots) := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
      simp only [headerArityConsistent, List.all_cons, Bool.and_eq_true] at h
      have hHead := h.1; have hTail := ih h.2
      simp only [stepLoopBackedge, totalFlatWords]
      cases hFind : findBodyBind binds s.var with
      | none => simp [hTail]
      | some b =>
          simp only [slotArityConsistent, hFind, decide_eq_true_eq] at hHead
          simp [hHead, hTail]

/-! ## 4. Pre-S75 Buggy Lowering vs. S75 Separated Lowering -/

def hasExposedInit (inits : List InitSlot) : Bool := inits.any (fun s => s.exposed)

/-- Pre-S75 buggy `collect_body_exposed_locals`: scans `rawTail` directly. -/
def collectBodyExposedBuggy
    (inits : List InitSlot) (binds : List BodyBind) (rawTail : Option TailExpr) : List BodyBind :=
  let tailRefs := optReadsOf rawTail
  binds.filter fun b => !b.isPrimed && !hasSlot inits b.var && (b.exposed || tailRefs.contains b.var)

/-- Pre-S75 buggy loop lowering: injects every collected local as 1-word `#any`. -/
def lowerLoopBuggy (lp : LoopAst) : LoweredLoop :=
  let exLocs := collectBodyExposedBuggy lp.inits lp.bodyBinds lp.rawTail
  let injected := exLocs.map fun b =>
    { var := b.var, ty := .any, exposed := lp.rawTail.isNone : InitSlot }
  let allSlots := lp.inits ++ injected
  let hasExp := hasExposedInit allSlots
  { slots := allSlots
    bodyTail := if hasExp then lp.rawTail else none
    exitTail := if hasExp then none else lp.rawTail }

/-- S75 tail separator: routes statement-level trailing `if`-statements (and any
    tail under Form-2 exposed loop state) into `bodyTail` with `exitTail = none`. -/
def separateLoopTail (hasExp : Bool) (rawTail : Option TailExpr) :
    Option TailExpr × Option TailExpr :=
  match rawTail with
  | none => (none, none)
  | some t => if hasExp || isStatementLevel t then (some t, none) else (none, some t)

/-- S75 exposed-local collector: scans ONLY `exitTail` (never `bodyTail`). -/
def collectBodyExposedS75
    (inits : List InitSlot) (binds : List BodyBind) (exitTail : Option TailExpr) : List BodyBind :=
  let tailRefs := optReadsOf exitTail
  binds.filter fun b => !b.isPrimed && !hasSlot inits b.var && (b.exposed || tailRefs.contains b.var)

/-- S75 arity-checked `#any` injection: refuses any multi-word struct/tuple local
    (or 0-word empty struct) from being injected as a 1-word `#any` slot. -/
def injectPromotedS75 (exposedFlag : Bool) : List BodyBind → InjectResult
  | [] => .ok []
  | b :: bs =>
      if isMultiWord b.ty then .err (.multiWordAnyRejected b.var (wordArity b.ty))
      else if decide (wordArity b.ty = 1) then
        match injectPromotedS75 exposedFlag bs with
        | .ok rest => .ok ({ var := b.var, ty := .any, exposed := exposedFlag } :: rest)
        | .err e => .err e
      else .err (.multiWordAnyRejected b.var (wordArity b.ty))

/-- S75 fixed loop lowering. -/
def lowerLoopS75 (lp : LoopAst) : LowerResult :=
  let (bodyTail, exitTail) := separateLoopTail (hasExposedInit lp.inits) lp.rawTail
  let exLocs := collectBodyExposedS75 lp.inits lp.bodyBinds exitTail
  match injectPromotedS75 exitTail.isNone exLocs with
  | .err e => .err e
  | .ok injected => .ok { slots := lp.inits ++ injected, bodyTail := bodyTail, exitTail := exitTail }

/-! ## 5. Universal Soundness Theorems for S75 -/

/-- Theorem 1 (Statement-Level Trailing `if` Separation). -/
theorem separateLoopTail_stmt_level (hasExp : Bool) (t : TailExpr)
    (hStmt : isStatementLevel t = true) :
    separateLoopTail hasExp (some t) = (some t, none) := by simp [separateLoopTail, hStmt]

/-- Theorem 2 (Value-Producing Loop Result Preservation). -/
theorem separateLoopTail_value_preserved (t : TailExpr)
    (hVal : isStatementLevel t = false) :
    separateLoopTail false (some t) = (none, some t) := by simp [separateLoopTail, hVal]

theorem collectBodyExposedS75_empty_of_no_exit_no_exp
    (inits : List InitSlot) (binds : List BodyBind)
    (hNoExp : ∀ b ∈ binds, b.exposed = false) :
    collectBodyExposedS75 inits binds none = [] := by
  simp only [collectBodyExposedS75, optReadsOf, List.filter_eq_nil_iff]
  intro b hb; simp [hNoExp b hb]

/-- Theorem 3 (Zero Injection Under Statement-Level Trailing `if`). -/
theorem s75_stmt_if_injects_no_locals (lp : LoopAst) (t : TailExpr)
    (hTail : lp.rawTail = some t) (hStmt : isStatementLevel t = true)
    (hNoExp : ∀ b ∈ lp.bodyBinds, b.exposed = false) :
    lowerLoopS75 lp = .ok { slots := lp.inits, bodyTail := some t, exitTail := none } := by
  simp only [lowerLoopS75, hTail, separateLoopTail_stmt_level _ t hStmt,
    collectBodyExposedS75_empty_of_no_exit_no_exp _ _ hNoExp, injectPromotedS75, List.append_nil]

theorem injectPromotedS75_mem_arity_one
    {exposedFlag : Bool} {bs : List BodyBind} {injected : List InitSlot}
    (hOk : injectPromotedS75 exposedFlag bs = .ok injected) :
    ∀ s ∈ injected, ∃ b ∈ bs, s.var = b.var ∧ s.ty = .any ∧
      wordArity b.ty = 1 ∧ isMultiWord b.ty = false := by
  induction bs generalizing injected with
  | nil => simp only [injectPromotedS75, InjectResult.ok.injEq] at hOk; subst hOk; intro s hs; cases hs
  | cons b bs ih =>
      simp only [injectPromotedS75] at hOk
      cases hMw : isMultiWord b.ty with
      | true => simp [hMw] at hOk
      | false =>
          simp only [hMw, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hOne : decide (wordArity b.ty = 1) with
          | false => simp [hOne] at hOk
          | true =>
              simp only [hOne, ↓reduceIte] at hOk
              cases hRec : injectPromotedS75 exposedFlag bs with
              | err e => simp [hRec] at hOk
              | ok rest =>
                  simp only [hRec, InjectResult.ok.injEq] at hOk; subst hOk; intro s hs
                  cases hs with
                  | head => exact ⟨b, by simp, rfl, rfl, of_decide_eq_true hOne, hMw⟩
                  | tail _ hs' =>
                      rcases ih hRec s hs' with ⟨b', hb', hV, hT, hA, hM⟩
                      exact ⟨b', by simp [hb'], hV, hT, hA, hM⟩

def UniqueBodyVars (binds : List BodyBind) : Prop :=
  ∀ b1 ∈ binds, ∀ b2 ∈ binds, b1.var = b2.var → b1 = b2

theorem findBodyBind_of_mem_unique {binds : List BodyBind} {b : BodyBind}
    (hUniq : UniqueBodyVars binds) (hMem : b ∈ binds) :
    findBodyBind binds b.var = some b := by
  unfold findBodyBind
  induction binds with
  | nil => cases hMem
  | cons x xs ih =>
      simp only [List.find?]
      cases hEq : (x.var == b.var) with
      | true => simp [hUniq x (by simp) b hMem (beq_iff_eq.mp hEq)]
      | false =>
          have hne : x.var ≠ b.var := fun heq => by
            have : (x.var == b.var) = true := beq_iff_eq.mpr heq; rw [this] at hEq; cases hEq
          have hMemXs : b ∈ xs := by cases hMem with | head => exact absurd rfl hne | tail _ h => exact h
          exact ih (fun b1 h1 b2 h2 => hUniq b1 (by simp [h1]) b2 (by simp [h2])) hMemXs

/-- Theorem 4 (No Multi-Word `#any` Injection Invariant). -/
theorem s75_no_multiword_any_injection (lp : LoopAst) (out : LoweredLoop)
    (hUniq : UniqueBodyVars lp.bodyBinds)
    (hInit : noMultiWordAnySlot lp.bodyBinds lp.inits = true)
    (hOk : lowerLoopS75 lp = .ok out) :
    noMultiWordAnySlot lp.bodyBinds out.slots = true := by
  unfold lowerLoopS75 at hOk
  cases hSep : separateLoopTail (hasExposedInit lp.inits) lp.rawTail with
  | mk bodyTail exitTail =>
      simp only [hSep] at hOk
      cases hInj : injectPromotedS75 exitTail.isNone
          (collectBodyExposedS75 lp.inits lp.bodyBinds exitTail) with
      | err e => simp [hInj] at hOk
      | ok injected =>
          simp only [hInj, LowerResult.ok.injEq] at hOk; subst hOk
          simp only [noMultiWordAnySlot, List.all_append, Bool.and_eq_true]
          refine ⟨hInit, ?_⟩
          rw [List.all_eq_true]; intro s hs
          rcases injectPromotedS75_mem_arity_one hInj s hs with ⟨b, hbFilt, hVar, _, _, hMw⟩
          have hbMem : b ∈ lp.bodyBinds := (List.mem_filter.mp hbFilt).1
          rw [hVar, findBodyBind_of_mem_unique hUniq hbMem]; simp [hMw]

/-- Theorem 5 (End-to-End Header Arity & Backedge Phi-Width Soundness). -/
theorem s75_header_arity_and_backedge_sound (lp : LoopAst) (out : LoweredLoop)
    (hUniq : UniqueBodyVars lp.bodyBinds)
    (hInit : headerArityConsistent lp.bodyBinds lp.inits = true)
    (hOk : lowerLoopS75 lp = .ok out) :
    headerArityConsistent lp.bodyBinds out.slots = true ∧
    stepLoopBackedge lp.bodyBinds out.slots = .ok (totalFlatWords out.slots) := by
  have hCons : headerArityConsistent lp.bodyBinds out.slots = true := by
    unfold lowerLoopS75 at hOk
    cases hSep : separateLoopTail (hasExposedInit lp.inits) lp.rawTail with
    | mk bodyTail exitTail =>
        simp only [hSep] at hOk
        cases hInj : injectPromotedS75 exitTail.isNone
            (collectBodyExposedS75 lp.inits lp.bodyBinds exitTail) with
        | err e => simp [hInj] at hOk
        | ok injected =>
            simp only [hInj, LowerResult.ok.injEq] at hOk; subst hOk
            simp only [headerArityConsistent, List.all_append, Bool.and_eq_true]
            refine ⟨hInit, ?_⟩
            rw [List.all_eq_true]; intro s hs
            rcases injectPromotedS75_mem_arity_one hInj s hs with ⟨b, hbFilt, hVar, hTy, hAr, _⟩
            have hbMem : b ∈ lp.bodyBinds := (List.mem_filter.mp hbFilt).1
            simp only [slotArityConsistent, hVar, findBodyBind_of_mem_unique hUniq hbMem,
              hTy, wordArity_any, hAr, decide_true]
  exact ⟨hCons, stepLoopBackedge_of_consistent lp.bodyBinds out.slots hCons⟩

/-! ## 6. Concrete Executable Counterexamples & Refutations (`decide`) -/

def struct2Ty : S1Type := .structCons 0 .int (.structCons 1 .int .structNil)
def tuple3Ty : S1Type := .tuplePair .int (.tuplePair .int .bool)
def nested4Ty : S1Type :=
  .structCons 0 (.tuplePair .int .int) (.structCons 1 .int (.structCons 2 .bool .structNil))

/-- Refutation 1: One-armed trailing `if` reading 2-word struct local. -/
theorem refutation_one_armed_trailing_if_struct2 :
    let t := TailExpr.ifOneArm (.litInt 1) [0, 1]
    let lp : LoopAst := {
      inits := [{ var := 0, ty := .int, exposed := false }]
      bodyBinds := [{ var := 1, ty := struct2Ty, exposed := false, isPrimed := false }]
      rawTail := some t }
    let buggy := lowerLoopBuggy lp
    noMultiWordAnySlot lp.bodyBinds buggy.slots = false ∧
    headerArityConsistent lp.bodyBinds buggy.slots = false ∧
    stepLoopBackedge lp.bodyBinds buggy.slots = .arityMismatch 1 1 2 ∧
    lowerLoopS75 lp = .ok { slots := lp.inits, bodyTail := some t, exitTail := none } ∧
    stepLoopBackedge lp.bodyBinds lp.inits = .ok 1 := by decide

/-- Refutation 2: Statement-only `if`/`else if`/`else` chain reading 3-word tuple. -/
theorem refutation_two_armed_stmt_if_chain_tuple3 :
    let chain : TailExpr :=
      .ifTwoArm (.litInt 1) (.seqBlockNone [0, 2])
        (.ifTwoArm (.litInt 0) (.ifOneArm (.litInt 1) [2]) .unitStmt)
    let lp : LoopAst := {
      inits := [{ var := 0, ty := .int, exposed := false }]
      bodyBinds := [{ var := 2, ty := tuple3Ty, exposed := false, isPrimed := false }]
      rawTail := some chain }
    stepLoopBackedge lp.bodyBinds (lowerLoopBuggy lp).slots = .arityMismatch 2 1 3 ∧
    lowerLoopS75 lp = .ok { slots := lp.inits, bodyTail := some chain, exitTail := none } ∧
    stepLoopBackedge lp.bodyBinds lp.inits = .ok 1 := by decide

/-- Refutation 3: Nested 4-word struct-of-tuples in block with trailing `if`. -/
theorem refutation_nested_struct4_block_tail :
    let blk : TailExpr := .seqBlockTail [3] (.ifOneArm (.varRef 0) [3])
    let lp : LoopAst := {
      inits := [{ var := 0, ty := .int, exposed := false }]
      bodyBinds := [{ var := 3, ty := nested4Ty, exposed := false, isPrimed := false }]
      rawTail := some blk }
    stepLoopBackedge lp.bodyBinds (lowerLoopBuggy lp).slots = .arityMismatch 3 1 4 ∧
    lowerLoopS75 lp = .ok { slots := lp.inits, bodyTail := some blk, exitTail := none } ∧
    stepLoopBackedge lp.bodyBinds lp.inits = .ok 1 := by decide

/-- Refutation 4: Value-producing `if`/`else` tail reading 2-word struct local. -/
theorem refutation_value_tail_multiword_fail_closed :
    let valIf : TailExpr := .ifTwoArm (.varRef 0) (.varRef 1) (.varRef 1)
    let lp : LoopAst := {
      inits := [{ var := 0, ty := .bool, exposed := false }]
      bodyBinds := [{ var := 1, ty := struct2Ty, exposed := false, isPrimed := false }]
      rawTail := some valIf }
    isStatementLevel valIf = false ∧
    stepLoopBackedge lp.bodyBinds (lowerLoopBuggy lp).slots = .arityMismatch 1 1 2 ∧
    lowerLoopS75 lp = .err (.multiWordAnyRejected 1 2) := by decide

/-- Witness 5: Mixed `if`/`else` is NOT statement-level; 1-word value tail succeeds. -/
theorem witness_mixed_if_not_stmt_and_scalar_value_tail_ok :
    let mixedIf : TailExpr := .ifTwoArm (.varRef 0) .unitStmt (.varRef 1)
    let lp : LoopAst := {
      inits := [{ var := 0, ty := .bool, exposed := false }]
      bodyBinds := [{ var := 1, ty := .int, exposed := false, isPrimed := false }]
      rawTail := some mixedIf }
    let expectedSlots : List InitSlot :=
      [{ var := 0, ty := .bool, exposed := false }, { var := 1, ty := .any, exposed := false }]
    isStatementLevel mixedIf = false ∧
    lowerLoopS75 lp = .ok { slots := expectedSlots, bodyTail := none, exitTail := some mixedIf } ∧
    noMultiWordAnySlot lp.bodyBinds expectedSlots = true ∧
    headerArityConsistent lp.bodyBinds expectedSlots = true ∧
    stepLoopBackedge lp.bodyBinds expectedSlots = .ok 2 := by decide

end ZedVerify.Stage1S75LoopBodyExposedLocalAritySound
