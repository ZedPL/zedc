/-
  Wave 69 — Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptLoopInvariantCodeMotionSound.lean

  Loop-Invariant Code Motion (LICM) Soundness:
  Formalizes hoisting of pure/non-trapping expressions and read-only flat-array
  header loads (`hdrLen`, `hdrDataPtr`) out of while-loops into a dominating
  preheader, proving preservation of:
    1. Termination and divergence across all fuel bounds
    2. Exact trapping behavior (no new traps, no suppressed traps, identical reason)
    3. Final observable register state and heap state (including 0-trip loops)

  Includes:
    - Concrete machine state with register file and flat-array heap (`FlatArrHeader`)
    - Fuel-indexed big-step operational semantics for loops, pure ALU ops, trapping
      division, flat-array header loads, array stores, resizes, frees, and guarded
      (conditional) body assignments
    - Executable static LICM legality analysis (`exprInvariant`, `bodyMutatesHeader`,
      `tmpFreshForLoop`, `isPureNonTrapping`, `isReadOnlyHeaderLoad`, `LicmSafe`)
    - Unified bisimulation theorem covering pure expressions and read-only header
      loads, plus explicit 0-trip and termination/trapping/divergence corollaries
    - Positive witnesses and 5 negative-control counterexamples (`decide`)

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptLoopInvariantCodeMotionSound.lean
-/

namespace ZedVerify.OptLoopInvariantCodeMotionSound

/-! ## Section 1: Machine State, Flat-Array Heap, and Outcomes -/

abbrev Reg := Nat
abbrev ArrId := Nat

structure FlatArrHeader where
  dataPtr : Nat
  len : Nat
  live : Bool
  deriving DecidableEq, Repr

structure Heap where
  hdrs : ArrId → Option FlatArrHeader
  mem : Nat → Int

structure State where
  regs : Reg → Int
  heap : Heap

def setReg (r : Reg → Int) (dst : Reg) (v : Int) : Reg → Int :=
  fun x => if x == dst then v else r x

def setHdr (hs : ArrId → Option FlatArrHeader) (arr : ArrId) (h : Option FlatArrHeader) :
    ArrId → Option FlatArrHeader :=
  fun x => if x == arr then h else hs x

def writeMem (m : Nat → Int) (addr : Nat) (v : Int) : Nat → Int :=
  fun a => if a == addr then v else m a

def headerLiveAt (st : State) (arr : ArrId) : Prop :=
  ∃ h : FlatArrHeader, st.heap.hdrs arr = some h ∧ h.live = true

inductive TrapKind where
  | divByZero | badArrayHeader | oobAccess
  deriving DecidableEq, Repr

inductive ExprResult where
  | val (v : Int) | trap (k : TrapKind)
  deriving DecidableEq, Repr

inductive Outcome where
  | ok (st : State) | trap (k : TrapKind) | outOfFuel

/-! ## Section 2: Loop IR Syntax and Operational Semantics -/

inductive Expr where
  | const (v : Int)
  | var (r : Reg)
  | add (a b : Reg)
  | sub (a b : Reg)
  | mul (a b : Reg)
  | sdiv (a b : Reg)
  | hdrLen (arr : ArrId)
  | hdrDataPtr (arr : ArrId)
  deriving DecidableEq, Repr

inductive Stmt where
  | assign (dst : Reg) (e : Expr)
  | guardedAssign (condReg dst : Reg) (e : Expr)
  | arrStore (arr : ArrId) (idxReg valReg : Reg)
  | arrResize (arr : ArrId) (newPtr newLen : Nat)
  | arrFree (arr : ArrId)
  deriving DecidableEq, Repr

structure LoopCond where
  lhs : Reg
  rhs : Reg
  deriving DecidableEq, Repr

structure Loop where
  cond : LoopCond
  body : List Stmt
  deriving DecidableEq, Repr

def evalCond (c : LoopCond) (st : State) : Bool :=
  decide (st.regs c.lhs < st.regs c.rhs)

def evalExpr (e : Expr) (st : State) : ExprResult :=
  match e with
  | .const v => .val v
  | .var r => .val (st.regs r)
  | .add a b => .val (st.regs a + st.regs b)
  | .sub a b => .val (st.regs a - st.regs b)
  | .mul a b => .val (st.regs a * st.regs b)
  | .sdiv a b =>
      let d := st.regs b
      if d == 0 then .trap .divByZero else .val (st.regs a / d)
  | .hdrLen arr =>
      match st.heap.hdrs arr with
      | some h => if h.live then .val (Int.ofNat h.len) else .trap .badArrayHeader
      | none => .trap .badArrayHeader
  | .hdrDataPtr arr =>
      match st.heap.hdrs arr with
      | some h => if h.live then .val (Int.ofNat h.dataPtr) else .trap .badArrayHeader
      | none => .trap .badArrayHeader

def execStmt (s : Stmt) (st : State) : Outcome :=
  match s with
  | .assign dst e =>
      match evalExpr e st with
      | .val v => .ok { st with regs := setReg st.regs dst v }
      | .trap k => .trap k
  | .guardedAssign condReg dst e =>
      if st.regs condReg == 0 then .ok st
      else
        match evalExpr e st with
        | .val v => .ok { st with regs := setReg st.regs dst v }
        | .trap k => .trap k
  | .arrStore arr idxReg valReg =>
      match st.heap.hdrs arr with
      | none => .trap .badArrayHeader
      | some h =>
          if h.live then
            let idx := st.regs idxReg
            if 0 ≤ idx ∧ idx.toNat < h.len then
              let addr := h.dataPtr + idx.toNat * 8
              .ok { st with heap := { st.heap with mem := writeMem st.heap.mem addr (st.regs valReg) } }
            else .trap .oobAccess
          else .trap .badArrayHeader
  | .arrResize arr newPtr newLen =>
      match st.heap.hdrs arr with
      | some h =>
          if h.live then
            .ok { st with heap := { st.heap with hdrs := setHdr st.heap.hdrs arr (some ⟨newPtr, newLen, true⟩) } }
          else .trap .badArrayHeader
      | none => .trap .badArrayHeader
  | .arrFree arr =>
      match st.heap.hdrs arr with
      | some h =>
          if h.live then
            .ok { st with heap := { st.heap with hdrs := setHdr st.heap.hdrs arr (some { h with live := false }) } }
          else .trap .badArrayHeader
      | none => .trap .badArrayHeader

def execBody : List Stmt → State → Outcome
  | [], st => .ok st
  | s :: rest, st =>
      match execStmt s st with
      | .ok st1 => execBody rest st1
      | .trap k => .trap k
      | .outOfFuel => .outOfFuel

def execLoop : Nat → Loop → State → Outcome
  | 0, _, _ => .outOfFuel
  | fuel + 1, lp, st =>
      if evalCond lp.cond st then
        match execBody lp.body st with
        | .ok st1 => execLoop fuel lp st1
        | .trap k => .trap k
        | .outOfFuel => .outOfFuel
      else .ok st

/-! ## Section 3: Static LICM Analysis & Preheader Hoisting -/

def isPureNonTrapping : Expr → Bool
  | .const _ | .var _ | .add _ _ | .sub _ _ | .mul _ _ => true
  | .sdiv _ _ | .hdrLen _ | .hdrDataPtr _ => false

def isReadOnlyHeaderLoad : Expr → Option ArrId
  | .hdrLen arr | .hdrDataPtr arr => some arr
  | _ => none

def exprReadsReg (r : Reg) : Expr → Bool
  | .const _ | .hdrLen _ | .hdrDataPtr _ => false
  | .var x => x == r
  | .add a b | .sub a b | .mul a b | .sdiv a b => a == r || b == r

def stmtWritesReg (r : Reg) : Stmt → Bool
  | .assign dst _ | .guardedAssign _ dst _ => dst == r
  | .arrStore _ _ _ | .arrResize _ _ _ | .arrFree _ => false

def bodyWritesReg (r : Reg) (body : List Stmt) : Bool := body.any (stmtWritesReg r)

def stmtReadsReg (r : Reg) : Stmt → Bool
  | .assign _ e => exprReadsReg r e
  | .guardedAssign c _ e => c == r || exprReadsReg r e
  | .arrStore _ idxReg valReg => idxReg == r || valReg == r
  | .arrResize _ _ _ | .arrFree _ => false

def bodyReadsReg (r : Reg) (body : List Stmt) : Bool := body.any (stmtReadsReg r)
def condReadsReg (r : Reg) (c : LoopCond) : Bool := c.lhs == r || c.rhs == r

def stmtMutatesHeader (arr : ArrId) : Stmt → Bool
  | .arrResize a _ _ | .arrFree a => a == arr
  | .assign _ _ | .guardedAssign _ _ _ | .arrStore _ _ _ => false

def bodyMutatesHeader (arr : ArrId) (body : List Stmt) : Bool := body.any (stmtMutatesHeader arr)

/-- `e` is invariant throughout `body`: no read register is written, and any loaded
    flat-array header is neither resized nor freed. -/
def exprInvariant (body : List Stmt) (e : Expr) : Bool :=
  match e with
  | .const _ => true
  | .var x => !bodyWritesReg x body
  | .add a b | .sub a b | .mul a b | .sdiv a b => !bodyWritesReg a body && !bodyWritesReg b body
  | .hdrLen arr | .hdrDataPtr arr => !bodyMutatesHeader arr body

/-- Preheader temporary `tmp` is disjoint from all registers read or written in `lp`. -/
def tmpFreshForLoop (tmp : Reg) (lp : Loop) : Bool :=
  !condReadsReg tmp lp.cond && !bodyReadsReg tmp lp.body && !bodyWritesReg tmp lp.body

def rewriteStmt (target : Expr) (tmp : Reg) : Stmt → Stmt
  | .assign dst e => if e == target then .assign dst (.var tmp) else .assign dst e
  | .guardedAssign c dst e => if e == target then .guardedAssign c dst (.var tmp) else .guardedAssign c dst e
  | s => s

def rewriteBody (target : Expr) (tmp : Reg) (body : List Stmt) : List Stmt :=
  body.map (rewriteStmt target tmp)

/-- Execute LICM-hoisted loop: evaluate `target` once in the dominating preheader into
    `tmp`, then execute the rewritten loop body. -/
def execHoistedLoop (fuel : Nat) (lp : Loop) (target : Expr) (tmp : Reg) (st : State) : Outcome :=
  match evalExpr target st with
  | .trap k => .trap k
  | .val v =>
      execLoop fuel { lp with body := rewriteBody target tmp lp.body }
        { st with regs := setReg st.regs tmp v }

/-! ## Section 4: Observational Equivalence & Invariant Preservation -/

def StateAgreeExcept (tmp : Reg) (s1 s2 : State) : Prop :=
  (∀ r, r ≠ tmp → s1.regs r = s2.regs r) ∧ s1.heap = s2.heap

def OutcomeEquiv (tmp : Reg) : Outcome → Outcome → Prop
  | .ok s1, .ok s2 => StateAgreeExcept tmp s1 s2
  | .trap k1, .trap k2 => k1 = k2
  | .outOfFuel, .outOfFuel => True
  | _, _ => False

theorem setReg_eq (r : Reg → Int) (dst : Reg) (v : Int) : setReg r dst v dst = v := by simp [setReg]
theorem setReg_ne (r : Reg → Int) (dst x : Reg) (v : Int) (hne : x ≠ dst) :
    setReg r dst v x = r x := by simp [setReg, hne]

theorem pure_never_traps {e : Expr} (hpure : isPureNonTrapping e = true) (st : State) :
    ∃ v, evalExpr e st = .val v := by
  cases e <;> simp [isPureNonTrapping, evalExpr] at hpure ⊢

theorem readonly_header_live_never_traps {e : Expr} {arr : ArrId} {st : State}
    (hro : isReadOnlyHeaderLoad e = some arr) (hlive : headerLiveAt st arr) :
    ∃ v, evalExpr e st = .val v := by
  rcases hlive with ⟨h, hlk, hlv⟩
  cases e <;> simp [isReadOnlyHeaderLoad] at hro
  · subst hro; exact ⟨Int.ofNat h.len, by simp [evalExpr, hlk, hlv]⟩
  · subst hro; exact ⟨Int.ofNat h.dataPtr, by simp [evalExpr, hlk, hlv]⟩

theorem evalCond_agree {tmp : Reg} {c : LoopCond} {s1 s2 : State}
    (hfresh : condReadsReg tmp c = false) (hag : StateAgreeExcept tmp s1 s2) :
    evalCond c s1 = evalCond c s2 := by
  simp only [condReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
  simp [evalCond, hag.1 c.lhs hfresh.1, hag.1 c.rhs hfresh.2]

theorem evalExpr_agree {tmp : Reg} {e : Expr} {s1 s2 : State}
    (hfresh : exprReadsReg tmp e = false) (hag : StateAgreeExcept tmp s1 s2) :
    evalExpr e s1 = evalExpr e s2 := by
  cases e with
  | const _ => rfl
  | var r =>
      simp only [exprReadsReg, beq_eq_false_iff_ne] at hfresh
      simp [evalExpr, hag.1 r hfresh]
  | add a b | sub a b | mul a b | sdiv a b =>
      simp only [exprReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
      simp [evalExpr, hag.1 a hfresh.1, hag.1 b hfresh.2]
  | hdrLen _ | hdrDataPtr _ => simp [evalExpr, hag.2]

theorem execStmt_preserves_unwritten_reg {s : Stmt} {r : Reg} {st st1 : State}
    (hnw : stmtWritesReg r s = false) (hex : execStmt s st = .ok st1) :
    st1.regs r = st.regs r := by
  cases s with
  | assign dst e =>
      simp only [stmtWritesReg, beq_eq_false_iff_ne] at hnw
      simp only [execStmt] at hex
      cases he : evalExpr e st with
      | trap _ => simp [he] at hex
      | val v => simp only [he, Outcome.ok.injEq] at hex; rw [← hex]; exact setReg_ne st.regs dst r v (Ne.symm hnw)
  | guardedAssign c dst e =>
      simp only [stmtWritesReg, beq_eq_false_iff_ne] at hnw
      simp only [execStmt] at hex
      split at hex
      · simp only [Outcome.ok.injEq] at hex; rw [← hex]
      · cases he : evalExpr e st with
        | trap _ => simp [he] at hex
        | val v => simp only [he, Outcome.ok.injEq] at hex; rw [← hex]; exact setReg_ne st.regs dst r v (Ne.symm hnw)
  | arrStore arr _ _ =>
      simp only [execStmt] at hex
      cases hl : st.heap.hdrs arr with
      | none => simp [hl] at hex
      | some h =>
          simp only [hl] at hex
          split at hex
          · split at hex
            · simp only [Outcome.ok.injEq] at hex; rw [← hex]
            · cases hex
          · cases hex
  | arrResize arr _ _ | arrFree arr =>
      simp only [execStmt] at hex
      cases hl : st.heap.hdrs arr with
      | none => simp [hl] at hex
      | some h =>
          simp only [hl] at hex
          split at hex
          · simp only [Outcome.ok.injEq] at hex; rw [← hex]
          · cases hex

theorem execStmt_preserves_unmutated_hdr {s : Stmt} {arr : ArrId} {st st1 : State}
    (hnm : stmtMutatesHeader arr s = false) (hex : execStmt s st = .ok st1) :
    st1.heap.hdrs arr = st.heap.hdrs arr := by
  cases s with
  | assign _ e =>
      simp only [execStmt] at hex
      cases he : evalExpr e st with
      | trap _ => simp [he] at hex
      | val _ => simp only [he, Outcome.ok.injEq] at hex; rw [← hex]
  | guardedAssign _ _ e =>
      simp only [execStmt] at hex
      split at hex
      · simp only [Outcome.ok.injEq] at hex; rw [← hex]
      · cases he : evalExpr e st with
        | trap _ => simp [he] at hex
        | val _ => simp only [he, Outcome.ok.injEq] at hex; rw [← hex]
  | arrStore a _ _ =>
      simp only [execStmt] at hex
      cases hl : st.heap.hdrs a with
      | none => simp [hl] at hex
      | some h =>
          simp only [hl] at hex
          split at hex
          · split at hex
            · simp only [Outcome.ok.injEq] at hex; rw [← hex]
            · cases hex
          · cases hex
  | arrResize a _ _ | arrFree a =>
      simp only [stmtMutatesHeader, beq_eq_false_iff_ne] at hnm
      simp only [execStmt] at hex
      cases hl : st.heap.hdrs a with
      | none => simp [hl] at hex
      | some h =>
          simp only [hl] at hex
          split at hex
          · simp only [Outcome.ok.injEq] at hex; rw [← hex]; simp [setHdr, Ne.symm hnm]
          · cases hex

theorem execStmt_preserves_invariant_expr {s : Stmt} {e : Expr} {st st1 : State}
    (hinv : exprInvariant [s] e = true) (hex : execStmt s st = .ok st1) :
    evalExpr e st1 = evalExpr e st := by
  cases e with
  | const _ => rfl
  | var _ =>
      simp only [exprInvariant, bodyWritesReg, List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true'] at hinv
      simp [evalExpr, execStmt_preserves_unwritten_reg hinv hex]
  | add _ _ | sub _ _ | mul _ _ | sdiv _ _ =>
      simp only [exprInvariant, bodyWritesReg, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hinv
      simp [evalExpr, execStmt_preserves_unwritten_reg hinv.1 hex, execStmt_preserves_unwritten_reg hinv.2 hex]
  | hdrLen _ | hdrDataPtr _ =>
      simp only [exprInvariant, bodyMutatesHeader, List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true'] at hinv
      simp [evalExpr, execStmt_preserves_unmutated_hdr hinv hex]

private theorem exprInvariant_cons {s : Stmt} {rest : List Stmt} {e : Expr}
    (h : exprInvariant (s :: rest) e = true) :
    exprInvariant [s] e = true ∧ exprInvariant rest e = true := by
  cases e <;>
    simp only [exprInvariant, bodyWritesReg, bodyMutatesHeader, List.any_cons, List.any_nil,
      Bool.or_false, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h ⊢
  · exact ⟨trivial, trivial⟩
  · exact h
  · exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  · exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  · exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  · exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  · exact h
  · exact h

/-! ## Section 5: Core Bisimulation & Soundness Theorems -/

private theorem stateAgree_setReg {tmp dst : Reg} {s1 s2 : State} {v : Int}
    (hag : StateAgreeExcept tmp s1 s2) :
    StateAgreeExcept tmp { s1 with regs := setReg s1.regs dst v } { s2 with regs := setReg s2.regs dst v } := by
  refine ⟨fun r hr => ?_, hag.2⟩
  by_cases hd : r = dst
  · subst hd; simp [setReg]
  · simp [setReg, hd, hag.1 r hr]

theorem rewriteStmt_simulates
    (target : Expr) (tmp : Reg) (v : Int) (s : Stmt) (sH sO : State)
    (hag : StateAgreeExcept tmp sH sO)
    (htmp : sH.regs tmp = v)
    (heval : evalExpr target sO = .val v)
    (hnr : stmtReadsReg tmp s = false)
    (hnw : stmtWritesReg tmp s = false) :
    match execStmt (rewriteStmt target tmp s) sH, execStmt s sO with
    | .ok sH1, .ok sO1 => StateAgreeExcept tmp sH1 sO1 ∧ sH1.regs tmp = v
    | .trap k1, .trap k2 => k1 = k2
    | .outOfFuel, .outOfFuel => True
    | _, _ => False := by
  cases s with
  | assign dst e =>
      simp only [stmtReadsReg] at hnr
      simp only [stmtWritesReg, beq_eq_false_iff_ne] at hnw
      simp only [rewriteStmt]
      by_cases hteq : e == target
      · have he : e = target := beq_iff_eq.mp hteq
        subst he
        simp only [hteq, ↓reduceIte, execStmt]
        rw [heval]
        simp only [evalExpr, htmp]
        exact ⟨stateAgree_setReg hag, by rw [setReg_ne sH.regs dst tmp v (Ne.symm hnw), htmp]⟩
      · simp only [hteq, Bool.false_eq_true, ↓reduceIte, execStmt, evalExpr_agree hnr hag]
        cases evalExpr e sO with
        | trap _ => rfl
        | val w =>
            exact ⟨stateAgree_setReg hag, by dsimp; rw [setReg_ne sH.regs dst tmp w (Ne.symm hnw), htmp]⟩
  | guardedAssign c dst e =>
      simp only [stmtReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnr
      simp only [stmtWritesReg, beq_eq_false_iff_ne] at hnw
      have hc : sH.regs c = sO.regs c := hag.1 c hnr.1
      simp only [rewriteStmt]
      by_cases hteq : e == target
      · have he : e = target := beq_iff_eq.mp hteq
        subst he
        simp only [hteq, ↓reduceIte, execStmt, hc]
        cases sO.regs c == 0 with
        | true => exact ⟨hag, htmp⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [heval]
            simp only [evalExpr, htmp]
            exact ⟨stateAgree_setReg hag, by rw [setReg_ne sH.regs dst tmp v (Ne.symm hnw), htmp]⟩
      · simp only [hteq, Bool.false_eq_true, ↓reduceIte, execStmt, hc]
        cases sO.regs c == 0 with
        | true => exact ⟨hag, htmp⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalExpr_agree hnr.2 hag]
            cases evalExpr e sO with
            | trap _ => rfl
            | val w =>
                exact ⟨stateAgree_setReg hag, by dsimp; rw [setReg_ne sH.regs dst tmp w (Ne.symm hnw), htmp]⟩
  | arrStore arr idxReg valReg =>
      simp only [stmtReadsReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnr
      simp only [rewriteStmt, execStmt, hag.2, hag.1 idxReg hnr.1, hag.1 valReg hnr.2]
      cases sO.heap.hdrs arr with
      | none => rfl
      | some h =>
          dsimp only
          cases h.live with
          | false => simp
          | true =>
              simp only [↓reduceIte]
              by_cases hb : 0 ≤ sO.regs idxReg ∧ (sO.regs idxReg).toNat < h.len
              · simp [hb]; exact ⟨⟨hag.1, rfl⟩, htmp⟩
              · simp [hb]
  | arrResize arr newPtr newLen =>
      simp only [rewriteStmt, execStmt, hag.2]
      cases sO.heap.hdrs arr with
      | none => rfl
      | some h =>
          dsimp only
          cases h.live with
          | false => simp
          | true => simp only [↓reduceIte]; exact ⟨⟨hag.1, rfl⟩, htmp⟩
  | arrFree arr =>
      simp only [rewriteStmt, execStmt, hag.2]
      cases sO.heap.hdrs arr with
      | none => rfl
      | some h =>
          dsimp only
          cases h.live with
          | false => simp
          | true => simp only [↓reduceIte]; exact ⟨⟨hag.1, rfl⟩, htmp⟩

theorem rewriteBody_simulates
    (target : Expr) (tmp : Reg) (v : Int) (body : List Stmt) (sH sO : State)
    (hag : StateAgreeExcept tmp sH sO)
    (htmp : sH.regs tmp = v)
    (heval : evalExpr target sO = .val v)
    (hinv : exprInvariant body target = true)
    (hnr : bodyReadsReg tmp body = false)
    (hnw : bodyWritesReg tmp body = false) :
    match execBody (rewriteBody target tmp body) sH, execBody body sO with
    | .ok sH1, .ok sO1 =>
        StateAgreeExcept tmp sH1 sO1 ∧ sH1.regs tmp = v ∧ evalExpr target sO1 = .val v
    | .trap k1, .trap k2 => k1 = k2
    | .outOfFuel, .outOfFuel => True
    | _, _ => False := by
  induction body generalizing sH sO with
  | nil => exact ⟨hag, htmp, heval⟩
  | cons s rest ih =>
      simp only [bodyReadsReg, bodyWritesReg, List.any_cons, Bool.or_eq_false_iff] at hnr hnw
      have ⟨hinvS, hinvR⟩ := exprInvariant_cons hinv
      have hstep := rewriteStmt_simulates target tmp v s sH sO hag htmp heval hnr.1 hnw.1
      simp only [rewriteBody, List.map_cons, execBody]
      cases hH : execStmt (rewriteStmt target tmp s) sH with
      | outOfFuel => cases hO : execStmt s sO <;> simp_all
      | trap _ => cases hO : execStmt s sO <;> simp_all
      | ok sH1 =>
          cases hO : execStmt s sO with
          | outOfFuel | trap _ => simp_all
          | ok sO1 =>
              simp only [hH, hO] at hstep
              have heval1 : evalExpr target sO1 = .val v := by
                rw [execStmt_preserves_invariant_expr hinvS hO, heval]
              exact ih sH1 sO1 hstep.1 hstep.2 heval1 hinvR hnr.2 hnw.2

theorem rewriteLoop_simulates
    (fuel : Nat) (lp : Loop) (target : Expr) (tmp : Reg) (v : Int) (sH sO : State)
    (hag : StateAgreeExcept tmp sH sO)
    (htmp : sH.regs tmp = v)
    (heval : evalExpr target sO = .val v)
    (hinv : exprInvariant lp.body target = true)
    (hfresh : tmpFreshForLoop tmp lp = true) :
    OutcomeEquiv tmp
      (execLoop fuel { lp with body := rewriteBody target tmp lp.body } sH)
      (execLoop fuel lp sO) := by
  simp only [tmpFreshForLoop, Bool.and_eq_true, Bool.not_eq_true'] at hfresh
  rcases hfresh with ⟨⟨hcF, hrF⟩, hwF⟩
  induction fuel generalizing sH sO with
  | zero => simp [execLoop, OutcomeEquiv]
  | succ f ih =>
      simp only [execLoop, evalCond_agree hcF hag]
      cases evalCond lp.cond sO with
      | false => exact hag
      | true =>
          have hb := rewriteBody_simulates target tmp v lp.body sH sO hag htmp heval hinv hrF hwF
          cases hH : execBody (rewriteBody target tmp lp.body) sH with
          | outOfFuel => cases hO : execBody lp.body sO <;> simp_all [OutcomeEquiv]
          | trap _ => cases hO : execBody lp.body sO <;> simp_all [OutcomeEquiv]
          | ok sH1 =>
              cases hO : execBody lp.body sO with
              | outOfFuel | trap _ => simp_all
              | ok sO1 =>
                  simp only [hH, hO] at hb
                  exact ih sH1 sO1 hb.1 hb.2.1 hb.2.2

/-- Preheader safety predicate: either `target` is pure/non-trapping, or it is a
    read-only flat-array header load whose array is live at the preheader. -/
def LicmSafe (target : Expr) (st : State) : Prop :=
  isPureNonTrapping target = true ∨
  ∃ arr, isReadOnlyHeaderLoad target = some arr ∧ headerLiveAt st arr

/-- Main Unified LICM Soundness Theorem:
    Hoisting any loop-invariant expression satisfying `LicmSafe` into a fresh
    preheader temporary `tmp` preserves termination, trapping behavior, heap
    state, and all non-`tmp` registers for every fuel bound (including 0-trip loops). -/
theorem licm_hoist_sound
    (fuel : Nat) (lp : Loop) (target : Expr) (tmp : Reg) (st : State)
    (hsafe : LicmSafe target st)
    (hinv : exprInvariant lp.body target = true)
    (hfresh : tmpFreshForLoop tmp lp = true) :
    OutcomeEquiv tmp (execHoistedLoop fuel lp target tmp st) (execLoop fuel lp st) := by
  have hval : ∃ v, evalExpr target st = .val v := by
    rcases hsafe with hpure | ⟨arr, hro, hlive⟩
    · exact pure_never_traps hpure st
    · exact readonly_header_live_never_traps hro hlive
  rcases hval with ⟨v, hv⟩
  simp only [execHoistedLoop, hv]
  exact rewriteLoop_simulates fuel lp target tmp v _ st
    ⟨fun r hr => setReg_ne st.regs tmp r v hr, rfl⟩ (setReg_eq st.regs tmp v) hv hinv hfresh

/-- Pure / non-trapping expression LICM soundness (unconditionally sound on 0-trip loops). -/
theorem licm_pure_expr_sound
    (fuel : Nat) (lp : Loop) (target : Expr) (tmp : Reg) (st : State)
    (hpure : isPureNonTrapping target = true)
    (hinv : exprInvariant lp.body target = true)
    (hfresh : tmpFreshForLoop tmp lp = true) :
    OutcomeEquiv tmp (execHoistedLoop fuel lp target tmp st) (execLoop fuel lp st) :=
  licm_hoist_sound fuel lp target tmp st (Or.inl hpure) hinv hfresh

/-- Read-only flat-array header load LICM soundness under preheader liveness dominance. -/
theorem licm_readonly_header_load_sound
    (fuel : Nat) (lp : Loop) (target : Expr) (arr : ArrId) (tmp : Reg) (st : State)
    (hro : isReadOnlyHeaderLoad target = some arr)
    (hlive : headerLiveAt st arr)
    (hinv : exprInvariant lp.body target = true)
    (hfresh : tmpFreshForLoop tmp lp = true) :
    OutcomeEquiv tmp (execHoistedLoop fuel lp target tmp st) (execLoop fuel lp st) :=
  licm_hoist_sound fuel lp target tmp st (Or.inr ⟨arr, hro, hlive⟩) hinv hfresh

/-- Exact preservation of normal termination, trapping behavior, and divergence. -/
theorem licm_preserves_termination_and_traps
    (lp : Loop) (target : Expr) (tmp : Reg) (st : State)
    (hsafe : LicmSafe target st)
    (hinv : exprInvariant lp.body target = true)
    (hfresh : tmpFreshForLoop tmp lp = true) :
    (∀ fuel stO, execLoop fuel lp st = .ok stO →
      ∃ stH, execHoistedLoop fuel lp target tmp st = .ok stH ∧ StateAgreeExcept tmp stH stO) ∧
    (∀ fuel k, execLoop fuel lp st = .trap k →
      execHoistedLoop fuel lp target tmp st = .trap k) ∧
    ((∀ fuel, execLoop fuel lp st = .outOfFuel) →
      (∀ fuel, execHoistedLoop fuel lp target tmp st = .outOfFuel)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fuel stO hO
    have heq := licm_hoist_sound fuel lp target tmp st hsafe hinv hfresh
    rw [hO] at heq
    cases hH : execHoistedLoop fuel lp target tmp st with
    | ok stH => rw [hH] at heq; exact ⟨stH, rfl, heq⟩
    | trap _ | outOfFuel => rw [hH] at heq; cases heq
  · intro fuel k hO
    have heq := licm_hoist_sound fuel lp target tmp st hsafe hinv hfresh
    rw [hO] at heq
    cases hH : execHoistedLoop fuel lp target tmp st with
    | trap kH => rw [hH] at heq; simp only [OutcomeEquiv] at heq; subst heq; rfl
    | ok _ | outOfFuel => rw [hH] at heq; cases heq
  · intro hdiv fuel
    have heq := licm_hoist_sound fuel lp target tmp st hsafe hinv hfresh
    rw [hdiv fuel] at heq
    cases hH : execHoistedLoop fuel lp target tmp st with
    | outOfFuel => rfl
    | ok _ | trap _ => rw [hH] at heq; cases heq

/-- Explicit 0-trip loop preservation: when the entry condition is false, the hoisted
    loop terminates in 1 step with identical observable registers and heap. -/
theorem licm_zero_trip_exact
    (lp : Loop) (target : Expr) (tmp : Reg) (st : State)
    (hsafe : LicmSafe target st)
    (hinv : exprInvariant lp.body target = true)
    (hfresh : tmpFreshForLoop tmp lp = true)
    (hzero : evalCond lp.cond st = false) :
    ∃ stH, execHoistedLoop 1 lp target tmp st = .ok stH ∧ StateAgreeExcept tmp stH st := by
  have horig : execLoop 1 lp st = .ok st := by simp [execLoop, hzero]
  exact (licm_preserves_termination_and_traps lp target tmp st hsafe hinv hfresh).1 1 st horig

/-! ## Section 6: Positive Witnesses & Negative-Control Counterexamples (`decide`) -/

private def mkSt (rfn : Reg → Int) (hdrs : ArrId → Option FlatArrHeader) : State :=
  ⟨rfn, ⟨hdrs, fun _ => 0⟩⟩

private def obsReg (r : Reg) : Outcome → Option Int
  | .ok st => some (st.regs r) | .trap _ | .outOfFuel => none

private def isTrap : Outcome → Option TrapKind
  | .trap k => some k | .ok _ | .outOfFuel => none

/-- Witness 1: Multi-trip loop hoisting pure `mul 2 3` into fresh temp `9`. -/
theorem witness1_pure_mul_hoist_exact :
    let lp : Loop := ⟨⟨0, 1⟩, [.assign 4 (.mul 2 3), .assign 5 (.add 5 4), .assign 0 (.add 0 6)]⟩
    let st0 := mkSt (fun r => if r == 0 then 0 else if r == 1 then 4 else if r == 2 then 6
                              else if r == 3 then 7 else if r == 6 then 1 else 0) (fun _ => none)
    isPureNonTrapping (.mul 2 3) = true ∧ exprInvariant lp.body (.mul 2 3) = true ∧
    tmpFreshForLoop 9 lp = true ∧
    obsReg 5 (execLoop 10 lp st0) = some 168 ∧
    obsReg 5 (execHoistedLoop 10 lp (.mul 2 3) 9 st0) = some 168 := by decide

/-- Witness 2: 0-trip loop hoisting read-only `hdrLen 0` with live preheader array. -/
theorem witness2_zero_trip_readonly_hdr_exact :
    let lp : Loop := ⟨⟨0, 1⟩, [.assign 4 (.hdrLen 0), .assign 0 (.add 0 4)]⟩
    let st0 := mkSt (fun r => if r == 0 then 5 else if r == 1 then 5 else if r == 4 then 99 else 0)
                    (fun a => if a == 0 then some ⟨1000, 16, true⟩ else none)
    isReadOnlyHeaderLoad (.hdrLen 0) = some 0 ∧ exprInvariant lp.body (.hdrLen 0) = true ∧
    tmpFreshForLoop 9 lp = true ∧
    obsReg 4 (execLoop 5 lp st0) = some 99 ∧
    obsReg 4 (execHoistedLoop 5 lp (.hdrLen 0) 9 st0) = some 99 := by decide

/-- Witness 3: Multi-trip loop with `arrStore` (mutates elements, not header) hoisting `hdrDataPtr 0`. -/
theorem witness3_arrStore_allows_hdrDataPtr_hoist :
    let lp : Loop := ⟨⟨0, 1⟩, [.assign 4 (.hdrDataPtr 0), .arrStore 0 0 4,
                               .assign 5 (.add 5 4), .assign 0 (.add 0 6)]⟩
    let st0 := mkSt (fun r => if r == 0 then 0 else if r == 1 then 3 else if r == 6 then 1 else 0)
                    (fun a => if a == 0 then some ⟨4096, 8, true⟩ else none)
    isReadOnlyHeaderLoad (.hdrDataPtr 0) = some 0 ∧ exprInvariant lp.body (.hdrDataPtr 0) = true ∧
    tmpFreshForLoop 9 lp = true ∧
    obsReg 5 (execLoop 10 lp st0) = some 12288 ∧
    obsReg 5 (execHoistedLoop 10 lp (.hdrDataPtr 0) 9 st0) = some 12288 := by decide

/-- CE1: Hoisting trapping `sdiv` out of a 0-trip loop introduces a spurious `divByZero` trap. -/
theorem ce1_trapping_sdiv_zero_trip_fails :
    let lp : Loop := ⟨⟨0, 1⟩, [.assign 4 (.sdiv 2 3), .assign 0 (.add 0 4)]⟩
    let st0 := mkSt (fun r => if r == 0 then 5 else if r == 1 then 5 else if r == 2 then 10 else 0)
                    (fun _ => none)
    isPureNonTrapping (.sdiv 2 3) = false ∧ isTrap (execLoop 5 lp st0) = none ∧
    isTrap (execHoistedLoop 5 lp (.sdiv 2 3) 9 st0) = some .divByZero := by decide

/-- CE2: Hoisting a loop-variant expression (`add 0 2`) produces stale results. -/
theorem ce2_loop_variant_operand_fails :
    let lp : Loop := ⟨⟨0, 1⟩, [.assign 4 (.add 0 2), .assign 5 (.add 5 4), .assign 0 (.add 0 6)]⟩
    let st0 := mkSt (fun r => if r == 0 then 0 else if r == 1 then 3 else if r == 2 then 10
                              else if r == 6 then 1 else 0) (fun _ => none)
    exprInvariant lp.body (.add 0 2) = false ∧
    obsReg 5 (execLoop 10 lp st0) = some 33 ∧
    obsReg 5 (execHoistedLoop 10 lp (.add 0 2) 9 st0) = some 30 := by decide

/-- CE3: Hoisting `hdrLen 0` across `arrResize 0` returns a stale length. -/
theorem ce3_header_resize_invalidates_hoist :
    let lp : Loop := ⟨⟨0, 1⟩, [.assign 4 (.hdrLen 0), .assign 5 (.add 5 4),
                               .arrResize 0 2000 32, .assign 0 (.add 0 6)]⟩
    let st0 := mkSt (fun r => if r == 0 then 0 else if r == 1 then 2 else if r == 6 then 1 else 0)
                    (fun a => if a == 0 then some ⟨1000, 8, true⟩ else none)
    exprInvariant lp.body (.hdrLen 0) = false ∧
    obsReg 5 (execLoop 10 lp st0) = some 40 ∧
    obsReg 5 (execHoistedLoop 10 lp (.hdrLen 0) 9 st0) = some 16 := by decide

/-- CE4: Hoisting `hdrLen 0` out of a 0-trip loop when array 0 is dead traps spuriously. -/
theorem ce4_dead_header_zero_trip_traps :
    let lp : Loop := ⟨⟨0, 1⟩, [.assign 4 (.hdrLen 0), .assign 0 (.add 0 4)]⟩
    let st0 := mkSt (fun r => if r == 0 then 5 else if r == 1 then 5 else 0)
                    (fun a => if a == 0 then some ⟨1000, 8, false⟩ else none)
    isTrap (execLoop 5 lp st0) = none ∧
    isTrap (execHoistedLoop 5 lp (.hdrLen 0) 9 st0) = some .badArrayHeader := by decide

/-- CE5: Non-fresh preheader temp (`tmp = 1`, colliding with loop bound) corrupts trip count. -/
theorem ce5_non_fresh_tmp_corrupts_bound :
    let lp : Loop := ⟨⟨0, 1⟩, [.assign 4 (.mul 2 3), .assign 5 (.add 5 4), .assign 0 (.add 0 6)]⟩
    let st0 := mkSt (fun r => if r == 0 then 0 else if r == 1 then 2 else if r == 2 then 3
                              else if r == 3 then 0 else if r == 6 then 1 else 0) (fun _ => none)
    tmpFreshForLoop 1 lp = false ∧
    obsReg 0 (execLoop 10 lp st0) = some 2 ∧
    obsReg 0 (execHoistedLoop 10 lp (.mul 2 3) 1 st0) = some 0 := by decide

end ZedVerify.OptLoopInvariantCodeMotionSound
