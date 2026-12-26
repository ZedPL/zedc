/-
  Wave 75 — Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptLoopBceMonotoneInductionSound.lean

  Monotonic Induction-Variable Bounds-Check Elimination (BCE) Soundness:
  Formalizes elimination of per-iteration `#outOfBounds` checks for monotone
  induction-variable loops, specifically covering:
    1. Pairwise min-length loops:
         `initial i = 0; while i < min(a.len, b.len); i' = i + 1`
       proving every access `a[i]` and `b[i]` satisfies `0 <= idx < len`.
    2. 3-point stencil loops:
         `initial i = 1; while i < a.len - 1; i' = i + 1`
       proving every access `a[i - 1]`, `a[i]`, and `a[i + 1]` satisfies
       `0 <= idx < len`.
    3. General affine-offset monotone induction loops (`i + offset` under
       `< a.len`, `< min(a.len, b.len)`, `< a.len - k`, `<= a.len - k`).

  Proves that removing per-iteration bounds checks under the static BCE gate
  preserves exact fuel-indexed big-step operational semantics (normal states,
  traps, and out-of-fuel outcomes), so BCE never drops a reachable
  `#outOfBounds` trap.

  Includes:
    - Concrete machine state with integer register file and element-backed arrays
    - Checked vs. unchecked array load/store operational semantics with explicit
      `TrapKind.outOfBounds`
    - Computable static BCE legality analysis (`bodyPreservesIv`,
      `bodyPreservesArrLen`, `idxProvedInBounds`, `canElideAccess`)
    - Full induction-based bisimulation (`execLoop_bce_sound`) and specialized
      soundness + full-elision theorems for min-length and 3-point stencil loops
    - 5 concrete executable positive witnesses and 7 negative-control
      counterexamples (`decide`) proving every precondition is necessary

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptLoopBceMonotoneInductionSound.lean
-/

namespace ZedVerify.OptLoopBceMonotoneInductionSound

/-! ## Section 1: Machine State, Arrays, and Outcomes -/

abbrev Reg := Nat
abbrev ArrId := Nat

inductive TrapKind where
  | outOfBounds
  | divByZero
  deriving DecidableEq, Repr

structure State where
  regs : Reg → Int
  arrs : ArrId → List Int

def setReg (st : State) (dst : Reg) (v : Int) : State :=
  { st with regs := fun x => if x == dst then v else st.regs x }

def setArr (st : State) (arr : ArrId) (xs : List Int) : State :=
  { st with arrs := fun a => if a == arr then xs else st.arrs a }

def arrLen (st : State) (arr : ArrId) : Int :=
  Int.ofNat (st.arrs arr).length

def inBounds (st : State) (arr : ArrId) (idx : Int) : Prop :=
  (0 : Int) ≤ idx ∧ idx < arrLen st arr

def inBoundsBool (st : State) (arr : ArrId) (idx : Int) : Bool :=
  decide ((0 : Int) ≤ idx) && decide (idx < arrLen st arr)

theorem inBoundsBool_eq_true_iff (st : State) (arr : ArrId) (idx : Int) :
    inBoundsBool st arr idx = true ↔ inBounds st arr idx := by
  unfold inBoundsBool inBounds
  simp [Bool.and_eq_true]

inductive Outcome where
  | ok (st : State)
  | trap (k : TrapKind)
  | outOfFuel

/-! ## Section 2: Loop IR Syntax and Operational Semantics -/

inductive IdxExpr where
  | ivOffset (iv : Reg) (offset : Int)
  | reg (r : Reg)
  | const (c : Int)
  deriving DecidableEq, Repr

inductive Expr where
  | const (v : Int)
  | var (r : Reg)
  | add (a b : Reg)
  | sub (a b : Reg)
  | mul (a b : Reg)
  | arrLen (a : ArrId)
  | minArrLen (a b : ArrId)
  | arrLenSub (a : ArrId) (k : Int)
  deriving DecidableEq, Repr

inductive Stmt where
  | assign (dst : Reg) (e : Expr)
  | arrLoad (dst : Reg) (arr : ArrId) (idx : IdxExpr) (checked : Bool)
  | arrStore (arr : ArrId) (idx : IdxExpr) (valReg : Reg) (checked : Bool)
  | arrPush (arr : ArrId) (valReg : Reg)
  | arrTrunc (arr : ArrId) (newLen : Nat)
  | guardedArrLoad (condReg dst : Reg) (arr : ArrId) (idx : IdxExpr) (checked : Bool)
  deriving DecidableEq, Repr

inductive LoopBound where
  | ltArrLen (a : ArrId)
  | ltMinArrLen (a b : ArrId)
  | ltArrLenSub (a : ArrId) (k : Int)
  | leArrLenSub (a : ArrId) (k : Int)
  deriving DecidableEq, Repr

structure MonotoneLoop where
  iv : Reg
  initVal : Int
  bound : LoopBound
  step : Int
  body : List Stmt
  deriving DecidableEq, Repr

def evalIdx (idx : IdxExpr) (st : State) : Int :=
  match idx with
  | .ivOffset r off => st.regs r + off
  | .reg r => st.regs r
  | .const c => c

def evalExpr (e : Expr) (st : State) : Int :=
  match e with
  | .const v => v
  | .var r => st.regs r
  | .add a b => st.regs a + st.regs b
  | .sub a b => st.regs a - st.regs b
  | .mul a b => st.regs a * st.regs b
  | .arrLen a => arrLen st a
  | .minArrLen a b => min (arrLen st a) (arrLen st b)
  | .arrLenSub a k => arrLen st a - k

def evalBound (ivVal : Int) (b : LoopBound) (st : State) : Bool :=
  match b with
  | .ltArrLen a => decide (ivVal < arrLen st a)
  | .ltMinArrLen a b => decide (ivVal < min (arrLen st a) (arrLen st b))
  | .ltArrLenSub a k => decide (ivVal < arrLen st a - k)
  | .leArrLenSub a k => decide (ivVal ≤ arrLen st a - k)

def readElemUnchecked (xs : List Int) (idx : Int) : Int :=
  xs.getD idx.toNat 0

def writeElemUnchecked (xs : List Int) (idx : Int) (v : Int) : List Int :=
  xs.set idx.toNat v

def execStmt (s : Stmt) (st : State) : Outcome :=
  match s with
  | .assign dst e =>
      .ok (setReg st dst (evalExpr e st))
  | .arrLoad dst arr idx checked =>
      let i := evalIdx idx st
      if checked && !inBoundsBool st arr i then
        .trap .outOfBounds
      else
        .ok (setReg st dst (readElemUnchecked (st.arrs arr) i))
  | .arrStore arr idx valReg checked =>
      let i := evalIdx idx st
      if checked && !inBoundsBool st arr i then
        .trap .outOfBounds
      else
        .ok (setArr st arr (writeElemUnchecked (st.arrs arr) i (st.regs valReg)))
  | .arrPush arr valReg =>
      .ok (setArr st arr ((st.arrs arr).concat (st.regs valReg)))
  | .arrTrunc arr newLen =>
      .ok (setArr st arr ((st.arrs arr).take newLen))
  | .guardedArrLoad condReg dst arr idx checked =>
      if st.regs condReg == 0 then
        .ok st
      else
        let i := evalIdx idx st
        if checked && !inBoundsBool st arr i then
          .trap .outOfBounds
        else
          .ok (setReg st dst (readElemUnchecked (st.arrs arr) i))

def execStmts (ss : List Stmt) (st : State) : Outcome :=
  match ss with
  | [] => .ok st
  | s :: rest =>
      match execStmt s st with
      | .ok st1 => execStmts rest st1
      | .trap k => .trap k
      | .outOfFuel => .outOfFuel

def execLoopAux (fuel : Nat) (lp : MonotoneLoop) (st : State) : Outcome :=
  match fuel with
  | 0 => .outOfFuel
  | fuel' + 1 =>
      if evalBound (st.regs lp.iv) lp.bound st then
        match execStmts lp.body st with
        | .ok st1 =>
            let st2 := setReg st1 lp.iv (st1.regs lp.iv + lp.step)
            execLoopAux fuel' lp st2
        | .trap k => .trap k
        | .outOfFuel => .outOfFuel
      else
        .ok st

def execLoop (fuel : Nat) (lp : MonotoneLoop) (st0 : State) : Outcome :=
  execLoopAux fuel lp (setReg st0 lp.iv lp.initVal)

/-! ## Section 3: Static Monotone Induction BCE Analysis and Transformation -/

def stmtWritesReg (r : Reg) (s : Stmt) : Bool :=
  match s with
  | .assign dst _ => dst == r
  | .arrLoad dst _ _ _ => dst == r
  | .arrStore _ _ _ _ => false
  | .arrPush _ _ => false
  | .arrTrunc _ _ => false
  | .guardedArrLoad _ dst _ _ _ => dst == r

def bodyPreservesIv (iv : Reg) (body : List Stmt) : Bool :=
  body.all (fun s => !stmtWritesReg iv s)

def stmtMutatesArrLen (arr : ArrId) (s : Stmt) : Bool :=
  match s with
  | .assign _ _ => false
  | .arrLoad _ _ _ _ => false
  | .arrStore _ _ _ _ => false
  | .arrPush a _ => a == arr
  | .arrTrunc a _ => a == arr
  | .guardedArrLoad _ _ _ _ _ => false

def bodyPreservesArrLen (arr : ArrId) (body : List Stmt) : Bool :=
  body.all (fun s => !stmtMutatesArrLen arr s)

def idxProvedInBounds (iv : Reg) (initVal : Int) (bound : LoopBound)
    (arr : ArrId) (idx : IdxExpr) : Bool :=
  match idx with
  | .ivOffset r off =>
      if r != iv then
        false
      else
        let lowOk := decide ((0 : Int) ≤ initVal + off)
        let highOk :=
          match bound with
          | .ltArrLen a => arr == a && decide (off ≤ 0)
          | .ltMinArrLen a b => (arr == a || arr == b) && decide (off ≤ 0)
          | .ltArrLenSub a k => arr == a && decide (off ≤ k)
          | .leArrLenSub a k => arr == a && decide (off < k)
        lowOk && highOk
  | .reg _ => false
  | .const _ => false

def canElideAccess (lp : MonotoneLoop) (arr : ArrId) (idx : IdxExpr) : Bool :=
  decide ((0 : Int) ≤ lp.step) &&
  bodyPreservesIv lp.iv lp.body &&
  bodyPreservesArrLen arr lp.body &&
  idxProvedInBounds lp.iv lp.initVal lp.bound arr idx

def bceTransformStmt (lp : MonotoneLoop) (s : Stmt) : Stmt :=
  match s with
  | .assign dst e => .assign dst e
  | .arrLoad dst arr idx checked =>
      if checked && canElideAccess lp arr idx then
        .arrLoad dst arr idx false
      else
        .arrLoad dst arr idx checked
  | .arrStore arr idx valReg checked =>
      if checked && canElideAccess lp arr idx then
        .arrStore arr idx valReg false
      else
        .arrStore arr idx valReg checked
  | .arrPush arr valReg => .arrPush arr valReg
  | .arrTrunc arr newLen => .arrTrunc arr newLen
  | .guardedArrLoad condReg dst arr idx checked =>
      if checked && canElideAccess lp arr idx then
        .guardedArrLoad condReg dst arr idx false
      else
        .guardedArrLoad condReg dst arr idx checked

def bceTransformLoop (lp : MonotoneLoop) : MonotoneLoop :=
  { lp with body := lp.body.map (bceTransformStmt lp) }

/-- Unconditionally removes all bounds checks (used in negative controls to exhibit dropped traps). -/
def forceUncheckStmt (s : Stmt) : Stmt :=
  match s with
  | .assign dst e => .assign dst e
  | .arrLoad dst arr idx _ => .arrLoad dst arr idx false
  | .arrStore arr idx valReg _ => .arrStore arr idx valReg false
  | .arrPush arr valReg => .arrPush arr valReg
  | .arrTrunc arr newLen => .arrTrunc arr newLen
  | .guardedArrLoad condReg dst arr idx _ => .guardedArrLoad condReg dst arr idx false

def forceUncheckLoop (lp : MonotoneLoop) : MonotoneLoop :=
  { lp with body := lp.body.map forceUncheckStmt }

def stmtIsUnchecked (s : Stmt) : Bool :=
  match s with
  | .assign _ _ => true
  | .arrLoad _ _ _ checked => !checked
  | .arrStore _ _ _ checked => !checked
  | .arrPush _ _ => true
  | .arrTrunc _ _ => true
  | .guardedArrLoad _ _ _ _ checked => !checked

def allChecksElided (lp : MonotoneLoop) : Bool :=
  lp.body.all stmtIsUnchecked

/-! ## Section 4: Arithmetic Bounds Lemmas for Pairwise Min-Length & 3-Point Stencil -/

theorem min_len_access_a_in_bounds {i lenA lenB : Int}
    (hLow : (0 : Int) ≤ i) (hHigh : i < min lenA lenB) :
    (0 : Int) ≤ i ∧ i < lenA := by
  refine ⟨hLow, ?_⟩
  omega

theorem min_len_access_b_in_bounds {i lenA lenB : Int}
    (hLow : (0 : Int) ≤ i) (hHigh : i < min lenA lenB) :
    (0 : Int) ≤ i ∧ i < lenB := by
  refine ⟨hLow, ?_⟩
  omega

theorem stencil_access_prev_in_bounds {i lenA : Int}
    (hLow : (1 : Int) ≤ i) (hHigh : i < lenA - 1) :
    (0 : Int) ≤ i - 1 ∧ i - 1 < lenA := by
  omega

theorem stencil_access_curr_in_bounds {i lenA : Int}
    (hLow : (1 : Int) ≤ i) (hHigh : i < lenA - 1) :
    (0 : Int) ≤ i ∧ i < lenA := by
  omega

theorem stencil_access_next_in_bounds {i lenA : Int}
    (hLow : (1 : Int) ≤ i) (hHigh : i < lenA - 1) :
    (0 : Int) ≤ i + 1 ∧ i + 1 < lenA := by
  omega

/-- General arithmetic soundness of `idxProvedInBounds` against any state `st`
    whose induction variable and target array length match the loop-header state `st0`. -/
theorem idxProvedInBounds_sound
    {iv : Reg} {initVal : Int} {bound : LoopBound} {arr : ArrId} {idx : IdxExpr}
    {st0 st : State}
    (hIvEq : st.regs iv = st0.regs iv)
    (hLenEq : arrLen st arr = arrLen st0 arr)
    (hInitLe : initVal ≤ st0.regs iv)
    (hBound : evalBound (st0.regs iv) bound st0 = true)
    (hProved : idxProvedInBounds iv initVal bound arr idx = true) :
    inBounds st arr (evalIdx idx st) := by
  cases idx with
  | reg _ =>
      simp [idxProvedInBounds] at hProved
  | const _ =>
      simp [idxProvedInBounds] at hProved
  | ivOffset r off =>
      unfold idxProvedInBounds at hProved
      by_cases hr : r = iv
      · subst hr
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hProved
        rcases hProved with ⟨hLow, hHigh⟩
        simp only [inBounds, evalIdx]
        rw [hIvEq, hLenEq]
        refine ⟨by omega, ?_⟩
        cases bound with
        | ltArrLen a =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHigh
            rcases hHigh with ⟨rfl, hOff⟩
            simp only [evalBound, decide_eq_true_eq] at hBound
            omega
        | ltMinArrLen a b =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hHigh
            rcases hHigh with ⟨hEq, hOff⟩
            simp only [evalBound, decide_eq_true_eq] at hBound
            rcases hEq with rfl | rfl <;> omega
        | ltArrLenSub a k =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHigh
            rcases hHigh with ⟨rfl, hOff⟩
            simp only [evalBound, decide_eq_true_eq] at hBound
            omega
        | leArrLenSub a k =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHigh
            rcases hHigh with ⟨rfl, hOff⟩
            simp only [evalBound, decide_eq_true_eq] at hBound
            omega
      · have hne : (r != iv) = true := bne_iff_ne.mpr hr
        simp [hne] at hProved

/-! ## Section 5: State-Preservation Invariants Across Body Execution -/

theorem setReg_regs_ne (st : State) {dst r : Reg} (v : Int) (hne : r ≠ dst) :
    (setReg st dst v).regs r = st.regs r := by
  unfold setReg
  have hbeq : (r == dst) = false := beq_false_of_ne hne
  simp [hbeq]

theorem setReg_regs_eq (st : State) (dst : Reg) (v : Int) :
    (setReg st dst v).regs dst = v := by
  simp [setReg]

theorem setReg_arrLen (st : State) (dst : Reg) (v : Int) (arr : ArrId) :
    arrLen (setReg st dst v) arr = arrLen st arr := rfl

theorem setArr_regs (st : State) (arr : ArrId) (xs : List Int) (r : Reg) :
    (setArr st arr xs).regs r = st.regs r := rfl

theorem setArr_arrLen_ne (st : State) {a arr : ArrId} (xs : List Int) (hne : arr ≠ a) :
    arrLen (setArr st a xs) arr = arrLen st arr := by
  unfold arrLen setArr
  have hbeq : (arr == a) = false := beq_false_of_ne hne
  simp [hbeq]

theorem setArr_arrLen_same_length (st : State) (a arr : ArrId) (xs : List Int)
    (hlen : xs.length = (st.arrs a).length) :
    arrLen (setArr st a xs) arr = arrLen st arr := by
  unfold arrLen setArr
  by_cases h : arr = a
  · subst h
    simp [hlen]
  · have hbeq : (arr == a) = false := beq_false_of_ne h
    simp [hbeq]

theorem writeElemUnchecked_length (xs : List Int) (idx : Int) (v : Int) :
    (writeElemUnchecked xs idx v).length = xs.length := by
  unfold writeElemUnchecked
  exact List.length_set

theorem execStmt_preserves_reg {s : Stmt} {st st' : State} {r : Reg}
    (hNoWrite : stmtWritesReg r s = false)
    (hExec : execStmt s st = .ok st') :
    st'.regs r = st.regs r := by
  cases s with
  | assign dst e =>
      simp only [stmtWritesReg, beq_eq_false_iff_ne] at hNoWrite
      simp only [execStmt, Outcome.ok.injEq] at hExec
      subst hExec
      exact setReg_regs_ne st _ (Ne.symm hNoWrite)
  | arrLoad dst arr idx checked =>
      simp only [stmtWritesReg, beq_eq_false_iff_ne] at hNoWrite
      simp only [execStmt] at hExec
      split at hExec
      · cases hExec
      · cases hExec
        exact setReg_regs_ne st _ (Ne.symm hNoWrite)
  | arrStore arr idx valReg checked =>
      simp only [execStmt] at hExec
      split at hExec
      · cases hExec
      · cases hExec
        exact setArr_regs st _ _ r
  | arrPush arr valReg =>
      cases hExec
      exact setArr_regs st _ _ r
  | arrTrunc arr newLen =>
      cases hExec
      exact setArr_regs st _ _ r
  | guardedArrLoad condReg dst arr idx checked =>
      simp only [stmtWritesReg, beq_eq_false_iff_ne] at hNoWrite
      simp only [execStmt] at hExec
      split at hExec
      · cases hExec
        rfl
      · split at hExec
        · cases hExec
        · cases hExec
          exact setReg_regs_ne st _ (Ne.symm hNoWrite)

theorem execStmt_preserves_arrLen {s : Stmt} {st st' : State} {arr : ArrId}
    (hNoMut : stmtMutatesArrLen arr s = false)
    (hExec : execStmt s st = .ok st') :
    arrLen st' arr = arrLen st arr := by
  cases s with
  | assign dst e =>
      cases hExec
      rfl
  | arrLoad dst a idx checked =>
      simp only [execStmt] at hExec
      split at hExec
      · cases hExec
      · cases hExec
        rfl
  | arrStore a idx valReg checked =>
      simp only [execStmt] at hExec
      split at hExec
      · cases hExec
      · cases hExec
        exact setArr_arrLen_same_length st a arr _ (writeElemUnchecked_length _ _ _)
  | arrPush a valReg =>
      simp only [stmtMutatesArrLen, beq_eq_false_iff_ne] at hNoMut
      cases hExec
      exact setArr_arrLen_ne st _ (Ne.symm hNoMut)
  | arrTrunc a newLen =>
      simp only [stmtMutatesArrLen, beq_eq_false_iff_ne] at hNoMut
      cases hExec
      exact setArr_arrLen_ne st _ (Ne.symm hNoMut)
  | guardedArrLoad condReg dst a idx checked =>
      simp only [execStmt] at hExec
      split at hExec
      · cases hExec
        rfl
      · split at hExec
        · cases hExec
        · cases hExec
          rfl

theorem execStmts_preserves_reg {ss : List Stmt} {st st' : State} {r : Reg}
    (hAll : ss.all (fun s => !stmtWritesReg r s) = true)
    (hExec : execStmts ss st = .ok st') :
    st'.regs r = st.regs r := by
  induction ss generalizing st with
  | nil =>
      cases hExec
      rfl
  | cons s rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hAll
      rcases hAll with ⟨hs, hrest⟩
      unfold execStmts at hExec
      cases hS : execStmt s st with
      | ok st1 =>
          rw [hS] at hExec
          have h1 := execStmt_preserves_reg hs hS
          have h2 := ih hrest hExec
          rw [h2, h1]
      | trap k =>
          rw [hS] at hExec
          cases hExec
      | outOfFuel =>
          rw [hS] at hExec
          cases hExec

theorem execStmts_preserves_arrLen {ss : List Stmt} {st st' : State} {arr : ArrId}
    (hAll : ss.all (fun s => !stmtMutatesArrLen arr s) = true)
    (hExec : execStmts ss st = .ok st') :
    arrLen st' arr = arrLen st arr := by
  induction ss generalizing st with
  | nil =>
      cases hExec
      rfl
  | cons s rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hAll
      rcases hAll with ⟨hs, hrest⟩
      unfold execStmts at hExec
      cases hS : execStmt s st with
      | ok st1 =>
          rw [hS] at hExec
          have h1 := execStmt_preserves_arrLen hs hS
          have h2 := ih hrest hExec
          rw [h2, h1]
      | trap k =>
          rw [hS] at hExec
          cases hExec
      | outOfFuel =>
          rw [hS] at hExec
          cases hExec

/-! ## Section 6: Core BCE Bisimulation & Soundness Theorems -/

/-- Helper: if `bodyPreservesIv` holds for `lp.body`, then `st` and `st0` agree on `lp.iv`,
    and if `bodyPreservesArrLen arr` holds, they agree on `arrLen _ arr`. -/
theorem execStmt_bce_equiv
    (lp : MonotoneLoop) (s : Stmt) (st0 st : State)
    (hInitLe : lp.initVal ≤ st0.regs lp.iv)
    (hBound : evalBound (st0.regs lp.iv) lp.bound st0 = true)
    (hIvPreserve : bodyPreservesIv lp.iv lp.body = true → st.regs lp.iv = st0.regs lp.iv)
    (hArrPreserve : ∀ arr, bodyPreservesArrLen arr lp.body = true → arrLen st arr = arrLen st0 arr) :
    execStmt (bceTransformStmt lp s) st = execStmt s st := by
  cases s with
  | assign dst e =>
      rfl
  | arrPush arr valReg =>
      rfl
  | arrTrunc arr newLen =>
      rfl
  | arrLoad dst arr idx checked =>
      unfold bceTransformStmt
      by_cases hElide : checked = true ∧ canElideAccess lp arr idx = true
      · rcases hElide with ⟨rfl, hCan⟩
        simp only [Bool.true_and, hCan, ↓reduceIte]
        unfold canElideAccess at hCan
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan
        rcases hCan with ⟨⟨⟨_, hIvOk⟩, hLenOk⟩, hIdxOk⟩
        have hInB : inBounds st arr (evalIdx idx st) :=
          idxProvedInBounds_sound (hIvPreserve hIvOk) (hArrPreserve arr hLenOk) hInitLe hBound hIdxOk
        have hInBBool : inBoundsBool st arr (evalIdx idx st) = true :=
          (inBoundsBool_eq_true_iff st arr (evalIdx idx st)).mpr hInB
        simp [execStmt, hInBBool]
      · have hCond : (checked && canElideAccess lp arr idx) = false := by
          cases checked <;> simp_all
        simp [hCond]
  | arrStore arr idx valReg checked =>
      unfold bceTransformStmt
      by_cases hElide : checked = true ∧ canElideAccess lp arr idx = true
      · rcases hElide with ⟨rfl, hCan⟩
        simp only [Bool.true_and, hCan, ↓reduceIte]
        unfold canElideAccess at hCan
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan
        rcases hCan with ⟨⟨⟨_, hIvOk⟩, hLenOk⟩, hIdxOk⟩
        have hInB : inBounds st arr (evalIdx idx st) :=
          idxProvedInBounds_sound (hIvPreserve hIvOk) (hArrPreserve arr hLenOk) hInitLe hBound hIdxOk
        have hInBBool : inBoundsBool st arr (evalIdx idx st) = true :=
          (inBoundsBool_eq_true_iff st arr (evalIdx idx st)).mpr hInB
        simp [execStmt, hInBBool]
      · have hCond : (checked && canElideAccess lp arr idx) = false := by
          cases checked <;> simp_all
        simp [hCond]
  | guardedArrLoad condReg dst arr idx checked =>
      unfold bceTransformStmt
      by_cases hElide : checked = true ∧ canElideAccess lp arr idx = true
      · rcases hElide with ⟨rfl, hCan⟩
        simp only [Bool.true_and, hCan, ↓reduceIte]
        unfold canElideAccess at hCan
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan
        rcases hCan with ⟨⟨⟨_, hIvOk⟩, hLenOk⟩, hIdxOk⟩
        have hInB : inBounds st arr (evalIdx idx st) :=
          idxProvedInBounds_sound (hIvPreserve hIvOk) (hArrPreserve arr hLenOk) hInitLe hBound hIdxOk
        have hInBBool : inBoundsBool st arr (evalIdx idx st) = true :=
          (inBoundsBool_eq_true_iff st arr (evalIdx idx st)).mpr hInB
        simp [execStmt, hInBBool]
      · have hCond : (checked && canElideAccess lp arr idx) = false := by
          cases checked <;> simp_all
        simp [hCond]

/-- Equivalence across any suffix `ss` of `lp.body`. -/
theorem execStmts_bce_equiv_suffix
    (lp : MonotoneLoop) (ss : List Stmt) (st0 st : State)
    (hInitLe : lp.initVal ≤ st0.regs lp.iv)
    (hBound : evalBound (st0.regs lp.iv) lp.bound st0 = true)
    (hSub : ∀ s, s ∈ ss → s ∈ lp.body)
    (hIvPreserve : bodyPreservesIv lp.iv lp.body = true → st.regs lp.iv = st0.regs lp.iv)
    (hArrPreserve : ∀ arr, bodyPreservesArrLen arr lp.body = true → arrLen st arr = arrLen st0 arr) :
    execStmts (ss.map (bceTransformStmt lp)) st = execStmts ss st := by
  induction ss generalizing st with
  | nil =>
      rfl
  | cons s rest ih =>
      simp only [List.map_cons, execStmts]
      have hHeadEq : execStmt (bceTransformStmt lp s) st = execStmt s st :=
        execStmt_bce_equiv lp s st0 st hInitLe hBound hIvPreserve hArrPreserve
      rw [hHeadEq]
      cases hS : execStmt s st with
      | trap k => rfl
      | outOfFuel => rfl
      | ok st1 =>
          have hMemS : s ∈ lp.body := hSub s (List.Mem.head rest)
          have hSubRest : ∀ x, x ∈ rest → x ∈ lp.body :=
            fun x hx => hSub x (List.Mem.tail s hx)
          have hIv1 : bodyPreservesIv lp.iv lp.body = true → st1.regs lp.iv = st0.regs lp.iv := by
            intro hAll
            have hNoW : stmtWritesReg lp.iv s = false := by
              have h := List.all_eq_true.mp hAll s hMemS
              simpa [Bool.not_eq_true'] using h
            rw [execStmt_preserves_reg hNoW hS, hIvPreserve hAll]
          have hArr1 : ∀ arr, bodyPreservesArrLen arr lp.body = true →
              arrLen st1 arr = arrLen st0 arr := by
            intro arr hAll
            have hNoM : stmtMutatesArrLen arr s = false := by
              have h := List.all_eq_true.mp hAll s hMemS
              simpa [Bool.not_eq_true'] using h
            rw [execStmt_preserves_arrLen hNoM hS, hArrPreserve arr hAll]
          exact ih st1 hSubRest hIv1 hArr1

theorem execStmts_bce_equiv
    (lp : MonotoneLoop) (st : State)
    (hInitLe : lp.initVal ≤ st.regs lp.iv)
    (hBound : evalBound (st.regs lp.iv) lp.bound st = true) :
    execStmts (lp.body.map (bceTransformStmt lp)) st = execStmts lp.body st :=
  execStmts_bce_equiv_suffix lp lp.body st st hInitLe hBound (fun _ h => h)
    (fun _ => rfl) (fun _ _ => rfl)

/-- If the induction variable is not monotone (`step < 0` or `bodyPreservesIv = false`),
    `bceTransformLoop` is the identity transformation on `lp`. -/
theorem bceTransformLoop_id_of_not_monotone (lp : MonotoneLoop)
    (hNotMono : !(decide ((0 : Int) ≤ lp.step) && bodyPreservesIv lp.iv lp.body)) :
    bceTransformLoop lp = lp := by
  have hCanFalse : ∀ arr idx, canElideAccess lp arr idx = false := by
    intro arr idx
    unfold canElideAccess
    cases h1 : decide ((0 : Int) ≤ lp.step) <;> cases h2 : bodyPreservesIv lp.iv lp.body <;>
      simp_all
  have hStmtId : ∀ s, bceTransformStmt lp s = s := by
    intro s
    cases s <;> simp [bceTransformStmt, hCanFalse]
  have hMap : lp.body.map (bceTransformStmt lp) = lp.body := by
    have hGen : ∀ ss : List Stmt, ss.map (bceTransformStmt lp) = ss := by
      intro ss
      induction ss with
      | nil => rfl
      | cons s rest ih => simp [hStmtId, ih]
    exact hGen lp.body
  unfold bceTransformLoop
  rw [hMap]

/-- Inductive loop bisimulation for monotone loops:
    every iteration preserves `lp.initVal ≤ st.regs lp.iv` and executes identically. -/
theorem execLoopAux_bce_equiv_monotone
    (fuel : Nat) (lp : MonotoneLoop) (st : State)
    (hStep : (0 : Int) ≤ lp.step)
    (hIvPres : bodyPreservesIv lp.iv lp.body = true)
    (hInitLe : lp.initVal ≤ st.regs lp.iv) :
    execLoopAux fuel (bceTransformLoop lp) st = execLoopAux fuel lp st := by
  induction fuel generalizing st with
  | zero =>
      rfl
  | succ fuel' ih =>
      unfold execLoopAux
      have hIvField : (bceTransformLoop lp).iv = lp.iv := rfl
      have hBoundField : (bceTransformLoop lp).bound = lp.bound := rfl
      have hStepField : (bceTransformLoop lp).step = lp.step := rfl
      have hBodyField : (bceTransformLoop lp).body = lp.body.map (bceTransformStmt lp) := rfl
      rw [hIvField, hBoundField, hStepField, hBodyField]
      cases hCond : evalBound (st.regs lp.iv) lp.bound st with
      | false =>
          rfl
      | true =>
          simp only [↓reduceIte]
          rw [execStmts_bce_equiv lp st hInitLe hCond]
          cases hBody : execStmts lp.body st with
          | trap k => rfl
          | outOfFuel => rfl
          | ok st1 =>
              have hIvEq : st1.regs lp.iv = st.regs lp.iv :=
                execStmts_preserves_reg hIvPres hBody
              have hNextLe : lp.initVal ≤ (setReg st1 lp.iv (st1.regs lp.iv + lp.step)).regs lp.iv := by
                rw [setReg_regs_eq, hIvEq]
                omega
              exact ih (setReg st1 lp.iv (st1.regs lp.iv + lp.step)) hNextLe

/-- Main Soundness Theorem:
    For ALL fuel bounds, ALL monotone induction loops `lp`, and ALL initial states `st0`,
    running `bceTransformLoop lp` produces the EXACT same outcome as running `lp`. -/
theorem execLoop_bce_sound (fuel : Nat) (lp : MonotoneLoop) (st0 : State) :
    execLoop fuel (bceTransformLoop lp) st0 = execLoop fuel lp st0 := by
  unfold execLoop
  by_cases hMono : (0 : Int) ≤ lp.step ∧ bodyPreservesIv lp.iv lp.body = true
  · rcases hMono with ⟨hStep, hIvPres⟩
    have hInit : lp.initVal ≤ (setReg st0 lp.iv lp.initVal).regs lp.iv := by
      rw [setReg_regs_eq]
      exact Int.le_refl lp.initVal
    exact execLoopAux_bce_equiv_monotone fuel lp (setReg st0 lp.iv lp.initVal) hStep hIvPres hInit
  · have hNotMono : !(decide ((0 : Int) ≤ lp.step) && bodyPreservesIv lp.iv lp.body) := by
      cases h1 : decide ((0 : Int) ≤ lp.step) <;> cases h2 : bodyPreservesIv lp.iv lp.body
      · rfl
      · rfl
      · rfl
      · exfalso
        exact hMono ⟨of_decide_eq_true h1, h2⟩
    rw [bceTransformLoop_id_of_not_monotone lp hNotMono]

/-- Corollary 1: BCE NEVER drops a reachable `#outOfBounds` trap. -/
theorem execLoop_bce_never_drops_outOfBounds (fuel : Nat) (lp : MonotoneLoop) (st0 : State)
    (hTrap : execLoop fuel lp st0 = .trap .outOfBounds) :
    execLoop fuel (bceTransformLoop lp) st0 = .trap .outOfBounds := by
  rw [execLoop_bce_sound]
  exact hTrap

/-- Corollary 2: BCE NEVER introduces a spurious `#outOfBounds` trap. -/
theorem execLoop_bce_no_new_trap (fuel : Nat) (lp : MonotoneLoop) (st0 st' : State)
    (hOk : execLoop fuel lp st0 = .ok st') :
    execLoop fuel (bceTransformLoop lp) st0 = .ok st' := by
  rw [execLoop_bce_sound]
  exact hOk

/-- Corollary 3: BCE preserves fuel exhaustion / divergence across all fuel bounds. -/
theorem execLoop_bce_preserves_outOfFuel (fuel : Nat) (lp : MonotoneLoop) (st0 : State)
    (hDiv : execLoop fuel lp st0 = .outOfFuel) :
    execLoop fuel (bceTransformLoop lp) st0 = .outOfFuel := by
  rw [execLoop_bce_sound]
  exact hDiv

/-! ## Section 7: Specialized Pattern Theorems (Min-Length Pairwise & 3-Point Stencil) -/

/-- Pattern 1: Pairwise min-length loop
    `initial i = 0; while i < min(a.len, b.len); i' = i + 1`
    accessing `a[i]` and `b[i]` (e.g. `t1 := a[i]; t2 := b[i]; ...`).
    Proves both that `canElideAccess` fires on `a[i]` and `b[i]` AND that
    removing all checks preserves exact semantics across all fuels and states. -/
theorem min_len_pairwise_loop_bce_complete
    (iv t1 t2 acc : Reg) (a b : ArrId)
    (hNe1 : t1 ≠ iv) (hNe2 : t2 ≠ iv) (hNeAcc : acc ≠ iv) :
    let lp : MonotoneLoop :=
      { iv := iv
        initVal := 0
        bound := .ltMinArrLen a b
        step := 1
        body := [
          .arrLoad t1 a (.ivOffset iv 0) true,
          .arrLoad t2 b (.ivOffset iv 0) true,
          .assign t1 (.mul t1 t2),
          .assign acc (.add acc t1)
        ] }
    allChecksElided (bceTransformLoop lp) = true ∧
    ∀ fuel st0, execLoop fuel (bceTransformLoop lp) st0 = execLoop fuel lp st0 := by
  intro lp
  have hBodyIv : bodyPreservesIv iv lp.body = true := by
    simp [lp, bodyPreservesIv, stmtWritesReg, beq_false_of_ne hNe1,
      beq_false_of_ne hNe2, beq_false_of_ne hNeAcc]
  have hBodyLenA : bodyPreservesArrLen a lp.body = true := by
    simp [lp, bodyPreservesArrLen, stmtMutatesArrLen]
  have hBodyLenB : bodyPreservesArrLen b lp.body = true := by
    simp [lp, bodyPreservesArrLen, stmtMutatesArrLen]
  have hCanA : canElideAccess lp a (.ivOffset iv 0) = true := by
    simp [canElideAccess, lp, hBodyIv, hBodyLenA, idxProvedInBounds]
  have hCanB : canElideAccess lp b (.ivOffset iv 0) = true := by
    simp [canElideAccess, lp, hBodyIv, hBodyLenB, idxProvedInBounds]
  refine ⟨?_, fun fuel st0 => execLoop_bce_sound fuel lp st0⟩
  simp [allChecksElided, bceTransformLoop, bceTransformStmt, stmtIsUnchecked, lp, hCanA, hCanB]

/-- Pattern 2: 3-point stencil loop
    `initial i = 1; while i < a.len - 1; i' = i + 1`
    accessing `a[i - 1]`, `a[i]`, and `a[i + 1]`.
    Proves that all three bounds checks are elided and the unchecked loop is
    semantically identical to the checked loop for all array lengths (0, 1, 2, ≥ 3). -/
theorem stencil3_loop_bce_complete
    (iv tPrev tCurr tNext acc : Reg) (a : ArrId)
    (hNeP : tPrev ≠ iv) (hNeC : tCurr ≠ iv) (hNeN : tNext ≠ iv) (hNeAcc : acc ≠ iv) :
    let lp : MonotoneLoop :=
      { iv := iv
        initVal := 1
        bound := .ltArrLenSub a 1
        step := 1
        body := [
          .arrLoad tPrev a (.ivOffset iv (-1)) true,
          .arrLoad tCurr a (.ivOffset iv 0) true,
          .arrLoad tNext a (.ivOffset iv 1) true,
          .assign tPrev (.add tPrev tCurr),
          .assign tPrev (.add tPrev tNext),
          .assign acc (.add acc tPrev)
        ] }
    allChecksElided (bceTransformLoop lp) = true ∧
    ∀ fuel st0, execLoop fuel (bceTransformLoop lp) st0 = execLoop fuel lp st0 := by
  intro lp
  have hBodyIv : bodyPreservesIv iv lp.body = true := by
    simp [lp, bodyPreservesIv, stmtWritesReg, beq_false_of_ne hNeP,
      beq_false_of_ne hNeC, beq_false_of_ne hNeN, beq_false_of_ne hNeAcc]
  have hBodyLenA : bodyPreservesArrLen a lp.body = true := by
    simp [lp, bodyPreservesArrLen, stmtMutatesArrLen]
  have hCanPrev : canElideAccess lp a (.ivOffset iv (-1)) = true := by
    simp [canElideAccess, lp, hBodyIv, hBodyLenA, idxProvedInBounds]
  have hCanCurr : canElideAccess lp a (.ivOffset iv 0) = true := by
    simp [canElideAccess, lp, hBodyIv, hBodyLenA, idxProvedInBounds]
  have hCanNext : canElideAccess lp a (.ivOffset iv 1) = true := by
    simp [canElideAccess, lp, hBodyIv, hBodyLenA, idxProvedInBounds]
  refine ⟨?_, fun fuel st0 => execLoop_bce_sound fuel lp st0⟩
  simp [allChecksElided, bceTransformLoop, bceTransformStmt, stmtIsUnchecked, lp,
    hCanPrev, hCanCurr, hCanNext]

/-! ## Section 8: Concrete Executable Positive Witnesses & Negative Controls (`decide`) -/

def obsReg (r : Reg) (o : Outcome) : Option Int :=
  match o with
  | .ok st => some (st.regs r)
  | .trap _ => none
  | .outOfFuel => none

def obsArr (a : ArrId) (o : Outcome) : Option (List Int) :=
  match o with
  | .ok st => some (st.arrs a)
  | .trap _ => none
  | .outOfFuel => none

def obsTrap (o : Outcome) : Option TrapKind :=
  match o with
  | .trap k => some k
  | _ => none

def mkState (rf : Reg → Int) (af : ArrId → List Int) : State :=
  { regs := rf, arrs := af }

/-- Witness 1: Pairwise dot product `initial i = 0; while i < min(a.len, b.len); i' = i + 1`
    on unequal-length arrays (`len a = 5`, `len b = 3`).
    All checks elided; exact result `2*10 + 3*20 + 5*30 = 230`, `i = 3`, zero traps. -/
theorem witness1_min_len_dot_product_unequal_lengths :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 0, bound := .ltMinArrLen 0 1, step := 1
        body := [
          .arrLoad 1 0 (.ivOffset 0 0) true,
          .arrLoad 2 1 (.ivOffset 0 0) true,
          .assign 1 (.mul 1 2),
          .assign 3 (.add 3 1)
        ] }
    let st0 := mkState (fun _ => 0)
      (fun a => if a == 0 then [2, 3, 5, 7, 11] else if a == 1 then [10, 20, 30] else [])
    allChecksElided (bceTransformLoop lp) = true ∧
    obsReg 3 (execLoop 10 lp st0) = some 230 ∧
    obsReg 3 (execLoop 10 (bceTransformLoop lp) st0) = some 230 ∧
    obsReg 0 (execLoop 10 (bceTransformLoop lp) st0) = some 3 ∧
    obsTrap (execLoop 10 lp st0) = none := by decide

/-- Witness 2: Pairwise min-length loop with an empty array (`a = []`, `b = [1, 2, 3]`)
    executes 0 trips cleanly with zero `#outOfBounds`. -/
theorem witness2_min_len_empty_array_zero_trip :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 0, bound := .ltMinArrLen 0 1, step := 1
        body := [
          .arrLoad 1 0 (.ivOffset 0 0) true,
          .arrLoad 2 1 (.ivOffset 0 0) true,
          .assign 3 (.add 3 1)
        ] }
    let st0 := mkState (fun _ => 0)
      (fun a => if a == 1 then [1, 2, 3] else [])
    allChecksElided (bceTransformLoop lp) = true ∧
    obsReg 3 (execLoop 10 lp st0) = some 0 ∧
    obsReg 3 (execLoop 10 (bceTransformLoop lp) st0) = some 0 ∧
    obsReg 0 (execLoop 10 (bceTransformLoop lp) st0) = some 0 := by decide

/-- Witness 3: 3-point stencil `initial i = 1; while i < a.len - 1; i' = i + 1`
    reading `a[i - 1]`, `a[i]`, `a[i + 1]` on `[1, 4, 9, 16, 25]`.
    All 3 checks elided; exact sum `(1+4+9) + (4+9+16) + (9+16+25) = 93`. -/
theorem witness3_stencil3_interior_sum :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 1, bound := .ltArrLenSub 0 1, step := 1
        body := [
          .arrLoad 1 0 (.ivOffset 0 (-1)) true,
          .arrLoad 2 0 (.ivOffset 0 0) true,
          .arrLoad 3 0 (.ivOffset 0 1) true,
          .assign 1 (.add 1 2),
          .assign 1 (.add 1 3),
          .assign 4 (.add 4 1)
        ] }
    let st0 := mkState (fun _ => 0)
      (fun a => if a == 0 then [1, 4, 9, 16, 25] else [])
    allChecksElided (bceTransformLoop lp) = true ∧
    obsReg 4 (execLoop 10 lp st0) = some 93 ∧
    obsReg 4 (execLoop 10 (bceTransformLoop lp) st0) = some 93 ∧
    obsReg 0 (execLoop 10 (bceTransformLoop lp) st0) = some 4 := by decide

/-- Witness 4: 3-point stencil on short edge-case arrays (length 0, 1, and 2)
    executes 0 trips cleanly without trapping. -/
theorem witness4_stencil3_short_arrays_zero_trip :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 1, bound := .ltArrLenSub 0 1, step := 1
        body := [
          .arrLoad 1 0 (.ivOffset 0 (-1)) true,
          .arrLoad 2 0 (.ivOffset 0 0) true,
          .arrLoad 3 0 (.ivOffset 0 1) true,
          .assign 4 (.add 4 1)
        ] }
    let stEmpty := mkState (fun _ => 0) (fun _ => [])
    let stOne   := mkState (fun _ => 0) (fun a => if a == 0 then [42] else [])
    let stTwo   := mkState (fun _ => 0) (fun a => if a == 0 then [42, 99] else [])
    allChecksElided (bceTransformLoop lp) = true ∧
    obsReg 4 (execLoop 10 (bceTransformLoop lp) stEmpty) = some 0 ∧
    obsReg 4 (execLoop 10 (bceTransformLoop lp) stOne) = some 0 ∧
    obsReg 4 (execLoop 10 (bceTransformLoop lp) stTwo) = some 0 ∧
    obsTrap (execLoop 10 lp stEmpty) = none ∧
    obsTrap (execLoop 10 lp stOne) = none ∧
    obsTrap (execLoop 10 lp stTwo) = none := by decide

/-- Witness 5: In-place element store `a[i] := a[i] + b[i]` preserves array length,
    so all 3 checks (two loads + one store) are elided and produce exact mutated `a`. -/
theorem witness5_min_len_in_place_store_preserves_len :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 0, bound := .ltMinArrLen 0 1, step := 1
        body := [
          .arrLoad 1 0 (.ivOffset 0 0) true,
          .arrLoad 2 1 (.ivOffset 0 0) true,
          .assign 1 (.add 1 2),
          .arrStore 0 (.ivOffset 0 0) 1 true
        ] }
    let st0 := mkState (fun _ => 0)
      (fun a => if a == 0 then [2, 3, 5, 7] else if a == 1 then [10, 20, 30] else [])
    allChecksElided (bceTransformLoop lp) = true ∧
    obsArr 0 (execLoop 10 lp st0) = some [12, 23, 35, 7] ∧
    obsArr 0 (execLoop 10 (bceTransformLoop lp) st0) = some [12, 23, 35, 7] := by decide

/-- CE1: Negative initial value (`initVal = -1`) breaks `0 <= i`; blind elision drops
    reachable `#outOfBounds` on `a[-1]`, while `canElideAccess` rejects elision. -/
theorem ce1_negative_init_drops_oob :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := -1, bound := .ltMinArrLen 0 1, step := 1
        body := [.arrLoad 1 0 (.ivOffset 0 0) true] }
    let st0 := mkState (fun _ => 0) (fun _ => [10, 20, 30])
    canElideAccess lp 0 (.ivOffset 0 0) = false ∧
    obsTrap (execLoop 10 lp st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (bceTransformLoop lp) st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (forceUncheckLoop lp) st0) = none := by decide

/-- CE2: 3-point stencil starting at `initVal = 0` instead of `1` accesses `a[-1]`;
    blind elision drops reachable `#outOfBounds`, while `canElideAccess` rejects `a[i - 1]`. -/
theorem ce2_stencil_init_zero_drops_oob :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 0, bound := .ltArrLenSub 0 1, step := 1
        body := [.arrLoad 1 0 (.ivOffset 0 (-1)) true] }
    let st0 := mkState (fun _ => 0) (fun _ => [10, 20, 30])
    canElideAccess lp 0 (.ivOffset 0 (-1)) = false ∧
    obsTrap (execLoop 10 lp st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (bceTransformLoop lp) st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (forceUncheckLoop lp) st0) = none := by decide

/-- CE3: 3-point stencil using `i < a.len` instead of `i < a.len - 1` accesses `a[a.len]`
    on the final iteration; blind elision drops reachable `#outOfBounds`, while
    `canElideAccess` rejects `a[i + 1]`. -/
theorem ce3_stencil_missing_minus_one_bound_drops_oob :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 1, bound := .ltArrLen 0, step := 1
        body := [.arrLoad 1 0 (.ivOffset 0 1) true] }
    let st0 := mkState (fun _ => 0) (fun _ => [10, 20, 30])
    canElideAccess lp 0 (.ivOffset 0 1) = false ∧
    obsTrap (execLoop 10 lp st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (bceTransformLoop lp) st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (forceUncheckLoop lp) st0) = none := by decide

/-- CE4: Negative step (`step = -2`) breaks monotonicity (`i = 1`, then `i = -1`);
    blind elision drops reachable `#outOfBounds`, while `canElideAccess` rejects elision. -/
theorem ce4_negative_step_breaks_monotonicity_drops_oob :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 1, bound := .ltArrLenSub 0 1, step := -2
        body := [.arrLoad 1 0 (.ivOffset 0 0) true] }
    let st0 := mkState (fun _ => 0) (fun _ => [10, 20, 30, 40])
    canElideAccess lp 0 (.ivOffset 0 0) = false ∧
    obsTrap (execLoop 5 lp st0) = some .outOfBounds ∧
    obsTrap (execLoop 5 (bceTransformLoop lp) st0) = some .outOfBounds ∧
    obsTrap (execLoop 5 (forceUncheckLoop lp) st0) = none := by decide

/-- CE5: Body overwriting the induction variable (`i := 99`) breaks monotonicity;
    blind elision drops reachable `#outOfBounds`, while `canElideAccess` rejects elision. -/
theorem ce5_body_overwrites_iv_drops_oob :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 0, bound := .ltMinArrLen 0 1, step := 1
        body := [
          .assign 0 (.const 99),
          .arrLoad 1 0 (.ivOffset 0 0) true
        ] }
    let st0 := mkState (fun _ => 0) (fun _ => [10, 20, 30])
    canElideAccess lp 0 (.ivOffset 0 0) = false ∧
    obsTrap (execLoop 10 lp st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (bceTransformLoop lp) st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (forceUncheckLoop lp) st0) = none := by decide

/-- CE6: Body truncating array `a` (`arrTrunc 0 0`) breaks length invariance;
    blind elision drops reachable `#outOfBounds`, while `canElideAccess` rejects elision. -/
theorem ce6_body_truncates_array_drops_oob :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 0, bound := .ltMinArrLen 0 1, step := 1
        body := [
          .arrTrunc 0 0,
          .arrLoad 1 0 (.ivOffset 0 0) true
        ] }
    let st0 := mkState (fun _ => 0) (fun _ => [10, 20, 30])
    canElideAccess lp 0 (.ivOffset 0 0) = false ∧
    obsTrap (execLoop 10 lp st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (bceTransformLoop lp) st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (forceUncheckLoop lp) st0) = none := by decide

/-- CE7: Accessing an unguarded third array `c[i]` (`arrId = 2`, len 1) under
    `while i < min(a.len, b.len)` (`len = 3`); blind elision drops reachable `#outOfBounds`,
    while `canElideAccess` rejects elision for `c`. -/
theorem ce7_wrong_array_in_min_bound_drops_oob :
    let lp : MonotoneLoop :=
      { iv := 0, initVal := 0, bound := .ltMinArrLen 0 1, step := 1
        body := [.arrLoad 1 2 (.ivOffset 0 0) true] }
    let st0 := mkState (fun _ => 0)
      (fun a => if a == 2 then [99] else [10, 20, 30])
    canElideAccess lp 2 (.ivOffset 0 0) = false ∧
    obsTrap (execLoop 10 lp st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (bceTransformLoop lp) st0) = some .outOfBounds ∧
    obsTrap (execLoop 10 (forceUncheckLoop lp) st0) = none := by decide

end ZedVerify.OptLoopBceMonotoneInductionSound
