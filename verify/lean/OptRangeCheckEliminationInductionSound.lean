/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptRangeCheckEliminationInductionSound.lean

  Monotonic Induction-Variable Range-Check Elimination (RCE) Soundness:
  Formalizes monotonic induction-variable bounds propagation (`0 <= i < n <= arr.len`)
  and proves that eliminating per-iteration `#outOfBounds` checks inside a counted
  loop body is semantically sound and never introduces an out-of-bounds read:
    1. Array heap model with `#outOfBounds` trap semantics, dynamic check accounting
       (`oobChecks`), and out-of-bounds read instrumentation (`oobReads`).
    2. Monotonic induction-variable model (`IvSpec`: `0 <= init`, `0 < step`) with
       strict monotonicity and loop-invariant lower-bound propagation.
    3. Affine/offset index expressions (`iv`, `iv + c`, `iv - c`, `s * iv + c`, `const`)
       and sound interval bounds propagation (`propagateIdxBounds`, `checkIdxSafe`).
    4. Fail-closed static RCE verifier (`rceGate`) checking non-negative start,
       strictly positive step, loop-body length invariance (allowing in-place writes
       while rejecting resizing), and proved in-bounds indices for target reads.
    5. Whole-loop simulation (`rce_loop_sound`), trap-freedom with zero dynamic
       checks (`rce_pure_target_loop_trap_free`), and canonical `0 <= i < n <= arr.len`
       corollary (`rce_canonical_0_to_n_sound`).
    6. Positive witnesses and 5 executable negative-control counterexamples proving
       every precondition is necessary.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptRangeCheckEliminationInductionSound.lean
-/

namespace ZedVerify.OptRangeCheckEliminationInductionSound

/-! ## Section 1: Array Memory Model, Machine State & `#outOfBounds` Outcomes -/

abbrev ArrId := Nat
abbrev Reg := Nat

structure ArrayVal where
  elems : List Int
  deriving DecidableEq, Repr

def ArrayVal.len (a : ArrayVal) : Nat := a.elems.length
def ArrayVal.getD (a : ArrayVal) (idx : Nat) : Int :=
  match a.elems[idx]? with | some v => v | none => -1
def ArrayVal.setElem (a : ArrayVal) (idx : Nat) (v : Int) : ArrayVal := ⟨a.elems.set idx v⟩

theorem ArrayVal.setElem_len (a : ArrayVal) (idx : Nat) (v : Int) :
    (a.setElem idx v).len = a.len := by
  simp [ArrayVal.setElem, ArrayVal.len]

abbrev RegFile := Reg → Int
abbrev ArrStore := ArrId → ArrayVal

def setReg (regs : RegFile) (r : Reg) (v : Int) : RegFile :=
  fun x => if x == r then v else regs x
def setArr (arrs : ArrStore) (id : ArrId) (a : ArrayVal) : ArrStore :=
  fun x => if x == id then a else arrs x

inductive ExecOutcome (α : Type) where
  | ok (val : α)
  | outOfBounds
  deriving DecidableEq, Repr

structure MachState where
  regs : RegFile
  arrs : ArrStore
  oobChecks : Nat
  oobReads : Nat

/-- Observable state equivalence ignores instrumentation counters (`oobChecks`, `oobReads`). -/
def StateEquiv (s1 s2 : MachState) : Prop := s1.regs = s2.regs ∧ s1.arrs = s2.arrs
theorem StateEquiv.refl (s : MachState) : StateEquiv s s := ⟨rfl, rfl⟩

/-- Outcome soundness: identical observable outcome, zero OOB reads, and non-increasing checks. -/
def OutcomeSound : ExecOutcome MachState → ExecOutcome MachState → Prop
  | .outOfBounds, .outOfBounds => True
  | .ok stC, .ok stU => StateEquiv stC stU ∧ stU.oobReads = 0 ∧ stU.oobChecks ≤ stC.oobChecks
  | _, _ => False

/-! ## Section 2: Monotonic Induction Variable & Affine Index Bounds Propagation -/

structure IvSpec where
  init : Int
  limit : Int
  step : Int
  deriving DecidableEq, Repr

def IvSpec.valAt (iv : IvSpec) (k : Nat) : Int := iv.init + (k : Int) * iv.step

theorem IvSpec.valAt_zero (iv : IvSpec) : iv.valAt 0 = iv.init := by simp [IvSpec.valAt]

theorem IvSpec.valAt_succ (iv : IvSpec) (k : Nat) :
    iv.valAt (k + 1) = iv.valAt k + iv.step := by
  simp only [IvSpec.valAt, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  omega

theorem IvSpec.strict_mono {iv : IvSpec} (hstep : 0 < iv.step) {k1 k2 : Nat} (hlt : k1 < k2) :
    iv.valAt k1 < iv.valAt k2 := by
  unfold IvSpec.valAt
  have hdiff : (k1 : Int) < (k2 : Int) := by omega
  have hmul : (k1 : Int) * iv.step < (k2 : Int) * iv.step :=
    Int.mul_lt_mul_of_pos_right hdiff hstep
  omega

theorem IvSpec.nonneg {iv : IvSpec} (hinit : 0 ≤ iv.init) (hstep : 0 < iv.step) (k : Nat) :
    0 ≤ iv.valAt k := by
  unfold IvSpec.valAt
  have hk : (0 : Int) ≤ (k : Int) := by omega
  have hmul : 0 ≤ (k : Int) * iv.step := Int.mul_nonneg hk (by omega)
  omega

theorem IvSpec.in_bounds_of_lt_limit {iv : IvSpec} {arrLen : Nat} {k : Nat}
    (hinit : 0 ≤ iv.init) (hstep : 0 < iv.step)
    (hlt : iv.valAt k < iv.limit) (hlen : iv.limit ≤ (arrLen : Int)) :
    0 ≤ iv.valAt k ∧ (iv.valAt k).toNat < arrLen := by
  have hnn := IvSpec.nonneg hinit hstep k
  exact ⟨hnn, by omega⟩

theorem iv_step_preserves_lower {lo i step : Int} (hlo : lo ≤ i) (hstep : 0 < step) :
    lo ≤ i + step := by omega

inductive IdxExpr where
  | iv
  | ivAdd (offset : Int)
  | ivSub (offset : Int)
  | affine (scale : Int) (offset : Int)
  | const (c : Int)
  deriving DecidableEq, Repr

def evalIdx (i : Int) : IdxExpr → Int
  | .iv => i
  | .ivAdd c => i + c
  | .ivSub c => i - c
  | .affine s c => s * i + c
  | .const c => c

/-- Monotonic interval propagation for `idx` given `lo ≤ i ≤ hi` (fail-closed on `s < 0`). -/
def propagateIdxBounds (lo hi : Int) : IdxExpr → Option (Int × Int)
  | .iv => some (lo, hi)
  | .ivAdd c => some (lo + c, hi + c)
  | .ivSub c => some (lo - c, hi - c)
  | .affine s c => if 0 ≤ s then some (s * lo + c, s * hi + c) else none
  | .const c => some (c, c)

theorem propagateIdxBounds_sound {lo hi i eLo eHi : Int} {e : IdxExpr}
    (hlo : lo ≤ i) (hhi : i ≤ hi) (hprop : propagateIdxBounds lo hi e = some (eLo, eHi)) :
    eLo ≤ evalIdx i e ∧ evalIdx i e ≤ eHi := by
  cases e with
  | iv => simp [propagateIdxBounds] at hprop; rcases hprop with ⟨rfl, rfl⟩; exact ⟨hlo, hhi⟩
  | ivAdd c => simp [propagateIdxBounds] at hprop; rcases hprop with ⟨rfl, rfl⟩; simp [evalIdx]; omega
  | ivSub c => simp [propagateIdxBounds] at hprop; rcases hprop with ⟨rfl, rfl⟩; simp [evalIdx]; omega
  | affine s c =>
      simp only [propagateIdxBounds] at hprop
      split at hprop
      · rename_i hs
        simp at hprop; rcases hprop with ⟨rfl, rfl⟩
        have h1 : s * lo ≤ s * i := Int.mul_le_mul_of_nonneg_left hlo hs
        have h2 : s * i ≤ s * hi := Int.mul_le_mul_of_nonneg_left hhi hs
        simp only [evalIdx]; omega
      · cases hprop
  | const c => simp [propagateIdxBounds] at hprop; rcases hprop with ⟨rfl, rfl⟩; simp [evalIdx]

/-- Executable check that `idx` is in `[0, arrLen)` for every `i` with `init ≤ i < limit`. -/
def checkIdxSafe (init limit : Int) (arrLen : Nat) (idx : IdxExpr) : Bool :=
  if limit ≤ init then true
  else match propagateIdxBounds init (limit - 1) idx with
    | none => false
    | some (eLo, eHi) => decide (0 ≤ eLo) && decide (eHi < (arrLen : Int))

theorem checkIdxSafe_sound {init limit i : Int} {arrLen : Nat} {idx : IdxExpr}
    (hsafe : checkIdxSafe init limit arrLen idx = true) (hlo : init ≤ i) (hlt : i < limit) :
    0 ≤ evalIdx i idx ∧ (evalIdx i idx).toNat < arrLen := by
  unfold checkIdxSafe at hsafe
  have hnotle : ¬ (limit ≤ init) := by omega
  simp only [hnotle, ↓reduceIte] at hsafe
  cases hprop : propagateIdxBounds init (limit - 1) idx with
  | none => simp [hprop] at hsafe
  | some p =>
      rcases p with ⟨eLo, eHi⟩
      simp only [hprop, Bool.and_eq_true, decide_eq_true_eq] at hsafe
      have hb := propagateIdxBounds_sound hlo (by omega : i ≤ limit - 1) hprop
      exact ⟨by omega, by omega⟩

/-! ## Section 3: Loop Body IR & Checked vs. Unchecked Execution Semantics -/

inductive Stmt where
  | arrReadChecked (dst : Reg) (arr : ArrId) (idx : IdxExpr)
  | arrReadUnchecked (dst : Reg) (arr : ArrId) (idx : IdxExpr)
  | arrWriteChecked (arr : ArrId) (idx : IdxExpr) (src : Reg)
  | arrResize (arr : ArrId) (newLen : Nat) (fill : Int)
  | aluAdd (dst lhs rhs : Reg)
  | aluSub (dst lhs rhs : Reg)
  | aluMul (dst lhs rhs : Reg)
  | aluConst (dst : Reg) (val : Int)
  deriving DecidableEq, Repr

def inBoundsBool (v : Int) (len : Nat) : Bool := decide (0 ≤ v) && decide (v.toNat < len)

theorem inBoundsBool_eq_true_iff (v : Int) (len : Nat) :
    inBoundsBool v len = true ↔ (0 ≤ v ∧ v.toNat < len) := by simp [inBoundsBool]

def execStmt (i : Int) (s : Stmt) (st : MachState) : ExecOutcome MachState :=
  match s with
  | .arrReadChecked dst arr idx =>
      let idxVal := evalIdx i idx; let a := st.arrs arr
      let st1 := { st with oobChecks := st.oobChecks + 1 }
      if inBoundsBool idxVal a.len then .ok { st1 with regs := setReg st1.regs dst (a.getD idxVal.toNat) }
      else .outOfBounds
  | .arrReadUnchecked dst arr idx =>
      let idxVal := evalIdx i idx; let a := st.arrs arr
      if inBoundsBool idxVal a.len then .ok { st with regs := setReg st.regs dst (a.getD idxVal.toNat) }
      else .ok { st with regs := setReg st.regs dst (-1), oobReads := st.oobReads + 1 }
  | .arrWriteChecked arr idx src =>
      let idxVal := evalIdx i idx; let a := st.arrs arr
      let st1 := { st with oobChecks := st.oobChecks + 1 }
      if inBoundsBool idxVal a.len then
        .ok { st1 with arrs := setArr st1.arrs arr (a.setElem idxVal.toNat (st1.regs src)) }
      else .outOfBounds
  | .arrResize arr newLen fill =>
      .ok { st with arrs := setArr st.arrs arr ⟨List.replicate newLen fill⟩ }
  | .aluAdd dst lhs rhs => .ok { st with regs := setReg st.regs dst (st.regs lhs + st.regs rhs) }
  | .aluSub dst lhs rhs => .ok { st with regs := setReg st.regs dst (st.regs lhs - st.regs rhs) }
  | .aluMul dst lhs rhs => .ok { st with regs := setReg st.regs dst (st.regs lhs * st.regs rhs) }
  | .aluConst dst val => .ok { st with regs := setReg st.regs dst val }

def execBody (i : Int) : List Stmt → MachState → ExecOutcome MachState
  | [], st => .ok st
  | s :: rest, st =>
      match execStmt i s st with
      | .ok st' => execBody i rest st'
      | .outOfBounds => .outOfBounds

def execLoop (fuel : Nat) (i limit step : Int) (body : List Stmt) (st : MachState) :
    ExecOutcome MachState :=
  match fuel with
  | 0 => .ok st
  | fuel' + 1 =>
      if i < limit then
        match execBody i body st with
        | .ok st' => execLoop fuel' (i + step) limit step body st'
        | .outOfBounds => .outOfBounds
      else .ok st

/-! ## Section 4: Fail-Closed RCE Gate & Check-Elimination Pass -/

/-- A statement preserves the length of `target` unless it resizes `target`. -/
def preservesArrLenStmt (target : ArrId) : Stmt → Bool
  | .arrResize arr _ _ => !(arr == target)
  | _ => true

def preservesArrLenBody (target : ArrId) : List Stmt → Bool
  | [] => true
  | s :: rest => preservesArrLenStmt target s && preservesArrLenBody target rest

def allTargetReadsSafe (iv : IvSpec) (target : ArrId) (arrLen : Nat) : List Stmt → Bool
  | [] => true
  | .arrReadChecked _ arr idx :: rest =>
      (if arr == target then checkIdxSafe iv.init iv.limit arrLen idx else true) &&
      allTargetReadsSafe iv target arrLen rest
  | _ :: rest => allTargetReadsSafe iv target arrLen rest

def isNotUncheckedRead : Stmt → Prop
  | .arrReadUnchecked _ _ _ => False
  | _ => True

def noUncheckedReads : List Stmt → Bool
  | [] => true
  | .arrReadUnchecked _ _ _ :: _ => false
  | _ :: rest => noUncheckedReads rest

def isPureTargetReadStmt (target : ArrId) : Stmt → Bool
  | .arrReadChecked _ arr _ => arr == target
  | .aluAdd _ _ _ | .aluSub _ _ _ | .aluMul _ _ _ | .aluConst _ _ => true
  | _ => false

def isPureTargetReadBody (target : ArrId) : List Stmt → Bool
  | [] => true
  | s :: rest => isPureTargetReadStmt target s && isPureTargetReadBody target rest

/-- Fail-closed static gate for induction-variable range-check elimination on `target`. -/
def rceGate (iv : IvSpec) (target : ArrId) (arrLen : Nat) (body : List Stmt) : Bool :=
  decide (0 ≤ iv.init) && decide (0 < iv.step) &&
  preservesArrLenBody target body && allTargetReadsSafe iv target arrLen body &&
  noUncheckedReads body

def elimStmt (iv : IvSpec) (target : ArrId) (arrLen : Nat) : Stmt → Stmt
  | .arrReadChecked dst arr idx =>
      if arr == target && checkIdxSafe iv.init iv.limit arrLen idx then
        .arrReadUnchecked dst arr idx
      else .arrReadChecked dst arr idx
  | s => s

def elimBody (iv : IvSpec) (target : ArrId) (arrLen : Nat) (body : List Stmt) : List Stmt :=
  if rceGate iv target arrLen body then body.map (elimStmt iv target arrLen) else body

theorem rce_fail_closed_identity (iv : IvSpec) (target : ArrId) (arrLen : Nat) (body : List Stmt)
    (hrej : rceGate iv target arrLen body = false) :
    elimBody iv target arrLen body = body := by simp [elimBody, hrej]

/-- Unchecked forced elimination (bypassing `rceGate`), used in negative controls. -/
def forceElimTarget (target : ArrId) : List Stmt → List Stmt :=
  List.map fun
    | .arrReadChecked dst arr idx =>
        if arr == target then .arrReadUnchecked dst arr idx else .arrReadChecked dst arr idx
    | s => s

/-! ## Section 5: Soundness, Length Invariance & Zero-OOB-Read Proofs -/

theorem preservesArrLenStmt_sound {target : ArrId} {i : Int} {s : Stmt} {st st' : MachState}
    (hpres : preservesArrLenStmt target s = true) (hexec : execStmt i s st = .ok st') :
    (st'.arrs target).len = (st.arrs target).len := by
  cases s with
  | arrReadChecked _ _ _ => simp only [execStmt] at hexec; split at hexec <;> cases hexec; rfl
  | arrReadUnchecked _ _ _ => simp only [execStmt] at hexec; split at hexec <;> cases hexec <;> rfl
  | arrWriteChecked arr idx src =>
      simp only [execStmt] at hexec
      split at hexec
      · cases hexec; simp only [setArr]
        by_cases h : target == arr
        · have heq : target = arr := beq_iff_eq.mp h
          subst heq; simp [ArrayVal.setElem_len]
        · simp [h]
      · cases hexec
  | arrResize arr newLen fill =>
      simp only [preservesArrLenStmt, Bool.not_eq_true'] at hpres
      simp only [execStmt] at hexec; cases hexec
      have hne : (target == arr) = false := by
        cases hta : (target == arr)
        · rfl
        · have heq : target = arr := beq_iff_eq.mp hta; subst heq; simp at hpres
      simp [setArr, hne]
  | aluAdd _ _ _ | aluSub _ _ _ | aluMul _ _ _ | aluConst _ _ => cases hexec; rfl

theorem rce_stmt_sound {iv : IvSpec} {target : ArrId} {arrLen : Nat} {i : Int} {s : Stmt}
    {stC stU : MachState}
    (hlo : iv.init ≤ i) (hlt : i < iv.limit) (hlen : (stC.arrs target).len = arrLen)
    (heq : StateEquiv stC stU) (hoob : stU.oobReads = 0) (hchk : stU.oobChecks ≤ stC.oobChecks)
    (hnou : isNotUncheckedRead s) :
    OutcomeSound (execStmt i s stC) (execStmt i (elimStmt iv target arrLen s) stU) := by
  rcases heq with ⟨hregs, harrs⟩
  cases s with
  | arrReadChecked dst arr idx =>
      simp only [elimStmt]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨rfl, hsafe⟩
        have hb := checkIdxSafe_sound hsafe hlo hlt
        have hlenU : (stU.arrs arr).len = arrLen := by rw [← harrs]; exact hlen
        have hibC : inBoundsBool (evalIdx i idx) (stC.arrs arr).len = true := by
          rw [inBoundsBool_eq_true_iff, hlen]; exact hb
        have hibU : inBoundsBool (evalIdx i idx) (stU.arrs arr).len = true := by
          rw [inBoundsBool_eq_true_iff, hlenU]; exact hb
        simp only [execStmt, hibC, hibU, ↓reduceIte, OutcomeSound, StateEquiv]
        exact ⟨⟨by rw [hregs, harrs], harrs⟩, hoob, by omega⟩
      · simp only [execStmt, ← harrs]
        split
        · simp only [OutcomeSound, StateEquiv, hregs, harrs, true_and]; exact ⟨hoob, by omega⟩
        · trivial
  | arrReadUnchecked _ _ _ => exact False.elim hnou
  | arrWriteChecked arr idx src =>
      simp only [elimStmt, execStmt, ← harrs, ← hregs]
      split
      · simp only [OutcomeSound, StateEquiv, true_and]; exact ⟨hoob, by omega⟩
      · trivial
  | arrResize _ _ _ =>
      simp only [elimStmt, execStmt, OutcomeSound, StateEquiv, hregs, harrs, true_and]; exact ⟨hoob, hchk⟩
  | aluAdd _ _ _ | aluSub _ _ _ | aluMul _ _ _ | aluConst _ _ =>
      simp only [elimStmt, execStmt, OutcomeSound, StateEquiv, hregs, harrs, true_and]; exact ⟨hoob, hchk⟩

theorem rce_body_sound {iv : IvSpec} {target : ArrId} {arrLen : Nat} {i : Int}
    (body : List Stmt) (stC stU : MachState)
    (hlo : iv.init ≤ i) (hlt : i < iv.limit) (hlen : (stC.arrs target).len = arrLen)
    (hpres : preservesArrLenBody target body = true) (hnou : noUncheckedReads body = true)
    (heq : StateEquiv stC stU) (hoob : stU.oobReads = 0) (hchk : stU.oobChecks ≤ stC.oobChecks) :
    OutcomeSound (execBody i body stC) (execBody i (body.map (elimStmt iv target arrLen)) stU) ∧
    (∀ stC', execBody i body stC = .ok stC' → (stC'.arrs target).len = arrLen) := by
  induction body generalizing stC stU with
  | nil =>
      simp only [List.map_nil, execBody, OutcomeSound]
      exact ⟨⟨heq, hoob, hchk⟩, fun _ h => by cases h; exact hlen⟩
  | cons s rest ih =>
      simp only [preservesArrLenBody, Bool.and_eq_true] at hpres
      have hnouS : isNotUncheckedRead s := by cases s <;> simp [noUncheckedReads, isNotUncheckedRead] at hnou ⊢
      have hnouRest : noUncheckedReads rest = true := by cases s <;> simp [noUncheckedReads] at hnou <;> exact hnou
      have hstep := rce_stmt_sound (iv := iv) (target := target) (arrLen := arrLen)
        hlo hlt hlen heq hoob hchk hnouS
      simp only [List.map_cons, execBody]
      cases hC : execStmt i s stC with
      | outOfBounds =>
          rw [hC] at hstep
          cases hU : execStmt i (elimStmt iv target arrLen s) stU with
          | outOfBounds => exact ⟨trivial, fun _ h => by cases h⟩
          | ok _ => rw [hU] at hstep; exact False.elim hstep
      | ok stC1 =>
          rw [hC] at hstep
          cases hU : execStmt i (elimStmt iv target arrLen s) stU with
          | outOfBounds => rw [hU] at hstep; exact False.elim hstep
          | ok stU1 =>
              rw [hU] at hstep; rcases hstep with ⟨heq1, hoob1, hchk1⟩
              have hlen1 : (stC1.arrs target).len = arrLen := by rw [preservesArrLenStmt_sound hpres.1 hC, hlen]
              exact ih stC1 stU1 hlen1 hpres.2 hnouRest heq1 hoob1 hchk1

theorem rce_loop_step_sound (fuel : Nat) (iv : IvSpec) (target : ArrId) (arrLen : Nat) (body : List Stmt) :
    ∀ (i : Int) (stC stU : MachState),
      iv.init ≤ i → 0 < iv.step → (stC.arrs target).len = arrLen →
      preservesArrLenBody target body = true → noUncheckedReads body = true →
      StateEquiv stC stU → stU.oobReads = 0 → stU.oobChecks ≤ stC.oobChecks →
      OutcomeSound (execLoop fuel i iv.limit iv.step body stC)
        (execLoop fuel i iv.limit iv.step (body.map (elimStmt iv target arrLen)) stU) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ heq hoob hchk; exact ⟨heq, hoob, hchk⟩
  | succ fuel' ih =>
      intro i stC stU hlo hstep hlen hpres hnou heq hoob hchk
      simp only [execLoop]
      split
      · rename_i hlt
        have hbody := rce_body_sound body stC stU hlo hlt hlen hpres hnou heq hoob hchk
        cases hC : execBody i body stC with
        | outOfBounds =>
            rw [hC] at hbody
            cases hU : execBody i (body.map (elimStmt iv target arrLen)) stU with
            | outOfBounds => trivial
            | ok _ => rw [hU] at hbody; exact False.elim hbody.1
        | ok stC1 =>
            rw [hC] at hbody
            cases hU : execBody i (body.map (elimStmt iv target arrLen)) stU with
            | outOfBounds => rw [hU] at hbody; exact False.elim hbody.1
            | ok stU1 =>
                rw [hU] at hbody; rcases hbody with ⟨⟨heq1, hoob1, hchk1⟩, hlenFn⟩
                exact ih (i + iv.step) stC1 stU1 (iv_step_preserves_lower hlo hstep) hstep
                  (hlenFn stC1 rfl) hpres hnou heq1 hoob1 hchk1
      · exact ⟨heq, hoob, hchk⟩

/-- Main Soundness Theorem: When `rceGate` accepts, eliminating `#outOfBounds` checks
    preserves exact observable semantics, never introduces an out-of-bounds read,
    and executes no more dynamic bounds checks than the baseline. -/
theorem rce_loop_sound (fuel : Nat) (iv : IvSpec) (target : ArrId) (arrLen : Nat)
    (body : List Stmt) (st : MachState)
    (hgate : rceGate iv target arrLen body = true)
    (hlen : (st.arrs target).len = arrLen) (hoob : st.oobReads = 0) :
    OutcomeSound
      (execLoop fuel iv.init iv.limit iv.step body st)
      (execLoop fuel iv.init iv.limit iv.step (elimBody iv target arrLen body) st) := by
  simp only [elimBody, hgate, ↓reduceIte]
  unfold rceGate at hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
  rcases hgate with ⟨⟨⟨⟨_, hstep⟩, hpres⟩, _⟩, hnou⟩
  exact rce_loop_step_sound fuel iv target arrLen body iv.init st st
    (Int.le_refl _) hstep hlen hpres hnou (StateEquiv.refl st) hoob (Nat.le_refl _)

/-! ## Section 6: Trap-Freedom, Zero Dynamic Checks & Canonical `0 <= i < n <= arr.len` -/

theorem rce_pure_body_trap_free {iv : IvSpec} {target : ArrId} {arrLen : Nat} {i : Int}
    (body : List Stmt) (st : MachState)
    (hlo : iv.init ≤ i) (hlt : i < iv.limit) (hlen : (st.arrs target).len = arrLen)
    (hpure : isPureTargetReadBody target body = true)
    (hsafe : allTargetReadsSafe iv target arrLen body = true)
    (hchk : st.oobChecks = 0) (hoob : st.oobReads = 0) :
    ∃ st', execBody i (body.map (elimStmt iv target arrLen)) st = .ok st' ∧
      st'.arrs = st.arrs ∧ st'.oobChecks = 0 ∧ st'.oobReads = 0 := by
  induction body generalizing st with
  | nil => exact ⟨st, rfl, rfl, hchk, hoob⟩
  | cons s rest ih =>
      simp only [isPureTargetReadBody, Bool.and_eq_true] at hpure
      rcases hpure with ⟨hpS, hpRest⟩
      cases s with
      | arrReadChecked dst arr idx =>
          simp only [isPureTargetReadStmt, beq_iff_eq] at hpS; subst hpS
          simp only [allTargetReadsSafe, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hsafe
          rcases hsafe with ⟨hidx, hsafeRest⟩
          have hib : inBoundsBool (evalIdx i idx) (st.arrs arr).len = true := by
            rw [inBoundsBool_eq_true_iff, hlen]; exact checkIdxSafe_sound hidx hlo hlt
          simp only [List.map_cons, elimStmt, beq_self_eq_true, hidx, Bool.and_self,
            ↓reduceIte, execBody, execStmt, hib]
          exact ih _ hlen hpRest hsafeRest hchk hoob
      | aluAdd _ _ _ | aluSub _ _ _ | aluMul _ _ _ | aluConst _ _ =>
          simp only [allTargetReadsSafe] at hsafe
          simp only [List.map_cons, elimStmt, execBody, execStmt]
          exact ih _ hlen hpRest hsafe hchk hoob
      | arrReadUnchecked _ _ _ | arrWriteChecked _ _ _ | arrResize _ _ _ =>
          simp [isPureTargetReadStmt] at hpS

theorem rce_pure_loop_trap_free_step (fuel : Nat) (iv : IvSpec) (target : ArrId) (arrLen : Nat)
    (body : List Stmt) :
    ∀ (i : Int) (st : MachState),
      iv.init ≤ i → 0 < iv.step → (st.arrs target).len = arrLen →
      isPureTargetReadBody target body = true → allTargetReadsSafe iv target arrLen body = true →
      st.oobChecks = 0 → st.oobReads = 0 →
      ∃ st', execLoop fuel i iv.limit iv.step (body.map (elimStmt iv target arrLen)) st = .ok st' ∧
        st'.oobChecks = 0 ∧ st'.oobReads = 0 := by
  induction fuel with
  | zero => intro _ st _ _ _ _ _ hchk hoob; exact ⟨st, rfl, hchk, hoob⟩
  | succ fuel' ih =>
      intro i st hlo hstep hlen hpure hsafe hchk hoob
      simp only [execLoop]
      split
      · rename_i hlt
        obtain ⟨st1, hbody, harrs1, hchk1, hoob1⟩ :=
          rce_pure_body_trap_free body st hlo hlt hlen hpure hsafe hchk hoob
        rw [hbody]
        exact ih (i + iv.step) st1 (iv_step_preserves_lower hlo hstep) hstep
          (by rw [harrs1]; exact hlen) hpure hsafe hchk1 hoob1
      · exact ⟨st, rfl, hchk, hoob⟩

/-- Trap-Freedom & Zero-Check Theorem: Pure target-read loops accepted by `rceGate`
    never trap with `#outOfBounds`, agree on all registers and arrays, and execute
    0 dynamic bounds checks and 0 out-of-bounds reads. -/
theorem rce_pure_target_loop_trap_free (fuel : Nat) (iv : IvSpec) (target : ArrId) (arrLen : Nat)
    (body : List Stmt) (st : MachState)
    (hgate : rceGate iv target arrLen body = true) (hpure : isPureTargetReadBody target body = true)
    (hlen : (st.arrs target).len = arrLen) (hchk : st.oobChecks = 0) (hoob : st.oobReads = 0) :
    ∃ stC stU,
      execLoop fuel iv.init iv.limit iv.step body st = .ok stC ∧
      execLoop fuel iv.init iv.limit iv.step (elimBody iv target arrLen body) st = .ok stU ∧
      StateEquiv stC stU ∧ stU.oobChecks = 0 ∧ stU.oobReads = 0 := by
  have hsound := rce_loop_sound fuel iv target arrLen body st hgate hlen hoob
  have hgateCopy := hgate
  unfold rceGate at hgateCopy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgateCopy
  rcases hgateCopy with ⟨⟨⟨⟨_, hstep⟩, _⟩, hsafe⟩, _⟩
  obtain ⟨stU, hU, hchkU, hoobU⟩ :=
    rce_pure_loop_trap_free_step fuel iv target arrLen body iv.init st
      (Int.le_refl _) hstep hlen hpure hsafe hchk hoob
  have hU' : execLoop fuel iv.init iv.limit iv.step (elimBody iv target arrLen body) st = .ok stU := by
    simpa [elimBody, hgate] using hU
  rw [hU'] at hsound
  cases hC : execLoop fuel iv.init iv.limit iv.step body st with
  | outOfBounds => rw [hC] at hsound; exact False.elim hsound
  | ok stC => rw [hC] at hsound; exact ⟨stC, stU, rfl, hU', hsound.1, hchkU, hoobU⟩

/-- Canonical `0 <= i < n <= arr.len` Corollary:
    Eliminating per-iteration `#outOfBounds` checks in `for i in 0..n` with `n <= arr.len`
    is sound, trap-free, and performs 0 dynamic checks and 0 out-of-bounds reads. -/
theorem rce_canonical_0_to_n_sound (fuel : Nat) (n : Nat) (target : ArrId)
    (dst acc : Reg) (st : MachState)
    (hn : n ≤ (st.arrs target).len) (hchk : st.oobChecks = 0) (hoob : st.oobReads = 0) :
    let iv : IvSpec := ⟨0, (n : Int), 1⟩
    let body : List Stmt := [.arrReadChecked dst target .iv, .aluAdd acc acc dst]
    ∃ stC stU,
      execLoop fuel 0 (n : Int) 1 body st = .ok stC ∧
      execLoop fuel 0 (n : Int) 1 (elimBody iv target (st.arrs target).len body) st = .ok stU ∧
      StateEquiv stC stU ∧ stU.oobChecks = 0 ∧ stU.oobReads = 0 := by
  intro iv body
  have hgate : rceGate iv target (st.arrs target).len body = true := by
    simp only [rceGate, iv, body, preservesArrLenBody, preservesArrLenStmt,
      allTargetReadsSafe, noUncheckedReads, checkIdxSafe, propagateIdxBounds,
      beq_self_eq_true, ↓reduceIte, Bool.and_true]
    split
    · rfl
    · rename_i hnotle
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  have hpure : isPureTargetReadBody target body = true := by
    simp [isPureTargetReadBody, isPureTargetReadStmt, body]
  exact rce_pure_target_loop_trap_free fuel iv target (st.arrs target).len body st
    hgate hpure rfl hchk hoob

/-! ## Section 7: Positive Witnesses & Negative-Control Counterexamples (`decide`) -/

private def arr4 : ArrayVal := ⟨[10, 20, 30, 40]⟩
private def arrEmpty : ArrayVal := ⟨[0, 0, 0, 0]⟩
private def mkInitState (a0 a1 : ArrayVal) : MachState :=
  ⟨fun _ => 0, fun id => if id == 0 then a0 else if id == 1 then a1 else ⟨[]⟩, 0, 0⟩
private def getReg0 : ExecOutcome MachState → Option Int
  | .ok st => some (st.regs 0) | .outOfBounds => none
private def getCounts : ExecOutcome MachState → Option (Nat × Nat)
  | .ok st => some (st.oobChecks, st.oobReads) | .outOfBounds => none

/-- Positive Witness 1: Canonical sum `for i in 0..4` (`0 <= i < 4 <= arr.len`). -/
theorem witness1_canonical_sum_zero_checks :
    let iv : IvSpec := ⟨0, 4, 1⟩
    let body : List Stmt := [.arrReadChecked 1 0 .iv, .aluAdd 0 0 1]
    let st0 := mkInitState arr4 arrEmpty
    rceGate iv 0 4 body = true ∧
    getReg0 (execLoop 4 0 4 1 body st0) = some 100 ∧
    getReg0 (execLoop 4 0 4 1 (elimBody iv 0 4 body) st0) = some 100 ∧
    getCounts (execLoop 4 0 4 1 body st0) = some (4, 0) ∧
    getCounts (execLoop 4 0 4 1 (elimBody iv 0 4 body) st0) = some (0, 0) := by decide

/-- Positive Witness 2: Stencil `arr[i] + arr[i+1]` for `0 <= i < 3` on `len = 4` with in-place write. -/
theorem witness2_stencil_with_inplace_write :
    let iv : IvSpec := ⟨0, 3, 1⟩
    let body : List Stmt :=
      [.arrReadChecked 1 0 .iv, .arrReadChecked 2 0 (.ivAdd 1),
       .aluAdd 3 1 2, .aluAdd 0 0 3, .arrWriteChecked 1 .iv 3]
    let st0 := mkInitState arr4 arrEmpty
    rceGate iv 0 4 body = true ∧
    getReg0 (execLoop 3 0 3 1 body st0) = some 150 ∧
    getReg0 (execLoop 3 0 3 1 (elimBody iv 0 4 body) st0) = some 150 ∧
    getCounts (execLoop 3 0 3 1 body st0) = some (9, 0) ∧
    getCounts (execLoop 3 0 3 1 (elimBody iv 0 4 body) st0) = some (3, 0) := by decide

/-- Positive Witness 3: Strided loop (`step = 2`, `limit = 4`) on `len = 4`. -/
theorem witness3_strided_step2_safe :
    let iv : IvSpec := ⟨0, 4, 2⟩
    let body : List Stmt := [.arrReadChecked 1 0 .iv, .aluAdd 0 0 1]
    let st0 := mkInitState arr4 arrEmpty
    rceGate iv 0 4 body = true ∧
    getReg0 (execLoop 4 0 4 2 body st0) = some 40 ∧
    getReg0 (execLoop 4 0 4 2 (elimBody iv 0 4 body) st0) = some 40 ∧
    getCounts (execLoop 4 0 4 2 body st0) = some (2, 0) ∧
    getCounts (execLoop 4 0 4 2 (elimBody iv 0 4 body) st0) = some (0, 0) := by decide

/-- Negative Control 1: `limit > arr.len` (`n = 5 > 4`) is rejected; forced elimination causes OOB read. -/
theorem neg1_limit_exceeds_len_rejected_and_diverges :
    let iv : IvSpec := ⟨0, 5, 1⟩
    let body : List Stmt := [.arrReadChecked 1 0 .iv, .aluAdd 0 0 1]
    let st0 := mkInitState arr4 arrEmpty
    rceGate iv 0 4 body = false ∧
    getReg0 (execLoop 5 0 5 1 body st0) = none ∧
    getCounts (execLoop 5 0 5 1 (forceElimTarget 0 body) st0) = some (0, 1) := by decide

/-- Negative Control 2: Negative initial index (`init = -1 < 0`) is rejected; forced elimination reads OOB. -/
theorem neg2_negative_init_rejected_and_diverges :
    let iv : IvSpec := ⟨-1, 4, 1⟩
    let body : List Stmt := [.arrReadChecked 1 0 .iv, .aluAdd 0 0 1]
    let st0 := mkInitState arr4 arrEmpty
    rceGate iv 0 4 body = false ∧
    getReg0 (execLoop 5 (-1) 4 1 body st0) = none ∧
    getCounts (execLoop 5 (-1) 4 1 (forceElimTarget 0 body) st0) = some (0, 1) := by decide

/-- Negative Control 3: Non-positive step (`step = -1`) is rejected; forced elimination descends below 0. -/
theorem neg3_nonpositive_step_rejected_and_diverges :
    let iv : IvSpec := ⟨1, 4, -1⟩
    let body : List Stmt := [.arrReadChecked 1 0 .iv, .aluAdd 0 0 1]
    let st0 := mkInitState arr4 arrEmpty
    rceGate iv 0 4 body = false ∧
    getReg0 (execLoop 3 1 4 (-1) body st0) = none ∧
    getCounts (execLoop 3 1 4 (-1) (forceElimTarget 0 body) st0) = some (0, 1) := by decide

/-- Negative Control 4: Resizing `target` inside the loop invalidates `n <= arr.len`; forced elim reads OOB. -/
theorem neg4_body_resizes_target_rejected_and_diverges :
    let iv : IvSpec := ⟨0, 4, 1⟩
    let body : List Stmt := [.arrReadChecked 1 0 .iv, .aluAdd 0 0 1, .arrResize 0 1 0]
    let st0 := mkInitState arr4 arrEmpty
    rceGate iv 0 4 body = false ∧
    getReg0 (execLoop 4 0 4 1 body st0) = none ∧
    getCounts (execLoop 4 0 4 1 (forceElimTarget 0 body) st0) = some (0, 3) := by decide

/-- Negative Control 5: Offset `i + 1` with `limit = 4 = arr.len` overflows at `i = 3`. -/
theorem neg5_offset_overflow_rejected_and_diverges :
    let iv : IvSpec := ⟨0, 4, 1⟩
    let body : List Stmt := [.arrReadChecked 1 0 (.ivAdd 1), .aluAdd 0 0 1]
    let st0 := mkInitState arr4 arrEmpty
    rceGate iv 0 4 body = false ∧
    getReg0 (execLoop 4 0 4 1 body st0) = none ∧
    getCounts (execLoop 4 0 4 1 (forceElimTarget 0 body) st0) = some (0, 1) := by decide

end ZedVerify.OptRangeCheckEliminationInductionSound
