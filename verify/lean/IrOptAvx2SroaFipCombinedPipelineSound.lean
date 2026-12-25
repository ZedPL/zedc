/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Combined Low-ZIR Optimization Pipeline (GVN + LICM + SROA + FIP Reuse + AVX2) Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IrOptAvx2SroaFipCombinedPipelineSound.lean

  Models sequential composition of five semantics-preserving Low-ZIR optimization passes:
    1. CSE / GVN (Global Value Numbering on SSA pure expressions)
    2. LICM (Loop-Invariant Code Motion for pure expressions)
    3. SROA (Scalar Replacement of non-escaping Aggregates)
    4. FIP Reuse-Token Pairing (Perceus unique-owner in-place reuse)
    5. 4-Wide AVX2 Vectorization with Scalar Tail (arbitrary input lengths)

  Proves compositional observational equivalence, reference-count (RC) balance
  preservation, and `@cryptosafe` verbatim preservation across arbitrary pass
  compositions and fixpoint iterations, plus four negative-control counterexamples.
-/

namespace ZedVerify.IrOptAvx2SroaFipCombinedPipelineSound

/-! ============================================================================
    Part 1: Observational Semantics, RC Balance, & Arbitrary Pipeline Composition
    ============================================================================ -/

/-- Observable execution outcome of a Low-ZIR function. -/
structure EvalObs where
  val : Int
  vecOut : List Int
  rcDelta : Int
  rcUnderflow : Bool
  deriving DecidableEq, Repr

/-- Observational equivalence between two execution outcomes. -/
def ObsEquiv (o1 o2 : EvalObs) : Prop :=
  o1.val = o2.val ∧ o1.vecOut = o2.vecOut ∧
  o1.rcDelta = o2.rcDelta ∧ o1.rcUnderflow = o2.rcUnderflow

/-- Reference-count balance invariant: zero net RC drift and zero RC underflow. -/
def RcBalanced (o : EvalObs) : Prop :=
  o.rcDelta = 0 ∧ o.rcUnderflow = false

/-- Abstract Low-ZIR pipeline specification. -/
structure PipelineSpec (Prog Env : Type) where
  valid : Prog → Bool
  cryptosafe : Prog → Bool
  eval : Prog → Env → EvalObs

/-- Soundness contract for an individual Low-ZIR optimization pass `P`. -/
structure PassSound {Prog Env : Type}
    (spec : PipelineSpec Prog Env) (P : Prog → Prog) : Prop where
  preserves_valid :
    ∀ p, spec.valid p = true → spec.valid (P p) = true
  preserves_obs :
    ∀ p, spec.valid p = true → ∀ env, ObsEquiv (spec.eval (P p) env) (spec.eval p env)
  preserves_rc :
    ∀ p, spec.valid p = true → ∀ env,
      RcBalanced (spec.eval p env) → RcBalanced (spec.eval (P p) env)
  preserves_cryptosafe :
    ∀ p, spec.cryptosafe p = true → P p = p

def failClosedRollback {Prog : Type} (valid : Prog → Bool) (prev cand : Prog) : Prog :=
  if valid cand = true then cand else prev
def guardedPass {Prog : Type} (valid cryptosafe : Prog → Bool)
    (raw : Prog → Prog) (p : Prog) : Prog :=
  if cryptosafe p = true then p else failClosedRollback valid p (raw p)
def runPipeline {Prog : Type} (passes : List (Prog → Prog)) (p : Prog) : Prog :=
  match passes with
  | [] => p
  | P :: rest => runPipeline rest (P p)
def iterPipeline {Prog : Type} (passes : List (Prog → Prog)) : Nat → Prog → Prog
  | 0, p => p
  | k + 1, p => iterPipeline passes k (runPipeline passes p)

/-- **Theorem 1 (`obsEquiv_refl`)**: Observational equivalence is reflexive. -/
theorem obsEquiv_refl (o : EvalObs) : ObsEquiv o o := ⟨rfl, rfl, rfl, rfl⟩

/-- **Theorem 2 (`obsEquiv_symm`)**: Observational equivalence is symmetric. -/
theorem obsEquiv_symm {o1 o2 : EvalObs} (h : ObsEquiv o1 o2) : ObsEquiv o2 o1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- **Theorem 3 (`obsEquiv_trans`)**: Observational equivalence is transitive. -/
theorem obsEquiv_trans {o1 o2 o3 : EvalObs}
    (h12 : ObsEquiv o1 o2) (h23 : ObsEquiv o2 o3) : ObsEquiv o1 o3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1,
   h12.2.2.1.trans h23.2.2.1, h12.2.2.2.trans h23.2.2.2⟩

/-- **Theorem 4 (`obsEquiv_preserves_rcBalanced`)**: Observational equivalence transports RC balance. -/
theorem obsEquiv_preserves_rcBalanced {o1 o2 : EvalObs}
    (heq : ObsEquiv o1 o2) (hrc : RcBalanced o2) : RcBalanced o1 :=
  ⟨heq.2.2.1.trans hrc.1, heq.2.2.2.trans hrc.2⟩

/-- **Theorem 5 (`guardedPass_sound`)**: Any raw pass preserving observational semantics on valid
    non-`@cryptosafe` inputs becomes a full `PassSound` pass when wrapped in `guardedPass`. -/
theorem guardedPass_sound {Prog Env : Type}
    (spec : PipelineSpec Prog Env) (raw : Prog → Prog)
    (hRawObs : ∀ p, spec.valid p = true → spec.cryptosafe p = false →
      spec.valid (raw p) = true → ∀ env, ObsEquiv (spec.eval (raw p) env) (spec.eval p env)) :
    PassSound spec (guardedPass spec.valid spec.cryptosafe raw) where
  preserves_valid := by
    intro p hVal; unfold guardedPass failClosedRollback
    cases hCs : spec.cryptosafe p with
    | true => simp [hVal]
    | false =>
      cases hCand : spec.valid (raw p) with
      | true => simp [hCand]
      | false => simp [hVal]
  preserves_obs := by
    intro p hVal env; unfold guardedPass failClosedRollback
    cases hCs : spec.cryptosafe p with
    | true => simp; exact obsEquiv_refl _
    | false =>
      cases hCand : spec.valid (raw p) with
      | true => simp; exact hRawObs p hVal hCs hCand env
      | false => simp; exact obsEquiv_refl _
  preserves_rc := by
    intro p hVal env hRc; unfold guardedPass failClosedRollback
    cases hCs : spec.cryptosafe p with
    | true => simpa using hRc
    | false =>
      cases hCand : spec.valid (raw p) with
      | true => simp; exact obsEquiv_preserves_rcBalanced (hRawObs p hVal hCs hCand env) hRc
      | false => simpa using hRc
  preserves_cryptosafe := by
    intro p hCs; unfold guardedPass; simp [hCs]

/-- **Theorem 6 (`passSound_id`)**: The identity pass is sound. -/
theorem passSound_id {Prog Env : Type} (spec : PipelineSpec Prog Env) :
    PassSound spec id where
  preserves_valid := fun _ h => h
  preserves_obs := fun _ _ _ => obsEquiv_refl _
  preserves_rc := fun _ _ _ h => h
  preserves_cryptosafe := fun _ _ => rfl

/-- **Theorem 7 (`passSound_comp`)**: Sequential composition `P2 ∘ P1` of two sound passes is sound. -/
theorem passSound_comp {Prog Env : Type} (spec : PipelineSpec Prog Env)
    {P1 P2 : Prog → Prog} (h1 : PassSound spec P1) (h2 : PassSound spec P2) :
    PassSound spec (fun p => P2 (P1 p)) where
  preserves_valid := fun p hVal => h2.preserves_valid (P1 p) (h1.preserves_valid p hVal)
  preserves_obs := fun p hVal env =>
    obsEquiv_trans (h2.preserves_obs (P1 p) (h1.preserves_valid p hVal) env)
      (h1.preserves_obs p hVal env)
  preserves_rc := fun p hVal env hRc =>
    h2.preserves_rc (P1 p) (h1.preserves_valid p hVal) env (h1.preserves_rc p hVal env hRc)
  preserves_cryptosafe := fun p hCs => by
    rw [h1.preserves_cryptosafe p hCs]; exact h2.preserves_cryptosafe p hCs

/-- **Theorem 8 (`runPipeline_append`)**: Concatenated pass lists compose sequentially. -/
theorem runPipeline_append {Prog : Type} (ps1 ps2 : List (Prog → Prog)) (p : Prog) :
    runPipeline (ps1 ++ ps2) p = runPipeline ps2 (runPipeline ps1 p) := by
  induction ps1 generalizing p with
  | nil => rfl
  | cons P rest ih => simp [runPipeline, ih]

/-- **Theorem 9 (`runPipeline_sound`)**: Arbitrary sequential composition of sound passes is sound. -/
theorem runPipeline_sound {Prog Env : Type} (spec : PipelineSpec Prog Env)
    (passes : List (Prog → Prog)) (hAll : ∀ P, P ∈ passes → PassSound spec P) :
    PassSound spec (runPipeline passes) := by
  induction passes with
  | nil => exact passSound_id spec
  | cons P rest ih =>
    have hP : PassSound spec P := hAll P (List.Mem.head rest)
    have hRest : PassSound spec (runPipeline rest) :=
      ih (fun Q hMem => hAll Q (List.Mem.tail P hMem))
    exact passSound_comp spec (P1 := P) (P2 := runPipeline rest) hP hRest

/-- **Theorem 10 (`runPipeline_preserves_obs_equiv`)**: Compositional observational equivalence. -/
theorem runPipeline_preserves_obs_equiv {Prog Env : Type} (spec : PipelineSpec Prog Env)
    (passes : List (Prog → Prog)) (hAll : ∀ P, P ∈ passes → PassSound spec P)
    (p : Prog) (hVal : spec.valid p = true) (env : Env) :
    ObsEquiv (spec.eval (runPipeline passes p) env) (spec.eval p env) :=
  (runPipeline_sound spec passes hAll).preserves_obs p hVal env

/-- **Theorem 11 (`runPipeline_preserves_rc_balance`)**: Compositional RC-balance preservation. -/
theorem runPipeline_preserves_rc_balance {Prog Env : Type} (spec : PipelineSpec Prog Env)
    (passes : List (Prog → Prog)) (hAll : ∀ P, P ∈ passes → PassSound spec P)
    (p : Prog) (hVal : spec.valid p = true) (env : Env) (hRc : RcBalanced (spec.eval p env)) :
    RcBalanced (spec.eval (runPipeline passes p) env) :=
  (runPipeline_sound spec passes hAll).preserves_rc p hVal env hRc

/-- **Theorem 12 (`runPipeline_preserves_cryptosafe`)**: Compositional `@cryptosafe` identity. -/
theorem runPipeline_preserves_cryptosafe {Prog Env : Type} (spec : PipelineSpec Prog Env)
    (passes : List (Prog → Prog)) (hAll : ∀ P, P ∈ passes → PassSound spec P)
    (p : Prog) (hCs : spec.cryptosafe p = true) :
    runPipeline passes p = p :=
  (runPipeline_sound spec passes hAll).preserves_cryptosafe p hCs

/-- **Theorem 13 (`iterPipeline_sound`)**: Arbitrary `k`-round fixpoint iteration is sound. -/
theorem iterPipeline_sound {Prog Env : Type} (spec : PipelineSpec Prog Env)
    (passes : List (Prog → Prog)) (hAll : ∀ P, P ∈ passes → PassSound spec P) (k : Nat) :
    PassSound spec (iterPipeline passes k) := by
  have hStep := runPipeline_sound spec passes hAll
  induction k with
  | zero => exact passSound_id spec
  | succ k ih =>
    exact passSound_comp spec (P1 := runPipeline passes) (P2 := iterPipeline passes k) hStep ih

/-! ============================================================================
    Part 2: Pass 1 — CSE / GVN (Global Value Numbering on SSA Pure Expressions)
    ============================================================================ -/

inductive PureExpr where
  | const (n : Int) | reg (r : Nat)
  | add (a b : PureExpr) | sub (a b : PureExpr) | mul (a b : PureExpr)
  deriving DecidableEq, Repr
abbrev RegFile := Nat → Int
def regSet (rf : RegFile) (r : Nat) (v : Int) : RegFile := fun k => if k = r then v else rf k
def evalPureExpr (rf : RegFile) : PureExpr → Int
  | .const n => n
  | .reg r => rf r
  | .add a b => evalPureExpr rf a + evalPureExpr rf b
  | .sub a b => evalPureExpr rf a - evalPureExpr rf b
  | .mul a b => evalPureExpr rf a * evalPureExpr rf b
def exprReadsReg (r : Nat) : PureExpr → Bool
  | .const _ => false
  | .reg k => decide (k = r)
  | .add a b => exprReadsReg r a || exprReadsReg r b
  | .sub a b => exprReadsReg r a || exprReadsReg r b
  | .mul a b => exprReadsReg r a || exprReadsReg r b

/-- **Theorem 14 (`evalPureExpr_regSet_unused`)**: Updating an unread register preserves `evalPureExpr`. -/
theorem evalPureExpr_regSet_unused (rf : RegFile) (r : Nat) (v : Int) (e : PureExpr)
    (hUnused : exprReadsReg r e = false) :
    evalPureExpr (regSet rf r v) e = evalPureExpr rf e := by
  induction e with
  | const _ => rfl
  | reg k => simp [exprReadsReg] at hUnused; simp [evalPureExpr, regSet, hUnused]
  | add a b iha ihb => simp [exprReadsReg] at hUnused; simp [evalPureExpr, iha hUnused.1, ihb hUnused.2]
  | sub a b iha ihb => simp [exprReadsReg] at hUnused; simp [evalPureExpr, iha hUnused.1, ihb hUnused.2]
  | mul a b iha ihb => simp [exprReadsReg] at hUnused; simp [evalPureExpr, iha hUnused.1, ihb hUnused.2]

inductive GvnInstr where
  | evalAssign (dst : Nat) (e : PureExpr)
  | copyReg (dst src : Nat)
  deriving DecidableEq, Repr
def stepGvnInstr (rf : RegFile) : GvnInstr → RegFile
  | .evalAssign dst e => regSet rf dst (evalPureExpr rf e)
  | .copyReg dst src => regSet rf dst (rf src)
def evalGvnBlock (rf : RegFile) : List GvnInstr → RegFile
  | [] => rf
  | ins :: rest => evalGvnBlock (stepGvnInstr rf ins) rest
abbrev VnTable := List (PureExpr × Nat)
def vnLookup (tbl : VnTable) (e : PureExpr) : Option Nat :=
  match tbl with
  | [] => none
  | (e', r) :: rest => if e' = e then some r else vnLookup rest e
def vnKillReg (dst : Nat) (tbl : VnTable) : VnTable :=
  tbl.filter (fun entry => decide (entry.2 ≠ dst) && !exprReadsReg dst entry.1)
def VnTableValid (rf : RegFile) (tbl : VnTable) : Prop :=
  ∀ e r, (e, r) ∈ tbl → rf r = evalPureExpr rf e

/-- **Theorem 15 (`vnLookup_sound`)**: Any hit in a valid value-number table equals `evalPureExpr`. -/
theorem vnLookup_sound (rf : RegFile) (tbl : VnTable) (e : PureExpr) (r : Nat)
    (hTbl : VnTableValid rf tbl) (hHit : vnLookup tbl e = some r) :
    rf r = evalPureExpr rf e := by
  induction tbl with
  | nil => simp [vnLookup] at hHit
  | cons hd rest ih =>
    rcases hd with ⟨e', r'⟩; simp [vnLookup] at hHit
    split at hHit
    · rename_i hEq; subst hEq; cases hHit; exact hTbl e' r (List.Mem.head rest)
    · exact ih (fun e0 r0 hMem => hTbl e0 r0 (List.Mem.tail _ hMem)) hHit

/-- **Theorem 16 (`vnKillReg_preserves_valid`)**: Killing `dst`-dependent entries preserves table validity. -/
theorem vnKillReg_preserves_valid (rf : RegFile) (tbl : VnTable) (dst : Nat) (v : Int)
    (hTbl : VnTableValid rf tbl) :
    VnTableValid (regSet rf dst v) (vnKillReg dst tbl) := by
  intro e r hMem; unfold vnKillReg at hMem; rw [List.mem_filter] at hMem
  rcases hMem with ⟨hIn, hPred⟩; simp at hPred; rcases hPred with ⟨hNe, hUnused⟩
  have hOld := hTbl e r hIn
  rw [evalPureExpr_regSet_unused rf dst v e hUnused]; simp [regSet, hNe, hOld]

def gvnRewrite (tbl : VnTable) : List GvnInstr → List GvnInstr
  | [] => []
  | .evalAssign dst e :: rest =>
    match vnLookup tbl e with
    | some src => .copyReg dst src :: gvnRewrite (vnKillReg dst tbl) rest
    | none =>
      let tbl' := vnKillReg dst tbl
      let tbl'' := if exprReadsReg dst e = false then (e, dst) :: tbl' else tbl'
      .evalAssign dst e :: gvnRewrite tbl'' rest
  | .copyReg dst src :: rest => .copyReg dst src :: gvnRewrite (vnKillReg dst tbl) rest

/-- **Theorem 17 (`gvnRewrite_preserves_eval`)**: CSE/GVN preserves exact register-file semantics. -/
theorem gvnRewrite_preserves_eval (insns : List GvnInstr) (rf : RegFile) (tbl : VnTable)
    (hTbl : VnTableValid rf tbl) :
    evalGvnBlock rf (gvnRewrite tbl insns) = evalGvnBlock rf insns := by
  induction insns generalizing rf tbl with
  | nil => rfl
  | cons ins rest ih =>
    cases ins with
    | copyReg dst src =>
      simp only [gvnRewrite, evalGvnBlock, stepGvnInstr]
      exact ih (regSet rf dst (rf src)) (vnKillReg dst tbl)
        (vnKillReg_preserves_valid rf tbl dst (rf src) hTbl)
    | evalAssign dst e =>
      simp only [gvnRewrite]
      cases hLook : vnLookup tbl e with
      | some src =>
        simp only [evalGvnBlock, stepGvnInstr]
        rw [vnLookup_sound rf tbl e src hTbl hLook]
        exact ih (regSet rf dst (evalPureExpr rf e)) (vnKillReg dst tbl)
          (vnKillReg_preserves_valid rf tbl dst (evalPureExpr rf e) hTbl)
      | none =>
        simp only [evalGvnBlock, stepGvnInstr]
        have hKill := vnKillReg_preserves_valid rf tbl dst (evalPureExpr rf e) hTbl
        split
        · rename_i hUnused
          apply ih (regSet rf dst (evalPureExpr rf e))
          intro e0 r0 hMem
          cases hMem with
          | head => simp [regSet]; exact (evalPureExpr_regSet_unused rf dst (evalPureExpr rf e) e hUnused).symm
          | tail _ hTail => exact hKill e0 r0 hTail
        · exact ih (regSet rf dst (evalPureExpr rf e)) (vnKillReg dst tbl) hKill

/-- **Theorem 18 (`gvn_pass_preserves_eval`)**: Top-level CSE/GVN preserves exact semantics. -/
theorem gvn_pass_preserves_eval (insns : List GvnInstr) (rf : RegFile) :
    evalGvnBlock rf (gvnRewrite [] insns) = evalGvnBlock rf insns :=
  gvnRewrite_preserves_eval insns rf [] (fun _ _ h => nomatch h)

/-! ============================================================================
    Part 3: Pass 2 — LICM (Loop-Invariant Code Motion)
    ============================================================================ -/

structure LicmLoop where
  iters : Nat
  invExpr : PureExpr
  initAcc : Int
  coeffAcc : Int
  coeffInv : Int
  coeffIdx : Int
  hoisted : Bool
  deriving DecidableEq, Repr
def licmStep (cA cI cK acc invVal : Int) (idx : Nat) : Int :=
  cA * acc + cI * invVal + cK * Int.ofNat idx
def evalLicmInline (rf : RegFile) (cA cI cK : Int) (invExpr : PureExpr) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => licmStep cA cI cK (evalLicmInline rf cA cI cK invExpr n acc) (evalPureExpr rf invExpr) n
def evalLicmHoisted (cA cI cK invVal : Int) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => licmStep cA cI cK (evalLicmHoisted cA cI cK invVal n acc) invVal n
def evalLicmLoop (rf : RegFile) (lp : LicmLoop) : Int :=
  if lp.hoisted then
    evalLicmHoisted lp.coeffAcc lp.coeffInv lp.coeffIdx (evalPureExpr rf lp.invExpr) lp.iters lp.initAcc
  else evalLicmInline rf lp.coeffAcc lp.coeffInv lp.coeffIdx lp.invExpr lp.iters lp.initAcc
def licmTransform (lp : LicmLoop) : LicmLoop := { lp with hoisted := true }

/-- **Theorem 19 (`licm_hoisted_eq_inline`)**: Hoisting a pure invariant matches inline evaluation. -/
theorem licm_hoisted_eq_inline (rf : RegFile) (cA cI cK : Int) (invExpr : PureExpr)
    (n : Nat) (acc : Int) :
    evalLicmHoisted cA cI cK (evalPureExpr rf invExpr) n acc =
      evalLicmInline rf cA cI cK invExpr n acc := by
  induction n with
  | zero => rfl
  | succ k ih => simp [evalLicmHoisted, evalLicmInline, ih]

/-- **Theorem 20 (`licmTransform_preserves_eval`)**: LICM preserves exact loop semantics. -/
theorem licmTransform_preserves_eval (rf : RegFile) (lp : LicmLoop) :
    evalLicmLoop rf (licmTransform lp) = evalLicmLoop rf lp := by
  unfold evalLicmLoop licmTransform
  cases lp.hoisted with
  | true => rfl
  | false =>
    simp
    exact licm_hoisted_eq_inline rf lp.coeffAcc lp.coeffInv lp.coeffIdx lp.invExpr lp.iters lp.initAcc

/-! ============================================================================
    Part 4: Pass 3 — SROA (Scalar Replacement of Non-Escaping Aggregates)
    ============================================================================ -/

inductive AggOp where
  | set0 (v : Int) | set1 (v : Int) | addTo0 (d : Int) | addTo1 (d : Int) | swapFields
  deriving DecidableEq, Repr
structure SroaBlock where
  init0 : Int
  init1 : Int
  ops : List AggOp
  escapes : Bool
  scalarized : Bool
  deriving DecidableEq, Repr
def stepAggPair (st : Int × Int) : AggOp → Int × Int
  | .set0 v => (v, st.2) | .set1 v => (st.1, v)
  | .addTo0 d => (st.1 + d, st.2) | .addTo1 d => (st.1, st.2 + d) | .swapFields => (st.2, st.1)
def evalAggHeapOps (cell : Nat × Int × Int) : List AggOp → Nat × Int × Int
  | [] => cell
  | op :: rest =>
    let (rc, f0, f1) := cell; let (f0', f1') := stepAggPair (f0, f1) op
    evalAggHeapOps (rc, f0', f1') rest
def evalAggScalarOps (regs : Int × Int) : List AggOp → Int × Int
  | [] => regs
  | op :: rest => evalAggScalarOps (stepAggPair regs op) rest

/-- **Theorem 21 (`sroa_ops_bisim`)**: Scalarized execution is bisimilar to heap-aggregate ops. -/
theorem sroa_ops_bisim (ops : List AggOp) (rc : Nat) (f0 f1 : Int) :
    evalAggHeapOps (rc, f0, f1) ops = (rc, evalAggScalarOps (f0, f1) ops) := by
  induction ops generalizing f0 f1 with
  | nil => rfl
  | cons op rest ih =>
    simp only [evalAggHeapOps, evalAggScalarOps]; cases op <;> simp [stepAggPair, ih]

def evalSroaBlock (blk : SroaBlock) : Int × Int × Bool :=
  if blk.scalarized then
    let (s0, s1) := evalAggScalarOps (blk.init0, blk.init1) blk.ops
    if blk.escapes then (s0 + s1, -1, true) else (s0 + s1, 0, false)
  else
    let (rcAfter, f0, f1) := evalAggHeapOps (1, blk.init0, blk.init1) blk.ops
    (f0 + f1, Int.ofNat rcAfter - 1, false)
def sroaPeakHeapAllocs (blk : SroaBlock) : Nat := if blk.scalarized then 0 else 1
def sroaTransform (blk : SroaBlock) : SroaBlock :=
  if blk.escapes then blk else { blk with scalarized := true }

/-- **Theorem 22 (`sroaTransform_preserves_eval`)**: Guarded SROA preserves value and RC balance. -/
theorem sroaTransform_preserves_eval (blk : SroaBlock) :
    evalSroaBlock (sroaTransform blk) = evalSroaBlock blk := by
  unfold sroaTransform evalSroaBlock
  cases hEsc : blk.escapes with
  | true => simp [hEsc]
  | false =>
    cases blk.scalarized with
    | true => simp
    | false => simp [sroa_ops_bisim]

/-- **Theorem 23 (`sroaTransform_eliminates_heap_peak`)**: SROA eliminates heap peak on non-escaping blocks. -/
theorem sroaTransform_eliminates_heap_peak (blk : SroaBlock) (hNoEsc : blk.escapes = false) :
    sroaPeakHeapAllocs (sroaTransform blk) = 0 := by
  simp [sroaPeakHeapAllocs, sroaTransform, hNoEsc]

/-! ============================================================================
    Part 5: Pass 4 — FIP Reuse-Token Pairing (Perceus Unique In-Place Reuse)
    ============================================================================ -/

structure FipSite where
  initRc : Nat
  oldVal : Int
  newVal : Int
  reused : Bool
  deriving DecidableEq, Repr
structure FipOutcome where
  resultVal : Int
  aliasVal : Int
  rcDelta : Int
  rcUnderflow : Bool
  heapAllocs : Nat
  deriving DecidableEq, Repr
def evalFipSite (s : FipSite) : FipOutcome :=
  if s.initRc = 0 then
    { resultVal := s.newVal, aliasVal := s.oldVal, rcDelta := -1, rcUnderflow := true, heapAllocs := 0 }
  else if s.reused then
    { resultVal := s.newVal, aliasVal := if s.initRc = 1 then s.oldVal else s.newVal,
      rcDelta := 0, rcUnderflow := false, heapAllocs := 0 }
  else
    { resultVal := s.newVal, aliasVal := s.oldVal, rcDelta := 0, rcUnderflow := false, heapAllocs := 1 }
def fipTransform (s : FipSite) : FipSite :=
  if s.initRc = 1 then { s with reused := true } else s

/-- **Theorem 24 (`fipTransform_preserves_result_and_alias`)**: Guarded FIP preserves payload & aliases. -/
theorem fipTransform_preserves_result_and_alias (s : FipSite) :
    (evalFipSite (fipTransform s)).resultVal = (evalFipSite s).resultVal ∧
    (evalFipSite (fipTransform s)).aliasVal = (evalFipSite s).aliasVal := by
  unfold fipTransform evalFipSite
  by_cases h1 : s.initRc = 1
  · simp [h1]; cases s.reused <;> simp
  · simp [h1]

/-- **Theorem 25 (`fipTransform_preserves_rc`)**: Guarded FIP preserves exact RC delta and underflow. -/
theorem fipTransform_preserves_rc (s : FipSite) :
    (evalFipSite (fipTransform s)).rcDelta = (evalFipSite s).rcDelta ∧
    (evalFipSite (fipTransform s)).rcUnderflow = (evalFipSite s).rcUnderflow := by
  unfold fipTransform evalFipSite
  by_cases h1 : s.initRc = 1
  · simp [h1]; cases s.reused <;> simp
  · simp [h1]

/-- **Theorem 26 (`fipTransform_unique_zero_alloc`)**: Unique FIP reuse performs 0 fresh allocations. -/
theorem fipTransform_unique_zero_alloc (s : FipSite) (hUniq : s.initRc = 1) :
    (evalFipSite (fipTransform s)).heapAllocs = 0 ∧
    (evalFipSite (fipTransform s)).rcDelta = 0 ∧
    (evalFipSite (fipTransform s)).rcUnderflow = false := by
  simp [fipTransform, evalFipSite, hUniq]

/-! ============================================================================
    Part 6: Pass 5 — 4-Wide AVX2 Vectorization with Scalar Tail
    ============================================================================ -/

structure Vec4 where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
  deriving DecidableEq, Repr
def avx2Map4 (f : Int → Int) (v : Vec4) : Vec4 := ⟨f v.l0, f v.l1, f v.l2, f v.l3⟩
def evalScalarLoop (f : Int → Int) : List Int → List Int
  | [] => [] | x :: xs => f x :: evalScalarLoop f xs
def evalAvx2WithTail (f : Int → Int) : List Int → List Int
  | a :: b :: c :: d :: rest =>
    let v := avx2Map4 f ⟨a, b, c, d⟩
    v.l0 :: v.l1 :: v.l2 :: v.l3 :: evalAvx2WithTail f rest
  | [a, b, c] => [f a, f b, f c] | [a, b] => [f a, f b] | [a] => [f a] | [] => []

/-- **Theorem 27 (`avx2_with_tail_eq_scalar`)**: 4-wide AVX2 + scalar tail equals scalar loop for all inputs. -/
theorem avx2_with_tail_eq_scalar (f : Int → Int) (xs : List Int) :
    evalAvx2WithTail f xs = evalScalarLoop f xs := by
  match xs with
  | [] => rfl | [_] => rfl | [_, _] => rfl | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: rest =>
    simp only [evalAvx2WithTail, avx2Map4, evalScalarLoop]; rw [avx2_with_tail_eq_scalar f rest]

/-- **Theorem 28 (`avx2_with_tail_length`)**: 4-wide AVX2 + scalar tail preserves output length. -/
theorem avx2_with_tail_length (f : Int → Int) (xs : List Int) :
    (evalAvx2WithTail f xs).length = xs.length := by
  rw [avx2_with_tail_eq_scalar]
  induction xs with | nil => rfl | cons _ _ ih => simp [evalScalarLoop, ih]

/-- **Theorem 29 (`avx2_chunk_tail_partition`)**: Exact 4-lane chunk + scalar tail partition identity. -/
theorem avx2_chunk_tail_partition (n : Nat) : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4

structure Avx2Kernel where
  scale : Int
  bias : Int
  vectorized : Bool
  deriving DecidableEq, Repr
def evalAvx2Kernel (k : Avx2Kernel) (xs : List Int) : List Int :=
  let f := fun x => k.scale * x + k.bias
  if k.vectorized then evalAvx2WithTail f xs else evalScalarLoop f xs
def avx2Transform (k : Avx2Kernel) : Avx2Kernel := { k with vectorized := true }

/-- **Theorem 30 (`avx2Transform_preserves_eval`)**: AVX2 vectorization + scalar tail preserves output. -/
theorem avx2Transform_preserves_eval (k : Avx2Kernel) (xs : List Int) :
    evalAvx2Kernel (avx2Transform k) xs = evalAvx2Kernel k xs := by
  unfold avx2Transform evalAvx2Kernel
  cases k.vectorized with
  | true => rfl
  | false => simp; exact avx2_with_tail_eq_scalar (fun x => k.scale * x + k.bias) xs

/-! ============================================================================
    Part 7: Unified Combined Low-ZIR Function & 5-Stage Pipeline Soundness
    ============================================================================ -/

structure CombinedEnv where
  rf : RegFile
  vecIn : List Int
structure CombinedLowZirFn where
  cryptosafe : Bool
  gvnInsns : List GvnInstr
  gvnOutReg : Nat
  licmLoop : LicmLoop
  sroaBlock : SroaBlock
  fipSite : FipSite
  avx2Kernel : Avx2Kernel
  deriving DecidableEq, Repr
def combinedValid (fn : CombinedLowZirFn) : Bool :=
  (!(fn.sroaBlock.escapes && fn.sroaBlock.scalarized)) &&
  decide (fn.fipSite.initRc ≥ 1) &&
  (!(decide (fn.fipSite.initRc > 1) && fn.fipSite.reused))
def evalCombined (fn : CombinedLowZirFn) (env : CombinedEnv) : EvalObs :=
  let gvnVal := evalGvnBlock env.rf fn.gvnInsns fn.gvnOutReg
  let licmVal := evalLicmLoop env.rf fn.licmLoop
  let (sroaVal, sroaRc, sroaUf) := evalSroaBlock fn.sroaBlock
  let fipOut := evalFipSite fn.fipSite
  { val := gvnVal + licmVal + sroaVal + fipOut.resultVal + fipOut.aliasVal
    vecOut := evalAvx2Kernel fn.avx2Kernel env.vecIn
    rcDelta := sroaRc + fipOut.rcDelta
    rcUnderflow := sroaUf || fipOut.rcUnderflow }
def combinedSpec : PipelineSpec CombinedLowZirFn CombinedEnv where
  valid := combinedValid
  cryptosafe := fun fn => fn.cryptosafe
  eval := evalCombined
def rawGvnPass (fn : CombinedLowZirFn) : CombinedLowZirFn :=
  { fn with gvnInsns := gvnRewrite [] fn.gvnInsns }
def rawLicmPass (fn : CombinedLowZirFn) : CombinedLowZirFn :=
  { fn with licmLoop := licmTransform fn.licmLoop }
def rawSroaPass (fn : CombinedLowZirFn) : CombinedLowZirFn :=
  { fn with sroaBlock := sroaTransform fn.sroaBlock }
def rawFipPass (fn : CombinedLowZirFn) : CombinedLowZirFn :=
  { fn with fipSite := fipTransform fn.fipSite }
def rawAvx2Pass (fn : CombinedLowZirFn) : CombinedLowZirFn :=
  { fn with avx2Kernel := avx2Transform fn.avx2Kernel }
def passGvn := guardedPass combinedSpec.valid combinedSpec.cryptosafe rawGvnPass
def passLicm := guardedPass combinedSpec.valid combinedSpec.cryptosafe rawLicmPass
def passSroa := guardedPass combinedSpec.valid combinedSpec.cryptosafe rawSroaPass
def passFip := guardedPass combinedSpec.valid combinedSpec.cryptosafe rawFipPass
def passAvx2 := guardedPass combinedSpec.valid combinedSpec.cryptosafe rawAvx2Pass
def fullCombinedPipeline : List (CombinedLowZirFn → CombinedLowZirFn) :=
  [passGvn, passLicm, passSroa, passFip, passAvx2]

/-- **Theorem 31 (`passGvn_sound`)**: Guarded CSE/GVN is `PassSound`. -/
theorem passGvn_sound : PassSound combinedSpec passGvn := by
  apply guardedPass_sound; intro fn _ _ _ env
  simp only [combinedSpec, evalCombined, rawGvnPass, gvn_pass_preserves_eval]; exact obsEquiv_refl _

/-- **Theorem 32 (`passLicm_sound`)**: Guarded LICM is `PassSound`. -/
theorem passLicm_sound : PassSound combinedSpec passLicm := by
  apply guardedPass_sound; intro fn _ _ _ env
  simp only [combinedSpec, evalCombined, rawLicmPass, licmTransform_preserves_eval]; exact obsEquiv_refl _

/-- **Theorem 33 (`passSroa_sound`)**: Guarded SROA is `PassSound`. -/
theorem passSroa_sound : PassSound combinedSpec passSroa := by
  apply guardedPass_sound; intro fn _ _ _ env
  simp only [combinedSpec, evalCombined, rawSroaPass, sroaTransform_preserves_eval]; exact obsEquiv_refl _

/-- **Theorem 34 (`passFip_sound`)**: Guarded FIP reuse-token pairing is `PassSound`. -/
theorem passFip_sound : PassSound combinedSpec passFip := by
  apply guardedPass_sound; intro fn _ _ _ env
  have h1 := fipTransform_preserves_result_and_alias fn.fipSite
  have h2 := fipTransform_preserves_rc fn.fipSite
  simp [ObsEquiv, combinedSpec, evalCombined, rawFipPass, h1.1, h1.2, h2.1, h2.2]

/-- **Theorem 35 (`passAvx2_sound`)**: Guarded 4-wide AVX2 + scalar tail is `PassSound`. -/
theorem passAvx2_sound : PassSound combinedSpec passAvx2 := by
  apply guardedPass_sound; intro fn _ _ _ env
  simp only [combinedSpec, evalCombined, rawAvx2Pass, avx2Transform_preserves_eval]; exact obsEquiv_refl _

/-- **Theorem 36 (`combined_valid_implies_rc_balanced`)**: Every valid `CombinedLowZirFn` is RC-balanced. -/
theorem combined_valid_implies_rc_balanced (fn : CombinedLowZirFn) (env : CombinedEnv)
    (hVal : combinedValid fn = true) : RcBalanced (evalCombined fn env) := by
  unfold combinedValid at hVal
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at hVal
  rcases hVal with ⟨⟨hSroa, hRcPos⟩, _⟩
  have hRcNe0 : fn.fipSite.initRc ≠ 0 := by omega
  have hSroaRc : (evalSroaBlock fn.sroaBlock).2 = (0, false) := by
    unfold evalSroaBlock
    cases hSc : fn.sroaBlock.scalarized with
    | false => simp [sroa_ops_bisim]
    | true =>
      have hEscFalse : fn.sroaBlock.escapes = false := by
        cases hSroa with | inl h => exact h | inr h => rw [hSc] at h; cases h
      simp [hEscFalse]
  have hFipRc : (evalFipSite fn.fipSite).rcDelta = 0 ∧ (evalFipSite fn.fipSite).rcUnderflow = false := by
    unfold evalFipSite; simp [hRcNe0]; cases fn.fipSite.reused <;> simp
  unfold RcBalanced evalCombined
  rcases hSroaEq : evalSroaBlock fn.sroaBlock with ⟨sv, sr, su⟩
  rw [hSroaEq] at hSroaRc; simp at hSroaRc
  simp [hSroaRc.1, hSroaRc.2, hFipRc.1, hFipRc.2]

/-- **Theorem 37 (`combined_pipeline_sound`)**: The 5-stage GVN+LICM+SROA+FIP+AVX2 pipeline is `PassSound`. -/
theorem combined_pipeline_sound : PassSound combinedSpec (runPipeline fullCombinedPipeline) := by
  apply runPipeline_sound; intro P hMem
  simp only [fullCombinedPipeline, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl
  · exact passGvn_sound
  · exact passLicm_sound
  · exact passSroa_sound
  · exact passFip_sound
  · exact passAvx2_sound

/-- **Theorem 38 (`combined_pipeline_obs_equiv`)**: End-to-end observational equivalence. -/
theorem combined_pipeline_obs_equiv (fn : CombinedLowZirFn) (env : CombinedEnv)
    (hVal : combinedValid fn = true) :
    ObsEquiv (evalCombined (runPipeline fullCombinedPipeline fn) env) (evalCombined fn env) :=
  combined_pipeline_sound.preserves_obs fn hVal env

/-- **Theorem 39 (`combined_pipeline_rc_balanced`)**: End-to-end RC-balance preservation. -/
theorem combined_pipeline_rc_balanced (fn : CombinedLowZirFn) (env : CombinedEnv)
    (hVal : combinedValid fn = true) :
    RcBalanced (evalCombined (runPipeline fullCombinedPipeline fn) env) :=
  combined_pipeline_sound.preserves_rc fn hVal env (combined_valid_implies_rc_balanced fn env hVal)

/-- **Theorem 40 (`combined_pipeline_fixpoint_sound`)**: Arbitrary `k`-round fixpoint soundness. -/
theorem combined_pipeline_fixpoint_sound (k : Nat) :
    PassSound combinedSpec (iterPipeline fullCombinedPipeline k) := by
  apply iterPipeline_sound; intro P hMem
  simp only [fullCombinedPipeline, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl
  · exact passGvn_sound
  · exact passLicm_sound
  · exact passSroa_sound
  · exact passFip_sound
  · exact passAvx2_sound

/-! ============================================================================
    Part 8: Explicit Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- **Theorem 41 (`neg_licm_hoist_rc_inc_breaks_rc_balance`)**:
    Hoisting an RC-incrementing op out of a 0-trip loop introduces a memory leak (`1 ≠ 0`). -/
theorem neg_licm_hoist_rc_inc_breaks_rc_balance :
    let unhoistedRcDelta (iters : Nat) : Int := Int.ofNat iters
    let hoistedRcDelta (_iters : Nat) : Int := 1
    unhoistedRcDelta 0 = 0 ∧ hoistedRcDelta 0 ≠ 0 := by decide

/-- **Theorem 42 (`neg_sroa_escaping_agg_breaks_rc_balance`)**:
    Illegally scalarizing an escaping aggregate breaks RC balance (`rcDelta = -1`, underflow). -/
theorem neg_sroa_escaping_agg_breaks_rc_balance :
    let orig : SroaBlock :=
      { init0 := 3, init1 := 4, ops := [.addTo0 1], escapes := true, scalarized := false }
    let buggy : SroaBlock := { orig with scalarized := true }
    (evalSroaBlock orig).2 = (0, false) ∧ (evalSroaBlock buggy).2 = (-1, true) := by decide

/-- **Theorem 43 (`neg_fip_shared_reuse_corrupts_alias`)**:
    Illegally reusing a shared (`initRc = 2`) cell corrupts the aliased observer (`99 ≠ 10`). -/
theorem neg_fip_shared_reuse_corrupts_alias :
    let shared : FipSite := { initRc := 2, oldVal := 10, newVal := 99, reused := false }
    let buggy : FipSite := { shared with reused := true }
    (evalFipSite shared).aliasVal = 10 ∧
    (evalFipSite buggy).aliasVal = 99 ∧
    (evalFipSite (fipTransform shared)).aliasVal = 10 := by decide

def evalAvx2NoTail (f : Int → Int) : List Int → List Int
  | a :: b :: c :: d :: rest =>
    let v := avx2Map4 f ⟨a, b, c, d⟩
    v.l0 :: v.l1 :: v.l2 :: v.l3 :: evalAvx2NoTail f rest
  | _ => []

/-- **Theorem 44 (`neg_avx2_missing_tail_breaks_obs_equiv`)**:
    Omitting the scalar tail drops the 5th element on `[1, 2, 3, 4, 5]`. -/
theorem neg_avx2_missing_tail_breaks_obs_equiv :
    let f : Int → Int := fun x => 2 * x + 1
    let xs : List Int := [1, 2, 3, 4, 5]
    evalAvx2NoTail f xs ≠ evalScalarLoop f xs ∧
    evalAvx2WithTail f xs = evalScalarLoop f xs := by decide

end ZedVerify.IrOptAvx2SroaFipCombinedPipelineSound
