/-
  Wave 68b — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptBigIntRangeNarrowToI64Sound.lean

  BigInt Range-Narrowing to Unboxed i64 Soundness:
  Proves soundness of eliminating BigInt overflow slow-paths when static
  interval range analysis proves every intermediate arithmetic result fits
  in signed 64-bit integer range ([-2^63, 2^63 - 1]):
    1. Two's-complement i64 wrap model (`wrapI64`) with identity (`wrapI64_eq_self`)
    2. Sound interval abstract domain (`const`, `add`, `sub`, `neg`, `abs`,
       `min`, `max`, full 4-corner non-linear `mul`, and `join`)
    3. Executable BigInt tagged-value baseline (`evalBigInt`) vs. unboxed
       native i64 narrowed interpreter (`evalNarrowI64`)
    4. Fail-closed static interval verifier (`verifyNarrowEligible`) checking
       initial inputs and every intermediate instruction
    5. Whole-program semantic equivalence (`narrow_prog_semantic_equiv`):
       exact result parity, 0 slow-path checks, and 0 BigInt heap allocations
    6. Positive witnesses + 4 fail-closed negative controls

  Verify: lean --trust=0 -DwarningAsError=true verify/lean/OptBigIntRangeNarrowToI64Sound.lean
-/

namespace ZedVerify.OptBigIntRangeNarrowToI64Sound

/-! ## Section 1: Signed 64-bit Bounds and Two's-Complement Wrap Model -/

def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int :=  9223372036854775807
def I64_MOD : Int :=  18446744073709551616
def fitsI64 (v : Int) : Prop := I64_MIN ≤ v ∧ v ≤ I64_MAX
def fitsI64Bool (v : Int) : Bool := decide (I64_MIN ≤ v) && decide (v ≤ I64_MAX)
theorem fitsI64Bool_eq_true_iff (v : Int) : fitsI64Bool v = true ↔ fitsI64 v := by
  simp [fitsI64Bool, fitsI64]
/-- Native 64-bit two's-complement wrap-around semantics. -/
def wrapI64 (v : Int) : Int := ((v - I64_MIN) % I64_MOD) + I64_MIN
theorem wrapI64_eq_self {v : Int} (h : fitsI64 v) : wrapI64 v = v := by
  unfold wrapI64 fitsI64 I64_MIN I64_MAX I64_MOD at *
  have h1 : 0 ≤ v - (-9223372036854775808) := by omega
  have h2 : v - (-9223372036854775808) < 18446744073709551616 := by omega
  rw [Int.emod_eq_of_lt h1 h2]; omega

/-! ## Section 2: Interval Abstract Domain and Transfer Functions -/

structure Interval where
  lo : Int
  hi : Int
deriving DecidableEq, Repr

def Interval.contains (iv : Interval) (v : Int) : Prop := iv.lo ≤ v ∧ v ≤ iv.hi
def Interval.inI64 (iv : Interval) : Bool :=
  decide (iv.lo ≤ iv.hi) && decide (I64_MIN ≤ iv.lo) && decide (iv.hi ≤ I64_MAX)
theorem Interval.inI64_sound {iv : Interval} {v : Int}
    (hfit : iv.inI64 = true) (hmem : iv.contains v) : fitsI64 v := by
  simp only [Interval.inI64, Bool.and_eq_true, decide_eq_true_eq] at hfit
  unfold Interval.contains at hmem; unfold fitsI64; omega

def Interval.const (c : Int) : Interval := ⟨c, c⟩
def Interval.add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Interval.sub (a b : Interval) : Interval := ⟨a.lo - b.hi, a.hi - b.lo⟩
def Interval.neg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩
def Interval.abs (a : Interval) : Interval :=
  if 0 ≤ a.lo then a else if a.hi ≤ 0 then ⟨-a.hi, -a.lo⟩ else ⟨0, max (-a.lo) a.hi⟩
def Interval.minIv (a b : Interval) : Interval := ⟨min a.lo b.lo, min a.hi b.hi⟩
def Interval.maxIv (a b : Interval) : Interval := ⟨max a.lo b.lo, max a.hi b.hi⟩
def Interval.join (a b : Interval) : Interval := ⟨min a.lo b.lo, max a.hi b.hi⟩
def Interval.mul (a b : Interval) : Interval :=
  let p1 := a.lo * b.lo; let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo; let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩
def intAbs (v : Int) : Int := if 0 ≤ v then v else -v

/-! ## Section 3: Soundness of Every Interval Transfer Function -/

theorem Interval.const_sound (c : Int) : (Interval.const c).contains c := by
  simp [Interval.const, Interval.contains]
theorem Interval.add_sound {a b : Interval} {x y : Int} (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x + y) := by simp only [Interval.add, Interval.contains] at *; omega
theorem Interval.sub_sound {a b : Interval} {x y : Int} (hx : a.contains x) (hy : b.contains y) :
    (a.sub b).contains (x - y) := by simp only [Interval.sub, Interval.contains] at *; omega
theorem Interval.neg_sound {a : Interval} {x : Int} (hx : a.contains x) :
    a.neg.contains (-x) := by simp only [Interval.neg, Interval.contains] at *; omega
theorem Interval.abs_sound {a : Interval} {x : Int} (hx : a.contains x) :
    a.abs.contains (intAbs x) := by
  simp only [Interval.abs, intAbs, Interval.contains] at *
  split
  · split <;> omega
  · split <;> (split <;> simp <;> omega)
theorem Interval.minIv_sound {a b : Interval} {x y : Int} (hx : a.contains x) (hy : b.contains y) :
    (a.minIv b).contains (min x y) := by simp only [Interval.minIv, Interval.contains] at *; omega
theorem Interval.maxIv_sound {a b : Interval} {x y : Int} (hx : a.contains x) (hy : b.contains y) :
    (a.maxIv b).contains (max x y) := by simp only [Interval.maxIv, Interval.contains] at *; omega
theorem Interval.join_sound_left {a b : Interval} {x : Int} (hx : a.contains x) :
    (a.join b).contains x := by simp only [Interval.join, Interval.contains] at *; omega
theorem Interval.join_sound_right {a b : Interval} {y : Int} (hy : b.contains y) :
    (a.join b).contains y := by simp only [Interval.join, Interval.contains] at *; omega

private theorem mul_between_right {lo hi x c : Int} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    min (lo * c) (hi * c) ≤ x * c ∧ x * c ≤ max (lo * c) (hi * c) := by
  by_cases hc : 0 ≤ c
  · have h1 := Int.mul_le_mul_of_nonneg_right hlo hc
    have h2 := Int.mul_le_mul_of_nonneg_right hhi hc; omega
  · have hc' : c ≤ 0 := by omega
    have h1 := Int.mul_le_mul_of_nonpos_right hlo hc'
    have h2 := Int.mul_le_mul_of_nonpos_right hhi hc'; omega

private theorem mul_between_left {c lo hi y : Int} (hlo : lo ≤ y) (hhi : y ≤ hi) :
    min (c * lo) (c * hi) ≤ c * y ∧ c * y ≤ max (c * lo) (c * hi) := by
  have h := mul_between_right (c := c) hlo hhi
  rw [Int.mul_comm lo c, Int.mul_comm hi c, Int.mul_comm y c] at h; exact h

theorem Interval.mul_sound {a b : Interval} {x y : Int} (hx : a.contains x) (hy : b.contains y) :
    (a.mul b).contains (x * y) := by
  simp only [Interval.mul, Interval.contains] at *
  have hxy := mul_between_right hx.1 hx.2 (c := y)
  have hlo := mul_between_left hy.1 hy.2 (c := a.lo)
  have hhi := mul_between_left hy.1 hy.2 (c := a.hi); omega

/-! ## Section 4: IR, Tagged BigInt Baseline, and Narrowed Unboxed i64 Semantics -/

abbrev Reg := Nat
inductive UnOp where | neg | abs deriving DecidableEq, Repr
inductive BinOp where | add | sub | mul | min | max deriving DecidableEq, Repr
inductive Instr where
  | loadConst (dst : Reg) (c : Int)
  | copy      (dst src : Reg)
  | unOp      (dst : Reg) (op : UnOp) (src : Reg)
  | binOp     (dst : Reg) (op : BinOp) (lhs rhs : Reg)
  | selectGe  (dst : Reg) (condLhs condRhs tSrc fSrc : Reg)
  | ret       (src : Reg)
  deriving DecidableEq, Repr
abbrev Prog := List Instr

def evalUnOp : UnOp → Int → Int | .neg, x => -x | .abs, x => intAbs x
def evalBinOp : BinOp → Int → Int → Int
  | .add, x, y => x + y | .sub, x, y => x - y | .mul, x, y => x * y
  | .min, x, y => min x y | .max, x, y => max x y
def absUnOp : UnOp → Interval → Interval | .neg, a => a.neg | .abs, a => a.abs
def absBinOp : BinOp → Interval → Interval → Interval
  | .add, a, b => a.add b | .sub, a, b => a.sub b | .mul, a, b => a.mul b
  | .min, a, b => a.minIv b | .max, a, b => a.maxIv b

theorem absUnOp_sound (op : UnOp) {a : Interval} {x : Int} (hx : a.contains x) :
    (absUnOp op a).contains (evalUnOp op x) := by
  cases op with | neg => exact Interval.neg_sound hx | abs => exact Interval.abs_sound hx

theorem absBinOp_sound (op : BinOp) {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (absBinOp op a b).contains (evalBinOp op x y) := by
  cases op with
  | add => exact Interval.add_sound hx hy | sub => exact Interval.sub_sound hx hy
  | mul => exact Interval.mul_sound hx hy | min => exact Interval.minIv_sound hx hy
  | max => exact Interval.maxIv_sound hx hy

inductive BigVal where | small (v : Int) | bigHeap (v : Int) deriving DecidableEq, Repr
def BigVal.val : BigVal → Int | .small v => v | .bigHeap v => v
def BigVal.box (v : Int) : BigVal := if fitsI64Bool v then .small v else .bigHeap v
theorem BigVal.box_val (v : Int) : (BigVal.box v).val = v := by unfold BigVal.box; split <;> rfl

structure ExecStats where
  slowPathChecks : Nat
  bigHeapAllocs  : Nat
  deriving DecidableEq, Repr
structure ExecOut where
  result : Option Int
  stats  : ExecStats
  deriving DecidableEq, Repr

def regSet {α : Type} (regs : Reg → α) (dst : Reg) (v : α) : Reg → α :=
  fun r => if r = dst then v else regs r

/-- Baseline BigInt interpreter: checks overflow on every arithmetic op and
    allocates a heap BigInt whenever a result falls outside signed i64. -/
def evalBigIntLoop (regs : Reg → BigVal) (stats : ExecStats) : Prog → ExecOut
  | [] => ⟨none, stats⟩
  | ins :: rest => match ins with
    | .loadConst dst c =>
      evalBigIntLoop (regSet regs dst (BigVal.box c))
        ⟨stats.slowPathChecks, stats.bigHeapAllocs + if fitsI64Bool c then 0 else 1⟩ rest
    | .copy dst src => evalBigIntLoop (regSet regs dst (regs src)) stats rest
    | .unOp dst op src =>
      let res := evalUnOp op (regs src).val
      evalBigIntLoop (regSet regs dst (BigVal.box res))
        ⟨stats.slowPathChecks + 1, stats.bigHeapAllocs + if fitsI64Bool res then 0 else 1⟩ rest
    | .binOp dst op lhs rhs =>
      let res := evalBinOp op (regs lhs).val (regs rhs).val
      evalBigIntLoop (regSet regs dst (BigVal.box res))
        ⟨stats.slowPathChecks + 1, stats.bigHeapAllocs + if fitsI64Bool res then 0 else 1⟩ rest
    | .selectGe dst cL cR tSrc fSrc =>
      let chosen := if (regs cR).val ≤ (regs cL).val then regs tSrc else regs fSrc
      evalBigIntLoop (regSet regs dst chosen) stats rest
    | .ret src => ⟨some (regs src).val, stats⟩
def evalBigInt (env : Reg → Int) (p : Prog) : ExecOut :=
  evalBigIntLoop (fun r => BigVal.box (env r)) ⟨0, 0⟩ p

/-- Narrowed unboxed i64 interpreter: native 64-bit two's-complement ops via
    `wrapI64`, zero overflow checks, and zero BigInt heap allocations. -/
def evalNarrowI64Loop (regs : Reg → Int) (stats : ExecStats) : Prog → ExecOut
  | [] => ⟨none, stats⟩
  | ins :: rest => match ins with
    | .loadConst dst c => evalNarrowI64Loop (regSet regs dst (wrapI64 c)) stats rest
    | .copy dst src => evalNarrowI64Loop (regSet regs dst (regs src)) stats rest
    | .unOp dst op src =>
      evalNarrowI64Loop (regSet regs dst (wrapI64 (evalUnOp op (regs src)))) stats rest
    | .binOp dst op lhs rhs =>
      evalNarrowI64Loop (regSet regs dst (wrapI64 (evalBinOp op (regs lhs) (regs rhs)))) stats rest
    | .selectGe dst cL cR tSrc fSrc =>
      let chosen := if regs cR ≤ regs cL then regs tSrc else regs fSrc
      evalNarrowI64Loop (regSet regs dst chosen) stats rest
    | .ret src => ⟨some (regs src), stats⟩
def evalNarrowI64 (env : Reg → Int) (p : Prog) : ExecOut :=
  evalNarrowI64Loop (fun r => wrapI64 (env r)) ⟨0, 0⟩ p

/-! ## Section 5: Static Interval Range Verifier and Narrowing Eligibility Gate -/

abbrev AbsEnv := List (Reg × Interval)
def lookupIv : AbsEnv → Reg → Option Interval
  | [], _ => none
  | (r, iv) :: rest, q => if q = r then some iv else lookupIv rest q
def updateIv (aenv : AbsEnv) (dst : Reg) (iv : Interval) : AbsEnv := (dst, iv) :: aenv
theorem lookupIv_update_eq (aenv : AbsEnv) (dst : Reg) (iv : Interval) :
    lookupIv (updateIv aenv dst iv) dst = some iv := by simp [updateIv, lookupIv]
theorem lookupIv_update_ne (aenv : AbsEnv) {dst r : Reg} (iv : Interval) (h : r ≠ dst) :
    lookupIv (updateIv aenv dst iv) r = lookupIv aenv r := by simp [updateIv, lookupIv, h]

/-- Abstract transfer + i64 fit check for one instruction (fail-closed). -/
def stepAbs (aenv : AbsEnv) (ins : Instr) : Option AbsEnv :=
  match ins with
  | .loadConst dst c =>
    let iv := Interval.const c; if iv.inI64 then some (updateIv aenv dst iv) else none
  | .copy dst src => match lookupIv aenv src with
    | some iv => if iv.inI64 then some (updateIv aenv dst iv) else none | none => none
  | .unOp dst op src => match lookupIv aenv src with
    | some iv => let out := absUnOp op iv; if out.inI64 then some (updateIv aenv dst out) else none
    | none => none
  | .binOp dst op lhs rhs => match lookupIv aenv lhs, lookupIv aenv rhs with
    | some l, some r =>
      let out := absBinOp op l r; if out.inI64 then some (updateIv aenv dst out) else none
    | _, _ => none
  | .selectGe dst cL cR tSrc fSrc =>
    match lookupIv aenv cL, lookupIv aenv cR, lookupIv aenv tSrc, lookupIv aenv fSrc with
    | some _, some _, some t, some f =>
      let out := t.join f; if out.inI64 then some (updateIv aenv dst out) else none
    | _, _, _, _ => none
  | .ret src => match lookupIv aenv src with
    | some iv => if iv.inI64 then some aenv else none | none => none

def analyzeProg (aenv : AbsEnv) : Prog → Option AbsEnv
  | [] => some aenv
  | ins :: rest => match stepAbs aenv ins with | some aenv' => analyzeProg aenv' rest | none => none
def initEnvInI64 : AbsEnv → Bool
  | [] => true
  | (_, iv) :: rest => iv.inI64 && initEnvInI64 rest
/-- Static eligibility gate for eliminating all BigInt overflow slow paths. -/
def verifyNarrowEligible (initEnv : AbsEnv) (p : Prog) : Bool :=
  initEnvInI64 initEnv && (analyzeProg initEnv p).isSome

/-! ## Section 6: Machine-Checked Soundness and Zero-Slow-Path Theorems -/

def envRefines (bRegs : Reg → BigVal) (iRegs : Reg → Int) (aenv : AbsEnv) : Prop :=
  ∀ r iv, lookupIv aenv r = some iv →
    iv.contains (bRegs r).val ∧ iRegs r = (bRegs r).val ∧ fitsI64 (bRegs r).val

private theorem envRefines_update {bRegs : Reg → BigVal} {iRegs : Reg → Int}
    {aenv : AbsEnv} (dst : Reg) {iv : Interval} {bVal : BigVal} {iVal : Int}
    (href : envRefines bRegs iRegs aenv) (hmem : iv.contains bVal.val)
    (heq : iVal = bVal.val) (hfit : fitsI64 bVal.val) :
    envRefines (regSet bRegs dst bVal) (regSet iRegs dst iVal) (updateIv aenv dst iv) := by
  intro r iv' hlk
  by_cases h : r = dst
  · subst h; rw [lookupIv_update_eq] at hlk; injection hlk with hiv; subst hiv
    simp [regSet, hmem, heq, hfit]
  · rw [lookupIv_update_ne aenv iv h] at hlk; simp [regSet, h]; exact href r iv' hlk

private theorem initEnvInI64_lookup {aenv : AbsEnv} {r : Reg} {iv : Interval}
    (hinit : initEnvInI64 aenv = true) (hlk : lookupIv aenv r = some iv) :
    iv.inI64 = true := by
  induction aenv with
  | nil => simp [lookupIv] at hlk
  | cons hd tl ih =>
    rcases hd with ⟨r0, iv0⟩
    simp only [initEnvInI64, Bool.and_eq_true] at hinit; simp only [lookupIv] at hlk
    split at hlk
    · injection hlk with heq; subst heq; exact hinit.1
    · exact ih hinit.2 hlk

theorem evalNarrowI64Loop_stats (regs : Reg → Int) (stats : ExecStats) (p : Prog) :
    (evalNarrowI64Loop regs stats p).stats = stats := by
  induction p generalizing regs with
  | nil => rfl
  | cons ins rest ih => cases ins <;> simp [evalNarrowI64Loop, ih]
theorem evalNarrowI64_zero_overhead (env : Reg → Int) (p : Prog) :
    (evalNarrowI64 env p).stats = ⟨0, 0⟩ := evalNarrowI64Loop_stats _ _ _

private theorem envRefines_box_wrap {bRegs : Reg → BigVal} {iRegs : Reg → Int}
    {aenv : AbsEnv} (dst : Reg) {iv : Interval} {v : Int}
    (href : envRefines bRegs iRegs aenv) (hfit : iv.inI64 = true) (hmem : iv.contains v) :
    fitsI64Bool v = true ∧
    envRefines (regSet bRegs dst (BigVal.box v)) (regSet iRegs dst (wrapI64 v))
      (updateIv aenv dst iv) := by
  have hvFit : fitsI64 v := Interval.inI64_sound hfit hmem
  exact ⟨(fitsI64Bool_eq_true_iff v).2 hvFit,
    envRefines_update dst href (by simpa [BigVal.box_val] using hmem)
      (by simpa [BigVal.box_val] using wrapI64_eq_self hvFit)
      (by simpa [BigVal.box_val] using hvFit)⟩

/-- Core preservation theorem: whenever `analyzeProg aenv p = some aenv'` and
    concrete states satisfy `envRefines`, unboxed i64 execution returns the
    exact same result as BigInt execution, and BigInt performs 0 heap allocs. -/
theorem narrow_loop_sound
    (p : Prog) (aenv aenv' : AbsEnv)
    (bRegs : Reg → BigVal) (iRegs : Reg → Int) (bStats iStats : ExecStats)
    (href : envRefines bRegs iRegs aenv) (hchk : analyzeProg aenv p = some aenv') :
    (evalNarrowI64Loop iRegs iStats p).result = (evalBigIntLoop bRegs bStats p).result ∧
    (evalBigIntLoop bRegs bStats p).stats.bigHeapAllocs = bStats.bigHeapAllocs := by
  induction p generalizing aenv bRegs iRegs bStats iStats with
  | nil => simp [evalNarrowI64Loop, evalBigIntLoop]
  | cons ins rest ih =>
    simp only [analyzeProg] at hchk
    cases hstep : stepAbs aenv ins with
    | none => simp [hstep] at hchk
    | some aenv1 =>
      simp only [hstep] at hchk
      cases ins with
      | loadConst dst c =>
        simp only [stepAbs] at hstep; split at hstep
        · rename_i hfit; injection hstep with h1; subst h1
          have ⟨hbool, href'⟩ := envRefines_box_wrap dst href hfit (Interval.const_sound c)
          simpa [evalNarrowI64Loop, evalBigIntLoop, hbool] using ih _ _ _ _ _ href' hchk
        · cases hstep
      | copy dst src =>
        cases hsrc : lookupIv aenv src with
        | none => simp [stepAbs, hsrc] at hstep | some iv =>
          simp only [stepAbs, hsrc] at hstep; split at hstep
          · injection hstep with h1; subst h1; have h := href src iv hsrc
            simpa [evalNarrowI64Loop, evalBigIntLoop] using
              ih _ _ _ _ _ (envRefines_update dst href h.1 h.2.1 h.2.2) hchk
          · cases hstep
      | unOp dst op src =>
        cases hsrc : lookupIv aenv src with
        | none => simp [stepAbs, hsrc] at hstep | some iv =>
          simp only [stepAbs, hsrc] at hstep; split at hstep
          · rename_i hfit; injection hstep with h1; subst h1; have h := href src iv hsrc
            have ⟨hbool, href'⟩ := envRefines_box_wrap dst href hfit (absUnOp_sound op h.1)
            simpa [evalNarrowI64Loop, evalBigIntLoop, h.2.1, hbool] using ih _ _ _ _ _ href' hchk
          · cases hstep
      | binOp dst op lhs rhs =>
        cases hlhs : lookupIv aenv lhs with
        | none => simp [stepAbs, hlhs] at hstep | some lIv =>
          cases hrhs : lookupIv aenv rhs with
          | none => simp [stepAbs, hlhs, hrhs] at hstep | some rIv =>
            simp only [stepAbs, hlhs, hrhs] at hstep; split at hstep
            · rename_i hfit; injection hstep with h1; subst h1
              have hl := href lhs lIv hlhs; have hr := href rhs rIv hrhs
              have ⟨hbool, href'⟩ :=
                envRefines_box_wrap dst href hfit (absBinOp_sound op hl.1 hr.1)
              simpa [evalNarrowI64Loop, evalBigIntLoop, hl.2.1, hr.2.1, hbool] using
                ih _ _ _ _ _ href' hchk
            · cases hstep
      | selectGe dst cL cR tSrc fSrc =>
        cases hcL : lookupIv aenv cL with
        | none => simp [stepAbs, hcL] at hstep | some cLIv =>
          cases hcR : lookupIv aenv cR with
          | none => simp [stepAbs, hcL, hcR] at hstep | some cRIv =>
            cases ht : lookupIv aenv tSrc with
            | none => simp [stepAbs, hcL, hcR, ht] at hstep | some tIv =>
              cases hf : lookupIv aenv fSrc with
              | none => simp [stepAbs, hcL, hcR, ht, hf] at hstep | some fIv =>
                simp only [stepAbs, hcL, hcR, ht, hf] at hstep; split at hstep
                · rename_i hfit; injection hstep with h1; subst h1
                  have hL := href cL cLIv hcL; have hR := href cR cRIv hcR
                  have hT := href tSrc tIv ht; have hF := href fSrc fIv hf
                  by_cases hcmp : (bRegs cR).val ≤ (bRegs cL).val
                  · have hcmpI : iRegs cR ≤ iRegs cL := by rw [hR.2.1, hL.2.1]; exact hcmp
                    have hmem := Interval.join_sound_left (b := fIv) hT.1
                    have href' := envRefines_update dst href hmem hT.2.1 (Interval.inI64_sound hfit hmem)
                    simpa [evalNarrowI64Loop, evalBigIntLoop, hcmp, hcmpI] using ih _ _ _ _ _ href' hchk
                  · have hcmpI : ¬ (iRegs cR ≤ iRegs cL) := by rw [hR.2.1, hL.2.1]; exact hcmp
                    have hmem := Interval.join_sound_right (a := tIv) hF.1
                    have href' := envRefines_update dst href hmem hF.2.1 (Interval.inI64_sound hfit hmem)
                    simpa [evalNarrowI64Loop, evalBigIntLoop, hcmp, hcmpI] using ih _ _ _ _ _ href' hchk
                · cases hstep
      | ret src =>
        cases hsrc : lookupIv aenv src with
        | none => simp [stepAbs, hsrc] at hstep | some iv =>
          simp only [stepAbs, hsrc] at hstep; split at hstep
          · have h := href src iv hsrc; simp [evalNarrowI64Loop, evalBigIntLoop, h.2.1]
          · cases hstep

/-- Main Theorem: Static interval eligibility implies exact mathematical parity
    between unboxed i64 and BigInt execution, 0 slow-path checks, and 0 heap
    BigInt allocations. -/
theorem narrow_prog_semantic_equiv
    (initEnv : AbsEnv) (p : Prog) (env : Reg → Int)
    (hinput : ∀ r iv, lookupIv initEnv r = some iv → iv.contains (env r))
    (helig : verifyNarrowEligible initEnv p = true) :
    (evalNarrowI64 env p).result = (evalBigInt env p).result ∧
    (evalNarrowI64 env p).stats.slowPathChecks = 0 ∧
    (evalNarrowI64 env p).stats.bigHeapAllocs = 0 ∧
    (evalBigInt env p).stats.bigHeapAllocs = 0 := by
  unfold verifyNarrowEligible at helig
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at helig
  rcases helig with ⟨hinit, aenv', hana⟩
  have href : envRefines (fun r => BigVal.box (env r)) (fun r => wrapI64 (env r)) initEnv := by
    intro r iv hlk; have hmem := hinput r iv hlk
    have hfit := Interval.inI64_sound (initEnvInI64_lookup hinit hlk) hmem
    exact ⟨by simpa [BigVal.box_val] using hmem,
      by simpa [BigVal.box_val] using wrapI64_eq_self hfit,
      by simpa [BigVal.box_val] using hfit⟩
  have hmain := narrow_loop_sound p initEnv aenv' _ _ ⟨0, 0⟩ ⟨0, 0⟩ href hana
  have hzero := evalNarrowI64_zero_overhead env p
  exact ⟨hmain.1, by simp [hzero], by simp [hzero], hmain.2⟩

/-! ## Section 7: Positive Witnesses and Fail-Closed Negative Controls -/

def posEnv1 : AbsEnv := [(0, ⟨-1000000, 1000000⟩), (1, ⟨-1000000, 1000000⟩)]
def posProg1 : Prog :=
  [.binOp 2 .mul 0 1, .binOp 3 .add 2 0, .binOp 4 .sub 3 1,
   .unOp 5 .abs 4, .selectGe 6 0 1 4 5, .ret 6]
theorem witness_pos1_eligible : verifyNarrowEligible posEnv1 posProg1 = true := by decide
theorem witness_pos1_parity_and_elision :
    let env : Reg → Int := fun r => if r = 0 then -750000 else if r = 1 then 500000 else 0
    (evalNarrowI64 env posProg1).result = some 375001250000 ∧
    (evalBigInt env posProg1).result = some 375001250000 ∧
    (evalNarrowI64 env posProg1).stats.slowPathChecks = 0 ∧
    (evalBigInt env posProg1).stats.slowPathChecks = 4 ∧
    (evalBigInt env posProg1).stats.bigHeapAllocs = 0 := by decide

def posEnvBoundary : AbsEnv := [(0, ⟨I64_MIN + 1, I64_MAX⟩), (1, ⟨-1, 0⟩)]
def posProgBoundary : Prog := [.binOp 2 .add 0 1, .ret 2]
theorem witness_pos2_boundary_eligible : verifyNarrowEligible posEnvBoundary posProgBoundary = true := by decide

def negEnvAddOvf : AbsEnv := [(0, ⟨0, I64_MAX⟩), (1, ⟨1, 1⟩)]
def negProgAddOvf : Prog := [.binOp 2 .add 0 1, .ret 2]
theorem control_neg1_add_overflow_rejected : verifyNarrowEligible negEnvAddOvf negProgAddOvf = false := by decide
theorem control_neg1_forced_narrow_diverges :
    let env : Reg → Int := fun r => if r = 0 then I64_MAX else if r = 1 then 1 else 0
    (evalBigInt env negProgAddOvf).result = some 9223372036854775808 ∧
    (evalBigInt env negProgAddOvf).stats.bigHeapAllocs = 1 ∧
    (evalNarrowI64 env negProgAddOvf).result = some (-9223372036854775808) := by decide

def negEnvNegMin : AbsEnv := [(0, ⟨I64_MIN, I64_MIN⟩)]
def negProgNegMin : Prog := [.unOp 1 .neg 0, .ret 1]
theorem control_neg2_neg_i64_min_rejected : verifyNarrowEligible negEnvNegMin negProgNegMin = false := by decide

def negEnvMidOvf : AbsEnv := [(0, ⟨0, 4000000000⟩)]
def negProgMidOvf : Prog := [.binOp 1 .mul 0 0, .binOp 2 .sub 1 1, .ret 2]
theorem control_neg3_intermediate_mul_overflow_rejected : verifyNarrowEligible negEnvMidOvf negProgMidOvf = false := by decide

def negEnvUnknown : AbsEnv := [(0, ⟨-10, 10⟩)]
def negProgUnknown : Prog := [.binOp 2 .add 0 1, .ret 2]
theorem control_neg4_unknown_input_rejected : verifyNarrowEligible negEnvUnknown negProgUnknown = false := by decide

end ZedVerify.OptBigIntRangeNarrowToI64Sound
