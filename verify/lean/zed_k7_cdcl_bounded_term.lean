/-
  Zero-Trust Lean 4 Formal Proof:
  Bounded-Conflict CDCL SAT-Sweep & Miter FEC Termination and Soundness
  Repository : ZedPL/zedc (Kintex-7 backend formal verification)
  Module     : verify/lean/zed_k7_cdcl_bounded_term.lean
  Toolchain  : Lean 4.36.0 (core `Init` only; zero Mathlib)
  Zero-Trust : ZERO `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, ZERO warnings.
-/
namespace ZedK7CdclBoundedTerm

/-! ## 1. Propositional Logic, CNF, Entailment, & Resolution -/

structure Lit where
  var : Nat
  pol : Bool
  deriving DecidableEq, Repr

def Lit.neg (l : Lit) : Lit := { var := l.var, pol := !l.pol }
abbrev Clause := List Lit
abbrev Cnf    := List Clause
abbrev Model  := Nat → Bool
abbrev Trail  := List Lit
def evalLit (m : Model) (l : Lit) : Bool := (m l.var) == l.pol
def evalClause (m : Model) (c : Clause) : Bool := c.any (evalLit m)
def evalCnf (m : Model) (f : Cnf) : Bool := f.all (evalClause m)
def Unsat (f : Cnf) : Prop := ∀ m : Model, evalCnf m f = false
def Entails (f : Cnf) (c : Clause) : Prop := ∀ m : Model, evalCnf m f = true → evalClause m c = true

theorem evalLit_neg (m : Model) (l : Lit) : evalLit m l.neg = !evalLit m l := by
  unfold evalLit Lit.neg; cases m l.var <;> cases l.pol <;> rfl

theorem evalClause_append (m : Model) (c1 c2 : Clause) :
    evalClause m (c1 ++ c2) = (evalClause m c1 || evalClause m c2) := by
  induction c1 with | nil => rfl | cons _ _ _ => simp [evalClause, Bool.or_assoc]

theorem evalCnf_append (m : Model) (f1 f2 : Cnf) :
    evalCnf m (f1 ++ f2) = (evalCnf m f1 && evalCnf m f2) := by
  induction f1 with | nil => rfl | cons _ _ _ => simp [evalCnf, Bool.and_assoc]

theorem evalCnf_mem {m : Model} {f : Cnf} {c : Clause}
    (hf : evalCnf m f = true) (hc : c ∈ f) : evalClause m c = true :=
  List.all_eq_true.mp hf c hc

theorem entails_append_preserves (f extra : Cnf) (h : ∀ c ∈ extra, Entails f c) (m : Model) :
    evalCnf m (extra ++ f) = evalCnf m f := by
  induction extra with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp); have hcs : ∀ c' ∈ cs, Entails f c' := fun c' hc' => h c' (by simp [hc'])
    rw [List.cons_append]; change (evalClause m c && evalCnf m (cs ++ f)) = evalCnf m f
    rw [ih hcs]; cases hf : evalCnf m f
    · simp
    · simp [hc m hf]

theorem resolution_sound (f : Cnf) (l : Lit) (c1 c2 : Clause)
    (h1 : Entails f (l :: c1)) (h2 : Entails f (l.neg :: c2)) : Entails f (c1 ++ c2) := by
  intro m hm; have e1 := h1 m hm; have e2 := h2 m hm
  change (evalLit m l || evalClause m c1) = true at e1
  change (evalLit m l.neg || evalClause m c2) = true at e2
  rw [evalLit_neg] at e2; rw [evalClause_append]; cases hl : evalLit m l <;> simp_all

/-! ## 2. Partial Trail, BCP Unit Propagation, & Conflict Clause Entailment -/

def ModelExtends (m : Model) (t : Trail) : Prop := ∀ l ∈ t, evalLit m l = true
def trailToModel (t : Trail) : Model := fun v =>
  match t.find? (fun l => l.var == v) with | some l => l.pol | none => false
def falsifiesLit (t : Trail) (l : Lit) : Bool := t.any (fun a => a.var == l.var && a.pol != l.pol)
def satisfiesLit (t : Trail) (l : Lit) : Bool := t.any (fun a => a.var == l.var && a.pol == l.pol)
def falsifiesClause (t : Trail) (c : Clause) : Bool := c.all (falsifiesLit t)
def hasConflict (f : Cnf) (t : Trail) : Bool := f.any (falsifiesClause t)
def isAssigned (t : Trail) (v : Nat) : Bool := t.any (fun a => a.var == v)

theorem falsifiesLit_sound {m : Model} {t : Trail} {l : Lit}
    (hext : ModelExtends m t) (hfal : falsifiesLit t l = true) : evalLit m l = false := by
  rcases List.any_eq_true.mp hfal with ⟨a, ha_mem, ha_eq⟩
  have hma := hext a ha_mem; have hand := (Bool.and_eq_true _ _).mp ha_eq
  have hvar : a.var = l.var := beq_iff_eq.mp hand.1
  unfold evalLit at hma ⊢; rw [← hvar]
  cases hmv : m a.var <;> cases hap : a.pol <;> cases hlp : l.pol <;> simp_all

theorem falsifiesClause_sound {m : Model} {t : Trail} {c : Clause}
    (hext : ModelExtends m t) (hfal : falsifiesClause t c = true) : evalClause m c = false := by
  unfold evalClause; cases h : c.any (evalLit m)
  · rfl
  · rcases List.any_eq_true.mp h with ⟨l, hl_mem, hl_true⟩
    rw [falsifiesLit_sound hext (List.all_eq_true.mp hfal l hl_mem)] at hl_true; contradiction

theorem hasConflict_unsat_under_trail {m : Model} {f : Cnf} {t : Trail}
    (hext : ModelExtends m t) (hconf : hasConflict f t = true) : evalCnf m f = false := by
  rcases List.any_eq_true.mp hconf with ⟨c, hc_mem, hc_fal⟩
  cases hf : evalCnf m f
  · rfl
  · have hct := evalCnf_mem hf hc_mem; rw [falsifiesClause_sound hext hc_fal] at hct; contradiction

def findUnitInClause (t : Trail) (c : Clause) : Option Lit :=
  if c.any (satisfiesLit t) then none
  else match c.filter (fun l => !falsifiesLit t l) with | [u] => some u | _ => none

def findUnit (f : Cnf) (t : Trail) : Option Lit := f.findSome? (findUnitInClause t)

theorem findUnitInClause_sound {m : Model} {t : Trail} {c : Clause} {u : Lit}
    (hext : ModelExtends m t) (hc : evalClause m c = true)
    (hu : findUnitInClause t c = some u) : evalLit m u = true := by
  unfold findUnitInClause at hu; split at hu
  · contradiction
  · split at hu
    · rename_i u' hfilt
      have hu_eq : u' = u := Option.some.inj hu; subst hu_eq
      rcases List.any_eq_true.mp hc with ⟨l, hl_mem, hl_true⟩
      have hnotfal : falsifiesLit t l = false := by
        cases hf : falsifiesLit t l
        · rfl
        · have := falsifiesLit_sound hext hf; rw [this] at hl_true; contradiction
      have hl_in : l ∈ c.filter (fun l => !falsifiesLit t l) := List.mem_filter.mpr ⟨hl_mem, by simp [hnotfal]⟩
      rw [hfilt] at hl_in; rw [← List.mem_singleton.mp hl_in]; exact hl_true
    · contradiction

theorem findUnit_sound {m : Model} {f : Cnf} {t : Trail} {u : Lit}
    (hext : ModelExtends m t) (hf : evalCnf m f = true)
    (hu : findUnit f t = some u) : evalLit m u = true := by
  rcases List.findSome?_eq_some_iff.mp hu with ⟨_, c, _, rfl, hc_unit, _⟩
  exact findUnitInClause_sound hext (evalCnf_mem hf (by simp)) hc_unit

/-- Deterministic bounded Boolean Constraint Propagation (BCP). -/
def bcp : Nat → Cnf → Trail → Trail × Bool
  | 0, f, t => (t, hasConflict f t)
  | fuel + 1, f, t =>
    if hasConflict f t then (t, true)
    else match findUnit f t with | some u => bcp fuel f (u :: t) | none => (t, false)

theorem bcp_sound {m : Model} {f : Cnf} :
    ∀ (fuel : Nat) (t : Trail), evalCnf m f = true → ModelExtends m t →
      (bcp fuel f t).2 = false ∧ ModelExtends m (bcp fuel f t).1 := by
  intro fuel; induction fuel with
  | zero =>
    intro t hf hext; simp only [bcp]; cases hconf : hasConflict f t
    · exact ⟨rfl, hext⟩
    · have := hasConflict_unsat_under_trail hext hconf; rw [hf] at this; contradiction
  | succ _ ih =>
    intro t hf hext; simp only [bcp]; split
    · rename_i hconf; have := hasConflict_unsat_under_trail hext hconf; rw [hf] at this; contradiction
    · cases hu : findUnit f t with
      | none => exact ⟨rfl, hext⟩
      | some u =>
        have hmu := findUnit_sound hext hf hu
        refine ih (u :: t) hf fun l hl => ?_
        cases List.mem_cons.mp hl with | inl hlu => rw [hlu]; exact hmu | inr hlt => exact hext l hlt

theorem bcp_conflict_entails_negTrail {f : Cnf} (fuel : Nat) (t : Trail)
    (hconf : (bcp fuel f t).2 = true) : Entails f (t.map Lit.neg) := by
  intro m hm; cases hcl : evalClause m (t.map Lit.neg)
  · exfalso
    have hext : ModelExtends m t := fun l hl => by
      have hneg_false : evalLit m l.neg = false := by
        cases hlv : evalLit m l.neg
        · rfl
        · have : (t.map Lit.neg).any (evalLit m) = true := List.any_eq_true.mpr ⟨l.neg, List.mem_map_of_mem hl, hlv⟩
          unfold evalClause at hcl; rw [this] at hcl; contradiction
      rw [evalLit_neg] at hneg_false; cases hlv : evalLit m l <;> simp_all
    have hok := (bcp_sound fuel t hm hext).1; rw [hok] at hconf; contradiction
  · rfl

/-! ## 3. Conflict-Budgeted CDCL Search & Strict Termination -/

inductive CdclStatus where | sat (witness : Trail) | unsat | budgetExceeded deriving DecidableEq, Repr

structure CdclResult where
  status    : CdclStatus
  conflicts : Nat
  learned   : Cnf
  deriving DecidableEq, Repr

/-- Deterministic conflict-budgeted CDCL search with BCP and learned-clause propagation. -/
def cdclSearch (bcpFuel : Nat) : List Nat → Cnf → Trail → Nat → CdclResult
  | vars, f, t, rem =>
    let prop := bcp bcpFuel f t
    if prop.2 then
      if rem == 0 then { status := .budgetExceeded, conflicts := 0, learned := [] }
      else { status := .unsat, conflicts := 1, learned := [t.map Lit.neg] }
    else match vars with
      | [] =>
        if evalCnf (trailToModel prop.1) f then { status := .sat prop.1, conflicts := 0, learned := [] }
        else { status := .budgetExceeded, conflicts := 0, learned := [] }
      | v :: rest =>
        if isAssigned prop.1 v then cdclSearch bcpFuel rest f prop.1 rem
        else
          let r1 := cdclSearch bcpFuel rest f ({ var := v, pol := true } :: prop.1) rem
          match r1.status with
          | .sat w          => { status := .sat w, conflicts := r1.conflicts, learned := r1.learned }
          | .budgetExceeded => { status := .budgetExceeded, conflicts := r1.conflicts, learned := r1.learned }
          | .unsat =>
            let r2 := cdclSearch bcpFuel rest (r1.learned ++ f)
                        ({ var := v, pol := false } :: prop.1) (rem - r1.conflicts)
            { status := r2.status, conflicts := r1.conflicts + r2.conflicts, learned := r2.learned ++ r1.learned }

def cdclSolve (budget : Nat) (vars : List Nat) (f : Cnf) : CdclResult :=
  cdclSearch (vars.length + 1) vars f [] budget

private theorem cdcl_conflict_branch_ok {bcpFuel : Nat} {f : Cnf} {t : Trail} {rem : Nat}
    (hconf : (bcp bcpFuel f t).2 = true) :
    let res : CdclResult :=
      if rem == 0 then { status := .budgetExceeded, conflicts := 0, learned := [] }
      else { status := .unsat, conflicts := 1, learned := [t.map Lit.neg] }
    res.conflicts ≤ rem ∧ (∀ c ∈ res.learned, Entails f c) ∧
    (res.status = .unsat → ∀ m : Model, ModelExtends m t → evalCnf m f = false) ∧
    (∀ w, res.status = .sat w → evalCnf (trailToModel w) f = true) := by
  dsimp only; split
  · exact ⟨Nat.zero_le _, by simp, by intro h; contradiction, by intro _ h; contradiction⟩
  · rename_i hne
    refine ⟨Nat.pos_of_ne_zero (fun hz => by subst hz; exact hne rfl), ?_, ?_, by intro _ h; contradiction⟩
    · intro c hc; rw [List.mem_singleton.mp hc]; exact bcp_conflict_entails_negTrail bcpFuel t hconf
    · intro _ m hext; cases hm : evalCnf m f
      · rfl
      · have hok := (bcp_sound bcpFuel t hm hext).1; rw [hok] at hconf; contradiction

theorem cdclSearch_invariants (bcpFuel : Nat) :
    ∀ (vars : List Nat) (f : Cnf) (t : Trail) (rem : Nat),
      let res := cdclSearch bcpFuel vars f t rem
      res.conflicts ≤ rem ∧ (∀ c ∈ res.learned, Entails f c) ∧
      (res.status = .unsat → ∀ m : Model, ModelExtends m t → evalCnf m f = false) ∧
      (∀ w, res.status = .sat w → evalCnf (trailToModel w) f = true) := by
  intro vars; induction vars with
  | nil =>
    intro f t rem; unfold cdclSearch; dsimp only; split
    · rename_i hconf; exact cdcl_conflict_branch_ok hconf
    · split
      · rename_i hsat; exact ⟨Nat.zero_le _, by simp, by intro h; contradiction, by intro w hw; cases hw; exact hsat⟩
      · exact ⟨Nat.zero_le _, by simp, by intro h; contradiction, by intro _ h; contradiction⟩
  | cons v rest ih =>
    intro f t rem; unfold cdclSearch; dsimp only; split
    · rename_i hconf; exact cdcl_conflict_branch_ok hconf
    · split
      · have ⟨hC, hL, hU, hS⟩ := ih f (bcp bcpFuel f t).1 rem
        refine ⟨hC, hL, fun hunsat m hext => ?_, hS⟩
        cases hm : evalCnf m f
        · rfl
        · have := hU hunsat m (bcp_sound bcpFuel t hm hext).2; rw [hm] at this; contradiction
      · have ⟨hC1, hL1, hU1, hS1⟩ := ih f ({ var := v, pol := true } :: (bcp bcpFuel f t).1) rem
        generalize hr1 : cdclSearch bcpFuel rest f ({ var := v, pol := true } :: (bcp bcpFuel f t).1) rem = r1 at hC1 hL1 hU1 hS1 ⊢
        cases hs1 : r1.status with
        | sat w => exact ⟨hC1, hL1, by intro h; contradiction, by intro w' hw'; cases hw'; exact hS1 w hs1⟩
        | budgetExceeded => exact ⟨hC1, hL1, by intro h; contradiction, by intro _ h; contradiction⟩
        | unsat =>
          have hpres : ∀ m, evalCnf m (r1.learned ++ f) = evalCnf m f := entails_append_preserves f r1.learned hL1
          have ⟨hC2, hL2, hU2, hS2⟩ := ih (r1.learned ++ f) ({ var := v, pol := false } :: (bcp bcpFuel f t).1) (rem - r1.conflicts)
          generalize hr2 : cdclSearch bcpFuel rest (r1.learned ++ f) ({ var := v, pol := false } :: (bcp bcpFuel f t).1) (rem - r1.conflicts) = r2 at hC2 hL2 hU2 hS2 ⊢
          refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩
          · intro c hc; cases List.mem_append.mp hc with
            | inl hc2 => intro m hm; exact hL2 c hc2 m (by rw [hpres m]; exact hm)
            | inr hc1 => exact hL1 c hc1
          · intro hunsat2 m hext; cases hm : evalCnf m f
            · rfl
            · have hext' := (bcp_sound bcpFuel t hm hext).2
              cases hmv : m v
              · have hext_f : ModelExtends m ({ var := v, pol := false } :: (bcp bcpFuel f t).1) := fun l hl => by
                  cases List.mem_cons.mp hl with | inl heq => rw [heq]; unfold evalLit; simp [hmv] | inr hmem => exact hext' l hmem
                have hf2 := hU2 hunsat2 m hext_f; rw [hpres m, hm] at hf2; contradiction
              · have hext_t : ModelExtends m ({ var := v, pol := true } :: (bcp bcpFuel f t).1) := fun l hl => by
                  cases List.mem_cons.mp hl with | inl heq => rw [heq]; unfold evalLit; simp [hmv] | inr hmem => exact hext' l hmem
                have hf1 := hU1 hs1 m hext_t; rw [hm] at hf1; contradiction
          · intro w hw; have hsat2 := hS2 w hw; rw [hpres] at hsat2; exact hsat2

theorem cdclSolve_terminates_within_budget (budget : Nat) (vars : List Nat) (f : Cnf) :
    (cdclSolve budget vars f).conflicts ≤ budget := (cdclSearch_invariants (vars.length + 1) vars f [] budget).1

theorem cdclSolve_unsat_sound {budget : Nat} {vars : List Nat} {f : Cnf}
    (h : (cdclSolve budget vars f).status = .unsat) : Unsat f := fun m =>
  (cdclSearch_invariants (vars.length + 1) vars f [] budget).2.2.1 h m (fun _ hl => by cases hl)

theorem cdclSolve_sat_sound {budget : Nat} {vars : List Nat} {f : Cnf} {w : Trail}
    (h : (cdclSolve budget vars f).status = .sat w) : evalCnf (trailToModel w) f = true :=
  (cdclSearch_invariants (vars.length + 1) vars f [] budget).2.2.2 w h

theorem cdclSolve_learned_entailed (budget : Nat) (vars : List Nat) (f : Cnf) :
    ∀ c ∈ (cdclSolve budget vars f).learned, Entails f c :=
  (cdclSearch_invariants (vars.length + 1) vars f [] budget).2.1

/-! ## 4. Kintex-7 Combinational Circuits, XOR Miter, SAT-Sweep & Multi-Cut FEC -/

inductive Circuit where
  | const (b : Bool) | input (idx : Nat) | not (a : Circuit) | and (a b : Circuit)
  | xor (a b : Circuit) | mux (sel hi lo : Circuit) | lut6 (init : Nat) (i0 i1 i2 i3 i4 i5 : Circuit)

def evalCircuit (env : Nat → Bool) : Circuit → Bool
  | .const b => b | .input i => env i | .not a => !evalCircuit env a
  | .and a b => evalCircuit env a && evalCircuit env b | .xor a b => evalCircuit env a != evalCircuit env b
  | .mux s h l => if evalCircuit env s then evalCircuit env h else evalCircuit env l
  | .lut6 init i0 i1 i2 i3 i4 i5 =>
    let idx := (if evalCircuit env i0 then 1 else 0) + (if evalCircuit env i1 then 2 else 0) +
               (if evalCircuit env i2 then 4 else 0) + (if evalCircuit env i3 then 8 else 0) +
               (if evalCircuit env i4 then 16 else 0) + (if evalCircuit env i5 then 32 else 0)
    ((init >>> idx) &&& 1) == 1

def CircuitEquiv (c1 c2 : Circuit) : Prop := ∀ env : Nat → Bool, evalCircuit env c1 = evalCircuit env c2
def xorMiterClauses (v1 v2 : Nat) : Cnf :=
  [[{ var := v1, pol := true }, { var := v2, pol := true }], [{ var := v1, pol := false }, { var := v2, pol := false }]]

theorem evalCnf_xorMiterClauses (m : Model) (v1 v2 : Nat) :
    evalCnf m (xorMiterClauses v1 v2) = true ↔ m v1 ≠ m v2 := by
  unfold xorMiterClauses evalCnf evalClause evalLit; cases h1 : m v1 <;> cases h2 : m v2 <;> simp [h1, h2]

def JointlyEncodes (c1 c2 : Circuit) (v1 v2 : Nat) (baseCnf : Cnf) : Prop :=
  ∀ env : Nat → Bool, ∃ m : Model, evalCnf m baseCnf = true ∧ m v1 = evalCircuit env c1 ∧ m v2 = evalCircuit env c2

inductive FecVerdict where | provedEquiv | counterexample (witness : Trail) | budgetExceeded deriving DecidableEq, Repr
inductive SweepAction where | mergeNodes | keepSeparateCounterexample (witness : Trail) | keepSeparateBudgetExceeded deriving DecidableEq, Repr

def runMiterFec (budget : Nat) (vars : List Nat) (v1 v2 : Nat) (baseCnf : Cnf) : FecVerdict × Nat :=
  let res := cdclSolve budget vars (xorMiterClauses v1 v2 ++ baseCnf)
  match res.status with
  | .unsat => (.provedEquiv, res.conflicts) | .sat w => (.counterexample w, res.conflicts)
  | .budgetExceeded => (.budgetExceeded, res.conflicts)

def runSatSweepStep (budget : Nat) (vars : List Nat) (v1 v2 : Nat) (baseCnf : Cnf) : SweepAction × Nat :=
  let res := cdclSolve budget vars (xorMiterClauses v1 v2 ++ baseCnf)
  match res.status with
  | .unsat => (.mergeNodes, res.conflicts) | .sat w => (.keepSeparateCounterexample w, res.conflicts)
  | .budgetExceeded => (.keepSeparateBudgetExceeded, res.conflicts)

theorem miter_unsat_implies_equiv {c1 c2 : Circuit} {v1 v2 : Nat} {baseCnf : Cnf}
    (henc : JointlyEncodes c1 c2 v1 v2 baseCnf) (hunsat : Unsat (xorMiterClauses v1 v2 ++ baseCnf)) : CircuitEquiv c1 c2 := by
  intro env; rcases henc env with ⟨m, hm_base, hv1, hv2⟩
  by_cases hne : evalCircuit env c1 = evalCircuit env c2
  · exact hne
  · have hxor := (evalCnf_xorMiterClauses m v1 v2).mpr (by rw [hv1, hv2]; exact hne)
    have hboth : evalCnf m (xorMiterClauses v1 v2 ++ baseCnf) = true := by rw [evalCnf_append, hxor, hm_base]; rfl
    have hcontra := hunsat m; rw [hboth] at hcontra; contradiction

theorem runMiterFec_sound_and_bounded
    {budget : Nat} {vars : List Nat} {c1 c2 : Circuit} {v1 v2 : Nat} {baseCnf : Cnf}
    (henc : JointlyEncodes c1 c2 v1 v2 baseCnf) :
    (runMiterFec budget vars v1 v2 baseCnf).2 ≤ budget ∧
    ((runMiterFec budget vars v1 v2 baseCnf).1 = .provedEquiv → CircuitEquiv c1 c2) ∧
    ((cdclSolve budget vars (xorMiterClauses v1 v2 ++ baseCnf)).status = .budgetExceeded →
      (runMiterFec budget vars v1 v2 baseCnf).1 = .budgetExceeded ∧ (runMiterFec budget vars v1 v2 baseCnf).1 ≠ .provedEquiv) := by
  unfold runMiterFec; dsimp only
  have hle := cdclSolve_terminates_within_budget budget vars (xorMiterClauses v1 v2 ++ baseCnf)
  cases hs : (cdclSolve budget vars (xorMiterClauses v1 v2 ++ baseCnf)).status with
  | unsat => exact ⟨hle, fun _ => miter_unsat_implies_equiv henc (cdclSolve_unsat_sound hs), by intro h; contradiction⟩
  | sat w => exact ⟨hle, by intro h; contradiction, by intro h; contradiction⟩
  | budgetExceeded => exact ⟨hle, by intro h; contradiction, fun _ => ⟨rfl, fun h => by cases h⟩⟩

theorem runSatSweepStep_budgetExceeded_fails_closed
    (budget : Nat) (vars : List Nat) (v1 v2 : Nat) (baseCnf : Cnf)
    (hb : (cdclSolve budget vars (xorMiterClauses v1 v2 ++ baseCnf)).status = .budgetExceeded) :
    (runSatSweepStep budget vars v1 v2 baseCnf).1 = .keepSeparateBudgetExceeded ∧
    (runSatSweepStep budget vars v1 v2 baseCnf).1 ≠ .mergeNodes := by
  unfold runSatSweepStep; dsimp only; rw [hb]; exact ⟨rfl, fun h => by cases h⟩

/-! ## 5. Multi-Cut Total-Budgeted Miter FEC -/

structure MiterCut where
  vars    : List Nat
  v1      : Nat
  v2      : Nat
  baseCnf : Cnf

def runMultiCutFec (cutBudget : Nat) : Nat → List MiterCut → FecVerdict × Nat
  | _, [] => (.provedEquiv, 0)
  | remTotal, cut :: rest =>
    let step := runMiterFec (Nat.min cutBudget remTotal) cut.vars cut.v1 cut.v2 cut.baseCnf
    match step.1 with
    | .provedEquiv => let tail := runMultiCutFec cutBudget (remTotal - step.2) rest; (tail.1, step.2 + tail.2)
    | .counterexample w => (.counterexample w, step.2) | .budgetExceeded => (.budgetExceeded, step.2)

theorem runMultiCutFec_conflicts_le_total (cutBudget : Nat) :
    ∀ (totalBudget : Nat) (cuts : List MiterCut), (runMultiCutFec cutBudget totalBudget cuts).2 ≤ totalBudget := by
  intro totalBudget cuts; induction cuts generalizing totalBudget with
  | nil => exact Nat.zero_le _
  | cons cut rest ih =>
    unfold runMultiCutFec; dsimp only
    have hstep : (runMiterFec (Nat.min cutBudget totalBudget) cut.vars cut.v1 cut.v2 cut.baseCnf).2
        ≤ Nat.min cutBudget totalBudget := by
      unfold runMiterFec; dsimp only
      have hle := cdclSolve_terminates_within_budget (Nat.min cutBudget totalBudget) cut.vars (xorMiterClauses cut.v1 cut.v2 ++ cut.baseCnf)
      cases (cdclSolve (Nat.min cutBudget totalBudget) cut.vars (xorMiterClauses cut.v1 cut.v2 ++ cut.baseCnf)).status <;> exact hle
    have hmin : Nat.min cutBudget totalBudget ≤ totalBudget := Nat.min_le_right _ _
    cases (runMiterFec (Nat.min cutBudget totalBudget) cut.vars cut.v1 cut.v2 cut.baseCnf).1 with
    | provedEquiv => have htail := ih (totalBudget - (runMiterFec (Nat.min cutBudget totalBudget) cut.vars cut.v1 cut.v2 cut.baseCnf).2); dsimp only; omega
    | counterexample _ => exact Nat.le_trans hstep hmin
    | budgetExceeded => exact Nat.le_trans hstep hmin

/-! ## 6. Positive Witnesses & Negative-Control Counterexamples -/

private def demorganBaseCnf : Cnf :=
  [[{ var := 0, pol := true }, { var := 2, pol := true }], [{ var := 1, pol := true }, { var := 2, pol := true }],
   [{ var := 0, pol := false }, { var := 1, pol := false }, { var := 2, pol := false }],
   [{ var := 0, pol := true }, { var := 3, pol := true }], [{ var := 1, pol := true }, { var := 3, pol := true }],
   [{ var := 0, pol := false }, { var := 1, pol := false }, { var := 3, pol := false }]]

private def ineqBaseCnf : Cnf :=
  [[{ var := 2, pol := false }, { var := 0, pol := true }], [{ var := 2, pol := false }, { var := 1, pol := true }],
   [{ var := 0, pol := false }, { var := 1, pol := false }, { var := 2, pol := true }],
   [{ var := 0, pol := false }, { var := 1, pol := false }, { var := 3, pol := false }],
   [{ var := 0, pol := true }, { var := 1, pol := true }, { var := 3, pol := false }],
   [{ var := 0, pol := false }, { var := 1, pol := true }, { var := 3, pol := true }],
   [{ var := 0, pol := true }, { var := 1, pol := false }, { var := 3, pol := true }]]

theorem witness_demorgan_provedEquiv :
    (runMiterFec 4 [0, 1, 2, 3] 2 3 demorganBaseCnf).1 = .provedEquiv ∧
    (runMiterFec 4 [0, 1, 2, 3] 2 3 demorganBaseCnf).2 ≤ 4 := by decide

theorem witness_and_vs_xor_counterexample :
    ∃ w, (runMiterFec 4 [0, 1, 2, 3] 2 3 ineqBaseCnf).1 = .counterexample w ∧
      evalCnf (trailToModel w) (xorMiterClauses 2 3 ++ ineqBaseCnf) = true :=
  ⟨[{ var := 3, pol := false }, { var := 2, pol := true }, { var := 1, pol := true }, { var := 0, pol := true }], by decide, by decide⟩

theorem neg_ctrl_zero_budget_fails_closed :
    (runMiterFec 0 [0, 1, 2, 3] 2 3 demorganBaseCnf).1 = .budgetExceeded ∧
    (runSatSweepStep 0 [0, 1, 2, 3] 2 3 demorganBaseCnf).1 = .keepSeparateBudgetExceeded := by decide

theorem neg_ctrl_budgetExceeded_cannot_be_treated_as_equiv :
    (runMiterFec 0 [] 2 3 ineqBaseCnf).1 = .budgetExceeded ∧
    ¬ CircuitEquiv (.and (.input 0) (.input 1)) (.xor (.input 0) (.input 1)) := by
  refine ⟨by decide, fun heq => ?_⟩; have h := heq (fun i => i == 0); simp [evalCircuit] at h

/-! ## 7. Master Bounded-Conflict CDCL SAT-Sweep & Miter FEC Theorem -/

theorem k7_cdcl_bounded_sat_sweep_miter_fec_master
    (budget : Nat) (vars : List Nat) (c1 c2 : Circuit) (v1 v2 : Nat) (baseCnf : Cnf)
    (henc : JointlyEncodes c1 c2 v1 v2 baseCnf) :
    let miter := xorMiterClauses v1 v2 ++ baseCnf
    let res := cdclSolve budget vars miter
    res.conflicts ≤ budget ∧ (∀ c ∈ res.learned, Entails miter c) ∧
    (res.status = .unsat → CircuitEquiv c1 c2) ∧
    (∀ w, res.status = .sat w → evalCnf (trailToModel w) miter = true ∧ trailToModel w v1 ≠ trailToModel w v2) ∧
    (res.status = .budgetExceeded →
      (runMiterFec budget vars v1 v2 baseCnf).1 = .budgetExceeded ∧
      (runSatSweepStep budget vars v1 v2 baseCnf).1 = .keepSeparateBudgetExceeded) := by
  dsimp only
  refine ⟨cdclSolve_terminates_within_budget budget vars _, cdclSolve_learned_entailed budget vars _,
          fun hu => miter_unsat_implies_equiv henc (cdclSolve_unsat_sound hu), fun w hsat => ?_,
          fun hb => ⟨(runMiterFec_sound_and_bounded henc).2.2 hb |>.1,
                     (runSatSweepStep_budgetExceeded_fails_closed budget vars v1 v2 baseCnf hb).1⟩⟩
  have hm := cdclSolve_sat_sound hsat
  have hxor : evalCnf (trailToModel w) (xorMiterClauses v1 v2) = true := by
    rw [evalCnf_append] at hm; exact (Bool.and_eq_true _ _).mp hm |>.1
  exact ⟨hm, (evalCnf_xorMiterClauses (trailToModel w) v1 v2).mp hxor⟩

end ZedK7CdclBoundedTerm
