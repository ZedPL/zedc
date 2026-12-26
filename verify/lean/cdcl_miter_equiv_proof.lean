/-
  Zero-Trust Lean 4 Formal Proof:
  Combinational Miter Equivalence Soundness & Completeness for LUT6 Technology Mapping
  Repository : ZedPL/zedc (ZedPL v0.9.1 formal verification)
  Module     : verify/lean/cdcl_miter_equiv_proof.lean
  Toolchain  : Lean 4.36.0 (core `Init` only; zero Mathlib)
  Zero-Trust : ZERO `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, ZERO warnings.

  Core Theorems:
    1. `resolution_sound`                : Propositional resolution soundness.
    2. `checkRup_sound`                  : CDCL Reverse Unit Propagation (RUP) step soundness.
    3. `checkCdclProof_sound`            : CDCL RUP refutation checker implies CNF `Unsat`.
    4. `tseitinLut6_iff`                 : Exact 64-clause Tseitin encoding biconditional for LUT6.
    5. `tseitinGate_iff`                 : Exact Tseitin encoding biconditional for all gate primitives & LUT6.
    6. `tseitinCircuit_sound`            : Canonical circuit model satisfies `tseitinCircuit C`.
    7. `tseitinCircuit_complete`         : Any model of `tseitinCircuit C` matches `evalCircuit C` on outputs.
    8. `shiftCircuit_eval_eq`            : Internal wire relocation preserves circuit semantics.
    9. `miter_unsat_implies_equiv`       : `UNSAT(Miter(C1, C2)) → ∀ x, evalCircuit C1 x = evalCircuit C2 x`.
   10. `miter_sat_implies_counterexample`: `SAT(Miter(C1, C2)) → ∃ x, evalCircuit C1 x ≠ evalCircuit C2 x`.
   11. `miter_unsat_iff_equiv`           : Exact soundness & completeness biconditional for miter FEC.
   12. `cdcl_refutation_implies_equiv`   : End-to-end CDCL refutation certifies circuit equivalence.
   13. `lut6_techmap_pipeline_sound`     : Multi-pass LUT6 technology mapping composition preserves equivalence.
   14. `lut6_mux2_mapping_equiv`         : Concrete verified LUT6 technology mapping of a MUX2+AND2+XOR2 cone.
-/

namespace ZedCdclMiterEquiv

/-! ## 1. Propositional Logic, CNF, Resolution, & Unsatisfiability -/

/-- A Boolean literal: variable index `var` with polarity `pol` (`true` = positive, `false` = negated). -/
structure Lit where
  var : Nat
  pol : Bool
  deriving DecidableEq, Repr

/-- Logical negation of a literal. -/
def Lit.neg (l : Lit) : Lit := { var := l.var, pol := !l.pol }

abbrev Clause := List Lit
abbrev Cnf    := List Clause
abbrev Model  := Nat → Bool

/-- Evaluate a literal under a total Boolean valuation `m`. -/
def evalLit (m : Model) (l : Lit) : Bool := (m l.var) == l.pol

/-- Evaluate a disjunction of literals (`[]` evaluates to `false`). -/
def evalClause (m : Model) (c : Clause) : Bool := c.any (evalLit m)

/-- Evaluate a conjunction of clauses (`[]` evaluates to `true`). -/
def evalCnf (m : Model) (f : Cnf) : Bool := f.all (evalClause m)

/-- Satisfiability of a CNF formula. -/
def Sat (f : Cnf) : Prop := ∃ m : Model, evalCnf m f = true

/-- Unsatisfiability of a CNF formula. -/
def Unsat (f : Cnf) : Prop := ∀ m : Model, evalCnf m f = false

/-- Semantic entailment: every model of `f` satisfies clause `c`. -/
def Entails (f : Cnf) (c : Clause) : Prop :=
  ∀ m : Model, evalCnf m f = true → evalClause m c = true

theorem evalLit_neg (m : Model) (l : Lit) : evalLit m l.neg = !evalLit m l := by
  unfold evalLit Lit.neg
  cases m l.var <;> cases l.pol <;> rfl

theorem evalClause_append (m : Model) (c1 c2 : Clause) :
    evalClause m (c1 ++ c2) = (evalClause m c1 || evalClause m c2) := by
  induction c1 with
  | nil => rfl
  | cons _ _ _ => simp [evalClause, Bool.or_assoc]

theorem evalCnf_append (m : Model) (f1 f2 : Cnf) :
    evalCnf m (f1 ++ f2) = (evalCnf m f1 && evalCnf m f2) := by
  induction f1 with
  | nil => rfl
  | cons _ _ _ => simp [evalCnf, Bool.and_assoc]

theorem evalCnf_mem {m : Model} {f : Cnf} {c : Clause}
    (hf : evalCnf m f = true) (hc : c ∈ f) : evalClause m c = true :=
  List.all_eq_true.mp hf c hc

theorem evalCnf_of_forall {m : Model} {f : Cnf}
    (h : ∀ c ∈ f, evalClause m c = true) : evalCnf m f = true :=
  List.all_eq_true.mpr h

theorem unsat_iff_not_sat (f : Cnf) : Unsat f ↔ ¬ Sat f := by
  constructor
  · intro hunsat ⟨m, hm⟩
    have := hunsat m
    rw [this] at hm
    contradiction
  · intro hnsat m
    cases h : evalCnf m f
    · rfl
    · exfalso; exact hnsat ⟨m, h⟩

/-- Binary propositional resolution is semantically sound. -/
theorem resolution_sound (f : Cnf) (l : Lit) (c1 c2 : Clause)
    (h1 : Entails f (l :: c1)) (h2 : Entails f (l.neg :: c2)) :
    Entails f (c1 ++ c2) := by
  intro m hm
  have e1 := h1 m hm
  have e2 := h2 m hm
  change (evalLit m l || evalClause m c1) = true at e1
  change (evalLit m l.neg || evalClause m c2) = true at e2
  rw [evalLit_neg] at e2
  rw [evalClause_append]
  cases hl : evalLit m l <;> simp_all

/-- Entailing the empty clause `[]` proves `Unsat f`. -/
theorem unsat_of_entails_empty {f : Cnf} (h : Entails f []) : Unsat f := by
  intro m
  cases hm : evalCnf m f
  · rfl
  · have := h m hm
    simp [evalClause] at this

/-! ## 2. CDCL Proof System: Reverse Unit Propagation (RUP) Refutation Checker -/

abbrev Trail := List Lit

def ModelExtends (m : Model) (t : Trail) : Prop :=
  ∀ l ∈ t, evalLit m l = true

def falsifiesLit (t : Trail) (l : Lit) : Bool :=
  t.any (fun a => a.var == l.var && a.pol != l.pol)

def falsifiesClause (t : Trail) (c : Clause) : Bool :=
  c.all (falsifiesLit t)

def hasConflict (f : Cnf) (t : Trail) : Bool :=
  f.any (falsifiesClause t)

/-- A literal `u` is unit in clause `c` under trail `t` if `u ∈ c` and all other literals are falsified. -/
def isUnitInClause (t : Trail) (c : Clause) (u : Lit) : Bool :=
  c.elem u && c.all (fun l => l == u || falsifiesLit t l)

theorem falsifiesLit_sound {m : Model} {t : Trail} {l : Lit}
    (hext : ModelExtends m t) (hfal : falsifiesLit t l = true) :
    evalLit m l = false := by
  rcases List.any_eq_true.mp hfal with ⟨a, ha_mem, ha_eq⟩
  have hma := hext a ha_mem
  have hand := (Bool.and_eq_true _ _).mp ha_eq
  have hvar : a.var = l.var := beq_iff_eq.mp hand.1
  unfold evalLit at hma ⊢
  rw [← hvar]
  cases hmv : m a.var <;> cases hap : a.pol <;> cases hlp : l.pol <;> simp_all

theorem falsifiesClause_sound {m : Model} {t : Trail} {c : Clause}
    (hext : ModelExtends m t) (hfal : falsifiesClause t c = true) :
    evalClause m c = false := by
  unfold evalClause
  cases h : c.any (evalLit m)
  · rfl
  · rcases List.any_eq_true.mp h with ⟨l, hl_mem, hl_true⟩
    have hfl := falsifiesLit_sound hext (List.all_eq_true.mp hfal l hl_mem)
    rw [hfl] at hl_true
    contradiction

theorem hasConflict_sound {m : Model} {f : Cnf} {t : Trail}
    (hext : ModelExtends m t) (hconf : hasConflict f t = true) :
    evalCnf m f = false := by
  rcases List.any_eq_true.mp hconf with ⟨c, hc_mem, hc_fal⟩
  cases hf : evalCnf m f
  · rfl
  · have hct := evalCnf_mem hf hc_mem
    rw [falsifiesClause_sound hext hc_fal] at hct
    contradiction

theorem isUnitInClause_sound {m : Model} {t : Trail} {c : Clause} {u : Lit}
    (hext : ModelExtends m t) (hc : evalClause m c = true)
    (hunit : isUnitInClause t c u = true) : evalLit m u = true := by
  have hand := (Bool.and_eq_true _ _).mp hunit
  have hall := List.all_eq_true.mp hand.2
  rcases List.any_eq_true.mp hc with ⟨l, hl_mem, hl_true⟩
  have hcase := hall l hl_mem
  cases heq : (l == u)
  · simp [heq] at hcase
    have hfl := falsifiesLit_sound hext hcase
    rw [hfl] at hl_true
    contradiction
  · have hlu : l = u := beq_iff_eq.mp heq
    rw [← hlu]
    exact hl_true

/-- Witness for a Reverse Unit Propagation (RUP) learned clause step. -/
structure RupWitness where
  propUnits : List (Clause × Lit)

def checkRupAux (f : Cnf) : Trail → List (Clause × Lit) → Bool
  | t, [] => hasConflict f t
  | t, (c, u) :: rest =>
      f.elem c && isUnitInClause t c u && checkRupAux f (u :: t) rest

def checkRup (f : Cnf) (c : Clause) (w : RupWitness) : Bool :=
  checkRupAux f (c.map Lit.neg) w.propUnits

private theorem checkRupAux_sound {f : Cnf} {t : Trail} {steps : List (Clause × Lit)} {m : Model}
    (hf : evalCnf m f = true) (hext : ModelExtends m t)
    (hchk : checkRupAux f t steps = true) : False := by
  induction steps generalizing t with
  | nil =>
    have hfalse := hasConflict_sound hext hchk
    rw [hf] at hfalse
    contradiction
  | cons step rest ih =>
    rcases step with ⟨c, u⟩
    unfold checkRupAux at hchk
    have h1 := (Bool.and_eq_true _ _).mp hchk
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have hc_mem : c ∈ f := List.elem_iff.mp h2.1
    have hc_true : evalClause m c = true := evalCnf_mem hf hc_mem
    have hu_true : evalLit m u = true := isUnitInClause_sound hext hc_true h2.2
    have hext' : ModelExtends m (u :: t) := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hlt
      · exact hu_true
      · exact hext l hlt
    exact ih hext' h1.2

/-- RUP (Reverse Unit Propagation) Soundness: a verified RUP witness entails the learned clause `c`. -/
theorem checkRup_sound {f : Cnf} {c : Clause} {w : RupWitness}
    (hchk : checkRup f c w = true) : Entails f c := by
  intro m hm
  cases hc : evalClause m c
  · exfalso
    have hext : ModelExtends m (c.map Lit.neg) := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨l0, hl0_mem, rfl⟩
      rw [evalLit_neg]
      cases hval : evalLit m l0
      · rfl
      · have : evalClause m c = true := List.any_eq_true.mpr ⟨l0, hl0_mem, hval⟩
        rw [this] at hc
        contradiction
    exact checkRupAux_sound hm hext hchk
  · rfl

/-- A CDCL RUP refutation is a sequence of learned clauses with RUP witnesses, deriving `[]`. -/
abbrev CdclProof := List (Clause × RupWitness)

def checkCdclProof (f : Cnf) : CdclProof → Bool
  | [] => f.elem []
  | (c, w) :: rest => checkRup f c w && checkCdclProof (c :: f) rest

/-- CDCL Refutation Soundness: a verified CDCL RUP proof certifies `Unsat f`. -/
theorem checkCdclProof_sound {f : Cnf} {proof : CdclProof}
    (hchk : checkCdclProof f proof = true) : Unsat f := by
  induction proof generalizing f with
  | nil =>
    have hmem : [] ∈ f := List.elem_iff.mp hchk
    apply unsat_of_entails_empty
    intro m hm
    exact evalCnf_mem hm hmem
  | cons step rest ih =>
    rcases step with ⟨c, w⟩
    unfold checkCdclProof at hchk
    have hand := (Bool.and_eq_true _ _).mp hchk
    have hent : Entails f c := checkRup_sound hand.1
    have hunsat' : Unsat (c :: f) := ih hand.2
    intro m
    cases hf : evalCnf m f
    · rfl
    · have hc : evalClause m c = true := hent m hf
      have hcf : evalCnf m (c :: f) = true := by
        change (evalClause m c && evalCnf m f) = true
        rw [hc, hf]; rfl
      have hfalse := hunsat' m
      rw [hcf] at hfalse
      contradiction

/-! ## 3. Combinational Circuits with Primitive Gates & LUT6 Cells -/

abbrev Wire     := Nat
abbrev InputEnv := Nat → Bool

/-- Encode 6 Boolean pin values into a 6-bit truth-table index `0..63`. -/
def lut6Index (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  (if b0 then 1 else 0) +
  (if b1 then 2 else 0) +
  (if b2 then 4 else 0) +
  (if b3 then 8 else 0) +
  (if b4 then 16 else 0) +
  (if b5 then 32 else 0)

theorem lut6Index_lt (b0 b1 b2 b3 b4 b5 : Bool) :
    lut6Index b0 b1 b2 b3 b4 b5 < 64 := by
  unfold lut6Index
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- Extract bit `j` of a natural number `k` as a `Bool`. -/
def bitOf (k j : Nat) : Bool := ((k >>> j) &&& 1) == 1

theorem bitOf_lut6Index_0 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitOf (lut6Index b0 b1 b2 b3 b4 b5) 0 = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem bitOf_lut6Index_1 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitOf (lut6Index b0 b1 b2 b3 b4 b5) 1 = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem bitOf_lut6Index_2 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitOf (lut6Index b0 b1 b2 b3 b4 b5) 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem bitOf_lut6Index_3 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitOf (lut6Index b0 b1 b2 b3 b4 b5) 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem bitOf_lut6Index_4 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitOf (lut6Index b0 b1 b2 b3 b4 b5) 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem bitOf_lut6Index_5 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitOf (lut6Index b0 b1 b2 b3 b4 b5) 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private theorem lut6Index_bitOf_fin (k : Fin 64) :
    lut6Index (bitOf k.val 0) (bitOf k.val 1) (bitOf k.val 2)
              (bitOf k.val 3) (bitOf k.val 4) (bitOf k.val 5) = k.val := by
  revert k; decide

/-- Reconstructing `k < 64` from its 6 bits via `lut6Index`. -/
theorem lut6Index_bitOf (k : Nat) (hk : k < 64) :
    lut6Index (bitOf k 0) (bitOf k 1) (bitOf k 2) (bitOf k 3) (bitOf k 4) (bitOf k 5) = k :=
  lut6Index_bitOf_fin ⟨k, hk⟩

/-- Evaluate a 64-bit LUT6 truth table on 6 Boolean pin inputs. -/
def evalLut6 (tt : BitVec 64) (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  tt.getLsbD (lut6Index b0 b1 b2 b3 b4 b5)

/-- Combinational gate primitives plus 6-input FPGA LUT6 cells. -/
inductive Gate where
  | const (b : Bool)
  | buf   (a : Wire)
  | inv   (a : Wire)
  | and2  (a b : Wire)
  | or2   (a b : Wire)
  | xor2  (a b : Wire)
  | mux2  (s t e : Wire)
  | lut6  (tt : BitVec 64) (i0 i1 i2 i3 i4 i5 : Wire)
  deriving DecidableEq, Repr

/-- Fanin (input) wires read by a gate. -/
def Gate.fanins : Gate → List Wire
  | .const _                  => []
  | .buf a                    => [a]
  | .inv a                    => [a]
  | .and2 a b                 => [a, b]
  | .or2 a b                  => [a, b]
  | .xor2 a b                 => [a, b]
  | .mux2 s t e               => [s, t, e]
  | .lut6 _ i0 i1 i2 i3 i4 i5 => [i0, i1, i2, i3, i4, i5]

/-- Evaluate a gate given the current wire valuation `m`. -/
def evalGate (m : Model) : Gate → Bool
  | .const b                  => b
  | .buf a                    => m a
  | .inv a                    => !m a
  | .and2 a b                 => m a && m b
  | .or2 a b                  => m a || m b
  | .xor2 a b                 => xor (m a) (m b)
  | .mux2 s t e               => if m s then m t else m e
  | .lut6 tt i0 i1 i2 i3 i4 i5 =>
      evalLut6 tt (m i0) (m i1) (m i2) (m i3) (m i4) (m i5)

/-- A gate node driving output wire `out`. -/
structure Node where
  out  : Wire
  gate : Gate
  deriving DecidableEq, Repr

/-- A combinational circuit DAG with `numInputs` primary inputs (`0 .. numInputs - 1`),
    a topologically ordered list of gate nodes, and primary output wires. -/
structure Circuit where
  numInputs : Nat
  nodes     : List Node
  outputs   : List Wire
  deriving DecidableEq, Repr

/-- Pointwise update of a wire valuation. -/
def updateWire (m : Model) (w : Wire) (v : Bool) : Model :=
  fun u => if u == w then v else m u

theorem updateWire_self (m : Model) (w : Wire) (v : Bool) :
    updateWire m w v w = v := by
  simp [updateWire]

theorem updateWire_ne (m : Model) (w u : Wire) (v : Bool) (hne : u ≠ w) :
    updateWire m w v u = m u := by
  simp [updateWire, hne]

/-- Evaluate a topological list of gate nodes, updating wire values in order. -/
def evalNodes (m : Model) : List Node → Model
  | [] => m
  | n :: rest => evalNodes (updateWire m n.out (evalGate m n.gate)) rest

/-- Full wire valuation of circuit `c` on primary input assignment `x`. -/
def evalCircuitModel (c : Circuit) (x : InputEnv) : Model :=
  evalNodes x c.nodes

/-- Primary output vector of circuit `c` on primary input assignment `x`. -/
def evalCircuit (c : Circuit) (x : InputEnv) : List Bool :=
  c.outputs.map (evalCircuitModel c x)

/-- Topological well-formedness of a node list above lower bound `lb` with already-defined
    internal wires `defined`:
    - every node drives a wire `≥ lb`,
    - every fanin wire is already defined (`< numInputs` or `∈ defined`) and `< n.out`,
    - subsequent nodes drive strictly larger wires (`≥ n.out + 1`). -/
def NodesWellFormed (numInputs lb : Nat) (defined : List Wire) : List Node → Prop
  | [] => True
  | n :: rest =>
      lb ≤ n.out ∧
      (∀ w ∈ n.gate.fanins, w < numInputs ∨ w ∈ defined) ∧
      (∀ w ∈ n.gate.fanins, w < n.out) ∧
      NodesWellFormed numInputs (n.out + 1) (n.out :: defined) rest

/-- A circuit is well-formed if its nodes are topologically ordered above `numInputs`
    and every primary output wire is either a primary input or driven by a node. -/
def Circuit.WellFormed (c : Circuit) : Prop :=
  NodesWellFormed c.numInputs c.numInputs [] c.nodes ∧
  (∀ o ∈ c.outputs, o < c.numInputs ∨ ∃ n ∈ c.nodes, n.out = o)

/-- Maximum element of a list of natural numbers. -/
def maxList : List Nat → Nat
  | [] => 0
  | w :: ws => max w (maxList ws)

/-- Strict upper bound on all wires (`numInputs`, node outputs, and primary outputs) of `c`. -/
def Circuit.wireBound (c : Circuit) : Nat :=
  max c.numInputs (max (maxList (c.nodes.map (·.out))) (maxList c.outputs)) + 1

theorem mem_le_maxList {w : Nat} {ws : List Nat} (h : w ∈ ws) : w ≤ maxList ws := by
  induction ws with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)

theorem Circuit.numInputs_lt_wireBound (c : Circuit) : c.numInputs < c.wireBound := by
  unfold Circuit.wireBound
  exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem Circuit.node_out_lt_wireBound {c : Circuit} {n : Node} (hn : n ∈ c.nodes) :
    n.out < c.wireBound := by
  unfold Circuit.wireBound
  have hmem : n.out ∈ c.nodes.map (·.out) := List.mem_map.mpr ⟨n, hn, rfl⟩
  have hle : n.out ≤ maxList (c.nodes.map (·.out)) := mem_le_maxList hmem
  exact Nat.lt_succ_of_le (Nat.le_trans hle (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))

theorem Circuit.output_lt_wireBound {c : Circuit} {o : Wire} (ho : o ∈ c.outputs) :
    o < c.wireBound := by
  unfold Circuit.wireBound
  have hle : o ≤ maxList c.outputs := mem_le_maxList ho
  exact Nat.lt_succ_of_le (Nat.le_trans hle (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

theorem evalGate_congr {m1 m2 : Model} {g : Gate}
    (h : ∀ w ∈ g.fanins, m1 w = m2 w) : evalGate m1 g = evalGate m2 g := by
  cases g with
  | const _ => rfl
  | buf a => simp [evalGate, h a (by simp [Gate.fanins])]
  | inv a => simp [evalGate, h a (by simp [Gate.fanins])]
  | and2 a b =>
    simp [evalGate, h a (by simp [Gate.fanins]), h b (by simp [Gate.fanins])]
  | or2 a b =>
    simp [evalGate, h a (by simp [Gate.fanins]), h b (by simp [Gate.fanins])]
  | xor2 a b =>
    simp [evalGate, h a (by simp [Gate.fanins]), h b (by simp [Gate.fanins])]
  | mux2 s t e =>
    simp [evalGate, h s (by simp [Gate.fanins]), h t (by simp [Gate.fanins]),
          h e (by simp [Gate.fanins])]
  | lut6 tt i0 i1 i2 i3 i4 i5 =>
    simp [evalGate,
      h i0 (by simp [Gate.fanins]), h i1 (by simp [Gate.fanins]),
      h i2 (by simp [Gate.fanins]), h i3 (by simp [Gate.fanins]),
      h i4 (by simp [Gate.fanins]), h i5 (by simp [Gate.fanins])]

theorem nodesWellFormed_ge {numInputs lb : Nat} {defined : List Wire} {nodes : List Node}
    (hwf : NodesWellFormed numInputs lb defined nodes) :
    ∀ n ∈ nodes, lb ≤ n.out := by
  induction nodes generalizing lb defined with
  | nil => intro n hn; contradiction
  | cons n rest ih =>
    rcases hwf with ⟨hlb, _, _, hrest⟩
    intro n' hn'
    rcases List.mem_cons.mp hn' with rfl | hmem
    · exact hlb
    · have := ih hrest n' hmem
      omega

theorem nodesWellFormed_fanin_lt {numInputs lb : Nat} {defined : List Wire} {nodes : List Node}
    (hwf : NodesWellFormed numInputs lb defined nodes) :
    ∀ n ∈ nodes, ∀ w ∈ n.gate.fanins, w < n.out := by
  induction nodes generalizing lb defined with
  | nil => intro n hn; contradiction
  | cons n rest ih =>
    rcases hwf with ⟨_, _, hfan, hrest⟩
    intro n' hn'
    rcases List.mem_cons.mp hn' with rfl | hmem
    · exact hfan
    · exact ih hrest n' hmem

/-- Evaluating well-formed nodes above `lb` never modifies any wire `< lb`. -/
theorem evalNodes_lt_eq {numInputs lb : Nat} {defined : List Wire} {nodes : List Node}
    (hwf : NodesWellFormed numInputs lb defined nodes) (m : Model) {w : Wire} (hw : w < lb) :
    evalNodes m nodes w = m w := by
  induction nodes generalizing lb defined m with
  | nil => rfl
  | cons n rest ih =>
    rcases hwf with ⟨hlb, _, _, hrest⟩
    have hlt_n : w < n.out := Nat.lt_of_lt_of_le hw hlb
    have hlt_rest : w < n.out + 1 := Nat.lt_succ_of_lt hlt_n
    have hne : w ≠ n.out := Nat.ne_of_lt hlt_n
    unfold evalNodes
    rw [ih hrest _ hlt_rest, updateWire_ne m n.out w _ hne]

/-- Every node `n` in a well-formed node list satisfies its gate equation in the final model. -/
theorem evalNodes_node_eq {numInputs lb : Nat} {defined : List Wire} {nodes : List Node}
    (hwf : NodesWellFormed numInputs lb defined nodes) (m : Model) :
    ∀ n ∈ nodes, evalNodes m nodes n.out = evalGate (evalNodes m nodes) n.gate := by
  induction nodes generalizing lb defined m with
  | nil => intro n hn; contradiction
  | cons n rest ih =>
    rcases hwf with ⟨_, _, hfan, hrest⟩
    intro n' hn'
    rcases List.mem_cons.mp hn' with hEq | hmem
    · subst hEq
      unfold evalNodes
      have hself : evalNodes (updateWire m n'.out (evalGate m n'.gate)) rest n'.out =
                   evalGate m n'.gate := by
        rw [evalNodes_lt_eq hrest _ (Nat.lt_succ_self n'.out), updateWire_self]
      rw [hself]
      apply evalGate_congr
      intro w hw
      have hw_lt : w < n'.out := hfan w hw
      have hne : w ≠ n'.out := Nat.ne_of_lt hw_lt
      rw [evalNodes_lt_eq hrest _ (Nat.lt_succ_of_lt hw_lt), updateWire_ne m n'.out w _ hne]
    · exact ih hrest (updateWire m n.out (evalGate m n.gate)) n' hmem

/-- Primary inputs (`w < c.numInputs`) are preserved unchanged in `evalCircuitModel c x`. -/
theorem evalCircuitModel_input {c : Circuit} (hwf : c.WellFormed) (x : InputEnv)
    {w : Wire} (hw : w < c.numInputs) :
    evalCircuitModel c x w = x w :=
  evalNodes_lt_eq hwf.1 x hw

/-- Uniqueness of wire valuation: if `m` agrees with `x` on all initially defined wires
    and satisfies every gate equation in `nodes`, then `m` agrees with `evalNodes x nodes`
    on every primary input, initially defined wire, and node output wire. -/
theorem evalNodes_unique {numInputs lb : Nat} {defined : List Wire} {nodes : List Node}
    (hwf : NodesWellFormed numInputs lb defined nodes) {x m : Model}
    (hinit : ∀ w, (w < numInputs ∨ w ∈ defined) → m w = x w)
    (hgates : ∀ n ∈ nodes, m n.out = evalGate m n.gate) :
    ∀ w, (w < numInputs ∨ w ∈ defined ∨ ∃ n ∈ nodes, n.out = w) → m w = evalNodes x nodes w := by
  induction nodes generalizing lb defined x with
  | nil =>
    intro w hw
    rcases hw with hlt | hdef | ⟨n, hn, _⟩
    · exact hinit w (Or.inl hlt)
    · exact hinit w (Or.inr hdef)
    · contradiction
  | cons n rest ih =>
    rcases hwf with ⟨_, hdef_fan, _, hrest⟩
    have hn_eq : m n.out = evalGate x n.gate := by
      rw [hgates n (List.mem_cons_self ..)]
      apply evalGate_congr
      intro u hu
      exact hinit u (hdef_fan u hu)
    have hinit' : ∀ w, (w < numInputs ∨ w ∈ n.out :: defined) →
        m w = updateWire x n.out (evalGate x n.gate) w := by
      intro w hw
      by_cases hwn : w = n.out
      · subst hwn
        rw [updateWire_self]
        exact hn_eq
      · rw [updateWire_ne x n.out w _ hwn]
        rcases hw with hlt | hmem
        · exact hinit w (Or.inl hlt)
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact absurd rfl hwn
          · exact hinit w (Or.inr hmem')
    have hgates' : ∀ n' ∈ rest, m n'.out = evalGate m n'.gate :=
      fun n' hn' => hgates n' (List.mem_cons_of_mem n hn')
    intro w hw
    unfold evalNodes
    apply ih hrest hinit' hgates'
    rcases hw with hlt | hdef | ⟨n', hn', rfl⟩
    · exact Or.inl hlt
    · exact Or.inr (Or.inl (List.mem_cons_of_mem n.out hdef))
    · rcases List.mem_cons.mp hn' with rfl | hrest_mem
      · exact Or.inr (Or.inl (List.mem_cons_self ..))
      · exact Or.inr (Or.inr ⟨n', hrest_mem, rfl⟩)

/-! ## 4. Exact Tseitin Transformation for Primitive Gates & LUT6 -/

def pos (w : Wire) : Lit := ⟨w, true⟩
def neg (w : Wire) : Lit := ⟨w, false⟩

def tseitinConst (y : Wire) (b : Bool) : Cnf :=
  [[⟨y, b⟩]]

def tseitinBuf (y a : Wire) : Cnf :=
  [[neg a, pos y], [pos a, neg y]]

def tseitinInv (y a : Wire) : Cnf :=
  [[pos a, pos y], [neg a, neg y]]

def tseitinAnd2 (y a b : Wire) : Cnf :=
  [[neg a, neg b, pos y], [pos a, neg y], [pos b, neg y]]

def tseitinOr2 (y a b : Wire) : Cnf :=
  [[pos a, pos b, neg y], [neg a, pos y], [neg b, pos y]]

def tseitinXor2 (y a b : Wire) : Cnf :=
  [ [neg a, neg b, neg y],
    [pos a, pos b, neg y],
    [pos a, neg b, pos y],
    [neg a, pos b, pos y] ]

def tseitinMux2 (y s t e : Wire) : Cnf :=
  [ [neg s, neg t, pos y],
    [neg s, pos t, neg y],
    [pos s, neg e, pos y],
    [pos s, pos e, neg y] ]

/-- Single minterm clause for a 6-input LUT6 at truth-table row `k ∈ [0..63]`:
    `(i0 ≠ b0) ∨ ... ∨ (i5 ≠ b5) ∨ (y = tt[k])`. -/
def lut6RowClause (y : Wire) (tt : BitVec 64) (i0 i1 i2 i3 i4 i5 : Wire) (k : Nat) : Clause :=
  [ ⟨i0, !(bitOf k 0)⟩,
    ⟨i1, !(bitOf k 1)⟩,
    ⟨i2, !(bitOf k 2)⟩,
    ⟨i3, !(bitOf k 3)⟩,
    ⟨i4, !(bitOf k 4)⟩,
    ⟨i5, !(bitOf k 5)⟩,
    ⟨y, tt.getLsbD k⟩ ]

/-- Auxiliary generator emitting LUT6 row clauses for `k ∈ [0 .. n - 1]`. -/
def tseitinLut6Aux (y : Wire) (tt : BitVec 64) (i0 i1 i2 i3 i4 i5 : Wire) : Nat → Cnf
  | 0 => []
  | n + 1 => lut6RowClause y tt i0 i1 i2 i3 i4 i5 n :: tseitinLut6Aux y tt i0 i1 i2 i3 i4 i5 n

/-- Complete 64-clause Tseitin CNF encoding of a Kintex-7 LUT6 cell. -/
def tseitinLut6 (y : Wire) (tt : BitVec 64) (i0 i1 i2 i3 i4 i5 : Wire) : Cnf :=
  tseitinLut6Aux y tt i0 i1 i2 i3 i4 i5 64

private theorem mem_tseitinLut6Aux_iff (y : Wire) (tt : BitVec 64)
    (i0 i1 i2 i3 i4 i5 : Wire) (n : Nat) (c : Clause) :
    c ∈ tseitinLut6Aux y tt i0 i1 i2 i3 i4 i5 n ↔
      ∃ k < n, c = lut6RowClause y tt i0 i1 i2 i3 i4 i5 k := by
  induction n with
  | zero =>
    simp [tseitinLut6Aux]
  | succ k ih =>
    unfold tseitinLut6Aux
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjk : j = k
      · subst hjk; exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, rfl⟩

private theorem beq_not_self (b : Bool) : (b == !b) = false := by
  cases b <;> rfl

/-- Exactness of the 64-clause LUT6 Tseitin encoding:
    a valuation `m` satisfies `tseitinLut6 y tt i0..i5` iff `m y = evalLut6 tt (m i0)..(m i5)`. -/
theorem tseitinLut6_iff (m : Model) (y : Wire) (tt : BitVec 64) (i0 i1 i2 i3 i4 i5 : Wire) :
    evalCnf m (tseitinLut6 y tt i0 i1 i2 i3 i4 i5) = true ↔
      m y = evalLut6 tt (m i0) (m i1) (m i2) (m i3) (m i4) (m i5) := by
  constructor
  · intro hcnf
    let idx := lut6Index (m i0) (m i1) (m i2) (m i3) (m i4) (m i5)
    have hlt : idx < 64 := lut6Index_lt _ _ _ _ _ _
    have hmem : lut6RowClause y tt i0 i1 i2 i3 i4 i5 idx ∈
                tseitinLut6 y tt i0 i1 i2 i3 i4 i5 :=
      (mem_tseitinLut6Aux_iff y tt i0 i1 i2 i3 i4 i5 64 _).mpr ⟨idx, hlt, rfl⟩
    have hcl := evalCnf_mem hcnf hmem
    unfold lut6RowClause evalClause evalLit at hcl
    dsimp only [idx] at hcl
    simp only [List.any_cons, List.any_nil, Bool.or_false,
      bitOf_lut6Index_0, bitOf_lut6Index_1, bitOf_lut6Index_2,
      bitOf_lut6Index_3, bitOf_lut6Index_4, bitOf_lut6Index_5,
      beq_not_self, Bool.false_or] at hcl
    unfold evalLut6
    exact beq_iff_eq.mp hcl
  · intro heq
    apply evalCnf_of_forall
    intro c hc
    rcases (mem_tseitinLut6Aux_iff y tt i0 i1 i2 i3 i4 i5 64 c).mp hc with ⟨k, hk, rfl⟩
    unfold lut6RowClause evalClause evalLit
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    by_cases h0 : m i0 = bitOf k 0
    · by_cases h1 : m i1 = bitOf k 1
      · by_cases h2 : m i2 = bitOf k 2
        · by_cases h3 : m i3 = bitOf k 3
          · by_cases h4 : m i4 = bitOf k 4
            · by_cases h5 : m i5 = bitOf k 5
              · have hidx : lut6Index (m i0) (m i1) (m i2) (m i3) (m i4) (m i5) = k := by
                  rw [h0, h1, h2, h3, h4, h5]
                  exact lut6Index_bitOf k hk
                have hmy : m y = tt.getLsbD k := by
                  rw [heq]; unfold evalLut6; rw [hidx]
                simp [hmy]
              · cases hm5 : m i5 <;> cases hb5 : bitOf k 5 <;> simp_all
            · cases hm4 : m i4 <;> cases hb4 : bitOf k 4 <;> simp_all
          · cases hm3 : m i3 <;> cases hb3 : bitOf k 3 <;> simp_all
        · cases hm2 : m i2 <;> cases hb2 : bitOf k 2 <;> simp_all
      · cases hm1 : m i1 <;> cases hb1 : bitOf k 1 <;> simp_all
    · cases hm0 : m i0 <;> cases hb0 : bitOf k 0 <;> simp_all

/-- Tseitin CNF encoding for any combinational gate (primitives and LUT6). -/
def tseitinGate (y : Wire) : Gate → Cnf
  | .const b                  => tseitinConst y b
  | .buf a                    => tseitinBuf y a
  | .inv a                    => tseitinInv y a
  | .and2 a b                 => tseitinAnd2 y a b
  | .or2 a b                  => tseitinOr2 y a b
  | .xor2 a b                 => tseitinXor2 y a b
  | .mux2 s t e               => tseitinMux2 y s t e
  | .lut6 tt i0 i1 i2 i3 i4 i5 => tseitinLut6 y tt i0 i1 i2 i3 i4 i5

/-- Exactness of `tseitinGate`: `evalCnf m (tseitinGate y g) = true ↔ m y = evalGate m g`. -/
theorem tseitinGate_iff (m : Model) (y : Wire) (g : Gate) :
    evalCnf m (tseitinGate y g) = true ↔ m y = evalGate m g := by
  cases g with
  | const b =>
    unfold tseitinGate tseitinConst evalCnf evalClause evalLit evalGate
    cases hmy : m y <;> cases b <;> simp_all
  | buf a =>
    unfold tseitinGate tseitinBuf evalCnf evalClause evalLit evalGate pos neg
    cases hmy : m y <;> cases hma : m a <;> simp_all
  | inv a =>
    unfold tseitinGate tseitinInv evalCnf evalClause evalLit evalGate pos neg
    cases hmy : m y <;> cases hma : m a <;> simp_all
  | and2 a b =>
    unfold tseitinGate tseitinAnd2 evalCnf evalClause evalLit evalGate pos neg
    cases hmy : m y <;> cases hma : m a <;> cases hmb : m b <;> simp_all
  | or2 a b =>
    unfold tseitinGate tseitinOr2 evalCnf evalClause evalLit evalGate pos neg
    cases hmy : m y <;> cases hma : m a <;> cases hmb : m b <;> simp_all
  | xor2 a b =>
    unfold tseitinGate tseitinXor2 evalCnf evalClause evalLit evalGate pos neg
    cases hmy : m y <;> cases hma : m a <;> cases hmb : m b <;> simp_all
  | mux2 s t e =>
    unfold tseitinGate tseitinMux2 evalCnf evalClause evalLit evalGate pos neg
    cases hmy : m y <;> cases hms : m s <;> cases hmt : m t <;> cases hme : m e <;> simp_all
  | lut6 tt i0 i1 i2 i3 i4 i5 =>
    exact tseitinLut6_iff m y tt i0 i1 i2 i3 i4 i5

/-- Tseitin CNF encoding of a list of gate nodes. -/
def tseitinNodes : List Node → Cnf
  | [] => []
  | n :: rest => tseitinGate n.out n.gate ++ tseitinNodes rest

/-- Tseitin CNF encoding of an entire combinational circuit. -/
def tseitinCircuit (c : Circuit) : Cnf :=
  tseitinNodes c.nodes

/-- A valuation `m` satisfies `tseitinNodes nodes` iff it satisfies every node's gate equation. -/
theorem tseitinNodes_iff (m : Model) (nodes : List Node) :
    evalCnf m (tseitinNodes nodes) = true ↔ ∀ n ∈ nodes, m n.out = evalGate m n.gate := by
  induction nodes with
  | nil =>
    simp [tseitinNodes, evalCnf]
  | cons n rest ih =>
    unfold tseitinNodes
    rw [evalCnf_append, Bool.and_eq_true, tseitinGate_iff, ih]
    constructor
    · rintro ⟨hn, hrest⟩ n' hn'
      rcases List.mem_cons.mp hn' with rfl | hmem
      · exact hn
      · exact hrest n' hmem
    · intro h
      exact ⟨h n (List.mem_cons_self ..), fun n' hn' => h n' (List.mem_cons_of_mem n hn')⟩

/-- Tseitin Soundness: the canonical wire valuation `evalCircuitModel c x` satisfies `tseitinCircuit c`. -/
theorem tseitinCircuit_sound {c : Circuit} (hwf : c.WellFormed) (x : InputEnv) :
    evalCnf (evalCircuitModel c x) (tseitinCircuit c) = true := by
  rw [tseitinCircuit, tseitinNodes_iff]
  exact evalNodes_node_eq hwf.1 x

/-- Tseitin Completeness: any model `m` of `tseitinCircuit c` agrees with `evalCircuitModel c m`
    on every primary output wire, hence `c.outputs.map m = evalCircuit c m`. -/
theorem tseitinCircuit_complete {c : Circuit} (hwf : c.WellFormed) {m : Model}
    (hm : evalCnf m (tseitinCircuit c) = true) :
    c.outputs.map m = evalCircuit c m := by
  have hgates : ∀ n ∈ c.nodes, m n.out = evalGate m n.gate :=
    (tseitinNodes_iff m c.nodes).mp hm
  have huniq := evalNodes_unique hwf.1 (x := m) (m := m) (fun _ _ => rfl) hgates
  unfold evalCircuit evalCircuitModel
  apply List.map_congr_left
  intro o ho
  rcases hwf.2 o ho with hlt | ⟨n, hn, rfl⟩
  · exact huniq o (Or.inl hlt)
  · exact huniq n.out (Or.inr (Or.inr ⟨n, hn, rfl⟩))

/-! ## 5. Internal Wire Relocation & Combinational Miter Construction -/

/-- Relocate internal wires (`w ≥ numInputs`) by `off` while keeping primary inputs fixed. -/
def shiftWire (numInputs off : Nat) (w : Wire) : Wire :=
  if w < numInputs then w else w + off

def shiftGate (numInputs off : Nat) : Gate → Gate
  | .const b                  => .const b
  | .buf a                    => .buf (shiftWire numInputs off a)
  | .inv a                    => .inv (shiftWire numInputs off a)
  | .and2 a b                 => .and2 (shiftWire numInputs off a) (shiftWire numInputs off b)
  | .or2 a b                  => .or2 (shiftWire numInputs off a) (shiftWire numInputs off b)
  | .xor2 a b                 => .xor2 (shiftWire numInputs off a) (shiftWire numInputs off b)
  | .mux2 s t e               => .mux2 (shiftWire numInputs off s) (shiftWire numInputs off t)
                                       (shiftWire numInputs off e)
  | .lut6 tt i0 i1 i2 i3 i4 i5 =>
      .lut6 tt (shiftWire numInputs off i0) (shiftWire numInputs off i1)
               (shiftWire numInputs off i2) (shiftWire numInputs off i3)
               (shiftWire numInputs off i4) (shiftWire numInputs off i5)

def shiftNode (numInputs off : Nat) (n : Node) : Node :=
  { out := shiftWire numInputs off n.out, gate := shiftGate numInputs off n.gate }

def shiftCircuit (off : Nat) (c : Circuit) : Circuit :=
  { numInputs := c.numInputs,
    nodes     := c.nodes.map (shiftNode c.numInputs off),
    outputs   := c.outputs.map (shiftWire c.numInputs off) }

theorem shiftWire_lt {numInputs off w : Nat} (h : w < numInputs) :
    shiftWire numInputs off w = w := by
  simp [shiftWire, h]

theorem shiftWire_ge {numInputs off w : Nat} (h : numInputs ≤ w) :
    shiftWire numInputs off w = w + off := by
  have hnot : ¬ (w < numInputs) := by omega
  simp [shiftWire, hnot]

theorem shiftWire_strict_mono {numInputs off u v : Nat} (h : u < v) :
    shiftWire numInputs off u < shiftWire numInputs off v := by
  by_cases hu : u < numInputs
  · by_cases hv : v < numInputs
    · simp only [shiftWire, hu, hv, ite_true]; exact h
    · simp only [shiftWire, hu, hv, ite_true, ite_false]
      exact Nat.lt_of_lt_of_le h (Nat.le_add_right v off)
  · by_cases hv : v < numInputs
    · exact absurd (Nat.lt_trans h hv) hu
    · simp only [shiftWire, hu, hv, ite_false]
      exact Nat.add_lt_add_right h off

theorem shiftGate_fanins (numInputs off : Nat) (g : Gate) :
    (shiftGate numInputs off g).fanins = g.fanins.map (shiftWire numInputs off) := by
  cases g <;> rfl

theorem evalGate_shift (numInputs off : Nat) (m : Model) (g : Gate) :
    evalGate m (shiftGate numInputs off g) =
      evalGate (fun w => m (shiftWire numInputs off w)) g := by
  cases g <;> rfl

private theorem shiftNodes_wellFormed {numInputs lb off : Nat} {defined : List Wire}
    {nodes : List Node} (hlb_ge : numInputs ≤ lb)
    (hwf : NodesWellFormed numInputs lb defined nodes) :
    NodesWellFormed numInputs (lb + off) (defined.map (shiftWire numInputs off))
      (nodes.map (shiftNode numInputs off)) := by
  induction nodes generalizing lb defined with
  | nil => trivial
  | cons n rest ih =>
    rcases hwf with ⟨hlb, hdef, hfan, hrest⟩
    have hout_ge : numInputs ≤ n.out := Nat.le_trans hlb_ge hlb
    have hout_eq : shiftWire numInputs off n.out = n.out + off := shiftWire_ge hout_ge
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [shiftNode, hout_eq]; exact hlb
    · intro w hw
      simp only [shiftNode, shiftGate_fanins, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      rcases hdef u hu with hlt | hmem
      · rw [shiftWire_lt hlt]; exact Or.inl hlt
      · exact Or.inr (List.mem_map.mpr ⟨u, hmem, rfl⟩)
    · intro w hw
      simp only [shiftNode, shiftGate_fanins, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact shiftWire_strict_mono (hfan u hu)
    · have hih := ih (Nat.le_trans hout_ge (Nat.le_succ _)) hrest
      have hsucc : n.out + 1 + off = (shiftNode numInputs off n).out + 1 := by
        simp [shiftNode, hout_eq]; exact Nat.add_right_comm n.out 1 off
      rw [← hsucc]
      exact hih

/-- Wire relocation preserves `Circuit.WellFormed`. -/
theorem shiftCircuit_wellFormed (off : Nat) {c : Circuit} (hwf : c.WellFormed) :
    (shiftCircuit off c).WellFormed := by
  constructor
  · have h := shiftNodes_wellFormed (off := off) (Nat.le_refl c.numInputs) hwf.1
    have hmono : ∀ lb1 lb2 defn ns, lb1 ≤ lb2 →
        NodesWellFormed c.numInputs lb2 defn ns →
        NodesWellFormed c.numInputs lb1 defn ns := by
      intro lb1 lb2 defn ns hle hns
      cases ns with
      | nil => trivial
      | cons n rest =>
        rcases hns with ⟨h1, h2, h3, h4⟩
        exact ⟨Nat.le_trans hle h1, h2, h3, h4⟩
    exact hmono c.numInputs (c.numInputs + off) [] _ (Nat.le_add_right _ _) h
  · intro o ho
    simp only [shiftCircuit, List.mem_map] at ho
    rcases ho with ⟨o0, ho0, rfl⟩
    rcases hwf.2 o0 ho0 with hlt | ⟨n, hn, rfl⟩
    · rw [shiftWire_lt hlt]; exact Or.inl hlt
    · exact Or.inr ⟨shiftNode c.numInputs off n, List.mem_map.mpr ⟨n, hn, rfl⟩, rfl⟩

/-- Every node output in `shiftCircuit off c` is at least `c.numInputs + off`. -/
theorem shiftCircuit_node_out_ge (off : Nat) {c : Circuit} (hwf : c.WellFormed)
    {n : Node} (hn : n ∈ (shiftCircuit off c).nodes) :
    c.numInputs + off ≤ n.out := by
  simp only [shiftCircuit, List.mem_map] at hn
  rcases hn with ⟨n0, hn0, rfl⟩
  have hge := nodesWellFormed_ge hwf.1 n0 hn0
  simp only [shiftNode, shiftWire_ge hge]
  exact Nat.add_le_add_right hge off

/-- Relocating internal wires preserves exact circuit output semantics for every input `x`. -/
theorem shiftCircuit_eval_eq (off : Nat) {c : Circuit} (hwf : c.WellFormed) (x : InputEnv) :
    evalCircuit (shiftCircuit off c) x = evalCircuit c x := by
  let m' : Model := evalCircuitModel (shiftCircuit off c) x
  let mPulled : Model := fun w => m' (shiftWire c.numInputs off w)
  have hwf' := shiftCircuit_wellFormed off hwf
  have hinit : ∀ w, (w < c.numInputs ∨ w ∈ ([] : List Wire)) → mPulled w = x w := by
    intro w hw
    rcases hw with hlt | hmem
    · change m' (shiftWire c.numInputs off w) = x w
      rw [shiftWire_lt hlt]
      exact evalCircuitModel_input hwf' x hlt
    · contradiction
  have hgates : ∀ n ∈ c.nodes, mPulled n.out = evalGate mPulled n.gate := by
    intro n hn
    have hn' : shiftNode c.numInputs off n ∈ (shiftCircuit off c).nodes :=
      List.mem_map.mpr ⟨n, hn, rfl⟩
    have heq := evalNodes_node_eq hwf'.1 x (shiftNode c.numInputs off n) hn'
    change m' (shiftWire c.numInputs off n.out) =
           evalGate m' (shiftGate c.numInputs off n.gate) at heq
    rw [evalGate_shift] at heq
    exact heq
  have huniq := evalNodes_unique hwf.1 hinit hgates
  unfold evalCircuit evalCircuitModel
  change (c.outputs.map (shiftWire c.numInputs off)).map m' = c.outputs.map (evalNodes x c.nodes)
  rw [List.map_map]
  apply List.map_congr_left
  intro o ho
  change mPulled o = evalNodes x c.nodes o
  rcases hwf.2 o ho with hlt | ⟨n, hn, rfl⟩
  · exact huniq o (Or.inl hlt)
  · exact huniq n.out (Or.inr (Or.inr ⟨n, hn, rfl⟩))

/-- Build the miter XOR comparator gates for paired outputs starting at fresh wire `base`. -/
def miterXorCnf (base : Wire) : List Wire → List Wire → Cnf
  | [], _ => []
  | _, [] => []
  | o1 :: os1, o2 :: os2 =>
      tseitinXor2 base o1 o2 ++ miterXorCnf (base + 1) os1 os2

/-- Build the miter OR clause `[d_0, d_1, ..., d_{k-1}]` asserting at least one output differs. -/
def miterOrClause (base : Wire) : Nat → Clause
  | 0 => []
  | n + 1 => pos base :: miterOrClause (base + 1) n

/-- Full Combinational Miter CNF `Miter(C1, C2)`:
    - `tseitinCircuit C1`
    - `tseitinCircuit (shiftCircuit C1.wireBound C2)` (disjoint internal wires, shared primary inputs)
    - `miterXorCnf miterBase C1.outputs C2'.outputs`
    - `[miterOrClause miterBase C1.outputs.length]` -/
def miterCnf (c1 c2 : Circuit) : Cnf :=
  let c2' := shiftCircuit c1.wireBound c2
  let miterBase := max c1.wireBound c2'.wireBound
  tseitinCircuit c1 ++
  tseitinCircuit c2' ++
  miterXorCnf miterBase c1.outputs c2'.outputs ++
  [miterOrClause miterBase c1.outputs.length]

private theorem eval_miterXorCnf_iff (m : Model) (base : Wire)
    (os1 os2 : List Wire) (hlen : os1.length = os2.length) :
    evalCnf m (miterXorCnf base os1 os2) = true ↔
      ∀ (k : Nat) (hk : k < os1.length),
        m (base + k) = xor (m (os1.get ⟨k, hk⟩)) (m (os2.get ⟨k, hlen ▸ hk⟩)) := by
  induction os1 generalizing base os2 with
  | nil =>
    cases os2 with
    | nil => simp [miterXorCnf, evalCnf]
    | cons _ _ => simp at hlen
  | cons o1 rest1 ih =>
    cases os2 with
    | nil => simp at hlen
    | cons o2 rest2 =>
      have hlen' : rest1.length = rest2.length := Nat.succ.inj hlen
      unfold miterXorCnf
      rw [evalCnf_append, Bool.and_eq_true]
      have hxor : evalCnf m (tseitinXor2 base o1 o2) = true ↔ m base = xor (m o1) (m o2) :=
        tseitinGate_iff m base (.xor2 o1 o2)
      rw [hxor, ih (base + 1) rest2 hlen']
      constructor
      · rintro ⟨h0, hrest⟩ k hk
        cases k with
        | zero => simpa using h0
        | succ j =>
          have hj : j < rest1.length := Nat.lt_of_succ_lt_succ hk
          have hstep := hrest j hj
          have hadd : base + (j + 1) = base + 1 + j := Nat.add_right_comm base j 1
          rw [hadd]
          exact hstep
      · intro hall
        refine ⟨?_, ?_⟩
        · simpa using hall 0 (Nat.zero_lt_succ _)
        · intro j hj
          have hstep := hall (j + 1) (Nat.succ_lt_succ hj)
          have hadd : base + (j + 1) = base + 1 + j := Nat.add_right_comm base j 1
          rw [← hadd]
          exact hstep

private theorem eval_miterOrClause_iff (m : Model) (base n : Nat) :
    evalClause m (miterOrClause base n) = true ↔ ∃ k < n, m (base + k) = true := by
  induction n generalizing base with
  | zero =>
    simp [miterOrClause, evalClause]
  | succ j ih =>
    unfold miterOrClause
    change (evalLit m (pos base) || evalClause m (miterOrClause (base + 1) j)) = true ↔ _
    rw [Bool.or_eq_true, ih (base + 1)]
    have hpos : evalLit m (pos base) = true ↔ m base = true := by
      unfold evalLit pos; cases m base <;> simp
    rw [hpos]
    constructor
    · rintro (h0 | ⟨k, hk, hmk⟩)
      · exact ⟨0, Nat.zero_lt_succ j, by simpa using h0⟩
      · refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
        have hadd : base + (k + 1) = base + 1 + k := by omega
        rw [hadd]
        exact hmk
    · rintro ⟨k, hk, hmk⟩
      cases k with
      | zero => exact Or.inl (by simpa using hmk)
      | succ k' =>
        have hk' : k' < j := Nat.lt_of_succ_lt_succ hk
        refine Or.inr ⟨k', hk', ?_⟩
        rw [← Nat.add_right_comm base k' 1]
        exact hmk

private theorem list_ne_iff_exists_get {α : Type} (l1 l2 : List α) (hlen : l1.length = l2.length)
    (hne : l1 ≠ l2) :
    ∃ (k : Nat) (hk : k < l1.length), l1.get ⟨k, hk⟩ ≠ l2.get ⟨k, hlen ▸ hk⟩ := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      by_cases hxy : x = y
      · subst hxy
        have hxs : xs ≠ ys := fun h => hne (by rw [h])
        rcases ih ys hlen' hxs with ⟨k, hk, hneq⟩
        exact ⟨k + 1, Nat.succ_lt_succ hk, hneq⟩
      · exact ⟨0, Nat.zero_lt_succ _, hxy⟩

private theorem eval_xor_eq_true_iff (a b : Bool) : xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> simp

private theorem get_map_eq {α β : Type} (f : α → β) (l : List α) (k : Nat) (hk : k < l.length) :
    (l.map f).get ⟨k, by simp [hk]⟩ = f (l.get ⟨k, hk⟩) := by
  induction l generalizing k with
  | nil => contradiction
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hk)

/-- Helper: lookup `k`-th output wire with default `0`. -/
def wireAt (ws : List Wire) (k : Nat) : Wire :=
  match ws[k]? with
  | some w => w
  | none => 0

private theorem wireAt_eq_get (ws : List Wire) (k : Nat) (hk : k < ws.length) :
    wireAt ws k = ws.get ⟨k, hk⟩ := by
  unfold wireAt
  simp [List.getElem?_eq_getElem hk]

/-! ## 6. Main Soundness & Completeness Theorems for Combinational Miter FEC -/

/-- **Main Theorem (Combinational Miter Soundness)**:
    For any two well-formed combinational circuits `C1` and `C2` (including LUT6 technology-mapped
    circuits) with equal input and output arities, if `Miter(C1, C2)` is UNSAT, then
    `∀ x, evalCircuit C1 x = evalCircuit C2 x`. -/
theorem miter_unsat_implies_equiv {c1 c2 : Circuit}
    (hwf1 : c1.WellFormed) (hwf2 : c2.WellFormed)
    (hin : c1.numInputs = c2.numInputs)
    (hout : c1.outputs.length = c2.outputs.length)
    (hunsat : Unsat (miterCnf c1 c2)) :
    ∀ x : InputEnv, evalCircuit c1 x = evalCircuit c2 x := by
  intro x
  by_cases heq : evalCircuit c1 x = evalCircuit c2 x
  · exact heq
  · exfalso
    let c2' := shiftCircuit c1.wireBound c2
    let miterBase := max c1.wireBound c2'.wireBound
    let m1 := evalCircuitModel c1 x
    let m2 := evalCircuitModel c2' x
    have hwf2' : c2'.WellFormed := shiftCircuit_wellFormed c1.wireBound hwf2
    have hout' : c1.outputs.length = c2'.outputs.length := by
      simp [c2', shiftCircuit, hout]
    -- Construct a satisfying model `mComb` for `miterCnf c1 c2` from the disagreeing input `x`.
    let mComb : Model := fun w =>
      if w < c1.wireBound then m1 w
      else if w < miterBase then m2 w
      else xor (m1 (wireAt c1.outputs (w - miterBase))) (m2 (wireAt c2'.outputs (w - miterBase)))
    -- 1. `mComb` agrees with `m1` on all wires `< c1.wireBound`.
    have hmComb_c1 : ∀ w < c1.wireBound, mComb w = m1 w := by
      intro w hw; simp [mComb, hw]
    -- 2. `mComb` agrees with `m2` on primary inputs and on all internal wires of `c2'`.
    have hmComb_c2_in : ∀ w < c2'.numInputs, mComb w = m2 w := by
      intro w hw
      have hw1 : w < c1.numInputs := by simpa [c2', shiftCircuit, hin] using hw
      have hwb : w < c1.wireBound := Nat.lt_trans hw1 (Circuit.numInputs_lt_wireBound c1)
      rw [hmComb_c1 w hwb]
      dsimp only [m1, m2]
      rw [evalCircuitModel_input hwf1 x hw1, evalCircuitModel_input hwf2' x hw]
    have hmComb_c2_int : ∀ w, c1.wireBound ≤ w → w < c2'.wireBound → mComb w = m2 w := by
      intro w hge hlt
      have hnot1 : ¬ (w < c1.wireBound) := by omega
      have hltM : w < miterBase := by omega
      simp [mComb, hnot1, hltM]
    -- 3. `mComb` satisfies `tseitinCircuit c1`.
    have hsat1 : evalCnf mComb (tseitinCircuit c1) = true := by
      rw [tseitinCircuit, tseitinNodes_iff]
      intro n hn
      have hn_lt : n.out < c1.wireBound := Circuit.node_out_lt_wireBound hn
      rw [hmComb_c1 n.out hn_lt]
      have hnode := evalNodes_node_eq hwf1.1 x n hn
      change m1 n.out = evalGate m1 n.gate at hnode
      rw [hnode]
      apply evalGate_congr
      intro w hw
      have hw_lt : w < n.out := nodesWellFormed_fanin_lt hwf1.1 n hn w hw
      exact (hmComb_c1 w (Nat.lt_trans hw_lt hn_lt)).symm
    -- 4. `mComb` satisfies `tseitinCircuit c2'`.
    have hsat2 : evalCnf mComb (tseitinCircuit c2') = true := by
      rw [tseitinCircuit, tseitinNodes_iff]
      intro n hn
      have hn_ge : c2.numInputs + c1.wireBound ≤ n.out :=
        shiftCircuit_node_out_ge c1.wireBound hwf2 hn
      have hn_lt : n.out < c2'.wireBound := Circuit.node_out_lt_wireBound hn
      rw [hmComb_c2_int n.out (by omega) hn_lt]
      have hnode := evalNodes_node_eq hwf2'.1 x n hn
      change m2 n.out = evalGate m2 n.gate at hnode
      rw [hnode]
      apply evalGate_congr
      intro w hw
      by_cases hwin : w < c2'.numInputs
      · exact (hmComb_c2_in w hwin).symm
      · have hw_lt : w < n.out := nodesWellFormed_fanin_lt hwf2'.1 n hn w hw
        have hw_ge_cb : c1.wireBound ≤ w := by
          have hmem_c2 : ∃ n0 ∈ c2.nodes, shiftNode c2.numInputs c1.wireBound n0 = n := by
            simpa [c2', shiftCircuit] using hn
          rcases hmem_c2 with ⟨n0, _, rfl⟩
          simp only [shiftNode, shiftGate_fanins, List.mem_map] at hw
          rcases hw with ⟨u, _, rfl⟩
          by_cases hu : u < c2.numInputs
          · rw [shiftWire_lt hu] at hwin
            have : u < c2'.numInputs := by simpa [c2', shiftCircuit] using hu
            exact absurd this hwin
          · rw [shiftWire_ge (Nat.le_of_not_lt hu)]
            exact Nat.le_add_left _ _
        exact (hmComb_c2_int w hw_ge_cb (Nat.lt_trans hw_lt hn_lt)).symm
    -- 5. `mComb` agrees with `m1` on `c1.outputs` and with `m2` on `c2'.outputs`.
    have hmComb_o1 : ∀ o ∈ c1.outputs, mComb o = m1 o :=
      fun o ho => hmComb_c1 o (Circuit.output_lt_wireBound ho)
    have hmComb_o2 : ∀ o ∈ c2'.outputs, mComb o = m2 o := by
      intro o ho
      by_cases hlt : o < c2'.numInputs
      · exact hmComb_c2_in o hlt
      · have ho_lt : o < c2'.wireBound := Circuit.output_lt_wireBound ho
        have ho_ge : c1.wireBound ≤ o := by
          simp only [c2', shiftCircuit, List.mem_map] at ho
          rcases ho with ⟨o0, _, rfl⟩
          by_cases ho0 : o0 < c2.numInputs
          · rw [shiftWire_lt ho0] at hlt
            have : o0 < c2'.numInputs := by simpa [c2', shiftCircuit] using ho0
            exact absurd this hlt
          · rw [shiftWire_ge (Nat.le_of_not_lt ho0)]
            exact Nat.le_add_left _ _
        exact hmComb_c2_int o ho_ge ho_lt
    -- 6. `mComb` satisfies `miterXorCnf`.
    have hsatXor : evalCnf mComb (miterXorCnf miterBase c1.outputs c2'.outputs) = true := by
      rw [eval_miterXorCnf_iff mComb miterBase c1.outputs c2'.outputs hout']
      intro k hk
      have hnot1 : ¬ (miterBase + k < c1.wireBound) := by omega
      have hnot2 : ¬ (miterBase + k < miterBase) := by omega
      have hsub : miterBase + k - miterBase = k := by omega
      have ho1_mem : c1.outputs.get ⟨k, hk⟩ ∈ c1.outputs := List.get_mem _ _
      have ho2_mem : c2'.outputs.get ⟨k, hout' ▸ hk⟩ ∈ c2'.outputs := List.get_mem _ _
      rw [hmComb_o1 _ ho1_mem, hmComb_o2 _ ho2_mem]
      simp only [mComb, hnot1, hnot2, ite_false, hsub]
      rw [wireAt_eq_get c1.outputs k hk, wireAt_eq_get c2'.outputs k (hout' ▸ hk)]
    -- 7. `mComb` satisfies `miterOrClause` because `evalCircuit c1 x ≠ evalCircuit c2' x`.
    have hne' : evalCircuit c1 x ≠ evalCircuit c2' x := by
      rwa [shiftCircuit_eval_eq c1.wireBound hwf2 x]
    have hlen_eval : (evalCircuit c1 x).length = (evalCircuit c2' x).length := by
      simp [evalCircuit, hout']
    rcases list_ne_iff_exists_get (evalCircuit c1 x) (evalCircuit c2' x) hlen_eval hne' with
      ⟨k, hk_eval, hdiff⟩
    have hk : k < c1.outputs.length := by simpa [evalCircuit] using hk_eval
    have hdiff_m : m1 (c1.outputs.get ⟨k, hk⟩) ≠ m2 (c2'.outputs.get ⟨k, hout' ▸ hk⟩) := by
      unfold evalCircuit at hdiff
      rw [get_map_eq m1 c1.outputs k hk, get_map_eq m2 c2'.outputs k (hout' ▸ hk)] at hdiff
      exact hdiff
    have hsatOr : evalClause mComb (miterOrClause miterBase c1.outputs.length) = true := by
      rw [eval_miterOrClause_iff]
      refine ⟨k, hk, ?_⟩
      have hnot1 : ¬ (miterBase + k < c1.wireBound) := by omega
      have hnot2 : ¬ (miterBase + k < miterBase) := by omega
      have hsub : miterBase + k - miterBase = k := by omega
      simp only [mComb, hnot1, hnot2, ite_false, hsub]
      rw [wireAt_eq_get c1.outputs k hk, wireAt_eq_get c2'.outputs k (hout' ▸ hk)]
      exact (eval_xor_eq_true_iff _ _).mpr hdiff_m
    -- 8. Combine all four parts to contradict `hunsat`.
    have hsatAll : evalCnf mComb (miterCnf c1 c2) = true := by
      unfold miterCnf
      change evalCnf mComb
        (tseitinCircuit c1 ++ tseitinCircuit c2' ++
         miterXorCnf miterBase c1.outputs c2'.outputs ++
         [miterOrClause miterBase c1.outputs.length]) = true
      rw [evalCnf_append, evalCnf_append, evalCnf_append]
      have hunit : evalCnf mComb [miterOrClause miterBase c1.outputs.length] = true := by
        simp [evalCnf, hsatOr]
      rw [hsat1, hsat2, hsatXor, hunit]
      rfl
    have hfalse := hunsat mComb
    rw [hsatAll] at hfalse
    contradiction

/-- **Miter Completeness (Counterexample Extraction)**:
    If `Miter(C1, C2)` is satisfiable, then any satisfying model `m` directly provides a
    primary-input counterexample on which `evalCircuit C1 m ≠ evalCircuit C2 m`. -/
theorem miter_sat_implies_counterexample {c1 c2 : Circuit}
    (hwf1 : c1.WellFormed) (hwf2 : c2.WellFormed)
    (hout : c1.outputs.length = c2.outputs.length)
    (hsat : Sat (miterCnf c1 c2)) :
    ∃ x : InputEnv, evalCircuit c1 x ≠ evalCircuit c2 x := by
  rcases hsat with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  let c2' := shiftCircuit c1.wireBound c2
  let miterBase := max c1.wireBound c2'.wireBound
  have hwf2' : c2'.WellFormed := shiftCircuit_wellFormed c1.wireBound hwf2
  have hout' : c1.outputs.length = c2'.outputs.length := by
    simp [c2', shiftCircuit, hout]
  unfold miterCnf at hm
  change evalCnf m
    (tseitinCircuit c1 ++ tseitinCircuit c2' ++
     miterXorCnf miterBase c1.outputs c2'.outputs ++
     [miterOrClause miterBase c1.outputs.length]) = true at hm
  rw [evalCnf_append, evalCnf_append, evalCnf_append] at hm
  have h123_4 := (Bool.and_eq_true _ _).mp hm
  have h12_3 := (Bool.and_eq_true _ _).mp h123_4.1
  have h1_2 := (Bool.and_eq_true _ _).mp h12_3.1
  have hsat1 : evalCnf m (tseitinCircuit c1) = true := h1_2.1
  have hsat2 : evalCnf m (tseitinCircuit c2') = true := h1_2.2
  have hsatXor : evalCnf m (miterXorCnf miterBase c1.outputs c2'.outputs) = true := h12_3.2
  have hsatOr : evalClause m (miterOrClause miterBase c1.outputs.length) = true := by
    simpa [evalCnf] using h123_4.2
  have heval1 : c1.outputs.map m = evalCircuit c1 m := tseitinCircuit_complete hwf1 hsat1
  have heval2 : c2'.outputs.map m = evalCircuit c2' m := tseitinCircuit_complete hwf2' hsat2
  rcases (eval_miterOrClause_iff m miterBase c1.outputs.length).mp hsatOr with ⟨k, hk, hmk⟩
  have hxor_k := (eval_miterXorCnf_iff m miterBase c1.outputs c2'.outputs hout').mp hsatXor k hk
  rw [hmk] at hxor_k
  have hne_out : m (c1.outputs.get ⟨k, hk⟩) ≠ m (c2'.outputs.get ⟨k, hout' ▸ hk⟩) :=
    (eval_xor_eq_true_iff _ _).mp hxor_k.symm
  intro heq
  have heq' : evalCircuit c1 m = evalCircuit c2' m := by
    rw [shiftCircuit_eval_eq c1.wireBound hwf2 m]
    exact heq
  rw [← heval1, ← heval2] at heq'
  have hget := congrArg (fun l => l[k]?) heq'
  simp [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hout' ▸ hk)] at hget
  exact hne_out hget

/-- **Exact Biconditional for Combinational Miter Equivalence**:
    `UNSAT(Miter(C1, C2)) ↔ ∀ x, evalCircuit C1 x = evalCircuit C2 x`. -/
theorem miter_unsat_iff_equiv {c1 c2 : Circuit}
    (hwf1 : c1.WellFormed) (hwf2 : c2.WellFormed)
    (hin : c1.numInputs = c2.numInputs)
    (hout : c1.outputs.length = c2.outputs.length) :
    Unsat (miterCnf c1 c2) ↔ ∀ x : InputEnv, evalCircuit c1 x = evalCircuit c2 x := by
  constructor
  · exact miter_unsat_implies_equiv hwf1 hwf2 hin hout
  · intro hequiv
    rw [unsat_iff_not_sat]
    intro hsat
    rcases miter_sat_implies_counterexample hwf1 hwf2 hout hsat with ⟨x, hne⟩
    exact hne (hequiv x)

/-! ## 7. End-to-End CDCL Certification & LUT6 Technology Mapping Pipeline Soundness -/

/-- **End-to-End CDCL Miter Theorem**:
    If a CDCL solver produces a verified RUP refutation (`checkCdclProof (miterCnf C1 C2) proof = true`),
    then `C1` and `C2` are functionally equivalent on all primary input assignments `x`. -/
theorem cdcl_refutation_implies_equiv {c1 c2 : Circuit} {proof : CdclProof}
    (hwf1 : c1.WellFormed) (hwf2 : c2.WellFormed)
    (hin : c1.numInputs = c2.numInputs)
    (hout : c1.outputs.length = c2.outputs.length)
    (hproof : checkCdclProof (miterCnf c1 c2) proof = true) :
    ∀ x : InputEnv, evalCircuit c1 x = evalCircuit c2 x :=
  miter_unsat_implies_equiv hwf1 hwf2 hin hout (checkCdclProof_sound hproof)

/-- **Multi-Pass LUT6 Technology Mapping Composition**:
    Composing two verified optimization passes (e.g., AIG synthesis `C0 → C1` followed by
    Kintex-7 LUT6 K-cut mapping / pin-permutation / EXDC minimization `C1 → C2`) yields
    end-to-end equivalence `evalCircuit C0 x = evalCircuit C2 x` and `UNSAT(Miter(C0, C2))`. -/
theorem lut6_techmap_pipeline_sound {c0 c1 c2 : Circuit}
    (hwf0 : c0.WellFormed) (hwf1 : c1.WellFormed) (hwf2 : c2.WellFormed)
    (hin01 : c0.numInputs = c1.numInputs) (hin12 : c1.numInputs = c2.numInputs)
    (hout01 : c0.outputs.length = c1.outputs.length)
    (hout12 : c1.outputs.length = c2.outputs.length)
    (h01 : Unsat (miterCnf c0 c1)) (h12 : Unsat (miterCnf c1 c2)) :
    (∀ x : InputEnv, evalCircuit c0 x = evalCircuit c2 x) ∧ Unsat (miterCnf c0 c2) := by
  have heq01 := miter_unsat_implies_equiv hwf0 hwf1 hin01 hout01 h01
  have heq12 := miter_unsat_implies_equiv hwf1 hwf2 hin12 hout12 h12
  have heq02 : ∀ x : InputEnv, evalCircuit c0 x = evalCircuit c2 x :=
    fun x => Eq.trans (heq01 x) (heq12 x)
  exact ⟨heq02, (miter_unsat_iff_equiv hwf0 hwf2 (Eq.trans hin01 hin12)
                 (Eq.trans hout01 hout12)).mpr heq02⟩

/-! ## 8. Concrete Verified LUT6 Technology Mapping Example -/

/-- Pre-mapping gate-level cone: `y = MUX2(i0, AND2(i1, i2), XOR2(i1, i2))` on 3 primary inputs. -/
def coneBeforeLut6 : Circuit :=
  { numInputs := 3,
    nodes :=
      [ { out := 3, gate := .and2 1 2 },
        { out := 4, gate := .xor2 1 2 },
        { out := 5, gate := .mux2 0 3 4 } ],
    outputs := [5] }

/-- Truth table for `f(i0, i1, i2) = if i0 then (i1 && i2) else (xor i1 i2)` replicated across
    unused pins `i3, i4, i5` (low byte `0b1001_0100 = 0x94`). -/
def lut6MuxAndXorTT : BitVec 64 := 0x9494949494949494#64

/-- Post-mapping Kintex-7 single-LUT6 implementation collapsing the 3-gate cone into 1 LUT6. -/
def coneAfterLut6 : Circuit :=
  { numInputs := 3,
    nodes :=
      [ { out := 3, gate := .lut6 lut6MuxAndXorTT 0 1 2 0 0 0 } ],
    outputs := [3] }

theorem coneBeforeLut6_wellFormed : coneBeforeLut6.WellFormed := by
  unfold Circuit.WellFormed coneBeforeLut6 NodesWellFormed
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · intro w hw; simp [Gate.fanins] at hw; rcases hw with rfl | rfl <;> decide
    · intro w hw; simp [Gate.fanins] at hw; rcases hw with rfl | rfl <;> decide
    · decide
    · intro w hw; simp [Gate.fanins] at hw; rcases hw with rfl | rfl <;> decide
    · intro w hw; simp [Gate.fanins] at hw; rcases hw with rfl | rfl <;> decide
    · decide
    · intro w hw; simp [Gate.fanins] at hw; rcases hw with rfl | rfl | rfl <;> decide
    · intro w hw; simp [Gate.fanins] at hw; rcases hw with rfl | rfl | rfl <;> decide
  · intro o ho
    simp at ho
    subst ho
    exact Or.inr ⟨{ out := 5, gate := .mux2 0 3 4 }, by simp, rfl⟩

theorem coneAfterLut6_wellFormed : coneAfterLut6.WellFormed := by
  unfold Circuit.WellFormed coneAfterLut6 NodesWellFormed
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, trivial⟩
    · intro w hw; simp [Gate.fanins] at hw; rcases hw with rfl | rfl | rfl | rfl <;> decide
    · intro w hw; simp [Gate.fanins] at hw; rcases hw with rfl | rfl | rfl | rfl <;> decide
  · intro o ho
    simp at ho
    subst ho
    exact Or.inr ⟨{ out := 3, gate := .lut6 lut6MuxAndXorTT 0 1 2 0 0 0 }, by simp, rfl⟩

/-- Machine-checked equivalence and miter unsatisfiability of the 3-gate cone vs. 1-LUT6 cell. -/
theorem lut6_mux2_mapping_equiv :
    (∀ x : InputEnv, evalCircuit coneBeforeLut6 x = evalCircuit coneAfterLut6 x) ∧
    Unsat (miterCnf coneBeforeLut6 coneAfterLut6) := by
  have heq : ∀ x : InputEnv, evalCircuit coneBeforeLut6 x = evalCircuit coneAfterLut6 x := by
    intro x
    simp [evalCircuit, evalCircuitModel, coneBeforeLut6, coneAfterLut6,
      evalNodes, evalGate, evalLut6, lut6MuxAndXorTT, lut6Index, updateWire]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  exact ⟨heq, (miter_unsat_iff_equiv coneBeforeLut6_wellFormed coneAfterLut6_wellFormed rfl rfl).mpr heq⟩

end ZedCdclMiterEquiv
