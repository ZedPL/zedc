/-!
# Soundness of Zed's Small LCF Proof Kernel (`proof { }` / `@refines` / `lemma`) and Zero-Axiom Trusted Base

Zero-trust, self-contained Lean 4.36 formalization of Zed's sealed LCF proof kernel
(`zed/selfhost/verify/proof_kernel/*`, `zed/selfhost/verify/grade.zed`, and
`zed/selfhost/check/lemma_refines/*`):

1. **Evidence Grade Lattice & Zero-Axiom Trust Boundary (`Grade`):**
   Formalizes Zed's four-level evidence lattice (`assumed < checked < proved < axiom_`),
   proves full bounded lattice laws (reflexivity, antisymmetry, transitivity, commutativity,
   associativity, idempotence, absorption, and list-meet monotonicity), and establishes
   the zero-axiom isolation boundary separating formally proved theorems (`Grade.proved`)
   from rung-9 waivers (`Grade.assumed`), bounded tests (`Grade.checked`), and explicit
   TCB axioms (`Grade.axiom_`).
2. **Kernel Expression & Proposition IR (`ArithExpr`, `PropExpr`):**
   Formalizes the kernel's arithmetic and propositional AST, environment valuations,
   denotational semantics, variable substitution (`substArith`, `substProp`), and
   path-addressed subterm rewriting (`rewriteArithAt`, `rewritePropAt`), proving exact
   substitution and equational congruence soundness.
3. **3-Opcode Farkas / Gomory–Chvátal Linear Certificate Replay (`LinearCert`):**
   Formalizes exact linear forms $\sum c_i x_i \le b$, positive-weight conic combination,
   Gomory–Chvátal divisibility tightening, and contradiction detection ($0 \le b < 0$),
   proving that any accepted `LinearCert` entails semantic unsatisfiability of the negated goal.
4. **10-Constructor LCF `ProofTerm` Kernel & Non-Forgery:**
   Formalizes Zed's 10 normative `Proof` constructors (`evalFinite`, `domain`, `rewrite`,
   `chain`, `cases`, `induction`, `use`, `implies`, `reflect`, `assume`), sealed `LawContext`
   and `SealedTheorem`, monotonic grade propagation, and the zero-axiom sealing gate
   (`sealZeroAxiom`). Proves kernel soundness, adversarial tactic non-forgery (no untrusted
   tactic can forge an unsound `Grade.proved` theorem), empty-context consistency, and
   soundness preservation under fresh-ID theorem registration.
5. **`proof { }` Block Elaboration (`#chain`) Soundness:**
   Models Zed's surface `proof { a == b == c }` equational chains elaborating to `#chain`
   steps and proves end-to-end semantic equality preservation.
6. **Inline `S0`-Erased `lemma(P)` Checkpoints & `EdgeFact` Seeding Soundness:**
   Proves observational equivalence between runtime-checked and `S0`-erased execution of
   pure statically-verified `lemma(P)` checkpoints in `#releaseErased` mode, plus semantic
   conservativity of seeding local `EdgeFact` constraints for downstream proofs.
7. **Relational `@refines(spec_fn, by: eps, rel: rel_eps)` Contract Soundness:**
   Formalizes fail-closed contract validation (rejecting self-reference, arity mismatch,
   `@cryptosafe` scope, non-strict `@approx` specs, and invalid tolerances), kernel-backed
   absolute/relative refinement discharge, and triangle-inequality budget composition.
8. **Negative-Control Counterexample & Refutation Suite:**
   Six concrete refutation theorems proving fail-closed rejection of rung-9 `#assume`
   waivers, `#checked` law grade laundering, malformed Farkas certificates, impure
   `lemma(P)` sites, invalid `@refines` annotations (`@cryptosafe`, self-ref, non-strict
   spec), and tainted axiom contexts.
-/

namespace ZedVerify.LcfProofKernelSoundnessBridge

/-! ### 1. Evidence Grade Lattice & Zero-Axiom Trust Boundary -/

/-- Strength of evidence backing a compiler obligation (`assumed < checked < proved < axiom_`). -/
inductive Grade where
  | assumed
  | checked
  | proved
  | axiom_
  deriving DecidableEq, Repr

/-- Total-order rank mirroring `verify/grade.zed` (`0..=3`). -/
def gradeRank : Grade → Nat
  | .assumed => 0
  | .checked => 1
  | .proved  => 2
  | .axiom_  => 3

/-- Lattice order `a ≤ b` on evidence grades. -/
def gradeLe (a b : Grade) : Bool :=
  decide (gradeRank a ≤ gradeRank b)

/-- Returns `true` when grade `a` is at least as strong as `b`. -/
def gradeGe (a b : Grade) : Bool :=
  decide (gradeRank a ≥ gradeRank b)

/-- Returns `true` iff `g` is proof-grade (`proved` or `axiom_`). -/
def gradeIsProofGrade (g : Grade) : Bool :=
  gradeGe g .proved

/-- Returns `true` iff `g` is strictly zero-axiom proved (`Grade.proved`). -/
def gradeIsZeroAxiomProved (g : Grade) : Bool :=
  decide (g = .proved)

/-- Lattice meet (weaker / minimum) of two evidence grades. -/
def gradeMin (a b : Grade) : Grade :=
  if gradeRank a ≤ gradeRank b then a else b

/-- Lattice join (stronger / maximum) of two evidence grades. -/
def gradeMax (a b : Grade) : Grade :=
  if gradeRank a ≥ gradeRank b then a else b

/-- Meet across a list of grades (`Grade.axiom_` on empty list). -/
def gradeMeetAll : List Grade → Grade
  | [] => .axiom_
  | g :: gs => gradeMin g (gradeMeetAll gs)

/-- Join across a list of grades (`Grade.assumed` on empty list). -/
def gradeJoinAll : List Grade → Grade
  | [] => .assumed
  | g :: gs => gradeMax g (gradeJoinAll gs)

theorem gradeRank_injective (a b : Grade) (h : gradeRank a = gradeRank b) : a = b := by
  cases a <;> cases b <;> simp [gradeRank] at h <;> rfl

theorem gradeLe_refl (a : Grade) : gradeLe a a = true := by
  cases a <;> rfl

theorem gradeLe_antisymm (a b : Grade)
    (hab : gradeLe a b = true) (hba : gradeLe b a = true) : a = b := by
  cases a <;> cases b <;> simp [gradeLe, gradeRank] at hab hba <;> rfl

theorem gradeLe_trans (a b c : Grade)
    (hab : gradeLe a b = true) (hbc : gradeLe b c = true) : gradeLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp [gradeLe, gradeRank] at hab hbc ⊢

theorem gradeMin_comm (a b : Grade) : gradeMin a b = gradeMin b a := by
  cases a <;> cases b <;> rfl

theorem gradeMin_assoc (a b c : Grade) :
    gradeMin (gradeMin a b) c = gradeMin a (gradeMin b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem gradeMin_idem (a : Grade) : gradeMin a a = a := by
  cases a <;> rfl

theorem gradeMax_comm (a b : Grade) : gradeMax a b = gradeMax b a := by
  cases a <;> cases b <;> rfl

theorem gradeMax_assoc (a b c : Grade) :
    gradeMax (gradeMax a b) c = gradeMax a (gradeMax b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem gradeMax_idem (a : Grade) : gradeMax a a = a := by
  cases a <;> rfl

theorem grade_absorb_min_max (a b : Grade) : gradeMin a (gradeMax a b) = a := by
  cases a <;> cases b <;> rfl

theorem grade_absorb_max_min (a b : Grade) : gradeMax a (gradeMin a b) = a := by
  cases a <;> cases b <;> rfl

theorem gradeMin_le_left (a b : Grade) : gradeLe (gradeMin a b) a = true := by
  cases a <;> cases b <;> rfl

theorem gradeMin_le_right (a b : Grade) : gradeLe (gradeMin a b) b = true := by
  cases a <;> cases b <;> rfl

theorem gradeMin_eq_axiom_iff (a b : Grade) :
    gradeMin a b = .axiom_ ↔ a = .axiom_ ∧ b = .axiom_ := by
  cases a <;> cases b <;> simp [gradeMin, gradeRank]

theorem gradeMin_eq_proved_of_ne_axiom (a b : Grade)
    (ha : a ≠ .axiom_) (hb : b ≠ .axiom_) (h : gradeMin a b = .proved) :
    a = .proved ∧ b = .proved := by
  cases a <;> cases b <;> simp [gradeMin, gradeRank] at ha hb h ⊢

theorem gradeMeetAll_le_mem (gs : List Grade) (g : Grade) (hmem : g ∈ gs) :
    gradeLe (gradeMeetAll gs) g = true := by
  induction gs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [gradeMeetAll]
    cases hmem with
    | head => exact gradeMin_le_left g (gradeMeetAll ys)
    | tail _ htail =>
      exact gradeLe_trans _ _ _ (gradeMin_le_right y (gradeMeetAll ys)) (ih htail)

theorem gradeMeetAll_proved_implies_all_proof_grade (gs : List Grade)
    (h : gradeMeetAll gs = .proved) :
    ∀ g ∈ gs, gradeIsProofGrade g = true := by
  intro g hmem
  have hle := gradeMeetAll_le_mem gs g hmem
  rw [h] at hle
  cases g <;> simp [gradeLe, gradeRank, gradeIsProofGrade, gradeGe] at hle ⊢

/-- Any `Grade.assumed` dependency pins the meet to `Grade.assumed`. -/
theorem gradeMeetAll_assumed_contagious (gs : List Grade) (hmem : Grade.assumed ∈ gs) :
    gradeMeetAll gs = .assumed := by
  have hle := gradeMeetAll_le_mem gs .assumed hmem
  cases h : gradeMeetAll gs <;> simp [h, gradeLe, gradeRank] at hle ⊢

/-- Any `Grade.checked` dependency prevents the meet from reaching `Grade.proved`. -/
theorem gradeMeetAll_checked_blocks_proved (gs : List Grade) (hmem : Grade.checked ∈ gs) :
    gradeMeetAll gs ≠ .proved := by
  have hle := gradeMeetAll_le_mem gs .checked hmem
  intro heq
  rw [heq] at hle
  simp [gradeLe, gradeRank] at hle

/-! ### 2. Kernel Expression & Proposition IR, Valuations, and Congruence -/

/-- Exact integer arithmetic expressions inside the LCF proof kernel. -/
inductive ArithExpr where
  | const (n : Int)
  | var (x : Nat)
  | add (a b : ArithExpr)
  | sub (a b : ArithExpr)
  | mul (a b : ArithExpr)
  | neg (a : ArithExpr)
  deriving DecidableEq, Repr

/-- Propositional formulas over exact integer arithmetic and boolean atoms. -/
inductive PropExpr where
  | pTrue
  | pFalse
  | atom (id : Nat)
  | eq (a b : ArithExpr)
  | le (a b : ArithExpr)
  | lt (a b : ArithExpr)
  | not (p : PropExpr)
  | and (a b : PropExpr)
  | or (a b : PropExpr)
  | imp (a b : PropExpr)
  deriving DecidableEq, Repr

/-- Semantic valuation environment for integer variables and boolean atoms. -/
structure Env where
  intVal : Nat → Int
  atomVal : Nat → Bool

/-- Update a single integer variable binding in an environment. -/
def envUpdate (e : Env) (x : Nat) (v : Int) : Env :=
  { e with intVal := fun y => if y = x then v else e.intVal y }

/-- Exact denotational evaluation of `ArithExpr`. -/
def evalArith (e : Env) : ArithExpr → Int
  | .const n => n
  | .var x => e.intVal x
  | .add a b => evalArith e a + evalArith e b
  | .sub a b => evalArith e a - evalArith e b
  | .mul a b => evalArith e a * evalArith e b
  | .neg a => -(evalArith e a)

/-- Exact denotational evaluation of `PropExpr`. -/
def evalProp (e : Env) : PropExpr → Bool
  | .pTrue => true
  | .pFalse => false
  | .atom id => e.atomVal id
  | .eq a b => decide (evalArith e a = evalArith e b)
  | .le a b => decide (evalArith e a ≤ evalArith e b)
  | .lt a b => decide (evalArith e a < evalArith e b)
  | .not p => !(evalProp e p)
  | .and a b => evalProp e a && evalProp e b
  | .or a b => evalProp e a || evalProp e b
  | .imp a b => !(evalProp e a) || evalProp e b

/-- Global semantic validity of a proposition across all valuations. -/
def ValidProp (p : PropExpr) : Prop :=
  ∀ e : Env, evalProp e p = true

/-- All hypotheses in `hyps` hold under environment `e`. -/
def HypsHold (e : Env) (hyps : List PropExpr) : Prop :=
  ∀ h ∈ hyps, evalProp e h = true

/-- Semantic entailment `hyps ⊨ goal`. -/
def Entails (hyps : List PropExpr) (goal : PropExpr) : Prop :=
  ∀ e : Env, HypsHold e hyps → evalProp e goal = true

theorem valid_implies_entails (hyps : List PropExpr) (p : PropExpr)
    (hv : ValidProp p) : Entails hyps p :=
  fun e _ => hv e

theorem entails_nil_iff_valid (p : PropExpr) : Entails [] p ↔ ValidProp p := by
  constructor
  · intro h e
    exact h e (fun _ hm => nomatch hm)
  · intro h e _
    exact h e

theorem valid_not_pFalse : ¬ ValidProp .pFalse := by
  intro h
  have hf := h { intVal := fun _ => 0, atomVal := fun _ => false }
  simp [evalProp] at hf

theorem hypsHold_cons {e : Env} {h : PropExpr} {hyps : List PropExpr}
    (hh : evalProp e h = true) (hrest : HypsHold e hyps) :
    HypsHold e (h :: hyps) := by
  intro x hm
  cases hm with
  | head => exact hh
  | tail _ ht => exact hrest x ht

/-- Variable substitution in `ArithExpr`. -/
def substArith (x : Nat) (t : ArithExpr) : ArithExpr → ArithExpr
  | .const n => .const n
  | .var y => if y = x then t else .var y
  | .add a b => .add (substArith x t a) (substArith x t b)
  | .sub a b => .sub (substArith x t a) (substArith x t b)
  | .mul a b => .mul (substArith x t a) (substArith x t b)
  | .neg a => .neg (substArith x t a)

/-- Variable substitution in `PropExpr`. -/
def substProp (x : Nat) (t : ArithExpr) : PropExpr → PropExpr
  | .pTrue => .pTrue
  | .pFalse => .pFalse
  | .atom id => .atom id
  | .eq a b => .eq (substArith x t a) (substArith x t b)
  | .le a b => .le (substArith x t a) (substArith x t b)
  | .lt a b => .lt (substArith x t a) (substArith x t b)
  | .not p => .not (substProp x t p)
  | .and a b => .and (substProp x t a) (substProp x t b)
  | .or a b => .or (substProp x t a) (substProp x t b)
  | .imp a b => .imp (substProp x t a) (substProp x t b)

/-- Exact substitution soundness for `ArithExpr`. -/
theorem evalArith_subst (e : Env) (x : Nat) (t a : ArithExpr) :
    evalArith e (substArith x t a) = evalArith (envUpdate e x (evalArith e t)) a := by
  induction a with
  | const n => rfl
  | var y =>
    simp only [substArith, evalArith, envUpdate]
    split <;> rfl
  | add a b iha ihb => simp [substArith, evalArith, iha, ihb]
  | sub a b iha ihb => simp [substArith, evalArith, iha, ihb]
  | mul a b iha ihb => simp [substArith, evalArith, iha, ihb]
  | neg a iha => simp [substArith, evalArith, iha]

/-- Exact substitution soundness for `PropExpr`. -/
theorem evalProp_subst (e : Env) (x : Nat) (t : ArithExpr) (p : PropExpr) :
    evalProp e (substProp x t p) = evalProp (envUpdate e x (evalArith e t)) p := by
  induction p with
  | pTrue => rfl
  | pFalse => rfl
  | atom id => rfl
  | eq a b => simp [substProp, evalProp, evalArith_subst]
  | le a b => simp [substProp, evalProp, evalArith_subst]
  | lt a b => simp [substProp, evalProp, evalArith_subst]
  | not p ih => simp [substProp, evalProp, ih]
  | and a b iha ihb => simp [substProp, evalProp, iha, ihb]
  | or a b iha ihb => simp [substProp, evalProp, iha, ihb]
  | imp a b iha ihb => simp [substProp, evalProp, iha, ihb]

theorem validProp_subst (x : Nat) (t : ArithExpr) (p : PropExpr)
    (hv : ValidProp p) : ValidProp (substProp x t p) := by
  intro e
  rw [evalProp_subst]
  exact hv (envUpdate e x (evalArith e t))

/-- Path addressing a subterm inside an `ArithExpr` for `#rewrite`. -/
inductive ArithPath where
  | here
  | left (rest : ArithPath)
  | right (rest : ArithPath)
  | negSub (rest : ArithPath)
  deriving DecidableEq, Repr

/-- Path addressing an `ArithExpr` subterm inside a `PropExpr` for `#rewrite`. -/
inductive PropPath where
  | eqL (ap : ArithPath)
  | eqR (ap : ArithPath)
  | leL (ap : ArithPath)
  | leR (ap : ArithPath)
  | ltL (ap : ArithPath)
  | ltR (ap : ArithPath)
  | notSub (pp : PropPath)
  | andL (pp : PropPath)
  | andR (pp : PropPath)
  | orL (pp : PropPath)
  | orR (pp : PropPath)
  | impL (pp : PropPath)
  | impR (pp : PropPath)
  deriving DecidableEq, Repr

/-- Rewrites an exact occurrence of `lhs` into `rhs` at `ArithPath` inside an `ArithExpr`. -/
def rewriteArithAt (lhs rhs : ArithExpr) : ArithPath → ArithExpr → Option ArithExpr
  | .here, e => if e = lhs then some rhs else none
  | .left p, .add a b => (rewriteArithAt lhs rhs p a).map (fun a' => .add a' b)
  | .right p, .add a b => (rewriteArithAt lhs rhs p b).map (fun b' => .add a b')
  | .left p, .sub a b => (rewriteArithAt lhs rhs p a).map (fun a' => .sub a' b)
  | .right p, .sub a b => (rewriteArithAt lhs rhs p b).map (fun b' => .sub a b')
  | .left p, .mul a b => (rewriteArithAt lhs rhs p a).map (fun a' => .mul a' b)
  | .right p, .mul a b => (rewriteArithAt lhs rhs p b).map (fun b' => .mul a b')
  | .negSub p, .neg a => (rewriteArithAt lhs rhs p a).map .neg
  | _, _ => none

/-- Rewrites an exact occurrence of `lhs` into `rhs` at `PropPath` inside a `PropExpr`. -/
def rewritePropAt (lhs rhs : ArithExpr) : PropPath → PropExpr → Option PropExpr
  | .eqL ap, .eq a b => (rewriteArithAt lhs rhs ap a).map (fun a' => .eq a' b)
  | .eqR ap, .eq a b => (rewriteArithAt lhs rhs ap b).map (fun b' => .eq a b')
  | .leL ap, .le a b => (rewriteArithAt lhs rhs ap a).map (fun a' => .le a' b)
  | .leR ap, .le a b => (rewriteArithAt lhs rhs ap b).map (fun b' => .le a b')
  | .ltL ap, .lt a b => (rewriteArithAt lhs rhs ap a).map (fun a' => .lt a' b)
  | .ltR ap, .lt a b => (rewriteArithAt lhs rhs ap b).map (fun b' => .lt a b')
  | .notSub pp, .not p => (rewritePropAt lhs rhs pp p).map .not
  | .andL pp, .and a b => (rewritePropAt lhs rhs pp a).map (fun a' => .and a' b)
  | .andR pp, .and a b => (rewritePropAt lhs rhs pp b).map (fun b' => .and a b')
  | .orL pp, .or a b => (rewritePropAt lhs rhs pp a).map (fun a' => .or a' b)
  | .orR pp, .or a b => (rewritePropAt lhs rhs pp b).map (fun b' => .or a b')
  | .impL pp, .imp a b => (rewritePropAt lhs rhs pp a).map (fun a' => .imp a' b)
  | .impR pp, .imp a b => (rewritePropAt lhs rhs pp b).map (fun b' => .imp a b')
  | _, _ => none

/-- Equational congruence soundness for `rewriteArithAt`. -/
theorem rewriteArithAt_sound (e : Env) (lhs rhs : ArithExpr)
    (heq : evalArith e lhs = evalArith e rhs) (p : ArithPath) (a a' : ArithExpr)
    (hrew : rewriteArithAt lhs rhs p a = some a') :
    evalArith e a = evalArith e a' := by
  induction p generalizing a a' with
  | here =>
    simp only [rewriteArithAt] at hrew
    split at hrew
    · rename_i h
      cases hrew
      subst h
      exact heq
    · cases hrew
  | left rest ih =>
    cases a with
    | add x y =>
      simp only [rewriteArithAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨x', hx', rfl⟩
      simp [evalArith, ih x x' hx']
    | sub x y =>
      simp only [rewriteArithAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨x', hx', rfl⟩
      simp [evalArith, ih x x' hx']
    | mul x y =>
      simp only [rewriteArithAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨x', hx', rfl⟩
      simp [evalArith, ih x x' hx']
    | _ => simp [rewriteArithAt] at hrew
  | right rest ih =>
    cases a with
    | add x y =>
      simp only [rewriteArithAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨y', hy', rfl⟩
      simp [evalArith, ih y y' hy']
    | sub x y =>
      simp only [rewriteArithAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨y', hy', rfl⟩
      simp [evalArith, ih y y' hy']
    | mul x y =>
      simp only [rewriteArithAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨y', hy', rfl⟩
      simp [evalArith, ih y y' hy']
    | _ => simp [rewriteArithAt] at hrew
  | negSub rest ih =>
    cases a with
    | neg x =>
      simp only [rewriteArithAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨x', hx', rfl⟩
      simp [evalArith, ih x x' hx']
    | _ => simp [rewriteArithAt] at hrew

/-- Equational congruence soundness for `rewritePropAt`. -/
theorem rewritePropAt_sound (e : Env) (lhs rhs : ArithExpr)
    (heq : evalArith e lhs = evalArith e rhs) (p : PropPath) (f f' : PropExpr)
    (hrew : rewritePropAt lhs rhs p f = some f') :
    evalProp e f = evalProp e f' := by
  induction p generalizing f f' with
  | eqL ap =>
    cases f with
    | eq a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨a', ha', rfl⟩
      simp [evalProp, rewriteArithAt_sound e lhs rhs heq ap a a' ha']
    | _ => simp [rewritePropAt] at hrew
  | eqR ap =>
    cases f with
    | eq a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨b', hb', rfl⟩
      simp [evalProp, rewriteArithAt_sound e lhs rhs heq ap b b' hb']
    | _ => simp [rewritePropAt] at hrew
  | leL ap =>
    cases f with
    | le a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨a', ha', rfl⟩
      simp [evalProp, rewriteArithAt_sound e lhs rhs heq ap a a' ha']
    | _ => simp [rewritePropAt] at hrew
  | leR ap =>
    cases f with
    | le a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨b', hb', rfl⟩
      simp [evalProp, rewriteArithAt_sound e lhs rhs heq ap b b' hb']
    | _ => simp [rewritePropAt] at hrew
  | ltL ap =>
    cases f with
    | lt a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨a', ha', rfl⟩
      simp [evalProp, rewriteArithAt_sound e lhs rhs heq ap a a' ha']
    | _ => simp [rewritePropAt] at hrew
  | ltR ap =>
    cases f with
    | lt a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨b', hb', rfl⟩
      simp [evalProp, rewriteArithAt_sound e lhs rhs heq ap b b' hb']
    | _ => simp [rewritePropAt] at hrew
  | notSub pp ih =>
    cases f with
    | not g =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨g', hg', rfl⟩
      simp [evalProp, ih g g' hg']
    | _ => simp [rewritePropAt] at hrew
  | andL pp ih =>
    cases f with
    | and a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨a', ha', rfl⟩
      simp [evalProp, ih a a' ha']
    | _ => simp [rewritePropAt] at hrew
  | andR pp ih =>
    cases f with
    | and a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨b', hb', rfl⟩
      simp [evalProp, ih b b' hb']
    | _ => simp [rewritePropAt] at hrew
  | orL pp ih =>
    cases f with
    | or a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨a', ha', rfl⟩
      simp [evalProp, ih a a' ha']
    | _ => simp [rewritePropAt] at hrew
  | orR pp ih =>
    cases f with
    | or a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨b', hb', rfl⟩
      simp [evalProp, ih b b' hb']
    | _ => simp [rewritePropAt] at hrew
  | impL pp ih =>
    cases f with
    | imp a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨a', ha', rfl⟩
      simp [evalProp, ih a a' ha']
    | _ => simp [rewritePropAt] at hrew
  | impR pp ih =>
    cases f with
    | imp a b =>
      simp only [rewritePropAt, Option.map_eq_some_iff] at hrew
      rcases hrew with ⟨b', hb', rfl⟩
      simp [evalProp, ih b b' hb']
    | _ => simp [rewritePropAt] at hrew

/-! ### 3. 3-Opcode Farkas / Gomory–Chvátal Linear Certificate Replay -/

/-- Affine linear inequality `∑ c_i * x_i ≤ rhs` in sparse coefficient form. -/
structure LinearRow where
  coeffs : List (Nat × Int)
  rhs : Int
  deriving DecidableEq, Repr

/-- Evaluate the linear combination `∑ c_i * e.intVal(x_i)`. -/
def evalLinearCoeffs (e : Env) : List (Nat × Int) → Int
  | [] => 0
  | (x, c) :: rest => c * e.intVal x + evalLinearCoeffs e rest

/-- Semantic satisfaction of a `LinearRow`: `∑ c_i * x_i ≤ rhs`. -/
def LinearRowHolds (e : Env) (row : LinearRow) : Prop :=
  evalLinearCoeffs e row.coeffs ≤ row.rhs

/-- Lookup net coefficient of variable `x` in a sparse row. -/
def coeffOf (cs : List (Nat × Int)) (x : Nat) : Int :=
  match cs with
  | [] => 0
  | (y, c) :: rest => (if y = x then c else 0) + coeffOf rest x

/-- Scale all coefficients by an integer weight `w`. -/
def scaleCoeffs (w : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (x, c) :: rest => (x, w * c) :: scaleCoeffs w rest

theorem evalLinearCoeffs_scale (e : Env) (w : Int) (cs : List (Nat × Int)) :
    evalLinearCoeffs e (scaleCoeffs w cs) = w * evalLinearCoeffs e cs := by
  induction cs with
  | nil => simp [scaleCoeffs, evalLinearCoeffs]
  | cons p rest ih =>
    cases p with
    | mk x c =>
      simp only [scaleCoeffs, evalLinearCoeffs, ih]
      have h1 : w * c * e.intVal x = w * (c * e.intVal x) := Int.mul_assoc w c (e.intVal x)
      rw [h1, ← Int.mul_add]

theorem evalLinearCoeffs_append (e : Env) (c1 c2 : List (Nat × Int)) :
    evalLinearCoeffs e (c1 ++ c2) = evalLinearCoeffs e c1 + evalLinearCoeffs e c2 := by
  induction c1 with
  | nil => simp [evalLinearCoeffs]
  | cons p rest ih =>
    cases p with
    | mk x c =>
      simp only [List.cons_append, evalLinearCoeffs, ih]
      omega

/-- Positive conic combination of two linear rows (`w1 * r1 + w2 * r2`). -/
def combineRows (w1 : Nat) (r1 : LinearRow) (w2 : Nat) (r2 : LinearRow) : LinearRow :=
  { coeffs := scaleCoeffs (Int.ofNat w1) r1.coeffs ++ scaleCoeffs (Int.ofNat w2) r2.coeffs
    rhs := Int.ofNat w1 * r1.rhs + Int.ofNat w2 * r2.rhs }

/-- Conic combination preserves `LinearRowHolds` for any non-negative weights. -/
theorem combineRows_sound (e : Env) (w1 w2 : Nat) (r1 r2 : LinearRow)
    (h1 : LinearRowHolds e r1) (h2 : LinearRowHolds e r2) :
    LinearRowHolds e (combineRows w1 r1 w2 r2) := by
  unfold LinearRowHolds combineRows
  simp only [evalLinearCoeffs_append, evalLinearCoeffs_scale]
  have hw1 : (0 : Int) ≤ Int.ofNat w1 := Int.natCast_nonneg w1
  have hw2 : (0 : Int) ≤ Int.ofNat w2 := Int.natCast_nonneg w2
  have hm1 : Int.ofNat w1 * evalLinearCoeffs e r1.coeffs ≤ Int.ofNat w1 * r1.rhs :=
    Int.mul_le_mul_of_nonneg_left h1 hw1
  have hm2 : Int.ofNat w2 * evalLinearCoeffs e r2.coeffs ≤ Int.ofNat w2 * r2.rhs :=
    Int.mul_le_mul_of_nonneg_left h2 hw2
  omega

/-- Check whether every variable in `cs` has net coefficient `0`. -/
def allCancelled (cs : List (Nat × Int)) : Bool :=
  cs.all (fun p => decide (coeffOf cs p.1 = 0))

/-- Evaluate all terms in `cs` except those belonging to variable `x`. -/
def evalExcept (e : Env) (x : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (y, c) :: rest => (if y = x then 0 else c * e.intVal y) + evalExcept e x rest

theorem evalLinearCoeffs_split (e : Env) (x : Nat) (cs : List (Nat × Int)) :
    evalLinearCoeffs e cs = coeffOf cs x * e.intVal x + evalExcept e x cs := by
  induction cs with
  | nil => simp [evalLinearCoeffs, coeffOf, evalExcept]
  | cons p rest ih =>
    cases p with
    | mk y c =>
      simp only [evalLinearCoeffs, coeffOf, evalExcept, ih]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have hdist : (c + coeffOf rest y) * e.intVal y =
            c * e.intVal y + coeffOf rest y * e.intVal y :=
          Int.add_mul c (coeffOf rest y) (e.intVal y)
        omega
      · simp only [hyx, ↓reduceIte, Int.zero_add]
        omega

/-- Remove all occurrences of variable `x` from `cs`. -/
def filterVar (x : Nat) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (y, c) :: rest => if y = x then filterVar x rest else (y, c) :: filterVar x rest

theorem evalExcept_eq_evalFilter (e : Env) (x : Nat) (cs : List (Nat × Int)) :
    evalExcept e x cs = evalLinearCoeffs e (filterVar x cs) := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk y c =>
      simp only [evalExcept, filterVar]
      by_cases hyx : y = x
      · subst hyx; simp [ih]
      · simp [hyx, evalLinearCoeffs, ih]

theorem coeffOf_filterVar_ne (x y : Nat) (h : y ≠ x) (cs : List (Nat × Int)) :
    coeffOf (filterVar x cs) y = coeffOf cs y := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk z c =>
      simp only [filterVar, coeffOf]
      by_cases hzx : z = x
      · subst hzx
        have hzy : z ≠ y := Ne.symm h
        simp [hzy, ih]
      · simp [hzx, coeffOf, ih]

theorem filterVar_length_lt (x : Nat) (c : Int) (rest : List (Nat × Int)) :
    (filterVar x ((x, c) :: rest)).length < ((x, c) :: rest).length := by
  have hle : ∀ l : List (Nat × Int), (filterVar x l).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp [filterVar]
    | cons p r ih =>
      cases p with
      | mk y d =>
        simp only [filterVar]
        split
        · simp; omega
        · simp; omega
  simp only [filterVar, ↓reduceIte, List.length_cons]
  have := hle rest
  omega

theorem mem_filterVar_implies (x : Nat) (p : Nat × Int) (cs : List (Nat × Int))
    (hm : p ∈ filterVar x cs) : p ∈ cs ∧ p.1 ≠ x := by
  induction cs with
  | nil => simp [filterVar] at hm
  | cons q rest ih =>
    cases q with
    | mk y c =>
      simp only [filterVar] at hm
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte] at hm
        rcases ih hm with ⟨h1, h2⟩
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · simp only [hyx, ↓reduceIte, List.mem_cons] at hm
        cases hm with
        | inl heq =>
          subst heq
          exact ⟨List.mem_cons_self, hyx⟩
        | inr htail =>
          rcases ih htail with ⟨h1, h2⟩
          exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- If every variable in `cs` has net coefficient `0`, then `evalLinearCoeffs e cs = 0`. -/
theorem evalLinearCoeffs_eq_zero_of_allCancelled (e : Env) (cs : List (Nat × Int))
    (h : allCancelled cs = true) : evalLinearCoeffs e cs = 0 := by
  suffices H : ∀ n : Nat, ∀ l : List (Nat × Int), l.length ≤ n → allCancelled l = true →
      evalLinearCoeffs e l = 0 from H cs.length cs (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro l hlen _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen hall
    cases l with
    | nil => rfl
    | cons p rest =>
      cases p with
      | mk x c =>
        have hzero_x : coeffOf ((x, c) :: rest) x = 0 := by
          simp only [allCancelled, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
          exact hall.1
        rw [evalLinearCoeffs_split e x ((x, c) :: rest), hzero_x]
        simp only [Int.zero_mul, Int.zero_add, evalExcept_eq_evalFilter]
        have hlt := filterVar_length_lt x c rest
        have hlen' : (filterVar x ((x, c) :: rest)).length ≤ k := by omega
        have hall' : allCancelled (filterVar x ((x, c) :: rest)) = true := by
          simp only [allCancelled, List.all_eq_true, decide_eq_true_eq] at hall ⊢
          intro q hqm
          rcases mem_filterVar_implies x q ((x, c) :: rest) hqm with ⟨horig, hne⟩
          rw [coeffOf_filterVar_ne x q.1 hne]
          exact hall q horig
        exact ih (filterVar x ((x, c) :: rest)) hlen' hall'

/-- Gomory–Chvátal divisibility check: `d > 0` divides every coefficient in `cs` (Euclidean `emod`). -/
def allDivisible (d : Nat) (cs : List (Nat × Int)) : Bool :=
  decide (d > 0) && cs.all (fun p => decide (Int.emod p.2 (Int.ofNat d) = 0))

/-- Divide all coefficients by `d` and floor-divide `rhs` by `d` (for `d > 0`, `Int.ediv` is floor division). -/
def gcTightenRow (d : Nat) (row : LinearRow) : LinearRow :=
  { coeffs := row.coeffs.map (fun p => (p.1, Int.ediv p.2 (Int.ofNat d)))
    rhs := Int.ediv row.rhs (Int.ofNat d) }

theorem evalLinearCoeffs_gcTighten (e : Env) (d : Nat) (cs : List (Nat × Int))
    (hdiv : cs.all (fun p => decide (Int.emod p.2 (Int.ofNat d) = 0)) = true) :
    Int.ofNat d * evalLinearCoeffs e (cs.map (fun p => (p.1, Int.ediv p.2 (Int.ofNat d)))) =
      evalLinearCoeffs e cs := by
  induction cs with
  | nil => simp [evalLinearCoeffs]
  | cons p rest ih =>
    cases p with
    | mk x c =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdiv
      simp only [List.map_cons, evalLinearCoeffs]
      rw [Int.mul_add, ih hdiv.2]
      have hmul : Int.ofNat d * Int.ediv c (Int.ofNat d) = c := by
        have hrem : Int.ofNat d * Int.ediv c (Int.ofNat d) + Int.emod c (Int.ofNat d) = c :=
          Int.mul_ediv_add_emod c (Int.ofNat d)
        have hz : Int.emod c (Int.ofNat d) = 0 := hdiv.1
        omega
      have hassoc : Int.ofNat d * (Int.ediv c (Int.ofNat d) * e.intVal x) =
          (Int.ofNat d * Int.ediv c (Int.ofNat d)) * e.intVal x := by
        rw [Int.mul_assoc]
      rw [hassoc, hmul]

/-- Gomory–Chvátal divide-and-floor tightening preserves `LinearRowHolds`. -/
theorem gcTightenRow_sound (e : Env) (d : Nat) (row : LinearRow)
    (hdiv : allDivisible d row.coeffs = true) (hhold : LinearRowHolds e row) :
    LinearRowHolds e (gcTightenRow d row) := by
  simp only [allDivisible, Bool.and_eq_true, decide_eq_true_eq] at hdiv
  unfold LinearRowHolds gcTightenRow
  simp only []
  have heq := evalLinearCoeffs_gcTighten e d row.coeffs hdiv.2
  have hle : evalLinearCoeffs e (row.coeffs.map (fun p => (p.1, Int.ediv p.2 (Int.ofNat d)))) *
      Int.ofNat d ≤ row.rhs := by
    rw [Int.mul_comm, heq]; exact hhold
  have hd_pos : (0 : Int) < Int.ofNat d := Int.ofNat_lt.mpr hdiv.1
  exact Int.le_ediv_of_mul_le hd_pos hle

/-- 3-opcode Farkas / Gomory–Chvátal linear contradiction witness (`Premise`, `NegatedGoal`, `Combine`, `GcTighten`). -/
inductive LinearOp where
  | premise (idx : Nat)
  | negatedGoal
  | combine (w1 : Nat) (ref1 : Nat) (w2 : Nat) (ref2 : Nat)
  | gcTighten (divisor : Nat) (ref : Nat)
  deriving DecidableEq, Repr

/-- Convert an inequality `a ≤ b` into a `LinearRow` when `a, b` are supported affine forms. -/
def leToLinearRow : ArithExpr → ArithExpr → Option LinearRow
  | .const c, .const d => some { coeffs := [], rhs := d - c }
  | .var x, .const d => some { coeffs := [(x, 1)], rhs := d }
  | .const c, .var x => some { coeffs := [(x, -1)], rhs := -c }
  | .var x, .var y => some { coeffs := [(x, 1), (y, -1)], rhs := 0 }
  | .add (.var x) (.const c), .const d => some { coeffs := [(x, 1)], rhs := d - c }
  | .mul (.const k) (.var x), .const d => some { coeffs := [(x, k)], rhs := d }
  | _, _ => none

/-- Extract a `LinearRow` from a `PropExpr` inequality `a ≤ b` or `a < b`. -/
def propToLinearRow : PropExpr → Option LinearRow
  | .le a b => leToLinearRow a b
  | .lt a b => (leToLinearRow a b).map (fun r => { r with rhs := r.rhs - 1 })
  | _ => none

/-- Negate a linear inequality proposition into a `LinearRow` (`¬(a ≤ b) ↔ b < a`). -/
def negatedGoalToLinearRow : PropExpr → Option LinearRow
  | .le a b => propToLinearRow (.lt b a)
  | .lt a b => propToLinearRow (.le b a)
  | _ => none

theorem leToLinearRow_exact (e : Env) (a b : ArithExpr) (row : LinearRow)
    (hconv : leToLinearRow a b = some row) :
    evalLinearCoeffs e row.coeffs - row.rhs = evalArith e a - evalArith e b := by
  cases a with
  | const c =>
    cases b with
    | const d =>
      simp only [leToLinearRow, Option.some.injEq] at hconv
      subst hconv; simp [evalLinearCoeffs, evalArith]; omega
    | var x =>
      simp only [leToLinearRow, Option.some.injEq] at hconv
      subst hconv; simp [evalLinearCoeffs, evalArith]; omega
    | _ => simp [leToLinearRow] at hconv
  | var x =>
    cases b with
    | const d =>
      simp only [leToLinearRow, Option.some.injEq] at hconv
      subst hconv; simp [evalLinearCoeffs, evalArith]
    | var y =>
      simp only [leToLinearRow, Option.some.injEq] at hconv
      subst hconv; simp [evalLinearCoeffs, evalArith]; omega
    | _ => simp [leToLinearRow] at hconv
  | add u v =>
    cases u <;> cases v <;> cases b <;> simp [leToLinearRow] at hconv
    subst hconv; simp [evalLinearCoeffs, evalArith]; omega
  | mul u v =>
    cases u <;> cases v <;> cases b <;> simp [leToLinearRow] at hconv
    subst hconv; simp [evalLinearCoeffs, evalArith]
  | sub _ _ => simp [leToLinearRow] at hconv
  | neg _ => simp [leToLinearRow] at hconv

theorem propToLinearRow_sound (e : Env) (p : PropExpr) (row : LinearRow)
    (hconv : propToLinearRow p = some row) (hp : evalProp e p = true) :
    LinearRowHolds e row := by
  cases p with
  | le a b =>
    simp only [propToLinearRow] at hconv
    simp only [evalProp, decide_eq_true_eq] at hp
    have hex := leToLinearRow_exact e a b row hconv
    unfold LinearRowHolds
    omega
  | lt a b =>
    simp only [propToLinearRow, Option.map_eq_some_iff] at hconv
    rcases hconv with ⟨r0, hr0, rfl⟩
    simp only [evalProp, decide_eq_true_eq] at hp
    have hex := leToLinearRow_exact e a b r0 hr0
    unfold LinearRowHolds
    simp only []
    omega
  | _ => simp [propToLinearRow] at hconv

theorem negatedGoalToLinearRow_sound (e : Env) (g : PropExpr) (row : LinearRow)
    (hconv : negatedGoalToLinearRow g = some row) (hng : evalProp e g = false) :
    LinearRowHolds e row := by
  cases g with
  | le a b =>
    simp only [negatedGoalToLinearRow] at hconv
    simp only [evalProp, decide_eq_false_iff_not] at hng
    have hlt : evalProp e (.lt b a) = true := by
      simp only [evalProp, decide_eq_true_eq]; omega
    exact propToLinearRow_sound e (.lt b a) row hconv hlt
  | lt a b =>
    simp only [negatedGoalToLinearRow] at hconv
    simp only [evalProp, decide_eq_false_iff_not] at hng
    have hle : evalProp e (.le b a) = true := by
      simp only [evalProp, decide_eq_true_eq]; omega
    exact propToLinearRow_sound e (.le b a) row hconv hle
  | _ => simp [negatedGoalToLinearRow] at hconv

/-- Execute one step of a `LinearCert` against premises and negated goal. -/
def stepLinearOp (hyps : List PropExpr) (goal : PropExpr) (derived : List LinearRow) :
    LinearOp → Option LinearRow
  | .premise idx =>
    match hyps[idx]? with
    | some p => propToLinearRow p
    | none => none
  | .negatedGoal => negatedGoalToLinearRow goal
  | .combine w1 r1 w2 r2 =>
    if w1 = 0 || w2 = 0 then none
    else
      match derived[r1]?, derived[r2]? with
      | some row1, some row2 => some (combineRows w1 row1 w2 row2)
      | _, _ => none
  | .gcTighten d r =>
    match derived[r]? with
    | some row => if allDivisible d row.coeffs then some (gcTightenRow d row) else none
    | none => none

/-- Replay a full `LinearOp` list, accumulating derived rows. -/
def replayLinearCertAux (hyps : List PropExpr) (goal : PropExpr)
    (ops : List LinearOp) (derived : List LinearRow) : Option (List LinearRow) :=
  match ops with
  | [] => some derived
  | op :: rest =>
    match stepLinearOp hyps goal derived op with
    | some row => replayLinearCertAux hyps goal rest (derived ++ [row])
    | none => none

/-- Check that a linear certificate derives `0 ≤ rhs < 0` (contradiction). -/
def checkLinearCert (hyps : List PropExpr) (goal : PropExpr) (ops : List LinearOp) : Bool :=
  match replayLinearCertAux hyps goal ops [] with
  | some rows =>
    match rows.getLast? with
    | some lastRow => allCancelled lastRow.coeffs && decide (lastRow.rhs < 0)
    | none => false
  | none => false

theorem stepLinearOp_sound (e : Env) (hyps : List PropExpr) (goal : PropExpr)
    (derived : List LinearRow) (op : LinearOp) (row : LinearRow)
    (hhyps : HypsHold e hyps) (hng : evalProp e goal = false)
    (hder : ∀ r ∈ derived, LinearRowHolds e r)
    (hstep : stepLinearOp hyps goal derived op = some row) :
    LinearRowHolds e row := by
  cases op with
  | premise idx =>
    simp only [stepLinearOp] at hstep
    cases hget : hyps[idx]? with
    | none => simp [hget] at hstep
    | some p =>
      simp [hget] at hstep
      have hmem : p ∈ hyps := List.mem_of_getElem? hget
      exact propToLinearRow_sound e p row hstep (hhyps p hmem)
  | negatedGoal =>
    simp only [stepLinearOp] at hstep
    exact negatedGoalToLinearRow_sound e goal row hstep hng
  | combine w1 r1 w2 r2 =>
    simp only [stepLinearOp] at hstep
    split at hstep
    · cases hstep
    · cases h1 : derived[r1]? with
      | none => simp [h1] at hstep
      | some row1 =>
        cases h2 : derived[r2]? with
        | none => simp [h1, h2] at hstep
        | some row2 =>
          simp [h1, h2] at hstep
          subst hstep
          exact combineRows_sound e w1 w2 row1 row2
            (hder row1 (List.mem_of_getElem? h1))
            (hder row2 (List.mem_of_getElem? h2))
  | gcTighten d r =>
    simp only [stepLinearOp] at hstep
    cases h1 : derived[r]? with
    | none => simp [h1] at hstep
    | some row1 =>
      simp only [h1] at hstep
      split at hstep
      · rename_i hdiv
        cases hstep
        exact gcTightenRow_sound e d row1 hdiv (hder row1 (List.mem_of_getElem? h1))
      · cases hstep

theorem replayLinearCertAux_sound (e : Env) (hyps : List PropExpr) (goal : PropExpr)
    (ops : List LinearOp) (derived finalRows : List LinearRow)
    (hhyps : HypsHold e hyps) (hng : evalProp e goal = false)
    (hder : ∀ r ∈ derived, LinearRowHolds e r)
    (hrep : replayLinearCertAux hyps goal ops derived = some finalRows) :
    ∀ r ∈ finalRows, LinearRowHolds e r := by
  induction ops generalizing derived with
  | nil =>
    simp only [replayLinearCertAux] at hrep
    cases hrep
    exact hder
  | cons op rest ih =>
    simp only [replayLinearCertAux] at hrep
    cases hstep : stepLinearOp hyps goal derived op with
    | none => simp [hstep] at hrep
    | some row =>
      simp only [hstep] at hrep
      have hrow := stepLinearOp_sound e hyps goal derived op row hhyps hng hder hstep
      apply ih (derived ++ [row])
      · intro r hm
        simp only [List.mem_append, List.mem_singleton] at hm
        cases hm with
        | inl h1 => exact hder r h1
        | inr h2 => subst h2; exact hrow
      · exact hrep

/-- Farkas / Gomory–Chvátal linear replay soundness: an accepted certificate proves `hyps ⊨ goal`. -/
theorem checkLinearCert_sound (hyps : List PropExpr) (goal : PropExpr) (ops : List LinearOp)
    (hchk : checkLinearCert hyps goal ops = true) :
    Entails hyps goal := by
  intro e hhyps
  cases hgoal : evalProp e goal with
  | true => rfl
  | false =>
    unfold checkLinearCert at hchk
    cases hrep : replayLinearCertAux hyps goal ops [] with
    | none => simp [hrep] at hchk
    | some rows =>
      simp only [hrep] at hchk
      cases hlast : rows.getLast? with
      | none => simp [hlast] at hchk
      | some lastRow =>
        simp only [hlast, Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hall := replayLinearCertAux_sound e hyps goal ops [] rows hhyps hgoal
          (fun _ hm => nomatch hm) hrep
        have hmem : lastRow ∈ rows := List.mem_of_getLast? hlast
        have hhold : LinearRowHolds e lastRow := hall lastRow hmem
        unfold LinearRowHolds at hhold
        have hzero := evalLinearCoeffs_eq_zero_of_allCancelled e lastRow.coeffs hchk.1
        rw [hzero] at hhold
        omega

/-! ### 4. Sealed `LawContext`, 10-Constructor LCF `ProofTerm` Kernel & Non-Forgery -/

/-- A registered law in the kernel's `LawContext`. -/
structure RegisteredLaw where
  lawId : Nat
  prop : PropExpr
  grade : Grade
  isExplicitAxiom : Bool
  deriving DecidableEq, Repr

/-- A bound reflection decision procedure attached to a registered soundness law. -/
structure ReflectEntry where
  procId : Nat
  soundLawId : Nat
  decideProp : PropExpr → Bool

/-- Sealed LCF law context (`zed/selfhost/verify/proof_kernel/context.zed`). -/
structure LawContext where
  laws : List RegisteredLaw
  reflects : List ReflectEntry

/-- Empty sealed `LawContext` with zero hidden axioms. -/
def LawContext.empty : LawContext :=
  { laws := [], reflects := [] }

/-- Lookup a registered law by `lawId`. -/
def LawContext.getLaw (ctx : LawContext) (id : Nat) : Option RegisteredLaw :=
  ctx.laws.find? (fun l => decide (l.lawId = id))

/-- Lookup a bound reflection procedure by `procId`. -/
def LawContext.getReflect (ctx : LawContext) (pid : Nat) : Option ReflectEntry :=
  ctx.reflects.find? (fun r => decide (r.procId = pid))

/-- Zero-axiom invariant: every registered law in `ctx` is `Grade.proved` with no explicit axioms or waivers. -/
def ZeroAxiomCtx (ctx : LawContext) : Prop :=
  ∀ l ∈ ctx.laws, l.grade = .proved ∧ l.isExplicitAxiom = false

/-- Semantic soundness invariant for a `LawContext`:
    every `Grade.proved` law is semantically valid, and every reflection procedure
    bound to a `Grade.proved` soundness law is sound. -/
def SoundLawCtx (ctx : LawContext) : Prop :=
  (∀ l ∈ ctx.laws, l.grade = .proved → ValidProp l.prop) ∧
  (∀ r ∈ ctx.reflects,
    (∃ l ∈ ctx.laws, l.lawId = r.soundLawId ∧ l.grade = .proved) →
    ∀ p, r.decideProp p = true → ValidProp p)

theorem empty_ctx_zero_axiom : ZeroAxiomCtx LawContext.empty :=
  fun _ hm => nomatch hm

theorem empty_ctx_sound : SoundLawCtx LawContext.empty := by
  refine ⟨?_, ?_⟩
  · intro _ hm; exact nomatch hm
  · intro _ hm; exact nomatch hm

/-- The 10 normative LCF `Proof` constructors mirroring `zed/selfhost/verify/proof_kernel/term.zed`. -/
inductive ProofTerm where
  | evalFinite
  | domain (ops : List LinearOp)
  | rewrite (lawId : Nat) (path : PropPath) (lhs rhs : ArithExpr) (subGoal : PropExpr) (subProof : ProofTerm)
  | chain (mid : PropExpr) (p1 : ProofTerm) (p2 : ProofTerm)
  | cases (disc : PropExpr) (pTrue : ProofTerm) (pFalse : ProofTerm)
  | induction (var : Nat) (body : PropExpr) (baseProof : ProofTerm) (stepProof : ProofTerm)
  | use (lawId : Nat) (instVar : Nat) (instTerm : ArithExpr)
  | implies (hyp : PropExpr) (body : ProofTerm)
  | reflect (procId : Nat)
  | assume (why : String)

/-- Structural syntactic evaluator for closed ground arithmetic expressions. -/
def evalClosedArith : ArithExpr → Option Int
  | .const n => some n
  | .var _ => none
  | .add a b => do return (← evalClosedArith a) + (← evalClosedArith b)
  | .sub a b => do return (← evalClosedArith a) - (← evalClosedArith b)
  | .mul a b => do return (← evalClosedArith a) * (← evalClosedArith b)
  | .neg a => do return -(← evalClosedArith a)

/-- Structural closed evaluator for ground/reflexive `PropExpr` (independent of any environment). -/
def evalClosedProp : PropExpr → Option Bool
  | .pTrue => some true
  | .pFalse => some false
  | .atom _ => none
  | .eq a b =>
    if a = b then some true
    else do return decide ((← evalClosedArith a) = (← evalClosedArith b))
  | .le a b =>
    if a = b then some true
    else do return decide ((← evalClosedArith a) ≤ (← evalClosedArith b))
  | .lt a b => do return decide ((← evalClosedArith a) < (← evalClosedArith b))
  | .not p => do return !(← evalClosedProp p)
  | .and a b => do return (← evalClosedProp a) && (← evalClosedProp b)
  | .or a b => do return (← evalClosedProp a) || (← evalClosedProp b)
  | .imp a b =>
    if a = b then some true
    else do return !(← evalClosedProp a) || (← evalClosedProp b)

theorem evalClosedArith_sound (e : Env) (a : ArithExpr) (n : Int)
    (h : evalClosedArith a = some n) : evalArith e a = n := by
  induction a generalizing n with
  | const k =>
    simp only [evalClosedArith] at h; cases h; rfl
  | var _ => simp [evalClosedArith] at h
  | add x y ihx ihy =>
    simp only [evalClosedArith, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨vx, hvx, vy, hvy, hret⟩
    cases hret
    simp [evalArith, ihx vx hvx, ihy vy hvy]
  | sub x y ihx ihy =>
    simp only [evalClosedArith, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨vx, hvx, vy, hvy, hret⟩
    cases hret
    simp [evalArith, ihx vx hvx, ihy vy hvy]
  | mul x y ihx ihy =>
    simp only [evalClosedArith, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨vx, hvx, vy, hvy, hret⟩
    cases hret
    simp [evalArith, ihx vx hvx, ihy vy hvy]
  | neg x ihx =>
    simp only [evalClosedArith, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨vx, hvx, hret⟩
    cases hret
    simp [evalArith, ihx vx hvx]

theorem evalClosedProp_sound (e : Env) (p : PropExpr) (b : Bool)
    (h : evalClosedProp p = some b) : evalProp e p = b := by
  induction p generalizing b with
  | pTrue => simp [evalClosedProp] at h; subst h; rfl
  | pFalse => simp [evalClosedProp] at h; subst h; rfl
  | atom _ => simp [evalClosedProp] at h
  | eq x y =>
    simp only [evalClosedProp] at h
    split at h
    · rename_i hxy; cases h; subst hxy; simp [evalProp]
    · simp only [bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨vx, hvx, vy, hvy, hret⟩
      cases hret
      simp [evalProp, evalClosedArith_sound e x vx hvx, evalClosedArith_sound e y vy hvy]
  | le x y =>
    simp only [evalClosedProp] at h
    split at h
    · rename_i hxy; cases h; subst hxy; simp [evalProp]
    · simp only [bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨vx, hvx, vy, hvy, hret⟩
      cases hret
      simp [evalProp, evalClosedArith_sound e x vx hvx, evalClosedArith_sound e y vy hvy]
  | lt x y =>
    simp only [evalClosedProp, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨vx, hvx, vy, hvy, hret⟩
    cases hret
    simp [evalProp, evalClosedArith_sound e x vx hvx, evalClosedArith_sound e y vy hvy]
  | not p ih =>
    simp only [evalClosedProp, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨vp, hvp, hret⟩
    cases hret
    simp [evalProp, ih vp hvp]
  | and x y ihx ihy =>
    simp only [evalClosedProp, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨vx, hvx, vy, hvy, hret⟩
    cases hret
    simp [evalProp, ihx vx hvx, ihy vy hvy]
  | or x y ihx ihy =>
    simp only [evalClosedProp, bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨vx, hvx, vy, hvy, hret⟩
    cases hret
    simp [evalProp, ihx vx hvx, ihy vy hvy]
  | imp x y ihx ihy =>
    simp only [evalClosedProp] at h
    split at h
    · rename_i hxy; cases h; subst hxy; simp [evalProp]
    · simp only [bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨vx, hvx, vy, hvy, hret⟩
      cases hret
      simp [evalProp, ihx vx hvx, ihy vy hvy]

/-- Check if `goal` is already present in `hyps`. -/
def inHyps (hyps : List PropExpr) (goal : PropExpr) : Bool :=
  hyps.any (fun h => decide (h = goal))

theorem inHyps_sound (hyps : List PropExpr) (goal : PropExpr)
    (h : inHyps hyps goal = true) : Entails hyps goal := by
  intro e hhyps
  simp only [inHyps, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨x, hmem, rfl⟩
  exact hhyps x hmem

/-- Cap a non-axiom grade at `Grade.proved`. -/
def capGrade (g : Grade) : Grade :=
  gradeMin g .proved

theorem capGrade_ne_axiom (g : Grade) : capGrade g ≠ .axiom_ := by
  cases g <;> decide

/-- The sealed 10-constructor LCF proof kernel checker (`verifyProof`). -/
def verifyProof (ctx : LawContext) (hyps : List PropExpr) (goal : PropExpr) :
    ProofTerm → Option Grade
  | .evalFinite =>
    if inHyps hyps goal || (evalClosedProp goal == some true) then some .proved else none
  | .domain ops =>
    if checkLinearCert hyps goal ops then some .proved else none
  | .rewrite lawId path lhs rhs subGoal subProof =>
    match ctx.getLaw lawId with
    | some law =>
      if law.prop = .eq lhs rhs then
        if rewritePropAt lhs rhs path goal = some subGoal then
          match verifyProof ctx hyps subGoal subProof with
          | some gSub =>
            let gLaw := if law.isExplicitAxiom then Grade.axiom_ else capGrade law.grade
            some (gradeMin gLaw gSub)
          | none => none
        else none
      else none
    | none => none
  | .chain mid p1 p2 =>
    match goal with
    | .eq a c =>
      match mid with
      | .eq a' b =>
        if a' = a then
          match verifyProof ctx hyps (.eq a b) p1, verifyProof ctx hyps (.eq b c) p2 with
          | some g1, some g2 => some (gradeMin g1 g2)
          | _, _ => none
        else none
      | _ => none
    | _ =>
      match verifyProof ctx hyps mid p1, verifyProof ctx (mid :: hyps) goal p2 with
      | some g1, some g2 => some (gradeMin g1 g2)
      | _, _ => none
  | .cases disc pTrue pFalse =>
    match verifyProof ctx (disc :: hyps) goal pTrue,
          verifyProof ctx (.not disc :: hyps) goal pFalse with
    | some g1, some g2 => some (gradeMin g1 g2)
    | _, _ => none
  | .induction var body baseProof stepProof =>
    if goal = .imp (.le (.const 0) (.var var)) body then
      let baseGoal := substProp var (.const 0) body
      let stepGoal := substProp var (.add (.var var) (.const 1)) body
      let stepHyps := [body, .le (.const 0) (.var var)]
      match verifyProof ctx [] baseGoal baseProof,
            verifyProof ctx stepHyps stepGoal stepProof with
      | some g1, some g2 => some (gradeMin g1 g2)
      | _, _ => none
    else none
  | .use lawId instVar instTerm =>
    match ctx.getLaw lawId with
    | some law =>
      if substProp instVar instTerm law.prop = goal then
        if law.isExplicitAxiom then some .axiom_ else some (capGrade law.grade)
      else none
    | none => none
  | .implies hyp body =>
    match goal with
    | .imp a b =>
      if a = hyp then verifyProof ctx (hyp :: hyps) b body else none
    | _ => none
  | .reflect procId =>
    match ctx.getReflect procId with
    | some entry =>
      match ctx.getLaw entry.soundLawId with
      | some soundLaw =>
        if gradeIsZeroAxiomProved soundLaw.grade && !soundLaw.isExplicitAxiom && entry.decideProp goal then
          some .proved
        else none
      | none => none
    | none => none
  | .assume why =>
    if why.isEmpty then none else some .assumed

theorem getLaw_mem (ctx : LawContext) (id : Nat) (l : RegisteredLaw)
    (h : ctx.getLaw id = some l) : l ∈ ctx.laws ∧ l.lawId = id := by
  unfold LawContext.getLaw at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred⟩

theorem getReflect_mem (ctx : LawContext) (pid : Nat) (r : ReflectEntry)
    (h : ctx.getReflect pid = some r) : r ∈ ctx.reflects ∧ r.procId = pid := by
  unfold LawContext.getReflect at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred⟩

/-- In a `ZeroAxiomCtx`, `verifyProof` can NEVER produce `Grade.axiom_`. -/
theorem verifyProof_ne_axiom_of_zeroAxiom (ctx : LawContext) (hza : ZeroAxiomCtx ctx)
    (hyps : List PropExpr) (goal : PropExpr) (pf : ProofTerm) :
    verifyProof ctx hyps goal pf ≠ some .axiom_ := by
  induction pf generalizing hyps goal with
  | evalFinite =>
    simp only [verifyProof]
    split <;> simp
  | domain ops =>
    simp only [verifyProof]
    split <;> simp
  | rewrite lawId path lhs rhs subGoal subProof ih =>
    simp only [verifyProof]
    cases hlaw : ctx.getLaw lawId with
    | none => simp
    | some law =>
      simp only []
      split
      · split
        · cases hsub : verifyProof ctx hyps subGoal subProof with
          | none => simp
          | some gSub =>
            simp only [ne_eq, Option.some.injEq]
            rcases getLaw_mem ctx lawId law hlaw with ⟨hlmem, _⟩
            rcases hza law hlmem with ⟨_, hax⟩
            simp only [hax, Bool.false_eq_true, ↓reduceIte]
            intro heq
            have h1 := (gradeMin_eq_axiom_iff _ _).mp heq
            exact capGrade_ne_axiom law.grade h1.1
        · simp
      · simp
  | chain mid p1 p2 ih1 ih2 =>
    cases goal with
    | eq a c =>
      cases mid with
      | eq a' b =>
        simp only [verifyProof]
        split
        · rename_i ha
          subst ha
          cases h1 : verifyProof ctx hyps (.eq a' b) p1 with
          | none => simp
          | some g1 =>
            cases h2 : verifyProof ctx hyps (.eq b c) p2 with
            | none => simp
            | some g2 =>
              simp only [ne_eq, Option.some.injEq]
              intro heq
              have hax := (gradeMin_eq_axiom_iff _ _).mp heq
              exact ih1 hyps (.eq a' b) (by rw [h1, hax.1])
        · simp
      | _ => simp [verifyProof]
    | _ =>
      simp only [verifyProof]
      cases h1 : verifyProof ctx hyps mid p1 with
      | none => simp
      | some g1 =>
        cases h2 : verifyProof ctx (mid :: hyps) _ p2 with
        | none => simp
        | some g2 =>
          simp only [ne_eq, Option.some.injEq]
          intro heq
          have hax := (gradeMin_eq_axiom_iff _ _).mp heq
          exact ih1 hyps mid (by rw [h1, hax.1])
  | cases disc pTrue pFalse ih1 ih2 =>
    simp only [verifyProof]
    cases h1 : verifyProof ctx (disc :: hyps) goal pTrue with
    | none => simp
    | some g1 =>
      cases h2 : verifyProof ctx (.not disc :: hyps) goal pFalse with
      | none => simp
      | some g2 =>
        simp only [ne_eq, Option.some.injEq]
        intro heq
        have hax := (gradeMin_eq_axiom_iff _ _).mp heq
        exact ih1 (disc :: hyps) goal (by rw [h1, hax.1])
  | induction var body baseProof stepProof ih1 ih2 =>
    simp only [verifyProof]
    split
    · cases h1 : verifyProof ctx [] (substProp var (.const 0) body) baseProof with
      | none => simp
      | some g1 =>
        cases h2 : verifyProof ctx [body, .le (.const 0) (.var var)]
            (substProp var (.add (.var var) (.const 1)) body) stepProof with
        | none => simp
        | some g2 =>
          simp only [ne_eq, Option.some.injEq]
          intro heq
          have hax := (gradeMin_eq_axiom_iff _ _).mp heq
          exact ih1 [] (substProp var (.const 0) body) (by rw [h1, hax.1])
    · simp
  | use lawId instVar instTerm =>
    simp only [verifyProof]
    cases hlaw : ctx.getLaw lawId with
    | none => simp
    | some law =>
      simp only []
      split
      · rcases getLaw_mem ctx lawId law hlaw with ⟨hlmem, _⟩
        rcases hza law hlmem with ⟨_, hax⟩
        simp only [hax, Bool.false_eq_true, ↓reduceIte, ne_eq, Option.some.injEq]
        exact capGrade_ne_axiom law.grade
      · simp
  | implies hyp body ih =>
    cases goal with
    | imp a b =>
      simp only [verifyProof]
      split
      · exact ih (hyp :: hyps) b
      · simp
    | _ => simp [verifyProof]
  | reflect procId =>
    simp only [verifyProof]
    cases hrec : ctx.getReflect procId with
    | none => simp
    | some entry =>
      simp only []
      cases hlaw : ctx.getLaw entry.soundLawId with
      | none => simp
      | some soundLaw =>
        simp only []
        split <;> simp
  | assume why =>
    simp only [verifyProof]
    split <;> simp

/-- Natural-number induction helper on `Int.ofNat n`. -/
theorem nat_induction_env (var : Nat) (body : PropExpr)
    (hbase : ∀ e : Env, evalProp (envUpdate e var 0) body = true)
    (hstep : ∀ e : Env, evalProp e body = true → 0 ≤ e.intVal var →
      evalProp (envUpdate e var (e.intVal var + 1)) body = true) :
    ∀ (n : Nat) (e : Env), evalProp (envUpdate e var (Int.ofNat n)) body = true := by
  intro n
  induction n with
  | zero =>
    intro e
    exact hbase e
  | succ k ih =>
    intro e
    have hk := ih e
    have hnn : 0 ≤ (envUpdate e var (Int.ofNat k)).intVal var := by
      simp [envUpdate]
    have hnext := hstep (envUpdate e var (Int.ofNat k)) hk hnn
    have hupd : envUpdate (envUpdate e var (Int.ofNat k)) var
        ((envUpdate e var (Int.ofNat k)).intVal var + 1) =
        envUpdate e var (Int.ofNat (k + 1)) := by
      cases e with
      | mk iv av =>
        simp only [envUpdate, ↓reduceIte]
        congr 1
        funext y
        by_cases hy : y = var
        · subst hy; simp [Int.natCast_succ]
        · simp [hy]
    rw [hupd] at hnext
    exact hnext

/-- Helper for the non-equality `chain` cut rule in `lcf_kernel_verify_sound`. -/
theorem chain_cut_sound (ctx : LawContext) (hza : ZeroAxiomCtx ctx)
    (hyps : List PropExpr) (mid g : PropExpr) (p1 p2 : ProofTerm)
    (ih1 : verifyProof ctx hyps mid p1 = some .proved → Entails hyps mid)
    (ih2 : verifyProof ctx (mid :: hyps) g p2 = some .proved → Entails (mid :: hyps) g)
    (hmatch : (match verifyProof ctx hyps mid p1, verifyProof ctx (mid :: hyps) g p2 with
      | some g1, some g2 => some (gradeMin g1 g2)
      | _, _ => none) = some .proved) :
    Entails hyps g := by
  cases h1 : verifyProof ctx hyps mid p1 with
  | none => simp [h1] at hmatch
  | some g1 =>
    cases h2 : verifyProof ctx (mid :: hyps) g p2 with
    | none => simp [h1, h2] at hmatch
    | some g2 =>
      simp only [h1, h2, Option.some.injEq] at hmatch
      have hg1Ne : g1 ≠ .axiom_ := fun h =>
        verifyProof_ne_axiom_of_zeroAxiom ctx hza hyps mid p1 (by rw [h1, h])
      have hg2Ne : g2 ≠ .axiom_ := fun h =>
        verifyProof_ne_axiom_of_zeroAxiom ctx hza (mid :: hyps) g p2 (by rw [h2, h])
      rcases gradeMin_eq_proved_of_ne_axiom g1 g2 hg1Ne hg2Ne hmatch with ⟨rfl, rfl⟩
      have he1 := ih1 h1
      have he2 := ih2 h2
      intro e hhyps
      exact he2 e (hypsHold_cons (he1 e hhyps) hhyps)

/-- **Core LCF Kernel Soundness Theorem (`lcf_kernel_verify_sound`):**
    Under any `ZeroAxiomCtx` and `SoundLawCtx`, every `ProofTerm` accepted by `verifyProof`
    at `Grade.proved` semantically entails `hyps ⊨ goal`. -/
theorem lcf_kernel_verify_sound (ctx : LawContext)
    (hza : ZeroAxiomCtx ctx) (hsnd : SoundLawCtx ctx)
    (hyps : List PropExpr) (goal : PropExpr) (pf : ProofTerm)
    (hver : verifyProof ctx hyps goal pf = some .proved) :
    Entails hyps goal := by
  induction pf generalizing hyps goal with
  | evalFinite =>
    simp only [verifyProof] at hver
    split at hver
    · rename_i hor
      simp only [Bool.or_eq_true, beq_iff_eq] at hor
      cases hor with
      | inl hin => exact inHyps_sound hyps goal hin
      | inr hcl =>
        intro e _
        exact evalClosedProp_sound e goal true hcl
    · cases hver
  | domain ops =>
    simp only [verifyProof] at hver
    split at hver
    · rename_i hchk
      exact checkLinearCert_sound hyps goal ops hchk
    · cases hver
  | rewrite lawId path lhs rhs subGoal subProof ih =>
    simp only [verifyProof] at hver
    cases hlaw : ctx.getLaw lawId with
    | none => simp [hlaw] at hver
    | some law =>
      simp only [hlaw] at hver
      split at hver
      · rename_i heqlaw
        split at hver
        · rename_i hrew
          cases hsub : verifyProof ctx hyps subGoal subProof with
          | none => simp [hsub] at hver
          | some gSub =>
            simp only [hsub, Option.some.injEq] at hver
            rcases getLaw_mem ctx lawId law hlaw with ⟨hlmem, _⟩
            rcases hza law hlmem with ⟨hlgrade, hax⟩
            simp only [hax, Bool.false_eq_true, ↓reduceIte, hlgrade] at hver
            have hgSubNe : gSub ≠ .axiom_ := fun h =>
              verifyProof_ne_axiom_of_zeroAxiom ctx hza hyps subGoal subProof (by rw [hsub, h])
            have hgSub : gSub = .proved :=
              (gradeMin_eq_proved_of_ne_axiom (capGrade .proved) gSub (by decide) hgSubNe hver).2
            have hsubEnt := ih hyps subGoal (by rw [hsub, hgSub])
            have hlawValid : ValidProp (.eq lhs rhs) := by
              rw [← heqlaw]
              exact hsnd.1 law hlmem hlgrade
            intro e hhyps
            have heqArith : evalArith e lhs = evalArith e rhs := by
              have hv := hlawValid e
              simp only [evalProp, decide_eq_true_eq] at hv
              exact hv
            have hcong := rewritePropAt_sound e lhs rhs heqArith path goal subGoal hrew
            rw [hcong]
            exact hsubEnt e hhyps
        · cases hver
      · cases hver
  | chain mid p1 p2 ih1 ih2 =>
    cases goal with
    | eq a c =>
      cases mid with
      | eq a' b =>
        simp only [verifyProof] at hver
        split at hver
        · rename_i ha
          subst ha
          cases h1 : verifyProof ctx hyps (.eq a' b) p1 with
          | none => simp [h1] at hver
          | some g1 =>
            cases h2 : verifyProof ctx hyps (.eq b c) p2 with
            | none => simp [h1, h2] at hver
            | some g2 =>
              simp only [h1, h2, Option.some.injEq] at hver
              have hg1Ne : g1 ≠ .axiom_ := fun h =>
                verifyProof_ne_axiom_of_zeroAxiom ctx hza hyps (.eq a' b) p1 (by rw [h1, h])
              have hg2Ne : g2 ≠ .axiom_ := fun h =>
                verifyProof_ne_axiom_of_zeroAxiom ctx hza hyps (.eq b c) p2 (by rw [h2, h])
              rcases gradeMin_eq_proved_of_ne_axiom g1 g2 hg1Ne hg2Ne hver with ⟨rfl, rfl⟩
              have he1 := ih1 hyps (.eq a' b) h1
              have he2 := ih2 hyps (.eq b c) h2
              intro e hhyps
              have h1v := he1 e hhyps
              have h2v := he2 e hhyps
              simp only [evalProp, decide_eq_true_eq] at h1v h2v ⊢
              exact Eq.trans h1v h2v
        · cases hver
      | _ => simp [verifyProof] at hver
    | _ =>
      simp only [verifyProof] at hver
      exact chain_cut_sound ctx hza hyps mid _ p1 p2 (ih1 hyps mid) (ih2 (mid :: hyps) _) hver
  | cases disc pTrue pFalse ih1 ih2 =>
    simp only [verifyProof] at hver
    cases h1 : verifyProof ctx (disc :: hyps) goal pTrue with
    | none => simp [h1] at hver
    | some g1 =>
      cases h2 : verifyProof ctx (.not disc :: hyps) goal pFalse with
      | none => simp [h1, h2] at hver
      | some g2 =>
        simp only [h1, h2, Option.some.injEq] at hver
        have hg1Ne : g1 ≠ .axiom_ := fun h =>
          verifyProof_ne_axiom_of_zeroAxiom ctx hza (disc :: hyps) goal pTrue (by rw [h1, h])
        have hg2Ne : g2 ≠ .axiom_ := fun h =>
          verifyProof_ne_axiom_of_zeroAxiom ctx hza (.not disc :: hyps) goal pFalse (by rw [h2, h])
        rcases gradeMin_eq_proved_of_ne_axiom g1 g2 hg1Ne hg2Ne hver with ⟨rfl, rfl⟩
        have he1 := ih1 (disc :: hyps) goal h1
        have he2 := ih2 (.not disc :: hyps) goal h2
        intro e hhyps
        cases hd : evalProp e disc with
        | true => exact he1 e (hypsHold_cons hd hhyps)
        | false =>
          have hnd : evalProp e (.not disc) = true := by simp [evalProp, hd]
          exact he2 e (hypsHold_cons hnd hhyps)
  | induction var body baseProof stepProof ih1 ih2 =>
    simp only [verifyProof] at hver
    split at hver
    · rename_i hgoal
      subst hgoal
      cases h1 : verifyProof ctx [] (substProp var (.const 0) body) baseProof with
      | none => simp [h1] at hver
      | some g1 =>
        cases h2 : verifyProof ctx [body, .le (.const 0) (.var var)]
            (substProp var (.add (.var var) (.const 1)) body) stepProof with
        | none => simp [h1, h2] at hver
        | some g2 =>
          simp only [h1, h2, Option.some.injEq] at hver
          have hg1Ne : g1 ≠ .axiom_ := fun h =>
            verifyProof_ne_axiom_of_zeroAxiom ctx hza [] (substProp var (.const 0) body) baseProof (by rw [h1, h])
          have hg2Ne : g2 ≠ .axiom_ := fun h =>
            verifyProof_ne_axiom_of_zeroAxiom ctx hza [body, .le (.const 0) (.var var)]
              (substProp var (.add (.var var) (.const 1)) body) stepProof (by rw [h2, h])
          rcases gradeMin_eq_proved_of_ne_axiom g1 g2 hg1Ne hg2Ne hver with ⟨rfl, rfl⟩
          have hbaseEnt := ih1 [] (substProp var (.const 0) body) h1
          have hstepEnt := ih2 [body, .le (.const 0) (.var var)]
            (substProp var (.add (.var var) (.const 1)) body) h2
          have hbase : ∀ e : Env, evalProp (envUpdate e var 0) body = true := by
            intro e
            have hb := hbaseEnt e (fun _ hm => nomatch hm)
            rw [evalProp_subst] at hb
            exact hb
          have hstep : ∀ e : Env, evalProp e body = true → 0 ≤ e.intVal var →
              evalProp (envUpdate e var (e.intVal var + 1)) body = true := by
            intro e hbd hnn
            have hhy : HypsHold e [body, .le (.const 0) (.var var)] := by
              intro h hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              cases hm with
              | inl heq => subst heq; exact hbd
              | inr heq => subst heq; simp [evalProp, evalArith, hnn]
            have hs := hstepEnt e hhy
            rw [evalProp_subst] at hs
            exact hs
          intro e _
          simp only [evalProp, evalArith, Bool.or_eq_true, Bool.not_eq_true']
          by_cases hnn : 0 ≤ e.intVal var
          · right
            have hnat : ∃ n : Nat, Int.ofNat n = e.intVal var :=
              ⟨(e.intVal var).toNat, Int.toNat_of_nonneg hnn⟩
            rcases hnat with ⟨n, hn⟩
            have hres := nat_induction_env var body hbase hstep n e
            have hsame : envUpdate e var (Int.ofNat n) = e := by
              cases e with
              | mk iv av =>
                simp only [envUpdate]
                congr 1
                funext y
                by_cases hy : y = var
                · subst hy; simp only [↓reduceIte]; exact hn
                · simp [hy]
            rw [hsame] at hres
            exact hres
          · left; exact decide_eq_false hnn
    · cases hver
  | use lawId instVar instTerm =>
    simp only [verifyProof] at hver
    cases hlaw : ctx.getLaw lawId with
    | none => simp [hlaw] at hver
    | some law =>
      simp only [hlaw] at hver
      split at hver
      · rename_i hsub
        rcases getLaw_mem ctx lawId law hlaw with ⟨hlmem, _⟩
        rcases hza law hlmem with ⟨hlgrade, _⟩
        have hv : ValidProp law.prop := hsnd.1 law hlmem hlgrade
        rw [← hsub]
        exact valid_implies_entails hyps _ (validProp_subst instVar instTerm law.prop hv)
      · cases hver
  | implies hyp body ih =>
    cases goal with
    | imp a b =>
      simp only [verifyProof] at hver
      split at hver
      · rename_i ha
        subst ha
        have hbody := ih (a :: hyps) b hver
        intro e hhyps
        simp only [evalProp, Bool.or_eq_true, Bool.not_eq_true']
        cases hh : evalProp e a with
        | false => left; rfl
        | true => right; exact hbody e (hypsHold_cons hh hhyps)
      · cases hver
    | _ => simp [verifyProof] at hver
  | reflect procId =>
    simp only [verifyProof] at hver
    cases hrec : ctx.getReflect procId with
    | none => simp [hrec] at hver
    | some entry =>
      simp only [hrec] at hver
      cases hlaw : ctx.getLaw entry.soundLawId with
      | none => simp [hlaw] at hver
      | some soundLaw =>
        simp only [hlaw] at hver
        split at hver
        · rename_i hcond
          simp only [Bool.and_eq_true, gradeIsZeroAxiomProved, decide_eq_true_eq,
            Bool.not_eq_true'] at hcond
          rcases getReflect_mem ctx procId entry hrec with ⟨hrmem, _⟩
          rcases getLaw_mem ctx entry.soundLawId soundLaw hlaw with ⟨hlmem, hlid⟩
          have hv : ValidProp goal :=
            hsnd.2 entry hrmem ⟨soundLaw, hlmem, hlid, hcond.1.1⟩ goal hcond.2
          exact valid_implies_entails hyps goal hv
        · cases hver
  | assume why =>
    simp only [verifyProof] at hver
    split at hver <;> cases hver

/-- Sealed LCF theorem produced exclusively by the kernel's sealing gate. -/
structure SealedTheorem where
  prop : PropExpr
  grade : Grade
  deriving DecidableEq, Repr

/-- Zero-axiom sealing gate: produces a `SealedTheorem` ONLY when `verifyProof` achieves `Grade.proved`. -/
def sealZeroAxiom (ctx : LawContext) (hyps : List PropExpr) (goal : PropExpr)
    (pf : ProofTerm) : Option SealedTheorem :=
  match verifyProof ctx hyps goal pf with
  | some .proved => some { prop := goal, grade := .proved }
  | _ => none

/-- **LCF Tactic Non-Forgery Theorem (`tactic_cannot_forge_unsound_theorem`):**
    For ANY arbitrary (potentially buggy or adversarial) untrusted tactic function `tactic`,
    if `sealZeroAxiom` seals its output in a zero-axiom sound context, the resulting theorem
    is guaranteed semantically entailed (`hyps ⊨ thm.prop`) and has grade `Grade.proved`. -/
theorem tactic_cannot_forge_unsound_theorem
    (ctx : LawContext) (hza : ZeroAxiomCtx ctx) (hsnd : SoundLawCtx ctx)
    (tactic : LawContext → List PropExpr → PropExpr → ProofTerm)
    (hyps : List PropExpr) (goal : PropExpr) (thm : SealedTheorem)
    (hseal : sealZeroAxiom ctx hyps goal (tactic ctx hyps goal) = some thm) :
    thm.prop = goal ∧ thm.grade = .proved ∧ Entails hyps thm.prop := by
  unfold sealZeroAxiom at hseal
  cases h : verifyProof ctx hyps goal (tactic ctx hyps goal) with
  | none => simp [h] at hseal
  | some g =>
    cases g <;> simp [h] at hseal
    subst hseal
    exact ⟨rfl, rfl, lcf_kernel_verify_sound ctx hza hsnd hyps goal (tactic ctx hyps goal) h⟩

/-- **Zero-Axiom Empty-Context Consistency (`empty_ctx_consistent`):**
    Starting from `LawContext.empty` (zero hidden axioms), NO `ProofTerm` can ever seal
    `PropExpr.pFalse` at `Grade.proved`. -/
theorem empty_ctx_consistent (pf : ProofTerm) :
    sealZeroAxiom LawContext.empty [] .pFalse pf = none := by
  cases h : sealZeroAxiom LawContext.empty [] .pFalse pf with
  | none => rfl
  | some thm =>
    exfalso
    have hres := tactic_cannot_forge_unsound_theorem LawContext.empty
      empty_ctx_zero_axiom empty_ctx_sound (fun _ _ _ => pf) [] .pFalse thm h
    have hv : ValidProp .pFalse := (entails_nil_iff_valid .pFalse).mp (by rw [← hres.1]; exact hres.2.2)
    exact valid_not_pFalse hv

/-- Register a closed `SealedTheorem` (verified with `hyps = []`) into `ctx`. -/
def registerSealedTheorem (ctx : LawContext) (newId : Nat) (thm : SealedTheorem) : LawContext :=
  { ctx with
    laws := { lawId := newId, prop := thm.prop, grade := thm.grade, isExplicitAxiom := false } :: ctx.laws }

/-- Freshness guard ensuring a newly registered theorem ID does not shadow an existing
    reflection procedure's soundness law ID. -/
def FreshLawId (ctx : LawContext) (newId : Nat) : Prop :=
  ∀ r ∈ ctx.reflects, r.soundLawId ≠ newId

/-- **Context Extension Preservation (`registerSealedTheorem_preserves_sound`):**
    Registering a closed zero-axiom sealed theorem with a fresh ID preserves both
    `ZeroAxiomCtx` and `SoundLawCtx`. -/
theorem registerSealedTheorem_preserves_sound
    (ctx : LawContext) (hza : ZeroAxiomCtx ctx) (hsnd : SoundLawCtx ctx)
    (newId : Nat) (hfresh : FreshLawId ctx newId)
    (goal : PropExpr) (pf : ProofTerm) (thm : SealedTheorem)
    (hseal : sealZeroAxiom ctx [] goal pf = some thm) :
    ZeroAxiomCtx (registerSealedTheorem ctx newId thm) ∧
    SoundLawCtx (registerSealedTheorem ctx newId thm) := by
  have hres := tactic_cannot_forge_unsound_theorem ctx hza hsnd (fun _ _ _ => pf) [] goal thm hseal
  have hvalid : ValidProp thm.prop := (entails_nil_iff_valid thm.prop).mp hres.2.2
  constructor
  · intro l hm
    simp only [registerSealedTheorem, List.mem_cons] at hm
    cases hm with
    | inl heq => subst heq; exact ⟨hres.2.1, rfl⟩
    | inr htail => exact hza l htail
  · constructor
    · intro l hm hgr
      simp only [registerSealedTheorem, List.mem_cons] at hm
      cases hm with
      | inl heq => subst heq; exact hvalid
      | inr htail => exact hsnd.1 l htail hgr
    · intro r hrm hex p hdec
      rcases hex with ⟨l, hlmem, hlid, hlgr⟩
      simp only [registerSealedTheorem, List.mem_cons] at hlmem
      cases hlmem with
      | inl heq =>
        subst heq
        exact absurd hlid.symm (hfresh r hrm)
      | inr htail =>
        exact hsnd.2 r hrm ⟨l, htail, hlid, hlgr⟩ p hdec

/-! ### 5. `proof { }` Equational Chain Elaboration Soundness -/

/-- One equational link `lhs == rhs` inside a `proof { a == b == c }` block. -/
structure EqChainLink where
  lhs : ArithExpr
  rhs : ArithExpr
  stepProof : ProofTerm

/-- Elaborates a non-empty list of equational links `a_0 == a_1 == ... == a_k` into a nested `#chain` `ProofTerm`. -/
def elaborateProofBlockChain : List EqChainLink → Option (ArithExpr × ArithExpr × ProofTerm)
  | [] => none
  | [lnk] => some (lnk.lhs, lnk.rhs, lnk.stepProof)
  | lnk :: rest =>
    match elaborateProofBlockChain rest with
    | some (midStart, finalRhs, restPf) =>
      if lnk.rhs = midStart then
        some (lnk.lhs, finalRhs, .chain (.eq lnk.lhs lnk.rhs) lnk.stepProof restPf)
      else none
    | none => none

/-- **Soundness of `proof { a == b == c }` Chain Elaboration (`proof_block_chain_sound`):**
    If a `proof { ... }` equational chain elaborates cleanly and seals under `sealZeroAxiom`,
    then `evalArith e startExpr = evalArith e endExpr` holds under all satisfying environments. -/
theorem proof_block_chain_sound
    (ctx : LawContext) (hza : ZeroAxiomCtx ctx) (hsnd : SoundLawCtx ctx)
    (hyps : List PropExpr) (links : List EqChainLink)
    (startExpr endExpr : ArithExpr) (pf : ProofTerm) (thm : SealedTheorem)
    (_helab : elaborateProofBlockChain links = some (startExpr, endExpr, pf))
    (hseal : sealZeroAxiom ctx hyps (.eq startExpr endExpr) pf = some thm) :
    ∀ e : Env, HypsHold e hyps → evalArith e startExpr = evalArith e endExpr := by
  have hres := tactic_cannot_forge_unsound_theorem ctx hza hsnd (fun _ _ _ => pf)
    hyps (.eq startExpr endExpr) thm hseal
  intro e hhyps
  have hv := hres.2.2 e hhyps
  rw [hres.1] at hv
  simp only [evalProp, decide_eq_true_eq] at hv
  exact hv

/-! ### 6. Inline `S0`-Erased `lemma(P)` Checkpoints & `EdgeFact` Seeding Soundness -/

/-- Compilation mode for inline `lemma(P)` checkpoints (`zed/selfhost/check/lemma_refines.zed`). -/
inductive LemmaMode where
  | releaseErased
  | debugCheck
  deriving DecidableEq, Repr

/-- An inline `lemma(cond)` checkpoint site with purity status and LCF proof witness. -/
structure LemmaSite where
  cond : PropExpr
  isPure : Bool
  proof : ProofTerm

/-- Outcome of evaluating a `lemma(P)` checkpoint at runtime: `okUnit` or `trap`. -/
inductive LemmaRuntimeOutcome where
  | okUnit
  | trap
  deriving DecidableEq, Repr

/-- Dynamic semantics of `lemma(P)`: in `debugCheck` mode evaluates `P` and traps on `false`;
    in `releaseErased` mode `S0`-erases to `#constVal(#unit)` (`okUnit`) with zero runtime cost. -/
def evalLemmaSite (mode : LemmaMode) (e : Env) (site : LemmaSite) : LemmaRuntimeOutcome :=
  match mode with
  | .releaseErased => .okUnit
  | .debugCheck => if evalProp e site.cond then .okUnit else .trap

/-- Static checker for `lemma(P)` requiring purity AND zero-axiom kernel discharge. -/
def checkLemmaSite (ctx : LawContext) (hyps : List PropExpr) (site : LemmaSite) : Option SealedTheorem :=
  if site.isPure then
    sealZeroAxiom ctx hyps site.cond site.proof
  else
    none

/-- **S0-Erasure Observational Equivalence (`lemma_s0_erasure_sound`):**
    Whenever `checkLemmaSite` accepts a pure `lemma(P)` site in a zero-axiom sound context,
    `#releaseErased` (`S0`-erased) execution and `#debugCheck` execution produce identical
    runtime outcomes (`okUnit`, never `trap`) on every environment satisfying `hyps`. -/
theorem lemma_s0_erasure_sound
    (ctx : LawContext) (hza : ZeroAxiomCtx ctx) (hsnd : SoundLawCtx ctx)
    (hyps : List PropExpr) (site : LemmaSite) (thm : SealedTheorem)
    (hchk : checkLemmaSite ctx hyps site = some thm) :
    ∀ e : Env, HypsHold e hyps →
      evalLemmaSite .releaseErased e site = evalLemmaSite .debugCheck e site ∧
      evalLemmaSite .debugCheck e site = .okUnit := by
  unfold checkLemmaSite at hchk
  split at hchk
  · have hres := tactic_cannot_forge_unsound_theorem ctx hza hsnd (fun _ _ _ => site.proof)
      hyps site.cond thm hchk
    intro e hhyps
    have hp : evalProp e site.cond = true := by
      have hv := hres.2.2 e hhyps
      rw [hres.1] at hv
      exact hv
    simp [evalLemmaSite, hp]
  · cases hchk

/-- **`EdgeFact` Seeding Conservativity (`lemma_seed_edge_fact_sound`):**
    Seeding a statically verified `lemma(P)` condition into the downstream hypothesis list
    `site.cond :: hyps` is semantically conservative: any downstream obligation `Q` entailed
    from `site.cond :: hyps` is genuinely entailed from `hyps` alone. -/
theorem lemma_seed_edge_fact_sound
    (ctx : LawContext) (hza : ZeroAxiomCtx ctx) (hsnd : SoundLawCtx ctx)
    (hyps : List PropExpr) (site : LemmaSite) (thm : SealedTheorem) (downstreamGoal : PropExpr)
    (hchk : checkLemmaSite ctx hyps site = some thm)
    (hdown : Entails (site.cond :: hyps) downstreamGoal) :
    Entails hyps downstreamGoal := by
  unfold checkLemmaSite at hchk
  split at hchk
  · have hres := tactic_cannot_forge_unsound_theorem ctx hza hsnd (fun _ _ _ => site.proof)
      hyps site.cond thm hchk
    intro e hhyps
    have hp : evalProp e site.cond = true := by
      have hv := hres.2.2 e hhyps
      rw [hres.1] at hv
      exact hv
    exact hdown e (hypsHold_cons hp hhyps)
  · cases hchk

/-! ### 7. Relational `@refines(spec_fn, by: eps, rel: rel_eps)` Contract Soundness -/

/-- Exact representation of a `@refines(spec_fn, by: eps, rel: relNum / relDen)` contract
    mirroring `zed/selfhost/check/lemma_refines/refines_eval.zed`. -/
structure RefinesContract where
  implId : Nat
  specId : Nat
  implArity : Nat
  specArity : Nat
  inCryptosafe : Bool
  specIsStrict : Bool
  absEps : Int
  relNum : Int
  relDen : Int
  deriving DecidableEq, Repr

/-- Fail-closed static validation gate for `@refines(...)`:
    - rejects self-reference (`E_REFINES_SELF_REF`),
    - rejects arity mismatch (`E_REFINES_SIGNATURE_MISMATCH`),
    - rejects `@refines` inside `@cryptosafe` (`E_REFINES_IN_CRYPTOSAFE`),
    - rejects non-strict `@approx` reference specs (`E_REFINES_SPEC_NOT_STRICT`),
    - requires non-negative finite tolerances (`absEps ≥ 0`, `relNum ≥ 0`, `relDen > 0`). -/
def validateRefinesContract (c : RefinesContract) : Bool :=
  decide (c.implId ≠ c.specId) &&
  decide (c.implArity = c.specArity) &&
  !c.inCryptosafe &&
  c.specIsStrict &&
  decide (0 ≤ c.absEps) &&
  decide (0 ≤ c.relNum) &&
  decide (0 < c.relDen)

/-- Exact absolute-tolerance refinement relation: `|impl(x) - spec(x)| ≤ eps`. -/
def RefinesAbs (implFn specFn : Int → Int) (eps : Int) : Prop :=
  ∀ x : Int, -eps ≤ implFn x - specFn x ∧ implFn x - specFn x ≤ eps

/-- Exact combined absolute + relative refinement relation:
    `relDen * |impl(x) - spec(x)| ≤ relDen * absEps + relNum * |spec(x)|`. -/
def RefinesAbsRel (implFn specFn : Int → Int) (absEps relNum relDen : Int) : Prop :=
  ∀ x : Int,
    relDen * Int.ofNat (Int.natAbs (implFn x - specFn x)) ≤
      relDen * absEps + relNum * Int.ofNat (Int.natAbs (specFn x))

/-- Encodes the absolute refinement obligation `-eps ≤ implExpr - specExpr ∧ implExpr - specExpr ≤ eps`
    as a kernel `PropExpr`. -/
def refinesObligationProp (implExpr specExpr : ArithExpr) (eps : Int) : PropExpr :=
  .and (.le (.const (-eps)) (.sub implExpr specExpr))
       (.le (.sub implExpr specExpr) (.const eps))

/-- **Refines Transitivity / Error Budget Composition (`refinesAbs_trans`):**
    If `f` refines `g` within `eps1` and `g` refines `h` within `eps2`,
    then `f` refines `h` within `eps1 + eps2`. -/
theorem refinesAbs_trans (f g h : Int → Int) (eps1 eps2 : Int)
    (hfg : RefinesAbs f g eps1) (hgh : RefinesAbs g h eps2) :
    RefinesAbs f h (eps1 + eps2) := by
  intro x
  have h1 := hfg x
  have h2 := hgh x
  omega

/-- Helper: if `-eps ≤ d` and `d ≤ eps`, then `Int.ofNat d.natAbs ≤ eps`. -/
theorem int_natAbs_le_of_bounds (d eps : Int) (hlo : -eps ≤ d) (hhi : d ≤ eps) :
    Int.ofNat d.natAbs ≤ eps := by
  cases d with
  | ofNat n =>
    simp only [Int.natAbs]
    exact hhi
  | negSucc n =>
    simp only [Int.natAbs, Int.ofNat_eq_natCast]
    have hneg : Int.negSucc n = -(↑(n + 1) : Int) := rfl
    rw [hneg] at hlo
    omega

/-- Pure absolute refinement (`RefinesAbs`) implies combined absolute+relative refinement
    whenever `relNum ≥ 0` and `relDen > 0`. -/
theorem refinesAbs_implies_absRel (f g : Int → Int) (absEps relNum relDen : Int)
    (hrelNum : 0 ≤ relNum) (hrelDen : 0 < relDen)
    (habs : RefinesAbs f g absEps) :
    RefinesAbsRel f g absEps relNum relDen := by
  intro x
  have hx := habs x
  have hnat : Int.ofNat (Int.natAbs (f x - g x)) ≤ absEps :=
    int_natAbs_le_of_bounds (f x - g x) absEps hx.1 hx.2
  have hmul : relDen * Int.ofNat (Int.natAbs (f x - g x)) ≤ relDen * absEps :=
    Int.mul_le_mul_of_nonneg_left hnat (by omega)
  have hnonneg : 0 ≤ relNum * Int.ofNat (Int.natAbs (g x)) :=
    Int.mul_nonneg hrelNum (Int.natCast_nonneg _)
  omega

/-- **Kernel-Discharged `@refines` Soundness (`refines_kernel_discharge_sound`):**
    When `validateRefinesContract c = true` and the LCF kernel seals `refinesObligationProp`
    at `Grade.proved` in a zero-axiom sound context, then for any implementations whose
    denotations match `implExpr` and `specExpr`, both `RefinesAbs` and `RefinesAbsRel` hold
    universally, and the contract is guaranteed non-self-referential, strict-spec, and
    outside `@cryptosafe`. -/
theorem refines_kernel_discharge_sound
    (ctx : LawContext) (hza : ZeroAxiomCtx ctx) (hsnd : SoundLawCtx ctx)
    (c : RefinesContract) (varX : Nat) (implExpr specExpr : ArithExpr)
    (implFn specFn : Int → Int) (pf : ProofTerm) (thm : SealedTheorem)
    (hval : validateRefinesContract c = true)
    (himpl : ∀ e : Env, evalArith e implExpr = implFn (e.intVal varX))
    (hspec : ∀ e : Env, evalArith e specExpr = specFn (e.intVal varX))
    (hseal : sealZeroAxiom ctx [] (refinesObligationProp implExpr specExpr c.absEps) pf = some thm) :
    c.implId ≠ c.specId ∧
    c.inCryptosafe = false ∧
    c.specIsStrict = true ∧
    RefinesAbs implFn specFn c.absEps ∧
    RefinesAbsRel implFn specFn c.absEps c.relNum c.relDen := by
  simp only [validateRefinesContract, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨hne, _⟩, hcs⟩, hstrict⟩, heps⟩, hrelN⟩, hrelD⟩
  have hres := tactic_cannot_forge_unsound_theorem ctx hza hsnd (fun _ _ _ => pf)
    [] (refinesObligationProp implExpr specExpr c.absEps) thm hseal
  have habs : RefinesAbs implFn specFn c.absEps := by
    intro x
    let e : Env := { intVal := fun _ => x, atomVal := fun _ => false }
    have hv := hres.2.2 e (fun _ hm => nomatch hm)
    rw [hres.1] at hv
    simp only [refinesObligationProp, evalProp, evalArith, Bool.and_eq_true] at hv
    have h1 : -c.absEps ≤ evalArith e implExpr - evalArith e specExpr := of_decide_eq_true hv.1
    have h2 : evalArith e implExpr - evalArith e specExpr ≤ c.absEps := of_decide_eq_true hv.2
    have hi : evalArith e implExpr = implFn x := himpl e
    have hs : evalArith e specExpr = specFn x := hspec e
    rw [hi, hs] at h1 h2
    exact ⟨h1, h2⟩
  exact ⟨hne, hcs, hstrict, habs,
    refinesAbs_implies_absRel implFn specFn c.absEps c.relNum c.relDen hrelN hrelD habs⟩

/-! ### 8. Master End-to-End Soundness Theorem -/

/-- **Master Soundness Theorem (`lcf_proof_kernel_master_soundness`):**
    End-to-end zero-trust soundness bridge for Zed's small LCF proof kernel:
    1. **Zero-Axiom Empty-Context Consistency:** No `ProofTerm` can seal `PropExpr.pFalse` in `LawContext.empty`.
    2. **LCF Tactic Non-Forgery:** Any untrusted tactic sealed by `sealZeroAxiom` in a zero-axiom sound context
       yields a semantically valid/entailed `Grade.proved` theorem.
    3. **Context Extension Preservation:** Registering a sealed theorem with a fresh ID preserves both
       `ZeroAxiomCtx` and `SoundLawCtx`.
    4. **`proof { }` Chain Soundness:** Any elaborated equational chain sealed by `sealZeroAxiom` establishes
       semantic equality `evalArith e start = evalArith e finish`.
    5. **`S0`-Erased `lemma(P)` & `EdgeFact` Seeding:** Any checked pure `lemma(P)` site has identical
       `#releaseErased` and `#debugCheck` behavior (`okUnit`) and conservatively seeds `EdgeFact` hypotheses.
    6. **`@refines` Contract Soundness:** Any validated, kernel-discharged `@refines` contract satisfies
       non-self-ref, non-`@cryptosafe`, strict-spec hygiene and universal absolute/relative error bounds. -/
theorem lcf_proof_kernel_master_soundness
    (ctx : LawContext) (hza : ZeroAxiomCtx ctx) (hsnd : SoundLawCtx ctx) :
    -- (1) Empty-context consistency
    (∀ pf : ProofTerm, sealZeroAxiom LawContext.empty [] .pFalse pf = none) ∧
    -- (2) Arbitrary tactic non-forgery
    (∀ (tactic : LawContext → List PropExpr → PropExpr → ProofTerm)
       (hyps : List PropExpr) (goal : PropExpr) (thm : SealedTheorem),
      sealZeroAxiom ctx hyps goal (tactic ctx hyps goal) = some thm →
      thm.prop = goal ∧ thm.grade = .proved ∧ Entails hyps thm.prop) ∧
    -- (3) Context extension preservation
    (∀ (newId : Nat) (_ : FreshLawId ctx newId) (goal : PropExpr) (pf : ProofTerm) (thm : SealedTheorem),
      sealZeroAxiom ctx [] goal pf = some thm →
      ZeroAxiomCtx (registerSealedTheorem ctx newId thm) ∧
      SoundLawCtx (registerSealedTheorem ctx newId thm)) ∧
    -- (4) `proof { }` equational chain soundness
    (∀ (hyps : List PropExpr) (links : List EqChainLink) (s t : ArithExpr) (pf : ProofTerm) (thm : SealedTheorem),
      elaborateProofBlockChain links = some (s, t, pf) →
      sealZeroAxiom ctx hyps (.eq s t) pf = some thm →
      ∀ e : Env, HypsHold e hyps → evalArith e s = evalArith e t) ∧
    -- (5) `S0`-erased `lemma(P)` erasure & EdgeFact conservativity
    (∀ (hyps : List PropExpr) (site : LemmaSite) (thm : SealedTheorem),
      checkLemmaSite ctx hyps site = some thm →
      (∀ e : Env, HypsHold e hyps →
        evalLemmaSite .releaseErased e site = evalLemmaSite .debugCheck e site ∧
        evalLemmaSite .debugCheck e site = .okUnit) ∧
      (∀ q : PropExpr, Entails (site.cond :: hyps) q → Entails hyps q)) ∧
    -- (6) `@refines` contract discharge soundness
    (∀ (c : RefinesContract) (varX : Nat) (implExpr specExpr : ArithExpr)
       (implFn specFn : Int → Int) (pf : ProofTerm) (thm : SealedTheorem),
      validateRefinesContract c = true →
      (∀ e : Env, evalArith e implExpr = implFn (e.intVal varX)) →
      (∀ e : Env, evalArith e specExpr = specFn (e.intVal varX)) →
      sealZeroAxiom ctx [] (refinesObligationProp implExpr specExpr c.absEps) pf = some thm →
      c.implId ≠ c.specId ∧ c.inCryptosafe = false ∧ c.specIsStrict = true ∧
      RefinesAbs implFn specFn c.absEps ∧
      RefinesAbsRel implFn specFn c.absEps c.relNum c.relDen) := by
  refine ⟨empty_ctx_consistent, ?_, ?_, ?_, ?_, ?_⟩
  · intro tactic hyps goal thm hseal
    exact tactic_cannot_forge_unsound_theorem ctx hza hsnd tactic hyps goal thm hseal
  · intro newId hfresh goal pf thm hseal
    exact registerSealedTheorem_preserves_sound ctx hza hsnd newId hfresh goal pf thm hseal
  · intro hyps links s t pf thm helab hseal
    exact proof_block_chain_sound ctx hza hsnd hyps links s t pf thm helab hseal
  · intro hyps site thm hchk
    exact ⟨lemma_s0_erasure_sound ctx hza hsnd hyps site thm hchk,
           fun q hdown => lemma_seed_edge_fact_sound ctx hza hsnd hyps site thm q hchk hdown⟩
  · intro c varX implExpr specExpr implFn specFn pf thm hval himpl hspec hseal
    exact refines_kernel_discharge_sound ctx hza hsnd c varX implExpr specExpr implFn specFn
      pf thm hval himpl hspec hseal

/-! ### 9. Negative-Control Counterexample & Refutation Theorems -/

/-- **Negative Control 1:** A rung-9 `#assume("waiver")` proof term for `PropExpr.pFalse`
    achieves only `Grade.assumed` and is strictly rejected (`none`) by `sealZeroAxiom`,
    proving waivers can never pollute the zero-axiom trusted base. -/
theorem neg_ctrl_assume_waiver_rejected_by_zero_axiom_gate :
    verifyProof LawContext.empty [] .pFalse (.assume "trust me") = some .assumed ∧
    sealZeroAxiom LawContext.empty [] .pFalse (.assume "trust me") = none := by
  decide

/-- **Negative Control 2:** A `#use` citing a bounded-test `Grade.checked` law in `LawContext`
    is pinned at `Grade.checked` and strictly rejected by `sealZeroAxiom`, refuting any attempt
    to launder fuzz/test evidence into `Grade.proved`. -/
theorem neg_ctrl_checked_law_cannot_upgrade_to_proved :
    let checkedCtx : LawContext :=
      { laws := [{ lawId := 1, prop := .pFalse, grade := .checked, isExplicitAxiom := false }]
        reflects := [] }
    verifyProof checkedCtx [] .pFalse (.use 1 0 (.const 0)) = some .checked ∧
    sealZeroAxiom checkedCtx [] .pFalse (.use 1 0 (.const 0)) = none := by
  decide

/-- **Negative Control 3:** Malformed Farkas linear certificates — using a zero weight (`w1 = 0`)
    or terminating at a non-contradictory row (`0 ≤ 0` instead of `0 ≤ -1`) — are rejected by
    `checkLinearCert` and cannot forge a `#domain` proof. -/
theorem neg_ctrl_forged_farkas_cert_rejected :
    let goal := PropExpr.le (.const 1) (.const 0)
    let zeroWeightOps : List LinearOp := [.negatedGoal, .combine 0 0 1 0]
    let nonNegRhsOps : List LinearOp := [.premise 0]
    checkLinearCert [.le (.const 0) (.const 0)] goal zeroWeightOps = false ∧
    checkLinearCert [.le (.const 0) (.const 0)] goal nonNegRhsOps = false ∧
    sealZeroAxiom LawContext.empty [.le (.const 0) (.const 0)] goal (.domain zeroWeightOps) = none := by
  decide

/-- **Negative Control 4:** An impure `lemma(P)` checkpoint (`isPure = false`) is rejected
    (`none`) by `checkLemmaSite` even when `P = PropExpr.pTrue` has a trivial `#eval` proof. -/
theorem neg_ctrl_impure_lemma_rejected :
    let impureSite : LemmaSite := { cond := .pTrue, isPure := false, proof := .evalFinite }
    checkLemmaSite LawContext.empty [] impureSite = none := by
  decide

/-- **Negative Control 5:** `@refines` contracts that violate `@cryptosafe` isolation,
    self-reference, non-strict `@approx` specs, or negative tolerance are all rejected
    fail-closed by `validateRefinesContract`. -/
theorem neg_ctrl_invalid_refines_contracts_rejected :
    let cryptosafeContract : RefinesContract :=
      { implId := 1, specId := 2, implArity := 1, specArity := 1,
        inCryptosafe := true, specIsStrict := true, absEps := 1, relNum := 0, relDen := 1 }
    let selfRefContract : RefinesContract :=
      { implId := 7, specId := 7, implArity := 1, specArity := 1,
        inCryptosafe := false, specIsStrict := true, absEps := 1, relNum := 0, relDen := 1 }
    let nonStrictSpecContract : RefinesContract :=
      { implId := 1, specId := 2, implArity := 1, specArity := 1,
        inCryptosafe := false, specIsStrict := false, absEps := 1, relNum := 0, relDen := 1 }
    let negativeEpsContract : RefinesContract :=
      { implId := 1, specId := 2, implArity := 1, specArity := 1,
        inCryptosafe := false, specIsStrict := true, absEps := -1, relNum := 0, relDen := 1 }
    validateRefinesContract cryptosafeContract = false ∧
    validateRefinesContract selfRefContract = false ∧
    validateRefinesContract nonStrictSpecContract = false ∧
    validateRefinesContract negativeEpsContract = false := by
  decide

/-- **Negative Control 6:** A tainted `LawContext` containing an explicit `Grade.axiom_` entry
    for `PropExpr.pFalse` violates `ZeroAxiomCtx` and allows `verifyProof` to return
    `some Grade.axiom_`, yet `sealZeroAxiom` still rejects it (`none`), demonstrating why
    both `ZeroAxiomCtx` and the zero-axiom sealing gate are essential. -/
theorem neg_ctrl_tainted_axiom_context_refutes_zero_axiom :
    let taintedCtx : LawContext :=
      { laws := [{ lawId := 99, prop := .pFalse, grade := .axiom_, isExplicitAxiom := true }]
        reflects := [] }
    ¬ ZeroAxiomCtx taintedCtx ∧
    verifyProof taintedCtx [] .pFalse (.use 99 0 (.const 0)) = some .axiom_ ∧
    sealZeroAxiom taintedCtx [] .pFalse (.use 99 0 (.const 0)) = none := by
  refine ⟨?_, by decide, by decide⟩
  intro hza
  have hm : ({ lawId := 99, prop := .pFalse, grade := .axiom_, isExplicitAxiom := true } : RegisteredLaw) ∈
      [{ lawId := 99, prop := .pFalse, grade := .axiom_, isExplicitAxiom := true }] := List.mem_cons_self
  have h := hza _ hm
  cases h.1

end ZedVerify.LcfProofKernelSoundnessBridge

#print axioms ZedVerify.LcfProofKernelSoundnessBridge.lcf_proof_kernel_master_soundness
