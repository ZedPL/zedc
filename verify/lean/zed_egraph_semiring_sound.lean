/-
  Wave 97 — Zero-Trust Lean 4.36 Formal Proof (`w97_lean_14_egraph_semiring`)
  Repository: ZedPL/zedc — Module: verify/lean/zed_egraph_semiring_sound.lean
  Proves soundness of algebraic e-graph semiring factorization (`a*b + a*c = a*(b + c)`,
  `a*c + b*c = (a + b)*c`, commutative cross-factorization) and congruence closure over
  arbitrary commutative semirings, verified with concrete `Nat`, `Bool`, and min-plus
  `TropicalNat` carriers, multi-step saturation traces, extraction equivalence, and a
  non-distributive negative-control counterexample.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/zed_egraph_semiring_sound.lean
-/

namespace ZedVerify.EGraphSemiringSound

/-! ## Section 1: Commutative Semiring Axioms & Concrete Carriers -/
/-- Minimal commutative semiring axioms (no additive inverses required). -/
class CommSemiring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  zero_mul : ∀ a : R, mul zero a = zero
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
section SemiringLaws
variable {R : Type} [S : CommSemiring R]
theorem add_zero (a : R) : S.add a S.zero = a := by rw [S.add_comm, S.zero_add]
theorem mul_one (a : R) : S.mul a S.one = a := by rw [S.mul_comm, S.one_mul]
theorem mul_zero (a : R) : S.mul a S.zero = S.zero := by rw [S.mul_comm, S.zero_mul]
theorem right_distrib (a b c : R) : S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  rw [S.mul_comm, S.left_distrib, S.mul_comm c a, S.mul_comm c b]
/-- Core left factorization law: `a*b + a*c = a*(b + c)`. -/
theorem factor_left (a b c : R) : S.add (S.mul a b) (S.mul a c) = S.mul a (S.add b c) :=
  (S.left_distrib a b c).symm
/-- Core right factorization law: `a*c + b*c = (a + b)*c`. -/
theorem factor_right (a b c : R) : S.add (S.mul a c) (S.mul b c) = S.mul (S.add a b) c :=
  (right_distrib a b c).symm
/-- Commutative cross-factorization: `a*b + c*a = a*(b + c)`. -/
theorem factor_cross_comm (a b c : R) : S.add (S.mul a b) (S.mul c a) = S.mul a (S.add b c) := by
  rw [S.mul_comm c a, factor_left]
/-- Four-term bilinear factorization: `(a*c + a*d) + (b*c + b*d) = (a + b)*(c + d)`. -/
theorem factor_bilinear (a b c d : R) :
    S.add (S.add (S.mul a c) (S.mul a d)) (S.add (S.mul b c) (S.mul b d)) =
      S.mul (S.add a b) (S.add c d) := by
  rw [factor_left a c d, factor_left b c d, factor_right a b (S.add c d)]

end SemiringLaws
/-- Standard `(Nat, +, *, 0, 1)` commutative semiring instance. -/
instance : CommSemiring Nat where
  zero := 0; one := 1; add := Nat.add; mul := Nat.mul
  add_assoc := Nat.add_assoc; add_comm := Nat.add_comm; zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc; mul_comm := Nat.mul_comm; one_mul := Nat.one_mul
  zero_mul := Nat.zero_mul; left_distrib := Nat.mul_add
/-- Boolean `(Bool, ||, &&, false, true)` commutative semiring instance. -/
instance : CommSemiring Bool where
  zero := false; one := true; add := or; mul := and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
/-- Min-plus tropical semiring carrier (`inf` = `+∞`, `fin n` = finite weight `n`). -/
inductive TropicalNat where
  | inf : TropicalNat
  | fin : Nat → TropicalNat
  deriving DecidableEq, Repr
def TropicalNat.tAdd : TropicalNat → TropicalNat → TropicalNat
  | .inf, y => y | x, .inf => x | .fin a, .fin b => .fin (Nat.min a b)
def TropicalNat.tMul : TropicalNat → TropicalNat → TropicalNat
  | .inf, _ => .inf | _, .inf => .inf | .fin a, .fin b => .fin (a + b)
/-- Min-plus tropical `(TropicalNat, min, +, ∞, 0)` commutative semiring instance. -/
instance : CommSemiring TropicalNat where
  zero := .inf; one := .fin 0; add := TropicalNat.tAdd; mul := TropicalNat.tMul
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [TropicalNat.tAdd, Nat.min_assoc]
  add_comm a b := by cases a <;> cases b <;> simp [TropicalNat.tAdd, Nat.min_comm]
  zero_add a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [TropicalNat.tMul, Nat.add_assoc]
  mul_comm a b := by cases a <;> cases b <;> simp [TropicalNat.tMul, Nat.add_comm]
  one_mul a := by cases a <;> simp [TropicalNat.tMul]
  zero_mul a := by cases a <;> rfl
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;> simp [TropicalNat.tAdd, TropicalNat.tMul]

/-! ## Section 2: Algebraic Expression Language & Equational Rewrite Soundness -/
/-- Algebraic semiring expression AST parameterized by variable type `V`. -/
inductive Expr (V : Type) where
  | var : V → Expr V
  | zero : Expr V
  | one : Expr V
  | add : Expr V → Expr V → Expr V
  | mul : Expr V → Expr V → Expr V
  deriving DecidableEq, Repr
/-- Denotational semantics of `Expr V` in any `CommSemiring R`. -/
def Expr.eval {V R : Type} [S : CommSemiring R] (env : V → R) : Expr V → R
  | .var v => env v | .zero => S.zero | .one => S.one
  | .add l r => S.add (l.eval env) (r.eval env)
  | .mul l r => S.mul (l.eval env) (r.eval env)
/-- Equational equivalence generated by commutative semiring laws + congruence. -/
inductive SemiringEqv {V : Type} : Expr V → Expr V → Prop where
  | refl (e : Expr V) : SemiringEqv e e
  | symm {e1 e2 : Expr V} : SemiringEqv e1 e2 → SemiringEqv e2 e1
  | trans {e1 e2 e3 : Expr V} : SemiringEqv e1 e2 → SemiringEqv e2 e3 → SemiringEqv e1 e3
  | congAdd {l1 l2 r1 r2 : Expr V} :
      SemiringEqv l1 l2 → SemiringEqv r1 r2 → SemiringEqv (.add l1 r1) (.add l2 r2)
  | congMul {l1 l2 r1 r2 : Expr V} :
      SemiringEqv l1 l2 → SemiringEqv r1 r2 → SemiringEqv (.mul l1 r1) (.mul l2 r2)
  | addAssoc (a b c : Expr V) : SemiringEqv (.add (.add a b) c) (.add a (.add b c))
  | addComm (a b : Expr V) : SemiringEqv (.add a b) (.add b a)
  | zeroAdd (a : Expr V) : SemiringEqv (.add .zero a) a
  | mulAssoc (a b c : Expr V) : SemiringEqv (.mul (.mul a b) c) (.mul a (.mul b c))
  | mulComm (a b : Expr V) : SemiringEqv (.mul a b) (.mul b a)
  | oneMul (a : Expr V) : SemiringEqv (.mul .one a) a
  | zeroMul (a : Expr V) : SemiringEqv (.mul .zero a) .zero
  | factorLeft (a b c : Expr V) : SemiringEqv (.add (.mul a b) (.mul a c)) (.mul a (.add b c))
  | factorRight (a b c : Expr V) : SemiringEqv (.add (.mul a c) (.mul b c)) (.mul (.add a b) c)
/-- Every derivation in `SemiringEqv` preserves semantics in every `CommSemiring`. -/
theorem semiringEqv_sound {V R : Type} [S : CommSemiring R] (env : V → R)
    {e1 e2 : Expr V} (h : SemiringEqv e1 e2) : e1.eval env = e2.eval env := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congAdd _ _ ihl ihr => simp [Expr.eval, ihl, ihr]
  | congMul _ _ ihl ihr => simp [Expr.eval, ihl, ihr]
  | addAssoc a b c => exact S.add_assoc (a.eval env) (b.eval env) (c.eval env)
  | addComm a b => exact S.add_comm (a.eval env) (b.eval env)
  | zeroAdd a => exact S.zero_add (a.eval env)
  | mulAssoc a b c => exact S.mul_assoc (a.eval env) (b.eval env) (c.eval env)
  | mulComm a b => exact S.mul_comm (a.eval env) (b.eval env)
  | oneMul a => exact S.one_mul (a.eval env)
  | zeroMul a => exact S.zero_mul (a.eval env)
  | factorLeft a b c => exact factor_left (a.eval env) (b.eval env) (c.eval env)
  | factorRight a b c => exact factor_right (a.eval env) (b.eval env) (c.eval env)

/-! ## Section 3: E-Graph, Union-Find Canonicalization & Congruence Closure -/
abbrev EClassId := Nat
/-- Semiring e-node whose children are e-class identifiers. -/
inductive ENode (V : Type) where
  | var : V → ENode V | zero : ENode V | one : ENode V
  | add : EClassId → EClassId → ENode V | mul : EClassId → EClassId → ENode V
  deriving DecidableEq, Repr
/-- Evaluate an e-node given a variable environment and an e-class interpretation. -/
def ENode.eval {V R : Type} [S : CommSemiring R] (env : V → R) (interp : EClassId → R) : ENode V → R
  | .var v => env v | .zero => S.zero | .one => S.one
  | .add l r => S.add (interp l) (interp r) | .mul l r => S.mul (interp l) (interp r)
/-- Apply a canonicalization map `f` to every child e-class ID of an e-node. -/
def ENode.mapId {V : Type} (f : EClassId → EClassId) : ENode V → ENode V
  | .var v => .var v | .zero => .zero | .one => .one
  | .add l r => .add (f l) (f r) | .mul l r => .mul (f l) (f r)
/-- E-graph state: union-find parent table and e-class membership list. -/
structure EGraph (V : Type) where
  parent : EClassId → EClassId
  nodes : List (EClassId × ENode V)
/-- Fuel-bounded union-find `find` operation (total and terminating). -/
def findFuel (parent : EClassId → EClassId) : Nat → EClassId → EClassId
  | 0, c => c
  | k + 1, c => let p := parent c; if p == c then c else findFuel parent k p
/-- Semantic soundness invariant: union-find links and e-nodes agree with `interp`. -/
structure EGraph.Sound {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) (g : EGraph V) : Prop where
  uf_sound : ∀ c : EClassId, interp (g.parent c) = interp c
  nodes_sound : ∀ c : EClassId, ∀ n : ENode V, (c, n) ∈ g.nodes → n.eval env interp = interp c
/-- Empty e-graph with identity union-find map. -/
def EGraph.empty {V : Type} : EGraph V := { parent := fun c => c, nodes := [] }
theorem EGraph.empty_sound {V R : Type} [CommSemiring R] (env : V → R) (interp : EClassId → R) :
    (EGraph.empty (V := V)).Sound env interp where
  uf_sound _ := rfl
  nodes_sound _ _ h := by cases h
/-- Fuel-bounded `findFuel` preserves the semantic interpretation of every e-class. -/
theorem findFuel_interp {R : Type} (parent : EClassId → EClassId) (interp : EClassId → R)
    (huf : ∀ c, interp (parent c) = interp c) : ∀ k c, interp (findFuel parent k c) = interp c
  | 0, _ => rfl
  | k + 1, c => by
      simp only [findFuel]; split
      · rfl
      · rw [findFuel_interp parent interp huf k (parent c), huf c]
/-- Canonicalizing child e-class IDs preserves e-node semantics. -/
theorem ENode.eval_mapId {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) (f : EClassId → EClassId)
    (hf : ∀ c, interp (f c) = interp c) (n : ENode V) :
    (n.mapId f).eval env interp = n.eval env interp := by
  cases n with
  | var _ | zero | one => rfl
  | add l r => simp [ENode.mapId, ENode.eval, hf l, hf r]
  | mul l r => simp [ENode.mapId, ENode.eval, hf l, hf r]
/-- Insert an e-node `n` into e-class `c`. -/
def EGraph.addNode {V : Type} (g : EGraph V) (c : EClassId) (n : ENode V) : EGraph V :=
  { g with nodes := (c, n) :: g.nodes }
theorem EGraph.addNode_sound {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp)
    {c : EClassId} {n : ENode V} (hn : n.eval env interp = interp c) :
    (g.addNode c n).Sound env interp where
  uf_sound := hg.uf_sound
  nodes_sound c' n' hmem := by
    simp only [EGraph.addNode, List.mem_cons] at hmem
    rcases hmem with hEq | hTail
    · cases hEq; exact hn
    · exact hg.nodes_sound c' n' hTail
/-- Union two e-classes by redirecting `a` to `b` in the parent map. -/
def EGraph.merge {V : Type} (g : EGraph V) (a b : EClassId) : EGraph V :=
  { g with parent := fun c => if c == a then b else g.parent c }
theorem EGraph.merge_sound {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp)
    {a b : EClassId} (hab : interp a = interp b) : (g.merge a b).Sound env interp where
  uf_sound c := by
    simp only [EGraph.merge]; split
    · next h => rw [beq_iff_eq.mp h, hab]
    · exact hg.uf_sound c
  nodes_sound := hg.nodes_sound
/-- Hashcons congruence lemma: colliding canonicalized e-nodes imply equal semantics. -/
theorem congruence_interp_eq {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp) (k : Nat)
    {c1 c2 : EClassId} {n1 n2 : ENode V}
    (h1 : (c1, n1) ∈ g.nodes) (h2 : (c2, n2) ∈ g.nodes)
    (hcanon : n1.mapId (findFuel g.parent k) = n2.mapId (findFuel g.parent k)) :
    interp c1 = interp c2 := by
  have hf := findFuel_interp g.parent interp hg.uf_sound k
  calc interp c1 = n1.eval env interp := (hg.nodes_sound c1 n1 h1).symm
    _ = (n1.mapId (findFuel g.parent k)).eval env interp := (ENode.eval_mapId env interp _ hf n1).symm
    _ = (n2.mapId (findFuel g.parent k)).eval env interp := by rw [hcanon]
    _ = n2.eval env interp := ENode.eval_mapId env interp _ hf n2
    _ = interp c2 := hg.nodes_sound c2 n2 h2
/-- Merging two congruent e-classes during hashcons rebuild preserves `EGraph.Sound`. -/
theorem congruence_merge_sound {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp) (k : Nat)
    {c1 c2 : EClassId} {n1 n2 : ENode V}
    (h1 : (c1, n1) ∈ g.nodes) (h2 : (c2, n2) ∈ g.nodes)
    (hcanon : n1.mapId (findFuel g.parent k) = n2.mapId (findFuel g.parent k)) :
    (g.merge c1 c2).Sound env interp :=
  EGraph.merge_sound env interp hg (congruence_interp_eq env interp hg k h1 h2 hcanon)
/-- Fold a worklist of congruence merges over an e-graph. -/
def EGraph.rebuildPairs {V : Type} (g : EGraph V) : List (EClassId × EClassId) → EGraph V
  | [] => g | (a, b) :: rest => (g.merge a b).rebuildPairs rest
private theorem rebuildPairs_sound_of_eq {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) :
    ∀ (pairs : List (EClassId × EClassId)) (g : EGraph V),
      g.Sound env interp → (∀ p ∈ pairs, interp p.1 = interp p.2) →
      (g.rebuildPairs pairs).Sound env interp
  | [], _, hg, _ => hg
  | (a, b) :: rest, g, hg, heq =>
      rebuildPairs_sound_of_eq env interp rest (g.merge a b)
        (EGraph.merge_sound env interp hg (heq (a, b) (List.mem_cons_self ..)))
        (fun p hp => heq p (List.mem_cons_of_mem _ hp))
/-- Every worklist of canonically colliding pairs preserves `EGraph.Sound`. -/
theorem EGraph.rebuildPairs_sound {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) (k : Nat)
    (pairs : List (EClassId × EClassId)) (g : EGraph V) (hg : g.Sound env interp)
    (hvalid : ∀ p ∈ pairs, ∃ n1 n2, (p.1, n1) ∈ g.nodes ∧ (p.2, n2) ∈ g.nodes ∧
      n1.mapId (findFuel g.parent k) = n2.mapId (findFuel g.parent k)) :
    (g.rebuildPairs pairs).Sound env interp := by
  refine rebuildPairs_sound_of_eq env interp pairs g hg (fun p hp => ?_)
  rcases hvalid p hp with ⟨n1, n2, h1, h2, hcanon⟩
  exact congruence_interp_eq env interp hg k h1 h2 hcanon

/-! ## Section 4: E-Graph Semiring Factorization & Multi-Step Saturation Soundness -/
/-- Witness that `c_sum` matches `a*b + a'*c` with `find a = find a'` and `c_fact` is `a*(b + c)`. -/
theorem egraph_factor_left_interp_eq {V R : Type} [S : CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp) (k : Nat)
    {c_sum c_ab c_ac c_bc c_fact a a' b c : EClassId}
    (h_sum : (c_sum, .add c_ab c_ac) ∈ g.nodes) (h_ab : (c_ab, .mul a b) ∈ g.nodes)
    (h_ac : (c_ac, .mul a' c) ∈ g.nodes) (h_eqa : findFuel g.parent k a = findFuel g.parent k a')
    (h_bc : (c_bc, .add b c) ∈ g.nodes) (h_fact : (c_fact, .mul a c_bc) ∈ g.nodes) :
    interp c_sum = interp c_fact := by
  have ha : interp a = interp a' := by
    rw [← findFuel_interp g.parent interp hg.uf_sound k a, h_eqa,
        findFuel_interp g.parent interp hg.uf_sound k a']
  have hsum := hg.nodes_sound c_sum (.add c_ab c_ac) h_sum
  have hab := hg.nodes_sound c_ab (.mul a b) h_ab
  have hac := hg.nodes_sound c_ac (.mul a' c) h_ac
  have hbc := hg.nodes_sound c_bc (.add b c) h_bc
  have hfact := hg.nodes_sound c_fact (.mul a c_bc) h_fact
  simp only [ENode.eval] at hsum hab hac hbc hfact
  rw [← hsum, ← hab, ← hac, ← ha, factor_left, hbc, hfact]
/-- Applying left factorization (`a*b + a*c -> a*(b + c)`) preserves `EGraph.Sound`. -/
theorem egraph_factor_left_apply_sound {V R : Type} [S : CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp) (k : Nat)
    {c_sum c_ab c_ac c_bc c_fact a a' b c : EClassId}
    (h_sum : (c_sum, .add c_ab c_ac) ∈ g.nodes) (h_ab : (c_ab, .mul a b) ∈ g.nodes)
    (h_ac : (c_ac, .mul a' c) ∈ g.nodes) (h_eqa : findFuel g.parent k a = findFuel g.parent k a')
    (h_bc_interp : S.add (interp b) (interp c) = interp c_bc)
    (h_fact_interp : S.mul (interp a) (interp c_bc) = interp c_fact) :
    (((g.addNode c_bc (.add b c)).addNode c_fact (.mul a c_bc)).merge c_sum c_fact).Sound
      env interp := by
  have hg1 := EGraph.addNode_sound env interp hg (c := c_bc) (n := .add b c) h_bc_interp
  have hg2 := EGraph.addNode_sound env interp hg1 (c := c_fact) (n := .mul a c_bc) h_fact_interp
  have heq := egraph_factor_left_interp_eq env interp hg2 k
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h_sum))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h_ab))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h_ac))
    h_eqa (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact EGraph.merge_sound env interp hg2 heq
/-- Right factorization witness in an e-graph: `a*c + b*c' = (a + b)*c` when `find c = find c'`. -/
theorem egraph_factor_right_interp_eq {V R : Type} [S : CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp) (k : Nat)
    {c_sum c_ac c_bc c_ab c_fact a b c c' : EClassId}
    (h_sum : (c_sum, .add c_ac c_bc) ∈ g.nodes) (h_ac : (c_ac, .mul a c) ∈ g.nodes)
    (h_bc : (c_bc, .mul b c') ∈ g.nodes) (h_eqc : findFuel g.parent k c = findFuel g.parent k c')
    (h_ab : (c_ab, .add a b) ∈ g.nodes) (h_fact : (c_fact, .mul c_ab c) ∈ g.nodes) :
    interp c_sum = interp c_fact := by
  have hc : interp c = interp c' := by
    rw [← findFuel_interp g.parent interp hg.uf_sound k c, h_eqc,
        findFuel_interp g.parent interp hg.uf_sound k c']
  have hsum := hg.nodes_sound c_sum (.add c_ac c_bc) h_sum
  have hac := hg.nodes_sound c_ac (.mul a c) h_ac
  have hbc := hg.nodes_sound c_bc (.mul b c') h_bc
  have hab := hg.nodes_sound c_ab (.add a b) h_ab
  have hfact := hg.nodes_sound c_fact (.mul c_ab c) h_fact
  simp only [ENode.eval] at hsum hac hbc hab hfact
  rw [← hsum, ← hac, ← hbc, ← hc, factor_right, hab, hfact]
/-- Commutative cross-factorization in an e-graph: `a*b + c*a' = a*(b + c)`. -/
theorem egraph_factor_cross_interp_eq {V R : Type} [S : CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp) (k : Nat)
    {c_sum c_ab c_ca c_bc c_fact a a' b c : EClassId}
    (h_sum : (c_sum, .add c_ab c_ca) ∈ g.nodes) (h_ab : (c_ab, .mul a b) ∈ g.nodes)
    (h_ca : (c_ca, .mul c a') ∈ g.nodes) (h_eqa : findFuel g.parent k a = findFuel g.parent k a')
    (h_bc : (c_bc, .add b c) ∈ g.nodes) (h_fact : (c_fact, .mul a c_bc) ∈ g.nodes) :
    interp c_sum = interp c_fact := by
  have ha : interp a = interp a' := by
    rw [← findFuel_interp g.parent interp hg.uf_sound k a, h_eqa,
        findFuel_interp g.parent interp hg.uf_sound k a']
  have hsum := hg.nodes_sound c_sum (.add c_ab c_ca) h_sum
  have hab := hg.nodes_sound c_ab (.mul a b) h_ab
  have hca := hg.nodes_sound c_ca (.mul c a') h_ca
  have hbc := hg.nodes_sound c_bc (.add b c) h_bc
  have hfact := hg.nodes_sound c_fact (.mul a c_bc) h_fact
  simp only [ENode.eval] at hsum hab hca hbc hfact
  rw [← hsum, ← hab, ← hca, ← ha, factor_cross_comm, hbc, hfact]
/-- Validated saturation transition combining insertion, factorization, and congruence closure. -/
inductive SatStep {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) : EGraph V → EGraph V → Prop where
  | addNode {g : EGraph V} {c : EClassId} {n : ENode V} :
      n.eval env interp = interp c → SatStep env interp g (g.addNode c n)
  | factorLeft {g : EGraph V} (k : Nat) {c_sum c_ab c_ac c_bc c_fact a a' b c : EClassId} :
      (c_sum, .add c_ab c_ac) ∈ g.nodes → (c_ab, .mul a b) ∈ g.nodes →
      (c_ac, .mul a' c) ∈ g.nodes → findFuel g.parent k a = findFuel g.parent k a' →
      (c_bc, .add b c) ∈ g.nodes → (c_fact, .mul a c_bc) ∈ g.nodes →
      SatStep env interp g (g.merge c_sum c_fact)
  | factorRight {g : EGraph V} (k : Nat) {c_sum c_ac c_bc c_ab c_fact a b c c' : EClassId} :
      (c_sum, .add c_ac c_bc) ∈ g.nodes → (c_ac, .mul a c) ∈ g.nodes →
      (c_bc, .mul b c') ∈ g.nodes → findFuel g.parent k c = findFuel g.parent k c' →
      (c_ab, .add a b) ∈ g.nodes → (c_fact, .mul c_ab c) ∈ g.nodes →
      SatStep env interp g (g.merge c_sum c_fact)
  | congruence {g : EGraph V} (k : Nat) {c1 c2 : EClassId} {n1 n2 : ENode V} :
      (c1, n1) ∈ g.nodes → (c2, n2) ∈ g.nodes →
      n1.mapId (findFuel g.parent k) = n2.mapId (findFuel g.parent k) →
      SatStep env interp g (g.merge c1 c2)
/-- Reflexive-transitive closure of saturation steps. -/
inductive SatStar {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) : EGraph V → EGraph V → Prop where
  | refl (g : EGraph V) : SatStar env interp g g
  | step {g1 g2 g3 : EGraph V} :
      SatStep env interp g1 g2 → SatStar env interp g2 g3 → SatStar env interp g1 g3
/-- Single-step saturation soundness. -/
theorem satStep_sound {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g1 g2 : EGraph V}
    (hg1 : g1.Sound env interp) (hstep : SatStep env interp g1 g2) : g2.Sound env interp := by
  cases hstep with
  | addNode hn => exact EGraph.addNode_sound env interp hg1 hn
  | factorLeft k h_sum h_ab h_ac h_eqa h_bc h_fact =>
      exact EGraph.merge_sound env interp hg1
        (egraph_factor_left_interp_eq env interp hg1 k h_sum h_ab h_ac h_eqa h_bc h_fact)
  | factorRight k h_sum h_ac h_bc h_eqc h_ab h_fact =>
      exact EGraph.merge_sound env interp hg1
        (egraph_factor_right_interp_eq env interp hg1 k h_sum h_ac h_bc h_eqc h_ab h_fact)
  | congruence k h1 h2 hcanon => exact congruence_merge_sound env interp hg1 k h1 h2 hcanon
/-- Multi-step equality saturation + congruence closure preserves `EGraph.Sound`. -/
theorem satStar_sound {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g1 g2 : EGraph V}
    (hg1 : g1.Sound env interp) (hstar : SatStar env interp g1 g2) : g2.Sound env interp := by
  induction hstar with
  | refl _ => exact hg1
  | step hstep _ ih => exact ih (satStep_sound env interp hg1 hstep)

/-! ## Section 5: Extraction Soundness & Non-Distributive Negative Control -/
/-- Expression `e` is extractable from e-class `c` in `g` (modulo union-find links). -/
inductive Extracts {V : Type} (g : EGraph V) : EClassId → Expr V → Prop where
  | var {c : EClassId} {v : V} : (c, .var v) ∈ g.nodes → Extracts g c (.var v)
  | zero {c : EClassId} : (c, .zero) ∈ g.nodes → Extracts g c .zero
  | one {c : EClassId} : (c, .one) ∈ g.nodes → Extracts g c .one
  | add {c l r : EClassId} {el er : Expr V} :
      (c, .add l r) ∈ g.nodes → Extracts g l el → Extracts g r er → Extracts g c (.add el er)
  | mul {c l r : EClassId} {el er : Expr V} :
      (c, .mul l r) ∈ g.nodes → Extracts g l el → Extracts g r er → Extracts g c (.mul el er)
  | ufFwd {c : EClassId} {e : Expr V} : Extracts g (g.parent c) e → Extracts g c e
  | ufBwd {c : EClassId} {e : Expr V} : Extracts g c e → Extracts g (g.parent c) e
/-- Fundamental extraction soundness: every extracted expression evaluates to `interp c`. -/
theorem extracts_sound {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp)
    {c : EClassId} {e : Expr V} (hext : Extracts g c e) : e.eval env = interp c := by
  induction hext with
  | var h | zero h | one h => exact hg.nodes_sound _ _ h
  | add h _ _ ihl ihr =>
      have hn := hg.nodes_sound _ _ h; simp only [Expr.eval, ENode.eval] at hn ⊢; rw [ihl, ihr, hn]
  | mul h _ _ ihl ihr =>
      have hn := hg.nodes_sound _ _ h; simp only [Expr.eval, ENode.eval] at hn ⊢; rw [ihl, ihr, hn]
  | ufFwd _ ih => rw [ih, hg.uf_sound]
  | ufBwd _ ih => rw [ih, (hg.uf_sound _).symm]
/-- Any two expressions extracted from canonically equivalent e-classes are semantically equal. -/
theorem egraph_extract_equiv {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g : EGraph V} (hg : g.Sound env interp) (k : Nat)
    {c1 c2 : EClassId} {e1 e2 : Expr V} (h1 : Extracts g c1 e1) (h2 : Extracts g c2 e2)
    (heq : findFuel g.parent k c1 = findFuel g.parent k c2) : e1.eval env = e2.eval env := by
  have hc1 := findFuel_interp g.parent interp hg.uf_sound k c1
  have hc2 := findFuel_interp g.parent interp hg.uf_sound k c2
  rw [extracts_sound env interp hg h1, extracts_sound env interp hg h2, ← hc1, heq, hc2]
/-- End-to-end saturation + extraction equivalence theorem. -/
theorem egraph_sat_extract_sound {V R : Type} [CommSemiring R]
    (env : V → R) (interp : EClassId → R) {g0 g1 : EGraph V}
    (hg0 : g0.Sound env interp) (hsat : SatStar env interp g0 g1) (k : Nat)
    {c1 c2 : EClassId} {e1 e2 : Expr V} (h1 : Extracts g1 c1 e1) (h2 : Extracts g1 c2 e2)
    (heq : findFuel g1.parent k c1 = findFuel g1.parent k c2) : e1.eval env = e2.eval env :=
  egraph_extract_equiv env interp (satStar_sound env interp hg0 hsat) k h1 h2 heq
/-- Negative control: without distributivity, `a*b + a*c = a*(b + c)` is UNSOUND. -/
def badAdd (x y : Nat) : Nat := x + y + 1
theorem badAdd_assoc (x y z : Nat) : badAdd (badAdd x y) z = badAdd x (badAdd y z) := by
  simp only [badAdd]; omega
theorem badAdd_comm (x y : Nat) : badAdd x y = badAdd y x := by
  simp only [badAdd]; omega
theorem factor_left_unsound_without_distrib :
    ∃ a b c : Nat, badAdd (a * b) (a * c) ≠ a * badAdd b c :=
  ⟨2, 0, 0, by decide⟩

end ZedVerify.EGraphSemiringSound
