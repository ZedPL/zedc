/-
  Wave 65 — Algebraic Soundness of Considine Graph Computation Semiring Adjoints
  and Free Monoidal Category Laws Licensing Dataflow Operator Fusion in Zed
  (`verify/lean/GraphComputationSemiringAdjointSound.lean`).
  1. `CSemiring` (`Nat`, `Bool`, `MinPlus`), `Wire` shapes, `wSum` (Fubini & Kronecker).
  2. `LinMap` symmetric monoidal dagger category laws & adjointness `⟨f v, w⟩ = ⟨v, f† w⟩`.
  3. Free monoidal dagger IR (`DagOp`), `pushAdj`, and `fuseOp` fusion soundness.
  4. Negative controls (CE1–CE4), multi-semiring witness (PW1), and Master Theorem.
  Pure Lean 4 `Init`, zero trust (`lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.GraphComputationSemiringAdjointSound

/-! === SECTION 1: COMMUTATIVE SEMIRINGS, WIRE SHAPES & FINITE CONTRACTION === -/

/-- Commutative semiring `(R, 0, 1, +, *)`. -/
class CSemiring (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a : R, mul zero a = zero
  mul_zero : ∀ a : R, mul a zero = zero

instance : CSemiring Nat where
  zero := 0; one := 1; add := Nat.add; mul := Nat.mul
  add_assoc := Nat.add_assoc; zero_add := Nat.zero_add; add_zero := Nat.add_zero
  add_comm := Nat.add_comm; mul_assoc := Nat.mul_assoc; one_mul := Nat.one_mul
  mul_one := Nat.mul_one; mul_comm := Nat.mul_comm; left_distrib := Nat.left_distrib
  right_distrib := Nat.right_distrib; zero_mul := Nat.zero_mul; mul_zero := Nat.mul_zero

instance : CSemiring Bool where
  zero := false; one := true; add := or; mul := and
  add_assoc := Bool.or_assoc; zero_add := Bool.false_or; add_zero := Bool.or_false
  add_comm := Bool.or_comm; mul_assoc := Bool.and_assoc; one_mul := Bool.true_and
  mul_one := Bool.and_true; mul_comm := Bool.and_comm
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul := Bool.false_and; mul_zero := Bool.and_false

/-- Tropical Min-Plus semiring `(Nat ∪ {∞}, ∞, 0, min, +)` for shortest-path graphs. -/
inductive MinPlus where | inf | fin (n : Nat) deriving DecidableEq, Repr
def MinPlus.add : MinPlus → MinPlus → MinPlus
  | .inf, b => b | a, .inf => a | .fin a, .fin b => .fin (Nat.min a b)
def MinPlus.mul : MinPlus → MinPlus → MinPlus
  | .inf, _ => .inf | _, .inf => .inf | .fin a, .fin b => .fin (a + b)

instance : CSemiring MinPlus where
  zero := .inf; one := .fin 0; add := MinPlus.add; mul := MinPlus.mul
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp only [MinPlus.add, MinPlus.fin.injEq, Nat.min_def]
    repeat' split
    all_goals omega
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by
    cases a <;> cases b <;> simp only [MinPlus.add, MinPlus.fin.injEq, Nat.min_def]
    split <;> split <;> omega
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp only [MinPlus.mul, Nat.add_assoc]
  one_mul a := by cases a <;> simp [MinPlus.mul]
  mul_one a := by cases a <;> simp [MinPlus.mul]
  mul_comm a b := by cases a <;> cases b <;> simp only [MinPlus.mul, Nat.add_comm]
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      simp only [MinPlus.add, MinPlus.mul, MinPlus.fin.injEq, Nat.min_def]
    repeat' split
    all_goals omega
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      simp only [MinPlus.add, MinPlus.mul, MinPlus.fin.injEq, Nat.min_def]
    repeat' split
    all_goals omega
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

/-- Objects of the free monoidal dataflow category: port wire shapes. -/
inductive Wire where | unit | dim (n : Nat) | prod (a b : Wire) deriving DecidableEq, Repr
@[reducible] def Idx : Wire → Type
  | .unit => Unit | .dim n => Fin n | .prod a b => Idx a × Idx b

instance instDecEqIdx : (w : Wire) → DecidableEq (Idx w)
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .dim n => inferInstanceAs (DecidableEq (Fin n))
  | .prod a b =>
    letI := instDecEqIdx a; letI := instDecEqIdx b
    inferInstanceAs (DecidableEq (Idx a × Idx b))

section Contraction
variable {R : Type u} [CSemiring R]

private theorem add_swap4 (a b c d : R) :
    CSemiring.add (CSemiring.add a b) (CSemiring.add c d) =
    CSemiring.add (CSemiring.add a c) (CSemiring.add b d) := by
  rw [CSemiring.add_assoc, ← CSemiring.add_assoc b c d, CSemiring.add_comm b c,
      CSemiring.add_assoc c b d, ← CSemiring.add_assoc]
private theorem mul_swap4 (a b c d : R) :
    CSemiring.mul (CSemiring.mul a b) (CSemiring.mul c d) =
    CSemiring.mul (CSemiring.mul a c) (CSemiring.mul b d) := by
  rw [CSemiring.mul_assoc, ← CSemiring.mul_assoc b c d, CSemiring.mul_comm b c,
      CSemiring.mul_assoc c b d, ← CSemiring.mul_assoc]

def finSum : (n : Nat) → (Fin n → R) → R
  | 0, _ => CSemiring.zero
  | n + 1, f => CSemiring.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : finSum n f = finSum n g := by
  induction n with | zero => rfl | succ n ih => simp only [finSum]; rw [ih (fun i => h _), h _]
theorem finSum_zero (n : Nat) : finSum n (fun _ => (CSemiring.zero : R)) = CSemiring.zero := by
  induction n with | zero => rfl | succ n ih => simp only [finSum]; rw [ih, CSemiring.zero_add]
theorem finSum_add (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => CSemiring.add (f i) (g i)) = CSemiring.add (finSum n f) (finSum n g) := by
  induction n with
  | zero => simp only [finSum, CSemiring.zero_add]
  | succ n ih => simp only [finSum]; rw [ih (fun _ => _) (fun _ => _)]; exact add_swap4 _ _ _ _
theorem finSum_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    CSemiring.mul c (finSum n f) = finSum n (fun i => CSemiring.mul c (f i)) := by
  induction n with
  | zero => simp only [finSum, CSemiring.mul_zero]
  | succ n ih => simp only [finSum]; rw [CSemiring.left_distrib, ih]
theorem finSum_delta {n : Nat} (k : Fin n) (v : R) :
    finSum n (fun i => if i = k then v else CSemiring.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    cases k using Fin.lastCases with
    | last =>
      have h0 : finSum n (fun i : Fin n =>
          if i.castSucc = Fin.last n then v else CSemiring.zero) = CSemiring.zero := by
        rw [finSum_congr (g := fun _ => CSemiring.zero) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := fun hc => Nat.ne_of_lt i.isLt (congrArg Fin.val hc)
          simp [hne])]; exact finSum_zero n
      rw [h0]; simp [CSemiring.zero_add]
    | cast k' =>
      have hneL : Fin.last n ≠ k'.castSucc := fun hc => Nat.ne_of_lt k'.isLt (congrArg Fin.val hc.symm)
      have hsub : finSum n (fun i : Fin n =>
          if i.castSucc = k'.castSucc then v else CSemiring.zero) = v := by
        rw [finSum_congr (g := fun i : Fin n => if i = k' then v else CSemiring.zero) (fun i => by
          by_cases h : i = k'
          · subst h; simp
          · have hne : i.castSucc ≠ k'.castSucc := fun hc => h (Fin.castSucc_inj.mp hc); simp [h, hne])]
        exact ih k'
      rw [hsub]; simp [hneL, CSemiring.add_zero]

/-- Finite contraction over an arbitrary `Wire` shape. -/
def wSum : (w : Wire) → (Idx w → R) → R
  | .unit, f => f () | .dim n, f => finSum n f
  | .prod a b, f => wSum a (fun i => wSum b (fun j => f (i, j)))

theorem wSum_congr {w : Wire} {f g : Idx w → R} (h : ∀ x, f x = g x) : wSum w f = wSum w g := by
  induction w with
  | unit => exact h () | dim _ => exact finSum_congr h
  | prod _ _ iha ihb => exact iha (fun i => ihb (fun j => h (i, j)))
theorem wSum_zero (w : Wire) : wSum w (fun _ => (CSemiring.zero : R)) = CSemiring.zero := by
  induction w with
  | unit => rfl | dim n => exact finSum_zero n
  | prod _ _ iha ihb => simp only [wSum]; rw [wSum_congr (fun _ => ihb)]; exact iha
theorem wSum_add (w : Wire) (f g : Idx w → R) :
    wSum w (fun x => CSemiring.add (f x) (g x)) = CSemiring.add (wSum w f) (wSum w g) := by
  induction w with
  | unit => rfl | dim n => exact finSum_add n f g
  | prod _ _ iha ihb =>
    simp only [wSum]; rw [wSum_congr (fun i => ihb (fun j => f (i, j)) (fun j => g (i, j)))]; exact iha _ _
theorem wSum_mul_left (w : Wire) (c : R) (f : Idx w → R) :
    CSemiring.mul c (wSum w f) = wSum w (fun x => CSemiring.mul c (f x)) := by
  induction w with
  | unit => rfl | dim n => exact finSum_mul_left n c f
  | prod _ _ iha ihb => simp only [wSum]; rw [iha]; exact wSum_congr (fun i => ihb (fun j => f (i, j)))
theorem wSum_mul_right (w : Wire) (f : Idx w → R) (c : R) :
    CSemiring.mul (wSum w f) c = wSum w (fun x => CSemiring.mul (f x) c) := by
  rw [CSemiring.mul_comm, wSum_mul_left]; exact wSum_congr (fun _ => CSemiring.mul_comm _ _)
private theorem finSum_wSum_comm (n : Nat) (w2 : Wire) (f : Fin n → Idx w2 → R) :
    finSum n (fun i => wSum w2 (fun y => f i y)) = wSum w2 (fun y => finSum n (fun i => f i y)) := by
  induction n with
  | zero => simp only [finSum]; exact (wSum_zero w2).symm
  | succ n ih => simp only [finSum]; rw [ih (fun i y => f i.castSucc y), ← wSum_add w2]
/-- Fubini interchange for nested `wSum` contractions over any two `Wire` shapes. -/
theorem wSum_comm (w1 w2 : Wire) (f : Idx w1 → Idx w2 → R) :
    wSum w1 (fun x => wSum w2 (fun y => f x y)) = wSum w2 (fun y => wSum w1 (fun x => f x y)) := by
  induction w1 with
  | unit => rfl | dim n => exact finSum_wSum_comm n w2 f
  | prod _ b iha ihb =>
    simp only [wSum]; rw [wSum_congr (fun i => ihb (fun j y => f (i, j) y))]
    exact iha (fun i y => wSum b (fun j => f (i, j) y))
/-- Kronecker delta collapse over any `Wire` shape. -/
theorem wSum_delta {w : Wire} (k : Idx w) (v : R) :
    wSum w (fun x => if x = k then v else CSemiring.zero) = v := by
  induction w with
  | unit => cases k; simp [wSum]
  | dim _ => exact finSum_delta k v
  | prod a b iha ihb =>
    rcases k with ⟨k1, k2⟩; simp only [wSum]
    rw [wSum_congr (g := fun i => if i = k1 then v else CSemiring.zero)]
    · exact iha k1
    · intro i; by_cases hi : i = k1
      · subst hi; simp only [↓reduceIte]
        rw [wSum_congr (g := fun j => if j = k2 then v else CSemiring.zero)
          (fun j => by by_cases hj : j = k2 <;> simp [hj])]; exact ihb k2
      · simp only [hi, ↓reduceIte]
        rw [wSum_congr (g := fun _ => CSemiring.zero) (fun _ => by simp [hi])]; exact wSum_zero b
end Contraction

/-! === SECTION 2: SEMIRING LINEAR MAPS, ADJOINTS & MONOIDAL DAGGER LAWS === -/

abbrev LinMap (R : Type u) (a b : Wire) := Idx b → Idx a → R
def linAdj {R : Type u} {a b : Wire} (f : LinMap R a b) : LinMap R b a := fun x y => f y x
theorem linAdj_invol {R : Type u} {a b : Wire} (f : LinMap R a b) : linAdj (linAdj f) = f := rfl

section MonoidalDagger
variable {R : Type u} [CSemiring R]

def linId (a : Wire) : LinMap R a a := fun y x => if y = x then CSemiring.one else CSemiring.zero
def linComp {a b c : Wire} (g : LinMap R b c) (f : LinMap R a b) : LinMap R a c :=
  fun z x => wSum b (fun y => CSemiring.mul (g z y) (f y x))
def linTensor {a b c d : Wire} (f : LinMap R a b) (g : LinMap R c d) :
    LinMap R (.prod a c) (.prod b d) := fun y x => CSemiring.mul (f y.1 x.1) (g y.2 x.2)
def linSwap (a b : Wire) : LinMap R (.prod a b) (.prod b a) :=
  fun y x => if y = (x.2, x.1) then CSemiring.one else CSemiring.zero
def linApply {a b : Wire} (f : LinMap R a b) (v : Idx a → R) : Idx b → R :=
  fun y => wSum a (fun x => CSemiring.mul (f y x) (v x))
def linInner {a : Wire} (u v : Idx a → R) : R := wSum a (fun x => CSemiring.mul (u x) (v x))

/-- **Fundamental Semiring Adjointness Theorem**: `⟨f v, w⟩ = ⟨v, f† w⟩`. -/
theorem linInner_adjoint {a b : Wire} (f : LinMap R a b) (v : Idx a → R) (w : Idx b → R) :
    linInner (linApply f v) w = linInner v (linApply (linAdj f) w) := by
  unfold linInner linApply linAdj; simp only [wSum_mul_right, wSum_mul_left]; rw [wSum_comm b a]
  exact wSum_congr (fun x => wSum_congr (fun y => by
    rw [CSemiring.mul_assoc, CSemiring.mul_comm (v x) (w y), ← CSemiring.mul_assoc,
        CSemiring.mul_comm (CSemiring.mul (f y x) (w y)) (v x)]))
theorem linComp_id_left {a b : Wire} (f : LinMap R a b) : linComp (linId b) f = f := by
  funext y x; unfold linComp linId
  rw [wSum_congr (g := fun y' => if y' = y then f y x else CSemiring.zero) (fun y' => by
    by_cases h : y = y'
    · subst h; simp [CSemiring.one_mul]
    · have h' : y' ≠ y := fun hc => h hc.symm; simp [h, h', CSemiring.zero_mul])]
  exact wSum_delta y (f y x)
theorem linComp_id_right {a b : Wire} (f : LinMap R a b) : linComp f (linId a) = f := by
  funext y x; unfold linComp linId
  rw [wSum_congr (g := fun x' => if x' = x then f y x else CSemiring.zero) (fun x' => by
    by_cases h : x' = x
    · subst h; simp [CSemiring.mul_one]
    · simp [h, CSemiring.mul_zero])]
  exact wSum_delta x (f y x)
theorem linComp_assoc {a b c d : Wire} (h : LinMap R c d) (g : LinMap R b c) (f : LinMap R a b) :
    linComp (linComp h g) f = linComp h (linComp g f) := by
  funext w x; unfold linComp; simp only [wSum_mul_right, wSum_mul_left]; rw [wSum_comm b c]
  exact wSum_congr (fun _ => wSum_congr (fun _ => CSemiring.mul_assoc _ _ _))
/-- **Monoidal Interchange Law**: `(g1 ⊗ g2) ∘ (f1 ⊗ f2) = (g1 ∘ f1) ⊗ (g2 ∘ f2)`. -/
theorem linTensor_interchange {a1 b1 c1 a2 b2 c2 : Wire}
    (f1 : LinMap R a1 b1) (g1 : LinMap R b1 c1) (f2 : LinMap R a2 b2) (g2 : LinMap R b2 c2) :
    linComp (linTensor g1 g2) (linTensor f1 f2) = linTensor (linComp g1 f1) (linComp g2 f2) := by
  funext z x; unfold linComp linTensor; simp only [wSum]
  rw [wSum_congr (fun _ => wSum_congr (fun _ => mul_swap4 _ _ _ _)),
      wSum_congr (fun _ => (wSum_mul_left b2 _ _).symm), ← wSum_mul_right b1]
theorem linTensor_id (a b : Wire) :
    linTensor (linId a) (linId b) = (linId (.prod a b) : LinMap R _ _) := by
  funext y x; rcases y with ⟨y1, y2⟩; rcases x with ⟨x1, x2⟩; unfold linTensor linId
  by_cases h1 : y1 = x1 <;> by_cases h2 : y2 = x2 <;>
    simp [h1, h2, CSemiring.one_mul, CSemiring.zero_mul, CSemiring.mul_zero]
theorem linSwap_invol (a b : Wire) :
    linComp (linSwap b a) (linSwap a b) = (linId (.prod a b) : LinMap R _ _) := by
  funext z x; rcases z with ⟨z1, z2⟩; rcases x with ⟨x1, x2⟩; unfold linComp linSwap linId
  let res : R := if (z1, z2) = (x1, x2) then CSemiring.one else CSemiring.zero
  rw [wSum_congr (g := fun y => if y = (x2, x1) then res else CSemiring.zero)]
  · exact wSum_delta (w := .prod b a) (x2, x1) res
  · intro y; rcases y with ⟨y1, y2⟩
    by_cases hy : (y1, y2) = (x2, x1)
    · rcases Prod.mk.inj hy with ⟨rfl, rfl⟩; simp [res, CSemiring.mul_one]
    · simp [hy, CSemiring.mul_zero]
theorem linAdj_id (a : Wire) : linAdj (linId a) = (linId a : LinMap R a a) := by
  funext y x; unfold linAdj linId
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := fun hc => h hc.symm; simp [h, h']
theorem linAdj_swap (a b : Wire) : linAdj (linSwap a b) = (linSwap b a : LinMap R _ _) := by
  funext y x; rcases y with ⟨y1, y2⟩; rcases x with ⟨x1, x2⟩; unfold linAdj linSwap
  by_cases h : (x1, x2) = (y2, y1)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · have h' : (y1, y2) ≠ (x2, x1) := fun hc => by rcases Prod.mk.inj hc with ⟨rfl, rfl⟩; exact h rfl
    simp [h, h']
/-- **Contravariant Adjoint Composition**: `(g ∘ f)† = f† ∘ g†`. -/
theorem linAdj_comp {a b c : Wire} (g : LinMap R b c) (f : LinMap R a b) :
    linAdj (linComp g f) = linComp (linAdj f) (linAdj g) := by
  funext x z; unfold linAdj linComp; exact wSum_congr (fun _ => CSemiring.mul_comm _ _)
/-- **Monoidal Dagger Compatibility**: `(f ⊗ g)† = f† ⊗ g†`. -/
theorem linAdj_tensor {a b c d : Wire} (f : LinMap R a b) (g : LinMap R c d) :
    linAdj (linTensor f g) = linTensor (linAdj f) (linAdj g) := rfl
end MonoidalDagger

/-! === SECTION 3: FREE MONOIDAL DAGGER DATAFLOW IR & OPERATOR FUSION === -/

inductive DagOp (R : Type u) : Wire → Wire → Type u where
  | id (a : Wire) : DagOp R a a
  | prim {a b : Wire} (k : LinMap R a b) : DagOp R a b
  | seq {a b c : Wire} (f : DagOp R a b) (g : DagOp R b c) : DagOp R a c
  | par {a b c d : Wire} (f : DagOp R a b) (g : DagOp R c d) : DagOp R (.prod a c) (.prod b d)
  | swap (a b : Wire) : DagOp R (.prod a b) (.prod b a)
  | adj {a b : Wire} (f : DagOp R a b) : DagOp R b a

section Fusion
variable {R : Type u} [CSemiring R]

def evalOp : DagOp R a b → LinMap R a b
  | .id a => linId a | .prim k => k | .seq f g => linComp (evalOp g) (evalOp f)
  | .par f g => linTensor (evalOp f) (evalOp g) | .swap a b => linSwap a b
  | .adj f => linAdj (evalOp f)
def opCount : DagOp R a b → Nat
  | .id _ | .prim _ | .swap _ _ => 1 | .adj f => 1 + opCount f
  | .seq f g => 1 + opCount f + opCount g | .par f g => 1 + opCount f + opCount g
def pushAdj : DagOp R a b → DagOp R b a
  | .id a => .id a | .prim k => .prim (linAdj k) | .seq f g => .seq (pushAdj g) (pushAdj f)
  | .par f g => .par (pushAdj f) (pushAdj g) | .swap a b => .swap b a | .adj f => f
theorem evalOp_pushAdj {a b : Wire} (op : DagOp R a b) : evalOp (pushAdj op) = linAdj (evalOp op) := by
  induction op with
  | id a => exact (linAdj_id a).symm
  | prim _ => rfl
  | seq _ _ ihf ihg => simp only [pushAdj, evalOp, ihf, ihg, linAdj_comp]
  | par _ _ ihf ihg => simp only [pushAdj, evalOp, ihf, ihg, linAdj_tensor]
  | swap a b => exact (linAdj_swap a b).symm
  | adj _ _ => rfl
def fuseSeq : DagOp R a b → DagOp R b c → DagOp R a c
  | .id _, g => g | f, .id _ => f | .prim k1, .prim k2 => .prim (linComp k2 k1)
  | .swap a b, .swap _ _ => .id (.prod a b)
  | .par f1 g1, .par f2 g2 => .par (fuseSeq f1 f2) (fuseSeq g1 g2) | f, g => .seq f g
theorem evalOp_fuseSeq {a b c : Wire} (f : DagOp R a b) (g : DagOp R b c) :
    evalOp (fuseSeq f g) = linComp (evalOp g) (evalOp f) := by
  induction f generalizing c with
  | id _ => cases g <;> simp [fuseSeq, evalOp, linComp_id_right]
  | prim _ => cases g <;> simp [fuseSeq, evalOp, linComp_id_left]
  | swap _ _ => cases g <;> simp [fuseSeq, evalOp, linComp_id_left, linSwap_invol]
  | par _ _ ihf ihg =>
    cases g with
    | id _ => simp [fuseSeq, evalOp, linComp_id_left]
    | par f2 g2 => simp only [fuseSeq, evalOp, ihf f2, ihg g2, linTensor_interchange]
    | _ => rfl
  | seq _ _ _ _ => cases g <;> simp [fuseSeq, evalOp, linComp_id_left]
  | adj _ _ => cases g <;> simp [fuseSeq, evalOp, linComp_id_left]
def fusePar : DagOp R a b → DagOp R c d → DagOp R (.prod a c) (.prod b d)
  | .id a, .id c => .id (.prod a c) | f, g => .par f g
theorem evalOp_fusePar {a b c d : Wire} (f : DagOp R a b) (g : DagOp R c d) :
    evalOp (fusePar f g) = linTensor (evalOp f) (evalOp g) := by
  cases f <;> cases g <;> simp [fusePar, evalOp, linTensor_id]
def fuseOp : DagOp R a b → DagOp R a b
  | .id a => .id a | .prim k => .prim k | .swap a b => .swap a b
  | .seq f g => fuseSeq (fuseOp f) (fuseOp g) | .par f g => fusePar (fuseOp f) (fuseOp g)
  | .adj f => pushAdj (fuseOp f)
/-- **Dataflow Fusion Soundness Theorem**: `evalOp (fuseOp op) = evalOp op`. -/
theorem evalOp_fuseOp {a b : Wire} (op : DagOp R a b) : evalOp (fuseOp op) = evalOp op := by
  induction op with
  | id _ | prim _ | swap _ _ => rfl
  | seq _ _ ihf ihg => simp only [fuseOp, evalOp_fuseSeq, ihf, ihg, evalOp]
  | par _ _ ihf ihg => simp only [fuseOp, evalOp_fusePar, ihf, ihg, evalOp]
  | adj _ ih => simp only [fuseOp, evalOp_pushAdj, ih, evalOp]
/-- **Fused Forward-Backward Adjoint Consistency**: `⟨(fuse f) v, w⟩ = ⟨v, (fuse f†) w⟩`. -/
theorem fused_forward_backward_adjoint_sound {a b : Wire}
    (op : DagOp R a b) (v : Idx a → R) (w : Idx b → R) :
    linInner (linApply (evalOp (fuseOp op)) v) w =
    linInner v (linApply (evalOp (fuseOp (.adj op))) w) := by
  rw [evalOp_fuseOp op, evalOp_fuseOp (.adj op)]; exact linInner_adjoint (evalOp op) v w
end Fusion

/-! === SECTION 4: EXECUTABLE NEGATIVE CONTROLS (CE1–CE4) & WITNESS (PW1) === -/

structure M2B where (a00 a01 a10 a11 : Bool) deriving DecidableEq, Repr
def M2B.mul (x y : M2B) : M2B :=
  ⟨(x.a00 && y.a00) || (x.a01 && y.a10), (x.a00 && y.a01) || (x.a01 && y.a11),
   (x.a10 && y.a00) || (x.a11 && y.a10), (x.a10 && y.a01) || (x.a11 && y.a11)⟩
/-- CE1: Non-commutativity breaks transpose-adjoint contravariance `(g ∘ f)† = f† ∘ g†`. -/
theorem ce1_noncomm_breaks_adjoint_contravariance :
    M2B.mul ⟨true, true, false, false⟩ ⟨false, false, true, true⟩ ≠
    M2B.mul ⟨false, false, true, true⟩ ⟨true, true, false, false⟩ := by decide
/-- CE2: Non-commutativity breaks monoidal interchange `(g1 ⊗ g2) ∘ (f1 ⊗ f2)`. -/
theorem ce2_noncomm_breaks_monoidal_interchange :
    let g1 : M2B := ⟨true, false, false, true⟩; let g2 : M2B := ⟨true, true, false, false⟩
    let f1 : M2B := ⟨false, false, true, true⟩; let f2 : M2B := ⟨true, false, false, true⟩
    M2B.mul (M2B.mul g1 g2) (M2B.mul f1 f2) ≠ M2B.mul (M2B.mul g1 f1) (M2B.mul g2 f2) := by decide
/-- CE3: Covariant adjoint lowering `(f ; g)† ↦ f† ; g†` genuinely fails on 2×2 `Nat`. -/
theorem ce3_covariant_adjoint_bug_refutation :
    let f : LinMap Nat (.dim 2) (.dim 2) := fun i j => if i.val == 0 && j.val == 1 then 1 else 0
    let g : LinMap Nat (.dim 2) (.dim 2) := fun i j => if i.val == 0 && j.val == 0 then 2 else 0
    let i0 : Fin 2 := ⟨0, by decide⟩; let i1 : Fin 2 := ⟨1, by decide⟩
    linAdj (linComp g f) i1 i0 ≠ linComp (linAdj g) (linAdj f) i1 i0 := by decide
/-- CE4: Non-distributivity (`+` = `Nat.add`, `*` = `Nat.max`) breaks `⟨f v, w⟩ = ⟨v, f† w⟩`. -/
theorem ce4_nondistrib_breaks_adjointness :
    let f : Fin 2 → Fin 2 → Nat := fun i j => i.val + j.val + 1
    let v : Fin 2 → Nat := fun j => j.val + 2; let w : Fin 2 → Nat := fun i => i.val + 3
    let i0 : Fin 2 := ⟨0, by decide⟩; let i1 : Fin 2 := ⟨1, by decide⟩
    let lhs := Nat.max (Nat.max (f i0 i0) (v i0) + Nat.max (f i0 i1) (v i1)) (w i0) +
               Nat.max (Nat.max (f i1 i0) (v i0) + Nat.max (f i1 i1) (v i1)) (w i1)
    let rhs := Nat.max (v i0) (Nat.max (f i0 i0) (w i0) + Nat.max (f i1 i0) (w i1)) +
               Nat.max (v i1) (Nat.max (f i0 i1) (w i0) + Nat.max (f i1 i1) (w i1))
    lhs ≠ rhs := by decide
def twoStage {R : Type} (k : LinMap R (.dim 2) (.dim 2)) :
    DagOp R (.prod (.dim 2) (.dim 2)) (.prod (.dim 2) (.dim 2)) :=
  .seq (.par (.prim k) (.prim k)) (.par (.prim k) (.prim k))
/-- PW1: Multi-semiring witness (`Nat`, `Bool`, `MinPlus`) verifying `fuseOp` cuts
    operator count (`7 → 3`) while preserving forward/adjoint inner-product duality. -/
theorem pw1_multi_semiring_interchange_fusion_witness :
    let opN := twoStage (fun (i j : Fin 2) => i.val + 2 * j.val + 1)
    let vN : Idx (.prod (.dim 2) (.dim 2)) → Nat := fun p => p.1.val + p.2.val + 1
    let wN : Idx (.prod (.dim 2) (.dim 2)) → Nat := fun p => 2 * p.1.val + p.2.val + 1
    let opB := twoStage (fun (i j : Fin 2) => i.val == 0 || j.val == 1)
    let vB : Idx (.prod (.dim 2) (.dim 2)) → Bool := fun p => p.1.val == 1
    let wB : Idx (.prod (.dim 2) (.dim 2)) → Bool := fun p => p.2.val == 0
    let opM := twoStage (fun (i j : Fin 2) => MinPlus.fin (i.val + j.val + 1))
    let vM : Idx (.prod (.dim 2) (.dim 2)) → MinPlus := fun p => .fin (p.1.val + p.2.val)
    let wM : Idx (.prod (.dim 2) (.dim 2)) → MinPlus := fun p => .fin (2 * p.1.val + 1)
    opCount (fuseOp opN) = 3 ∧ opCount opN = 7 ∧
    linInner (linApply (evalOp (fuseOp opN)) vN) wN =
      linInner vN (linApply (evalOp (fuseOp (.adj opN))) wN) ∧
    linInner (linApply (evalOp (fuseOp opB)) vB) wB =
      linInner vB (linApply (evalOp (fuseOp (.adj opB))) wB) ∧
    linInner (linApply (evalOp (fuseOp opM)) vM) wM =
      linInner vM (linApply (evalOp (fuseOp (.adj opM))) wM) := by decide

/-! === SECTION 5: UNIFIED MASTER SOUNDNESS THEOREM === -/

/-- **Wave 65 Master Soundness Theorem**: unified semiring adjointness, monoidal
    interchange, contravariant dagger, and `fuseOp` forward/backward soundness. -/
theorem w65_graph_computation_semiring_adjoint_master_sound :
    (∀ {R : Type} [CSemiring R] {a b : Wire} (f : LinMap R a b) (v : Idx a → R) (w : Idx b → R),
      linInner (linApply f v) w = linInner v (linApply (linAdj f) w)) ∧
    (∀ {R : Type} [CSemiring R] {a1 b1 c1 a2 b2 c2 : Wire}
      (f1 : LinMap R a1 b1) (g1 : LinMap R b1 c1) (f2 : LinMap R a2 b2) (g2 : LinMap R b2 c2),
      linComp (linTensor g1 g2) (linTensor f1 f2) = linTensor (linComp g1 f1) (linComp g2 f2)) ∧
    (∀ {R : Type} [CSemiring R] {a b : Wire} (op : DagOp R a b) (v : Idx a → R) (w : Idx b → R),
      evalOp (fuseOp op) = evalOp op ∧
      linInner (linApply (evalOp (fuseOp op)) v) w =
        linInner v (linApply (evalOp (fuseOp (.adj op))) w)) :=
  ⟨fun f v w => linInner_adjoint f v w,
   fun f1 g1 f2 g2 => linTensor_interchange f1 g1 f2 g2,
   fun op v w => ⟨evalOp_fuseOp op, fused_forward_backward_adjoint_sound op v w⟩⟩

end ZedVerify.GraphComputationSemiringAdjointSound
