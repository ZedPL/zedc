/-
  Stage 1 Symbolic Forward/Reverse Automatic Differentiation Chain Rule Soundness.
  Pure Lean 4 core + `Init` (zero external imports, zero axioms):
  1. Exact rational field `Q` with checked division `Q.div?` (`none ↔ den = 0`).
  2. Dual-number differential ring `Dual` over `Q` (`a + bε`, `ε² = 0`).
  3. Symbolic AST `Expr` (polynomial, rational, `exp`/`sin`/`cos`/`log`), `eval`, `evalDual`, `diff`.
  4. Algebraic derivative laws, forward-mode dual soundness, multivariate/univariate/self chain rules.
  5. Reverse-mode AD (`evalRev`), forward-reverse-symbolic equivalence, JVP-VJP transpose identity.
  6. Formal polynomials (`Poly`), Horner evaluation, exact derivative/degree agreement, negative controls.
-/

namespace Stage1AutodiffDualReverseChainSound

/-! ## 1. Exact Rational Field `Q` -/

structure QRaw where
  num : Int
  den : Int
  den_ne : den ≠ 0

def QRaw.eqv (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

theorem QRaw.eqv_trans {a b c : QRaw} (hab : QRaw.eqv a b) (hbc : QRaw.eqv b c) : QRaw.eqv a c := by
  unfold QRaw.eqv at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by grind
      _ = (b.num * c.den) * a.den := by rw [hab]; grind
      _ = c.num * a.den * b.den := by rw [hbc]; grind
  exact Int.eq_of_mul_eq_mul_right b.den_ne h1

instance instSetoidQRaw : Setoid QRaw := ⟨QRaw.eqv, ⟨fun _ => rfl, fun h => h.symm, QRaw.eqv_trans⟩⟩
abbrev Q : Type := Quotient instSetoidQRaw

namespace Q
def mk (n d : Int) (hd : d ≠ 0) : Q := Quotient.mk instSetoidQRaw ⟨n, d, hd⟩
def ofInt (n : Int) : Q := mk n 1 (by omega)
instance : OfNat Q n where ofNat := ofInt (Int.ofNat n)
private theorem int_mul_ne {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (Int.mul_eq_zero.mp h).elim ha hb
private theorem eqv_num_zero_iff {a b : QRaw} (h : a.num * b.den = b.num * a.den) : a.num = 0 ↔ b.num = 0 :=
  ⟨fun ha => (Int.mul_eq_zero.mp (by grind : b.num * a.den = 0)).elim id (fun hd => absurd hd a.den_ne),
   fun hb => (Int.mul_eq_zero.mp (by grind : a.num * b.den = 0)).elim id (fun hd => absurd hd b.den_ne)⟩

def add : Q → Q → Q := Quotient.lift₂
  (fun a b => mk (a.num * b.den + b.num * a.den) (a.den * b.den) (int_mul_ne a.den_ne b.den_ne))
  (fun _ _ _ _ ha hb => Quotient.sound (by change _ * _ = _ * _ at ha hb; show _ = _; grind))
def neg : Q → Q := Quotient.lift (fun a => mk (-a.num) a.den a.den_ne)
  (fun _ _ ha => Quotient.sound (by change _ * _ = _ * _ at ha; show _ = _; grind))
def sub (a b : Q) : Q := add a (neg b)
def mul : Q → Q → Q := Quotient.lift₂
  (fun a b => mk (a.num * b.num) (a.den * b.den) (int_mul_ne a.den_ne b.den_ne))
  (fun _ _ _ _ ha hb => Quotient.sound (by change _ * _ = _ * _ at ha hb; show _ = _; grind))
instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
def pow (a : Q) : Nat → Q | 0 => 1 | n + 1 => a * pow a n
def inv? : Q → Option Q := Quotient.lift
  (fun a => if h : a.num = 0 then none else some (mk a.den a.num h))
  (fun a₁ a₂ ha => by
    change a₁.num * a₂.den = a₂.num * a₁.den at ha; have hiff := eqv_num_zero_iff ha
    by_cases h1 : a₁.num = 0
    · simp [h1, hiff.mp h1]
    · have h2 : a₂.num ≠ 0 := fun hz => h1 (hiff.mpr hz); simp only [h1, h2, dite_false]
      exact congrArg some (Quotient.sound (by show a₁.den * a₂.num = a₂.den * a₁.num; grind)))
def div? (a b : Q) : Option Q := match inv? b with | none => none | some bi => some (a * bi)

theorem add_comm (a b : Q) : a + b = b + a := Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (by show _ = _; grind)
theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound (by show _ = _; grind)
theorem zero_add (a : Q) : (0 : Q) + a = a := Quotient.inductionOn a fun _ => Quotient.sound (by show _ = _; grind)
theorem add_zero (a : Q) : a + (0 : Q) = a := by rw [add_comm, zero_add]
theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl
theorem mul_comm (a b : Q) : a * b = b * a := Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (by show _ = _; grind)
theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound (by show _ = _; grind)
theorem one_mul (a : Q) : (1 : Q) * a = a := Quotient.inductionOn a fun _ => Quotient.sound (by show _ = _; grind)
theorem mul_one (a : Q) : a * (1 : Q) = a := by rw [mul_comm, one_mul]
theorem zero_mul (a : Q) : (0 : Q) * a = (0 : Q) := Quotient.inductionOn a fun _ => Quotient.sound (by show _ = _; grind)
theorem mul_zero (a : Q) : a * (0 : Q) = (0 : Q) := by rw [mul_comm, zero_mul]
theorem mul_add (a b c : Q) : a * (b + c) = a * b + a * c := Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound (by show _ = _; grind)
theorem add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (by show _ = _; grind)
theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_one_mul (a : Q) : ofInt (-1) * a = -a := Quotient.inductionOn a fun _ => Quotient.sound (by show _ = _; grind)
theorem neg_add_rev (a b : Q) : -(a + b) = (-a) + (-b) := Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (by show _ = _; grind)
theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by rw [sub_eq_add_neg, mul_add, mul_neg, sub_eq_add_neg]
theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by rw [sub_eq_add_neg, add_mul, neg_mul, sub_eq_add_neg]
theorem ofInt_add (m n : Int) : ofInt (m + n) = ofInt m + ofInt n := Quotient.sound (by show (m + n) * (1 * 1) = (m * 1 + n * 1) * 1; grind)
theorem ofInt_mul (m n : Int) : ofInt (m * n) = ofInt m * ofInt n := Quotient.sound (by show (m * n) * (1 * 1) = (m * n) * 1; grind)
theorem ofInt_inj {m n : Int} (h : ofInt m = ofInt n) : m = n := by have hq : m * 1 = n * 1 := Quotient.exact h; grind
theorem ofInt_one : ofInt 1 = (1 : Q) := rfl

theorem inv?_none_iff (a : Q) : inv? a = none ↔ a = 0 :=
  Quotient.inductionOn a fun a => ⟨fun h => by
    have h' : (if h0 : a.num = 0 then none else some (mk a.den a.num h0)) = none := h
    have hn : a.num = 0 := by by_cases h0 : a.num = 0; exact h0; simp [h0] at h'
    exact Quotient.sound (by show a.num * 1 = 0 * a.den; grind),
   fun h => by
    have hq : a.num * 1 = 0 * a.den := Quotient.exact h; have hn : a.num = 0 := by grind
    show (if h0 : a.num = 0 then none else some (mk a.den a.num h0)) = none; simp [hn]⟩
theorem inv?_some_mul {a bi : Q} (h : inv? a = some bi) : a * bi = 1 :=
  Quotient.inductionOn a (fun a h => by
    have h' : (if h0 : a.num = 0 then none else some (mk a.den a.num h0)) = some bi := h
    by_cases h0 : a.num = 0
    · simp [h0] at h'
    · simp only [h0, dite_false, Option.some.injEq] at h'; subst h'
      exact Quotient.sound (by show (a.num * a.den) * 1 = 1 * (a.den * a.num); grind)) h
theorem mul_eq_zero_iff {a b : Q} : a * b = 0 ↔ a = 0 ∨ b = 0 :=
  Quotient.inductionOn₂ a b fun a b => ⟨fun h => by
    have hq : (a.num * b.num) * 1 = 0 * (a.den * b.den) := Quotient.exact h
    cases Int.mul_eq_zero.mp (by grind : a.num * b.num = 0) with
    | inl ha => exact Or.inl (Quotient.sound (by show a.num * 1 = 0 * a.den; grind))
    | inr hb => exact Or.inr (Quotient.sound (by show b.num * 1 = 0 * b.den; grind)),
   fun h => h.elim (fun ha => by rw [ha, zero_mul]) (fun hb => by rw [hb, mul_zero])⟩
theorem mul_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (mul_eq_zero_iff.mp h).elim ha hb
theorem eq_of_mul_eq_mul_right {a b c : Q} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  cases hinv : inv? c with
  | none => exact absurd ((inv?_none_iff c).mp hinv) hc
  | some ci =>
    have hci := inv?_some_mul hinv
    calc a = a * (c * ci) := by rw [hci, mul_one]
      _ = (b * c) * ci := by rw [← mul_assoc, h]
      _ = b := by rw [mul_assoc, hci, mul_one]
theorem div?_none_iff (a b : Q) : div? a b = none ↔ b = 0 := by
  unfold div?; cases h : inv? b with
  | none => simp [(inv?_none_iff b).mp h]
  | some _ => simp only [reduceCtorEq, false_iff]; intro hb; have hn := (inv?_none_iff b).mpr hb; rw [h] at hn; cases hn
theorem div?_some_iff (a b q : Q) : div? a b = some q ↔ b ≠ 0 ∧ q * b = a := by
  unfold div?; cases h : inv? b with
  | none => simp [(inv?_none_iff b).mp h]
  | some bi =>
    have hb : b ≠ 0 := fun h0 => by have hn := (inv?_none_iff b).mpr h0; rw [h] at hn; cases hn
    have hbi := inv?_some_mul h; simp only [Option.some.injEq]
    exact ⟨fun hq => by subst hq; exact ⟨hb, by rw [mul_assoc, mul_comm bi b, hbi, mul_one]⟩,
      fun ⟨_, hqb⟩ => eq_of_mul_eq_mul_right hb (by rw [mul_assoc, mul_comm bi b, hbi, mul_one, hqb])⟩
theorem div?_add_same {a b d qa qb : Q} (ha : div? a d = some qa) (hb : div? b d = some qb) :
    div? (a + b) d = some (qa + qb) := by rw [div?_some_iff] at ha hb ⊢; exact ⟨ha.1, by rw [add_mul, ha.2, hb.2]⟩
end Q

/-! ## 2. Dual Number Differential Ring `Dual` over `Q` -/

structure Dual where
  val : Q
  der : Q

namespace Dual
def const (c : Q) : Dual := ⟨c, 0⟩
def add (a b : Dual) : Dual := ⟨a.val + b.val, a.der + b.der⟩
def mul (a b : Dual) : Dual := ⟨a.val * b.val, a.der * b.val + a.val * b.der⟩
def pow (a : Dual) : Nat → Dual | 0 => const 1 | n + 1 => mul a (pow a n)
def div? (a b : Dual) : Option Dual :=
  match Q.div? a.val b.val, Q.div? (a.der * b.val - a.val * b.der) (b.val * b.val) with
  | some qv, some qd => some ⟨qv, qd⟩ | _, _ => none

theorem add_comm (a b : Dual) : add a b = add b a := by cases a; cases b; simp [add, Q.add_comm]
theorem mul_comm (a b : Dual) : mul a b = mul b a := by
  cases a with | mk va da => cases b with | mk vb db =>
  simp only [mul, Dual.mk.injEq]; exact ⟨Q.mul_comm va vb, by rw [Q.add_comm, Q.mul_comm da vb, Q.mul_comm va db]⟩
theorem pow_val (a : Dual) (n : Nat) : (pow a n).val = Q.pow a.val n := by
  induction n with | zero => rfl | succ _ ih => simp [pow, mul, Q.pow, ih]
theorem pow_der (a : Dual) (n : Nat) :
    (pow a (n + 1)).der = Q.ofInt (Int.ofNat (n + 1)) * Q.pow a.val n * a.der := by
  induction n with
  | zero => simp [pow, mul, const, Q.pow, Q.ofInt_one, Q.one_mul, Q.mul_one, Q.mul_zero, Q.add_zero]
  | succ k ih =>
    have hstep : (pow a (k + 2)).der = a.der * (pow a (k + 1)).val + a.val * (pow a (k + 1)).der := rfl
    rw [hstep, pow_val, ih]
    have hsucc : Q.ofInt (Int.ofNat (k + 2)) = 1 + Q.ofInt (Int.ofNat (k + 1)) := by
      have : Int.ofNat (k + 2) = 1 + Int.ofNat (k + 1) := by change ((k + 2 : Nat) : Int) = 1 + ((k + 1 : Nat) : Int); omega
      rw [this, Q.ofInt_add, Q.ofInt_one]
    rw [hsucc, Q.add_mul, Q.one_mul, Q.add_mul]; congr 1
    · rw [Q.mul_comm]
    · calc a.val * (Q.ofInt (Int.ofNat (k + 1)) * Q.pow a.val k * a.der)
          = (a.val * (Q.ofInt (Int.ofNat (k + 1)) * Q.pow a.val k)) * a.der := (Q.mul_assoc _ _ _).symm
        _ = (Q.ofInt (Int.ofNat (k + 1)) * Q.pow a.val (k + 1)) * a.der := by
            congr 1; rw [Q.pow, ← Q.mul_assoc, Q.mul_comm a.val (Q.ofInt _), Q.mul_assoc]
theorem div?_some_iff (a b z : Dual) :
    div? a b = some z ↔ b.val ≠ 0 ∧ z.val * b.val = a.val ∧ z.der * (b.val * b.val) = a.der * b.val - a.val * b.der := by
  unfold div?; cases hv : Q.div? a.val b.val with
  | none => simp [(Q.div?_none_iff _ _).mp hv]
  | some qv =>
    have hqv := (Q.div?_some_iff _ _ _).mp hv
    cases hd : Q.div? (a.der * b.val - a.val * b.der) (b.val * b.val) with
    | none => exact absurd ((Q.div?_none_iff _ _).mp hd) (Q.mul_ne_zero hqv.1 hqv.1)
    | some qd =>
      have hqd := (Q.div?_some_iff _ _ _).mp hd; simp only [Option.some.injEq]
      refine ⟨fun hz => by subst hz; exact ⟨hqv.1, hqv.2, hqd.2⟩, fun ⟨hbne, hzv, hzd⟩ => ?_⟩
      cases z; simp only [Dual.mk.injEq]
      exact ⟨Q.eq_of_mul_eq_mul_right hbne (hqv.2.trans hzv.symm), Q.eq_of_mul_eq_mul_right (Q.mul_ne_zero hbne hbne) (hqd.2.trans hzd.symm)⟩
theorem div?_none_iff (a b : Dual) : div? a b = none ↔ b.val = 0 := by
  unfold div?; cases hv : Q.div? a.val b.val with
  | none => simp [(Q.div?_none_iff _ _).mp hv]
  | some _ =>
    have hbne := ((Q.div?_some_iff _ _ _).mp hv).1
    cases hd : Q.div? (a.der * b.val - a.val * b.der) (b.val * b.val) with
    | none => exact absurd ((Q.div?_none_iff _ _).mp hd) (Q.mul_ne_zero hbne hbne) | some _ => simp [hbne]
end Dual

/-! ## 3. Symbolic AST (`Expr`) & Primal / Dual Semantics -/

abbrev VarId := Nat
inductive ElemOp where | exp | sin | cos | log deriving DecidableEq, Repr
inductive Expr where
  | const (c : Q) | var (x : VarId) | add (a b : Expr)
  | mul (a b : Expr) | div (a b : Expr) | pow (e : Expr) (n : Nat) | elem (op : ElemOp) (e : Expr)
def Expr.neg (e : Expr) : Expr := .mul (.const (Q.ofInt (-1))) e
def Expr.sub (a b : Expr) : Expr := .add a (Expr.neg b)

structure ElemInterp where
  evalExp : Q → Q
  evalSin : Q → Q
  evalCos : Q → Q
  evalLog : Q → Q

abbrev Env := VarId → Q
abbrev DualEnv := VarId → Dual
def envUpdate (ρ : Env) (x : VarId) (v : Q) : Env := fun y => if y == x then v else ρ y
def dualEnvUpdate (σ : DualEnv) (x : VarId) (d : Dual) : DualEnv := fun y => if y == x then d else σ y
def seedEnv (ρ : Env) (x : VarId) (dx : Q) : DualEnv := fun y => if y == x then ⟨ρ y, dx⟩ else ⟨ρ y, 0⟩
def unitSeed (ρ : Env) (x : VarId) : DualEnv := seedEnv ρ x 1

def evalElem (I : ElemInterp) (op : ElemOp) (v : Q) : Option Q :=
  match op with
  | .exp => some (I.evalExp v) | .sin => some (I.evalSin v) | .cos => some (I.evalCos v)
  | .log => match Q.inv? v with | none => none | some _ => some (I.evalLog v)

def evalElemDual (I : ElemInterp) (op : ElemOp) (d : Dual) : Option Dual :=
  match op with
  | .exp => some ⟨I.evalExp d.val, I.evalExp d.val * d.der⟩ | .sin => some ⟨I.evalSin d.val, I.evalCos d.val * d.der⟩
  | .cos => some ⟨I.evalCos d.val, -(I.evalSin d.val) * d.der⟩
  | .log => match Q.div? d.der d.val with | none => none | some qd => some ⟨I.evalLog d.val, qd⟩

def eval (I : ElemInterp) (ρ : Env) : Expr → Option Q
  | .const c => some c | .var x => some (ρ x)
  | .add a b => match eval I ρ a, eval I ρ b with | some va, some vb => some (va + vb) | _, _ => none
  | .mul a b => match eval I ρ a, eval I ρ b with | some va, some vb => some (va * vb) | _, _ => none
  | .div a b => match eval I ρ a, eval I ρ b with | some va, some vb => Q.div? va vb | _, _ => none
  | .pow a n => match eval I ρ a with | some va => some (Q.pow va n) | none => none
  | .elem op a => match eval I ρ a with | some va => evalElem I op va | none => none

def evalDual (I : ElemInterp) (σ : DualEnv) : Expr → Option Dual
  | .const c => some (Dual.const c) | .var x => some (σ x)
  | .add a b => match evalDual I σ a, evalDual I σ b with | some da, some db => some (Dual.add da db) | _, _ => none
  | .mul a b => match evalDual I σ a, evalDual I σ b with | some da, some db => some (Dual.mul da db) | _, _ => none
  | .div a b => match evalDual I σ a, evalDual I σ b with | some da, some db => Dual.div? da db | _, _ => none
  | .pow a n => match evalDual I σ a with | some da => some (Dual.pow da n) | none => none
  | .elem op a => match evalDual I σ a with | some da => evalElemDual I op da | none => none

theorem evalDual_primal_eq_eval (I : ElemInterp) (ρ : Env) (σ : DualEnv)
    (hσ : ∀ y, (σ y).val = ρ y) (e : Expr) : (evalDual I σ e).map Dual.val = eval I ρ e := by
  induction e with
  | const _ => rfl | var x => simp [evalDual, eval, hσ x]
  | add _ _ iha ihb | mul _ _ iha ihb =>
    simp only [evalDual, eval, ← iha, ← ihb]; cases evalDual I σ _ <;> cases evalDual I σ _ <;> rfl
  | div a b iha ihb =>
    simp only [evalDual, eval, ← iha, ← ihb]
    cases evalDual I σ a with | none => rfl | some da => cases evalDual I σ b with | none => rfl | some db =>
    simp only [Option.map_some]
    cases hq : Dual.div? da db with
    | none => rw [(Q.div?_none_iff _ _).mpr ((Dual.div?_none_iff da db).mp hq)]; rfl
    | some dz => have hdz := (Dual.div?_some_iff da db dz).mp hq; rw [(Q.div?_some_iff _ _ _).mpr ⟨hdz.1, hdz.2.1⟩]; rfl
  | pow a n iha => simp only [evalDual, eval, ← iha]; cases evalDual I σ a with | none => rfl | some _ => simp [Dual.pow_val]
  | elem op a iha =>
    simp only [evalDual, eval, ← iha]; cases evalDual I σ a with | none => rfl | some da =>
    cases op with | exp => rfl | sin => rfl | cos => rfl | log =>
      simp only [Option.map_some, evalElemDual, evalElem]
      cases hq : Q.div? da.der da.val with
      | none => rw [(Q.inv?_none_iff _).mpr ((Q.div?_none_iff _ _).mp hq)]; rfl
      | some _ =>
        have hvne := ((Q.div?_some_iff _ _ _).mp hq).1
        cases hi : Q.inv? da.val with | none => exact absurd ((Q.inv?_none_iff _).mp hi) hvne | some _ => rfl

/-! ## 4. Symbolic Differentiation `D(e, x)` & Forward-Mode Soundness -/

def diff (e : Expr) (x : VarId) : Expr :=
  match e with
  | .const _ => .const 0 | .var y => if y == x then .const 1 else .const 0
  | .add a b => .add (diff a x) (diff b x) | .mul a b => .add (.mul (diff a x) b) (.mul a (diff b x))
  | .div a b => .div (Expr.sub (.mul (diff a x) b) (.mul a (diff b x))) (.mul b b)
  | .pow _ 0 => .const 0 | .pow a (n + 1) => .mul (.mul (.const (Q.ofInt (Int.ofNat (n + 1)))) (.pow a n)) (diff a x)
  | .elem .exp a => .mul (.elem .exp a) (diff a x) | .elem .sin a => .mul (.elem .cos a) (diff a x)
  | .elem .cos a => .mul (Expr.neg (.elem .sin a)) (diff a x) | .elem .log a => .div (diff a x) a

theorem evalDual_seedEnv_of_eval (I : ElemInterp) (ρ : Env) (x : VarId) (dx : Q) (e : Expr) :
    ∀ {v : Q}, eval I ρ e = some v → ∃ dv, eval I ρ (diff e x) = some dv ∧ evalDual I (seedEnv ρ x dx) e = some ⟨v, dv * dx⟩ := by
  induction e with
  | const c => intro v hv; injection hv with hv; subst hv; exact ⟨0, rfl, by simp [evalDual, Dual.const, Q.zero_mul]⟩
  | var y =>
    intro v hv; injection hv with hv; subst hv
    by_cases hyx : y == x
    · exact ⟨1, by simp [diff, hyx, eval], by simp [evalDual, seedEnv, hyx, Q.one_mul]⟩
    · exact ⟨0, by simp [diff, hyx, eval], by simp [evalDual, seedEnv, hyx, Q.zero_mul]⟩
  | add a b iha ihb =>
    intro v hv; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va => cases hvb : eval I ρ b with | none => simp [eval, hva, hvb] at hv | some vb =>
    simp only [eval, hva, hvb, Option.some.injEq] at hv; subst hv; obtain ⟨dva, hdva, hda⟩ := iha hva; obtain ⟨dvb, hdvb, hdb⟩ := ihb hvb
    exact ⟨dva + dvb, by simp [diff, eval, hdva, hdvb], by simp [evalDual, hda, hdb, Dual.add, Q.add_mul]⟩
  | mul a b iha ihb =>
    intro v hv; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va => cases hvb : eval I ρ b with | none => simp [eval, hva, hvb] at hv | some vb =>
    simp only [eval, hva, hvb, Option.some.injEq] at hv; subst hv; obtain ⟨dva, hdva, hda⟩ := iha hva; obtain ⟨dvb, hdvb, hdb⟩ := ihb hvb
    refine ⟨dva * vb + va * dvb, by simp [diff, eval, hva, hvb, hdva, hdvb], ?_⟩
    simp only [evalDual, hda, hdb, Dual.mul, Option.some.injEq, Dual.mk.injEq, true_and]
    rw [Q.add_mul, Q.mul_assoc, Q.mul_comm dx vb, ← Q.mul_assoc, Q.mul_assoc va dvb dx]
  | div a b iha ihb =>
    intro v hv; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va => cases hvb : eval I ρ b with | none => simp [eval, hva, hvb] at hv | some vb =>
    simp only [eval, hva, hvb] at hv; have hqv := (Q.div?_some_iff _ _ _).mp hv; obtain ⟨dva, hdva, hda⟩ := iha hva; obtain ⟨dvb, hdvb, hdb⟩ := ihb hvb
    cases hqdv : Q.div? (dva * vb - va * dvb) (vb * vb) with
    | none => exact absurd ((Q.div?_none_iff _ _).mp hqdv) (Q.mul_ne_zero hqv.1 hqv.1)
    | some qdv =>
      have hqdv_eq := (Q.div?_some_iff _ _ _).mp hqdv
      refine ⟨qdv, by simp [diff, Expr.sub, Expr.neg, eval, hva, hvb, hdva, hdvb, Q.neg_one_mul, ← Q.sub_eq_add_neg, hqdv], ?_⟩
      simp only [evalDual, hda, hdb]; rw [Dual.div?_some_iff]; refine ⟨hqv.1, hqv.2, ?_⟩
      calc (qdv * dx) * (vb * vb) = (qdv * (vb * vb)) * dx := by rw [Q.mul_assoc, Q.mul_comm dx (vb * vb), ← Q.mul_assoc]
        _ = (dva * vb - va * dvb) * dx := by rw [hqdv_eq.2]
        _ = (dva * dx) * vb - va * (dvb * dx) := by rw [Q.sub_mul, Q.mul_assoc, Q.mul_comm vb dx, ← Q.mul_assoc, Q.mul_assoc va dvb dx]
  | pow a n iha =>
    intro v hv; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va =>
    simp only [eval, hva, Option.some.injEq] at hv; subst hv; obtain ⟨dva, hdva, hda⟩ := iha hva
    cases n with
    | zero => exact ⟨0, rfl, by simp [evalDual, hda, Dual.pow, Dual.const, Q.pow, Q.zero_mul]⟩
    | succ k =>
      refine ⟨Q.ofInt (Int.ofNat (k + 1)) * Q.pow va k * dva, by simp [diff, eval, hva, hdva], ?_⟩
      simp only [evalDual, hda, Option.some.injEq]
      cases hpw : Dual.pow ⟨va, dva * dx⟩ (k + 1) with | mk pv pd =>
      have hpv : pv = Q.pow va (k + 1) := by have h := Dual.pow_val ⟨va, dva * dx⟩ (k + 1); rw [hpw] at h; exact h
      have hpd : pd = Q.ofInt (Int.ofNat (k + 1)) * Q.pow va k * dva * dx := by
        have h := Dual.pow_der ⟨va, dva * dx⟩ k; rw [hpw] at h; exact h.trans (Q.mul_assoc _ _ _).symm
      rw [hpv, hpd]
  | elem op a iha =>
    intro v hv; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va =>
    obtain ⟨dva, hdva, hda⟩ := iha hva
    cases op with
    | exp => simp only [eval, hva, evalElem, Option.some.injEq] at hv; subst hv; exact ⟨I.evalExp va * dva, by simp [diff, eval, evalElem, hva, hdva], by simp [evalDual, hda, evalElemDual, Q.mul_assoc]⟩
    | sin => simp only [eval, hva, evalElem, Option.some.injEq] at hv; subst hv; exact ⟨I.evalCos va * dva, by simp [diff, eval, evalElem, hva, hdva], by simp [evalDual, hda, evalElemDual, Q.mul_assoc]⟩
    | cos => simp only [eval, hva, evalElem, Option.some.injEq] at hv; subst hv; exact ⟨-(I.evalSin va) * dva, by simp [diff, Expr.neg, eval, evalElem, hva, hdva, Q.neg_one_mul], by simp [evalDual, hda, evalElemDual, Q.mul_assoc]⟩
    | log =>
      simp only [eval, hva, evalElem] at hv; cases hi : Q.inv? va with | none => simp [hi] at hv | some _ =>
      simp only [hi, Option.some.injEq] at hv; subst hv
      have hvne : va ≠ 0 := fun h0 => by have hn := (Q.inv?_none_iff va).mpr h0; rw [hi] at hn; cases hn
      cases hqdv : Q.div? dva va with
      | none => exact absurd ((Q.div?_none_iff _ _).mp hqdv) hvne
      | some qdv =>
        have hqdx : Q.div? (dva * dx) va = some (qdv * dx) :=
          (Q.div?_some_iff _ _ _).mpr ⟨hvne, by rw [Q.mul_assoc, Q.mul_comm dx va, ← Q.mul_assoc, ((Q.div?_some_iff _ _ _).mp hqdv).2]⟩
        exact ⟨qdv, by simp [diff, eval, hva, hdva, hqdv], by simp [evalDual, hda, evalElemDual, hqdx]⟩

theorem evalDual_seedEnv_directional (I : ElemInterp) (ρ : Env) (x : VarId) (dx : Q) (e : Expr) (d : Dual) :
    evalDual I (seedEnv ρ x dx) e = some d ↔ ∃ v dv, eval I ρ e = some v ∧ eval I ρ (diff e x) = some dv ∧ d = ⟨v, dv * dx⟩ := by
  constructor
  · intro h
    have hp := evalDual_primal_eq_eval I ρ (seedEnv ρ x dx) (fun y => by simp only [seedEnv]; split <;> rfl) e
    rw [h] at hp; obtain ⟨dv, hdv, hdual⟩ := evalDual_seedEnv_of_eval I ρ x dx e hp.symm
    rw [h] at hdual; injection hdual with hdual; exact ⟨d.val, dv, hp.symm, hdv, hdual⟩
  · intro ⟨v, dv, hv, hdv, hd⟩
    obtain ⟨dv', hdv', hdual⟩ := evalDual_seedEnv_of_eval I ρ x dx e hv
    rw [hdv] at hdv'; injection hdv' with hdv'; subst hdv' hd; exact hdual
theorem evalDual_unitSeed_eq_eval_diff (I : ElemInterp) (ρ : Env) (x : VarId) (e : Expr) (d : Dual) :
    evalDual I (unitSeed ρ x) e = some d ↔ ∃ v dv, eval I ρ e = some v ∧ eval I ρ (diff e x) = some dv ∧ d = ⟨v, dv⟩ := by
  simpa [unitSeed, Q.mul_one] using evalDual_seedEnv_directional I ρ x 1 e d
theorem eval_diff_defined_of_eval (I : ElemInterp) (ρ : Env) (x : VarId) (e : Expr) {v : Q}
    (hv : eval I ρ e = some v) : ∃ dv, eval I ρ (diff e x) = some dv :=
  let ⟨dv, hdv, _⟩ := evalDual_seedEnv_of_eval I ρ x 1 e hv; ⟨dv, hdv⟩

theorem diff_const_sound (I : ElemInterp) (ρ : Env) (c : Q) (x : VarId) : eval I ρ (diff (.const c) x) = some 0 := rfl
theorem diff_var_self_sound (I : ElemInterp) (ρ : Env) (x : VarId) : eval I ρ (diff (.var x) x) = some 1 := by simp [diff, eval]
theorem diff_var_other_sound (I : ElemInterp) (ρ : Env) {x y : VarId} (h : y ≠ x) : eval I ρ (diff (.var y) x) = some 0 := by simp [diff, eval, beq_false_of_ne h]
theorem diff_linearity_add (I : ElemInterp) (ρ : Env) (a b : Expr) (x : VarId) {da db : Q}
    (ha : eval I ρ (diff a x) = some da) (hb : eval I ρ (diff b x) = some db) : eval I ρ (diff (.add a b) x) = some (da + db) := by simp [diff, eval, ha, hb]
theorem diff_linearity_sub (I : ElemInterp) (ρ : Env) (a b : Expr) (x : VarId) {vb da db : Q}
    (hvb : eval I ρ b = some vb) (ha : eval I ρ (diff a x) = some da) (hb : eval I ρ (diff b x) = some db) :
    eval I ρ (diff (Expr.sub a b) x) = some (da - db) := by
  simp [Expr.sub, Expr.neg, diff, eval, hvb, ha, hb, Q.zero_mul, Q.zero_add, Q.neg_one_mul, Q.sub_eq_add_neg]
theorem diff_linearity_scale (I : ElemInterp) (ρ : Env) (c : Q) (a : Expr) (x : VarId) {va da : Q}
    (hva : eval I ρ a = some va) (hda : eval I ρ (diff a x) = some da) : eval I ρ (diff (.mul (.const c) a) x) = some (c * da) := by simp [diff, eval, hva, hda, Q.zero_mul, Q.zero_add]
theorem diff_linearity_comb (I : ElemInterp) (ρ : Env) (c₁ c₂ : Q) (a b : Expr) (x : VarId) {va vb da db : Q}
    (hva : eval I ρ a = some va) (hvb : eval I ρ b = some vb) (hda : eval I ρ (diff a x) = some da) (hdb : eval I ρ (diff b x) = some db) :
    eval I ρ (diff (.add (.mul (.const c₁) a) (.mul (.const c₂) b)) x) = some (c₁ * da + c₂ * db) := by simp [diff, eval, hva, hvb, hda, hdb, Q.zero_mul, Q.zero_add]
theorem diff_product_rule (I : ElemInterp) (ρ : Env) (a b : Expr) (x : VarId) {va vb da db : Q}
    (hva : eval I ρ a = some va) (hvb : eval I ρ b = some vb) (hda : eval I ρ (diff a x) = some da) (hdb : eval I ρ (diff b x) = some db) :
    eval I ρ (diff (.mul a b) x) = some (da * vb + va * db) := by simp [diff, eval, hva, hvb, hda, hdb]
theorem diff_quotient_rule (I : ElemInterp) (ρ : Env) (a b : Expr) (x : VarId) {va vb da db q : Q}
    (hva : eval I ρ a = some va) (hvb : eval I ρ b = some vb) (hda : eval I ρ (diff a x) = some da) (hdb : eval I ρ (diff b x) = some db)
    (hq : Q.div? (da * vb - va * db) (vb * vb) = some q) : eval I ρ (diff (.div a b) x) = some q := by
  simp [diff, Expr.sub, Expr.neg, eval, hva, hvb, hda, hdb, Q.neg_one_mul, ← Q.sub_eq_add_neg, hq]
theorem diff_power_rule (I : ElemInterp) (ρ : Env) (a : Expr) (n : Nat) (x : VarId) {va da : Q}
    (hva : eval I ρ a = some va) (hda : eval I ρ (diff a x) = some da) :
    eval I ρ (diff (.pow a (n + 1)) x) = some (Q.ofInt (Int.ofNat (n + 1)) * Q.pow va n * da) := by simp [diff, eval, hva, hda]
theorem diff_elem_exp_rule (I : ElemInterp) (ρ : Env) (a : Expr) (x : VarId) {va da : Q}
    (hva : eval I ρ a = some va) (hda : eval I ρ (diff a x) = some da) : eval I ρ (diff (.elem .exp a) x) = some (I.evalExp va * da) := by simp [diff, eval, evalElem, hva, hda]
theorem diff_elem_sin_rule (I : ElemInterp) (ρ : Env) (a : Expr) (x : VarId) {va da : Q}
    (hva : eval I ρ a = some va) (hda : eval I ρ (diff a x) = some da) : eval I ρ (diff (.elem .sin a) x) = some (I.evalCos va * da) := by simp [diff, eval, evalElem, hva, hda]
theorem diff_elem_cos_rule (I : ElemInterp) (ρ : Env) (a : Expr) (x : VarId) {va da : Q}
    (hva : eval I ρ a = some va) (hda : eval I ρ (diff a x) = some da) : eval I ρ (diff (.elem .cos a) x) = some (-(I.evalSin va) * da) := by
  simp [diff, Expr.neg, eval, evalElem, hva, hda, Q.neg_one_mul]
theorem diff_elem_log_rule (I : ElemInterp) (ρ : Env) (a : Expr) (x : VarId) {va da q : Q}
    (hva : eval I ρ a = some va) (hda : eval I ρ (diff a x) = some da) (hq : Q.div? da va = some q) :
    eval I ρ (diff (.elem .log a) x) = some q := by simp [diff, eval, hva, hda, hq]

/-! ## 5. Substitution, Tangent Linearity & Multivariate/Univariate Chain Rules -/

def freeIn (x : VarId) : Expr → Bool
  | .const _ => false | .var y => y == x | .pow a _ | .elem _ a => freeIn x a
  | .add a b | .mul a b | .div a b => freeIn x a || freeIn x b

def subst (e : Expr) (u : VarId) (g : Expr) : Expr :=
  match e with
  | .const c => .const c | .var y => if y == u then g else .var y
  | .add a b => .add (subst a u g) (subst b u g) | .mul a b => .mul (subst a u g) (subst b u g)
  | .div a b => .div (subst a u g) (subst b u g) | .pow a n => .pow (subst a u g) n | .elem op a => .elem op (subst a u g)

theorem eval_subst (I : ElemInterp) (ρ : Env) (e g : Expr) (u : VarId) {vg : Q}
    (hg : eval I ρ g = some vg) : eval I ρ (subst e u g) = eval I (envUpdate ρ u vg) e := by
  induction e with
  | const _ => rfl | var y => simp only [subst]; by_cases h : y == u <;> simp [h, eval, hg, envUpdate]
  | pow _ _ iha | elem _ _ iha => simp [subst, eval, iha]
  | add _ _ iha ihb | mul _ _ iha ihb | div _ _ iha ihb => simp [subst, eval, iha, ihb]

theorem evalDual_subst (I : ElemInterp) (σ : DualEnv) (e g : Expr) (u : VarId) {dg : Dual}
    (hg : evalDual I σ g = some dg) : evalDual I σ (subst e u g) = evalDual I (dualEnvUpdate σ u dg) e := by
  induction e with
  | const _ => rfl | var y => simp only [subst]; by_cases h : y == u <;> simp [h, evalDual, hg, dualEnvUpdate]
  | pow _ _ iha | elem _ _ iha => simp [subst, evalDual, iha]
  | add _ _ iha ihb | mul _ _ iha ihb | div _ _ iha ihb => simp [subst, evalDual, iha, ihb]

theorem eval_diff_not_free (I : ElemInterp) (ρ : Env) (e : Expr) (x : VarId)
    (hnf : freeIn x e = false) {v : Q} (hv : eval I ρ e = some v) : eval I ρ (diff e x) = some 0 := by
  induction e generalizing v with
  | const _ => rfl | var _ => simp only [freeIn] at hnf; simp [diff, eval, hnf]
  | add a b iha ihb =>
    simp only [freeIn, Bool.or_eq_false_iff] at hnf
    cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some _ => cases hvb : eval I ρ b with | none => simp [eval, hva, hvb] at hv | some _ =>
    simp [diff, eval, iha hnf.1 hva, ihb hnf.2 hvb, Q.zero_add]
  | mul a b iha ihb =>
    simp only [freeIn, Bool.or_eq_false_iff] at hnf
    cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some _ => cases hvb : eval I ρ b with | none => simp [eval, hva, hvb] at hv | some _ =>
    simp [diff, eval, hva, hvb, iha hnf.1 hva, ihb hnf.2 hvb, Q.zero_mul, Q.mul_zero, Q.zero_add]
  | div a b iha ihb =>
    simp only [freeIn, Bool.or_eq_false_iff] at hnf
    cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some _ => cases hvb : eval I ρ b with | none => simp [eval, hva, hvb] at hv | some vb =>
    simp only [eval, hva, hvb] at hv; have hbne := ((Q.div?_some_iff _ _ _).mp hv).1
    have hq0 : Q.div? 0 (vb * vb) = some 0 := (Q.div?_some_iff _ _ _).mpr ⟨Q.mul_ne_zero hbne hbne, Q.zero_mul _⟩
    simp [diff, Expr.sub, Expr.neg, eval, hva, hvb, iha hnf.1 hva, ihb hnf.2 hvb, Q.zero_mul, Q.mul_zero, Q.zero_add, hq0]
  | pow a n iha =>
    cases n with | zero => rfl | succ _ => cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some _ => simp [diff, eval, hva, iha hnf hva, Q.mul_zero]
  | elem op a iha =>
    cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va =>
    have hd := iha hnf hva
    cases op with
    | exp | sin => simp [diff, eval, evalElem, hva, hd, Q.mul_zero]
    | cos => simp [diff, Expr.neg, eval, evalElem, hva, hd, Q.mul_zero]
    | log =>
      simp only [eval, hva, evalElem] at hv; cases hi : Q.inv? va with | none => simp [hi] at hv | some _ =>
      have hvne : va ≠ 0 := fun h0 => by have hn := (Q.inv?_none_iff va).mpr h0; rw [hi] at hn; cases hn
      simp [diff, eval, hva, hd, (Q.div?_some_iff 0 va 0).mpr ⟨hvne, Q.zero_mul _⟩]

private theorem dual_val_eq_of_primal {I : ElemInterp} {ρ : Env} {σ₁ σ₂ : DualEnv}
    (hp₁ : ∀ y, (σ₁ y).val = ρ y) (hp₂ : ∀ y, (σ₂ y).val = ρ y)
    {e : Expr} {d₁ d₂ : Dual} (h₁ : evalDual I σ₁ e = some d₁) (h₂ : evalDual I σ₂ e = some d₂) : d₁.val = d₂.val := by
  have p1 := evalDual_primal_eq_eval I ρ σ₁ hp₁ e; have p2 := evalDual_primal_eq_eval I ρ σ₂ hp₂ e
  rw [h₁] at p1; rw [h₂] at p2; exact Option.some.inj (p1.trans p2.symm)
private theorem q_add_shuffle (a b c d : Q) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Q.add_assoc, ← Q.add_assoc b c d, Q.add_comm b c, Q.add_assoc, ← Q.add_assoc]

theorem evalDual_tangent_add (I : ElemInterp) (ρ : Env) (σ₁ σ₂ σ : DualEnv)
    (hp₁ : ∀ y, (σ₁ y).val = ρ y) (hp₂ : ∀ y, (σ₂ y).val = ρ y) (hp : ∀ y, (σ y).val = ρ y)
    (hder : ∀ y, (σ y).der = (σ₁ y).der + (σ₂ y).der) (e : Expr)
    {d₁ d₂ : Dual} (h₁ : evalDual I σ₁ e = some d₁) (h₂ : evalDual I σ₂ e = some d₂) :
    evalDual I σ e = some ⟨d₁.val, d₁.der + d₂.der⟩ := by
  induction e generalizing d₁ d₂ with
  | const _ => simp only [evalDual, Option.some.injEq] at h₁ h₂ ⊢; subst h₁ h₂; simp [Dual.const, Q.zero_add]
  | var x =>
    simp only [evalDual, Option.some.injEq] at h₁ h₂ ⊢; subst h₁ h₂
    have hpx := hp x; have hdx := hder x; cases hx : σ x; rw [hx] at hpx hdx
    simp only [Dual.mk.injEq]; exact ⟨hpx.trans (hp₁ x).symm, hdx⟩
  | add a b iha ihb =>
    cases ha₁ : evalDual I σ₁ a with | none => simp [evalDual, ha₁] at h₁ | some _ => cases hb₁ : evalDual I σ₁ b with | none => simp [evalDual, ha₁, hb₁] at h₁ | some _ =>
    cases ha₂ : evalDual I σ₂ a with | none => simp [evalDual, ha₂] at h₂ | some _ => cases hb₂ : evalDual I σ₂ b with | none => simp [evalDual, ha₂, hb₂] at h₂ | some _ =>
    simp only [evalDual, ha₁, hb₁, Option.some.injEq] at h₁; simp only [evalDual, ha₂, hb₂, Option.some.injEq] at h₂
    subst h₁ h₂; simp only [evalDual, iha ha₁ ha₂, ihb hb₁ hb₂, Dual.add, Option.some.injEq, Dual.mk.injEq, true_and]; exact q_add_shuffle _ _ _ _
  | mul a b iha ihb =>
    cases ha₁ : evalDual I σ₁ a with | none => simp [evalDual, ha₁] at h₁ | some _ => cases hb₁ : evalDual I σ₁ b with | none => simp [evalDual, ha₁, hb₁] at h₁ | some _ =>
    cases ha₂ : evalDual I σ₂ a with | none => simp [evalDual, ha₂] at h₂ | some _ => cases hb₂ : evalDual I σ₂ b with | none => simp [evalDual, ha₂, hb₂] at h₂ | some _ =>
    simp only [evalDual, ha₁, hb₁, Option.some.injEq] at h₁; simp only [evalDual, ha₂, hb₂, Option.some.injEq] at h₂
    have hva := dual_val_eq_of_primal hp₁ hp₂ ha₁ ha₂; have hvb := dual_val_eq_of_primal hp₁ hp₂ hb₁ hb₂
    subst h₁ h₂; simp only [evalDual, iha ha₁ ha₂, ihb hb₁ hb₂, Dual.mul, Option.some.injEq, Dual.mk.injEq, true_and]
    rw [← hva, ← hvb, Q.add_mul, Q.mul_add]; exact q_add_shuffle _ _ _ _
  | div a b iha ihb =>
    cases ha₁ : evalDual I σ₁ a with | none => simp [evalDual, ha₁] at h₁ | some da₁ => cases hb₁ : evalDual I σ₁ b with | none => simp [evalDual, ha₁, hb₁] at h₁ | some db₁ =>
    cases ha₂ : evalDual I σ₂ a with | none => simp [evalDual, ha₂] at h₂ | some da₂ => cases hb₂ : evalDual I σ₂ b with | none => simp [evalDual, ha₂, hb₂] at h₂ | some db₂ =>
    simp only [evalDual, ha₁, hb₁] at h₁; simp only [evalDual, ha₂, hb₂] at h₂
    have hva := dual_val_eq_of_primal hp₁ hp₂ ha₁ ha₂; have hvb := dual_val_eq_of_primal hp₁ hp₂ hb₁ hb₂
    simp only [evalDual, iha ha₁ ha₂, ihb hb₁ hb₂]; rw [Dual.div?_some_iff]
    have hd₁ := (Dual.div?_some_iff da₁ db₁ d₁).mp h₁; have hd₂ := (Dual.div?_some_iff da₂ db₂ d₂).mp h₂
    refine ⟨hd₁.1, hd₁.2.1, ?_⟩
    rw [Q.add_mul, hd₁.2.2, hva, hvb, hd₂.2.2, ← hva, ← hvb, Q.add_mul, Q.mul_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add_rev]
    exact (q_add_shuffle _ _ _ _).symm
  | pow a n iha =>
    cases ha₁ : evalDual I σ₁ a with | none => simp [evalDual, ha₁] at h₁ | some da₁ => cases ha₂ : evalDual I σ₂ a with | none => simp [evalDual, ha₂] at h₂ | some da₂ =>
    simp only [evalDual, ha₁, Option.some.injEq] at h₁; simp only [evalDual, ha₂, Option.some.injEq] at h₂
    have hva := dual_val_eq_of_primal hp₁ hp₂ ha₁ ha₂; subst h₁ h₂; simp only [evalDual, iha ha₁ ha₂, Option.some.injEq]
    cases n with
    | zero => simp [Dual.pow, Dual.const, Q.zero_add]
    | succ k =>
      cases hpw : Dual.pow ⟨da₁.val, da₁.der + da₂.der⟩ (k + 1) with | mk pv pd =>
      have hpv : pv = (Dual.pow da₁ (k + 1)).val := by have h := Dual.pow_val ⟨da₁.val, da₁.der + da₂.der⟩ (k + 1); rw [hpw] at h; exact h.trans (Dual.pow_val da₁ (k + 1)).symm
      have hpd : pd = (Dual.pow da₁ (k + 1)).der + (Dual.pow da₂ (k + 1)).der := by
        have h := Dual.pow_der ⟨da₁.val, da₁.der + da₂.der⟩ k; rw [hpw] at h; rw [Dual.pow_der da₁ k, Dual.pow_der da₂ k, ← hva]; exact h.trans (Q.mul_add _ _ _)
      rw [hpv, hpd]
  | elem op a iha =>
    cases ha₁ : evalDual I σ₁ a with | none => simp [evalDual, ha₁] at h₁ | some da₁ => cases ha₂ : evalDual I σ₂ a with | none => simp [evalDual, ha₂] at h₂ | some da₂ =>
    simp only [evalDual, ha₁] at h₁; simp only [evalDual, ha₂] at h₂; have hva := dual_val_eq_of_primal hp₁ hp₂ ha₁ ha₂; simp only [evalDual, iha ha₁ ha₂]
    cases op with
    | exp | sin | cos => simp only [evalElemDual, Option.some.injEq] at h₁ h₂ ⊢; subst h₁ h₂; simp [← hva, Q.mul_add]
    | log =>
      simp only [evalElemDual] at h₁ h₂ ⊢
      cases hq₁ : Q.div? da₁.der da₁.val with | none => simp [hq₁] at h₁ | some _ => cases hq₂ : Q.div? da₂.der da₂.val with | none => simp [hq₂] at h₂ | some _ =>
      simp only [hq₁, Option.some.injEq] at h₁; simp only [hq₂, Option.some.injEq] at h₂; rw [← hva] at hq₂; rw [Q.div?_add_same hq₁ hq₂]; subst h₁ h₂; rfl

theorem multivariate_chain_rule_subst (I : ElemInterp) (ρ : Env) (f g : Expr) (u x : VarId)
    (hux : u ≠ x) {vg dg vf dfx dfu : Q} (hg : eval I ρ g = some vg) (hdg : eval I ρ (diff g x) = some dg)
    (hf : eval I (envUpdate ρ u vg) f = some vf) (hdfx : eval I (envUpdate ρ u vg) (diff f x) = some dfx)
    (hdfu : eval I (envUpdate ρ u vg) (diff f u) = some dfu) :
    eval I ρ (diff (subst f u g) x) = some (dfx + dfu * dg) := by
  let ρ' := envUpdate ρ u vg
  have hsub := evalDual_subst I (unitSeed ρ x) f g u ((evalDual_unitSeed_eq_eval_diff I ρ x g ⟨vg, dg⟩).mpr ⟨vg, dg, hg, hdg, rfl⟩)
  have hfx := (evalDual_unitSeed_eq_eval_diff I ρ' x f ⟨vf, dfx⟩).mpr ⟨vf, dfx, hf, hdfx, rfl⟩
  have hfu := (evalDual_seedEnv_directional I ρ' u dg f ⟨vf, dfu * dg⟩).mpr ⟨vf, dfu, hf, hdfu, rfl⟩
  have hsum := evalDual_tangent_add I ρ' (unitSeed ρ' x) (seedEnv ρ' u dg) (dualEnvUpdate (unitSeed ρ x) u ⟨vg, dg⟩)
    (fun y => by simp only [unitSeed, seedEnv]; split <;> rfl) (fun y => by simp only [seedEnv]; split <;> rfl)
    (fun y => by simp only [dualEnvUpdate, unitSeed, seedEnv, ρ', envUpdate]; by_cases hyu : y == u <;> simp [hyu]; split <;> rfl)
    (fun y => by
      simp only [dualEnvUpdate, unitSeed, seedEnv]
      by_cases hyu : y == u
      · simp [hyu, beq_false_of_ne ((beq_iff_eq.mp hyu) ▸ hux), Q.zero_add]
      · simp only [hyu, Bool.false_eq_true, ite_false]; by_cases hyx : y == x <;> simp [hyx, Q.add_zero])
    f hfx hfu
  rw [← hsub] at hsum; obtain ⟨_, dv, _, hdv, hdeq⟩ := (evalDual_unitSeed_eq_eval_diff I ρ x (subst f u g) _).mp hsum
  have hdv_eq : dfx + dfu * dg = dv := congrArg Dual.der hdeq; rw [hdv, hdv_eq]

theorem univariate_chain_rule_subst (I : ElemInterp) (ρ : Env) (f g : Expr) (u x : VarId)
    (hux : u ≠ x) (hnf : freeIn x f = false) {vg dg vf dfu : Q}
    (hg : eval I ρ g = some vg) (hdg : eval I ρ (diff g x) = some dg)
    (hf : eval I (envUpdate ρ u vg) f = some vf) (hdfu : eval I (envUpdate ρ u vg) (diff f u) = some dfu) :
    eval I ρ (diff (subst f u g) x) = some (dfu * dg) := by
  simpa [Q.zero_add] using multivariate_chain_rule_subst I ρ f g u x hux hg hdg hf
    (eval_diff_not_free I (envUpdate ρ u vg) f x hnf hf) hdfu

theorem self_subst_chain_rule (I : ElemInterp) (ρ : Env) (f g : Expr) (x : VarId)
    {vg dg vf df : Q} (hg : eval I ρ g = some vg) (hdg : eval I ρ (diff g x) = some dg)
    (hf : eval I (envUpdate ρ x vg) f = some vf) (hdf : eval I (envUpdate ρ x vg) (diff f x) = some df) :
    eval I ρ (diff (subst f x g) x) = some (df * dg) := by
  have hsub := evalDual_subst I (unitSeed ρ x) f g x ((evalDual_unitSeed_eq_eval_diff I ρ x g ⟨vg, dg⟩).mpr ⟨vg, dg, hg, hdg, rfl⟩)
  have hseed : dualEnvUpdate (unitSeed ρ x) x ⟨vg, dg⟩ = seedEnv (envUpdate ρ x vg) x dg := by
    funext y; simp only [dualEnvUpdate, unitSeed, seedEnv, envUpdate]; by_cases h : y == x <;> simp [h]
  rw [hseed, (evalDual_seedEnv_directional I (envUpdate ρ x vg) x dg f ⟨vf, df * dg⟩).mpr ⟨vf, df, hf, hdf, rfl⟩] at hsub
  obtain ⟨_, dv, _, hdv, hdeq⟩ := (evalDual_unitSeed_eq_eval_diff I ρ x (subst f x g) _).mp hsub
  have hdv_eq : df * dg = dv := congrArg Dual.der hdeq; rw [hdv, hdv_eq]

/-! ## 6. Reverse-Mode AD (Adjoint Pullback) & Forward-Reverse Equivalence -/

abbrev AdjEnv := VarId → Q
def adjZero : AdjEnv := fun _ => 0
def adjAdd (a : AdjEnv) (x : VarId) (delta : Q) : AdjEnv := fun y => if y == x then a y + delta else a y

def evalRev (I : ElemInterp) (ρ : Env) : Expr → Q → AdjEnv → Option AdjEnv
  | .const _, _, acc => some acc | .var x, bar, acc => some (adjAdd acc x bar)
  | .add a b, bar, acc => match evalRev I ρ a bar acc with | some acc1 => evalRev I ρ b bar acc1 | none => none
  | .mul a b, bar, acc => match eval I ρ a, eval I ρ b with
    | some va, some vb => match evalRev I ρ a (bar * vb) acc with | some acc1 => evalRev I ρ b (bar * va) acc1 | none => none
    | _, _ => none
  | .div a b, bar, acc => match eval I ρ a, eval I ρ b with
    | some va, some vb => match Q.div? bar vb, Q.div? (-(bar * va)) (vb * vb) with
      | some q1, some q2 => match evalRev I ρ a q1 acc with | some acc1 => evalRev I ρ b q2 acc1 | none => none
      | _, _ => none
    | _, _ => none
  | .pow a 0, _, acc => match eval I ρ a with | some _ => some acc | none => none
  | .pow a (n + 1), bar, acc => match eval I ρ a with | some va => evalRev I ρ a (bar * (Q.ofInt (Int.ofNat (n + 1)) * Q.pow va n)) acc | none => none
  | .elem .exp a, bar, acc => match eval I ρ a with | some va => evalRev I ρ a (bar * I.evalExp va) acc | none => none
  | .elem .sin a, bar, acc => match eval I ρ a with | some va => evalRev I ρ a (bar * I.evalCos va) acc | none => none
  | .elem .cos a, bar, acc => match eval I ρ a with | some va => evalRev I ρ a (bar * -(I.evalSin va)) acc | none => none
  | .elem .log a, bar, acc => match eval I ρ a with | some va => (match Q.div? bar va with | some q => evalRev I ρ a q acc | none => none) | none => none

theorem evalRev_sound (I : ElemInterp) (ρ : Env) (e : Expr) :
    ∀ {v : Q}, eval I ρ e = some v → ∀ (bar : Q) (acc : AdjEnv),
      ∃ acc', evalRev I ρ e bar acc = some acc' ∧ ∀ x dv, eval I ρ (diff e x) = some dv → acc' x = acc x + bar * dv := by
  induction e with
  | const _ => intro _ _ bar acc; exact ⟨acc, rfl, fun _ dv hdv => by injection hdv with h; rw [← h, Q.mul_zero, Q.add_zero]⟩
  | var y =>
    intro _ _ bar acc; refine ⟨adjAdd acc y bar, rfl, fun x dv hdv => ?_⟩
    by_cases hxy : x == y
    · have hyx : y == x := beq_iff_eq.mpr (beq_iff_eq.mp hxy).symm
      simp only [diff, hyx, ite_true, eval, Option.some.injEq] at hdv; subst hdv; simp [adjAdd, hxy, Q.mul_one]
    · have hyx : (y == x) = false := by cases h : (y == x) with | false => rfl | true => exact absurd (beq_iff_eq.mpr (beq_iff_eq.mp h).symm) hxy
      simp only [diff, hyx, Bool.false_eq_true, ite_false, eval, Option.some.injEq] at hdv; subst hdv; simp [adjAdd, hxy, Q.mul_zero, Q.add_zero]
  | add a b iha ihb =>
    intro _ hv bar acc; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some _ => cases hvb : eval I ρ b with | none => simp [eval, hva, hvb] at hv | some _ =>
    obtain ⟨acc1, hrev1, hacc1⟩ := iha hva bar acc; obtain ⟨acc2, hrev2, hacc2⟩ := ihb hvb bar acc1
    refine ⟨acc2, by simp only [evalRev, hrev1, hrev2], fun x dv hdv => ?_⟩
    cases hdva : eval I ρ (diff a x) with | none => simp [diff, eval, hdva] at hdv | some dva => cases hdvb : eval I ρ (diff b x) with | none => simp [diff, eval, hdva, hdvb] at hdv | some dvb =>
    simp only [diff, eval, hdva, hdvb, Option.some.injEq] at hdv; rw [hacc2 x dvb hdvb, hacc1 x dva hdva, ← hdv, Q.mul_add, Q.add_assoc]
  | mul a b iha ihb =>
    intro _ hv bar acc; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va => cases hvb : eval I ρ b with | none => simp [eval, hva, hvb] at hv | some vb =>
    obtain ⟨acc1, hrev1, hacc1⟩ := iha hva (bar * vb) acc; obtain ⟨acc2, hrev2, hacc2⟩ := ihb hvb (bar * va) acc1
    refine ⟨acc2, by simp only [evalRev, hva, hvb, hrev1, hrev2], fun x dv hdv => ?_⟩
    cases hdva : eval I ρ (diff a x) with | none => simp [diff, eval, hdva] at hdv | some dva => cases hdvb : eval I ρ (diff b x) with | none => simp [diff, eval, hdva, hvb, hva, hdvb] at hdv | some dvb =>
    simp only [diff, eval, hdva, hvb, hva, hdvb, Option.some.injEq] at hdv
    rw [hacc2 x dvb hdvb, hacc1 x dva hdva, ← hdv, Q.mul_add, Q.add_assoc]; congr 1; congr 1
    · rw [Q.mul_assoc, Q.mul_comm vb dva, ← Q.mul_assoc, Q.mul_assoc]
    · rw [Q.mul_assoc]
  | div a b iha ihb =>
    intro _ hv bar acc; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va => cases hvb : eval I ρ b with | none => simp [eval, hva, hvb] at hv | some vb =>
    simp only [eval, hva, hvb] at hv; have hbne := ((Q.div?_some_iff _ _ _).mp hv).1; have hbbne := Q.mul_ne_zero hbne hbne
    cases hq1 : Q.div? bar vb with | none => exact absurd ((Q.div?_none_iff _ _).mp hq1) hbne | some q1 =>
    cases hq2 : Q.div? (-(bar * va)) (vb * vb) with | none => exact absurd ((Q.div?_none_iff _ _).mp hq2) hbbne | some q2 =>
    obtain ⟨acc1, hrev1, hacc1⟩ := iha hva q1 acc; obtain ⟨acc2, hrev2, hacc2⟩ := ihb hvb q2 acc1
    refine ⟨acc2, by simp only [evalRev, hva, hvb, hq1, hq2, hrev1, hrev2], fun x dv hdv => ?_⟩
    cases hdva : eval I ρ (diff a x) with | none => simp [diff, Expr.sub, Expr.neg, eval, hdva] at hdv | some dva =>
    cases hdvb : eval I ρ (diff b x) with | none => simp [diff, Expr.sub, Expr.neg, eval, hdva, hvb, hva, hdvb] at hdv | some dvb =>
    simp only [diff, Expr.sub, Expr.neg, eval, hdva, hvb, hva, hdvb, Q.neg_one_mul, ← Q.sub_eq_add_neg] at hdv
    have hqdv := (Q.div?_some_iff _ _ _).mp hdv; have hq1e := (Q.div?_some_iff _ _ _).mp hq1; have hq2e := (Q.div?_some_iff _ _ _).mp hq2
    rw [hacc2 x dvb hdvb, hacc1 x dva hdva, Q.add_assoc]; congr 1; apply Q.eq_of_mul_eq_mul_right hbbne
    calc (q1 * dva + q2 * dvb) * (vb * vb) = ((q1 * vb) * dva) * vb + (q2 * (vb * vb)) * dvb := by
          rw [Q.add_mul]; congr 1
          · rw [← Q.mul_assoc, Q.mul_assoc q1 dva vb, Q.mul_comm dva vb, ← Q.mul_assoc]
          · rw [Q.mul_assoc, Q.mul_comm dvb (vb * vb), ← Q.mul_assoc]
      _ = (bar * dva) * vb + (-(bar * va)) * dvb := by rw [hq1e.2, hq2e.2]
      _ = bar * (dva * vb - va * dvb) := by rw [Q.mul_sub, Q.sub_eq_add_neg, Q.mul_assoc, Q.neg_mul, Q.mul_assoc]
      _ = (bar * dv) * (vb * vb) := by rw [← hqdv.2, Q.mul_assoc]
  | pow a n iha =>
    intro _ hv bar acc; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va =>
    cases n with
    | zero => exact ⟨acc, by simp only [evalRev, hva], fun _ dv hdv => by injection hdv with h; rw [← h, Q.mul_zero, Q.add_zero]⟩
    | succ k =>
      obtain ⟨acc', hrev, hacc⟩ := iha hva (bar * (Q.ofInt (Int.ofNat (k + 1)) * Q.pow va k)) acc
      refine ⟨acc', by simp only [evalRev, hva, hrev], fun x dv hdv => ?_⟩
      cases hdva : eval I ρ (diff a x) with | none => simp [diff, eval, hva, hdva] at hdv | some dva =>
      simp only [diff, eval, hva, hdva, Option.some.injEq] at hdv; rw [hacc x dva hdva, ← hdv, Q.mul_assoc]
  | elem op a iha =>
    intro _ hv bar acc; cases hva : eval I ρ a with | none => simp [eval, hva] at hv | some va =>
    cases op with
    | exp =>
      obtain ⟨acc', hrev, hacc⟩ := iha hva (bar * I.evalExp va) acc; refine ⟨acc', by simp only [evalRev, hva, hrev], fun x dv hdv => ?_⟩
      cases hdva : eval I ρ (diff a x) with | none => simp [diff, eval, evalElem, hva, hdva] at hdv | some dva =>
      simp only [diff, eval, evalElem, hva, hdva, Option.some.injEq] at hdv; rw [hacc x dva hdva, ← hdv, Q.mul_assoc]
    | sin =>
      obtain ⟨acc', hrev, hacc⟩ := iha hva (bar * I.evalCos va) acc; refine ⟨acc', by simp only [evalRev, hva, hrev], fun x dv hdv => ?_⟩
      cases hdva : eval I ρ (diff a x) with | none => simp [diff, eval, evalElem, hva, hdva] at hdv | some dva =>
      simp only [diff, eval, evalElem, hva, hdva, Option.some.injEq] at hdv; rw [hacc x dva hdva, ← hdv, Q.mul_assoc]
    | cos =>
      obtain ⟨acc', hrev, hacc⟩ := iha hva (bar * -(I.evalSin va)) acc; refine ⟨acc', by simp only [evalRev, hva, hrev], fun x dv hdv => ?_⟩
      cases hdva : eval I ρ (diff a x) with | none => simp [diff, Expr.neg, eval, evalElem, hva, hdva] at hdv | some dva =>
      simp only [diff, Expr.neg, eval, evalElem, hva, hdva, Q.neg_one_mul, Option.some.injEq] at hdv; rw [hacc x dva hdva, ← hdv, Q.mul_assoc]
    | log =>
      simp only [eval, hva, evalElem] at hv; cases hi : Q.inv? va with | none => simp [hi] at hv | some _ =>
      have hvne : va ≠ 0 := fun h0 => by have hn := (Q.inv?_none_iff va).mpr h0; rw [hi] at hn; cases hn
      cases hq : Q.div? bar va with | none => exact absurd ((Q.div?_none_iff _ _).mp hq) hvne | some q =>
      obtain ⟨acc', hrev, hacc⟩ := iha hva q acc; refine ⟨acc', by simp only [evalRev, hva, hq, hrev], fun x dv hdv => ?_⟩
      cases hdva : eval I ρ (diff a x) with | none => simp [diff, eval, hdva] at hdv | some dva =>
      simp only [diff, eval, hdva, hva] at hdv; have hqdv := (Q.div?_some_iff _ _ _).mp hdv; have hqe := (Q.div?_some_iff _ _ _).mp hq
      rw [hacc x dva hdva]; congr 1; apply Q.eq_of_mul_eq_mul_right hvne
      calc (q * dva) * va = (q * va) * dva := by rw [Q.mul_assoc, Q.mul_comm dva va, ← Q.mul_assoc]
        _ = (bar * dv) * va := by rw [hqe.2, ← hqdv.2, Q.mul_assoc]

theorem forward_reverse_symbolic_equiv (I : ElemInterp) (ρ : Env) (e : Expr) {v : Q} (hv : eval I ρ e = some v) :
    ∃ g, evalRev I ρ e 1 adjZero = some g ∧
      ∀ x, ∃ d, evalDual I (unitSeed ρ x) e = some d ∧ d.val = v ∧ eval I ρ (diff e x) = some d.der ∧ g x = d.der := by
  obtain ⟨g, hrev, hacc⟩ := evalRev_sound I ρ e hv 1 adjZero; refine ⟨g, hrev, fun x => ?_⟩
  obtain ⟨dv, hdv⟩ := eval_diff_defined_of_eval I ρ x e hv
  exact ⟨⟨v, dv⟩, (evalDual_unitSeed_eq_eval_diff I ρ x e ⟨v, dv⟩).mpr ⟨v, dv, hv, hdv, rfl⟩, rfl, hdv, by simpa [adjZero, Q.zero_add, Q.one_mul] using hacc x dv hdv⟩

def gradDot (g : AdjEnv) (δ : Env) : List VarId → Q | [] => 0 | x :: xs => g x * δ x + gradDot g δ xs
def maskDualEnv (ρ δ : Env) (xs : List VarId) : DualEnv := fun y => if xs.contains y then ⟨ρ y, δ y⟩ else ⟨ρ y, 0⟩

theorem vjp_jvp_adjoint_identity (I : ElemInterp) (ρ δ : Env) (e : Expr) {v : Q}
    (hv : eval I ρ e = some v) (xs : List VarId) (hnodup : xs.Nodup) :
    ∃ g, evalRev I ρ e 1 adjZero = some g ∧ evalDual I (maskDualEnv ρ δ xs) e = some ⟨v, gradDot g δ xs⟩ := by
  obtain ⟨g, hrev, htriple⟩ := forward_reverse_symbolic_equiv I ρ e hv; refine ⟨g, hrev, ?_⟩
  induction xs with
  | nil =>
    have hzero : maskDualEnv ρ δ [] = seedEnv ρ 0 0 := by funext y; simp only [maskDualEnv, seedEnv, List.contains_nil, Bool.false_eq_true, ite_false]; split <;> rfl
    rw [hzero]; obtain ⟨dv, hdv⟩ := eval_diff_defined_of_eval I ρ 0 e hv
    simpa [gradDot, Q.mul_zero] using (evalDual_seedEnv_directional I ρ 0 0 e ⟨v, dv * 0⟩).mpr ⟨v, dv, hv, hdv, rfl⟩
  | cons x rest ih =>
    rw [List.nodup_cons] at hnodup; obtain ⟨d, _, _, hdvx, hgx⟩ := htriple x
    have hx_dual : evalDual I (seedEnv ρ x (δ x)) e = some ⟨v, g x * δ x⟩ := by
      rw [hgx]; exact (evalDual_seedEnv_directional I ρ x (δ x) e ⟨v, d.der * δ x⟩).mpr ⟨v, d.der, hv, hdvx, rfl⟩
    have hsum := evalDual_tangent_add I ρ (seedEnv ρ x (δ x)) (maskDualEnv ρ δ rest) (maskDualEnv ρ δ (x :: rest))
      (fun y => by simp only [seedEnv]; split <;> rfl) (fun y => by simp only [maskDualEnv]; split <;> rfl) (fun y => by simp only [maskDualEnv]; split <;> rfl)
      (fun y => by
        simp only [maskDualEnv, seedEnv, List.contains_cons]
        by_cases hyx : y == x
        · have hy_eq : y = x := beq_iff_eq.mp hyx; subst hy_eq; simp [hnodup.1, Q.add_zero]
        · simp only [hyx, Bool.false_eq_true, Bool.false_or, ite_false]; cases rest.contains y <;> simp [Q.zero_add])
      e hx_dual (ih hnodup.2)
    simpa [gradDot] using hsum

/-! ## 7. Formal Polynomials (`Poly := List Int`) & Degree / Evaluation Agreement -/

abbrev Poly := List Int
def polyEval (p : Poly) (x : Q) : Q := match p with | [] => 0 | c :: cs => Q.ofInt c + x * polyEval cs x
def polyDerivAux (k : Nat) : Poly → Poly | [] => [] | c :: cs => (Int.ofNat k * c) :: polyDerivAux (k + 1) cs
def polyDeriv : Poly → Poly | [] => [] | _ :: cs => polyDerivAux 1 cs
def polyTrim : Poly → Poly | [] => [] | c :: cs => match polyTrim cs with | [] => if c == 0 then [] else [c] | t => c :: t
def polyDeg (p : Poly) : Nat := (polyTrim p).length - 1
def polyToExpr (x : VarId) : Poly → Expr | [] => .const 0 | c :: cs => .add (.const (Q.ofInt c)) (.mul (.var x) (polyToExpr x cs))

theorem polyEval_shift (k : Nat) (p : Poly) (x : Q) :
    polyEval (polyDerivAux (k + 1) p) x = Q.ofInt (Int.ofNat k) * polyEval p x + polyEval (polyDerivAux 1 p) x := by
  induction p generalizing k with
  | nil => simp [polyDerivAux, polyEval, Q.mul_zero, Q.zero_add]
  | cons c cs ih =>
    simp only [polyDerivAux, polyEval]
    have hk : Q.ofInt (Int.ofNat (k + 1) * c) = Q.ofInt (Int.ofNat k) * Q.ofInt c + Q.ofInt (Int.ofNat 1 * c) := by
      have : Int.ofNat (k + 1) * c = Int.ofNat k * c + Int.ofNat 1 * c := by change ((k + 1 : Nat) : Int) * c = ((k : Nat) : Int) * c + ((1 : Nat) : Int) * c; grind
      rw [this, Q.ofInt_add, Q.ofInt_mul]
    have hstep : Q.ofInt (Int.ofNat (k + 1)) = Q.ofInt (Int.ofNat k) + 1 := by
      have : Int.ofNat (k + 1) = Int.ofNat k + 1 := by change ((k + 1 : Nat) : Int) = ((k : Nat) : Int) + 1; omega
      rw [this, Q.ofInt_add, Q.ofInt_one]
    have h1 : Q.ofInt (Int.ofNat 1) = 1 := rfl; have ih1 := ih 1; rw [h1, Q.one_mul] at ih1
    calc Q.ofInt (Int.ofNat (k + 1) * c) + x * polyEval (polyDerivAux (k + 2) cs) x
        = (Q.ofInt (Int.ofNat k) * Q.ofInt c + Q.ofInt (Int.ofNat 1 * c)) + x * ((Q.ofInt (Int.ofNat k) + 1) * polyEval cs x + polyEval (polyDerivAux 1 cs) x) := by rw [hk, ih (k + 1), hstep]
      _ = (Q.ofInt (Int.ofNat k) * Q.ofInt c + Q.ofInt (Int.ofNat 1 * c)) + (Q.ofInt (Int.ofNat k) * (x * polyEval cs x) + x * (polyEval cs x + polyEval (polyDerivAux 1 cs) x)) := by
          congr 1; rw [Q.add_mul, Q.one_mul, Q.mul_add, Q.mul_add, ← Q.mul_assoc, Q.mul_comm x (Q.ofInt _), Q.mul_assoc, Q.add_assoc, ← Q.mul_add]
      _ = Q.ofInt (Int.ofNat k) * (Q.ofInt c + x * polyEval cs x) + (Q.ofInt (Int.ofNat 1 * c) + x * polyEval (polyDerivAux 2 cs) x) := by rw [← ih1, q_add_shuffle, ← Q.mul_add]

theorem polyDeriv_cons_eval (c : Int) (cs : Poly) (x : Q) :
    polyEval (polyDeriv (c :: cs)) x = polyEval cs x + x * polyEval (polyDeriv cs) x := by
  cases cs with
  | nil => simp [polyDeriv, polyDerivAux, polyEval, Q.mul_zero, Q.add_zero]
  | cons c1 rest =>
    simp only [polyDeriv, polyDerivAux, polyEval]
    have h1c : Int.ofNat 1 * c1 = c1 := by change ((1 : Nat) : Int) * c1 = c1; omega
    have h1 : Q.ofInt (Int.ofNat 1) = 1 := rfl
    rw [h1c, polyEval_shift 1 rest x, h1, Q.one_mul, Q.mul_add, ← Q.add_assoc]

theorem polyToExpr_eval_eq (I : ElemInterp) (ρ : Env) (x : VarId) (p : Poly) : eval I ρ (polyToExpr x p) = some (polyEval p (ρ x)) := by
  induction p with | nil => rfl | cons _ _ ih => simp [polyToExpr, polyEval, eval, ih]
theorem polyToExpr_diff_eq_polyDeriv (I : ElemInterp) (ρ : Env) (x : VarId) (p : Poly) :
    eval I ρ (diff (polyToExpr x p) x) = some (polyEval (polyDeriv p) (ρ x)) := by
  induction p with | nil => rfl | cons _ _ ih => simp only [polyToExpr, diff, eval, beq_self_eq_true, ite_true, polyToExpr_eval_eq, ih, Option.some.injEq]; rw [Q.zero_add, Q.one_mul, polyDeriv_cons_eval]
theorem polyToExpr_dual_and_rev_eq_polyDeriv (I : ElemInterp) (ρ : Env) (x : VarId) (p : Poly) :
    evalDual I (unitSeed ρ x) (polyToExpr x p) = some ⟨polyEval p (ρ x), polyEval (polyDeriv p) (ρ x)⟩ ∧
    ∃ g, evalRev I ρ (polyToExpr x p) 1 adjZero = some g ∧ g x = polyEval (polyDeriv p) (ρ x) := by
  have hv := polyToExpr_eval_eq I ρ x p; have hdv := polyToExpr_diff_eq_polyDeriv I ρ x p
  obtain ⟨g, hrev, htriple⟩ := forward_reverse_symbolic_equiv I ρ (polyToExpr x p) hv
  obtain ⟨_, _, _, hddv, hgx⟩ := htriple x; rw [hdv] at hddv; injection hddv with hddv
  exact ⟨(evalDual_unitSeed_eq_eval_diff I ρ x (polyToExpr x p) _).mpr ⟨_, _, hv, hdv, rfl⟩, g, hrev, hgx.trans hddv.symm⟩
theorem polyDerivAux_length (k : Nat) (p : Poly) : (polyDerivAux k p).length = p.length := by
  induction p generalizing k with | nil => rfl | cons _ _ ih => simp [polyDerivAux, ih]
theorem polyDeriv_length (p : Poly) : (polyDeriv p).length = p.length - 1 := by
  cases p with | nil => rfl | cons _ cs => simp [polyDeriv, polyDerivAux_length]

theorem polyTrim_derivAux_length (k : Nat) (hk : k ≥ 1) (p : Poly) : (polyTrim (polyDerivAux k p)).length = (polyTrim p).length := by
  induction p generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyDerivAux, polyTrim]; have hcs := ih (k + 1) (by omega)
    cases h1 : polyTrim (polyDerivAux (k + 1) cs) with
    | nil =>
      rw [h1] at hcs; rw [List.eq_nil_of_length_eq_zero hcs.symm]
      by_cases hc : c = 0
      · simp [hc]
      · have hm : ((k : Nat) : Int) * c ≠ 0 := fun h => (Int.mul_eq_zero.mp h).elim (by omega) hc; simp [hc, hm]
    | cons _ _ => rw [h1] at hcs; cases h2 : polyTrim cs with | nil => rw [h2] at hcs; simp at hcs | cons _ _ => rw [h2] at hcs; simpa using hcs

theorem polyDeg_deriv_exact (p : Poly) (hdeg : polyDeg p ≥ 1) : polyDeg (polyDeriv p) + 1 = polyDeg p := by
  cases p with
  | nil => simp [polyDeg, polyTrim] at hdeg
  | cons c cs =>
    simp only [polyDeg, polyDeriv, polyTrim] at hdeg ⊢; have hlen := polyTrim_derivAux_length 1 (by omega) cs
    cases hcs : polyTrim cs with
    | nil => rw [hcs] at hdeg; by_cases hc : c == 0 <;> simp [hc] at hdeg
    | cons _ _ => rw [hcs] at hlen hdeg; simp only [List.length_cons] at hlen hdeg ⊢; omega
theorem polyDeg_deriv_const (c : Int) : polyDeriv [c] = [] ∧ polyDeg (polyDeriv [c]) = 0 := by simp [polyDeriv, polyDerivAux, polyDeg, polyTrim]

/-! ## 8. Constructive Negative-Control Counterexamples & Master Soundness -/

def zeroElemInterp : ElemInterp := ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0⟩

theorem neg_div_by_zero_undef :
    let e := Expr.div (.const 1) (.var 0); let ρ : Env := fun _ => 0
    eval zeroElemInterp ρ e = none ∧ evalDual zeroElemInterp (unitSeed ρ 0) e = none ∧ evalRev zeroElemInterp ρ e 1 adjZero = none := by
  have h0 : Q.div? (1 : Q) (0 : Q) = none := (Q.div?_none_iff 1 0).mpr rfl
  have hd0 : Dual.div? (Dual.const 1) ⟨0, 1⟩ = none := (Dual.div?_none_iff _ _).mpr rfl
  exact ⟨by simp [eval, h0], by simp [evalDual, unitSeed, seedEnv, hd0], by simp [evalRev, eval, h0]⟩

theorem neg_log_zero_undef :
    let e := Expr.elem .log (.var 0); let ρ : Env := fun _ => 0
    eval zeroElemInterp ρ e = none ∧ evalDual zeroElemInterp (unitSeed ρ 0) e = none ∧ evalRev zeroElemInterp ρ e 1 adjZero = none := by
  have h0 : Q.div? (1 : Q) (0 : Q) = none := (Q.div?_none_iff 1 0).mpr rfl
  have hi0 : Q.inv? (0 : Q) = none := (Q.inv?_none_iff 0).mpr rfl
  exact ⟨by simp [eval, evalElem, hi0], by simp [evalDual, evalElemDual, unitSeed, seedEnv, h0], by simp [evalRev, eval, h0]⟩

theorem neg_missing_chain_inner_factor :
    let g := Expr.add (.mul (.const (Q.ofInt 2)) (.var 0)) (.const 1)
    let f := Expr.pow (.var 0) 2; let ρ : Env := fun _ => 1
    eval zeroElemInterp ρ (diff (subst f 0 g) 0) = some (Q.ofInt 12) ∧ Q.ofInt 12 ≠ Q.ofInt 6 := by
  refine ⟨?_, fun h => by have := Q.ofInt_inj h; omega⟩
  have hval : eval zeroElemInterp (fun _ => 1) (Expr.add (.mul (.const (Q.ofInt 2)) (.var 0)) (.const 1)) = some (Q.ofInt 3) := by
    simp only [eval, Option.some.injEq]; rw [Q.mul_one, ← Q.ofInt_one, ← Q.ofInt_add]; rfl
  have hdg : eval zeroElemInterp (fun _ => 1) (diff (Expr.add (.mul (.const (Q.ofInt 2)) (.var 0)) (.const 1)) 0) = some (Q.ofInt 2) := by
    simp only [diff, eval, beq_self_eq_true, ite_true, Option.some.injEq]; rw [Q.zero_mul, Q.zero_add, Q.mul_one, Q.add_zero]
  have hf : eval zeroElemInterp (envUpdate (fun _ => 1) 0 (Q.ofInt 3)) (.pow (.var 0) 2) = some (Q.ofInt 9) := by
    simp only [eval, envUpdate, beq_self_eq_true, ite_true, Option.some.injEq, Q.pow, Q.mul_one, ← Q.ofInt_mul]; rfl
  have hdf : eval zeroElemInterp (envUpdate (fun _ => 1) 0 (Q.ofInt 3)) (diff (.pow (.var 0) 2) 0) = some (Q.ofInt 6) := by
    simp only [diff, eval, envUpdate, beq_self_eq_true, ite_true, Option.some.injEq, Q.pow, Q.mul_one, ← Q.ofInt_mul]; rfl
  simpa [← Q.ofInt_mul] using self_subst_chain_rule zeroElemInterp (fun _ => 1)
    (.pow (.var 0) 2) (.add (.mul (.const (Q.ofInt 2)) (.var 0)) (.const 1)) 0 hval hdg hf hdf

theorem neg_wrong_quotient_sign :
    let e := Expr.div (.const 1) (.var 0); let ρ : Env := fun _ => 1
    eval zeroElemInterp ρ (diff e 0) = some (Q.ofInt (-1)) ∧ Q.ofInt (-1) ≠ Q.ofInt 1 := by
  refine ⟨?_, fun h => by have := Q.ofInt_inj h; omega⟩
  have hq : Q.div? ((0 : Q) * 1 - 1 * 1) ((1 : Q) * 1) = some (Q.ofInt (-1)) := by
    rw [Q.div?_some_iff]
    refine ⟨fun h => by rw [Q.mul_one] at h; have h1 := Q.ofInt_inj h; change (1 : Int) = 0 at h1; omega, ?_⟩
    rw [Q.mul_one, Q.mul_one, Q.zero_mul, Q.sub_eq_add_neg, Q.zero_add]; exact Quotient.sound (by show (-1 : Int) * 1 = (-1 : Int) * 1; rfl)
  exact diff_quotient_rule zeroElemInterp (fun _ => 1) (.const 1) (.var 0) 0 rfl rfl rfl (diff_var_self_sound _ _ 0) hq

theorem stage1_autodiff_dual_reverse_chain_master_sound
    (I : ElemInterp) (ρ δ : Env) (e : Expr) (p : Poly) (x : VarId)
    (xs : List VarId) (hnodup : xs.Nodup) {v : Q} (hv : eval I ρ e = some v) (hdeg : polyDeg p ≥ 1) :
    (∃ g, evalRev I ρ e 1 adjZero = some g ∧ evalDual I (maskDualEnv ρ δ xs) e = some ⟨v, gradDot g δ xs⟩ ∧
      ∀ y, ∃ d, evalDual I (unitSeed ρ y) e = some d ∧ d.val = v ∧ eval I ρ (diff e y) = some d.der ∧ g y = d.der) ∧
    (eval I ρ (polyToExpr x p) = some (polyEval p (ρ x)) ∧ eval I ρ (diff (polyToExpr x p) x) = some (polyEval (polyDeriv p) (ρ x)) ∧
      polyDeg (polyDeriv p) + 1 = polyDeg p) := by
  obtain ⟨g, hrev, htriple⟩ := forward_reverse_symbolic_equiv I ρ e hv
  obtain ⟨g', hrev', hjvp⟩ := vjp_jvp_adjoint_identity I ρ δ e hv xs hnodup
  rw [hrev] at hrev'; injection hrev' with hg; subst hg
  exact ⟨⟨g, hrev, hjvp, htriple⟩, polyToExpr_eval_eq I ρ x p, polyToExpr_diff_eq_polyDeriv I ρ x p, polyDeg_deriv_exact p hdeg⟩

end Stage1AutodiffDualReverseChainSound
