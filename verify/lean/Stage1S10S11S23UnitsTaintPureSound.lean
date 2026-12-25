/-
  Wave 48 — Stage 1 S10 + S11 + S23 Units, Taint Non-Interference & Pure Closure Soundness
  (`verify/lean/Stage1S10S11S23UnitsTaintPureSound.lean`).

  Zero-trust standalone Lean 4.36 formalization of:
  1. Abelian-Group Base-Unit Dimension Algebra (S10):
     - Canonical SI base-unit dimension exponent vector `(m, s, kg, A, K, mol, cd : Int)`
       with positive rational scale factor.
     - Multiplication adds exponents, division subtracts exponents,
       `(m/s) * (m/s) = m^2/s^2 ≠ m/s^2`.
     - Dimension compatibility is an equivalence relation & congruence.
     - Lossy-truncation-guarded integer rescaling preserves exact physical magnitude,
       plus negative controls rejecting dimension mismatch and lossy truncation.
  2. Non-Interference for Implicit-Flow Taint & Container Element Taint (S11 + S23):
     - Security lattice `{#clean, #secret}` with implicit-flow join on `if` and `match`.
     - Element and field taint preserved across struct construction/projection,
       `.push`, `.map`, `.foldl`, and function return boundaries (rejected unless
       annotated `#secret` or explicitly declassified).
     - Standard two-execution non-interference for expressions, statements, and functions,
       plus negative controls for implicit-flow and container-taint leaks.
  3. Transitive `@pure` Effect Closure (S11):
     - Call graph modeling direct calls, method calls `x.g()`, and higher-order callbacks
       `xs.map(g)`.
     - Proof that a `@pure`-checked call graph can never transitively invoke an effectful
       port, plus a negative control showing why ignoring method/callback edges is unsound.
-/

namespace ZedVerify.Stage1S10S11S23UnitsTaintPureSound

/-! ============================================================================
    PART 1: Abelian-Group Base-Unit Dimension Algebra (S10)
    ============================================================================ -/

/-- Canonical SI base-unit dimension exponent vector `(m, s, kg, A, K, mol, cd)`. -/
structure DimVec where
  m   : Int
  s   : Int
  kg  : Int
  amp : Int
  kel : Int
  mol : Int
  cd  : Int
  deriving DecidableEq

def DimVec.zero : DimVec :=
  { m := 0, s := 0, kg := 0, amp := 0, kel := 0, mol := 0, cd := 0 }

def DimVec.add (a b : DimVec) : DimVec :=
  { m := a.m + b.m, s := a.s + b.s, kg := a.kg + b.kg,
    amp := a.amp + b.amp, kel := a.kel + b.kel, mol := a.mol + b.mol, cd := a.cd + b.cd }

def DimVec.neg (a : DimVec) : DimVec :=
  { m := -a.m, s := -a.s, kg := -a.kg,
    amp := -a.amp, kel := -a.kel, mol := -a.mol, cd := -a.cd }

def DimVec.sub (a b : DimVec) : DimVec :=
  DimVec.add a (DimVec.neg b)

theorem dimVec_add_comm (a b : DimVec) : DimVec.add a b = DimVec.add b a := by
  cases a; cases b; simp [DimVec.add, Int.add_comm]

theorem dimVec_add_assoc (a b c : DimVec) :
    DimVec.add (DimVec.add a b) c = DimVec.add a (DimVec.add b c) := by
  cases a; cases b; cases c; simp [DimVec.add, Int.add_assoc]

theorem dimVec_add_zero (a : DimVec) : DimVec.add a DimVec.zero = a := by
  cases a; simp [DimVec.add, DimVec.zero]

theorem dimVec_zero_add (a : DimVec) : DimVec.add DimVec.zero a = a := by
  cases a; simp [DimVec.add, DimVec.zero]

theorem dimVec_add_neg (a : DimVec) : DimVec.add a (DimVec.neg a) = DimVec.zero := by
  cases a; simp [DimVec.add, DimVec.neg, DimVec.zero, Int.add_right_neg]

theorem dimVec_neg_add (a : DimVec) : DimVec.add (DimVec.neg a) a = DimVec.zero := by
  rw [dimVec_add_comm, dimVec_add_neg]

theorem dimVec_sub_self (a : DimVec) : DimVec.sub a a = DimVec.zero :=
  dimVec_add_neg a

theorem dimVec_add_sub_cancel (a b : DimVec) : DimVec.sub (DimVec.add a b) b = a := by
  unfold DimVec.sub; rw [dimVec_add_assoc, dimVec_add_neg, dimVec_add_zero]

/-- Positive rational scale factor `num / den` with `num > 0` and `den > 0`. -/
structure PosRat where
  num     : Nat
  den     : Nat
  num_pos : 0 < num
  den_pos : 0 < den

def PosRat.one : PosRat :=
  { num := 1, den := 1, num_pos := Nat.zero_lt_one, den_pos := Nat.zero_lt_one }

def PosRat.mul (p q : PosRat) : PosRat :=
  { num := p.num * q.num, den := p.den * q.den,
    num_pos := Nat.mul_pos p.num_pos q.num_pos,
    den_pos := Nat.mul_pos p.den_pos q.den_pos }

def PosRat.inv (p : PosRat) : PosRat :=
  { num := p.den, den := p.num, num_pos := p.den_pos, den_pos := p.num_pos }

def PosRat.div (p q : PosRat) : PosRat := PosRat.mul p (PosRat.inv q)

/-- Exact rational equality `p.num / p.den = q.num / q.den`. -/
def PosRat.Equiv (p q : PosRat) : Prop := p.num * q.den = q.num * p.den

theorem posRat_equiv_refl (p : PosRat) : PosRat.Equiv p p := rfl
theorem posRat_equiv_symm {p q : PosRat} (h : PosRat.Equiv p q) : PosRat.Equiv q p := h.symm

theorem posRat_equiv_trans {p q r : PosRat}
    (hpq : PosRat.Equiv p q) (hqr : PosRat.Equiv q r) : PosRat.Equiv p r := by
  unfold PosRat.Equiv at *
  have h1 : p.num * r.den * q.den = r.num * p.den * q.den := by
    calc p.num * r.den * q.den
        = (p.num * q.den) * r.den := by rw [Nat.mul_right_comm]
      _ = (q.num * p.den) * r.den := by rw [hpq]
      _ = (q.num * r.den) * p.den := by rw [Nat.mul_right_comm]
      _ = (r.num * q.den) * p.den := by rw [hqr]
      _ = r.num * p.den * q.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right q.den_pos h1

theorem posRat_mul_inv_equiv_one (p : PosRat) :
    PosRat.Equiv (PosRat.mul p (PosRat.inv p)) PosRat.one := by
  unfold PosRat.Equiv PosRat.mul PosRat.inv PosRat.one
  simp [Nat.mul_comm]

/-- A physical unit combines a canonical SI dimension vector and a positive rational scale. -/
structure PhysUnit where
  dim   : DimVec
  scale : PosRat

def PhysUnit.mul (u v : PhysUnit) : PhysUnit :=
  { dim := DimVec.add u.dim v.dim, scale := PosRat.mul u.scale v.scale }

def PhysUnit.inv (u : PhysUnit) : PhysUnit :=
  { dim := DimVec.neg u.dim, scale := PosRat.inv u.scale }

def PhysUnit.div (u v : PhysUnit) : PhysUnit :=
  { dim := DimVec.sub u.dim v.dim, scale := PosRat.div u.scale v.scale }

theorem physUnit_mul_adds_exponents (u v : PhysUnit) :
    (PhysUnit.mul u v).dim = DimVec.add u.dim v.dim := rfl

theorem physUnit_div_subtracts_exponents (u v : PhysUnit) :
    (PhysUnit.div u v).dim = DimVec.sub u.dim v.dim := rfl

def unitMeter : PhysUnit :=
  { dim := { m := 1, s := 0, kg := 0, amp := 0, kel := 0, mol := 0, cd := 0 }, scale := PosRat.one }

def unitSecond : PhysUnit :=
  { dim := { m := 0, s := 1, kg := 0, amp := 0, kel := 0, mol := 0, cd := 0 }, scale := PosRat.one }

def unitKilogram : PhysUnit :=
  { dim := { m := 0, s := 0, kg := 1, amp := 0, kel := 0, mol := 0, cd := 0 }, scale := PosRat.one }

def unitMillimeter : PhysUnit :=
  { dim := unitMeter.dim
    scale := { num := 1, den := 1000, num_pos := by decide, den_pos := by decide } }

def unitKilometer : PhysUnit :=
  { dim := unitMeter.dim
    scale := { num := 1000, den := 1, num_pos := by decide, den_pos := by decide } }

def unitMps : PhysUnit := PhysUnit.div unitMeter unitSecond
def unitMps2 : PhysUnit := PhysUnit.div unitMps unitSecond
def unitM2ps2 : PhysUnit := PhysUnit.mul unitMps unitMps

/-- S10 key algebraic separation: `(m/s) * (m/s) = m^2/s^2 ≠ m/s^2`. -/
theorem mps_mul_mps_eq_m2ps2_ne_mps2 :
    (PhysUnit.mul unitMps unitMps).dim =
      { m := 2, s := -2, kg := 0, amp := 0, kel := 0, mol := 0, cd := 0 } ∧
    (PhysUnit.mul unitMps unitMps).dim ≠ unitMps2.dim := by
  refine ⟨rfl, fun h => ?_⟩
  have hm : (2 : Int) = 1 := congrArg DimVec.m h
  omega

/-- Dimension compatibility: two units are compatible iff they share the same base exponents. -/
def DimCompat (u v : PhysUnit) : Prop := u.dim = v.dim

theorem dimCompat_refl (u : PhysUnit) : DimCompat u u := rfl
theorem dimCompat_symm {u v : PhysUnit} (h : DimCompat u v) : DimCompat v u := h.symm
theorem dimCompat_trans {u v w : PhysUnit}
    (h1 : DimCompat u v) (h2 : DimCompat v w) : DimCompat u w := h1.trans h2

theorem dimCompat_equivalence : Equivalence DimCompat :=
  ⟨dimCompat_refl, fun h => dimCompat_symm h, fun h1 h2 => dimCompat_trans h1 h2⟩

theorem dimCompat_mul_congr {u1 u2 v1 v2 : PhysUnit}
    (hu : DimCompat u1 u2) (hv : DimCompat v1 v2) :
    DimCompat (PhysUnit.mul u1 v1) (PhysUnit.mul u2 v2) := by
  unfold DimCompat PhysUnit.mul at *; simp [hu, hv]

theorem dimCompat_div_congr {u1 u2 v1 v2 : PhysUnit}
    (hu : DimCompat u1 u2) (hv : DimCompat v1 v2) :
    DimCompat (PhysUnit.div u1 v1) (PhysUnit.div u2 v2) := by
  unfold DimCompat PhysUnit.div at *; simp [hu, hv]

/-- Integer-valued physical quantity with an attached unit. -/
structure IntQty where
  val  : Int
  unit : PhysUnit

/-- Exact physical magnitude equality in base SI units (cross-multiplied, zero rounding). -/
def ExactMagEq (q1 q2 : IntQty) : Prop :=
  DimCompat q1.unit q2.unit ∧
  q1.val * (q1.unit.scale.num : Int) * (q2.unit.scale.den : Int) =
    q2.val * (q2.unit.scale.num : Int) * (q1.unit.scale.den : Int)

/-- Lossy-truncation-guarded integer rescaling from `q.unit` to `target`. -/
def rescaleIntQtyGuarded (q : IntQty) (target : PhysUnit) : Option IntQty :=
  let num : Int := q.val * (q.unit.scale.num : Int) * (target.scale.den : Int)
  let den : Int := (q.unit.scale.den : Int) * (target.scale.num : Int)
  if q.unit.dim == target.dim && num % den == 0 then
    some { val := num / den, unit := target }
  else
    none

theorem rescaleIntQtyGuarded_preserves_exact_magnitude
    (q q' : IntQty) (target : PhysUnit)
    (hres : rescaleIntQtyGuarded q target = some q') :
    q'.unit = target ∧ ExactMagEq q q' := by
  unfold rescaleIntQtyGuarded at hres
  dsimp only at hres
  split at hres
  · rename_i hcond
    injection hres with hq
    subst hq
    have hpair := Bool.and_eq_true_iff.mp hcond
    have hdim : q.unit.dim = target.dim := by simpa using hpair.1
    have hmod : (q.val * (q.unit.scale.num : Int) * (target.scale.den : Int)) %
        ((q.unit.scale.den : Int) * (target.scale.num : Int)) = 0 := by simpa using hpair.2
    refine ⟨rfl, hdim, ?_⟩
    have hdvd : ((q.unit.scale.den : Int) * (target.scale.num : Int)) ∣
        (q.val * (q.unit.scale.num : Int) * (target.scale.den : Int)) :=
      Int.dvd_of_emod_eq_zero hmod
    have hcancel := Int.ediv_mul_cancel hdvd
    calc q.val * (q.unit.scale.num : Int) * (target.scale.den : Int)
        = (q.val * (q.unit.scale.num : Int) * (target.scale.den : Int) /
            ((q.unit.scale.den : Int) * (target.scale.num : Int))) *
            ((q.unit.scale.den : Int) * (target.scale.num : Int)) := hcancel.symm
      _ = (q.val * (q.unit.scale.num : Int) * (target.scale.den : Int) /
            ((q.unit.scale.den : Int) * (target.scale.num : Int))) *
            (target.scale.num : Int) * (q.unit.scale.den : Int) := by
          rw [Int.mul_comm (q.unit.scale.den : Int) (target.scale.num : Int), ← Int.mul_assoc]
  · cases hres

theorem rescaleIntQtyGuarded_rejects_dim_mismatch (q : IntQty) (target : PhysUnit)
    (hneq : q.unit.dim ≠ target.dim) :
    rescaleIntQtyGuarded q target = none := by
  unfold rescaleIntQtyGuarded; dsimp only
  have hbeq : (q.unit.dim == target.dim) = false := by
    cases hb : (q.unit.dim == target.dim)
    · rfl
    · exfalso; exact hneq (by simpa using hb)
  simp [hbeq]

theorem rescale_2000mm_to_2m :
    rescaleIntQtyGuarded { val := 2000, unit := unitMillimeter } unitMeter =
      some { val := 2, unit := unitMeter } := rfl

theorem rescale_1500mm_to_m_rejected :
    rescaleIntQtyGuarded { val := 1500, unit := unitMillimeter } unitMeter = none := rfl

/-! ============================================================================
    PART 2: Non-Interference for Implicit-Flow & Container Element Taint (S11 + S23)
    ============================================================================ -/

/-- Two-point security taint lattice `{#clean, #secret}`. -/
inductive Taint where
  | clean
  | secret
  deriving DecidableEq

def Taint.le : Taint → Taint → Bool
  | .clean, _ => true
  | .secret, .secret => true
  | .secret, .clean => false

def Taint.join : Taint → Taint → Taint
  | .clean, t => t
  | .secret, _ => .secret

def Taint.meet : Taint → Taint → Taint
  | .secret, t => t
  | .clean, _ => .clean

theorem taint_le_refl (t : Taint) : Taint.le t t = true := by cases t <;> rfl

theorem taint_le_antisymm {a b : Taint}
    (h1 : Taint.le a b = true) (h2 : Taint.le b a = true) : a = b := by
  cases a <;> cases b <;> simp [Taint.le] at h1 h2 ⊢

theorem taint_le_trans {a b c : Taint}
    (h1 : Taint.le a b = true) (h2 : Taint.le b c = true) : Taint.le a c = true := by
  cases a <;> cases b <;> cases c <;> simp [Taint.le] at h1 h2 ⊢

theorem taint_join_comm (a b : Taint) : Taint.join a b = Taint.join b a := by
  cases a <;> cases b <;> rfl

theorem taint_join_assoc (a b c : Taint) :
    Taint.join (Taint.join a b) c = Taint.join a (Taint.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem taint_join_eq_clean {a b : Taint} (h : Taint.join a b = .clean) :
    a = .clean ∧ b = .clean := by
  cases a <;> cases b <;> simp [Taint.join] at h ⊢

abbrev Var := Nat

/-- Runtime values: integers, booleans, 2-field structs, and integer arrays. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vStruct (f0 f1 : Int)
  | vArr (xs : List Int)

/-- Taint-annotated types tracking per-field struct taint and container length/element taint. -/
inductive TaintTy where
  | tInt (t : Taint)
  | tBool (t : Taint)
  | tStruct (t0 t1 : Taint)
  | tArr (lenT elemT : Taint)
  deriving DecidableEq

def TaintTy.raise (pc : Taint) : TaintTy → TaintTy
  | .tInt t => .tInt (Taint.join pc t)
  | .tBool t => .tBool (Taint.join pc t)
  | .tStruct t0 t1 => .tStruct (Taint.join pc t0) (Taint.join pc t1)
  | .tArr lt et => .tArr (Taint.join pc lt) (Taint.join pc et)

def TaintTy.join : TaintTy → TaintTy → Option TaintTy
  | .tInt a, .tInt b => some (.tInt (Taint.join a b))
  | .tBool a, .tBool b => some (.tBool (Taint.join a b))
  | .tStruct a0 a1, .tStruct b0 b1 => some (.tStruct (Taint.join a0 b0) (Taint.join a1 b1))
  | .tArr l1 e1, .tArr l2 e2 => some (.tArr (Taint.join l1 l2) (Taint.join e1 e2))
  | _, _ => none

def TaintTy.le : TaintTy → TaintTy → Bool
  | .tInt a, .tInt b => Taint.le a b
  | .tBool a, .tBool b => Taint.le a b
  | .tStruct a0 a1, .tStruct b0 b1 => Taint.le a0 b0 && Taint.le a1 b1
  | .tArr l1 e1, .tArr l2 e2 => Taint.le l1 l2 && Taint.le e1 e2
  | _, _ => false

/-- Low-equivalence of runtime values at a taint-annotated type. -/
def LowEqVal : TaintTy → Val → Val → Prop
  | .tInt t, .vInt a, .vInt b => t = .clean → a = b
  | .tBool t, .vBool a, .vBool b => t = .clean → a = b
  | .tStruct t0 t1, .vStruct a0 a1, .vStruct b0 b1 =>
      (t0 = .clean → a0 = b0) ∧ (t1 = .clean → a1 = b1)
  | .tArr lt et, .vArr xs, .vArr ys =>
      (lt = .clean → xs.length = ys.length) ∧ (et = .clean → xs = ys)
  | _, _, _ => False

theorem lowEqVal_refl_left {ty : TaintTy} {v1 v2 : Val} (h : LowEqVal ty v1 v2) :
    LowEqVal ty v1 v1 := by
  cases ty <;> cases v1 <;> cases v2 <;> simp [LowEqVal] at h ⊢

theorem lowEqVal_refl_right {ty : TaintTy} {v1 v2 : Val} (h : LowEqVal ty v1 v2) :
    LowEqVal ty v2 v2 := by
  cases ty <;> cases v1 <;> cases v2 <;> simp [LowEqVal] at h ⊢

theorem lowEqVal_mono {ty1 ty2 : TaintTy} {v1 v2 : Val}
    (hle : TaintTy.le ty1 ty2 = true) (heq : LowEqVal ty1 v1 v2) :
    LowEqVal ty2 v1 v2 := by
  cases ty1 <;> cases ty2 <;> simp [TaintTy.le] at hle
  · cases v1 <;> cases v2 <;> simp [LowEqVal] at heq ⊢
    rename_i t1 t2 _ _; intro ht2; subst ht2
    cases t1 with | clean => exact heq rfl | secret => cases hle
  · cases v1 <;> cases v2 <;> simp [LowEqVal] at heq ⊢
    rename_i t1 t2 _ _; intro ht2; subst ht2
    cases t1 with | clean => exact heq rfl | secret => cases hle
  · cases v1 <;> cases v2 <;> simp [LowEqVal] at heq ⊢
    rename_i a0 a1 b0 b1 _ _ _ _
    refine ⟨fun hb0 => ?_, fun hb1 => ?_⟩
    · subst hb0; cases a0 with | clean => exact heq.1 rfl | secret => cases hle.1
    · subst hb1; cases a1 with | clean => exact heq.2 rfl | secret => cases hle.2
  · cases v1 <;> cases v2 <;> simp [LowEqVal] at heq ⊢
    rename_i l1 e1 l2 e2 _ _
    refine ⟨fun hl2 => ?_, fun he2 => ?_⟩
    · subst hl2; cases l1 with | clean => exact heq.1 rfl | secret => cases hle.1
    · subst he2; cases e1 with | clean => exact heq.2 rfl | secret => cases hle.2

theorem lowEqVal_raise_secret (ty : TaintTy) {v1 v2 : Val}
    (h1 : LowEqVal ty v1 v1) (h2 : LowEqVal ty v2 v2) :
    LowEqVal (TaintTy.raise .secret ty) v1 v2 := by
  cases ty <;> cases v1 <;> cases v2 <;> simp [LowEqVal, TaintTy.raise, Taint.join] at h1 h2 ⊢

theorem taintTy_join_le_left {a b j : TaintTy} (h : TaintTy.join a b = some j) :
    TaintTy.le a j = true := by
  cases a <;> cases b <;> simp [TaintTy.join] at h
  all_goals subst h; simp [TaintTy.le, Taint.le, Taint.join]
  all_goals first
    | (rename_i x y; cases x <;> cases y <;> rfl)
    | (rename_i x0 x1 y0 y1; constructor <;>
        (first | (cases x0 <;> cases y0 <;> rfl) | (cases x1 <;> cases y1 <;> rfl)))

theorem taintTy_join_le_right {a b j : TaintTy} (h : TaintTy.join a b = some j) :
    TaintTy.le b j = true := by
  cases a <;> cases b <;> simp [TaintTy.join] at h
  all_goals subst h; simp [TaintTy.le, Taint.le, Taint.join]
  all_goals first
    | (rename_i x y; cases x <;> cases y <;> rfl)
    | (rename_i x0 x1 y0 y1; constructor <;>
        (first | (cases x0 <;> cases y0 <;> rfl) | (cases x1 <;> cases y1 <;> rfl)))

theorem taintTy_raise_clean (ty : TaintTy) : TaintTy.raise .clean ty = ty := by
  cases ty <;> rfl

/-- Expressions covering scalars, structs, `.push`, `.map`, `.foldl`, `if`, `match`, and declassify. -/
inductive Expr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | var (x : Var)
  | add (a b : Expr)
  | eqInt (a b : Expr)
  | mkStruct (f0 f1 : Expr)
  | field0 (s : Expr)
  | field1 (s : Expr)
  | emptyArr
  | push (arr elem : Expr)
  | mapAdd (arr delta : Expr)
  | foldlSum (arr init : Expr)
  | ifExpr (cond tBr eBr : Expr)
  | matchBool (scrut tBr fBr : Expr)
  | declassifyInt (e : Expr)

abbrev Env := Var → Val
abbrev TEnv := Var → TaintTy

def envUpdate (σ : Env) (x : Var) (v : Val) : Env :=
  fun y => if y == x then v else σ y

def LowEqEnv (Γ : TEnv) (σ1 σ2 : Env) : Prop :=
  ∀ x, LowEqVal (Γ x) (σ1 x) (σ2 x)

def evalExpr (σ : Env) : Expr → Option Val
  | .litInt n => some (.vInt n)
  | .litBool b => some (.vBool b)
  | .var x => some (σ x)
  | .add a b =>
      match evalExpr σ a, evalExpr σ b with
      | some (.vInt x), some (.vInt y) => some (.vInt (x + y))
      | _, _ => none
  | .eqInt a b =>
      match evalExpr σ a, evalExpr σ b with
      | some (.vInt x), some (.vInt y) => some (.vBool (x == y))
      | _, _ => none
  | .mkStruct a b =>
      match evalExpr σ a, evalExpr σ b with
      | some (.vInt x), some (.vInt y) => some (.vStruct x y)
      | _, _ => none
  | .field0 s =>
      match evalExpr σ s with | some (.vStruct x _) => some (.vInt x) | _ => none
  | .field1 s =>
      match evalExpr σ s with | some (.vStruct _ y) => some (.vInt y) | _ => none
  | .emptyArr => some (.vArr [])
  | .push arr elem =>
      match evalExpr σ arr, evalExpr σ elem with
      | some (.vArr xs), some (.vInt v) => some (.vArr (xs ++ [v]))
      | _, _ => none
  | .mapAdd arr delta =>
      match evalExpr σ arr, evalExpr σ delta with
      | some (.vArr xs), some (.vInt d) => some (.vArr (xs.map (fun x => x + d)))
      | _, _ => none
  | .foldlSum arr init =>
      match evalExpr σ arr, evalExpr σ init with
      | some (.vArr xs), some (.vInt z) => some (.vInt (xs.foldl (fun acc x => acc + x) z))
      | _, _ => none
  | .ifExpr cond tBr eBr =>
      match evalExpr σ cond with
      | some (.vBool true) => evalExpr σ tBr
      | some (.vBool false) => evalExpr σ eBr
      | _ => none
  | .matchBool scrut tBr fBr =>
      match evalExpr σ scrut with
      | some (.vBool true) => evalExpr σ tBr
      | some (.vBool false) => evalExpr σ fBr
      | _ => none
  | .declassifyInt e =>
      match evalExpr σ e with | some (.vInt n) => some (.vInt n) | _ => none

/-- Declassify-free taint typing judgment for expressions. -/
inductive ExprHasTy (Γ : TEnv) : Expr → TaintTy → Prop where
  | litInt (n : Int) : ExprHasTy Γ (.litInt n) (.tInt .clean)
  | litBool (b : Bool) : ExprHasTy Γ (.litBool b) (.tBool .clean)
  | var (x : Var) : ExprHasTy Γ (.var x) (Γ x)
  | add {a b : Expr} {ta tb : Taint}
      (ha : ExprHasTy Γ a (.tInt ta)) (hb : ExprHasTy Γ b (.tInt tb)) :
      ExprHasTy Γ (.add a b) (.tInt (Taint.join ta tb))
  | eqInt {a b : Expr} {ta tb : Taint}
      (ha : ExprHasTy Γ a (.tInt ta)) (hb : ExprHasTy Γ b (.tInt tb)) :
      ExprHasTy Γ (.eqInt a b) (.tBool (Taint.join ta tb))
  | mkStruct {a b : Expr} {t0 t1 : Taint}
      (ha : ExprHasTy Γ a (.tInt t0)) (hb : ExprHasTy Γ b (.tInt t1)) :
      ExprHasTy Γ (.mkStruct a b) (.tStruct t0 t1)
  | field0 {s : Expr} {t0 t1 : Taint} (hs : ExprHasTy Γ s (.tStruct t0 t1)) :
      ExprHasTy Γ (.field0 s) (.tInt t0)
  | field1 {s : Expr} {t0 t1 : Taint} (hs : ExprHasTy Γ s (.tStruct t0 t1)) :
      ExprHasTy Γ (.field1 s) (.tInt t1)
  | emptyArr : ExprHasTy Γ .emptyArr (.tArr .clean .clean)
  | push {arr elem : Expr} {lt et te : Taint}
      (ha : ExprHasTy Γ arr (.tArr lt et)) (he : ExprHasTy Γ elem (.tInt te)) :
      ExprHasTy Γ (.push arr elem) (.tArr lt (Taint.join et te))
  | mapAdd {arr delta : Expr} {lt et td : Taint}
      (ha : ExprHasTy Γ arr (.tArr lt et)) (hd : ExprHasTy Γ delta (.tInt td)) :
      ExprHasTy Γ (.mapAdd arr delta) (.tArr lt (Taint.join et td))
  | foldlSum {arr init : Expr} {lt et ti : Taint}
      (ha : ExprHasTy Γ arr (.tArr lt et)) (hi : ExprHasTy Γ init (.tInt ti)) :
      ExprHasTy Γ (.foldlSum arr init) (.tInt (Taint.join ti (Taint.join lt et)))
  | ifExpr {cond tBr eBr : Expr} {tc : Taint} {ty1 ty2 tyJ : TaintTy}
      (hc : ExprHasTy Γ cond (.tBool tc))
      (ht : ExprHasTy Γ tBr ty1) (he : ExprHasTy Γ eBr ty2)
      (hjoin : TaintTy.join ty1 ty2 = some tyJ) :
      ExprHasTy Γ (.ifExpr cond tBr eBr) (TaintTy.raise tc tyJ)
  | matchBool {scrut tBr fBr : Expr} {tc : Taint} {ty1 ty2 tyJ : TaintTy}
      (hs : ExprHasTy Γ scrut (.tBool tc))
      (ht : ExprHasTy Γ tBr ty1) (hf : ExprHasTy Γ fBr ty2)
      (hjoin : TaintTy.join ty1 ty2 = some tyJ) :
      ExprHasTy Γ (.matchBool scrut tBr fBr) (TaintTy.raise tc tyJ)

private theorem branch_expr_ni {tc : Taint} {ty1 ty2 tyJ : TaintTy}
    {b1 b2 : Bool} {vt1 vt2 ve1 ve2 : Val}
    (hjoin : TaintTy.join ty1 ty2 = some tyJ)
    (hlc : tc = .clean → b1 = b2)
    (hlt : LowEqVal ty1 vt1 vt2) (hle : LowEqVal ty2 ve1 ve2) :
    LowEqVal (TaintTy.raise tc tyJ) (if b1 then vt1 else ve1) (if b2 then vt2 else ve2) := by
  have ht1 : LowEqVal tyJ vt1 vt1 := lowEqVal_mono (taintTy_join_le_left hjoin) (lowEqVal_refl_left hlt)
  have ht2 : LowEqVal tyJ vt2 vt2 := lowEqVal_mono (taintTy_join_le_left hjoin) (lowEqVal_refl_right hlt)
  have he1 : LowEqVal tyJ ve1 ve1 := lowEqVal_mono (taintTy_join_le_right hjoin) (lowEqVal_refl_left hle)
  have he2 : LowEqVal tyJ ve2 ve2 := lowEqVal_mono (taintTy_join_le_right hjoin) (lowEqVal_refl_right hle)
  cases tc with
  | clean =>
      rw [taintTy_raise_clean]
      have hb := hlc rfl; subst hb
      cases b1 with
      | true => exact lowEqVal_mono (taintTy_join_le_left hjoin) hlt
      | false => exact lowEqVal_mono (taintTy_join_le_right hjoin) hle
  | secret =>
      cases b1 <;> cases b2
      · exact lowEqVal_raise_secret tyJ he1 he2
      · exact lowEqVal_raise_secret tyJ he1 ht2
      · exact lowEqVal_raise_secret tyJ ht1 he2
      · exact lowEqVal_raise_secret tyJ ht1 ht2

/-- Expression evaluation preserves low-equivalence across two executions (S11 + S23). -/
theorem expr_noninterference {Γ : TEnv} {e : Expr} {ty : TaintTy}
    (ht : ExprHasTy Γ e ty) :
    ∀ {σ1 σ2 : Env}, LowEqEnv Γ σ1 σ2 →
      ∃ v1 v2, evalExpr σ1 e = some v1 ∧ evalExpr σ2 e = some v2 ∧ LowEqVal ty v1 v2 := by
  induction ht with
  | litInt n => intro _ _ _; exact ⟨.vInt n, .vInt n, rfl, rfl, fun _ => rfl⟩
  | litBool b => intro _ _ _; exact ⟨.vBool b, .vBool b, rfl, rfl, fun _ => rfl⟩
  | var x => intro σ1 σ2 hσ; exact ⟨σ1 x, σ2 x, rfl, rfl, hσ x⟩
  | add _ _ iha ihb =>
      intro σ1 σ2 hσ
      rcases iha hσ with ⟨v1, v2, h1, h2, hl1⟩
      rcases ihb hσ with ⟨w1, w2, h3, h4, hl2⟩
      cases v1 <;> cases v2 <;> simp [LowEqVal] at hl1
      cases w1 <;> cases w2 <;> simp [LowEqVal] at hl2
      rename_i x1 x2 y1 y2
      refine ⟨.vInt (x1 + y1), .vInt (x2 + y2), by simp [evalExpr, h1, h3],
        by simp [evalExpr, h2, h4], fun hj => ?_⟩
      rcases taint_join_eq_clean hj with ⟨ha, hb⟩; rw [hl1 ha, hl2 hb]
  | eqInt _ _ iha ihb =>
      intro σ1 σ2 hσ
      rcases iha hσ with ⟨v1, v2, h1, h2, hl1⟩
      rcases ihb hσ with ⟨w1, w2, h3, h4, hl2⟩
      cases v1 <;> cases v2 <;> simp [LowEqVal] at hl1
      cases w1 <;> cases w2 <;> simp [LowEqVal] at hl2
      rename_i x1 x2 y1 y2
      refine ⟨.vBool (x1 == y1), .vBool (x2 == y2), by simp [evalExpr, h1, h3],
        by simp [evalExpr, h2, h4], fun hj => ?_⟩
      rcases taint_join_eq_clean hj with ⟨ha, hb⟩; rw [hl1 ha, hl2 hb]
  | mkStruct _ _ iha ihb =>
      intro σ1 σ2 hσ
      rcases iha hσ with ⟨v1, v2, h1, h2, hl1⟩
      rcases ihb hσ with ⟨w1, w2, h3, h4, hl2⟩
      cases v1 <;> cases v2 <;> simp [LowEqVal] at hl1
      cases w1 <;> cases w2 <;> simp [LowEqVal] at hl2
      rename_i x1 x2 y1 y2
      exact ⟨.vStruct x1 y1, .vStruct x2 y2, by simp [evalExpr, h1, h3],
        by simp [evalExpr, h2, h4], ⟨hl1, hl2⟩⟩
  | field0 _ ihs =>
      intro σ1 σ2 hσ
      rcases ihs hσ with ⟨v1, v2, h1, h2, hl⟩
      cases v1 <;> cases v2 <;> simp [LowEqVal] at hl
      rename_i a0 _ b0 _
      exact ⟨.vInt a0, .vInt b0, by simp [evalExpr, h1], by simp [evalExpr, h2], hl.1⟩
  | field1 _ ihs =>
      intro σ1 σ2 hσ
      rcases ihs hσ with ⟨v1, v2, h1, h2, hl⟩
      cases v1 <;> cases v2 <;> simp [LowEqVal] at hl
      rename_i _ a1 _ b1
      exact ⟨.vInt a1, .vInt b1, by simp [evalExpr, h1], by simp [evalExpr, h2], hl.2⟩
  | emptyArr =>
      intro _ _ _; exact ⟨.vArr [], .vArr [], rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  | push _ _ iha ihe =>
      intro σ1 σ2 hσ
      rcases iha hσ with ⟨v1, v2, h1, h2, hl1⟩
      rcases ihe hσ with ⟨w1, w2, h3, h4, hl2⟩
      cases v1 <;> cases v2 <;> simp [LowEqVal] at hl1
      cases w1 <;> cases w2 <;> simp [LowEqVal] at hl2
      rename_i xs ys x y
      refine ⟨.vArr (xs ++ [x]), .vArr (ys ++ [y]), by simp [evalExpr, h1, h3],
        by simp [evalExpr, h2, h4], ⟨fun hlt => by simp [hl1.1 hlt], fun hj => ?_⟩⟩
      rcases taint_join_eq_clean hj with ⟨het, hte⟩; rw [hl1.2 het, hl2 hte]
  | mapAdd _ _ iha ihd =>
      intro σ1 σ2 hσ
      rcases iha hσ with ⟨v1, v2, h1, h2, hl1⟩
      rcases ihd hσ with ⟨w1, w2, h3, h4, hl2⟩
      cases v1 <;> cases v2 <;> simp [LowEqVal] at hl1
      cases w1 <;> cases w2 <;> simp [LowEqVal] at hl2
      rename_i xs ys d1 d2
      refine ⟨.vArr (xs.map (fun x => x + d1)), .vArr (ys.map (fun x => x + d2)),
        by simp [evalExpr, h1, h3], by simp [evalExpr, h2, h4],
        ⟨fun hlt => by simp [hl1.1 hlt], fun hj => ?_⟩⟩
      rcases taint_join_eq_clean hj with ⟨het, htd⟩; rw [hl1.2 het, hl2 htd]
  | foldlSum _ _ iha ihi =>
      intro σ1 σ2 hσ
      rcases iha hσ with ⟨v1, v2, h1, h2, hl1⟩
      rcases ihi hσ with ⟨w1, w2, h3, h4, hl2⟩
      cases v1 <;> cases v2 <;> simp [LowEqVal] at hl1
      cases w1 <;> cases w2 <;> simp [LowEqVal] at hl2
      rename_i xs ys z1 z2
      refine ⟨.vInt (xs.foldl (fun acc x => acc + x) z1),
        .vInt (ys.foldl (fun acc x => acc + x) z2),
        by simp [evalExpr, h1, h3], by simp [evalExpr, h2, h4], fun hj => ?_⟩
      rcases taint_join_eq_clean hj with ⟨hti, hle⟩
      rcases taint_join_eq_clean hle with ⟨_, het⟩
      rw [hl1.2 het, hl2 hti]
  | ifExpr _ _ _ hjoin ihc iht ihe =>
      intro σ1 σ2 hσ
      rcases ihc hσ with ⟨vc1, vc2, hc1, hc2, hlc⟩
      cases vc1 <;> cases vc2 <;> simp [LowEqVal] at hlc
      rename_i b1 b2
      rcases iht hσ with ⟨vt1, vt2, ht1, ht2, hlt⟩
      rcases ihe hσ with ⟨ve1, ve2, he1, he2, hle⟩
      refine ⟨if b1 then vt1 else ve1, if b2 then vt2 else ve2, ?_, ?_,
        branch_expr_ni hjoin hlc hlt hle⟩
      · cases b1 <;> simp [evalExpr, hc1, ht1, he1]
      · cases b2 <;> simp [evalExpr, hc2, ht2, he2]
  | matchBool _ _ _ hjoin ihs iht ihf =>
      intro σ1 σ2 hσ
      rcases ihs hσ with ⟨vc1, vc2, hc1, hc2, hlc⟩
      cases vc1 <;> cases vc2 <;> simp [LowEqVal] at hlc
      rename_i b1 b2
      rcases iht hσ with ⟨vt1, vt2, ht1, ht2, hlt⟩
      rcases ihf hσ with ⟨vf1, vf2, hf1, hf2, hlf⟩
      refine ⟨if b1 then vt1 else vf1, if b2 then vt2 else vf2, ?_, ?_,
        branch_expr_ni hjoin hlc hlt hlf⟩
      · cases b1 <;> simp [evalExpr, hc1, ht1, hf1]
      · cases b2 <;> simp [evalExpr, hc2, ht2, hf2]

/-- Imperative statements with `if` and `match` implicit-flow control regions. -/
inductive Stmt where
  | skip
  | assign (x : Var) (e : Expr)
  | seq (s1 s2 : Stmt)
  | ifStmt (cond : Expr) (tBr eBr : Stmt)
  | matchBoolStmt (scrut : Expr) (tBr fBr : Stmt)

def evalStmt (σ : Env) : Stmt → Option Env
  | .skip => some σ
  | .assign x e => match evalExpr σ e with | some v => some (envUpdate σ x v) | none => none
  | .seq s1 s2 => match evalStmt σ s1 with | some σ' => evalStmt σ' s2 | none => none
  | .ifStmt cond tBr eBr =>
      match evalExpr σ cond with
      | some (.vBool true) => evalStmt σ tBr
      | some (.vBool false) => evalStmt σ eBr
      | _ => none
  | .matchBoolStmt scrut tBr fBr =>
      match evalExpr σ scrut with
      | some (.vBool true) => evalStmt σ tBr
      | some (.vBool false) => evalStmt σ fBr
      | _ => none

/-- Statement taint typing under program-counter label `pc`. -/
inductive StmtWellTyped (Γ : TEnv) : Taint → Stmt → Prop where
  | skip (pc : Taint) : StmtWellTyped Γ pc .skip
  | assign {pc : Taint} {x : Var} {e : Expr} {ty : TaintTy}
      (he : ExprHasTy Γ e ty)
      (hsub : TaintTy.le (TaintTy.raise pc ty) (Γ x) = true) :
      StmtWellTyped Γ pc (.assign x e)
  | seq {pc : Taint} {s1 s2 : Stmt}
      (h1 : StmtWellTyped Γ pc s1) (h2 : StmtWellTyped Γ pc s2) :
      StmtWellTyped Γ pc (.seq s1 s2)
  | ifStmt {pc tc : Taint} {cond : Expr} {tBr eBr : Stmt}
      (hc : ExprHasTy Γ cond (.tBool tc))
      (ht : StmtWellTyped Γ (Taint.join pc tc) tBr)
      (he : StmtWellTyped Γ (Taint.join pc tc) eBr) :
      StmtWellTyped Γ pc (.ifStmt cond tBr eBr)
  | matchBoolStmt {pc tc : Taint} {scrut : Expr} {tBr fBr : Stmt}
      (hs : ExprHasTy Γ scrut (.tBool tc))
      (ht : StmtWellTyped Γ (Taint.join pc tc) tBr)
      (hf : StmtWellTyped Γ (Taint.join pc tc) fBr) :
      StmtWellTyped Γ pc (.matchBoolStmt scrut tBr fBr)

theorem lowEqEnv_refl_left {Γ : TEnv} {σ1 σ2 : Env} (h : LowEqEnv Γ σ1 σ2) :
    LowEqEnv Γ σ1 σ1 := fun x => lowEqVal_refl_left (h x)

theorem lowEqEnv_symm {Γ : TEnv} {σ1 σ2 : Env} (h : LowEqEnv Γ σ1 σ2) :
    LowEqEnv Γ σ2 σ1 := by
  intro x; have hx := h x
  cases hgx : Γ x <;> cases h1 : σ1 x <;> cases h2 : σ2 x <;>
    simp [LowEqVal, hgx, h1, h2] at hx ⊢
  · intro hc; exact (hx hc).symm
  · intro hc; exact (hx hc).symm
  · exact ⟨fun hc => (hx.1 hc).symm, fun hc => (hx.2 hc).symm⟩
  · exact ⟨fun hc => (hx.1 hc).symm, fun hc => (hx.2 hc).symm⟩

theorem lowEqEnv_trans {Γ : TEnv} {σ1 σ2 σ3 : Env}
    (h12 : LowEqEnv Γ σ1 σ2) (h23 : LowEqEnv Γ σ2 σ3) :
    LowEqEnv Γ σ1 σ3 := by
  intro x; have hx12 := h12 x; have hx23 := h23 x
  cases hgx : Γ x <;> cases h1 : σ1 x <;> cases h2 : σ2 x <;> cases h3 : σ3 x <;>
    simp [LowEqVal, hgx, h1, h2, h3] at hx12 hx23 ⊢
  · intro hc; exact (hx12 hc).trans (hx23 hc)
  · intro hc; exact (hx12 hc).trans (hx23 hc)
  · exact ⟨fun hc => (hx12.1 hc).trans (hx23.1 hc),
           fun hc => (hx12.2 hc).trans (hx23.2 hc)⟩
  · exact ⟨fun hc => (hx12.1 hc).trans (hx23.1 hc),
           fun hc => (hx12.2 hc).trans (hx23.2 hc)⟩

/-- Confinement lemma: executing under `pc = #secret` preserves low-equivalence with the start state. -/
theorem stmt_confinement {Γ : TEnv} {pc : Taint} {s : Stmt}
    (ht : StmtWellTyped Γ pc s) (hpc : pc = .secret) :
    ∀ {σ : Env}, LowEqEnv Γ σ σ →
      ∃ σ', evalStmt σ s = some σ' ∧ LowEqEnv Γ σ σ' := by
  induction ht with
  | skip _ => intro σ hσ; exact ⟨σ, rfl, hσ⟩
  | @assign _ x _ ty he hsub =>
      intro σ hσ; subst hpc
      rcases expr_noninterference he hσ with ⟨v, _, hv, _, hlv⟩
      refine ⟨envUpdate σ x v, by simp [evalStmt, hv], fun y => ?_⟩
      unfold envUpdate
      split
      · rename_i hyx
        have hy : y = x := by simpa using hyx
        subst hy
        have hvv : LowEqVal ty v v := lowEqVal_refl_left hlv
        have hσx := hσ y
        have hself : LowEqVal ty (σ y) (σ y) := by
          cases hty : ty <;> cases hgx : Γ y <;> simp [TaintTy.raise, TaintTy.le, hty, hgx] at hsub
          all_goals cases h1 : σ y <;> cases h2 : v <;>
            simp [LowEqVal, hty, hgx, h1, h2] at hσx hvv ⊢
        exact lowEqVal_mono hsub (lowEqVal_raise_secret ty hself hvv)
      · exact hσ y
  | seq _ _ ih1 ih2 =>
      intro σ hσ
      rcases ih1 hpc hσ with ⟨σ1, hs1, hle1⟩
      rcases ih2 hpc (lowEqEnv_refl_left (lowEqEnv_symm hle1)) with ⟨σ2, hs2, hle2⟩
      exact ⟨σ2, by simp [evalStmt, hs1, hs2], lowEqEnv_trans hle1 hle2⟩
  | ifStmt hc _ _ iht ihe =>
      intro σ hσ; subst hpc
      rcases expr_noninterference hc hσ with ⟨vc, _, hvc, _, hlvc⟩
      cases vc <;> simp [LowEqVal] at hlvc
      rename_i b
      cases b with
      | true =>
          rcases iht rfl hσ with ⟨σ', hs', hle⟩
          exact ⟨σ', by simp [evalStmt, hvc, hs'], hle⟩
      | false =>
          rcases ihe rfl hσ with ⟨σ', hs', hle⟩
          exact ⟨σ', by simp [evalStmt, hvc, hs'], hle⟩
  | matchBoolStmt hs _ _ iht ihf =>
      intro σ hσ; subst hpc
      rcases expr_noninterference hs hσ with ⟨vc, _, hvc, _, hlvc⟩
      cases vc <;> simp [LowEqVal] at hlvc
      rename_i b
      cases b with
      | true =>
          rcases iht rfl hσ with ⟨σ', hs', hle⟩
          exact ⟨σ', by simp [evalStmt, hvc, hs'], hle⟩
      | false =>
          rcases ihf rfl hσ with ⟨σ', hs', hle⟩
          exact ⟨σ', by simp [evalStmt, hvc, hs'], hle⟩

private theorem branch_stmt_ni {Γ : TEnv} {pc tc : Taint} {tBr eBr : Stmt}
    {σ1 σ2 : Env} {b1 b2 : Bool}
    (htBr : StmtWellTyped Γ (Taint.join pc tc) tBr)
    (heBr : StmtWellTyped Γ (Taint.join pc tc) eBr)
    (hσ : LowEqEnv Γ σ1 σ2)
    (hlc : tc = .clean → b1 = b2)
    (iht : LowEqEnv Γ σ1 σ2 →
      ∃ σ1' σ2', evalStmt σ1 tBr = some σ1' ∧ evalStmt σ2 tBr = some σ2' ∧ LowEqEnv Γ σ1' σ2')
    (ihe : LowEqEnv Γ σ1 σ2 →
      ∃ σ1' σ2', evalStmt σ1 eBr = some σ1' ∧ evalStmt σ2 eBr = some σ2' ∧ LowEqEnv Γ σ1' σ2') :
    ∃ σ1' σ2',
      evalStmt σ1 (if b1 then tBr else eBr) = some σ1' ∧
      evalStmt σ2 (if b2 then tBr else eBr) = some σ2' ∧
      LowEqEnv Γ σ1' σ2' := by
  cases tc with
  | clean =>
      have hb := hlc rfl; subst hb
      cases b1 with
      | true => exact iht hσ
      | false => exact ihe hσ
  | secret =>
      have hj : Taint.join pc .secret = .secret := by cases pc <;> rfl
      have hσ1 := lowEqEnv_refl_left hσ
      have hσ2 := lowEqEnv_refl_left (lowEqEnv_symm hσ)
      cases b1 <;> cases b2
      · rcases stmt_confinement heBr hj hσ1 with ⟨σ1', h1', hl1⟩
        rcases stmt_confinement heBr hj hσ2 with ⟨σ2', h2', hl2⟩
        exact ⟨σ1', σ2', h1', h2', lowEqEnv_trans (lowEqEnv_symm hl1) (lowEqEnv_trans hσ hl2)⟩
      · rcases stmt_confinement heBr hj hσ1 with ⟨σ1', h1', hl1⟩
        rcases stmt_confinement htBr hj hσ2 with ⟨σ2', h2', hl2⟩
        exact ⟨σ1', σ2', h1', h2', lowEqEnv_trans (lowEqEnv_symm hl1) (lowEqEnv_trans hσ hl2)⟩
      · rcases stmt_confinement htBr hj hσ1 with ⟨σ1', h1', hl1⟩
        rcases stmt_confinement heBr hj hσ2 with ⟨σ2', h2', hl2⟩
        exact ⟨σ1', σ2', h1', h2', lowEqEnv_trans (lowEqEnv_symm hl1) (lowEqEnv_trans hσ hl2)⟩
      · rcases stmt_confinement htBr hj hσ1 with ⟨σ1', h1', hl1⟩
        rcases stmt_confinement htBr hj hσ2 with ⟨σ2', h2', hl2⟩
        exact ⟨σ1', σ2', h1', h2', lowEqEnv_trans (lowEqEnv_symm hl1) (lowEqEnv_trans hσ hl2)⟩

/-- Standard two-execution non-interference for statements (S11 + S23). -/
theorem stmt_noninterference {Γ : TEnv} {pc : Taint} {s : Stmt}
    (ht : StmtWellTyped Γ pc s) :
    ∀ {σ1 σ2 : Env}, LowEqEnv Γ σ1 σ2 →
      ∃ σ1' σ2', evalStmt σ1 s = some σ1' ∧ evalStmt σ2 s = some σ2' ∧ LowEqEnv Γ σ1' σ2' := by
  induction ht with
  | skip _ => intro σ1 σ2 hσ; exact ⟨σ1, σ2, rfl, rfl, hσ⟩
  | @assign pc' x _ ty he hsub =>
      intro σ1 σ2 hσ
      rcases expr_noninterference he hσ with ⟨v1, v2, h1, h2, hlv⟩
      refine ⟨envUpdate σ1 x v1, envUpdate σ2 x v2,
        by simp [evalStmt, h1], by simp [evalStmt, h2], fun y => ?_⟩
      unfold envUpdate
      split
      · rename_i hyx
        have hy : y = x := by simpa using hyx
        subst hy
        cases pc' with
        | clean => rw [taintTy_raise_clean] at hsub; exact lowEqVal_mono hsub hlv
        | secret =>
            exact lowEqVal_mono hsub
              (lowEqVal_raise_secret ty (lowEqVal_refl_left hlv) (lowEqVal_refl_right hlv))
      · exact hσ y
  | seq _ _ ih1 ih2 =>
      intro σ1 σ2 hσ
      rcases ih1 hσ with ⟨σ1a, σ2a, h1a, h2a, hlea⟩
      rcases ih2 hlea with ⟨σ1b, σ2b, h1b, h2b, hleb⟩
      exact ⟨σ1b, σ2b, by simp [evalStmt, h1a, h1b], by simp [evalStmt, h2a, h2b], hleb⟩
  | ifStmt hc htBr heBr iht ihe =>
      intro σ1 σ2 hσ
      rcases expr_noninterference hc hσ with ⟨vc1, vc2, hc1, hc2, hlc⟩
      cases vc1 <;> cases vc2 <;> simp [LowEqVal] at hlc
      rename_i b1 b2
      rcases branch_stmt_ni htBr heBr hσ hlc iht ihe with ⟨σ1', σ2', h1', h2', hle'⟩
      refine ⟨σ1', σ2', ?_, ?_, hle'⟩
      · cases b1 <;> simp [evalStmt, hc1] at h1' ⊢ <;> exact h1'
      · cases b2 <;> simp [evalStmt, hc2] at h2' ⊢ <;> exact h2'
  | matchBoolStmt hs htBr hfBr iht ihf =>
      intro σ1 σ2 hσ
      rcases expr_noninterference hs hσ with ⟨vc1, vc2, hc1, hc2, hlc⟩
      cases vc1 <;> cases vc2 <;> simp [LowEqVal] at hlc
      rename_i b1 b2
      rcases branch_stmt_ni htBr hfBr hσ hlc iht ihf with ⟨σ1', σ2', h1', h2', hle'⟩
      refine ⟨σ1', σ2', ?_, ?_, hle'⟩
      · cases b1 <;> simp [evalStmt, hc1] at h1' ⊢ <;> exact h1'
      · cases b2 <;> simp [evalStmt, hc2] at h2' ⊢ <;> exact h2'

/-- Function return boundary: `#secret` return values are rejected unless annotated `#secret`
    or explicitly declassified. -/
def FnReturnCheck (Γ : TEnv) (body : Stmt) (retExpr : Expr)
    (retAnnot : TaintTy) (explicitDeclassify : Bool) : Prop :=
  StmtWellTyped Γ .clean body ∧
  ∃ retTy, ExprHasTy Γ retExpr retTy ∧
    (TaintTy.le retTy retAnnot = true ∨ explicitDeclassify = true)

/-- End-to-end function non-interference across return boundaries (without explicit declassify). -/
theorem fn_return_noninterference {Γ : TEnv} {body : Stmt} {retExpr : Expr} {retAnnot : TaintTy}
    (hfn : FnReturnCheck Γ body retExpr retAnnot false)
    {σ1 σ2 : Env} (hσ : LowEqEnv Γ σ1 σ2) :
    ∃ σ1' σ2' v1 v2,
      evalStmt σ1 body = some σ1' ∧ evalStmt σ2 body = some σ2' ∧
      evalExpr σ1' retExpr = some v1 ∧ evalExpr σ2' retExpr = some v2 ∧
      LowEqVal retAnnot v1 v2 := by
  rcases hfn with ⟨hbody, retTy, hret, hbd⟩
  rcases stmt_noninterference hbody hσ with ⟨σ1', σ2', hs1, hs2, hle'⟩
  rcases expr_noninterference hret hle' with ⟨v1, v2, he1, he2, hlv⟩
  have hsub : TaintTy.le retTy retAnnot = true := by
    cases hbd with | inl h => exact h | inr h => cases h
  exact ⟨σ1', σ2', v1, v2, hs1, hs2, he1, he2, lowEqVal_mono hsub hlv⟩

/-- Negative control 1 (S11): implicit flow `if secretCond then pub := 1 else pub := 0`
    is rejected by `StmtWellTyped`. -/
theorem implicit_flow_leak_rejected :
    let Γ : TEnv := fun x => if x == 0 then .tBool .secret else .tInt .clean
    ¬ StmtWellTyped Γ .clean (.ifStmt (.var 0) (.assign 1 (.litInt 1)) (.assign 1 (.litInt 0))) := by
  intro Γ h
  cases h with
  | ifStmt hc ht _ =>
      cases hc
      cases ht with
      | assign he hsub =>
          cases he
          simp [Γ, Taint.join, TaintTy.raise, TaintTy.le, Taint.le] at hsub

/-- Negative control 2 (S23): pushing `#secret` into an array and folding it into a `#clean`
    return is rejected at the return boundary unless annotated `#secret` or declassified. -/
theorem container_push_foldl_secret_return_rejected :
    let Γ : TEnv := fun x => if x == 0 then .tInt .secret else .tInt .clean
    ¬ FnReturnCheck Γ .skip (.foldlSum (.push .emptyArr (.var 0)) (.litInt 0)) (.tInt .clean) false := by
  intro Γ hfn
  rcases hfn with ⟨_, retTy, hret, hbd⟩
  have hsub : TaintTy.le retTy (.tInt .clean) = true := by
    cases hbd with | inl h => exact h | inr h => cases h
  cases hret with
  | foldlSum ha hi =>
      cases ha with
      | push ha0 he0 =>
          cases ha0; cases he0; cases hi
          simp [Taint.join, TaintTy.le, Taint.le] at hsub

/-! ============================================================================
    PART 3: Transitive `@pure` Effect Closure (S11)
    ============================================================================ -/

abbrev FnId := Nat
abbrev PortId := Nat

/-- All three call mechanisms tracked by S11 `@pure` effect closure. -/
inductive CallKind where
  | direct      -- direct call `g(...)`
  | method      -- method call `x.g(...)`
  | hoCallback  -- higher-order callback `xs.map(g)`
  deriving DecidableEq

structure CallEdge where
  caller : FnId
  callee : FnId
  kind   : CallKind
  deriving DecidableEq

structure CallGraph where
  isPure      : FnId → Bool
  directPorts : FnId → List PortId
  edges       : List CallEdge

/-- Static S11 `@pure` checker invariant over direct, method, and higher-order callback edges. -/
def PureChecked (G : CallGraph) : Prop :=
  ∀ f, G.isPure f = true →
    G.directPorts f = [] ∧
    ∀ e, e ∈ G.edges → e.caller = f → G.isPure e.callee = true

/-- Reflexive-transitive call reachability across all call kinds. -/
inductive Reaches (G : CallGraph) : FnId → FnId → Prop where
  | refl (f : FnId) : Reaches G f f
  | step {f g h : FnId} (k : CallKind)
      (hedge : { caller := f, callee := g, kind := k } ∈ G.edges)
      (hrest : Reaches G g h) : Reaches G f h

/-- Transitive invocation of an effectful port `p` starting from function `f`. -/
def MayInvokePort (G : CallGraph) (f : FnId) (p : PortId) : Prop :=
  ∃ g, Reaches G f g ∧ p ∈ G.directPorts g

theorem pure_reaches_pure {G : CallGraph} (hchk : PureChecked G)
    {f g : FnId} (hp : G.isPure f = true) (hreach : Reaches G f g) :
    G.isPure g = true := by
  induction hreach with
  | refl _ => exact hp
  | step _ hedge _ ih => exact ih ((hchk _ hp).2 _ hedge rfl)

/-- Main S11 `@pure` theorem: a `@pure`-checked call graph can NEVER transitively invoke
    any effectful port (via direct calls, method calls, or higher-order callbacks). -/
theorem pure_never_invokes_port {G : CallGraph} (hchk : PureChecked G)
    {f : FnId} (hp : G.isPure f = true) (p : PortId) :
    ¬ MayInvokePort G f p := by
  intro ⟨g, hreach, hport⟩
  have hgp : G.isPure g = true := pure_reaches_pure hchk hp hreach
  have hnil : G.directPorts g = [] := (hchk g hgp).1
  rw [hnil] at hport; cases hport

theorem pure_direct_call_no_port {G : CallGraph} (hchk : PureChecked G)
    {f g : FnId} (hp : G.isPure f = true)
    (he : { caller := f, callee := g, kind := .direct } ∈ G.edges) (p : PortId) :
    ¬ MayInvokePort G g p :=
  pure_never_invokes_port hchk ((hchk f hp).2 _ he rfl) p

theorem pure_method_call_no_port {G : CallGraph} (hchk : PureChecked G)
    {f g : FnId} (hp : G.isPure f = true)
    (he : { caller := f, callee := g, kind := .method } ∈ G.edges) (p : PortId) :
    ¬ MayInvokePort G g p :=
  pure_never_invokes_port hchk ((hchk f hp).2 _ he rfl) p

theorem pure_ho_callback_no_port {G : CallGraph} (hchk : PureChecked G)
    {f g : FnId} (hp : G.isPure f = true)
    (he : { caller := f, callee := g, kind := .hoCallback } ∈ G.edges) (p : PortId) :
    ¬ MayInvokePort G g p :=
  pure_never_invokes_port hchk ((hchk f hp).2 _ he rfl) p

/-- Negative control (S11): a naive checker that only checks `.direct` calls (ignoring
    `.method` and `.hoCallback` such as `xs.map(g)`) allows a `@pure` function to invoke
    an effectful port. -/
def NaiveDirectOnlyChecked (G : CallGraph) : Prop :=
  ∀ f, G.isPure f = true →
    G.directPorts f = [] ∧
    ∀ e, e ∈ G.edges → e.caller = f → e.kind = .direct → G.isPure e.callee = true

theorem naive_direct_only_allows_callback_port_leak :
    ∃ G : CallGraph, NaiveDirectOnlyChecked G ∧ G.isPure 0 = true ∧ MayInvokePort G 0 42 := by
  let G : CallGraph := {
    isPure := fun f => f == 0
    directPorts := fun f => if f == 1 then [42] else []
    edges := [{ caller := 0, callee := 1, kind := .hoCallback }]
  }
  refine ⟨G, ?_, rfl, 1, ?_, by simp [G]⟩
  · intro f hf
    have hf0 : f = 0 := by simpa [G] using hf
    subst hf0
    refine ⟨rfl, fun e he _ hdir => ?_⟩
    simp [G] at he; subst he; cases hdir
  · exact Reaches.step .hoCallback (by simp [G]) (Reaches.refl 1)

/-! ============================================================================
    PART 4: Combined End-to-End Stage 1 S10 + S11 + S23 Soundness Bundle
    ============================================================================ -/

theorem stage1_s10_s11_s23_combined_soundness
    {q q' : IntQty} {target : PhysUnit}
    (hrescale : rescaleIntQtyGuarded q target = some q')
    {Γ : TEnv} {body : Stmt} {retExpr : Expr} {retAnnot : TaintTy}
    (hfn : FnReturnCheck Γ body retExpr retAnnot false)
    {σ1 σ2 : Env} (hσ : LowEqEnv Γ σ1 σ2)
    {G : CallGraph} (hchk : PureChecked G) {f : FnId} (hp : G.isPure f = true) :
    ExactMagEq q q' ∧
    (∃ σ1' σ2' v1 v2,
      evalStmt σ1 body = some σ1' ∧ evalStmt σ2 body = some σ2' ∧
      evalExpr σ1' retExpr = some v1 ∧ evalExpr σ2' retExpr = some v2 ∧
      LowEqVal retAnnot v1 v2) ∧
    (∀ p, ¬ MayInvokePort G f p) :=
  ⟨(rescaleIntQtyGuarded_preserves_exact_magnitude q q' target hrescale).2,
   fn_return_noninterference hfn hσ,
   pure_never_invokes_port hchk hp⟩

end ZedVerify.Stage1S10S11S23UnitsTaintPureSound
