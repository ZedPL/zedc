/-
  Wave 86 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w86_lean_15_rev_ad_transpose`)
  Repository: ZedPL/zedc
  Module: verify/lean/ReverseModeAdLinearTransposeSound.lean

  Reverse-Mode Automatic Differentiation as Forward-Mode Unzip Followed by
  Linear Map Transposition:
  Formalizes and machine-proves the complete two-stage compiler architecture
  underlying modern reverse-mode AD (JVP → Unzip/Residual Staging → Linear Map
  Transposition = VJP) over an SSA straight-line IR with linear, bilinear, and
  nonlinear polynomial primitives:

    1. Finite-Frame Vector / Environment Algebra (`Env`, `dot n u v`):
         - Zero, basis (`single`), addition, scalar multiplication, and point update.
         - Complete bilinear inner-product algebra over `n`-register SSA frames:
           commutativity, zero annihilation, left/right additivity, left/right
           homogeneity, basis extraction (`dot_single_left`, `dot_single_right`),
           and exact point-update delta (`dot_update_left`, `dot_update_right`).
    2. Primal SSA IR (`PrimOp`, `Inst`, `Prog`) & Algebraic Dual-Number Ring:
         - Primitives: `const`, `copy`, `neg`, `add`, `sub`, `scale`, bilinear `mul`,
           and nonlinear `sq`, `cube`, `poly2`.
         - Dual-number ring `Dual := Int × Int` representing `ℤ[ε]/(ε²)` with exact
           ring operations.
         - Coupled forward-mode AD (`jvpProg`) proved identical to dual-number ring
           evaluation (`jvpProg_eq_dualRing`), primal-preserving (`jvpProg_primal`),
           and strictly linear in the tangent vector (`jvpProg_tangent_zero`,
           `jvpProg_tangent_add`, `jvpProg_tangent_scale`).
    3. Forward-Mode Unzip / Residual Staging (`LinOp`, `LinInst`, `LinProg`, `unzipProg`):
         - Decouples coupled JVP into a primal pass that captures exact intermediate
           residuals into a purely linear tangent IR (`LinProg`).
         - Machine-proved exact equivalence (`unzip_jvp_exact`): running the primal
           pass once and evaluating the staged `LinProg` on any tangent `t0` matches
           coupled `jvpProg` on both primal and tangent environments.
         - Sequential composition law (`unzipProg_append`).
    4. Syntactic Linear Map Transposition (`CotOp`, `CotProg`, `transposeLinProg`):
         - Reverses instruction order and transposes each linear SSA update by reading
           and zeroing the destination cotangent before accumulating scaled cotangents
           into source registers (correctly handling fan-out, repeated operands, and
           in-place self-reads).
         - Machine-proved contravariant functoriality (`transposeLinProg_append`),
           exact single-step adjointness (`evalCotOp_transpose_adjoint`), and
           multi-step linear program adjointness (`evalCotProg_transpose_adjoint`).
    5. End-to-End Reverse-Mode VJP Soundness (`vjpProg`):
         - Master VJP–JVP adjointness theorem (`vjp_jvp_adjoint`):
           `dot n (jvpProg ⟨p0, t0⟩ prog).tangent ct = dot n t0 (vjpProg p0 prog ct).2`.
         - Exact single-pass gradient / partial-derivative extraction
           (`vjp_extracts_partial_derivative`) and full Jacobian transpose equality
           (`vjp_jacobian_eq_jvp_jacobian_transpose`).
         - Reverse-mode chain rule for sequential composition (`vjp_append_chain_rule`).
         - Cotangent linearity (`vjp_zero`, `vjp_add`, `vjp_scale`).
    6. Five Concrete Negative-Control Refutation Theorems:
         - Missing instruction reversal breaks adjointness.
         - Cotangent overwrite instead of accumulation breaks fan-out (`y = x + x`).
         - Missing destination cotangent clear breaks adjointness.
         - Stale (un-taped) primal residuals break nonlinear VJP (`y = x + 1; z = y * y`).
         - Out-of-bounds variable indices break `n`-frame bounded adjointness.

  Zero external imports beyond Lean 4 core `Init`, zero `sorry`, zero `axiom`,
  zero `admit`, zero `unsafe`, zero `implemented_by`.
-/

namespace ZedVerify.ReverseModeAdLinearTransposeSound

/-! ## Section 1: Variables, Environments, and Finite-Frame Inner Product -/

abbrev Var := Nat
abbrev Env := Var → Int

namespace Env

def zero : Env := fun _ => 0

def single (x : Var) (v : Int) : Env :=
  fun i => if i = x then v else 0

def add (u v : Env) : Env :=
  fun i => u i + v i

def scale (k : Int) (u : Env) : Env :=
  fun i => k * u i

def update (u : Env) (x : Var) (v : Int) : Env :=
  fun i => if i = x then v else u i

@[simp] theorem zero_apply (i : Var) : zero i = 0 := rfl

@[simp] theorem single_same (x : Var) (v : Int) : single x v x = v := by
  simp [single]

@[simp] theorem single_ne {x i : Var} (v : Int) (h : i ≠ x) : single x v i = 0 := by
  simp [single, h]

@[simp] theorem add_apply (u v : Env) (i : Var) : add u v i = u i + v i := rfl

@[simp] theorem scale_apply (k : Int) (u : Env) (i : Var) : scale k u i = k * u i := rfl

@[simp] theorem update_same (u : Env) (x : Var) (v : Int) : update u x v x = v := by
  simp [update]

@[simp] theorem update_ne (u : Env) {x i : Var} (v : Int) (h : i ≠ x) :
    update u x v i = u i := by
  simp [update, h]

theorem update_add (u v : Env) (x : Var) (a b : Int) :
    update (add u v) x (a + b) = add (update u x a) (update v x b) := by
  funext i
  by_cases h : i = x <;> simp [update, add, h]

theorem update_scale (k : Int) (u : Env) (x : Var) (a : Int) :
    update (scale k u) x (k * a) = scale k (update u x a) := by
  funext i
  by_cases h : i = x <;> simp [update, scale, h]

theorem update_zero_zero (x : Var) : update zero x 0 = zero := by
  funext i
  by_cases h : i = x <;> simp [update, zero, h]

end Env

/-- Standard Euclidean inner product over the finite SSA register frame `0 .. n-1`. -/
def dot : Nat → Env → Env → Int
  | 0, _, _ => 0
  | n + 1, u, v => dot n u v + u n * v n

theorem dot_comm (n : Nat) (u v : Env) : dot n u v = dot n v u := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [dot, ih, Int.mul_comm]

theorem dot_zero_left (n : Nat) (v : Env) : dot n Env.zero v = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [dot, ih]

theorem dot_zero_right (n : Nat) (u : Env) : dot n u Env.zero = 0 := by
  rw [dot_comm, dot_zero_left]

theorem dot_add_left (n : Nat) (u1 u2 v : Env) :
    dot n (Env.add u1 u2) v = dot n u1 v + dot n u2 v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [dot, Env.add_apply, ih, Int.add_mul]
    omega

theorem dot_add_right (n : Nat) (u v1 v2 : Env) :
    dot n u (Env.add v1 v2) = dot n u v1 + dot n u v2 := by
  rw [dot_comm, dot_add_left, dot_comm n v1 u, dot_comm n v2 u]

theorem dot_scale_left (n : Nat) (k : Int) (u v : Env) :
    dot n (Env.scale k u) v = k * dot n u v := by
  induction n with
  | zero => simp [dot]
  | succ m ih =>
    simp only [dot, Env.scale_apply, ih, Int.mul_add, Int.mul_assoc]

theorem dot_scale_right (n : Nat) (k : Int) (u v : Env) :
    dot n u (Env.scale k v) = k * dot n u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem dot_congr_left (n : Nat) {u1 u2 : Env} (v : Env)
    (h : ∀ i, i < n → u1 i = u2 i) : dot n u1 v = dot n u2 v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < k + 1 := Nat.lt_succ_self k
    have hprev : ∀ i, i < k → u1 i = u2 i := fun i hi => h i (Nat.lt_trans hi hk)
    simp only [dot, ih hprev, h k hk]

theorem dot_congr_right (n : Nat) (u : Env) {v1 v2 : Env}
    (h : ∀ i, i < n → v1 i = v2 i) : dot n u v1 = dot n u v2 := by
  rw [dot_comm, dot_congr_left n u h, dot_comm]

theorem dot_single_left_of_lt {n x : Nat} (a : Int) (v : Env) (hx : x < n) :
    dot n (Env.single x a) v = a * v x := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero x hx)
  | succ k ih =>
    simp only [dot]
    by_cases hkx : k = x
    · subst hkx
      have hzero : dot k (Env.single k a) v = 0 := by
        rw [dot_congr_left k v (u2 := Env.zero)]
        · exact dot_zero_left k v
        · intro i hi
          have hne : i ≠ k := Nat.ne_of_lt hi
          simp [Env.single, hne]
      simp [hzero, Env.single]
    · have hlt : x < k := by omega
      have hne : k ≠ x := hkx
      simp [ih hlt, Env.single, hne]

theorem dot_single_right_of_lt {n x : Nat} (u : Env) (a : Int) (hx : x < n) :
    dot n u (Env.single x a) = u x * a := by
  rw [dot_comm, dot_single_left_of_lt a u hx, Int.mul_comm]

theorem dot_update_left {n x : Nat} (u v : Env) (val : Int) (hx : x < n) :
    dot n (u.update x val) v = dot n u v + (val - u x) * v x := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero x hx)
  | succ k ih =>
    simp only [dot]
    by_cases hkx : k = x
    · subst hkx
      have hprev : dot k (u.update k val) v = dot k u v := by
        apply dot_congr_left
        intro i hi
        exact Env.update_ne u val (Nat.ne_of_lt hi)
      rw [hprev, Env.update_same, Int.sub_mul]
      omega
    · have hlt : x < k := by omega
      rw [ih hlt, Env.update_ne u val hkx]
      omega

theorem dot_update_right {n x : Nat} (u v : Env) (val : Int) (hx : x < n) :
    dot n u (v.update x val) = dot n u v + u x * (val - v x) := by
  rw [dot_comm, dot_update_left v u val hx, dot_comm, Int.mul_comm]

theorem dot_update_add_right {n x : Nat} (u v : Env) (delta : Int) (hx : x < n) :
    dot n u (v.update x (v x + delta)) = dot n u v + u x * delta := by
  rw [dot_update_right u v (v x + delta) hx]
  have h : v x + delta - v x = delta := by omega
  rw [h]

/-! ## Section 2: Primal SSA IR & Dual-Number Ring Semantics -/

/-- Primal SSA operations covering constant, linear, bilinear, and nonlinear polynomials. -/
inductive PrimOp where
  | const (c : Int)
  | copy (x : Var)
  | neg (x : Var)
  | add (x y : Var)
  | sub (x y : Var)
  | scale (c : Int) (x : Var)
  | mul (x y : Var)
  | sq (x : Var)
  | cube (x : Var)
  | poly2 (a b c : Int) (x : Var)
  deriving Repr, DecidableEq

structure Inst where
  dst : Var
  op  : PrimOp
  deriving Repr, DecidableEq

abbrev Prog := List Inst

/-- In-bounds predicate for a primal operation within an `n`-register frame. -/
def PrimOp.inBounds (n : Nat) : PrimOp → Prop
  | .const _       => True
  | .copy x        => x < n
  | .neg x         => x < n
  | .add x y       => x < n ∧ y < n
  | .sub x y       => x < n ∧ y < n
  | .scale _ x     => x < n
  | .mul x y       => x < n ∧ y < n
  | .sq x          => x < n
  | .cube x        => x < n
  | .poly2 _ _ _ x => x < n

def Inst.inBounds (n : Nat) (inst : Inst) : Prop :=
  inst.dst < n ∧ inst.op.inBounds n

def Prog.inBounds (n : Nat) (p : Prog) : Prop :=
  ∀ inst ∈ p, inst.inBounds n

theorem Prog.inBounds_nil (n : Nat) : Prog.inBounds n [] := by
  intro inst h
  cases h

theorem Prog.inBounds_cons {n : Nat} {inst : Inst} {rest : Prog} :
    Prog.inBounds n (inst :: rest) ↔ inst.inBounds n ∧ Prog.inBounds n rest := by
  constructor
  · intro h
    exact ⟨h inst (List.Mem.head _), fun i hi => h i (List.Mem.tail _ hi)⟩
  · rintro ⟨h1, h2⟩ i hi
    cases hi with
    | head => exact h1
    | tail _ hmem => exact h2 i hmem

theorem Prog.inBounds_append {n : Nat} {p1 p2 : Prog} :
    Prog.inBounds n (p1 ++ p2) ↔ Prog.inBounds n p1 ∧ Prog.inBounds n p2 := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (List.mem_append_left p2 hi),
           fun i hi => h i (List.mem_append_right p1 hi)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases List.mem_append.mp hi with hm | hm
    · exact h1 i hm
    · exact h2 i hm

/-- Primal evaluation of a single operation. -/
def evalPrimOp (env : Env) : PrimOp → Int
  | .const c       => c
  | .copy x        => env x
  | .neg x         => -(env x)
  | .add x y       => env x + env y
  | .sub x y       => env x - env y
  | .scale c x     => c * env x
  | .mul x y       => env x * env y
  | .sq x          => env x * env x
  | .cube x        => env x * env x * env x
  | .poly2 a b c x => a * (env x * env x) + b * env x + c

def evalInst (env : Env) (inst : Inst) : Env :=
  env.update inst.dst (evalPrimOp env inst.op)

def evalProg (env : Env) (p : Prog) : Env :=
  p.foldl evalInst env

theorem evalProg_nil (env : Env) : evalProg env [] = env := rfl

theorem evalProg_cons (env : Env) (inst : Inst) (rest : Prog) :
    evalProg env (inst :: rest) = evalProg (evalInst env inst) rest := rfl

theorem evalProg_append (env : Env) (p1 p2 : Prog) :
    evalProg env (p1 ++ p2) = evalProg (evalProg env p1) p2 := by
  simp [evalProg, List.foldl_append]

/-! ### Dual-Number Ring `ℤ[ε]/(ε²)` and Coupled Forward-Mode JVP -/

/-- Dual number `val + eps * ε` in `ℤ[ε]/(ε²)`. -/
structure Dual where
  val : Int
  eps : Int
  deriving Repr, DecidableEq

namespace Dual

def ofInt (c : Int) : Dual := ⟨c, 0⟩
def neg (a : Dual) : Dual := ⟨-a.val, -a.eps⟩
def add (a b : Dual) : Dual := ⟨a.val + b.val, a.eps + b.eps⟩
def sub (a b : Dual) : Dual := ⟨a.val - b.val, a.eps - b.eps⟩
def scale (c : Int) (a : Dual) : Dual := ⟨c * a.val, c * a.eps⟩
def mul (a b : Dual) : Dual := ⟨a.val * b.val, b.val * a.eps + a.val * b.eps⟩

end Dual

/-- Evaluate a primal operation directly in the dual-number ring `ℤ[ε]/(ε²)`. -/
def evalPrimOpDual (env : Var → Dual) : PrimOp → Dual
  | .const c       => Dual.ofInt c
  | .copy x        => env x
  | .neg x         => Dual.neg (env x)
  | .add x y       => Dual.add (env x) (env y)
  | .sub x y       => Dual.sub (env x) (env y)
  | .scale c x     => Dual.scale c (env x)
  | .mul x y       => Dual.mul (env x) (env y)
  | .sq x          => Dual.mul (env x) (env x)
  | .cube x        => Dual.mul (Dual.mul (env x) (env x)) (env x)
  | .poly2 a b c x =>
      Dual.add (Dual.add (Dual.scale a (Dual.mul (env x) (env x))) (Dual.scale b (env x)))
               (Dual.ofInt c)

structure DualEnv where
  primal  : Env
  tangent : Env

def DualEnv.toDualFn (d : DualEnv) : Var → Dual :=
  fun x => ⟨d.primal x, d.tangent x⟩

/-- Tangent derivative rule for a single primal operation. -/
def evalPrimOpTangent (p t : Env) : PrimOp → Int
  | .const _       => 0
  | .copy x        => t x
  | .neg x         => -(t x)
  | .add x y       => t x + t y
  | .sub x y       => t x - t y
  | .scale c x     => c * t x
  | .mul x y       => p y * t x + p x * t y
  | .sq x          => 2 * p x * t x
  | .cube x        => 3 * (p x * p x) * t x
  | .poly2 a b _ x => (2 * a * p x + b) * t x

/-- Algebraic identity: our explicit tangent rules match `ℤ[ε]/(ε²)` ring evaluation. -/
theorem evalPrimOpDual_eq_primal_tangent (d : DualEnv) (op : PrimOp) :
    evalPrimOpDual d.toDualFn op =
      ⟨evalPrimOp d.primal op, evalPrimOpTangent d.primal d.tangent op⟩ := by
  cases op with
  | const c => rfl
  | copy x => rfl
  | neg x => rfl
  | add x y => rfl
  | sub x y => rfl
  | scale c x => rfl
  | mul x y => rfl
  | sq x =>
    simp only [evalPrimOpDual, Dual.mul, DualEnv.toDualFn, evalPrimOp, evalPrimOpTangent]
    congr 1
    have h : d.primal x * d.tangent x + d.primal x * d.tangent x =
             2 * d.primal x * d.tangent x := by
      rw [Int.mul_assoc, ← Int.two_mul]
    exact h
  | cube x =>
    simp only [evalPrimOpDual, Dual.mul, DualEnv.toDualFn, evalPrimOp, evalPrimOpTangent]
    congr 1
    have h1 : d.primal x * (d.primal x * d.tangent x + d.primal x * d.tangent x) +
              d.primal x * d.primal x * d.tangent x =
              3 * (d.primal x * d.primal x) * d.tangent x := by
      have ha : d.primal x * (d.primal x * d.tangent x + d.primal x * d.tangent x) =
                d.primal x * d.primal x * d.tangent x + d.primal x * d.primal x * d.tangent x := by
        rw [Int.mul_add, Int.mul_assoc]
      rw [ha]
      have hb : (3 : Int) * (d.primal x * d.primal x) * d.tangent x =
                (1 + 1 + 1) * (d.primal x * d.primal x * d.tangent x) := by
        rw [Int.mul_assoc]; rfl
      rw [hb, Int.add_mul, Int.add_mul, Int.one_mul]
    exact h1
  | poly2 a b c x =>
    simp only [evalPrimOpDual, Dual.add, Dual.scale, Dual.mul, Dual.ofInt,
               DualEnv.toDualFn, evalPrimOp, evalPrimOpTangent]
    congr 1
    have h : a * (d.primal x * d.tangent x + d.primal x * d.tangent x) + b * d.tangent x + 0 =
             (2 * a * d.primal x + b) * d.tangent x := by
      rw [Int.add_zero, Int.mul_add, Int.add_mul]
      have h2 : a * (d.primal x * d.tangent x) + a * (d.primal x * d.tangent x) =
                2 * a * d.primal x * d.tangent x := by
        have h2a : (2 : Int) * a * d.primal x * d.tangent x =
                   (1 + 1) * (a * (d.primal x * d.tangent x)) := by
          rw [Int.mul_assoc, Int.mul_assoc]; rfl
        rw [h2a, Int.add_mul, Int.one_mul]
      rw [h2]
    exact h

/-- Coupled forward-mode JVP step and program semantics. -/
def jvpInst (d : DualEnv) (inst : Inst) : DualEnv :=
  { primal  := d.primal.update inst.dst (evalPrimOp d.primal inst.op)
    tangent := d.tangent.update inst.dst (evalPrimOpTangent d.primal d.tangent inst.op) }

def jvpProg (d : DualEnv) (p : Prog) : DualEnv :=
  p.foldl jvpInst d

def dualRingInst (env : Var → Dual) (inst : Inst) : Var → Dual :=
  fun i => if i = inst.dst then evalPrimOpDual env inst.op else env i

def dualRingProg (env : Var → Dual) (p : Prog) : Var → Dual :=
  p.foldl dualRingInst env

/-- Coupled JVP agrees identically with dual-number ring evaluation across any program. -/
theorem jvpProg_eq_dualRing (d : DualEnv) (p : Prog) :
    (jvpProg d p).toDualFn = dualRingProg d.toDualFn p := by
  induction p generalizing d with
  | nil => rfl
  | cons inst rest ih =>
    simp only [jvpProg, dualRingProg, List.foldl_cons]
    have hstep : (jvpInst d inst).toDualFn = dualRingInst d.toDualFn inst := by
      funext i
      by_cases hi : i = inst.dst
      · subst hi
        simp only [DualEnv.toDualFn, jvpInst, dualRingInst, Env.update_same, ite_true]
        exact (evalPrimOpDual_eq_primal_tangent d inst.op).symm
      · simp [DualEnv.toDualFn, jvpInst, dualRingInst, hi]
    rw [← hstep]
    exact ih (jvpInst d inst)

theorem jvpProg_primal (d : DualEnv) (p : Prog) :
    (jvpProg d p).primal = evalProg d.primal p := by
  induction p generalizing d with
  | nil => rfl
  | cons inst rest ih =>
    simp only [jvpProg, evalProg, List.foldl_cons]
    exact ih (jvpInst d inst)

theorem jvpProg_append (d : DualEnv) (p1 p2 : Prog) :
    jvpProg d (p1 ++ p2) = jvpProg (jvpProg d p1) p2 := by
  simp [jvpProg, List.foldl_append]

/-! ### Strict Linearity of Coupled Forward-Mode JVP in the Tangent Vector -/

theorem evalPrimOpTangent_zero (p : Env) (op : PrimOp) :
    evalPrimOpTangent p Env.zero op = 0 := by
  cases op <;> simp [evalPrimOpTangent]

theorem evalPrimOpTangent_add (p t1 t2 : Env) (op : PrimOp) :
    evalPrimOpTangent p (Env.add t1 t2) op =
      evalPrimOpTangent p t1 op + evalPrimOpTangent p t2 op := by
  cases op with
  | const _ => simp [evalPrimOpTangent]
  | copy x => simp [evalPrimOpTangent]
  | neg x => simp [evalPrimOpTangent]; omega
  | add x y => simp [evalPrimOpTangent]; omega
  | sub x y => simp [evalPrimOpTangent]; omega
  | scale c x => simp [evalPrimOpTangent, Int.mul_add]
  | mul x y =>
    simp only [evalPrimOpTangent, Env.add_apply, Int.mul_add]
    omega
  | sq x =>
    simp only [evalPrimOpTangent, Env.add_apply, Int.mul_add]
  | cube x =>
    simp only [evalPrimOpTangent, Env.add_apply, Int.mul_add]
  | poly2 a b c x =>
    simp only [evalPrimOpTangent, Env.add_apply, Int.mul_add]

theorem evalPrimOpTangent_scale (p : Env) (k : Int) (t : Env) (op : PrimOp) :
    evalPrimOpTangent p (Env.scale k t) op = k * evalPrimOpTangent p t op := by
  cases op with
  | const _ => simp [evalPrimOpTangent]
  | copy x => simp [evalPrimOpTangent]
  | neg x => simp [evalPrimOpTangent, Int.mul_neg]
  | add x y => simp [evalPrimOpTangent, Int.mul_add]
  | sub x y => simp [evalPrimOpTangent, Int.mul_sub]
  | scale c x =>
    simp only [evalPrimOpTangent, Env.scale_apply]
    rw [← Int.mul_assoc, Int.mul_comm c k, Int.mul_assoc]
  | mul x y =>
    simp only [evalPrimOpTangent, Env.scale_apply, Int.mul_add]
    have h1 : p y * (k * t x) = k * (p y * t x) := by
      rw [← Int.mul_assoc, Int.mul_comm (p y) k, Int.mul_assoc]
    have h2 : p x * (k * t y) = k * (p x * t y) := by
      rw [← Int.mul_assoc, Int.mul_comm (p x) k, Int.mul_assoc]
    rw [h1, h2]
  | sq x =>
    simp only [evalPrimOpTangent, Env.scale_apply]
    rw [← Int.mul_assoc, Int.mul_comm (2 * p x) k, Int.mul_assoc]
  | cube x =>
    simp only [evalPrimOpTangent, Env.scale_apply]
    rw [← Int.mul_assoc, Int.mul_comm (3 * (p x * p x)) k, Int.mul_assoc]
  | poly2 a b c x =>
    simp only [evalPrimOpTangent, Env.scale_apply]
    rw [← Int.mul_assoc, Int.mul_comm (2 * a * p x + b) k, Int.mul_assoc]

theorem jvpProg_tangent_zero (p0 : Env) (p : Prog) :
    (jvpProg ⟨p0, Env.zero⟩ p).tangent = Env.zero := by
  induction p generalizing p0 with
  | nil => rfl
  | cons inst rest ih =>
    simp only [jvpProg, List.foldl_cons, jvpInst, evalPrimOpTangent_zero, Env.update_zero_zero]
    exact ih (p0.update inst.dst (evalPrimOp p0 inst.op))

theorem jvpProg_tangent_add (p0 t1 t2 : Env) (p : Prog) :
    (jvpProg ⟨p0, Env.add t1 t2⟩ p).tangent =
      Env.add (jvpProg ⟨p0, t1⟩ p).tangent (jvpProg ⟨p0, t2⟩ p).tangent := by
  induction p generalizing p0 t1 t2 with
  | nil => rfl
  | cons inst rest ih =>
    simp only [jvpProg, List.foldl_cons, jvpInst, evalPrimOpTangent_add, Env.update_add]
    exact ih (p0.update inst.dst (evalPrimOp p0 inst.op))
             (t1.update inst.dst (evalPrimOpTangent p0 t1 inst.op))
             (t2.update inst.dst (evalPrimOpTangent p0 t2 inst.op))

theorem jvpProg_tangent_scale (p0 : Env) (k : Int) (t : Env) (p : Prog) :
    (jvpProg ⟨p0, Env.scale k t⟩ p).tangent =
      Env.scale k (jvpProg ⟨p0, t⟩ p).tangent := by
  induction p generalizing p0 t with
  | nil => rfl
  | cons inst rest ih =>
    simp only [jvpProg, List.foldl_cons, jvpInst, evalPrimOpTangent_scale, Env.update_scale]
    exact ih (p0.update inst.dst (evalPrimOp p0 inst.op))
             (t.update inst.dst (evalPrimOpTangent p0 t inst.op))

/-! ## Section 3: Linear Tangent IR & Forward-Mode Unzip (Residual Staging) -/

/-- Purely linear SSA operation with frozen scalar coefficients from the primal tape. -/
inductive LinOp where
  | zero
  | scale (c : Int) (x : Var)
  | linComb2 (c1 : Int) (x1 : Var) (c2 : Int) (x2 : Var)
  deriving Repr, DecidableEq

structure LinInst where
  dst : Var
  op  : LinOp
  deriving Repr, DecidableEq

abbrev LinProg := List LinInst

def LinOp.inBounds (n : Nat) : LinOp → Prop
  | .zero              => True
  | .scale _ x         => x < n
  | .linComb2 _ x1 _ x2 => x1 < n ∧ x2 < n

def LinInst.inBounds (n : Nat) (inst : LinInst) : Prop :=
  inst.dst < n ∧ inst.op.inBounds n

def LinProg.inBounds (n : Nat) (lp : LinProg) : Prop :=
  ∀ inst ∈ lp, inst.inBounds n

theorem LinProg.inBounds_cons {n : Nat} {inst : LinInst} {rest : LinProg} :
    LinProg.inBounds n (inst :: rest) ↔ inst.inBounds n ∧ LinProg.inBounds n rest := by
  constructor
  · intro h
    exact ⟨h inst (List.Mem.head _), fun i hi => h i (List.Mem.tail _ hi)⟩
  · rintro ⟨h1, h2⟩ i hi
    cases hi with
    | head => exact h1
    | tail _ hmem => exact h2 i hmem

def evalLinOp (t : Env) : LinOp → Int
  | .zero               => 0
  | .scale c x          => c * t x
  | .linComb2 c1 x1 c2 x2 => c1 * t x1 + c2 * t x2

def evalLinInst (t : Env) (inst : LinInst) : Env :=
  t.update inst.dst (evalLinOp t inst.op)

def evalLinProg (t : Env) (lp : LinProg) : Env :=
  lp.foldl evalLinInst t

theorem evalLinProg_nil (t : Env) : evalLinProg t [] = t := rfl

theorem evalLinProg_cons (t : Env) (inst : LinInst) (rest : LinProg) :
    evalLinProg t (inst :: rest) = evalLinProg (evalLinInst t inst) rest := rfl

theorem evalLinProg_append (t : Env) (lp1 lp2 : LinProg) :
    evalLinProg t (lp1 ++ lp2) = evalLinProg (evalLinProg t lp1) lp2 := by
  simp [evalLinProg, List.foldl_append]

/-- Linearize a single primal op using the current primal environment (residual tape). -/
def linearizeOp (p : Env) : PrimOp → LinOp
  | .const _       => .zero
  | .copy x        => .scale 1 x
  | .neg x         => .scale (-1) x
  | .add x y       => .linComb2 1 x 1 y
  | .sub x y       => .linComb2 1 x (-1) y
  | .scale c x     => .scale c x
  | .mul x y       => .linComb2 (p y) x (p x) y
  | .sq x          => .scale (2 * p x) x
  | .cube x        => .scale (3 * (p x * p x)) x
  | .poly2 a b _ x => .scale (2 * a * p x + b) x

theorem linearizeOp_exact (p t : Env) (op : PrimOp) :
    evalLinOp t (linearizeOp p op) = evalPrimOpTangent p t op := by
  cases op with
  | const _ => rfl
  | copy x => simp [linearizeOp, evalLinOp, evalPrimOpTangent]
  | neg x => simp [linearizeOp, evalLinOp, evalPrimOpTangent]
  | add x y => simp [linearizeOp, evalLinOp, evalPrimOpTangent]
  | sub x y =>
    simp only [linearizeOp, evalLinOp, evalPrimOpTangent, Int.one_mul, Int.neg_mul]
    omega
  | scale c x => rfl
  | mul x y => rfl
  | sq x => rfl
  | cube x => rfl
  | poly2 a b c x => rfl

theorem linearizeOp_inBounds {n : Nat} (p : Env) {op : PrimOp} (h : op.inBounds n) :
    (linearizeOp p op).inBounds n := by
  cases op <;> exact h

/-- Forward-mode unzip pass: runs primal evaluation and emits the staged `LinProg`. -/
def unzipProg : Env → Prog → Env × LinProg
  | p, [] => (p, [])
  | p, inst :: rest =>
      let linst : LinInst := ⟨inst.dst, linearizeOp p inst.op⟩
      let p' := evalInst p inst
      let (pf, lrest) := unzipProg p' rest
      (pf, linst :: lrest)

theorem unzipProg_primal (p0 : Env) (prog : Prog) :
    (unzipProg p0 prog).1 = evalProg p0 prog := by
  induction prog generalizing p0 with
  | nil => rfl
  | cons inst rest ih =>
    simp only [unzipProg, evalProg, List.foldl_cons]
    exact ih (evalInst p0 inst)

theorem unzipProg_inBounds {n : Nat} (p0 : Env) {prog : Prog} (h : prog.inBounds n) :
    (unzipProg p0 prog).2.inBounds n := by
  induction prog generalizing p0 with
  | nil =>
    intro inst hi
    cases hi
  | cons inst rest ih =>
    rcases (Prog.inBounds_cons.mp h) with ⟨hinst, hrest⟩
    simp only [unzipProg]
    rw [LinProg.inBounds_cons]
    exact ⟨⟨hinst.1, linearizeOp_inBounds p0 hinst.2⟩, ih (evalInst p0 inst) hrest⟩

/-- Fundamental Unzip Soundness Theorem:
    Evaluating the unzipped primal + staged linear tangent IR equals coupled JVP. -/
theorem unzip_jvp_exact (p0 t0 : Env) (prog : Prog) :
    (unzipProg p0 prog).1 = (jvpProg ⟨p0, t0⟩ prog).primal ∧
    evalLinProg t0 (unzipProg p0 prog).2 = (jvpProg ⟨p0, t0⟩ prog).tangent := by
  induction prog generalizing p0 t0 with
  | nil => exact ⟨rfl, rfl⟩
  | cons inst rest ih =>
    simp only [unzipProg, jvpProg, List.foldl_cons, evalLinProg_cons]
    have ht : evalLinInst t0 ⟨inst.dst, linearizeOp p0 inst.op⟩ =
              (jvpInst ⟨p0, t0⟩ inst).tangent := by
      simp [evalLinInst, jvpInst, linearizeOp_exact]
    have hp : evalInst p0 inst = (jvpInst ⟨p0, t0⟩ inst).primal := rfl
    rw [ht, hp]
    exact ih (jvpInst ⟨p0, t0⟩ inst).primal (jvpInst ⟨p0, t0⟩ inst).tangent

/-- Sequential composition law for forward-mode unzip. -/
theorem unzipProg_append (p0 : Env) (p1 p2 : Prog) :
    unzipProg p0 (p1 ++ p2) =
      ((unzipProg (unzipProg p0 p1).1 p2).1,
       (unzipProg p0 p1).2 ++ (unzipProg (unzipProg p0 p1).1 p2).2) := by
  induction p1 generalizing p0 with
  | nil => rfl
  | cons inst rest ih =>
    simp only [List.cons_append, unzipProg]
    rw [ih (evalInst p0 inst)]

/-! ## Section 4: Syntactic Linear Map Transposition & Exact Adjointness -/

/-- Transposed cotangent SSA operation: reads `ct[d]`, clears `ct[d] := 0`,
    and accumulates scaled cotangents into operand registers. -/
inductive CotOp where
  | clear (d : Var)
  | accum1 (d : Var) (c : Int) (x : Var)
  | accum2 (d : Var) (c1 : Int) (x1 : Var) (c2 : Int) (x2 : Var)
  deriving Repr, DecidableEq

abbrev CotProg := List CotOp

/-- Semantics of a single transposed cotangent instruction. -/
def evalCotOp (ct : Env) : CotOp → Env
  | .clear d =>
      ct.update d 0
  | .accum1 d c x =>
      let g := ct d
      let ct1 := ct.update d 0
      ct1.update x (ct1 x + c * g)
  | .accum2 d c1 x1 c2 x2 =>
      let g := ct d
      let ct1 := ct.update d 0
      let ct2 := ct1.update x1 (ct1 x1 + c1 * g)
      ct2.update x2 (ct2 x2 + c2 * g)

def evalCotProg (ct : Env) (cp : CotProg) : Env :=
  cp.foldl evalCotOp ct

theorem evalCotProg_nil (ct : Env) : evalCotProg ct [] = ct := rfl

theorem evalCotProg_cons (ct : Env) (op : CotOp) (rest : CotProg) :
    evalCotProg ct (op :: rest) = evalCotProg (evalCotOp ct op) rest := rfl

theorem evalCotProg_append (ct : Env) (cp1 cp2 : CotProg) :
    evalCotProg ct (cp1 ++ cp2) = evalCotProg (evalCotProg ct cp1) cp2 := by
  simp [evalCotProg, List.foldl_append]

/-- Syntactic transposition of a single linear instruction. -/
def transposeLinInst (inst : LinInst) : CotOp :=
  match inst.op with
  | .zero               => .clear inst.dst
  | .scale c x          => .accum1 inst.dst c x
  | .linComb2 c1 x1 c2 x2 => .accum2 inst.dst c1 x1 c2 x2

/-- Syntactic transposition of an entire linear program: map per-op transpose and reverse. -/
def transposeLinProg (lp : LinProg) : CotProg :=
  (lp.map transposeLinInst).reverse

/-- Contravariant functoriality of linear map transposition: `(L2 ∘ L1)ᵀ = L1ᵀ ∘ L2ᵀ`. -/
theorem transposeLinProg_append (lp1 lp2 : LinProg) :
    transposeLinProg (lp1 ++ lp2) = transposeLinProg lp2 ++ transposeLinProg lp1 := by
  simp [transposeLinProg, List.map_append, List.reverse_append]

theorem transposeLinProg_cons (inst : LinInst) (rest : LinProg) :
    transposeLinProg (inst :: rest) = transposeLinProg rest ++ [transposeLinInst inst] := by
  simp [transposeLinProg]

/-- Core Single-Step Adjointness Lemma:
    For any in-bounds linear instruction `inst` (even with self-reads `x = dst` or
    repeated operands `x1 = x2`), `evalCotOp` is the EXACT Hilbert-space adjoint
    of `evalLinInst` under `dot n`. -/
theorem evalCotOp_transpose_adjoint {n : Nat} (t ct : Env) (inst : LinInst)
    (h : inst.inBounds n) :
    dot n (evalLinInst t inst) ct = dot n t (evalCotOp ct (transposeLinInst inst)) := by
  rcases h with ⟨hdst, hop⟩
  cases hOp : inst.op with
  | zero =>
    simp only [evalLinInst, evalLinOp, transposeLinInst, evalCotOp, hOp]
    rw [dot_update_left t ct 0 hdst, dot_update_right t ct 0 hdst]
    have h1 : (0 - t inst.dst) * ct inst.dst = -(t inst.dst * ct inst.dst) := by
      rw [Int.zero_sub, Int.neg_mul]
    have h2 : t inst.dst * (0 - ct inst.dst) = -(t inst.dst * ct inst.dst) := by
      rw [Int.zero_sub, Int.mul_neg]
    rw [h1, h2]
  | scale c x =>
    simp only [LinOp.inBounds, hOp] at hop
    simp only [evalLinInst, evalLinOp, transposeLinInst, evalCotOp, hOp]
    rw [dot_update_left t ct (c * t x) hdst]
    rw [dot_update_add_right t (ct.update inst.dst 0) (c * ct inst.dst) hop]
    rw [dot_update_right t ct 0 hdst]
    have h1 : (c * t x - t inst.dst) * ct inst.dst =
              c * t x * ct inst.dst - t inst.dst * ct inst.dst := Int.sub_mul _ _ _
    have h2 : t inst.dst * (0 - ct inst.dst) = -(t inst.dst * ct inst.dst) := by
      rw [Int.zero_sub, Int.mul_neg]
    have h3 : t x * (c * ct inst.dst) = c * t x * ct inst.dst := by
      rw [← Int.mul_assoc, Int.mul_comm (t x) c]
    rw [h1, h2, h3]
    omega
  | linComb2 c1 x1 c2 x2 =>
    simp only [LinOp.inBounds, hOp] at hop
    rcases hop with ⟨hx1, hx2⟩
    simp only [evalLinInst, evalLinOp, transposeLinInst, evalCotOp, hOp]
    rw [dot_update_left t ct (c1 * t x1 + c2 * t x2) hdst]
    rw [dot_update_add_right t ((ct.update inst.dst 0).update x1
          ((ct.update inst.dst 0) x1 + c1 * ct inst.dst)) (c2 * ct inst.dst) hx2]
    rw [dot_update_add_right t (ct.update inst.dst 0) (c1 * ct inst.dst) hx1]
    rw [dot_update_right t ct 0 hdst]
    have h1 : (c1 * t x1 + c2 * t x2 - t inst.dst) * ct inst.dst =
              c1 * t x1 * ct inst.dst + c2 * t x2 * ct inst.dst - t inst.dst * ct inst.dst := by
      rw [Int.sub_mul, Int.add_mul]
    have h2 : t inst.dst * (0 - ct inst.dst) = -(t inst.dst * ct inst.dst) := by
      rw [Int.zero_sub, Int.mul_neg]
    have h3 : t x1 * (c1 * ct inst.dst) = c1 * t x1 * ct inst.dst := by
      rw [← Int.mul_assoc, Int.mul_comm (t x1) c1]
    have h4 : t x2 * (c2 * ct inst.dst) = c2 * t x2 * ct inst.dst := by
      rw [← Int.mul_assoc, Int.mul_comm (t x2) c2]
    rw [h1, h2, h3, h4]
    omega

/-- Multi-Step Linear Program Adjointness Theorem:
    `transposeLinProg lp` computes the exact transpose of `evalLinProg · lp`. -/
theorem evalCotProg_transpose_adjoint {n : Nat} (t ct : Env) (lp : LinProg)
    (h : lp.inBounds n) :
    dot n (evalLinProg t lp) ct = dot n t (evalCotProg ct (transposeLinProg lp)) := by
  induction lp generalizing t ct with
  | nil => rfl
  | cons inst rest ih =>
    rcases (LinProg.inBounds_cons.mp h) with ⟨hinst, hrest⟩
    rw [evalLinProg_cons, transposeLinProg_cons, evalCotProg_append]
    rw [ih (evalLinInst t inst) ct hrest]
    simp only [evalCotProg, List.foldl_cons, List.foldl_nil]
    exact evalCotOp_transpose_adjoint t (evalCotProg ct (transposeLinProg rest)) inst hinst

/-! ### Linearity of Transposed Cotangent Evaluation -/

theorem evalCotOp_zero (op : CotOp) : evalCotOp Env.zero op = Env.zero := by
  cases op with
  | clear d =>
    simp [evalCotOp, Env.update_zero_zero]
  | accum1 d c x =>
    simp [evalCotOp, Env.update_zero_zero]
  | accum2 d c1 x1 c2 x2 =>
    simp [evalCotOp, Env.update_zero_zero]

theorem evalCotOp_add (ct1 ct2 : Env) (op : CotOp) :
    evalCotOp (Env.add ct1 ct2) op = Env.add (evalCotOp ct1 op) (evalCotOp ct2 op) := by
  cases op with
  | clear d =>
    simp only [evalCotOp]
    simpa using Env.update_add ct1 ct2 d 0 0
  | accum1 d c x =>
    simp only [evalCotOp]
    have hz : (Env.add ct1 ct2).update d 0 = Env.add (ct1.update d 0) (ct2.update d 0) := by
      simpa using Env.update_add ct1 ct2 d 0 0
    rw [hz]
    have hval : Env.add (ct1.update d 0) (ct2.update d 0) x + c * Env.add ct1 ct2 d =
                ((ct1.update d 0) x + c * ct1 d) + ((ct2.update d 0) x + c * ct2 d) := by
      simp only [Env.add_apply, Int.mul_add]
      omega
    rw [hval]
    exact Env.update_add (ct1.update d 0) (ct2.update d 0) x _ _
  | accum2 d c1 x1 c2 x2 =>
    simp only [evalCotOp]
    have hz : (Env.add ct1 ct2).update d 0 = Env.add (ct1.update d 0) (ct2.update d 0) := by
      simpa using Env.update_add ct1 ct2 d 0 0
    rw [hz]
    have h1 : (Env.add (ct1.update d 0) (ct2.update d 0)).update x1
                (Env.add (ct1.update d 0) (ct2.update d 0) x1 + c1 * Env.add ct1 ct2 d) =
              Env.add ((ct1.update d 0).update x1 ((ct1.update d 0) x1 + c1 * ct1 d))
                      ((ct2.update d 0).update x1 ((ct2.update d 0) x1 + c1 * ct2 d)) := by
      have hv : Env.add (ct1.update d 0) (ct2.update d 0) x1 + c1 * Env.add ct1 ct2 d =
                ((ct1.update d 0) x1 + c1 * ct1 d) + ((ct2.update d 0) x1 + c1 * ct2 d) := by
        simp only [Env.add_apply, Int.mul_add]
        omega
      rw [hv]
      exact Env.update_add _ _ x1 _ _
    rw [h1]
    have hv2 : Env.add ((ct1.update d 0).update x1 ((ct1.update d 0) x1 + c1 * ct1 d))
                       ((ct2.update d 0).update x1 ((ct2.update d 0) x1 + c1 * ct2 d)) x2 +
                 c2 * Env.add ct1 ct2 d =
               (((ct1.update d 0).update x1 ((ct1.update d 0) x1 + c1 * ct1 d)) x2 + c2 * ct1 d) +
               (((ct2.update d 0).update x1 ((ct2.update d 0) x1 + c1 * ct2 d)) x2 + c2 * ct2 d) := by
      simp only [Env.add_apply, Int.mul_add]
      omega
    rw [hv2]
    exact Env.update_add _ _ x2 _ _

theorem evalCotOp_scale (k : Int) (ct : Env) (op : CotOp) :
    evalCotOp (Env.scale k ct) op = Env.scale k (evalCotOp ct op) := by
  cases op with
  | clear d =>
    simp only [evalCotOp]
    simpa using Env.update_scale k ct d 0
  | accum1 d c x =>
    simp only [evalCotOp]
    have hz : (Env.scale k ct).update d 0 = Env.scale k (ct.update d 0) := by
      simpa using Env.update_scale k ct d 0
    rw [hz]
    have hv : Env.scale k (ct.update d 0) x + c * Env.scale k ct d =
              k * ((ct.update d 0) x + c * ct d) := by
      simp only [Env.scale_apply, Int.mul_add]
      rw [← Int.mul_assoc, Int.mul_comm c k, Int.mul_assoc]
    rw [hv]
    exact Env.update_scale k (ct.update d 0) x _
  | accum2 d c1 x1 c2 x2 =>
    simp only [evalCotOp]
    have hz : (Env.scale k ct).update d 0 = Env.scale k (ct.update d 0) := by
      simpa using Env.update_scale k ct d 0
    rw [hz]
    have h1 : (Env.scale k (ct.update d 0)).update x1
                (Env.scale k (ct.update d 0) x1 + c1 * Env.scale k ct d) =
              Env.scale k ((ct.update d 0).update x1 ((ct.update d 0) x1 + c1 * ct d)) := by
      have hv : Env.scale k (ct.update d 0) x1 + c1 * Env.scale k ct d =
                k * ((ct.update d 0) x1 + c1 * ct d) := by
        simp only [Env.scale_apply, Int.mul_add]
        rw [← Int.mul_assoc, Int.mul_comm c1 k, Int.mul_assoc]
      rw [hv]
      exact Env.update_scale k (ct.update d 0) x1 _
    rw [h1]
    have hv2 : Env.scale k ((ct.update d 0).update x1 ((ct.update d 0) x1 + c1 * ct d)) x2 +
                 c2 * Env.scale k ct d =
               k * (((ct.update d 0).update x1 ((ct.update d 0) x1 + c1 * ct d)) x2 + c2 * ct d) := by
      simp only [Env.scale_apply, Int.mul_add]
      rw [← Int.mul_assoc, Int.mul_comm c2 k, Int.mul_assoc]
    rw [hv2]
    exact Env.update_scale k _ x2 _

theorem evalCotProg_zero (cp : CotProg) : evalCotProg Env.zero cp = Env.zero := by
  induction cp with
  | nil => rfl
  | cons op rest ih =>
    rw [evalCotProg_cons, evalCotOp_zero, ih]

theorem evalCotProg_add (ct1 ct2 : Env) (cp : CotProg) :
    evalCotProg (Env.add ct1 ct2) cp = Env.add (evalCotProg ct1 cp) (evalCotProg ct2 cp) := by
  induction cp generalizing ct1 ct2 with
  | nil => rfl
  | cons op rest ih =>
    rw [evalCotProg_cons, evalCotOp_add, ih, evalCotProg_cons, evalCotProg_cons]

theorem evalCotProg_scale (k : Int) (ct : Env) (cp : CotProg) :
    evalCotProg (Env.scale k ct) cp = Env.scale k (evalCotProg ct cp) := by
  induction cp generalizing ct with
  | nil => rfl
  | cons op rest ih =>
    rw [evalCotProg_cons, evalCotOp_scale, ih, evalCotProg_cons]

/-! ## Section 5: Reverse-Mode AD (`vjpProg`) = Unzip + Transpose -/

/-- Reverse-mode AD (VJP) defined strictly as forward-mode unzip followed by
    syntactic linear map transposition and cotangent execution. -/
def vjpProg (p0 : Env) (prog : Prog) (ct : Env) : Env × Env :=
  let (pf, lp) := unzipProg p0 prog
  (pf, evalCotProg ct (transposeLinProg lp))

/-- Primal output of `vjpProg` equals standard primal evaluation `evalProg`. -/
theorem vjpProg_primal (p0 : Env) (prog : Prog) (ct : Env) :
    (vjpProg p0 prog ct).1 = evalProg p0 prog := by
  simp only [vjpProg]
  exact unzipProg_primal p0 prog

/-- Fundamental Theorem of Reverse-Mode AD (VJP–JVP Adjointness):
    For any in-bounds SSA program `prog`, initial primal `p0`, tangent `t0`, and
    output cotangent `ct`, `⟨JVP(p0, t0), ct⟩_n = ⟨t0, VJP(p0, ct)⟩_n`. -/
theorem vjp_jvp_adjoint {n : Nat} (p0 t0 ct : Env) (prog : Prog)
    (h : prog.inBounds n) :
    dot n (jvpProg ⟨p0, t0⟩ prog).tangent ct = dot n t0 (vjpProg p0 prog ct).2 := by
  have hunzip := unzip_jvp_exact p0 t0 prog
  have hlin := unzipProg_inBounds p0 h
  simp only [vjpProg]
  rw [← hunzip.2]
  exact evalCotProg_transpose_adjoint t0 ct (unzipProg p0 prog).2 hlin

/-- Forward-mode partial derivative `∂(out_o)/∂(in_i)` via unit tangent seed `e_i`. -/
def fwdPartial (p0 : Env) (prog : Prog) (i o : Var) : Int :=
  (jvpProg ⟨p0, Env.single i 1⟩ prog).tangent o

/-- Reverse-mode partial derivative `∂(out_o)/∂(in_i)` via unit cotangent seed `e_o`. -/
def revPartial (p0 : Env) (prog : Prog) (o i : Var) : Int :=
  (vjpProg p0 prog (Env.single o 1)).2 i

/-- Exact Gradient / Partial-Derivative Extraction Theorem:
    A single reverse pass seeded at output `o` computes every partial derivative
    `∂y_o / ∂x_i` simultaneously, matching forward-mode JVP seeded at input `i`. -/
theorem vjp_extracts_partial_derivative {n : Nat} (p0 : Env) (prog : Prog)
    (h : prog.inBounds n) {i o : Var} (hi : i < n) (ho : o < n) :
    revPartial p0 prog o i = fwdPartial p0 prog i o := by
  have hadj := vjp_jvp_adjoint p0 (Env.single i 1) (Env.single o 1) prog h
  rw [dot_single_right_of_lt _ 1 ho, Int.mul_one] at hadj
  rw [dot_single_left_of_lt 1 _ hi, Int.one_mul] at hadj
  exact hadj.symm

/-- Full Jacobian Transpose Equality:
    Column-wise JVP Jacobian equals row-wise VJP Jacobian for all `i < n, o < n`. -/
theorem vjp_jacobian_eq_jvp_jacobian_transpose {n : Nat} (p0 : Env) (prog : Prog)
    (h : prog.inBounds n) :
    ∀ i o, i < n → o < n → revPartial p0 prog o i = fwdPartial p0 prog i o :=
  fun _ _ hi ho => vjp_extracts_partial_derivative p0 prog h hi ho

/-- Reverse-Mode Chain Rule for Sequential Program Composition (`p1 ++ p2`). -/
theorem vjp_append_chain_rule (p0 ct : Env) (p1 p2 : Prog) :
    (vjpProg p0 (p1 ++ p2) ct).2 =
      (vjpProg p0 p1 (vjpProg (evalProg p0 p1) p2 ct).2).2 := by
  simp only [vjpProg]
  rw [unzipProg_append]
  have hp1 : (unzipProg p0 p1).1 = evalProg p0 p1 := unzipProg_primal p0 p1
  rw [hp1, transposeLinProg_append, evalCotProg_append]

/-- Linearity of VJP in the cotangent vector. -/
theorem vjp_zero (p0 : Env) (prog : Prog) :
    (vjpProg p0 prog Env.zero).2 = Env.zero := by
  simp only [vjpProg]
  exact evalCotProg_zero _

theorem vjp_add (p0 ct1 ct2 : Env) (prog : Prog) :
    (vjpProg p0 prog (Env.add ct1 ct2)).2 =
      Env.add (vjpProg p0 prog ct1).2 (vjpProg p0 prog ct2).2 := by
  simp only [vjpProg]
  exact evalCotProg_add ct1 ct2 _

theorem vjp_scale (p0 : Env) (k : Int) (ct : Env) (prog : Prog) :
    (vjpProg p0 prog (Env.scale k ct)).2 =
      Env.scale k (vjpProg p0 prog ct).2 := by
  simp only [vjpProg]
  exact evalCotProg_scale k ct _

/-! ## Section 6: Concrete Worked Verification Example (Nonlinear Fan-Out DAG) -/

/-- Concrete nonlinear DAG with fan-out:
      r1 := r0 * r0        (sq r0)
      r2 := r0 + r1        (add r0 r1)
      r3 := r1 * r2        (mul r1 r2)  = r0^2 * (r0 + r0^2) = r0^3 + r0^4
    Derivative w.r.t. r0 is `3*r0^2 + 4*r0^3`.
    At `r0 = 2`: primal `r3 = 4 * 6 = 24`, derivative `3*4 + 4*8 = 44`. -/
def exampleNonlinearDag : Prog :=
  [ ⟨1, .sq 0⟩,
    ⟨2, .add 0 1⟩,
    ⟨3, .mul 1 2⟩ ]

theorem exampleNonlinearDag_inBounds : exampleNonlinearDag.inBounds 4 := by
  intro inst h
  simp only [exampleNonlinearDag, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [Inst.inBounds, PrimOp.inBounds]

theorem exampleNonlinearDag_eval_and_grad :
    let p0 := Env.single 0 2
    (vjpProg p0 exampleNonlinearDag (Env.single 3 1)).1 3 = 24 ∧
    revPartial p0 exampleNonlinearDag 3 0 = 44 ∧
    fwdPartial p0 exampleNonlinearDag 0 3 = 44 := by
  decide

/-! ## Section 7: Five Negative-Control Counterexample / Refutation Theorems -/

/-- Buggy transpose #1: omits instruction reversal (executes transposed ops forward). -/
def buggyTransposeNoReverse (lp : LinProg) : CotProg :=
  lp.map transposeLinInst

/-- Negative Control 1: Omitting `.reverse` during transposition breaks VJP–JVP
    adjointness on a 2-step linear chain (`r1 := 2 * r0; r2 := 3 * r1`). -/
theorem negctrl_no_reverse_breaks_adjointness :
    ∃ (n : Nat) (p0 t0 ct : Env) (prog : Prog),
      prog.inBounds n ∧
      dot n (jvpProg ⟨p0, t0⟩ prog).tangent ct ≠
        dot n t0 (evalCotProg ct (buggyTransposeNoReverse (unzipProg p0 prog).2)) := by
  refine ⟨3, Env.zero, Env.single 0 1, Env.single 2 1,
          [⟨1, .scale 2 0⟩, ⟨2, .scale 3 1⟩], ?_, ?_⟩
  · intro inst h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Inst.inBounds, PrimOp.inBounds]
  · decide

/-- Buggy cotangent evaluator #2: overwrites `ct[x2]` instead of accumulating (`+=`)
    in `accum2`, simulating a classic fan-out AD compiler bug. -/
def buggyEvalCotOpOverwrite (ct : Env) : CotOp → Env
  | .clear d => ct.update d 0
  | .accum1 d c x =>
      let g := ct d
      let ct1 := ct.update d 0
      ct1.update x (c * g)
  | .accum2 d c1 x1 c2 x2 =>
      let g := ct d
      let ct1 := ct.update d 0
      let ct2 := ct1.update x1 (ct1 x1 + c1 * g)
      ct2.update x2 (c2 * g)  -- BUG: overwrites instead of adding `ct2 x2 + c2 * g`

/-- Negative Control 2: Overwriting cotangents instead of accumulating breaks
    adjointness on fan-out (`r1 := r0 + r0`), yielding `1` instead of `2`. -/
theorem negctrl_overwrite_instead_of_accum_breaks_fanout :
    ∃ (n : Nat) (p0 t0 ct : Env) (prog : Prog),
      prog.inBounds n ∧
      dot n (jvpProg ⟨p0, t0⟩ prog).tangent ct ≠
        dot n t0 ((transposeLinProg (unzipProg p0 prog).2).foldl buggyEvalCotOpOverwrite ct) := by
  refine ⟨2, Env.zero, Env.single 0 1, Env.single 1 1, [⟨1, .add 0 0⟩], ?_, ?_⟩
  · intro inst h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    simp [Inst.inBounds, PrimOp.inBounds]
  · decide

/-- Buggy cotangent evaluator #3: forgets to clear `ct[d] := 0` after reading `g = ct[d]`. -/
def buggyEvalCotOpNoClear (ct : Env) : CotOp → Env
  | .clear _ => ct  -- BUG: fails to clear destination cotangent
  | .accum1 d c x =>
      let g := ct d
      ct.update x (ct x + c * g)  -- BUG: leaves `ct[d]` uncleared
  | .accum2 d c1 x1 c2 x2 =>
      let g := ct d
      let ct1 := ct.update x1 (ct x1 + c1 * g)
      ct1.update x2 (ct1 x2 + c2 * g)

/-- Negative Control 3: Failing to clear destination cotangent `ct[d]` leaks stale
    cotangent mass and breaks adjointness on `r1 := 3 * r0`. -/
theorem negctrl_missing_clear_breaks_adjointness :
    ∃ (n : Nat) (p0 t0 ct : Env) (prog : Prog),
      prog.inBounds n ∧
      dot n (jvpProg ⟨p0, t0⟩ prog).tangent ct ≠
        dot n t0 ((transposeLinProg (unzipProg p0 prog).2).foldl buggyEvalCotOpNoClear ct) := by
  refine ⟨2, Env.zero, Env.single 1 1, Env.single 1 1, [⟨1, .scale 3 0⟩], ?_, ?_⟩
  · intro inst h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    simp [Inst.inBounds, PrimOp.inBounds]
  · decide

/-- Buggy unzip #4: linearizes every instruction against the stale initial primal `p0`
    instead of updating the primal tape as instructions execute. -/
def buggyUnzipStalePrimal (p0 : Env) (prog : Prog) : LinProg :=
  prog.map (fun inst => ⟨inst.dst, linearizeOp p0 inst.op⟩)

/-- Negative Control 4: Using stale (un-taped) primal values during unzip breaks
    nonlinear VJP adjointness on `r1 := r0 + r0; r2 := r1 * r1` at `r0 = 3`. -/
theorem negctrl_stale_primal_breaks_nonlinear_vjp :
    ∃ (n : Nat) (p0 t0 ct : Env) (prog : Prog),
      prog.inBounds n ∧
      dot n (jvpProg ⟨p0, t0⟩ prog).tangent ct ≠
        dot n t0 (evalCotProg ct (transposeLinProg (buggyUnzipStalePrimal p0 prog))) := by
  refine ⟨3, Env.single 0 3, Env.single 0 1, Env.single 2 1,
          [⟨1, .add 0 0⟩, ⟨2, .sq 1⟩], ?_, ?_⟩
  · intro inst h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Inst.inBounds, PrimOp.inBounds]
  · decide

/-- Negative Control 5: Violating the `n`-frame variable bound (`r1 := 5 * r2` with `n = 2`)
    breaks `n`-bounded adjointness because register `2` lies outside the inner product frame. -/
theorem negctrl_oob_var_breaks_bounded_adjointness :
    ∃ (n : Nat) (p0 t0 ct : Env) (prog : Prog),
      ¬ prog.inBounds n ∧
      dot n (jvpProg ⟨p0, t0⟩ prog).tangent ct ≠
        dot n t0 (vjpProg p0 prog ct).2 := by
  refine ⟨2, Env.zero, Env.single 2 1, Env.single 1 1, [⟨1, .scale 5 2⟩], ?_, ?_⟩
  · intro h
    have hmem := h ⟨1, .scale 5 2⟩ (List.Mem.head _)
    simp [Inst.inBounds, PrimOp.inBounds] at hmem
  · decide

/-! ## Section 8: Master Soundness Theorem -/

/-- Master Soundness Theorem for Reverse-Mode AD as Forward-Mode Unzip +
    Linear Map Transposition (`w86_lean_15_rev_ad_transpose`). -/
theorem master_reverse_mode_ad_linear_transpose_soundness :
    -- 1. Coupled JVP equals exact dual-number ring evaluation in `ℤ[ε]/(ε²)`
    (∀ (d : DualEnv) (prog : Prog),
      (jvpProg d prog).toDualFn = dualRingProg d.toDualFn prog) ∧
    -- 2. Coupled JVP is primal-preserving and strictly linear in the tangent vector
    (∀ (p0 t1 t2 : Env) (k : Int) (prog : Prog),
      (jvpProg ⟨p0, t1⟩ prog).primal = evalProg p0 prog ∧
      (jvpProg ⟨p0, Env.zero⟩ prog).tangent = Env.zero ∧
      (jvpProg ⟨p0, Env.add t1 t2⟩ prog).tangent =
        Env.add (jvpProg ⟨p0, t1⟩ prog).tangent (jvpProg ⟨p0, t2⟩ prog).tangent ∧
      (jvpProg ⟨p0, Env.scale k t1⟩ prog).tangent =
        Env.scale k (jvpProg ⟨p0, t1⟩ prog).tangent) ∧
    -- 3. Forward-mode unzip exactly decouples primal execution from linear tangent IR
    (∀ (p0 t0 : Env) (prog : Prog),
      (unzipProg p0 prog).1 = (jvpProg ⟨p0, t0⟩ prog).primal ∧
      evalLinProg t0 (unzipProg p0 prog).2 = (jvpProg ⟨p0, t0⟩ prog).tangent) ∧
    -- 4. Syntactic linear map transposition is contravariant and exact Hilbert-space adjoint
    (∀ (n : Nat) (t ct : Env) (lp : LinProg),
      lp.inBounds n →
      dot n (evalLinProg t lp) ct = dot n t (evalCotProg ct (transposeLinProg lp))) ∧
    (∀ (lp1 lp2 : LinProg),
      transposeLinProg (lp1 ++ lp2) = transposeLinProg lp2 ++ transposeLinProg lp1) ∧
    -- 5. Master VJP–JVP adjointness & full Jacobian transpose equality
    (∀ (n : Nat) (p0 t0 ct : Env) (prog : Prog),
      prog.inBounds n →
      dot n (jvpProg ⟨p0, t0⟩ prog).tangent ct = dot n t0 (vjpProg p0 prog ct).2) ∧
    (∀ (n : Nat) (p0 : Env) (prog : Prog),
      prog.inBounds n →
      ∀ i o, i < n → o < n → revPartial p0 prog o i = fwdPartial p0 prog i o) ∧
    -- 6. Reverse-mode chain rule & cotangent linearity
    (∀ (p0 ct1 ct2 : Env) (k : Int) (p1 p2 : Prog),
      (vjpProg p0 (p1 ++ p2) ct1).2 =
        (vjpProg p0 p1 (vjpProg (evalProg p0 p1) p2 ct1).2).2 ∧
      (vjpProg p0 p1 Env.zero).2 = Env.zero ∧
      (vjpProg p0 p1 (Env.add ct1 ct2)).2 =
        Env.add (vjpProg p0 p1 ct1).2 (vjpProg p0 p1 ct2).2 ∧
      (vjpProg p0 p1 (Env.scale k ct1)).2 =
        Env.scale k (vjpProg p0 p1 ct1).2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact jvpProg_eq_dualRing
  · intro p0 t1 t2 k prog
    exact ⟨jvpProg_primal ⟨p0, t1⟩ prog,
           jvpProg_tangent_zero p0 prog,
           jvpProg_tangent_add p0 t1 t2 prog,
           jvpProg_tangent_scale p0 k t1 prog⟩
  · exact unzip_jvp_exact
  · intro n t ct lp h
    exact evalCotProg_transpose_adjoint t ct lp h
  · exact transposeLinProg_append
  · intro n p0 t0 ct prog h
    exact vjp_jvp_adjoint p0 t0 ct prog h
  · intro n p0 prog h
    exact vjp_jacobian_eq_jvp_jacobian_transpose p0 prog h
  · intro p0 ct1 ct2 k p1 p2
    exact ⟨vjp_append_chain_rule p0 ct1 p1 p2,
           vjp_zero p0 p1,
           vjp_add p0 ct1 ct2 p1,
           vjp_scale p0 k ct1 p1⟩

end ZedVerify.ReverseModeAdLinearTransposeSound

#print axioms ZedVerify.ReverseModeAdLinearTransposeSound.master_reverse_mode_ad_linear_transpose_soundness
