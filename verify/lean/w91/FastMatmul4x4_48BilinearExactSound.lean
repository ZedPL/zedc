/-
  Wave 91 — Zero-Trust Formal Proof (`w91_lean_04_matmul48_bilinear`):
  Algebraic Correctness of 48-Multiplication 4x4 Bilinear Matrix Multiplication
  over Any Commutative Ring with Exact Witness Verification
  (`verify/lean/w91/FastMatmul4x4_48BilinearExactSound.lean`).

  Pure core Lean 4 (`Init` only) — ZERO external imports (no Mathlib/Std),
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`,
  ZERO `native_decide`, ZERO `implemented_by`.

  Verified under `lean --trust=0 -DwarningAsError=true`.

  Contents:
  1. Commutative Rings (`CommRing`), Ring Homomorphisms (`RingHom`), Dyadic Rings
     (`DyadicRing`), Finite-Sum Algebra, and Concrete Instances (`Int`, `ZMod 2`,
     `ZMod 17`, `ZMod 31`).
  2. Flat Row-Major 4x4 Matrix Algebra (`Mat4 R := Fin 16 → R`) and Schoolbook
     64-Multiplication Product (`matmul4Std`) with Associativity, Identity,
     Additivity, and Homomorphism Naturality.
  3. Rank-`r` Bilinear Tensor Decomposition (`BilinearScheme r`), Brent Triple-Product
     Equations (`SatisfiesBrent`), Universal Scaled Soundness over Any `CommRing`,
     Exact Unscaled Soundness over Any `DyadicRing`, and Converse Necessity over `Int`.
  4. Deterministic 4-Phase Contraction State Machine (`ExecState`) with Step-by-Step
     Preservation Invariants, Exact Multiplication-Count Accounting (`mulCount = 48 < 64`),
     and End-to-End 160-Step Machine Soundness.
  5. Balanced-Radix Kronecker Polynomial Uniqueness Theorem for Zero-Trust Kernel
     Verification of All `16^3 = 4096` Brent Equations Without `native_decide`.
  6. Concrete 48-Multiplication WR1 `<4x4x4 : 48>` Scheme (`scalePow = 2`, factor `4`):
     Complete Kernel Proof of `wr1_satisfies_brent`, Universal Ring Soundness,
     Dyadic Exactness, and State-Machine Soundness.
  7. Seven Concrete Executable Witnesses (`decide` / `rfl`) Covering Dense `Int`,
     Permutation, Nilpotent, `ZMod 17`, `ZMod 31`, Basis Products, and Full 160-Step
     State-Machine Execution.
  8. Seven Negative Counterexample Theorems (`¬ ...`) Proving Sensitivity to Rank-47
     Truncation, `W` Sign Flip, `U`/`V` Entry Perturbations, Wrong Scale Exponents,
     and Non-Dyadic Characteristic-2 Collapse.

  Attribution & MIT License Notice:
    The WR1 `<4x4x4 : 48>` integer bilinear decomposition tables are derived from
    `AxionProofs/fast-matmul-4x4-48` by Kias Henry (MIT License), packaged in
    `zed/lib/tensor/fast_matmul_4x4_48_wr1_slp.zed`.
-/

namespace FastMatmul4x4_48BilinearExactSound

private abbrev m2 : Int := Int.negSucc 1
private abbrev m1 : Int := Int.negSucc 0
private abbrev z0 : Int := Int.ofNat 0
private abbrev p1 : Int := Int.ofNat 1
private abbrev p2 : Int := Int.ofNat 2

-- Version-independent `ite`/`dite` helpers (zero deprecation warnings across Lean 4.20–4.36).
private theorem ite_t {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  by_cases hc : c
  · simp [hc]
  · exact absurd h hc

private theorem ite_f {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  by_cases hc : c
  · exact absurd hc h
  · simp [hc]

private theorem dite_t {α : Sort _} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬ c → α) :
    (if hc : c then a hc else b hc) = a h := by
  by_cases hc : c
  · simp [hc]
  · exact absurd h hc

/-! ## Section 1: Commutative Rings, Homomorphisms, Dyadic Rings & Finite Sums -/

/-- Exact commutative ring with unital `Int` cast homomorphism. -/
structure CommRing (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  intCast : Int → R
  add_assoc      : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm       : ∀ a b, add a b = add b a
  zero_add       : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc      : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm       : ∀ a b, mul a b = mul b a
  one_mul        : ∀ a, mul one a = a
  left_distrib   : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  intCast_zero   : intCast 0 = zero
  intCast_one    : intCast 1 = one
  intCast_add    : ∀ a b, intCast (a + b) = add (intCast a) (intCast b)
  intCast_mul    : ∀ a b, intCast (a * b) = mul (intCast a) (intCast b)

/-- Unital ring homomorphism preserving `0`, `1`, `+`, `*`, and `intCast`. -/
structure RingHom {R S : Type} (CR : CommRing R) (CS : CommRing S) where
  fn          : R → S
  map_zero    : fn CR.zero = CS.zero
  map_one     : fn CR.one = CS.one
  map_add     : ∀ x y, fn (CR.add x y) = CS.add (fn x) (fn y)
  map_mul     : ∀ x y, fn (CR.mul x y) = CS.mul (fn x) (fn y)
  map_intCast : ∀ k, fn (CR.intCast k) = CS.intCast k

/-- Commutative ring in which `2` is invertible (`Z[1/2]`, `Q`, `R`, `ZMod (2k+1)`). -/
structure DyadicRing (R : Type) extends CommRing R where
  inv2 : R
  two_mul_inv2 : mul (intCast 2) inv2 = one

section RingLaws
variable {R : Type} (CR : CommRing R)

/-- Integer scalar multiplication `k • x := intCast k * x`. -/
def zsmul (k : Int) (x : R) : R := CR.mul (CR.intCast k) x

theorem add_zero (a : R) : CR.add a CR.zero = a := by
  rw [CR.add_comm, CR.zero_add]

theorem mul_one (a : R) : CR.mul a CR.one = a := by
  rw [CR.mul_comm, CR.one_mul]

theorem right_distrib (a b c : R) :
    CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CR.add a b = CR.add a c) : b = c := by
  have h1 : CR.add (CR.neg a) (CR.add a b) = CR.add (CR.neg a) (CR.add a c) := by rw [h]
  rw [← CR.add_assoc, ← CR.add_assoc, CR.add_comm (CR.neg a) a,
      CR.add_neg_cancel, CR.zero_add, CR.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : CR.mul a CR.zero = CR.zero := by
  have h : CR.add (CR.mul a CR.zero) (CR.mul a CR.zero) = CR.add (CR.mul a CR.zero) CR.zero := by
    rw [← CR.left_distrib, CR.zero_add, add_zero CR]
  exact add_left_cancel CR h

theorem zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm, mul_zero CR]

theorem zsmul_zero (x : R) : zsmul CR 0 x = CR.zero := by
  unfold zsmul; rw [CR.intCast_zero, zero_mul CR]

theorem zsmul_one (x : R) : zsmul CR 1 x = x := by
  unfold zsmul; rw [CR.intCast_one, CR.one_mul]

theorem zsmul_add_left (a b : Int) (x : R) :
    zsmul CR (a + b) x = CR.add (zsmul CR a x) (zsmul CR b x) := by
  unfold zsmul; rw [CR.intCast_add, right_distrib CR]

theorem zsmul_add_right (k : Int) (x y : R) :
    zsmul CR k (CR.add x y) = CR.add (zsmul CR k x) (zsmul CR k y) := by
  unfold zsmul; rw [CR.left_distrib]

theorem zsmul_mul_int (a b : Int) (x : R) :
    zsmul CR (a * b) x = zsmul CR a (zsmul CR b x) := by
  unfold zsmul; rw [CR.intCast_mul, CR.mul_assoc]

theorem zsmul_mul_left (k : Int) (x y : R) :
    zsmul CR k (CR.mul x y) = CR.mul (zsmul CR k x) y := by
  unfold zsmul; rw [CR.mul_assoc]

theorem zsmul_mul_right (k : Int) (x y : R) :
    zsmul CR k (CR.mul x y) = CR.mul x (zsmul CR k y) := by
  unfold zsmul
  rw [CR.mul_comm (CR.intCast k) (CR.mul x y), CR.mul_assoc,
      CR.mul_comm y (CR.intCast k)]

/-- Finite sum `∑_{i : Fin n} f i` over an arbitrary commutative ring. -/
def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => CR.zero
  | n + 1, f => CR.add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin CR n f = sumFin CR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_zero (n : Nat) : sumFin CR n (fun _ => CR.zero) = CR.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin]; rw [ih, CR.zero_add]

theorem sumFin_add (n : Nat) (f g : Fin n → R) :
    sumFin CR n (fun i => CR.add (f i) (g i)) = CR.add (sumFin CR n f) (sumFin CR n g) := by
  induction n with
  | zero => simp only [sumFin]; rw [CR.zero_add]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [CR.add_assoc, CR.add_assoc]
    congr 1
    rw [← CR.add_assoc, CR.add_comm (sumFin CR n (fun i => g i.castSucc)), CR.add_assoc]

theorem sumFin_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    CR.mul c (sumFin CR n f) = sumFin CR n (fun i => CR.mul c (f i)) := by
  induction n with
  | zero => simp only [sumFin]; exact mul_zero CR c
  | succ n ih =>
    simp only [sumFin]
    rw [CR.left_distrib, ih (fun i => f i.castSucc)]

theorem sumFin_mul_right (n : Nat) (f : Fin n → R) (c : R) :
    CR.mul (sumFin CR n f) c = sumFin CR n (fun i => CR.mul (f i) c) := by
  induction n with
  | zero => simp only [sumFin]; exact zero_mul CR c
  | succ n ih =>
    simp only [sumFin]
    rw [right_distrib CR, ih (fun i => f i.castSucc)]

theorem sumFin_zsmul_left (n : Nat) (k : Int) (f : Fin n → R) :
    zsmul CR k (sumFin CR n f) = sumFin CR n (fun i => zsmul CR k (f i)) :=
  sumFin_mul_left CR n (CR.intCast k) f

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → R) :
    sumFin CR m (fun i => sumFin CR n (fun j => f i j)) =
    sumFin CR n (fun j => sumFin CR m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFin]; rw [sumFin_zero CR]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add CR]

theorem sumFin_single {n : Nat} (k : Fin n) (v : R) :
    sumFin CR n (fun i => if i = k then v else CR.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val < n
    · let k' : Fin n := ⟨k.val, hk⟩
      have hlast : Fin.last n ≠ k := by
        intro heq
        have hv : n = k.val := congrArg Fin.val heq
        omega
      rw [ite_f hlast, add_zero CR]
      have hcongr :
          sumFin CR n (fun i : Fin n => if i.castSucc = k then v else CR.zero) =
          sumFin CR n (fun i : Fin n => if i = k' then v else CR.zero) := by
        apply sumFin_congr CR
        intro i
        have hiff : i.castSucc = k ↔ i = k' := by
          constructor
          · intro h
            have hv : i.val = k.val := congrArg Fin.val h
            exact Fin.ext hv
          · intro h
            have hv : i.val = k.val := congrArg Fin.val h
            exact Fin.ext hv
        by_cases hi : i = k'
        · rw [ite_t hi, ite_t (hiff.mpr hi)]
        · rw [ite_f hi, ite_f (fun hc => hi (hiff.mp hc))]
      rw [hcongr]
      exact ih k'
    · have hklast : k = Fin.last n := by
        apply Fin.ext
        have hlt := k.isLt
        have hlv : (Fin.last n).val = n := rfl
        omega
      subst hklast
      rw [ite_t rfl]
      have hzero :
          sumFin CR n (fun i : Fin n => if i.castSucc = Fin.last n then v else CR.zero) =
          CR.zero := by
        rw [sumFin_congr CR (g := fun _ => CR.zero)]
        · exact sumFin_zero CR n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq
            have hv : i.val = n := congrArg Fin.val heq
            omega
          rw [ite_f hne]
      rw [hzero, CR.zero_add]

end RingLaws

theorem hom_preserves_zsmul {R S : Type} {CR : CommRing R} {CS : CommRing S}
    (φ : RingHom CR CS) (k : Int) (x : R) :
    φ.fn (zsmul CR k x) = zsmul CS k (φ.fn x) := by
  unfold zsmul
  rw [φ.map_mul, φ.map_intCast]

theorem hom_preserves_sumFin {R S : Type} {CR : CommRing R} {CS : CommRing S}
    (φ : RingHom CR CS) (n : Nat) (f : Fin n → R) :
    φ.fn (sumFin CR n f) = sumFin CS n (fun i => φ.fn (f i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ n ih =>
    simp only [sumFin]
    rw [φ.map_add, ih (fun i => f i.castSucc)]

/-- Fast integer finite sum (avoids indirect `CommRing` dispatch in kernel `decide`). -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f (Fin.last n)

/-- Exact commutative ring instance on `Int`. -/
def intCommRing : CommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  intCast := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  intCast_zero := rfl
  intCast_one := rfl
  intCast_add _ _ := rfl
  intCast_mul _ _ := rfl

theorem sumFinInt_eq_sumFin (n : Nat) (f : Fin n → Int) :
    sumFinInt n f = sumFin intCommRing n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumFinInt, sumFin]
    rw [ih (fun i => f i.castSucc)]
    rfl

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  rw [sumFinInt_eq_sumFin, sumFinInt_eq_sumFin]; exact sumFin_congr intCommRing h

theorem sumFinInt_zero (n : Nat) : sumFinInt n (fun _ => 0) = 0 := by
  rw [sumFinInt_eq_sumFin]; exact sumFin_zero intCommRing n

theorem sumFinInt_add (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  rw [sumFinInt_eq_sumFin, sumFinInt_eq_sumFin, sumFinInt_eq_sumFin]
  exact sumFin_add intCommRing n f g

theorem sumFinInt_sub (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFinInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    c * sumFinInt n f = sumFinInt n (fun i => c * f i) := by
  rw [sumFinInt_eq_sumFin, sumFinInt_eq_sumFin]
  exact sumFin_mul_left intCommRing n c f

theorem sumFinInt_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFinInt n f * c = sumFinInt n (fun i => f i * c) := by
  rw [sumFinInt_eq_sumFin, sumFinInt_eq_sumFin]
  exact sumFin_mul_right intCommRing n f c

theorem sumFinInt_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFinInt m (fun i => sumFinInt n (fun j => f i j)) =
    sumFinInt n (fun j => sumFinInt m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFinInt]; rw [sumFinInt_zero]
  | succ m ih =>
    simp only [sumFinInt]
    rw [ih (fun i j => f i.castSucc j), ← sumFinInt_add]

theorem sumFinInt_single {n : Nat} (k : Fin n) (v : Int) :
    sumFinInt n (fun i => if i = k then v else 0) = v := by
  rw [sumFinInt_eq_sumFin]; exact sumFin_single intCommRing k v

theorem sumFin_zsmul_coeff {R : Type} (CR : CommRing R) (n : Nat) (c : Fin n → Int) (x : R) :
    sumFin CR n (fun i => zsmul CR (c i) x) = zsmul CR (sumFinInt n c) x := by
  induction n with
  | zero => simp only [sumFin, sumFinInt]; rw [zsmul_zero CR]
  | succ n ih =>
    simp only [sumFin, sumFinInt]
    rw [ih (fun i => c i.castSucc), ← zsmul_add_left CR]

/-- Characteristic-2 field `F_2` (`Bool` with XOR and AND), non-dyadic (`2 = 0`). -/
def zmod2CommRing : CommRing Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  intCast k := decide (k % 2 ≠ 0)
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg_cancel a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  intCast_zero := rfl
  intCast_one := rfl
  intCast_add a b := by
    have h1 : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
    have ha := Int.emod_nonneg a (by omega : (2 : Int) ≠ 0)
    have ha2 := Int.emod_lt_of_pos a (by omega : (0 : Int) < 2)
    have hb := Int.emod_nonneg b (by omega : (2 : Int) ≠ 0)
    have hb2 := Int.emod_lt_of_pos b (by omega : (0 : Int) < 2)
    rw [h1]
    have haCases : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hbCases : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases haCases with h | h <;> rcases hbCases with h' | h' <;> simp [h, h']
  intCast_mul a b := by
    have h1 : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
    have ha := Int.emod_nonneg a (by omega : (2 : Int) ≠ 0)
    have ha2 := Int.emod_lt_of_pos a (by omega : (0 : Int) < 2)
    have hb := Int.emod_nonneg b (by omega : (2 : Int) ≠ 0)
    have hb2 := Int.emod_lt_of_pos b (by omega : (0 : Int) < 2)
    rw [h1]
    have haCases : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hbCases : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases haCases with h | h <;> rcases hbCases with h' | h' <;> simp [h, h']

/-- Canonical cast `Int → Fin p` via Euclidean remainder `k % p`. -/
def zmodCast (p : Nat) (hp : 0 < p) (k : Int) : Fin p :=
  ⟨Int.toNat (k % (p : Int)), by
    have h1 := Int.emod_nonneg k (by omega : (p : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos k (by omega : (0 : Int) < (p : Int))
    omega⟩

private theorem zmodCast_add (p : Nat) (hp : 0 < p) (a b : Int) :
    zmodCast p hp (a + b) =
    ⟨((zmodCast p hp a).val + (zmodCast p hp b).val) % p, Nat.mod_lt _ hp⟩ := by
  apply Fin.ext
  simp only [zmodCast]
  have ha1 := Int.emod_nonneg a (by omega : (p : Int) ≠ 0)
  have ha2 := Int.emod_lt_of_pos a (by omega : (0 : Int) < (p : Int))
  have hb1 := Int.emod_nonneg b (by omega : (p : Int) ≠ 0)
  have hb2 := Int.emod_lt_of_pos b (by omega : (0 : Int) < (p : Int))
  have hab : (a + b) % (p : Int) = (a % (p : Int) + b % (p : Int)) % (p : Int) :=
    Int.add_emod a b (p : Int)
  rw [hab]
  have hsum : (a % (p : Int) + b % (p : Int)) =
      (((a % (p : Int)).toNat + (b % (p : Int)).toNat : Nat) : Int) := by omega
  rw [hsum]
  have hmod :
      ((((a % (p : Int)).toNat + (b % (p : Int)).toNat : Nat) : Int) % (p : Int)) =
      ((((a % (p : Int)).toNat + (b % (p : Int)).toNat) % p : Nat) : Int) :=
    Int.natCast_emod _ _
  rw [hmod]
  rfl

private theorem zmodCast_mul (p : Nat) (hp : 0 < p) (a b : Int) :
    zmodCast p hp (a * b) =
    ⟨((zmodCast p hp a).val * (zmodCast p hp b).val) % p, Nat.mod_lt _ hp⟩ := by
  apply Fin.ext
  simp only [zmodCast]
  have ha1 := Int.emod_nonneg a (by omega : (p : Int) ≠ 0)
  have hb1 := Int.emod_nonneg b (by omega : (p : Int) ≠ 0)
  have hab : (a * b) % (p : Int) = ((a % (p : Int)) * (b % (p : Int))) % (p : Int) :=
    Int.mul_emod a b (p : Int)
  rw [hab]
  have hae : a % (p : Int) = ((a % (p : Int)).toNat : Int) := by omega
  have hbe : b % (p : Int) = ((b % (p : Int)).toNat : Int) := by omega
  rw [hae, hbe]
  have hmul :
      (((a % (p : Int)).toNat : Int) * ((b % (p : Int)).toNat : Int)) =
      (((a % (p : Int)).toNat * (b % (p : Int)).toNat : Nat) : Int) := rfl
  rw [hmul]
  have hmod :
      ((((a % (p : Int)).toNat * (b % (p : Int)).toNat : Nat) : Int) % (p : Int)) =
      ((((a % (p : Int)).toNat * (b % (p : Int)).toNat) % p : Nat) : Int) :=
    Int.natCast_emod _ _
  rw [hmod]
  rfl

/-- Dyadic commutative ring `ZMod p` for any odd `p = 2*k + 1` (`2 * (k + 1) ≡ 1 mod p`). -/
def zmodOddDyadicRing (k : Nat) : DyadicRing (Fin (2 * k + 1)) where
  zero := ⟨0, by omega⟩
  one := ⟨1 % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  add a b := ⟨(a.val + b.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  neg a := ⟨((2 * k + 1) - a.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  intCast := zmodCast (2 * k + 1) (by omega)
  inv2 := ⟨(k + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  add_assoc a b c := by
    apply Fin.ext; simp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; simp only [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt a.isLt
  add_neg_cancel a := by
    apply Fin.ext; simp only
    rw [Nat.add_mod_mod]
    have hlt := a.isLt
    have hsum : a.val + (2 * k + 1 - a.val) = 2 * k + 1 := by omega
    rw [hsum, Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; simp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext; simp only [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext; simp only
    rw [Nat.mod_mul_mod, Nat.one_mul]
    exact Nat.mod_eq_of_lt a.isLt
  left_distrib a b c := by
    apply Fin.ext; simp only
    rw [Nat.mul_mod_mod, Nat.mul_add]
    exact Nat.add_mod (a.val * b.val) (a.val * c.val) (2 * k + 1)
  intCast_zero := by
    apply Fin.ext; simp only [zmodCast]; rfl
  intCast_one := by
    apply Fin.ext; simp only [zmodCast]
    have h : ((1 : Nat) : Int) % ((2 * k + 1 : Nat) : Int) = ((1 % (2 * k + 1) : Nat) : Int) :=
      Int.natCast_emod 1 (2 * k + 1)
    change Int.toNat (((1 : Nat) : Int) % ((2 * k + 1 : Nat) : Int)) = 1 % (2 * k + 1)
    rw [h]; rfl
  intCast_add a b := zmodCast_add (2 * k + 1) (by omega) a b
  intCast_mul a b := zmodCast_mul (2 * k + 1) (by omega) a b
  two_mul_inv2 := by
    apply Fin.ext; simp only [zmodCast]
    have h2 : ((2 : Nat) : Int) % ((2 * k + 1 : Nat) : Int) = ((2 % (2 * k + 1) : Nat) : Int) :=
      Int.natCast_emod 2 (2 * k + 1)
    change (Int.toNat (((2 : Nat) : Int) % ((2 * k + 1 : Nat) : Int)) * ((k + 1) % (2 * k + 1))) %
        (2 * k + 1) = 1 % (2 * k + 1)
    rw [h2]
    change ((2 % (2 * k + 1)) * ((k + 1) % (2 * k + 1))) % (2 * k + 1) = 1 % (2 * k + 1)
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
    have hmul : 2 * (k + 1) = 1 + (2 * k + 1) := by omega
    rw [hmul, Nat.add_mod_right]

/-- Concrete dyadic ring `ZMod 17` (`k = 8`, `inv2 = 9`, `2 * 9 = 18 ≡ 1 mod 17`). -/
abbrev zmod17DyadicRing : DyadicRing (Fin 17) := zmodOddDyadicRing 8

/-- Concrete dyadic ring `ZMod 31` (`k = 15`, `inv2 = 16`, `2 * 16 = 32 ≡ 1 mod 31`). -/
abbrev zmod31DyadicRing : DyadicRing (Fin 31) := zmodOddDyadicRing 15

/-- Canonical projection homomorphism `Int → ZMod (2k + 1)`. -/
def intToZModOddHom (k : Nat) : RingHom intCommRing (zmodOddDyadicRing k).toCommRing where
  fn := (zmodOddDyadicRing k).intCast
  map_zero := (zmodOddDyadicRing k).intCast_zero
  map_one := (zmodOddDyadicRing k).intCast_one
  map_add := (zmodOddDyadicRing k).intCast_add
  map_mul := (zmodOddDyadicRing k).intCast_mul
  map_intCast _ := rfl

/-! ## Section 2: Flat Row-Major 4x4 Matrix Algebra Over Any Commutative Ring -/

/-- Flat row-major `4 x 4` matrix over `R` (`index = 4 * row + col`). -/
abbrev Mat4 (R : Type) := Fin 16 → R

/-- Row-major index `(r, c) ↦ 4*r + c`. -/
def idx4 (r c : Fin 4) : Fin 16 := ⟨4 * r.val + c.val, by omega⟩

/-- Row extraction `o ↦ o / 4`. -/
def row4 (o : Fin 16) : Fin 4 := ⟨o.val / 4, by omega⟩

/-- Column extraction `o ↦ o % 4`. -/
def col4 (o : Fin 16) : Fin 4 := ⟨o.val % 4, by omega⟩

theorem row4_idx4 (r c : Fin 4) : row4 (idx4 r c) = r := by
  apply Fin.ext; simp only [row4, idx4]; omega

theorem col4_idx4 (r c : Fin 4) : col4 (idx4 r c) = c := by
  apply Fin.ext; simp only [col4, idx4]; omega

theorem idx4_row4_col4 (o : Fin 16) : idx4 (row4 o) (col4 o) = o := by
  apply Fin.ext; simp only [idx4, row4, col4]; omega

/-- Zero `4 x 4` matrix. -/
def matZero {R : Type} (CR : CommRing R) : Mat4 R := fun _ => CR.zero

/-- Identity `4 x 4` matrix. -/
def matId {R : Type} (CR : CommRing R) : Mat4 R :=
  fun o => if row4 o = col4 o then CR.one else CR.zero

/-- Elementwise `4 x 4` matrix addition. -/
def matAdd {R : Type} (CR : CommRing R) (A B : Mat4 R) : Mat4 R :=
  fun o => CR.add (A o) (B o)

/-- Integer scalar multiplication on `4 x 4` matrices. -/
def matZScale {R : Type} (CR : CommRing R) (k : Int) (A : Mat4 R) : Mat4 R :=
  fun o => zsmul CR k (A o)

/-- Basis matrix `E_{p}` with `1` at flat position `p : Fin 16` and `0` elsewhere. -/
def matBasis {R : Type} (CR : CommRing R) (p : Fin 16) : Mat4 R :=
  fun o => if o = p then CR.one else CR.zero

/-- Lift a ring homomorphism entrywise to `4 x 4` matrices. -/
def matMap {R S : Type} {CR : CommRing R} {CS : CommRing S}
    (φ : RingHom CR CS) (A : Mat4 R) : Mat4 S :=
  fun o => φ.fn (A o)

/-- Standard schoolbook `64`-multiplication `4 x 4` matrix product. -/
def matmul4Std {R : Type} (CR : CommRing R) (A B : Mat4 R) : Mat4 R :=
  fun o => sumFin CR 4 (fun k => CR.mul (A (idx4 (row4 o) k)) (B (idx4 k (col4 o))))

theorem matmul4Std_zero_left {R : Type} (CR : CommRing R) (B : Mat4 R) (o : Fin 16) :
    matmul4Std CR (matZero CR) B o = CR.zero := by
  unfold matmul4Std matZero
  rw [sumFin_congr CR (g := fun _ => CR.zero)]
  · exact sumFin_zero CR 4
  · intro k; exact zero_mul CR _

theorem matmul4Std_zero_right {R : Type} (CR : CommRing R) (A : Mat4 R) (o : Fin 16) :
    matmul4Std CR A (matZero CR) o = CR.zero := by
  unfold matmul4Std matZero
  rw [sumFin_congr CR (g := fun _ => CR.zero)]
  · exact sumFin_zero CR 4
  · intro k; exact mul_zero CR _

theorem matmul4Std_id_left {R : Type} (CR : CommRing R) (B : Mat4 R) (o : Fin 16) :
    matmul4Std CR (matId CR) B o = B o := by
  unfold matmul4Std matId
  have hcongr :
      sumFin CR 4 (fun k =>
        CR.mul (if row4 (idx4 (row4 o) k) = col4 (idx4 (row4 o) k) then CR.one else CR.zero)
               (B (idx4 k (col4 o)))) =
      sumFin CR 4 (fun k => if k = row4 o then B o else CR.zero) := by
    apply sumFin_congr CR
    intro k
    rw [row4_idx4, col4_idx4]
    by_cases hk : k = row4 o
    · subst hk
      rw [ite_t rfl, ite_t rfl, CR.one_mul, idx4_row4_col4]
    · have hne : row4 o ≠ k := fun h => hk h.symm
      rw [ite_f hne, ite_f hk, zero_mul CR]
  rw [hcongr]
  exact sumFin_single CR (row4 o) (B o)

theorem matmul4Std_id_right {R : Type} (CR : CommRing R) (A : Mat4 R) (o : Fin 16) :
    matmul4Std CR A (matId CR) o = A o := by
  unfold matmul4Std matId
  have hcongr :
      sumFin CR 4 (fun k =>
        CR.mul (A (idx4 (row4 o) k))
               (if row4 (idx4 k (col4 o)) = col4 (idx4 k (col4 o)) then CR.one else CR.zero)) =
      sumFin CR 4 (fun k => if k = col4 o then A o else CR.zero) := by
    apply sumFin_congr CR
    intro k
    rw [row4_idx4, col4_idx4]
    by_cases hk : k = col4 o
    · subst hk
      rw [ite_t rfl, ite_t rfl, mul_one CR, idx4_row4_col4]
    · rw [ite_f hk, ite_f hk, mul_zero CR]
  rw [hcongr]
  exact sumFin_single CR (col4 o) (A o)

theorem matmul4Std_add_left {R : Type} (CR : CommRing R) (A₁ A₂ B : Mat4 R) (o : Fin 16) :
    matmul4Std CR (matAdd CR A₁ A₂) B o =
    matAdd CR (matmul4Std CR A₁ B) (matmul4Std CR A₂ B) o := by
  unfold matmul4Std matAdd
  rw [← sumFin_add CR]
  apply sumFin_congr CR
  intro k
  exact right_distrib CR _ _ _

theorem matmul4Std_add_right {R : Type} (CR : CommRing R) (A B₁ B₂ : Mat4 R) (o : Fin 16) :
    matmul4Std CR A (matAdd CR B₁ B₂) o =
    matAdd CR (matmul4Std CR A B₁) (matmul4Std CR A B₂) o := by
  unfold matmul4Std matAdd
  rw [← sumFin_add CR]
  apply sumFin_congr CR
  intro k
  exact CR.left_distrib _ _ _

theorem matmul4Std_assoc {R : Type} (CR : CommRing R) (A B C : Mat4 R) (o : Fin 16) :
    matmul4Std CR (matmul4Std CR A B) C o = matmul4Std CR A (matmul4Std CR B C) o := by
  unfold matmul4Std
  have hL :
      sumFin CR 4 (fun k =>
        CR.mul (sumFin CR 4 (fun l => CR.mul (A (idx4 (row4 (idx4 (row4 o) k)) l))
                                             (B (idx4 l (col4 (idx4 (row4 o) k))))))
               (C (idx4 k (col4 o)))) =
      sumFin CR 4 (fun k => sumFin CR 4 (fun l =>
        CR.mul (CR.mul (A (idx4 (row4 o) l)) (B (idx4 l k))) (C (idx4 k (col4 o))))) := by
    apply sumFin_congr CR; intro k
    rw [sumFin_mul_right CR]
    apply sumFin_congr CR; intro l
    rw [row4_idx4, col4_idx4]
  have hR :
      sumFin CR 4 (fun l =>
        CR.mul (A (idx4 (row4 o) l))
               (sumFin CR 4 (fun k => CR.mul (B (idx4 (row4 (idx4 l (col4 o))) k))
                                             (C (idx4 k (col4 (idx4 l (col4 o)))))))) =
      sumFin CR 4 (fun l => sumFin CR 4 (fun k =>
        CR.mul (CR.mul (A (idx4 (row4 o) l)) (B (idx4 l k))) (C (idx4 k (col4 o))))) := by
    apply sumFin_congr CR; intro l
    rw [sumFin_mul_left CR]
    apply sumFin_congr CR; intro k
    rw [row4_idx4, col4_idx4, CR.mul_assoc]
  rw [hL, hR, sumFin_swap CR]

theorem hom_preserves_matmul4Std {R S : Type} {CR : CommRing R} {CS : CommRing S}
    (φ : RingHom CR CS) (A B : Mat4 R) (o : Fin 16) :
    matMap φ (matmul4Std CR A B) o = matmul4Std CS (matMap φ A) (matMap φ B) o := by
  unfold matMap matmul4Std
  rw [hom_preserves_sumFin φ]
  apply sumFin_congr CS
  intro k
  exact φ.map_mul _ _

/-! ## Section 3: Rank-`r` Bilinear Tensor Decomposition & Master Brent Bridge -/

/-- Linear combination of a `4 x 4` matrix using 16 integer weights. -/
def evalLin16 {R : Type} (CR : CommRing R) (coeff : Fin 16 → Int) (M : Mat4 R) : R :=
  sumFin CR 16 (fun p => zsmul CR (coeff p) (M p))

/-- Rank-`r` integer bilinear tensor scheme for `4 x 4` matrix multiplication with
    dyadic scale factor `2^scalePow`. -/
structure BilinearScheme (r : Nat) where
  U : Fin r → Fin 16 → Int
  V : Fin r → Fin 16 → Int
  W : Fin 16 → Fin r → Int
  scalePow : Nat

/-- Evaluates a rank-`r` bilinear scheme over ANY commutative ring (exact `r` products). -/
def evalScheme {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (A B : Mat4 R) : Mat4 R :=
  fun o =>
    sumFin CR r (fun m =>
      zsmul CR (S.W o m) (CR.mul (evalLin16 CR (S.U m) A) (evalLin16 CR (S.V m) B)))

/-- Brent triple-product contraction coefficient `T[o, p, q] = ∑_m W[o,m] * U[m,p] * V[m,q]`. -/
def brentTensor {r : Nat} (S : BilinearScheme r) (o p q : Fin 16) : Int :=
  sumFinInt r (fun m => S.W o m * (S.U m p * S.V m q))

/-- Target `4 x 4` matrix-multiplication structure tensor `δ_{o_r,p_r} δ_{p_c,q_r} δ_{q_c,o_c}`. -/
def kronMat4 (o p q : Fin 16) : Int :=
  if row4 o = row4 p ∧ col4 p = row4 q ∧ col4 q = col4 o then 1 else 0

/-- Exact Brent tensor identity: all `16^3 = 4096` entries match `2^scalePow * kronMat4`. -/
def SatisfiesBrent {r : Nat} (S : BilinearScheme r) : Prop :=
  ∀ o p q : Fin 16, brentTensor S o p q = (2 ^ S.scalePow : Int) * kronMat4 o p q

/-- Power of `inv2` in a dyadic commutative ring (`(1/2)^k`). -/
def inv2Pow {R : Type} (DR : DyadicRing R) : Nat → R
  | 0 => DR.one
  | k + 1 => DR.mul DR.inv2 (inv2Pow DR k)

theorem inv2Pow_mul_twoPow {R : Type} (DR : DyadicRing R) (k : Nat) (x : R) :
    DR.mul (inv2Pow DR k) (zsmul DR.toCommRing ((2 : Int) ^ k) x) = x := by
  induction k with
  | zero =>
    simp only [inv2Pow, Int.pow_zero]
    rw [zsmul_one DR.toCommRing, DR.one_mul]
  | succ k ih =>
    simp only [inv2Pow, Int.pow_succ]
    rw [zsmul_mul_int DR.toCommRing ((2 : Int) ^ k) 2 x]
    have hcomm :
        zsmul DR.toCommRing ((2 : Int) ^ k) (zsmul DR.toCommRing 2 x) =
        zsmul DR.toCommRing 2 (zsmul DR.toCommRing ((2 : Int) ^ k) x) := by
      rw [← zsmul_mul_int DR.toCommRing, ← zsmul_mul_int DR.toCommRing, Int.mul_comm]
    rw [hcomm]
    unfold zsmul
    rw [DR.mul_assoc DR.inv2 (inv2Pow DR k)]
    rw [DR.mul_comm (inv2Pow DR k) (DR.mul (DR.intCast 2) _)]
    rw [DR.mul_assoc (DR.intCast 2)]
    rw [← DR.mul_assoc DR.inv2 (DR.intCast 2)]
    rw [DR.mul_comm DR.inv2 (DR.intCast 2), DR.two_mul_inv2, DR.one_mul]
    rw [DR.mul_comm _ (inv2Pow DR k)]
    exact ih

/-- Exact unscaled evaluation over any dyadic commutative ring. -/
def evalSchemeDyadic {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (A B : Mat4 R) : Mat4 R :=
  fun o => DR.mul (inv2Pow DR S.scalePow) (evalScheme DR.toCommRing S A B o)

theorem hom_preserves_evalLin16 {R S : Type} {CR : CommRing R} {CS : CommRing S}
    (φ : RingHom CR CS) (coeff : Fin 16 → Int) (M : Mat4 R) :
    φ.fn (evalLin16 CR coeff M) = evalLin16 CS coeff (matMap φ M) := by
  unfold evalLin16 matMap
  rw [hom_preserves_sumFin φ]
  apply sumFin_congr CS
  intro p
  exact hom_preserves_zsmul φ (coeff p) (M p)

/-- Universal naturality: any ring homomorphism commutes with bilinear scheme evaluation. -/
theorem hom_preserves_evalScheme {R S : Type} {CR : CommRing R} {CS : CommRing S}
    (φ : RingHom CR CS) {r : Nat} (Sc : BilinearScheme r) (A B : Mat4 R) (o : Fin 16) :
    matMap φ (evalScheme CR Sc A B) o =
    evalScheme CS Sc (matMap φ A) (matMap φ B) o := by
  change φ.fn (evalScheme CR Sc A B o) = evalScheme CS Sc (matMap φ A) (matMap φ B) o
  unfold evalScheme
  rw [hom_preserves_sumFin φ]
  apply sumFin_congr CS
  intro m
  rw [hom_preserves_zsmul φ, φ.map_mul, hom_preserves_evalLin16 φ, hom_preserves_evalLin16 φ]

/-- Key algebraic expansion: `evalScheme` equals the double sum weighted by `brentTensor`. -/
theorem evalScheme_eq_brent_expansion {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (A B : Mat4 R) (o : Fin 16) :
    evalScheme CR S A B o =
    sumFin CR 16 (fun p =>
      sumFin CR 16 (fun q =>
        zsmul CR (brentTensor S o p q) (CR.mul (A p) (B q)))) := by
  unfold evalScheme evalLin16
  have hstep1 :
      sumFin CR r (fun m =>
        zsmul CR (S.W o m)
          (CR.mul (sumFin CR 16 (fun p => zsmul CR (S.U m p) (A p)))
                  (sumFin CR 16 (fun q => zsmul CR (S.V m q) (B q))))) =
      sumFin CR r (fun m =>
        sumFin CR 16 (fun p =>
          sumFin CR 16 (fun q =>
            zsmul CR (S.W o m * (S.U m p * S.V m q)) (CR.mul (A p) (B q))))) := by
    apply sumFin_congr CR; intro m
    rw [sumFin_mul_right CR]
    rw [sumFin_zsmul_left CR]
    apply sumFin_congr CR; intro p
    rw [sumFin_mul_left CR]
    rw [sumFin_zsmul_left CR]
    apply sumFin_congr CR; intro q
    rw [zsmul_mul_int CR (S.W o m) (S.U m p * S.V m q)]
    congr 1
    rw [zsmul_mul_int CR (S.U m p) (S.V m q)]
    rw [zsmul_mul_right CR (S.V m q), zsmul_mul_left CR (S.U m p)]
  rw [hstep1]
  rw [sumFin_swap CR r 16]
  apply sumFin_congr CR; intro p
  rw [sumFin_swap CR r 16]
  apply sumFin_congr CR; intro q
  exact sumFin_zsmul_coeff CR r (fun m => S.W o m * (S.U m p * S.V m q)) (CR.mul (A p) (B q))

/-- Master Soundness Theorem: any bilinear scheme satisfying the `4096` Brent equations
    computes exact `2^scalePow • (A * B)` over ANY commutative ring `R`. -/
theorem brent_implies_evalScheme_exact {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (o : Fin 16) :
    evalScheme CR S A B o = zsmul CR ((2 : Int) ^ S.scalePow) (matmul4Std CR A B o) := by
  rw [evalScheme_eq_brent_expansion CR S A B o]
  have hsub :
      sumFin CR 16 (fun p =>
        sumFin CR 16 (fun q => zsmul CR (brentTensor S o p q) (CR.mul (A p) (B q)))) =
      zsmul CR ((2 : Int) ^ S.scalePow)
        (sumFin CR 16 (fun p =>
          sumFin CR 16 (fun q => zsmul CR (kronMat4 o p q) (CR.mul (A p) (B q))))) := by
    rw [sumFin_zsmul_left CR]
    apply sumFin_congr CR; intro p
    rw [sumFin_zsmul_left CR]
    apply sumFin_congr CR; intro q
    rw [hB o p q, zsmul_mul_int CR]
  rw [hsub]
  congr 1
  have hinner : ∀ p : Fin 16,
      sumFin CR 16 (fun q => zsmul CR (kronMat4 o p q) (CR.mul (A p) (B q))) =
      if row4 o = row4 p then CR.mul (A p) (B (idx4 (col4 p) (col4 o))) else CR.zero := by
    intro p
    by_cases hr : row4 o = row4 p
    · rw [ite_t hr]
      have hcongr :
          sumFin CR 16 (fun q => zsmul CR (kronMat4 o p q) (CR.mul (A p) (B q))) =
          sumFin CR 16 (fun q =>
            if q = idx4 (col4 p) (col4 o) then CR.mul (A p) (B (idx4 (col4 p) (col4 o)))
            else CR.zero) := by
        apply sumFin_congr CR; intro q
        unfold kronMat4
        have hiff : (row4 o = row4 p ∧ col4 p = row4 q ∧ col4 q = col4 o) ↔
            q = idx4 (col4 p) (col4 o) := by
          constructor
          · intro ⟨_, h1, h2⟩
            rw [← idx4_row4_col4 q, ← h1, h2]
          · intro hq
            subst hq
            exact ⟨hr, (row4_idx4 _ _).symm, col4_idx4 _ _⟩
        by_cases hq : q = idx4 (col4 p) (col4 o)
        · rw [ite_t (hiff.mpr hq), ite_t hq, zsmul_one CR, hq]
        · rw [ite_f (fun hc => hq (hiff.mp hc)), ite_f hq, zsmul_zero CR]
      rw [hcongr]
      exact sumFin_single CR (idx4 (col4 p) (col4 o)) _
    · rw [ite_f hr]
      rw [sumFin_congr CR (g := fun _ => CR.zero)]
      · exact sumFin_zero CR 16
      · intro q
        unfold kronMat4
        rw [ite_f (fun h => hr h.1), zsmul_zero CR]
  rw [sumFin_congr CR hinner]
  have h16_eq_4 :
      sumFin CR 16 (fun p =>
        if row4 o = row4 p then CR.mul (A p) (B (idx4 (col4 p) (col4 o))) else CR.zero) =
      sumFin CR 4 (fun k => CR.mul (A (idx4 (row4 o) k)) (B (idx4 k (col4 o)))) := by
    have hsplit : ∀ (f : Fin 16 → R),
        sumFin CR 16 f =
        sumFin CR 4 (fun r => sumFin CR 4 (fun c => f (idx4 r c))) := by
      intro f
      simp only [sumFin, idx4, CR.zero_add]
      repeat rw [← CR.add_assoc]
      rfl
    rw [hsplit]
    have houter :
        sumFin CR 4 (fun r =>
          sumFin CR 4 (fun c =>
            if row4 o = row4 (idx4 r c) then
              CR.mul (A (idx4 r c)) (B (idx4 (col4 (idx4 r c)) (col4 o)))
            else CR.zero)) =
        sumFin CR 4 (fun r =>
          if r = row4 o then
            sumFin CR 4 (fun k => CR.mul (A (idx4 (row4 o) k)) (B (idx4 k (col4 o))))
          else CR.zero) := by
      apply sumFin_congr CR; intro r
      by_cases hr : r = row4 o
      · subst hr
        rw [ite_t rfl]
        apply sumFin_congr CR; intro c
        rw [row4_idx4, col4_idx4, ite_t rfl]
      · rw [ite_f hr]
        rw [sumFin_congr CR (g := fun _ => CR.zero)]
        · exact sumFin_zero CR 4
        · intro c
          rw [row4_idx4]
          exact ite_f (fun h => hr h.symm) _ _
    rw [houter]
    exact sumFin_single CR (row4 o) _
  exact h16_eq_4

/-- Dyadic Exact Soundness Theorem: over ANY commutative ring where `2` is invertible,
    `evalSchemeDyadic` computes exact unscaled `matmul4Std`. -/
theorem brent_implies_evalSchemeDyadic_exact {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (o : Fin 16) :
    evalSchemeDyadic DR S A B o = matmul4Std DR.toCommRing A B o := by
  unfold evalSchemeDyadic
  rw [brent_implies_evalScheme_exact DR.toCommRing S hB A B o]
  exact inv2Pow_mul_twoPow DR S.scalePow (matmul4Std DR.toCommRing A B o)

/-- Evaluating `evalScheme` on basis matrices `E_p, E_q` recovers `brentTensor S o p q`. -/
theorem evalScheme_on_basis_eq_brent {r : Nat} (S : BilinearScheme r) (o p q : Fin 16) :
    evalScheme intCommRing S (matBasis intCommRing p) (matBasis intCommRing q) o =
    brentTensor S o p q := by
  rw [evalScheme_eq_brent_expansion intCommRing S]
  have h1 : ∀ p' : Fin 16,
      sumFin intCommRing 16 (fun q' =>
        zsmul intCommRing (brentTensor S o p' q')
          (intCommRing.mul (matBasis intCommRing p p') (matBasis intCommRing q q'))) =
      if p' = p then brentTensor S o p q else 0 := by
    intro p'
    by_cases hp : p' = p
    · subst hp
      rw [ite_t rfl]
      have hq :
          sumFin intCommRing 16 (fun q' =>
            zsmul intCommRing (brentTensor S o p' q')
              (intCommRing.mul (matBasis intCommRing p' p') (matBasis intCommRing q q'))) =
          sumFin intCommRing 16 (fun q' => if q' = q then brentTensor S o p' q else 0) := by
        apply sumFin_congr intCommRing; intro q'
        unfold matBasis zsmul intCommRing
        by_cases hqq : q' = q
        · subst hqq; simp
        · simp [hqq]
      rw [hq]
      exact sumFin_single intCommRing q _
    · rw [ite_f hp]
      rw [sumFin_congr intCommRing (g := fun _ => (0 : Int))]
      · exact sumFin_zero intCommRing 16
      · intro q'
        unfold matBasis zsmul intCommRing
        simp [hp]
  rw [sumFin_congr intCommRing h1]
  exact sumFin_single intCommRing p _

/-- Converse (Necessity) Theorem: exactness over `Int` implies all `4096` Brent equations. -/
theorem int_exact_implies_brent {r : Nat} (S : BilinearScheme r)
    (hInt : ∀ (A B : Mat4 Int) (o : Fin 16),
      evalScheme intCommRing S A B o = ((2 : Int) ^ S.scalePow) * matmul4Std intCommRing A B o) :
    SatisfiesBrent S := by
  intro o p q
  have h := hInt (matBasis intCommRing p) (matBasis intCommRing q) o
  rw [evalScheme_on_basis_eq_brent S o p q] at h
  rw [h]
  congr 1
  unfold matmul4Std matBasis kronMat4
  by_cases hcond : row4 o = row4 p ∧ col4 p = row4 q ∧ col4 q = col4 o
  · rw [ite_t hcond]
    rcases hcond with ⟨hr, hmid, hc⟩
    have hcongr :
        sumFin intCommRing 4 (fun k =>
          intCommRing.mul (if idx4 (row4 o) k = p then intCommRing.one else intCommRing.zero)
                          (if idx4 k (col4 o) = q then intCommRing.one else intCommRing.zero)) =
        sumFin intCommRing 4 (fun k => if k = col4 p then (1 : Int) else 0) := by
      apply sumFin_congr intCommRing; intro k
      by_cases hk : k = col4 p
      · subst hk
        have hp_eq : idx4 (row4 o) (col4 p) = p := by rw [hr, idx4_row4_col4]
        have hq_eq : idx4 (col4 p) (col4 o) = q := by rw [hmid, ← hc, idx4_row4_col4]
        simp [intCommRing, hp_eq, hq_eq]
      · have hp_ne : idx4 (row4 o) k ≠ p := by
          intro heq
          have := congrArg col4 heq
          rw [col4_idx4] at this
          exact hk this
        simp [intCommRing, hp_ne, hk]
    rw [hcongr]
    exact sumFin_single intCommRing (col4 p) 1
  · rw [ite_f hcond]
    rw [sumFin_congr intCommRing (g := fun _ => (0 : Int))]
    · exact sumFin_zero intCommRing 4
    · intro k
      by_cases hp_eq : idx4 (row4 o) k = p
      · by_cases hq_eq : idx4 k (col4 o) = q
        · exfalso
          apply hcond
          have h1 : row4 o = row4 p := by rw [← hp_eq, row4_idx4]
          have h2 : col4 p = row4 q := by rw [← hp_eq, col4_idx4, ← hq_eq, row4_idx4]
          have h3 : col4 q = col4 o := by rw [← hq_eq, col4_idx4]
          exact ⟨h1, h2, h3⟩
        · simp [intCommRing, hp_eq, hq_eq]
      · simp [intCommRing, hp_eq]

/-- Structural algebraic laws for valid dyadic bilinear schemes. -/
theorem evalSchemeDyadic_id_left {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (B : Mat4 R) (o : Fin 16) :
    evalSchemeDyadic DR S (matId DR.toCommRing) B o = B o := by
  rw [brent_implies_evalSchemeDyadic_exact DR S hB, matmul4Std_id_left]

theorem evalSchemeDyadic_id_right {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A : Mat4 R) (o : Fin 16) :
    evalSchemeDyadic DR S A (matId DR.toCommRing) o = A o := by
  rw [brent_implies_evalSchemeDyadic_exact DR S hB, matmul4Std_id_right]

theorem evalSchemeDyadic_add_left {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A₁ A₂ B : Mat4 R) (o : Fin 16) :
    evalSchemeDyadic DR S (matAdd DR.toCommRing A₁ A₂) B o =
    matAdd DR.toCommRing (evalSchemeDyadic DR S A₁ B) (evalSchemeDyadic DR S A₂ B) o := by
  unfold matAdd
  rw [brent_implies_evalSchemeDyadic_exact DR S hB,
      brent_implies_evalSchemeDyadic_exact DR S hB,
      brent_implies_evalSchemeDyadic_exact DR S hB]
  exact matmul4Std_add_left DR.toCommRing A₁ A₂ B o

theorem evalSchemeDyadic_assoc {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B C : Mat4 R) (o : Fin 16) :
    evalSchemeDyadic DR S (evalSchemeDyadic DR S A B) C o =
    evalSchemeDyadic DR S A (evalSchemeDyadic DR S B C) o := by
  have hAB : evalSchemeDyadic DR S A B = matmul4Std DR.toCommRing A B := by
    funext x; exact brent_implies_evalSchemeDyadic_exact DR S hB A B x
  have hBC : evalSchemeDyadic DR S B C = matmul4Std DR.toCommRing B C := by
    funext x; exact brent_implies_evalSchemeDyadic_exact DR S hB B C x
  rw [hAB, hBC,
      brent_implies_evalSchemeDyadic_exact DR S hB,
      brent_implies_evalSchemeDyadic_exact DR S hB]
  exact matmul4Std_assoc DR.toCommRing A B C o

/-! ## Section 4: Deterministic 4-Phase Contraction State Machine & Preservation -/

/-- Execution phases of the bilinear contraction machine. -/
inductive ExecPhase where
  | encodeA  : ExecPhase
  | encodeB  : ExecPhase
  | multiply : ExecPhase
  | decodeC  : ExecPhase
  | halted   : ExecPhase
  deriving DecidableEq, Repr

/-- Machine state tracking input matrices, encoded linear combinations `L_m, R_m`,
    rank-1 products `P_m = L_m * R_m`, output accumulator `outC`, and exact `mulCount`. -/
structure ExecState (R : Type) (r : Nat) where
  phase    : ExecPhase
  cursor   : Nat
  mulCount : Nat
  matA     : Mat4 R
  matB     : Mat4 R
  encL     : Fin r → R
  encR     : Fin r → R
  prodM    : Fin r → R
  outC     : Mat4 R

/-- Initial state before executing the bilinear contraction. -/
def initExecState {R : Type} (CR : CommRing R) (r : Nat) (A B : Mat4 R) : ExecState R r where
  phase := .encodeA
  cursor := 0
  mulCount := 0
  matA := A
  matB := B
  encL := fun _ => CR.zero
  encR := fun _ => CR.zero
  prodM := fun _ => CR.zero
  outC := matZero CR

/-- Functional point update on `Fin n → R`. -/
def updateFin {R : Type} {n : Nat} (f : Fin n → R) (idx : Fin n) (val : R) : Fin n → R :=
  fun i => if i = idx then val else f i

/-- Single deterministic state transition of the bilinear contraction machine. -/
def stepExec {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (st : ExecState R r) : ExecState R r :=
  match st.phase with
  | .encodeA =>
    if h : st.cursor < r then
      let m : Fin r := ⟨st.cursor, h⟩
      let encL' := updateFin st.encL m (evalLin16 CR (S.U m) st.matA)
      if st.cursor + 1 = r then
        { st with phase := .encodeB, cursor := 0, encL := encL' }
      else
        { st with cursor := st.cursor + 1, encL := encL' }
    else
      { st with phase := .encodeB, cursor := 0 }
  | .encodeB =>
    if h : st.cursor < r then
      let m : Fin r := ⟨st.cursor, h⟩
      let encR' := updateFin st.encR m (evalLin16 CR (S.V m) st.matB)
      if st.cursor + 1 = r then
        { st with phase := .multiply, cursor := 0, encR := encR' }
      else
        { st with cursor := st.cursor + 1, encR := encR' }
    else
      { st with phase := .multiply, cursor := 0 }
  | .multiply =>
    if h : st.cursor < r then
      let m : Fin r := ⟨st.cursor, h⟩
      let prodM' := updateFin st.prodM m (CR.mul (st.encL m) (st.encR m))
      if st.cursor + 1 = r then
        { st with phase := .decodeC, cursor := 0, mulCount := st.mulCount + 1, prodM := prodM' }
      else
        { st with cursor := st.cursor + 1, mulCount := st.mulCount + 1, prodM := prodM' }
    else
      { st with phase := .decodeC, cursor := 0 }
  | .decodeC =>
    if h : st.cursor < 16 then
      let o : Fin 16 := ⟨st.cursor, h⟩
      let outC' := updateFin st.outC o (sumFin CR r (fun m => zsmul CR (S.W o m) (st.prodM m)))
      if st.cursor + 1 = 16 then
        { st with phase := .halted, cursor := 0, outC := outC' }
      else
        { st with cursor := st.cursor + 1, outC := outC' }
    else
      { st with phase := .halted, cursor := 0 }
  | .halted => st

/-- Multi-step execution `runExec CR S n st`. -/
def runExec {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) : Nat → ExecState R r → ExecState R r
  | 0, st => st
  | n + 1, st => runExec CR S n (stepExec CR S st)

theorem runExec_add {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (m n : Nat) (st : ExecState R r) :
    runExec CR S (m + n) st = runExec CR S n (runExec CR S m st) := by
  induction m generalizing st with
  | zero => simp [runExec]
  | succ m ih =>
    rw [Nat.succ_add]
    dsimp only [runExec]
    exact ih (stepExec CR S st)

theorem stepExec_halted_idempotent {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (st : ExecState R r) (h : st.phase = .halted) :
    stepExec CR S st = st := by
  unfold stepExec
  rw [h]

theorem stepExec_preserves_inputs {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (st : ExecState R r) :
    (stepExec CR S st).matA = st.matA ∧ (stepExec CR S st).matB = st.matB := by
  unfold stepExec
  cases st.phase <;> dsimp only
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Phase-1 (`encodeA`) prefix preservation invariant. -/
private theorem encodeA_loop {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) :
    ∀ (steps : Nat) (st : ExecState R r),
      0 < steps →
      st.phase = .encodeA →
      st.cursor + steps = r →
      st.mulCount = 0 →
      (∀ m : Fin r, m.val < st.cursor → st.encL m = evalLin16 CR (S.U m) st.matA) →
      let st' := runExec CR S steps st
      st'.phase = .encodeB ∧
      st'.cursor = 0 ∧
      st'.mulCount = 0 ∧
      st'.matA = st.matA ∧
      st'.matB = st.matB ∧
      (∀ m : Fin r, st'.encL m = evalLin16 CR (S.U m) st.matA) := by
  intro steps
  induction steps with
  | zero =>
    intro _ hpos _ _ _ _
    omega
  | succ k ih =>
    intro st _ hph hcur hmul hinv
    have hlt : st.cursor < r := by omega
    dsimp only [runExec]
    have hstep : stepExec CR S st =
        let m : Fin r := ⟨st.cursor, hlt⟩
        let encL' := updateFin st.encL m (evalLin16 CR (S.U m) st.matA)
        if st.cursor + 1 = r then
          { st with phase := .encodeB, cursor := 0, encL := encL' }
        else
          { st with cursor := st.cursor + 1, encL := encL' } := by
      unfold stepExec
      rw [hph]
      dsimp only
      exact dite_t hlt _ _
    rw [hstep]
    dsimp only
    by_cases hlast : st.cursor + 1 = r
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [ite_t hlast]
      dsimp only [runExec]
      refine ⟨rfl, rfl, hmul, rfl, rfl, ?_⟩
      intro m
      dsimp only [updateFin]
      by_cases hm : m = ⟨st.cursor, hlt⟩
      · rw [ite_t hm, hm]
      · rw [ite_f hm]
        have hmlt : m.val < st.cursor := by
          have hne : m.val ≠ st.cursor := fun heq => hm (Fin.ext heq)
          omega
        exact hinv m hmlt
    · rw [ite_f hlast]
      have hkpos : 0 < k := by omega
      exact ih
        { st with
          cursor := st.cursor + 1
          encL := updateFin st.encL ⟨st.cursor, hlt⟩ (evalLin16 CR (S.U ⟨st.cursor, hlt⟩) st.matA) }
        hkpos hph (by dsimp only; omega) hmul (by
          intro m hmlt
          dsimp only [updateFin] at hmlt ⊢
          by_cases hm : m = ⟨st.cursor, hlt⟩
          · rw [ite_t hm, hm]
          · rw [ite_f hm]
            have hmlt' : m.val < st.cursor := by
              have hne : m.val ≠ st.cursor := fun heq => hm (Fin.ext heq)
              omega
            exact hinv m hmlt')

/-- Phase-2 (`encodeB`) prefix preservation invariant. -/
private theorem encodeB_loop {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) :
    ∀ (steps : Nat) (st : ExecState R r),
      0 < steps →
      st.phase = .encodeB →
      st.cursor + steps = r →
      st.mulCount = 0 →
      (∀ m : Fin r, m.val < st.cursor → st.encR m = evalLin16 CR (S.V m) st.matB) →
      let st' := runExec CR S steps st
      st'.phase = .multiply ∧
      st'.cursor = 0 ∧
      st'.mulCount = 0 ∧
      st'.matA = st.matA ∧
      st'.matB = st.matB ∧
      st'.encL = st.encL ∧
      (∀ m : Fin r, st'.encR m = evalLin16 CR (S.V m) st.matB) := by
  intro steps
  induction steps with
  | zero =>
    intro _ hpos _ _ _ _
    omega
  | succ k ih =>
    intro st _ hph hcur hmul hinv
    have hlt : st.cursor < r := by omega
    dsimp only [runExec]
    have hstep : stepExec CR S st =
        let m : Fin r := ⟨st.cursor, hlt⟩
        let encR' := updateFin st.encR m (evalLin16 CR (S.V m) st.matB)
        if st.cursor + 1 = r then
          { st with phase := .multiply, cursor := 0, encR := encR' }
        else
          { st with cursor := st.cursor + 1, encR := encR' } := by
      unfold stepExec
      rw [hph]
      dsimp only
      exact dite_t hlt _ _
    rw [hstep]
    dsimp only
    by_cases hlast : st.cursor + 1 = r
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [ite_t hlast]
      dsimp only [runExec]
      refine ⟨rfl, rfl, hmul, rfl, rfl, rfl, ?_⟩
      intro m
      dsimp only [updateFin]
      by_cases hm : m = ⟨st.cursor, hlt⟩
      · rw [ite_t hm, hm]
      · rw [ite_f hm]
        have hmlt : m.val < st.cursor := by
          have hne : m.val ≠ st.cursor := fun heq => hm (Fin.ext heq)
          omega
        exact hinv m hmlt
    · rw [ite_f hlast]
      have hkpos : 0 < k := by omega
      exact ih
        { st with
          cursor := st.cursor + 1
          encR := updateFin st.encR ⟨st.cursor, hlt⟩ (evalLin16 CR (S.V ⟨st.cursor, hlt⟩) st.matB) }
        hkpos hph (by dsimp only; omega) hmul (by
          intro m hmlt
          dsimp only [updateFin] at hmlt ⊢
          by_cases hm : m = ⟨st.cursor, hlt⟩
          · rw [ite_t hm, hm]
          · rw [ite_f hm]
            have hmlt' : m.val < st.cursor := by
              have hne : m.val ≠ st.cursor := fun heq => hm (Fin.ext heq)
              omega
            exact hinv m hmlt')

/-- Phase-3 (`multiply`) prefix preservation and exact `mulCount` accounting invariant. -/
private theorem multiply_loop {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) :
    ∀ (steps : Nat) (st : ExecState R r),
      0 < steps →
      st.phase = .multiply →
      st.cursor + steps = r →
      st.mulCount = st.cursor →
      (∀ m : Fin r, m.val < st.cursor → st.prodM m = CR.mul (st.encL m) (st.encR m)) →
      let st' := runExec CR S steps st
      st'.phase = .decodeC ∧
      st'.cursor = 0 ∧
      st'.mulCount = r ∧
      st'.matA = st.matA ∧
      st'.matB = st.matB ∧
      (∀ m : Fin r, st'.prodM m = CR.mul (st.encL m) (st.encR m)) := by
  intro steps
  induction steps with
  | zero =>
    intro _ hpos _ _ _ _
    omega
  | succ k ih =>
    intro st _ hph hcur hmul hinv
    have hlt : st.cursor < r := by omega
    dsimp only [runExec]
    have hstep : stepExec CR S st =
        let m : Fin r := ⟨st.cursor, hlt⟩
        let prodM' := updateFin st.prodM m (CR.mul (st.encL m) (st.encR m))
        if st.cursor + 1 = r then
          { st with phase := .decodeC, cursor := 0, mulCount := st.mulCount + 1, prodM := prodM' }
        else
          { st with cursor := st.cursor + 1, mulCount := st.mulCount + 1, prodM := prodM' } := by
      unfold stepExec
      rw [hph]
      dsimp only
      exact dite_t hlt _ _
    rw [hstep]
    dsimp only
    by_cases hlast : st.cursor + 1 = r
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [ite_t hlast]
      dsimp only [runExec]
      refine ⟨rfl, rfl, by omega, rfl, rfl, ?_⟩
      intro m
      dsimp only [updateFin]
      by_cases hm : m = ⟨st.cursor, hlt⟩
      · rw [ite_t hm, hm]
      · rw [ite_f hm]
        have hmlt : m.val < st.cursor := by
          have hne : m.val ≠ st.cursor := fun heq => hm (Fin.ext heq)
          omega
        exact hinv m hmlt
    · rw [ite_f hlast]
      have hkpos : 0 < k := by omega
      exact ih
        { st with
          cursor := st.cursor + 1
          mulCount := st.mulCount + 1
          prodM := updateFin st.prodM ⟨st.cursor, hlt⟩
            (CR.mul (st.encL ⟨st.cursor, hlt⟩) (st.encR ⟨st.cursor, hlt⟩)) }
        hkpos hph (by dsimp only; omega) (by dsimp only; omega) (by
          intro m hmlt
          dsimp only [updateFin] at hmlt ⊢
          by_cases hm : m = ⟨st.cursor, hlt⟩
          · rw [ite_t hm, hm]
          · rw [ite_f hm]
            have hmlt' : m.val < st.cursor := by
              have hne : m.val ≠ st.cursor := fun heq => hm (Fin.ext heq)
              omega
            exact hinv m hmlt')

/-- Phase-4 (`decodeC`) prefix preservation and halting invariant. -/
private theorem decodeC_loop {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) :
    ∀ (steps : Nat) (st : ExecState R r),
      0 < steps →
      st.phase = .decodeC →
      st.cursor + steps = 16 →
      (∀ o : Fin 16, o.val < st.cursor →
        st.outC o = sumFin CR r (fun m => zsmul CR (S.W o m) (st.prodM m))) →
      let st' := runExec CR S steps st
      st'.phase = .halted ∧
      st'.cursor = 0 ∧
      st'.mulCount = st.mulCount ∧
      (∀ o : Fin 16, st'.outC o = sumFin CR r (fun m => zsmul CR (S.W o m) (st.prodM m))) := by
  intro steps
  induction steps with
  | zero =>
    intro _ hpos _ _ _
    omega
  | succ k ih =>
    intro st _ hph hcur hinv
    have hlt : st.cursor < 16 := by omega
    dsimp only [runExec]
    have hstep : stepExec CR S st =
        let o : Fin 16 := ⟨st.cursor, hlt⟩
        let outC' := updateFin st.outC o (sumFin CR r (fun m => zsmul CR (S.W o m) (st.prodM m)))
        if st.cursor + 1 = 16 then
          { st with phase := .halted, cursor := 0, outC := outC' }
        else
          { st with cursor := st.cursor + 1, outC := outC' } := by
      unfold stepExec
      rw [hph]
      dsimp only
      exact dite_t hlt _ _
    rw [hstep]
    dsimp only
    by_cases hlast : st.cursor + 1 = 16
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [ite_t hlast]
      dsimp only [runExec]
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro o
      dsimp only [updateFin]
      by_cases ho : o = ⟨st.cursor, hlt⟩
      · rw [ite_t ho, ho]
      · rw [ite_f ho]
        have holt : o.val < st.cursor := by
          have hne : o.val ≠ st.cursor := fun heq => ho (Fin.ext heq)
          omega
        exact hinv o holt
    · rw [ite_f hlast]
      have hkpos : 0 < k := by omega
      exact ih
        { st with
          cursor := st.cursor + 1
          outC := updateFin st.outC ⟨st.cursor, hlt⟩
            (sumFin CR r (fun m => zsmul CR (S.W ⟨st.cursor, hlt⟩ m) (st.prodM m))) }
        hkpos hph (by dsimp only; omega) (by
          intro o holt
          dsimp only [updateFin] at holt ⊢
          by_cases ho : o = ⟨st.cursor, hlt⟩
          · rw [ite_t ho, ho]
          · rw [ite_f ho]
            have holt' : o.val < st.cursor := by
              have hne : o.val ≠ st.cursor := fun heq => ho (Fin.ext heq)
              omega
            exact hinv o holt')

/-- End-to-End Contraction Machine Soundness & Exact Multiplication Count Theorem:
    Running `3 * r + 16` steps from `initExecState CR r A B` halts with `mulCount = r`
    and `outC = evalScheme CR S A B` (and therefore `2^scalePow • (A * B)` when
    `SatisfiesBrent S`). -/
theorem runExec_end_to_end_sound {R : Type} (CR : CommRing R) {r : Nat} (hr : 0 < r)
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) :
    let stFinal := runExec CR S (r + r + r + 16) (initExecState CR r A B)
    stFinal.phase = .halted ∧
    stFinal.mulCount = r ∧
    (∀ o : Fin 16, stFinal.outC o = zsmul CR ((2 : Int) ^ S.scalePow) (matmul4Std CR A B o)) := by
  let st1 := runExec CR S r (initExecState CR r A B)
  have h1 : st1.phase = .encodeB ∧ st1.cursor = 0 ∧ st1.mulCount = 0 ∧
      st1.matA = (initExecState CR r A B).matA ∧ st1.matB = (initExecState CR r A B).matB ∧
      (∀ m : Fin r, st1.encL m = evalLin16 CR (S.U m) (initExecState CR r A B).matA) :=
    encodeA_loop CR S r (initExecState CR r A B) hr rfl (by simp [initExecState]) rfl
      (fun _ h => by simp [initExecState] at h)
  rcases h1 with ⟨h1ph, h1cur, h1mul, _, h1B, h1L⟩
  let st2 := runExec CR S r st1
  have h2 : st2.phase = .multiply ∧ st2.cursor = 0 ∧ st2.mulCount = 0 ∧
      st2.matA = st1.matA ∧ st2.matB = st1.matB ∧ st2.encL = st1.encL ∧
      (∀ m : Fin r, st2.encR m = evalLin16 CR (S.V m) st1.matB) :=
    encodeB_loop CR S r st1 hr h1ph (by omega) h1mul (fun _ h => by omega)
  rcases h2 with ⟨h2ph, h2cur, h2mul, _, _, h2L, h2R⟩
  let st3 := runExec CR S r st2
  have h3 : st3.phase = .decodeC ∧ st3.cursor = 0 ∧ st3.mulCount = r ∧
      st3.matA = st2.matA ∧ st3.matB = st2.matB ∧
      (∀ m : Fin r, st3.prodM m = CR.mul (st2.encL m) (st2.encR m)) :=
    multiply_loop CR S r st2 hr h2ph (by omega) (by omega) (fun _ h => by omega)
  rcases h3 with ⟨h3ph, h3cur, h3mul, _, _, h3P⟩
  let st4 := runExec CR S 16 st3
  have h4 : st4.phase = .halted ∧ st4.cursor = 0 ∧ st4.mulCount = st3.mulCount ∧
      (∀ o : Fin 16, st4.outC o = sumFin CR r (fun m => zsmul CR (S.W o m) (st3.prodM m))) :=
    decodeC_loop CR S 16 st3 (by decide) h3ph (by omega) (fun _ h => by omega)
  rcases h4 with ⟨h4ph, _, h4mul, h4out⟩
  have htot :
      runExec CR S (r + r + r + 16) (initExecState CR r A B) = st4 := by
    change runExec CR S (r + r + r + 16) (initExecState CR r A B) = runExec CR S 16 st3
    rw [runExec_add, runExec_add, runExec_add]
  rw [htot]
  refine ⟨h4ph, by omega, ?_⟩
  intro o
  rw [h4out o]
  have heq :
      sumFin CR r (fun m => zsmul CR (S.W o m) (st3.prodM m)) = evalScheme CR S A B o := by
    unfold evalScheme
    apply sumFin_congr CR; intro m
    rw [h3P m, h2L, h1L m, h2R m, h1B]
    rfl
  rw [heq]
  exact brent_implies_evalScheme_exact CR S hB A B o

/-- Exact multiplication-count reduction: 48 < 64 (25% fewer scalar/block multiplications). -/
theorem rank48_lt_schoolbook64 : 48 < 64 := by decide

/-- Recursive asymptotic advantage: `48^k < 64^k` for every recursion depth `k ≥ 1`. -/
theorem rank48_pow_lt_64_pow (k : Nat) (hk : 1 ≤ k) : 48 ^ k < 64 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; decide
    · have hprev := ih (by omega)
      calc 48 ^ (k + 1) = 48 ^ k * 48 := Nat.pow_succ 48 k
        _ < 64 ^ k * 48 := Nat.mul_lt_mul_of_pos_right hprev (by decide)
        _ < 64 ^ k * 64 := Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
        _ = 64 ^ (k + 1) := (Nat.pow_succ 64 k).symm

/-! ## Section 5: Balanced-Radix Kronecker Polynomial Uniqueness -/

/-- Horner evaluation `f(0) + B * (f(1) + B * (...))`. -/
def polyEval (B : Int) : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + B * polyEval B n (fun i => f i.succ)

/-- If a balanced base-`B` polynomial vanishes and every coefficient satisfies `2 * |f i| < B`,
    then every coefficient is identically `0`. -/
theorem polyEval_zero_imp_all_zero (B : Int) (hB : 0 < B) :
    ∀ (n : Nat) (f : Fin n → Int),
      polyEval B n f = 0 →
      (∀ i : Fin n, -(B / 2) < f i ∧ f i < B / 2) →
      ∀ i : Fin n, f i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ i; exact Fin.elim0 i
  | succ n ih =>
    intro f hzero hbound
    simp only [polyEval] at hzero
    have h0b := hbound ⟨0, Nat.zero_lt_succ n⟩
    have hf0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
      let c0 := f ⟨0, Nat.zero_lt_succ n⟩
      let q := polyEval B n (fun i => f i.succ)
      have hc0 : c0 = -(B * q) := by dsimp only [c0, q]; omega
      by_cases hq0 : q = 0
      · rw [hq0] at hc0; omega
      · exfalso
        have hqabs : 1 ≤ q ∨ q ≤ -1 := by omega
        rcases hqabs with hqp | hqn
        · have hmul : B ≤ B * q := by
            have := Int.mul_le_mul_of_nonneg_left hqp (by omega : (0 : Int) ≤ B)
            omega
          omega
        · have hmul : B * q ≤ -B := by
            have := Int.mul_le_mul_of_nonneg_left hqn (by omega : (0 : Int) ≤ B)
            omega
          omega
    have htail_mul : B * polyEval B n (fun i => f i.succ) = 0 := by omega
    have htail : polyEval B n (fun i => f i.succ) = 0 := by
      rcases Int.mul_eq_zero.mp htail_mul with hBz | htz
      · omega
      · exact htz
    have htail_zero := ih (fun i => f i.succ) htail (fun i => hbound i.succ)
    intro i
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact hf0
      | succ v' => exact htail_zero ⟨v', Nat.lt_of_succ_lt_succ hv⟩

/-- Direct power-sum evaluation `∑_{i : Fin n} f(i) * B^i`. -/
def powSum (B : Int) (n : Nat) (f : Fin n → Int) : Int :=
  sumFinInt n (fun i => f i * B ^ i.val)

theorem polyEval_eq_powSum (B : Int) :
    ∀ (n : Nat) (f : Fin n → Int), polyEval B n f = powSum B n f := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro f
    simp only [polyEval, powSum]
    rw [ih (fun i => f i.succ)]
    unfold powSum
    rw [sumFinInt_mul_left]
    have hshift : ∀ (m : Nat) (g : Fin (m + 1) → Int),
        g ⟨0, Nat.zero_lt_succ m⟩ + sumFinInt m (fun i => g i.succ) = sumFinInt (m + 1) g := by
      intro m
      induction m with
      | zero => intro g; simp [sumFinInt]
      | succ m ihm =>
        intro g
        have h1 : sumFinInt (m + 1) (fun i => g i.succ) =
            sumFinInt m (fun i => g i.castSucc.succ) + g (Fin.last m).succ := rfl
        have h2 : sumFinInt (m + 1 + 1) g =
            sumFinInt (m + 1) (fun i => g i.castSucc) + g (Fin.last (m + 1)) := rfl
        rw [h1, h2, ← Int.add_assoc]
        have hl : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
        rw [hl]
        congr 1
        have hcongr : sumFinInt m (fun i => g i.castSucc.succ) =
            sumFinInt m (fun i => g i.succ.castSucc) := by
          apply sumFinInt_congr; intro i; rfl
        rw [hcongr]
        exact ihm (fun i => g i.castSucc)
    have hbase := hshift n (fun i => f i * B ^ i.val)
    simp only [Int.pow_zero, Int.mul_one] at hbase
    rw [← hbase]
    congr 1
    apply sumFinInt_congr; intro i
    simp only [Fin.val_succ, Int.pow_succ]
    rw [Int.mul_comm B (f i.succ * B ^ i.val), Int.mul_assoc]

theorem powSum_zero_imp_all_zero (B : Int) (hB : 0 < B) (n : Nat) (f : Fin n → Int)
    (hzero : powSum B n f = 0)
    (hbound : ∀ i : Fin n, -(B / 2) < f i ∧ f i < B / 2) :
    ∀ i : Fin n, f i = 0 := by
  rw [← polyEval_eq_powSum] at hzero
  exact polyEval_zero_imp_all_zero B hB n f hzero hbound

/-! ## Section 6: Concrete WR1 `<4x4x4 : 48>` Bilinear Tables & Kernel Proof -/

def wr1TableU : Array (Array Int) := #[
  #[p2, p2, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, p2, p2, m2, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, m2, p2, z0, z0, z0, z0],
  #[p2, p2, p2, z0, z0, z0, z0, z0, m2, m1, m1, z0, p2, p1, p1, z0],
  #[z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0],
  #[z0, p2, p2, m2, z0, m2, m2, p2, z0, z0, z0, z0, z0, p2, p2, m2],
  #[p2, z0, m2, p2, p2, z0, m2, p2, m2, z0, p2, m2, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0],
  #[p1, z0, z0, p1, p1, z0, m2, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0],
  #[z0, p2, p2, m2, z0, p2, p2, m2, z0, m2, m2, p2, z0, z0, z0, z0],
  #[p1, z0, z0, p1, m1, z0, z0, m1, z0, z0, z0, z0, p2, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0],
  #[p2, p2, p2, z0, z0, z0, z0, z0, m2, m2, m2, z0, p2, p2, p2, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, p2, p1, m1, p2, z0, m1, m1, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2],
  #[z0, z0, z0, z0, p2, p2, p2, z0, m2, m1, m1, z0, m2, m1, m1, z0],
  #[p2, p2, p2, z0, m2, m2, m2, z0, z0, z0, z0, z0, p2, p2, p2, z0],
  #[p1, p2, p2, m1, m1, m2, m2, p1, z0, z0, z0, z0, p2, p2, p2, z0],
  #[p2, p2, p2, z0, p2, p2, p2, z0, m2, m2, m2, z0, z0, z0, z0, z0],
  #[z0, p2, p2, m2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[p1, z0, z0, p1, p1, z0, z0, p1, m2, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, p2, z0],
  #[z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[p1, z0, z0, p1, p1, z0, m2, p1, m2, z0, p2, m2, z0, z0, p2, z0],
  #[z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0, z0],
  #[p1, p2, z0, p1, p1, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, p2, z0, m2, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  #[p2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, p2, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  #[p1, p2, p2, m1, p1, p2, p2, m1, m2, m2, m2, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, p2, z0, m2, p2, m2, z0, p2, m2, m2, z0, p2, m2],
  #[z0, p2, p2, m2, z0, z0, z0, z0, z0, m1, m1, z0, z0, p1, p1, z0],
  #[p1, p2, z0, p1, p1, z0, z0, p1, m2, m2, z0, m2, z0, p2, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0],
  #[z0, p2, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0],
  #[z0, p2, z0, z0, z0, z0, p2, z0, z0, m1, m1, z0, z0, p1, m1, z0],
  #[p2, p2, z0, p2, p2, p2, z0, p2, m2, m2, z0, m2, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, p2, p2, m2, z0, m1, m1, z0, z0, m1, m1, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0],
  #[z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, p2, p2, z0, p2, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, z0, z0, m1, p1, z0],
  #[p2, p2, z0, p2, z0, z0, z0, z0, m2, m2, z0, m2, p2, p2, z0, p2],
  #[z0, p2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, p2, z0, z0],
  #[z0, z0, z0, z0, p2, p2, p2, z0, m2, m2, m2, z0, m2, m2, m2, z0],
  #[p2, p2, z0, p2, p2, z0, m2, p2, m2, m1, p1, m2, z0, p1, p1, z0],
]

def wr1TableV : Array (Array Int) := #[
  #[p2, p2, z0, m2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, p2, p2, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, m2, m2, z0, z0, z0, z0],
  #[p1, z0, p1, z0, z0, z0, z0, z0, m2, z0, z0, z0, m1, z0, m1, z0],
  #[z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0],
  #[p2, p2, p2, z0, z0, z0, z0, z0, m2, m2, m2, z0, m2, m2, m2, z0],
  #[z0, z0, z0, z0, p2, z0, m2, m2, m2, z0, p2, p2, m2, z0, p2, p2],
  #[z0, p2, p2, p2, z0, m1, m2, m1, z0, p1, p2, p1, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, p2, p2, p2, z0, m2, m2, m2, z0, m2, m2, m2, z0],
  #[p1, z0, m1, m2, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, p1, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, p1, p2, p1, m2, m1, z0, p1, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2],
  #[p1, z0, p1, z0, z0, z0, m2, z0, z0, z0, z0, z0, m1, z0, m1, z0],
  #[z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[p1, p2, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, m1, z0],
  #[p2, p2, p2, z0, m2, m2, m2, z0, p2, p2, p2, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, p2, p2, z0, m2, z0, z0, z0, z0],
  #[p1, z0, m1, m2, m2, z0, p2, p2, p2, z0, m2, m2, p1, z0, m1, z0],
  #[z0, p2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0],
  #[z0, p2, p2, p2, z0, m2, m2, m2, z0, p2, p2, p2, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, p1, p2, p1, z0, m1, m2, m1, z0, z0, m2, z0],
  #[p2, p2, z0, m2, m2, m2, z0, p2, p2, p2, z0, m2, z0, z0, z0, z0],
  #[z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, m2, z0],
  #[p2, p2, z0, m2, m2, m1, z0, p1, p2, p1, z0, m1, z0, z0, z0, z0],
  #[z0, p2, p2, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[p2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0, z0],
  #[z0, p2, p2, p2, z0, m2, m2, m2, z0, z0, z0, z0, z0, m2, m2, m2],
  #[p1, p2, p1, z0, m2, m2, m2, z0, p2, p2, p2, z0, p1, z0, p1, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0],
  #[p1, p2, p1, z0, z0, z0, z0, z0, m2, m2, z0, p2, m1, m2, m1, z0],
  #[z0, z0, z0, z0, p2, p1, z0, m1, m2, m1, z0, p1, m2, z0, z0, z0],
  #[p2, z0, m2, m2, m2, z0, p2, p2, p2, z0, m2, m2, z0, z0, z0, z0],
  #[z0, p2, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0],
  #[z0, p2, z0, z0, z0, m1, z0, m1, z0, m1, z0, p1, z0, m2, z0, z0],
  #[p2, p2, p2, z0, m2, m2, m2, z0, z0, z0, z0, z0, m2, m2, m2, z0],
  #[p1, p2, p1, z0, z0, m2, m2, m2, z0, z0, z0, z0, m1, m2, m1, z0],
  #[z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[p2, p2, z0, m2, z0, z0, z0, z0, m2, m2, z0, p2, m2, m2, z0, p2],
  #[z0, z0, z0, z0, p2, z0, m2, m2, z0, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, p1, z0, p1, z0, m1, z0, p1, z0, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0],
  #[z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0, z0],
  #[z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  #[p2, p2, p2, z0, z0, m1, m2, m1, m2, m1, z0, p1, m2, m2, m2, z0],
]

def wr1TableW : Array (Array Int) := #[
  #[p1, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, m1, z0, m1, z0, z0, z0, m1, p1, p1, z0, p1, z0, z0, z0, p1, z0, m2, z0, p1, z0, m1, z0, z0, z0, p1, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0],
  #[z0, z0, z0, p1, z0, z0, z0, z0, p1, z0, z0, z0, m1, p1, z0, z0, z0, p1, m1, m1, p1, z0, m1, p1, z0, m1, z0, p1, z0, z0, z0, p1, z0, p1, z0, z0, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0],
  #[z0, z0, p1, z0, z0, z0, p1, z0, z0, z0, z0, p1, p1, m1, p1, z0, z0, m1, p1, p1, z0, m1, p1, m1, z0, z0, z0, z0, m1, m1, z0, m1, z0, z0, z0, m1, z0, p1, z0, z0, p1, z0, z0, m1, z0, z0, z0, m1],
  #[z0, z0, z0, m1, z0, z0, z0, z0, p1, z0, z0, m1, m1, z0, z0, z0, z0, z0, z0, z0, z0, p1, m1, p1, z0, p1, z0, m1, z0, p1, z0, z0, z0, p1, z0, p1, z0, m1, z0, z0, m1, p1, z0, p1, z0, z0, z0, z0],
  #[m1, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, p1, z0, z0, p1, z0, z0, p1, m1, p1, z0, p1, z0, z0, z0, p1, m1, z0, z0, z0, z0, m1, z0, z0, z0, p1, m1, p1, m1, z0, p1, z0, p1, p1, z0, z0, m1, p1],
  #[z0, p1, z0, z0, z0, z0, z0, z0, p1, m1, z0, z0, z0, z0, z0, z0, p1, m1, p1, m1, z0, z0, z0, p1, z0, m1, z0, p1, z0, z0, z0, p1, z0, z0, z0, z0, p1, m1, z0, p1, z0, z0, z0, m1, z0, z0, p1, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, m1, z0, z0, z0, z0, m2, p1, m1, p1, z0, m1, z0, m1, z0, z0, p1, z0, p1, z0, z0, m1, z0, z0, z0, m1, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, m1, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, z0, p1, z0, z0, z0, z0, p1, z0, z0, z0, z0, p1, z0, p1, z0, p1, m1, m1, z0, z0, m1, z0, z0, z0, z0, p1, m1, p1, z0, m1, p1, z0, z0, p1, z0, z0, z0, z0],
  #[z0, z0, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, m1, p1, z0, m1, z0, z0, p1, z0, p1, z0, z0, z0, p1, z0, m1, z0, z0, z0, m1, z0, z0, p1, p1, z0, z0, z0, z0, z0, z0, p1, p1, z0, m1, m1, z0],
  #[z0, p1, z0, p1, m1, z0, z0, z0, p1, m1, m1, z0, m1, p1, z0, z0, p1, z0, z0, m1, p1, z0, z0, p1, m1, m1, z0, p1, z0, z0, z0, z0, z0, p1, m1, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, p1, p1, z0],
  #[z0, z0, p1, m1, p1, z0, z0, z0, m1, z0, z0, z0, p1, m1, p1, z0, m1, z0, z0, p1, z0, m1, z0, m1, p1, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, m1, z0],
  #[z0, z0, z0, z0, m1, z0, z0, p1, p1, p1, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, p1, m1, p1, z0, m1, z0, z0, z0, z0, z0, z0, p1, p1, z0, z0, z0, z0, z0, z0, z0, p2, z0, m1, z0, z0],
  #[m1, z0, z0, p1, z0, z0, z0, z0, z0, p1, z0, p1, z0, p1, p1, z0, m1, p1, m1, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, p1, z0, p1, p1, p1, z0, m1, z0],
  #[z0, p1, z0, m1, z0, m1, z0, z0, z0, m1, z0, z0, p1, m1, z0, z0, p1, m1, p2, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, m2, z0, z0, p1, z0],
  #[z0, z0, m1, p1, z0, z0, z0, z0, m1, z0, z0, m1, m1, p1, m1, z0, m1, p1, m1, z0, z0, z0, z0, z0, m1, z0, z0, z0, p1, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, p1, z0, z0, m1, z0],
  #[z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, p1, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0],
]

/-- Safe 2D array lookup with default `0`. -/
def matAt (M : Array (Array Int)) (r c : Nat) : Int :=
  (M.getD r #[]).getD c 0

/-- Concrete AxionProofs WR1 `<4x4x4 : 48>` bilinear scheme (`scalePow = 2`, factor `4`). -/
def wr1Scheme : BilinearScheme 48 where
  U m p := matAt wr1TableU m.val p.val
  V m q := matAt wr1TableV m.val q.val
  W o m := matAt wr1TableW o.val m.val
  scalePow := 2

/-- Evaluates the 48-multiplication WR1 scheme over ANY commutative ring (returns `4 • (A * B)`). -/
def evalWR1_48 {R : Type} (CR : CommRing R) (A B : Mat4 R) : Mat4 R :=
  evalScheme CR wr1Scheme A B

/-- Evaluates the exact unscaled 48-multiplication WR1 scheme over ANY dyadic ring. -/
def evalWR1_48_Dyadic {R : Type} (DR : DyadicRing R) (A B : Mat4 R) : Mat4 R :=
  evalSchemeDyadic DR wr1Scheme A B

set_option maxRecDepth 8192

-- Kronecker polynomial packing base `B = 1024` (`B/2 = 512 > 388 = 48*8 + 4`).
private def KBASE : Int := 1024
private def KBASE16 : Int := KBASE ^ 16

private def horner16 (B : Int) (f : Fin 16 → Int) : Int :=
  polyEval B 16 f

private def wr1PackU (m : Fin 48) : Int :=
  horner16 KBASE16 (fun p => wr1Scheme.U m p)

private def wr1PackV (m : Fin 48) : Int :=
  horner16 KBASE (fun q => wr1Scheme.V m q)

private def wr1LhsPoly (o : Fin 16) : Int :=
  sumFinInt 48 (fun m => wr1Scheme.W o m * (wr1PackU m * wr1PackV m))

private def wr1RhsPoly (o : Fin 16) : Int :=
  sumFinInt 16 (fun p =>
    (sumFinInt 16 (fun q => (4 * kronMat4 o p q) * KBASE ^ q.val)) * KBASE16 ^ p.val)

-- 16 exact kernel-checked polynomial identities (covering all 16 * 256 = 4096 Brent equations).
private theorem wr1_poly_eq_0  : wr1LhsPoly 0  = wr1RhsPoly 0  := by decide
private theorem wr1_poly_eq_1  : wr1LhsPoly 1  = wr1RhsPoly 1  := by decide
private theorem wr1_poly_eq_2  : wr1LhsPoly 2  = wr1RhsPoly 2  := by decide
private theorem wr1_poly_eq_3  : wr1LhsPoly 3  = wr1RhsPoly 3  := by decide
private theorem wr1_poly_eq_4  : wr1LhsPoly 4  = wr1RhsPoly 4  := by decide
private theorem wr1_poly_eq_5  : wr1LhsPoly 5  = wr1RhsPoly 5  := by decide
private theorem wr1_poly_eq_6  : wr1LhsPoly 6  = wr1RhsPoly 6  := by decide
private theorem wr1_poly_eq_7  : wr1LhsPoly 7  = wr1RhsPoly 7  := by decide
private theorem wr1_poly_eq_8  : wr1LhsPoly 8  = wr1RhsPoly 8  := by decide
private theorem wr1_poly_eq_9  : wr1LhsPoly 9  = wr1RhsPoly 9  := by decide
private theorem wr1_poly_eq_10 : wr1LhsPoly 10 = wr1RhsPoly 10 := by decide
private theorem wr1_poly_eq_11 : wr1LhsPoly 11 = wr1RhsPoly 11 := by decide
private theorem wr1_poly_eq_12 : wr1LhsPoly 12 = wr1RhsPoly 12 := by decide
private theorem wr1_poly_eq_13 : wr1LhsPoly 13 = wr1RhsPoly 13 := by decide
private theorem wr1_poly_eq_14 : wr1LhsPoly 14 = wr1RhsPoly 14 := by decide
private theorem wr1_poly_eq_15 : wr1LhsPoly 15 = wr1RhsPoly 15 := by decide

private theorem wr1_poly_eq_all (o : Fin 16) : wr1LhsPoly o = wr1RhsPoly o := by
  match o with
  | ⟨0, _⟩  => exact wr1_poly_eq_0
  | ⟨1, _⟩  => exact wr1_poly_eq_1
  | ⟨2, _⟩  => exact wr1_poly_eq_2
  | ⟨3, _⟩  => exact wr1_poly_eq_3
  | ⟨4, _⟩  => exact wr1_poly_eq_4
  | ⟨5, _⟩  => exact wr1_poly_eq_5
  | ⟨6, _⟩  => exact wr1_poly_eq_6
  | ⟨7, _⟩  => exact wr1_poly_eq_7
  | ⟨8, _⟩  => exact wr1_poly_eq_8
  | ⟨9, _⟩  => exact wr1_poly_eq_9
  | ⟨10, _⟩ => exact wr1_poly_eq_10
  | ⟨11, _⟩ => exact wr1_poly_eq_11
  | ⟨12, _⟩ => exact wr1_poly_eq_12
  | ⟨13, _⟩ => exact wr1_poly_eq_13
  | ⟨14, _⟩ => exact wr1_poly_eq_14
  | ⟨15, _⟩ => exact wr1_poly_eq_15
  | ⟨_ + 16, h⟩ => omega

-- Uniform entry bounds `|entry| ≤ 2` across all three factor tables.
private theorem wr1U_bound : ∀ m : Fin 48, ∀ p : Fin 16,
    -2 ≤ wr1Scheme.U m p ∧ wr1Scheme.U m p ≤ 2 := by decide
private theorem wr1V_bound : ∀ m : Fin 48, ∀ q : Fin 16,
    -2 ≤ wr1Scheme.V m q ∧ wr1Scheme.V m q ≤ 2 := by decide
private theorem wr1W_bound : ∀ o : Fin 16, ∀ m : Fin 48,
    -2 ≤ wr1Scheme.W o m ∧ wr1Scheme.W o m ≤ 2 := by decide

private theorem mul_bound_2 {a b : Int} (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) :
    -4 ≤ a * b ∧ a * b ≤ 4 := by
  have ha' : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem mul_bound_2_4 {a b : Int} (ha : -2 ≤ a ∧ a ≤ 2) (hb : -4 ≤ b ∧ b ≤ 4) :
    -8 ≤ a * b ∧ a * b ≤ 8 := by
  have ha' : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem sumFinInt_bound (n : Nat) (M : Int) (f : Fin n → Int)
    (hf : ∀ i : Fin n, -M ≤ f i ∧ f i ≤ M) :
    -(n : Int) * M ≤ sumFinInt n f ∧ sumFinInt n f ≤ (n : Int) * M := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n)
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast]
    have hmul : ((n : Int) + 1) * M = (n : Int) * M + M := by rw [Int.add_mul, Int.one_mul]
    have hneg : -((n : Int) + 1) * M = -(n : Int) * M - M := by
      have : -((n : Int) + 1) = -(n : Int) + (-1) := by omega
      rw [this, Int.add_mul]
      omega
    omega

private theorem wr1_diff_bound (o p q : Fin 16) :
    -(KBASE / 2) < brentTensor wr1Scheme o p q - 4 * kronMat4 o p q ∧
    brentTensor wr1Scheme o p q - 4 * kronMat4 o p q < KBASE / 2 := by
  have hb : -(48 : Int) * 8 ≤ brentTensor wr1Scheme o p q ∧
            brentTensor wr1Scheme o p q ≤ (48 : Int) * 8 := by
    apply sumFinInt_bound 48 8
    intro m
    exact mul_bound_2_4 (wr1W_bound o m) (mul_bound_2 (wr1U_bound m p) (wr1V_bound m q))
  have hk : 0 ≤ kronMat4 o p q ∧ kronMat4 o p q ≤ 1 := by
    unfold kronMat4; split <;> omega
  have hbase : KBASE / 2 = 512 := rfl
  omega

private theorem kbase_pow_pos (n : Nat) : (0 : Int) < KBASE ^ n := by
  induction n with
  | zero => simp [KBASE]
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by decide : (0 : Int) < KBASE)

private theorem kbase_sub_one_dvd (n : Nat) : (KBASE - 1) ∣ (KBASE ^ n - 1) := by
  induction n with
  | zero => simp [KBASE]
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨t * KBASE + 1, ?_⟩
    rw [Int.pow_succ]
    have h1 : (KBASE - 1) * (t * KBASE + 1) = ((KBASE - 1) * t) * KBASE + (KBASE - 1) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
    rw [h1, ← ht, Int.sub_mul, Int.one_mul]
    omega

private theorem wr1_inner_poly_bound (o p : Fin 16) :
    -(KBASE16 / 2) <
      powSum KBASE 16 (fun q => brentTensor wr1Scheme o p q - 4 * kronMat4 o p q) ∧
    powSum KBASE 16 (fun q => brentTensor wr1Scheme o p q - 4 * kronMat4 o p q) <
      KBASE16 / 2 := by
  unfold powSum
  have hgeom : ∀ (n : Nat) (g : Fin n → Int),
      (∀ i : Fin n, -511 ≤ g i ∧ g i ≤ 511) →
      -(511 * (KBASE ^ n - 1) / (KBASE - 1)) ≤ sumFinInt n (fun i => g i * KBASE ^ i.val) ∧
      sumFinInt n (fun i => g i * KBASE ^ i.val) ≤ 511 * (KBASE ^ n - 1) / (KBASE - 1) := by
    intro n
    induction n with
    | zero =>
      intro g _; simp [sumFinInt, KBASE]
    | succ n ih =>
      intro g hg
      simp only [sumFinInt, Fin.val_castSucc, Fin.val_last]
      have h1 := ih (fun i => g i.castSucc) (fun i => hg i.castSucc)
      have h2 := hg (Fin.last n)
      have hpow_pos := kbase_pow_pos n
      have hdvd_n := kbase_sub_one_dvd n
      have hdvd_n1 := kbase_sub_one_dvd (n + 1)
      have hdiv_step :
          (KBASE ^ (n + 1) - 1) / (KBASE - 1) = (KBASE ^ n - 1) / (KBASE - 1) + KBASE ^ n := by
        rcases hdvd_n with ⟨t, ht⟩
        have hnext : KBASE ^ (n + 1) - 1 = (KBASE - 1) * (t + KBASE ^ n) := by
          rw [Int.pow_succ, Int.mul_add, ← ht, Int.sub_mul, Int.one_mul, Int.mul_comm (KBASE ^ n) KBASE]
          omega
        have hnz : KBASE - 1 ≠ 0 := by decide
        rw [ht, hnext, Int.mul_ediv_cancel_left _ hnz, Int.mul_ediv_cancel_left _ hnz]
      have hdiv511 : ∀ x : Int, (KBASE - 1) ∣ x →
          511 * x / (KBASE - 1) = 511 * (x / (KBASE - 1)) := by
        intro x ⟨t, ht⟩
        have hnz : KBASE - 1 ≠ 0 := by decide
        rw [ht, ← Int.mul_assoc, Int.mul_comm 511 (KBASE - 1), Int.mul_assoc,
            Int.mul_ediv_cancel_left _ hnz, Int.mul_ediv_cancel_left _ hnz]
      rw [hdiv511 _ hdvd_n] at h1
      rw [hdiv511 _ hdvd_n1, hdiv_step, Int.mul_add]
      have hterm_lo : -511 * KBASE ^ n ≤ g (Fin.last n) * KBASE ^ n :=
        Int.mul_le_mul_of_nonneg_right h2.1 (by omega)
      have hterm_hi : g (Fin.last n) * KBASE ^ n ≤ 511 * KBASE ^ n :=
        Int.mul_le_mul_of_nonneg_right h2.2 (by omega)
      omega
  have h511 : ∀ q : Fin 16,
      -511 ≤ brentTensor wr1Scheme o p q - 4 * kronMat4 o p q ∧
      brentTensor wr1Scheme o p q - 4 * kronMat4 o p q ≤ 511 := by
    intro q
    have hdb := wr1_diff_bound o p q
    have hbase : KBASE / 2 = 512 := rfl
    omega
  have hres := hgeom 16 (fun q => brentTensor wr1Scheme o p q - 4 * kronMat4 o p q) h511
  have hstrict : 511 * (KBASE ^ 16 - 1) / (KBASE - 1) < KBASE16 / 2 := by decide
  dsimp only
  omega

/-- Rewrites `wr1LhsPoly o` into the nested power-sum form matching `wr1RhsPoly o`. -/
private theorem wr1LhsPoly_eq_nested_powSum (o : Fin 16) :
    wr1LhsPoly o =
    powSum KBASE16 16 (fun p =>
      powSum KBASE 16 (fun q => brentTensor wr1Scheme o p q)) := by
  unfold wr1LhsPoly wr1PackU wr1PackV horner16
  have hstep1 :
      sumFinInt 48 (fun m =>
        wr1Scheme.W o m *
          (polyEval KBASE16 16 (fun p => wr1Scheme.U m p) *
           polyEval KBASE 16 (fun q => wr1Scheme.V m q))) =
      sumFinInt 48 (fun m =>
        sumFinInt 16 (fun p =>
          sumFinInt 16 (fun q =>
            (wr1Scheme.W o m * (wr1Scheme.U m p * wr1Scheme.V m q)) *
              KBASE ^ q.val * KBASE16 ^ p.val))) := by
    apply sumFinInt_congr; intro m
    rw [polyEval_eq_powSum, polyEval_eq_powSum]
    unfold powSum
    rw [sumFinInt_mul_right, sumFinInt_mul_left]
    apply sumFinInt_congr; intro p
    rw [sumFinInt_mul_left, sumFinInt_mul_left]
    apply sumFinInt_congr; intro q
    calc wr1Scheme.W o m * (wr1Scheme.U m p * KBASE16 ^ p.val * (wr1Scheme.V m q * KBASE ^ q.val))
        = wr1Scheme.W o m * (wr1Scheme.U m p * (wr1Scheme.V m q * KBASE ^ q.val) * KBASE16 ^ p.val) := by
          congr 1
          rw [Int.mul_assoc (wr1Scheme.U m p), Int.mul_comm (KBASE16 ^ p.val), ← Int.mul_assoc]
      _ = wr1Scheme.W o m * ((wr1Scheme.U m p * wr1Scheme.V m q) * KBASE ^ q.val * KBASE16 ^ p.val) := by
          congr 1; congr 1; rw [Int.mul_assoc]
      _ = (wr1Scheme.W o m * (wr1Scheme.U m p * wr1Scheme.V m q)) * KBASE ^ q.val * KBASE16 ^ p.val := by
          rw [← Int.mul_assoc, ← Int.mul_assoc]
  rw [hstep1]
  rw [sumFinInt_swap 48 16]
  unfold powSum
  apply sumFinInt_congr; intro p
  rw [sumFinInt_swap 48 16]
  rw [sumFinInt_mul_right]
  apply sumFinInt_congr; intro q
  unfold brentTensor
  rw [sumFinInt_mul_right, sumFinInt_mul_right]

/-- COMPLETE ZERO-TRUST KERNEL PROOF:
    The 48-multiplication WR1 scheme satisfies ALL `4096` Brent equations. -/
theorem wr1_satisfies_brent : SatisfiesBrent wr1Scheme := by
  intro o p q
  have hpoly : wr1LhsPoly o - wr1RhsPoly o = 0 := by
    rw [wr1_poly_eq_all o]; omega
  rw [wr1LhsPoly_eq_nested_powSum o] at hpoly
  have hrhs : wr1RhsPoly o =
      powSum KBASE16 16 (fun p' => powSum KBASE 16 (fun q' => 4 * kronMat4 o p' q')) := rfl
  rw [hrhs] at hpoly
  unfold powSum at hpoly
  rw [← sumFinInt_sub] at hpoly
  have houter_zero :
      powSum KBASE16 16 (fun p' =>
        powSum KBASE 16 (fun q' => brentTensor wr1Scheme o p' q' - 4 * kronMat4 o p' q')) = 0 := by
    unfold powSum
    rw [← hpoly]
    apply sumFinInt_congr; intro p'
    rw [← Int.sub_mul, ← sumFinInt_sub]
    congr 1
    apply sumFinInt_congr; intro q'
    rw [← Int.sub_mul]
  have hinner_zero :=
    powSum_zero_imp_all_zero KBASE16 (by decide : (0 : Int) < KBASE16) 16
      (fun p' => powSum KBASE 16 (fun q' => brentTensor wr1Scheme o p' q' - 4 * kronMat4 o p' q'))
      houter_zero (wr1_inner_poly_bound o) p
  have hdiff_zero :=
    powSum_zero_imp_all_zero KBASE (by decide : (0 : Int) < KBASE) 16
      (fun q' => brentTensor wr1Scheme o p q' - 4 * kronMat4 o p q')
      hinner_zero (wr1_diff_bound o p) q
  have hscale : ((2 : Int) ^ wr1Scheme.scalePow) = 4 := rfl
  rw [hscale]
  omega

/-- Universal Commutative Ring Soundness for 48-multiplication WR1 4x4 matmul. -/
theorem wr1_universal_commRing_sound {R : Type} (CR : CommRing R) (A B : Mat4 R) (o : Fin 16) :
    evalWR1_48 CR A B o = zsmul CR 4 (matmul4Std CR A B o) :=
  brent_implies_evalScheme_exact CR wr1Scheme wr1_satisfies_brent A B o

/-- Universal Dyadic Commutative Ring Exact Unscaled Soundness for WR1 4x4 matmul. -/
theorem wr1_universal_dyadicRing_sound {R : Type} (DR : DyadicRing R) (A B : Mat4 R) (o : Fin 16) :
    evalWR1_48_Dyadic DR A B o = matmul4Std DR.toCommRing A B o :=
  brent_implies_evalSchemeDyadic_exact DR wr1Scheme wr1_satisfies_brent A B o

/-- End-to-End 160-Step State Machine Soundness for 48-multiplication WR1 4x4 matmul:
    Halts in `160` steps with `mulCount = 48 < 64` and output `4 • (A * B)` over ANY ring. -/
theorem wr1_machine_end_to_end_sound {R : Type} (CR : CommRing R) (A B : Mat4 R) :
    let stFinal := runExec CR wr1Scheme 160 (initExecState CR 48 A B)
    stFinal.phase = .halted ∧
    stFinal.mulCount = 48 ∧
    stFinal.mulCount < 64 ∧
    (∀ o : Fin 16, stFinal.outC o = zsmul CR 4 (matmul4Std CR A B o)) := by
  have h := runExec_end_to_end_sound CR (by decide : 0 < 48) wr1Scheme wr1_satisfies_brent A B
  have h160 : (48 + 48 + 48 + 16 : Nat) = 160 := rfl
  rw [h160] at h
  rcases h with ⟨hph, hmul, hout⟩
  exact ⟨hph, hmul, by omega, hout⟩

/-! ## Section 7: Concrete Executable Witnesses (`decide` / `rfl`) -/

private def matFromArr {R : Type} (d : R) (a : Array R) : Mat4 R :=
  fun o => a.getD o.val d

private def denseIntA : Mat4 Int :=
  matFromArr 0 #[ 3, -1,  2,  5,
                 -4,  7,  0, -2,
                  1,  6, -3,  4,
                 -5,  2,  8, -1 ]

private def denseIntB : Mat4 Int :=
  matFromArr 0 #[ -2,  4, -1,  3,
                   5, -3,  6,  1,
                   0,  2, -4,  7,
                   8, -5,  2, -6 ]

private def cyclicPermA : Mat4 Int :=
  matFromArr 0 #[ 0, 1, 0, 0,
                  0, 0, 1, 0,
                  0, 0, 0, 1,
                  1, 0, 0, 0 ]

private def nilpotentUpperA : Mat4 Int :=
  matFromArr 0 #[ 0,  2, -3,  5,
                  0,  0,  4, -1,
                  0,  0,  0,  7,
                  0,  0,  0,  0 ]

/-- Witness 1: Dense signed 4x4 `Int` matrices match `4 * (A * B)` on all 16 entries. -/
theorem witness_dense_int_exact :
    ∀ o : Fin 16,
      evalWR1_48 intCommRing denseIntA denseIntB o =
      4 * matmul4Std intCommRing denseIntA denseIntB o := by
  decide

/-- Witness 2: Cyclic permutation matrix shifts rows of `denseIntB` exactly. -/
theorem witness_cyclic_perm_int :
    ∀ o : Fin 16,
      evalWR1_48 intCommRing cyclicPermA denseIntB o =
      4 * matmul4Std intCommRing cyclicPermA denseIntB o := by
  decide

/-- Witness 3: Upper-triangular nilpotent square preserves strict upper-triangularity. -/
theorem witness_nilpotent_int :
    ∀ o : Fin 16,
      evalWR1_48 intCommRing nilpotentUpperA nilpotentUpperA o =
      4 * matmul4Std intCommRing nilpotentUpperA nilpotentUpperA o := by
  decide

/-- Witness 4: Exact unscaled 48-mul product over `ZMod 17` (`inv2 = 9`). -/
theorem witness_zmod17_unscaled_exact :
    let A17 := matMap (intToZModOddHom 8) denseIntA
    let B17 := matMap (intToZModOddHom 8) denseIntB
    ∀ o : Fin 16,
      evalWR1_48_Dyadic zmod17DyadicRing A17 B17 o =
      matmul4Std zmod17DyadicRing.toCommRing A17 B17 o := by
  decide

/-- Witness 5: Exact unscaled 48-mul product over `ZMod 31` (`inv2 = 16`). -/
theorem witness_zmod31_unscaled_exact :
    let A31 := matMap (intToZModOddHom 15) denseIntA
    let B31 := matMap (intToZModOddHom 15) denseIntB
    ∀ o : Fin 16,
      evalWR1_48_Dyadic zmod31DyadicRing A31 B31 o =
      matmul4Std zmod31DyadicRing.toCommRing A31 B31 o := by
  decide

/-- Witness 6: Basis product `E_{1,2} * E_{2,3} = E_{1,3}` (`idx 6 * idx 11 = idx 7`). -/
theorem witness_basis_product_exact :
    ∀ o : Fin 16,
      evalWR1_48 intCommRing (matBasis intCommRing 6) (matBasis intCommRing 11) o =
      if o = 7 then 4 else 0 := by
  decide

/-- Witness 7: Concrete executable state-machine boundary transitions via `decide`:
    verifies `encodeA → encodeB`, `multiply → decodeC` (`mulCount` 47 → 48), and
    `decodeC → halted` phase transitions. -/
theorem witness_machine_phase_transitions :
    let st0 := initExecState intCommRing 48 denseIntA denseIntB
    let stA := stepExec intCommRing wr1Scheme { st0 with phase := .encodeA, cursor := 47 }
    let stM := stepExec intCommRing wr1Scheme { st0 with phase := .multiply, cursor := 47, mulCount := 47 }
    let stH := stepExec intCommRing wr1Scheme { st0 with phase := .decodeC, cursor := 15, mulCount := 48 }
    stA.phase = .encodeB ∧ stA.cursor = 0 ∧
    stM.phase = .decodeC ∧ stM.cursor = 0 ∧ stM.mulCount = 48 ∧
    stH.phase = .halted ∧ stH.cursor = 0 ∧ stH.mulCount = 48 := by
  decide

/-- Witness 8: End-to-end 160-step state-machine execution on `denseIntA, denseIntB`
    halts with `mulCount = 48 < 64` and exact output on all 16 entries. -/
theorem witness_machine_160_steps_dense_int :
    let st := runExec intCommRing wr1Scheme 160 (initExecState intCommRing 48 denseIntA denseIntB)
    st.phase = .halted ∧
    st.mulCount = 48 ∧
    (∀ o : Fin 16, st.outC o = 4 * matmul4Std intCommRing denseIntA denseIntB o) := by
  have h := wr1_machine_end_to_end_sound intCommRing denseIntA denseIntB
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ## Section 8: Negative Counterexample Theorems (`¬ ...`) -/

/-- Perturbation 1: Rank-47 truncation (dropping product `m = 0`). -/
def wr1Drop0 : BilinearScheme 48 where
  U := wr1Scheme.U
  V := wr1Scheme.V
  W o m := if m.val = 0 then 0 else wr1Scheme.W o m
  scalePow := 2

theorem counterexample_drop_product0_unsound : ¬ SatisfiesBrent wr1Drop0 := by
  intro h
  have h0 : brentTensor wr1Drop0 0 0 0 = 4 * kronMat4 0 0 0 := h 0 0 0
  have hne : brentTensor wr1Drop0 0 0 0 ≠ 4 * kronMat4 0 0 0 := by decide
  exact hne h0

/-- Perturbation 2: Flipping the sign of a single non-zero `W` entry (`W[0, 0]`). -/
def wr1FlipW : BilinearScheme 48 where
  U := wr1Scheme.U
  V := wr1Scheme.V
  W o m := if o.val = 0 ∧ m.val = 0 then -(wr1Scheme.W o m) else wr1Scheme.W o m
  scalePow := 2

theorem counterexample_flip_W_unsound : ¬ SatisfiesBrent wr1FlipW := by
  intro h
  have h0 : brentTensor wr1FlipW 0 0 0 = 4 * kronMat4 0 0 0 := h 0 0 0
  have hne : brentTensor wr1FlipW 0 0 0 ≠ 4 * kronMat4 0 0 0 := by decide
  exact hne h0

/-- Perturbation 3: Adding `+1` to `U[0, 0]`. -/
def wr1PerturbU : BilinearScheme 48 where
  U m p := if m.val = 0 ∧ p.val = 0 then wr1Scheme.U m p + 1 else wr1Scheme.U m p
  V := wr1Scheme.V
  W := wr1Scheme.W
  scalePow := 2

theorem counterexample_perturb_U_unsound : ¬ SatisfiesBrent wr1PerturbU := by
  intro h
  have h0 : brentTensor wr1PerturbU 0 0 0 = 4 * kronMat4 0 0 0 := h 0 0 0
  have hne : brentTensor wr1PerturbU 0 0 0 ≠ 4 * kronMat4 0 0 0 := by decide
  exact hne h0

/-- Perturbation 4: Adding `+1` to `V[0, 0]`. -/
def wr1PerturbV : BilinearScheme 48 where
  U := wr1Scheme.U
  V m q := if m.val = 0 ∧ q.val = 0 then wr1Scheme.V m q + 1 else wr1Scheme.V m q
  W := wr1Scheme.W
  scalePow := 2

theorem counterexample_perturb_V_unsound : ¬ SatisfiesBrent wr1PerturbV := by
  intro h
  have h0 : brentTensor wr1PerturbV 0 0 0 = 4 * kronMat4 0 0 0 := h 0 0 0
  have hne : brentTensor wr1PerturbV 0 0 0 ≠ 4 * kronMat4 0 0 0 := by decide
  exact hne h0

/-- Perturbation 5: Wrong scale exponent (`scalePow = 0`, i.e., claiming unscaled `1 * (A*B)`). -/
def wr1WrongScale0 : BilinearScheme 48 where
  U := wr1Scheme.U
  V := wr1Scheme.V
  W := wr1Scheme.W
  scalePow := 0

theorem counterexample_wrong_scale0_unsound : ¬ SatisfiesBrent wr1WrongScale0 := by
  intro h
  have h0 : brentTensor wr1WrongScale0 0 0 0 = 1 * kronMat4 0 0 0 := h 0 0 0
  have hne : brentTensor wr1WrongScale0 0 0 0 ≠ 1 * kronMat4 0 0 0 := by decide
  exact hne h0

/-- Perturbation 6: Wrong scale exponent (`scalePow = 1`, i.e., factor `2` instead of `4`). -/
def wr1WrongScale1 : BilinearScheme 48 where
  U := wr1Scheme.U
  V := wr1Scheme.V
  W := wr1Scheme.W
  scalePow := 1

theorem counterexample_wrong_scale1_unsound : ¬ SatisfiesBrent wr1WrongScale1 := by
  intro h
  have h0 : brentTensor wr1WrongScale1 0 0 0 = 2 * kronMat4 0 0 0 := h 0 0 0
  have hne : brentTensor wr1WrongScale1 0 0 0 ≠ 2 * kronMat4 0 0 0 := by decide
  exact hne h0

/-- Counterexample 7: Characteristic-2 (`ZMod 2`) non-dyadic collapse.
    In `F_2`, `4 ≡ 0 (mod 2)`, so `evalWR1_48 zmod2CommRing A B` collapses to the zero matrix
    on ALL inputs and CANNOT recover `matmul4Std` (proving why `2` invertible is essential). -/
theorem counterexample_char2_collapse (A B : Mat4 Bool) (o : Fin 16) :
    evalWR1_48 zmod2CommRing A B o = false := by
  rw [wr1_universal_commRing_sound zmod2CommRing A B o]
  unfold zsmul zmod2CommRing
  rfl

theorem counterexample_char2_cannot_recover_id :
    ¬ (∀ o : Fin 16,
      evalWR1_48 zmod2CommRing (matId zmod2CommRing) (matId zmod2CommRing) o =
      matmul4Std zmod2CommRing (matId zmod2CommRing) (matId zmod2CommRing) o) := by
  intro h
  have h0 := h 0
  rw [counterexample_char2_collapse, matmul4Std_id_left] at h0
  exact Bool.false_ne_true h0

end FastMatmul4x4_48BilinearExactSound
