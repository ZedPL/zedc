/-
  Wave 88 — Zero-Trust Formal Proof (`w88_lean_11_matmul48_bilinear`):
  AxionProofs 4x4 48-Multiplication Bilinear Tensor Decomposition Soundness
  (`verify/lean/FastMatmul4x4_48BilinearIdentitySound.lean`).

  Formally proves inside the Lean 4.36 kernel (pure `Init` only — ZERO Mathlib imports,
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `implemented_by`,
  ZERO `native_decide`):

  1. Exact Commutative Ring (`CommRing`), Dyadic Half-Ring (`DyadicRing`), and Finite-Sum
     Algebra over arbitrary rings, plus concrete `Int` and `ZMod 17` (`Fin 17`, `2 * 9 = 1`)
     instances.
  2. General Rank-`r` Bilinear Tensor Decomposition Framework (`BilinearScheme r`, `brentCoeff`,
     `SatisfiesBrent`) and Master Bilinear Bridge proving that any scheme satisfying all
     `4^6 = 4096` Brent equations computes `2^scalePow * matmul4Std` over ANY commutative ring
     and exact unscaled `matmul4Std` over ANY dyadic commutative ring.
  3. Algebraic structural laws for valid bilinear schemes: left/right additivity, zero
     annihilation, left/right identity laws, and associativity over dyadic rings.
  4. Balanced Base-1024 Polynomial Uniqueness Theorem for zero-trust kernel verification of all
     4096 Brent equations without `native_decide`.
  5. Concrete AxionProofs WR1 `<4x4x4 : 48>` Bilinear Scheme (`scalePow = 2`, factor `4`):
     complete kernel proof of `wr1_satisfies_brent` and universal soundness over `CommRing`,
     `DyadicRing`, `Int`, and `ZMod 17`.
  6. Six executable `rfl`/`decide` concrete matrix witnesses (dense signed `Int`, cyclic
     permutation, nilpotent upper-triangular, unscaled `ZMod 17`, basis `E_{0,1} * E_{1,2}`,
     and coefficient/rank bounds).
  7. Six concrete negative-control perturbation refutations (`¬ ...`) proving that dropping a
     product (`m = 0`), flipping a sign in `W`, perturbing `U`, perturbing `V`, using the wrong
     scale exponent, or swapping rows of `U` all break exactness.

  Attribution & MIT License Notice:
    The WR1 `<4x4x4 : 48>` bilinear decomposition tables are derived from
    `AxionProofs/fast-matmul-4x4-48` by Kias Henry (MIT License), as packaged in
    `zed/lib/tensor/fast_matmul_4x4_48_wr1_slp.zed`.
-/

namespace FastMatmul4x4_48BilinearIdentitySound

-- Direct Int constructors for compact, fast kernel elaboration of matrix literals.
private abbrev m2 : Int := Int.negSucc 1
private abbrev m1 : Int := Int.negSucc 0
private abbrev z0 : Int := Int.ofNat 0
private abbrev p1 : Int := Int.ofNat 1
private abbrev p2 : Int := Int.ofNat 2

/-! ## Section 1: Commutative Rings, Dyadic Half-Rings, & Finite-Sum Algebra -/

/-- Exact commutative ring with `Int` cast homomorphism. -/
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

/-- Commutative ring where `2` is invertible (`Z[1/2]`, `Q`, `R`, `ZMod (2k+1)`). -/
structure DyadicRing (R : Type) extends CommRing R where
  half : R
  two_mul_half : mul (intCast 2) half = one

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
  have h1 := congrArg (CR.add (CR.neg a)) h
  rw [← CR.add_assoc, ← CR.add_assoc, CR.add_comm (CR.neg a) a,
      CR.add_neg_cancel, CR.zero_add, CR.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : CR.mul a CR.zero = CR.zero := by
  apply add_left_cancel CR (a := CR.mul a CR.zero)
  rw [← CR.left_distrib, CR.zero_add, add_zero]

theorem zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm, mul_zero]

theorem zsmul_zero (x : R) : zsmul CR 0 x = CR.zero := by
  unfold zsmul; rw [CR.intCast_zero, zero_mul]

theorem zsmul_one (x : R) : zsmul CR 1 x = x := by
  unfold zsmul; rw [CR.intCast_one, CR.one_mul]

theorem zsmul_add_left (a b : Int) (x : R) :
    zsmul CR (a + b) x = CR.add (zsmul CR a x) (zsmul CR b x) := by
  unfold zsmul; rw [CR.intCast_add, right_distrib]

theorem zsmul_add_right (k : Int) (x y : R) :
    zsmul CR k (CR.add x y) = CR.add (zsmul CR k x) (zsmul CR k y) :=
  CR.left_distrib _ _ _

theorem zsmul_mul_int (a b : Int) (x : R) :
    zsmul CR (a * b) x = zsmul CR a (zsmul CR b x) := by
  unfold zsmul; rw [CR.intCast_mul, CR.mul_assoc]

theorem zsmul_mul_left (k : Int) (x y : R) :
    CR.mul (zsmul CR k x) y = zsmul CR k (CR.mul x y) :=
  CR.mul_assoc _ _ _

theorem zsmul_mul_right (k : Int) (x y : R) :
    CR.mul x (zsmul CR k y) = zsmul CR k (CR.mul x y) := by
  rw [CR.mul_comm, zsmul_mul_left, CR.mul_comm]

/-- Finite sum `∑_{i : Fin n} f i` over a commutative ring. -/
def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _     => CR.zero
  | n + 1, f => CR.add (sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                       (f ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin CR n f = sumFin CR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h _), h]

theorem sumFin_zero (n : Nat) : sumFin CR n (fun _ => CR.zero) = CR.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih, CR.zero_add]

theorem sumFin_add (n : Nat) (f g : Fin n → R) :
    sumFin CR n (fun i => CR.add (f i) (g i)) = CR.add (sumFin CR n f) (sumFin CR n g) := by
  induction n with
  | zero => simp only [sumFin, CR.zero_add]
  | succ n ih =>
    simp only [sumFin, ih]
    rw [CR.add_assoc, ← CR.add_assoc (sumFin CR n _) (f _) (g _),
        CR.add_comm (sumFin CR n _) (f _), CR.add_assoc, ← CR.add_assoc]

theorem sumFin_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    sumFin CR n (fun i => CR.mul c (f i)) = CR.mul c (sumFin CR n f) := by
  induction n with
  | zero => exact (mul_zero CR c).symm
  | succ n ih => simp only [sumFin, ih, CR.left_distrib]

theorem sumFin_mul_right (n : Nat) (f : Fin n → R) (c : R) :
    sumFin CR n (fun i => CR.mul (f i) c) = CR.mul (sumFin CR n f) c := by
  induction n with
  | zero => exact (zero_mul CR c).symm
  | succ n ih => simp only [sumFin, ih, right_distrib]

theorem sumFin_zsmul_left (n : Nat) (k : Int) (f : Fin n → R) :
    sumFin CR n (fun i => zsmul CR k (f i)) = zsmul CR k (sumFin CR n f) :=
  sumFin_mul_left CR n (CR.intCast k) f

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → R) :
    sumFin CR m (fun i => sumFin CR n (fun j => f i j)) =
      sumFin CR n (fun j => sumFin CR m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumFin_zero CR n).symm
  | succ m ih =>
    simp only [sumFin, ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFin_add]

theorem sumFin_single {n : Nat} (k : Fin n) (v : R) :
    sumFin CR n (fun i => if i = k then v else CR.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val = n
    · have hz : sumFin CR n (fun i =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else CR.zero) = CR.zero := by
        rw [sumFin_congr CR (g := fun _ => CR.zero)]
        · exact sumFin_zero CR n
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [hne]
      rw [hz, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k from Fin.ext hk.symm]
      simp [CR.zero_add]
    · let k' : Fin n := ⟨k.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k :=
        fun h => hk (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte, add_zero]
      rw [sumFin_congr CR (g := fun i => if i = k' then v else CR.zero)]
      · exact ih k'
      · intro i
        by_cases hi : i = k'
        · subst hi
          simp [show (⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ : Fin (n + 1)) = k from Fin.ext rfl]
        · have hne2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := fun h => by
            have hv : i.val = k.val := congrArg Fin.val h
            exact hi (Fin.ext hv)
          simp [hi, hne2]

end RingLaws

/-- Canonical `CommRing Int` instance. -/
def intRing : CommRing Int where
  zero := 0; one := 1; add := (· + ·); neg := (- ·); mul := (· * ·); intCast := id
  add_assoc := Int.add_assoc; add_comm := Int.add_comm; zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg; mul_assoc := Int.mul_assoc; mul_comm := Int.mul_comm
  one_mul := Int.one_mul; left_distrib := Int.mul_add
  intCast_zero := rfl; intCast_one := rfl; intCast_add _ _ := rfl; intCast_mul _ _ := rfl

/-- Concrete finite field `ZMod 17` (`Fin 17`) as an executable `DyadicRing` (`2 * 9 ≡ 1 mod 17`). -/
def zmod17Cast (k : Int) : Fin 17 :=
  ⟨(k % 17).toNat, by omega⟩

def zmod17DyadicRing : DyadicRing (Fin 17) where
  zero := ⟨0, by omega⟩
  one  := ⟨1, by omega⟩
  add  := fun a b => ⟨(a.val + b.val) % 17, Nat.mod_lt _ (by omega)⟩
  neg  := fun a => ⟨(17 - a.val) % 17, Nat.mod_lt _ (by omega)⟩
  mul  := fun a b => ⟨(a.val * b.val) % 17, Nat.mod_lt _ (by omega)⟩
  intCast := zmod17Cast
  add_assoc := fun a b c => by apply Fin.ext; dsimp; omega
  add_comm  := fun a b => by apply Fin.ext; dsimp; omega
  zero_add  := fun a => by apply Fin.ext; dsimp; omega
  add_neg_cancel := fun a => by apply Fin.ext; dsimp; omega
  mul_assoc := fun a b c => by
    apply Fin.ext; dsimp
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
  mul_comm  := fun a b => by apply Fin.ext; dsimp; rw [Nat.mul_comm]
  one_mul   := fun a => by apply Fin.ext; dsimp; omega
  left_distrib := fun a b c => by
    apply Fin.ext; dsimp
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
  intCast_zero := rfl
  intCast_one  := rfl
  intCast_add  := fun a b => by
    apply Fin.ext; unfold zmod17Cast; dsimp
    have ha : 0 ≤ a % 17 ∧ a % 17 < 17 := ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a (by omega)⟩
    have hb : 0 ≤ b % 17 ∧ b % 17 < 17 := ⟨Int.emod_nonneg b (by omega), Int.emod_lt_of_pos b (by omega)⟩
    have hab : (a + b) % 17 = (a % 17 + b % 17) % 17 := Int.add_emod a b 17
    omega
  intCast_mul  := fun a b => by
    apply Fin.ext; unfold zmod17Cast; dsimp
    have ha : 0 ≤ a % 17 ∧ a % 17 < 17 := ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a (by omega)⟩
    have hb : 0 ≤ b % 17 ∧ b % 17 < 17 := ⟨Int.emod_nonneg b (by omega), Int.emod_lt_of_pos b (by omega)⟩
    have hmul : (a * b) % 17 = ((a % 17) * (b % 17)) % 17 := Int.mul_emod a b 17
    have hcast : ((a % 17).toNat * (b % 17).toNat : Int) = (a % 17) * (b % 17) := by
      have h1 : ((a % 17).toNat : Int) = a % 17 := by omega
      have h2 : ((b % 17).toNat : Int) = b % 17 := by omega
      rw [h1, h2]
    have hmodNat : (((a % 17).toNat * (b % 17).toNat % 17 : Nat) : Int) = ((a % 17) * (b % 17)) % 17 := by
      rw [Int.natCast_emod, Int.natCast_mul, hcast]; rfl
    omega
  half := ⟨9, by omega⟩
  two_mul_half := rfl

/-- Direct integer finite sum `∑_{i : Fin n} f i` for clean rewriting and fast reduction. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _     => 0
  | n + 1, f => sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinInt_eq_sumFin (n : Nat) (f : Fin n → Int) :
    sumFinInt n f = sumFin intRing n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinInt, sumFin, intRing, ih]

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  rw [sumFinInt_eq_sumFin, sumFinInt_eq_sumFin]; exact sumFin_congr intRing h

theorem sumFinInt_zero (n : Nat) : sumFinInt n (fun _ => 0) = 0 := by
  rw [sumFinInt_eq_sumFin]; exact sumFin_zero intRing n

theorem sumFinInt_add (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  rw [sumFinInt_eq_sumFin, sumFinInt_eq_sumFin, sumFinInt_eq_sumFin]
  exact sumFin_add intRing n f g

theorem sumFinInt_sub (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem sumFinInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  rw [sumFinInt_eq_sumFin, sumFinInt_eq_sumFin]
  exact sumFin_mul_left intRing n c f

theorem sumFinInt_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFinInt n (fun i => f i * c) = sumFinInt n f * c := by
  rw [sumFinInt_eq_sumFin, sumFinInt_eq_sumFin]
  exact sumFin_mul_right intRing n f c

theorem sumFinInt_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFinInt m (fun i => sumFinInt n (fun j => f i j)) =
      sumFinInt n (fun j => sumFinInt m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumFinInt_zero n).symm
  | succ m ih =>
    simp only [sumFinInt, ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFinInt_add]

theorem sumFinInt_single {n : Nat} (k : Fin n) (v : Int) :
    sumFinInt n (fun i => if i = k then v else 0) = v := by
  rw [sumFinInt_eq_sumFin]; exact sumFin_single intRing k v

theorem sumFin_zsmul_coeff {R : Type} (CR : CommRing R) (n : Nat) (c : Fin n → Int) (x : R) :
    sumFin CR n (fun i => zsmul CR (c i) x) = zsmul CR (sumFinInt n c) x := by
  induction n with
  | zero => exact (zsmul_zero CR x).symm
  | succ n ih => simp only [sumFinInt, sumFin, ih, zsmul_add_left]

/-! ## Section 2: 4x4 Matrices, Standard 64-Mul, & Bilinear Tensor Decomposition -/

abbrev Mat4 (R : Type) := Fin 4 → Fin 4 → R

/-- Zero 4x4 matrix over `CR`. -/
def matZero {R : Type} (CR : CommRing R) : Mat4 R :=
  fun _ _ => CR.zero

/-- Identity 4x4 matrix over `CR`. -/
def matId {R : Type} (CR : CommRing R) : Mat4 R :=
  fun i j => if i = j then CR.one else CR.zero

/-- Entrywise 4x4 matrix addition over `CR`. -/
def matAdd {R : Type} (CR : CommRing R) (A B : Mat4 R) : Mat4 R :=
  fun i j => CR.add (A i j) (B i j)

/-- Elementary basis matrix `E_{r,c}` with `1` at `(r, c)` and `0` elsewhere. -/
def matBasis {R : Type} (CR : CommRing R) (r c : Fin 4) : Mat4 R :=
  fun i j => if i = r ∧ j = c then CR.one else CR.zero

/-- Standard 64-multiplication 4x4 matrix multiplication over any commutative ring. -/
def matmul4Std {R : Type} (CR : CommRing R) (A B : Mat4 R) : Mat4 R :=
  fun i j => sumFin CR 4 (fun k => CR.mul (A i k) (B k j))

/-- Standard 64-multiplication 4x4 matrix multiplication over `Int`. -/
abbrev matmul4StdInt (A B : Mat4 Int) : Mat4 Int := matmul4Std intRing A B

theorem matmul4Std_zero_left {R : Type} (CR : CommRing R) (B : Mat4 R) (i j : Fin 4) :
    matmul4Std CR (matZero CR) B i j = CR.zero := by
  unfold matmul4Std matZero
  rw [sumFin_congr CR (g := fun _ => CR.zero)]
  · exact sumFin_zero CR 4
  · intro k; exact zero_mul CR (B k j)

theorem matmul4Std_zero_right {R : Type} (CR : CommRing R) (A : Mat4 R) (i j : Fin 4) :
    matmul4Std CR A (matZero CR) i j = CR.zero := by
  unfold matmul4Std matZero
  rw [sumFin_congr CR (g := fun _ => CR.zero)]
  · exact sumFin_zero CR 4
  · intro k; exact mul_zero CR (A i k)

theorem matmul4Std_id_left {R : Type} (CR : CommRing R) (B : Mat4 R) (i j : Fin 4) :
    matmul4Std CR (matId CR) B i j = B i j := by
  unfold matmul4Std matId
  rw [sumFin_congr CR (g := fun k => if k = i then B i j else CR.zero)]
  · exact sumFin_single CR i (B i j)
  · intro k
    by_cases h : k = i
    · subst h; simp [CR.one_mul]
    · have h' : i ≠ k := fun he => h he.symm
      simp [h, h', zero_mul]

theorem matmul4Std_id_right {R : Type} (CR : CommRing R) (A : Mat4 R) (i j : Fin 4) :
    matmul4Std CR A (matId CR) i j = A i j := by
  unfold matmul4Std matId
  rw [sumFin_congr CR (g := fun k => if k = j then A i j else CR.zero)]
  · exact sumFin_single CR j (A i j)
  · intro k
    by_cases h : k = j
    · subst h; simp [mul_one]
    · simp [h, mul_zero]

theorem matmul4Std_add_left {R : Type} (CR : CommRing R) (A₁ A₂ B : Mat4 R) (i j : Fin 4) :
    matmul4Std CR (matAdd CR A₁ A₂) B i j =
      CR.add (matmul4Std CR A₁ B i j) (matmul4Std CR A₂ B i j) := by
  unfold matmul4Std matAdd
  rw [← sumFin_add CR 4]
  apply sumFin_congr; intro k
  exact right_distrib CR (A₁ i k) (A₂ i k) (B k j)

theorem matmul4Std_add_right {R : Type} (CR : CommRing R) (A B₁ B₂ : Mat4 R) (i j : Fin 4) :
    matmul4Std CR A (matAdd CR B₁ B₂) i j =
      CR.add (matmul4Std CR A B₁ i j) (matmul4Std CR A B₂ i j) := by
  unfold matmul4Std matAdd
  rw [← sumFin_add CR 4]
  apply sumFin_congr; intro k
  exact CR.left_distrib (A i k) (B₁ k j) (B₂ k j)

theorem matmul4Std_assoc {R : Type} (CR : CommRing R) (A B C : Mat4 R) (i j : Fin 4) :
    matmul4Std CR (matmul4Std CR A B) C i j = matmul4Std CR A (matmul4Std CR B C) i j := by
  unfold matmul4Std
  have hL : sumFin CR 4 (fun k => CR.mul (sumFin CR 4 (fun l => CR.mul (A i l) (B l k))) (C k j)) =
      sumFin CR 4 (fun k => sumFin CR 4 (fun l => CR.mul (CR.mul (A i l) (B l k)) (C k j))) := by
    apply sumFin_congr; intro k
    exact (sumFin_mul_right CR 4 _ (C k j)).symm
  have hR : sumFin CR 4 (fun l => CR.mul (A i l) (sumFin CR 4 (fun k => CR.mul (B l k) (C k j)))) =
      sumFin CR 4 (fun l => sumFin CR 4 (fun k => CR.mul (A i l) (CR.mul (B l k) (C k j)))) := by
    apply sumFin_congr; intro l
    exact (sumFin_mul_left CR 4 (A i l) _).symm
  rw [hL, hR, sumFin_swap CR 4 4]
  apply sumFin_congr; intro l
  apply sumFin_congr; intro k
  exact CR.mul_assoc (A i l) (B l k) (C k j)

/-- Linear combination of the 16 entries of a 4x4 matrix with integer weights. -/
def evalLin4 {R : Type} (CR : CommRing R) (W : Fin 4 → Fin 4 → Int) (M : Mat4 R) : R :=
  sumFin CR 4 (fun a => sumFin CR 4 (fun b => zsmul CR (W a b) (M a b)))

/-- Rank-`r` bilinear scheme for 4x4 matrix multiplication with dyadic scale `2^scalePow`. -/
structure BilinearScheme (r : Nat) where
  scalePow : Nat
  u : Fin r → Fin 4 → Fin 4 → Int
  v : Fin r → Fin 4 → Fin 4 → Int
  w : Fin 4 → Fin 4 → Fin r → Int

/-- Evaluates a rank-`r` bilinear scheme using exactly `r` ring multiplications. -/
def evalScheme {R : Type} (CR : CommRing R) {r : Nat} (S : BilinearScheme r) (A B : Mat4 R) : Mat4 R :=
  fun i j =>
    sumFin CR r (fun m =>
      zsmul CR (S.w i j m)
        (CR.mul (evalLin4 CR (S.u m) A) (evalLin4 CR (S.v m) B)))

/-- Brent tensor coefficient `∑_{m < r} w[i,j,m] * u[m,a,b] * v[m,c,d]`. -/
def brentCoeff {r : Nat} (S : BilinearScheme r) (i j a b c d : Fin 4) : Int :=
  sumFinInt r (fun m => S.w i j m * S.u m a b * S.v m c d)

/-- Matrix multiplication Kronecker tensor `δ_{i,a} δ_{b,c} δ_{j,d}`. -/
def kron4 (i j a b c d : Fin 4) : Int :=
  if i = a ∧ b = c ∧ j = d then 1 else 0

/-- Exact Brent tensor identity condition for a rank-`r` scheme. -/
def SatisfiesBrent {r : Nat} (S : BilinearScheme r) : Prop :=
  ∀ i j a b c d : Fin 4,
    brentCoeff S i j a b c d = ((2 ^ S.scalePow : Nat) : Int) * kron4 i j a b c d

/-- Power of `half` in a dyadic ring. -/
def halfPow {R : Type} (DR : DyadicRing R) : Nat → R
  | 0     => DR.one
  | k + 1 => DR.mul DR.half (halfPow DR k)

theorem halfPow_mul_twoPow {R : Type} (DR : DyadicRing R) (k : Nat) (x : R) :
    DR.mul (halfPow DR k) (zsmul DR.toCommRing ((2 ^ k : Nat) : Int) x) = x := by
  induction k with
  | zero =>
    simp only [halfPow, Nat.pow_zero, DR.one_mul]
    exact zsmul_one DR.toCommRing x
  | succ k ih =>
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    simp only [halfPow]
    rw [hpow, zsmul_mul_int]
    have h1 : DR.mul (DR.mul DR.half (halfPow DR k))
                (zsmul DR.toCommRing 2 (zsmul DR.toCommRing ((2 ^ k : Nat) : Int) x)) =
              DR.mul (DR.mul (DR.intCast 2) DR.half)
                (DR.mul (halfPow DR k) (zsmul DR.toCommRing ((2 ^ k : Nat) : Int) x)) := by
      unfold zsmul
      rw [DR.mul_assoc DR.half (halfPow DR k),
          ← DR.mul_assoc (halfPow DR k) (DR.intCast 2),
          DR.mul_comm (halfPow DR k) (DR.intCast 2),
          DR.mul_assoc (DR.intCast 2) (halfPow DR k),
          ← DR.mul_assoc DR.half (DR.intCast 2),
          DR.mul_comm DR.half (DR.intCast 2)]
    rw [h1, DR.two_mul_half, DR.one_mul]
    exact ih

/-- Bilinear expansion of `evalScheme` into its `256` monomial terms weighted by `brentCoeff`. -/
theorem evalScheme_eq_brent_expansion {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (A B : Mat4 R) (i j : Fin 4) :
    evalScheme CR S A B i j =
      sumFin CR 4 (fun a => sumFin CR 4 (fun b => sumFin CR 4 (fun c => sumFin CR 4 (fun d =>
        zsmul CR (brentCoeff S i j a b c d) (CR.mul (A a b) (B c d)))))) := by
  unfold evalScheme evalLin4
  have h1 : ∀ m : Fin r,
      zsmul CR (S.w i j m)
        (CR.mul (sumFin CR 4 (fun a => sumFin CR 4 (fun b => zsmul CR (S.u m a b) (A a b))))
                (sumFin CR 4 (fun c => sumFin CR 4 (fun d => zsmul CR (S.v m c d) (B c d))))) =
      sumFin CR 4 (fun a => sumFin CR 4 (fun b => sumFin CR 4 (fun c => sumFin CR 4 (fun d =>
        zsmul CR (S.w i j m * S.u m a b * S.v m c d) (CR.mul (A a b) (B c d)))))) := by
    intro m
    rw [← sumFin_mul_right CR 4, ← sumFin_zsmul_left CR 4]
    apply sumFin_congr; intro a
    rw [← sumFin_mul_right CR 4, ← sumFin_zsmul_left CR 4]
    apply sumFin_congr; intro b
    rw [← sumFin_mul_left CR 4, ← sumFin_zsmul_left CR 4]
    apply sumFin_congr; intro c
    rw [← sumFin_mul_left CR 4, ← sumFin_zsmul_left CR 4]
    apply sumFin_congr; intro d
    rw [zsmul_mul_left, zsmul_mul_right, ← zsmul_mul_int, ← zsmul_mul_int, Int.mul_assoc]
  rw [sumFin_congr CR h1]
  rw [sumFin_swap CR r 4]
  apply sumFin_congr; intro a
  rw [sumFin_swap CR r 4]
  apply sumFin_congr; intro b
  rw [sumFin_swap CR r 4]
  apply sumFin_congr; intro c
  rw [sumFin_swap CR r 4]
  apply sumFin_congr; intro d
  exact sumFin_zsmul_coeff CR r (fun m => S.w i j m * S.u m a b * S.v m c d) (CR.mul (A a b) (B c d))

/-- Basis evaluation lemma: evaluating `evalScheme` on elementary basis matrices `E_{a,b}` and
    `E_{c,d}` extracts the exact Brent tensor coefficient `brentCoeff S i j a b c d`! -/
theorem evalScheme_on_basis_eq_brentCoeff {r : Nat} (S : BilinearScheme r) (i j a b c d : Fin 4) :
    evalScheme intRing S (matBasis intRing a b) (matBasis intRing c d) i j =
      brentCoeff S i j a b c d := by
  rw [evalScheme_eq_brent_expansion intRing S (matBasis intRing a b) (matBasis intRing c d) i j]
  have ha : ∀ a' : Fin 4,
      sumFin intRing 4 (fun b' => sumFin intRing 4 (fun c' => sumFin intRing 4 (fun d' =>
        zsmul intRing (brentCoeff S i j a' b' c' d')
          (intRing.mul (matBasis intRing a b a' b') (matBasis intRing c d c' d'))))) =
      if a' = a then brentCoeff S i j a b c d else 0 := by
    intro a'
    by_cases ha' : a' = a
    · subst ha'
      simp only [↓reduceIte]
      have hb : ∀ b' : Fin 4,
          sumFin intRing 4 (fun c' => sumFin intRing 4 (fun d' =>
            zsmul intRing (brentCoeff S i j a' b' c' d')
              (intRing.mul (matBasis intRing a' b a' b') (matBasis intRing c d c' d')))) =
          if b' = b then brentCoeff S i j a' b c d else 0 := by
        intro b'
        by_cases hb' : b' = b
        · subst hb'
          simp only [↓reduceIte]
          have hc : ∀ c' : Fin 4,
              sumFin intRing 4 (fun d' =>
                zsmul intRing (brentCoeff S i j a' b' c' d')
                  (intRing.mul (matBasis intRing a' b' a' b') (matBasis intRing c d c' d'))) =
              if c' = c then brentCoeff S i j a' b' c d else 0 := by
            intro c'
            by_cases hc' : c' = c
            · subst hc'
              simp only [↓reduceIte]
              have hd : ∀ d' : Fin 4,
                  zsmul intRing (brentCoeff S i j a' b' c' d')
                    (intRing.mul (matBasis intRing a' b' a' b') (matBasis intRing c' d c' d')) =
                  if d' = d then brentCoeff S i j a' b' c' d else 0 := by
                intro d'
                by_cases hd' : d' = d
                · subst hd'; simp [matBasis, zsmul, intRing]
                · simp [matBasis, zsmul, intRing, hd']
              rw [sumFin_congr intRing hd]; exact sumFin_single intRing d _
            · simp only [hc', ↓reduceIte]
              rw [sumFin_congr intRing (g := fun _ => 0)]
              · exact sumFin_zero intRing 4
              · intro d'; simp [matBasis, zsmul, intRing, hc']
          rw [sumFin_congr intRing hc]; exact sumFin_single intRing c _
        · simp only [hb', ↓reduceIte]
          rw [sumFin_congr intRing (g := fun _ => 0)]
          · exact sumFin_zero intRing 4
          · intro c'
            rw [sumFin_congr intRing (g := fun _ => 0)]
            · exact sumFin_zero intRing 4
            · intro d'; simp [matBasis, zsmul, intRing, hb']
      rw [sumFin_congr intRing hb]; exact sumFin_single intRing b _
    · simp only [ha', ↓reduceIte]
      rw [sumFin_congr intRing (g := fun _ => 0)]
      · exact sumFin_zero intRing 4
      · intro b'
        rw [sumFin_congr intRing (g := fun _ => 0)]
        · exact sumFin_zero intRing 4
        · intro c'
          rw [sumFin_congr intRing (g := fun _ => 0)]
          · exact sumFin_zero intRing 4
          · intro d'; simp [matBasis, zsmul, intRing, ha']
  rw [sumFin_congr intRing ha]; exact sumFin_single intRing a _

/-- Master Bilinear Bridge: any scheme satisfying the 4096 Brent equations equals
    `2^scalePow * matmul4Std` entry-for-entry over ANY commutative ring `R`. -/
theorem brent_implies_evalScheme_eq_scaled_std {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (i j : Fin 4) :
    evalScheme CR S A B i j = zsmul CR ((2 ^ S.scalePow : Nat) : Int) (matmul4Std CR A B i j) := by
  rw [evalScheme_eq_brent_expansion CR S A B i j]
  have h3 : ∀ a : Fin 4,
      sumFin CR 4 (fun b => sumFin CR 4 (fun c => sumFin CR 4 (fun d =>
        zsmul CR (brentCoeff S i j a b c d) (CR.mul (A a b) (B c d))))) =
      if a = i then zsmul CR ((2 ^ S.scalePow : Nat) : Int) (matmul4Std CR A B i j) else CR.zero := by
    intro a
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte]
      unfold matmul4Std
      rw [← sumFin_zsmul_left CR 4]
      apply sumFin_congr; intro b
      have hc : ∀ c : Fin 4,
          sumFin CR 4 (fun d =>
            zsmul CR (brentCoeff S a j a b c d) (CR.mul (A a b) (B c d))) =
          if c = b then zsmul CR ((2 ^ S.scalePow : Nat) : Int) (CR.mul (A a b) (B b j)) else CR.zero := by
        intro c
        by_cases hcb : c = b
        · subst hcb
          simp only [↓reduceIte]
          have hd : ∀ d : Fin 4,
              zsmul CR (brentCoeff S a j a c c d) (CR.mul (A a c) (B c d)) =
              if d = j then zsmul CR ((2 ^ S.scalePow : Nat) : Int) (CR.mul (A a c) (B c j)) else CR.zero := by
            intro d
            rw [hB a j a c c d]
            unfold kron4
            by_cases hdj : d = j
            · subst hdj; simp [Int.mul_one]
            · have hne : j ≠ d := fun h => hdj h.symm
              simp [hdj, hne, zsmul_zero]
          rw [sumFin_congr CR hd, sumFin_single CR j]
        · simp only [hcb, ↓reduceIte]
          rw [sumFin_congr CR (g := fun _ => CR.zero)]
          · exact sumFin_zero CR 4
          · intro d
            rw [hB a j a b c d]
            unfold kron4
            have hne : b ≠ c := fun h => hcb h.symm
            simp [hne, zsmul_zero]
      rw [sumFin_congr CR hc, sumFin_single CR b]
    · simp only [hai, ↓reduceIte]
      rw [sumFin_congr CR (g := fun _ => CR.zero)]
      · exact sumFin_zero CR 4
      · intro b
        rw [sumFin_congr CR (g := fun _ => CR.zero)]
        · exact sumFin_zero CR 4
        · intro c
          rw [sumFin_congr CR (g := fun _ => CR.zero)]
          · exact sumFin_zero CR 4
          · intro d
            rw [hB i j a b c d]
            unfold kron4
            have hne : i ≠ a := fun h => hai h.symm
            simp [hne, zsmul_zero]
  rw [sumFin_congr CR h3, sumFin_single CR i]

/-- Unscaled exact evaluation over any dyadic commutative ring (`2 * half = 1`). -/
def evalSchemeDyadic {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (A B : Mat4 R) : Mat4 R :=
  fun i j => DR.mul (halfPow DR S.scalePow) (evalScheme DR.toCommRing S A B i j)

theorem brent_implies_evalSchemeDyadic_eq_std {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (i j : Fin 4) :
    evalSchemeDyadic DR S A B i j = matmul4Std DR.toCommRing A B i j := by
  unfold evalSchemeDyadic
  rw [brent_implies_evalScheme_eq_scaled_std DR.toCommRing S hB A B i j]
  exact halfPow_mul_twoPow DR S.scalePow _

/-- Converse of the Brent bridge over `Int`: universal exactness implies `SatisfiesBrent`. -/
theorem exact_int_implies_brent {r : Nat} (S : BilinearScheme r)
    (hEq : ∀ (A B : Mat4 Int) (i j : Fin 4),
      evalScheme intRing S A B i j = ((2 ^ S.scalePow : Nat) : Int) * matmul4StdInt A B i j) :
    SatisfiesBrent S := by
  intro i j a b c d
  have h := hEq (matBasis intRing a b) (matBasis intRing c d) i j
  rw [evalScheme_on_basis_eq_brentCoeff S i j a b c d] at h
  rw [h]
  apply congrArg (fun x => ((2 ^ S.scalePow : Nat) : Int) * x)
  unfold matmul4StdInt matmul4Std matBasis kron4
  by_cases hia : i = a
  · subst hia
    by_cases hjd : j = d
    · subst hjd
      by_cases hbc : b = c
      · subst hbc
        simp only [true_and, ↓reduceIte]
        rw [sumFin_congr intRing (g := fun k => if k = b then 1 else 0)]
        · exact sumFin_single intRing b 1
        · intro k
          by_cases hk : k = b
          · subst hk; simp [intRing]
          · simp [intRing, hk]
      · simp only [hbc, false_and, and_false, ↓reduceIte]
        rw [sumFin_congr intRing (g := fun _ => 0)]
        · exact sumFin_zero intRing 4
        · intro k
          by_cases hkb : k = b
          · subst hkb; simp [intRing, hbc]
          · simp [intRing, hkb]
    · simp only [hjd, and_false, ↓reduceIte]
      rw [sumFin_congr intRing (g := fun _ => 0)]
      · exact sumFin_zero intRing 4
      · intro k; simp [intRing]
  · simp only [hia, false_and, ↓reduceIte]
    rw [sumFin_congr intRing (g := fun _ => 0)]
    · exact sumFin_zero intRing 4
    · intro k; simp [intRing]

/-! ## Section 3: Balanced Base-1024 Polynomial Uniqueness (Zero-Trust Kernel Verifier) -/

/-- Horner polynomial evaluation `∑_{k < n} f k * B^k`. -/
def polyEval (B : Int) : (n : Nat) → (Fin n → Int) → Int
  | 0, _     => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + B * polyEval B n (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)

/-- Balanced base-`B` uniqueness: if `∑_{k < n} f k * B^k = 0` and `|f k| < B` for all `k`
    (with `B > 0`), then `f k = 0` for every `k`. -/
theorem polyEval_eq_zero_imp_all_zero (B : Int) (hB : 0 < B) :
    ∀ (n : Nat) (f : Fin n → Int),
      (∀ k, -B < f k ∧ f k < B) →
      polyEval B n f = 0 →
      ∀ k, f k = 0
  | 0, _, _, _, k => Fin.elim0 k
  | n + 1, f, hBound, hEval, k => by
    simp only [polyEval] at hEval
    have h0b := hBound ⟨0, Nat.zero_lt_succ n⟩
    have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
      have hdiv : B ∣ f ⟨0, Nat.zero_lt_succ n⟩ :=
        ⟨-(polyEval B n (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)), by
          rw [Int.mul_neg]
          omega⟩
      rcases hdiv with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_cases hpos : q ≥ 1
        · have : B * q ≥ B * 1 := Int.mul_le_mul_of_nonneg_left hpos (by omega)
          omega
        · by_cases hneg : q ≤ -1
          · have : B * q ≤ B * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
            omega
          · omega
      rw [hq, hq0, Int.mul_zero]
    have hTail : polyEval B n (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = 0 := by
      rw [h0, Int.zero_add] at hEval
      rcases Int.mul_eq_zero.mp hEval with hB0 | hP0
      · omega
      · exact hP0
    have ih := polyEval_eq_zero_imp_all_zero B hB n
      (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j => hBound ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      hTail
    cases k with
    | mk kv hk =>
      cases kv with
      | zero => exact h0
      | succ kv' => exact ih ⟨kv', Nat.lt_of_succ_lt_succ hk⟩

/-- Explicit power sum `∑_{k < n} f k * B^k`. -/
def powSum (B : Int) (n : Nat) (f : Fin n → Int) : Int :=
  sumFinInt n (fun k => f k * B ^ k.val)

theorem polyEval_eq_powSum (B : Int) :
    ∀ (n : Nat) (f : Fin n → Int), polyEval B n f = powSum B n f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [polyEval, powSum]
    rw [polyEval_eq_powSum B n (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)]
    unfold powSum
    have hsplit : ∀ (m : Nat) (g : Fin (m + 1) → Int),
        sumFinInt (m + 1) g = g ⟨0, Nat.zero_lt_succ m⟩ +
          sumFinInt m (fun k => g ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
      intro m
      induction m with
      | zero => intro g; simp [sumFinInt]
      | succ m ihm =>
        intro g
        change sumFinInt (m + 1) (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) + g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
          g ⟨0, Nat.zero_lt_succ (m + 1)⟩ +
            (sumFinInt m (fun k => g ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩) +
              g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
        rw [ihm (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩), Int.add_assoc]
    rw [hsplit n (fun k => f k * B ^ k.val)]
    simp only [Int.pow_zero, Int.mul_one]
    have hmul : B * sumFinInt n (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ * B ^ k.val) =
        sumFinInt n (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ * B ^ (k.val + 1)) := by
      rw [← sumFinInt_mul_left n B]
      apply sumFinInt_congr
      intro k
      rw [Int.pow_succ, Int.mul_comm B, Int.mul_assoc]
    rw [hmul]

theorem powSum_eq_zero_imp_all_zero (B : Int) (hB : 0 < B) (n : Nat) (f : Fin n → Int)
    (hBound : ∀ k, -B < f k ∧ f k < B) (hSum : powSum B n f = 0) :
    ∀ k, f k = 0 := by
  apply polyEval_eq_zero_imp_all_zero B hB n f hBound
  rw [polyEval_eq_powSum]
  exact hSum

/-! ## Section 4: Concrete AxionProofs WR1 `<4x4x4 : 48>` Bilinear Tables & Kernel Proof -/

def wr1U_arr : Array (Array Int) := #[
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

def wr1V_arr : Array (Array Int) := #[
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

def wr1W_arr : Array (Array Int) := #[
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

/-- Safe 2D array entry accessor with default `0`. -/
def matGet (M : Array (Array Int)) (r c : Nat) : Int :=
  (M.getD r #[]).getD c 0

/-- Concrete AxionProofs WR1 `<4x4x4 : 48>` bilinear scheme (`scalePow = 2`, factor `4`). -/
def wr1Scheme : BilinearScheme 48 where
  scalePow := 2
  u := fun m a b => matGet wr1U_arr m.val (a.val * 4 + b.val)
  v := fun m c d => matGet wr1V_arr m.val (c.val * 4 + d.val)
  w := fun i j m => matGet wr1W_arr (i.val * 4 + j.val) m.val

/-- Evaluates the concrete 48-multiplication WR1 scheme over any commutative ring `R`. -/
def evalWR1_48 {R : Type} (CR : CommRing R) (A B : Mat4 R) : Mat4 R :=
  evalScheme CR wr1Scheme A B

/-- Evaluates the concrete 48-multiplication WR1 scheme over `Int`. -/
abbrev evalWR1_48_Int (A B : Mat4 Int) : Mat4 Int := evalWR1_48 intRing A B

/-- Evaluates the concrete 48-multiplication WR1 scheme over any dyadic ring `R` (unscaled). -/
def evalWR1_48_Dyadic {R : Type} (DR : DyadicRing R) (A B : Mat4 R) : Mat4 R :=
  evalSchemeDyadic DR wr1Scheme A B

-- Balanced base `B = 1024` polynomial compression for kernel verification of all 4096 Brent equations.
private def BASE : Int := 1024
private def BASE16 : Int := BASE ^ 16

private def horner16 (B : Int) (f : Fin 16 → Int) : Int :=
  polyEval B 16 f

private def wr1U_poly (m : Fin 48) : Int :=
  horner16 BASE (fun a => matGet wr1U_arr m.val a.val)

private def wr1V_poly (m : Fin 48) : Int :=
  horner16 BASE16 (fun b => matGet wr1V_arr m.val b.val)

private def wr1_lhs_poly (c : Fin 16) : Int :=
  sumFinInt 48 (fun m => matGet wr1W_arr c.val m.val * wr1U_poly m * wr1V_poly m)

private def wr1_rhs_poly (c : Fin 16) : Int :=
  let i := c.val / 4
  let j := c.val % 4
  4 * sumFinInt 4 (fun k => BASE ^ (i * 4 + k.val) * BASE16 ^ (k.val * 4 + j))

section PolyCheck
set_option maxRecDepth 8192
private theorem wr1_poly_check_0  : wr1_lhs_poly 0  = wr1_rhs_poly 0  := by decide
private theorem wr1_poly_check_1  : wr1_lhs_poly 1  = wr1_rhs_poly 1  := by decide
private theorem wr1_poly_check_2  : wr1_lhs_poly 2  = wr1_rhs_poly 2  := by decide
private theorem wr1_poly_check_3  : wr1_lhs_poly 3  = wr1_rhs_poly 3  := by decide
private theorem wr1_poly_check_4  : wr1_lhs_poly 4  = wr1_rhs_poly 4  := by decide
private theorem wr1_poly_check_5  : wr1_lhs_poly 5  = wr1_rhs_poly 5  := by decide
private theorem wr1_poly_check_6  : wr1_lhs_poly 6  = wr1_rhs_poly 6  := by decide
private theorem wr1_poly_check_7  : wr1_lhs_poly 7  = wr1_rhs_poly 7  := by decide
private theorem wr1_poly_check_8  : wr1_lhs_poly 8  = wr1_rhs_poly 8  := by decide
private theorem wr1_poly_check_9  : wr1_lhs_poly 9  = wr1_rhs_poly 9  := by decide
private theorem wr1_poly_check_10 : wr1_lhs_poly 10 = wr1_rhs_poly 10 := by decide
private theorem wr1_poly_check_11 : wr1_lhs_poly 11 = wr1_rhs_poly 11 := by decide
private theorem wr1_poly_check_12 : wr1_lhs_poly 12 = wr1_rhs_poly 12 := by decide
private theorem wr1_poly_check_13 : wr1_lhs_poly 13 = wr1_rhs_poly 13 := by decide
private theorem wr1_poly_check_14 : wr1_lhs_poly 14 = wr1_rhs_poly 14 := by decide
private theorem wr1_poly_check_15 : wr1_lhs_poly 15 = wr1_rhs_poly 15 := by decide

private theorem wr1_poly_check : ∀ c : Fin 16, wr1_lhs_poly c = wr1_rhs_poly c
  | ⟨0, _⟩  => wr1_poly_check_0
  | ⟨1, _⟩  => wr1_poly_check_1
  | ⟨2, _⟩  => wr1_poly_check_2
  | ⟨3, _⟩  => wr1_poly_check_3
  | ⟨4, _⟩  => wr1_poly_check_4
  | ⟨5, _⟩  => wr1_poly_check_5
  | ⟨6, _⟩  => wr1_poly_check_6
  | ⟨7, _⟩  => wr1_poly_check_7
  | ⟨8, _⟩  => wr1_poly_check_8
  | ⟨9, _⟩  => wr1_poly_check_9
  | ⟨10, _⟩ => wr1_poly_check_10
  | ⟨11, _⟩ => wr1_poly_check_11
  | ⟨12, _⟩ => wr1_poly_check_12
  | ⟨13, _⟩ => wr1_poly_check_13
  | ⟨14, _⟩ => wr1_poly_check_14
  | ⟨15, _⟩ => wr1_poly_check_15
  | ⟨n + 16, h⟩ => absurd h (by omega)
end PolyCheck

/-- Every entry of `wr1U_arr`, `wr1V_arr`, `wr1W_arr` lies in `[-2, 2]`. -/
theorem wr1U_coeff_bound : ∀ m : Fin 48, ∀ a : Fin 16,
    -2 ≤ matGet wr1U_arr m.val a.val ∧ matGet wr1U_arr m.val a.val ≤ 2 := by
  decide

theorem wr1V_coeff_bound : ∀ m : Fin 48, ∀ b : Fin 16,
    -2 ≤ matGet wr1V_arr m.val b.val ∧ matGet wr1V_arr m.val b.val ≤ 2 := by
  decide

theorem wr1W_coeff_bound : ∀ c : Fin 16, ∀ m : Fin 48,
    -2 ≤ matGet wr1W_arr c.val m.val ∧ matGet wr1W_arr c.val m.val ≤ 2 := by
  decide

private theorem sumFinInt_bound (n : Nat) (M : Int) (f : Fin n → Int)
    (h : ∀ k, -M ≤ f k ∧ f k ≤ M) :
    -(n : Int) * M ≤ sumFinInt n f ∧ sumFinInt n f ≤ (n : Int) * M := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    have h1 := ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (fun k => h _)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    simp only [sumFinInt]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast]
    constructor
    · have : -((n : Int) + 1) * M = -(n : Int) * M + (-M) := by
        rw [Int.neg_mul, Int.add_mul, Int.one_mul, Int.neg_add, Int.neg_mul]
      omega
    · have : ((n : Int) + 1) * M = (n : Int) * M + M := by
        rw [Int.add_mul, Int.one_mul]
      omega

private theorem prod3_bound (x y z : Int)
    (hx : -2 ≤ x ∧ x ≤ 2) (hy : -2 ≤ y ∧ y ≤ 2) (hz : -2 ≤ z ∧ z ≤ 2) :
    -8 ≤ x * y * z ∧ x * y * z ≤ 8 := by
  have hxy : -4 ≤ x * y ∧ x * y ≤ 4 := by
    have : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  have : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem sumFinInt_add_split (m k : Nat) (g : Fin (m + k) → Int) :
    sumFinInt (m + k) g =
      sumFinInt m (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m k)⟩) +
      sumFinInt k (fun j => g ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction k with
  | zero => simp [sumFinInt]
  | succ k ih =>
    change sumFinInt (m + k) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨m + k, Nat.lt_succ_self (m + k)⟩ =
      sumFinInt m (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m (k + 1))⟩) +
        (sumFinInt k (fun j => g ⟨m + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt m)⟩) +
          g ⟨m + k, Nat.lt_succ_self (m + k)⟩)
    rw [ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.add_assoc]

private theorem sumFinInt_cast {m n : Nat} (h : m = n) (g : Fin n → Int) :
    sumFinInt n g = sumFinInt m (fun i => g ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem powSum_256_eq_double_sum (f : Fin 16 → Fin 16 → Int) :
    powSum BASE 256 (fun idx => f ⟨idx.val % 16, Nat.mod_lt _ (by omega)⟩
                                  ⟨idx.val / 16, Nat.div_lt_of_lt_mul idx.isLt⟩) =
    sumFinInt 16 (fun b => sumFinInt 16 (fun a => f a b * BASE ^ (a.val + 16 * b.val))) := by
  have hgen : ∀ (q : Nat) (hq : q ≤ 16),
      sumFinInt (q * 16) (fun idx =>
        f ⟨idx.val % 16, Nat.mod_lt _ (by omega)⟩
          ⟨idx.val / 16, by omega⟩ * BASE ^ idx.val) =
      sumFinInt q (fun b => sumFinInt 16 (fun a =>
        f a ⟨b.val, by omega⟩ * BASE ^ (a.val + 16 * b.val))) := by
    intro q hq
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [sumFinInt_cast (show q * 16 + 16 = (q + 1) * 16 by omega)]
      rw [sumFinInt_add_split (q * 16) 16]
      rw [ih (by omega)]
      change (sumFinInt q (fun b => sumFinInt 16 (fun a => f a ⟨b.val, by omega⟩ * BASE ^ (a.val + 16 * b.val)))) +
          sumFinInt 16 (fun a => f ⟨(q * 16 + a.val) % 16, Nat.mod_lt _ (by omega)⟩ ⟨(q * 16 + a.val) / 16, by omega⟩ * BASE ^ (q * 16 + a.val)) =
        (sumFinInt q (fun b => sumFinInt 16 (fun a => f a ⟨b.val, by omega⟩ * BASE ^ (a.val + 16 * b.val)))) +
          sumFinInt 16 (fun a => f a ⟨q, by omega⟩ * BASE ^ (a.val + 16 * q))
      apply congrArg (fun x => _ + x)
      apply sumFinInt_congr; intro a
      have hmod : (q * 16 + a.val) % 16 = a.val := by omega
      have hdiv : (q * 16 + a.val) / 16 = q := by omega
      have hpow : q * 16 + a.val = a.val + 16 * q := by omega
      have haEq : (⟨(q * 16 + a.val) % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = a := Fin.ext hmod
      have hqEq : (⟨(q * 16 + a.val) / 16, by omega⟩ : Fin 16) = ⟨q, by omega⟩ := Fin.ext hdiv
      rw [haEq, hqEq, hpow]
  exact hgen 16 (Nat.le_refl 16)

private theorem wr1_lhs_poly_expand (c : Fin 16) :
    wr1_lhs_poly c =
      sumFinInt 16 (fun b => sumFinInt 16 (fun a =>
        sumFinInt 48 (fun m =>
          matGet wr1W_arr c.val m.val * matGet wr1U_arr m.val a.val * matGet wr1V_arr m.val b.val) *
        BASE ^ (a.val + 16 * b.val))) := by
  unfold wr1_lhs_poly wr1U_poly wr1V_poly horner16
  have h1 : ∀ m : Fin 48,
      matGet wr1W_arr c.val m.val *
        polyEval BASE 16 (fun a => matGet wr1U_arr m.val a.val) *
        polyEval BASE16 16 (fun b => matGet wr1V_arr m.val b.val) =
      sumFinInt 16 (fun b => sumFinInt 16 (fun a =>
        (matGet wr1W_arr c.val m.val * matGet wr1U_arr m.val a.val * matGet wr1V_arr m.val b.val) *
        BASE ^ (a.val + 16 * b.val))) := by
    intro m
    rw [polyEval_eq_powSum, polyEval_eq_powSum]
    unfold powSum
    rw [← sumFinInt_mul_left 16 (matGet wr1W_arr c.val m.val *
          sumFinInt 16 (fun a => matGet wr1U_arr m.val a.val * BASE ^ a.val))]
    apply sumFinInt_congr; intro b
    rw [Int.mul_assoc, Int.mul_comm (sumFinInt 16 _), ← Int.mul_assoc,
        ← sumFinInt_mul_left 16 (matGet wr1W_arr c.val m.val * (matGet wr1V_arr m.val b.val * BASE16 ^ b.val))]
    apply sumFinInt_congr; intro a
    simp only [BASE16]
    have hpow : BASE ^ (a.val + 16 * b.val) = BASE ^ a.val * (BASE ^ 16) ^ b.val := by
      rw [Int.pow_add, ← Int.pow_mul]
    rw [hpow]
    ac_rfl
  rw [sumFinInt_congr h1]
  rw [sumFinInt_swap 48 16]
  apply sumFinInt_congr; intro b
  rw [sumFinInt_swap 48 16]
  apply sumFinInt_congr; intro a
  rw [sumFinInt_mul_right 48]

private def kron16 (c a b : Fin 16) : Int :=
  if c.val / 4 = a.val / 4 ∧ a.val % 4 = b.val / 4 ∧ c.val % 4 = b.val % 4 then 1 else 0

private theorem wr1_rhs_poly_expand (c : Fin 16) :
    wr1_rhs_poly c =
      sumFinInt 16 (fun b => sumFinInt 16 (fun a =>
        (4 * kron16 c a b) * BASE ^ (a.val + 16 * b.val))) := by
  unfold wr1_rhs_poly
  dsimp only
  let j : Fin 4 := ⟨c.val % 4, Nat.mod_lt _ (by omega)⟩
  have hpowEq : ∀ k : Fin 4,
      BASE ^ (c.val / 4 * 4 + k.val) * BASE16 ^ (k.val * 4 + c.val % 4) =
      BASE ^ (c.val / 4 * 4 + k.val + 16 * (k.val * 4 + c.val % 4)) := by
    intro k; simp only [BASE16]; rw [← Int.pow_mul, ← Int.pow_add]
  rw [sumFinInt_congr hpowEq]
  have hinner : ∀ b : Fin 16,
      sumFinInt 16 (fun a => (4 * kron16 c a b) * BASE ^ (a.val + 16 * b.val)) =
      if b.val % 4 = c.val % 4 then
        4 * BASE ^ (c.val / 4 * 4 + b.val / 4 + 16 * b.val)
      else 0 := by
    intro b
    by_cases hbj : b.val % 4 = c.val % 4
    · simp only [hbj, ↓reduceIte]
      let aTarget : Fin 16 := ⟨c.val / 4 * 4 + b.val / 4, by omega⟩
      have hcongr : ∀ a : Fin 16,
          (4 * kron16 c a b) * BASE ^ (a.val + 16 * b.val) =
          if a = aTarget then 4 * BASE ^ (c.val / 4 * 4 + b.val / 4 + 16 * b.val) else 0 := by
        intro a
        unfold kron16
        by_cases ha : a = aTarget
        · subst ha
          have h1 : (c.val / 4 * 4 + b.val / 4) / 4 = c.val / 4 := by omega
          have h2 : (c.val / 4 * 4 + b.val / 4) % 4 = b.val / 4 := by omega
          simp [aTarget, h1, h2, hbj]
        · have hne : ¬(c.val / 4 = a.val / 4 ∧ a.val % 4 = b.val / 4 ∧ c.val % 4 = b.val % 4) := by
            intro ⟨h1, h2, _⟩
            apply ha
            apply Fin.ext
            show a.val = c.val / 4 * 4 + b.val / 4
            omega
          simp [ha, hne]
      rw [sumFinInt_congr hcongr, sumFinInt_single aTarget]
    · simp only [hbj, ↓reduceIte]
      rw [sumFinInt_congr (g := fun _ => 0)]
      · exact sumFinInt_zero 16
      · intro a; unfold kron16
        have hne : c.val % 4 ≠ b.val % 4 := fun h => hbj h.symm
        simp [hne]
  rw [sumFinInt_congr hinner]
  rw [← sumFinInt_mul_left 4 4]
  have hfold : ∀ (m : Nat) (hm : m ≤ 4),
      sumFinInt (m * 4) (fun b =>
        if b.val % 4 = c.val % 4 then
          4 * BASE ^ (c.val / 4 * 4 + b.val / 4 + 16 * b.val)
        else 0) =
      sumFinInt m (fun k => 4 * BASE ^ (c.val / 4 * 4 + k.val + 16 * (k.val * 4 + c.val % 4))) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sumFinInt_cast (show m * 4 + 4 = (m + 1) * 4 by omega)]
      rw [sumFinInt_add_split (m * 4) 4]
      rw [ih (by omega)]
      change (sumFinInt m (fun k => 4 * BASE ^ (c.val / 4 * 4 + k.val + 16 * (k.val * 4 + c.val % 4)))) +
          sumFinInt 4 (fun r => if (m * 4 + r.val) % 4 = c.val % 4 then
            4 * BASE ^ (c.val / 4 * 4 + (m * 4 + r.val) / 4 + 16 * (m * 4 + r.val)) else 0) =
        (sumFinInt m (fun k => 4 * BASE ^ (c.val / 4 * 4 + k.val + 16 * (k.val * 4 + c.val % 4)))) +
          4 * BASE ^ (c.val / 4 * 4 + m + 16 * (m * 4 + c.val % 4))
      apply congrArg (fun x => _ + x)
      have hc : ∀ r : Fin 4,
          (if (m * 4 + r.val) % 4 = c.val % 4 then
            4 * BASE ^ (c.val / 4 * 4 + (m * 4 + r.val) / 4 + 16 * (m * 4 + r.val))
          else 0) =
          if r = j then 4 * BASE ^ (c.val / 4 * 4 + m + 16 * (m * 4 + c.val % 4)) else 0 := by
        intro r
        by_cases hrj : r = j
        · subst hrj
          have h1 : (m * 4 + c.val % 4) % 4 = c.val % 4 := by omega
          have h2 : (m * 4 + c.val % 4) / 4 = m := by omega
          simp only [j, h1, h2, ↓reduceIte]
        · have hne : (m * 4 + r.val) % 4 ≠ c.val % 4 := by
            intro h; apply hrj; apply Fin.ext; show r.val = c.val % 4; omega
          simp only [hrj, hne, ↓reduceIte]
      rw [sumFinInt_congr hc, sumFinInt_single j]
  exact (hfold 4 (Nat.le_refl 4)).symm

/-- Kernel-verified proof of all `4^6 = 4096` Brent tensor equations for AxionProofs WR1 `<4x4x4 : 48>`. -/
theorem wr1_satisfies_brent : SatisfiesBrent wr1Scheme := by
  intro i j a b c d
  let cIdx : Fin 16 := ⟨i.val * 4 + j.val, by omega⟩
  let aIdx : Fin 16 := ⟨a.val * 4 + b.val, by omega⟩
  let bIdx : Fin 16 := ⟨c.val * 4 + d.val, by omega⟩
  let diff : Fin 16 → Fin 16 → Int := fun a' b' =>
    sumFinInt 48 (fun m =>
      matGet wr1W_arr cIdx.val m.val * matGet wr1U_arr m.val a'.val * matGet wr1V_arr m.val b'.val) -
    4 * kron16 cIdx a' b'
  have hDiffBound : ∀ idx : Fin 256,
      -BASE < diff ⟨idx.val % 16, Nat.mod_lt _ (by omega)⟩ ⟨idx.val / 16, Nat.div_lt_of_lt_mul idx.isLt⟩ ∧
      diff ⟨idx.val % 16, Nat.mod_lt _ (by omega)⟩ ⟨idx.val / 16, Nat.div_lt_of_lt_mul idx.isLt⟩ < BASE := by
    intro idx
    let a' : Fin 16 := ⟨idx.val % 16, Nat.mod_lt _ (by omega)⟩
    let b' : Fin 16 := ⟨idx.val / 16, Nat.div_lt_of_lt_mul idx.isLt⟩
    have hsum := sumFinInt_bound 48 8 (fun m =>
        matGet wr1W_arr cIdx.val m.val * matGet wr1U_arr m.val a'.val * matGet wr1V_arr m.val b'.val)
      (fun m => prod3_bound _ _ _ (wr1W_coeff_bound cIdx m) (wr1U_coeff_bound m a') (wr1V_coeff_bound m b'))
    have hk : 0 ≤ kron16 cIdx a' b' ∧ kron16 cIdx a' b' ≤ 1 := by
      unfold kron16; split <;> omega
    dsimp only [a', b'] at hsum hk
    dsimp only [diff]
    unfold BASE
    exact ⟨by omega, by omega⟩
  have hDiffSum : powSum BASE 256 (fun idx =>
      diff ⟨idx.val % 16, Nat.mod_lt _ (by omega)⟩ ⟨idx.val / 16, Nat.div_lt_of_lt_mul idx.isLt⟩) = 0 := by
    rw [powSum_256_eq_double_sum diff]
    have hsub :
        sumFinInt 16 (fun b' => sumFinInt 16 (fun a' => diff a' b' * BASE ^ (a'.val + 16 * b'.val))) =
        wr1_lhs_poly cIdx - wr1_rhs_poly cIdx := by
      rw [wr1_lhs_poly_expand cIdx, wr1_rhs_poly_expand cIdx]
      rw [← sumFinInt_sub 16]
      apply sumFinInt_congr; intro b'
      rw [← sumFinInt_sub 16]
      apply sumFinInt_congr; intro a'
      simp only [diff, Int.sub_mul]
    rw [hsub, wr1_poly_check cIdx, Int.sub_self]
  have hAllZero := powSum_eq_zero_imp_all_zero BASE (by unfold BASE; omega) 256 _ hDiffBound hDiffSum
  let target : Fin 256 := ⟨aIdx.val + 16 * bIdx.val, by omega⟩
  have hZero := hAllZero target
  have hmod : target.val % 16 = aIdx.val := by dsimp only [target]; omega
  have hdiv : target.val / 16 = bIdx.val := by dsimp only [target]; omega
  have haEq : (⟨target.val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = aIdx := Fin.ext hmod
  have hbEq : (⟨target.val / 16, Nat.div_lt_of_lt_mul target.isLt⟩ : Fin 16) = bIdx := Fin.ext hdiv
  rw [haEq, hbEq] at hZero
  have hkEq : kron16 cIdx aIdx bIdx = kron4 i j a b c d := by
    unfold kron16 kron4
    have hc1 : cIdx.val / 4 = i.val := by dsimp only [cIdx]; omega
    have hc2 : cIdx.val % 4 = j.val := by dsimp only [cIdx]; omega
    have ha1 : aIdx.val / 4 = a.val := by dsimp only [aIdx]; omega
    have ha2 : aIdx.val % 4 = b.val := by dsimp only [aIdx]; omega
    have hb1 : bIdx.val / 4 = c.val := by dsimp only [bIdx]; omega
    have hb2 : bIdx.val % 4 = d.val := by dsimp only [bIdx]; omega
    rw [hc1, hc2, ha1, ha2, hb1, hb2]
    have hiff : (i.val = a.val ∧ b.val = c.val ∧ j.val = d.val) ↔ (i = a ∧ b = c ∧ j = d) := by
      constructor
      · intro ⟨h1, h2, h3⟩; exact ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3⟩
      · intro ⟨h1, h2, h3⟩; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2, congrArg Fin.val h3⟩
    by_cases h : i = a ∧ b = c ∧ j = d
    · simp [h]
    · have h' : ¬(i.val = a.val ∧ b.val = c.val ∧ j.val = d.val) := fun x => h (hiff.mp x)
      simp [h, h']
  have hbrentEq : brentCoeff wr1Scheme i j a b c d =
      sumFinInt 48 (fun m =>
        matGet wr1W_arr cIdx.val m.val * matGet wr1U_arr m.val aIdx.val * matGet wr1V_arr m.val bIdx.val) := rfl
  simp only [diff] at hZero
  rw [hbrentEq, ← hkEq]
  have : ((2 ^ wr1Scheme.scalePow : Nat) : Int) = 4 := rfl
  rw [this]
  omega

/-! ## Section 5: Universal Commutative-Ring Soundness & Algebraic Structural Laws -/

/-- Exact 4x4 48-multiplication ring identity over ANY commutative ring `R`. -/
theorem wr1_48_eq_scaled_std_comm_ring {R : Type} (CR : CommRing R) (A B : Mat4 R) (i j : Fin 4) :
    evalWR1_48 CR A B i j = zsmul CR 4 (matmul4Std CR A B i j) :=
  brent_implies_evalScheme_eq_scaled_std CR wr1Scheme wr1_satisfies_brent A B i j

/-- Exact unscaled 4x4 48-multiplication identity over ANY dyadic commutative ring (`2 * half = 1`). -/
theorem wr1_48_eq_std_dyadic_ring {R : Type} (DR : DyadicRing R) (A B : Mat4 R) (i j : Fin 4) :
    evalWR1_48_Dyadic DR A B i j = matmul4Std DR.toCommRing A B i j :=
  brent_implies_evalSchemeDyadic_eq_std DR wr1Scheme wr1_satisfies_brent A B i j

/-- Exact 4x4 48-multiplication identity over `Int`. -/
theorem wr1_48_eq_scaled_std_int (A B : Mat4 Int) (i j : Fin 4) :
    evalWR1_48_Int A B i j = 4 * matmul4StdInt A B i j :=
  wr1_48_eq_scaled_std_comm_ring intRing A B i j

/-- Exact unscaled 4x4 48-multiplication identity over `ZMod 17` (`Fin 17`). -/
theorem wr1_48_eq_std_zmod17 (A B : Mat4 (Fin 17)) (i j : Fin 4) :
    evalWR1_48_Dyadic zmod17DyadicRing A B i j =
      matmul4Std zmod17DyadicRing.toCommRing A B i j :=
  wr1_48_eq_std_dyadic_ring zmod17DyadicRing A B i j

/-- Explicit entry-for-entry conjunction across all 16 output entries `(0,0)..(3,3)` over `Int`. -/
theorem wr1_48_all_16_entries_int (A B : Mat4 Int) :
    evalWR1_48_Int A B 0 0 = 4 * matmul4StdInt A B 0 0 ∧
    evalWR1_48_Int A B 0 1 = 4 * matmul4StdInt A B 0 1 ∧
    evalWR1_48_Int A B 0 2 = 4 * matmul4StdInt A B 0 2 ∧
    evalWR1_48_Int A B 0 3 = 4 * matmul4StdInt A B 0 3 ∧
    evalWR1_48_Int A B 1 0 = 4 * matmul4StdInt A B 1 0 ∧
    evalWR1_48_Int A B 1 1 = 4 * matmul4StdInt A B 1 1 ∧
    evalWR1_48_Int A B 1 2 = 4 * matmul4StdInt A B 1 2 ∧
    evalWR1_48_Int A B 1 3 = 4 * matmul4StdInt A B 1 3 ∧
    evalWR1_48_Int A B 2 0 = 4 * matmul4StdInt A B 2 0 ∧
    evalWR1_48_Int A B 2 1 = 4 * matmul4StdInt A B 2 1 ∧
    evalWR1_48_Int A B 2 2 = 4 * matmul4StdInt A B 2 2 ∧
    evalWR1_48_Int A B 2 3 = 4 * matmul4StdInt A B 2 3 ∧
    evalWR1_48_Int A B 3 0 = 4 * matmul4StdInt A B 3 0 ∧
    evalWR1_48_Int A B 3 1 = 4 * matmul4StdInt A B 3 1 ∧
    evalWR1_48_Int A B 3 2 = 4 * matmul4StdInt A B 3 2 ∧
    evalWR1_48_Int A B 3 3 = 4 * matmul4StdInt A B 3 3 :=
  ⟨wr1_48_eq_scaled_std_int A B 0 0, wr1_48_eq_scaled_std_int A B 0 1,
   wr1_48_eq_scaled_std_int A B 0 2, wr1_48_eq_scaled_std_int A B 0 3,
   wr1_48_eq_scaled_std_int A B 1 0, wr1_48_eq_scaled_std_int A B 1 1,
   wr1_48_eq_scaled_std_int A B 1 2, wr1_48_eq_scaled_std_int A B 1 3,
   wr1_48_eq_scaled_std_int A B 2 0, wr1_48_eq_scaled_std_int A B 2 1,
   wr1_48_eq_scaled_std_int A B 2 2, wr1_48_eq_scaled_std_int A B 2 3,
   wr1_48_eq_scaled_std_int A B 3 0, wr1_48_eq_scaled_std_int A B 3 1,
   wr1_48_eq_scaled_std_int A B 3 2, wr1_48_eq_scaled_std_int A B 3 3⟩

theorem wr1_48_zero_left {R : Type} (CR : CommRing R) (B : Mat4 R) (i j : Fin 4) :
    evalWR1_48 CR (matZero CR) B i j = CR.zero := by
  rw [wr1_48_eq_scaled_std_comm_ring, matmul4Std_zero_left]
  exact mul_zero CR (CR.intCast 4)

theorem wr1_48_zero_right {R : Type} (CR : CommRing R) (A : Mat4 R) (i j : Fin 4) :
    evalWR1_48 CR A (matZero CR) i j = CR.zero := by
  rw [wr1_48_eq_scaled_std_comm_ring, matmul4Std_zero_right]
  exact mul_zero CR (CR.intCast 4)

theorem wr1_48_id_left_dyadic {R : Type} (DR : DyadicRing R) (B : Mat4 R) (i j : Fin 4) :
    evalWR1_48_Dyadic DR (matId DR.toCommRing) B i j = B i j := by
  rw [wr1_48_eq_std_dyadic_ring, matmul4Std_id_left]

theorem wr1_48_id_right_dyadic {R : Type} (DR : DyadicRing R) (A : Mat4 R) (i j : Fin 4) :
    evalWR1_48_Dyadic DR A (matId DR.toCommRing) i j = A i j := by
  rw [wr1_48_eq_std_dyadic_ring, matmul4Std_id_right]

theorem wr1_48_add_left_comm_ring {R : Type} (CR : CommRing R) (A₁ A₂ B : Mat4 R) (i j : Fin 4) :
    evalWR1_48 CR (matAdd CR A₁ A₂) B i j =
      CR.add (evalWR1_48 CR A₁ B i j) (evalWR1_48 CR A₂ B i j) := by
  rw [wr1_48_eq_scaled_std_comm_ring, wr1_48_eq_scaled_std_comm_ring,
      wr1_48_eq_scaled_std_comm_ring, matmul4Std_add_left, zsmul_add_right]

theorem wr1_48_add_right_comm_ring {R : Type} (CR : CommRing R) (A B₁ B₂ : Mat4 R) (i j : Fin 4) :
    evalWR1_48 CR A (matAdd CR B₁ B₂) i j =
      CR.add (evalWR1_48 CR A B₁ i j) (evalWR1_48 CR A B₂ i j) := by
  rw [wr1_48_eq_scaled_std_comm_ring, wr1_48_eq_scaled_std_comm_ring,
      wr1_48_eq_scaled_std_comm_ring, matmul4Std_add_right, zsmul_add_right]

theorem wr1_48_assoc_dyadic {R : Type} (DR : DyadicRing R) (A B C : Mat4 R) (i j : Fin 4) :
    evalWR1_48_Dyadic DR (evalWR1_48_Dyadic DR A B) C i j =
      evalWR1_48_Dyadic DR A (evalWR1_48_Dyadic DR B C) i j := by
  have hAB : evalWR1_48_Dyadic DR A B = matmul4Std DR.toCommRing A B := by
    funext r c; exact wr1_48_eq_std_dyadic_ring DR A B r c
  have hBC : evalWR1_48_Dyadic DR B C = matmul4Std DR.toCommRing B C := by
    funext r c; exact wr1_48_eq_std_dyadic_ring DR B C r c
  rw [wr1_48_eq_std_dyadic_ring, wr1_48_eq_std_dyadic_ring, hAB, hBC]
  exact matmul4Std_assoc DR.toCommRing A B C i j

/-! ## Section 6: Executable `rfl` / `decide` Concrete Witness Matrices -/

section WitnessesAndNegControls
set_option maxRecDepth 16384

/-- Helper to build a `Mat4 Int` from a 4x4 array literal. -/
def mat4OfArray (M : Array (Array Int)) : Mat4 Int :=
  fun i j => matGet M i.val j.val

def witnessDenseA : Mat4 Int := mat4OfArray #[
  #[ 3, -2,  5,  1],
  #[-4,  7,  0, -3],
  #[ 2,  1, -6,  4],
  #[-1,  5,  2, -8]
]

def witnessDenseB : Mat4 Int := mat4OfArray #[
  #[ 1,  4, -2,  3],
  #[-5,  2,  6, -1],
  #[ 7, -3,  1,  5],
  #[ 0,  8, -4,  2]
]

/-- Cyclic shift permutation matrix (`(i, (i+1) mod 4) = 1`). -/
def witnessPermCyc : Mat4 Int :=
  fun i j => if (i.val + 1) % 4 = j.val then 1 else 0

/-- Strictly upper-triangular nilpotent matrix (`N^4 = 0`). -/
def witnessNilpotent : Mat4 Int := mat4OfArray #[
  #[0, 2, -3,  5],
  #[0, 0,  4, -1],
  #[0, 0,  0,  7],
  #[0, 0,  0,  0]
]

/-- Concrete 4x4 matrices over `ZMod 17` (`Fin 17`). -/
def witnessZ17A : Mat4 (Fin 17) :=
  fun i j => ⟨(3 * i.val + 5 * j.val + 1) % 17, Nat.mod_lt _ (by omega)⟩

def witnessZ17B : Mat4 (Fin 17) :=
  fun i j => ⟨(7 * i.val + 2 * j.val + 4) % 17, Nat.mod_lt _ (by omega)⟩

/-- Witness 1 (`decide`): Dense signed 4x4 `Int` matrices match across all 16 entries. -/
theorem witness_dense_int_exact :
    (∀ i j : Fin 4, evalWR1_48_Int witnessDenseA witnessDenseB i j =
      4 * matmul4StdInt witnessDenseA witnessDenseB i j) ∧
    evalWR1_48_Int witnessDenseA witnessDenseB 0 0 = 192 ∧
    evalWR1_48_Int witnessDenseA witnessDenseB 3 3 = -56 := by
  decide

/-- Witness 2 (`decide`): Cyclic permutation matrix times dense matrix matches across all 16 entries. -/
theorem witness_perm_cyc_int_exact :
    ∀ i j : Fin 4, evalWR1_48_Int witnessPermCyc witnessDenseA i j =
      4 * matmul4StdInt witnessPermCyc witnessDenseA i j := by
  decide

/-- Witness 3 (`decide`): Nilpotent strictly upper-triangular matrix square matches across all 16 entries. -/
theorem witness_nilpotent_int_exact :
    (∀ i j : Fin 4, evalWR1_48_Int witnessNilpotent witnessNilpotent i j =
      4 * matmul4StdInt witnessNilpotent witnessNilpotent i j) ∧
    evalWR1_48_Int witnessNilpotent witnessNilpotent 0 2 = 32 ∧
    evalWR1_48_Int witnessNilpotent witnessNilpotent 0 3 = -92 ∧
    evalWR1_48_Int witnessNilpotent witnessNilpotent 2 0 = 0 := by
  decide

/-- Witness 4 (`decide`): Unscaled `ZMod 17` (`DyadicRing`) exactness across all 16 entries. -/
theorem witness_zmod17_dyadic_exact :
    ∀ i j : Fin 4, evalWR1_48_Dyadic zmod17DyadicRing witnessZ17A witnessZ17B i j =
      matmul4Std zmod17DyadicRing.toCommRing witnessZ17A witnessZ17B i j := by
  decide

/-- Witness 5 (`rfl`): Basis matrix product `E_{0,1} * E_{1,2}` gives exact scaled `4` at `(0, 2)` by `rfl`. -/
theorem witness_basis_e01_e12_rfl :
    evalWR1_48_Int (matBasis intRing 0 1) (matBasis intRing 1 2) 0 2 = 4 := by
  rfl

/-- Witness 6 (`decide`): Multiplication-count advantage `48 < 49 < 64` (25% fewer products than standard). -/
theorem witness_rank_advantage :
    48 < 7 * 7 ∧ 7 * 7 < 4 * 4 * 4 ∧ 64 - 48 = 16 ∧ 48 * 4 = 192 ∧ 192 < 256 := by
  decide

/-! ## Section 7: Negative-Control Perturbation Refutations (`¬ ...`) -/

/-- Buggy Variant 1: Drop multiplication term `m = 0` (zero out column `0` of `W`). -/
def wr1BuggyDropM0 : BilinearScheme 48 where
  scalePow := 2
  u := wr1Scheme.u
  v := wr1Scheme.v
  w := fun i j m => if m.val = 0 then 0 else wr1Scheme.w i j m

/-- Buggy Variant 2: Flip sign of output recombination entry `W[0, 0, 0]`. -/
def wr1BuggyFlipW000 : BilinearScheme 48 where
  scalePow := 2
  u := wr1Scheme.u
  v := wr1Scheme.v
  w := fun i j m => if i = 0 ∧ j = 0 ∧ m.val = 0 then -wr1Scheme.w i j m else wr1Scheme.w i j m

/-- Buggy Variant 3: Perturb left projection entry `U[0, 0, 0]` by `+1`. -/
def wr1BuggyPerturbU : BilinearScheme 48 where
  scalePow := 2
  u := fun m a b => if m.val = 0 ∧ a = 0 ∧ b = 0 then wr1Scheme.u m a b + 1 else wr1Scheme.u m a b
  v := wr1Scheme.v
  w := wr1Scheme.w

/-- Buggy Variant 4: Perturb right projection entry `V[0, 0, 0]` by `-1`. -/
def wr1BuggyPerturbV : BilinearScheme 48 where
  scalePow := 2
  u := wr1Scheme.u
  v := fun m c d => if m.val = 0 ∧ c = 0 ∧ d = 0 then wr1Scheme.v m c d - 1 else wr1Scheme.v m c d
  w := wr1Scheme.w

/-- Buggy Variant 5: Wrong dyadic scale exponent (`scalePow = 1`, factor `2` instead of `4`). -/
def wr1BuggyScalePow1 : BilinearScheme 48 where
  scalePow := 1
  u := wr1Scheme.u
  v := wr1Scheme.v
  w := wr1Scheme.w

/-- Buggy Variant 6: Swap projection rows `m = 0` and `m = 1` in `U` without swapping `V` or `W`. -/
def wr1BuggySwapU01 : BilinearScheme 48 where
  scalePow := 2
  u := fun m a b =>
    if m.val = 0 then wr1Scheme.u ⟨1, by omega⟩ a b
    else if m.val = 1 then wr1Scheme.u ⟨0, by omega⟩ a b
    else wr1Scheme.u m a b
  v := wr1Scheme.v
  w := wr1Scheme.w

/-- Negative Control 1: Dropping product `m = 0` violates the Brent equations and fails on `E_{0,0} * E_{0,0}`. -/
theorem neg_ctrl_drop_m0_refuted :
    ¬ SatisfiesBrent wr1BuggyDropM0 ∧
    evalScheme intRing wr1BuggyDropM0 (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 ≠
      4 * matmul4StdInt (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 := by
  constructor
  · intro hB
    have h0 := hB 0 0 0 0 0 0
    have hne : brentCoeff wr1BuggyDropM0 0 0 0 0 0 0 ≠ 4 * kron4 0 0 0 0 0 0 := by decide
    exact hne h0
  · decide

/-- Negative Control 2: Flipping the sign of `W[0,0,0]` violates the Brent equations and fails on `E_{0,0} * E_{0,0}`. -/
theorem neg_ctrl_flip_w000_refuted :
    ¬ SatisfiesBrent wr1BuggyFlipW000 ∧
    evalScheme intRing wr1BuggyFlipW000 (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 ≠
      4 * matmul4StdInt (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 := by
  constructor
  · intro hB
    have h0 := hB 0 0 0 0 0 0
    have hne : brentCoeff wr1BuggyFlipW000 0 0 0 0 0 0 ≠ 4 * kron4 0 0 0 0 0 0 := by decide
    exact hne h0
  · decide

/-- Negative Control 3: Perturbing `U[0,0,0]` by `+1` violates the Brent equations and fails on `E_{0,0} * E_{0,0}`. -/
theorem neg_ctrl_perturb_u_refuted :
    ¬ SatisfiesBrent wr1BuggyPerturbU ∧
    evalScheme intRing wr1BuggyPerturbU (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 ≠
      4 * matmul4StdInt (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 := by
  constructor
  · intro hB
    have h0 := hB 0 0 0 0 0 0
    have hne : brentCoeff wr1BuggyPerturbU 0 0 0 0 0 0 ≠ 4 * kron4 0 0 0 0 0 0 := by decide
    exact hne h0
  · decide

/-- Negative Control 4: Perturbing `V[0,0,0]` by `-1` violates the Brent equations and fails on `E_{0,0} * E_{0,0}`. -/
theorem neg_ctrl_perturb_v_refuted :
    ¬ SatisfiesBrent wr1BuggyPerturbV ∧
    evalScheme intRing wr1BuggyPerturbV (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 ≠
      4 * matmul4StdInt (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 := by
  constructor
  · intro hB
    have h0 := hB 0 0 0 0 0 0
    have hne : brentCoeff wr1BuggyPerturbV 0 0 0 0 0 0 ≠ 4 * kron4 0 0 0 0 0 0 := by decide
    exact hne h0
  · decide

/-- Negative Control 5: Wrong scale exponent (`scalePow = 1`) violates the Brent equations and fails on `I_4 * I_4`. -/
theorem neg_ctrl_wrong_scale_pow_refuted :
    ¬ SatisfiesBrent wr1BuggyScalePow1 ∧
    evalScheme intRing wr1BuggyScalePow1 (matId intRing) (matId intRing) 0 0 ≠
      2 * matmul4StdInt (matId intRing) (matId intRing) 0 0 := by
  constructor
  · intro hB
    have h0 := hB 0 0 0 0 0 0
    have hne : brentCoeff wr1BuggyScalePow1 0 0 0 0 0 0 ≠ 2 * kron4 0 0 0 0 0 0 := by decide
    exact hne h0
  · decide

/-- Negative Control 6: Swapping rows `0` and `1` of `U` violates the Brent equations and fails on `E_{0,0} * E_{0,0}`. -/
theorem neg_ctrl_swap_u01_refuted :
    ¬ SatisfiesBrent wr1BuggySwapU01 ∧
    evalScheme intRing wr1BuggySwapU01 (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 ≠
      4 * matmul4StdInt (matBasis intRing 0 0) (matBasis intRing 0 0) 0 0 := by
  constructor
  · intro hB
    have h0 := hB 0 0 0 0 0 0
    have hne : brentCoeff wr1BuggySwapU01 0 0 0 0 0 0 ≠ 4 * kron4 0 0 0 0 0 0 := by decide
    exact hne h0
  · decide

end WitnessesAndNegControls

/-! ## Section 8: Master Soundness Theorem & Zero-Trust Axiom Audit -/

/-- Master Soundness Theorem for AxionProofs 4x4 48-Multiplication Bilinear Identity:
    1. All `4^6 = 4096` Brent tensor equations hold for concrete AxionProofs WR1 `<4x4x4 : 48>`.
    2. Exact entry-for-entry equality over ANY commutative ring `R` (`evalWR1_48 = 4 • std64`).
    3. Exact unscaled entry-for-entry equality over ANY dyadic commutative ring `R` (`evalWR1_48_Dyadic = std64`).
    4. Exact equality over `Int` and unscaled equality over `ZMod 17`.
    5. Associativity of `evalWR1_48_Dyadic` over any dyadic ring.
    6. All 6 negative-control perturbations are refuted (`¬ SatisfiesBrent ...`).
    7. Strict multiplication-count advantage (`48 < 49 < 64`). -/
theorem fast_matmul4x4_48_bilinear_master_sound :
    SatisfiesBrent wr1Scheme ∧
    (∀ {R : Type} (CR : CommRing R) (A B : Mat4 R) (i j : Fin 4),
      evalWR1_48 CR A B i j = zsmul CR 4 (matmul4Std CR A B i j)) ∧
    (∀ {R : Type} (DR : DyadicRing R) (A B : Mat4 R) (i j : Fin 4),
      evalWR1_48_Dyadic DR A B i j = matmul4Std DR.toCommRing A B i j) ∧
    (∀ (A B : Mat4 Int) (i j : Fin 4),
      evalWR1_48_Int A B i j = 4 * matmul4StdInt A B i j) ∧
    (∀ (A B : Mat4 (Fin 17)) (i j : Fin 4),
      evalWR1_48_Dyadic zmod17DyadicRing A B i j =
        matmul4Std zmod17DyadicRing.toCommRing A B i j) ∧
    (∀ {R : Type} (DR : DyadicRing R) (A B C : Mat4 R) (i j : Fin 4),
      evalWR1_48_Dyadic DR (evalWR1_48_Dyadic DR A B) C i j =
        evalWR1_48_Dyadic DR A (evalWR1_48_Dyadic DR B C) i j) ∧
    (¬ SatisfiesBrent wr1BuggyDropM0 ∧
     ¬ SatisfiesBrent wr1BuggyFlipW000 ∧
     ¬ SatisfiesBrent wr1BuggyPerturbU ∧
     ¬ SatisfiesBrent wr1BuggyPerturbV ∧
     ¬ SatisfiesBrent wr1BuggyScalePow1 ∧
     ¬ SatisfiesBrent wr1BuggySwapU01) ∧
    (48 < 7 * 7 ∧ 7 * 7 < 4 * 4 * 4 ∧ 64 - 48 = 16) :=
  ⟨wr1_satisfies_brent,
   fun CR A B i j => wr1_48_eq_scaled_std_comm_ring CR A B i j,
   fun DR A B i j => wr1_48_eq_std_dyadic_ring DR A B i j,
   wr1_48_eq_scaled_std_int,
   wr1_48_eq_std_zmod17,
   fun DR A B C i j => wr1_48_assoc_dyadic DR A B C i j,
   ⟨neg_ctrl_drop_m0_refuted.1,
    neg_ctrl_flip_w000_refuted.1,
    neg_ctrl_perturb_u_refuted.1,
    neg_ctrl_perturb_v_refuted.1,
    neg_ctrl_wrong_scale_pow_refuted.1,
    neg_ctrl_swap_u01_refuted.1⟩,
   ⟨witness_rank_advantage.1, witness_rank_advantage.2.1, witness_rank_advantage.2.2.1⟩⟩

#print axioms fast_matmul4x4_48_bilinear_master_sound
#print axioms wr1_48_eq_scaled_std_comm_ring
#print axioms wr1_48_eq_std_dyadic_ring

end FastMatmul4x4_48BilinearIdentitySound
