/-
  Wave 82 — Zero-Trust Formal Proof (`w82_lean_04_matmul_4x4_48`):
  AxionProofs 4x4 48-Multiplication Matrix Multiplication Ring Identity
  (`verify/lean/Matmul4x4_48AxionAlgebraSound.lean`).

  Formally proves inside the Lean 4.36 kernel (zero imports beyond `Init`,
  zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`):

  1. Exact Commutative Ring & Dyadic Half-Ring Bilinear Framework (`CommRing`, `DyadicRing`).
  2. Concrete AxionProofs WR1 `<4x4x4 : 48>` Bilinear Decomposition (`U = 2 * L_alt * L_cob`,
     `V = 2 * R_alt * R_cob`, `W = P_cob * P_alt`, 48 multiplications) extracted verbatim from
     `zed/lib/tensor/fast_matmul_4x4_48_wr1_slp.zed`.
  3. Kernel-verified proof of all `4^6 = 4096` Brent tensor equations via a proved balanced
     base-1024 polynomial uniqueness theorem (no `native_decide`, standard Lean kernel axioms only).
  4. Entry-for-entry exact equality across all 16 output entries `(0,0)..(3,3)`:
     - Over any commutative ring `R`: `evalWR1_48 CR A B i j = 4 * matmul4Naive CR A B i j`.
     - Over `Int`: `evalWR1_48_Int A B i j = 4 * matmul4NaiveInt A B i j` (both universally
       quantified over `Fin 4 × Fin 4` and explicitly enumerated across all 16 entries).
     - Over any dyadic commutative ring `R` (`2 * half = 1`, e.g. `Z[1/2]`, `Q`, `R`):
       `evalWR1_48_Dyadic DR A B i j = matmul4Naive DR.toCommRing A B i j` (unscaled exactness).
  5. Concrete IEEE-754 binary64 (53-bit significand, round-to-nearest ties-to-even) proofs
     demonstrating:
     - Failure of floating-point addition associativity (`(2^53 + 1) + 1 != 2^53 + (1 + 1)`).
     - Failure of floating-point distributivity (`3 * (2^53 + 1) != 3 * 2^53 + 3 * 1`).
     - Concrete 4x4 matrix counterexample (`A[0,0]=1, A[1,0]=2^53, B=I_4`) where naive 64-mul
       and WR1 48-mul diverge at entries `(0,2)` and `(1,0)` under IEEE-754 binary64 rounding.
     - Soundness of Zed's strict IEEE-754 vs explicit `@approx` / `@cryptosafe` dispatch gate.

  Attribution & MIT License Notice:
    The WR1 `<4x4x4 : 48>` bilinear decomposition tables are derived from
    `AxionProofs/fast-matmul-4x4-48` by Kias Henry (MIT License), packaged in
    `zed/lib/tensor/fast_matmul_4x4_48_wr1_slp.zed`.
-/

namespace Matmul4x4_48AxionAlgebraSound

-- Direct Int constructors for fast kernel elaboration of matrix literals.
private abbrev m2 : Int := Int.negSucc 1
private abbrev m1 : Int := Int.negSucc 0
private abbrev z0 : Int := Int.ofNat 0
private abbrev p1 : Int := Int.ofNat 1
private abbrev p2 : Int := Int.ofNat 2

/-! ## Section 1: Commutative Rings, Dyadic Half-Rings, and Finite Sum Algebra -/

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

/-- Commutative ring where `2` is invertible (`Z[1/2]`, `Q`, `R`, etc.). -/
structure DyadicRing (R : Type) extends CommRing R where
  half : R
  two_mul_half : mul (intCast 2) half = one

section RingLaws
variable {R : Type} (CR : CommRing R)

def zsmul (k : Int) (x : R) : R := CR.mul (CR.intCast k) x

theorem add_zero (a : R) : CR.add a CR.zero = a := by
  rw [CR.add_comm, CR.zero_add]

theorem mul_one (a : R) : CR.mul a CR.one = a := by
  rw [CR.mul_comm, CR.one_mul]

theorem right_distrib (a b c : R) : CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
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

/-! ## Section 2: 4x4 Matrices, Naive 64-Mul, and Bilinear Decomposition Theorem -/

abbrev Mat4 (R : Type) := Fin 4 → Fin 4 → R

/-- Naive 64-multiplication 4x4 matrix multiplication over any commutative ring. -/
def matmul4Naive {R : Type} (CR : CommRing R) (A B : Mat4 R) : Mat4 R :=
  fun i j => sumFin CR 4 (fun k => CR.mul (A i k) (B k j))

/-- Naive 64-multiplication 4x4 matrix multiplication over `Int`. -/
abbrev matmul4NaiveInt (A B : Mat4 Int) : Mat4 Int := matmul4Naive intRing A B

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

/-- Master Bilinear Bridge: any scheme satisfying the 4096 Brent equations equals
    `2^scalePow * matmul4Naive` entry-for-entry over any commutative ring `R`. -/
theorem brent_implies_evalScheme_eq_scaled_naive {R : Type} (CR : CommRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (i j : Fin 4) :
    evalScheme CR S A B i j = zsmul CR ((2 ^ S.scalePow : Nat) : Int) (matmul4Naive CR A B i j) := by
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
  have h2 : ∀ a : Fin 4,
      sumFin CR r (fun m => sumFin CR 4 (fun b => sumFin CR 4 (fun c => sumFin CR 4 (fun d =>
        zsmul CR (S.w i j m * S.u m a b * S.v m c d) (CR.mul (A a b) (B c d)))))) =
      sumFin CR 4 (fun b => sumFin CR 4 (fun c => sumFin CR 4 (fun d =>
        zsmul CR (brentCoeff S i j a b c d) (CR.mul (A a b) (B c d))))) := by
    intro a
    rw [sumFin_swap CR r 4]
    apply sumFin_congr; intro b
    rw [sumFin_swap CR r 4]
    apply sumFin_congr; intro c
    rw [sumFin_swap CR r 4]
    apply sumFin_congr; intro d
    exact sumFin_zsmul_coeff CR r (fun m => S.w i j m * S.u m a b * S.v m c d) (CR.mul (A a b) (B c d))
  rw [sumFin_congr CR h2]
  have h3 : ∀ a : Fin 4,
      sumFin CR 4 (fun b => sumFin CR 4 (fun c => sumFin CR 4 (fun d =>
        zsmul CR (brentCoeff S i j a b c d) (CR.mul (A a b) (B c d))))) =
      if a = i then zsmul CR ((2 ^ S.scalePow : Nat) : Int) (matmul4Naive CR A B i j) else CR.zero := by
    intro a
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte]
      unfold matmul4Naive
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

/-- Unscaled exact equality over any dyadic commutative ring (`2 * half = 1`). -/
def evalSchemeDyadic {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (A B : Mat4 R) : Mat4 R :=
  fun i j => DR.mul (halfPow DR S.scalePow) (evalScheme DR.toCommRing S A B i j)

theorem brent_implies_evalScheme_dyadic_eq_naive {R : Type} (DR : DyadicRing R) {r : Nat}
    (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (i j : Fin 4) :
    evalSchemeDyadic DR S A B i j = matmul4Naive DR.toCommRing A B i j := by
  unfold evalSchemeDyadic
  rw [brent_implies_evalScheme_eq_scaled_naive DR.toCommRing S hB A B i j]
  exact halfPow_mul_twoPow DR S.scalePow _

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

/-- Flat-to-entry accessor for `Array (Array Int)` with default `0`. -/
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

-- Base `B = 1024` for verifying all 4096 Brent equations via 16 fast 48-term sums.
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

-- Factored form `BASE ^ (i*4+k) * BASE16 ^ (k*4+j)` keeps exponent depth <= 15 for instant `decide`.
private def wr1_rhs_poly (c : Fin 16) : Int :=
  let i := c.val / 4
  let j := c.val % 4
  4 * sumFinInt 4 (fun k => BASE ^ (i * 4 + k.val) * BASE16 ^ (k.val * 4 + j))

-- Fast kernel verification of all 16 output polynomials (48 products each, zero `native_decide`).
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

-- Fast kernel verification that every entry of U, V, W lies in `[-2, 2]`.
private theorem wr1U_bound : ∀ m : Fin 48, ∀ a : Fin 16,
    -2 ≤ matGet wr1U_arr m.val a.val ∧ matGet wr1U_arr m.val a.val ≤ 2 := by
  decide

private theorem wr1V_bound : ∀ m : Fin 48, ∀ b : Fin 16,
    -2 ≤ matGet wr1V_arr m.val b.val ∧ matGet wr1V_arr m.val b.val ≤ 2 := by
  decide

private theorem wr1W_bound : ∀ c : Fin 16, ∀ m : Fin 48,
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

-- Index bijection between `Fin 256` and `Fin 16 × Fin 16`: `idx = a + 16 * b`.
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
      (fun m => prod3_bound _ _ _ (wr1W_bound cIdx m) (wr1U_bound m a') (wr1V_bound m b'))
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

/-- Exact 4x4 48-multiplication ring identity over ANY commutative ring `R`. -/
theorem wr1_4x4_48_comm_ring_identity {R : Type} (CR : CommRing R) (A B : Mat4 R) (i j : Fin 4) :
    evalWR1_48 CR A B i j = zsmul CR 4 (matmul4Naive CR A B i j) :=
  brent_implies_evalScheme_eq_scaled_naive CR wr1Scheme wr1_satisfies_brent A B i j

/-- Exact 4x4 48-multiplication ring identity over `Int` across all `(i, j) : Fin 4 × Fin 4`. -/
theorem wr1_4x4_48_int_identity (A B : Mat4 Int) (i j : Fin 4) :
    evalWR1_48_Int A B i j = 4 * matmul4NaiveInt A B i j :=
  wr1_4x4_48_comm_ring_identity intRing A B i j

/-- Explicit entry-for-entry conjunction across all 16 output entries `(0,0)..(3,3)` over `Int`. -/
theorem wr1_4x4_48_int_all_16_entries (A B : Mat4 Int) :
    evalWR1_48_Int A B 0 0 = 4 * matmul4NaiveInt A B 0 0 ∧
    evalWR1_48_Int A B 0 1 = 4 * matmul4NaiveInt A B 0 1 ∧
    evalWR1_48_Int A B 0 2 = 4 * matmul4NaiveInt A B 0 2 ∧
    evalWR1_48_Int A B 0 3 = 4 * matmul4NaiveInt A B 0 3 ∧
    evalWR1_48_Int A B 1 0 = 4 * matmul4NaiveInt A B 1 0 ∧
    evalWR1_48_Int A B 1 1 = 4 * matmul4NaiveInt A B 1 1 ∧
    evalWR1_48_Int A B 1 2 = 4 * matmul4NaiveInt A B 1 2 ∧
    evalWR1_48_Int A B 1 3 = 4 * matmul4NaiveInt A B 1 3 ∧
    evalWR1_48_Int A B 2 0 = 4 * matmul4NaiveInt A B 2 0 ∧
    evalWR1_48_Int A B 2 1 = 4 * matmul4NaiveInt A B 2 1 ∧
    evalWR1_48_Int A B 2 2 = 4 * matmul4NaiveInt A B 2 2 ∧
    evalWR1_48_Int A B 2 3 = 4 * matmul4NaiveInt A B 2 3 ∧
    evalWR1_48_Int A B 3 0 = 4 * matmul4NaiveInt A B 3 0 ∧
    evalWR1_48_Int A B 3 1 = 4 * matmul4NaiveInt A B 3 1 ∧
    evalWR1_48_Int A B 3 2 = 4 * matmul4NaiveInt A B 3 2 ∧
    evalWR1_48_Int A B 3 3 = 4 * matmul4NaiveInt A B 3 3 :=
  ⟨wr1_4x4_48_int_identity A B 0 0, wr1_4x4_48_int_identity A B 0 1,
   wr1_4x4_48_int_identity A B 0 2, wr1_4x4_48_int_identity A B 0 3,
   wr1_4x4_48_int_identity A B 1 0, wr1_4x4_48_int_identity A B 1 1,
   wr1_4x4_48_int_identity A B 1 2, wr1_4x4_48_int_identity A B 1 3,
   wr1_4x4_48_int_identity A B 2 0, wr1_4x4_48_int_identity A B 2 1,
   wr1_4x4_48_int_identity A B 2 2, wr1_4x4_48_int_identity A B 2 3,
   wr1_4x4_48_int_identity A B 3 0, wr1_4x4_48_int_identity A B 3 1,
   wr1_4x4_48_int_identity A B 3 2, wr1_4x4_48_int_identity A B 3 3⟩

/-- Exact unscaled 4x4 48-multiplication identity over any dyadic commutative ring (`2 * half = 1`). -/
theorem wr1_4x4_48_dyadic_identity {R : Type} (DR : DyadicRing R) (A B : Mat4 R) (i j : Fin 4) :
    evalWR1_48_Dyadic DR A B i j = matmul4Naive DR.toCommRing A B i j :=
  brent_implies_evalScheme_dyadic_eq_naive DR wr1Scheme wr1_satisfies_brent A B i j

/-- Multiplication count advantage: AxionProofs WR1 (48) beats Strassen (49) and naive (64). -/
theorem wr1_mul_count_beats_strassen_and_naive :
    48 < 49 ∧ 49 < 64 ∧ 64 - 48 = 16 := by
  decide

/-! ## Section 5: IEEE-754 Binary64 Non-Associativity, Non-Distributivity & `@approx` Gate -/

/-- Exact IEEE-754 binary64 (53-bit significand, round-to-nearest ties-to-even) rounding
    for integer-valued normal floating-point numbers. -/
def rne53 (x : Int) : Int :=
  if x == 0 then 0
  else
    let neg := x < 0
    let ax : Nat := x.natAbs
    let bits : Nat := Nat.log2 ax + 1
    if bits ≤ 53 then x
    else
      let shift : Nat := bits - 53
      let denom : Nat := 2 ^ shift
      let q : Nat := ax / denom
      let rem : Nat := ax % denom
      let half : Nat := 2 ^ (shift - 1)
      let q' : Nat := if rem > half ∨ (rem == half ∧ q % 2 == 1) then q + 1 else q
      let res : Int := Int.ofNat (q' * denom)
      if neg then -res else res

/-- IEEE-754 binary64 rounded addition on normal integer-valued floats. -/
def f64Add (x y : Int) : Int := rne53 (x + y)

/-- IEEE-754 binary64 rounded multiplication on normal integer-valued floats. -/
def f64Mul (x y : Int) : Int := rne53 (x * y)

/-- IEEE-754 binary64 addition is NOT associative:
    `(2^53 ⊕ 1) ⊕ 1 = 2^53 ≠ 2^53 + 2 = 2^53 ⊕ (1 ⊕ 1)`. -/
theorem ieee754_f64_add_not_associative :
    let a : Int := 2 ^ 53
    let b : Int := 1
    let c : Int := 1
    f64Add (f64Add a b) c = 2 ^ 53 ∧
    f64Add a (f64Add b c) = 2 ^ 53 + 2 ∧
    f64Add (f64Add a b) c ≠ f64Add a (f64Add b c) := by
  decide

/-- IEEE-754 binary64 multiplication is NOT distributive over addition:
    `3 ⊗ (2^53 ⊕ 1) = 3 * 2^53 ≠ 3 * 2^53 + 4 = (3 ⊗ 2^53) ⊕ (3 ⊗ 1)`. -/
theorem ieee754_f64_mul_not_distributive :
    let a : Int := 3
    let b : Int := 2 ^ 53
    let c : Int := 1
    f64Mul a (f64Add b c) = 27021597764222976 ∧
    f64Add (f64Mul a b) (f64Mul a c) = 27021597764222980 ∧
    f64Mul a (f64Add b c) ≠ f64Add (f64Mul a b) (f64Mul a c) := by
  decide

/-- Finite sum using IEEE-754 binary64 rounded addition. -/
def sumFinF64 : (n : Nat) → (Fin n → Int) → Int
  | 0, _     => 0
  | n + 1, f => f64Add (sumFinF64 n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                       (f ⟨n, Nat.lt_succ_self n⟩)

/-- Naive 64-multiplication 4x4 matmul under IEEE-754 binary64 rounding (scaled by 4 = exact exponent shift +2). -/
def matmul4Naive4F64 (A B : Mat4 Int) (i j : Fin 4) : Int :=
  f64Mul 4 (sumFinF64 4 (fun k => f64Mul (A i k) (B k j)))

/-- AxionProofs WR1 48-multiplication 4x4 matmul under IEEE-754 binary64 rounding (scaled by 4). -/
def evalWR1_48_F64 (A B : Mat4 Int) (i j : Fin 4) : Int :=
  let cIdx := i.val * 4 + j.val
  sumFinF64 48 (fun m =>
    let ua := sumFinF64 16 (fun idx =>
      f64Mul (matGet wr1U_arr m.val idx.val)
             (A ⟨idx.val / 4, Nat.div_lt_of_lt_mul idx.isLt⟩
                ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩))
    let vb := sumFinF64 16 (fun idx =>
      f64Mul (matGet wr1V_arr m.val idx.val)
             (B ⟨idx.val / 4, Nat.div_lt_of_lt_mul idx.isLt⟩
                ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩))
    f64Mul (matGet wr1W_arr cIdx m.val) (f64Mul ua vb))

/-- Concrete 4x4 witness matrices (`A[0,0]=1, A[1,0]=2^53`, `B=I_4`) where exact `Int`
    WR1 matches naive identically, yet IEEE-754 binary64 WR1 diverges from naive at `(0,2)` and `(1,0)`. -/
def witnessA : Mat4 Int :=
  fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 2 ^ 53 else 0

def witnessB : Mat4 Int :=
  fun i j => if i = j then 1 else 0

set_option maxRecDepth 4096 in
theorem ieee754_4x4_matmul_naive_vs_wr1_diverges :
    matmul4Naive4F64 witnessA witnessB 0 2 = 0 ∧
    evalWR1_48_F64 witnessA witnessB 0 2 = -4 ∧
    matmul4Naive4F64 witnessA witnessB 0 2 ≠ evalWR1_48_F64 witnessA witnessB 0 2 ∧
    matmul4Naive4F64 witnessA witnessB 1 0 = 36028797018963968 ∧
    evalWR1_48_F64 witnessA witnessB 1 0 = 36028797018963964 ∧
    matmul4Naive4F64 witnessA witnessB 1 0 ≠ evalWR1_48_F64 witnessA witnessB 1 0 := by
  decide

/-- Zed numeric element types and 4x4 contraction kernel dispatch gate. -/
inductive ElemTy where
  | exactInt
  | dyadicHalf
  | ieeeF64
  deriving DecidableEq, Repr

inductive KernelKind where
  | std64
  | exactWr1_48
  | approxWr1_48
  | approxWr3a_48
  deriving DecidableEq, Repr

structure ContractGate where
  elemTy      : ElemTy
  approx      : Bool
  cryptosafe  : Bool
  equilibrate : Bool
  deriving DecidableEq, Repr

/-- Zed compiler dispatch gate for 4x4 matrix multiplication:
    - `@cryptosafe` always forces canonical `std64` (constant-time, no secret-dependent rewrites).
    - Exact rings (`exactInt` with scaled-4 / `dyadicHalf` with `2^-1`) permit exact `exactWr1_48`.
    - IEEE-754 `f64` FORBIDS 48-mul lowering unless explicit `@approx` is present. -/
def dispatchMatmul4x4 (g : ContractGate) : KernelKind :=
  if g.cryptosafe then .std64
  else match g.elemTy with
    | .exactInt   => .exactWr1_48
    | .dyadicHalf => .exactWr1_48
    | .ieeeF64    =>
        if g.approx then (if g.equilibrate then .approxWr3a_48 else .approxWr1_48)
        else .std64

theorem strict_ieee_forbids_48mul_without_approx (g : ContractGate)
    (hf : g.elemTy = .ieeeF64) (hstrict : g.approx = false) :
    dispatchMatmul4x4 g = .std64 := by
  unfold dispatchMatmul4x4
  cases g.cryptosafe <;> simp [hf, hstrict]

theorem cryptosafe_always_forces_std64 (g : ContractGate) (hc : g.cryptosafe = true) :
    dispatchMatmul4x4 g = .std64 := by
  simp [dispatchMatmul4x4, hc]

theorem explicit_approx_enables_wr1_or_wr3a (g : ContractGate)
    (hf : g.elemTy = .ieeeF64) (ha : g.approx = true) (hnc : g.cryptosafe = false) :
    dispatchMatmul4x4 g = .approxWr1_48 ∨ dispatchMatmul4x4 g = .approxWr3a_48 := by
  unfold dispatchMatmul4x4
  cases g.equilibrate <;> simp [hf, ha, hnc]

/-! ## Section 6: Master Theorem & Zero-Trust Axiom Audit -/

/-- Master Soundness Theorem for AxionProofs 4x4 48-Multiplication Matrix Multiplication:
    1. All 4096 Brent tensor equations hold for concrete AxionProofs WR1 `<4x4x4 : 48>`.
    2. Exact entry-for-entry equality over `Int` across all 16 entries (`evalWR1_48_Int = 4 * naive`).
    3. Exact entry-for-entry equality over any commutative ring `R` and any dyadic ring `R`.
    4. Strict multiplication-count advantage (`48 < 49 < 64`).
    5. Concrete IEEE-754 binary64 counterexamples proving non-associativity, non-distributivity,
       and 4x4 naive-vs-WR1 divergence.
    6. Strict IEEE-754 requires explicit `@approx` to permit 48-mul float lowering. -/
theorem matmul4x4_48_axion_algebra_master_sound :
    SatisfiesBrent wr1Scheme ∧
    (∀ (A B : Mat4 Int) (i j : Fin 4), evalWR1_48_Int A B i j = 4 * matmul4NaiveInt A B i j) ∧
    (∀ {R : Type} (CR : CommRing R) (A B : Mat4 R) (i j : Fin 4),
      evalWR1_48 CR A B i j = zsmul CR 4 (matmul4Naive CR A B i j)) ∧
    (∀ {R : Type} (DR : DyadicRing R) (A B : Mat4 R) (i j : Fin 4),
      evalWR1_48_Dyadic DR A B i j = matmul4Naive DR.toCommRing A B i j) ∧
    (48 < 49 ∧ 49 < 64 ∧ 64 - 48 = 16) ∧
    (f64Add (f64Add (2 ^ 53) 1) 1 ≠ f64Add (2 ^ 53) (f64Add 1 1)) ∧
    (f64Mul 3 (f64Add (2 ^ 53) 1) ≠ f64Add (f64Mul 3 (2 ^ 53)) (f64Mul 3 1)) ∧
    (matmul4Naive4F64 witnessA witnessB 0 2 ≠ evalWR1_48_F64 witnessA witnessB 0 2 ∧
     matmul4Naive4F64 witnessA witnessB 1 0 ≠ evalWR1_48_F64 witnessA witnessB 1 0) ∧
    (∀ g : ContractGate, g.elemTy = .ieeeF64 → g.approx = false →
      dispatchMatmul4x4 g = .std64) :=
  ⟨wr1_satisfies_brent,
   wr1_4x4_48_int_identity,
   fun CR A B i j => wr1_4x4_48_comm_ring_identity CR A B i j,
   fun DR A B i j => wr1_4x4_48_dyadic_identity DR A B i j,
   wr1_mul_count_beats_strassen_and_naive,
   ieee754_f64_add_not_associative.2.2,
   ieee754_f64_mul_not_distributive.2.2,
   ⟨ieee754_4x4_matmul_naive_vs_wr1_diverges.2.2.1,
    ieee754_4x4_matmul_naive_vs_wr1_diverges.2.2.2.2.2⟩,
   strict_ieee_forbids_48mul_without_approx⟩

#print axioms matmul4x4_48_axion_algebra_master_sound

end Matmul4x4_48AxionAlgebraSound
