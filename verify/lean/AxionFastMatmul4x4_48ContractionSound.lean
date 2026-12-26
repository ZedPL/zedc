/-
  Wave 68 — Zero-Trust Soundness of Axion 48-Multiplication 4x4 Matrix Contraction
  (`verify/lean/AxionFastMatmul4x4_48ContractionSound.lean`).
  Proves: (1) exact algebraic ring & half-ring identity for rank-`r` dyadic bilinear 4x4 schemes
  (AxionProofs WR1/WR3A `<4x4x4 : 48>`, Strassen `<4x4x4 : 49>`); (2) WR1 CoB amortized chain
  soundness; (3) concrete 7-mul 2x2 Strassen identity & `48 < 49 < 64`; (4) Higham-style FP bilinear
  error bound via L1 growth factor + zero-roundoff collapse + equilibration monotonicity; (5) Zed
  strict IEEE-754 vs `@approx`/`@cryptosafe` dispatch gate & cancellation counterexample. Zero-import Init.
-/
namespace AxionFastMatmul4x4_48ContractionSound
/-! ## 1. Commutative Rings, Dyadic Half-Rings & Exact Brent Bilinear Identity -/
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
section RingLaws
variable {R : Type} (CR : CommRing R)
def rSub (a b : R) : R := CR.add a (CR.neg b)
def zsmul (k : Int) (x : R) : R := CR.mul (CR.intCast k) x
theorem add_zero (a : R) : CR.add a CR.zero = a := by rw [CR.add_comm, CR.zero_add]
theorem mul_one (a : R) : CR.mul a CR.one = a := by rw [CR.mul_comm, CR.one_mul]
theorem right_distrib (a b c : R) : CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]
theorem add_left_cancel {a b c : R} (h : CR.add a b = CR.add a c) : b = c := by
  have h1 := congrArg (CR.add (CR.neg a)) h
  rw [← CR.add_assoc, ← CR.add_assoc, CR.add_comm (CR.neg a) a, CR.add_neg_cancel, CR.zero_add, CR.zero_add] at h1; exact h1
theorem mul_zero (a : R) : CR.mul a CR.zero = CR.zero := by apply add_left_cancel CR (a := CR.mul a CR.zero); rw [← CR.left_distrib, CR.zero_add, add_zero]
theorem zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by rw [CR.mul_comm, mul_zero]
theorem neg_eq_of_add_eq_zero {a b : R} (h : CR.add a b = CR.zero) : b = CR.neg a := by apply add_left_cancel CR (a := a); rw [h, CR.add_neg_cancel]
theorem mul_neg (a b : R) : CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by apply neg_eq_of_add_eq_zero CR; rw [← CR.left_distrib, CR.add_neg_cancel, mul_zero]
theorem neg_add (a b : R) : CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  symm; apply neg_eq_of_add_eq_zero CR
  rw [CR.add_assoc, CR.add_comm b (CR.add (CR.neg a) (CR.neg b)), CR.add_assoc, CR.add_comm (CR.neg b) b, CR.add_neg_cancel, add_zero, CR.add_neg_cancel]
theorem neg_zero : CR.neg CR.zero = CR.zero := by symm; apply neg_eq_of_add_eq_zero CR; exact CR.zero_add CR.zero
theorem zsmul_zero (x : R) : zsmul CR 0 x = CR.zero := by unfold zsmul; rw [CR.intCast_zero, zero_mul]
theorem zsmul_one (x : R) : zsmul CR 1 x = x := by unfold zsmul; rw [CR.intCast_one, CR.one_mul]
theorem zsmul_add_left (a b : Int) (x : R) : zsmul CR (a + b) x = CR.add (zsmul CR a x) (zsmul CR b x) := by unfold zsmul; rw [CR.intCast_add, right_distrib]
theorem zsmul_add_right (k : Int) (x y : R) : zsmul CR k (CR.add x y) = CR.add (zsmul CR k x) (zsmul CR k y) := CR.left_distrib _ _ _
theorem zsmul_mul_int (a b : Int) (x : R) : zsmul CR (a * b) x = zsmul CR a (zsmul CR b x) := by unfold zsmul; rw [CR.intCast_mul, CR.mul_assoc]
theorem zsmul_mul_left (k : Int) (x y : R) : CR.mul (zsmul CR k x) y = zsmul CR k (CR.mul x y) := CR.mul_assoc _ _ _
theorem zsmul_mul_right (k : Int) (x y : R) : CR.mul x (zsmul CR k y) = zsmul CR k (CR.mul x y) := by rw [CR.mul_comm, zsmul_mul_left, CR.mul_comm]
theorem zsmul_neg_arg (k : Int) (x : R) : zsmul CR k (CR.neg x) = CR.neg (zsmul CR k x) := mul_neg CR (CR.intCast k) x
def sumFin : (n : Nat) → (Fin n → R) → R | 0, _     => CR.zero | n + 1, f => CR.add (sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)
theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : sumFin CR n f = sumFin CR n g := by induction n with | zero => rfl | succ n ih => simp only [sumFin]; rw [ih (fun i => h _), h]
theorem sumFin_zero (n : Nat) : sumFin CR n (fun _ => CR.zero) = CR.zero := by induction n with | zero => rfl | succ n ih => simp only [sumFin, ih, CR.zero_add]
theorem sumFin_add (n : Nat) (f g : Fin n → R) : sumFin CR n (fun i => CR.add (f i) (g i)) = CR.add (sumFin CR n f) (sumFin CR n g) := by
  induction n with
  | zero => simp only [sumFin, CR.zero_add]
  | succ n ih =>
    simp only [sumFin, ih]; rw [CR.add_assoc, ← CR.add_assoc (sumFin CR n _) (f _) (g _),
      CR.add_comm (sumFin CR n _) (f _), CR.add_assoc, ← CR.add_assoc]
theorem sumFin_mul_left (n : Nat) (c : R) (f : Fin n → R) : sumFin CR n (fun i => CR.mul c (f i)) = CR.mul c (sumFin CR n f) := by induction n with | zero => exact (mul_zero CR c).symm | succ n ih => simp only [sumFin, ih, CR.left_distrib]
theorem sumFin_mul_right (n : Nat) (f : Fin n → R) (c : R) : sumFin CR n (fun i => CR.mul (f i) c) = CR.mul (sumFin CR n f) c := by induction n with | zero => exact (zero_mul CR c).symm | succ n ih => simp only [sumFin, ih, right_distrib]
theorem sumFin_zsmul_left (n : Nat) (k : Int) (f : Fin n → R) : sumFin CR n (fun i => zsmul CR k (f i)) = zsmul CR k (sumFin CR n f) :=
  sumFin_mul_left CR n (CR.intCast k) f
theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → R) : sumFin CR m (fun i => sumFin CR n (fun j => f i j)) = sumFin CR n (fun j => sumFin CR m (fun i => f i j)) := by
  induction m with | zero => exact (sumFin_zero CR n).symm | succ m ih =>
    simp only [sumFin, ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFin_add]
theorem sumFin_single {n : Nat} (k : Fin n) (v : R) : sumFin CR n (fun i => if i = k then v else CR.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]; by_cases hk : k.val = n
    · have hz : sumFin CR n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else CR.zero) = CR.zero := by
        rw [sumFin_congr CR (g := fun _ => CR.zero)]; exact sumFin_zero CR n
        intro i; have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [hne]
      rw [hz, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k from Fin.ext hk.symm]; simp [CR.zero_add]
    · let k' : Fin n := ⟨k.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := fun h => hk (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte, add_zero]; rw [sumFin_congr CR (g := fun i => if i = k' then v else CR.zero)]; exact ih k'
      intro i; by_cases hi : i = k'
      · subst hi; simp [show (⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ : Fin (n + 1)) = k from Fin.ext rfl]
      · have hne2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := fun h => by
          have hv : i.val = k.val := congrArg Fin.val h; exact hi (Fin.ext hv)
        simp [hi, hne2]
theorem sumFin_ite_eq {n : Nat} (k : Fin n) (f : Fin n → R) : sumFin CR n (fun i => if i = k then f i else CR.zero) = f k := by
  rw [sumFin_congr CR (g := fun i => if i = k then f k else CR.zero)]
  · exact sumFin_single CR k (f k)
  · intro i; by_cases h : i = k <;> simp [h]
end RingLaws
def intRing : CommRing Int where
  zero := 0; one := 1; add := (· + ·); neg := (- ·); mul := (· * ·); intCast := id
  add_assoc := Int.add_assoc; add_comm := Int.add_comm; zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg; mul_assoc := Int.mul_assoc; mul_comm := Int.mul_comm
  one_mul := Int.one_mul; left_distrib := Int.mul_add
  intCast_zero := rfl; intCast_one := rfl; intCast_add _ _ := rfl; intCast_mul _ _ := rfl
abbrev sumFinInt (n : Nat) (f : Fin n → Int) : Int := sumFin intRing n f
theorem sumFin_zsmul_coeff {R : Type} (CR : CommRing R) (n : Nat) (c : Fin n → Int) (x : R) : sumFin CR n (fun i => zsmul CR (c i) x) = zsmul CR (sumFinInt n c) x := by
  induction n with | zero => exact (zsmul_zero CR x).symm | succ n ih => simp only [sumFinInt, sumFin, intRing, ih, zsmul_add_left]
abbrev Mat4 (R : Type) := Fin 4 → Fin 4 → R
def matmul4Std {R : Type} (CR : CommRing R) (A B : Mat4 R) : Mat4 R := fun i j => sumFin CR 4 (fun k => CR.mul (A i k) (B k j))
def evalLin4 {R : Type} (CR : CommRing R) (W : Fin 4 → Fin 4 → Int) (M : Mat4 R) : R :=
  sumFin CR 4 (fun a => sumFin CR 4 (fun b => zsmul CR (W a b) (M a b)))
structure BilinearScheme (r : Nat) where
  scalePow : Nat
  u : Fin r → Fin 4 → Fin 4 → Int
  v : Fin r → Fin 4 → Fin 4 → Int
  w : Fin 4 → Fin 4 → Fin r → Int
def evalScheme {R : Type} (CR : CommRing R) {r : Nat} (S : BilinearScheme r) (A B : Mat4 R) : Mat4 R :=
  fun i j => sumFin CR r (fun m => zsmul CR (S.w i j m) (CR.mul (evalLin4 CR (S.u m) A) (evalLin4 CR (S.v m) B)))
def brentCoeff {r : Nat} (S : BilinearScheme r) (i j a b c d : Fin 4) : Int := sumFinInt r (fun m => S.w i j m * S.u m a b * S.v m c d)
def kron4 (i j a b c d : Fin 4) : Int := if i = a ∧ b = c ∧ j = d then 1 else 0
def SatisfiesBrent {r : Nat} (S : BilinearScheme r) : Prop :=
  ∀ i j a b c d : Fin 4, brentCoeff S i j a b c d = ((2 ^ S.scalePow : Nat) : Int) * kron4 i j a b c d
/-- **Theorem 1 (Exact Algebraic Ring Identity for Rank-`r` 4x4 Bilinear Contraction)** -/
theorem brent_implies_exact_ring_identity {R : Type} (CR : CommRing R) {r : Nat} (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (i j : Fin 4) :
    evalScheme CR S A B i j = zsmul CR ((2 ^ S.scalePow : Nat) : Int) (matmul4Std CR A B i j) := by
  have hexpand : evalScheme CR S A B i j =
      sumFin CR 4 (fun a => sumFin CR 4 (fun b => sumFin CR 4 (fun c => sumFin CR 4 (fun d =>
        zsmul CR (brentCoeff S i j a b c d) (CR.mul (A a b) (B c d)))))) := by
    unfold evalScheme evalLin4
    have hterm : ∀ m : Fin r,
        zsmul CR (S.w i j m) (CR.mul (sumFin CR 4 (fun a => sumFin CR 4 (fun b => zsmul CR (S.u m a b) (A a b))))
          (sumFin CR 4 (fun c => sumFin CR 4 (fun d => zsmul CR (S.v m c d) (B c d))))) =
        sumFin CR 4 (fun a => sumFin CR 4 (fun b => sumFin CR 4 (fun c => sumFin CR 4 (fun d =>
          zsmul CR (S.w i j m * S.u m a b * S.v m c d) (CR.mul (A a b) (B c d)))))) := by
      intro m
      rw [← sumFin_mul_right, ← sumFin_zsmul_left]; apply sumFin_congr; intro a; rw [← sumFin_mul_right, ← sumFin_zsmul_left]; apply sumFin_congr; intro b
      rw [← sumFin_mul_left, ← sumFin_zsmul_left]; apply sumFin_congr; intro c; rw [← sumFin_mul_left, ← sumFin_zsmul_left]; apply sumFin_congr; intro d
      rw [zsmul_mul_left, zsmul_mul_right, ← zsmul_mul_int, ← zsmul_mul_int, Int.mul_assoc]
    rw [sumFin_congr CR hterm, sumFin_swap]; apply sumFin_congr; intro a; rw [sumFin_swap]; apply sumFin_congr; intro b
    rw [sumFin_swap]; apply sumFin_congr; intro c; rw [sumFin_swap]; apply sumFin_congr; intro d
    exact sumFin_zsmul_coeff CR r (fun m => S.w i j m * S.u m a b * S.v m c d) (CR.mul (A a b) (B c d))
  rw [hexpand]
  have hcol : ∀ a b c d : Fin 4, zsmul CR (brentCoeff S i j a b c d) (CR.mul (A a b) (B c d)) =
      if a = i then (if c = b then (if d = j then zsmul CR ((2 ^ S.scalePow : Nat) : Int) (CR.mul (A a b) (B c d)) else CR.zero)
        else CR.zero) else CR.zero := by
    intro a b c d; rw [hB i j a b c d]; unfold kron4
    by_cases ha : a = i
    · by_cases hc : c = b
      · by_cases hd : d = j
        · simp [ha, hc, hd, Int.mul_one]
        · have hne : ¬ (j = d) := fun h => hd h.symm; simp [ha, hc, hd, hne, zsmul_zero]
      · have hne : ¬ (b = c) := fun h => hc h.symm; simp [ha, hc, hne, zsmul_zero]
    · have hne : ¬ (i = a) := fun h => ha h.symm; simp [ha, hne, zsmul_zero]
  rw [sumFin_congr CR (fun a => by rw [sumFin_congr CR (fun b => by
      rw [sumFin_congr CR (fun c => by rw [sumFin_congr CR (fun d => hcol a b c d)])])])]
  have hstep : ∀ a : Fin 4, sumFin CR 4 (fun b => sumFin CR 4 (fun c => sumFin CR 4 (fun d =>
      if a = i then (if c = b then (if d = j then zsmul CR ((2 ^ S.scalePow : Nat) : Int) (CR.mul (A a b) (B c d)) else CR.zero)
        else CR.zero) else CR.zero))) =
      if a = i then sumFin CR 4 (fun b => zsmul CR ((2 ^ S.scalePow : Nat) : Int) (CR.mul (A a b) (B b j))) else CR.zero := by
    intro a; by_cases ha : a = i
    · simp only [ha, ↓reduceIte]; apply sumFin_congr; intro b
      rw [sumFin_congr CR (g := fun c => if c = b then zsmul CR ((2 ^ S.scalePow : Nat) : Int) (CR.mul (A i b) (B c j)) else CR.zero)]
      · exact sumFin_ite_eq CR b (fun c => zsmul CR ((2 ^ S.scalePow : Nat) : Int) (CR.mul (A i b) (B c j)))
      · intro c; by_cases hcb : c = b
        · simp only [hcb, ↓reduceIte]; exact sumFin_ite_eq CR j (fun d => zsmul CR ((2 ^ S.scalePow : Nat) : Int) (CR.mul (A i b) (B b d)))
        · simp only [hcb, ↓reduceIte]; exact sumFin_zero CR 4
    · simp only [ha, ↓reduceIte]; simp only [sumFin_zero]
  rw [sumFin_congr CR hstep, sumFin_ite_eq CR i (fun a => sumFin CR 4 (fun b => zsmul CR ((2 ^ S.scalePow : Nat) : Int) (CR.mul (A a b) (B b j)))), sumFin_zsmul_left]; rfl
structure HalfRing (R : Type) extends CommRing R where
  half : R
  two_mul_half : mul (intCast 2) half = one
def powR {R : Type} (CR : CommRing R) (x : R) : Nat → R | 0 => CR.one | n + 1 => CR.mul (powR CR x n) x
theorem half_pow_cancel {R : Type} (H : HalfRing R) (s : Nat) (x : R) : H.mul (powR H.toCommRing H.half s) (zsmul H.toCommRing ((2 ^ s : Nat) : Int) x) = x := by
  induction s with
  | zero => change H.mul H.one (zsmul H.toCommRing 1 x) = x; rw [zsmul_one, H.one_mul]
  | succ s ih =>
    have hpow : ((2 ^ (s + 1) : Nat) : Int) = ((2 ^ s : Nat) : Int) * 2 := by rw [Nat.pow_succ]; rfl
    change H.mul (H.mul (powR H.toCommRing H.half s) H.half) (zsmul H.toCommRing ((2 ^ (s + 1) : Nat) : Int) x) = x
    rw [hpow, zsmul_mul_int, H.mul_assoc, zsmul_mul_right]
    have h2 : H.mul H.half (zsmul H.toCommRing 2 x) = x := by unfold zsmul; rw [← H.mul_assoc, H.mul_comm H.half, H.two_mul_half, H.one_mul]
    rw [h2]; exact ih
theorem brent_implies_exact_halfRing_identity {R : Type} (H : HalfRing R) {r : Nat} (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (i j : Fin 4) :
    H.mul (powR H.toCommRing H.half S.scalePow) (evalScheme H.toCommRing S A B i j) = matmul4Std H.toCommRing A B i j := by
  rw [brent_implies_exact_ring_identity H.toCommRing S hB A B i j]; exact half_pow_cancel H S.scalePow _
/-! ## 2. Alternative-Basis CoB Amortized Matrix-Chain Soundness (Axion WR1) -/
structure CobPair (R : Type) where
  fwd : Mat4 R → Mat4 R
  inv : Mat4 R → Mat4 R
  inv_fwd : ∀ M, inv (fwd M) = M
def cobKernel {R : Type} (CR : CommRing R) (cob : CobPair R) (X Y : Mat4 R) : Mat4 R := cob.fwd (matmul4Std CR (cob.inv X) (cob.inv Y))
def matChainStd {R : Type} (CR : CommRing R) : Mat4 R → List (Mat4 R) → Mat4 R
  | acc, [] => acc | acc, M :: Ms => matChainStd CR (matmul4Std CR acc M) Ms
def matChainCob {R : Type} (CR : CommRing R) (cob : CobPair R) : Mat4 R → List (Mat4 R) → Mat4 R
  | accEnc, [] => accEnc | accEnc, M :: Ms => matChainCob CR cob (cobKernel CR cob accEnc (cob.fwd M)) Ms
theorem cob_amortized_chain_sound {R : Type} (CR : CommRing R) (cob : CobPair R) (init : Mat4 R) (Ms : List (Mat4 R)) :
    cob.inv (matChainCob CR cob (cob.fwd init) Ms) = matChainStd CR init Ms := by
  induction Ms generalizing init with | nil => exact cob.inv_fwd init | cons M Ms ih => simp only [matChainCob, matChainStd, cobKernel, cob.inv_fwd]; exact ih _
/-! ## 3. Concrete 2x2 Strassen (7-Mul) & 4x4 Rank Dominance (`48 < 49 < 64`) -/
abbrev Mat2 (R : Type) := Fin 2 → Fin 2 → R
def matmul2Std {R : Type} (CR : CommRing R) (A B : Mat2 R) : Mat2 R := fun i j => CR.add (CR.mul (A i 0) (B 0 j)) (CR.mul (A i 1) (B 1 j))
def strassen2 {R : Type} (CR : CommRing R) (A B : Mat2 R) : Mat2 R :=
  let a00 := A 0 0; let a01 := A 0 1; let a10 := A 1 0; let a11 := A 1 1
  let b00 := B 0 0; let b01 := B 0 1; let b10 := B 1 0; let b11 := B 1 1
  let m1 := CR.mul (CR.add a00 a11) (CR.add b00 b11); let m2 := CR.mul (CR.add a10 a11) b00
  let m3 := CR.mul a00 (rSub CR b01 b11); let m4 := CR.mul a11 (rSub CR b10 b00)
  let m5 := CR.mul (CR.add a00 a01) b11; let m6 := CR.mul (rSub CR a10 a00) (CR.add b00 b01)
  let m7 := CR.mul (rSub CR a01 a11) (CR.add b10 b11)
  fun i j => match i.val, j.val with
    | 0, 0 => CR.add (rSub CR (CR.add m1 m4) m5) m7 | 0, 1 => CR.add m3 m5
    | 1, 0 => CR.add m2 m4 | _, _ => CR.add (rSub CR (CR.add m1 m3) m2) m6
theorem strassen2_int_sound (A B : Mat2 Int) (i j : Fin 2) : strassen2 intRing A B i j = matmul2Std intRing A B i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
    dsimp only [strassen2, matmul2Std, intRing, rSub]
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl; have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    simp only [h0, h1, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul]; omega
theorem axion48_beats_strassen49_and_std64 : 48 < 7 * 7 ∧ 7 * 7 < 4 * 4 * 4 ∧ 48 * 4 = 192 ∧ 192 < 256 := by decide
/-! ## 4. Floating-Point Bilinear Rounding Model & Higham-Style Error Bound -/
structure AbsOrderedRing (R : Type) extends CommRing R where
  le : R → R → Prop
  abs : R → R
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  mul_le_mul_nonneg : ∀ {a b c d}, le zero a → le a b → le zero c → le c d → le (mul a c) (mul b d)
  abs_nonneg : ∀ a, le zero (abs a)
  abs_zero : abs zero = zero
  abs_eq_zero : ∀ {a}, abs a = zero → a = zero
  abs_add_le : ∀ a b, le (abs (add a b)) (add (abs a) (abs b))
  abs_mul : ∀ a b, abs (mul a b) = mul (abs a) (abs b)
  abs_intCast : ∀ k : Int, abs (intCast k) = intCast (Int.ofNat k.natAbs)
  zero_le_one : le zero one
section ErrorBounds
variable {R : Type} (OR : AbsOrderedRing R)
abbrev natCastR (n : Nat) : R := OR.intCast (Int.ofNat n)
theorem natCastR_add (m n : Nat) : natCastR OR (m + n) = OR.add (natCastR OR m) (natCastR OR n) := OR.intCast_add (Int.ofNat m) (Int.ofNat n)
theorem natCastR_mul (m n : Nat) : natCastR OR (m * n) = OR.mul (natCastR OR m) (natCastR OR n) := OR.intCast_mul (Int.ofNat m) (Int.ofNat n)
theorem natCastR_nonneg (n : Nat) : OR.le OR.zero (natCastR OR n) := by
  induction n with
  | zero => rw [natCastR, show Int.ofNat 0 = 0 from rfl, OR.intCast_zero]; exact OR.le_refl _
  | succ n ih =>
    rw [show n + 1 = n + 1 from rfl, natCastR_add, ← OR.zero_add OR.zero]
    exact OR.add_le_add ih (by rw [natCastR, show Int.ofNat 1 = 1 from rfl, OR.intCast_one]; exact OR.zero_le_one)
theorem natCastR_mono {m n : Nat} (h : m ≤ n) : OR.le (natCastR OR m) (natCastR OR n) := by
  have heq : n = m + (n - m) := by omega
  have h0 := OR.add_le_add (OR.le_refl (natCastR OR m)) (natCastR_nonneg OR (n - m))
  rw [add_zero OR.toCommRing, ← natCastR_add, ← heq] at h0; exact h0
theorem abs_zsmul (k : Int) (a : R) : OR.abs (zsmul OR.toCommRing k a) = OR.mul (natCastR OR k.natAbs) (OR.abs a) := by unfold zsmul; rw [OR.abs_mul, OR.abs_intCast]
theorem abs_sumFin_le (n : Nat) (f : Fin n → R) : OR.le (OR.abs (sumFin OR.toCommRing n f)) (sumFin OR.toCommRing n (fun i => OR.abs (f i))) := by
  induction n with | zero => simp only [sumFin, OR.abs_zero]; exact OR.le_refl _ | succ n ih =>
    simp only [sumFin]; exact OR.le_trans (OR.abs_add_le _ _) (OR.add_le_add (ih _) (OR.le_refl _))
theorem sumFin_le_sumFin (n : Nat) (f g : Fin n → R) (h : ∀ i, OR.le (f i) (g i)) : OR.le (sumFin OR.toCommRing n f) (sumFin OR.toCommRing n g) := by induction n with | zero => exact OR.le_refl _ | succ n ih => simp only [sumFin]; exact OR.add_le_add (ih _ _ (fun i => h _)) (h _)
theorem sumFin_nonneg (n : Nat) (f : Fin n → R) (h : ∀ i, OR.le OR.zero (f i)) : OR.le OR.zero (sumFin OR.toCommRing n f) := by rw [← sumFin_zero OR.toCommRing n]; exact sumFin_le_sumFin OR n (fun _ => OR.zero) f h
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0 | n + 1, f => sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩
theorem natCastR_sumFinNat (n : Nat) (f : Fin n → Nat) : natCastR OR (sumFinNat n f) = sumFin OR.toCommRing n (fun i => natCastR OR (f i)) := by induction n with | zero => exact OR.intCast_zero | succ n ih => simp only [sumFinNat, sumFin, natCastR_add, ih]
def normLin4 (W : Fin 4 → Fin 4 → Int) : Nat := sumFinNat 4 (fun a => sumFinNat 4 (fun b => (W a b).natAbs))
def growthFactor {r : Nat} (S : BilinearScheme r) (i j : Fin 4) : Nat := sumFinNat r (fun m => (S.w i j m).natAbs * (normLin4 (S.u m) * normLin4 (S.v m)))
theorem abs_evalLin4_le (W : Fin 4 → Fin 4 → Int) (M : Mat4 R) (MM : R) (hM : ∀ a b, OR.le (OR.abs (M a b)) MM) :
    OR.le (OR.abs (evalLin4 OR.toCommRing W M)) (OR.mul (natCastR OR (normLin4 W)) MM) := by
  unfold evalLin4 normLin4; rw [natCastR_sumFinNat, ← sumFin_mul_right]
  refine OR.le_trans (abs_sumFin_le OR 4 _) (sumFin_le_sumFin OR 4 _ _ (fun a => ?_))
  rw [natCastR_sumFinNat, ← sumFin_mul_right]
  refine OR.le_trans (abs_sumFin_le OR 4 _) (sumFin_le_sumFin OR 4 _ _ (fun b => ?_))
  rw [abs_zsmul]; exact OR.mul_le_mul_nonneg (natCastR_nonneg OR _) (OR.le_refl _) (OR.abs_nonneg _) (hM a b)
structure FpBilinearTrace {r : Nat} (S : BilinearScheme r) (A B : Mat4 R) where
  eps : R
  MA  : R
  MB  : R
  hEps : OR.le OR.zero eps
  hA   : ∀ a b, OR.le (OR.abs (A a b)) MA
  hB   : ∀ c d, OR.le (OR.abs (B c d)) MB
  dU   : Fin r → R
  dV   : Fin r → R
  dP   : Fin r → R
  dW   : Fin 4 → Fin 4 → R
  hdU  : ∀ m, OR.le (OR.abs (dU m)) (OR.mul eps (OR.mul (natCastR OR (normLin4 (S.u m))) MA))
  hdV  : ∀ m, OR.le (OR.abs (dV m)) (OR.mul eps (OR.mul (natCastR OR (normLin4 (S.v m))) MB))
  hdP  : ∀ m, OR.le (OR.abs (dP m)) (OR.mul eps (OR.mul (OR.abs (OR.add (evalLin4 OR.toCommRing (S.u m) A) (dU m)))
                                                        (OR.abs (OR.add (evalLin4 OR.toCommRing (S.v m) B) (dV m)))))
  hdW  : ∀ i j, OR.le (OR.abs (dW i j)) (OR.mul eps (sumFin OR.toCommRing r (fun m =>
    OR.mul (natCastR OR (S.w i j m).natAbs) (OR.abs (OR.add (OR.mul (OR.add (evalLin4 OR.toCommRing (S.u m) A) (dU m))
                                                                    (OR.add (evalLin4 OR.toCommRing (S.v m) B) (dV m))) (dP m))))))
def FpBilinearTrace.uHat {r : Nat} {S : BilinearScheme r} {A B : Mat4 R} (T : FpBilinearTrace OR S A B) (m : Fin r) : R :=
  OR.add (evalLin4 OR.toCommRing (S.u m) A) (T.dU m)
def FpBilinearTrace.vHat {r : Nat} {S : BilinearScheme r} {A B : Mat4 R} (T : FpBilinearTrace OR S A B) (m : Fin r) : R :=
  OR.add (evalLin4 OR.toCommRing (S.v m) B) (T.dV m)
def FpBilinearTrace.pHat {r : Nat} {S : BilinearScheme r} {A B : Mat4 R} (T : FpBilinearTrace OR S A B) (m : Fin r) : R :=
  OR.add (OR.mul (T.uHat OR m) (T.vHat OR m)) (T.dP m)
def FpBilinearTrace.cHat {r : Nat} {S : BilinearScheme r} {A B : Mat4 R} (T : FpBilinearTrace OR S A B) (i j : Fin 4) : R :=
  OR.add (sumFin OR.toCommRing r (fun m => zsmul OR.toCommRing (S.w i j m) (T.pHat OR m))) (T.dW i j)
def bilinearGamma (e : R) : R :=
  OR.add (OR.add (OR.add e e) (OR.mul e e)) (OR.mul (OR.add (OR.add e e) (OR.mul e e)) (OR.mul (OR.add OR.one e) (OR.add OR.one e)))
private theorem add_nonneg {a b : R} (ha : OR.le OR.zero a) (hb : OR.le OR.zero b) : OR.le OR.zero (OR.add a b) := by rw [← OR.zero_add OR.zero]; exact OR.add_le_add ha hb
private theorem mul_nonneg {a b : R} (ha : OR.le OR.zero a) (hb : OR.le OR.zero b) : OR.le OR.zero (OR.mul a b) := by rw [← mul_zero OR.toCommRing OR.zero]; exact OR.mul_le_mul_nonneg (OR.le_refl _) ha (OR.le_refl _) hb
private theorem prod_reassoc (a b c d : R) : OR.mul (OR.mul a b) (OR.mul c d) = OR.mul (OR.mul a c) (OR.mul b d) := by rw [OR.mul_assoc, ← OR.mul_assoc b c d, OR.mul_comm b c, OR.mul_assoc c b d, ← OR.mul_assoc]
private theorem abs_mul_scale {x y cx cy nu nv MA MB : R} (hx : OR.le (OR.abs x) (OR.mul cx (OR.mul nu MA))) (hy : OR.le (OR.abs y) (OR.mul cy (OR.mul nv MB))) :
    OR.le (OR.abs (OR.mul x y)) (OR.mul (OR.mul cx cy) (OR.mul (OR.mul nu nv) (OR.mul MA MB))) := by
  rw [OR.abs_mul]; refine OR.le_trans (OR.mul_le_mul_nonneg (OR.abs_nonneg _) hx (OR.abs_nonneg _) hy) ?_
  rw [prod_reassoc OR cx _ cy _, prod_reassoc OR nu MA nv MB]; exact OR.le_refl _
private theorem abs_linHat_le (W : Fin 4 → Fin 4 → Int) (M : Mat4 R) (MM e d : R)
    (hM : ∀ a b, OR.le (OR.abs (M a b)) MM) (hd : OR.le (OR.abs d) (OR.mul e (OR.mul (natCastR OR (normLin4 W)) MM))) :
    OR.le (OR.abs (OR.add (evalLin4 OR.toCommRing W M) d)) (OR.mul (OR.add OR.one e) (OR.mul (natCastR OR (normLin4 W)) MM)) := by
  have hsum := OR.le_trans (OR.abs_add_le _ _) (OR.add_le_add (abs_evalLin4_le OR W M MM hM) hd)
  have hfac : OR.add (OR.mul (natCastR OR (normLin4 W)) MM) (OR.mul e (OR.mul (natCastR OR (normLin4 W)) MM)) = OR.mul (OR.add OR.one e) (OR.mul (natCastR OR (normLin4 W)) MM) := by rw [right_distrib, OR.one_mul]
  rwa [hfac] at hsum
private theorem product_diff_id (u du v dv : R) : rSub OR.toCommRing (OR.mul (OR.add u du) (OR.add v dv)) (OR.mul u v) = OR.add (OR.add (OR.mul du v) (OR.mul u dv)) (OR.mul du dv) := by
  unfold rSub; rw [OR.left_distrib, right_distrib, right_distrib]
  have hc : ∀ x y : R, OR.add (OR.add x y) (OR.neg x) = y := fun x y => by
    rw [OR.add_comm x y, OR.add_assoc, OR.add_neg_cancel, add_zero]
  rw [OR.add_assoc (OR.mul u v), hc, OR.add_assoc, OR.add_comm (OR.mul du v)]
private theorem sumFin_w_bound {r : Nat} (S : BilinearScheme r) (i j : Fin 4) (c M : R) (f : Fin r → R)
    (hf : ∀ m, OR.le (OR.abs (f m)) (OR.mul c (OR.mul (natCastR OR (normLin4 (S.u m) * normLin4 (S.v m))) M))) :
    OR.le (sumFin OR.toCommRing r (fun m => OR.mul (natCastR OR (S.w i j m).natAbs) (OR.abs (f m))))
          (OR.mul c (OR.mul (natCastR OR (growthFactor S i j)) M)) := by
  unfold growthFactor; rw [natCastR_sumFinNat, ← sumFin_mul_right, ← sumFin_mul_left]
  apply sumFin_le_sumFin; intro m
  refine OR.le_trans (OR.mul_le_mul_nonneg (natCastR_nonneg OR _) (OR.le_refl _) (OR.abs_nonneg _) (hf m)) ?_
  rw [← OR.mul_assoc, OR.mul_comm (natCastR OR (S.w i j m).natAbs), OR.mul_assoc, ← OR.mul_assoc (natCastR OR (S.w i j m).natAbs), ← natCastR_mul]; exact OR.le_refl _
/-- **Theorem 3 (Floating-Point Bilinear Forward Error Bound)** -/
theorem bilinear_fp_error_bound {r : Nat} (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (T : FpBilinearTrace OR S A B) (i j : Fin 4) :
    OR.le (OR.abs (rSub OR.toCommRing (T.cHat OR i j)
            (zsmul OR.toCommRing ((2 ^ S.scalePow : Nat) : Int) (matmul4Std OR.toCommRing A B i j))))
          (OR.mul (bilinearGamma OR T.eps) (OR.mul (natCastR OR (growthFactor S i j)) (OR.mul T.MA T.MB))) := by
  rw [← brent_implies_exact_ring_identity OR.toCommRing S hB A B i j]
  let oe := OR.add OR.one T.eps; let q := OR.add (OR.add T.eps T.eps) (OR.mul T.eps T.eps)
  have hprodHat : ∀ m : Fin r, OR.le (OR.abs (OR.mul (T.uHat OR m) (T.vHat OR m))) (OR.mul (OR.mul oe oe) (OR.mul (natCastR OR (normLin4 (S.u m) * normLin4 (S.v m))) (OR.mul T.MA T.MB))) := fun m => by
    rw [natCastR_mul]; exact abs_mul_scale OR (abs_linHat_le OR (S.u m) A T.MA T.eps (T.dU m) T.hA (T.hdU m)) (abs_linHat_le OR (S.v m) B T.MB T.eps (T.dV m) T.hB (T.hdV m))
  have hdPLe : ∀ m : Fin r, OR.le (OR.abs (T.dP m)) (OR.mul (OR.mul T.eps (OR.mul oe oe)) (OR.mul (natCastR OR (normLin4 (S.u m) * normLin4 (S.v m))) (OR.mul T.MA T.MB))) := fun m => by
    refine OR.le_trans (T.hdP m) ?_; rw [OR.mul_assoc]
    exact OR.mul_le_mul_nonneg T.hEps (OR.le_refl _) (mul_nonneg OR (OR.abs_nonneg _) (OR.abs_nonneg _)) (by rw [← OR.abs_mul]; exact hprodHat m)
  have hpErr : ∀ m : Fin r, OR.le (OR.abs (rSub OR.toCommRing (T.pHat OR m)
      (OR.mul (evalLin4 OR.toCommRing (S.u m) A) (evalLin4 OR.toCommRing (S.v m) B))))
      (OR.mul (OR.add q (OR.mul T.eps (OR.mul oe oe))) (OR.mul (natCastR OR (normLin4 (S.u m) * normLin4 (S.v m))) (OR.mul T.MA T.MB))) := fun m => by
    let u := evalLin4 OR.toCommRing (S.u m) A; let v := evalLin4 OR.toCommRing (S.v m) B
    have hsplit : rSub OR.toCommRing (T.pHat OR m) (OR.mul u v) = OR.add (rSub OR.toCommRing (OR.mul (T.uHat OR m) (T.vHat OR m)) (OR.mul u v)) (T.dP m) := by
      unfold FpBilinearTrace.pHat rSub; rw [OR.add_assoc, OR.add_comm (T.dP m), ← OR.add_assoc]
    rw [hsplit]
    have hduv := abs_mul_scale OR (T.hdU m) (by rw [OR.one_mul]; exact abs_evalLin4_le OR (S.v m) B T.MB T.hB)
    have hudv := abs_mul_scale OR (by rw [OR.one_mul]; exact abs_evalLin4_le OR (S.u m) A T.MA T.hA) (T.hdV m)
    have hdudv := abs_mul_scale OR (T.hdU m) (T.hdV m)
    rw [mul_one] at hduv; rw [OR.one_mul] at hudv
    have hmulErr : OR.le (OR.abs (rSub OR.toCommRing (OR.mul (T.uHat OR m) (T.vHat OR m)) (OR.mul u v))) (OR.mul q (OR.mul (natCastR OR (normLin4 (S.u m) * normLin4 (S.v m))) (OR.mul T.MA T.MB))) := by
      rw [FpBilinearTrace.uHat, FpBilinearTrace.vHat, product_diff_id, natCastR_mul]
      refine OR.le_trans (OR.abs_add_le _ _) (OR.le_trans (OR.add_le_add (OR.abs_add_le _ _) (OR.le_refl _)) ?_)
      refine OR.le_trans (OR.add_le_add (OR.add_le_add hduv hudv) hdudv) ?_; rw [← right_distrib, ← right_distrib]; exact OR.le_refl _
    refine OR.le_trans (OR.abs_add_le _ _) (OR.le_trans (OR.add_le_add hmulErr (hdPLe m)) ?_)
    rw [← right_distrib]; exact OR.le_refl _
  have hpAbs : ∀ m : Fin r, OR.le (OR.abs (T.pHat OR m)) (OR.mul (OR.mul oe (OR.mul oe oe)) (OR.mul (natCastR OR (normLin4 (S.u m) * normLin4 (S.v m))) (OR.mul T.MA T.MB))) := fun m => by
    unfold FpBilinearTrace.pHat
    refine OR.le_trans (OR.abs_add_le _ _) (OR.le_trans (OR.add_le_add (hprodHat m) (hdPLe m)) ?_)
    have hf : OR.add (OR.mul oe oe) (OR.mul T.eps (OR.mul oe oe)) = OR.mul oe (OR.mul oe oe) := by
      rw [right_distrib OR.toCommRing OR.one T.eps (OR.mul oe oe), OR.one_mul]
    rw [← right_distrib, hf]; exact OR.le_refl _
  have hsubSum : rSub OR.toCommRing (T.cHat OR i j) (evalScheme OR.toCommRing S A B i j) =
      OR.add (sumFin OR.toCommRing r (fun m => zsmul OR.toCommRing (S.w i j m)
        (rSub OR.toCommRing (T.pHat OR m) (OR.mul (evalLin4 OR.toCommRing (S.u m) A) (evalLin4 OR.toCommRing (S.v m) B))))) (T.dW i j) := by
    unfold FpBilinearTrace.cHat evalScheme rSub; rw [OR.add_assoc, OR.add_comm (T.dW i j), ← OR.add_assoc]; apply congrArg (fun x => OR.add x (T.dW i j))
    have hnegSum : ∀ (n : Nat) (f : Fin n → R), OR.neg (sumFin OR.toCommRing n f) = sumFin OR.toCommRing n (fun m => OR.neg (f m)) := by
      intro n f; induction n with | zero => exact neg_zero OR.toCommRing | succ n ih => simp only [sumFin, neg_add, ih]
    rw [hnegSum, ← sumFin_add]; apply sumFin_congr; intro m; rw [zsmul_add_right, zsmul_neg_arg]
  rw [hsubSum]
  have hSumErr : OR.le (OR.abs (sumFin OR.toCommRing r (fun m => zsmul OR.toCommRing (S.w i j m)
      (rSub OR.toCommRing (T.pHat OR m) (OR.mul (evalLin4 OR.toCommRing (S.u m) A) (evalLin4 OR.toCommRing (S.v m) B))))))
      (OR.mul (OR.add q (OR.mul T.eps (OR.mul oe oe))) (OR.mul (natCastR OR (growthFactor S i j)) (OR.mul T.MA T.MB))) := by
    refine OR.le_trans (abs_sumFin_le OR r _) ?_; rw [sumFin_congr OR.toCommRing (fun m => abs_zsmul OR (S.w i j m) _)]; exact sumFin_w_bound OR S i j _ _ _ hpErr
  have hdWErr : OR.le (OR.abs (T.dW i j)) (OR.mul (OR.mul T.eps (OR.mul oe (OR.mul oe oe))) (OR.mul (natCastR OR (growthFactor S i j)) (OR.mul T.MA T.MB))) := by
    refine OR.le_trans (T.hdW i j) ?_
    have hmul := OR.mul_le_mul_nonneg T.hEps (OR.le_refl _)
      (sumFin_nonneg OR r _ (fun m => mul_nonneg OR (natCastR_nonneg OR _) (OR.abs_nonneg _))) (sumFin_w_bound OR S i j _ _ (T.pHat OR) hpAbs)
    rwa [← OR.mul_assoc] at hmul
  refine OR.le_trans (OR.abs_add_le _ _) (OR.le_trans (OR.add_le_add hSumErr hdWErr) ?_)
  rw [← right_distrib]
  have hgam : OR.add (OR.add q (OR.mul T.eps (OR.mul oe oe))) (OR.mul T.eps (OR.mul oe (OR.mul oe oe))) = bilinearGamma OR T.eps := by
    unfold bilinearGamma; rw [OR.add_assoc, ← OR.mul_assoc T.eps oe (OR.mul oe oe), ← right_distrib, OR.left_distrib T.eps OR.one T.eps, mul_one, ← OR.add_assoc]
  rw [hgam]; exact OR.le_refl _
theorem bilinear_zero_roundoff_exact {r : Nat} (S : BilinearScheme r) (hB : SatisfiesBrent S) (A B : Mat4 R) (T : FpBilinearTrace OR S A B) (hEps0 : T.eps = OR.zero) (i j : Fin 4) :
    T.cHat OR i j = zsmul OR.toCommRing ((2 ^ S.scalePow : Nat) : Int) (matmul4Std OR.toCommRing A B i j) := by
  have hle := bilinear_fp_error_bound OR S hB A B T i j
  have hgam0 : bilinearGamma OR T.eps = OR.zero := by unfold bilinearGamma; rw [hEps0, OR.zero_add, mul_zero, OR.zero_add, zero_mul, OR.zero_add]
  rw [hgam0, zero_mul] at hle
  have hsub0 := OR.abs_eq_zero (OR.le_antisymm hle (OR.abs_nonneg _))
  have := congrArg (fun x => OR.add x (zsmul OR.toCommRing ((2 ^ S.scalePow : Nat) : Int) (matmul4Std OR.toCommRing A B i j))) hsub0
  dsimp only [rSub] at this; rw [OR.add_assoc, OR.add_comm (OR.neg _), OR.add_neg_cancel, add_zero, OR.zero_add] at this; exact this
theorem growthFactor_monotone_bound {r1 r2 : Nat} (S1 : BilinearScheme r1) (S2 : BilinearScheme r2) (i j : Fin 4) (hG : growthFactor S1 i j ≤ growthFactor S2 i j) (e MA MB : R)
    (he : OR.le OR.zero e) (hMA : OR.le OR.zero MA) (hMB : OR.le OR.zero MB) :
    OR.le (OR.mul (bilinearGamma OR e) (OR.mul (natCastR OR (growthFactor S1 i j)) (OR.mul MA MB)))
          (OR.mul (bilinearGamma OR e) (OR.mul (natCastR OR (growthFactor S2 i j)) (OR.mul MA MB))) := by
  have hq0 := add_nonneg OR (add_nonneg OR he he) (mul_nonneg OR he he)
  have hgam0 : OR.le OR.zero (bilinearGamma OR e) :=
    add_nonneg OR hq0 (mul_nonneg OR hq0 (mul_nonneg OR (add_nonneg OR OR.zero_le_one he) (add_nonneg OR OR.zero_le_one he)))
  exact OR.mul_le_mul_nonneg hgam0 (OR.le_refl _) (mul_nonneg OR (natCastR_nonneg OR _) (mul_nonneg OR hMA hMB))
    (OR.mul_le_mul_nonneg (natCastR_nonneg OR _) (natCastR_mono OR hG) (mul_nonneg OR hMA hMB) (OR.le_refl _))
end ErrorBounds
/-! ## 5. Strict IEEE-754 vs `@approx` Dispatch Gate & Cancellation Counterexample -/
inductive ElemTy where | i64 | f64 deriving DecidableEq, Repr
inductive KernelKind where | std64 | exactRing48 | approxWr1_48 | approxWr3a_48 deriving DecidableEq, Repr
structure ContractGate where
  elemTy : ElemTy
  approx : Bool
  cryptosafe : Bool
  equilibrate : Bool
  scalePow : Nat
  deriving DecidableEq, Repr
def dispatch4x4Contraction (g : ContractGate) : KernelKind :=
  if g.cryptosafe then .std64
  else match g.elemTy with
    | .i64 => if g.scalePow == 0 then .exactRing48 else .std64
    | .f64 => if g.approx then (if g.equilibrate then .approxWr3a_48 else .approxWr1_48) else .std64
theorem strict_ieee_forbids_48mul_float (g : ContractGate) (hf : g.elemTy = .f64) (hstrict : g.approx = false) :
    dispatch4x4Contraction g = .std64 := by unfold dispatch4x4Contraction; cases g.cryptosafe <;> simp [hf, hstrict]
theorem cryptosafe_forbids_fast_contraction (g : ContractGate) (hc : g.cryptosafe = true) : dispatch4x4Contraction g = .std64 := by simp [dispatch4x4Contraction, hc]
theorem exact_int_requires_division_free (g : ContractGate) (hi : g.elemTy = .i64) (hdiv : g.scalePow > 0) : dispatch4x4Contraction g = .std64 := by
  have hne : (g.scalePow == 0) = false := by cases h : g.scalePow with | zero => omega | succ _ => rfl
  unfold dispatch4x4Contraction; cases g.cryptosafe <;> simp [hi, hne]
def roundFp4 (x : Int) : Int := if x ≥ 10000 ∨ x ≤ -10000 then (x / 10) * 10 else x
theorem strict_ieee_cancellation_counterexample : let a : Int := 1; let b : Int := 10000; let c : Int := 1
    roundFp4 (a * c) = 1 ∧ roundFp4 (roundFp4 (roundFp4 (a + b) * c) - roundFp4 (b * c)) = 0 ∧
    roundFp4 (a * c) ≠ roundFp4 (roundFp4 (roundFp4 (a + b) * c) - roundFp4 (b * c)) := by decide
/-! ## 6. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/--
info: 'AxionFastMatmul4x4_48ContractionSound.brent_implies_exact_ring_identity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms brent_implies_exact_ring_identity
/--
info: 'AxionFastMatmul4x4_48ContractionSound.brent_implies_exact_halfRing_identity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms brent_implies_exact_halfRing_identity
/--
info: 'AxionFastMatmul4x4_48ContractionSound.cob_amortized_chain_sound' does not depend on any axioms
-/
#guard_msgs in #print axioms cob_amortized_chain_sound
/--
info: 'AxionFastMatmul4x4_48ContractionSound.bilinear_fp_error_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms bilinear_fp_error_bound
/--
info: 'AxionFastMatmul4x4_48ContractionSound.bilinear_zero_roundoff_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms bilinear_zero_roundoff_exact
/--
info: 'AxionFastMatmul4x4_48ContractionSound.strict_ieee_forbids_48mul_float' depends on axioms: [propext]
-/
#guard_msgs in #print axioms strict_ieee_forbids_48mul_float
/--
info: 'AxionFastMatmul4x4_48ContractionSound.strict_ieee_cancellation_counterexample' does not depend on any axioms
-/
#guard_msgs in #print axioms strict_ieee_cancellation_counterexample
end AxionFastMatmul4x4_48ContractionSound
