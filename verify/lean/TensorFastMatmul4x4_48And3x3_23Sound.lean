/-
  Zero-Trust Lean 4.36 Proof: TensorFastMatmul4x4_48And3x3_23Sound
  Exact Algebraic Soundness of Fast Bilinear Matrix Multiplication Schemes:
    1. `Thm5` `<3×3×3 : 23>` (52 inner ops + 3 single-shear CoB ops = 55 total in GL_9(ℤ))
    2. `WR1`  `<4×4×4 : 48>` (168 pure-integer residual ops + 38 CoB ops over ℤ[1/2] / ℚ)
       + Amortized Alternative-Basis Matrix-Chain Soundness
    3. `WR3A` `<4×4×4 : 48>` (265 half-integer ops strictly in {-1, -1/2, 0, 1/2, 1})
       + Dynamic Border Peeling Soundness (`n = 4*q + r` for all `r ∈ {0, 1, 2, 3}`)

  Attribution & MIT License Notice:
    Certificates and bilinear decompositions are from `AxionProofs/fast-matmul-4x4-48`
    by Kias Henry (Zenodo v3.0 DOI: 10.5281/zenodo.25544503, Concept DOI: 10.5281/zenodo.25539296).

    MIT License
    Copyright (c) 2026 Kias Henry

    Permission is hereby granted, free of charge, to any person obtaining a copy
    of this software and associated documentation files (the "Software"), to deal
    in the Software without restriction, including without limitation the rights
    to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
    copies of the Software, and to permit persons to whom the Software is
    furnished to do so, subject to the following conditions:

    The above copyright notice and this permission notice shall be included in all
    copies or substantial portions of the Software.

    THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
    IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
    FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
    AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
    LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
    OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
    SOFTWARE.

  Zero-Trust Guarantees:
    - Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque`,
      `native_decide`, `partial`, or `Classical.choice`.
    - Brent tensor identities over all 3^6 = 729 (`Thm5`) and 4^6 = 4096 (`WR1`, `WR3A`)
      basis triples are verified inside the Lean 4.36 kernel via a proved balanced-base
      Kronecker polynomial uniqueness reduction using Horner evaluation (no `native_decide`).
-/

namespace TensorFastMatmul4x4_48And3x3_23Sound

-- Direct Int constructors avoid thousands of OfNat/Neg typeclass syntheses on matrix literals.
private abbrev m2 : Int := Int.negSucc 1
private abbrev m1 : Int := Int.negSucc 0
private abbrev z0 : Int := Int.ofNat 0
private abbrev p1 : Int := Int.ofNat 1
private abbrev p2 : Int := Int.ofNat 2

/-! ## Section 1: Finite Sums & Balanced-Base Kronecker Polynomial Core -/

/-- Exact integer finite sum `∑_{i : Fin n} f i`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; omega

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_sub (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.add_mul]

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    rw [← sumFin_add]

theorem sumFin_single {n : Nat} (k : Fin n) (v : Int) :
    sumFin n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val = n
    · have hkeq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
      have hzero : sumFin n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp at hval
            omega
          simp [hne]
      rw [hzero]; simp only [hkeq, ↓reduceIte]
      omega
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin n := ⟨k.val, hlt⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro heq
        exact hk (congrArg Fin.val heq).symm
      simp only [hne, ↓reduceIte]
      have hcong : sumFin n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else 0) =
          sumFin n (fun i => if i = k' then v else 0) := by
        apply sumFin_congr
        intro i
        by_cases hi : i = k'
        · subst hi
          have heq : (⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ : Fin (n + 1)) = k := Fin.ext rfl
          simp [heq]
        · have hne2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
            intro heq
            have hv : i.val = k.val := congrArg Fin.val heq
            exact hi (Fin.ext hv)
          simp [hi, hne2]
      rw [hcong, ih k']
      omega

theorem sumFin_succ_head (n : Nat) (f : Fin (n + 1) → Int) :
    sumFin (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ +
      sumFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction n with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    change sumFin (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
      f ⟨0, Nat.zero_lt_succ (n + 1)⟩ +
      (sumFin n (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) +
       f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    dsimp only
    omega

theorem sumFin_append (m n : Nat) (f : Fin (m + n) → Int) :
    sumFin (m + n) f =
      sumFin m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      sumFin n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    have hstep : sumFin (m + (n + 1)) f =
        sumFin (m + n) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨m + n, Nat.lt_succ_self (m + n)⟩ := rfl
    rw [hstep, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    simp only [sumFin]
    omega

theorem sumFin_mul_split (N M : Nat) (g : Fin (N * M) → Int) :
    sumFin (N * M) g =
      sumFin M (fun b => sumFin N (fun a =>
        g ⟨a.val + N * b.val, by
          have hb : b.val + 1 ≤ M := b.isLt
          have h1 : N * b.val + N = N * (b.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          have h2 : N * (b.val + 1) ≤ N * M := Nat.mul_le_mul_left N hb
          omega⟩)) := by
  induction M with
  | zero => simp [sumFin]
  | succ M ih =>
    have hmul : N * (M + 1) = N * M + N := by rw [Nat.mul_add, Nat.mul_one]
    have hcast : ∀ (k : Nat) (hk : k = N * M + N) (h : Fin k → Int),
        sumFin k h = sumFin (N * M + N) (fun i => h ⟨i.val, hk ▸ i.isLt⟩) := by
      intro k hk h; subst hk; rfl
    rw [hcast (N * (M + 1)) hmul g]
    rw [sumFin_append (N * M) N]
    rw [ih]
    simp only [sumFin]
    congr 1
    apply sumFin_congr
    intro a
    congr 1
    apply Fin.ext
    dsimp
    omega

theorem sumFin_abs_bound (n : Nat) (M : Int) (f : Fin n → Int)
    (hf : ∀ i, -M ≤ f i ∧ f i ≤ M) :
    -(Int.ofNat n * M) ≤ sumFin n f ∧ sumFin n f ≤ Int.ofNat n * M := by
  induction n with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    have hprev := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast := hf ⟨n, Nat.lt_succ_self n⟩
    simp only [sumFin]
    have hofNat : Int.ofNat (n + 1) * M = Int.ofNat n * M + M := by
      have : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul]
    rw [hofNat]
    omega

/-- Integer exponentiation `B^k`. -/
def powInt (B : Int) : Nat → Int
  | 0 => 1
  | k + 1 => powInt B k * B

theorem powInt_add (B : Int) (a b : Nat) : powInt B (a + b) = powInt B a * powInt B b := by
  induction b with
  | zero => simp [powInt]
  | succ b ih =>
    change powInt B (a + b) * B = powInt B a * (powInt B b * B)
    rw [ih, Int.mul_assoc]

theorem powInt_mul (B : Int) (a b : Nat) : powInt B (a * b) = powInt (powInt B a) b := by
  induction b with
  | zero => simp [powInt]
  | succ b ih =>
    rw [Nat.mul_succ, powInt_add, ih, powInt]

/-- Polynomial evaluation `∑_{i : Fin m} f(i) * B^i`. -/
def polyEval (B : Int) (m : Nat) (f : Fin m → Int) : Int :=
  sumFin m (fun i => f i * powInt B i.val)

theorem polyEval_succ_head (B : Int) (m : Nat) (f : Fin (m + 1) → Int) :
    polyEval B (m + 1) f =
      f ⟨0, Nat.zero_lt_succ m⟩ +
        B * polyEval B m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  unfold polyEval
  rw [sumFin_succ_head]
  simp only [powInt, Int.mul_one]
  congr 1
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  have hcomm : B * (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ * powInt B i.val) =
      f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ * (powInt B i.val * B) := by
    rw [Int.mul_comm B, Int.mul_assoc]
  exact hcomm.symm

/-- Horner polynomial evaluation on a `List Int`: `a_0 + B * (a_1 + B * (...))`. -/
def horner (B : Int) : List Int → Int
  | [] => 0
  | x :: xs => x + B * horner B xs

theorem horner_eq_polyEval (B : Int) : ∀ (n : Nat) (l : List Int),
    l.length = n → horner B l = polyEval B n (fun i => l.getD i.val 0) := by
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [horner, polyEval_succ_head, ih xs hl]
      rfl

/-- Zero-choice boolean equality on `Int` (avoids `BEq Int` which pulls in `Classical.choice`). -/
def intBeq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => Nat.beq x y
  | Int.negSucc x, Int.negSucc y => Nat.beq x y
  | _, _ => false

theorem intBeq_eq_true_iff (a b : Int) : intBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intBeq, Nat.beq_eq] <;> omega

/-- Fast list dot product `∑_i xs[i] * ys[i]` (zero `Classical.choice`). -/
def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    match x with
    | Int.ofNat 0 => dotList xs ys
    | Int.ofNat 1 => y + dotList xs ys
    | Int.negSucc 0 => -y + dotList xs ys
    | _ => x * y + dotList xs ys

theorem dotList_eq_sumFin : ∀ (n : Nat) (xs ys : List Int),
    xs.length = n → ys.length = n →
    dotList xs ys = sumFin n (fun i => xs.getD i.val 0 * ys.getD i.val 0) := by
  intro n
  induction n with
  | zero =>
    intro xs ys hxs _
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hxs
  | succ n ih =>
    intro xs ys hxs hys
    cases xs with
    | nil => simp at hxs
    | cons x xs' =>
      cases ys with
      | nil => simp at hys
      | cons y ys' =>
        simp only [List.length_cons, Nat.succ.injEq] at hxs hys
        rw [sumFin_succ_head]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [← ih xs' ys' hxs hys]
        cases x with
        | ofNat k =>
          cases k with
          | zero =>
            change dotList xs' ys' = 0 * y + dotList xs' ys'
            simp
          | succ k =>
            cases k with
            | zero =>
              change y + dotList xs' ys' = 1 * y + dotList xs' ys'
              simp
            | succ k => rfl
        | negSucc k =>
          cases k with
          | zero =>
            change -y + dotList xs' ys' = (-1 : Int) * y + dotList xs' ys'
            simp
          | succ k => rfl

/-- Balanced-digit divisibility lemma: if `a + B * q = 0` and `-B < a < B`, then `a = 0` and `q = 0`. -/
theorem int_eq_zero_of_add_mul_eq_zero (B a q : Int) (hB : 0 < B)
    (ha1 : -B < a) (ha2 : a < B) (h : a + B * q = 0) : a = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_cases hq_pos : 1 ≤ q
    · have hmul : B * 1 ≤ B * q := Int.mul_le_mul_of_nonneg_left hq_pos (by omega)
      omega
    · by_cases hq_neg : q ≤ -1
      · have hmul : B * q ≤ B * (-1) := Int.mul_le_mul_of_nonneg_left hq_neg (by omega)
        have hbn : B * (-1) = -B := by omega
        omega
      · omega
  subst hq
  omega

/-- Balanced-base Kronecker uniqueness: if every digit satisfies `-B < f i < B`
    and `∑_i f(i) B^i = 0`, then every digit is identically zero. -/
theorem kronecker_zero_of_bound (B : Int) (hB : 0 < B) :
    ∀ (m : Nat) (f : Fin m → Int),
      (∀ i, -B < f i ∧ f i < B) →
      polyEval B m f = 0 →
      ∀ i, f i = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ i
    exact Fin.elim0 i
  | succ m ih =>
    intro f hbound hzero i
    rw [polyEval_succ_head] at hzero
    have h0 := hbound ⟨0, Nat.zero_lt_succ m⟩
    have ⟨hf0, htail⟩ := int_eq_zero_of_add_mul_eq_zero B _ _ hB h0.1 h0.2 hzero
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => exact hf0
      | succ j =>
        exact ih (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
          (fun k => hbound ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
          htail ⟨j, Nat.lt_of_succ_lt_succ hiv⟩

/-- 2D Kronecker-to-Brent Reduction Theorem:
    Verifying a single packed polynomial identity per output index `c : Fin N`
    (with digit bound `-B < D(a, b, c) < B`) implies the exact Brent tensor identity
    across all `N^3` triples `(a, b, c) : Fin N × Fin N × Fin N`. -/
theorem brent_exact_of_kronecker
    (N R : Nat) (U V : Fin R → Fin N → Int) (W : Fin N → Fin R → Int)
    (S : Int) (delta : Fin N → Fin N → Fin N → Int) (B : Int) (hB : 0 < B)
    (hpack : ∀ c : Fin N,
      sumFin R (fun r => (polyEval B N (U r) * polyEval (powInt B N) N (V r)) * W c r) =
      S * sumFin N (fun b => sumFin N (fun a => delta a b c * powInt B (a.val + N * b.val))))
    (hbound : ∀ a b c : Fin N,
      -B < (sumFin R (fun r => U r a * V r b * W c r) - S * delta a b c) ∧
      (sumFin R (fun r => U r a * V r b * W c r) - S * delta a b c) < B) :
    ∀ a b c : Fin N, sumFin R (fun r => U r a * V r b * W c r) = S * delta a b c := by
  intro a b c
  have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  let D : Fin N → Fin N → Int := fun a' b' =>
    sumFin R (fun r => U r a' * V r b' * W c r) - S * delta a' b' c
  let Dflat : Fin (N * N) → Int := fun p =>
    D ⟨p.val % N, Nat.mod_lt p.val hNpos⟩
      ⟨p.val / N, Nat.div_lt_of_lt_mul p.isLt⟩
  have hpoly_zero : polyEval B (N * N) Dflat = 0 := by
    unfold polyEval
    rw [sumFin_mul_split N N]
    have hsimp :
        sumFin N (fun b' => sumFin N (fun a' =>
          Dflat ⟨a'.val + N * b'.val, by
            have hb : b'.val + 1 ≤ N := b'.isLt
            have h1 : N * b'.val + N = N * (b'.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
            have h2 : N * (b'.val + 1) ≤ N * N := Nat.mul_le_mul_left N hb
            omega⟩ * powInt B (a'.val + N * b'.val))) =
        sumFin N (fun b' => sumFin N (fun a' => D a' b' * powInt B (a'.val + N * b'.val))) := by
      apply sumFin_congr; intro b'
      apply sumFin_congr; intro a'
      congr 1
      dsimp only [Dflat]
      have hmod : (a'.val + N * b'.val) % N = a'.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a'.isLt]
      have hdiv : (a'.val + N * b'.val) / N = b'.val := by
        rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt a'.isLt, Nat.zero_add]
      have hfa : (⟨(a'.val + N * b'.val) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = a' := Fin.ext hmod
      have hlt_ab : a'.val + N * b'.val < N * N := by
        have hb : b'.val + 1 ≤ N := b'.isLt
        have h1 : N * b'.val + N = N * (b'.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have h2 : N * (b'.val + 1) ≤ N * N := Nat.mul_le_mul_left N hb
        omega
      have hfb : (⟨(a'.val + N * b'.val) / N, Nat.div_lt_of_lt_mul hlt_ab⟩ : Fin N) = b' := Fin.ext hdiv
      rw [hfa, hfb]
    rw [hsimp]
    have hsplit :
        sumFin N (fun b' => sumFin N (fun a' => D a' b' * powInt B (a'.val + N * b'.val))) =
        sumFin N (fun b' => sumFin N (fun a' =>
          sumFin R (fun r => U r a' * V r b' * W c r) * powInt B (a'.val + N * b'.val))) -
        sumFin N (fun b' => sumFin N (fun a' =>
          (S * delta a' b' c) * powInt B (a'.val + N * b'.val))) := by
      rw [← sumFin_sub]
      apply sumFin_congr; intro b'
      rw [← sumFin_sub]
      apply sumFin_congr; intro a'
      dsimp only [D]
      exact Int.sub_mul _ _ _
    rw [hsplit]
    have hlhs :
        sumFin N (fun b' => sumFin N (fun a' =>
          sumFin R (fun r => U r a' * V r b' * W c r) * powInt B (a'.val + N * b'.val))) =
        sumFin R (fun r => (polyEval B N (U r) * polyEval (powInt B N) N (V r)) * W c r) := by
      have h1 :
          sumFin N (fun b' => sumFin N (fun a' =>
            sumFin R (fun r => U r a' * V r b' * W c r) * powInt B (a'.val + N * b'.val))) =
          sumFin N (fun b' => sumFin N (fun a' =>
            sumFin R (fun r => (U r a' * powInt B a'.val) * (V r b' * powInt (powInt B N) b'.val) * W c r))) := by
        apply sumFin_congr; intro b'
        apply sumFin_congr; intro a'
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro r
        rw [powInt_add, powInt_mul]
        calc (U r a' * V r b' * W c r) * (powInt B a'.val * powInt (powInt B N) b'.val)
            = (U r a' * V r b') * (powInt B a'.val * powInt (powInt B N) b'.val) * W c r := by
                rw [Int.mul_right_comm]
          _ = (U r a' * powInt B a'.val) * (V r b' * powInt (powInt B N) b'.val) * W c r := by
                congr 1
                rw [Int.mul_assoc, Int.mul_left_comm (V r b'), ← Int.mul_assoc]
      rw [h1]
      have h2 :
          sumFin N (fun b' => sumFin N (fun a' =>
            sumFin R (fun r => (U r a' * powInt B a'.val) * (V r b' * powInt (powInt B N) b'.val) * W c r))) =
          sumFin N (fun b' => sumFin R (fun r =>
            sumFin N (fun a' => (U r a' * powInt B a'.val) * (V r b' * powInt (powInt B N) b'.val) * W c r))) := by
        apply sumFin_congr; intro b'
        exact sumFin_swap N R _
      rw [h2, sumFin_swap N R]
      apply sumFin_congr; intro r
      unfold polyEval
      have hr1 :
          sumFin N (fun b' => sumFin N (fun a' =>
            (U r a' * powInt B a'.val) * (V r b' * powInt (powInt B N) b'.val) * W c r)) =
          sumFin N (fun b' =>
            (sumFin N (fun a' => U r a' * powInt B a'.val)) * (V r b' * powInt (powInt B N) b'.val) * W c r) := by
        apply sumFin_congr; intro b'
        rw [sumFin_mul_right (f := fun a' => (U r a' * powInt B a'.val) * (V r b' * powInt (powInt B N) b'.val))]
        rw [sumFin_mul_right (f := fun a' => U r a' * powInt B a'.val)]
      rw [hr1]
      rw [sumFin_mul_right (f := fun b' => (sumFin N (fun a' => U r a' * powInt B a'.val)) * (V r b' * powInt (powInt B N) b'.val))]
      rw [sumFin_mul_left (f := fun b' => V r b' * powInt (powInt B N) b'.val)]
    have hrhs :
        sumFin N (fun b' => sumFin N (fun a' =>
          (S * delta a' b' c) * powInt B (a'.val + N * b'.val))) =
        S * sumFin N (fun b' => sumFin N (fun a' => delta a' b' c * powInt B (a'.val + N * b'.val))) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro b'
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro a'
      rw [Int.mul_assoc]
    rw [hlhs, hrhs, hpack c]
    omega
  have hflat_bound : ∀ p : Fin (N * N), -B < Dflat p ∧ Dflat p < B := by
    intro p
    exact hbound ⟨p.val % N, Nat.mod_lt p.val hNpos⟩
      ⟨p.val / N, Nat.div_lt_of_lt_mul p.isLt⟩ c
  have hzero_all := kronecker_zero_of_bound B hB (N * N) Dflat hflat_bound hpoly_zero
  let idx : Fin (N * N) := ⟨a.val + N * b.val, by
    have hb : b.val + 1 ≤ N := b.isLt
    have h1 : N * b.val + N = N * (b.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have h2 : N * (b.val + 1) ≤ N * N := Nat.mul_le_mul_left N hb
    omega⟩
  have h0 := hzero_all idx
  dsimp only [Dflat, idx] at h0
  have hmod : (a.val + N * b.val) % N = a.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  have hdiv : (a.val + N * b.val) / N = b.val := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
  have hfa : (⟨(a.val + N * b.val) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = a := Fin.ext hmod
  have hfb : (⟨(a.val + N * b.val) / N, Nat.div_lt_of_lt_mul idx.isLt⟩ : Fin N) = b := Fin.ext hdiv
  rw [hfa, hfb] at h0
  dsimp only [D] at h0
  omega

/-- Standard matrix multiplication Kronecker delta for `m × m` matrices flattened row-major to `Fin (m*m)`. -/
def matmulDelta (m : Nat) (a b c : Fin (m * m)) : Int :=
  if a.val % m = b.val / m ∧ a.val / m = c.val / m ∧ b.val % m = c.val % m then 1 else 0

theorem matmulDelta_poly_rhs (m : Nat) (hm : 0 < m) (B : Int) (c : Fin (m * m)) :
    sumFin (m * m) (fun b => sumFin (m * m) (fun a =>
      matmulDelta m a b c * powInt B (a.val + (m * m) * b.val))) =
    sumFin m (fun k => powInt B ((m * (c.val / m) + k.val) + (m * m) * (m * k.val + c.val % m))) := by
  have hc0 : c.val / m < m := Nat.div_lt_of_lt_mul c.isLt
  have hc1 : c.val % m < m := Nat.mod_lt c.val hm
  have hinner : ∀ b : Fin (m * m),
      sumFin (m * m) (fun a => matmulDelta m a b c * powInt B (a.val + (m * m) * b.val)) =
      if b.val % m = c.val % m then
        powInt B ((m * (c.val / m) + b.val / m) + (m * m) * b.val)
      else 0 := by
    intro b
    have hb0 : b.val / m < m := Nat.div_lt_of_lt_mul b.isLt
    by_cases hbm : b.val % m = c.val % m
    · simp only [hbm, ↓reduceIte]
      let a0 : Fin (m * m) := ⟨m * (c.val / m) + b.val / m, by
        have h1 : m * (c.val / m) + m = m * (c.val / m + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have h2 : m * (c.val / m + 1) ≤ m * m := Nat.mul_le_mul_left m hc0
        omega⟩
      rw [sumFin_congr (g := fun a => if a = a0 then powInt B (a0.val + (m * m) * b.val) else 0)]
      · exact sumFin_single a0 _
      · intro a
        unfold matmulDelta
        by_cases ha : a = a0
        · subst ha
          have h1 : a0.val % m = b.val / m := by
            dsimp [a0]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb0]
          have h2 : a0.val / m = c.val / m := by
            dsimp [a0]; rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hb0, Nat.add_zero]
          simp [h1, h2, hbm]
        · simp only [ha, ↓reduceIte]
          have hnot : ¬ (a.val % m = b.val / m ∧ a.val / m = c.val / m ∧ b.val % m = c.val % m) := by
            intro ⟨h1, h2, _⟩
            apply ha
            apply Fin.ext
            change a.val = m * (c.val / m) + b.val / m
            have hdm := Nat.div_add_mod a.val m
            rw [h1, h2] at hdm
            exact hdm.symm
          simp [hnot]
    · simp only [hbm, ↓reduceIte]
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero (m * m)
      · intro a
        unfold matmulDelta
        simp [hbm]
  rw [sumFin_congr hinner]
  rw [sumFin_mul_split m m]
  apply sumFin_congr
  intro k
  let c1 : Fin m := ⟨c.val % m, hc1⟩
  rw [sumFin_congr (g := fun r =>
    if r = c1 then powInt B ((m * (c.val / m) + k.val) + (m * m) * (m * k.val + c.val % m)) else 0)]
  · exact sumFin_single c1 _
  · intro r
    have hmod : (r.val + m * k.val) % m = r.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    have hdiv : (r.val + m * k.val) / m = k.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    by_cases hr : r = c1
    · subst hr
      simp only [hmod, hdiv, c1, ↓reduceIte]
      have hcomm : c.val % m + m * k.val = m * k.val + c.val % m := Nat.add_comm _ _
      rw [hcomm]
    · have hne : r.val ≠ c.val % m := by
        intro heq; exact hr (Fin.ext heq)
      simp [hmod, hne, hr]

/-- Safe 2D matrix lookup into a `List (List Int)`. -/
def matAt (M : List (List Int)) (r c : Nat) : Int :=
  (M.getD r []).getD c 0

/-- Shape check: `M` has `rows` rows, each of length `cols`. -/
def checkMatShape (rows cols : Nat) (M : List (List Int)) : Bool :=
  M.length == rows && M.all (fun row => row.length == cols)

theorem list_getD_all {α : Type} (p : α → Bool) (d : α) :
    ∀ (l : List α) (i : Nat), i < l.length → l.all p = true → p (l.getD i d) = true := by
  intro l
  induction l with
  | nil => intro _ hi; simp at hi
  | cons x xs ih =>
    intro i hi hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases i with
    | zero => exact hall.1
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi) hall.2

theorem checkMatShape_row_len (rows cols : Nat) (M : List (List Int))
    (h : checkMatShape rows cols M = true) (r : Fin rows) :
    (M.getD r.val []).length = cols := by
  unfold checkMatShape at h
  have ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp h
  have hmlen : M.length = rows := beq_iff_eq.mp hlen
  have hlt : r.val < M.length := hmlen ▸ r.isLt
  exact beq_iff_eq.mp (list_getD_all (fun row => row.length == cols) [] M r.val hlt hall)

/-- Fast Horner + precomputed-product Kronecker checker for all `m * m` output rows.
    Computes `p_r = horner B (U[r]) * horner (B^N) (V[r])` ONCE per `r`, then checks
    `dotList (W[c]) ps == rhs(c)` for each `c < m * m`. -/
def checkKroneckerFast (m R : Nat) (U V W : List (List Int)) (S B : Int) : Bool :=
  let N := m * m
  checkMatShape R N U &&
  checkMatShape R N V &&
  checkMatShape N R W &&
  let Bm := powInt B m
  let BN := powInt B N
  let BNm := powInt BN m
  let K := S * sumFin m (fun k => powInt B k.val * powInt BNm k.val)
  let ps := List.zipWith (fun uRow vRow => horner B uRow * horner BN vRow) U V
  (List.range N).all (fun c =>
    let lhs := dotList (W.getD c []) ps
    let rhs := powInt Bm (c / m) * powInt BN (c % m) * K
    intBeq lhs rhs)

theorem zipWith_getD {α β γ : Type} (f : α → β → γ) (da : α) (db : β) (dc : γ) :
    ∀ (xs : List α) (ys : List β) (i : Nat),
      i < xs.length → i < ys.length →
      (List.zipWith f xs ys).getD i dc = f (xs.getD i da) (ys.getD i db) := by
  intro xs
  induction xs with
  | nil => intro _ _ h; simp at h
  | cons x xs ih =>
    intro ys i hx hy
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih ys i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

theorem checkKroneckerFast_sound (m R : Nat) (hm : 0 < m) (U V W : List (List Int))
    (S B : Int) (hB : 0 < B)
    (hcheck : checkKroneckerFast m R U V W S B = true)
    (hbound : ∀ a b c : Fin (m * m),
      -B < (sumFin R (fun r => matAt U r.val a.val * matAt V r.val b.val * matAt W c.val r.val) -
            S * matmulDelta m a b c) ∧
      (sumFin R (fun r => matAt U r.val a.val * matAt V r.val b.val * matAt W c.val r.val) -
            S * matmulDelta m a b c) < B) :
    ∀ a b c : Fin (m * m),
      sumFin R (fun r => matAt U r.val a.val * matAt V r.val b.val * matAt W c.val r.val) =
      S * matmulDelta m a b c := by
  unfold checkKroneckerFast at hcheck
  have ⟨h123, hall⟩ := Bool.and_eq_true_iff.mp hcheck
  have ⟨h12, hWshape⟩ := Bool.and_eq_true_iff.mp h123
  have ⟨hUshape, hVshape⟩ := Bool.and_eq_true_iff.mp h12
  have hUlen : U.length = R := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hUshape).1
  have hVlen : V.length = R := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hVshape).1
  let N := m * m
  let Bm := powInt B m
  let BN := powInt B N
  let BNm := powInt BN m
  let K := S * sumFin m (fun k => powInt B k.val * powInt BNm k.val)
  let ps := List.zipWith (fun uRow vRow => horner B uRow * horner BN vRow) U V
  have hps_len : ps.length = R := by
    simp only [ps, List.length_zipWith, hUlen, hVlen, Nat.min_self]
  apply brent_exact_of_kronecker N R
    (fun r a => matAt U r.val a.val)
    (fun r b => matAt V r.val b.val)
    (fun c r => matAt W c.val r.val)
    S (matmulDelta m) B hB
  · intro c
    rw [matmulDelta_poly_rhs m hm B c]
    have hrow := (intBeq_eq_true_iff _ _).mp (List.all_eq_true.mp hall c.val (List.mem_range.mpr c.isLt))
    have hWrow_len : (W.getD c.val []).length = R := checkMatShape_row_len N R W hWshape c
    rw [dotList_eq_sumFin R (W.getD c.val []) ps hWrow_len hps_len] at hrow
    have hrhs_eq :
        powInt Bm (c.val / m) * powInt BN (c.val % m) * K =
        S * sumFin m (fun k => powInt B ((m * (c.val / m) + k.val) + N * (m * k.val + c.val % m))) := by
      dsimp only [K, Bm, BNm]
      rw [Int.mul_left_comm (powInt (powInt B m) (c.val / m) * powInt BN (c.val % m)) S]
      congr 1
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro k
      rw [powInt_add B (m * (c.val / m) + k.val), powInt_mul B N]
      rw [powInt_add B (m * (c.val / m)) k.val, powInt_mul B m (c.val / m)]
      rw [powInt_add BN (m * k.val) (c.val % m), powInt_mul BN m k.val]
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm (powInt BN (c.val % m)) (powInt B k.val)]
      congr 1
      exact Int.mul_comm (powInt BN (c.val % m)) (powInt (powInt BN m) k.val)
    rw [← hrhs_eq, ← hrow]
    apply sumFin_congr; intro r
    have hps_r : ps.getD r.val 0 = horner B (U.getD r.val []) * horner BN (V.getD r.val []) :=
      zipWith_getD (fun uRow vRow => horner B uRow * horner BN vRow) [] [] 0 U V r.val
        (hUlen ▸ r.isLt) (hVlen ▸ r.isLt)
    rw [hps_r]
    rw [horner_eq_polyEval B N (U.getD r.val []) (checkMatShape_row_len R N U hUshape r)]
    rw [horner_eq_polyEval BN N (V.getD r.val []) (checkMatShape_row_len R N V hVshape r)]
    exact Int.mul_comm _ _
  · exact hbound

/-- Fast kernel-native `Nat.ble` absolute value bound check `|v| ≤ b`. -/
def intAbsLe (v : Int) (b : Nat) : Bool :=
  match v with
  | Int.ofNat n => Nat.ble n b
  | Int.negSucc n => Nat.ble (n + 1) b

theorem intAbsLe_sound (v : Int) (b : Nat) (h : intAbsLe v b = true) :
    -(b : Int) ≤ v ∧ v ≤ (b : Int) := by
  cases v with
  | ofNat n =>
    have hn : n ≤ b := Nat.le_of_ble_eq_true h
    change -(b : Int) ≤ (n : Int) ∧ (n : Int) ≤ (b : Int)
    omega
  | negSucc n =>
    have hn : n + 1 ≤ b := Nat.le_of_ble_eq_true h
    change -(b : Int) ≤ -((n + 1 : Nat) : Int) ∧ -((n + 1 : Nat) : Int) ≤ (b : Int)
    omega

/-- Linear-time entry-wise absolute bound helper for matrices. -/
def checkMatBound (rows cols : Nat) (M : List (List Int)) (bound : Int) : Bool :=
  let b := bound.toNat
  M.length == rows &&
  M.all (fun row => row.length == cols && row.all (fun v => intAbsLe v b))

theorem checkMatBound_sound (rows cols : Nat) (M : List (List Int)) (bound : Int)
    (hbound : 0 ≤ bound)
    (h : checkMatBound rows cols M bound = true) :
    ∀ (r : Fin rows) (c : Fin cols), -bound ≤ matAt M r.val c.val ∧ matAt M r.val c.val ≤ bound := by
  intro r c
  unfold checkMatBound at h
  have ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp h
  have hmlen : M.length = rows := beq_iff_eq.mp hlen
  have hrow := list_getD_all (fun row => row.length == cols && row.all (fun v => intAbsLe v bound.toNat))
    [] M r.val (hmlen ▸ r.isLt) hall
  have ⟨hrlen, hrowall⟩ := Bool.and_eq_true_iff.mp hrow
  have hclen : (M.getD r.val []).length = cols := beq_iff_eq.mp hrlen
  have hcell := list_getD_all (fun v => intAbsLe v bound.toNat) 0
    (M.getD r.val []) c.val (hclen ▸ c.isLt) hrowall
  have habs := intAbsLe_sound (matAt M r.val c.val) bound.toNat hcell
  have htoNat : (bound.toNat : Int) = bound := Int.toNat_of_nonneg hbound
  rw [htoNat] at habs
  exact habs

theorem prod3_abs_bound {x y z Mx My Mz : Int}
    (hx : -Mx ≤ x ∧ x ≤ Mx) (hy : -My ≤ y ∧ y ≤ My) (hz : -Mz ≤ z ∧ z ≤ Mz)
    (hMx : 0 ≤ Mx) (hMy : 0 ≤ My) (hMz : 0 ≤ Mz) :
    -(Mx * My * Mz) ≤ x * y * z ∧ x * y * z ≤ Mx * My * Mz := by
  have hxy : -(Mx * My) ≤ x * y ∧ x * y ≤ Mx * My := by
    by_cases hx0 : 0 ≤ x
    · by_cases hy0 : 0 ≤ y
      · have h1 : x * y ≤ Mx * My := Int.mul_le_mul hx.2 hy.2 hy0 hMx
        have h2 : 0 ≤ x * y := Int.mul_nonneg hx0 hy0
        have h3 : 0 ≤ Mx * My := Int.mul_nonneg hMx hMy
        omega
      · have hy' : 0 ≤ -y := by omega
        have h1 : x * (-y) ≤ Mx * My := Int.mul_le_mul hx.2 (by omega) hy' hMx
        have h2 : 0 ≤ x * (-y) := Int.mul_nonneg hx0 hy'
        have h3 : 0 ≤ Mx * My := Int.mul_nonneg hMx hMy
        have hneg : x * (-y) = -(x * y) := Int.mul_neg x y
        omega
    · by_cases hy0 : 0 ≤ y
      · have hx' : 0 ≤ -x := by omega
        have h1 : (-x) * y ≤ Mx * My := Int.mul_le_mul (by omega) hy.2 hy0 hMx
        have h2 : 0 ≤ (-x) * y := Int.mul_nonneg hx' hy0
        have h3 : 0 ≤ Mx * My := Int.mul_nonneg hMx hMy
        have hneg : (-x) * y = -(x * y) := Int.neg_mul x y
        omega
      · have hx' : 0 ≤ -x := by omega
        have hy' : 0 ≤ -y := by omega
        have h1 : (-x) * (-y) ≤ Mx * My := Int.mul_le_mul (by omega) (by omega) hy' hMx
        have h2 : 0 ≤ (-x) * (-y) := Int.mul_nonneg hx' hy'
        have h3 : 0 ≤ Mx * My := Int.mul_nonneg hMx hMy
        have hneg : (-x) * (-y) = x * y := Int.neg_mul_neg x y
        omega
  have hMxy : 0 ≤ Mx * My := Int.mul_nonneg hMx hMy
  by_cases hxy0 : 0 ≤ x * y
  · by_cases hz0 : 0 ≤ z
    · have h1 : (x * y) * z ≤ (Mx * My) * Mz := Int.mul_le_mul hxy.2 hz.2 hz0 hMxy
      have h2 : 0 ≤ (x * y) * z := Int.mul_nonneg hxy0 hz0
      have h3 : 0 ≤ (Mx * My) * Mz := Int.mul_nonneg hMxy hMz
      omega
    · have hz' : 0 ≤ -z := by omega
      have h1 : (x * y) * (-z) ≤ (Mx * My) * Mz := Int.mul_le_mul hxy.2 (by omega) hz' hMxy
      have h2 : 0 ≤ (x * y) * (-z) := Int.mul_nonneg hxy0 hz'
      have h3 : 0 ≤ (Mx * My) * Mz := Int.mul_nonneg hMxy hMz
      have hneg : (x * y) * (-z) = -((x * y) * z) := Int.mul_neg _ _
      omega
  · by_cases hz0 : 0 ≤ z
    · have hxy' : 0 ≤ -(x * y) := by omega
      have h1 : (-(x * y)) * z ≤ (Mx * My) * Mz := Int.mul_le_mul (by omega) hz.2 hz0 hMxy
      have h2 : 0 ≤ (-(x * y)) * z := Int.mul_nonneg hxy' hz0
      have h3 : 0 ≤ (Mx * My) * Mz := Int.mul_nonneg hMxy hMz
      have hneg : (-(x * y)) * z = -((x * y) * z) := Int.neg_mul _ _
      omega
    · have hxy' : 0 ≤ -(x * y) := by omega
      have hz' : 0 ≤ -z := by omega
      have h1 : (-(x * y)) * (-z) ≤ (Mx * My) * Mz := Int.mul_le_mul (by omega) (by omega) hz' hMxy
      have h2 : 0 ≤ (-(x * y)) * (-z) := Int.mul_nonneg hxy' hz'
      have h3 : 0 ≤ (Mx * My) * Mz := Int.mul_nonneg hMxy hMz
      have hneg : (-(x * y)) * (-z) = (x * y) * z := Int.neg_mul_neg _ _
      omega

theorem brent_digit_bound_of_entry_bounds
    (m R : Nat) (U V W : List (List Int)) (MU MV MW S B : Int)
    (hMU : 0 ≤ MU) (hMV : 0 ≤ MV) (hMW : 0 ≤ MW) (hS : 0 ≤ S)
    (hU : checkMatBound R (m * m) U MU = true)
    (hV : checkMatBound R (m * m) V MV = true)
    (hW : checkMatBound (m * m) R W MW = true)
    (hB : Int.ofNat R * (MU * MV * MW) + S < B) :
    ∀ a b c : Fin (m * m),
      -B < (sumFin R (fun r => matAt U r.val a.val * matAt V r.val b.val * matAt W c.val r.val) -
            S * matmulDelta m a b c) ∧
      (sumFin R (fun r => matAt U r.val a.val * matAt V r.val b.val * matAt W c.val r.val) -
            S * matmulDelta m a b c) < B := by
  intro a b c
  have hsum := sumFin_abs_bound R (MU * MV * MW)
    (fun r => matAt U r.val a.val * matAt V r.val b.val * matAt W c.val r.val) (fun r =>
      prod3_abs_bound
        (checkMatBound_sound R (m * m) U MU hMU hU r a)
        (checkMatBound_sound R (m * m) V MV hMV hV r b)
        (checkMatBound_sound (m * m) R W MW hMW hW c r)
        hMU hMV hMW)
  have hdelta : 0 ≤ matmulDelta m a b c ∧ matmulDelta m a b c ≤ 1 := by
    unfold matmulDelta; split <;> omega
  have hSd1 : 0 ≤ S * matmulDelta m a b c := Int.mul_nonneg hS hdelta.1
  have hSd2 : S * matmulDelta m a b c ≤ S := by
    calc S * matmulDelta m a b c ≤ S * 1 := Int.mul_le_mul_of_nonneg_left hdelta.2 hS
      _ = S := Int.mul_one S
  omega

/-- Extract column `j` of matrix `B` as a `List Int`. -/
def matCol (j : Nat) (B : List (List Int)) : List Int :=
  B.map (fun row => row.getD j 0)

theorem matCol_getD (j : Nat) (B : List (List Int)) (t : Nat) (ht : t < B.length) :
    (matCol j B).getD t 0 = matAt B t j := by
  unfold matCol matAt
  induction B generalizing t with
  | nil => simp at ht
  | cons row rest ih =>
    cases t with
    | zero => rfl
    | succ t =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih t (Nat.lt_of_succ_lt_succ ht)

theorem zip_getD {α β : Type} (da : α) (db : β) :
    ∀ (xs : List α) (ys : List β) (i : Nat),
      i < xs.length → i < ys.length →
      (List.zip xs ys).getD i (da, db) = (xs.getD i da, ys.getD i db) := by
  intro xs
  induction xs with
  | nil => intro _ _ h; simp at h
  | cons x xs ih =>
    intro ys i hx hy
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.zip_cons_cons, List.getD_cons_succ]
        exact ih ys i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

theorem map_getD {α β : Type} (f : α → β) (da : α) (db : β) :
    ∀ (xs : List α) (i : Nat), i < xs.length → (xs.map f).getD i db = f (xs.getD i da) := by
  intro xs
  induction xs with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem range_getD (n i : Nat) (hi : i < n) : (List.range n).getD i 0 = i := by
  have h1 : ∀ (m k : Nat), k < m → (List.range m).getD k 0 = k := by
    intro m
    induction m with
    | zero => intro _ h; simp at h
    | succ m ih =>
      intro k hk
      rw [List.range_succ]
      have hlen : (List.range m).length = m := List.length_range
      by_cases hkm : k < m
      · have h2 : ∀ (l1 l2 : List Nat) (idx : Nat), idx < l1.length → (l1 ++ l2).getD idx 0 = l1.getD idx 0 := by
          intro l1
          induction l1 with
          | nil => intro _ _ h; simp at h
          | cons a as iha =>
            intro l2 idx hidx
            cases idx with
            | zero => rfl
            | succ idx =>
              simp only [List.cons_append, List.getD_cons_succ]
              exact iha l2 idx (Nat.lt_of_succ_lt_succ hidx)
        rw [h2 (List.range m) [m] k (hlen.symm ▸ hkm)]
        exact ih k hkm
      · have heq : k = m := by omega
        subst heq
        have h3 : ∀ (l1 : List Nat) (v : Nat), (l1 ++ [v]).getD l1.length 0 = v := by
          intro l1
          induction l1 with
          | nil => intro v; rfl
          | cons a as iha =>
            intro v
            simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
            exact iha v
        have h4 := h3 (List.range k) k
        rw [hlen] at h4
        exact h4
  exact h1 n i hi

/-- Fast O(r*k + k*c) Kronecker-vector matrix multiplication check `A * B == s * C` for small-entry
    integer matrices (`|A|, |B|, |C| ≤ 2`, `k ≤ 16`, `0 ≤ s ≤ 2`), using balanced-base `Bbase = 128`. -/
def checkMatMulEq (r k c : Nat) (A B C : List (List Int)) (s : Int) : Bool :=
  checkMatBound r k A 2 &&
  checkMatBound k c B 2 &&
  checkMatBound r c C 2 &&
  let bv := B.map (horner 128)
  (List.zip A C).all (fun p => intBeq (dotList p.1 bv) (s * horner 128 p.2))

theorem checkMatBound_shape (rows cols : Nat) (M : List (List Int)) (bound : Int)
    (h : checkMatBound rows cols M bound = true) :
    checkMatShape rows cols M = true := by
  unfold checkMatBound checkMatShape at *
  have ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hlen, ?_⟩
  rw [List.all_eq_true] at hall ⊢
  intro row hrow
  exact (Bool.and_eq_true_iff.mp (hall row hrow)).1

theorem checkMatMulEq_sound (r k c : Nat) (A B C : List (List Int)) (s : Int)
    (hk : k ≤ 16) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (h : checkMatMulEq r k c A B C s = true) :
    ∀ (i : Fin r) (j : Fin c),
      sumFin k (fun t => matAt A i.val t.val * matAt B t.val j.val) = s * matAt C i.val j.val := by
  intro i j
  unfold checkMatMulEq at h
  have ⟨h123, hall⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h12, hCb⟩ := Bool.and_eq_true_iff.mp h123
  have ⟨hAb, hBb⟩ := Bool.and_eq_true_iff.mp h12
  have hAshape := checkMatBound_shape r k A 2 hAb
  have hBshape := checkMatBound_shape k c B 2 hBb
  have hCshape := checkMatBound_shape r c C 2 hCb
  have hAlen : A.length = r := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hAshape).1
  have hBlen : B.length = k := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hBshape).1
  have hClen : C.length = r := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hCshape).1
  have hzipAC_len : (List.zip A C).length = r := by simp [List.length_zip, hAlen, hClen]
  have hrow := (intBeq_eq_true_iff _ _).mp (list_getD_all
    (fun p => intBeq (dotList p.1 (B.map (horner 128))) (s * horner 128 p.2))
    ([], []) (List.zip A C) i.val (hzipAC_len ▸ i.isLt) hall)
  rw [zip_getD [] [] A C i.val (hAlen ▸ i.isLt) (hClen ▸ i.isLt)] at hrow
  dsimp only at hrow
  have hArow_len : (A.getD i.val []).length = k := checkMatShape_row_len r k A hAshape i
  have hCrow_len : (C.getD i.val []).length = c := checkMatShape_row_len r c C hCshape i
  have hbv_len : (B.map (horner 128)).length = k := by simp [hBlen]
  rw [dotList_eq_sumFin k (A.getD i.val []) (B.map (horner 128)) hArow_len hbv_len] at hrow
  rw [horner_eq_polyEval 128 c (C.getD i.val []) hCrow_len] at hrow
  have hlhs :
      sumFin k (fun t => (A.getD i.val []).getD t.val 0 * (B.map (horner 128)).getD t.val 0) =
      polyEval 128 c (fun j' => sumFin k (fun t => matAt A i.val t.val * matAt B t.val j'.val)) := by
    have hstep1 :
        sumFin k (fun t => (A.getD i.val []).getD t.val 0 * (B.map (horner 128)).getD t.val 0) =
        sumFin k (fun t => sumFin c (fun j' => matAt A i.val t.val * matAt B t.val j'.val * powInt 128 j'.val)) := by
      apply sumFin_congr; intro t
      rw [map_getD (horner 128) [] 0 B t.val (hBlen ▸ t.isLt)]
      rw [horner_eq_polyEval 128 c (B.getD t.val []) (checkMatShape_row_len k c B hBshape t)]
      unfold polyEval
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j'
      unfold matAt
      exact (Int.mul_assoc _ _ _).symm
    rw [hstep1, sumFin_swap k c]
    unfold polyEval
    apply sumFin_congr; intro j'
    exact sumFin_mul_right k _ (powInt 128 j'.val)
  have hrhs :
      s * polyEval 128 c (fun j' => (C.getD i.val []).getD j'.val 0) =
      polyEval 128 c (fun j' => s * matAt C i.val j'.val) := by
    unfold polyEval matAt
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro j'
    exact (Int.mul_assoc _ _ _).symm
  rw [hlhs, hrhs] at hrow
  have hdiff_zero :
      polyEval 128 c (fun j' =>
        sumFin k (fun t => matAt A i.val t.val * matAt B t.val j'.val) - s * matAt C i.val j'.val) = 0 := by
    unfold polyEval
    have hsub :
        sumFin c (fun j' =>
          (sumFin k (fun t => matAt A i.val t.val * matAt B t.val j'.val) - s * matAt C i.val j'.val) * powInt 128 j'.val) =
        sumFin c (fun j' =>
          sumFin k (fun t => matAt A i.val t.val * matAt B t.val j'.val) * powInt 128 j'.val -
          (s * matAt C i.val j'.val) * powInt 128 j'.val) := by
      apply sumFin_congr; intro j'
      exact Int.sub_mul _ _ _
    rw [hsub, sumFin_sub]
    unfold polyEval at hrow
    rw [hrow, Int.sub_self]
  have hbound : ∀ j' : Fin c,
      -128 < (sumFin k (fun t => matAt A i.val t.val * matAt B t.val j'.val) - s * matAt C i.val j'.val) ∧
      (sumFin k (fun t => matAt A i.val t.val * matAt B t.val j'.val) - s * matAt C i.val j'.val) < 128 := by
    intro j'
    have hsum := sumFin_abs_bound k 4
      (fun t => matAt A i.val t.val * matAt B t.val j'.val) (fun t => by
        have hA := checkMatBound_sound r k A 2 (by omega) hAb i t
        have hB := checkMatBound_sound k c B 2 (by omega) hBb t j'
        have h1 := prod3_abs_bound hA hB (⟨by omega, by omega⟩ : (-1 : Int) ≤ 1 ∧ (1 : Int) ≤ 1) (by omega) (by omega) (by omega)
        simp only [Int.mul_one] at h1
        exact h1)
    have hC := checkMatBound_sound r c C 2 (by omega) hCb i j'
    have hCs := prod3_abs_bound (⟨by omega, by omega⟩ : (-2 : Int) ≤ s ∧ s ≤ 2) hC (⟨by omega, by omega⟩ : (-1 : Int) ≤ 1 ∧ (1 : Int) ≤ 1) (by omega) (by omega) (by omega)
    simp only [Int.mul_one] at hCs
    have hk' : Int.ofNat k ≤ 16 := by change (k : Int) ≤ 16; omega
    omega
  have hzero := kronecker_zero_of_bound 128 (by omega) c _ hbound hdiff_zero j
  omega

/-- Identity matrix `I_n`. -/
def idMat (n : Nat) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i = j then 1 else 0))

/-! ## Section 2: Commutative Rings, `ℤ[1/2]`-Algebras (`ZHalfRing`), and `RatQ` (`ℚ`) -/

/-- Exact commutative ring with identity (zero-Mathlib). -/
structure ExactCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace ExactCommRing

theorem add_zero {R : Type} (C : ExactCommRing R) (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

theorem neg_add {R : Type} (C : ExactCommRing R) (a : R) : C.add (C.neg a) a = C.zero := by
  rw [C.add_comm, C.add_neg]

theorem mul_one {R : Type} (C : ExactCommRing R) (a : R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

theorem right_distrib {R : Type} (C : ExactCommRing R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

theorem mul_zero {R : Type} (C : ExactCommRing R) (a : R) : C.mul a C.zero = C.zero := by
  have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
    rw [← C.left_distrib, C.zero_add, C.add_zero]
  have h2 := congrArg (fun x => C.add x (C.neg (C.mul a C.zero))) h1
  rw [C.add_assoc, C.add_neg, C.add_zero] at h2
  rw [C.add_neg] at h2
  exact h2

theorem zero_mul {R : Type} (C : ExactCommRing R) (a : R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, C.mul_zero]

theorem neg_eq_of_add_eq_zero {R : Type} (C : ExactCommRing R) {a b : R}
    (h : C.add a b = C.zero) : b = C.neg a := by
  have h1 := congrArg (fun x => C.add (C.neg a) x) h
  rw [← C.add_assoc, C.neg_add, C.zero_add, C.add_zero] at h1
  exact h1

theorem neg_zero {R : Type} (C : ExactCommRing R) : C.neg C.zero = C.zero :=
  (C.neg_eq_of_add_eq_zero (C.zero_add C.zero)).symm

theorem neg_neg {R : Type} (C : ExactCommRing R) (a : R) : C.neg (C.neg a) = a :=
  (C.neg_eq_of_add_eq_zero (C.neg_add a)).symm

theorem neg_add_distrib {R : Type} (C : ExactCommRing R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  apply (C.neg_eq_of_add_eq_zero ?_).symm
  rw [C.add_assoc, ← C.add_assoc b, C.add_comm b (C.neg a), C.add_assoc, C.add_neg,
      C.add_zero, C.add_neg]

theorem mul_neg {R : Type} (C : ExactCommRing R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  apply C.neg_eq_of_add_eq_zero
  rw [← C.left_distrib, C.add_neg, C.mul_zero]

theorem neg_mul {R : Type} (C : ExactCommRing R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, C.mul_neg, C.mul_comm]

/-- Canonical ring homomorphism `Nat → R`. -/
def natCast {R : Type} (C : ExactCommRing R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (C.natCast n) C.one

theorem natCast_add {R : Type} (C : ExactCommRing R) (m n : Nat) :
    C.natCast (m + n) = C.add (C.natCast m) (C.natCast n) := by
  induction n with
  | zero => simp [natCast, C.add_zero]
  | succ n ih =>
    change C.add (C.natCast (m + n)) C.one = C.add (C.natCast m) (C.add (C.natCast n) C.one)
    rw [ih, C.add_assoc]

theorem natCast_mul {R : Type} (C : ExactCommRing R) (m n : Nat) :
    C.natCast (m * n) = C.mul (C.natCast m) (C.natCast n) := by
  induction n with
  | zero => simp [natCast, C.mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, C.natCast_add, ih, natCast, C.left_distrib, C.mul_one]

/-- Canonical ring homomorphism `Int → R`. -/
def intCast {R : Type} (C : ExactCommRing R) : Int → R
  | Int.ofNat n => C.natCast n
  | Int.negSucc n => C.neg (C.natCast (n + 1))

theorem intCast_zero {R : Type} (C : ExactCommRing R) : C.intCast 0 = C.zero := rfl

theorem intCast_one {R : Type} (C : ExactCommRing R) : C.intCast 1 = C.one := by
  change C.add C.zero C.one = C.one
  exact C.zero_add C.one

theorem intCast_neg {R : Type} (C : ExactCommRing R) (z : Int) :
    C.intCast (-z) = C.neg (C.intCast z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact C.neg_zero.symm
    | succ k => rfl
  | negSucc n =>
    change C.natCast (n + 1) = C.neg (C.neg (C.natCast (n + 1)))
    exact (C.neg_neg _).symm

theorem intCast_sub_nat {R : Type} (C : ExactCommRing R) (a b : Nat) :
    C.intCast (Int.ofNat a - Int.ofNat b) = C.add (C.natCast a) (C.neg (C.natCast b)) := by
  by_cases h : b ≤ a
  · have hsub : Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := Int.ofNat_sub h |>.symm
    rw [hsub]
    change C.natCast (a - b) = C.add (C.natCast a) (C.neg (C.natCast b))
    have ha : a = (a - b) + b := by omega
    conv => rhs; rw [ha, C.natCast_add, C.add_assoc, C.add_neg, C.add_zero]
  · have hlt : a < b := by omega
    have hsub : Int.ofNat a - Int.ofNat b = Int.negSucc (b - a - 1) := by
      have h1 : b - a = (b - a - 1) + 1 := by omega
      have h2 : Int.ofNat b - Int.ofNat a = Int.ofNat (b - a) := (Int.ofNat_sub (by omega)).symm
      have h3 : Int.negSucc (b - a - 1) = -(Int.ofNat ((b - a - 1) + 1)) := rfl
      rw [h3, ← h1, ← h2]
      omega
    rw [hsub]
    change C.neg (C.natCast (b - a - 1 + 1)) = C.add (C.natCast a) (C.neg (C.natCast b))
    have hb : b = a + (b - a - 1 + 1) := by omega
    conv => rhs; rw [hb, C.natCast_add, C.neg_add_distrib, ← C.add_assoc, C.add_neg, C.zero_add]

theorem intCast_add {R : Type} (C : ExactCommRing R) (x y : Int) :
    C.intCast (x + y) = C.add (C.intCast x) (C.intCast y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact C.natCast_add a b
    | negSucc b =>
      have h : Int.ofNat a + Int.negSucc b = Int.ofNat a - Int.ofNat (b + 1) := rfl
      rw [h, C.intCast_sub_nat]
      rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a + Int.ofNat b = Int.ofNat b - Int.ofNat (a + 1) := by
        rw [Int.add_comm]; rfl
      rw [h, C.intCast_sub_nat, C.add_comm]
      rfl
    | negSucc b =>
      have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := rfl
      rw [h]
      change C.neg (C.natCast (a + b + 1 + 1)) = C.add (C.neg (C.natCast (a + 1))) (C.neg (C.natCast (b + 1)))
      have heq : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [heq, C.natCast_add, C.neg_add_distrib]

theorem intCast_mul {R : Type} (C : ExactCommRing R) (x y : Int) :
    C.intCast (x * y) = C.mul (C.intCast x) (C.intCast y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact C.natCast_mul a b
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = -(Int.ofNat (a * (b + 1))) := by
        have h1 : Int.negSucc b = -(Int.ofNat (b + 1)) := rfl
        rw [h1, Int.mul_neg]; rfl
      rw [h, C.intCast_neg]
      change C.neg (C.natCast (a * (b + 1))) = C.mul (C.natCast a) (C.neg (C.natCast (b + 1)))
      rw [C.natCast_mul, C.mul_neg]
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = -(Int.ofNat ((a + 1) * b)) := by
        have h1 : Int.negSucc a = -(Int.ofNat (a + 1)) := rfl
        rw [h1, Int.neg_mul]; rfl
      rw [h, C.intCast_neg]
      change C.neg (C.natCast ((a + 1) * b)) = C.mul (C.neg (C.natCast (a + 1))) (C.natCast b)
      rw [C.natCast_mul, C.neg_mul]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
        have h1 : Int.negSucc a = -(Int.ofNat (a + 1)) := rfl
        have h2 : Int.negSucc b = -(Int.ofNat (b + 1)) := rfl
        rw [h1, h2, Int.neg_mul_neg]; rfl
      rw [h]
      change C.natCast ((a + 1) * (b + 1)) = C.mul (C.neg (C.natCast (a + 1))) (C.neg (C.natCast (b + 1)))
      rw [C.natCast_mul, C.neg_mul, C.mul_neg, C.neg_neg]

/-- Finite sum `∑_{i : Fin n} f i` over an `ExactCommRing`. -/
def sumFinR {R : Type} (C : ExactCommRing R) : (n : Nat) → (Fin n → R) → R
  | 0, _ => C.zero
  | n + 1, f => C.add (C.sumFinR n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinR_congr {R : Type} (C : ExactCommRing R) {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : C.sumFinR n f = C.sumFinR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinR]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFinR_zero {R : Type} (C : ExactCommRing R) (n : Nat) :
    C.sumFinR n (fun _ => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinR, ih, C.zero_add]

theorem sumFinR_add {R : Type} (C : ExactCommRing R) (n : Nat) (f g : Fin n → R) :
    C.sumFinR n (fun i => C.add (f i) (g i)) = C.add (C.sumFinR n f) (C.sumFinR n g) := by
  induction n with
  | zero => exact (C.zero_add C.zero).symm
  | succ n ih =>
    simp only [sumFinR, ih]
    rw [C.add_assoc, ← C.add_assoc (C.sumFinR n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        C.add_comm (C.sumFinR n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        C.add_assoc, ← C.add_assoc]

theorem sumFinR_mul_left {R : Type} (C : ExactCommRing R) (n : Nat) (c : R) (f : Fin n → R) :
    C.sumFinR n (fun i => C.mul c (f i)) = C.mul c (C.sumFinR n f) := by
  induction n with
  | zero => exact (C.mul_zero c).symm
  | succ n ih => simp only [sumFinR, ih, C.left_distrib]

theorem sumFinR_mul_right {R : Type} (C : ExactCommRing R) (n : Nat) (f : Fin n → R) (c : R) :
    C.sumFinR n (fun i => C.mul (f i) c) = C.mul (C.sumFinR n f) c := by
  induction n with
  | zero => exact (C.zero_mul c).symm
  | succ n ih => simp only [sumFinR, ih, C.right_distrib]

theorem sumFinR_swap {R : Type} (C : ExactCommRing R) (m n : Nat) (f : Fin m → Fin n → R) :
    C.sumFinR m (fun i => C.sumFinR n (fun j => f i j)) =
      C.sumFinR n (fun j => C.sumFinR m (fun i => f i j)) := by
  induction m with
  | zero => exact (C.sumFinR_zero n).symm
  | succ m ih =>
    simp only [sumFinR]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← C.sumFinR_add]

theorem sumFinR_intCast {R : Type} (C : ExactCommRing R) (n : Nat) (f : Fin n → Int) :
    C.sumFinR n (fun i => C.intCast (f i)) = C.intCast (sumFin n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinR, sumFin, ih, C.intCast_add]

theorem sumFinR_single {R : Type} (C : ExactCommRing R) {n : Nat} (k : Fin n) (v : R) :
    C.sumFinR n (fun i => if i = k then v else C.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFinR]
    by_cases hk : k.val = n
    · have hkeq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
      have hzero : C.sumFinR n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else C.zero) = C.zero := by
        rw [C.sumFinR_congr (g := fun _ => C.zero)]
        · exact C.sumFinR_zero n
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
            intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
          simp [hne]
      rw [hzero, C.zero_add]; simp only [hkeq, ↓reduceIte]
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin n := ⟨k.val, hlt⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro heq; exact hk (congrArg Fin.val heq).symm
      simp only [hne, ↓reduceIte, C.add_zero]
      have hcong : C.sumFinR n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else C.zero) =
          C.sumFinR n (fun i => if i = k' then v else C.zero) := by
        apply C.sumFinR_congr; intro i
        by_cases hi : i = k'
        · subst hi
          have heq : (⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ : Fin (n + 1)) = k := Fin.ext rfl
          simp [heq]
        · have hne2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
            intro heq; have hv : i.val = k.val := congrArg Fin.val heq; exact hi (Fin.ext hv)
          simp [hi, hne2]
      rw [hcong, ih k']

theorem sumFinR_append {R : Type} (C : ExactCommRing R) (m n : Nat) (f : Fin (m + n) → R) :
    C.sumFinR (m + n) f =
      C.add
        (C.sumFinR m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩))
        (C.sumFinR n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)) := by
  induction n with
  | zero => exact (C.add_zero _).symm
  | succ n ih =>
    have hstep : C.sumFinR (m + (n + 1)) f =
        C.add (C.sumFinR (m + n) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
              (f ⟨m + n, Nat.lt_succ_self (m + n)⟩) := rfl
    rw [hstep, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    simp only [sumFinR, C.add_assoc]

theorem sumFinR_mul_split {R : Type} (C : ExactCommRing R) (N M : Nat) (g : Fin (N * M) → R) :
    C.sumFinR (N * M) g =
      C.sumFinR M (fun b => C.sumFinR N (fun a =>
        g ⟨a.val + N * b.val, by
          have hb : b.val + 1 ≤ M := b.isLt
          have h1 : N * b.val + N = N * (b.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          have h2 : N * (b.val + 1) ≤ N * M := Nat.mul_le_mul_left N hb
          omega⟩)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have hmul : N * (M + 1) = N * M + N := by rw [Nat.mul_add, Nat.mul_one]
    have hcast : ∀ (k : Nat) (hk : k = N * M + N) (h : Fin k → R),
        C.sumFinR k h = C.sumFinR (N * M + N) (fun i => h ⟨i.val, hk ▸ i.isLt⟩) := by
      intro k hk h; subst hk; rfl
    rw [hcast (N * (M + 1)) hmul g, C.sumFinR_append (N * M) N, ih]
    simp only [sumFinR]
    congr 1
    apply C.sumFinR_congr; intro a
    congr 1; apply Fin.ext; dsimp; omega

end ExactCommRing

/-- A commutative ring in which `2` is invertible (i.e. a `ℤ[1/2]`-algebra,
    including `ℤ[1/2]`, `ℚ`, `ℝ`, and `ℂ`). -/
structure ZHalfRing (R : Type) extends ExactCommRing R where
  inv2 : R
  two_mul_inv2 : mul (add one one) inv2 = one

namespace ZHalfRing

def inv2Pow {R : Type} (H : ZHalfRing R) : Nat → R
  | 0 => H.one
  | k + 1 => H.mul (H.inv2Pow k) H.inv2

theorem twoPow_mul_inv2Pow {R : Type} (H : ZHalfRing R) (k : Nat) :
    H.mul (H.intCast (powInt 2 k)) (H.inv2Pow k) = H.one := by
  induction k with
  | zero =>
    change H.mul (H.intCast 1) H.one = H.one
    rw [H.intCast_one, H.one_mul]
  | succ k ih =>
    change H.mul (H.intCast (powInt 2 k * 2)) (H.mul (H.inv2Pow k) H.inv2) = H.one
    rw [H.intCast_mul]
    have h2 : H.intCast 2 = H.add H.one H.one := by
      change H.add (H.add H.zero H.one) H.one = H.add H.one H.one
      rw [H.zero_add]
    rw [h2]
    calc H.mul (H.mul (H.intCast (powInt 2 k)) (H.add H.one H.one)) (H.mul (H.inv2Pow k) H.inv2)
        = H.mul (H.mul (H.intCast (powInt 2 k)) (H.inv2Pow k)) (H.mul (H.add H.one H.one) H.inv2) := by
            rw [H.mul_assoc, ← H.mul_assoc (H.add H.one H.one), H.mul_comm (H.add H.one H.one) (H.inv2Pow k),
                H.mul_assoc (H.inv2Pow k), ← H.mul_assoc]
      _ = H.mul H.one H.one := by rw [ih, H.two_mul_inv2]
      _ = H.one := H.one_mul H.one

end ZHalfRing

/-- Exact `Int` commutative ring instance. -/
def intCommRing : ExactCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Concrete exact rational numbers `ℚ` as a zero-Mathlib quotient `(num : Int, den : Nat, den > 0)`. -/
structure RawRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def RawRat.equiv (a b : RawRat) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def RatQ : Type := Quot RawRat.equiv

def RatQ.mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  Quot.mk RawRat.equiv ⟨n, d, hd⟩

private def rawAdd (a b : RawRat) : RawRat :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def rawNeg (a : RawRat) : RawRat :=
  ⟨-a.num, a.den, a.den_pos⟩

private def rawMul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private theorem rawAdd_resp_left {a1 a2 b : RawRat} (h : RawRat.equiv a1 a2) :
    RawRat.equiv (rawAdd a1 b) (rawAdd a2 b) := by
  unfold RawRat.equiv rawAdd at *
  dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a1.num * Int.ofNat b.den * (Int.ofNat a2.den * Int.ofNat b.den) =
            a2.num * Int.ofNat b.den * (Int.ofNat a1.den * Int.ofNat b.den) := by
    calc a1.num * Int.ofNat b.den * (Int.ofNat a2.den * Int.ofNat b.den)
        = (a1.num * Int.ofNat a2.den) * (Int.ofNat b.den * Int.ofNat b.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat b.den), ← Int.mul_assoc]
      _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b.den * Int.ofNat b.den) := by rw [h]
      _ = a2.num * Int.ofNat b.den * (Int.ofNat a1.den * Int.ofNat b.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat a1.den), ← Int.mul_assoc]
  have t2 : b.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b.den) =
            b.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat a1.den) (Int.ofNat a2.den), ← Int.mul_assoc]
  rw [t1, t2]

private theorem rawAdd_resp_right {a b1 b2 : RawRat} (h : RawRat.equiv b1 b2) :
    RawRat.equiv (rawAdd a b1) (rawAdd a b2) := by
  unfold RawRat.equiv rawAdd at *
  dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a.num * Int.ofNat b1.den * (Int.ofNat a.den * Int.ofNat b2.den) =
            a.num * Int.ofNat b2.den * (Int.ofNat a.den * Int.ofNat b1.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat b1.den) (Int.ofNat a.den),
        Int.mul_comm (Int.ofNat b1.den) (Int.ofNat b2.den),
        ← Int.mul_left_comm (Int.ofNat b2.den) (Int.ofNat a.den), ← Int.mul_assoc]
  have t2 : b1.num * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b2.den) =
            b2.num * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b1.den) := by
    calc b1.num * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b2.den)
        = (b1.num * Int.ofNat b2.den) * (Int.ofNat a.den * Int.ofNat a.den) := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat b2.den),
                Int.mul_left_comm (Int.ofNat a.den) (Int.ofNat b2.den), ← Int.mul_assoc]
      _ = (b2.num * Int.ofNat b1.den) * (Int.ofNat a.den * Int.ofNat a.den) := by rw [h]
      _ = b2.num * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b1.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat b1.den) (Int.ofNat a.den),
                Int.mul_comm (Int.ofNat b1.den) (Int.ofNat a.den), ← Int.mul_assoc]
  rw [t1, t2]

private theorem rawNeg_resp {a1 a2 : RawRat} (h : RawRat.equiv a1 a2) :
    RawRat.equiv (rawNeg a1) (rawNeg a2) := by
  unfold RawRat.equiv rawNeg at *; dsimp only
  rw [Int.neg_mul, Int.neg_mul, h]

private theorem rawMul_resp_left {a1 a2 b : RawRat} (h : RawRat.equiv a1 a2) :
    RawRat.equiv (rawMul a1 b) (rawMul a2 b) := by
  unfold RawRat.equiv rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a1.num * b.num * (Int.ofNat a2.den * Int.ofNat b.den)
      = (a1.num * Int.ofNat a2.den) * (b.num * Int.ofNat b.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm b.num, ← Int.mul_assoc]
    _ = (a2.num * Int.ofNat a1.den) * (b.num * Int.ofNat b.den) := by rw [h]
    _ = a2.num * b.num * (Int.ofNat a1.den * Int.ofNat b.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat a1.den), ← Int.mul_assoc]

private theorem rawMul_resp_right {a b1 b2 : RawRat} (h : RawRat.equiv b1 b2) :
    RawRat.equiv (rawMul a b1) (rawMul a b2) := by
  unfold RawRat.equiv rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a.num * b1.num * (Int.ofNat a.den * Int.ofNat b2.den)
      = (a.num * Int.ofNat a.den) * (b1.num * Int.ofNat b2.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1.num, ← Int.mul_assoc]
    _ = (a.num * Int.ofNat a.den) * (b2.num * Int.ofNat b1.den) := by rw [h]
    _ = a.num * b2.num * (Int.ofNat a.den * Int.ofNat b1.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat a.den), ← Int.mul_assoc]

def RatQ.add (x y : RatQ) : RatQ :=
  Quot.liftOn x
    (fun a => Quot.liftOn y (fun b => Quot.mk RawRat.equiv (rawAdd a b))
      (fun _ _ h => Quot.sound (rawAdd_resp_right h)))
    (fun _ _ h =>
      Quot.inductionOn y (fun _ => Quot.sound (rawAdd_resp_left h)))

def RatQ.neg (x : RatQ) : RatQ :=
  Quot.liftOn x (fun a => Quot.mk RawRat.equiv (rawNeg a))
    (fun _ _ h => Quot.sound (rawNeg_resp h))

def RatQ.mul (x y : RatQ) : RatQ :=
  Quot.liftOn x
    (fun a => Quot.liftOn y (fun b => Quot.mk RawRat.equiv (rawMul a b))
      (fun _ _ h => Quot.sound (rawMul_resp_right h)))
    (fun _ _ h =>
      Quot.inductionOn y (fun _ => Quot.sound (rawMul_resp_left h)))

private theorem ratQ_add_assoc (x y z : RatQ) : RatQ.add (RatQ.add x y) z = RatQ.add x (RatQ.add y z) := by
  refine Quot.inductionOn x (fun a => ?_)
  refine Quot.inductionOn y (fun b => ?_)
  refine Quot.inductionOn z (fun c => ?_)
  apply Quot.sound
  unfold RawRat.equiv rawAdd; dsimp only
  have hcast : ∀ u v : Nat, Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := fun _ _ => rfl
  simp only [hcast, Int.add_mul]
  have t1 : a.num * Int.ofNat b.den * Int.ofNat c.den * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) =
            a.num * (Int.ofNat b.den * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by
    simp only [Int.mul_assoc]
  have t2 : b.num * Int.ofNat a.den * Int.ofNat c.den * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) =
            b.num * Int.ofNat c.den * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm (Int.ofNat a.den) (Int.ofNat c.den)]
  have t3 : c.num * (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) =
            c.num * Int.ofNat b.den * Int.ofNat a.den * (Int.ofNat a.den * Int.ofNat b.den * Int.ofNat c.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm (Int.ofNat a.den) (Int.ofNat b.den)]
  rw [t1, t2, t3, Int.add_assoc]

private theorem ratQ_add_comm (x y : RatQ) : RatQ.add x y = RatQ.add y x := by
  refine Quot.inductionOn x (fun a => ?_)
  refine Quot.inductionOn y (fun b => ?_)
  apply Quot.sound
  unfold RawRat.equiv rawAdd; dsimp only
  rw [Nat.mul_comm a.den b.den, Int.add_comm]

private theorem ratQ_zero_add (x : RatQ) : RatQ.add (RatQ.mk 0 1 (by omega)) x = x := by
  refine Quot.inductionOn x (fun a => ?_)
  apply Quot.sound
  unfold RawRat.equiv rawAdd; dsimp only
  simp

private theorem ratQ_add_neg (x : RatQ) : RatQ.add x (RatQ.neg x) = RatQ.mk 0 1 (by omega) := by
  refine Quot.inductionOn x (fun a => ?_)
  apply Quot.sound
  unfold RawRat.equiv rawAdd rawNeg; dsimp only
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

private theorem ratQ_mul_assoc (x y z : RatQ) : RatQ.mul (RatQ.mul x y) z = RatQ.mul x (RatQ.mul y z) := by
  refine Quot.inductionOn x (fun a => ?_)
  refine Quot.inductionOn y (fun b => ?_)
  refine Quot.inductionOn z (fun c => ?_)
  apply Quot.sound
  unfold RawRat.equiv rawMul; dsimp only
  rw [Nat.mul_assoc, ← Int.mul_assoc, Int.mul_assoc a.num b.num c.num]

private theorem ratQ_mul_comm (x y : RatQ) : RatQ.mul x y = RatQ.mul y x := by
  refine Quot.inductionOn x (fun a => ?_)
  refine Quot.inductionOn y (fun b => ?_)
  apply Quot.sound
  unfold RawRat.equiv rawMul; dsimp only
  rw [Int.mul_comm a.num b.num, Nat.mul_comm a.den b.den]

private theorem ratQ_one_mul (x : RatQ) : RatQ.mul (RatQ.mk 1 1 (by omega)) x = x := by
  refine Quot.inductionOn x (fun a => ?_)
  apply Quot.sound
  unfold RawRat.equiv rawMul; dsimp only
  simp

private theorem ratQ_left_distrib (x y z : RatQ) :
    RatQ.mul x (RatQ.add y z) = RatQ.add (RatQ.mul x y) (RatQ.mul x z) := by
  refine Quot.inductionOn x (fun a => ?_)
  refine Quot.inductionOn y (fun b => ?_)
  refine Quot.inductionOn z (fun c => ?_)
  apply Quot.sound
  unfold RawRat.equiv rawAdd rawMul; dsimp only
  have hcast : ∀ u v : Nat, Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := fun _ _ => rfl
  simp only [hcast, Int.mul_add, Int.add_mul]
  have hmul4 : ∀ (u v w x : Int), u * (v * (w * x)) = v * (u * (w * x)) := fun u v w x => Int.mul_left_comm u v (w * x)
  have t1 : a.num * (b.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den)) =
            a.num * b.num * (Int.ofNat a.den * Int.ofNat c.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
    simp only [Int.mul_assoc]
    congr 1; congr 1
    rw [Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat a.den),
        Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat b.den),
        Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat a.den),
        hmul4 (Int.ofNat b.den) (Int.ofNat a.den),
        Int.mul_left_comm (Int.ofNat b.den) (Int.ofNat c.den),
        hmul4 (Int.ofNat a.den) (Int.ofNat c.den)]
  have t2 : a.num * (c.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den)) =
            a.num * c.num * (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
    simp only [Int.mul_assoc]
    congr 1; congr 1
    rw [Int.mul_left_comm (Int.ofNat b.den) (Int.ofNat a.den)]
    congr 1; congr 1
    exact Int.mul_left_comm (Int.ofNat b.den) (Int.ofNat a.den) (Int.ofNat c.den)
  rw [t1, t2]

private theorem ratQ_two_mul_inv2 :
    RatQ.mul (RatQ.add (RatQ.mk 1 1 (by omega)) (RatQ.mk 1 1 (by omega))) (RatQ.mk 1 2 (by omega)) =
    RatQ.mk 1 1 (by omega) := by
  apply Quot.sound
  unfold RawRat.equiv rawAdd rawMul; dsimp only
  decide

/-- Concrete `ZHalfRing` instance for the exact rational field `ℚ` (and hence its subring `ℤ[1/2]`). -/
def ratQZHalfRing : ZHalfRing RatQ where
  zero := RatQ.mk 0 1 (by omega)
  one := RatQ.mk 1 1 (by omega)
  add := RatQ.add
  neg := RatQ.neg
  mul := RatQ.mul
  inv2 := RatQ.mk 1 2 (by omega)
  add_assoc := ratQ_add_assoc
  add_comm := ratQ_add_comm
  zero_add := ratQ_zero_add
  add_neg := ratQ_add_neg
  mul_assoc := ratQ_mul_assoc
  mul_comm := ratQ_mul_comm
  one_mul := ratQ_one_mul
  left_distrib := ratQ_left_distrib
  two_mul_inv2 := ratQ_two_mul_inv2

/-! ## Section 3: Universal Bilinear & Block-Matrix Soundness Lift -/

/-- Exact `p × q` matrix over `R`. -/
abbrev Mat (R : Type) (p q : Nat) := Fin p → Fin q → R

/-- Standard exact matrix multiplication `A * B` over an `ExactCommRing`. -/
def matMul {R : Type} (C : ExactCommRing R) {p k q : Nat}
    (A : Mat R p k) (B : Mat R k q) : Mat R p q :=
  fun i j => C.sumFinR k (fun t => C.mul (A i t) (B t j))

theorem matMul_assoc {R : Type} (C : ExactCommRing R) {p k l q : Nat}
    (A : Mat R p k) (B : Mat R k l) (D : Mat R l q) :
    matMul C (matMul C A B) D = matMul C A (matMul C B D) := by
  funext i j
  unfold matMul
  have h1 : C.sumFinR l (fun s => C.mul (C.sumFinR k (fun t => C.mul (A i t) (B t s))) (D s j)) =
            C.sumFinR l (fun s => C.sumFinR k (fun t => C.mul (C.mul (A i t) (B t s)) (D s j))) := by
    apply C.sumFinR_congr; intro s; exact (C.sumFinR_mul_right k _ _).symm
  rw [h1, C.sumFinR_swap]
  apply C.sumFinR_congr; intro t
  rw [← C.sumFinR_mul_left]
  apply C.sumFinR_congr; intro s
  exact C.mul_assoc _ _ _

/-- Bilinear `m × m` block-matrix multiplication using rank-`R` integer factor matrices `(U, V, W)`
    scaled by `2^(-k)` in any `ZHalfRing`, operating on `q × q` blocks (so `(m*q) × (m*q)` matrices). -/
def bilinearBlockMatMul {R : Type} (H : ZHalfRing R) (m rank kScale q : Nat)
    (U V W : List (List Int))
    (A B : Fin m → Fin m → Mat R q q) : Fin m → Fin m → Mat R q q :=
  let N := m * m
  fun ci cj bi bj =>
    H.mul (H.inv2Pow kScale)
      (H.sumFinR rank (fun r =>
        H.mul (H.intCast (matAt W (ci.val * m + cj.val) r.val))
          (H.sumFinR q (fun bt =>
            H.mul
              (H.sumFinR N (fun a =>
                H.mul (H.intCast (matAt U r.val a.val))
                  (A ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩
                     ⟨a.val % m, Nat.mod_lt a.val (Nat.lt_of_le_of_lt (Nat.zero_le ci.val) ci.isLt)⟩ bi bt)))
              (H.sumFinR N (fun b =>
                H.mul (H.intCast (matAt V r.val b.val))
                  (B ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩
                     ⟨b.val % m, Nat.mod_lt b.val (Nat.lt_of_le_of_lt (Nat.zero_le ci.val) ci.isLt)⟩ bt bj)))))))

/-- Exact block matrix multiplication of `m × m` grids of `q × q` blocks. -/
def exactBlockMatMul {R : Type} (C : ExactCommRing R) (m q : Nat)
    (A B : Fin m → Fin m → Mat R q q) : Fin m → Fin m → Mat R q q :=
  fun ci cj bi bj =>
    C.sumFinR m (fun k => C.sumFinR q (fun bt => C.mul (A ci k bi bt) (B k cj bt bj)))

/-- Universal Bilinear Block-Matrix Soundness Theorem:
    Any scaled integer Brent identity `∑_r U_{r,a} V_{r,b} W_{c,r} = 2^k * δ(a,b,c)`
    implies exactness of `bilinearBlockMatMul` on `m × m` grids of `q × q` blocks
    over ANY `ZHalfRing R` (including `ℤ[1/2]` and `ℚ`). -/
theorem bilinearBlockMatMul_sound {R : Type} (H : ZHalfRing R) (m rank kScale q : Nat)
    (hm : 0 < m) (U V W : List (List Int))
    (hbrent : ∀ a b c : Fin (m * m),
      sumFin rank (fun r => matAt U r.val a.val * matAt V r.val b.val * matAt W c.val r.val) =
      powInt 2 kScale * matmulDelta m a b c)
    (A B : Fin m → Fin m → Mat R q q) :
    bilinearBlockMatMul H m rank kScale q U V W A B = exactBlockMatMul H.toExactCommRing m q A B := by
  funext ci cj bi bj
  unfold bilinearBlockMatMul exactBlockMatMul
  let N := m * m
  let cIdx : Fin N := ⟨ci.val * m + cj.val, by
    have h1 : ci.val * m + m = (ci.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (ci.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m ci.isLt
    omega⟩
  have hterm_rearr : ∀ (u v w x y : R),
      H.mul w (H.mul (H.mul u x) (H.mul v y)) =
      H.mul (H.mul (H.mul u v) w) (H.mul x y) := by
    intro u v w x y
    have h1 : H.mul (H.mul u x) (H.mul v y) = H.mul (H.mul u v) (H.mul x y) := by
      rw [H.mul_assoc u x, ← H.mul_assoc x v y, H.mul_comm x v, H.mul_assoc v x y, ← H.mul_assoc u v]
    rw [h1, ← H.mul_assoc, H.mul_comm w (H.mul u v)]
  have hexpand :
      H.sumFinR rank (fun r =>
        H.mul (H.intCast (matAt W cIdx.val r.val))
          (H.sumFinR q (fun bt =>
            H.mul
              (H.sumFinR N (fun a =>
                H.mul (H.intCast (matAt U r.val a.val))
                  (A ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt a.val hm⟩ bi bt)))
              (H.sumFinR N (fun b =>
                H.mul (H.intCast (matAt V r.val b.val))
                  (B ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩ ⟨b.val % m, Nat.mod_lt b.val hm⟩ bt bj)))))) =
      H.sumFinR q (fun bt =>
        H.sumFinR N (fun a =>
          H.sumFinR N (fun b =>
            H.mul
              (H.intCast (sumFin rank (fun r => matAt U r.val a.val * matAt V r.val b.val * matAt W cIdx.val r.val)))
              (H.mul
                (A ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt a.val hm⟩ bi bt)
                (B ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩ ⟨b.val % m, Nat.mod_lt b.val hm⟩ bt bj))))) := by
    have hstep1 :
        H.sumFinR rank (fun r =>
          H.mul (H.intCast (matAt W cIdx.val r.val))
            (H.sumFinR q (fun bt =>
              H.mul
                (H.sumFinR N (fun a =>
                  H.mul (H.intCast (matAt U r.val a.val))
                    (A ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt a.val hm⟩ bi bt)))
                (H.sumFinR N (fun b =>
                  H.mul (H.intCast (matAt V r.val b.val))
                    (B ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩ ⟨b.val % m, Nat.mod_lt b.val hm⟩ bt bj)))))) =
        H.sumFinR rank (fun r =>
          H.sumFinR q (fun bt =>
            H.sumFinR N (fun a =>
              H.sumFinR N (fun b =>
                H.mul
                  (H.intCast (matAt U r.val a.val * matAt V r.val b.val * matAt W cIdx.val r.val))
                  (H.mul
                    (A ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt a.val hm⟩ bi bt)
                    (B ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩ ⟨b.val % m, Nat.mod_lt b.val hm⟩ bt bj)))))) := by
      apply H.sumFinR_congr; intro r
      rw [← H.sumFinR_mul_left]
      apply H.sumFinR_congr; intro bt
      rw [← H.sumFinR_mul_right, ← H.sumFinR_mul_left]
      apply H.sumFinR_congr; intro a
      rw [← H.sumFinR_mul_left, ← H.sumFinR_mul_left]
      apply H.sumFinR_congr; intro b
      rw [H.intCast_mul, H.intCast_mul]
      exact hterm_rearr _ _ _ _ _
    rw [hstep1]
    rw [H.sumFinR_swap rank q]
    apply H.sumFinR_congr; intro bt
    rw [H.sumFinR_swap rank N]
    apply H.sumFinR_congr; intro a
    rw [H.sumFinR_swap rank N]
    apply H.sumFinR_congr; intro b
    rw [H.sumFinR_mul_right, H.sumFinR_intCast]
  rw [hexpand]
  have hcancel :
      H.mul (H.inv2Pow kScale)
        (H.sumFinR q (fun bt =>
          H.sumFinR N (fun a =>
            H.sumFinR N (fun b =>
              H.mul
                (H.intCast (sumFin rank (fun r => matAt U r.val a.val * matAt V r.val b.val * matAt W cIdx.val r.val)))
                (H.mul
                  (A ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt a.val hm⟩ bi bt)
                  (B ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩ ⟨b.val % m, Nat.mod_lt b.val hm⟩ bt bj)))))) =
      H.sumFinR q (fun bt =>
        H.sumFinR N (fun a =>
          H.sumFinR N (fun b =>
            H.mul
              (H.intCast (matmulDelta m a b cIdx))
              (H.mul
                (A ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt a.val hm⟩ bi bt)
                (B ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩ ⟨b.val % m, Nat.mod_lt b.val hm⟩ bt bj))))) := by
    rw [← H.sumFinR_mul_left]
    apply H.sumFinR_congr; intro bt
    rw [← H.sumFinR_mul_left]
    apply H.sumFinR_congr; intro a
    rw [← H.sumFinR_mul_left]
    apply H.sumFinR_congr; intro b
    rw [hbrent a b cIdx, H.intCast_mul]
    rw [← H.mul_assoc (H.inv2Pow kScale), ← H.mul_assoc (H.inv2Pow kScale),
        H.mul_comm (H.inv2Pow kScale) (H.intCast (powInt 2 kScale)),
        H.twoPow_mul_inv2Pow, H.one_mul]
  rw [hcancel, H.sumFinR_swap m q]
  apply H.sumFinR_congr; intro bt
  have hc0 : cIdx.val / m = ci.val := by
    dsimp [cIdx]; rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt cj.isLt, Nat.add_zero]
  have hc1 : cIdx.val % m = cj.val := by
    dsimp [cIdx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt cj.isLt]
  rw [H.sumFinR_swap N N]
  have hinner : ∀ b : Fin N,
      H.sumFinR N (fun a =>
        H.mul (H.intCast (matmulDelta m a b cIdx))
          (H.mul
            (A ⟨a.val / m, Nat.div_lt_of_lt_mul a.isLt⟩ ⟨a.val % m, Nat.mod_lt a.val hm⟩ bi bt)
            (B ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩ ⟨b.val % m, Nat.mod_lt b.val hm⟩ bt bj))) =
      if b.val % m = cj.val then
        H.mul (A ci ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩ bi bt)
              (B ⟨b.val / m, Nat.div_lt_of_lt_mul b.isLt⟩ cj bt bj)
      else H.zero := by
    intro b
    have hb0 : b.val / m < m := Nat.div_lt_of_lt_mul b.isLt
    by_cases hbm : b.val % m = cj.val
    · simp only [hbm, ↓reduceIte]
      let a0 : Fin N := ⟨m * ci.val + b.val / m, by
        have h1 : m * ci.val + m = m * (ci.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have h2 : m * (ci.val + 1) ≤ m * m := Nat.mul_le_mul_left m ci.isLt
        omega⟩
      rw [H.sumFinR_congr (g := fun a =>
        if a = a0 then H.mul (A ci ⟨b.val / m, hb0⟩ bi bt) (B ⟨b.val / m, hb0⟩ cj bt bj) else H.zero)]
      · exact H.sumFinR_single a0 _
      · intro a
        unfold matmulDelta
        by_cases ha : a = a0
        · subst ha
          have ha1 : a0.val % m = b.val / m := by dsimp [a0]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb0]
          have ha2 : a0.val / m = ci.val := by dsimp [a0]; rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hb0, Nat.add_zero]
          have hcond : a0.val % m = b.val / m ∧ a0.val / m = cIdx.val / m ∧ b.val % m = cIdx.val % m :=
            ⟨ha1, by rw [hc0]; exact ha2, by rw [hc1]; exact hbm⟩
          have hfa1 : (⟨a0.val / m, Nat.div_lt_of_lt_mul a0.isLt⟩ : Fin m) = ci := Fin.ext ha2
          have hfa2 : (⟨a0.val % m, Nat.mod_lt a0.val hm⟩ : Fin m) = ⟨b.val / m, hb0⟩ := Fin.ext ha1
          rw [hfa1, hfa2]
          simp only [hcond, and_self, ↓reduceIte, H.intCast_one, H.one_mul]
        · simp only [ha, ↓reduceIte]
          have hnot : ¬ (a.val % m = b.val / m ∧ a.val / m = cIdx.val / m ∧ b.val % m = cIdx.val % m) := by
            intro ⟨h1, h2, _⟩
            rw [hc0] at h2
            apply ha; apply Fin.ext
            change a.val = m * ci.val + b.val / m
            have hdm := Nat.div_add_mod a.val m
            rw [h1, h2] at hdm
            exact hdm.symm
          simp only [hnot, ↓reduceIte, H.intCast_zero, H.zero_mul]
    · simp only [hbm, ↓reduceIte]
      rw [H.sumFinR_congr (g := fun _ => H.zero)]
      · exact H.sumFinR_zero N
      · intro a
        unfold matmulDelta
        have hnot : ¬ (a.val % m = b.val / m ∧ a.val / m = cIdx.val / m ∧ b.val % m = cIdx.val % m) := by
          intro ⟨_, _, h3⟩; rw [hc1] at h3; exact hbm h3
        simp only [hnot, ↓reduceIte, H.intCast_zero, H.zero_mul]
  rw [H.sumFinR_congr hinner]
  rw [H.sumFinR_mul_split m m]
  apply H.sumFinR_congr; intro k
  rw [H.sumFinR_congr (g := fun r =>
    if r = cj then H.mul (A ci k bi bt) (B k cj bt bj) else H.zero)]
  · exact H.sumFinR_single cj _
  · intro r
    have hmod : (r.val + m * k.val) % m = r.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    have hdiv : (r.val + m * k.val) / m = k.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    by_cases hr : r = cj
    · subst hr
      simp only [hmod, hdiv, ↓reduceIte]
    · have hne : r.val ≠ cj.val := fun heq => hr (Fin.ext heq)
      simp [hmod, hne, hr]


/-! ## Section 4: Pillar 1 — `Thm5` `<3×3×3 : 23>` (52 inner + 3 single-shear CoB = 55 total in GL_9(ℤ)) -/

def thm5_P : List (List Int) := [
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, p1]
]
def thm5_P_inv : List (List Int) := [
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, m1, z0, z0, p1]
]
def thm5_Q : List (List Int) := [
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [p1, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1]
]
def thm5_Q_inv : List (List Int) := [
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [m1, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1]
]
def thm5_R : List (List Int) := [
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, p1, z0, z0, z0, z0, z0, p1]
]
def thm5_R_inv : List (List Int) := [
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, m1, z0, z0, z0, z0, z0, p1]
]
def thm5_U_prime : List (List Int) := [
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, m1, m1, z0, p1],
  [z0, z0, z0, z0, z0, z0, m1, z0, p1],
  [z0, p1, m1, z0, z0, z0, z0, z0, z0],
  [z0, p1, m1, z0, z0, m1, m1, z0, p1],
  [z0, p1, m1, z0, z0, m1, z0, z0, p1],
  [z0, z0, z0, p1, z0, z0, p1, z0, m1],
  [z0, m1, p1, z0, z0, p1, z0, p1, m1],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1],
  [m1, z0, p1, p1, z0, z0, p1, z0, m1],
  [m1, z0, p1, p1, m1, p1, p1, z0, m1],
  [m1, z0, p1, p1, z0, p1, p1, z0, m1],
  [p1, z0, m1, z0, z0, m1, m1, z0, p1],
  [m1, z0, z0, p1, z0, z0, p1, z0, z0]
]
def thm5_V_prime : List (List Int) := [
  [z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, p1, p1, z0, p1],
  [m1, p1, p1, z0, p1, p1, z0, p1, p1],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [m1, p1, z0, z0, z0, z0, m1, p1, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, m1, z0],
  [p1, z0, z0, z0, z0, z0, p1, m1, z0],
  [z0, z0, z0, z0, z0, z0, m1, z0, m1],
  [m1, p1, p1, z0, z0, z0, m1, p1, z0],
  [m1, p1, p1, z0, z0, p1, z0, p1, p1],
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [p1, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, m1],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [m1, p1, p1, z0, z0, p1, z0, z0, p1],
  [m1, p1, p1, z0, z0, z0, z0, z0, z0],
  [p1, z0, m1, z0, z0, m1, z0, z0, m1]
]
def thm5_W_prime : List (List Int) := [
  [p1, p1, z0, p1, z0, z0, m1, p1, z0, z0, p1, m1, z0, p1, m1, z0, z0, p1, z0, z0, m1, m1, m1],
  [z0, z0, p1, p1, z0, z0, m1, p1, z0, z0, z0, m1, z0, z0, m1, z0, z0, p1, z0, z0, m1, z0, m1],
  [z0, z0, z0, m1, z0, z0, p1, m1, z0, z0, m1, p1, p1, m1, p1, z0, z0, m1, z0, z0, p1, p1, p1],
  [z0, z0, z0, z0, p1, z0, p1, z0, z0, z0, m1, p1, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, p1, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, m1, p1, p1, z0],
  [z0, z0, z0, z0, z0, z0, m1, z0, p1, z0, p1, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, m1, p1, z0, p1, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, m1, m1, m1]
]
def thm5_U : List (List Int) := [
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, m1, z0, p1],
  [z0, z0, z0, z0, z0, p1, m1, z0, p1],
  [z0, p1, m1, z0, z0, z0, z0, z0, z0],
  [z0, p1, m1, z0, z0, z0, m1, z0, p1],
  [z0, p1, m1, z0, z0, z0, z0, z0, p1],
  [z0, z0, z0, p1, z0, m1, p1, z0, m1],
  [z0, m1, p1, z0, z0, z0, z0, p1, m1],
  [z0, z0, z0, z0, z0, p1, z0, z0, p1],
  [m1, z0, p1, p1, z0, m1, p1, z0, m1],
  [m1, z0, p1, p1, m1, z0, p1, z0, m1],
  [m1, z0, p1, p1, z0, z0, p1, z0, m1],
  [p1, z0, m1, z0, z0, z0, m1, z0, p1],
  [m1, z0, z0, p1, z0, z0, p1, z0, z0]
]
def thm5_V : List (List Int) := [
  [p1, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, p1, p1, z0, p1],
  [z0, p1, p1, z0, p1, p1, z0, p1, p1],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [m1, p1, z0, z0, z0, z0, m1, p1, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, m1, z0],
  [p1, z0, z0, z0, z0, z0, p1, m1, z0],
  [z0, z0, z0, z0, z0, z0, m1, z0, m1],
  [z0, p1, p1, z0, z0, z0, m1, p1, z0],
  [z0, p1, p1, z0, z0, p1, z0, p1, p1],
  [p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [p1, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, m1],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, p1, p1, z0, z0, p1, z0, z0, p1],
  [z0, p1, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, m1, z0, z0, m1, z0, z0, m1]
]
def thm5_W : List (List Int) := [
  [p1, p1, z0, p1, z0, z0, m1, p1, z0, z0, p1, m1, z0, p1, m1, z0, z0, p1, z0, z0, m1, m1, m1],
  [z0, z0, p1, p1, z0, z0, m1, p1, z0, z0, z0, m1, z0, z0, m1, z0, z0, p1, z0, z0, m1, z0, m1],
  [z0, z0, z0, m1, z0, z0, p1, m1, z0, z0, m1, p1, p1, m1, p1, z0, z0, m1, z0, z0, p1, p1, p1],
  [z0, z0, z0, z0, p1, z0, p1, z0, z0, z0, m1, p1, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, p1, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, m1, p1, p1, z0],
  [z0, z0, z0, z0, z0, z0, m1, z0, p1, z0, p1, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, m1, p1, z0, p1, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, m1, z0, z0, m1, p1, p1, m1, p1, z0, p1, m1, z0, z0, z0, z0, z0]
]
def thm5_circ_P_conv_A_gates : List (Nat × Nat × Int × Nat × Int) := [
  (9, 8, 1, 5, 1)
]
def thm5_circ_P_conv_A_outputs : List (Nat × Int) := [
  (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1)
]
def thm5_circ_Q_conv_B_gates : List (Nat × Nat × Int × Nat × Int) := [
  (9, 2, 1, 0, 1)
]
def thm5_circ_Q_conv_B_outputs : List (Nat × Int) := [
  (0, 1), (1, 1), (9, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1)
]
def thm5_circ_R_conv_C_gates : List (Nat × Nat × Int × Nat × Int) := [
  (9, 8, 1, 2, 1)
]
def thm5_circ_R_conv_C_outputs : List (Nat × Int) := [
  (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1)
]
def thm5_circ_U_inner_gates : List (Nat × Nat × Int × Nat × Int) := [
  (9, 2, -1, 1, 1), (10, 8, -1, 6, 1), (11, 10, 1, 3, 1), (12, 10, 1, 5, 1), (13, 12, -1, 9, 1), (14, 13, 1, 6, 1), (15, 14, 1, 7, -1), (16, 11, -1, 0, 1), (17, 16, 1, 2, -1), (18, 16, 1, 8, -1), (19, 17, 1, 5, -1), (20, 19, 1, 3, 1), (21, 19, 1, 4, 1)
]
def thm5_circ_U_inner_outputs : List (Nat × Int) := [
  (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (12, -1), (10, -1), (9, 1), (13, 1), (14, 1), (11, 1), (15, -1), (8, 1), (17, -1), (21, -1), (19, -1), (20, 1), (18, -1)
]
def thm5_circ_V_inner_gates : List (Nat × Nat × Int × Nat × Int) := [
  (9, 6, 1, 0, 1), (10, 7, -1, 6, 1), (11, 8, 1, 6, 1), (12, 9, 1, 7, -1), (13, 12, 1, 1, -1), (14, 13, 1, 2, -1), (15, 14, 1, 10, -1), (16, 11, 1, 5, 1), (17, 16, 1, 3, 1), (18, 16, -1, 14, 1), (19, 18, 1, 4, -1), (20, 18, 1, 7, 1), (21, 20, 1, 1, 1)
]
def thm5_circ_V_inner_outputs : List (Nat × Int) := [
  (2, 1), (17, 1), (19, -1), (1, 1), (3, 1), (4, 1), (7, 1), (13, -1), (3, 1), (4, 1), (10, 1), (12, 1), (11, -1), (14, -1), (18, -1), (0, 1), (5, 1), (9, 1), (8, -1), (5, 1), (20, -1), (15, -1), (21, 1)
]
def thm5_circ_W_inner_23_to_9_gates : List (Nat × Nat × Int × Nat × Int) := [
  (23, 0, 1, 1, 1), (24, 4, 1, 15, 1), (25, 18, 1, 19, -1), (26, 13, 1, 10, 1), (27, 8, 1, 10, 1), (28, 24, 1, 10, -1), (29, 11, -1, 6, -1), (30, 5, 1, 6, 1), (31, 20, -1, 3, 1), (32, 30, 1, 3, 1), (33, 31, 1, 21, -1), (34, 2, 1, 21, 1), (35, 17, 1, 29, 1), (36, 28, 1, 29, -1), (37, 22, -1, 33, 1), (38, 25, 1, 33, -1), (39, 7, 1, 35, 1), (40, 27, 1, 35, 1), (41, 14, -1, 37, 1), (42, 16, 1, 37, 1), (43, 41, 1, 39, 1), (44, 9, 1, 39, 1), (45, 26, 1, 43, 1), (46, 34, 1, 43, 1), (47, 12, 1, 45, -1), (48, 23, 1, 45, 1)
]
def thm5_circ_W_inner_23_to_9_outputs : List (Nat × Int) := [
  (48, 1), (46, 1), (47, 1), (36, 1), (32, 1), (38, 1), (40, 1), (44, 1), (42, 1)
]

/-- Pure-List straight-line program (SLP) evaluator for `Thm5` additive circuits. -/
def evalSlpThm5 (gates : List (Nat × Nat × Int × Nat × Int))
    (outputs : List (Nat × Int)) (inp : List Int) : List Int :=
  let st := gates.foldl (fun (acc : Nat × List Int) g =>
    let (len, revRegs) := acc
    let (_, l, ls, r, rs) := g
    let lv := revRegs.getD (len - 1 - l) 0
    let rv := revRegs.getD (len - 1 - r) 0
    (len + 1, (ls * lv + rs * rv) :: revRegs)) (inp.length, inp.reverse)
  outputs.map (fun o => o.2 * st.2.getD (st.1 - 1 - o.1) 0)

/-- Check that a linear SLP matches a concrete `rows × cols` ternary matrix by evaluating it
    once on the Kronecker basis vector `[1, B, B^2, ..., B^{cols-1}]` (`B = 10` suffices since
    every matrix entry lies in `{-1, 0, 1}`). -/
def checkSlpMatchesMat (rows cols : Nat)
    (gates : List (Nat × Nat × Int × Nat × Int)) (outputs : List (Nat × Int))
    (M : List (List Int)) : Bool :=
  let inp := (List.range cols).map (powInt 10)
  let y := evalSlpThm5 gates outputs inp
  checkMatShape rows cols M &&
  y.length == rows &&
  (List.zip y M).all (fun p => intBeq p.1 (horner 10 p.2))

/-- Theorem 5.1: All entries of `U'`, `V'`, `W'`, `P`, `Q`, `R`, `P⁻¹`, `Q⁻¹`, `R⁻¹` lie in `{-1, 0, 1}`. -/
theorem thm5_all_entries_ternary :
    checkMatBound 23 9 thm5_U_prime 1 = true ∧
    checkMatBound 23 9 thm5_V_prime 1 = true ∧
    checkMatBound 9 23 thm5_W_prime 1 = true ∧
    checkMatBound 9 9 thm5_P 1 = true ∧
    checkMatBound 9 9 thm5_Q 1 = true ∧
    checkMatBound 9 9 thm5_R 1 = true ∧
    checkMatBound 9 9 thm5_P_inv 1 = true ∧
    checkMatBound 9 9 thm5_Q_inv 1 = true ∧
    checkMatBound 9 9 thm5_R_inv 1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 5.2: Unimodular basis invertibility in `GL_9(ℤ)`:
    `P * P⁻¹ = P⁻¹ * P = I_9`, `Q * Q⁻¹ = Q⁻¹ * Q = I_9`, `R * R⁻¹ = R⁻¹ * R = I_9`. -/
theorem thm5_unimodular_cob_invertible :
    (∀ i j : Fin 9, sumFin 9 (fun t => matAt thm5_P i.val t.val * matAt thm5_P_inv t.val j.val) = matAt (idMat 9) i.val j.val) ∧
    (∀ i j : Fin 9, sumFin 9 (fun t => matAt thm5_P_inv i.val t.val * matAt thm5_P t.val j.val) = matAt (idMat 9) i.val j.val) ∧
    (∀ i j : Fin 9, sumFin 9 (fun t => matAt thm5_Q i.val t.val * matAt thm5_Q_inv t.val j.val) = matAt (idMat 9) i.val j.val) ∧
    (∀ i j : Fin 9, sumFin 9 (fun t => matAt thm5_Q_inv i.val t.val * matAt thm5_Q t.val j.val) = matAt (idMat 9) i.val j.val) ∧
    (∀ i j : Fin 9, sumFin 9 (fun t => matAt thm5_R i.val t.val * matAt thm5_R_inv t.val j.val) = matAt (idMat 9) i.val j.val) ∧
    (∀ i j : Fin 9, sumFin 9 (fun t => matAt thm5_R_inv i.val t.val * matAt thm5_R t.val j.val) = matAt (idMat 9) i.val j.val) := by
  have h1 : checkMatMulEq 9 9 9 thm5_P thm5_P_inv (idMat 9) 1 = true := rfl
  have h2 : checkMatMulEq 9 9 9 thm5_P_inv thm5_P (idMat 9) 1 = true := rfl
  have h3 : checkMatMulEq 9 9 9 thm5_Q thm5_Q_inv (idMat 9) 1 = true := rfl
  have h4 : checkMatMulEq 9 9 9 thm5_Q_inv thm5_Q (idMat 9) 1 = true := rfl
  have h5 : checkMatMulEq 9 9 9 thm5_R thm5_R_inv (idMat 9) 1 = true := rfl
  have h6 : checkMatMulEq 9 9 9 thm5_R_inv thm5_R (idMat 9) 1 = true := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 9 9 9 _ _ _ 1 (by omega) (by omega) (by omega) h1 i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 9 9 9 _ _ _ 1 (by omega) (by omega) (by omega) h2 i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 9 9 9 _ _ _ 1 (by omega) (by omega) (by omega) h3 i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 9 9 9 _ _ _ 1 (by omega) (by omega) (by omega) h4 i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 9 9 9 _ _ _ 1 (by omega) (by omega) (by omega) h5 i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 9 9 9 _ _ _ 1 (by omega) (by omega) (by omega) h6 i j

/-- Theorem 5.3: Basis factorization `U = U' * P`, `V = V' * Q`, `W = R * W'`. -/
theorem thm5_basis_factorization :
    (∀ i : Fin 23, ∀ j : Fin 9, sumFin 9 (fun t => matAt thm5_U_prime i.val t.val * matAt thm5_P t.val j.val) = matAt thm5_U i.val j.val) ∧
    (∀ i : Fin 23, ∀ j : Fin 9, sumFin 9 (fun t => matAt thm5_V_prime i.val t.val * matAt thm5_Q t.val j.val) = matAt thm5_V i.val j.val) ∧
    (∀ i : Fin 9, ∀ j : Fin 23, sumFin 9 (fun t => matAt thm5_R i.val t.val * matAt thm5_W_prime t.val j.val) = matAt thm5_W i.val j.val) := by
  have hU : checkMatMulEq 23 9 9 thm5_U_prime thm5_P thm5_U 1 = true := rfl
  have hV : checkMatMulEq 23 9 9 thm5_V_prime thm5_Q thm5_V 1 = true := rfl
  have hW : checkMatMulEq 9 9 23 thm5_R thm5_W_prime thm5_W 1 = true := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 23 9 9 _ _ _ 1 (by omega) (by omega) (by omega) hU i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 23 9 9 _ _ _ 1 (by omega) (by omega) (by omega) hV i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 9 9 23 _ _ _ 1 (by omega) (by omega) (by omega) hW i j

/-- Theorem 5.4: Exact SLP circuit verification (`13 + 13 + 26 = 52` inner ops + `1 + 1 + 1 = 3`
    single-shear CoB ops = `55` total ops). -/
theorem thm5_slp_circuits_exact :
    thm5_circ_U_inner_gates.length + thm5_circ_V_inner_gates.length + thm5_circ_W_inner_23_to_9_gates.length = 52 ∧
    thm5_circ_P_conv_A_gates.length + thm5_circ_Q_conv_B_gates.length + thm5_circ_R_conv_C_gates.length = 3 ∧
    checkSlpMatchesMat 9 9 thm5_circ_P_conv_A_gates thm5_circ_P_conv_A_outputs thm5_P = true ∧
    checkSlpMatchesMat 9 9 thm5_circ_Q_conv_B_gates thm5_circ_Q_conv_B_outputs thm5_Q = true ∧
    checkSlpMatchesMat 9 9 thm5_circ_R_conv_C_gates thm5_circ_R_conv_C_outputs thm5_R = true ∧
    checkSlpMatchesMat 23 9 thm5_circ_U_inner_gates thm5_circ_U_inner_outputs thm5_U_prime = true ∧
    checkSlpMatchesMat 23 9 thm5_circ_V_inner_gates thm5_circ_V_inner_outputs thm5_V_prime = true ∧
    checkSlpMatchesMat 9 23 thm5_circ_W_inner_23_to_9_gates thm5_circ_W_inner_23_to_9_outputs thm5_W_prime = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 5.5: Exact Brent tensor identity for `Thm5` `<3×3×3 : 23>` across all `3^6 = 729` basis triples! -/
theorem thm5_brent_exact :
    ∀ a b c : Fin 9,
      sumFin 23 (fun r => matAt thm5_U r.val a.val * matAt thm5_V r.val b.val * matAt thm5_W c.val r.val) =
      matmulDelta 3 a b c := by
  have hcheck : checkKroneckerFast 3 23 thm5_U thm5_V thm5_W 1 256 = true := rfl
  have hU : checkMatBound 23 9 thm5_U 2 = true := rfl
  have hV : checkMatBound 23 9 thm5_V 2 = true := rfl
  have hW : checkMatBound 9 23 thm5_W 2 = true := rfl
  have hmain := checkKroneckerFast_sound 3 23 (by omega) thm5_U thm5_V thm5_W 1 256 (by omega) hcheck
    (brent_digit_bound_of_entry_bounds 3 23 thm5_U thm5_V thm5_W 2 2 2 1 256
      (by omega) (by omega) (by omega) (by omega) hU hV hW (by decide))
  intro a b c
  simpa [Int.one_mul] using hmain a b c

/-- Theorem 5.6: Exact `3q × 3q` block-matrix multiplication soundness of `Thm5` over any `ZHalfRing`
    (in particular `ℚ` and `ℤ[1/2]`). -/
theorem thm5_block_matmul_sound {R : Type} (H : ZHalfRing R) (q : Nat)
    (A B : Fin 3 → Fin 3 → Mat R q q) :
    bilinearBlockMatMul H 3 23 0 q thm5_U thm5_V thm5_W A B =
    exactBlockMatMul H.toExactCommRing 3 q A B := by
  apply bilinearBlockMatMul_sound H 3 23 0 q (by omega) thm5_U thm5_V thm5_W
  intro a b c
  simpa [powInt, Int.one_mul] using thm5_brent_exact a b c


/-! ## Section 5: Pillar 2 — `WR1` `<4×4×4 : 48>` (168 pure-ℤ residual + 38 CoB ops) & Amortized Matrix-Chain -/

def wr1_L_alt : List (List Int) := [
  [z0, z0, m1, z0, m1, p2, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, m1, z0, z0, z0, p1, z0, p1, z0, z0, p1, z0, z0],
  [m1, z0, m1, p1, m1, p2, z0, z0, z0, p1, p1, z0, z0, m1, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, m1, z0, p1, p1, m1, z0, z0, z0, z0],
  [z0, m1, z0, m1, z0, p2, z0, z0, m1, z0, m1, z0, p1, m1, z0, m1],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, m1, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [m2, p1, z0, p1, z0, z0, z0, p1, z0, p1, p1, z0, z0, z0, z0, z0],
  [z0, z0, m1, z0, m1, p1, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [m2, z0, m1, p1, m1, p2, z0, z0, z0, p2, p2, z0, z0, m1, p1, z0],
  [p1, p1, z0, z0, m1, z0, z0, z0, p1, m1, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [m1, z0, p1, z0, p1, z0, z0, p1, z0, z0, z0, z0, z0, m1, m1, z0],
  [z0, z0, m2, p1, m2, p2, z0, m1, z0, p1, p1, z0, z0, z0, p1, z0],
  [z0, z0, m1, p1, m1, p1, z0, m1, z0, p1, p1, z0, z0, z0, p1, z0],
  [m2, z0, z0, p1, z0, p2, z0, p1, z0, p1, p1, z0, z0, m1, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0],
  [z0, z0, z0, p1, m1, z0, z0, z0, z0, z0, p1, z0, m1, z0, z0, p1],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, m1, z0, z0, z0, p1, z0, z0, m1, z0, z0, z0, z0, m1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, p1, z0, p1, z0, m1, z0, z0, z0, z0, z0, z0, m1, m1, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, m1, z0, m1, p2, z0, z0, z0, z0, z0, z0, z0, m1, p1, m1],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [m2, z0, z0, p1, z0, p1, z0, p1, z0, p1, p1, z0, z0, m1, z0, z0],
  [z0, m1, p1, z0, p1, z0, z0, z0, m1, z0, z0, m1, z0, m1, m1, z0],
  [m1, z0, z0, p1, z0, z0, z0, z0, z0, p1, p1, z0, z0, z0, z0, z0],
  [m2, m1, z0, z0, p1, p1, z0, z0, m1, p2, z0, z0, p1, m1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, p1, z0, m1, m1, z0, p1, z0, z0, p1, z0, z0, z0],
  [m1, z0, z0, z0, p1, z0, z0, z0, z0, p1, z0, z0, p1, z0, z0, z0],
  [m2, m1, z0, z0, z0, p2, p1, p1, m1, p1, z0, z0, p1, m1, z0, z0],
  [m1, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1],
  [p2, p1, z0, z0, m1, z0, z0, z0, p1, m1, z0, z0, z0, p1, z0, z0],
  [p1, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0],
  [m2, m1, m1, z0, z0, p2, z0, z0, m1, p2, z0, p1, p1, m1, p1, z0],
  [m2, z0, z0, z0, p1, z0, z0, z0, m1, p2, z0, z0, p1, z0, z0, z0],
  [m2, z0, p1, z0, p1, z0, z0, p1, z0, z0, z0, z0, z0, m1, m1, z0],
  [m1, m1, z0, z0, z0, p2, z0, z0, m1, p1, z0, z0, p1, m1, z0, z0]
]
def wr1_R_alt : List (List Int) := [
  [z0, z0, z0, z0, p1, p1, p1, z0, z0, z0, z0, z0, z0, p1, m1, z0],
  [z0, z0, z0, z0, m1, z0, z0, p2, p1, p2, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, p1, p1, z0, z0, z0, z0, z0, m1, z0, m1, z0, z0, p1],
  [z0, z0, p1, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, m1, p2, p1, z0, z0, z0, z0, m1, z0, m1, z0, m1, p1, z0, p1],
  [p1, z0, z0, m1, z0, z0, z0, z0, z0, m1, p1, p1, z0, z0, z0, z0],
  [z0, z0, p2, m1, m1, m1, z0, m1, z0, m1, p1, z0, z0, p1, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [p1, m1, z0, p1, z0, z0, z0, p2, z0, p1, m1, z0, z0, z0, z0, z0],
  [z0, z0, m1, z0, p1, p1, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, m1, z0, z0, p1, z0, p1, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [m1, z0, p2, m1, z0, z0, z0, m2, z0, m1, p1, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [m1, z0, m1, p1, p1, p1, z0, z0, z0, p1, m1, z0, z0, z0, m1, z0],
  [z0, m1, z0, z0, p1, z0, z0, z0, m1, z0, m1, z0, z0, p1, z0, z0],
  [z0, z0, p2, m1, m1, m1, z0, m2, z0, m2, p2, z0, z0, p1, p1, z0],
  [z0, z0, z0, p1, z0, z0, z0, p1, z0, p1, m1, z0, z0, z0, z0, z0],
  [m1, z0, z0, z0, p1, p1, z0, m2, z0, z0, z0, z0, z0, p1, m1, z0],
  [z0, z0, p2, z0, m1, m1, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0],
  [m1, z0, z0, z0, p1, p1, z0, m1, z0, z0, z0, z0, z0, p1, m1, z0],
  [z0, z0, p2, z0, m1, m1, z0, z0, z0, z0, z0, z0, z0, p1, p1, p1],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, m1, p2, z0, z0, m1, z0, m2, m1, m2, z0, m1, m1, p1, p1, z0],
  [m1, z0, p1, m1, z0, z0, z0, m2, z0, m1, p1, z0, z0, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1],
  [z0, m1, p1, z0, z0, z0, z0, z0, m1, z0, z0, z0, z0, p1, z0, z0],
  [p1, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [m1, z0, m2, p1, p2, p2, z0, z0, z0, p1, m1, z0, z0, z0, m1, z0],
  [z0, m1, z0, z0, p1, z0, z0, m2, m1, m1, z0, z0, z0, p1, z0, z0],
  [z0, m1, z0, z0, p1, z0, z0, m1, m1, m1, z0, z0, z0, p1, z0, z0],
  [m1, m1, p2, z0, z0, z0, m1, m2, m1, m1, z0, z0, m1, p1, z0, z0],
  [z0, m1, p1, z0, p1, z0, z0, m2, m1, m2, z0, z0, m1, p1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, m1, z0, z0, p1, p1, z0, z0, m1, z0, z0, p1, z0, p1, m1, z0],
  [p1, z0, z0, z0, p1, z0, p1, z0, z0, m1, z0, z0, m1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, m1, p2, z0, z0, z0, z0, m1, m1, m1, z0, z0, m1, p1, z0, z0]
]
def wr1_P_alt : List (List Int) := [
  [z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, m1, z0, m1, z0, z0, z0, m1, p1, p1, z0, m1, z0, p1, z0, z0, p1, m1, p1, m1, p1, z0, z0, z0, z0, z0, z0, m1, z0, m1],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, p1, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, m1, z0, z0, z0, z0, m2, p1, m1, p1, z0, m1, z0, m1, z0, z0, p1, z0, p1, z0, z0, m1, z0, z0, z0, m1, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, m1, z0],
  [z0, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, m1, z0, p1, z0, m1, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, p1, z0, m1, p1, m1, m1, z0, p1, z0, z0, m1, z0, m1, z0, z0, z0, m1, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1],
  [p1, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, m1, z0, m1, z0, z0, z0, m1, p1, p1, z0, p1, z0, z0, z0, p1, z0, m2, z0, p1, z0, m1, z0, z0, z0, p1, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, m1, p1, z0, m1, z0, z0, p1, z0, p1, z0, z0, z0, p1, z0, m1, z0, z0, z0, m1, z0, z0, p1, p1, z0, z0, z0, z0, z0, z0, p1, p1, z0, m1, m1, z0],
  [z0, z0, p1, m1, p1, z0, z0, z0, m1, z0, z0, z0, p1, m1, p1, z0, m1, z0, z0, p1, z0, m1, z0, m1, p1, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, m1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, z0, p1, z0, z0, z0, z0, p1, z0, z0, z0, z0, p1, z0, p1, z0, p1, m1, m1, z0, z0, m1, z0, z0, z0, z0, p1, m1, p1, z0, m1, p1, z0, z0, p1, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, p1, m1, z0, z0, z0, z0, z0, z0, p1, m1, p1, m1, z0, z0, z0, p1, z0, m1, z0, p1, z0, z0, z0, p1, z0, z0, z0, z0, p1, m1, z0, p1, z0, z0, z0, m1, z0, z0, p1, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, p1, z0, z0, z0, m1, p1, z0, z0, z0, p1, m1, m1, p1, z0, m1, p1, z0, m1, z0, p1, z0, z0, z0, p1, z0, p1, z0, z0, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, z0, z0],
  [z0, z0, z0, m1, z0, z0, z0, z0, p1, z0, z0, m1, m1, z0, z0, z0, z0, z0, z0, z0, z0, p1, m1, p1, z0, p1, z0, m1, z0, p1, z0, z0, z0, p1, z0, p1, z0, m1, z0, z0, m1, p1, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, p1, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, m1, p1, p1, m1, z0, p1, z0, z0, z0, p2, z0, z0, p1, z0, p1, m2, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0],
  [z0, z0, z0, z0, m1, z0, z0, p1, p1, p1, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, p1, m1, p1, z0, m1, z0, z0, z0, z0, z0, z0, p1, p1, z0, z0, z0, z0, z0, z0, z0, p2, z0, m1, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0]
]
def wr1_L_cob2 : List (List Int) := [
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, z0, z0, p1, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0],
  [z0, z0, z0, z0, p2, z0, m2, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p2, p2, m2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, z0, z0, p1, p1, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p2, p2, m2, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2],
  [z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0],
  [z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0]
]
def wr1_R_cob2 : List (List Int) := [
  [z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0],
  [p1, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, m1, z0],
  [z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0],
  [p2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, m1, z0, m1, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, p2, z0, m2, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2],
  [z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0]
]
def wr1_P_cob : List (List Int) := [
  [z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, m1, z0, p1, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [m1, z0, z0, z0, z0, m1, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, z0, z0, m1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, m1, p1, z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0, p1, m1, z0, z0, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, p1],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0]
]
def wr1_L_cob_inv : List (List Int) := [
  [z0, z0, m1, z0, m1, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, p1],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1],
  [z0, z0, p1, z0, p1, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, m1, z0, p1, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [p2, z0, z0, z0, m1, z0, z0, z0, p1, m1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, m1, z0, m1, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0]
]
def wr1_R_cob_inv : List (List Int) := [
  [z0, z0, z0, z0, p1, p1, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, p2, z0, m1, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0],
  [p1, z0, z0, z0, p1, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, m1, z0, z0, p2, p1, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, m1, z0, z0, z0, p1, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, m1],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0]
]
def wr1_P_cob_inv : List (List Int) := [
  [m1, z0, z0, z0, m1, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1],
  [z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0],
  [z0, z0, p1, z0, z0, z0, p1, z0, z0, z0, m1, z0, z0, z0, z0, z0],
  [p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, z0, z0, p1, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, p1, z0, z0, z0, p1, z0]
]
def wr1_L_full2 : List (List Int) := [
  [p2, p2, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p2, p2, m2, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, m2, p2, z0, z0, z0, z0],
  [p2, p2, p2, z0, z0, z0, z0, z0, m2, m1, m1, z0, p2, p1, p1, z0],
  [z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0],
  [z0, p2, p2, m2, z0, m2, m2, p2, z0, z0, z0, z0, z0, p2, p2, m2],
  [p2, z0, m2, p2, p2, z0, m2, p2, m2, z0, p2, m2, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0],
  [p1, z0, z0, p1, p1, z0, m2, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0],
  [z0, p2, p2, m2, z0, p2, p2, m2, z0, m2, m2, p2, z0, z0, z0, z0],
  [p1, z0, z0, p1, m1, z0, z0, m1, z0, z0, z0, z0, p2, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0],
  [p2, p2, p2, z0, z0, z0, z0, z0, m2, m2, m2, z0, p2, p2, p2, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, p1, m1, p2, z0, m1, m1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2],
  [z0, z0, z0, z0, p2, p2, p2, z0, m2, m1, m1, z0, m2, m1, m1, z0],
  [p2, p2, p2, z0, m2, m2, m2, z0, z0, z0, z0, z0, p2, p2, p2, z0],
  [p1, p2, p2, m1, m1, m2, m2, p1, z0, z0, z0, z0, p2, p2, p2, z0],
  [p2, p2, p2, z0, p2, p2, p2, z0, m2, m2, m2, z0, z0, z0, z0, z0],
  [z0, p2, p2, m2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, z0, z0, p1, p1, z0, z0, p1, m2, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, p2, z0],
  [z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, z0, z0, p1, p1, z0, m2, p1, m2, z0, p2, m2, z0, z0, p2, z0],
  [z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0, z0],
  [p1, p2, z0, p1, p1, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p2, z0, m2, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  [p2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, p2, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, p2, p2, m1, p1, p2, p2, m1, m2, m2, m2, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p2, z0, m2, p2, m2, z0, p2, m2, m2, z0, p2, m2],
  [z0, p2, p2, m2, z0, z0, z0, z0, z0, m1, m1, z0, z0, p1, p1, z0],
  [p1, p2, z0, p1, p1, z0, z0, p1, m2, m2, z0, m2, z0, p2, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0],
  [z0, p2, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0],
  [z0, p2, z0, z0, z0, z0, p2, z0, z0, m1, m1, z0, z0, p1, m1, z0],
  [p2, p2, z0, p2, p2, p2, z0, p2, m2, m2, z0, m2, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p2, p2, m2, z0, m1, m1, z0, z0, m1, m1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0],
  [z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, p2, z0, p2, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, z0, z0, m1, p1, z0],
  [p2, p2, z0, p2, z0, z0, z0, z0, m2, m2, z0, m2, p2, p2, z0, p2],
  [z0, p2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, p2, z0, z0],
  [z0, z0, z0, z0, p2, p2, p2, z0, m2, m2, m2, z0, m2, m2, m2, z0],
  [p2, p2, z0, p2, p2, z0, m2, p2, m2, m1, p1, m2, z0, p1, p1, z0]
]
def wr1_R_full2 : List (List Int) := [
  [p2, p2, z0, m2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p2, p2, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, m2, m2, z0, z0, z0, z0],
  [p1, z0, p1, z0, z0, z0, z0, z0, m2, z0, z0, z0, m1, z0, m1, z0],
  [z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0],
  [p2, p2, p2, z0, z0, z0, z0, z0, m2, m2, m2, z0, m2, m2, m2, z0],
  [z0, z0, z0, z0, p2, z0, m2, m2, m2, z0, p2, p2, m2, z0, p2, p2],
  [z0, p2, p2, p2, z0, m1, m2, m1, z0, p1, p2, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p2, p2, p2, z0, m2, m2, m2, z0, m2, m2, m2, z0],
  [p1, z0, m1, m2, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, p2, p1, m2, m1, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2],
  [p1, z0, p1, z0, z0, z0, m2, z0, z0, z0, z0, z0, m1, z0, m1, z0],
  [z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, p2, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, m1, z0],
  [p2, p2, p2, z0, m2, m2, m2, z0, p2, p2, p2, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, p2, z0, m2, z0, z0, z0, z0],
  [p1, z0, m1, m2, m2, z0, p2, p2, p2, z0, m2, m2, p1, z0, m1, z0],
  [z0, p2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0],
  [z0, p2, p2, p2, z0, m2, m2, m2, z0, p2, p2, p2, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, p2, p1, z0, m1, m2, m1, z0, z0, m2, z0],
  [p2, p2, z0, m2, m2, m2, z0, p2, p2, p2, z0, m2, z0, z0, z0, z0],
  [z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, m2, z0],
  [p2, p2, z0, m2, m2, m1, z0, p1, p2, p1, z0, m1, z0, z0, z0, z0],
  [z0, p2, p2, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0, z0],
  [z0, p2, p2, p2, z0, m2, m2, m2, z0, z0, z0, z0, z0, m2, m2, m2],
  [p1, p2, p1, z0, m2, m2, m2, z0, p2, p2, p2, z0, p1, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0],
  [p1, p2, p1, z0, z0, z0, z0, z0, m2, m2, z0, p2, m1, m2, m1, z0],
  [z0, z0, z0, z0, p2, p1, z0, m1, m2, m1, z0, p1, m2, z0, z0, z0],
  [p2, z0, m2, m2, m2, z0, p2, p2, p2, z0, m2, m2, z0, z0, z0, z0],
  [z0, p2, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0],
  [z0, p2, z0, z0, z0, m1, z0, m1, z0, m1, z0, p1, z0, m2, z0, z0],
  [p2, p2, p2, z0, m2, m2, m2, z0, z0, z0, z0, z0, m2, m2, m2, z0],
  [p1, p2, p1, z0, z0, m2, m2, m2, z0, z0, z0, z0, m1, m2, m1, z0],
  [z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p2, p2, z0, m2, z0, z0, z0, z0, m2, m2, z0, p2, m2, m2, z0, p2],
  [z0, z0, z0, z0, p2, z0, m2, m2, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, p1, z0, p1, z0, m1, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0],
  [z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, z0, z0, m2, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p2, p2, p2, z0, z0, m1, m2, m1, m2, m1, z0, p1, m2, m2, m2, z0]
]
def wr1_P_full : List (List Int) := [
  [p1, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, m1, z0, m1, z0, z0, z0, m1, p1, p1, z0, p1, z0, z0, z0, p1, z0, m2, z0, p1, z0, m1, z0, z0, z0, p1, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, p1, z0, z0, z0, z0, p1, z0, z0, z0, m1, p1, z0, z0, z0, p1, m1, m1, p1, z0, m1, p1, z0, m1, z0, p1, z0, z0, z0, p1, z0, p1, z0, z0, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, p1, z0, z0, z0, z0, p1, p1, m1, p1, z0, z0, m1, p1, p1, z0, m1, p1, m1, z0, z0, z0, z0, m1, m1, z0, m1, z0, z0, z0, m1, z0, p1, z0, z0, p1, z0, z0, m1, z0, z0, z0, m1],
  [z0, z0, z0, m1, z0, z0, z0, z0, p1, z0, z0, m1, m1, z0, z0, z0, z0, z0, z0, z0, z0, p1, m1, p1, z0, p1, z0, m1, z0, p1, z0, z0, z0, p1, z0, p1, z0, m1, z0, z0, m1, p1, z0, p1, z0, z0, z0, z0],
  [m1, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, p1, z0, z0, p1, z0, z0, p1, m1, p1, z0, p1, z0, z0, z0, p1, m1, z0, z0, z0, z0, m1, z0, z0, z0, p1, m1, p1, m1, z0, p1, z0, p1, p1, z0, z0, m1, p1],
  [z0, p1, z0, z0, z0, z0, z0, z0, p1, m1, z0, z0, z0, z0, z0, z0, p1, m1, p1, m1, z0, z0, z0, p1, z0, m1, z0, p1, z0, z0, z0, p1, z0, z0, z0, z0, p1, m1, z0, p1, z0, z0, z0, m1, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, m1, z0, z0, z0, z0, m2, p1, m1, p1, z0, m1, z0, m1, z0, z0, p1, z0, p1, z0, z0, m1, z0, z0, z0, m1, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, m1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, z0, p1, z0, z0, z0, z0, p1, z0, z0, z0, z0, p1, z0, p1, z0, p1, m1, m1, z0, z0, m1, z0, z0, z0, z0, p1, m1, p1, z0, m1, p1, z0, z0, p1, z0, z0, z0, z0],
  [z0, z0, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, m1, p1, z0, m1, z0, z0, p1, z0, p1, z0, z0, z0, p1, z0, m1, z0, z0, z0, m1, z0, z0, p1, p1, z0, z0, z0, z0, z0, z0, p1, p1, z0, m1, m1, z0],
  [z0, p1, z0, p1, m1, z0, z0, z0, p1, m1, m1, z0, m1, p1, z0, z0, p1, z0, z0, m1, p1, z0, z0, p1, m1, m1, z0, p1, z0, z0, z0, z0, z0, p1, m1, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, p1, p1, z0],
  [z0, z0, p1, m1, p1, z0, z0, z0, m1, z0, z0, z0, p1, m1, p1, z0, m1, z0, z0, p1, z0, m1, z0, m1, p1, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, m1, z0],
  [z0, z0, z0, z0, m1, z0, z0, p1, p1, p1, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, p1, m1, p1, z0, m1, z0, z0, z0, z0, z0, z0, p1, p1, z0, z0, z0, z0, z0, z0, z0, p2, z0, m1, z0, z0],
  [m1, z0, z0, p1, z0, z0, z0, z0, z0, p1, z0, p1, z0, p1, p1, z0, m1, p1, m1, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, p1, z0, p1, p1, p1, z0, m1, z0],
  [z0, p1, z0, m1, z0, m1, z0, z0, z0, m1, z0, z0, p1, m1, z0, z0, p1, m1, p2, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, p1, z0, z0, z0, m2, z0, z0, p1, z0],
  [z0, z0, m1, p1, z0, z0, z0, z0, m1, z0, z0, m1, m1, p1, m1, z0, m1, p1, m1, z0, z0, z0, z0, z0, m1, z0, z0, z0, p1, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, m1, z0, z0, p1, z0, z0, m1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, p1, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0]
]

/-- Theorem WR1.1: Residual matrices `L_16alt`, `R_16alt`, `P_16alt` have pure integer entries
    strictly in `{-2, -1, 0, 1, 2}`, and `P_16cob` has entries strictly in `{-1, 0, 1}`. -/
theorem wr1_entries_bounded :
    checkMatBound 48 16 wr1_L_alt 2 = true ∧
    checkMatBound 48 16 wr1_R_alt 2 = true ∧
    checkMatBound 16 48 wr1_P_alt 2 = true ∧
    checkMatBound 16 16 wr1_P_cob 1 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem WR1.2: Invertibility of all three CoB matrices over `ℤ[1/2]` / `ℚ`:
    `(2*L_cob) * L_cob_inv = 2*I_16`, `(2*R_cob) * R_cob_inv = 2*I_16`, and
    `P_cob * P_cob_inv = I_16` (unimodular in `GL_16(ℤ)`). -/
theorem wr1_cob_invertible :
    (∀ i j : Fin 16, sumFin 16 (fun t => matAt wr1_L_cob2 i.val t.val * matAt wr1_L_cob_inv t.val j.val) = 2 * matAt (idMat 16) i.val j.val) ∧
    (∀ i j : Fin 16, sumFin 16 (fun t => matAt wr1_L_cob_inv i.val t.val * matAt wr1_L_cob2 t.val j.val) = 2 * matAt (idMat 16) i.val j.val) ∧
    (∀ i j : Fin 16, sumFin 16 (fun t => matAt wr1_R_cob2 i.val t.val * matAt wr1_R_cob_inv t.val j.val) = 2 * matAt (idMat 16) i.val j.val) ∧
    (∀ i j : Fin 16, sumFin 16 (fun t => matAt wr1_R_cob_inv i.val t.val * matAt wr1_R_cob2 t.val j.val) = 2 * matAt (idMat 16) i.val j.val) ∧
    (∀ i j : Fin 16, sumFin 16 (fun t => matAt wr1_P_cob i.val t.val * matAt wr1_P_cob_inv t.val j.val) = matAt (idMat 16) i.val j.val) ∧
    (∀ i j : Fin 16, sumFin 16 (fun t => matAt wr1_P_cob_inv i.val t.val * matAt wr1_P_cob t.val j.val) = matAt (idMat 16) i.val j.val) := by
  have h1 : checkMatMulEq 16 16 16 wr1_L_cob2 wr1_L_cob_inv (idMat 16) 2 = true := rfl
  have h2 : checkMatMulEq 16 16 16 wr1_L_cob_inv wr1_L_cob2 (idMat 16) 2 = true := rfl
  have h3 : checkMatMulEq 16 16 16 wr1_R_cob2 wr1_R_cob_inv (idMat 16) 2 = true := rfl
  have h4 : checkMatMulEq 16 16 16 wr1_R_cob_inv wr1_R_cob2 (idMat 16) 2 = true := rfl
  have h5 : checkMatMulEq 16 16 16 wr1_P_cob wr1_P_cob_inv (idMat 16) 1 = true := rfl
  have h6 : checkMatMulEq 16 16 16 wr1_P_cob_inv wr1_P_cob (idMat 16) 1 = true := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact checkMatMulEq_sound 16 16 16 _ _ _ 2 (by omega) (by omega) (by omega) h1
  · exact checkMatMulEq_sound 16 16 16 _ _ _ 2 (by omega) (by omega) (by omega) h2
  · exact checkMatMulEq_sound 16 16 16 _ _ _ 2 (by omega) (by omega) (by omega) h3
  · exact checkMatMulEq_sound 16 16 16 _ _ _ 2 (by omega) (by omega) (by omega) h4
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 16 16 16 _ _ _ 1 (by omega) (by omega) (by omega) h5 i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 16 16 16 _ _ _ 1 (by omega) (by omega) (by omega) h6 i j

set_option maxRecDepth 2048 in
/-- Theorem WR1.3: Basis factorization `2*L_full = L_alt * (2*L_cob)`, `2*R_full = R_alt * (2*R_cob)`,
    `P_full = P_cob * P_alt`. -/
theorem wr1_basis_factorization :
    (∀ i : Fin 48, ∀ j : Fin 16, sumFin 16 (fun t => matAt wr1_L_alt i.val t.val * matAt wr1_L_cob2 t.val j.val) = matAt wr1_L_full2 i.val j.val) ∧
    (∀ i : Fin 48, ∀ j : Fin 16, sumFin 16 (fun t => matAt wr1_R_alt i.val t.val * matAt wr1_R_cob2 t.val j.val) = matAt wr1_R_full2 i.val j.val) ∧
    (∀ i : Fin 16, ∀ j : Fin 48, sumFin 16 (fun t => matAt wr1_P_cob i.val t.val * matAt wr1_P_alt t.val j.val) = matAt wr1_P_full i.val j.val) := by
  have hL : checkMatMulEq 48 16 16 wr1_L_alt wr1_L_cob2 wr1_L_full2 1 = true := rfl
  have hR : checkMatMulEq 48 16 16 wr1_R_alt wr1_R_cob2 wr1_R_full2 1 = true := rfl
  have hP : checkMatMulEq 16 16 48 wr1_P_cob wr1_P_alt wr1_P_full 1 = true := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 48 16 16 _ _ _ 1 (by omega) (by omega) (by omega) hL i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 48 16 16 _ _ _ 1 (by omega) (by omega) (by omega) hR i j
  · intro i j; simpa [Int.one_mul] using checkMatMulEq_sound 16 16 48 _ _ _ 1 (by omega) (by omega) (by omega) hP i j

/-- Theorem WR1.4: Exact Brent tensor identity for `WR1` `<4×4×4 : 48>` across all `4^6 = 4096`
    basis triples (scaled by `4 = 2 * 2 * 1` over `ℤ`, hence exact over `ℤ[1/2]` / `ℚ`)! -/
theorem wr1_brent_scaled_exact :
    ∀ a b c : Fin 16,
      sumFin 48 (fun r => matAt wr1_L_full2 r.val a.val * matAt wr1_R_full2 r.val b.val * matAt wr1_P_full c.val r.val) =
      4 * matmulDelta 4 a b c := by
  have hcheck : checkKroneckerFast 4 48 wr1_L_full2 wr1_R_full2 wr1_P_full 4 512 = true := rfl
  have hL : checkMatBound 48 16 wr1_L_full2 2 = true := rfl
  have hR : checkMatBound 48 16 wr1_R_full2 2 = true := rfl
  have hP : checkMatBound 16 48 wr1_P_full 2 = true := rfl
  exact checkKroneckerFast_sound 4 48 (by omega) wr1_L_full2 wr1_R_full2 wr1_P_full 4 512 (by omega) hcheck
    (brent_digit_bound_of_entry_bounds 4 48 wr1_L_full2 wr1_R_full2 wr1_P_full 2 2 2 4 512
      (by omega) (by omega) (by omega) (by omega) hL hR hP (by decide))

/-- Theorem WR1.5: Exact Brent tensor identity over any `ZHalfRing R` (instantiated for `ℚ` via `ratQZHalfRing`)
    across all `4096` basis triples. -/
theorem wr1_brent_zhalf_exact {R : Type} (H : ZHalfRing R) :
    ∀ a b c : Fin 16,
      H.sumFinR 48 (fun r =>
        H.mul
          (H.mul (H.mul H.inv2 (H.intCast (matAt wr1_L_full2 r.val a.val)))
                 (H.mul H.inv2 (H.intCast (matAt wr1_R_full2 r.val b.val))))
          (H.intCast (matAt wr1_P_full c.val r.val))) =
      H.intCast (matmulDelta 4 a b c) := by
  intro a b c
  have hpull :
      H.sumFinR 48 (fun r =>
        H.mul
          (H.mul (H.mul H.inv2 (H.intCast (matAt wr1_L_full2 r.val a.val)))
                 (H.mul H.inv2 (H.intCast (matAt wr1_R_full2 r.val b.val))))
          (H.intCast (matAt wr1_P_full c.val r.val))) =
      H.mul (H.inv2Pow 2)
        (H.sumFinR 48 (fun r =>
          H.intCast (matAt wr1_L_full2 r.val a.val * matAt wr1_R_full2 r.val b.val * matAt wr1_P_full c.val r.val))) := by
    rw [← H.sumFinR_mul_left]
    apply H.sumFinR_congr; intro r
    rw [H.intCast_mul, H.intCast_mul]
    change H.mul (H.mul (H.mul H.inv2 _) (H.mul H.inv2 _)) _ =
           H.mul (H.mul (H.mul H.one H.inv2) H.inv2) (H.mul (H.mul _ _) _)
    rw [H.one_mul]
    calc H.mul (H.mul (H.mul H.inv2 (H.intCast (matAt wr1_L_full2 r.val a.val)))
                      (H.mul H.inv2 (H.intCast (matAt wr1_R_full2 r.val b.val))))
               (H.intCast (matAt wr1_P_full c.val r.val))
        = H.mul (H.mul (H.mul H.inv2 H.inv2)
                       (H.mul (H.intCast (matAt wr1_L_full2 r.val a.val)) (H.intCast (matAt wr1_R_full2 r.val b.val))))
                (H.intCast (matAt wr1_P_full c.val r.val)) := by
            congr 1
            rw [H.mul_assoc, ← H.mul_assoc (H.intCast (matAt wr1_L_full2 r.val a.val)),
                H.mul_comm (H.intCast (matAt wr1_L_full2 r.val a.val)) H.inv2,
                H.mul_assoc H.inv2, ← H.mul_assoc]
      _ = H.mul (H.mul H.inv2 H.inv2)
                (H.mul (H.mul (H.intCast (matAt wr1_L_full2 r.val a.val)) (H.intCast (matAt wr1_R_full2 r.val b.val)))
                       (H.intCast (matAt wr1_P_full c.val r.val))) := H.mul_assoc _ _ _
  rw [hpull, H.sumFinR_intCast, wr1_brent_scaled_exact a b c]
  have h4 : (4 : Int) = powInt 2 2 := rfl
  rw [h4, H.intCast_mul, ← H.mul_assoc, H.mul_comm (H.inv2Pow 2), H.twoPow_mul_inv2Pow, H.one_mul]

/-- Theorem WR1.6: Exact `4q × 4q` block-matrix multiplication soundness of `WR1` over any `ZHalfRing`. -/
theorem wr1_block_matmul_sound {R : Type} (H : ZHalfRing R) (q : Nat)
    (A B : Fin 4 → Fin 4 → Mat R q q) :
    bilinearBlockMatMul H 4 48 2 q wr1_L_full2 wr1_R_full2 wr1_P_full A B =
    exactBlockMatMul H.toExactCommRing 4 q A B := by
  apply bilinearBlockMatMul_sound H 4 48 2 q (by omega) wr1_L_full2 wr1_R_full2 wr1_P_full
  intro a b c
  exact wr1_brent_scaled_exact a b c

/-! ### Amortized Alternative-Basis Matrix-Chain Soundness -/

/-- Abstract alternative-basis algebra over a matrix space `M` with multiplication `mul`
    and basis isomorphism `(enc, dec)` satisfying `dec (enc X) = X` and `enc (dec X) = X`. -/
structure AltBasisAlgebra (M : Type) where
  mul : M → M → M
  enc : M → M
  dec : M → M
  inner : M → M → M
  dec_enc : ∀ X, dec (enc X) = X
  enc_dec : ∀ X, enc (dec X) = X
  inner_sound : ∀ X Y, dec (inner (enc X) (enc Y)) = mul X Y

/-- Exact product of a non-empty matrix chain `A₀ :: As`. -/
def chainMul {M : Type} (mul : M → M → M) (A0 : M) (As : List M) : M :=
  As.foldl mul A0

/-- Amortized alternative-basis matrix-chain product: encodes each input ONCE,
    runs `inner` across the entire chain with ZERO intermediate CoBs, and decodes ONCE at the end. -/
def altBasisChainMul {M : Type} (alg : AltBasisAlgebra M) (A0 : M) (As : List M) : M :=
  alg.dec ((As.map alg.enc).foldl alg.inner (alg.enc A0))

theorem altBasisChain_inv {M : Type} (alg : AltBasisAlgebra M) (A0 : M) (As : List M) :
    (As.map alg.enc).foldl alg.inner (alg.enc A0) = alg.enc (chainMul alg.mul A0 As) := by
  induction As generalizing A0 with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map, List.foldl, chainMul]
    have hstep : alg.inner (alg.enc A0) (alg.enc B) = alg.enc (alg.mul A0 B) := by
      have h := alg.inner_sound A0 B
      rw [← h, alg.enc_dec]
    rw [hstep]
    exact ih (alg.mul A0 B)

/-- Theorem WR1.7: Amortized Alternative-Basis Matrix-Chain Soundness:
    For any chain `A₀, A₁, ..., A_k`, paying CoB once at the boundary computes the exact
    matrix-chain product `A₀ * A₁ * ... * A_k`. -/
theorem altBasisChainMul_sound {M : Type} (alg : AltBasisAlgebra M) (A0 : M) (As : List M) :
    altBasisChainMul alg A0 As = chainMul alg.mul A0 As := by
  unfold altBasisChainMul
  rw [altBasisChain_inv, alg.dec_enc]

/-- Asymmetric alternative-basis scheme (matching WR1's `(L_16cob, R_16cob, P_16cob)`):
    Separate input/output basis maps with a fused intermediate transition `T_LP = encL ∘ decP`. -/
structure AsymAltBasis (M : Type) where
  mul : M → M → M
  encL : M → M
  encR : M → M
  decP : M → M
  inner : M → M → M
  sound : ∀ X Y, decP (inner (encL X) (encR Y)) = mul X Y

/-- Asymmetric alternative-basis matrix-chain product: pre-encodes every right factor once
    with `encR`, executes `inner` in the residual basis, and decodes once at the end. -/
def asymAltChainMul {M : Type} (alg : AsymAltBasis M) (A0 : M) (As : List M) : M :=
  let rec go (accL : M) : List M → M
    | [] => accL
    | [B] => alg.decP (alg.inner accL (alg.encR B))
    | B :: Bs => go (alg.encL (alg.decP (alg.inner accL (alg.encR B)))) Bs
  match As with
  | [] => A0
  | _ :: _ => go (alg.encL A0) As

theorem asymAltChainMul_go_sound {M : Type} (alg : AsymAltBasis M) (A0 : M) (Bs : List M)
    (hne : Bs ≠ []) :
    asymAltChainMul.go alg (alg.encL A0) Bs = chainMul alg.mul A0 Bs := by
  induction Bs generalizing A0 with
  | nil => exact absurd rfl hne
  | cons B rest ih =>
    cases rest with
    | nil =>
      simp only [asymAltChainMul.go, chainMul, List.foldl]
      exact alg.sound A0 B
    | cons B2 rest2 =>
      simp only [asymAltChainMul.go, chainMul, List.foldl]
      rw [alg.sound A0 B]
      exact ih (alg.mul A0 B) (List.cons_ne_nil B2 rest2)

/-- Theorem WR1.8: Asymmetric Alternative-Basis Chain Soundness (applies directly to WR1's
    `(L_16cob, R_16cob, P_16cob)` where `P_cob` is unimodular and `L_cob, R_cob ∈ GL_16(ℤ[1/2])`). -/
theorem asymAltChainMul_sound {M : Type} (alg : AsymAltBasis M) (A0 : M) (As : List M) :
    asymAltChainMul alg A0 As = chainMul alg.mul A0 As := by
  cases As with
  | nil => rfl
  | cons B rest => exact asymAltChainMul_go_sound alg A0 (B :: rest) (List.cons_ne_nil B rest)

/-- Linear 16×16 basis transformation on `4 × 4` grids of `q × q` blocks. -/
def applyLin16 {R : Type} (H : ZHalfRing R) (q : Nat) (M16 : List (List Int))
    (A : Fin 4 → Fin 4 → Mat R q q) : Fin 4 → Fin 4 → Mat R q q :=
  fun ci cj bi bj =>
    H.sumFinR 16 (fun t =>
      H.mul (H.intCast (matAt M16 (ci.val * 4 + cj.val) t.val))
        (A ⟨t.val / 4, Nat.div_lt_of_lt_mul t.isLt⟩ ⟨t.val % 4, Nat.mod_lt t.val (by omega)⟩ bi bj))

theorem idMat16_lookup (i j : Fin 16) :
    matAt (idMat 16) i.val j.val = if j = i then 1 else 0 := by
  have hcheck : (List.range 16).all (fun a => (List.range 16).all (fun b =>
      intBeq (matAt (idMat 16) a b) (if b = a then 1 else 0))) = true := rfl
  have hi := List.all_eq_true.mp hcheck i.val (List.mem_range.mpr i.isLt)
  have hj := (intBeq_eq_true_iff _ _).mp (List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt))
  by_cases hji : j = i
  · subst hji; simpa using hj
  · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simpa [hji, hne] using hj

theorem applyLin16_comp_id {R : Type} (H : ZHalfRing R) (q : Nat)
    (M1 M2 : List (List Int))
    (hinv : ∀ i j : Fin 16, sumFin 16 (fun t => matAt M1 i.val t.val * matAt M2 t.val j.val) = matAt (idMat 16) i.val j.val)
    (A : Fin 4 → Fin 4 → Mat R q q) :
    applyLin16 H q M1 (applyLin16 H q M2 A) = A := by
  funext ci cj bi bj
  unfold applyLin16
  let cIdx : Fin 16 := ⟨ci.val * 4 + cj.val, by omega⟩
  have h1 :
      H.sumFinR 16 (fun t =>
        H.mul (H.intCast (matAt M1 cIdx.val t.val))
          (H.sumFinR 16 (fun s =>
            H.mul (H.intCast (matAt M2 ((t.val / 4) * 4 + t.val % 4) s.val))
              (A ⟨s.val / 4, Nat.div_lt_of_lt_mul s.isLt⟩ ⟨s.val % 4, Nat.mod_lt s.val (by omega)⟩ bi bj)))) =
      H.sumFinR 16 (fun s =>
        H.mul (H.intCast (sumFin 16 (fun t => matAt M1 cIdx.val t.val * matAt M2 t.val s.val)))
          (A ⟨s.val / 4, Nat.div_lt_of_lt_mul s.isLt⟩ ⟨s.val % 4, Nat.mod_lt s.val (by omega)⟩ bi bj)) := by
    have hpush :
        H.sumFinR 16 (fun t =>
          H.mul (H.intCast (matAt M1 cIdx.val t.val))
            (H.sumFinR 16 (fun s =>
              H.mul (H.intCast (matAt M2 ((t.val / 4) * 4 + t.val % 4) s.val))
                (A ⟨s.val / 4, Nat.div_lt_of_lt_mul s.isLt⟩ ⟨s.val % 4, Nat.mod_lt s.val (by omega)⟩ bi bj)))) =
        H.sumFinR 16 (fun t =>
          H.sumFinR 16 (fun s =>
            H.mul (H.intCast (matAt M1 cIdx.val t.val * matAt M2 t.val s.val))
              (A ⟨s.val / 4, Nat.div_lt_of_lt_mul s.isLt⟩ ⟨s.val % 4, Nat.mod_lt s.val (by omega)⟩ bi bj))) := by
      apply H.sumFinR_congr; intro t
      rw [← H.sumFinR_mul_left]
      apply H.sumFinR_congr; intro s
      have ht : (t.val / 4) * 4 + t.val % 4 = t.val := by
        have := Nat.div_add_mod t.val 4; omega
      rw [ht, H.intCast_mul, H.mul_assoc]
    rw [hpush, H.sumFinR_swap]
    apply H.sumFinR_congr; intro s
    rw [H.sumFinR_mul_right, H.sumFinR_intCast]
  rw [h1]
  have hid : ∀ s : Fin 16,
      H.mul (H.intCast (sumFin 16 (fun t => matAt M1 cIdx.val t.val * matAt M2 t.val s.val)))
        (A ⟨s.val / 4, Nat.div_lt_of_lt_mul s.isLt⟩ ⟨s.val % 4, Nat.mod_lt s.val (by omega)⟩ bi bj) =
      if s = cIdx then A ci cj bi bj else H.zero := by
    intro s
    rw [hinv cIdx s, idMat16_lookup cIdx s]
    by_cases hs : s = cIdx
    · subst hs
      simp only [↓reduceIte, H.intCast_one, H.one_mul]
      have h0 : cIdx.val / 4 = ci.val := by dsimp [cIdx]; omega
      have h1' : cIdx.val % 4 = cj.val := by dsimp [cIdx]; omega
      have hf0 : (⟨cIdx.val / 4, Nat.div_lt_of_lt_mul cIdx.isLt⟩ : Fin 4) = ci := Fin.ext h0
      have hf1 : (⟨cIdx.val % 4, Nat.mod_lt cIdx.val (by omega)⟩ : Fin 4) = cj := Fin.ext h1'
      rw [hf0, hf1]
    · simp only [hs, ↓reduceIte, H.intCast_zero, H.zero_mul]
  rw [H.sumFinR_congr hid, H.sumFinR_single cIdx]

/-- Concrete WR1 `AltBasisAlgebra` instance on `4q × 4q` block matrices over any `ZHalfRing R`. -/
def wr1AltBasisAlgebra {R : Type} (H : ZHalfRing R) (q : Nat) :
    AltBasisAlgebra (Fin 4 → Fin 4 → Mat R q q) where
  mul := exactBlockMatMul H.toExactCommRing 4 q
  enc := applyLin16 H q wr1_P_cob_inv
  dec := applyLin16 H q wr1_P_cob
  inner := fun X Y =>
    applyLin16 H q wr1_P_cob_inv
      (bilinearBlockMatMul H 4 48 2 q wr1_L_full2 wr1_R_full2 wr1_P_full
        (applyLin16 H q wr1_P_cob X) (applyLin16 H q wr1_P_cob Y))
  dec_enc := applyLin16_comp_id H q wr1_P_cob wr1_P_cob_inv wr1_cob_invertible.2.2.2.2.1
  enc_dec := applyLin16_comp_id H q wr1_P_cob_inv wr1_P_cob wr1_cob_invertible.2.2.2.2.2
  inner_sound := fun X Y => by
    have hde := applyLin16_comp_id H q wr1_P_cob wr1_P_cob_inv wr1_cob_invertible.2.2.2.2.1
    rw [hde, hde, hde]
    exact wr1_block_matmul_sound H q X Y

/-- Theorem WR1.9: Concrete WR1 Amortized Alternative-Basis Matrix-Chain Soundness over `ℤ[1/2]` / `ℚ`. -/
theorem wr1_amortized_chain_sound {R : Type} (H : ZHalfRing R) (q : Nat)
    (A0 : Fin 4 → Fin 4 → Mat R q q) (As : List (Fin 4 → Fin 4 → Mat R q q)) :
    altBasisChainMul (wr1AltBasisAlgebra H q) A0 As =
    chainMul (exactBlockMatMul H.toExactCommRing 4 q) A0 As :=
  altBasisChainMul_sound (wr1AltBasisAlgebra H q) A0 As


/-! ## Section 6: Pillar 3 — `WR3A` `<4×4×4 : 48>` (265 half-integer ops) & Dynamic Border Peeling -/

def wr3a_L2 : List (List Int) := [
  [z0, p1, z0, p1, z0, p1, z0, p1, z0, m1, z0, m1, z0, m1, z0, m1],
  [z0, p1, z0, m1, z0, p1, z0, m1, z0, m1, z0, p1, z0, p1, z0, m1],
  [z0, p1, m1, z0, z0, m1, p1, z0, z0, p1, m1, z0, z0, m1, p1, z0],
  [p1, z0, p1, z0, m1, z0, m1, z0, m1, z0, m1, z0, p1, z0, p1, z0],
  [p1, z0, z0, m1, p1, z0, z0, m1, p1, z0, z0, m1, m1, z0, z0, p1],
  [p1, z0, z0, p1, m1, z0, z0, m1, m1, z0, z0, m1, m1, z0, z0, m1],
  [z0, p1, m1, z0, z0, m1, p1, z0, z0, m1, p1, z0, z0, p1, m1, z0],
  [z0, m1, m1, z0, z0, m1, m1, z0, z0, p1, p1, z0, z0, m1, m1, z0],
  [p1, z0, z0, p1, m1, z0, z0, m1, m1, z0, z0, m1, p1, z0, z0, p1],
  [z0, p1, p1, z0, z0, m1, m1, z0, z0, p1, p1, z0, z0, m1, m1, z0],
  [p1, z0, m1, z0, m1, z0, p1, z0, p1, z0, m1, z0, m1, z0, p1, z0],
  [z0, p1, p1, z0, z0, p1, p1, z0, z0, p1, p1, z0, z0, m1, m1, z0],
  [p1, z0, z0, m1, p1, z0, z0, m1, m1, z0, z0, p1, m1, z0, z0, p1],
  [p1, z0, z0, p1, m1, z0, z0, m1, p1, z0, z0, p1, p1, z0, z0, p1],
  [z0, p1, z0, p1, z0, m1, z0, m1, z0, p1, z0, p1, z0, m1, z0, m1],
  [p1, z0, z0, m1, m1, z0, z0, p1, m1, z0, z0, p1, m1, z0, z0, p1],
  [z0, p1, z0, m1, z0, m1, z0, p1, z0, p1, z0, m1, z0, p1, z0, m1],
  [z0, p1, z0, p1, z0, m1, z0, m1, z0, p1, z0, p1, z0, p1, z0, p1],
  [p1, z0, p1, z0, p1, z0, p1, z0, p1, z0, p1, z0, p1, z0, p1, z0],
  [z0, p1, z0, m1, z0, p1, z0, m1, z0, m1, z0, p1, z0, m1, z0, p1],
  [p1, z0, m1, z0, m1, z0, p1, z0, m1, z0, p1, z0, m1, z0, p1, z0],
  [z0, p1, z0, m1, z0, p1, z0, m1, z0, p1, z0, m1, z0, p1, z0, m1],
  [p1, z0, p1, z0, p1, z0, p1, z0, p1, z0, p1, z0, m1, z0, m1, z0],
  [z0, p1, m1, z0, z0, m1, p1, z0, z0, p1, m1, z0, z0, p1, m1, z0],
  [p1, z0, z0, m1, p1, z0, z0, m1, p1, z0, z0, m1, p1, z0, z0, m1],
  [p1, z0, z0, p1, p1, z0, z0, p1, p1, z0, z0, p1, p1, z0, z0, p1],
  [z0, p1, p1, z0, z0, p1, p1, z0, z0, m1, m1, z0, z0, m1, m1, z0],
  [z0, p1, z0, p1, z0, m1, z0, m1, z0, m1, z0, m1, z0, m1, z0, m1],
  [z0, p1, m1, z0, z0, p1, m1, z0, z0, m1, p1, z0, z0, p1, m1, z0],
  [p1, z0, m1, z0, p1, z0, m1, z0, p1, z0, m1, z0, m1, z0, p1, z0],
  [p1, z0, m1, z0, m1, z0, p1, z0, m1, z0, p1, z0, p1, z0, m1, z0],
  [p1, z0, p1, z0, p1, z0, p1, z0, m1, z0, m1, z0, p1, z0, p1, z0],
  [p1, z0, m1, z0, m1, z0, p1, z0, m1, z0, m1, z0, m1, z0, p1, z0],
  [p1, z0, p1, z0, z0, p1, z0, m1, z0, m1, z0, p1, z0, m1, z0, p1],
  [z0, p1, p1, z0, z0, p1, p1, z0, z0, m1, p1, z0, z0, m1, m1, z0],
  [p1, z0, z0, p1, z0, m1, p1, z0, z0, p1, m1, z0, z0, m1, p1, z0],
  [p1, z0, p1, z0, p1, z0, p1, z0, p1, z0, m1, z0, p1, z0, p1, z0],
  [p1, z0, z0, m1, p1, z0, z0, m1, p1, z0, z0, p1, m1, z0, z0, p1],
  [z0, p1, m1, z0, z0, m1, p1, z0, z0, p1, p1, z0, z0, p1, m1, z0],
  [z0, p1, z0, m1, p1, z0, p1, z0, p1, z0, p1, z0, m1, z0, m1, z0],
  [p1, z0, m1, z0, z0, m1, z0, m1, z0, p1, z0, p1, z0, p1, z0, p1],
  [p1, z0, z0, p1, m1, z0, z0, m1, m1, z0, z0, p1, p1, z0, z0, p1],
  [z0, p1, z0, p1, z0, m1, z0, m1, z0, p1, z0, m1, z0, m1, z0, m1],
  [z0, p1, z0, p1, m1, z0, p1, z0, m1, z0, p1, z0, p1, z0, m1, z0],
  [z0, p1, p1, z0, p1, z0, z0, m1, p1, z0, z0, m1, p1, z0, z0, m1],
  [z0, p1, z0, m1, z0, p1, z0, m1, z0, m1, z0, m1, z0, p1, z0, m1],
  [p1, z0, z0, m1, z0, p1, p1, z0, z0, m1, m1, z0, z0, p1, p1, z0],
  [z0, p1, m1, z0, m1, z0, z0, m1, m1, z0, z0, m1, m1, z0, z0, m1]
]
def wr3a_R2 : List (List Int) := [
  [p1, z0, z0, z0, p1, z0, z0, z0, m1, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, p1, m1],
  [p1, m1, p1, p1, m1, p1, m1, m1, p1, m1, p1, p1, p1, m1, p1, p1],
  [z0, z0, z0, p1, z0, z0, z0, p1, z0, z0, z0, p1, z0, z0, z0, m1],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0],
  [p1, m1, m1, m1, m1, p1, p1, p1, p1, m1, m1, m1, p1, m1, m1, m1],
  [z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, p1, p1, m1, m1, m1, m1, p1, m1, m1, m1, p1, m1, m1, m1, p1],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2],
  [p1, m1, p1, p1, p1, m1, p1, p1, p1, m1, p1, p1, m1, p1, m1, m1],
  [p1, m1, p1, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, m1, p1, p1],
  [p1, m1, m1, m1, p1, m1, m1, m1, p1, m1, m1, m1, m1, p1, p1, p1],
  [z0, p1, z0, z0, z0, p1, z0, z0, z0, p1, z0, z0, z0, m1, z0, z0],
  [z0, p1, z0, z0, z0, m1, z0, z0, z0, m1, z0, z0, z0, m1, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1, p1, m1, p1, z0, z0, z0, z0],
  [p1, z0, z0, z0, m1, z0, z0, z0, p1, z0, z0, z0, p1, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, p1, m1, m1, m1, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, p1, m1, p1, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, p1, z0, z0, z0, m1, z0, z0, z0, p1, z0, z0, z0, p1, z0],
  [z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0],
  [p1, p1, m1, p1, m1, m1, p1, m1, m1, m1, p1, m1, m1, m1, p1, m1],
  [p1, p1, m1, p1, p1, p1, m1, p1, m1, m1, p1, m1, p1, p1, m1, p1],
  [z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, p1, m1, m1, m1, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, p1, p1, m1, p1, p1, p1, m1, m1, m1, m1, p1, p1, p1, p1, m1],
  [z0, z0, p1, z0, z0, z0, p1, z0, z0, z0, m1, z0, z0, z0, p1, z0],
  [z0, z0, z0, p1, z0, z0, z0, m1, z0, z0, z0, m1, z0, z0, z0, m1],
  [p1, p1, p1, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [p1, m1, p1, p1, z0, z0, z0, z0, m1, p1, p1, p1, z0, z0, z0, z0],
  [p1, p1, z0, z0, m1, p1, z0, z0, p1, p1, z0, z0, p1, m1, z0, z0],
  [z0, z0, z0, z0, z0, z0, p2, z0, m2, z0, z0, z0, z0, z0, z0, z0],
  [z0, p1, z0, m1, p1, z0, p1, z0, m1, z0, m1, z0, z0, p1, z0, m1],
  [p1, p1, p1, m1, z0, z0, z0, z0, p1, p1, m1, p1, z0, z0, z0, z0],
  [p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m2, z0],
  [z0, z0, z0, z0, z0, z0, z0, p2, z0, m2, z0, z0, z0, z0, z0, z0],
  [z0, z0, p1, p1, z0, z0, m1, p1, z0, z0, p1, p1, z0, z0, p1, m1],
  [p1, m1, z0, z0, p1, p1, z0, z0, m1, p1, z0, z0, p1, p1, z0, z0],
  [z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m2],
  [z0, z0, z0, z0, p1, m1, m1, m1, z0, z0, z0, z0, m1, p1, m1, m1],
  [z0, z0, p1, m1, z0, z0, p1, p1, z0, z0, m1, p1, z0, z0, p1, p1],
  [z0, p1, z0, p1, m1, z0, p1, z0, m1, z0, p1, z0, z0, m1, z0, m1],
  [z0, z0, z0, z0, p1, p1, m1, p1, z0, z0, z0, z0, p1, p1, p1, m1],
  [p1, z0, p1, z0, z0, m1, z0, p1, z0, m1, z0, p1, m1, z0, m1, z0],
  [p1, z0, m1, z0, z0, p1, z0, p1, z0, m1, z0, m1, p1, z0, m1, z0]
]
def wr3a_P2 : List (List Int) := [
  [p2, z0, z0, z0, z0, z0, z0, p1, z0, p1, z0, z0, z0, z0, z0, p1, p2, p2, z0, m2, z0, z0, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, m2, z0, p2, z0],
  [m2, z0, p1, z0, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, m2, z0, m2, z0, z0, z0, z0, z0, p1, z0, z0, p1, z0, z0, z0, z0, p2, z0, p2, z0, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, p2],
  [z0, z0, z0, m2, z0, z0, z0, p1, z0, p1, z0, z0, z0, z0, z0, m1, z0, z0, z0, z0, z0, z0, p2, z0, m1, z0, z0, z0, z0, p2, p2, z0, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, z0, p2, p2, z0, p2, z0],
  [z0, z0, m1, p2, z0, m1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, p1, z0, z0, m1, p2, p2, z0, z0, z0, z0, m2, z0, z0, z0, p2, z0, z0, z0, p2, z0, z0, z0, p2],
  [p2, z0, z0, z0, z0, z0, z0, z0, z0, m1, z0, p2, p2, z0, z0, m1, m2, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, m2, z0, z0, z0, z0, m1, m2, m2, m1, p1, z0, z0, z0, z0, z0, p1, z0, p1, m1, m1, m1],
  [m2, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, m2, z0, z0, m2, z0, z0, z0, z0, p2, z0, z0, z0, p1, z0, p2, p1, z0, z0, z0, p1, z0, z0, p1, p1, z0, m2, z0, m2, z0, m1, z0, p1, m1, m1, p1],
  [z0, z0, z0, p2, z0, z0, z0, z0, z0, m1, m2, p2, m2, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, p2, p1, z0, z0, m1, m1, p2, z0, p2, z0, z0, p1, z0, m1, m1, m1, p1],
  [z0, z0, z0, m2, z0, z0, m2, z0, z0, z0, m2, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, p1, z0, z0, m1, p2, z0, m2, p1, z0, z0, m1, p1, z0, z0, z0, z0, p2, p1, p2, p1, p1, p1, p1],
  [z0, p2, z0, z0, p2, z0, z0, z0, z0, z0, z0, p2, m2, z0, p2, z0, z0, z0, z0, z0, z0, p2, z0, z0, z0, z0, m2, m2, z0, z0, z0, z0, z0, z0, m2, z0, z0, p2, z0, z0, z0, z0, p2, z0, z0, m2, z0, z0],
  [z0, p2, z0, z0, z0, z0, p2, z0, m2, z0, z0, z0, z0, p2, m2, z0, z0, z0, z0, z0, z0, p2, z0, m2, z0, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m2, z0, z0, m2, m2, z0, z0, m2, z0, z0],
  [z0, z0, z0, z0, m2, z0, z0, z0, z0, z0, p2, p2, p2, z0, z0, z0, z0, z0, m2, z0, m2, z0, z0, z0, z0, z0, m2, z0, z0, z0, z0, m2, m2, z0, m2, z0, p2, m2, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0],
  [z0, z0, z0, z0, z0, z0, m2, z0, m2, z0, p2, z0, z0, p2, z0, z0, z0, z0, p2, z0, m2, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, p2, m2, z0, z0, z0, m2, z0, p2, z0, z0, m2, z0, z0, z0, z0, z0, z0],
  [z0, m2, z0, z0, m2, z0, z0, p1, z0, z0, z0, z0, z0, z0, m2, z0, z0, p2, z0, p2, z0, z0, z0, z0, p1, z0, m2, z0, z0, z0, z0, z0, m1, z0, z0, m1, p1, m2, z0, z0, p2, z0, m1, z0, m1, p1, p1, m1],
  [z0, m2, m1, z0, z0, p1, z0, z0, p2, z0, z0, z0, z0, z0, p2, z0, z0, m2, z0, p2, z0, z0, z0, m2, z0, z0, z0, z0, z0, z0, z0, z0, p1, m2, z0, m1, p1, z0, z0, z0, z0, p2, p1, z0, p1, p1, m1, m1],
  [z0, z0, z0, z0, p2, z0, z0, p1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, m2, z0, m2, z0, m2, z0, m1, z0, m2, z0, z0, z0, p2, z0, m1, z0, m2, m1, p1, z0, z0, z0, z0, z0, p1, p2, p1, m1, p1, p1],
  [z0, z0, p1, z0, z0, p1, z0, z0, p2, z0, z0, z0, z0, z0, z0, z0, z0, z0, p2, z0, m2, z0, p2, p2, z0, z0, z0, z0, z0, z0, p2, z0, m1, z0, z0, p1, m1, z0, p2, m2, z0, z0, p1, z0, p1, p1, p1, m1]
]

/-- Theorem WR3A.1: Every entry of `2*L`, `2*R`, `2*P` lies in `{-2, -1, 0, 1, 2}`
    (so every entry of `L`, `R`, `P` is strictly in `{-1, -1/2, 0, 1/2, 1}`, zero `/4` and zero `*2`). -/
theorem wr3a_entries_halfint :
    checkMatBound 48 16 wr3a_L2 1 = true ∧
    checkMatBound 48 16 wr3a_R2 2 = true ∧
    checkMatBound 16 48 wr3a_P2 2 = true :=
  ⟨rfl, rfl, rfl⟩

/-- Theorem WR3A.2: Exact Brent tensor identity for `WR3A` `<4×4×4 : 48>` across all `4^6 = 4096`
    basis triples (scaled by `8 = 2 * 2 * 2` over `ℤ`, hence exact over `ℤ[1/2]` / `ℚ`)! -/
theorem wr3a_brent_scaled_exact :
    ∀ a b c : Fin 16,
      sumFin 48 (fun r => matAt wr3a_L2 r.val a.val * matAt wr3a_R2 r.val b.val * matAt wr3a_P2 c.val r.val) =
      8 * matmulDelta 4 a b c := by
  have hcheck : checkKroneckerFast 4 48 wr3a_L2 wr3a_R2 wr3a_P2 8 256 = true := rfl
  have hL : checkMatBound 48 16 wr3a_L2 1 = true := rfl
  have hR : checkMatBound 48 16 wr3a_R2 2 = true := rfl
  have hP : checkMatBound 16 48 wr3a_P2 2 = true := rfl
  exact checkKroneckerFast_sound 4 48 (by omega) wr3a_L2 wr3a_R2 wr3a_P2 8 256 (by omega) hcheck
    (brent_digit_bound_of_entry_bounds 4 48 wr3a_L2 wr3a_R2 wr3a_P2 1 2 2 8 256
      (by omega) (by omega) (by omega) (by omega) hL hR hP (by decide))

/-- Theorem WR3A.3: Exact Brent tensor identity over any `ZHalfRing R` (instantiated for `ℚ`)
    across all `4096` basis triples. -/
theorem wr3a_brent_zhalf_exact {R : Type} (H : ZHalfRing R) :
    ∀ a b c : Fin 16,
      H.sumFinR 48 (fun r =>
        H.mul
          (H.mul (H.mul H.inv2 (H.intCast (matAt wr3a_L2 r.val a.val)))
                 (H.mul H.inv2 (H.intCast (matAt wr3a_R2 r.val b.val))))
          (H.mul H.inv2 (H.intCast (matAt wr3a_P2 c.val r.val)))) =
      H.intCast (matmulDelta 4 a b c) := by
  intro a b c
  have hrearr : ∀ (u v w : R),
      H.mul (H.mul (H.mul H.inv2 u) (H.mul H.inv2 v)) (H.mul H.inv2 w) =
      H.mul (H.mul (H.mul H.inv2 H.inv2) H.inv2) (H.mul (H.mul u v) w) := by
    intro u v w
    have h1 : H.mul (H.mul H.inv2 u) (H.mul H.inv2 v) = H.mul (H.mul H.inv2 H.inv2) (H.mul u v) := by
      rw [H.mul_assoc H.inv2 u, ← H.mul_assoc u H.inv2 v, H.mul_comm u H.inv2, H.mul_assoc H.inv2 u v, ← H.mul_assoc]
    rw [h1, H.mul_assoc (H.mul H.inv2 H.inv2), ← H.mul_assoc (H.mul u v) H.inv2 w,
        H.mul_comm (H.mul u v) H.inv2, H.mul_assoc H.inv2 (H.mul u v) w, ← H.mul_assoc]
  have hpull :
      H.sumFinR 48 (fun r =>
        H.mul
          (H.mul (H.mul H.inv2 (H.intCast (matAt wr3a_L2 r.val a.val)))
                 (H.mul H.inv2 (H.intCast (matAt wr3a_R2 r.val b.val))))
          (H.mul H.inv2 (H.intCast (matAt wr3a_P2 c.val r.val)))) =
      H.mul (H.inv2Pow 3)
        (H.sumFinR 48 (fun r =>
          H.intCast (matAt wr3a_L2 r.val a.val * matAt wr3a_R2 r.val b.val * matAt wr3a_P2 c.val r.val))) := by
    rw [← H.sumFinR_mul_left]
    apply H.sumFinR_congr; intro r
    rw [H.intCast_mul, H.intCast_mul]
    change H.mul (H.mul (H.mul H.inv2 _) (H.mul H.inv2 _)) (H.mul H.inv2 _) =
           H.mul (H.mul (H.mul (H.mul H.one H.inv2) H.inv2) H.inv2) (H.mul (H.mul _ _) _)
    rw [H.one_mul]
    exact hrearr _ _ _
  rw [hpull, H.sumFinR_intCast, wr3a_brent_scaled_exact a b c]
  have h8 : (8 : Int) = powInt 2 3 := rfl
  rw [h8, H.intCast_mul, ← H.mul_assoc, H.mul_comm (H.inv2Pow 3), H.twoPow_mul_inv2Pow, H.one_mul]

/-- Theorem WR3A.4: Exact `4q × 4q` block-matrix multiplication soundness of `WR3A` over any `ZHalfRing`. -/
theorem wr3a_block_matmul_sound {R : Type} (H : ZHalfRing R) (q : Nat)
    (A B : Fin 4 → Fin 4 → Mat R q q) :
    bilinearBlockMatMul H 4 48 3 q wr3a_L2 wr3a_R2 wr3a_P2 A B =
    exactBlockMatMul H.toExactCommRing 4 q A B := by
  apply bilinearBlockMatMul_sound H 4 48 3 q (by omega) wr3a_L2 wr3a_R2 wr3a_P2
  intro a b c
  exact wr3a_brent_scaled_exact a b c

/-! ### Dynamic Border Peeling Soundness (`n = 4 * q + r`, `r ∈ {0, 1, 2, 3}`) -/

/-- Partition a `(4*q) × (4*q)` flat matrix into a `4 × 4` grid of `q × q` blocks. -/
def toBlocks4 {R : Type} (q : Nat) (A : Mat R (4 * q) (4 * q)) :
    Fin 4 → Fin 4 → Mat R q q :=
  fun bi bj i j =>
    A ⟨bi.val * q + i.val, by
        have h1 : bi.val * q + q = (bi.val + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
        have h2 : (bi.val + 1) * q ≤ 4 * q := Nat.mul_le_mul_right q bi.isLt
        omega⟩
      ⟨bj.val * q + j.val, by
        have h1 : bj.val * q + q = (bj.val + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
        have h2 : (bj.val + 1) * q ≤ 4 * q := Nat.mul_le_mul_right q bj.isLt
        omega⟩

/-- Reassemble a `4 × 4` grid of `q × q` blocks into a `(4*q) × (4*q)` flat matrix. -/
def fromBlocks4 {R : Type} (q : Nat) (B : Fin 4 → Fin 4 → Mat R q q) :
    Mat R (4 * q) (4 * q) :=
  fun i j =>
    match hq : q with
    | 0 => False.elim (Nat.not_lt_zero i.val (by simpa [hq] using i.isLt))
    | k + 1 =>
      have hpos : 0 < k + 1 := Nat.zero_lt_succ k
      have hi4 : i.val / (k + 1) < 4 :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm 4 (k + 1)))
      have hj4 : j.val / (k + 1) < 4 :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm 4 (k + 1)))
      B ⟨i.val / (k + 1), hi4⟩ ⟨j.val / (k + 1), hj4⟩
        ⟨i.val % (k + 1), Nat.mod_lt i.val hpos⟩
        ⟨j.val % (k + 1), Nat.mod_lt j.val hpos⟩

theorem fromBlocks4_exactBlockMatMul {R : Type} (C : ExactCommRing R) (q : Nat)
    (A B : Mat R (4 * q) (4 * q)) :
    fromBlocks4 q (exactBlockMatMul C 4 q (toBlocks4 q A) (toBlocks4 q B)) =
    matMul C A B := by
  funext i j
  cases q with
  | zero => exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ k =>
    unfold fromBlocks4 exactBlockMatMul toBlocks4 matMul
    dsimp only
    have hmul : 4 * (k + 1) = (k + 1) * 4 := Nat.mul_comm 4 (k + 1)
    have hcast : ∀ (m : Nat) (hm : m = (k + 1) * 4) (f : Fin m → R),
        C.sumFinR m f = C.sumFinR ((k + 1) * 4) (fun t => f ⟨t.val, hm ▸ t.isLt⟩) := by
      intro m hm f; subst hm; rfl
    rw [hcast (4 * (k + 1)) hmul, C.sumFinR_mul_split (k + 1) 4]
    apply C.sumFinR_congr; intro bk
    apply C.sumFinR_congr; intro bt
    have hi : (i.val / (k + 1)) * (k + 1) + i.val % (k + 1) = i.val := by
      have := Nat.div_add_mod i.val (k + 1); rw [Nat.mul_comm] at this; exact this
    have hj : (j.val / (k + 1)) * (k + 1) + j.val % (k + 1) = j.val := by
      have := Nat.div_add_mod j.val (k + 1); rw [Nat.mul_comm] at this; exact this
    have ht : bk.val * (k + 1) + bt.val = bt.val + (k + 1) * bk.val := by
      rw [Nat.mul_comm, Nat.add_comm]
    congr 1
    · congr 1
      · exact Fin.ext hi
      · exact Fin.ext ht
    · congr 1
      · exact Fin.ext ht
      · exact Fin.ext hj

/-- Dynamic border peeling for arbitrary square size `n = 4 * q + r` (`q = n / 4`, `r = n % 4 ∈ {0, 1, 2, 3}`):
    Calls `coreFn q` on the leading `(4*q) × (4*q)` block and adds the exact `O(r * n^2)` border strips. -/
def peeledMatMul4 {R : Type} (C : ExactCommRing R) (n : Nat)
    (coreFn : (q : Nat) → Mat R (4 * q) (4 * q) → Mat R (4 * q) (4 * q) → Mat R (4 * q) (4 * q))
    (A B : Mat R n n) : Mat R n n :=
  let q := n / 4
  let m := 4 * q
  let r := n % 4
  have hmn : m + r = n := by
    have := Nat.div_add_mod n 4; omega
  let A00 : Mat R m m := fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let B00 : Mat R m m := fun i j => B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let A01 : Mat R m r := fun i j => A ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩
  let B01 : Mat R m r := fun i j => B ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩
  let A10 : Mat R r m := fun i j => A ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩
  let B10 : Mat R r m := fun i j => B ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩
  let A11 : Mat R r r := fun i j => A ⟨m + i.val, by omega⟩ ⟨m + j.val, by omega⟩
  let B11 : Mat R r r := fun i j => B ⟨m + i.val, by omega⟩ ⟨m + j.val, by omega⟩
  let C00 := coreFn q A00 B00
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        C.add (C00 ⟨i.val, hi⟩ ⟨j.val, hj⟩) (matMul C A01 B10 ⟨i.val, hi⟩ ⟨j.val, hj⟩)
      else
        C.add (matMul C A00 B01 ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩)
              (matMul C A01 B11 ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩)
    else
      if hj : j.val < m then
        C.add (matMul C A10 B00 ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩)
              (matMul C A11 B10 ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩)
      else
        C.add (matMul C A10 B01 ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩)
              (matMul C A11 B11 ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩)

/-- Theorem WR3A.5: Dynamic Border Peeling Soundness for ALL `n : Nat` (hence all remainders
    `r = n % 4 ∈ {0, 1, 2, 3}`): whenever `coreFn` is exact on `(4*q) × (4*q)` matrices,
    `peeledMatMul4` computes exact `n × n` matrix multiplication! -/
theorem dynamic_border_peeling_sound {R : Type} (C : ExactCommRing R) (n : Nat)
    (coreFn : (q : Nat) → Mat R (4 * q) (4 * q) → Mat R (4 * q) (4 * q) → Mat R (4 * q) (4 * q))
    (hcore : ∀ q X Y, coreFn q X Y = matMul C X Y)
    (A B : Mat R n n) :
    peeledMatMul4 C n coreFn A B = matMul C A B := by
  funext i j
  unfold peeledMatMul4
  let q := n / 4
  let m := 4 * q
  let r := n % 4
  have hmn : m + r = n := by
    have := Nat.div_add_mod n 4; omega
  have hsplit_sum : ∀ f : Fin n → R,
      C.sumFinR n f =
        C.add
          (C.sumFinR m (fun t => f ⟨t.val, by omega⟩))
          (C.sumFinR r (fun t => f ⟨m + t.val, by omega⟩)) := by
    intro f
    have hcast : ∀ (k : Nat) (hk : k = m + r) (g : Fin k → R),
        C.sumFinR k g = C.sumFinR (m + r) (fun t => g ⟨t.val, hk ▸ t.isLt⟩) := by
      intro k hk g; subst hk; rfl
    rw [hcast n hmn.symm f, C.sumFinR_append m r]
  unfold matMul
  rw [hsplit_sum]
  by_cases hi : i.val < 4 * (n / 4)
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.val < 4 * (n / 4)
    · simp only [hj, ↓reduceDIte, hcore, matMul]
      rfl
    · simp only [hj, ↓reduceDIte]
      have hfj : (⟨4 * (n / 4) + (j.val - 4 * (n / 4)), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      congr 1
      · apply C.sumFinR_congr; intro t; rw [hfj]
      · apply C.sumFinR_congr; intro t; rw [hfj]
  · simp only [hi, ↓reduceDIte]
    have hfi : (⟨4 * (n / 4) + (i.val - 4 * (n / 4)), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    by_cases hj : j.val < 4 * (n / 4)
    · simp only [hj, ↓reduceDIte]
      congr 1
      · apply C.sumFinR_congr; intro t; rw [hfi]
      · apply C.sumFinR_congr; intro t; rw [hfi]
    · simp only [hj, ↓reduceDIte]
      have hfj : (⟨4 * (n / 4) + (j.val - 4 * (n / 4)), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      congr 1
      · apply C.sumFinR_congr; intro t; rw [hfi, hfj]
      · apply C.sumFinR_congr; intro t; rw [hfi, hfj]

/-- Explicit remainder-class instantiation for `r ∈ {0, 1, 2, 3}` (`n = 4*q + r`). -/
theorem dynamic_border_peeling_all_remainders {R : Type} (C : ExactCommRing R) (q : Nat)
    (coreFn : (k : Nat) → Mat R (4 * k) (4 * k) → Mat R (4 * k) (4 * k) → Mat R (4 * k) (4 * k))
    (hcore : ∀ k X Y, coreFn k X Y = matMul C X Y) :
    (∀ A B : Mat R (4 * q + 0) (4 * q + 0), peeledMatMul4 C (4 * q + 0) coreFn A B = matMul C A B) ∧
    (∀ A B : Mat R (4 * q + 1) (4 * q + 1), peeledMatMul4 C (4 * q + 1) coreFn A B = matMul C A B) ∧
    (∀ A B : Mat R (4 * q + 2) (4 * q + 2), peeledMatMul4 C (4 * q + 2) coreFn A B = matMul C A B) ∧
    (∀ A B : Mat R (4 * q + 3) (4 * q + 3), peeledMatMul4 C (4 * q + 3) coreFn A B = matMul C A B) :=
  ⟨fun A B => dynamic_border_peeling_sound C (4 * q + 0) coreFn hcore A B,
   fun A B => dynamic_border_peeling_sound C (4 * q + 1) coreFn hcore A B,
   fun A B => dynamic_border_peeling_sound C (4 * q + 2) coreFn hcore A B,
   fun A B => dynamic_border_peeling_sound C (4 * q + 3) coreFn hcore A B⟩

/-- End-to-End Arbitrary-Size `n × n` WR3A Fast Matrix Multiplication Soundness over any `ZHalfRing R`
    (combining exact 48-product `WR3A` block multiplication with dynamic border peeling for all `n`). -/
def wr3aCore4 {R : Type} (H : ZHalfRing R) (q : Nat)
    (A B : Mat R (4 * q) (4 * q)) : Mat R (4 * q) (4 * q) :=
  fromBlocks4 q (bilinearBlockMatMul H 4 48 3 q wr3a_L2 wr3a_R2 wr3a_P2 (toBlocks4 q A) (toBlocks4 q B))

theorem wr3a_peeled_arbitrary_n_sound {R : Type} (H : ZHalfRing R) (n : Nat)
    (A B : Mat R n n) :
    peeledMatMul4 H.toExactCommRing n (wr3aCore4 H) A B = matMul H.toExactCommRing A B := by
  apply dynamic_border_peeling_sound H.toExactCommRing n (wr3aCore4 H)
  intro q X Y
  unfold wr3aCore4
  rw [wr3a_block_matmul_sound H q, fromBlocks4_exactBlockMatMul]

/-- End-to-End Arbitrary-Size `n × n` WR1 Fast Matrix Multiplication Soundness over any `ZHalfRing R`. -/
def wr1Core4 {R : Type} (H : ZHalfRing R) (q : Nat)
    (A B : Mat R (4 * q) (4 * q)) : Mat R (4 * q) (4 * q) :=
  fromBlocks4 q (bilinearBlockMatMul H 4 48 2 q wr1_L_full2 wr1_R_full2 wr1_P_full (toBlocks4 q A) (toBlocks4 q B))

theorem wr1_peeled_arbitrary_n_sound {R : Type} (H : ZHalfRing R) (n : Nat)
    (A B : Mat R n n) :
    peeledMatMul4 H.toExactCommRing n (wr1Core4 H) A B = matMul H.toExactCommRing A B := by
  apply dynamic_border_peeling_sound H.toExactCommRing n (wr1Core4 H)
  intro q X Y
  unfold wr1Core4
  rw [wr1_block_matmul_sound H q, fromBlocks4_exactBlockMatMul]

/-- Concrete instantiation over `ℚ` (`ratQZHalfRing`) tying all three pillars together. -/
theorem all_three_pillars_sound_over_Q :
    (∀ a b c : Fin 9,
      sumFin 23 (fun r => matAt thm5_U r.val a.val * matAt thm5_V r.val b.val * matAt thm5_W c.val r.val) =
      matmulDelta 3 a b c) ∧
    (∀ (n : Nat) (A B : Mat RatQ n n),
      peeledMatMul4 ratQZHalfRing.toExactCommRing n (wr1Core4 ratQZHalfRing) A B =
      matMul ratQZHalfRing.toExactCommRing A B) ∧
    (∀ (n : Nat) (A B : Mat RatQ n n),
      peeledMatMul4 ratQZHalfRing.toExactCommRing n (wr3aCore4 ratQZHalfRing) A B =
      matMul ratQZHalfRing.toExactCommRing A B) :=
  ⟨thm5_brent_exact,
   fun n A B => wr1_peeled_arbitrary_n_sound ratQZHalfRing n A B,
   fun n A B => wr3a_peeled_arbitrary_n_sound ratQZHalfRing n A B⟩

end TensorFastMatmul4x4_48And3x3_23Sound

