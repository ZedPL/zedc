/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  TACO-Style CSR / CSC / COO Sparse Matrix-Matrix Multiplication (SpMM)
  vs. Dense Tensor Contraction over Arbitrary Semirings
  Repository: ZedPL/zedc
  Module: verify/lean/SparseTacoCsrCscSpmmAlgebraSound.lean
  Standalone mechanized semantics and complete zero-trust proofs:
    Part 1 — Semiring Structure & Finite Summation Algebra
    Part 2 — Dense 2D Tensor Contraction & Associativity
    Part 3 — Executable COO / CSR / CSC Sparse Representations & SpMM Kernels
    Part 4 — Algebraic Equivalence, Zero-Suppression, & Layout-Independence
    Part 5 — Fail-Closed Negative Controls & Executable Differential Witnesses
    Part 6 — Zero-Trust Axiom Guards (`#guard_msgs in #print axioms`)
-/
namespace ZedVerify.SparseTacoCsrCscSpmmAlgebraSound

-- Part 1: Semiring Structure & Finite Summation Algebra
structure Semiring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

def natSemiring : Semiring Nat where
  zero := 0; one := 1; add := Nat.add; mul := Nat.mul
  add_comm := Nat.add_comm; add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add; add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc; one_mul := Nat.one_mul; mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul; mul_zero := Nat.mul_zero
  left_distrib := Nat.left_distrib; right_distrib := Nat.right_distrib

def boolSemiring : Semiring Bool where
  zero := false; one := true; add := or; mul := and
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- Finite summation over `[0, n)` in a semiring `S`. -/
def sumRange {R : Type} (S : Semiring R) : Nat → (Nat → R) → R
  | 0, _ => S.zero
  | n + 1, f => S.add (sumRange S n f) (f n)
/-- Finite summation over a list of semiring elements. -/
def sumList {R : Type} (S : Semiring R) : List R → R
  | [] => S.zero
  | x :: xs => S.add x (sumList S xs)
theorem sumRange_congr {R : Type} (S : Semiring R) (n : Nat) (f g : Nat → R)
    (h : ∀ k, k < n → f k = g k) : sumRange S n f = sumRange S n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)]

theorem sumRange_zero {R : Type} (S : Semiring R) (n : Nat) :
    sumRange S n (fun _ => S.zero) = S.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih, S.add_zero]
theorem sumRange_add {R : Type} (S : Semiring R) (n : Nat) (f g : Nat → R) :
    sumRange S n (fun k => S.add (f k) (g k)) = S.add (sumRange S n f) (sumRange S n g) := by
  induction n with
  | zero => simp only [sumRange, S.zero_add]
  | succ k ih =>
    simp only [sumRange, ih]
    rw [S.add_assoc, ← S.add_assoc (sumRange S k g), S.add_comm (sumRange S k g) (f k),
        S.add_assoc (f k), ← S.add_assoc]

theorem sumRange_mul_left {R : Type} (S : Semiring R) (n : Nat) (a : R) (f : Nat → R) :
    S.mul a (sumRange S n f) = sumRange S n (fun k => S.mul a (f k)) := by
  induction n with
  | zero => simp only [sumRange, S.mul_zero]
  | succ k ih => simp only [sumRange, S.left_distrib, ih]
theorem sumRange_mul_right {R : Type} (S : Semiring R) (n : Nat) (f : Nat → R) (b : R) :
    S.mul (sumRange S n f) b = sumRange S n (fun k => S.mul (f k) b) := by
  induction n with
  | zero => simp only [sumRange, S.zero_mul]
  | succ k ih => simp only [sumRange, S.right_distrib, ih]
theorem sumRange_swap {R : Type} (S : Semiring R) (m n : Nat) (f : Nat → Nat → R) :
    sumRange S m (fun i => sumRange S n (fun j => f i j)) =
      sumRange S n (fun j => sumRange S m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumRange, sumRange_zero]
  | succ k ih => simp only [sumRange, ih, sumRange_add]
theorem sumRange_delta {R : Type} (S : Semiring R) (n idx : Nat) (v : R) (h : idx < n) :
    sumRange S n (fun k => if idx == k then v else S.zero) = v := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero idx)
  | succ m ih =>
    simp only [sumRange]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt =>
      have hne : (idx == m) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
      simp only [ih hlt, hne, Bool.false_eq_true, ↓reduceIte, S.add_zero]
    | inr heq =>
      subst heq
      have hz : sumRange S idx (fun k => if idx == k then v else S.zero) = S.zero := by
        rw [sumRange_congr S idx _ (fun _ => S.zero) (fun k hk => by
          have hne : (idx == k) = false := beq_false_of_ne (Nat.ne_of_gt hk)
          simp only [hne, Bool.false_eq_true, ↓reduceIte])]
        exact sumRange_zero S idx
      simp only [hz, beq_self_eq_true, ↓reduceIte, S.zero_add]

theorem sumList_append {R : Type} (S : Semiring R) (xs ys : List R) :
    sumList S (xs ++ ys) = S.add (sumList S xs) (sumList S ys) := by
  induction xs with
  | nil => simp only [List.nil_append, sumList, S.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumList, ih, S.add_assoc]
theorem sumList_mul_right {R : Type} (S : Semiring R) (xs : List R) (b : R) :
    S.mul (sumList S xs) b = sumList S (xs.map (fun x => S.mul x b)) := by
  induction xs with
  | nil => simp only [List.map_nil, sumList, S.zero_mul]
  | cons x xs ih => simp only [List.map_cons, sumList, S.right_distrib, ih]
theorem sumRange_sumList_swap {R α : Type} (S : Semiring R) (n : Nat) (xs : List α)
    (f : α → Nat → R) :
    sumRange S n (fun k => sumList S (xs.map (fun x => f x k))) =
      sumList S (xs.map (fun x => sumRange S n (fun k => f x k))) := by
  induction xs with
  | nil => simp only [List.map_nil, sumList, sumRange_zero]
  | cons x xs ih => simp only [List.map_cons, sumList, sumRange_add, ih]
theorem sumList_filter_zero {R α : Type} (S : Semiring R) (xs : List α)
    (valOf : α → R) (isZero : R → Bool)
    (hZero : ∀ r, isZero r = true → r = S.zero) (f : α → R)
    (hZeroMap : ∀ x, valOf x = S.zero → f x = S.zero) :
    sumList S ((xs.filter (fun x => !isZero (valOf x))).map f) = sumList S (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases h : isZero (valOf x) with
    | false => simp only [Bool.not_false, ↓reduceIte, List.map_cons, sumList, ih]
    | true =>
      have hf : f x = S.zero := hZeroMap x (hZero (valOf x) h)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, sumList,
                 hf, S.zero_add, ih]

-- Part 2: Dense Tensor Contraction (2D Matrix Multiplication)
abbrev DenseMat (R : Type) := Nat → Nat → R

/-- Dense 2D tensor contraction `C[i, j] = ∑_{k=0}^{K-1} A[i, k] * B[k, j]`. -/
def denseContraction {R : Type} (S : Semiring R) (K : Nat) (A B : DenseMat R) : DenseMat R :=
  fun i j => sumRange S K (fun k => S.mul (A i k) (B k j))
theorem denseContraction_assoc {R : Type} (S : Semiring R) (K L : Nat)
    (A B C : DenseMat R) (i j : Nat) :
    denseContraction S L (denseContraction S K A B) C i j =
      denseContraction S K A (denseContraction S L B C) i j := by
  simp only [denseContraction]
  calc
    sumRange S L (fun l => S.mul (sumRange S K (fun k => S.mul (A i k) (B k l))) (C l j))
      = sumRange S L (fun l => sumRange S K (fun k => S.mul (S.mul (A i k) (B k l)) (C l j))) := by
          apply sumRange_congr; intro l _; exact sumRange_mul_right S K _ (C l j)
    _ = sumRange S K (fun k => sumRange S L (fun l => S.mul (S.mul (A i k) (B k l)) (C l j))) :=
          sumRange_swap S L K _
    _ = sumRange S K (fun k => sumRange S L (fun l => S.mul (A i k) (S.mul (B k l) (C l j)))) := by
          apply sumRange_congr; intro k _; apply sumRange_congr; intro l _
          exact S.mul_assoc (A i k) (B k l) (C l j)
    _ = sumRange S K (fun k => S.mul (A i k) (sumRange S L (fun l => S.mul (B k l) (C l j)))) := by
          apply sumRange_congr; intro k _; exact (sumRange_mul_left S L (A i k) _).symm

-- Part 3: TACO Sparse Formats (COO, CSR, CSC) & Executable SpMM Kernels
structure CooEntry (R : Type) where
  row : Nat
  col : Nat
  val : R

structure CooMat (R : Type) where
  rows : Nat
  cols : Nat
  entries : List (CooEntry R)

def CooWellFormed {R : Type} (A : CooMat R) : Prop := ∀ e ∈ A.entries, e.col < A.cols
def cooToDense {R : Type} (S : Semiring R) (A : CooMat R) : DenseMat R :=
  fun i k => sumList S (A.entries.map fun e => if e.row == i && e.col == k then e.val else S.zero)
def cooSpmm {R : Type} (S : Semiring R) (A : CooMat R) (B : DenseMat R) : DenseMat R :=
  fun i j => sumList S (A.entries.map fun e => if e.row == i then S.mul e.val (B e.col j) else S.zero)
def cooSuppressZero {R : Type} (isZero : R → Bool) (A : CooMat R) : CooMat R :=
  { rows := A.rows, cols := A.cols, entries := A.entries.filter (fun e => !isZero e.val) }

def sliceSpan {α : Type} (xs : List α) (lo hi : Nat) : List α := (xs.drop lo).take (hi - lo)
structure CsrMat (R : Type) where
  rows : Nat
  cols : Nat
  rowPtr : List Nat
  colIdx : List Nat
  values : List R

def csrRowEntries {R : Type} (A : CsrMat R) (i : Nat) : List (Nat × R) :=
  let lo := A.rowPtr.getD i 0
  let hi := A.rowPtr.getD (i + 1) 0
  (sliceSpan A.colIdx lo hi).zip (sliceSpan A.values lo hi)

def CsrWellFormed {R : Type} (A : CsrMat R) : Prop := ∀ i, ∀ p ∈ csrRowEntries A i, p.1 < A.cols
def csrToDense {R : Type} (S : Semiring R) (A : CsrMat R) : DenseMat R :=
  fun i k => sumList S ((csrRowEntries A i).map fun p => if p.1 == k then p.2 else S.zero)
/-- TACO row-driven CSR-Dense SpMM kernel. -/
def csrSpmm {R : Type} (S : Semiring R) (A : CsrMat R) (B : DenseMat R) : DenseMat R :=
  fun i j => sumList S ((csrRowEntries A i).map fun p => S.mul p.2 (B p.1 j))
structure CscMat (R : Type) where
  rows : Nat
  cols : Nat
  colPtr : List Nat
  rowIdx : List Nat
  values : List R

def cscColEntries {R : Type} (A : CscMat R) (k : Nat) : List (Nat × R) :=
  let lo := A.colPtr.getD k 0
  let hi := A.colPtr.getD (k + 1) 0
  (sliceSpan A.rowIdx lo hi).zip (sliceSpan A.values lo hi)

def cscToDense {R : Type} (S : Semiring R) (A : CscMat R) : DenseMat R :=
  fun i k =>
    if k < A.cols then sumList S ((cscColEntries A k).map fun p => if p.1 == i then p.2 else S.zero)
    else S.zero

/-- TACO column-driven (outer-product) CSC-Dense SpMM kernel. -/
def cscSpmm {R : Type} (S : Semiring R) (A : CscMat R) (B : DenseMat R) : DenseMat R :=
  fun i j =>
    sumRange S A.cols (fun k =>
      sumList S ((cscColEntries A k).map fun p => if p.1 == i then S.mul p.2 (B k j) else S.zero))

-- Part 4: Algebraic Equivalence, Zero-Suppression, & Layout-Independence
private theorem list_map_congr_mem {α β : Type} (xs : List α) (f g : α → β)
    (h : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem cooSpmm_eq_denseContraction {R : Type} (S : Semiring R)
    (A : CooMat R) (hWF : CooWellFormed A) (B : DenseMat R) (i j : Nat) :
    cooSpmm S A B i j = denseContraction S A.cols (cooToDense S A) B i j := by
  simp only [denseContraction, cooToDense, cooSpmm]
  have hDist :
      sumRange S A.cols (fun k =>
        S.mul (sumList S (A.entries.map fun e => if e.row == i && e.col == k then e.val else S.zero)) (B k j)) =
      sumRange S A.cols (fun k =>
        sumList S (A.entries.map fun e => if e.row == i && e.col == k then S.mul e.val (B k j) else S.zero)) := by
    apply sumRange_congr; intro k _
    rw [sumList_mul_right, List.map_map]; congr 1; apply list_map_congr_mem; intro e _
    simp only [Function.comp]
    cases h : (e.row == i && e.col == k) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, S.zero_mul]
    | true => simp only [↓reduceIte]
  rw [hDist, sumRange_sumList_swap]; congr 1; apply list_map_congr_mem; intro e he
  cases hr : (e.row == i) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (sumRange_zero S A.cols).symm
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    have hEq :
        sumRange S A.cols (fun k => if e.col == k then S.mul e.val (B k j) else S.zero) =
        sumRange S A.cols (fun k => if e.col == k then S.mul e.val (B e.col j) else S.zero) := by
      apply sumRange_congr; intro k _
      cases hc : (e.col == k) with
      | false => rfl
      | true => rw [eq_of_beq hc]
    rw [hEq, sumRange_delta S A.cols e.col (S.mul e.val (B e.col j)) (hWF e he)]

theorem csrSpmm_eq_denseContraction {R : Type} (S : Semiring R)
    (A : CsrMat R) (hWF : CsrWellFormed A) (B : DenseMat R) (i j : Nat) :
    csrSpmm S A B i j = denseContraction S A.cols (csrToDense S A) B i j := by
  simp only [denseContraction, csrToDense, csrSpmm]
  have hDist :
      sumRange S A.cols (fun k =>
        S.mul (sumList S ((csrRowEntries A i).map fun p => if p.1 == k then p.2 else S.zero)) (B k j)) =
      sumRange S A.cols (fun k =>
        sumList S ((csrRowEntries A i).map fun p => if p.1 == k then S.mul p.2 (B k j) else S.zero)) := by
    apply sumRange_congr; intro k _
    rw [sumList_mul_right, List.map_map]; congr 1; apply list_map_congr_mem; intro p _
    simp only [Function.comp]
    cases h : (p.1 == k) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, S.zero_mul]
    | true => simp only [↓reduceIte]
  rw [hDist, sumRange_sumList_swap]; congr 1; apply list_map_congr_mem; intro p hp
  have hEq :
      sumRange S A.cols (fun k => if p.1 == k then S.mul p.2 (B k j) else S.zero) =
      sumRange S A.cols (fun k => if p.1 == k then S.mul p.2 (B p.1 j) else S.zero) := by
    apply sumRange_congr; intro k _
    cases hc : (p.1 == k) with
    | false => rfl
    | true => rw [eq_of_beq hc]
  rw [hEq, sumRange_delta S A.cols p.1 (S.mul p.2 (B p.1 j)) (hWF i p hp)]

theorem cscSpmm_eq_denseContraction {R : Type} (S : Semiring R)
    (A : CscMat R) (B : DenseMat R) (i j : Nat) :
    cscSpmm S A B i j = denseContraction S A.cols (cscToDense S A) B i j := by
  simp only [denseContraction, cscToDense, cscSpmm]
  apply sumRange_congr; intro k hk
  simp only [hk, ↓reduceIte, sumList_mul_right, List.map_map]
  congr 1; apply list_map_congr_mem; intro p _
  simp only [Function.comp]
  cases h : (p.1 == i) with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, S.zero_mul]
  | true => simp only [↓reduceIte]
theorem cooSuppressZero_wellFormed {R : Type} (isZero : R → Bool)
    (A : CooMat R) (hWF : CooWellFormed A) : CooWellFormed (cooSuppressZero isZero A) := by
  intro e he; exact hWF e (List.mem_filter.mp he).1
theorem cooSuppressZero_preserves_dense {R : Type} (S : Semiring R)
    (isZero : R → Bool) (hZero : ∀ r, isZero r = true → r = S.zero)
    (A : CooMat R) (i k : Nat) :
    cooToDense S (cooSuppressZero isZero A) i k = cooToDense S A i k := by
  simp only [cooToDense, cooSuppressZero]
  exact sumList_filter_zero S A.entries (fun e => e.val) isZero hZero
    (fun e => if e.row == i && e.col == k then e.val else S.zero)
    (fun e hv => by cases (e.row == i && e.col == k) <;> simp only [Bool.false_eq_true, ↓reduceIte, hv])

theorem cooSuppressZero_preserves_spmm {R : Type} (S : Semiring R)
    (isZero : R → Bool) (hZero : ∀ r, isZero r = true → r = S.zero)
    (A : CooMat R) (B : DenseMat R) (i j : Nat) :
    cooSpmm S (cooSuppressZero isZero A) B i j = cooSpmm S A B i j := by
  simp only [cooSpmm, cooSuppressZero]
  exact sumList_filter_zero S A.entries (fun e => e.val) isZero hZero
    (fun e => if e.row == i then S.mul e.val (B e.col j) else S.zero)
    (fun e hv => by cases (e.row == i) <;> simp only [Bool.false_eq_true, ↓reduceIte, hv, S.zero_mul])

theorem cooSpmm_partition_comm {R : Type} (S : Semiring R)
    (rows cols : Nat) (xs ys : List (CooEntry R)) (B : DenseMat R) (i j : Nat) :
    cooSpmm S { rows, cols, entries := xs ++ ys } B i j =
      cooSpmm S { rows, cols, entries := ys ++ xs } B i j := by
  simp only [cooSpmm, List.map_append, sumList_append, S.add_comm]

theorem taco_spmm_layout_independence {R : Type} (S : Semiring R)
    (A_coo : CooMat R) (A_csr : CsrMat R) (A_csc : CscMat R)
    (hCols1 : A_coo.cols = A_csr.cols) (hCols2 : A_csr.cols = A_csc.cols)
    (hWF_coo : CooWellFormed A_coo) (hWF_csr : CsrWellFormed A_csr)
    (hEq1 : ∀ i k, k < A_coo.cols → cooToDense S A_coo i k = csrToDense S A_csr i k)
    (hEq2 : ∀ i k, k < A_csr.cols → csrToDense S A_csr i k = cscToDense S A_csc i k)
    (B : DenseMat R) (i j : Nat) :
    cooSpmm S A_coo B i j = csrSpmm S A_csr B i j ∧
    csrSpmm S A_csr B i j = cscSpmm S A_csc B i j ∧
    cscSpmm S A_csc B i j = denseContraction S A_coo.cols (cooToDense S A_coo) B i j := by
  have h1 := cooSpmm_eq_denseContraction S A_coo hWF_coo B i j
  have h2 := csrSpmm_eq_denseContraction S A_csr hWF_csr B i j
  have h3 := cscSpmm_eq_denseContraction S A_csc B i j
  have hD1 : denseContraction S A_coo.cols (cooToDense S A_coo) B i j =
             denseContraction S A_csr.cols (csrToDense S A_csr) B i j := by
    rw [← hCols1]; simp only [denseContraction]; apply sumRange_congr; intro k hk; rw [hEq1 i k hk]
  have hD2 : denseContraction S A_csr.cols (csrToDense S A_csr) B i j =
             denseContraction S A_csc.cols (cscToDense S A_csc) B i j := by
    rw [← hCols2]; simp only [denseContraction]; apply sumRange_congr; intro k hk; rw [hEq2 i k hk]
  exact ⟨by rw [h1, h2, hD1], by rw [h2, h3, hD2], by rw [h3, ← hD2, ← hD1]⟩

-- Part 5: Fail-Closed Negative Controls & Executable Differential Witnesses
theorem neg_oob_coo_col_breaks_spmm_equivalence :
    let A : CooMat Nat := { rows := 1, cols := 1, entries := [{ row := 0, col := 1, val := 7 }] }
    let B : DenseMat Nat := fun _ _ => 3
    cooSpmm natSemiring A B 0 0 ≠ denseContraction natSemiring A.cols (cooToDense natSemiring A) B 0 0 := by decide

theorem neg_oob_csr_col_breaks_spmm_equivalence :
    let A : CsrMat Nat := { rows := 1, cols := 1, rowPtr := [0, 1], colIdx := [2], values := [5] }
    let B : DenseMat Nat := fun _ _ => 4
    csrSpmm natSemiring A B 0 0 ≠ denseContraction natSemiring A.cols (csrToDense natSemiring A) B 0 0 := by decide

theorem neg_faulty_zero_suppression_corrupts_spmm :
    let A : CooMat Nat := { rows := 1, cols := 2, entries := [{ row := 0, col := 0, val := 1 }] }
    let B : DenseMat Nat := fun _ _ => 9
    let faultyIsZero : Nat → Bool := fun x => x == 0 || x == 1
    cooSpmm natSemiring (cooSuppressZero faultyIsZero A) B 0 0 ≠ cooSpmm natSemiring A B 0 0 := by decide

private def sampleCooNat : CooMat Nat :=
  { rows := 2, cols := 3
    entries := [{ row := 1, col := 2, val := 4 }, { row := 0, col := 1, val := 0 },
                { row := 0, col := 0, val := 2 }, { row := 0, col := 2, val := 3 },
                { row := 1, col := 0, val := 5 }] }
private def sampleCsrNat : CsrMat Nat :=
  { rows := 2, cols := 3, rowPtr := [0, 2, 4], colIdx := [0, 2, 0, 2], values := [2, 3, 5, 4] }
private def sampleCscNat : CscMat Nat :=
  { rows := 2, cols := 3, colPtr := [0, 2, 2, 4], rowIdx := [0, 1, 0, 1], values := [2, 5, 3, 4] }
private def sampleDenseB : DenseMat Nat :=
  fun k j => match k, j with
    | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 4 | 2, 0 => 5 | 2, 1 => 6 | _, _ => 0

theorem exec_witness_nat_all_layouts_match :
    (cooSpmm natSemiring sampleCooNat sampleDenseB 0 0, cooSpmm natSemiring sampleCooNat sampleDenseB 0 1,
     cooSpmm natSemiring sampleCooNat sampleDenseB 1 0, cooSpmm natSemiring sampleCooNat sampleDenseB 1 1) = (17, 22, 25, 34) ∧
    (csrSpmm natSemiring sampleCsrNat sampleDenseB 0 0, csrSpmm natSemiring sampleCsrNat sampleDenseB 0 1,
     csrSpmm natSemiring sampleCsrNat sampleDenseB 1 0, csrSpmm natSemiring sampleCsrNat sampleDenseB 1 1) = (17, 22, 25, 34) ∧
    (cscSpmm natSemiring sampleCscNat sampleDenseB 0 0, cscSpmm natSemiring sampleCscNat sampleDenseB 0 1,
     cscSpmm natSemiring sampleCscNat sampleDenseB 1 0, cscSpmm natSemiring sampleCscNat sampleDenseB 1 1) = (17, 22, 25, 34) := by decide

theorem exec_witness_bool_semiring_spmm :
    let A : CsrMat Bool := { rows := 2, cols := 2, rowPtr := [0, 1, 2], colIdx := [1, 0], values := [true, true] }
    let B : DenseMat Bool := fun k j => k == 1 && j == 0
    csrSpmm boolSemiring A B 0 0 = true ∧ csrSpmm boolSemiring A B 1 0 = false := by decide

-- Part 6: Zero-Trust Axiom Guards
/-- info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.denseContraction_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.denseContraction_assoc
/--
info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSpmm_eq_denseContraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSpmm_eq_denseContraction
/--
info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.csrSpmm_eq_denseContraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.csrSpmm_eq_denseContraction
/-- info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cscSpmm_eq_denseContraction' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cscSpmm_eq_denseContraction
/-- info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSuppressZero_wellFormed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSuppressZero_wellFormed
/-- info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSuppressZero_preserves_dense' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSuppressZero_preserves_dense
/-- info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSuppressZero_preserves_spmm' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSuppressZero_preserves_spmm
/-- info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSpmm_partition_comm' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.cooSpmm_partition_comm
/--
info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.taco_spmm_layout_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.taco_spmm_layout_independence
/-- info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.neg_oob_coo_col_breaks_spmm_equivalence' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.neg_oob_coo_col_breaks_spmm_equivalence
/-- info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.neg_oob_csr_col_breaks_spmm_equivalence' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.neg_oob_csr_col_breaks_spmm_equivalence
/-- info: 'ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.neg_faulty_zero_suppression_corrupts_spmm' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SparseTacoCsrCscSpmmAlgebraSound.neg_faulty_zero_suppression_corrupts_spmm

end ZedVerify.SparseTacoCsrCscSpmmAlgebraSound
