/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  TACO-Style CSR/COO Sparse Matrix Representation, SpMV & Transpose Involution
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SparseCsrSpMvSound.lean

  Complete zero-trust, zero-import formal proofs covering TACO-style CSR/COO
  sparse matrix algebra over any commutative semiring plus explicit fail-closed
  negative-control counterexample theorems:

    Part 1 — Commutative Semiring & Finite Range/List Summation Algebra
      - `CommSemiring` typeclass + canonical `Nat` and `Int` instances
      - `sumRange`, `sumList`, `lookupRow`, `sumRowAt`
      - Core lemmas:
          * `sumRange_zero_all`, `sumRange_congr`, `sumRange_add`, `sumRange_single`
          * `sumRange_swap` (double sum interchange for SpMV adjointness)
          * `sumRange_sumRowAt_mul_eq_sumList`
          * `lookupRow_eq_sumRowAt_of_pairwise`

    Part 2 — Well-Formed TACO CSR `(rowPtr, colIdx, vals)`, Dense Interpretation & SpMV
      - `CsrMatrix`, `CsrWellFormed`, `csrToDense`, `denseMatVec`
      - `csrRowDotLoop`, `csrSpmvRow`, `csrSpmv`
      - Positive theorems:
          * `csrRowDotLoop_eq_sumList`
          * `csrSpmvRow_eq_denseMatVec`
          * `csrSpmv_eq_denseMatVec_list`
          * `csrSpmvRow_add_vec`
          * `csrSpmvRow_zero_vec`
          * `csr_eq_of_rowEntries_eq`

    Part 3 — COO Representation & Lossless COO -> CSR -> COO Round-Trip
      - `CooEntry`, `CooMatrix`, `CooValid`, `CooCanonical`, `cooToDense`
      - `csrFromRows`, `cooToCsr`, `csrToCoo`
      - Positive theorems:
          * `cooToCsr_wellFormed`
          * `cooToCsr_dense_equiv` (lossless dense semantics, including duplicate coalescing)
          * `cooToCsr_spmv_eq_coo_denseMatVec`
          * `cooToCsr_csrToCoo_roundtrip` (`cooToCsr (csrToCoo M) = M`)
          * `csrToCoo_cooToCsr_canonical_roundtrip` (`csrToCoo (cooToCsr C) = C`)
          * `csrToCoo_cooToCsr_dense_roundtrip`

    Part 4 — CSR Transpose, Involution `(A^T)^T = A` & SpMV Adjointness
      - `csrTranspose`
      - Positive theorems:
          * `csrTranspose_wellFormed`
          * `csrTranspose_dense_eq` (`(A^T)[c, r] = A[r, c]`)
          * `csrTranspose_involutive` (`(A^T)^T = A`, exact structural equality)
          * `csrTranspose_spmv_adjoint` (`⟨A x, y⟩ = ⟨x, A^T y⟩`)

    Part 5 — Fail-Closed Negative Controls
      - Negative Controls:
          * `neg_duplicate_col_corrupts_spmv`
          * `neg_out_of_bounds_col_corrupts_spmv`
          * `neg_nonmonotone_rowPtr_breaks_transpose_involution`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SparseCsrSpMvSound.lean
-/

namespace ZedVerify.SparseCsrSpMvSound

/-! ============================================================================
    Part 1: Commutative Semiring & Finite Summation Algebra
    ============================================================================ -/

/-- A commutative semiring `(R, +, *, 0, 1)` with zero-annihilation and
    distributivity, sufficient for general sparse linear algebra (including
    standard arithmetic, tropical/min-plus, boolean reachability, and graph
    semirings). -/
class CommSemiring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  zero_mul : ∀ a : R, mul zero a = zero
  mul_zero : ∀ a : R, mul a zero = zero
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

/-- Standard commutative semiring instance on `Nat`. -/
instance : CommSemiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  mul_comm := Nat.mul_comm
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.left_distrib
  right_distrib := Nat.right_distrib

/-- Standard commutative semiring instance on `Int`. -/
instance : CommSemiring Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Finite sum `∑_{j = 0}^{n - 1} f j` over any commutative semiring `R`. -/
def sumRange {R : Type} [CommSemiring R] : Nat → (Nat → R) → R
  | 0, _ => CommSemiring.zero
  | n + 1, f => CommSemiring.add (sumRange n f) (f n)

/-- Finite list sum `∑_{x ∈ xs} f x` over any commutative semiring `R`. -/
def sumList {α R : Type} [CommSemiring R] : List α → (α → R) → R
  | [], _ => CommSemiring.zero
  | x :: xs, f => CommSemiring.add (f x) (sumList xs f)

theorem sumRange_congr {R : Type} [CommSemiring R] (n : Nat) (f g : Nat → R)
    (h : ∀ j, j < n → f j = g j) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero_all {R : Type} [CommSemiring R] (n : Nat) (f : Nat → R)
    (h : ∀ j, j < n → f j = CommSemiring.zero) :
    sumRange n f = CommSemiring.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]
    exact CommSemiring.add_zero CommSemiring.zero

theorem sumRange_add {R : Type} [CommSemiring R] (n : Nat) (f g : Nat → R) :
    sumRange n (fun j => CommSemiring.add (f j) (g j)) =
      CommSemiring.add (sumRange n f) (sumRange n g) := by
  induction n with
  | zero =>
    simp only [sumRange]
    exact (CommSemiring.add_zero CommSemiring.zero).symm
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    rw [CommSemiring.add_assoc, CommSemiring.add_assoc]
    congr 1
    rw [← CommSemiring.add_assoc (sumRange k g), CommSemiring.add_comm (sumRange k g) (f k),
        CommSemiring.add_assoc]

theorem sumRange_mul_left {R : Type} [CommSemiring R] (n : Nat) (a : R) (f : Nat → R) :
    sumRange n (fun j => CommSemiring.mul a (f j)) = CommSemiring.mul a (sumRange n f) := by
  induction n with
  | zero =>
    simp only [sumRange]
    exact (CommSemiring.mul_zero a).symm
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← CommSemiring.left_distrib]

theorem sumRange_mul_right {R : Type} [CommSemiring R] (n : Nat) (f : Nat → R) (a : R) :
    sumRange n (fun j => CommSemiring.mul (f j) a) = CommSemiring.mul (sumRange n f) a := by
  induction n with
  | zero =>
    simp only [sumRange]
    exact (CommSemiring.zero_mul a).symm
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← CommSemiring.right_distrib]

theorem sumRange_single_out {R : Type} [CommSemiring R] (n k : Nat) (v : R) (hk : n ≤ k) :
    sumRange n (fun j => if j = k then v else CommSemiring.zero) = CommSemiring.zero := by
  apply sumRange_zero_all
  intro j hj
  have hne : j ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hk)
  simp [hne]

theorem sumRange_single {R : Type} [CommSemiring R] (n k : Nat) (v : R) (hk : k < n) :
    sumRange n (fun j => if j = k then v else CommSemiring.zero) = v := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [sumRange]
    by_cases hkm : k = m
    · subst hkm
      rw [sumRange_single_out k k v (Nat.le_refl k)]
      simp only [ite_true]
      exact CommSemiring.zero_add v
    · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      have hne : m ≠ k := Ne.symm hkm
      rw [ih hlt]
      simp only [hne, ite_false]
      exact CommSemiring.add_zero v

theorem sumRange_swap {R : Type} [CommSemiring R] (m n : Nat) (f : Nat → Nat → R) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    symm
    exact sumRange_zero_all n _ (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem sumList_append {α R : Type} [CommSemiring R] (xs ys : List α) (f : α → R) :
    sumList (xs ++ ys) f = CommSemiring.add (sumList xs f) (sumList ys f) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sumList]
    exact (CommSemiring.zero_add _).symm
  | cons x rest ih =>
    simp only [List.cons_append, sumList]
    rw [ih, CommSemiring.add_assoc]

/-- Direct lookup of the first entry with column `c` in a row entry list,
    returning `0` if absent. -/
def lookupRow {R : Type} [CommSemiring R] : List (Nat × R) → Nat → R
  | [], _ => CommSemiring.zero
  | (c', v) :: rest, c => if c = c' then v else lookupRow rest c

/-- Additive lookup summing all entries with column `c` in a row entry list. -/
def sumRowAt {R : Type} [CommSemiring R] : List (Nat × R) → Nat → R
  | [], _ => CommSemiring.zero
  | (c', v) :: rest, c =>
      if c = c' then CommSemiring.add v (sumRowAt rest c) else sumRowAt rest c

theorem sumRowAt_eq_zero_of_not_mem {R : Type} [CommSemiring R]
    (entries : List (Nat × R)) (c : Nat) (h : ∀ p ∈ entries, p.1 ≠ c) :
    sumRowAt entries c = CommSemiring.zero := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c', v⟩
    have hne : c ≠ c' := Ne.symm (h (c', v) List.mem_cons_self)
    simp only [sumRowAt, hne, ite_false]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem lookupRow_eq_sumRowAt_of_pairwise {R : Type} [CommSemiring R]
    (entries : List (Nat × R))
    (hpw : List.Pairwise (fun a b => a.1 < b.1) entries) (c : Nat) :
    lookupRow entries c = sumRowAt entries c := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c', v⟩
    rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
    simp only [lookupRow, sumRowAt]
    split
    · next hcc' =>
      subst hcc'
      have hzero : sumRowAt rest c = CommSemiring.zero := by
        apply sumRowAt_eq_zero_of_not_mem
        intro q hq
        exact Nat.ne_of_gt (hhead q hq)
      rw [hzero, CommSemiring.add_zero]
    · exact ih htail

theorem sumRange_sumRowAt_mul_eq_sumList {R : Type} [CommSemiring R]
    (ncols : Nat) (entries : List (Nat × R)) (x : Nat → R)
    (hbounds : ∀ p ∈ entries, p.1 < ncols) :
    sumRange ncols (fun c => CommSemiring.mul (sumRowAt entries c) (x c)) =
      sumList entries (fun p => CommSemiring.mul p.2 (x p.1)) := by
  induction entries with
  | nil =>
    simp only [sumRowAt, sumList]
    apply sumRange_zero_all
    intro j _
    exact CommSemiring.zero_mul (x j)
  | cons p rest ih =>
    rcases p with ⟨c0, v0⟩
    have hc0 : c0 < ncols := hbounds (c0, v0) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 < ncols := fun q hq => hbounds q (List.mem_cons_of_mem _ hq)
    have hstep :
        sumRange ncols (fun c => CommSemiring.mul (sumRowAt ((c0, v0) :: rest) c) (x c)) =
        sumRange ncols (fun c =>
          CommSemiring.add
            (if c = c0 then CommSemiring.mul v0 (x c0) else CommSemiring.zero)
            (CommSemiring.mul (sumRowAt rest c) (x c))) := by
      apply sumRange_congr
      intro c _
      simp only [sumRowAt]
      split
      · next hcc0 =>
        subst hcc0
        exact CommSemiring.right_distrib v0 (sumRowAt rest c) (x c)
      · exact (CommSemiring.zero_add _).symm
    rw [hstep, sumRange_add, sumRange_single ncols c0 _ hc0, ih hrest]
    rfl

/-! ============================================================================
    Part 2: Well-Formed TACO CSR, Dense Interpretation & SpMV Soundness
    ============================================================================ -/

/-- Subarray slice `xs[lo..hi)` as a `List`. -/
def sliceList {α : Type} (xs : List α) (lo hi : Nat) : List α :=
  (xs.drop lo).take (hi - lo)

/-- Compressed Sparse Row (CSR) matrix representation `(rowPtr, colIdx, vals)`
    with explicit dimensions `(nrows, ncols)`. -/
structure CsrMatrix (R : Type) where
  nrows : Nat
  ncols : Nat
  rowPtr : List Nat
  colIdx : List Nat
  vals : List R
  deriving DecidableEq, Repr

/-- Start offset of row `r` in `colIdx`/`vals`. -/
def rowStart {R : Type} (M : CsrMatrix R) (r : Nat) : Nat :=
  M.rowPtr.getD r 0

/-- Exclusive end offset of row `r` in `colIdx`/`vals`. -/
def rowEnd {R : Type} (M : CsrMatrix R) (r : Nat) : Nat :=
  M.rowPtr.getD (r + 1) 0

/-- Column indices belonging to row `r`. -/
def rowCols {R : Type} (M : CsrMatrix R) (r : Nat) : List Nat :=
  sliceList M.colIdx (rowStart M r) (rowEnd M r)

/-- Values belonging to row `r`. -/
def rowVals {R : Type} (M : CsrMatrix R) (r : Nat) : List R :=
  sliceList M.vals (rowStart M r) (rowEnd M r)

/-- Zipped `(col, val)` entries belonging to row `r`. -/
def rowEntries {R : Type} (M : CsrMatrix R) (r : Nat) : List (Nat × R) :=
  List.zip (rowCols M r) (rowVals M r)

/-- TACO-style CSR well-formedness invariants:
    - `rowPtr` has length `nrows + 1`
    - `vals` and `colIdx` have identical length (`nnz`)
    - `rowPtr[0] = 0` and `rowPtr[nrows] = nnz`
    - `rowPtr` is monotonically non-decreasing
    - every column index is strictly less than `ncols`
    - within every row `r < nrows`, column indices are strictly increasing
      (canonical sorted order, zero duplicate columns). -/
structure CsrWellFormed {R : Type} (M : CsrMatrix R) : Prop where
  rowPtr_len : M.rowPtr.length = M.nrows + 1
  vals_len : M.vals.length = M.colIdx.length
  rowPtr_zero : M.rowPtr.getD 0 0 = 0
  rowPtr_last : M.rowPtr.getD M.nrows 0 = M.colIdx.length
  rowPtr_mono : ∀ r, r < M.nrows → M.rowPtr.getD r 0 ≤ M.rowPtr.getD (r + 1) 0
  col_bounds : ∀ c ∈ M.colIdx, c < M.ncols
  row_sorted : ∀ r, r < M.nrows → List.Pairwise (· < ·) (rowCols M r)

/-- Dense matrix interpretation `A[r, c]` of a CSR matrix `M`. -/
def csrToDense {R : Type} [CommSemiring R] (M : CsrMatrix R) (r c : Nat) : R :=
  if r < M.nrows then
    lookupRow (rowEntries M r) c
  else
    CommSemiring.zero

/-- Dense matrix-vector product row `r`: `∑_{c = 0}^{ncols - 1} A[r, c] * x[c]`. -/
def denseMatVec {R : Type} [CommSemiring R]
    (A : Nat → Nat → R) (ncols : Nat) (x : Nat → R) (r : Nat) : R :=
  sumRange ncols (fun c => CommSemiring.mul (A r c) (x c))

/-- Inner accumulator loop for CSR SpMV over `k ∈ [lo, hi)`:
    `for k in lo..hi: acc := acc + vals[k] * x[colIdx[k]]`. -/
def csrRowDotLoop {R : Type} [CommSemiring R]
    (colIdx : List Nat) (vals : List R) (x : Nat → R) (lo hi : Nat) : R :=
  go (hi - lo) lo CommSemiring.zero
where
  go : Nat → Nat → R → R
    | 0, _, acc => acc
    | n + 1, k, acc =>
        let c := colIdx.getD k 0
        let v := vals.getD k CommSemiring.zero
        go n (k + 1) (CommSemiring.add acc (CommSemiring.mul v (x c)))

/-- CSR SpMV for a single row `r`. -/
def csrSpmvRow {R : Type} [CommSemiring R] (M : CsrMatrix R) (x : Nat → R) (r : Nat) : R :=
  if r < M.nrows then
    csrRowDotLoop M.colIdx M.vals x (rowStart M r) (rowEnd M r)
  else
    CommSemiring.zero

/-- Full CSR SpMV producing the length-`nrows` output vector. -/
def csrSpmv {R : Type} [CommSemiring R] (M : CsrMatrix R) (x : Nat → R) : List R :=
  (List.range M.nrows).map (csrSpmvRow M x)

/-! ### List & Slice Structural Lemmas -/

theorem getD_eq_getElem_of_lt {α : Type} (xs : List α) (i : Nat) (d : α) (h : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem list_eq_of_length_and_getD {α : Type} (xs ys : List α) (d : α)
    (hlen : xs.length = ys.length)
    (hget : ∀ i, i < xs.length → xs.getD i d = ys.getD i d) :
    xs = ys := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have h1 := getD_eq_getElem_of_lt xs i d hi1
  have h2 := getD_eq_getElem_of_lt ys i d hi2
  rw [← h1, ← h2]
  exact hget i hi1

theorem sliceList_len {α : Type} (xs : List α) (lo hi : Nat) (hhi : hi ≤ xs.length) :
    (sliceList xs lo hi).length = hi - lo := by
  simp only [sliceList, List.length_take, List.length_drop]
  omega

theorem sliceList_mem {α : Type} {xs : List α} {lo hi : Nat} {a : α}
    (h : a ∈ sliceList xs lo hi) : a ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem sliceList_step {α : Type} (xs : List α) (k n : Nat) (d : α)
    (hk : k < xs.length) :
    sliceList xs k (k + (n + 1)) = xs.getD k d :: sliceList xs (k + 1) (k + (n + 1)) := by
  simp only [sliceList]
  have h1 : k + (n + 1) - k = n + 1 := by omega
  have h2 : k + (n + 1) - (k + 1) = n := by omega
  rw [h1, h2]
  rw [List.drop_eq_getElem_cons hk, List.take_succ_cons, getD_eq_getElem_of_lt xs k d hk]

theorem take_add_sliceList {α : Type} (xs : List α) (lo hi : Nat) (hle : lo ≤ hi) :
    xs.take hi = xs.take lo ++ sliceList xs lo hi := by
  simp only [sliceList]
  have hbase : xs.take hi = (xs.take lo ++ xs.drop lo).take hi := by
    rw [List.take_append_drop]
  rw [hbase, List.take_append]
  have hlen : (xs.take lo).length = min lo xs.length := List.length_take
  by_cases h : lo ≤ xs.length
  · have hmin : min lo xs.length = lo := Nat.min_eq_left h
    rw [hlen, hmin]
    have htake : (xs.take lo).take hi = xs.take lo := by
      rw [List.take_take, Nat.min_eq_right hle]
    rw [htake]
  · have hgt : xs.length ≤ lo := Nat.le_of_not_ge h
    have hdrop : xs.drop lo = [] := List.drop_eq_nil_of_le hgt
    rw [hdrop, List.take_nil, List.take_nil, List.append_nil, List.append_nil, List.take_take, Nat.min_eq_right hle]

theorem sliceList_append_exact {α : Type} (xs ys zs : List α) :
    sliceList (xs ++ ys ++ zs) xs.length (xs.length + ys.length) = ys := by
  simp only [sliceList]
  have hsub : xs.length + ys.length - xs.length = ys.length := by omega
  rw [hsub, List.append_assoc, List.drop_left, List.take_left]

theorem pairwise_zip_fst {α β : Type} (r : α → α → Prop) (xs : List α) (ys : List β)
    (hpw : List.Pairwise r xs) :
    List.Pairwise (fun a b => r a.1 b.1) (List.zip xs ys) := by
  induction xs generalizing ys with
  | nil => simp [List.zip]
  | cons x xt ih =>
    cases ys with
    | nil => simp [List.zip]
    | cons y yt =>
      rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
      simp only [List.zip_cons_cons, List.pairwise_cons]
      refine ⟨?_, ih yt htail⟩
      intro p hp
      have hp1 : p.1 ∈ xt := by
        have := List.of_mem_zip hp
        exact this.1
      exact hhead p.1 hp1

theorem map_fst_zip_eq {α β : Type} (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    (List.zip xs ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt =>
      simp only [List.zip_cons_cons, List.map_cons]
      congr 1
      exact ih yt (Nat.succ.inj h)

theorem map_snd_zip_eq {α β : Type} (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    (List.zip xs ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt =>
      simp only [List.zip_cons_cons, List.map_cons]
      congr 1
      exact ih yt (Nat.succ.inj h)

theorem CsrWellFormed.rowPtr_le_mono {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ M.nrows) :
    M.rowPtr.getD i 0 ≤ M.rowPtr.getD j 0 := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    subst hi
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hik : i ≤ k
    · exact Nat.le_trans (ih hik (Nat.le_of_succ_le hj)) (hwf.rowPtr_mono k (Nat.lt_of_succ_le hj))
    · have heq : i = k + 1 := by omega
      subst heq
      exact Nat.le_refl _

theorem CsrWellFormed.rowEnd_le_nnz {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M)
    {r : Nat} (hr : r < M.nrows) :
    rowEnd M r ≤ M.colIdx.length := by
  unfold rowEnd
  rw [← hwf.rowPtr_last]
  exact hwf.rowPtr_le_mono (Nat.succ_le_of_lt hr) (Nat.le_refl M.nrows)

theorem CsrWellFormed.rowStart_le_rowEnd {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M)
    {r : Nat} (hr : r < M.nrows) :
    rowStart M r ≤ rowEnd M r :=
  hwf.rowPtr_mono r hr

theorem CsrWellFormed.rowCols_len {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M)
    {r : Nat} (hr : r < M.nrows) :
    (rowCols M r).length = rowEnd M r - rowStart M r :=
  sliceList_len M.colIdx (rowStart M r) (rowEnd M r) (hwf.rowEnd_le_nnz hr)

theorem CsrWellFormed.rowVals_len {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M)
    {r : Nat} (hr : r < M.nrows) :
    (rowVals M r).length = rowEnd M r - rowStart M r := by
  apply sliceList_len
  rw [hwf.vals_len]
  exact hwf.rowEnd_le_nnz hr

theorem CsrWellFormed.rowEntries_len {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M)
    {r : Nat} (hr : r < M.nrows) :
    (rowEntries M r).length = rowEnd M r - rowStart M r := by
  simp only [rowEntries, List.length_zip, hwf.rowCols_len hr, hwf.rowVals_len hr, Nat.min_self]

theorem CsrWellFormed.rowEntries_pairwise {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M)
    {r : Nat} (hr : r < M.nrows) :
    List.Pairwise (fun a b => a.1 < b.1) (rowEntries M r) :=
  pairwise_zip_fst (· < ·) (rowCols M r) (rowVals M r) (hwf.row_sorted r hr)

theorem CsrWellFormed.rowEntries_bounds {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M)
    {r : Nat} {p : Nat × R} (hp : p ∈ rowEntries M r) :
    p.1 < M.ncols := by
  have hcol : p.1 ∈ rowCols M r := (List.of_mem_zip hp).1
  exact hwf.col_bounds p.1 (sliceList_mem hcol)

/-! ### SpMV Soundness Theorems -/

private theorem csrRowDotLoop_go_eq {R : Type} [CommSemiring R]
    (colIdx : List Nat) (vals : List R) (x : Nat → R)
    (n k : Nat) (acc : R)
    (hkn : k + n ≤ colIdx.length) (hvlen : vals.length = colIdx.length) :
    csrRowDotLoop.go colIdx vals x n k acc =
      CommSemiring.add acc
        (sumList (List.zip (sliceList colIdx k (k + n)) (sliceList vals k (k + n)))
          (fun p => CommSemiring.mul p.2 (x p.1))) := by
  induction n generalizing k acc with
  | zero =>
    simp only [csrRowDotLoop.go, Nat.add_zero, sliceList, Nat.sub_self, List.take_zero,
               List.zip_nil_left, sumList]
    exact (CommSemiring.add_zero acc).symm
  | succ m ih =>
    have hk_col : k < colIdx.length := by omega
    have hk_val : k < vals.length := by omega
    have hkn' : (k + 1) + m ≤ colIdx.length := by omega
    simp only [csrRowDotLoop.go]
    rw [ih (k + 1) _ hkn']
    have hsc : sliceList colIdx k (k + (m + 1)) =
        colIdx.getD k 0 :: sliceList colIdx (k + 1) (k + (m + 1)) :=
      sliceList_step colIdx k m 0 hk_col
    have hsv : sliceList vals k (k + (m + 1)) =
        vals.getD k CommSemiring.zero :: sliceList vals (k + 1) (k + (m + 1)) :=
      sliceList_step vals k m CommSemiring.zero hk_val
    have hadd_eq : k + (m + 1) = (k + 1) + m := by omega
    rw [hsc, hsv, hadd_eq]
    simp only [List.zip_cons_cons, sumList]
    exact CommSemiring.add_assoc acc _ _

/-- **Theorem 2a (`csrRowDotLoop_eq_sumList`)**: The imperative CSR inner dot
    loop over `[lo, hi)` computes the exact semiring sum over `rowEntries`. -/
theorem csrRowDotLoop_eq_sumList {R : Type} [CommSemiring R]
    (colIdx : List Nat) (vals : List R) (x : Nat → R) (lo hi : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ colIdx.length) (hvlen : vals.length = colIdx.length) :
    csrRowDotLoop colIdx vals x lo hi =
      sumList (List.zip (sliceList colIdx lo hi) (sliceList vals lo hi))
        (fun p => CommSemiring.mul p.2 (x p.1)) := by
  unfold csrRowDotLoop
  have hkn : lo + (hi - lo) ≤ colIdx.length := by omega
  rw [csrRowDotLoop_go_eq colIdx vals x (hi - lo) lo CommSemiring.zero hkn hvlen]
  have heq : lo + (hi - lo) = hi := by omega
  rw [heq, CommSemiring.zero_add]

/-- **Theorem 2b (`csrSpmvRow_eq_denseMatVec`)**: For any well-formed CSR matrix
    `M` over any commutative semiring `R`, any vector `x`, and any row `r`,
    `csrSpmvRow M x r` produces the exact same dot product as dense
    matrix-vector multiplication `denseMatVec (csrToDense M) M.ncols x r`. -/
theorem csrSpmvRow_eq_denseMatVec {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M) (x : Nat → R) (r : Nat) :
    csrSpmvRow M x r = denseMatVec (csrToDense M) M.ncols x r := by
  unfold csrSpmvRow denseMatVec csrToDense
  by_cases hr : r < M.nrows
  · simp only [hr, ite_true]
    rw [csrRowDotLoop_eq_sumList M.colIdx M.vals x (rowStart M r) (rowEnd M r)
          (hwf.rowStart_le_rowEnd hr) (hwf.rowEnd_le_nnz hr) hwf.vals_len]
    change sumList (rowEntries M r) (fun p => CommSemiring.mul p.2 (x p.1)) =
      sumRange M.ncols (fun c => CommSemiring.mul (lookupRow (rowEntries M r) c) (x c))
    rw [← sumRange_sumRowAt_mul_eq_sumList M.ncols (rowEntries M r) x
            (fun p hp => hwf.rowEntries_bounds hp)]
    apply sumRange_congr
    intro c _
    rw [lookupRow_eq_sumRowAt_of_pairwise (rowEntries M r) (hwf.rowEntries_pairwise hr) c]
  · simp only [hr, ite_false]
    symm
    apply sumRange_zero_all
    intro c _
    exact CommSemiring.zero_mul (x c)

/-- **Theorem 2c (`csrSpmv_eq_denseMatVec_list`)**: The full CSR SpMV output
    vector equals the dense matrix-vector product list. -/
theorem csrSpmv_eq_denseMatVec_list {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M) (x : Nat → R) :
    csrSpmv M x = (List.range M.nrows).map (denseMatVec (csrToDense M) M.ncols x) := by
  unfold csrSpmv
  apply List.map_congr_left
  intro r _
  exact csrSpmvRow_eq_denseMatVec M hwf x r

/-- **Theorem 2d (`csrSpmvRow_add_vec`)**: CSR SpMV is additive in the input
    vector `x`. -/
theorem csrSpmvRow_add_vec {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M) (x y : Nat → R) (r : Nat) :
    csrSpmvRow M (fun c => CommSemiring.add (x c) (y c)) r =
      CommSemiring.add (csrSpmvRow M x r) (csrSpmvRow M y r) := by
  rw [csrSpmvRow_eq_denseMatVec M hwf, csrSpmvRow_eq_denseMatVec M hwf,
      csrSpmvRow_eq_denseMatVec M hwf]
  unfold denseMatVec
  rw [← sumRange_add]
  apply sumRange_congr
  intro c _
  exact CommSemiring.left_distrib (csrToDense M r c) (x c) (y c)

/-- **Theorem 2e (`csrSpmvRow_zero_vec`)**: CSR SpMV annihilates the zero
    vector. -/
theorem csrSpmvRow_zero_vec {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M) (r : Nat) :
    csrSpmvRow M (fun _ => CommSemiring.zero) r = CommSemiring.zero := by
  rw [csrSpmvRow_eq_denseMatVec M hwf]
  unfold denseMatVec
  apply sumRange_zero_all
  intro c _
  exact CommSemiring.mul_zero (csrToDense M r c)

/-! ### CSR Extensionality (Structural Uniqueness from `rowEntries`) -/

private theorem csr_colIdx_take_eq {R : Type} (M : CsrMatrix R) (hwf : CsrWellFormed M) :
    ∀ n, n ≤ M.nrows →
      M.colIdx.take (M.rowPtr.getD n 0) = ((List.range n).map (rowCols M)).flatten
  | 0, _ => by
    rw [hwf.rowPtr_zero]
    simp
  | k + 1, hk => by
    have hk_lt : k < M.nrows := Nat.lt_of_succ_le hk
    rw [take_add_sliceList M.colIdx (M.rowPtr.getD k 0) (M.rowPtr.getD (k + 1) 0)
          (hwf.rowPtr_mono k hk_lt)]
    rw [csr_colIdx_take_eq M hwf k (Nat.le_of_succ_le hk)]
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
    rfl

private theorem csr_vals_take_eq {R : Type} (M : CsrMatrix R) (hwf : CsrWellFormed M) :
    ∀ n, n ≤ M.nrows →
      M.vals.take (M.rowPtr.getD n 0) = ((List.range n).map (rowVals M)).flatten
  | 0, _ => by
    rw [hwf.rowPtr_zero]
    simp
  | k + 1, hk => by
    have hk_lt : k < M.nrows := Nat.lt_of_succ_le hk
    rw [take_add_sliceList M.vals (M.rowPtr.getD k 0) (M.rowPtr.getD (k + 1) 0)
          (hwf.rowPtr_mono k hk_lt)]
    rw [csr_vals_take_eq M hwf k (Nat.le_of_succ_le hk)]
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
    rfl

theorem CsrWellFormed.colIdx_eq_flatten {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M) :
    M.colIdx = ((List.range M.nrows).map (rowCols M)).flatten := by
  have h := csr_colIdx_take_eq M hwf M.nrows (Nat.le_refl M.nrows)
  rw [hwf.rowPtr_last, List.take_length] at h
  exact h

theorem CsrWellFormed.vals_eq_flatten {R : Type} {M : CsrMatrix R} (hwf : CsrWellFormed M) :
    M.vals = ((List.range M.nrows).map (rowVals M)).flatten := by
  have h := csr_vals_take_eq M hwf M.nrows (Nat.le_refl M.nrows)
  rw [hwf.rowPtr_last, ← hwf.vals_len, List.take_length] at h
  exact h

/-- **Theorem 2f (`csr_eq_of_rowEntries_eq`)**: Two well-formed CSR matrices
    with identical dimensions and identical per-row entry lists are
    structurally identical (`rowPtr`, `colIdx`, and `vals` are all equal). -/
theorem csr_eq_of_rowEntries_eq {R : Type} (A B : CsrMatrix R)
    (hwfA : CsrWellFormed A) (hwfB : CsrWellFormed B)
    (hnr : A.nrows = B.nrows) (hnc : A.ncols = B.ncols)
    (hrows : ∀ r, r < A.nrows → rowEntries A r = rowEntries B r) :
    A = B := by
  have hrowPtr_get : ∀ r, r ≤ A.nrows → A.rowPtr.getD r 0 = B.rowPtr.getD r 0 := by
    intro r hr
    induction r with
    | zero => rw [hwfA.rowPtr_zero, hwfB.rowPtr_zero]
    | succ k ih =>
      have hkA : k < A.nrows := Nat.lt_of_succ_le hr
      have hkB : k < B.nrows := hnr ▸ hkA
      have hlen : (rowEntries A k).length = (rowEntries B k).length :=
        congrArg List.length (hrows k hkA)
      rw [hwfA.rowEntries_len hkA, hwfB.rowEntries_len hkB] at hlen
      have hleA := hwfA.rowStart_le_rowEnd hkA
      have hleB := hwfB.rowStart_le_rowEnd hkB
      have hprev := ih (Nat.le_of_succ_le hr)
      unfold rowStart rowEnd at hlen hleA hleB
      omega
  have hrowPtr : A.rowPtr = B.rowPtr := by
    apply list_eq_of_length_and_getD A.rowPtr B.rowPtr 0
    · rw [hwfA.rowPtr_len, hwfB.rowPtr_len, hnr]
    · intro i hi
      rw [hwfA.rowPtr_len] at hi
      exact hrowPtr_get i (Nat.lt_succ_iff.mp hi)
  have hcols_row : ∀ r, r < A.nrows → rowCols A r = rowCols B r := by
    intro r hr
    have hrB : r < B.nrows := hnr ▸ hr
    have hA : (rowEntries A r).map Prod.fst = rowCols A r :=
      map_fst_zip_eq (rowCols A r) (rowVals A r)
        (by rw [hwfA.rowCols_len hr, hwfA.rowVals_len hr])
    have hB : (rowEntries B r).map Prod.fst = rowCols B r :=
      map_fst_zip_eq (rowCols B r) (rowVals B r)
        (by rw [hwfB.rowCols_len hrB, hwfB.rowVals_len hrB])
    rw [← hA, ← hB, hrows r hr]
  have hvals_row : ∀ r, r < A.nrows → rowVals A r = rowVals B r := by
    intro r hr
    have hrB : r < B.nrows := hnr ▸ hr
    have hA : (rowEntries A r).map Prod.snd = rowVals A r :=
      map_snd_zip_eq (rowCols A r) (rowVals A r)
        (by rw [hwfA.rowCols_len hr, hwfA.rowVals_len hr])
    have hB : (rowEntries B r).map Prod.snd = rowVals B r :=
      map_snd_zip_eq (rowCols B r) (rowVals B r)
        (by rw [hwfB.rowCols_len hrB, hwfB.rowVals_len hrB])
    rw [← hA, ← hB, hrows r hr]
  have hcolIdx : A.colIdx = B.colIdx := by
    rw [hwfA.colIdx_eq_flatten, hwfB.colIdx_eq_flatten, ← hnr]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact hcols_row r (List.mem_range.mp hr)
  have hvals : A.vals = B.vals := by
    rw [hwfA.vals_eq_flatten, hwfB.vals_eq_flatten, ← hnr]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact hvals_row r (List.mem_range.mp hr)
  cases A
  cases B
  simp only at hnr hnc hrowPtr hcolIdx hvals
  subst hnr; subst hnc; subst hrowPtr; subst hcolIdx; subst hvals
  rfl

/-! ============================================================================
    Part 3: COO Representation & Lossless COO -> CSR -> COO Round-Trip
    ============================================================================ -/

/-- A single Coordinate-format (COO) sparse matrix entry `(row, col, val)`. -/
structure CooEntry (R : Type) where
  row : Nat
  col : Nat
  val : R
  deriving DecidableEq, Repr

/-- Coordinate (COO) sparse matrix representation. -/
structure CooMatrix (R : Type) where
  nrows : Nat
  ncols : Nat
  entries : List (CooEntry R)
  deriving DecidableEq, Repr

/-- Bounds validity for a COO matrix: every coordinate is within
    `[0, nrows) × [0, ncols)`. -/
def CooValid {R : Type} (C : CooMatrix R) : Prop :=
  ∀ e ∈ C.entries, e.row < C.nrows ∧ e.col < C.ncols

/-- Strict row-major lexicographic order on COO coordinates. -/
def cooLt {R : Type} (a b : CooEntry R) : Prop :=
  a.row < b.row ∨ (a.row = b.row ∧ a.col < b.col)

/-- Canonical COO matrix: in-bounds and strictly sorted in row-major
    `(row, col)` order (hence duplicate-free). -/
def CooCanonical {R : Type} (C : CooMatrix R) : Prop :=
  CooValid C ∧ List.Pairwise cooLt C.entries

/-- Dense interpretation of a COO matrix (duplicate coordinates sum in `R`,
    matching TACO's COO semantics). -/
def cooToDense {R : Type} [CommSemiring R] (C : CooMatrix R) (r c : Nat) : R :=
  sumList C.entries (fun e => if e.row = r ∧ e.col = c then e.val else CommSemiring.zero)

/-- Insert `(c, v)` into a strictly column-sorted row list, coalescing
    duplicate column indices by semiring addition. -/
def insertCol {R : Type} [CommSemiring R] (c : Nat) (v : R) :
    List (Nat × R) → List (Nat × R)
  | [] => [(c, v)]
  | (c', v') :: rest =>
      if c < c' then (c, v) :: (c', v') :: rest
      else if c = c' then (c', CommSemiring.add v' v) :: rest
      else (c', v') :: insertCol c v rest

/-- Build the canonically sorted row list for row `r` from a COO entry list. -/
def buildRowFromCoo {R : Type} [CommSemiring R] (r : Nat) :
    List (CooEntry R) → List (Nat × R)
  | [] => []
  | e :: rest =>
      let tail := buildRowFromCoo r rest
      if e.row = r then insertCol e.col e.val tail else tail

/-- Prefix sums of a list of row lengths starting from offset `acc`. -/
def prefixSums : Nat → List Nat → List Nat
  | acc, [] => [acc]
  | acc, l :: ls => acc :: prefixSums (acc + l) ls

/-- Construct a CSR matrix from a list of per-row `(col, val)` lists. -/
def csrFromRows {R : Type} (nrows ncols : Nat) (rows : List (List (Nat × R))) : CsrMatrix R where
  nrows := nrows
  ncols := ncols
  rowPtr := prefixSums 0 (rows.map List.length)
  colIdx := (rows.map (List.map Prod.fst)).flatten
  vals := (rows.map (List.map Prod.snd)).flatten

/-- TACO-style `COO -> CSR` conversion: buckets entries by row, sorts and
    coalesces duplicate columns within each row, and packs into CSR arrays. -/
def cooToCsr {R : Type} [CommSemiring R] (C : CooMatrix R) : CsrMatrix R :=
  let rows := (List.range C.nrows).map (fun r => buildRowFromCoo r C.entries)
  csrFromRows C.nrows C.ncols rows

/-- TACO-style `CSR -> COO` conversion: unpacks every row `r ∈ [0, nrows)` in
    canonical row-major `(row, col)` order. -/
def csrToCoo {R : Type} (M : CsrMatrix R) : CooMatrix R where
  nrows := M.nrows
  ncols := M.ncols
  entries :=
    ((List.range M.nrows).map (fun r =>
      (rowEntries M r).map (fun p => { row := r, col := p.1, val := p.2 }))).flatten

/-! ### `insertCol` & `buildRowFromCoo` Lemmas -/

theorem insertCol_mem_fst {R : Type} [CommSemiring R]
    (c : Nat) (v : R) (row : List (Nat × R)) {q : Nat × R}
    (hq : q ∈ insertCol c v row) :
    q.1 = c ∨ ∃ p ∈ row, p.1 = q.1 := by
  induction row with
  | nil =>
    simp only [insertCol, List.mem_singleton] at hq
    subst hq
    exact Or.inl rfl
  | cons p rest ih =>
    rcases p with ⟨c', v'⟩
    simp only [insertCol] at hq
    split at hq
    · rcases List.mem_cons.mp hq with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr ⟨q, hrest, rfl⟩
    · split at hq
      · next _ heq =>
        rcases List.mem_cons.mp hq with rfl | hrest
        · exact Or.inl heq.symm
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hrest, rfl⟩
      · rcases List.mem_cons.mp hq with rfl | hrest
        · exact Or.inr ⟨(c', v'), List.mem_cons_self, rfl⟩
        · rcases ih hrest with h1 | ⟨p0, hp0, heq⟩
          · exact Or.inl h1
          · exact Or.inr ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩

theorem insertCol_pairwise {R : Type} [CommSemiring R]
    (c : Nat) (v : R) (row : List (Nat × R))
    (hpw : List.Pairwise (fun a b => a.1 < b.1) row) :
    List.Pairwise (fun a b => a.1 < b.1) (insertCol c v row) := by
  induction row with
  | nil =>
    simp [insertCol]
  | cons p rest ih =>
    rcases p with ⟨c', v'⟩
    rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
    simp only [insertCol]
    split
    · next hlt =>
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hhead, htail⟩⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact hlt
      · exact Nat.lt_trans hlt (hhead q hrest)
    · split
      · exact List.pairwise_cons.mpr ⟨hhead, htail⟩
      · next hnotlt hnoteq =>
        have hgt : c' < c := by omega
        refine List.pairwise_cons.mpr ⟨?_, ih htail⟩
        intro q hq
        rcases insertCol_mem_fst c v rest hq with h1 | ⟨p0, hp0, heq⟩
        · rw [h1]; exact hgt
        · rw [← heq]; exact hhead p0 hp0

theorem insertCol_bounds {R : Type} [CommSemiring R]
    (ncols c : Nat) (v : R) (row : List (Nat × R))
    (hc : c < ncols) (hrow : ∀ p ∈ row, p.1 < ncols) :
    ∀ q ∈ insertCol c v row, q.1 < ncols := by
  intro q hq
  rcases insertCol_mem_fst c v row hq with h1 | ⟨p0, hp0, heq⟩
  · rw [h1]; exact hc
  · rw [← heq]; exact hrow p0 hp0

theorem sumRowAt_insertCol {R : Type} [CommSemiring R]
    (c : Nat) (v : R) (row : List (Nat × R)) (q : Nat) :
    sumRowAt (insertCol c v row) q =
      CommSemiring.add (if q = c then v else CommSemiring.zero) (sumRowAt row q) := by
  induction row with
  | nil =>
    simp only [insertCol, sumRowAt]
    split
    · rfl
    · exact (CommSemiring.zero_add _).symm
  | cons p rest ih =>
    rcases p with ⟨c', v'⟩
    simp only [insertCol]
    split
    · simp only [sumRowAt]
      split
      · rfl
      · exact (CommSemiring.zero_add _).symm
    · split
      · next _ heq =>
        subst heq
        simp only [sumRowAt]
        split
        · rw [CommSemiring.add_comm v' v, CommSemiring.add_assoc]
        · exact (CommSemiring.zero_add _).symm
      · simp only [sumRowAt]
        split
        · rw [ih]
          rw [← CommSemiring.add_assoc, CommSemiring.add_comm v', CommSemiring.add_assoc]
        · exact ih

theorem insertCol_mem_iff_of_fresh {R : Type} [CommSemiring R]
    (c : Nat) (v : R) (row : List (Nat × R))
    (hfresh : ∀ p ∈ row, p.1 ≠ c) (q : Nat × R) :
    q ∈ insertCol c v row ↔ q = (c, v) ∨ q ∈ row := by
  induction row with
  | nil => simp [insertCol]
  | cons p rest ih =>
    rcases p with ⟨c', v'⟩
    have hc'ne : c' ≠ c := hfresh (c', v') List.mem_cons_self
    have hrest : ∀ p0 ∈ rest, p0.1 ≠ c := fun p0 hp0 => hfresh p0 (List.mem_cons_of_mem _ hp0)
    simp only [insertCol]
    split
    · simp [List.mem_cons]
    · split
      · next _ heq => exact absurd heq.symm hc'ne
      · simp only [List.mem_cons, ih hrest]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem buildRowFromCoo_pairwise {R : Type} [CommSemiring R] (r : Nat) (es : List (CooEntry R)) :
    List.Pairwise (fun a b => a.1 < b.1) (buildRowFromCoo r es) := by
  induction es with
  | nil => simp [buildRowFromCoo]
  | cons e rest ih =>
    simp only [buildRowFromCoo]
    split
    · exact insertCol_pairwise e.col e.val _ ih
    · exact ih

theorem buildRowFromCoo_bounds {R : Type} [CommSemiring R]
    (ncols r : Nat) (es : List (CooEntry R))
    (hbounds : ∀ e ∈ es, e.col < ncols) :
    ∀ p ∈ buildRowFromCoo r es, p.1 < ncols := by
  induction es with
  | nil => simp [buildRowFromCoo]
  | cons e rest ih =>
    have he : e.col < ncols := hbounds e List.mem_cons_self
    have hrest := ih (fun e' he' => hbounds e' (List.mem_cons_of_mem _ he'))
    simp only [buildRowFromCoo]
    split
    · exact insertCol_bounds ncols e.col e.val _ he hrest
    · exact hrest

theorem sumRowAt_buildRowFromCoo {R : Type} [CommSemiring R]
    (r c : Nat) (es : List (CooEntry R)) :
    sumRowAt (buildRowFromCoo r es) c =
      sumList es (fun e => if e.row = r ∧ e.col = c then e.val else CommSemiring.zero) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [buildRowFromCoo, sumList]
    by_cases hrow : e.row = r
    · simp only [hrow, ite_true, true_and]
      rw [sumRowAt_insertCol, ih]
      by_cases hcol : e.col = c
      · simp [hcol]
      · have hne : c ≠ e.col := Ne.symm hcol
        simp [hcol, hne]
    · simp only [hrow, ite_false, false_and]
      rw [ih, CommSemiring.zero_add]

theorem buildRowFromCoo_mem_iff_of_unique {R : Type} [CommSemiring R]
    (r : Nat) (es : List (CooEntry R))
    (huniq : List.Pairwise (fun a b => a.row = r → b.row = r → a.col ≠ b.col) es)
    (p : Nat × R) :
    p ∈ buildRowFromCoo r es ↔ { row := r, col := p.1, val := p.2 } ∈ es := by
  induction es generalizing p with
  | nil => simp [buildRowFromCoo]
  | cons e rest ih =>
    rcases List.pairwise_cons.mp huniq with ⟨hhead, htail⟩
    have ih' : ∀ q, q ∈ buildRowFromCoo r rest ↔ { row := r, col := q.1, val := q.2 } ∈ rest :=
      fun q => ih htail q
    simp only [buildRowFromCoo]
    split
    · next hrow =>
      have hfresh : ∀ q ∈ buildRowFromCoo r rest, q.1 ≠ e.col := by
        intro q hq
        have hmem : { row := r, col := q.1, val := q.2 } ∈ rest := (ih' q).mp hq
        exact Ne.symm (hhead _ hmem hrow rfl)
      rw [insertCol_mem_iff_of_fresh e.col e.val _ hfresh p, ih' p, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · left
          cases e
          simp only at hrow
          subst hrow
          rfl
        · exact Or.inr h
      · rintro (heq | h)
        · left
          cases p; cases e
          simp only [CooEntry.mk.injEq] at heq
          rcases heq with ⟨_, h1, h2⟩
          subst h1; subst h2
          rfl
        · exact Or.inr h
    · next hrow =>
      rw [ih' p, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (heq | h)
        · exfalso
          exact hrow (congrArg CooEntry.row heq).symm
        · exact h

/-! ### `prefixSums` & `csrFromRows` Lemmas -/

theorem prefixSums_len (acc : Nat) (ls : List Nat) :
    (prefixSums acc ls).length = ls.length + 1 := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l rest ih => simp [prefixSums, ih]

theorem prefixSums_getD_zero (acc : Nat) (ls : List Nat) :
    (prefixSums acc ls).getD 0 0 = acc := by
  cases ls <;> rfl

theorem prefixSums_getD_last (acc : Nat) (ls : List Nat) :
    (prefixSums acc ls).getD ls.length 0 = acc + ls.sum := by
  induction ls generalizing acc with
  | nil => simp [prefixSums]
  | cons l rest ih =>
    simp only [prefixSums, List.length_cons, List.sum_cons]
    change (prefixSums (acc + l) rest).getD rest.length 0 = acc + (l + rest.sum)
    rw [ih (acc + l), Nat.add_assoc]

theorem prefixSums_getD_eq_take_sum (acc : Nat) (ls : List Nat) (i : Nat) (hi : i ≤ ls.length) :
    (prefixSums acc ls).getD i 0 = acc + (ls.take i).sum := by
  induction ls generalizing acc i with
  | nil =>
    have h0 : i = 0 := Nat.le_zero.mp hi
    subst h0
    simp [prefixSums]
  | cons l rest ih =>
    cases i with
    | zero => simp [prefixSums]
    | succ k =>
      simp only [prefixSums, List.take_succ_cons, List.sum_cons]
      change (prefixSums (acc + l) rest).getD k 0 = acc + (l + (rest.take k).sum)
      rw [ih (acc + l) k (Nat.le_of_succ_le_succ hi), Nat.add_assoc]

theorem prefixSums_step (acc : Nat) (ls : List Nat) (r : Nat) (hr : r < ls.length) :
    (prefixSums acc ls).getD (r + 1) 0 = (prefixSums acc ls).getD r 0 + ls.getD r 0 := by
  rw [prefixSums_getD_eq_take_sum acc ls (r + 1) (Nat.succ_le_of_lt hr)]
  rw [prefixSums_getD_eq_take_sum acc ls r (Nat.le_of_lt hr)]
  have htake : ls.take (r + 1) = ls.take r ++ [ls[r]] := List.take_succ_eq_append_getElem hr
  rw [htake, List.sum_append, List.sum_singleton, getD_eq_getElem_of_lt ls r 0 hr, Nat.add_assoc]

theorem flatten_length_eq_sum {α : Type} (xss : List (List α)) :
    xss.flatten.length = (xss.map List.length).sum := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    simp [List.flatten_cons, List.length_append, ih]

theorem sliceList_flatten_eq {α : Type} (xss : List (List α)) (r : Nat) (hr : r < xss.length) :
    sliceList xss.flatten ((xss.map List.length).take r).sum
      (((xss.map List.length).take r).sum + (xss.getD r []).length) =
    xss.getD r [] := by
  have hsplit : xss = xss.take r ++ [xss[r]] ++ xss.drop (r + 1) := by
    have h1 : xss = xss.take r ++ xss.drop r := (List.take_append_drop r xss).symm
    have h2 : xss.drop r = xss[r] :: xss.drop (r + 1) := List.drop_eq_getElem_cons hr
    rw [h2] at h1
    rw [List.append_assoc]
    exact h1
  have hflat : xss.flatten = (xss.take r).flatten ++ xss[r] ++ (xss.drop (r + 1)).flatten := by
    have h := congrArg List.flatten hsplit
    simp only [List.flatten_append, List.flatten_singleton] at h
    exact h
  have hlen_left : (xss.take r).flatten.length = ((xss.map List.length).take r).sum := by
    rw [flatten_length_eq_sum, List.map_take]
  have hget : xss.getD r [] = xss[r] := getD_eq_getElem_of_lt xss r [] hr
  rw [hget, hflat, ← hlen_left]
  exact sliceList_append_exact (xss.take r).flatten xss[r] (xss.drop (r + 1)).flatten

private theorem csrFromRows_rowCols {R : Type} (nrows ncols : Nat)
    (rows : List (List (Nat × R))) (hlen : rows.length = nrows)
    (r : Nat) (hr : r < nrows) :
    rowCols (csrFromRows nrows ncols rows) r = (rows.getD r []).map Prod.fst := by
  have hr' : r < rows.length := hlen.symm ▸ hr
  have hstart : rowStart (csrFromRows nrows ncols rows) r =
      ((rows.map List.length).take r).sum := by
    unfold rowStart csrFromRows
    simp only
    rw [prefixSums_getD_eq_take_sum 0 (rows.map List.length) r (by simp; omega), Nat.zero_add]
  have hend : rowEnd (csrFromRows nrows ncols rows) r =
      ((rows.map List.length).take r).sum + (rows.getD r []).length := by
    unfold rowEnd csrFromRows
    simp only
    rw [prefixSums_step 0 (rows.map List.length) r (by simp; omega)]
    rw [prefixSums_getD_eq_take_sum 0 (rows.map List.length) r (by simp; omega), Nat.zero_add]
    congr 1
    rw [getD_eq_getElem_of_lt (rows.map List.length) r 0 (by simp; omega),
        List.getElem_map, getD_eq_getElem_of_lt rows r [] hr']
  unfold rowCols
  rw [hstart, hend]
  simp only [csrFromRows]
  have hmap : (rows.map (List.map Prod.fst)).map List.length = rows.map List.length := by
    simp [List.map_map, Function.comp_def]
  have hget : (rows.map (List.map Prod.fst)).getD r [] = (rows.getD r []).map Prod.fst := by
    rw [getD_eq_getElem_of_lt _ r [] (by simp; omega), List.getElem_map,
        getD_eq_getElem_of_lt rows r [] hr']
  have hget_len : ((rows.map (List.map Prod.fst)).getD r []).length = (rows.getD r []).length := by
    rw [hget, List.length_map]
  rw [← hmap, ← hget_len, ← hget]
  exact sliceList_flatten_eq (rows.map (List.map Prod.fst)) r (by simp; omega)

private theorem csrFromRows_rowVals {R : Type} (nrows ncols : Nat)
    (rows : List (List (Nat × R))) (hlen : rows.length = nrows)
    (r : Nat) (hr : r < nrows) :
    rowVals (csrFromRows nrows ncols rows) r = (rows.getD r []).map Prod.snd := by
  have hr' : r < rows.length := hlen.symm ▸ hr
  have hstart : rowStart (csrFromRows nrows ncols rows) r =
      ((rows.map List.length).take r).sum := by
    unfold rowStart csrFromRows
    simp only
    rw [prefixSums_getD_eq_take_sum 0 (rows.map List.length) r (by simp; omega), Nat.zero_add]
  have hend : rowEnd (csrFromRows nrows ncols rows) r =
      ((rows.map List.length).take r).sum + (rows.getD r []).length := by
    unfold rowEnd csrFromRows
    simp only
    rw [prefixSums_step 0 (rows.map List.length) r (by simp; omega)]
    rw [prefixSums_getD_eq_take_sum 0 (rows.map List.length) r (by simp; omega), Nat.zero_add]
    congr 1
    rw [getD_eq_getElem_of_lt (rows.map List.length) r 0 (by simp; omega),
        List.getElem_map, getD_eq_getElem_of_lt rows r [] hr']
  unfold rowVals
  rw [hstart, hend]
  simp only [csrFromRows]
  have hmap : (rows.map (List.map Prod.snd)).map List.length = rows.map List.length := by
    simp [List.map_map, Function.comp_def]
  have hget : (rows.map (List.map Prod.snd)).getD r [] = (rows.getD r []).map Prod.snd := by
    rw [getD_eq_getElem_of_lt _ r [] (by simp; omega), List.getElem_map,
        getD_eq_getElem_of_lt rows r [] hr']
  have hget_len : ((rows.map (List.map Prod.snd)).getD r []).length = (rows.getD r []).length := by
    rw [hget, List.length_map]
  rw [← hmap, ← hget_len, ← hget]
  exact sliceList_flatten_eq (rows.map (List.map Prod.snd)) r (by simp; omega)

theorem csrFromRows_rowEntries {R : Type} (nrows ncols : Nat)
    (rows : List (List (Nat × R))) (hlen : rows.length = nrows)
    (r : Nat) (hr : r < nrows) :
    rowEntries (csrFromRows nrows ncols rows) r = rows.getD r [] := by
  unfold rowEntries
  rw [csrFromRows_rowCols nrows ncols rows hlen r hr,
      csrFromRows_rowVals nrows ncols rows hlen r hr]
  induction (rows.getD r []) with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp [List.zip_cons_cons, ih]

theorem csrFromRows_wellFormed {R : Type} (nrows ncols : Nat)
    (rows : List (List (Nat × R)))
    (hlen : rows.length = nrows)
    (hbounds : ∀ row ∈ rows, ∀ p ∈ row, p.1 < ncols)
    (hsorted : ∀ row ∈ rows, List.Pairwise (fun a b => a.1 < b.1) row) :
    CsrWellFormed (csrFromRows nrows ncols rows) where
  rowPtr_len := by
    simp only [csrFromRows]
    rw [prefixSums_len, List.length_map, hlen]
  vals_len := by
    simp only [csrFromRows]
    rw [flatten_length_eq_sum, flatten_length_eq_sum]
    simp [List.map_map, Function.comp_def]
  rowPtr_zero := by
    simp only [csrFromRows]
    exact prefixSums_getD_zero 0 _
  rowPtr_last := by
    simp only [csrFromRows]
    have hlen' : (rows.map List.length).length = nrows := by rw [List.length_map, hlen]
    rw [← hlen', prefixSums_getD_last, Nat.zero_add, flatten_length_eq_sum]
    simp [List.map_map, Function.comp_def]
  rowPtr_mono := by
    intro r hr
    simp only [csrFromRows]
    rw [prefixSums_step 0 (rows.map List.length) r (by rw [List.length_map, hlen]; exact hr)]
    exact Nat.le_add_right _ _
  col_bounds := by
    intro c hc
    simp only [csrFromRows, List.mem_flatten, List.mem_map] at hc
    rcases hc with ⟨cs, ⟨row, hrow, rfl⟩, hc'⟩
    rcases List.mem_map.mp hc' with ⟨p, hp, rfl⟩
    exact hbounds row hrow p hp
  row_sorted := by
    intro r hr
    rw [csrFromRows_rowCols nrows ncols rows hlen r hr]
    have hr' : r < rows.length := hlen.symm ▸ hr
    rw [getD_eq_getElem_of_lt rows r [] hr']
    have hmem : rows[r] ∈ rows := List.getElem_mem hr'
    exact List.pairwise_map.mpr (hsorted rows[r] hmem)

theorem cooToCsr_rowEntries {R : Type} [CommSemiring R] (C : CooMatrix R)
    (r : Nat) (hr : r < C.nrows) :
    rowEntries (cooToCsr C) r = buildRowFromCoo r C.entries := by
  unfold cooToCsr
  rw [csrFromRows_rowEntries C.nrows C.ncols _ (by simp) r hr]
  rw [getD_eq_getElem_of_lt _ r [] (by simp; exact hr)]
  simp [List.getElem_range]

/-! ### COO -> CSR -> COO Round-Trip Theorems -/

/-- **Theorem 3a (`cooToCsr_wellFormed`)**: Converting any valid COO matrix
    produces a well-formed TACO CSR matrix. -/
theorem cooToCsr_wellFormed {R : Type} [CommSemiring R]
    (C : CooMatrix R) (hvalid : CooValid C) :
    CsrWellFormed (cooToCsr C) := by
  unfold cooToCsr
  apply csrFromRows_wellFormed
  · simp
  · intro row hrow p hp
    rcases List.mem_map.mp hrow with ⟨r, _, rfl⟩
    exact buildRowFromCoo_bounds C.ncols r C.entries (fun e he => (hvalid e he).2) p hp
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨r, _, rfl⟩
    exact buildRowFromCoo_pairwise r C.entries

/-- **Theorem 3b (`cooToCsr_dense_equiv`)**: `COO -> CSR` preserves the exact
    dense matrix interpretation over any commutative semiring `R` (including
    when the COO input is unsorted or contains duplicate coordinates). -/
theorem cooToCsr_dense_equiv {R : Type} [CommSemiring R]
    (C : CooMatrix R) (hvalid : CooValid C) (r c : Nat) :
    csrToDense (cooToCsr C) r c = cooToDense C r c := by
  unfold csrToDense cooToDense
  by_cases hr : r < C.nrows
  · simp only [cooToCsr, csrFromRows, hr, ite_true]
    change lookupRow (rowEntries (cooToCsr C) r) c = _
    rw [cooToCsr_rowEntries C r hr]
    rw [lookupRow_eq_sumRowAt_of_pairwise _ (buildRowFromCoo_pairwise r C.entries) c]
    exact sumRowAt_buildRowFromCoo r c C.entries
  · simp only [cooToCsr, csrFromRows, hr, ite_false]
    symm
    rcases C with ⟨nrows, ncols, entries⟩
    simp only [CooValid] at hvalid hr ⊢
    induction entries with
    | nil => rfl
    | cons e rest ih =>
      simp only [sumList]
      have her : e.row < nrows := (hvalid e List.mem_cons_self).1
      have hne : e.row ≠ r := fun heq => hr (heq ▸ her)
      simp only [hne, false_and, ite_false]
      rw [CommSemiring.zero_add]
      exact ih (fun e' he' => hvalid e' (List.mem_cons_of_mem _ he'))

/-- **Theorem 3c (`cooToCsr_spmv_eq_coo_denseMatVec`)**: End-to-end SpMV on a
    CSR matrix built from any valid COO matrix matches dense SpMV on the COO
    matrix. -/
theorem cooToCsr_spmv_eq_coo_denseMatVec {R : Type} [CommSemiring R]
    (C : CooMatrix R) (hvalid : CooValid C) (x : Nat → R) (r : Nat) :
    csrSpmvRow (cooToCsr C) x r = denseMatVec (cooToDense C) C.ncols x r := by
  rw [csrSpmvRow_eq_denseMatVec (cooToCsr C) (cooToCsr_wellFormed C hvalid) x r]
  unfold denseMatVec
  apply sumRange_congr
  intro c _
  rw [cooToCsr_dense_equiv C hvalid r c]

theorem strictSorted_eq_of_mem_iff {R : Type}
    (xs ys : List (Nat × R))
    (hxs : List.Pairwise (fun a b => a.1 < b.1) xs)
    (hys : List.Pairwise (fun a b => a.1 < b.1) ys)
    (hmem : ∀ p, p ∈ xs ↔ p ∈ ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y yt =>
      have := (hmem y).mpr List.mem_cons_self
      simp at this
  | cons x xt ih =>
    cases ys with
    | nil =>
      have := (hmem x).mp List.mem_cons_self
      simp at this
    | cons y yt =>
      rcases List.pairwise_cons.mp hxs with ⟨hx_head, hx_tail⟩
      rcases List.pairwise_cons.mp hys with ⟨hy_head, hy_tail⟩
      have hxy : x = y := by
        have hx_in : x ∈ y :: yt := (hmem x).mp List.mem_cons_self
        have hy_in : y ∈ x :: xt := (hmem y).mpr List.mem_cons_self
        rcases List.mem_cons.mp hx_in with h1 | hx_yt
        · exact h1
        · rcases List.mem_cons.mp hy_in with h2 | hy_xt
          · exact h2.symm
          · have hlt1 : y.1 < x.1 := hy_head x hx_yt
            have hlt2 : x.1 < y.1 := hx_head y hy_xt
            omega
      subst hxy
      congr 1
      apply ih yt hx_tail hy_tail
      intro p
      constructor
      · intro hp
        have hne : p ≠ x := fun heq => Nat.lt_irrefl x.1 (heq ▸ hx_head p hp)
        rcases List.mem_cons.mp ((hmem p).mp (List.mem_cons_of_mem _ hp)) with h1 | h2
        · exact absurd h1 hne
        · exact h2
      · intro hp
        have hne : p ≠ x := fun heq => Nat.lt_irrefl x.1 (heq ▸ hy_head p hp)
        rcases List.mem_cons.mp ((hmem p).mpr (List.mem_cons_of_mem _ hp)) with h1 | h2
        · exact absurd h1 hne
        · exact h2

theorem cooCanonical_eq_of_mem_iff {R : Type}
    (xs ys : List (CooEntry R))
    (hxs : List.Pairwise cooLt xs)
    (hys : List.Pairwise cooLt ys)
    (hmem : ∀ e, e ∈ xs ↔ e ∈ ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y yt =>
      have := (hmem y).mpr List.mem_cons_self
      simp at this
  | cons x xt ih =>
    cases ys with
    | nil =>
      have := (hmem x).mp List.mem_cons_self
      simp at this
    | cons y yt =>
      rcases List.pairwise_cons.mp hxs with ⟨hx_head, hx_tail⟩
      rcases List.pairwise_cons.mp hys with ⟨hy_head, hy_tail⟩
      have hxy : x = y := by
        have hx_in : x ∈ y :: yt := (hmem x).mp List.mem_cons_self
        have hy_in : y ∈ x :: xt := (hmem y).mpr List.mem_cons_self
        rcases List.mem_cons.mp hx_in with h1 | hx_yt
        · exact h1
        · rcases List.mem_cons.mp hy_in with h2 | hy_xt
          · exact h2.symm
          · rcases hy_head x hx_yt with h1 | ⟨h1, h2⟩ <;>
            rcases hx_head y hy_xt with h3 | ⟨h3, h4⟩ <;> omega
      subst hxy
      congr 1
      apply ih yt hx_tail hy_tail
      intro e
      constructor
      · intro he
        have hne : e ≠ x := by
          intro heq
          subst heq
          rcases hx_head e he with h1 | ⟨_, h2⟩ <;> omega
        rcases List.mem_cons.mp ((hmem e).mp (List.mem_cons_of_mem _ he)) with h1 | h2
        · exact absurd h1 hne
        · exact h2
      · intro he
        have hne : e ≠ x := by
          intro heq
          subst heq
          rcases hy_head e he with h1 | ⟨_, h2⟩ <;> omega
        rcases List.mem_cons.mp ((hmem e).mpr (List.mem_cons_of_mem _ he)) with h1 | h2
        · exact absurd h1 hne
        · exact h2

theorem csrToCoo_mem_iff {R : Type} (M : CsrMatrix R) (e : CooEntry R) :
    e ∈ (csrToCoo M).entries ↔ e.row < M.nrows ∧ (e.col, e.val) ∈ rowEntries M e.row := by
  simp only [csrToCoo, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨rowList, ⟨r, hr, rfl⟩, hmem⟩
    rcases List.mem_map.mp hmem with ⟨⟨c, v⟩, hp, heq⟩
    cases heq
    exact ⟨hr, hp⟩
  · rintro ⟨hr, hp⟩
    refine ⟨(rowEntries M e.row).map (fun p => { row := e.row, col := p.1, val := p.2 }),
            ⟨e.row, hr, rfl⟩, ?_⟩
    exact List.mem_map.mpr ⟨(e.col, e.val), hp, by cases e; rfl⟩

theorem csrToCoo_valid {R : Type} (M : CsrMatrix R) (hwf : CsrWellFormed M) :
    CooValid (csrToCoo M) := by
  intro e he
  rcases (csrToCoo_mem_iff M e).mp he with ⟨hr, hp⟩
  exact ⟨hr, hwf.rowEntries_bounds hp⟩

private theorem pairwise_flatten {α : Type} (rel : α → α → Prop) :
    ∀ (xss : List (List α)),
      (∀ xs ∈ xss, List.Pairwise rel xs) →
      List.Pairwise (fun xs ys => ∀ a ∈ xs, ∀ b ∈ ys, rel a b) xss →
      List.Pairwise rel xss.flatten
  | [], _, _ => List.Pairwise.nil
  | xs :: rest, hall, hcross => by
    rcases List.pairwise_cons.mp hcross with ⟨hhead, htail⟩
    rw [List.flatten_cons, List.pairwise_append]
    refine ⟨hall xs List.mem_cons_self,
            pairwise_flatten rel rest (fun ys hys => hall ys (List.mem_cons_of_mem _ hys)) htail,
            ?_⟩
    intro a ha b hb
    rcases List.mem_flatten.mp hb with ⟨ys, hys, hb'⟩
    exact hhead ys hys a ha b hb'

theorem csrToCoo_canonical {R : Type} (M : CsrMatrix R) (hwf : CsrWellFormed M) :
    CooCanonical (csrToCoo M) := by
  refine ⟨csrToCoo_valid M hwf, ?_⟩
  unfold csrToCoo
  simp only
  apply pairwise_flatten
  · intro xs hxs
    rcases List.mem_map.mp hxs with ⟨r, hr, rfl⟩
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (hwf.rowEntries_pairwise (List.mem_range.mp hr))
    intro a b hab
    exact Or.inr ⟨rfl, hab⟩
  · rw [List.pairwise_map]
    have hrange : List.Pairwise (· < ·) (List.range M.nrows) := List.pairwise_lt_range
    apply List.Pairwise.imp _ hrange
    intro r1 r2 hlt a ha b hb
    rcases List.mem_map.mp ha with ⟨p1, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨p2, _, rfl⟩
    exact Or.inl hlt

/-- **Theorem 3d (`cooToCsr_csrToCoo_roundtrip`)**: Lossless `CSR -> COO -> CSR`
    round-trip: for any well-formed CSR matrix `M`, `cooToCsr (csrToCoo M) = M`
    (exact structural equality). -/
theorem cooToCsr_csrToCoo_roundtrip {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M) :
    cooToCsr (csrToCoo M) = M := by
  have hwf' : CsrWellFormed (cooToCsr (csrToCoo M)) :=
    cooToCsr_wellFormed (csrToCoo M) (csrToCoo_valid M hwf)
  apply csr_eq_of_rowEntries_eq _ _ hwf' hwf rfl rfl
  intro r hr
  change r < M.nrows at hr
  rw [cooToCsr_rowEntries (csrToCoo M) r hr]
  apply strictSorted_eq_of_mem_iff
  · exact buildRowFromCoo_pairwise r (csrToCoo M).entries
  · exact hwf.rowEntries_pairwise hr
  · intro p
    have huniq : List.Pairwise (fun a b => a.row = r → b.row = r → a.col ≠ b.col)
        (csrToCoo M).entries := by
      apply List.Pairwise.imp _ (csrToCoo_canonical M hwf).2
      intro a b hab har hbr
      rcases hab with h1 | ⟨_, h2⟩
      · omega
      · exact Nat.ne_of_lt h2
    rw [buildRowFromCoo_mem_iff_of_unique r (csrToCoo M).entries huniq p]
    rw [csrToCoo_mem_iff M]
    simp [hr]

/-- **Theorem 3e (`csrToCoo_cooToCsr_canonical_roundtrip`)**: Lossless
    `COO -> CSR -> COO` round-trip: for any canonical COO matrix `C`,
    `csrToCoo (cooToCsr C) = C` (exact structural equality). -/
theorem csrToCoo_cooToCsr_canonical_roundtrip {R : Type} [CommSemiring R]
    (C : CooMatrix R) (hcan : CooCanonical C) :
    csrToCoo (cooToCsr C) = C := by
  rcases hcan with ⟨hvalid, hpw⟩
  have hwf : CsrWellFormed (cooToCsr C) := cooToCsr_wellFormed C hvalid
  have hcan' : CooCanonical (csrToCoo (cooToCsr C)) := csrToCoo_canonical (cooToCsr C) hwf
  have hentries : (csrToCoo (cooToCsr C)).entries = C.entries := by
    apply cooCanonical_eq_of_mem_iff _ _ hcan'.2 hpw
    intro e
    rw [csrToCoo_mem_iff]
    constructor
    · rintro ⟨hr, hp⟩
      rw [cooToCsr_rowEntries C e.row hr] at hp
      have huniq : List.Pairwise (fun a b => a.row = e.row → b.row = e.row → a.col ≠ b.col)
          C.entries := by
        apply List.Pairwise.imp _ hpw
        intro a b hab har hbr
        rcases hab with h1 | ⟨_, h2⟩
        · omega
        · exact Nat.ne_of_lt h2
      have hmem := (buildRowFromCoo_mem_iff_of_unique e.row C.entries huniq (e.col, e.val)).mp hp
      cases e
      exact hmem
    · intro he
      have hr : e.row < C.nrows := (hvalid e he).1
      refine ⟨hr, ?_⟩
      rw [cooToCsr_rowEntries C e.row hr]
      have huniq : List.Pairwise (fun a b => a.row = e.row → b.row = e.row → a.col ≠ b.col)
          C.entries := by
        apply List.Pairwise.imp _ hpw
        intro a b hab har hbr
        rcases hab with h1 | ⟨_, h2⟩
        · omega
        · exact Nat.ne_of_lt h2
      rw [buildRowFromCoo_mem_iff_of_unique e.row C.entries huniq (e.col, e.val)]
      cases e
      exact he
  cases C
  simp only [csrToCoo, cooToCsr, csrFromRows] at hentries ⊢
  congr 1

/-- **Theorem 3f (`csrToCoo_cooToCsr_dense_roundtrip`)**: For ANY valid COO
    matrix `C` (even unsorted or with duplicate coordinates), the dense
    interpretation is preserved across `COO -> CSR -> COO`. -/
theorem csrToCoo_cooToCsr_dense_roundtrip {R : Type} [CommSemiring R]
    (C : CooMatrix R) (hvalid : CooValid C) (r c : Nat) :
    cooToDense (csrToCoo (cooToCsr C)) r c = cooToDense C r c := by
  have hwf := cooToCsr_wellFormed C hvalid
  have hvalid' := csrToCoo_valid (cooToCsr C) hwf
  rw [← cooToCsr_dense_equiv (csrToCoo (cooToCsr C)) hvalid' r c]
  rw [cooToCsr_csrToCoo_roundtrip (cooToCsr C) hwf]
  exact cooToCsr_dense_equiv C hvalid r c

/-! ============================================================================
    Part 4: CSR Transpose, Involution `(A^T)^T = A` & SpMV Adjointness
    ============================================================================ -/

/-- Flip every COO entry `(r, c, v) ↦ (c, r, v)` and swap matrix dimensions. -/
def cooTranspose {R : Type} (C : CooMatrix R) : CooMatrix R where
  nrows := C.ncols
  ncols := C.nrows
  entries := C.entries.map (fun e => { row := e.col, col := e.row, val := e.val })

/-- TACO-style CSR transpose: unpacks to COO, swaps `(row, col)`, and packs
    into a canonically sorted CSR matrix of shape `(M.ncols, M.nrows)`. -/
def csrTranspose {R : Type} [CommSemiring R] (M : CsrMatrix R) : CsrMatrix R :=
  cooToCsr (cooTranspose (csrToCoo M))

theorem cooTranspose_valid {R : Type} (C : CooMatrix R) (hvalid : CooValid C) :
    CooValid (cooTranspose C) := by
  intro e he
  rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
  exact ⟨(hvalid e0 he0).2, (hvalid e0 he0).1⟩

/-- **Theorem 4a (`csrTranspose_wellFormed`)**: Transposing a well-formed CSR
    matrix produces a well-formed CSR matrix of shape `(M.ncols, M.nrows)`. -/
theorem csrTranspose_wellFormed {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M) :
    CsrWellFormed (csrTranspose M) :=
  cooToCsr_wellFormed _ (cooTranspose_valid _ (csrToCoo_valid M hwf))

theorem csrTranspose_rowEntries_mem_iff {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M)
    (c : Nat) (hc : c < M.ncols) (p : Nat × R) :
    p ∈ rowEntries (csrTranspose M) c ↔ p.1 < M.nrows ∧ (c, p.2) ∈ rowEntries M p.1 := by
  unfold csrTranspose
  rw [cooToCsr_rowEntries _ c hc]
  have huniq : List.Pairwise (fun a b => a.row = c → b.row = c → a.col ≠ b.col)
      (cooTranspose (csrToCoo M)).entries := by
    unfold cooTranspose
    simp only
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (csrToCoo_canonical M hwf).2
    intro a b hab hac hbc
    simp only at hac hbc ⊢
    rcases hab with h1 | ⟨_, h2⟩
    · exact Nat.ne_of_lt h1
    · omega
  rw [buildRowFromCoo_mem_iff_of_unique c _ huniq p]
  simp only [cooTranspose, List.mem_map]
  constructor
  · rintro ⟨e0, he0, heq⟩
    rcases (csrToCoo_mem_iff M e0).mp he0 with ⟨hr0, hp0⟩
    cases e0
    simp only [CooEntry.mk.injEq] at heq
    rcases heq with ⟨h1, h2, h3⟩
    subst h1; subst h2; subst h3
    exact ⟨hr0, hp0⟩
  · rintro ⟨hr, hp⟩
    refine ⟨{ row := p.1, col := c, val := p.2 }, ?_, rfl⟩
    rw [csrToCoo_mem_iff M]
    exact ⟨hr, hp⟩

/-- **Theorem 4b (`csrTranspose_dense_eq`)**: Transposing a well-formed CSR
    matrix swaps row and column coordinates in its dense interpretation:
    `(A^T)[c, r] = A[r, c]`. -/
theorem csrTranspose_dense_eq {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M) (r c : Nat) :
    csrToDense (csrTranspose M) c r = csrToDense M r c := by
  unfold csrTranspose
  rw [cooToCsr_dense_equiv _ (cooTranspose_valid _ (csrToCoo_valid M hwf)) c r]
  have hcoo_eq :
      cooToDense (cooTranspose (csrToCoo M)) c r = cooToDense (csrToCoo M) r c := by
    unfold cooToDense cooTranspose
    simp only
    induction (csrToCoo M).entries with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.map_cons, sumList]
      rw [ih]
      by_cases h1 : e.col = c ∧ e.row = r
      · simp [h1]
      · have h2 : ¬(e.row = r ∧ e.col = c) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2]
  rw [hcoo_eq]
  rw [← cooToCsr_dense_equiv (csrToCoo M) (csrToCoo_valid M hwf) r c]
  rw [cooToCsr_csrToCoo_roundtrip M hwf]

/-- **Theorem 4c (`csrTranspose_involutive`)**: Exact structural transpose
    involution `(A^T)^T = A` for any well-formed CSR matrix `M` over any
    commutative semiring `R`. -/
theorem csrTranspose_involutive {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M) :
    csrTranspose (csrTranspose M) = M := by
  have hwfT : CsrWellFormed (csrTranspose M) := csrTranspose_wellFormed M hwf
  have hwfTT : CsrWellFormed (csrTranspose (csrTranspose M)) := csrTranspose_wellFormed _ hwfT
  apply csr_eq_of_rowEntries_eq _ _ hwfTT hwf rfl rfl
  intro r hr
  change r < M.nrows at hr
  apply strictSorted_eq_of_mem_iff
  · exact hwfTT.rowEntries_pairwise hr
  · exact hwf.rowEntries_pairwise hr
  · intro p
    rw [csrTranspose_rowEntries_mem_iff (csrTranspose M) hwfT r hr p]
    constructor
    · rintro ⟨hpc, hmem⟩
      exact ((csrTranspose_rowEntries_mem_iff M hwf p.1 hpc (r, p.2)).mp hmem).2
    · intro hp
      have hpc : p.1 < M.ncols := hwf.rowEntries_bounds hp
      refine ⟨hpc, ?_⟩
      rw [csrTranspose_rowEntries_mem_iff M hwf p.1 hpc (r, p.2)]
      exact ⟨hr, hp⟩

/-- **Theorem 4d (`csrTranspose_spmv_adjoint`)**: Bilinear adjointness of CSR
    SpMV and CSR transpose over any commutative semiring `R`:
    `∑_r (A x)_r * y_r = ∑_c x_c * (A^T y)_c`. -/
theorem csrTranspose_spmv_adjoint {R : Type} [CommSemiring R]
    (M : CsrMatrix R) (hwf : CsrWellFormed M) (x y : Nat → R) :
    sumRange M.nrows (fun r => CommSemiring.mul (csrSpmvRow M x r) (y r)) =
      sumRange M.ncols (fun c => CommSemiring.mul (x c) (csrSpmvRow (csrTranspose M) y c)) := by
  have hwfT := csrTranspose_wellFormed M hwf
  have h1 :
      sumRange M.nrows (fun r => CommSemiring.mul (csrSpmvRow M x r) (y r)) =
      sumRange M.nrows (fun r =>
        sumRange M.ncols (fun c =>
          CommSemiring.mul (CommSemiring.mul (csrToDense M r c) (x c)) (y r))) := by
    apply sumRange_congr
    intro r _
    rw [csrSpmvRow_eq_denseMatVec M hwf x r]
    unfold denseMatVec
    exact (sumRange_mul_right M.ncols _ (y r)).symm
  have h2 :
      sumRange M.ncols (fun c => CommSemiring.mul (x c) (csrSpmvRow (csrTranspose M) y c)) =
      sumRange M.ncols (fun c =>
        sumRange M.nrows (fun r =>
          CommSemiring.mul (x c) (CommSemiring.mul (csrToDense M r c) (y r)))) := by
    apply sumRange_congr
    intro c _
    rw [csrSpmvRow_eq_denseMatVec (csrTranspose M) hwfT y c]
    unfold denseMatVec
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro r _
    rw [csrTranspose_dense_eq M hwf r c]
  rw [h1, h2, sumRange_swap]
  apply sumRange_congr
  intro c _
  apply sumRange_congr
  intro r _
  rw [CommSemiring.mul_comm (csrToDense M r c) (x c), CommSemiring.mul_assoc]

/-! ============================================================================
    Part 5: Fail-Closed Negative Controls
    ============================================================================ -/

/-- **Negative Control 1 (`neg_duplicate_col_corrupts_spmv`)**: Dropping the
    strictly-increasing column invariant (`row_sorted`) allows duplicate column
    indices in a row, causing `csrSpmvRow` to diverge from `denseMatVec` under
    `csrToDense` (`lookupRow`). -/
theorem neg_duplicate_col_corrupts_spmv :
    ∃ (M : CsrMatrix Nat) (x : Nat → Nat),
      ¬ CsrWellFormed M ∧
      csrSpmvRow M x 0 ≠ denseMatVec (csrToDense M) M.ncols x 0 := by
  refine ⟨{ nrows := 1, ncols := 2, rowPtr := [0, 2], colIdx := [0, 0], vals := [3, 5] },
          fun _ => 1, ?_, ?_⟩
  · intro hwf
    have hsorted := hwf.row_sorted 0 (by decide)
    simp [rowCols, rowStart, rowEnd, sliceList] at hsorted
  · decide

/-- **Negative Control 2 (`neg_out_of_bounds_col_corrupts_spmv`)**: Dropping
    the column-bounds invariant (`col_bounds`) allows an out-of-bounds column
    index (`c ≥ ncols`), causing `csrSpmvRow` to read beyond `ncols` and
    diverge from `denseMatVec`. -/
theorem neg_out_of_bounds_col_corrupts_spmv :
    ∃ (M : CsrMatrix Nat) (x : Nat → Nat),
      ¬ CsrWellFormed M ∧
      csrSpmvRow M x 0 ≠ denseMatVec (csrToDense M) M.ncols x 0 := by
  refine ⟨{ nrows := 1, ncols := 1, rowPtr := [0, 1], colIdx := [1], vals := [7] },
          fun _ => 1, ?_, ?_⟩
  · intro hwf
    have hb := hwf.col_bounds 1 (by simp)
    simp at hb
  · decide

/-- **Negative Control 3 (`neg_nonmonotone_rowPtr_breaks_transpose_involution`)**:
    Dropping monotonicity of `rowPtr` (`rowPtr_mono`) breaks the structural
    transpose involution `(A^T)^T = A`. -/
theorem neg_nonmonotone_rowPtr_breaks_transpose_involution :
    ∃ (M : CsrMatrix Nat),
      ¬ CsrWellFormed M ∧
      csrTranspose (csrTranspose M) ≠ M := by
  refine ⟨{ nrows := 2, ncols := 2, rowPtr := [0, 1, 0], colIdx := [0], vals := [1] }, ?_, ?_⟩
  · intro hwf
    have hm := hwf.rowPtr_mono 1 (by decide)
    simp at hm
  · decide

/-! ============================================================================
    Zero-Trust Axiom Audits
    ============================================================================ -/

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrRowDotLoop_eq_sumList' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrRowDotLoop_eq_sumList

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrSpmvRow_eq_denseMatVec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrSpmvRow_eq_denseMatVec

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrSpmv_eq_denseMatVec_list' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrSpmv_eq_denseMatVec_list

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrSpmvRow_add_vec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrSpmvRow_add_vec

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrSpmvRow_zero_vec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrSpmvRow_zero_vec

/--
info: 'ZedVerify.SparseCsrSpMvSound.csr_eq_of_rowEntries_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csr_eq_of_rowEntries_eq

/--
info: 'ZedVerify.SparseCsrSpMvSound.cooToCsr_wellFormed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.cooToCsr_wellFormed

/--
info: 'ZedVerify.SparseCsrSpMvSound.cooToCsr_dense_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.cooToCsr_dense_equiv

/--
info: 'ZedVerify.SparseCsrSpMvSound.cooToCsr_spmv_eq_coo_denseMatVec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.cooToCsr_spmv_eq_coo_denseMatVec

/--
info: 'ZedVerify.SparseCsrSpMvSound.cooToCsr_csrToCoo_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.cooToCsr_csrToCoo_roundtrip

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrToCoo_cooToCsr_canonical_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrToCoo_cooToCsr_canonical_roundtrip

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrToCoo_cooToCsr_dense_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrToCoo_cooToCsr_dense_roundtrip

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrTranspose_wellFormed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrTranspose_wellFormed

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrTranspose_dense_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrTranspose_dense_eq

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrTranspose_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrTranspose_involutive

/--
info: 'ZedVerify.SparseCsrSpMvSound.csrTranspose_spmv_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.csrTranspose_spmv_adjoint

/--
info: 'ZedVerify.SparseCsrSpMvSound.neg_duplicate_col_corrupts_spmv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.neg_duplicate_col_corrupts_spmv

/--
info: 'ZedVerify.SparseCsrSpMvSound.neg_out_of_bounds_col_corrupts_spmv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.neg_out_of_bounds_col_corrupts_spmv

/--
info: 'ZedVerify.SparseCsrSpMvSound.neg_nonmonotone_rowPtr_breaks_transpose_involution' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SparseCsrSpMvSound.neg_nonmonotone_rowPtr_breaks_transpose_involution

end ZedVerify.SparseCsrSpMvSound
