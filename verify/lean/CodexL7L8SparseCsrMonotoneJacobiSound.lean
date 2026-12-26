/-!
# CODEX L7/L8: Sparse CSR Monotone Validation & Single-Pass `O(n + nnz)` Jacobi Preconditioner Soundness

Zero-trust, self-contained Lean 4.36.0 formalization (`Init`-only, zero imports) of:
1. **CODEX L7 Sparse CSR Validation** (`zed/lib/math/sparse_csr_helpers.zed` `header_valid`,
   `ptrs_valid`; `zed/lib/math/sparse_csr.zed` `csr_valid`):
   - Header invariants: `rowPtr.length = rows + 1`, `colIdx.length = values.length`,
     `rowPtr[0] = 0`, `rowPtr[rows] = values.length`.
   - Monotone non-decreasing row pointers: `∀ r < rows, rowPtr[r] ≤ rowPtr[r + 1] ≤ nnz`.
   - Strictly increasing, in-bounds column indices per row:
     `∀ r < rows, ∀ k1 k2, rowPtr[r] ≤ k1 < k2 < rowPtr[r + 1] → colIdx[k1] < colIdx[k2] < cols`.
2. **CODEX L8 Single-Pass `O(n + nnz)` Jacobi Diagonal Preconditioner**
   (`zed/lib/math/sparse_csr_helpers.zed` `jacobi_inv_diag_raw`;
   `zed/lib/math/sparse_csr.zed` `jacobi_build`, `jacobi_apply`):
   - Early-exit per-row diagonal scan (`col > r` breaks immediately; `col == r` captures `values[k]`)
     is provably equal to both the dense matrix diagonal `denseDiag A r` and CSR SpMV evaluated on
     the `r`-th standard basis vector `csrSpMvRow A r (basisVec r)`.
   - Exact single-pass step bound: total work across all rows is `≤ A.rows + A.values.length`
     (`O(n + nnz)`).
   - Fail-closed error characterization (`#invalidFormat`, `#dimMismatch`, `#zeroDiagonal`) and
     exact rational diagonal inversion (`P.invDiag[r] * (A_{r,r} * x_r) == x_r`).
3. **Positive Witness & 4 Negative-Control Counterexamples**:
   - Proves that weakening any guard (non-monotone `rowPtr`, unsorted columns in a row, duplicate
     columns in a row, or a zero diagonal entry in a valid CSR matrix) breaks soundness or fails
     closed as required.

Zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`,
zero `implemented_by`, zero `partial`.
-/

namespace ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound

-- ============================================================================
-- Section 1: Core Data Structures, Indexing, and Exact Rational Arithmetic
-- ============================================================================

/-- Safe `Nat` list indexing defaulting to `0`. -/
def natAt (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

/-- Safe `Int` list indexing defaulting to `0`. -/
def intAt (xs : List Int) (i : Nat) : Int :=
  xs.getD i 0

/-- Exact rational value `num / den` for Jacobi inverse diagonal entries. -/
structure RatVal where
  num : Int
  den : Int
  deriving DecidableEq, Repr

/-- Safe `RatVal` list indexing defaulting to `0/1`. -/
def ratAt (xs : List RatVal) (i : Nat) : RatVal :=
  xs.getD i ⟨0, 1⟩

/-- A rational value is well-formed when its denominator is non-zero. -/
def RatVal.valid (q : RatVal) : Prop :=
  q.den ≠ 0

/-- Exact rational equivalence via cross-multiplication (`a.num * b.den = b.num * a.den`). -/
def RatVal.equiv (a b : RatVal) : Prop :=
  a.num * b.den = b.num * a.den

/-- Embed an integer `z` as `z / 1`. -/
def RatVal.ofInt (z : Int) : RatVal :=
  ⟨z, 1⟩

/-- Exact reciprocal `1 / d` of an integer `d`. -/
def RatVal.invOfInt (d : Int) : RatVal :=
  ⟨1, d⟩

/-- Exact rational multiplication. -/
def RatVal.mul (a b : RatVal) : RatVal :=
  ⟨a.num * b.num, a.den * b.den⟩

/-- Integer scaling of a rational value (`(z / 1) * q = (z * q.num) / q.den`). -/
def RatVal.scaleInt (q : RatVal) (z : Int) : RatVal :=
  ⟨q.num * z, q.den⟩

theorem RatVal.invOfInt_valid {d : Int} (hd : d ≠ 0) : (RatVal.invOfInt d).valid :=
  hd

theorem RatVal.mul_ofInt_invOfInt_equiv_one (d : Int) :
    RatVal.equiv (RatVal.mul (RatVal.ofInt d) (RatVal.invOfInt d)) (RatVal.ofInt 1) := by
  simp [RatVal.equiv, RatVal.mul, RatVal.ofInt, RatVal.invOfInt]

theorem RatVal.mul_invOfInt_scaled_equiv (d x : Int) :
    RatVal.equiv (RatVal.scaleInt (RatVal.invOfInt d) (d * x)) (RatVal.ofInt x) := by
  simp [RatVal.equiv, RatVal.scaleInt, RatVal.invOfInt, RatVal.ofInt, Int.mul_comm]

/-- Concrete CSR sparse matrix mirroring `zed/lib/math/sparse_csr.zed`. -/
structure CsrMat where
  rows   : Nat
  cols   : Nat
  rowPtr : List Nat
  colIdx : List Nat
  values : List Int
  deriving DecidableEq, Repr

/-- Jacobi preconditioner storing `invDiag[r] = 1 / A_{r,r}`. -/
structure JacobiPrecond where
  invDiag : List RatVal
  deriving DecidableEq, Repr

/-- Fail-closed error tags mirroring `zed/lib/math/sparse_csr.zed`. -/
inductive JacobiErr where
  | invalidFormat
  | dimMismatch
  | zeroDiagonal
  deriving DecidableEq, Repr

/-- Result type for `jacobiBuild`. -/
inductive JacobiBuildResult where
  | ok  (p : JacobiPrecond)
  | err (e : JacobiErr)
  deriving DecidableEq, Repr

/-- Result type for `jacobiApply`. -/
inductive JacobiApplyResult where
  | ok  (y : List RatVal)
  | err (e : JacobiErr)
  deriving DecidableEq, Repr

-- ============================================================================
-- Section 2: CODEX L7 Decidable CSR Validation & Prop-Level Specification
-- ============================================================================

/-- Header invariant: `rowPtr.length = rows + 1`, `colIdx.length = values.length`,
    `rowPtr[0] = 0`, `rowPtr[rows] = values.length`. -/
def HeaderValid (A : CsrMat) : Prop :=
  A.rowPtr.length = A.rows + 1 ∧
  A.colIdx.length = A.values.length ∧
  natAt A.rowPtr 0 = 0 ∧
  natAt A.rowPtr A.rows = A.values.length

/-- Decidable Boolean check for `HeaderValid`, mirroring `header_valid`. -/
def headerValidBool (A : CsrMat) : Bool :=
  (A.rowPtr.length == A.rows + 1) &&
  (A.colIdx.length == A.values.length) &&
  (natAt A.rowPtr 0 == 0) &&
  (natAt A.rowPtr A.rows == A.values.length)

theorem headerValidBool_eq_true_iff (A : CsrMat) :
    headerValidBool A = true ↔ HeaderValid A := by
  simp [headerValidBool, HeaderValid, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Prop-level per-row column invariant on slice `[lo, hi)`:
    every column index is `< cols`, and column indices are strictly increasing. -/
def RowColsValid (colIdx : List Nat) (cols lo hi : Nat) : Prop :=
  (∀ j, lo ≤ j → j < hi → natAt colIdx j < cols) ∧
  (∀ j1 j2, lo ≤ j1 → j1 < j2 → j2 < hi → natAt colIdx j1 < natAt colIdx j2)

/-- Structural recursion on `len` checking strictly increasing in-bounds column indices
    over `[k, k + len)` starting with lower bound `prev : Int` (initialized to `-1`). -/
def rowColsStrictAscGo (colIdx : List Nat) (cols : Nat) : Nat → Nat → Int → Bool
  | 0, _, _ => true
  | len + 1, k, prev =>
    if decide (prev < (natAt colIdx k : Int)) && decide (natAt colIdx k < cols) then
      rowColsStrictAscGo colIdx cols len (k + 1) (natAt colIdx k : Int)
    else
      false

/-- Decidable check for strictly increasing, in-bounds columns in slice `[lo, hi)`. -/
def rowColsStrictAscBool (A : CsrMat) (lo hi : Nat) : Bool :=
  rowColsStrictAscGo A.colIdx A.cols (hi - lo) lo (-1)

theorem rowColsStrictAscGo_eq_true_iff
    (colIdx : List Nat) (cols : Nat) :
    ∀ (len k : Nat) (prev : Int),
      rowColsStrictAscGo colIdx cols len k prev = true ↔
        ((∀ j, k ≤ j → j < k + len → prev < (natAt colIdx j : Int) ∧ natAt colIdx j < cols) ∧
         (∀ j1 j2, k ≤ j1 → j1 < j2 → j2 < k + len → natAt colIdx j1 < natAt colIdx j2))
  | 0, k, prev => by
    simp only [rowColsStrictAscGo, Nat.add_zero, true_iff]
    constructor
    · intro j hj1 hj2; omega
    · intro j1 j2 hj1 hj2 hj3; omega
  | len + 1, k, prev => by
    unfold rowColsStrictAscGo
    by_cases hcur : prev < (natAt colIdx k : Int) ∧ natAt colIdx k < cols
    · have hcond : (decide (prev < (natAt colIdx k : Int)) &&
          decide (natAt colIdx k < cols)) = true := by
        simp [hcur.1, hcur.2]
      rw [hcond]
      simp only [↓reduceIte]
      rw [rowColsStrictAscGo_eq_true_iff colIdx cols len (k + 1) (natAt colIdx k : Int)]
      constructor
      · rintro ⟨hrecBnd, hrecAsc⟩
        constructor
        · intro j hj1 hj2
          by_cases hjk : j = k
          · subst hjk; exact hcur
          · have ⟨hgt, hltCols⟩ := hrecBnd j (by omega) (by omega)
            exact ⟨by omega, hltCols⟩
        · intro j1 j2 hj1 hj2 hj3
          by_cases hj1k : j1 = k
          · subst hj1k
            have ⟨hgt, _⟩ := hrecBnd j2 (by omega) (by omega)
            omega
          · exact hrecAsc j1 j2 (by omega) hj2 (by omega)
      · rintro ⟨hallBnd, hallAsc⟩
        constructor
        · intro j hj1 hj2
          have ⟨_, hltCols⟩ := hallBnd j (by omega) (by omega)
          have hstrict : natAt colIdx k < natAt colIdx j :=
            hallAsc k j (Nat.le_refl k) (by omega) (by omega)
          exact ⟨by omega, hltCols⟩
        · intro j1 j2 hj1 hj2 hj3
          exact hallAsc j1 j2 (by omega) hj2 (by omega)
    · have hcond : (decide (prev < (natAt colIdx k : Int)) &&
          decide (natAt colIdx k < cols)) = false := by
        cases h1 : decide (prev < (natAt colIdx k : Int))
        · rfl
        · cases h2 : decide (natAt colIdx k < cols)
          · rfl
          · exfalso
            exact hcur ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      rintro ⟨hallBnd, _⟩
      exact hcur (hallBnd k (Nat.le_refl k) (by omega))

/-- **Theorem 1 (`rowColsStrictAscBool_eq_true_iff`)**:
    For any valid slice `lo ≤ hi`, the decidable per-row column check
    `rowColsStrictAscBool` is sound and complete for `RowColsValid`. -/
theorem rowColsStrictAscBool_eq_true_iff (A : CsrMat) {lo hi : Nat} (hle : lo ≤ hi) :
    rowColsStrictAscBool A lo hi = true ↔ RowColsValid A.colIdx A.cols lo hi := by
  unfold rowColsStrictAscBool
  rw [rowColsStrictAscGo_eq_true_iff]
  have hadd : lo + (hi - lo) = hi := Nat.add_sub_of_le hle
  rw [hadd]
  constructor
  · rintro ⟨hbnd, hasc⟩
    exact ⟨fun j hj1 hj2 => (hbnd j hj1 hj2).2, hasc⟩
  · rintro ⟨hbnd, hasc⟩
    exact ⟨fun j hj1 hj2 => ⟨by omega, hbnd j hj1 hj2⟩, hasc⟩

/-- Structural recursion over `cnt` consecutive rows starting at `r`, checking
    monotone non-decreasing row pointers (`lo ≤ hi ≤ nnz`) and strictly increasing
    in-bounds column indices per row. -/
def rowsValidGo (A : CsrMat) : Nat → Nat → Bool
  | 0, _ => true
  | cnt + 1, r =>
    if decide (natAt A.rowPtr r ≤ natAt A.rowPtr (r + 1)) &&
       decide (natAt A.rowPtr (r + 1) ≤ A.colIdx.length) &&
       rowColsStrictAscBool A (natAt A.rowPtr r) (natAt A.rowPtr (r + 1)) then
      rowsValidGo A cnt (r + 1)
    else
      false

/-- Full CODEX L7 Prop-level CSR structural invariant. -/
def CsrValid (A : CsrMat) : Prop :=
  HeaderValid A ∧
  ∀ r, r < A.rows →
    natAt A.rowPtr r ≤ natAt A.rowPtr (r + 1) ∧
    natAt A.rowPtr (r + 1) ≤ A.colIdx.length ∧
    RowColsValid A.colIdx A.cols (natAt A.rowPtr r) (natAt A.rowPtr (r + 1))

/-- Full CODEX L7 decidable CSR validator mirroring `ptrs_valid` / `csr_valid`. -/
def csrValidBool (A : CsrMat) : Bool :=
  headerValidBool A && rowsValidGo A A.rows 0

theorem rowsValidGo_eq_true_iff (A : CsrMat) :
    ∀ (cnt r : Nat),
      rowsValidGo A cnt r = true ↔
        ∀ i, r ≤ i → i < r + cnt →
          natAt A.rowPtr i ≤ natAt A.rowPtr (i + 1) ∧
          natAt A.rowPtr (i + 1) ≤ A.colIdx.length ∧
          RowColsValid A.colIdx A.cols (natAt A.rowPtr i) (natAt A.rowPtr (i + 1))
  | 0, r => by
    simp only [rowsValidGo, Nat.add_zero, true_iff]
    intro i hi1 hi2; omega
  | cnt + 1, r => by
    unfold rowsValidGo
    by_cases hcur :
        natAt A.rowPtr r ≤ natAt A.rowPtr (r + 1) ∧
        natAt A.rowPtr (r + 1) ≤ A.colIdx.length ∧
        RowColsValid A.colIdx A.cols (natAt A.rowPtr r) (natAt A.rowPtr (r + 1))
    · have hrc : rowColsStrictAscBool A (natAt A.rowPtr r) (natAt A.rowPtr (r + 1)) = true :=
        (rowColsStrictAscBool_eq_true_iff A hcur.1).2 hcur.2.2
      have hcond : (decide (natAt A.rowPtr r ≤ natAt A.rowPtr (r + 1)) &&
          decide (natAt A.rowPtr (r + 1) ≤ A.colIdx.length) &&
          rowColsStrictAscBool A (natAt A.rowPtr r) (natAt A.rowPtr (r + 1))) = true := by
        simp [hcur.1, hcur.2.1, hrc]
      rw [hcond]
      simp only [↓reduceIte]
      rw [rowsValidGo_eq_true_iff A cnt (r + 1)]
      constructor
      · intro hrec i hi1 hi2
        by_cases hir : i = r
        · subst hir; exact hcur
        · exact hrec i (by omega) (by omega)
      · intro hall i hi1 hi2
        exact hall i (by omega) (by omega)
    · have hcond : (decide (natAt A.rowPtr r ≤ natAt A.rowPtr (r + 1)) &&
          decide (natAt A.rowPtr (r + 1) ≤ A.colIdx.length) &&
          rowColsStrictAscBool A (natAt A.rowPtr r) (natAt A.rowPtr (r + 1))) = false := by
        cases h1 : decide (natAt A.rowPtr r ≤ natAt A.rowPtr (r + 1))
        · rfl
        · cases h2 : decide (natAt A.rowPtr (r + 1) ≤ A.colIdx.length)
          · rfl
          · cases h3 : rowColsStrictAscBool A (natAt A.rowPtr r) (natAt A.rowPtr (r + 1))
            · rfl
            · exfalso
              have hle := of_decide_eq_true h1
              exact hcur ⟨hle, of_decide_eq_true h2,
                (rowColsStrictAscBool_eq_true_iff A hle).1 h3⟩
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      exact hcur (hall r (Nat.le_refl r) (by omega))

/-- **Theorem 2 (`csrValidBool_eq_true_iff`)**:
    Decidable CSR validation `csrValidBool A = true` is exact (sound and complete)
    for the full CODEX L7 structural invariant `CsrValid A`. -/
theorem csrValidBool_eq_true_iff (A : CsrMat) :
    csrValidBool A = true ↔ CsrValid A := by
  unfold csrValidBool CsrValid
  rw [Bool.and_eq_true, headerValidBool_eq_true_iff, rowsValidGo_eq_true_iff]
  constructor
  · rintro ⟨hh, hrows⟩
    exact ⟨hh, fun r hr => hrows r (Nat.zero_le r) (by omega)⟩
  · rintro ⟨hh, hrows⟩
    exact ⟨hh, fun r _ hr => hrows r (by omega)⟩

/-- **Theorem 3 (`csrValid_rowPtr_le_of_le`)**:
    Global monotonicity: for any `CsrValid A` and `r1 ≤ r2 ≤ A.rows`,
    `rowPtr[r1] ≤ rowPtr[r2]`. -/
theorem csrValid_rowPtr_le_of_le {A : CsrMat} (hv : CsrValid A) :
    ∀ {r1 r2 : Nat}, r1 ≤ r2 → r2 ≤ A.rows → natAt A.rowPtr r1 ≤ natAt A.rowPtr r2 := by
  intro r1 r2 hle hbound
  induction r2 with
  | zero =>
    have hr1 : r1 = 0 := by omega
    subst hr1; exact Nat.le_refl _
  | succ m ih =>
    by_cases heq : r1 = m + 1
    · subst heq; exact Nat.le_refl _
    · have h1 : natAt A.rowPtr r1 ≤ natAt A.rowPtr m := ih (by omega) (by omega)
      have h2 : natAt A.rowPtr m ≤ natAt A.rowPtr (m + 1) := (hv.2 m (by omega)).1
      exact Nat.le_trans h1 h2

/-- **Theorem 4 (`csrValid_rowPtr_le_nnz`)**:
    Every row pointer `rowPtr[r]` for `r ≤ A.rows` is bounded by `values.length`. -/
theorem csrValid_rowPtr_le_nnz {A : CsrMat} (hv : CsrValid A) {r : Nat} (hr : r ≤ A.rows) :
    natAt A.rowPtr r ≤ A.values.length := by
  have h1 := csrValid_rowPtr_le_of_le hv hr (Nat.le_refl A.rows)
  rw [hv.1.2.2.2] at h1
  exact h1

/-- **Theorem 5 (`csrValid_colIdx_unique_in_row`)**:
    Strict column monotonicity guarantees no duplicate column indices within any row. -/
theorem csrValid_colIdx_unique_in_row {A : CsrMat} (hv : CsrValid A)
    {r k1 k2 : Nat} (hr : r < A.rows)
    (hk1 : natAt A.rowPtr r ≤ k1) (hk1' : k1 < natAt A.rowPtr (r + 1))
    (hk2 : natAt A.rowPtr r ≤ k2) (hk2' : k2 < natAt A.rowPtr (r + 1))
    (heq : natAt A.colIdx k1 = natAt A.colIdx k2) : k1 = k2 := by
  have hasc := (hv.2 r hr).2.2.2
  by_cases hlt : k1 < k2
  · have h := hasc k1 k2 hk1 hlt hk2'; omega
  · by_cases hgt : k2 < k1
    · have h := hasc k2 k1 hk2 hgt hk1'; omega
    · omega

-- ============================================================================
-- Section 3: Dense Matrix Semantics & Basis-Vector SpMV Extraction
-- ============================================================================

/-- Sum of all entries in slice `[k, k + len)` whose column equals `targetCol`.
    Defines the canonical dense matrix semantics even on arbitrary (unsorted or
    duplicate-column) CSR representations. -/
def rowSumForColGo (colIdx : List Nat) (values : List Int) (targetCol : Nat) :
    Nat → Nat → Int
  | 0, _ => 0
  | len + 1, k =>
    (if natAt colIdx k == targetCol then intAt values k else 0) +
      rowSumForColGo colIdx values targetCol len (k + 1)

/-- Canonical dense matrix entry `A_{r, c}` induced by CSR representation `A`. -/
def denseEntry (A : CsrMat) (r c : Nat) : Int :=
  rowSumForColGo A.colIdx A.values c
    (natAt A.rowPtr (r + 1) - natAt A.rowPtr r) (natAt A.rowPtr r)

/-- Canonical dense matrix diagonal `A_{r, r}`. -/
def denseDiag (A : CsrMat) (r : Nat) : Int :=
  denseEntry A r r

/-- Standard basis vector `e_c`: `1` at index `c`, `0` elsewhere. -/
def basisVec (c : Nat) (j : Nat) : Int :=
  if j == c then 1 else 0

/-- CSR sparse matrix-vector product for row `r` against vector `x : Nat → Int`. -/
def csrSpMvRowGo (colIdx : List Nat) (values : List Int) (x : Nat → Int) :
    Nat → Nat → Int
  | 0, _ => 0
  | len + 1, k =>
    intAt values k * x (natAt colIdx k) + csrSpMvRowGo colIdx values x len (k + 1)

def csrSpMvRow (A : CsrMat) (r : Nat) (x : Nat → Int) : Int :=
  csrSpMvRowGo A.colIdx A.values x
    (natAt A.rowPtr (r + 1) - natAt A.rowPtr r) (natAt A.rowPtr r)

theorem csrSpMvRowGo_basisVec_eq_rowSumForColGo
    (colIdx : List Nat) (values : List Int) (targetCol : Nat) :
    ∀ (len k : Nat),
      csrSpMvRowGo colIdx values (basisVec targetCol) len k =
        rowSumForColGo colIdx values targetCol len k
  | 0, _ => rfl
  | len + 1, k => by
    unfold csrSpMvRowGo rowSumForColGo
    rw [csrSpMvRowGo_basisVec_eq_rowSumForColGo colIdx values targetCol len (k + 1)]
    unfold basisVec
    cases (natAt colIdx k == targetCol) <;> simp

/-- **Theorem 6 (`csrSpMvRow_basisVec_eq_denseEntry`)**:
    Evaluating CSR SpMV on standard basis vector `e_c` at row `r` equals `denseEntry A r c`. -/
theorem csrSpMvRow_basisVec_eq_denseEntry (A : CsrMat) (r c : Nat) :
    csrSpMvRow A r (basisVec c) = denseEntry A r c :=
  csrSpMvRowGo_basisVec_eq_rowSumForColGo A.colIdx A.values c
    (natAt A.rowPtr (r + 1) - natAt A.rowPtr r) (natAt A.rowPtr r)

/-- **Theorem 7 (`csrSpMvRow_basisVec_eq_denseDiag`)**:
    Evaluating CSR SpMV on `e_r` at row `r` recovers the dense diagonal `denseDiag A r`. -/
theorem csrSpMvRow_basisVec_eq_denseDiag (A : CsrMat) (r : Nat) :
    csrSpMvRow A r (basisVec r) = denseDiag A r :=
  csrSpMvRow_basisVec_eq_denseEntry A r r

-- ============================================================================
-- Section 4: Single-Pass Early-Exit Diagonal Scan & Exact Equivalence
-- ============================================================================

/-- Mirrors the inner loop of `jacobi_inv_diag_raw` in `zed/lib/math/sparse_csr_helpers.zed`:
    scans `k` from `lo` to `hi`, breaking immediately when `col > targetCol` and capturing
    `values[k]` when `col == targetCol`. -/
def scanRowDiagGo (colIdx : List Nat) (values : List Int) (targetCol : Nat) :
    Nat → Nat → Int → Int
  | 0, _, acc => acc
  | len + 1, k, acc =>
    if natAt colIdx k > targetCol then
      acc
    else if natAt colIdx k == targetCol then
      scanRowDiagGo colIdx values targetCol len (k + 1) (intAt values k)
    else
      scanRowDiagGo colIdx values targetCol len (k + 1) acc

/-- Extract diagonal entry of row `r` via the CODEX L8 early-exit scan. -/
def scanRowDiag (A : CsrMat) (r : Nat) : Int :=
  scanRowDiagGo A.colIdx A.values r
    (natAt A.rowPtr (r + 1) - natAt A.rowPtr r) (natAt A.rowPtr r) 0

theorem rowSumForColGo_eq_zero_of_gt
    (colIdx : List Nat) (values : List Int) (targetCol : Nat) :
    ∀ (len k : Nat),
      (∀ j, k ≤ j → j < k + len → targetCol < natAt colIdx j) →
      rowSumForColGo colIdx values targetCol len k = 0
  | 0, _, _ => rfl
  | len + 1, k, hgt => by
    unfold rowSumForColGo
    have hk : targetCol < natAt colIdx k := hgt k (Nat.le_refl k) (by omega)
    have hneq : (natAt colIdx k == targetCol) = false := by
      cases h : (natAt colIdx k == targetCol)
      · rfl
      · have heq := eq_of_beq h; omega
    rw [hneq]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    exact rowSumForColGo_eq_zero_of_gt colIdx values targetCol len (k + 1)
      (fun j hj1 hj2 => hgt j (by omega) (by omega))

theorem scanRowDiagGo_eq_acc_of_gt
    (colIdx : List Nat) (values : List Int) (targetCol : Nat) :
    ∀ (len k : Nat) (acc : Int),
      (∀ j, k ≤ j → j < k + len → targetCol < natAt colIdx j) →
      scanRowDiagGo colIdx values targetCol len k acc = acc
  | 0, _, _, _ => rfl
  | len + 1, k, acc, hgt => by
    unfold scanRowDiagGo
    have hk : natAt colIdx k > targetCol := hgt k (Nat.le_refl k) (by omega)
    simp [hk]

theorem scanRowDiagGo_eq_rowSumForColGo
    (colIdx : List Nat) (values : List Int) (targetCol : Nat) :
    ∀ (len k : Nat),
      (∀ j1 j2, k ≤ j1 → j1 < j2 → j2 < k + len → natAt colIdx j1 < natAt colIdx j2) →
      scanRowDiagGo colIdx values targetCol len k 0 =
        rowSumForColGo colIdx values targetCol len k
  | 0, _, _ => rfl
  | len + 1, k, hasc => by
    unfold scanRowDiagGo rowSumForColGo
    by_cases hgt : natAt colIdx k > targetCol
    · simp only [hgt, ↓reduceIte]
      have hneq : (natAt colIdx k == targetCol) = false := by
        cases h : (natAt colIdx k == targetCol)
        · rfl
        · have heq := eq_of_beq h; omega
      rw [hneq]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      have hallGt : ∀ j, k + 1 ≤ j → j < (k + 1) + len → targetCol < natAt colIdx j := by
        intro j hj1 hj2
        have hlt := hasc k j (Nat.le_refl k) (by omega) (by omega)
        omega
      rw [rowSumForColGo_eq_zero_of_gt colIdx values targetCol len (k + 1) hallGt]
    · simp only [hgt, ↓reduceIte]
      by_cases heq : natAt colIdx k = targetCol
      · have hbeq : (natAt colIdx k == targetCol) = true := beq_iff_eq.mpr heq
        rw [hbeq]
        simp only [↓reduceIte]
        have hallGt : ∀ j, k + 1 ≤ j → j < (k + 1) + len → targetCol < natAt colIdx j := by
          intro j hj1 hj2
          have hlt := hasc k j (Nat.le_refl k) (by omega) (by omega)
          omega
        rw [scanRowDiagGo_eq_acc_of_gt colIdx values targetCol len (k + 1) (intAt values k) hallGt]
        rw [rowSumForColGo_eq_zero_of_gt colIdx values targetCol len (k + 1) hallGt]
        simp
      · have hbeq : (natAt colIdx k == targetCol) = false := by
          cases h : (natAt colIdx k == targetCol)
          · rfl
          · exact absurd (eq_of_beq h) heq
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
        exact scanRowDiagGo_eq_rowSumForColGo colIdx values targetCol len (k + 1)
          (fun j1 j2 hj1 hj2 hj3 => hasc j1 j2 (by omega) hj2 (by omega))

/-- **Theorem 8 (`scanRowDiag_eq_denseDiag`)**:
    Under `CsrValid A`, the CODEX L8 early-exit diagonal scan on row `r < A.rows`
    equals the dense matrix diagonal `denseDiag A r`. -/
theorem scanRowDiag_eq_denseDiag {A : CsrMat} (hv : CsrValid A) {r : Nat} (hr : r < A.rows) :
    scanRowDiag A r = denseDiag A r := by
  unfold scanRowDiag denseDiag denseEntry
  have hrow := hv.2 r hr
  have hle : natAt A.rowPtr r ≤ natAt A.rowPtr (r + 1) := hrow.1
  have hasc := hrow.2.2.2
  apply scanRowDiagGo_eq_rowSumForColGo
  intro j1 j2 hj1 hj2 hj3
  have hadd : natAt A.rowPtr r + (natAt A.rowPtr (r + 1) - natAt A.rowPtr r) =
      natAt A.rowPtr (r + 1) := Nat.add_sub_of_le hle
  rw [hadd] at hj3
  exact hasc j1 j2 hj1 hj2 hj3

/-- **Theorem 9 (`scanRowDiag_eq_csrSpMvRow_basisVec`)**:
    Under `CsrValid A`, `scanRowDiag A r` equals `csrSpMvRow A r (basisVec r)` (the
    `r`-th component of `A * e_r`). -/
theorem scanRowDiag_eq_csrSpMvRow_basisVec {A : CsrMat} (hv : CsrValid A)
    {r : Nat} (hr : r < A.rows) :
    scanRowDiag A r = csrSpMvRow A r (basisVec r) := by
  rw [scanRowDiag_eq_denseDiag hv hr, csrSpMvRow_basisVec_eq_denseDiag]

-- ============================================================================
-- Section 5: Single-Pass `O(n + nnz)` Complexity Bound
-- ============================================================================

/-- Exact inner-loop iteration count of `scanRowDiagGo` (stops early on `col > targetCol`). -/
def scanRowDiagStepsGo (colIdx : List Nat) (targetCol : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | len + 1, k =>
    if natAt colIdx k > targetCol then 1
    else 1 + scanRowDiagStepsGo colIdx targetCol len (k + 1)

/-- Inner-loop work on row `r`. -/
def scanRowDiagSteps (A : CsrMat) (r : Nat) : Nat :=
  scanRowDiagStepsGo A.colIdx r
    (natAt A.rowPtr (r + 1) - natAt A.rowPtr r) (natAt A.rowPtr r)

/-- Total work across `cnt` rows starting at `r` (1 outer-row step + inner-loop steps). -/
def jacobiPassStepsGo (A : CsrMat) : Nat → Nat → Nat
  | 0, _ => 0
  | cnt + 1, r => (1 + scanRowDiagSteps A r) + jacobiPassStepsGo A cnt (r + 1)

/-- Total single-pass Jacobi extraction work for matrix `A`. -/
def jacobiPassSteps (A : CsrMat) : Nat :=
  jacobiPassStepsGo A A.rows 0

theorem scanRowDiagStepsGo_le_span (colIdx : List Nat) (targetCol : Nat) :
    ∀ (len k : Nat), scanRowDiagStepsGo colIdx targetCol len k ≤ len
  | 0, _ => Nat.le_refl 0
  | len + 1, k => by
    unfold scanRowDiagStepsGo
    by_cases hgt : natAt colIdx k > targetCol
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have ih := scanRowDiagStepsGo_le_span colIdx targetCol len (k + 1)
      omega

theorem scanRowDiagSteps_le_rowSpan (A : CsrMat) (r : Nat) :
    scanRowDiagSteps A r ≤ natAt A.rowPtr (r + 1) - natAt A.rowPtr r :=
  scanRowDiagStepsGo_le_span A.colIdx r
    (natAt A.rowPtr (r + 1) - natAt A.rowPtr r) (natAt A.rowPtr r)

theorem jacobiPassStepsGo_le_tail {A : CsrMat} (hv : CsrValid A) :
    ∀ (cnt r : Nat), r + cnt ≤ A.rows →
      jacobiPassStepsGo A cnt r ≤ cnt + (natAt A.rowPtr (r + cnt) - natAt A.rowPtr r)
  | 0, r, _ => by simp [jacobiPassStepsGo]
  | cnt + 1, r, hbound => by
    unfold jacobiPassStepsGo
    have hstep : scanRowDiagSteps A r ≤ natAt A.rowPtr (r + 1) - natAt A.rowPtr r :=
      scanRowDiagSteps_le_rowSpan A r
    have hrec : jacobiPassStepsGo A cnt (r + 1) ≤
        cnt + (natAt A.rowPtr ((r + 1) + cnt) - natAt A.rowPtr (r + 1)) :=
      jacobiPassStepsGo_le_tail hv cnt (r + 1) (by omega)
    have hle1 : natAt A.rowPtr r ≤ natAt A.rowPtr (r + 1) := (hv.2 r (by omega)).1
    have hle2 : natAt A.rowPtr (r + 1) ≤ natAt A.rowPtr ((r + 1) + cnt) :=
      csrValid_rowPtr_le_of_le hv (by omega) (by omega)
    have hidx : (r + 1) + cnt = r + (cnt + 1) := by omega
    rw [hidx] at hrec hle2
    omega

/-- **Theorem 10 (`jacobiPassSteps_linear_bound`)**:
    Under `CsrValid A`, total single-pass Jacobi extraction work is bounded by
    `A.rows + A.values.length` (`O(n + nnz)`). -/
theorem jacobiPassSteps_linear_bound {A : CsrMat} (hv : CsrValid A) :
    jacobiPassSteps A ≤ A.rows + A.values.length := by
  unfold jacobiPassSteps
  have h := jacobiPassStepsGo_le_tail hv A.rows 0 (by omega)
  simp only [Nat.zero_add] at h
  rw [hv.1.2.2.1, hv.1.2.2.2] at h
  omega

-- ============================================================================
-- Section 6: CODEX L8 Jacobi Build & Apply Soundness + Master Theorem
-- ============================================================================

/-- Structural single-pass extraction of `invDiag` across `cnt` rows starting at `r`,
    failing closed (`none`) on any zero diagonal entry. -/
def jacobiExtractInvDiagGo (A : CsrMat) : Nat → Nat → Option (List RatVal)
  | 0, _ => some []
  | cnt + 1, r =>
    if scanRowDiag A r == 0 then
      none
    else
      match jacobiExtractInvDiagGo A cnt (r + 1) with
      | none => none
      | some rest => some (RatVal.invOfInt (scanRowDiag A r) :: rest)

/-- Mirrors `jacobi_build` in `zed/lib/math/sparse_csr.zed`. -/
def jacobiBuild (A : CsrMat) : JacobiBuildResult :=
  if !csrValidBool A then
    JacobiBuildResult.err JacobiErr.invalidFormat
  else if A.rows != A.cols then
    JacobiBuildResult.err JacobiErr.dimMismatch
  else
    match jacobiExtractInvDiagGo A A.rows 0 with
    | none => JacobiBuildResult.err JacobiErr.zeroDiagonal
    | some inv => JacobiBuildResult.ok ⟨inv⟩

/-- Componentwise scaling `invDiag[i] * r[i]`. -/
def jacobiApplyList : List RatVal → List Int → List RatVal
  | [], _ => []
  | _, [] => []
  | q :: qs, x :: xs => RatVal.scaleInt q x :: jacobiApplyList qs xs

/-- Mirrors `jacobi_apply` in `zed/lib/math/sparse_csr.zed`. -/
def jacobiApply (P : JacobiPrecond) (r : List Int) : JacobiApplyResult :=
  if P.invDiag.length != r.length then
    JacobiApplyResult.err JacobiErr.dimMismatch
  else
    JacobiApplyResult.ok (jacobiApplyList P.invDiag r)

theorem jacobiExtractInvDiagGo_eq_some_iff (A : CsrMat) :
    ∀ (cnt r : Nat) (inv : List RatVal),
      jacobiExtractInvDiagGo A cnt r = some inv ↔
        ((∀ i, r ≤ i → i < r + cnt → scanRowDiag A i ≠ 0) ∧
         inv.length = cnt ∧
         (∀ j, j < cnt → ratAt inv j = RatVal.invOfInt (scanRowDiag A (r + j))))
  | 0, r, inv => by
    unfold jacobiExtractInvDiagGo
    constructor
    · intro h
      have hnil : inv = [] := by cases h; rfl
      subst hnil
      refine ⟨fun i hi1 hi2 => by omega, rfl, fun j hj => by omega⟩
    · rintro ⟨_, hlen, _⟩
      cases inv with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cnt + 1, r, inv => by
    unfold jacobiExtractInvDiagGo
    by_cases hd0 : scanRowDiag A r = 0
    · have hbeq : (scanRowDiag A r == 0) = true := beq_iff_eq.mpr hd0
      rw [hbeq]
      simp only [↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨hnz, _, _⟩
      exact hnz r (Nat.le_refl r) (by omega) hd0
    · have hbeq : (scanRowDiag A r == 0) = false := by
        cases h : (scanRowDiag A r == 0)
        · rfl
        · exact absurd (eq_of_beq h) hd0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrec : jacobiExtractInvDiagGo A cnt (r + 1) with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨hnz, hlen, hget⟩
        cases inv with
        | nil => simp at hlen
        | cons hd tl =>
          have htail : jacobiExtractInvDiagGo A cnt (r + 1) = some tl := by
            rw [jacobiExtractInvDiagGo_eq_some_iff A cnt (r + 1) tl]
            refine ⟨fun i hi1 hi2 => hnz i (by omega) (by omega), by simp at hlen; omega, ?_⟩
            intro j hj
            have h1 := hget (j + 1) (by omega)
            have hidx : r + (j + 1) = (r + 1) + j := by omega
            rw [hidx] at h1
            simpa [ratAt] using h1
          rw [hrec] at htail
          cases htail
      | some rest =>
        have ⟨hrecNz, hrecLen, hrecGet⟩ :=
          (jacobiExtractInvDiagGo_eq_some_iff A cnt (r + 1) rest).1 hrec
        constructor
        · intro h
          have heq : inv = RatVal.invOfInt (scanRowDiag A r) :: rest := by cases h; rfl
          subst heq
          refine ⟨?_, by simp [hrecLen], ?_⟩
          · intro i hi1 hi2
            by_cases hir : i = r
            · subst hir; exact hd0
            · exact hrecNz i (by omega) (by omega)
          · intro j hj
            cases j with
            | zero => simp [ratAt]
            | succ j' =>
              have hidx : r + (j' + 1) = (r + 1) + j' := by omega
              rw [hidx]
              simpa [ratAt] using hrecGet j' (by omega)
        · rintro ⟨hnz, hlen, hget⟩
          cases inv with
          | nil => simp at hlen
          | cons hd tl =>
            have hhd : hd = RatVal.invOfInt (scanRowDiag A r) := by
              have h0 := hget 0 (by omega)
              simpa [ratAt] using h0
            have htail : jacobiExtractInvDiagGo A cnt (r + 1) = some tl := by
              rw [jacobiExtractInvDiagGo_eq_some_iff A cnt (r + 1) tl]
              refine ⟨fun i hi1 hi2 => hnz i (by omega) (by omega), by simp at hlen; omega, ?_⟩
              intro j hj
              have h1 := hget (j + 1) (by omega)
              have hidx : r + (j + 1) = (r + 1) + j := by omega
              rw [hidx] at h1
              simpa [ratAt] using h1
            rw [hrec] at htail
            have htl : rest = tl := by cases htail; rfl
            subst hhd; subst htl; rfl

theorem jacobiExtractInvDiagGo_eq_none_iff (A : CsrMat) :
    ∀ (cnt r : Nat),
      jacobiExtractInvDiagGo A cnt r = none ↔
        ∃ i, r ≤ i ∧ i < r + cnt ∧ scanRowDiag A i = 0
  | 0, r => by
    simp only [jacobiExtractInvDiagGo, reduceCtorEq, Nat.add_zero, false_iff]
    rintro ⟨i, hi1, hi2, _⟩; omega
  | cnt + 1, r => by
    unfold jacobiExtractInvDiagGo
    by_cases hd0 : scanRowDiag A r = 0
    · have hbeq : (scanRowDiag A r == 0) = true := beq_iff_eq.mpr hd0
      rw [hbeq]
      simp only [↓reduceIte, true_iff]
      exact ⟨r, Nat.le_refl r, by omega, hd0⟩
    · have hbeq : (scanRowDiag A r == 0) = false := by
        cases h : (scanRowDiag A r == 0)
        · rfl
        · exact absurd (eq_of_beq h) hd0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrec : jacobiExtractInvDiagGo A cnt (r + 1) with
      | none =>
        simp only [true_iff]
        have ⟨i, hi1, hi2, hi0⟩ := (jacobiExtractInvDiagGo_eq_none_iff A cnt (r + 1)).1 hrec
        exact ⟨i, by omega, by omega, hi0⟩
      | some rest =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨i, hi1, hi2, hi0⟩
        by_cases hir : i = r
        · subst hir; exact hd0 hi0
        · have hnone : jacobiExtractInvDiagGo A cnt (r + 1) = none :=
            (jacobiExtractInvDiagGo_eq_none_iff A cnt (r + 1)).2 ⟨i, by omega, by omega, hi0⟩
          rw [hrec] at hnone
          cases hnone

/-- **Theorem 11 (`jacobiBuild_invalidFormat_iff`)**:
    `jacobiBuild A = .err .invalidFormat` iff `¬ CsrValid A`. -/
theorem jacobiBuild_invalidFormat_iff (A : CsrMat) :
    jacobiBuild A = JacobiBuildResult.err JacobiErr.invalidFormat ↔ ¬ CsrValid A := by
  unfold jacobiBuild
  cases hv : csrValidBool A with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, true_iff]
    intro hvalid
    have htrue := (csrValidBool_eq_true_iff A).2 hvalid
    rw [hv] at htrue; cases htrue
  | true =>
    have hvalid := (csrValidBool_eq_true_iff A).1 hv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (A.rows != A.cols) with
    | true =>
      simp only [↓reduceIte, JacobiBuildResult.err.injEq, reduceCtorEq, false_iff]
      exact fun h => h hvalid
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases jacobiExtractInvDiagGo A A.rows 0 <;>
        simp [hvalid]

/-- **Theorem 12 (`jacobiBuild_dimMismatch_iff`)**:
    `jacobiBuild A = .err .dimMismatch` iff `CsrValid A ∧ A.rows ≠ A.cols`. -/
theorem jacobiBuild_dimMismatch_iff (A : CsrMat) :
    jacobiBuild A = JacobiBuildResult.err JacobiErr.dimMismatch ↔
      CsrValid A ∧ A.rows ≠ A.cols := by
  unfold jacobiBuild
  cases hv : csrValidBool A with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, JacobiBuildResult.err.injEq, reduceCtorEq, false_iff]
    rintro ⟨hvalid, _⟩
    have htrue := (csrValidBool_eq_true_iff A).2 hvalid
    rw [hv] at htrue; cases htrue
  | true =>
    have hvalid := (csrValidBool_eq_true_iff A).1 hv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hsq : A.rows = A.cols
    · have hne : (A.rows != A.cols) = false := by simp [hsq]
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases jacobiExtractInvDiagGo A A.rows 0 <;> simp [hsq]
    · have hne : (A.rows != A.cols) = true := by simp [hsq]
      rw [hne]
      simp only [↓reduceIte, true_iff]
      exact ⟨hvalid, hsq⟩

/-- **Theorem 13 (`jacobiBuild_zeroDiagonal_iff`)**:
    `jacobiBuild A = .err .zeroDiagonal` iff `CsrValid A`, `A.rows = A.cols`, and
    there exists some row `r < A.rows` whose dense diagonal `denseDiag A r` is `0`. -/
theorem jacobiBuild_zeroDiagonal_iff (A : CsrMat) :
    jacobiBuild A = JacobiBuildResult.err JacobiErr.zeroDiagonal ↔
      CsrValid A ∧ A.rows = A.cols ∧ ∃ r, r < A.rows ∧ denseDiag A r = 0 := by
  unfold jacobiBuild
  cases hv : csrValidBool A with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, JacobiBuildResult.err.injEq, reduceCtorEq, false_iff]
    rintro ⟨hvalid, _, _⟩
    have htrue := (csrValidBool_eq_true_iff A).2 hvalid
    rw [hv] at htrue; cases htrue
  | true =>
    have hvalid := (csrValidBool_eq_true_iff A).1 hv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hsq : A.rows = A.cols
    · have hne : (A.rows != A.cols) = false := by simp [hsq]
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrec : jacobiExtractInvDiagGo A A.rows 0 with
      | none =>
        simp only [true_iff]
        have ⟨r, _, hr, hscan0⟩ := (jacobiExtractInvDiagGo_eq_none_iff A A.rows 0).1 hrec
        simp only [Nat.zero_add] at hr
        rw [scanRowDiag_eq_denseDiag hvalid hr] at hscan0
        exact ⟨hvalid, hsq, r, hr, hscan0⟩
      | some inv =>
        constructor
        · intro h; cases h
        · rintro ⟨_, _, r, hr, hdiag0⟩
          have ⟨hnz, _, _⟩ := (jacobiExtractInvDiagGo_eq_some_iff A A.rows 0 inv).1 hrec
          have hnzr := hnz r (Nat.zero_le r) (by omega)
          rw [scanRowDiag_eq_denseDiag hvalid hr] at hnzr
          exact absurd hdiag0 hnzr
    · have hne : (A.rows != A.cols) = true := by simp [hsq]
      rw [hne]
      simp only [↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨_, hsq', _⟩; exact absurd hsq' hsq

/-- **Theorem 14 (`jacobiBuild_ok_eq_denseDiag_inv`)**:
    Whenever `jacobiBuild A = .ok P`, `CsrValid A` and `A.rows = A.cols` hold,
    `P.invDiag.length = A.rows`, every dense diagonal entry `denseDiag A r` is non-zero,
    and `P.invDiag[r]` is the exact rational reciprocal `1 / denseDiag A r`. -/
theorem jacobiBuild_ok_eq_denseDiag_inv {A : CsrMat} {P : JacobiPrecond}
    (hok : jacobiBuild A = JacobiBuildResult.ok P) :
    CsrValid A ∧
    A.rows = A.cols ∧
    P.invDiag.length = A.rows ∧
    ∀ r, r < A.rows →
      denseDiag A r ≠ 0 ∧
      (ratAt P.invDiag r).valid ∧
      ratAt P.invDiag r = RatVal.invOfInt (denseDiag A r) ∧
      RatVal.equiv (RatVal.mul (RatVal.ofInt (denseDiag A r)) (ratAt P.invDiag r))
        (RatVal.ofInt 1) := by
  unfold jacobiBuild at hok
  cases hv : csrValidBool A with
  | false =>
    rw [hv] at hok; simp at hok
  | true =>
    have hvalid := (csrValidBool_eq_true_iff A).1 hv
    rw [hv] at hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hsq : A.rows = A.cols
    · have hne : (A.rows != A.cols) = false := by simp [hsq]
      rw [hne] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      cases hrec : jacobiExtractInvDiagGo A A.rows 0 with
      | none =>
        rw [hrec] at hok; cases hok
      | some inv =>
        rw [hrec] at hok
        have hP : P = ⟨inv⟩ := by cases hok; rfl
        subst hP
        have ⟨hnz, hlen, hget⟩ := (jacobiExtractInvDiagGo_eq_some_iff A A.rows 0 inv).1 hrec
        refine ⟨hvalid, hsq, hlen, ?_⟩
        intro r hr
        have hscan : scanRowDiag A r = denseDiag A r := scanRowDiag_eq_denseDiag hvalid hr
        have hnzr : denseDiag A r ≠ 0 := by
          rw [← hscan]; exact hnz r (Nat.zero_le r) (by omega)
        have hrat : ratAt inv r = RatVal.invOfInt (denseDiag A r) := by
          have h1 := hget r hr
          simp only [Nat.zero_add] at h1
          rw [hscan] at h1
          exact h1
        refine ⟨hnzr, ?_, hrat, ?_⟩
        · rw [hrat]; exact RatVal.invOfInt_valid hnzr
        · rw [hrat]; exact RatVal.mul_ofInt_invOfInt_equiv_one (denseDiag A r)
    · have hne : (A.rows != A.cols) = true := by simp [hsq]
      rw [hne] at hok; simp at hok

theorem jacobiApplyList_length :
    ∀ (qs : List RatVal) (xs : List Int),
      qs.length = xs.length → (jacobiApplyList qs xs).length = qs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: qs, _ :: xs, h => by
    simp only [jacobiApplyList, List.length_cons] at h ⊢
    exact congrArg (· + 1) (jacobiApplyList_length qs xs (by omega))

theorem jacobiApplyList_ratAt :
    ∀ (qs : List RatVal) (xs : List Int) (i : Nat),
      qs.length = xs.length → i < qs.length →
      ratAt (jacobiApplyList qs xs) i = RatVal.scaleInt (ratAt qs i) (intAt xs i)
  | [], _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | q :: qs, x :: xs, 0, _, _ => by
    simp [jacobiApplyList, ratAt, intAt]
  | q :: qs, x :: xs, i + 1, hlen, hi => by
    simp only [jacobiApplyList, List.length_cons] at hlen hi ⊢
    simpa [ratAt, intAt] using jacobiApplyList_ratAt qs xs i (by omega) (by omega)

/-- **Theorem 15 (`jacobiApply_inverts_denseDiag_scaling`)**:
    Applying a built Jacobi preconditioner `P` to a residual vector `rhs` whose `r`-th
    component equals `denseDiag A r * x[r]` recovers `x[r]` exactly as a rational value. -/
theorem jacobiApply_inverts_denseDiag_scaling {A : CsrMat} {P : JacobiPrecond}
    (hok : jacobiBuild A = JacobiBuildResult.ok P)
    (x rhs : List Int) (_hlenX : x.length = A.rows) (hlenRhs : rhs.length = A.rows)
    (hdiagMul : ∀ r, r < A.rows → intAt rhs r = denseDiag A r * intAt x r) :
    ∃ y, jacobiApply P rhs = JacobiApplyResult.ok y ∧
      y.length = A.rows ∧
      ∀ r, r < A.rows →
        (ratAt y r).valid ∧
        RatVal.equiv (ratAt y r) (RatVal.ofInt (intAt x r)) := by
  have ⟨_, _, hlenP, hdiagP⟩ := jacobiBuild_ok_eq_denseDiag_inv hok
  have hlenEq : P.invDiag.length = rhs.length := by omega
  unfold jacobiApply
  have hne : (P.invDiag.length != rhs.length) = false := by simp [hlenEq]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨jacobiApplyList P.invDiag rhs, rfl, ?_, ?_⟩
  · rw [jacobiApplyList_length P.invDiag rhs hlenEq, hlenP]
  · intro r hr
    have hrP : r < P.invDiag.length := by omega
    rw [jacobiApplyList_ratAt P.invDiag rhs r hlenEq hrP]
    have ⟨hnzr, _, hrat, _⟩ := hdiagP r hr
    rw [hrat, hdiagMul r hr]
    exact ⟨hnzr, RatVal.mul_invOfInt_scaled_equiv (denseDiag A r) (intAt x r)⟩

/-- **Theorem 16 (`codex_l7_l8_monotone_jacobi_master_sound`)**:
    Master CODEX L7/L8 soundness theorem: if `jacobiBuild A = .ok P`, then
    (1) `A` satisfies the full L7 monotone CSR invariant (`CsrValid A`),
    (2) `A` is square (`A.rows = A.cols`),
    (3) single-pass Jacobi extraction takes at most `A.rows + A.values.length` steps (`O(n + nnz)`),
    (4) every diagonal entry `A_{r,r} = csrSpMvRow A r (basisVec r)` is non-zero and
        `P.invDiag[r] = 1 / A_{r,r}`, and
    (5) `jacobiApply P` exactly inverts diagonal scaling `D_A · x`. -/
theorem codex_l7_l8_monotone_jacobi_master_sound {A : CsrMat} {P : JacobiPrecond}
    (hok : jacobiBuild A = JacobiBuildResult.ok P) :
    CsrValid A ∧
    A.rows = A.cols ∧
    jacobiPassSteps A ≤ A.rows + A.values.length ∧
    P.invDiag.length = A.rows ∧
    (∀ r, r < A.rows →
      denseDiag A r = csrSpMvRow A r (basisVec r) ∧
      denseDiag A r ≠ 0 ∧
      ratAt P.invDiag r = RatVal.invOfInt (denseDiag A r)) ∧
    (∀ (x rhs : List Int),
      x.length = A.rows → rhs.length = A.rows →
      (∀ r, r < A.rows → intAt rhs r = denseDiag A r * intAt x r) →
      ∃ y, jacobiApply P rhs = JacobiApplyResult.ok y ∧
        y.length = A.rows ∧
        ∀ r, r < A.rows → RatVal.equiv (ratAt y r) (RatVal.ofInt (intAt x r))) := by
  have ⟨hvalid, hsq, hlenP, hdiagP⟩ := jacobiBuild_ok_eq_denseDiag_inv hok
  refine ⟨hvalid, hsq, jacobiPassSteps_linear_bound hvalid, hlenP, ?_, ?_⟩
  · intro r hr
    have ⟨hnz, _, hrat, _⟩ := hdiagP r hr
    exact ⟨(csrSpMvRow_basisVec_eq_denseDiag A r).symm, hnz, hrat⟩
  · intro x rhs hx hrhs hmul
    have ⟨y, happ, hlenY, heqY⟩ :=
      jacobiApply_inverts_denseDiag_scaling hok x rhs hx hrhs hmul
    exact ⟨y, happ, hlenY, fun r hr => (heqY r hr).2⟩

-- ============================================================================
-- Section 7: Positive Witness & 4 Negative-Control Counterexample Theorems
-- ============================================================================

/-- Concrete valid 3×3 SPD sparse matrix:
    `[[4, -1, 0], [-1, 5, -1], [0, -1, 6]]`. -/
def matPos3x3 : CsrMat :=
  { rows   := 3
    cols   := 3
    rowPtr := [0, 2, 5, 7]
    colIdx := [0, 1, 0, 1, 2, 1, 2]
    values := [4, -1, -1, 5, -1, -1, 6] }

/-- **Witness (`witness_pos_3x3_sparse_spd`)**:
    Validates `matPos3x3`, extracts `invDiag = [1/4, 1/5, 1/6]`, verifies step count `≤ 3 + 7`,
    and confirms `jacobiApply` recovers `[3, -2, 5]` from `[12, -10, 30]`. -/
theorem witness_pos_3x3_sparse_spd :
    csrValidBool matPos3x3 = true ∧
    jacobiPassSteps matPos3x3 ≤ matPos3x3.rows + matPos3x3.values.length ∧
    jacobiBuild matPos3x3 =
      JacobiBuildResult.ok ⟨[RatVal.invOfInt 4, RatVal.invOfInt 5, RatVal.invOfInt 6]⟩ ∧
    jacobiApply ⟨[RatVal.invOfInt 4, RatVal.invOfInt 5, RatVal.invOfInt 6]⟩ [12, -10, 30] =
      JacobiApplyResult.ok [⟨12, 4⟩, ⟨-10, 5⟩, ⟨30, 6⟩] := by
  decide

/-- Negative Control 1: non-monotone `rowPtr = [0, 2, 1, 2]`. -/
def matNegNonMonotoneRowPtr : CsrMat :=
  { rows   := 3
    cols   := 3
    rowPtr := [0, 2, 1, 2]
    colIdx := [0, 1]
    values := [4, 5] }

/-- **Negative Control 1 (`neg_control_1_nonmonotone_rowPtr`)**:
    Header checks alone pass (`rowPtr.length = 4`, `rowPtr[0] = 0`, `rowPtr[3] = 2`),
    yet non-monotone `rowPtr[1] = 2 > 1 = rowPtr[2]` is rejected by `csrValidBool` and
    `jacobiBuild` fails closed with `.invalidFormat`. -/
theorem neg_control_1_nonmonotone_rowPtr :
    headerValidBool matNegNonMonotoneRowPtr = true ∧
    csrValidBool matNegNonMonotoneRowPtr = false ∧
    ¬ CsrValid matNegNonMonotoneRowPtr ∧
    jacobiBuild matNegNonMonotoneRowPtr = JacobiBuildResult.err JacobiErr.invalidFormat := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro hv
  have h := (csrValidBool_eq_true_iff matNegNonMonotoneRowPtr).2 hv
  have hf : csrValidBool matNegNonMonotoneRowPtr = false := by decide
  rw [hf] at h; cases h

/-- Negative Control 2: unsorted columns `[2, 0]` in row 0. -/
def matNegUnsortedCols : CsrMat :=
  { rows   := 3
    cols   := 3
    rowPtr := [0, 2, 3, 4]
    colIdx := [2, 0, 1, 2]
    values := [9, 7, 5, 6] }

/-- **Negative Control 2 (`neg_control_2_unsorted_cols_breaks_early_exit_diag`)**:
    If strict column ordering is weakened, the early-exit diagonal scan breaks at `col = 2 > 0`
    and returns `0`, silently disagreeing with the true dense diagonal `denseDiag = 7`.
    CODEX L7 rejects `matNegUnsortedCols` (`csrValidBool = false`, `.invalidFormat`). -/
theorem neg_control_2_unsorted_cols_breaks_early_exit_diag :
    scanRowDiag matNegUnsortedCols 0 = 0 ∧
    denseDiag matNegUnsortedCols 0 = 7 ∧
    scanRowDiag matNegUnsortedCols 0 ≠ denseDiag matNegUnsortedCols 0 ∧
    csrValidBool matNegUnsortedCols = false ∧
    jacobiBuild matNegUnsortedCols = JacobiBuildResult.err JacobiErr.invalidFormat := by
  decide

/-- Negative Control 3: duplicate column index `[0, 0]` in row 0. -/
def matNegDuplicateCols : CsrMat :=
  { rows   := 2
    cols   := 2
    rowPtr := [0, 2, 3]
    colIdx := [0, 0, 1]
    values := [3, 4, 5] }

/-- **Negative Control 3 (`neg_control_3_duplicate_cols_breaks_diag_equivalence`)**:
    If strictly increasing (`<`) is weakened to non-decreasing (`≤`), duplicate diagonal
    column `[0, 0]` with values `[3, 4]` causes `scanRowDiag` to overwrite (`4`) rather than
    sum (`7 = denseDiag`). CODEX L7 rejects `matNegDuplicateCols` (`csrValidBool = false`,
    `.invalidFormat`). -/
theorem neg_control_3_duplicate_cols_breaks_diag_equivalence :
    scanRowDiag matNegDuplicateCols 0 = 4 ∧
    denseDiag matNegDuplicateCols 0 = 7 ∧
    scanRowDiag matNegDuplicateCols 0 ≠ denseDiag matNegDuplicateCols 0 ∧
    csrValidBool matNegDuplicateCols = false ∧
    jacobiBuild matNegDuplicateCols = JacobiBuildResult.err JacobiErr.invalidFormat := by
  decide

/-- Negative Control 4: valid 2×2 CSR matrix with zero (absent) diagonal entry at row 1. -/
def matNegZeroDiag : CsrMat :=
  { rows   := 2
    cols   := 2
    rowPtr := [0, 1, 2]
    colIdx := [0, 0]
    values := [4, 2] }

/-- **Negative Control 4 (`neg_control_4_valid_csr_zero_diag_rejected`)**:
    Even when `CsrValid` and `rows = cols` hold, an absent/zero diagonal (`denseDiag = 0`
    at row 1) causes `jacobiBuild` to fail closed with `.zeroDiagonal`. -/
theorem neg_control_4_valid_csr_zero_diag_rejected :
    csrValidBool matNegZeroDiag = true ∧
    denseDiag matNegZeroDiag 1 = 0 ∧
    jacobiBuild matNegZeroDiag = JacobiBuildResult.err JacobiErr.zeroDiagonal := by
  decide

end ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound

-- ============================================================================
-- Section 8: Kernel Axiom Audits (`#guard_msgs in #print axioms`)
-- ============================================================================

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.csrValidBool_eq_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.csrValidBool_eq_true_iff

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.scanRowDiag_eq_denseDiag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.scanRowDiag_eq_denseDiag

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.scanRowDiag_eq_csrSpMvRow_basisVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.scanRowDiag_eq_csrSpMvRow_basisVec

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.jacobiPassSteps_linear_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.jacobiPassSteps_linear_bound

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.jacobiBuild_ok_eq_denseDiag_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.jacobiBuild_ok_eq_denseDiag_inv

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.jacobiApply_inverts_denseDiag_scaling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.jacobiApply_inverts_denseDiag_scaling

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.codex_l7_l8_monotone_jacobi_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.codex_l7_l8_monotone_jacobi_master_sound

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.witness_pos_3x3_sparse_spd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.witness_pos_3x3_sparse_spd

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.neg_control_1_nonmonotone_rowPtr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.neg_control_1_nonmonotone_rowPtr

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.neg_control_2_unsorted_cols_breaks_early_exit_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.neg_control_2_unsorted_cols_breaks_early_exit_diag

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.neg_control_3_duplicate_cols_breaks_diag_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.neg_control_3_duplicate_cols_breaks_diag_equivalence

/-- info: 'ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.neg_control_4_valid_csr_zero_diag_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexL7L8SparseCsrMonotoneJacobiSound.neg_control_4_valid_csr_zero_diag_rejected
