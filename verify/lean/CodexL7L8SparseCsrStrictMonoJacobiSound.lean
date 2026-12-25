/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex L7 & L8 — CSR/CSC Strict Minor-Index Monotonicity (Binary Search vs.
  Linear Matrix-Vector Lookup Equivalence) and Single-Pass O(nnz + n) Diagonal
  Jacobi Preconditioning Soundness & Error-Class Separation

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexL7L8SparseCsrStrictMonoJacobiSound.lean

  Source References:
    - L7: zed/lib/math/sparse_csr_helpers.zed (`ptrs_valid`, strict ascending minor indices)
          zed/lib/math/sparse_csr.zed (`csr_valid`, `csc_valid`, `csr_get`, `csr_spmv`)
    - L8: zed/lib/math/sparse_csr_helpers.zed (`jacobi_inv_diag_raw`, single-pass O(nnz + n))
          zed/lib/math/sparse_csr.zed (`jacobi_build`, `jacobi_apply`)
    - RTG: zed/lib/math/tests/sparse_csr_audit_l7_l8_rtg_tests.zed

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`)
  formalization with positive soundness/preservation theorems and negative-control
  counterexample/impossibility theorems across both L7 and L8.
-/

namespace ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound

/-! ============================================================================
    PRELIMINARIES: DECIDABLE EXCEPT & EXACT RATIONAL ARITHMETIC (QVal)
    ============================================================================ -/

/-- Decidable equality on `Except` for kernel-checked `decide` witnesses. -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error e1, .error e2 =>
    match decEq e1 e2 with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .ok a1, .ok a2 =>
    match decEq a1 a2 with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-- Exact rational number `num / den` with positive natural denominator `den > 0`. -/
structure QVal where
  num : Int
  den : Nat
  denPos : 0 < den
  deriving DecidableEq, Repr

namespace QVal

def zero : QVal := ⟨0, 1, by omega⟩
def one : QVal := ⟨1, 1, by omega⟩
def ofInt (n : Int) : QVal := ⟨n, 1, by omega⟩
def mkPos (n : Int) (d : Nat) (hd : 0 < d) : QVal := ⟨n, d, hd⟩

def add (a b : QVal) : QVal :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.denPos b.denPos⟩

def mul (a b : QVal) : QVal :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

def abs (a : QVal) : QVal := ⟨(a.num.natAbs : Int), a.den, a.denPos⟩

/-- Exact reciprocal for nonzero rationals; returns `zero` if `a.num = 0`. -/
def inv (a : QVal) : QVal :=
  if h : a.num = 0 then
    zero
  else if a.num > 0 then
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

/-- Semantic rational equality: `a.num * b.den = b.num * a.den`. -/
def equiv (a b : QVal) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

instance (a b : QVal) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

/-- Semantic rational ordering: `a.num * b.den ≤ b.num * a.den`. -/
def le (a b : QVal) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def leBool (a b : QVal) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

theorem leBool_iff (a b : QVal) : leBool a b = true ↔ le a b := by
  simp [leBool, le]

theorem equiv_refl (a : QVal) : equiv a a := rfl
theorem equiv_symm {a b : QVal} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : QVal} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hbPos : (b.den : Int) ≠ 0 := by have := b.denPos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hbPos h1

theorem add_zero_equiv (a : QVal) : equiv (add a zero) a := by
  simp [equiv, add, zero]

theorem zero_add_equiv (a : QVal) : equiv (add zero a) a := by
  simp [equiv, add, zero]

theorem mul_zero_equiv (a : QVal) : equiv (mul zero a) zero := by
  simp [equiv, mul, zero]

theorem add_congr {a1 a2 b1 b2 : QVal} (ha : equiv a1 a2) (hb : equiv b1 b2) :
    equiv (add a1 b1) (add a2 b2) := by
  unfold equiv add at *
  simp only [Int.natCast_mul]
  grind

theorem mul_inv_self {a : QVal} (h : a.num ≠ 0) : equiv (mul (inv a) a) one := by
  unfold equiv mul inv one
  simp only [h, ↓reduceDIte]
  by_cases hpos : a.num > 0
  · simp only [hpos, ↓reduceIte, Int.natCast_mul]
    have hna : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (by omega)
    rw [hna]; grind
  · simp only [hpos, ↓reduceIte, Int.natCast_mul]
    have hna : (a.num.natAbs : Int) = -a.num := by omega
    rw [hna]; grind

theorem abs_congr {a b : QVal} (h : equiv a b) : equiv (abs a) (abs b) := by
  unfold equiv at h ⊢
  unfold abs
  have habs : (a.num * (b.den : Int)).natAbs = (b.num * (a.den : Int)).natAbs := by rw [h]
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
  dsimp only
  exact_mod_cast habs

theorem le_of_equiv_left {a b c : QVal} (hab : equiv a b) (hbc : le b c) : le a c := by
  unfold le at hbc ⊢
  unfold equiv at hab
  have hdenPos : (b.den : Int) > 0 := by have := b.denPos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
            Int.mul_le_mul_of_nonneg_right hbc (Int.natCast_nonneg _)
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.le_of_mul_le_mul_right hmul hdenPos

theorem mul_congr_right {a b c : QVal} (h : equiv b c) : equiv (mul a b) (mul a c) := by
  unfold equiv at h ⊢
  unfold mul
  simp only [Int.natCast_mul]
  grind

theorem add_mul_distrib (u v w : QVal) :
    equiv (add (mul u w) (mul v w)) (mul (add u v) w) := by
  unfold equiv add mul
  simp only [Int.natCast_mul]
  grind

theorem inv_mul_cancel {a b x : QVal} (h : equiv (mul a b) one) : equiv (mul a (mul b x)) x := by
  unfold equiv mul at h ⊢
  unfold one at h
  simp only [Int.natCast_mul] at h ⊢
  grind

end QVal

/-! ============================================================================
    PART 1 (CODEX L7): CSR / CSC STRUCTURAL VALIDITY & STRICT MONOTONICITY
    ============================================================================ -/

/-- Compressed Sparse Row (CSR) matrix parameterized by value type `α`. -/
structure CsrMat (α : Type) where
  rows : Nat
  cols : Nat
  rowPtr : List Nat
  colIdx : List Int
  values : List α
  deriving DecidableEq, Repr

/-- Compressed Sparse Column (CSC) matrix parameterized by value type `α`. -/
structure CscMat (α : Type) where
  rows : Nat
  cols : Nat
  colPtr : List Nat
  rowIdx : List Int
  values : List α
  deriving DecidableEq, Repr

/-- Strictly increasing predicate on slice `[lo, hi)` of an index list `idx`. -/
def StrictAscRange (idx : List Int) (lo hi : Nat) : Prop :=
  ∀ i j (hi_i : i < idx.length) (hi_j : j < idx.length),
    lo ≤ i → i < j → j < hi → idx[i] < idx[j]

/-- Every element in slice `[lo, hi)` lies in `[0, minor)`. -/
def InBoundsRange (idx : List Int) (lo hi minor : Nat) : Prop :=
  ∀ k (hk : k < idx.length), lo ≤ k → k < hi → 0 ≤ idx[k] ∧ idx[k] < (minor : Int)

/-- Structurally recursive validator for `count` consecutive elements starting at `k`,
    matching `ptrs_valid` in `zed/lib/math/sparse_csr_helpers.zed` (`prev` starts at `-1`). -/
def sliceStrictMonoAux (idx : List Int) (minor : Nat) : Nat → Nat → Int → Bool
  | 0, _, _ => true
  | count + 1, k, prev =>
    match idx[k]? with
    | none => false
    | some c =>
      if prev < c && c < (minor : Int) then
        sliceStrictMonoAux idx minor count (k + 1) c
      else
        false

def sliceStrictMonoFrom (idx : List Int) (lo hi : Nat) (prev : Int) (minor : Nat) : Bool :=
  sliceStrictMonoAux idx minor (hi - lo) lo prev

/-- Header check shared by CSR and CSC: `ptr.length = major + 1`, `idx.length = vals.length`,
    `ptr[0] = 0`, `ptr[major] = idx.length`. -/
def headerValid {α : Type} (major : Nat) (ptr : List Nat) (idx : List Int) (vals : List α) : Bool :=
  decide (ptr.length = major + 1) &&
  decide (idx.length = vals.length) &&
  match ptr[0]?, ptr[major]? with
  | some p0, some pn => decide (p0 = 0) && decide (pn = idx.length)
  | _, _ => false

/-- Structurally recursive per-major-slice structural validation loop. -/
def ptrsValidAux (minor : Nat) (ptr : List Nat) (idx : List Int) : Nat → Nat → Bool
  | 0, _ => true
  | count + 1, i =>
    match ptr[i]?, ptr[i + 1]? with
    | some lo, some hi =>
      if lo ≤ hi && hi ≤ idx.length && sliceStrictMonoFrom idx lo hi (-1) minor then
        ptrsValidAux minor ptr idx count (i + 1)
      else
        false
    | _, _ => false

/-- Complete CSR/CSC structural validator matching `ptrs_valid` in `sparse_csr_helpers.zed`. -/
def ptrsValid {α : Type} (major minor : Nat) (ptr : List Nat) (idx : List Int) (vals : List α) : Bool :=
  headerValid major ptr idx vals && ptrsValidAux minor ptr idx major 0

/-- CSR structural validity predicate (`csr_valid`). -/
def csrValid {α : Type} (a : CsrMat α) : Bool :=
  ptrsValid a.rows a.cols a.rowPtr a.colIdx a.values

/-- CSC structural validity predicate (`csc_valid`). -/
def cscValid {α : Type} (a : CscMat α) : Bool :=
  ptrsValid a.cols a.rows a.colPtr a.rowIdx a.values

/-- View a CSC matrix as its transpose CSR matrix (duality between CSR and CSC). -/
def cscAsCsr {α : Type} (a : CscMat α) : CsrMat α :=
  ⟨a.cols, a.rows, a.colPtr, a.rowIdx, a.values⟩

/-- Theorem 1 (CSR/CSC Duality): CSC validity is definitionally identical to CSR validity of
    the transposed view. -/
theorem cscValid_iff_csrValid_transpose {α : Type} (a : CscMat α) :
    cscValid a = csrValid (cscAsCsr a) := rfl

/-- Helper: empty slice `[lo, lo)` always passes `sliceStrictMonoFrom`. -/
theorem sliceStrictMonoFrom_empty (idx : List Int) (lo : Nat) (prev : Int) (minor : Nat) :
    sliceStrictMonoFrom idx lo lo prev minor = true := by
  simp [sliceStrictMonoFrom, sliceStrictMonoAux]

theorem sliceStrictMonoAux_sound (idx : List Int) (minor : Nat) :
    ∀ count k prev,
      sliceStrictMonoAux idx minor count k prev = true →
      (∀ m (hm : m < idx.length), k ≤ m → m < k + count → prev < idx[m] ∧ idx[m] < (minor : Int)) ∧
      StrictAscRange idx k (k + count) := by
  intro count
  induction count with
  | zero =>
    intro k prev _
    refine ⟨fun m _ h1 h2 => by omega, fun i j _ _ h1 hij h2 => by omega⟩
  | succ c ih =>
    intro k prev hok
    unfold sliceStrictMonoAux at hok
    cases hget : idx[k]? with
    | none => simp [hget] at hok
    | some v =>
      simp only [hget] at hok
      have hkLen : k < idx.length := by
        by_cases hlt : k < idx.length
        · exact hlt
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget
          cases hget
      have hvk : idx[k] = v := by
        rw [List.getElem?_eq_getElem hkLen] at hget
        exact Option.some.inj hget
      split at hok
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hgt, hltM⟩
        have ⟨ihB, ihA⟩ := ih (k + 1) v hok
        refine ⟨?_, ?_⟩
        · intro m hm h1 h2
          by_cases heq : m = k
          · subst heq; rw [hvk]; exact ⟨hgt, hltM⟩
          · have ⟨hb1, hb2⟩ := ihB m hm (by omega) (by omega)
            exact ⟨Int.lt_trans hgt hb1, hb2⟩
        · intro i j hi_i hi_j h1 hij h2
          by_cases heq : i = k
          · subst heq; rw [hvk]; exact (ihB j hi_j (by omega) (by omega)).1
          · exact ihA i j hi_i hi_j (by omega) hij (by omega)
      · simp at hok

theorem sliceStrictMonoAux_complete (idx : List Int) (minor : Nat) :
    ∀ count k prev,
      k + count ≤ idx.length →
      (∀ m (hm : m < idx.length), k ≤ m → m < k + count → prev < idx[m] ∧ idx[m] < (minor : Int)) →
      StrictAscRange idx k (k + count) →
      sliceStrictMonoAux idx minor count k prev = true := by
  intro count
  induction count with
  | zero => intro _ _ _ _ _; rfl
  | succ c ih =>
    intro k prev hLen hB hAsc
    unfold sliceStrictMonoAux
    have hkLen : k < idx.length := by omega
    rw [List.getElem?_eq_getElem hkLen]
    have ⟨hgt, hltM⟩ := hB k hkLen (Nat.le_refl k) (by omega)
    have hcond : (decide (prev < idx[k]) && decide (idx[k] < (minor : Int))) = true := by
      simp [hgt, hltM]
    simp only [hcond, ↓reduceIte]
    apply ih (k + 1) idx[k] (by omega)
    · intro m hm h1 h2
      exact ⟨hAsc k m hkLen hm (Nat.le_refl k) (by omega) (by omega),
             (hB m hm (by omega) (by omega)).2⟩
    · intro i j hi_i hi_j h1 hij h2
      exact hAsc i j hi_i hi_j (by omega) hij (by omega)

/-- Theorem 2 (Slice Validator Equivalence): For `lo ≤ hi ≤ idx.length`,
    `sliceStrictMonoFrom idx lo hi (-1) minor = true` iff all entries in `[lo, hi)` are in
    `[0, minor)` and strictly ascending. -/
theorem sliceStrictMono_iff (idx : List Int) (lo hi minor : Nat)
    (hle : lo ≤ hi) (hLen : hi ≤ idx.length) :
    sliceStrictMonoFrom idx lo hi (-1) minor = true ↔
    (InBoundsRange idx lo hi minor ∧ StrictAscRange idx lo hi) := by
  unfold sliceStrictMonoFrom
  have hadd : lo + (hi - lo) = hi := by omega
  constructor
  · intro h
    have ⟨hb, hasc⟩ := sliceStrictMonoAux_sound idx minor (hi - lo) lo (-1) h
    rw [hadd] at hb hasc
    refine ⟨?_, hasc⟩
    intro k hk h1 h2
    have ⟨b1, b2⟩ := hb k hk h1 h2
    exact ⟨by omega, b2⟩
  · rintro ⟨hb, hasc⟩
    apply sliceStrictMonoAux_complete idx minor (hi - lo) lo (-1) (by omega)
    · intro m hm h1 h2
      have ⟨b1, b2⟩ := hb m hm h1 (by omega)
      exact ⟨by omega, b2⟩
    · intro i j hi_i hi_j h1 hij h2
      exact hasc i j hi_i hi_j h1 hij (by omega)

theorem ptrsValidAux_sound (minor : Nat) (ptr : List Nat) (idx : List Int) :
    ∀ count i,
      ptrsValidAux minor ptr idx count i = true →
      ∀ r, i ≤ r → r < i + count →
        ∃ lo hi, ptr[r]? = some lo ∧ ptr[r + 1]? = some hi ∧
          lo ≤ hi ∧ hi ≤ idx.length ∧
          InBoundsRange idx lo hi minor ∧ StrictAscRange idx lo hi := by
  intro count
  induction count with
  | zero => intro i _ r h1 h2; omega
  | succ c ih =>
    intro i hok
    unfold ptrsValidAux at hok
    cases hp0 : ptr[i]? with
    | none => simp [hp0] at hok
    | some lo =>
      cases hp1 : ptr[i + 1]? with
      | none => simp [hp0, hp1] at hok
      | some hi =>
        simp only [hp0, hp1] at hok
        split at hok
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨hle, hhiLen⟩, hslice⟩
          have ⟨hInb, hAsc⟩ := (sliceStrictMono_iff idx lo hi minor hle hhiLen).mp hslice
          intro r h1 h2
          by_cases heq : r = i
          · subst heq; exact ⟨lo, hi, hp0, hp1, hle, hhiLen, hInb, hAsc⟩
          · exact ih (i + 1) hok r (by omega) (by omega)
        · simp at hok

theorem ptrsValidAux_complete (minor : Nat) (ptr : List Nat) (idx : List Int) :
    ∀ count i,
      (∀ r, i ≤ r → r < i + count →
        ∃ lo hi, ptr[r]? = some lo ∧ ptr[r + 1]? = some hi ∧
          lo ≤ hi ∧ hi ≤ idx.length ∧
          InBoundsRange idx lo hi minor ∧ StrictAscRange idx lo hi) →
      ptrsValidAux minor ptr idx count i = true := by
  intro count
  induction count with
  | zero => intro _ _; rfl
  | succ c ih =>
    intro i hall
    unfold ptrsValidAux
    have ⟨lo, hi, hp0, hp1, hle, hhiLen, hInb, hAsc⟩ := hall i (Nat.le_refl i) (by omega)
    rw [hp0, hp1]
    have hslice := (sliceStrictMono_iff idx lo hi minor hle hhiLen).mpr ⟨hInb, hAsc⟩
    have hcond : (decide (lo ≤ hi) && decide (hi ≤ idx.length) &&
        sliceStrictMonoFrom idx lo hi (-1) minor) = true := by
      simp [hle, hhiLen, hslice]
    simp only [hcond, ↓reduceIte]
    exact ih (i + 1) (fun r h1 h2 => hall r (by omega) (by omega))

/-- Theorem 3 (CSR Validity Characterization): `csrValid a = true` iff the CSR header is valid
    and every row slice `[rowPtr[r], rowPtr[r+1])` is monotonic, in-bounds, and strictly ascending. -/
theorem csrValid_iff {α : Type} (a : CsrMat α) :
    csrValid a = true ↔
    (headerValid a.rows a.rowPtr a.colIdx a.values = true ∧
     ∀ r, r < a.rows →
       ∃ lo hi, a.rowPtr[r]? = some lo ∧ a.rowPtr[r + 1]? = some hi ∧
         lo ≤ hi ∧ hi ≤ a.colIdx.length ∧
         InBoundsRange a.colIdx lo hi a.cols ∧ StrictAscRange a.colIdx lo hi) := by
  unfold csrValid ptrsValid
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hh, hl⟩
    refine ⟨hh, fun r hr => ptrsValidAux_sound a.cols a.rowPtr a.colIdx a.rows 0 hl r (Nat.zero_le r) (by omega)⟩
  · rintro ⟨hh, hall⟩
    refine ⟨hh, ptrsValidAux_complete a.cols a.rowPtr a.colIdx a.rows 0 (fun r _ hr => hall r (by omega))⟩

/-- Theorem 4 (No Duplicate Columns in Valid CSR): Distinct positions within the same valid row
    slice always carry distinct column indices. -/
theorem csrValid_no_duplicates {α : Type} {a : CsrMat α} (hv : csrValid a = true)
    {r lo hi i j : Nat} (hr : r < a.rows)
    (hlo : a.rowPtr[r]? = some lo) (hhi : a.rowPtr[r + 1]? = some hi)
    (hi_i : i < a.colIdx.length) (hi_j : j < a.colIdx.length)
    (h1 : lo ≤ i) (h2 : i < hi) (h3 : lo ≤ j) (h4 : j < hi)
    (heq : a.colIdx[i] = a.colIdx[j]) : i = j := by
  have ⟨_, hall⟩ := (csrValid_iff a).mp hv
  rcases hall r hr with ⟨lo', hi', hlo', hhi', _, _, _, hAsc⟩
  rw [hlo] at hlo'; cases hlo'
  rw [hhi] at hhi'; cases hhi'
  by_cases heqij : i = j
  · exact heqij
  · rcases Nat.lt_or_gt_of_ne heqij with hlt | hgt
    · have := hAsc i j hi_i hi_j h1 hlt h4; omega
    · have := hAsc j i hi_j hi_i h3 hgt h2; omega

/-! ============================================================================
    PART 2 (CODEX L7 CORE): BINARY SEARCH VS. LINEAR MATRIX-VECTOR LOOKUP IFF
    ============================================================================ -/

/-- Structurally recursive midpoint binary search on `[lo, hi)` with fuel `fuel`. -/
def binSearchIdxAux (idx : List Int) (target : Int) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match idx[mid]? with
      | none => none
      | some c =>
        if c = target then
          some mid
        else if target < c then
          binSearchIdxAux idx target fuel lo mid
        else
          binSearchIdxAux idx target fuel (mid + 1) hi
    else
      none

/-- Standard midpoint binary search on slice `[lo, hi)` of `idx`. -/
def binSearchIdx (idx : List Int) (lo hi : Nat) (target : Int) : Option Nat :=
  binSearchIdxAux idx target (hi - lo) lo hi

/-- Binary-search value lookup on slice `[lo, hi)` returning `0` when absent. -/
def binSearchLookup (idx : List Int) (vals : List Int) (lo hi : Nat) (target : Int) : Int :=
  match binSearchIdx idx lo hi target with
  | none => 0
  | some k => vals.getD k 0

/-- Structurally recursive linear sum lookup over `count` elements starting at `lo`. -/
def linearSumAux (idx vals : List Int) (target : Int) : Nat → Nat → Int
  | 0, _ => 0
  | count + 1, lo =>
    let contrib := if idx.getD lo (-1) = target then vals.getD lo 0 else 0
    contrib + linearSumAux idx vals target count (lo + 1)

/-- Linear sum lookup on slice `[lo, hi)` accumulating every matching entry (matching SpMV semantics). -/
def linearSumLookup (idx vals : List Int) (lo hi : Nat) (target : Int) : Int :=
  linearSumAux idx vals target (hi - lo) lo

/-- Structurally recursive linear row dot product `(A x)[r]` over `count` elements starting at `lo`. -/
def csrRowDotAux (idx vals x : List Int) : Nat → Nat → Int
  | 0, _ => 0
  | count + 1, lo =>
    let c := idx.getD lo (-1)
    let xv := if 0 ≤ c then x.getD c.toNat 0 else 0
    vals.getD lo 0 * xv + csrRowDotAux idx vals x count (lo + 1)

def csrRowDot (idx vals x : List Int) (lo hi : Nat) : Int :=
  csrRowDotAux idx vals x (hi - lo) lo

/-- Basis vector `e_col` of length `n`: `1` at `col`, `0` elsewhere. -/
def basisVec (n col : Nat) : List Int :=
  List.ofFn (fun i : Fin n => if i.val = col then (1 : Int) else 0)

theorem basisVec_getD (n col k : Nat) (hcol : col < n) :
    (basisVec n col).getD k 0 = if k = col then 1 else 0 := by
  unfold basisVec List.getD
  by_cases hk : k < n
  · rw [List.getElem?_eq_getElem (by simp [hk])]
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    have hne : k ≠ col := by omega
    simp [hne]

theorem csrRowDotAux_basisVec (idx vals : List Int) (cols col : Nat) (hcol : col < cols) :
    ∀ count lo,
      lo + count ≤ idx.length →
      InBoundsRange idx lo (lo + count) cols →
      csrRowDotAux idx vals (basisVec cols col) count lo =
      linearSumAux idx vals (col : Int) count lo := by
  intro count
  induction count with
  | zero => intro _ _ _; rfl
  | succ c ih =>
    intro lo hLen hInb
    unfold csrRowDotAux linearSumAux
    have hloLen : lo < idx.length := by omega
    have hget : idx.getD lo (-1) = idx[lo] := by
      unfold List.getD; rw [List.getElem?_eq_getElem hloLen]; rfl
    have ⟨hnonneg, _⟩ := hInb lo hloLen (Nat.le_refl lo) (by omega)
    have hih := ih (lo + 1) (by omega) (fun k hk h1 h2 => hInb k hk (by omega) (by omega))
    rw [hih, hget]
    simp only [hnonneg, ↓reduceIte, basisVec_getD cols col idx[lo].toNat hcol]
    have heqIff : idx[lo].toNat = col ↔ idx[lo] = (col : Int) := by omega
    by_cases hc : idx[lo] = (col : Int)
    · simp [hc]
    · have hc' : idx[lo].toNat ≠ col := fun h => hc (heqIff.mp h)
      simp [hc, hc']

/-- Theorem 5 (SpMV Basis-Vector Reduction): For any in-bounds row slice `[lo, hi)`, the linear
    SpMV dot product against basis vector `e_col` equals `linearSumLookup idx vals lo hi col`. -/
theorem csrRowDot_basisVec_eq_linearSumLookup (idx vals : List Int) (cols lo hi col : Nat)
    (hle : lo ≤ hi) (hLen : hi ≤ idx.length) (hcol : col < cols)
    (hInb : InBoundsRange idx lo hi cols) :
    csrRowDot idx vals (basisVec cols col) lo hi = linearSumLookup idx vals lo hi (col : Int) := by
  unfold csrRowDot linearSumLookup
  apply csrRowDotAux_basisVec idx vals cols col hcol (hi - lo) lo (by omega)
  intro k hk h1 h2
  exact hInb k hk h1 (by omega)

theorem binSearchIdxAux_sound (idx : List Int) (target : Int) :
    ∀ fuel lo hi {k : Nat},
      binSearchIdxAux idx target fuel lo hi = some k →
      lo ≤ k ∧ k < hi ∧ ∃ (hk : k < idx.length), idx[k] = target := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ f ih =>
    intro lo hi k h
    unfold binSearchIdxAux at h
    split at h
    · rename_i hlt
      let mid := (lo + hi) / 2
      have hmidLo : lo ≤ mid := by omega
      have hmidHi : mid < hi := by omega
      cases hget : idx[mid]? with
      | none => simp [mid, hget] at h
      | some c =>
        simp only [mid, hget] at h
        have hmidLen : mid < idx.length := by
          by_cases hltm : mid < idx.length
          · exact hltm
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hltm)] at hget
            cases hget
        have hcm : idx[mid] = c := by
          rw [List.getElem?_eq_getElem hmidLen] at hget
          exact Option.some.inj hget
        split at h
        · rename_i heq
          cases h
          exact ⟨hmidLo, hmidHi, hmidLen, by rw [hcm, heq]⟩
        · split at h
          · have ⟨h1, h2, h3⟩ := ih lo mid h
            exact ⟨h1, Nat.lt_trans h2 hmidHi, h3⟩
          · have ⟨h1, h2, h3⟩ := ih (mid + 1) hi h
            exact ⟨by omega, h2, h3⟩
    · cases h

/-- Theorem 6 (Binary Search Soundness): If `binSearchIdx idx lo hi target = some k`, then
    `lo ≤ k < hi`, `k < idx.length`, and `idx[k] = target`. -/
theorem binSearchIdx_sound (idx : List Int) (lo hi : Nat) (target : Int) {k : Nat} :
    binSearchIdx idx lo hi target = some k →
    lo ≤ k ∧ k < hi ∧ ∃ (hk : k < idx.length), idx[k] = target :=
  binSearchIdxAux_sound idx target (hi - lo) lo hi

theorem binSearchIdxAux_complete (idx : List Int) :
    ∀ fuel lo hi k,
      hi - lo ≤ fuel → hi ≤ idx.length →
      StrictAscRange idx lo hi →
      lo ≤ k → k < hi → (hk : k < idx.length) →
      binSearchIdxAux idx idx[k] fuel lo hi = some k := by
  intro fuel
  induction fuel with
  | zero => intro lo hi k hf _ _ hlo hhi _; omega
  | succ f ih =>
    intro lo hi k hf hLen hAsc hlo hhi hk
    unfold binSearchIdxAux
    have hlt : lo < hi := by omega
    simp only [hlt, ↓reduceIte]
    let mid := (lo + hi) / 2
    have hmidLo : lo ≤ mid := by omega
    have hmidHi : mid < hi := by omega
    have hmidLen : mid < idx.length := Nat.lt_of_lt_of_le hmidHi hLen
    change (match idx[mid]? with
      | none => none
      | some c =>
        if c = idx[k] then some mid
        else if idx[k] < c then binSearchIdxAux idx idx[k] f lo mid
        else binSearchIdxAux idx idx[k] f (mid + 1) hi) = some k
    rw [List.getElem?_eq_getElem hmidLen]
    by_cases heq : k = mid
    · subst heq; simp
    · rcases Nat.lt_or_gt_of_ne heq with hltM | hgtM
      · have hvalLt : idx[k] < idx[mid] := hAsc k mid hk hmidLen hlo hltM hmidHi
        have hne : idx[mid] ≠ idx[k] := by omega
        simp only [hne, ↓reduceIte, hvalLt]
        exact ih lo mid k (by omega) (by omega)
          (fun i j hi_i hi_j h1 h2 h3 => hAsc i j hi_i hi_j h1 h2 (by omega))
          hlo hltM hk
      · have hvalGt : idx[mid] < idx[k] := hAsc mid k hmidLen hk hmidLo hgtM hhi
        have hne : idx[mid] ≠ idx[k] := by omega
        have hnotLt : ¬ idx[k] < idx[mid] := by omega
        simp only [hne, ↓reduceIte, hnotLt]
        exact ih (mid + 1) hi k (by omega) hLen
          (fun i j hi_i hi_j h1 h2 h3 => hAsc i j hi_i hi_j (by omega) h2 h3)
          (by omega) hhi hk

/-- Theorem 7 (Binary Search Completeness under Strict Monotonicity): If `[lo, hi)` is strictly
    ascending and `lo ≤ k < hi`, then `binSearchIdx idx lo hi idx[k] = some k`. -/
theorem binSearchIdx_complete_of_strictAsc (idx : List Int) (lo hi k : Nat)
    (hLen : hi ≤ idx.length) (hAsc : StrictAscRange idx lo hi)
    (hlo : lo ≤ k) (hhi : k < hi) (hk : k < idx.length) :
    binSearchIdx idx lo hi idx[k] = some k :=
  binSearchIdxAux_complete idx (hi - lo) lo hi k (Nat.le_refl _) hLen hAsc hlo hhi hk

theorem linearSumAux_zero_of_not_mem (idx vals : List Int) (target : Int) :
    ∀ count lo,
      lo + count ≤ idx.length →
      (∀ k (hk : k < idx.length), lo ≤ k → k < lo + count → idx[k] ≠ target) →
      linearSumAux idx vals target count lo = 0 := by
  intro count
  induction count with
  | zero => intro _ _ _; rfl
  | succ c ih =>
    intro lo hLen hNotMem
    unfold linearSumAux
    have hloLen : lo < idx.length := by omega
    have hget : idx.getD lo (-1) = idx[lo] := by
      unfold List.getD; rw [List.getElem?_eq_getElem hloLen]; rfl
    have hne : idx[lo] ≠ target := hNotMem lo hloLen (Nat.le_refl lo) (by omega)
    rw [hget, ih (lo + 1) (by omega) (fun k hk h1 h2 => hNotMem k hk (by omega) (by omega))]
    simp [hne]

theorem linearSumLookup_eq_zero_of_not_mem (idx vals : List Int) (lo hi : Nat) (target : Int)
    (hLen : hi ≤ idx.length)
    (hNotMem : ∀ k (hk : k < idx.length), lo ≤ k → k < hi → idx[k] ≠ target) :
    linearSumLookup idx vals lo hi target = 0 := by
  unfold linearSumLookup
  by_cases hle : lo ≤ hi
  · apply linearSumAux_zero_of_not_mem idx vals target (hi - lo) lo (by omega)
    intro k hk h1 h2; exact hNotMem k hk h1 (by omega)
  · have h0 : hi - lo = 0 := by omega
    rw [h0]; rfl

theorem linearSumAux_unique (idx vals : List Int) (target : Int) :
    ∀ count lo k,
      lo + count ≤ idx.length →
      lo ≤ k → k < lo + count → (hk : k < idx.length) →
      idx[k] = target →
      (∀ m (hm : m < idx.length), lo ≤ m → m < lo + count → m ≠ k → idx[m] ≠ target) →
      linearSumAux idx vals target count lo = vals.getD k 0 := by
  intro count
  induction count with
  | zero => intro lo k _ h1 h2 _ _ _; omega
  | succ c ih =>
    intro lo k hLen hlo hhi hk hAt hUniq
    unfold linearSumAux
    have hloLen : lo < idx.length := by omega
    have hget : idx.getD lo (-1) = idx[lo] := by
      unfold List.getD; rw [List.getElem?_eq_getElem hloLen]; rfl
    rw [hget]
    by_cases heq : lo = k
    · subst heq
      have hrest := linearSumAux_zero_of_not_mem idx vals target c (lo + 1) (by omega)
        (fun m hm h1 h2 => hUniq m hm (by omega) (by omega) (by omega))
      rw [hAt, hrest]; simp
    · have hne : idx[lo] ≠ target := hUniq lo hloLen (Nat.le_refl lo) (by omega) heq
      rw [ih (lo + 1) k (by omega) (by omega) (by omega) hk hAt
          (fun m hm h1 h2 hne' => hUniq m hm (by omega) (by omega) hne')]
      simp [hne]

theorem linearSumLookup_eq_unique (idx vals : List Int) (lo hi k : Nat) (target : Int)
    (hLen : hi ≤ idx.length) (hlo : lo ≤ k) (hhi : k < hi) (hk : k < idx.length)
    (hAt : idx[k] = target)
    (hUniq : ∀ m (hm : m < idx.length), lo ≤ m → m < hi → m ≠ k → idx[m] ≠ target) :
    linearSumLookup idx vals lo hi target = vals.getD k 0 := by
  unfold linearSumLookup
  exact linearSumAux_unique idx vals target (hi - lo) lo k (by omega) hlo (by omega) hk hAt
    (fun m hm h1 h2 hne => hUniq m hm h1 (by omega) hne)

/-- Theorem 8 (Forward Direction of L7): If `[lo, hi)` is strictly ascending, then binary-search
    lookup matches linear sum lookup for every value array and every target index. -/
theorem binSearchLookup_eq_linearSumLookup_of_strictAsc (idx vals : List Int) (lo hi : Nat)
    (target : Int) (hLen : hi ≤ idx.length) (hAsc : StrictAscRange idx lo hi) :
    binSearchLookup idx vals lo hi target = linearSumLookup idx vals lo hi target := by
  unfold binSearchLookup
  cases hbs : binSearchIdx idx lo hi target with
  | some k =>
    have ⟨hlo, hhi, hk, hAt⟩ := binSearchIdx_sound idx lo hi target hbs
    symm
    apply linearSumLookup_eq_unique idx vals lo hi k target hLen hlo hhi hk hAt
    intro m hm h1 h2 hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hAsc m k hm hk h1 hlt hhi; omega
    · have := hAsc k m hk hm hlo hgt h2; omega
  | none =>
    symm
    apply linearSumLookup_eq_zero_of_not_mem idx vals lo hi target hLen
    intro k hk h1 h2 hEq
    have hcomp := binSearchIdx_complete_of_strictAsc idx lo hi k hLen hAsc h1 h2 hk
    rw [hEq] at hcomp
    rw [hcomp] at hbs
    cases hbs

theorem strictAsc_of_binSearchIdxAux_complete (idx : List Int) :
    ∀ fuel lo hi,
      hi - lo ≤ fuel → hi ≤ idx.length →
      (∀ k (hk : k < idx.length), lo ≤ k → k < hi → binSearchIdxAux idx idx[k] fuel lo hi = some k) →
      StrictAscRange idx lo hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hf _ _ i j _ _ h1 hij h2; omega
  | succ f ih =>
    intro lo hi hf hLen hComp
    by_cases hlt : lo < hi
    · let mid := (lo + hi) / 2
      have hmidLo : lo ≤ mid := by omega
      have hmidHi : mid < hi := by omega
      have hmidLen : mid < idx.length := Nat.lt_of_lt_of_le hmidHi hLen
      have hLeft : ∀ k (hk : k < idx.length), lo ≤ k → k < mid →
          idx[k] < idx[mid] ∧ binSearchIdxAux idx idx[k] f lo mid = some k := by
        intro k hk h1 h2
        have hbk := hComp k hk h1 (Nat.lt_trans h2 hmidHi)
        unfold binSearchIdxAux at hbk
        simp only [hlt, ↓reduceIte] at hbk
        change (match idx[mid]? with
          | none => none
          | some c =>
            if c = idx[k] then some mid
            else if idx[k] < c then binSearchIdxAux idx idx[k] f lo mid
            else binSearchIdxAux idx idx[k] f (mid + 1) hi) = some k at hbk
        rw [List.getElem?_eq_getElem hmidLen] at hbk
        by_cases heq : idx[mid] = idx[k]
        · simp only [heq, ↓reduceIte] at hbk
          have : mid = k := Option.some.inj hbk; omega
        · simp only [heq, ↓reduceIte] at hbk
          by_cases hltc : idx[k] < idx[mid]
          · simp only [hltc, ↓reduceIte] at hbk; exact ⟨hltc, hbk⟩
          · simp only [hltc, ↓reduceIte] at hbk
            have ⟨hge, _, _⟩ := binSearchIdxAux_sound idx idx[k] f (mid + 1) hi hbk; omega
      have hRight : ∀ k (hk : k < idx.length), mid < k → k < hi →
          idx[mid] < idx[k] ∧ binSearchIdxAux idx idx[k] f (mid + 1) hi = some k := by
        intro k hk h1 h2
        have hbk := hComp k hk (by omega) h2
        unfold binSearchIdxAux at hbk
        simp only [hlt, ↓reduceIte] at hbk
        change (match idx[mid]? with
          | none => none
          | some c =>
            if c = idx[k] then some mid
            else if idx[k] < c then binSearchIdxAux idx idx[k] f lo mid
            else binSearchIdxAux idx idx[k] f (mid + 1) hi) = some k at hbk
        rw [List.getElem?_eq_getElem hmidLen] at hbk
        by_cases heq : idx[mid] = idx[k]
        · simp only [heq, ↓reduceIte] at hbk
          have : mid = k := Option.some.inj hbk; omega
        · simp only [heq, ↓reduceIte] at hbk
          by_cases hltc : idx[k] < idx[mid]
          · simp only [hltc, ↓reduceIte] at hbk
            have ⟨_, hltm, _⟩ := binSearchIdxAux_sound idx idx[k] f lo mid hbk; omega
          · simp only [hltc, ↓reduceIte] at hbk; exact ⟨by omega, hbk⟩
      have ihLeft := ih lo mid (by omega) (by omega) (fun k hk h1 h2 => (hLeft k hk h1 h2).2)
      have ihRight := ih (mid + 1) hi (by omega) hLen (fun k hk h1 h2 => (hRight k hk (by omega) h2).2)
      intro i j hi_i hi_j h1 hij h2
      by_cases hjm : j < mid
      · exact ihLeft i j hi_i hi_j h1 hij hjm
      · by_cases hjeq : j = mid
        · subst hjeq; exact (hLeft i hi_i h1 hij).1
        · have hjgt : mid < j := by omega
          by_cases him : i < mid
          · exact Int.lt_trans (hLeft i hi_i h1 him).1 (hRight j hi_j hjgt h2).1
          · by_cases hieq : i = mid
            · subst hieq; exact (hRight j hi_j hjgt h2).1
            · exact ihRight i j hi_i hi_j (by omega) hij h2
    · intro i j _ _ h1 hij h2; omega

/-- Theorem 9 (Converse Core — Binary Search Tree Forces Strict Monotonicity):
    If `binSearchIdx` locates every index `k ∈ [lo, hi)` at its exact position `some k`,
    then `[lo, hi)` MUST be strictly ascending. -/
theorem strictAsc_of_binSearchIdx_complete (idx : List Int) (lo hi : Nat)
    (hLen : hi ≤ idx.length)
    (hComp : ∀ k (hk : k < idx.length), lo ≤ k → k < hi → binSearchIdx idx lo hi idx[k] = some k) :
    StrictAscRange idx lo hi :=
  strictAsc_of_binSearchIdxAux_complete idx (hi - lo) lo hi (Nat.le_refl _) hLen hComp

theorem linearSumAux_ones_nonneg (idx : List Int) (target : Int) :
    ∀ count lo, 0 ≤ linearSumAux idx (List.replicate idx.length (1 : Int)) target count lo := by
  intro count
  induction count with
  | zero => intro _; unfold linearSumAux; omega
  | succ c ih =>
    intro lo
    unfold linearSumAux
    dsimp only
    have hih := ih (lo + 1)
    have hv : 0 ≤ (List.replicate idx.length (1 : Int)).getD lo 0 := by
      unfold List.getD
      by_cases h : lo < idx.length
      · rw [List.getElem?_eq_getElem (by simp [h])]; simp
      · rw [List.getElem?_eq_none (by simp; omega)]; simp
    split <;> omega

theorem linearSumAux_ones_ge_one (idx : List Int) (target : Int) :
    ∀ count lo k,
      lo + count ≤ idx.length →
      lo ≤ k → k < lo + count → (hk : k < idx.length) →
      idx[k] = target →
      1 ≤ linearSumAux idx (List.replicate idx.length (1 : Int)) target count lo := by
  intro count
  induction count with
  | zero => intro lo k _ h1 h2 _ _; omega
  | succ c ih =>
    intro lo k hLen hlo hhi hk hAt
    unfold linearSumAux
    dsimp only
    have hloLen : lo < idx.length := by omega
    have hget : idx.getD lo (-1) = idx[lo] := by
      unfold List.getD; rw [List.getElem?_eq_getElem hloLen]; rfl
    have hv1 : (List.replicate idx.length (1 : Int)).getD lo 0 = 1 := by
      unfold List.getD; rw [List.getElem?_eq_getElem (by simp [hloLen])]; simp
    rw [hget, hv1]
    by_cases heq : lo = k
    · subst heq
      have hnn := linearSumAux_ones_nonneg idx target c (lo + 1)
      simp only [hAt, ↓reduceIte]; omega
    · have hih := ih (lo + 1) k (by omega) (by omega) (by omega) hk hAt
      split <;> omega

theorem linearSumAux_ones_ge_two (idx : List Int) (target : Int) :
    ∀ count lo i j,
      lo + count ≤ idx.length →
      lo ≤ i → i < j → j < lo + count →
      (hi_i : i < idx.length) → (hi_j : j < idx.length) →
      idx[i] = target → idx[j] = target →
      2 ≤ linearSumAux idx (List.replicate idx.length (1 : Int)) target count lo := by
  intro count
  induction count with
  | zero => intro lo i j _ h1 hij h2 _ _ _ _; omega
  | succ c ih =>
    intro lo i j hLen hlo hij hhi hi_i hi_j hAtI hAtJ
    unfold linearSumAux
    dsimp only
    have hloLen : lo < idx.length := by omega
    have hget : idx.getD lo (-1) = idx[lo] := by
      unfold List.getD; rw [List.getElem?_eq_getElem hloLen]; rfl
    have hv1 : (List.replicate idx.length (1 : Int)).getD lo 0 = 1 := by
      unfold List.getD; rw [List.getElem?_eq_getElem (by simp [hloLen])]; simp
    rw [hget, hv1]
    by_cases heq : lo = i
    · subst heq
      have hrest := linearSumAux_ones_ge_one idx target c (lo + 1) j (by omega)
        (by omega) (by omega) hi_j hAtJ
      simp only [hAtI, ↓reduceIte]; omega
    · have hih := ih (lo + 1) i j (by omega) (by omega) hij (by omega) hi_i hi_j hAtI hAtJ
      split <;> omega

/-- Theorem 10 (Reverse Direction of L7): If binary-search lookup agrees with linear sum lookup
    for every value array of length `idx.length` and every target, then `[lo, hi)` is strictly ascending. -/
theorem strictAsc_of_binSearchLookup_eq_linearSumLookup (idx : List Int) (lo hi : Nat)
    (hLen : hi ≤ idx.length)
    (hMatch : ∀ (vals : List Int), vals.length = idx.length → ∀ target,
      binSearchLookup idx vals lo hi target = linearSumLookup idx vals lo hi target) :
    StrictAscRange idx lo hi := by
  have hNoDup : ∀ i j (hi_i : i < idx.length) (hi_j : j < idx.length),
      lo ≤ i → i < j → j < hi → idx[i] ≠ idx[j] := by
    intro i j hi_i hi_j h1 hij h2 heq
    let ones := List.replicate idx.length (1 : Int)
    have hOnesLen : ones.length = idx.length := List.length_replicate
    have hEq := hMatch ones hOnesLen idx[i]
    have hGe2 : 2 ≤ linearSumLookup idx ones lo hi idx[i] := by
      unfold linearSumLookup
      exact linearSumAux_ones_ge_two idx idx[i] (hi - lo) lo i j (by omega) h1 hij (by omega)
        hi_i hi_j rfl heq.symm
    have hLe1 : binSearchLookup idx ones lo hi idx[i] ≤ 1 := by
      unfold binSearchLookup
      cases binSearchIdx idx lo hi idx[i] with
      | none => simp
      | some m =>
        simp only
        unfold List.getD ones
        by_cases hm : m < idx.length
        · rw [List.getElem?_eq_getElem (by simp [hm])]; simp
        · rw [List.getElem?_eq_none (by simp; omega)]; simp
    omega
  apply strictAsc_of_binSearchIdx_complete idx lo hi hLen
  intro k hk h1 h2
  let posVals : List Int := List.ofFn (fun i : Fin idx.length => (i.val + 1 : Int))
  have hPosLen : posVals.length = idx.length := by simp [posVals]
  have hPosGet : ∀ m (hm : m < idx.length), posVals.getD m 0 = (m + 1 : Int) := by
    intro m hm
    unfold List.getD posVals
    rw [List.getElem?_eq_getElem (by simp [hm])]; simp
  have hEq := hMatch posVals hPosLen idx[k]
  have hLin : linearSumLookup idx posVals lo hi idx[k] = (k + 1 : Int) := by
    rw [linearSumLookup_eq_unique idx posVals lo hi k idx[k] hLen h1 h2 hk rfl]
    · exact hPosGet k hk
    · intro m hm hm1 hm2 hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hNoDup m k hm hk hm1 hlt h2
      · exact fun h => hNoDup k m hk hm h1 hgt hm2 h.symm
  rw [hLin] at hEq
  unfold binSearchLookup at hEq
  cases hbs : binSearchIdx idx lo hi idx[k] with
  | none =>
    rw [hbs] at hEq
    simp only at hEq
    omega
  | some m =>
    rw [hbs] at hEq
    simp only at hEq
    have ⟨_, _, hmLen, _⟩ := binSearchIdx_sound idx lo hi idx[k] hbs
    rw [hPosGet m hmLen] at hEq
    have hmk : m = k := by omega
    rw [hmk]

/-- Theorem 11 (MAIN L7 EQUIVALENCE — Slice Level): Binary search matches linear lookup for all
    value assignments and targets iff the minor-index slice is strictly increasing. -/
theorem binSearch_eq_linearLookup_iff_strictAsc (idx : List Int) (lo hi : Nat)
    (hLen : hi ≤ idx.length) :
    StrictAscRange idx lo hi ↔
    (∀ (vals : List Int), vals.length = idx.length → ∀ target,
      binSearchLookup idx vals lo hi target = linearSumLookup idx vals lo hi target) := by
  constructor
  · intro hAsc vals _ target
    exact binSearchLookup_eq_linearSumLookup_of_strictAsc idx vals lo hi target hLen hAsc
  · intro hMatch
    exact strictAsc_of_binSearchLookup_eq_linearSumLookup idx lo hi hLen hMatch

/-- Theorem 12 (MAIN L7 EQUIVALENCE — Full CSR Matrix & SpMV Basis-Vector Level):
    Given a CSR matrix with valid header, monotonic `rowPtr`, and in-bounds `colIdx`,
    binary-search lookup matches linear SpMV basis-vector lookup `(A * e_col)[row]` across all
    value arrays and coordinates iff `csrValid a = true` (every row slice is strictly increasing). -/
theorem csr_binSearch_eq_spmv_iff_csrValid (a : CsrMat Int)
    (hHead : headerValid a.rows a.rowPtr a.colIdx a.values = true)
    (hPtr : ∀ r, r < a.rows →
      ∃ lo hi, a.rowPtr[r]? = some lo ∧ a.rowPtr[r + 1]? = some hi ∧
        lo ≤ hi ∧ hi ≤ a.colIdx.length ∧ InBoundsRange a.colIdx lo hi a.cols) :
    csrValid a = true ↔
    (∀ r lo hi, r < a.rows → a.rowPtr[r]? = some lo → a.rowPtr[r + 1]? = some hi →
      ∀ (vals : List Int), vals.length = a.colIdx.length →
      ∀ col, col < a.cols →
        binSearchLookup a.colIdx vals lo hi (col : Int) =
        csrRowDot a.colIdx vals (basisVec a.cols col) lo hi) := by
  rw [csrValid_iff]
  constructor
  · rintro ⟨_, hall⟩ r lo hi hr hlo hhi vals _ col hcol
    rcases hall r hr with ⟨lo', hi', hlo', hhi', hle, hhiLen, hInb, hAsc⟩
    rw [hlo] at hlo'; cases hlo'
    rw [hhi] at hhi'; cases hhi'
    rw [csrRowDot_basisVec_eq_linearSumLookup a.colIdx vals a.cols lo hi col hle hhiLen hcol hInb]
    exact binSearchLookup_eq_linearSumLookup_of_strictAsc a.colIdx vals lo hi (col : Int) hhiLen hAsc
  · intro hAll
    refine ⟨hHead, ?_⟩
    intro r hr
    rcases hPtr r hr with ⟨lo, hi, hlo, hhi, hle, hhiLen, hInb⟩
    refine ⟨lo, hi, hlo, hhi, hle, hhiLen, hInb, ?_⟩
    have hFullMatch : ∀ (vals : List Int), vals.length = a.colIdx.length → ∀ target,
        binSearchLookup a.colIdx vals lo hi target = linearSumLookup a.colIdx vals lo hi target := by
      intro vals hVLen target
      by_cases hIn : 0 ≤ target ∧ target < (a.cols : Int)
      · have hcol : target.toNat < a.cols := by omega
        have hcast : (target.toNat : Int) = target := by omega
        have hM := hAll r lo hi hr hlo hhi vals hVLen target.toNat hcol
        rw [csrRowDot_basisVec_eq_linearSumLookup a.colIdx vals a.cols lo hi target.toNat hle hhiLen hcol hInb,
            hcast] at hM
        exact hM
      · have hNotMem : ∀ k (hk : k < a.colIdx.length), lo ≤ k → k < hi → a.colIdx[k] ≠ target := by
          intro k hk h1 h2 heq
          have ⟨hb1, hb2⟩ := hInb k hk h1 h2; omega
        have hLin0 := linearSumLookup_eq_zero_of_not_mem a.colIdx vals lo hi target hhiLen hNotMem
        have hBin0 : binSearchLookup a.colIdx vals lo hi target = 0 := by
          unfold binSearchLookup
          cases hbs : binSearchIdx a.colIdx lo hi target with
          | none => rfl
          | some k =>
            have ⟨hk1, hk2, hkLen, hkEq⟩ := binSearchIdx_sound a.colIdx lo hi target hbs
            exact absurd hkEq (hNotMem k hkLen hk1 hk2)
        rw [hBin0, hLin0]
    exact strictAsc_of_binSearchLookup_eq_linearSumLookup a.colIdx lo hi hhiLen hFullMatch

/-! ============================================================================
    PART 2B (CODEX L7 NEGATIVE CONTROLS): REVERSED `[1, 0]` & DUPLICATE `[0, 0]`
    ============================================================================ -/

def revCsr1 : CsrMat Int := ⟨1, 2, [0, 2], [1, 0], [7, 5]⟩
def revCsc1 : CscMat Int := ⟨2, 1, [0, 2], [1, 0], [7, 5]⟩
def revCsrGap : CsrMat Int := ⟨3, 3, [0, 1, 1, 3], [0, 2, 1], [2, 4, 3]⟩
def dupCsr1 : CsrMat Int := ⟨2, 2, [0, 2, 3], [0, 0, 1], [1, 2, 3]⟩
def dupCsc1 : CscMat Int := ⟨2, 2, [0, 2, 3], [0, 0, 1], [1, 2, 3]⟩
def dupCsrGap : CsrMat Int := ⟨3, 3, [0, 1, 1, 3], [0, 1, 1], [2, 3, 4]⟩
def validEmptyGapCsr : CsrMat Int := ⟨3, 3, [0, 2, 2, 4], [0, 2, 0, 1], [2, 3, 4, 5]⟩
def validEmptyGapCsc : CscMat Int := ⟨3, 3, [0, 2, 2, 4], [0, 2, 0, 1], [2, 3, 4, 5]⟩

/-- Theorem 13 (Negative Control — Reversed `[1, 0]` Rejected in CSR & CSC):
    Both single-row and empty-gap reversed minor indices fail validation. -/
theorem counterexample_reversed_rejected :
    csrValid revCsr1 = false ∧ cscValid revCsc1 = false ∧ csrValid revCsrGap = false := by
  decide

/-- Theorem 14 (Negative Control — Reversed `[1, 0]` Breaks Binary Search):
    On reversed `[1, 0]` with values `[7, 5]`, binary search misses column `1` (`0`),
    whereas linear lookup and SpMV basis-vector lookup return `7`. -/
theorem counterexample_reversed_binSearch_mismatch :
    binSearchLookup [1, 0] [7, 5] 0 2 1 = 0 ∧
    linearSumLookup [1, 0] [7, 5] 0 2 1 = 7 ∧
    csrRowDot [1, 0] [7, 5] (basisVec 2 1) 0 2 = 7 ∧
    binSearchLookup [1, 0] [7, 5] 0 2 1 ≠ linearSumLookup [1, 0] [7, 5] 0 2 1 := by
  decide

/-- Theorem 15 (Negative Control — Duplicate `[0, 0]` Rejected in CSR & CSC):
    Both single-row and empty-gap duplicate minor indices fail validation. -/
theorem counterexample_duplicate_rejected :
    csrValid dupCsr1 = false ∧ cscValid dupCsc1 = false ∧ csrValid dupCsrGap = false := by
  decide

/-- Theorem 16 (Negative Control — Duplicate `[0, 0]` Breaks Binary Search vs. Linear Sum):
    On duplicate `[0, 0]` with values `[1, 2]`, binary search returns a single slot (`2`),
    whereas linear lookup and SpMV basis-vector lookup accumulate both duplicates (`3`). -/
theorem counterexample_duplicate_binSearch_mismatch :
    binSearchLookup [0, 0] [1, 2] 0 2 0 = 2 ∧
    linearSumLookup [0, 0] [1, 2] 0 2 0 = 3 ∧
    csrRowDot [0, 0] [1, 2] (basisVec 2 0) 0 2 = 3 ∧
    binSearchLookup [0, 0] [1, 2] 0 2 0 ≠ linearSumLookup [0, 0] [1, 2] 0 2 0 := by
  decide

/-- Theorem 17 (Positive Control — Valid Empty-Gap CSR & CSC Accepted):
    Valid CSR and CSC matrices with an empty middle row/column pass validation. -/
theorem positive_valid_empty_gap_accepted :
    csrValid validEmptyGapCsr = true ∧ cscValid validEmptyGapCsc = true := by
  decide

/-! ============================================================================
    PART 3 (CODEX L8): SINGLE-PASS O(nnz + n) JACOBI PRECONDITIONING SOUNDNESS
    ============================================================================ -/

/-- Fail-closed error taxonomy for Jacobi preconditioning (matches `sparse_csr.zed`). -/
inductive JacobiErr where
  | invalidFormat
  | dimMismatch
  | zeroDiagonal
  deriving DecidableEq, Repr

/-- Jacobi diagonal preconditioner storing exact reciprocals `invDiag[r] = 1 / A[r, r]`. -/
structure JacobiPrecond where
  invDiag : List QVal
  deriving DecidableEq, Repr

/-- Structurally recursive exact linear sum lookup over `QVal`. -/
def linearSumQAux (idx : List Int) (vals : List QVal) (target : Int) : Nat → Nat → QVal
  | 0, _ => QVal.zero
  | count + 1, lo =>
    let contrib := if idx.getD lo (-1) = target then vals.getD lo QVal.zero else QVal.zero
    QVal.add contrib (linearSumQAux idx vals target count (lo + 1))

def linearSumQ (idx : List Int) (vals : List QVal) (lo hi : Nat) (target : Int) : QVal :=
  linearSumQAux idx vals target (hi - lo) lo

/-- Reference diagonal entry `A[r, r]` of a CSR matrix via linear scan. -/
def csrDiagEntry (a : CsrMat QVal) (r : Nat) : QVal :=
  match a.rowPtr[r]?, a.rowPtr[r + 1]? with
  | some lo, some hi => linearSumQ a.colIdx a.values lo hi (r : Int)
  | _, _ => QVal.zero

/-- Structurally recursive early-exit row diagonal scanner matching `jacobi_inv_diag_raw` in
    `zed/lib/math/sparse_csr_helpers.zed`, instrumented with exact step count. -/
def jacobiScanRowAux (idx : List Int) (vals : List QVal) (r : Nat) : Nat → Nat → QVal × Nat
  | 0, _ => (QVal.zero, 0)
  | count + 1, k =>
    let c := idx.getD k (-1)
    if (r : Int) < c then
      (QVal.zero, 1)
    else if c = (r : Int) then
      (vals.getD k QVal.zero, 1)
    else
      let res := jacobiScanRowAux idx vals r count (k + 1)
      (res.1, res.2 + 1)

def jacobiScanRow (idx : List Int) (vals : List QVal) (lo hi r : Nat) : QVal × Nat :=
  jacobiScanRowAux idx vals r (hi - lo) lo

/-- Structurally recursive single-pass Jacobi builder over `count` rows starting at `r`. -/
def jacobiBuildAux (a : CsrMat QVal) (diagEps : QVal) : Nat → Nat → Except JacobiErr (List QVal × Nat)
  | 0, _ => .ok ([], 0)
  | count + 1, r =>
    match a.rowPtr[r]?, a.rowPtr[r + 1]? with
    | some lo, some hi =>
      let (d, rowSteps) := jacobiScanRow a.colIdx a.values lo hi r
      if QVal.leBool (QVal.abs d) diagEps || decide (d.num = 0) then
        .error .zeroDiagonal
      else
        match jacobiBuildAux a diagEps count (r + 1) with
        | .error e => .error e
        | .ok (rest, restSteps) => .ok (QVal.inv d :: rest, 1 + rowSteps + restSteps)
    | _, _ => .error .invalidFormat

/-- Complete fail-closed single-pass `O(nnz + n)` Jacobi preconditioner builder matching `jacobi_build`. -/
def jacobiBuild (a : CsrMat QVal) (diagEps : QVal) : Except JacobiErr (JacobiPrecond × Nat) :=
  if !csrValid a then
    .error .invalidFormat
  else if a.rows != a.cols then
    .error .dimMismatch
  else
    match jacobiBuildAux a diagEps a.rows 0 with
    | .error e => .error e
    | .ok (inv, steps) => .ok (⟨inv⟩, steps)

/-- Elementwise Jacobi application `z[i] = invDiag[i] * v[i]`. -/
def jacobiApply (p : JacobiPrecond) (v : List QVal) : Except JacobiErr (List QVal) :=
  if p.invDiag.length != v.length then
    .error .dimMismatch
  else
    .ok (List.zipWith QVal.mul p.invDiag v)

/-- Structurally recursive exact rational CSR row dot product. -/
def csrRowDotQAux (idx : List Int) (vals x : List QVal) : Nat → Nat → QVal
  | 0, _ => QVal.zero
  | count + 1, lo =>
    let c := idx.getD lo (-1)
    let xv := if 0 ≤ c then x.getD c.toNat QVal.zero else QVal.zero
    QVal.add (QVal.mul (vals.getD lo QVal.zero) xv) (csrRowDotQAux idx vals x count (lo + 1))

def csrRowDotQ (idx : List Int) (vals x : List QVal) (lo hi : Nat) : QVal :=
  csrRowDotQAux idx vals x (hi - lo) lo

/-- Exact rational CSR SpMV `y = A x`. -/
def csrSpmvQ (a : CsrMat QVal) (x : List QVal) : List QVal :=
  List.ofFn (fun r : Fin a.rows =>
    match a.rowPtr[r.val]?, a.rowPtr[r.val + 1]? with
    | some lo, some hi => csrRowDotQ a.colIdx a.values x lo hi
    | _, _ => QVal.zero)

/-- Predicate: CSR matrix `a` is purely diagonal (every stored entry in row `r` has `col = r`). -/
def IsDiagonalCsr (a : CsrMat QVal) : Prop :=
  ∀ r lo hi, r < a.rows → a.rowPtr[r]? = some lo → a.rowPtr[r + 1]? = some hi →
    ∀ k (hk : k < a.colIdx.length), lo ≤ k → k < hi → a.colIdx[k] = (r : Int)

theorem jacobiScanRowAux_steps_le (idx : List Int) (vals : List QVal) (r : Nat) :
    ∀ count k, (jacobiScanRowAux idx vals r count k).2 ≤ count := by
  intro count
  induction count with
  | zero => intro _; simp [jacobiScanRowAux]
  | succ c ih =>
    intro k
    unfold jacobiScanRowAux
    dsimp only
    by_cases h1 : (r : Int) < idx.getD k (-1)
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : idx.getD k (-1) = (r : Int)
      · simp only [h2, ↓reduceIte]; omega
      · simp only [h2, ↓reduceIte]
        have := ih (k + 1); omega

/-- Theorem 18 (Row Scan Linear Work Bound): Early-exit `jacobiScanRow` takes at most `hi - lo` steps. -/
theorem jacobiScanRow_steps_le (idx : List Int) (vals : List QVal) (lo hi r : Nat) :
    (jacobiScanRow idx vals lo hi r).2 ≤ hi - lo :=
  jacobiScanRowAux_steps_le idx vals r (hi - lo) lo

theorem linearSumQAux_zero_of_not_mem (idx : List Int) (vals : List QVal) (target : Int) :
    ∀ count lo,
      lo + count ≤ idx.length →
      (∀ k (hk : k < idx.length), lo ≤ k → k < lo + count → idx[k] ≠ target) →
      QVal.equiv (linearSumQAux idx vals target count lo) QVal.zero := by
  intro count
  induction count with
  | zero => intro _ _ _; exact QVal.equiv_refl _
  | succ c ih =>
    intro lo hLen hNotMem
    unfold linearSumQAux
    have hloLen : lo < idx.length := by omega
    have hget : idx.getD lo (-1) = idx[lo] := by
      unfold List.getD; rw [List.getElem?_eq_getElem hloLen]; rfl
    have hne : idx[lo] ≠ target := hNotMem lo hloLen (Nat.le_refl lo) (by omega)
    rw [hget]
    simp only [hne, ↓reduceIte]
    exact QVal.equiv_trans (QVal.zero_add_equiv _)
      (ih (lo + 1) (by omega) (fun k hk h1 h2 => hNotMem k hk (by omega) (by omega)))

theorem jacobiScanRowAux_eq_linearSumQ (idx : List Int) (vals : List QVal) (r : Nat) :
    ∀ count k,
      k + count ≤ idx.length →
      StrictAscRange idx k (k + count) →
      QVal.equiv (jacobiScanRowAux idx vals r count k).1
                 (linearSumQAux idx vals (r : Int) count k) := by
  intro count
  induction count with
  | zero => intro _ _ _; exact QVal.equiv_refl _
  | succ c ih =>
    intro k hLen hAsc
    unfold jacobiScanRowAux linearSumQAux
    have hkLen : k < idx.length := by omega
    have hget : idx.getD k (-1) = idx[k] := by
      unfold List.getD; rw [List.getElem?_eq_getElem hkLen]; rfl
    rw [hget]
    by_cases hgt : (r : Int) < idx[k]
    · simp only [hgt, ↓reduceIte]
      have hne : idx[k] ≠ (r : Int) := by omega
      simp only [hne, ↓reduceIte]
      have hRestZero := linearSumQAux_zero_of_not_mem idx vals (r : Int) c (k + 1) (by omega)
        (fun m hm hm1 hm2 => by
          have := hAsc k m hkLen hm (Nat.le_refl k) (by omega) (by omega); omega)
      exact QVal.equiv_symm (QVal.equiv_trans (QVal.zero_add_equiv _) hRestZero)
    · simp only [hgt, ↓reduceIte]
      by_cases heq : idx[k] = (r : Int)
      · simp only [heq, ↓reduceIte]
        have hRestZero := linearSumQAux_zero_of_not_mem idx vals (r : Int) c (k + 1) (by omega)
          (fun m hm hm1 hm2 => by
            have := hAsc k m hkLen hm (Nat.le_refl k) (by omega) (by omega); omega)
        have hAdd := QVal.add_congr (QVal.equiv_refl (vals.getD k QVal.zero)) hRestZero
        exact QVal.equiv_symm (QVal.equiv_trans hAdd (QVal.add_zero_equiv _))
      · simp only [heq, ↓reduceIte]
        have hih := ih (k + 1) (by omega)
          (fun i j hi_i hi_j h1 h2 h3 => hAsc i j hi_i hi_j (by omega) h2 (by omega))
        exact QVal.equiv_trans hih (QVal.equiv_symm (QVal.zero_add_equiv _))

/-- Theorem 19 (Exact Diagonal Preservation of Early-Exit Row Scan):
    On any strictly ascending row slice `[lo, hi)`, early-exit `jacobiScanRow` returns a value
    rationally equivalent to the full linear diagonal sum `linearSumQ idx vals lo hi r`. -/
theorem jacobiScanRow_eq_linearSumQ_of_strictAsc (idx : List Int) (vals : List QVal)
    (lo hi r : Nat) (hle : lo ≤ hi) (hLen : hi ≤ idx.length) (hAsc : StrictAscRange idx lo hi) :
    QVal.equiv (jacobiScanRow idx vals lo hi r).1 (linearSumQ idx vals lo hi (r : Int)) := by
  unfold jacobiScanRow linearSumQ
  apply jacobiScanRowAux_eq_linearSumQ idx vals r (hi - lo) lo (by omega)
  intro i j hi_i hi_j h1 hij h2
  exact hAsc i j hi_i hi_j h1 hij (by omega)

/-- Theorem 20 (Negative Control — Early-Exit Fails Without Strict Monotonicity):
    On reversed `[1, 0]` with values `[7, 5]`, early-exit `jacobiScanRow` for row `0` sees `col = 1 > 0`,
    aborts immediately, and returns `0` instead of the true diagonal `5`. -/
theorem jacobiScanRow_early_exit_counterexample :
    (jacobiScanRow [1, 0] [QVal.ofInt 7, QVal.ofInt 5] 0 2 0).1 = QVal.zero ∧
    linearSumQ [1, 0] [QVal.ofInt 7, QVal.ofInt 5] 0 2 0 = QVal.ofInt 5 ∧
    ¬ QVal.equiv (jacobiScanRow [1, 0] [QVal.ofInt 7, QVal.ofInt 5] 0 2 0).1
                 (linearSumQ [1, 0] [QVal.ofInt 7, QVal.ofInt 5] 0 2 0) := by
  decide

theorem jacobiBuildAux_steps_le (a : CsrMat QVal) (diagEps : QVal) (hv : csrValid a = true) :
    ∀ count r lo_r {inv steps},
      r + count = a.rows →
      a.rowPtr[r]? = some lo_r →
      jacobiBuildAux a diagEps count r = .ok (inv, steps) →
      steps ≤ (a.colIdx.length - lo_r) + count := by
  intro count
  induction count with
  | zero =>
    intro r lo_r inv steps _ _ hok
    simp only [jacobiBuildAux, Except.ok.injEq, Prod.mk.injEq] at hok
    omega
  | succ c ih =>
    intro r lo_r inv steps hsum hpr hok
    unfold jacobiBuildAux at hok
    have ⟨_, hall⟩ := (csrValid_iff a).mp hv
    rcases hall r (by omega) with ⟨lo, hi, hlo, hhi, hle, hhiLen, _, _⟩
    rw [hpr] at hlo; cases hlo
    simp only [hpr, hhi] at hok
    split at hok
    · cases hok
    · cases hrec : jacobiBuildAux a diagEps c (r + 1) with
      | error e => simp [hrec] at hok
      | ok res =>
        rcases res with ⟨rest, restSteps⟩
        simp only [hrec, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨_, hStepsEq⟩
        have hRowLe := jacobiScanRow_steps_le a.colIdx a.values lo_r hi r
        have hIh := ih (r + 1) hi (by omega) hhi hrec
        omega

/-- Theorem 21 (Single-Pass `O(nnz + n)` Complexity Bound):
    Whenever `jacobiBuild a diagEps` succeeds, the total work performed across all rows is at most
    `nnz + rows` (strictly linear in `nnz + n`, never quadratic `O(n * nnz)`). -/
theorem jacobiBuild_complexity_linear (a : CsrMat QVal) (diagEps : QVal)
    {p : JacobiPrecond} {steps : Nat}
    (hok : jacobiBuild a diagEps = .ok (p, steps)) :
    steps ≤ a.colIdx.length + a.rows := by
  unfold jacobiBuild at hok
  by_cases hv : csrValid a = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hsq : a.rows != a.cols
    · simp only [hsq, ↓reduceIte] at hok; cases hok
    · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at hok
      cases hloop : jacobiBuildAux a diagEps a.rows 0 with
      | error e => simp [hloop] at hok
      | ok res =>
        rcases res with ⟨inv, st⟩
        simp only [hloop, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨_, hst⟩
        subst hst
        have ⟨hHead, _⟩ := (csrValid_iff a).mp hv
        unfold headerValid at hHead
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hHead
        rcases hHead with ⟨⟨_, _⟩, hp0n⟩
        cases hp0 : a.rowPtr[0]? with
        | none => simp [hp0] at hp0n
        | some p0 =>
          cases hpn : a.rowPtr[a.rows]? with
          | none => simp [hp0, hpn] at hp0n
          | some pn =>
            simp only [hp0, hpn, Bool.and_eq_true, decide_eq_true_eq] at hp0n
            have h0 : p0 = 0 := hp0n.1
            subst h0
            have hle := jacobiBuildAux_steps_le a diagEps hv a.rows 0 0 (by omega) hp0 hloop
            omega
  · have hvf : csrValid a = false := Bool.eq_false_iff.mpr hv
    simp [hvf] at hok

theorem jacobiBuildAux_sound (a : CsrMat QVal) (diagEps : QVal) (hv : csrValid a = true) :
    ∀ count r {inv steps},
      r + count = a.rows →
      jacobiBuildAux a diagEps count r = .ok (inv, steps) →
      inv.length = count ∧
      ∀ k (hk : k < inv.length),
        ¬ QVal.le (QVal.abs (csrDiagEntry a (r + k))) diagEps ∧
        (csrDiagEntry a (r + k)).num ≠ 0 ∧
        QVal.equiv (QVal.mul inv[k] (csrDiagEntry a (r + k))) QVal.one := by
  intro count
  induction count with
  | zero =>
    intro r inv steps _ hok
    simp only [jacobiBuildAux, Except.ok.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨hInv, _⟩
    subst hInv
    exact ⟨rfl, fun k hk => by simp at hk⟩
  | succ c ih =>
    intro r inv steps hsum hok
    unfold jacobiBuildAux at hok
    have ⟨_, hall⟩ := (csrValid_iff a).mp hv
    rcases hall r (by omega) with ⟨lo, hi, hlo, hhi, hle, hhiLen, _, hAsc⟩
    simp only [hlo, hhi] at hok
    let d := (jacobiScanRow a.colIdx a.values lo hi r).1
    split at hok
    · cases hok
    · rename_i hNotZero
      simp only [Bool.or_eq_true, QVal.leBool_iff, decide_eq_true_eq, not_or] at hNotZero
      rcases hNotZero with ⟨hNotLe, hNeZero⟩
      cases hrec : jacobiBuildAux a diagEps c (r + 1) with
      | error e => simp [hrec] at hok
      | ok res =>
        rcases res with ⟨rest, restSteps⟩
        simp only [hrec, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨hInvEq, _⟩
        subst hInvEq
        have ⟨ihLen, ihAll⟩ := ih (r + 1) (by omega) hrec
        refine ⟨by simp [ihLen], ?_⟩
        intro k hk
        cases k with
        | zero =>
          have hDiagEq : QVal.equiv d (csrDiagEntry a r) := by
            unfold csrDiagEntry; rw [hlo, hhi]
            exact jacobiScanRow_eq_linearSumQ_of_strictAsc a.colIdx a.values lo hi r hle hhiLen hAsc
          have hDiagNe : (csrDiagEntry a r).num ≠ 0 := by
            intro h0
            unfold QVal.equiv at hDiagEq
            rw [h0, Int.zero_mul] at hDiagEq
            have hdenPos : ((csrDiagEntry a r).den : Int) ≠ 0 := by
              have := (csrDiagEntry a r).denPos; omega
            rcases Int.mul_eq_zero.mp hDiagEq with hd0 | hden0
            · exact hNeZero hd0
            · exact hdenPos hden0
          have hNotLeDiag : ¬ QVal.le (QVal.abs (csrDiagEntry a r)) diagEps :=
            fun hleD => hNotLe (QVal.le_of_equiv_left (QVal.abs_congr hDiagEq) hleD)
          have hMulInv : QVal.equiv (QVal.mul (QVal.inv d) (csrDiagEntry a r)) QVal.one :=
            QVal.equiv_trans (QVal.equiv_symm (QVal.mul_congr_right hDiagEq)) (QVal.mul_inv_self hNeZero)
          simp only [Nat.add_zero, List.getElem_cons_zero]
          exact ⟨hNotLeDiag, hDiagNe, hMulInv⟩
        | succ k' =>
          have hk' : k' < rest.length := by simp at hk; omega
          have hres := ihAll k' hk'
          have hrow : r + 1 + k' = r + (k' + 1) := by omega
          rw [hrow] at hres
          simpa using hres

/-- Theorem 22 (Exact Diagonal Preservation of `jacobiBuild`):
    If `jacobiBuild a diagEps = .ok (p, steps)`, then `p.invDiag.length = a.rows`, every diagonal
    entry `A[r, r]` exceeds `diagEps` in magnitude and is nonzero, and `p.invDiag[r] * A[r, r] = 1`. -/
theorem jacobiBuild_preserves_exact_diag (a : CsrMat QVal) (diagEps : QVal)
    {p : JacobiPrecond} {steps : Nat}
    (hok : jacobiBuild a diagEps = .ok (p, steps)) :
    p.invDiag.length = a.rows ∧
    ∀ r (hr : r < p.invDiag.length),
      ¬ QVal.le (QVal.abs (csrDiagEntry a r)) diagEps ∧
      (csrDiagEntry a r).num ≠ 0 ∧
      QVal.equiv (QVal.mul p.invDiag[r] (csrDiagEntry a r)) QVal.one := by
  unfold jacobiBuild at hok
  by_cases hv : csrValid a = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hsq : a.rows != a.cols
    · simp only [hsq, ↓reduceIte] at hok; cases hok
    · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at hok
      cases hloop : jacobiBuildAux a diagEps a.rows 0 with
      | error e => simp [hloop] at hok
      | ok res =>
        rcases res with ⟨inv, st⟩
        simp only [hloop, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨hpEq, _⟩
        subst hpEq
        have ⟨hlen, hall⟩ := jacobiBuildAux_sound a diagEps hv a.rows 0 (by omega) hloop
        exact ⟨by simpa using hlen, fun r hr => by simpa using hall r hr⟩
  · have hvf : csrValid a = false := Bool.eq_false_iff.mpr hv
    simp [hvf] at hok

theorem csrRowDotQAux_diag_equiv (idx : List Int) (vals x : List QVal) (r : Nat) :
    ∀ count lo,
      lo + count ≤ idx.length →
      (∀ k (hk : k < idx.length), lo ≤ k → k < lo + count → idx[k] = (r : Int)) →
      QVal.equiv (csrRowDotQAux idx vals x count lo)
                 (QVal.mul (linearSumQAux idx vals (r : Int) count lo) (x.getD r QVal.zero)) := by
  intro count
  induction count with
  | zero => intro _ _ _; exact QVal.equiv_symm (QVal.mul_zero_equiv _)
  | succ c ih =>
    intro lo hLen hDiag
    unfold csrRowDotQAux linearSumQAux
    have hloLen : lo < idx.length := by omega
    have hget : idx.getD lo (-1) = idx[lo] := by
      unfold List.getD; rw [List.getElem?_eq_getElem hloLen]; rfl
    have hAt : idx[lo] = (r : Int) := hDiag lo hloLen (Nat.le_refl lo) (by omega)
    have hnonneg : (0 : Int) ≤ (r : Int) := Int.natCast_nonneg r
    have hih := ih (lo + 1) (by omega) (fun k hk h1 h2 => hDiag k hk (by omega) (by omega))
    rw [hget, hAt]
    simp only [hnonneg, ↓reduceIte, Int.toNat_natCast]
    have h1 := QVal.add_congr (QVal.equiv_refl (QVal.mul (vals.getD lo QVal.zero) (x.getD r QVal.zero))) hih
    exact QVal.equiv_trans h1
      (QVal.add_mul_distrib (vals.getD lo QVal.zero)
        (linearSumQAux idx vals (r : Int) c (lo + 1)) (x.getD r QVal.zero))

/-- Theorem 23 (Exact Diagonal-System Inversion):
    On any valid diagonal CSR matrix `A`, applying the Jacobi preconditioner to `A x` recovers `x`
    componentwise (`D⁻¹ (D x) = x` in exact rational arithmetic). -/
theorem jacobiApply_inverts_diagonal_spmv (a : CsrMat QVal) (diagEps : QVal) (x : List QVal)
    {p : JacobiPrecond} {steps : Nat}
    (hDiag : IsDiagonalCsr a)
    (hok : jacobiBuild a diagEps = .ok (p, steps))
    (hx : x.length = a.rows) :
    ∃ z, jacobiApply p (csrSpmvQ a x) = .ok z ∧ z.length = x.length ∧
      ∀ r (hr : r < x.length) (hz : r < z.length), QVal.equiv z[r] x[r] := by
  have ⟨hpLen, hpAll⟩ := jacobiBuild_preserves_exact_diag a diagEps hok
  have hSpmvLen : (csrSpmvQ a x).length = a.rows := by simp [csrSpmvQ]
  have hApply : jacobiApply p (csrSpmvQ a x) = .ok (List.zipWith QVal.mul p.invDiag (csrSpmvQ a x)) := by
    unfold jacobiApply; simp [hpLen, hSpmvLen]
  refine ⟨List.zipWith QVal.mul p.invDiag (csrSpmvQ a x), hApply, by simp [hpLen, hSpmvLen, hx], ?_⟩
  intro r hr hz
  have hrRows : r < a.rows := by omega
  have hrP : r < p.invDiag.length := by omega
  rw [List.getElem_zipWith]
  have hv : csrValid a = true := by
    unfold jacobiBuild at hok
    by_cases h : csrValid a = true
    · exact h
    · have hf : csrValid a = false := Bool.eq_false_iff.mpr h; simp [hf] at hok
  have ⟨_, hall⟩ := (csrValid_iff a).mp hv
  rcases hall r hrRows with ⟨lo, hi, hlo, hhi, hle, hhiLen, _, _⟩
  have hYeq : (csrSpmvQ a x)[r] = csrRowDotQ a.colIdx a.values x lo hi := by
    simp [csrSpmvQ, hlo, hhi]
  rw [hYeq]
  have hDotEq : QVal.equiv (csrRowDotQ a.colIdx a.values x lo hi)
                           (QVal.mul (csrDiagEntry a r) x[r]) := by
    have hDiagEntry : csrDiagEntry a r = linearSumQ a.colIdx a.values lo hi (r : Int) := by
      simp [csrDiagEntry, hlo, hhi]
    have hxGet : x.getD r QVal.zero = x[r] := by
      unfold List.getD; rw [List.getElem?_eq_getElem hr]; rfl
    rw [hDiagEntry, ← hxGet]
    unfold csrRowDotQ linearSumQ
    exact csrRowDotQAux_diag_equiv a.colIdx a.values x r (hi - lo) lo (by omega)
      (fun k hk h1 h2 => hDiag r lo hi hrRows hlo hhi k hk h1 (by omega))
  have ⟨_, _, hInvOne⟩ := hpAll r hrP
  exact QVal.equiv_trans (QVal.mul_congr_right hDotEq) (QVal.inv_mul_cancel hInvOne)

/-! ============================================================================
    PART 3B (CODEX L8): STRUCTURAL VS. ZERO-DIAGONAL ERROR SEPARATION
    ============================================================================ -/

/-- Theorem 24 (Structural Error Precedence):
    Any structurally invalid CSR matrix ALWAYS fails with `.invalidFormat` (never `.zeroDiagonal`
    or `.dimMismatch`), even when its diagonal entries are simultaneously missing or zero. -/
theorem jacobiBuild_invalidFormat_of_not_valid (a : CsrMat QVal) (diagEps : QVal)
    (hbad : csrValid a = false) :
    jacobiBuild a diagEps = .error .invalidFormat := by
  unfold jacobiBuild; simp [hbad]

theorem jacobiBuildAux_zeroDiag_witness (a : CsrMat QVal) (diagEps : QVal) (hv : csrValid a = true) :
    ∀ count r,
      r + count = a.rows →
      jacobiBuildAux a diagEps count r = .error .zeroDiagonal →
      ∃ r', r ≤ r' ∧ r' < a.rows ∧
        (QVal.le (QVal.abs (csrDiagEntry a r')) diagEps ∨ (csrDiagEntry a r').num = 0) := by
  intro count
  induction count with
  | zero => intro _ _ herr; cases herr
  | succ c ih =>
    intro r hsum herr
    unfold jacobiBuildAux at herr
    have ⟨_, hall⟩ := (csrValid_iff a).mp hv
    rcases hall r (by omega) with ⟨lo, hi, hlo, hhi, hle, hhiLen, _, hAsc⟩
    simp only [hlo, hhi] at herr
    let d := (jacobiScanRow a.colIdx a.values lo hi r).1
    split at herr
    · rename_i hcond
      simp only [Bool.or_eq_true, QVal.leBool_iff, decide_eq_true_eq] at hcond
      have hDiagEq : QVal.equiv d (csrDiagEntry a r) := by
        unfold csrDiagEntry; rw [hlo, hhi]
        exact jacobiScanRow_eq_linearSumQ_of_strictAsc a.colIdx a.values lo hi r hle hhiLen hAsc
      refine ⟨r, Nat.le_refl r, by omega, ?_⟩
      rcases hcond with hleD | hd0
      · left; exact QVal.le_of_equiv_left (QVal.equiv_symm (QVal.abs_congr hDiagEq)) hleD
      · right
        unfold QVal.equiv at hDiagEq
        rw [hd0, Int.zero_mul] at hDiagEq
        have hdenPos : (d.den : Int) ≠ 0 := by have := d.denPos; omega
        rcases Int.mul_eq_zero.mp hDiagEq.symm with h0 | hden0
        · exact h0
        · exact absurd hden0 hdenPos
    · cases hrec : jacobiBuildAux a diagEps c (r + 1) with
      | ok res => simp [hrec] at herr
      | error e =>
        simp only [hrec, Except.error.injEq] at herr
        subst herr
        have ⟨r', hr1, hr2, hw⟩ := ih (r + 1) (by omega) hrec
        exact ⟨r', by omega, hr2, hw⟩

/-- Theorem 25 (Zero-Diagonal Implies Structural Validity & Concrete Witness):
    `jacobiBuild` returns `.error .zeroDiagonal` ONLY when the matrix is structurally valid AND
    square AND contains a concrete row whose diagonal entry is zero or `|A[r, r]| ≤ diagEps`. -/
theorem jacobiBuild_zeroDiagonal_implies_valid_and_witness (a : CsrMat QVal) (diagEps : QVal)
    (herr : jacobiBuild a diagEps = .error .zeroDiagonal) :
    csrValid a = true ∧ a.rows = a.cols ∧
    ∃ r, r < a.rows ∧
      (QVal.le (QVal.abs (csrDiagEntry a r)) diagEps ∨ (csrDiagEntry a r).num = 0) := by
  unfold jacobiBuild at herr
  by_cases hv : csrValid a = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at herr
    by_cases hsq : a.rows = a.cols
    · have hne : (a.rows != a.cols) = false := by simp [hsq]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at herr
      cases hloop : jacobiBuildAux a diagEps a.rows 0 with
      | ok res => simp [hloop] at herr
      | error e =>
        simp only [hloop, Except.error.injEq] at herr
        subst herr
        have ⟨r, _, hr, hw⟩ := jacobiBuildAux_zeroDiag_witness a diagEps hv a.rows 0 (by omega) hloop
        exact ⟨hv, hsq, r, hr, hw⟩
    · have hne : (a.rows != a.cols) = true := by simp [hsq]
      simp only [hne, ↓reduceIte, Except.error.injEq] at herr
      cases herr
  · have hvf : csrValid a = false := Bool.eq_false_iff.mpr hv
    simp [hvf] at herr

theorem jacobiBuildAux_never_invalidFormat (a : CsrMat QVal) (diagEps : QVal) (hv : csrValid a = true) :
    ∀ count r, r + count = a.rows → jacobiBuildAux a diagEps count r ≠ .error .invalidFormat := by
  intro count
  induction count with
  | zero => intro _ _ h; cases h
  | succ c ih =>
    intro r hsum
    unfold jacobiBuildAux
    have ⟨_, hall⟩ := (csrValid_iff a).mp hv
    rcases hall r (by omega) with ⟨lo, hi, hlo, hhi, _, _, _, _⟩
    simp only [hlo, hhi]
    split
    · intro h; cases h
    · cases hrec : jacobiBuildAux a diagEps c (r + 1) with
      | ok res => intro h; cases h
      | error e =>
        intro h; cases h
        exact ih (r + 1) (by omega) hrec

/-- Theorem 26 (Strict Error-Class Disjointness):
    `jacobiBuild` reports `.invalidFormat` iff `csrValid a = false`. -/
theorem jacobiBuild_invalidFormat_iff_not_valid (a : CsrMat QVal) (diagEps : QVal) :
    jacobiBuild a diagEps = .error .invalidFormat ↔ csrValid a = false := by
  constructor
  · intro herr
    by_cases hv : csrValid a = true
    · unfold jacobiBuild at herr
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at herr
      by_cases hsq : a.rows != a.cols
      · simp only [hsq, ↓reduceIte] at herr; cases herr
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at herr
        cases hloop : jacobiBuildAux a diagEps a.rows 0 with
        | ok res => simp [hloop] at herr
        | error e =>
          simp only [hloop, Except.error.injEq] at herr
          subst herr
          exact absurd hloop (jacobiBuildAux_never_invalidFormat a diagEps hv a.rows 0 (by omega))
    · exact Bool.eq_false_iff.mpr hv
  · exact jacobiBuild_invalidFormat_of_not_valid a diagEps

/-! ============================================================================
    PART 3C (CODEX L8 NEGATIVE & POSITIVE CONTROLS): AUDIT REGRESSION WITNESSES
    ============================================================================ -/

def diagEpsTest : QVal := QVal.mkPos 1 1000 (by omega)

def badNoDiagCsr : CsrMat QVal :=
  ⟨2, 2, [0, 2, 2], [1, 1], [QVal.ofInt 2, QVal.ofInt 3]⟩

def badRevDiagCsr : CsrMat QVal :=
  ⟨2, 2, [0, 2, 3], [1, 0, 1], [QVal.ofInt 2, QVal.ofInt 4, QVal.ofInt 5]⟩

def missDiagCsr : CsrMat QVal :=
  ⟨2, 2, [0, 1, 1], [0], [QVal.ofInt 4]⟩

def explicitZeroDiagCsr : CsrMat QVal :=
  ⟨2, 2, [0, 1, 2], [0, 1], [QVal.ofInt 4, QVal.zero]⟩

def thresholdEqDiagCsr : CsrMat QVal :=
  ⟨2, 2, [0, 1, 2], [0, 1], [QVal.ofInt 4, diagEpsTest]⟩

def validNegSmallDiagCsr : CsrMat QVal :=
  ⟨3, 3, [0, 2, 3, 4], [0, 1, 1, 2],
    [QVal.ofInt (-4), QVal.ofInt 1, QVal.mkPos 1 100 (by omega), QVal.mkPos (-1) 100 (by omega)]⟩

/-- Theorem 27 (L8 Negative Control — Structural Errors Override Missing Diagonal):
    `badNoDiagCsr` and `badRevDiagCsr` both fail with `.invalidFormat`, NOT `.zeroDiagonal`. -/
theorem counterexample_l8_structural_vs_zeroDiag :
    jacobiBuild badNoDiagCsr diagEpsTest = .error .invalidFormat ∧
    jacobiBuild badRevDiagCsr diagEpsTest = .error .invalidFormat := by
  decide

/-- Theorem 28 (L8 Negative Control — Missing, Explicit-Zero, and Threshold-Equal Diagonals):
    All three valid-structure degenerate diagonal cases fail with `.zeroDiagonal`. -/
theorem counterexample_l8_zero_and_threshold_diags :
    jacobiBuild missDiagCsr diagEpsTest = .error .zeroDiagonal ∧
    jacobiBuild explicitZeroDiagCsr diagEpsTest = .error .zeroDiagonal ∧
    jacobiBuild thresholdEqDiagCsr diagEpsTest = .error .zeroDiagonal := by
  decide

/-- Theorem 29 (L8 Positive Control — Valid Negative & Small Above-Threshold Diagonals):
    `validNegSmallDiagCsr` succeeds in linear steps (`≤ nnz + rows = 7`), and applying the
    preconditioner to `[-4, 1/100, -1/100]` yields `[1, 1, 1]` up to exact rational equivalence. -/
theorem positive_l8_valid_neg_small_diag :
    ∃ p steps z,
      jacobiBuild validNegSmallDiagCsr diagEpsTest = .ok (p, steps) ∧
      steps ≤ validNegSmallDiagCsr.colIdx.length + validNegSmallDiagCsr.rows ∧
      jacobiApply p [QVal.ofInt (-4), QVal.mkPos 1 100 (by omega), QVal.mkPos (-1) 100 (by omega)] = .ok z ∧
      z.length = 3 ∧
      QVal.equiv (z.getD 0 QVal.zero) QVal.one ∧
      QVal.equiv (z.getD 1 QVal.zero) QVal.one ∧
      QVal.equiv (z.getD 2 QVal.zero) QVal.one := by
  refine ⟨⟨[QVal.mkPos (-1) 4 (by omega), QVal.mkPos 100 1 (by omega), QVal.mkPos (-100) 1 (by omega)]⟩,
          6,
          [QVal.mkPos 4 4 (by omega), QVal.mkPos 100 100 (by omega), QVal.mkPos 100 100 (by omega)],
          by decide, by decide, by decide, by decide,
          by decide, by decide, by decide⟩

/-! ============================================================================
    PART 4: UNIFIED MASTER SOUNDNESS THEOREM (CODEX L7 + L8)
    ============================================================================ -/

/-- Theorem 30 (Master Codex L7 & L8 Soundness Theorem):
    Simultaneously certifies:
    (1) L7 slice-level iff: binary-search lookup matches linear lookup for all values and targets
        iff the minor-index slice is strictly ascending;
    (2) L8 single-pass complexity & exact diagonal preservation: `jacobiBuild` runs in at most
        `nnz + rows` steps and produces exact algebraic reciprocals `invDiag[r] * A[r, r] = 1`;
    (3) L8 error-class separation: `.invalidFormat` occurs iff `csrValid = false`, while
        `.zeroDiagonal` implies structural validity, squareness, and a concrete sub-threshold/zero diagonal. -/
theorem codex_l7_l8_master_sound
    (idx : List Int) (lo hi : Nat) (hLen : hi ≤ idx.length)
    (a : CsrMat QVal) (diagEps : QVal) {p : JacobiPrecond} {steps : Nat}
    (hok : jacobiBuild a diagEps = .ok (p, steps))
    (b c : CsrMat QVal) :
    (StrictAscRange idx lo hi ↔
      ∀ (vals : List Int), vals.length = idx.length → ∀ target,
        binSearchLookup idx vals lo hi target = linearSumLookup idx vals lo hi target) ∧
    (steps ≤ a.colIdx.length + a.rows ∧
     p.invDiag.length = a.rows ∧
     ∀ r (hr : r < p.invDiag.length),
       ¬ QVal.le (QVal.abs (csrDiagEntry a r)) diagEps ∧
       (csrDiagEntry a r).num ≠ 0 ∧
       QVal.equiv (QVal.mul p.invDiag[r] (csrDiagEntry a r)) QVal.one) ∧
    ((jacobiBuild b diagEps = .error .invalidFormat ↔ csrValid b = false) ∧
     (jacobiBuild c diagEps = .error .zeroDiagonal →
       csrValid c = true ∧ c.rows = c.cols ∧
       ∃ r, r < c.rows ∧
         (QVal.le (QVal.abs (csrDiagEntry c r)) diagEps ∨ (csrDiagEntry c r).num = 0))) := by
  refine ⟨binSearch_eq_linearLookup_iff_strictAsc idx lo hi hLen,
          ⟨jacobiBuild_complexity_linear a diagEps hok,
           jacobiBuild_preserves_exact_diag a diagEps hok⟩,
          ⟨jacobiBuild_invalidFormat_iff_not_valid b diagEps,
           jacobiBuild_zeroDiagonal_implies_valid_and_witness c diagEps⟩⟩

end ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound

#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.binSearch_eq_linearLookup_iff_strictAsc
#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.csr_binSearch_eq_spmv_iff_csrValid
#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.counterexample_reversed_binSearch_mismatch
#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.counterexample_duplicate_binSearch_mismatch
#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.jacobiBuild_complexity_linear
#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.jacobiBuild_preserves_exact_diag
#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.jacobiApply_inverts_diagonal_spmv
#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.jacobiBuild_invalidFormat_iff_not_valid
#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.jacobiBuild_zeroDiagonal_implies_valid_and_witness
#print axioms ZedVerify.CodexL7L8SparseCsrStrictMonoJacobiSound.codex_l7_l8_master_sound
