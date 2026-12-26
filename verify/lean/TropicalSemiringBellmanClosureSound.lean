/-
  Wave w86 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w86_lean_17_tropical_apsp`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/TropicalSemiringBellmanClosureSound.lean

  Closed Tropical (min, +) Semiring Kleene Star & Blocked Floyd-Warshall Shortest-Path
  Closure Soundness:
    1. Tropical (min, +) Closed Semiring (`Trop := Int ∪ {+∞}`):
       commutative idempotent semiring (dioid) laws, natural total order (`tle`),
       monotonicity, infimum characterization, and scalar Kleene star closure laws
       for non-negative elements.
    2. Finite Tropical Summation (`finFoldAdd`) & Block Index Splitting (`Fin (p + q)`):
       exact infimum characterization, witness extraction for finite sums,
       distributivity, monotonicity, and block-sum decomposition.
    3. Tropical Matrix Semiring (`TMat n := Fin n → Fin n → Trop`) & Rectangular
       Block Multiplication (`rmul`):
       associativity, identity, annihilation, distributivity, entrywise order, and
       exact 2×2 block-matrix multiplication algebra.
    4. Directed Walks, Intermediate-Vertex-Bounded Walks (`InternalLt k`), and
       No-Negative-Cycle Predicate (`NoNegCycle`).
    5. Floyd-Warshall Dynamic Programming (`fwInit`, `fwStep`, `fwIter`, `fwClosure`):
       loop invariant preservation (`FWInvariant`), exact APSP optimality and walk
       realizability, diagonal zero invariance, edge domination, triangle inequality,
       Bellman fixed-point equations (`I ⊕ W ⊗ W* = W*`, `I ⊕ W* ⊗ W = W*`),
       closure idempotence (`W* ⊗ W* = W*`), and greatest-lower-bound / uniqueness
       characterization.
    6. Blocked Floyd-Warshall / 2×2 Recursive Block Kleene Star (`blockClosure`):
       no-negative-cycle preservation to the pivot block `A` and Schur complement
       `D₁ = D ⊕ (C ⊗ A* ⊗ B)`, and exact matrix equality
       `blockClosure p q M = fwClosure M` for arbitrary block dimensions `p, q`.
    7. Master Soundness Theorem (`tropical_semiring_bellman_closure_sound`).
    8. Four Concrete Negative-Control Counterexample / Refutation Theorems:
       (1) negative-weight cycle breaks Bellman fixed point and diagonal zero;
       (2) buggy `(i, j, k)` loop order misses multi-hop shortest paths;
       (3) blocked Floyd-Warshall omitting the Schur complement update fails APSP;
       (4) premature pivot truncation (`k < n`) misses intermediate-vertex paths.
    9. Zero-Trust Kernel `#print axioms` audit.

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.TropicalSemiringBellmanClosureSound

/-! ============================================================================
    SECTION 1: TROPICAL (MIN, +) CLOSED SEMIRING & NATURAL ORDER
    ============================================================================ -/

/-- Elements of the tropical (min, +) semiring `Int ∪ {+∞}`. -/
inductive Trop : Type where
  | inf : Trop
  | fin : Int → Trop
  deriving DecidableEq, Repr

namespace Trop

/-- Additive identity (`+∞`). -/
def zero : Trop := Trop.inf

/-- Multiplicative identity (`0`). -/
def one : Trop := Trop.fin 0

/-- Tropical addition (`⊕ = min`). -/
def tadd (a b : Trop) : Trop :=
  match a, b with
  | .inf, x => x
  | x, .inf => x
  | .fin x, .fin y => .fin (if x ≤ y then x else y)

/-- Tropical multiplication (`⊗ = +`, with `+∞` absorbing). -/
def tmul (a b : Trop) : Trop :=
  match a, b with
  | .inf, _ => .inf
  | _, .inf => .inf
  | .fin x, .fin y => .fin (x + y)

/-- Scalar Kleene star in the non-negative-cycle regime: `a* = 0` for `a ≥ 0`. -/
def tstar (a : Trop) : Trop :=
  match a with
  | .inf => .fin 0
  | .fin x => if 0 ≤ x then .fin 0 else .fin x

/-- Standard numeric order on `Int ∪ {+∞}` (`fin x ≤ fin y ↔ x ≤ y`, `x ≤ inf`). -/
def tle (a b : Trop) : Prop :=
  match a, b with
  | _, .inf => True
  | .inf, .fin _ => False
  | .fin x, .fin y => x ≤ y

instance : DecidableRel tle := fun a b =>
  match a, b with
  | _, .inf => isTrue trivial
  | .inf, .fin _ => isFalse (fun h => h)
  | .fin x, .fin y => inferInstanceAs (Decidable (x ≤ y))

-- Basic algebraic laws of `tadd`

theorem tadd_zero_left (a : Trop) : tadd zero a = a := by
  cases a <;> rfl

theorem tadd_zero_right (a : Trop) : tadd a zero = a := by
  cases a <;> rfl

theorem tadd_comm (a b : Trop) : tadd a b = tadd b a := by
  cases a <;> cases b <;> simp [tadd]
  rename_i x y
  by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x <;> simp [h1, h2] <;> omega

theorem tadd_assoc (a b c : Trop) : tadd (tadd a b) c = tadd a (tadd b c) := by
  cases a <;> cases b <;> cases c <;> simp [tadd]
  rename_i x y z
  by_cases hxy : x ≤ y <;> by_cases hyz : y ≤ z <;> by_cases hxz : x ≤ z <;>
    simp [hxy, hyz, hxz] <;> omega

theorem tadd_idem (a : Trop) : tadd a a = a := by
  cases a <;> simp [tadd]

-- Basic algebraic laws of `tmul`

theorem tmul_zero_left (a : Trop) : tmul zero a = zero := by
  cases a <;> rfl

theorem tmul_zero_right (a : Trop) : tmul a zero = zero := by
  cases a <;> rfl

theorem tmul_one_left (a : Trop) : tmul one a = a := by
  cases a <;> simp [tmul, one]

theorem tmul_one_right (a : Trop) : tmul a one = a := by
  cases a <;> simp [tmul, one]

theorem tmul_comm (a b : Trop) : tmul a b = tmul b a := by
  cases a <;> cases b <;> simp [tmul]
  omega

theorem tmul_assoc (a b c : Trop) : tmul (tmul a b) c = tmul a (tmul b c) := by
  cases a <;> cases b <;> cases c <;> simp [tmul]
  omega

theorem tmul_tadd_left (a b c : Trop) :
    tmul a (tadd b c) = tadd (tmul a b) (tmul a c) := by
  cases a <;> cases b <;> cases c <;> simp [tmul, tadd]
  rename_i x y z
  by_cases hyz : y ≤ z <;> simp [hyz]

theorem tmul_tadd_right (a b c : Trop) :
    tmul (tadd a b) c = tadd (tmul a c) (tmul b c) := by
  rw [tmul_comm, tmul_tadd_left, tmul_comm c a, tmul_comm c b]

-- Natural order laws

theorem tle_refl (a : Trop) : tle a a := by
  cases a <;> simp [tle]

theorem tle_trans {a b c : Trop} (hab : tle a b) (hbc : tle b c) : tle a c := by
  cases a <;> cases b <;> cases c <;> simp [tle] at hab hbc ⊢
  omega

theorem tle_antisymm {a b : Trop} (hab : tle a b) (hba : tle b a) : a = b := by
  cases a <;> cases b <;> simp [tle] at hab hba ⊢
  omega

theorem tle_total (a b : Trop) : tle a b ∨ tle b a := by
  cases a <;> cases b <;> simp [tle]
  omega

theorem tle_inf (a : Trop) : tle a .inf := by
  cases a <;> trivial

theorem inf_tle_iff {a : Trop} : tle .inf a ↔ a = .inf := by
  cases a <;> simp [tle]

theorem tle_iff_tadd (a b : Trop) : tle a b ↔ tadd a b = a := by
  cases a <;> cases b <;> simp [tle, tadd]
  rename_i x y
  by_cases hxy : x ≤ y <;> simp [hxy] <;> omega

theorem tadd_le_left (a b : Trop) : tle (tadd a b) a := by
  cases a <;> cases b <;> simp [tadd, tle]
  rename_i x y
  by_cases hxy : x ≤ y <;> simp [hxy] <;> omega

theorem tadd_le_right (a b : Trop) : tle (tadd a b) b := by
  rw [tadd_comm]; exact tadd_le_left b a

theorem le_tadd_iff {c a b : Trop} : tle c (tadd a b) ↔ tle c a ∧ tle c b := by
  cases c <;> cases a <;> cases b <;> simp [tadd, tle]
  rename_i z x y
  by_cases hxy : x ≤ y <;> simp [hxy] <;> omega

theorem tadd_mono {a₁ a₂ b₁ b₂ : Trop} (ha : tle a₁ a₂) (hb : tle b₁ b₂) :
    tle (tadd a₁ b₁) (tadd a₂ b₂) := by
  rw [le_tadd_iff]
  exact ⟨tle_trans (tadd_le_left a₁ b₁) ha, tle_trans (tadd_le_right a₁ b₁) hb⟩

theorem tmul_mono {a₁ a₂ b₁ b₂ : Trop} (ha : tle a₁ a₂) (hb : tle b₁ b₂) :
    tle (tmul a₁ b₁) (tmul a₂ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [tmul, tle] at ha hb ⊢
  omega

theorem tadd_eq_left_or_right (a b : Trop) : tadd a b = a ∨ tadd a b = b := by
  cases a <;> cases b <;> simp [tadd]
  rename_i x y
  by_cases hxy : x ≤ y <;> simp [hxy] <;> omega

theorem tmul_ne_inf_iff {a b : Trop} :
    tmul a b ≠ .inf ↔ a ≠ .inf ∧ b ≠ .inf := by
  cases a <;> cases b <;> simp [tmul]

-- Scalar Kleene star laws for non-negative elements

theorem tstar_eq_one_of_nonneg {a : Trop} (h : tle one a) : tstar a = one := by
  cases a with
  | inf => rfl
  | fin x =>
    simp [tle, one] at h
    simp [tstar, one, h]

theorem tstar_unfold_left {a : Trop} (h : tle one a) :
    tadd one (tmul a (tstar a)) = tstar a := by
  rw [tstar_eq_one_of_nonneg h, tmul_one_right]
  exact (tle_iff_tadd one a).mp h

theorem tstar_unfold_right {a : Trop} (h : tle one a) :
    tadd one (tmul (tstar a) a) = tstar a := by
  rw [tmul_comm]; exact tstar_unfold_left h

theorem tstar_idempotent {a : Trop} (h : tle one a) :
    tmul (tstar a) (tstar a) = tstar a := by
  rw [tstar_eq_one_of_nonneg h, tmul_one_left]

end Trop

/-! ============================================================================
    SECTION 2: FINITE TROPICAL SUMMATION (`finFoldAdd`) & BLOCK SPLITTING
    ============================================================================ -/

/-- Tropical sum `⨁_{k : Fin n} f k` over a finite index set `Fin n`. -/
def finFoldAdd : (n : Nat) → (Fin n → Trop) → Trop
  | 0, _ => Trop.zero
  | n + 1, f => Trop.tadd (finFoldAdd n (fun k => f k.castSucc)) (f (Fin.last n))

theorem finFoldAdd_le : ∀ {n : Nat} (f : Fin n → Trop) (k : Fin n),
    Trop.tle (finFoldAdd n f) (f k)
  | 0, _, k => Fin.elim0 k
  | n + 1, f, k => by
    unfold finFoldAdd
    refine Fin.lastCases ?_ ?_ k
    · exact Trop.tadd_le_right _ _
    · intro j
      exact Trop.tle_trans (Trop.tadd_le_left _ _) (finFoldAdd_le (fun i => f i.castSucc) j)

theorem le_finFoldAdd : ∀ {n : Nat} {c : Trop} {f : Fin n → Trop},
    (∀ k : Fin n, Trop.tle c (f k)) → Trop.tle c (finFoldAdd n f)
  | 0, c, _, _ => Trop.tle_inf c
  | n + 1, _, f, h => by
    unfold finFoldAdd
    rw [Trop.le_tadd_iff]
    exact ⟨le_finFoldAdd (fun j => h j.castSucc), h (Fin.last n)⟩

theorem finFoldAdd_congr : ∀ {n : Nat} {f g : Fin n → Trop},
    (∀ k : Fin n, f k = g k) → finFoldAdd n f = finFoldAdd n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    unfold finFoldAdd
    rw [finFoldAdd_congr (fun j => h j.castSucc), h (Fin.last n)]

theorem finFoldAdd_mono {n : Nat} {f g : Fin n → Trop}
    (h : ∀ k : Fin n, Trop.tle (f k) (g k)) :
    Trop.tle (finFoldAdd n f) (finFoldAdd n g) :=
  le_finFoldAdd (fun k => Trop.tle_trans (finFoldAdd_le f k) (h k))

theorem finFoldAdd_zero (n : Nat) :
    finFoldAdd n (fun _ => Trop.zero) = Trop.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finFoldAdd, ih, Trop.tadd_zero_left]

theorem finFoldAdd_tadd {n : Nat} (f g : Fin n → Trop) :
    finFoldAdd n (fun k => Trop.tadd (f k) (g k)) =
      Trop.tadd (finFoldAdd n f) (finFoldAdd n g) := by
  apply Trop.tle_antisymm
  · rw [Trop.le_tadd_iff]
    exact ⟨finFoldAdd_mono (fun k => Trop.tadd_le_left (f k) (g k)),
           finFoldAdd_mono (fun k => Trop.tadd_le_right (f k) (g k))⟩
  · refine le_finFoldAdd (fun k => ?_)
    rw [Trop.le_tadd_iff]
    exact ⟨Trop.tle_trans (Trop.tadd_le_left _ _) (finFoldAdd_le f k),
           Trop.tle_trans (Trop.tadd_le_right _ _) (finFoldAdd_le g k)⟩

theorem finFoldAdd_tmul_left : ∀ {n : Nat} (a : Trop) (f : Fin n → Trop),
    Trop.tmul a (finFoldAdd n f) = finFoldAdd n (fun k => Trop.tmul a (f k))
  | 0, a, _ => by simp [finFoldAdd, Trop.tmul_zero_right]
  | n + 1, a, f => by
    simp only [finFoldAdd, Trop.tmul_tadd_left, finFoldAdd_tmul_left]

theorem finFoldAdd_tmul_right {n : Nat} (f : Fin n → Trop) (a : Trop) :
    Trop.tmul (finFoldAdd n f) a = finFoldAdd n (fun k => Trop.tmul (f k) a) := by
  rw [Trop.tmul_comm, finFoldAdd_tmul_left]
  exact finFoldAdd_congr (fun k => Trop.tmul_comm a (f k))

theorem finFoldAdd_swap {m n : Nat} (f : Fin m → Fin n → Trop) :
    finFoldAdd m (fun i => finFoldAdd n (fun j => f i j)) =
      finFoldAdd n (fun j => finFoldAdd m (fun i => f i j)) := by
  apply Trop.tle_antisymm
  · exact le_finFoldAdd (fun j =>
      finFoldAdd_mono (fun i => finFoldAdd_le (fun j' => f i j') j))
  · exact le_finFoldAdd (fun i =>
      finFoldAdd_mono (fun j => finFoldAdd_le (fun i' => f i' j) i))

/-- Witness extraction: if a finite tropical sum is non-`inf`, some index attains it. -/
theorem finFoldAdd_exists_eq : ∀ {n : Nat} (f : Fin n → Trop),
    finFoldAdd n f ≠ Trop.inf → ∃ k : Fin n, f k = finFoldAdd n f
  | 0, _, hne => absurd rfl hne
  | n + 1, f, hne => by
    unfold finFoldAdd at hne ⊢
    rcases Trop.tadd_eq_left_or_right (finFoldAdd n (fun j => f j.castSucc)) (f (Fin.last n)) with
      hl | hr
    · rw [hl] at hne ⊢
      obtain ⟨j, hj⟩ := finFoldAdd_exists_eq (fun j => f j.castSucc) hne
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last n, hr.symm⟩

/-- Index injection of the left block `Fin p` into `Fin (p + q)`. -/
def inLeft (p q : Nat) (i : Fin p) : Fin (p + q) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩

/-- Index injection of the right block `Fin q` into `Fin (p + q)`. -/
def inRight (p q : Nat) (j : Fin q) : Fin (p + q) :=
  ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩

/-- Splitting a tropical sum over `Fin (p + q)` into the `Fin p` and `Fin q` sub-sums. -/
theorem finFoldAdd_split (p q : Nat) (f : Fin (p + q) → Trop) :
    finFoldAdd (p + q) f =
      Trop.tadd (finFoldAdd p (fun i => f (inLeft p q i)))
                (finFoldAdd q (fun j => f (inRight p q j))) := by
  apply Trop.tle_antisymm
  · rw [Trop.le_tadd_iff]
    constructor
    · exact le_finFoldAdd (fun i => finFoldAdd_le f (inLeft p q i))
    · exact le_finFoldAdd (fun j => finFoldAdd_le f (inRight p q j))
  · refine le_finFoldAdd (fun k => ?_)
    by_cases hk : k.val < p
    · have heq : inLeft p q ⟨k.val, hk⟩ = k := Fin.ext rfl
      rw [← heq]
      exact Trop.tle_trans (Trop.tadd_le_left _ _)
        (finFoldAdd_le (fun i => f (inLeft p q i)) ⟨k.val, hk⟩)
    · have hge : p ≤ k.val := Nat.le_of_not_lt hk
      have hsub : k.val - p < q := by omega
      have heq : inRight p q ⟨k.val - p, hsub⟩ = k := Fin.ext (by dsimp [inRight]; omega)
      rw [← heq]
      exact Trop.tle_trans (Trop.tadd_le_right _ _)
        (finFoldAdd_le (fun j => f (inRight p q j)) ⟨k.val - p, hsub⟩)

/-! ============================================================================
    SECTION 3: TROPICAL MATRIX SEMIRING & RECTANGULAR BLOCK ALGEBRA
    ============================================================================ -/

/-- Square `n × n` tropical matrix. -/
abbrev TMat (n : Nat) : Type := Fin n → Fin n → Trop

/-- Rectangular `m × n` tropical matrix. -/
abbrev RMat (m n : Nat) : Type := Fin m → Fin n → Trop

/-- Entrywise tropical matrix addition. -/
def radd {m n : Nat} (A B : RMat m n) : RMat m n :=
  fun i j => Trop.tadd (A i j) (B i j)

/-- Rectangular tropical matrix multiplication `(m × k) ⊗ (k × n) → (m × n)`. -/
def rmul {m k n : Nat} (A : RMat m k) (B : RMat k n) : RMat m n :=
  fun i j => finFoldAdd k (fun r => Trop.tmul (A i r) (B r j))

/-- Entrywise order on rectangular matrices. -/
def rle {m n : Nat} (A B : RMat m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n), Trop.tle (A i j) (B i j)

/-- Zero square tropical matrix (all `+∞`). -/
def matZero {n : Nat} : TMat n := fun _ _ => Trop.zero

/-- Identity square tropical matrix (`0` on diagonal, `+∞` off-diagonal). -/
def matOne {n : Nat} : TMat n := fun i j => if i = j then Trop.one else Trop.zero

/-- Square matrix addition. -/
abbrev matAdd {n : Nat} (A B : TMat n) : TMat n := radd A B

/-- Square matrix multiplication. -/
abbrev matMul {n : Nat} (A B : TMat n) : TMat n := rmul A B

/-- Entrywise square matrix order. -/
abbrev matLe {n : Nat} (A B : TMat n) : Prop := rle A B

-- Rectangular & Square Matrix Algebra

theorem rle_refl {m n : Nat} (A : RMat m n) : rle A A :=
  fun i j => Trop.tle_refl (A i j)

theorem rle_trans {m n : Nat} {A B C : RMat m n} (h1 : rle A B) (h2 : rle B C) : rle A C :=
  fun i j => Trop.tle_trans (h1 i j) (h2 i j)

theorem rle_antisymm {m n : Nat} {A B : RMat m n} (h1 : rle A B) (h2 : rle B A) : A = B := by
  funext i j
  exact Trop.tle_antisymm (h1 i j) (h2 i j)

theorem radd_le_left {m n : Nat} (A B : RMat m n) : rle (radd A B) A :=
  fun i j => Trop.tadd_le_left (A i j) (B i j)

theorem radd_le_right {m n : Nat} (A B : RMat m n) : rle (radd A B) B :=
  fun i j => Trop.tadd_le_right (A i j) (B i j)

theorem le_radd_iff {m n : Nat} {C A B : RMat m n} :
    rle C (radd A B) ↔ rle C A ∧ rle C B := by
  constructor
  · intro h
    exact ⟨fun i j => (Trop.le_tadd_iff.mp (h i j)).1,
           fun i j => (Trop.le_tadd_iff.mp (h i j)).2⟩
  · intro ⟨h1, h2⟩ i j
    exact Trop.le_tadd_iff.mpr ⟨h1 i j, h2 i j⟩

theorem radd_mono {m n : Nat} {A₁ A₂ B₁ B₂ : RMat m n}
    (ha : rle A₁ A₂) (hb : rle B₁ B₂) : rle (radd A₁ B₁) (radd A₂ B₂) :=
  fun i j => Trop.tadd_mono (ha i j) (hb i j)

theorem rmul_mono {m k n : Nat} {A₁ A₂ : RMat m k} {B₁ B₂ : RMat k n}
    (ha : rle A₁ A₂) (hb : rle B₁ B₂) : rle (rmul A₁ B₁) (rmul A₂ B₂) :=
  fun i j => finFoldAdd_mono (fun r => Trop.tmul_mono (ha i r) (hb r j))

theorem rmul_assoc {m k l n : Nat} (A : RMat m k) (B : RMat k l) (C : RMat l n) :
    rmul (rmul A B) C = rmul A (rmul B C) := by
  funext i j
  simp only [rmul, finFoldAdd_tmul_right, finFoldAdd_tmul_left]
  rw [finFoldAdd_swap]
  exact finFoldAdd_congr (fun r => finFoldAdd_congr (fun s => Trop.tmul_assoc _ _ _))

theorem rmul_radd_left {m k n : Nat} (A : RMat m k) (B C : RMat k n) :
    rmul A (radd B C) = radd (rmul A B) (rmul A C) := by
  funext i j
  simp only [rmul, radd]
  rw [← finFoldAdd_tadd]
  exact finFoldAdd_congr (fun r => Trop.tmul_tadd_left _ _ _)

theorem rmul_radd_right {m k n : Nat} (A B : RMat m k) (C : RMat k n) :
    rmul (radd A B) C = radd (rmul A C) (rmul B C) := by
  funext i j
  simp only [rmul, radd]
  rw [← finFoldAdd_tadd]
  exact finFoldAdd_congr (fun r => Trop.tmul_tadd_right _ _ _)

theorem rmul_one_left {m n : Nat} (A : RMat m n) : rmul matOne A = A := by
  funext i j
  apply Trop.tle_antisymm
  · have h := finFoldAdd_le (fun r => Trop.tmul (matOne i r) (A r j)) i
    simp [matOne, Trop.tmul_one_left] at h
    exact h
  · refine le_finFoldAdd (fun r => ?_)
    by_cases h : i = r
    · subst h; simp [matOne, Trop.tmul_one_left, Trop.tle_refl]
    · simp [matOne, h, Trop.zero, Trop.tmul, Trop.tle]

theorem rmul_one_right {m n : Nat} (A : RMat m n) : rmul A matOne = A := by
  funext i j
  apply Trop.tle_antisymm
  · have h := finFoldAdd_le (fun r => Trop.tmul (A i r) (matOne r j)) j
    simp [matOne, Trop.tmul_one_right] at h
    exact h
  · refine le_finFoldAdd (fun r => ?_)
    by_cases h : r = j
    · subst h; simp [matOne, Trop.tmul_one_right, Trop.tle_refl]
    · simp [matOne, h, Trop.zero, Trop.tmul]
      cases A i r <;> trivial

theorem matAdd_assoc {n : Nat} (A B C : TMat n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact Trop.tadd_assoc _ _ _

theorem matAdd_comm {n : Nat} (A B : TMat n) : matAdd A B = matAdd B A := by
  funext i j; exact Trop.tadd_comm _ _

theorem matAdd_idem {n : Nat} (A : TMat n) : matAdd A A = A := by
  funext i j; exact Trop.tadd_idem _

theorem matAdd_zero_left {n : Nat} (A : TMat n) : matAdd matZero A = A := by
  funext i j; exact Trop.tadd_zero_left _

theorem matMul_zero_left {n : Nat} (A : TMat n) : matMul matZero A = matZero := by
  funext i j
  simp only [matMul, rmul, matZero, Trop.tmul_zero_left]
  exact finFoldAdd_zero n

theorem matMul_zero_right {n : Nat} (A : TMat n) : matMul A matZero = matZero := by
  funext i j
  simp only [matMul, rmul, matZero, Trop.tmul_zero_right]
  exact finFoldAdd_zero n

theorem rmul_le_entry {m k n : Nat} (A : RMat m k) (B : RMat k n)
    (i : Fin m) (r : Fin k) (j : Fin n) :
    Trop.tle (rmul A B i j) (Trop.tmul (A i r) (B r j)) :=
  finFoldAdd_le (fun r' => Trop.tmul (A i r') (B r' j)) r

/-! ============================================================================
    SECTION 4: DIRECTED WALKS, INTERMEDIATE VERTICES, & NO-NEGATIVE-CYCLE
    ============================================================================ -/

/-- A directed walk from vertex `u` to vertex `v` in a graph on `Fin n`. -/
inductive Walk (n : Nat) : Fin n → Fin n → Type where
  | nil (u : Fin n) : Walk n u u
  | cons {u v w : Fin n} : Walk n v w → Walk n u w

namespace Walk

/-- Number of edges in a walk. -/
def len : {u v : Fin n} → Walk n u v → Nat
  | _, _, .nil _ => 0
  | _, _, .cons p => p.len + 1

/-- Tropical weight of a walk under adjacency matrix `W`. -/
def weight (W : TMat n) : {u v : Fin n} → Walk n u v → Trop
  | _, _, .nil _ => Trop.one
  | u, _, .cons (v := v) p => Trop.tmul (W u v) (p.weight W)

/-- Concatenation of walks. -/
def append : {u v w : Fin n} → Walk n u v → Walk n v w → Walk n u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons p, q => .cons (p.append q)

theorem weight_append (W : TMat n) :
    ∀ {u v w : Fin n} (p : Walk n u v) (q : Walk n v w),
      (p.append q).weight W = Trop.tmul (p.weight W) (q.weight W)
  | _, _, _, .nil _, q => by simp [append, weight, Trop.tmul_one_left]
  | _, _, _, .cons p, q => by
    simp only [append, weight, weight_append W p q, Trop.tmul_assoc]

/-- Lift a walk along a vertex map `f : Fin m → Fin n`. -/
def map {m n : Nat} (f : Fin m → Fin n) :
    {u v : Fin m} → Walk m u v → Walk n (f u) (f v)
  | _, _, .nil u => .nil (f u)
  | _, _, .cons p => .cons (p.map f)

theorem weight_map {m n : Nat} (f : Fin m → Fin n) (W : TMat n) :
    ∀ {u v : Fin m} (p : Walk m u v),
      (p.map f).weight W = p.weight (fun i j => W (f i) (f j))
  | _, _, .nil _ => rfl
  | _, _, .cons p => by
    simp only [map, weight, weight_map f W p]

/-- All non-terminal vertices of a walk have index `< k`. -/
def AllNonLastLt (k : Nat) : {u v : Fin n} → Walk n u v → Prop
  | _, _, .nil _ => True
  | u, _, .cons p => u.val < k ∧ AllNonLastLt k p

/-- All strictly intermediate vertices of a walk have index `< k`. -/
def InternalLt (k : Nat) : {u v : Fin n} → Walk n u v → Prop
  | _, _, .nil _ => True
  | _, _, .cons p => AllNonLastLt k p

theorem allNonLastLt_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    ∀ {u v : Fin n} {p : Walk n u v}, p.AllNonLastLt k₁ → p.AllNonLastLt k₂
  | _, _, .nil _, _ => trivial
  | _, _, .cons _, h => ⟨Nat.lt_of_lt_of_le h.1 hle, allNonLastLt_mono hle h.2⟩

theorem internalLt_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    ∀ {u v : Fin n} {p : Walk n u v}, p.InternalLt k₁ → p.InternalLt k₂
  | _, _, .nil _, _ => trivial
  | _, _, .cons _, hp => allNonLastLt_mono hle hp

theorem allNonLastLt_all : ∀ {u v : Fin n} (p : Walk n u v), p.AllNonLastLt n
  | _, _, .nil _ => trivial
  | u, _, .cons p => ⟨u.isLt, allNonLastLt_all p⟩

theorem internalLt_all : ∀ {u v : Fin n} (p : Walk n u v), p.InternalLt n
  | _, _, .nil _ => trivial
  | _, _, .cons p => allNonLastLt_all p

theorem allNonLastLt_append {k : Nat} :
    ∀ {u v w : Fin n} {p : Walk n u v} {q : Walk n v w},
      v.val < k → p.AllNonLastLt k → q.InternalLt k → (p.append q).AllNonLastLt k
  | _, _, _, .nil _, .nil _, _, _, _ => trivial
  | _, _, _, .nil _, .cons _, hv, _, hq => ⟨hv, hq⟩
  | _, _, _, .cons _, _, hv, h, hq => ⟨h.1, allNonLastLt_append hv h.2 hq⟩

theorem internalLt_append {k : Nat} :
    ∀ {u v w : Fin n} {p : Walk n u v} {q : Walk n v w},
      v.val < k → p.InternalLt k → q.InternalLt k → (p.append q).InternalLt k
  | _, _, _, .nil _, _, _, _, hq => hq
  | _, _, _, .cons _, _, hv, hp, hq => allNonLastLt_append hv hp hq

/-- Splitting lemma: any walk with `InternalLt (k + 1)` either already has
    `InternalLt k`, or splits at its first internal visit to `⟨k, hk⟩` into
    `p₁ : Walk n u ⟨k, hk⟩` with `InternalLt k p₁` and `p₂ : Walk n ⟨k, hk⟩ v`
    with `InternalLt (k + 1) p₂` and strictly smaller length `p₂.len < p.len`. -/
theorem split_at_pivot {n k : Nat} (hk : k < n) :
    ∀ {u v : Fin n} (p : Walk n u v), p.InternalLt (k + 1) →
      p.InternalLt k ∨
      ∃ (p₁ : Walk n u ⟨k, hk⟩) (p₂ : Walk n ⟨k, hk⟩ v),
        p₁.InternalLt k ∧ p₂.InternalLt (k + 1) ∧
        p₂.len < p.len ∧
        ∀ W : TMat n, p.weight W = Trop.tmul (p₁.weight W) (p₂.weight W)
  | _, _, .nil _, _ => Or.inl trivial
  | _, _, .cons (.nil _), _ => Or.inl trivial
  | _, _, .cons (v := m) (.cons p), h => by
    rcases h with ⟨hm, htail⟩
    by_cases hmk : m.val < k
    · rcases split_at_pivot hk (Walk.cons (u := m) p) htail with hlt | ⟨p₁, p₂, hp₁, hp₂, hlen, hw⟩
      · exact Or.inl ⟨hmk, hlt⟩
      · refine Or.inr ⟨.cons p₁, p₂, ?_, hp₂, Nat.lt_trans hlen (Nat.lt_succ_self _), ?_⟩
        · cases p₁ with
          | nil _ => trivial
          | cons _ => exact ⟨hmk, hp₁⟩
        · intro W
          have hw' := hw W
          simp only [weight] at hw' ⊢
          rw [hw', Trop.tmul_assoc]
    · have hmeq : m = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      subst hmeq
      refine Or.inr ⟨.cons (.nil ⟨k, hk⟩), Walk.cons (u := ⟨k, hk⟩) p, trivial, htail,
        Nat.lt_succ_self _, ?_⟩
      intro W
      simp [weight, Trop.tmul_one_right]

end Walk

/-- No-negative-cycle condition: every closed walk has non-negative tropical weight (`≥ 0`). -/
def NoNegCycle {n : Nat} (W : TMat n) : Prop :=
  ∀ (u : Fin n) (p : Walk n u u), Trop.tle Trop.one (p.weight W)

/-! ============================================================================
    SECTION 5: FLOYD-WARSHALL CLOSURE, EXACT APSP, & BELLMAN FIXED POINT
    ============================================================================ -/

/-- Base matrix `D^{(0)} = I ⊕ W` (0-hop self-loops and direct edges). -/
def fwInit {n : Nat} (W : TMat n) : TMat n :=
  matAdd matOne W

/-- Single Floyd-Warshall pivot relaxation for intermediate vertex `k`. -/
def fwStep {n : Nat} (D : TMat n) (k : Fin n) : TMat n :=
  fun i j => Trop.tadd (D i j) (Trop.tmul (D i k) (D k j))

/-- Iterated Floyd-Warshall after relaxing intermediate vertices `0, 1, ..., k - 1`. -/
def fwIter {n : Nat} (W : TMat n) : (k : Nat) → k ≤ n → TMat n
  | 0, _ => fwInit W
  | k + 1, hk => fwStep (fwIter W k (Nat.le_of_succ_le hk)) ⟨k, hk⟩

/-- Full Floyd-Warshall Kleene closure `W* = D^{(n)}`. -/
def fwClosure {n : Nat} (W : TMat n) : TMat n :=
  fwIter W n (Nat.le_refl n)

/-- Core Floyd-Warshall loop invariant at stage `k`:
    1. Optimality: `D i j` is a lower bound on all walks with internal vertices `< k`.
    2. Realizability: every finite entry `D i j ≠ +∞` is attained by some walk with
       internal vertices `< k`. -/
structure FWInvariant {n : Nat} (W : TMat n) (k : Nat) (D : TMat n) : Prop where
  optimal : ∀ (i j : Fin n) (p : Walk n i j), p.InternalLt k → Trop.tle (D i j) (p.weight W)
  realizable : ∀ (i j : Fin n), D i j ≠ Trop.inf →
    ∃ p : Walk n i j, p.InternalLt k ∧ p.weight W = D i j

theorem fwInit_invariant {n : Nat} (W : TMat n) : FWInvariant W 0 (fwInit W) where
  optimal := by
    intro i j p hp
    cases p with
    | nil u =>
      simp only [fwInit, matAdd, radd, matOne, Walk.weight, ↓reduceIte]
      exact Trop.tadd_le_left _ _
    | cons q =>
      cases q with
      | nil v =>
        simp only [fwInit, matAdd, radd, Walk.weight, Trop.tmul_one_right]
        exact Trop.tadd_le_right _ _
      | cons r =>
        exact absurd hp.1 (Nat.not_lt_zero _)
  realizable := by
    intro i j hne
    unfold fwInit matAdd radd at hne ⊢
    rcases Trop.tadd_eq_left_or_right (matOne i j) (W i j) with hl | hr
    · rw [hl] at hne ⊢
      by_cases hij : i = j
      · subst hij
        exact ⟨.nil i, trivial, by simp [Walk.weight, matOne]⟩
      · simp [matOne, hij, Trop.zero] at hne
    · rw [hr]
      exact ⟨.cons (.nil j), trivial, by simp [Walk.weight, Trop.tmul_one_right]⟩

/-- Under `NoNegCycle W`, any invariant matrix `D` has `D k k = 0` on the diagonal. -/
theorem fwInvariant_diag_eq_one {n k : Nat} {W D : TMat n}
    (hnc : NoNegCycle W) (hinv : FWInvariant W k D) (u : Fin n) :
    D u u = Trop.one := by
  have hle : Trop.tle (D u u) Trop.one := by
    have h := hinv.optimal u u (.nil u) trivial
    simpa [Walk.weight] using h
  have hne : D u u ≠ Trop.inf := by
    intro hinf
    rw [hinf] at hle
    exact hle
  obtain ⟨p, _, hp⟩ := hinv.realizable u u hne
  have hge : Trop.tle Trop.one (D u u) := by
    rw [← hp]
    exact hnc u p
  exact Trop.tle_antisymm hle hge

/-- Under `NoNegCycle W`, pivot row `k` is unchanged by `fwStep D k`. -/
theorem fwStep_pivot_row {n k : Nat} {W D : TMat n}
    (hnc : NoNegCycle W) (hinv : FWInvariant W k D) (p : Fin n) (j : Fin n) :
    fwStep D p p j = D p j := by
  unfold fwStep
  rw [fwInvariant_diag_eq_one hnc hinv p, Trop.tmul_one_left, Trop.tadd_idem]

/-- Preservation of `FWInvariant` across a single Floyd-Warshall pivot step `k`. -/
theorem fwStep_preserves_invariant {n k : Nat} (hk : k < n) {W D : TMat n}
    (hnc : NoNegCycle W) (hinv : FWInvariant W k D) :
    FWInvariant W (k + 1) (fwStep D ⟨k, hk⟩) where
  optimal := by
    intro i j p hp
    suffices haux : ∀ (m : Nat) (u v : Fin n) (q : Walk n u v),
        q.len ≤ m → q.InternalLt (k + 1) → Trop.tle (fwStep D ⟨k, hk⟩ u v) (q.weight W) from
      haux p.len i j p (Nat.le_refl _) hp
    intro m
    induction m with
    | zero =>
      intro u v q hlen _
      cases q with
      | nil _ =>
        exact Trop.tle_trans (Trop.tadd_le_left _ _) (hinv.optimal u u (.nil u) trivial)
      | cons _ =>
        simp [Walk.len] at hlen
    | succ m ih =>
      intro u v q hlen hq
      rcases Walk.split_at_pivot hk q hq with hlt | ⟨q₁, q₂, hq₁, hq₂, hlen₂, hw⟩
      · exact Trop.tle_trans (Trop.tadd_le_left _ _) (hinv.optimal u v q hlt)
      · have h1 : Trop.tle (D u ⟨k, hk⟩) (q₁.weight W) :=
          hinv.optimal u ⟨k, hk⟩ q₁ hq₁
        have h2' : Trop.tle (fwStep D ⟨k, hk⟩ ⟨k, hk⟩ v) (q₂.weight W) :=
          ih ⟨k, hk⟩ v q₂ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlen₂ hlen)) hq₂
        rw [fwStep_pivot_row hnc hinv ⟨k, hk⟩ v] at h2'
        rw [hw W]
        exact Trop.tle_trans (Trop.tadd_le_right _ _) (Trop.tmul_mono h1 h2')
  realizable := by
    intro i j hne
    unfold fwStep at hne ⊢
    rcases Trop.tadd_eq_left_or_right (D i j) (Trop.tmul (D i ⟨k, hk⟩) (D ⟨k, hk⟩ j)) with
      hl | hr
    · rw [hl] at hne ⊢
      obtain ⟨p, hp, hw⟩ := hinv.realizable i j hne
      exact ⟨p, Walk.internalLt_mono (Nat.le_succ k) hp, hw⟩
    · rw [hr] at hne ⊢
      have ⟨hne1, hne2⟩ := Trop.tmul_ne_inf_iff.mp hne
      obtain ⟨p₁, hp₁, hw₁⟩ := hinv.realizable i ⟨k, hk⟩ hne1
      obtain ⟨p₂, hp₂, hw₂⟩ := hinv.realizable ⟨k, hk⟩ j hne2
      refine ⟨p₁.append p₂, ?_, ?_⟩
      · exact Walk.internalLt_append (Nat.lt_succ_self k)
          (Walk.internalLt_mono (Nat.le_succ k) hp₁)
          (Walk.internalLt_mono (Nat.le_succ k) hp₂)
      · rw [Walk.weight_append, hw₁, hw₂]

/-- Full induction: `fwIter W k hk` satisfies `FWInvariant W k`. -/
theorem fwIter_invariant {n : Nat} {W : TMat n} (hnc : NoNegCycle W) :
    ∀ (k : Nat) (hk : k ≤ n), FWInvariant W k (fwIter W k hk)
  | 0, _ => fwInit_invariant W
  | k + 1, hk =>
    fwStep_preserves_invariant hk hnc (fwIter_invariant hnc k (Nat.le_of_succ_le hk))

/-- **Exact APSP Soundness Theorem**: under `NoNegCycle W`, `fwClosure W` satisfies
    exact optimality and walk realizability over ALL directed walks in `Fin n`. -/
theorem fwClosure_invariant {n : Nat} {W : TMat n} (hnc : NoNegCycle W) :
    FWInvariant W n (fwClosure W) :=
  fwIter_invariant hnc n (Nat.le_refl n)

theorem fwClosure_optimal {n : Nat} {W : TMat n} (hnc : NoNegCycle W)
    (i j : Fin n) (p : Walk n i j) :
    Trop.tle (fwClosure W i j) (p.weight W) :=
  (fwClosure_invariant hnc).optimal i j p (Walk.internalLt_all p)

theorem fwClosure_realizable {n : Nat} {W : TMat n} (hnc : NoNegCycle W)
    (i j : Fin n) (hne : fwClosure W i j ≠ Trop.inf) :
    ∃ p : Walk n i j, p.weight W = fwClosure W i j := by
  obtain ⟨p, _, hw⟩ := (fwClosure_invariant hnc).realizable i j hne
  exact ⟨p, hw⟩

theorem fwClosure_diag_eq_one {n : Nat} {W : TMat n} (hnc : NoNegCycle W) (u : Fin n) :
    fwClosure W u u = Trop.one :=
  fwInvariant_diag_eq_one hnc (fwClosure_invariant hnc) u

theorem fwClosure_le_one {n : Nat} {W : TMat n} (hnc : NoNegCycle W) :
    matLe (fwClosure W) matOne := by
  intro i j
  by_cases h : i = j
  · subst h
    simp only [matOne, ↓reduceIte, fwClosure_diag_eq_one hnc i]
    exact Trop.tle_refl _
  · simp [matOne, h, Trop.zero, Trop.tle_inf]

theorem fwClosure_le_edge {n : Nat} {W : TMat n} (hnc : NoNegCycle W) :
    matLe (fwClosure W) W := by
  intro i j
  have h := fwClosure_optimal hnc i j (.cons (.nil j))
  simpa [Walk.weight, Trop.tmul_one_right] using h

theorem fwClosure_triangle {n : Nat} {W : TMat n} (hnc : NoNegCycle W)
    (i k j : Fin n) :
    Trop.tle (fwClosure W i j) (Trop.tmul (fwClosure W i k) (fwClosure W k j)) := by
  by_cases h1 : fwClosure W i k = Trop.inf
  · rw [h1, Trop.tmul]; exact Trop.tle_inf _
  · by_cases h2 : fwClosure W k j = Trop.inf
    · rw [h2]; cases fwClosure W i k <;> exact Trop.tle_inf _
    · obtain ⟨p₁, hw₁⟩ := fwClosure_realizable hnc i k h1
      obtain ⟨p₂, hw₂⟩ := fwClosure_realizable hnc k j h2
      have h := fwClosure_optimal hnc i j (p₁.append p₂)
      rw [Walk.weight_append, hw₁, hw₂] at h
      exact h

theorem fwClosure_le_mul_self {n : Nat} {W : TMat n} (hnc : NoNegCycle W) :
    matLe (fwClosure W) (matMul (fwClosure W) (fwClosure W)) :=
  fun i j => le_finFoldAdd (fun k => fwClosure_triangle hnc i k j)

/-- **Closure Idempotence**: `W* ⊗ W* = W*`. -/
theorem fwClosure_idempotent {n : Nat} {W : TMat n} (hnc : NoNegCycle W) :
    matMul (fwClosure W) (fwClosure W) = fwClosure W := by
  apply rle_antisymm
  · have h : rle (rmul (fwClosure W) (fwClosure W)) (rmul (fwClosure W) matOne) :=
      rmul_mono (rle_refl _) (fwClosure_le_one hnc)
    rwa [rmul_one_right] at h
  · exact fwClosure_le_mul_self hnc

/-- **Left Bellman Fixed-Point Equation**: `I ⊕ (W ⊗ W*) = W*`. -/
theorem fwClosure_bellman_left {n : Nat} {W : TMat n} (hnc : NoNegCycle W) :
    matAdd matOne (matMul W (fwClosure W)) = fwClosure W := by
  apply rle_antisymm
  · intro i j
    by_cases hne : fwClosure W i j = Trop.inf
    · rw [hne]; exact Trop.tle_inf _
    · obtain ⟨p, hw⟩ := fwClosure_realizable hnc i j hne
      rw [← hw]
      cases p with
      | nil _ =>
        simp only [matAdd, radd, matOne, Walk.weight, ↓reduceIte]
        exact Trop.tadd_le_left _ _
      | @cons _ m _ q =>
        simp only [matAdd, radd, Walk.weight]
        refine Trop.tle_trans (Trop.tadd_le_right _ _) ?_
        exact Trop.tle_trans (rmul_le_entry W (fwClosure W) i m j)
          (Trop.tmul_mono (Trop.tle_refl _) (fwClosure_optimal hnc m j q))
  · rw [le_radd_iff]
    refine ⟨fwClosure_le_one hnc, ?_⟩
    have h1 : matLe (matMul (fwClosure W) (fwClosure W)) (matMul W (fwClosure W)) :=
      rmul_mono (fwClosure_le_edge hnc) (rle_refl _)
    exact rle_trans (fwClosure_le_mul_self hnc) h1

/-- Helper: every non-empty walk has weight `≥ (W* ⊗ W) u v`. -/
theorem walk_cons_ge_mul_right {n : Nat} {W : TMat n} (hnc : NoNegCycle W) :
    ∀ {u m v : Fin n} (q : Walk n m v),
      Trop.tle (matMul (fwClosure W) W u v) ((Walk.cons (u := u) q).weight W)
  | u, _, v, .nil _ => by
    simp only [Walk.weight, Trop.tmul_one_right]
    have h := rmul_le_entry (fwClosure W) W u u v
    rw [fwClosure_diag_eq_one hnc u, Trop.tmul_one_left] at h
    exact h
  | u, m, v, .cons q => by
    have ih := walk_cons_ge_mul_right hnc (u := m) q
    have hidem : rmul (fwClosure W) (fwClosure W) = fwClosure W := fwClosure_idempotent hnc
    have hstep : Trop.tle (rmul (fwClosure W) (rmul (fwClosure W) W) u v)
        (Trop.tmul (W u m) ((Walk.cons (u := m) q).weight W)) :=
      Trop.tle_trans (rmul_le_entry (fwClosure W) (rmul (fwClosure W) W) u m v)
        (Trop.tmul_mono (fwClosure_le_edge hnc u m) ih)
    rw [← rmul_assoc, hidem] at hstep
    exact hstep

/-- **Right Bellman Fixed-Point Equation**: `I ⊕ (W* ⊗ W) = W*`. -/
theorem fwClosure_bellman_right {n : Nat} {W : TMat n} (hnc : NoNegCycle W) :
    matAdd matOne (matMul (fwClosure W) W) = fwClosure W := by
  apply rle_antisymm
  · intro i j
    by_cases hne : fwClosure W i j = Trop.inf
    · rw [hne]; exact Trop.tle_inf _
    · obtain ⟨p, hw⟩ := fwClosure_realizable hnc i j hne
      rw [← hw]
      cases p with
      | nil _ =>
        simp only [matAdd, radd, matOne, Walk.weight, ↓reduceIte]
        exact Trop.tadd_le_left _ _
      | cons q =>
        exact Trop.tle_trans (Trop.tadd_le_right _ _) (walk_cons_ge_mul_right hnc q)
  · rw [le_radd_iff]
    refine ⟨fwClosure_le_one hnc, ?_⟩
    have h1 : matLe (matMul (fwClosure W) (fwClosure W)) (matMul (fwClosure W) W) :=
      rmul_mono (rle_refl _) (fwClosure_le_edge hnc)
    exact rle_trans (fwClosure_le_mul_self hnc) h1

/-- **Greatest-Lower-Bound / Kleene Minimality**:
    Any matrix `X` satisfying `X ≤ I`, `X ≤ W`, and `X ≤ X ⊗ X` satisfies `X ≤ W*`. -/
theorem fwClosure_greatest_closed_le {n : Nat} {W X : TMat n} (hnc : NoNegCycle W)
    (h1 : matLe X matOne) (h2 : matLe X W) (h3 : matLe X (matMul X X)) :
    matLe X (fwClosure W) := by
  have hwalk : ∀ {u v : Fin n} (p : Walk n u v), Trop.tle (X u v) (p.weight W) := by
    intro u v p
    induction p with
    | nil a =>
      have h := h1 a a
      simpa [matOne, Walk.weight] using h
    | @cons a b c q ih =>
      simp only [Walk.weight]
      exact Trop.tle_trans (h3 a c)
        (Trop.tle_trans (rmul_le_entry X X a b c) (Trop.tmul_mono (h2 a b) ih))
  intro i j
  by_cases hne : fwClosure W i j = Trop.inf
  · rw [hne]; exact Trop.tle_inf _
  · obtain ⟨p, hw⟩ := fwClosure_realizable hnc i j hne
    rw [← hw]
    exact hwalk p

/-- **Uniqueness of APSP Closure**: any matrix satisfying `FWInvariant W n X`
    equals `fwClosure W`. -/
theorem fwClosure_unique {n : Nat} {W X : TMat n} (hnc : NoNegCycle W)
    (hinv : FWInvariant W n X) : X = fwClosure W := by
  apply rle_antisymm
  · intro i j
    by_cases hne : fwClosure W i j = Trop.inf
    · rw [hne]; exact Trop.tle_inf _
    · obtain ⟨p, hw⟩ := fwClosure_realizable hnc i j hne
      rw [← hw]
      exact hinv.optimal i j p (Walk.internalLt_all p)
  · intro i j
    by_cases hne : X i j = Trop.inf
    · rw [hne]; exact Trop.tle_inf _
    · obtain ⟨p, _, hw⟩ := hinv.realizable i j hne
      rw [← hw]
      exact fwClosure_optimal hnc i j p

/-! ============================================================================
    SECTION 6: BLOCKED FLOYD-WARSHALL / 2×2 BLOCK KLEENE STAR SOUNDNESS
    ============================================================================ -/

/-- Top-left `p × p` block of a `(p + q) × (p + q)` matrix. -/
def blockAA {p q : Nat} (M : TMat (p + q)) : TMat p :=
  fun i j => M (inLeft p q i) (inLeft p q j)

/-- Top-right `p × q` block of a `(p + q) × (p + q)` matrix. -/
def blockAB {p q : Nat} (M : TMat (p + q)) : RMat p q :=
  fun i j => M (inLeft p q i) (inRight p q j)

/-- Bottom-left `q × p` block of a `(p + q) × (p + q)` matrix. -/
def blockBA {p q : Nat} (M : TMat (p + q)) : RMat q p :=
  fun i j => M (inRight p q i) (inLeft p q j)

/-- Bottom-right `q × q` block of a `(p + q) × (p + q)` matrix. -/
def blockBB {p q : Nat} (M : TMat (p + q)) : TMat q :=
  fun i j => M (inRight p q i) (inRight p q j)

/-- Assemble four blocks into a `(p + q) × (p + q)` tropical matrix. -/
def mkBlockMat {p q : Nat}
    (A : TMat p) (B : RMat p q) (C : RMat q p) (D : TMat q) : TMat (p + q) :=
  fun i j =>
    if hi : i.val < p then
      if hj : j.val < p then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - p, by omega⟩
    else
      if hj : j.val < p then C ⟨i.val - p, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - p, by omega⟩ ⟨j.val - p, by omega⟩

theorem blockAA_mkBlockMat {p q : Nat}
    (A : TMat p) (B : RMat p q) (C : RMat q p) (D : TMat q) :
    blockAA (mkBlockMat A B C D) = A := by
  funext i j
  simp [blockAA, mkBlockMat, inLeft, i.isLt, j.isLt]

theorem blockAB_mkBlockMat {p q : Nat}
    (A : TMat p) (B : RMat p q) (C : RMat q p) (D : TMat q) :
    blockAB (mkBlockMat A B C D) = B := by
  funext i j
  have hnot : ¬ (p + j.val < p) := by omega
  simp [blockAB, mkBlockMat, inLeft, inRight, i.isLt, hnot]

theorem blockBA_mkBlockMat {p q : Nat}
    (A : TMat p) (B : RMat p q) (C : RMat q p) (D : TMat q) :
    blockBA (mkBlockMat A B C D) = C := by
  funext i j
  have hnot : ¬ (p + i.val < p) := by omega
  simp [blockBA, mkBlockMat, inLeft, inRight, j.isLt, hnot]

theorem blockBB_mkBlockMat {p q : Nat}
    (A : TMat p) (B : RMat p q) (C : RMat q p) (D : TMat q) :
    blockBB (mkBlockMat A B C D) = D := by
  funext i j
  have hnoti : ¬ (p + i.val < p) := by omega
  have hnotj : ¬ (p + j.val < p) := by omega
  simp [blockBB, mkBlockMat, inRight, hnoti, hnotj]

theorem matLe_of_blocks {p q : Nat} {X Y : TMat (p + q)}
    (hAA : rle (blockAA X) (blockAA Y))
    (hAB : rle (blockAB X) (blockAB Y))
    (hBA : rle (blockBA X) (blockBA Y))
    (hBB : rle (blockBB X) (blockBB Y)) :
    matLe X Y := by
  intro i j
  by_cases hi : i.val < p
  · by_cases hj : j.val < p
    · have hi' : inLeft p q ⟨i.val, hi⟩ = i := Fin.ext rfl
      have hj' : inLeft p q ⟨j.val, hj⟩ = j := Fin.ext rfl
      have h := hAA ⟨i.val, hi⟩ ⟨j.val, hj⟩
      simpa [blockAA, hi', hj'] using h
    · have hi' : inLeft p q ⟨i.val, hi⟩ = i := Fin.ext rfl
      have hj' : inRight p q ⟨j.val - p, by omega⟩ = j := Fin.ext (by dsimp [inRight]; omega)
      have h := hAB ⟨i.val, hi⟩ ⟨j.val - p, by omega⟩
      simpa [blockAB, hi', hj'] using h
  · by_cases hj : j.val < p
    · have hi' : inRight p q ⟨i.val - p, by omega⟩ = i := Fin.ext (by dsimp [inRight]; omega)
      have hj' : inLeft p q ⟨j.val, hj⟩ = j := Fin.ext rfl
      have h := hBA ⟨i.val - p, by omega⟩ ⟨j.val, hj⟩
      simpa [blockBA, hi', hj'] using h
    · have hi' : inRight p q ⟨i.val - p, by omega⟩ = i := Fin.ext (by dsimp [inRight]; omega)
      have hj' : inRight p q ⟨j.val - p, by omega⟩ = j := Fin.ext (by dsimp [inRight]; omega)
      have h := hBB ⟨i.val - p, by omega⟩ ⟨j.val - p, by omega⟩
      simpa [blockBB, hi', hj'] using h

-- Block multiplication decomposition via `finFoldAdd_split`

theorem blockAA_matMul {p q : Nat} (X Y : TMat (p + q)) :
    blockAA (matMul X Y) =
      radd (rmul (blockAA X) (blockAA Y)) (rmul (blockAB X) (blockBA Y)) := by
  funext i j
  exact finFoldAdd_split p q (fun k => Trop.tmul (X (inLeft p q i) k) (Y k (inLeft p q j)))

theorem blockAB_matMul {p q : Nat} (X Y : TMat (p + q)) :
    blockAB (matMul X Y) =
      radd (rmul (blockAA X) (blockAB Y)) (rmul (blockAB X) (blockBB Y)) := by
  funext i j
  exact finFoldAdd_split p q (fun k => Trop.tmul (X (inLeft p q i) k) (Y k (inRight p q j)))

theorem blockBA_matMul {p q : Nat} (X Y : TMat (p + q)) :
    blockBA (matMul X Y) =
      radd (rmul (blockBA X) (blockAA Y)) (rmul (blockBB X) (blockBA Y)) := by
  funext i j
  exact finFoldAdd_split p q (fun k => Trop.tmul (X (inRight p q i) k) (Y k (inLeft p q j)))

theorem blockBB_matMul {p q : Nat} (X Y : TMat (p + q)) :
    blockBB (matMul X Y) =
      radd (rmul (blockBA X) (blockAB Y)) (rmul (blockBB X) (blockBB Y)) := by
  funext i j
  exact finFoldAdd_split p q (fun k => Trop.tmul (X (inRight p q i) k) (Y k (inRight p q j)))

theorem blockAA_matOne {p q : Nat} : blockAA (@matOne (p + q)) = @matOne p := by
  funext i j
  simp only [blockAA, matOne, inLeft]
  by_cases h : i = j
  · subst h; simp
  · have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ : Fin (p + q)) ≠
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right p q)⟩ := by
      intro heq
      apply h
      have hv := congrArg Fin.val heq
      exact Fin.ext hv
    simp [h, hne]

theorem blockBB_matOne {p q : Nat} : blockBB (@matOne (p + q)) = @matOne q := by
  funext i j
  simp only [blockBB, matOne, inRight]
  by_cases h : i = j
  · subst h; simp
  · have hne : (⟨p + i.val, Nat.add_lt_add_left i.isLt p⟩ : Fin (p + q)) ≠
        ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ := by
      intro heq
      apply h
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact Fin.ext (by omega)
    simp [h, hne]

theorem blockAB_matOne {p q : Nat} (i : Fin p) (j : Fin q) :
    blockAB (@matOne (p + q)) i j = Trop.zero := by
  simp only [blockAB, matOne, inLeft, inRight]
  have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ : Fin (p + q)) ≠
      ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  simp [hne]

theorem blockBA_matOne {p q : Nat} (i : Fin q) (j : Fin p) :
    blockBA (@matOne (p + q)) i j = Trop.zero := by
  simp only [blockBA, matOne, inLeft, inRight]
  have hne : (⟨p + i.val, Nat.add_lt_add_left i.isLt p⟩ : Fin (p + q)) ≠
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right p q)⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  simp [hne]

/-- **Blocked Floyd-Warshall / 2×2 Block Kleene Star Closure**:
    - Phase 1: `A* = fwClosure A` (diagonal pivot block)
    - Phase 2: `B₁ = A* ⊗ B`, `C₁ = C ⊗ A*` (pivot row & column propagation)
    - Phase 3: `D₁ = D ⊕ (C₁ ⊗ B)` (Schur complement), `D* = fwClosure D₁`
    - Phase 4: `B* = B₁ ⊗ D*`, `C* = D* ⊗ C₁`, `A** = A* ⊕ (B* ⊗ C₁)` -/
def blockClosure (p q : Nat) (M : TMat (p + q)) : TMat (p + q) :=
  let A := blockAA M
  let B := blockAB M
  let C := blockBA M
  let D := blockBB M
  let Astar := fwClosure A
  let B1 := rmul Astar B
  let C1 := rmul C Astar
  let D1 := matAdd D (rmul C1 B)
  let Dstar := fwClosure D1
  let Bstar := rmul B1 Dstar
  let Cstar := rmul Dstar C1
  let Astar2 := matAdd Astar (rmul Bstar C1)
  mkBlockMat Astar2 Bstar Cstar Dstar

/-- No-negative-cycle preservation to the top-left pivot block `A = blockAA M`. -/
theorem noNegCycle_blockAA {p q : Nat} {M : TMat (p + q)} (hnc : NoNegCycle M) :
    NoNegCycle (blockAA M) := by
  intro u w
  have h := hnc (inLeft p q u) (w.map (inLeft p q))
  rwa [Walk.weight_map] at h

/-- Every finite entry of the Schur complement `D₁ = D ⊕ ((C ⊗ A*) ⊗ B)` is
    realized by a directed walk in `M` between the corresponding right-block vertices. -/
theorem schur_edge_realizable {p q : Nat} {M : TMat (p + q)} (hnc : NoNegCycle M)
    (u v : Fin q) :
    let A := blockAA M
    let B := blockAB M
    let C := blockBA M
    let D := blockBB M
    let D1 := matAdd D (rmul (rmul C (fwClosure A)) B)
    D1 u v ≠ Trop.inf →
    ∃ w : Walk (p + q) (inRight p q u) (inRight p q v), w.weight M = D1 u v := by
  intro A B C D D1 hne
  dsimp only [D1, matAdd, radd] at hne ⊢
  rcases Trop.tadd_eq_left_or_right (D u v) (rmul (rmul C (fwClosure A)) B u v) with hl | hr
  · rw [hl]
    refine ⟨.cons (.nil (inRight p q v)), ?_⟩
    simp [Walk.weight, Trop.tmul_one_right, D, blockBB]
  · rw [hr] at hne ⊢
    dsimp only [rmul] at hne ⊢
    obtain ⟨a₂, ha₂⟩ := finFoldAdd_exists_eq
      (fun r => Trop.tmul (finFoldAdd p (fun r' => Trop.tmul (C u r') (fwClosure A r' r))) (B r v))
      hne
    rw [← ha₂] at hne ⊢
    have ⟨hne1, _⟩ := Trop.tmul_ne_inf_iff.mp hne
    obtain ⟨a₁, ha₁⟩ := finFoldAdd_exists_eq
      (fun r' => Trop.tmul (C u r') (fwClosure A r' a₂)) hne1
    rw [← ha₁] at hne1 ⊢
    have ⟨_, hneA⟩ := Trop.tmul_ne_inf_iff.mp hne1
    have hncA : NoNegCycle A := noNegCycle_blockAA hnc
    obtain ⟨wA, hwA⟩ := fwClosure_realizable hncA a₁ a₂ hneA
    let wEdge1 : Walk (p + q) (inRight p q u) (inLeft p q a₁) := .cons (.nil (inLeft p q a₁))
    let wMid : Walk (p + q) (inLeft p q a₁) (inLeft p q a₂) := wA.map (inLeft p q)
    let wEdge2 : Walk (p + q) (inLeft p q a₂) (inRight p q v) := .cons (.nil (inRight p q v))
    refine ⟨(wEdge1.append wMid).append wEdge2, ?_⟩
    rw [Walk.weight_append, Walk.weight_append, Walk.weight_map]
    simp only [wEdge1, wEdge2, Walk.weight, Trop.tmul_one_right]
    change Trop.tmul (Trop.tmul (C u a₁) (wA.weight A)) (B a₂ v) = _
    rw [hwA]

/-- No-negative-cycle preservation to the Schur complement `D₁ = D ⊕ (C ⊗ A* ⊗ B)`. -/
theorem noNegCycle_schur {p q : Nat} {M : TMat (p + q)} (hnc : NoNegCycle M) :
    let A := blockAA M
    let B := blockAB M
    let C := blockBA M
    let D := blockBB M
    NoNegCycle (matAdd D (rmul (rmul C (fwClosure A)) B)) := by
  intro A B C D
  let D1 := matAdd D (rmul (rmul C (fwClosure A)) B)
  have hlift : ∀ {u v : Fin q} (w : Walk q u v), w.weight D1 ≠ Trop.inf →
      ∃ w' : Walk (p + q) (inRight p q u) (inRight p q v), w'.weight M = w.weight D1 := by
    intro u v w
    induction w with
    | nil a =>
      intro _
      exact ⟨.nil (inRight p q a), rfl⟩
    | @cons a b c tail ih =>
      intro hne
      simp only [Walk.weight] at hne ⊢
      have ⟨hne1, hne2⟩ := Trop.tmul_ne_inf_iff.mp hne
      obtain ⟨w₁, hw₁⟩ := schur_edge_realizable hnc a b hne1
      obtain ⟨w₂, hw₂⟩ := ih hne2
      exact ⟨w₁.append w₂, by rw [Walk.weight_append, hw₁, hw₂]⟩
  intro u w
  by_cases hinf : w.weight D1 = Trop.inf
  · rw [hinf]; exact Trop.tle_inf _
  · obtain ⟨w', hw'⟩ := hlift w hinf
    rw [← hw']
    exact hnc (inRight p q u) w'

/-- **Blocked Floyd-Warshall / 2×2 Block Kleene Star Exact Equivalence Theorem**:
    Under `NoNegCycle M`, for ANY block partition `p + q`, the 4-phase blocked
    Floyd-Warshall closure `blockClosure p q M` equals the sequential
    Floyd-Warshall closure `fwClosure M` entry-for-entry. -/
theorem blockClosure_eq_fwClosure (p q : Nat) (M : TMat (p + q)) (hnc : NoNegCycle M) :
    blockClosure p q M = fwClosure M := by
  dsimp only [blockClosure]
  let A := blockAA M
  let B := blockAB M
  let C := blockBA M
  let D := blockBB M
  let Astar := fwClosure A
  let B1 := rmul Astar B
  let C1 := rmul C Astar
  let D1 := radd D (rmul C1 B)
  let Dstar := fwClosure D1
  let Bstar := rmul B1 Dstar
  let Cstar := rmul Dstar C1
  let Astar2 := radd Astar (rmul Bstar C1)
  have hncA : NoNegCycle A := noNegCycle_blockAA hnc
  have hncD1 : NoNegCycle D1 := noNegCycle_schur hnc
  have hA_one : matLe Astar matOne := fwClosure_le_one hncA
  have hA_edge : matLe Astar A := fwClosure_le_edge hncA
  have hA_idem : rmul Astar Astar = Astar := fwClosure_idempotent hncA
  have hD_one : matLe Dstar matOne := fwClosure_le_one hncD1
  have hD_edge : matLe Dstar D1 := fwClosure_le_edge hncD1
  have hD_idem : rmul Dstar Dstar = Dstar := fwClosure_idempotent hncD1
  have hD_le_D : matLe Dstar D := rle_trans hD_edge (radd_le_left D (rmul C1 B))
  have hD_le_CAB : matLe Dstar (rmul C1 B) := rle_trans hD_edge (radd_le_right D (rmul C1 B))
  -- Key algebraic bridge: `D* ≤ D* ⊗ (C₁ ⊗ B) ⊗ D*`
  have hD_bridge : rle Dstar (rmul (rmul Dstar (rmul C1 B)) Dstar) := by
    have h1 : rle (rmul (rmul Dstar Dstar) Dstar) (rmul (rmul Dstar (rmul C1 B)) Dstar) :=
      rmul_mono (rmul_mono (rle_refl Dstar) hD_le_CAB) (rle_refl Dstar)
    rwa [hD_idem, hD_idem] at h1
  -- Key simplifications for `B1`, `C1`, `Bstar`, `Cstar`
  have hA_B1 : rmul Astar B1 = B1 := by
    show rmul Astar (rmul Astar B) = rmul Astar B
    rw [← rmul_assoc, hA_idem]
  have hC1_A : rmul C1 Astar = C1 := by
    show rmul (rmul C Astar) Astar = rmul C Astar
    rw [rmul_assoc, hA_idem]
  have hA_Bstar : rmul Astar Bstar = Bstar := by
    show rmul Astar (rmul B1 Dstar) = rmul B1 Dstar
    rw [← rmul_assoc, hA_B1]
  have hCstar_A : rmul Cstar Astar = Cstar := by
    show rmul (rmul Dstar C1) Astar = rmul Dstar C1
    rw [rmul_assoc, hC1_A]
  have hBstar_D : rmul Bstar Dstar = Bstar := by
    show rmul (rmul B1 Dstar) Dstar = rmul B1 Dstar
    rw [rmul_assoc, hD_idem]
  have hD_Cstar : rmul Dstar Cstar = Cstar := by
    show rmul Dstar (rmul Dstar C1) = rmul Dstar C1
    rw [← rmul_assoc, hD_idem]
  have hC1_B1 : rmul C1 B1 = rmul C1 B := by
    show rmul C1 (rmul Astar B) = rmul C1 B
    rw [← rmul_assoc, hC1_A]
  change mkBlockMat Astar2 Bstar Cstar Dstar = fwClosure M
  apply rle_antisymm
  · -- Direction 1: `mkBlockMat Astar2 Bstar Cstar Dstar ≤ fwClosure M`
    apply fwClosure_greatest_closed_le hnc
    · -- `blockClosure ≤ matOne`
      apply matLe_of_blocks
      · rw [blockAA_mkBlockMat, blockAA_matOne]
        exact rle_trans (radd_le_left _ _) hA_one
      · rw [blockAB_mkBlockMat]
        intro i j; rw [blockAB_matOne]; exact Trop.tle_inf _
      · rw [blockBA_mkBlockMat]
        intro i j; rw [blockBA_matOne]; exact Trop.tle_inf _
      · rw [blockBB_mkBlockMat, blockBB_matOne]
        exact hD_one
    · -- `blockClosure ≤ M`
      apply matLe_of_blocks
      · rw [blockAA_mkBlockMat]
        exact rle_trans (radd_le_left _ _) hA_edge
      · rw [blockAB_mkBlockMat]
        have h1 : rle Bstar (rmul (rmul matOne B) matOne) :=
          rmul_mono (rmul_mono hA_one (rle_refl B)) hD_one
        rwa [rmul_one_left, rmul_one_right] at h1
      · rw [blockBA_mkBlockMat]
        have h1 : rle Cstar (rmul matOne (rmul C matOne)) :=
          rmul_mono hD_one (rmul_mono (rle_refl C) hA_one)
        rwa [rmul_one_right, rmul_one_left] at h1
      · rw [blockBB_mkBlockMat]
        exact hD_le_D
    · -- `blockClosure ≤ blockClosure ⊗ blockClosure`
      apply matLe_of_blocks
      · -- Top-left block: `A** ≤ (A** ⊗ A**) ⊕ (B* ⊗ C*)`
        rw [blockAA_matMul, blockAA_mkBlockMat, blockAB_mkBlockMat, blockBA_mkBlockMat]
        rw [le_radd_iff]
        constructor
        · -- `A** ≤ A** ⊗ A**`
          dsimp only [Astar2]
          rw [rmul_radd_left, rmul_radd_right, rmul_radd_right]
          rw [le_radd_iff, le_radd_iff, le_radd_iff]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · -- `A** ≤ A* ⊗ A*`
            rw [hA_idem]; exact radd_le_left _ _
          · -- `A** ≤ (B* ⊗ C₁) ⊗ A*`
            have hBC_A : rmul (rmul Bstar C1) Astar = rmul Bstar C1 := by
              rw [rmul_assoc, hC1_A]
            rw [hBC_A]; exact radd_le_right _ _
          · -- `A** ≤ A* ⊗ (B* ⊗ C₁)`
            have hA_BC : rmul Astar (rmul Bstar C1) = rmul Bstar C1 := by
              rw [← rmul_assoc, hA_Bstar]
            rw [hA_BC]; exact radd_le_right _ _
          · -- `A** ≤ (B* ⊗ C₁) ⊗ (B* ⊗ C₁)`
            refine rle_trans (radd_le_right _ _) ?_
            have hstep : rle (rmul (rmul B1 Dstar) C1)
                (rmul (rmul B1 (rmul (rmul Dstar (rmul C1 B)) Dstar)) C1) :=
              rmul_mono (rmul_mono (rle_refl B1) hD_bridge) (rle_refl C1)
            have heq : rmul (rmul B1 (rmul (rmul Dstar (rmul C1 B)) Dstar)) C1 =
                rmul (rmul Bstar C1) (rmul Bstar C1) := by
              dsimp only [Bstar]
              rw [← hC1_B1]
              simp only [rmul_assoc]
            rwa [heq] at hstep
        · -- `A** ≤ B* ⊗ C*`
          have heq : rmul Bstar Cstar = rmul Bstar C1 := by
            dsimp only [Cstar]
            rw [← rmul_assoc, hBstar_D]
          rw [heq]
          exact radd_le_right _ _
      · -- Top-right block: `B* ≤ (A** ⊗ B*) ⊕ (B* ⊗ D*)`
        rw [blockAB_matMul, blockAA_mkBlockMat, blockAB_mkBlockMat, blockBB_mkBlockMat]
        rw [le_radd_iff]
        constructor
        · dsimp only [Astar2]
          rw [rmul_radd_right, le_radd_iff]
          constructor
          · rw [hA_Bstar]; exact rle_refl Bstar
          · have hstep : rle (rmul B1 Dstar)
                (rmul B1 (rmul (rmul Dstar (rmul C1 B)) Dstar)) :=
              rmul_mono (rle_refl B1) hD_bridge
            have heq : rmul B1 (rmul (rmul Dstar (rmul C1 B)) Dstar) =
                rmul (rmul Bstar C1) Bstar := by
              dsimp only [Bstar]
              rw [← hC1_B1]
              simp only [rmul_assoc]
            rwa [heq] at hstep
        · rw [hBstar_D]; exact rle_refl Bstar
      · -- Bottom-left block: `C* ≤ (C* ⊗ A**) ⊕ (D* ⊗ C*)`
        rw [blockBA_matMul, blockAA_mkBlockMat, blockBA_mkBlockMat, blockBB_mkBlockMat]
        rw [le_radd_iff]
        constructor
        · dsimp only [Astar2]
          rw [rmul_radd_left, le_radd_iff]
          constructor
          · rw [hCstar_A]; exact rle_refl Cstar
          · have hstep : rle (rmul Dstar C1)
                (rmul (rmul (rmul Dstar (rmul C1 B)) Dstar) C1) :=
              rmul_mono hD_bridge (rle_refl C1)
            have heq : rmul (rmul (rmul Dstar (rmul C1 B)) Dstar) C1 =
                rmul Cstar (rmul Bstar C1) := by
              dsimp only [Bstar, Cstar]
              rw [← hC1_B1]
              simp only [rmul_assoc]
            rwa [heq] at hstep
        · rw [hD_Cstar]; exact rle_refl Cstar
      · -- Bottom-right block: `D* ≤ (C* ⊗ B*) ⊕ (D* ⊗ D*)`
        rw [blockBB_matMul, blockBA_mkBlockMat, blockAB_mkBlockMat, blockBB_mkBlockMat]
        rw [le_radd_iff]
        constructor
        · have heq : rmul Cstar Bstar = rmul (rmul Dstar (rmul C1 B)) Dstar := by
            dsimp only [Bstar, Cstar]
            rw [← hC1_B1]
            simp only [rmul_assoc]
          rw [heq]
          exact hD_bridge
        · rw [hD_idem]; exact rle_refl Dstar
  · -- Direction 2: `fwClosure M ≤ mkBlockMat Astar2 Bstar Cstar Dstar`
    let F := fwClosure M
    let FAA := blockAA F
    let FAB := blockAB F
    let FBA := blockBA F
    let FBB := blockBB F
    have hF_one : matLe F matOne := fwClosure_le_one hnc
    have hF_edge : matLe F M := fwClosure_le_edge hnc
    have hF_mul : matLe F (matMul F F) := fwClosure_le_mul_self hnc
    have hFAA_one : matLe FAA matOne := by
      rw [← @blockAA_matOne p q]; exact fun i j => hF_one (inLeft p q i) (inLeft p q j)
    have hFBB_one : matLe FBB matOne := by
      rw [← @blockBB_matOne p q]; exact fun i j => hF_one (inRight p q i) (inRight p q j)
    have hFAA_A : matLe FAA A := fun i j => hF_edge (inLeft p q i) (inLeft p q j)
    have hFAB_B : rle FAB B := fun i j => hF_edge (inLeft p q i) (inRight p q j)
    have hFBA_C : rle FBA C := fun i j => hF_edge (inRight p q i) (inLeft p q j)
    have hFBB_D : matLe FBB D := fun i j => hF_edge (inRight p q i) (inRight p q j)
    have hFAA_mul : matLe FAA (radd (rmul FAA FAA) (rmul FAB FBA)) := by
      rw [← blockAA_matMul]; exact fun i j => hF_mul (inLeft p q i) (inLeft p q j)
    have hFAB_mul : rle FAB (radd (rmul FAA FAB) (rmul FAB FBB)) := by
      rw [← blockAB_matMul]; exact fun i j => hF_mul (inLeft p q i) (inRight p q j)
    have hFBA_mul : rle FBA (radd (rmul FBA FAA) (rmul FBB FBA)) := by
      rw [← blockBA_matMul]; exact fun i j => hF_mul (inRight p q i) (inLeft p q j)
    have hFBB_mul : matLe FBB (radd (rmul FBA FAB) (rmul FBB FBB)) := by
      rw [← blockBB_matMul]; exact fun i j => hF_mul (inRight p q i) (inRight p q j)
    -- Step 1: `FAA ≤ A*`
    have hFAA_Astar : matLe FAA Astar :=
      fwClosure_greatest_closed_le hncA hFAA_one hFAA_A (le_radd_iff.mp hFAA_mul).1
    -- Step 2: `FAB ≤ B₁` and `FBA ≤ C₁`
    have hFAB_B1 : rle FAB B1 :=
      rle_trans (le_radd_iff.mp hFAB_mul).1 (rmul_mono hFAA_Astar hFAB_B)
    have hFBA_C1 : rle FBA C1 :=
      rle_trans (le_radd_iff.mp hFBA_mul).1 (rmul_mono hFBA_C hFAA_Astar)
    -- Step 3: `FBB ≤ D₁`, hence `FBB ≤ D*`
    have hFBB_D1 : rle FBB D1 := by
      dsimp only [D1]
      rw [le_radd_iff]
      refine ⟨hFBB_D, ?_⟩
      exact rle_trans (le_radd_iff.mp hFBB_mul).1 (rmul_mono hFBA_C1 hFAB_B)
    have hFBB_Dstar : matLe FBB Dstar :=
      fwClosure_greatest_closed_le hncD1 hFBB_one hFBB_D1 (le_radd_iff.mp hFBB_mul).2
    -- Step 4: `FAB ≤ B*`, `FBA ≤ C*`, `FAA ≤ A**`
    have hFAB_Bstar : rle FAB Bstar :=
      rle_trans (le_radd_iff.mp hFAB_mul).2 (rmul_mono hFAB_B1 hFBB_Dstar)
    have hFBA_Cstar : rle FBA Cstar :=
      rle_trans (le_radd_iff.mp hFBA_mul).2 (rmul_mono hFBB_Dstar hFBA_C1)
    have hFAA_Astar2 : rle FAA Astar2 := by
      dsimp only [Astar2]
      rw [le_radd_iff]
      refine ⟨hFAA_Astar, ?_⟩
      exact rle_trans (le_radd_iff.mp hFAA_mul).2 (rmul_mono hFAB_Bstar hFBA_C1)
    apply matLe_of_blocks
    · rw [blockAA_mkBlockMat]; exact hFAA_Astar2
    · rw [blockAB_mkBlockMat]; exact hFAB_Bstar
    · rw [blockBA_mkBlockMat]; exact hFBA_Cstar
    · rw [blockBB_mkBlockMat]; exact hFBB_Dstar

/-! ============================================================================
    SECTION 7: MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Master Soundness Theorem (`tropical_semiring_bellman_closure_sound`)**:
    For any finite directed graph with tropical adjacency matrix `W` (and any
    block-partitioned matrix `M : TMat (p + q)`) free of negative-weight cycles:
    1. Scalar tropical `(min, +)` dioid & Kleene star closure laws hold.
    2. `fwClosure W` computes exact APSP distances: optimal lower bound over all
       walks and exact walk realizability for every finite distance.
    3. `fwClosure W` satisfies the left & right Bellman fixed-point equations
       `I ⊕ (W ⊗ W*) = W*`, `I ⊕ (W* ⊗ W) = W*`, idempotence `W* ⊗ W* = W*`,
       and is the unique APSP closure.
    4. The 4-phase Blocked Floyd-Warshall / 2×2 Block Kleene Star `blockClosure p q M`
       is entry-for-entry identical to `fwClosure M`. -/
theorem tropical_semiring_bellman_closure_sound :
    -- (1) Scalar tropical semiring distributivity & Kleene star unfolding
    (∀ a b c : Trop, Trop.tmul a (Trop.tadd b c) = Trop.tadd (Trop.tmul a b) (Trop.tmul a c)) ∧
    (∀ a : Trop, Trop.tle Trop.one a →
      Trop.tadd Trop.one (Trop.tmul a (Trop.tstar a)) = Trop.tstar a) ∧
    -- (2) Exact APSP optimality, realizability, Bellman fixed points, idempotence, uniqueness
    (∀ {n : Nat} (W : TMat n), NoNegCycle W →
      (∀ (i j : Fin n) (p : Walk n i j), Trop.tle (fwClosure W i j) (p.weight W)) ∧
      (∀ (i j : Fin n), fwClosure W i j ≠ Trop.inf →
        ∃ p : Walk n i j, p.weight W = fwClosure W i j) ∧
      matAdd matOne (matMul W (fwClosure W)) = fwClosure W ∧
      matAdd matOne (matMul (fwClosure W) W) = fwClosure W ∧
      matMul (fwClosure W) (fwClosure W) = fwClosure W ∧
      (∀ X : TMat n, FWInvariant W n X → X = fwClosure W)) ∧
    -- (3) Blocked Floyd-Warshall / 2×2 Block Kleene Star exact equivalence
    (∀ (p q : Nat) (M : TMat (p + q)), NoNegCycle M →
      blockClosure p q M = fwClosure M) := by
  refine ⟨Trop.tmul_tadd_left, fun a ha => Trop.tstar_unfold_left ha, ?_, ?_⟩
  · intro n W hnc
    exact ⟨fwClosure_optimal hnc,
           fwClosure_realizable hnc,
           fwClosure_bellman_left hnc,
           fwClosure_bellman_right hnc,
           fwClosure_idempotent hnc,
           fun X hinv => fwClosure_unique hnc hinv⟩
  · intro p q M hnc
    exact blockClosure_eq_fwClosure p q M hnc

/-! ============================================================================
    SECTION 8: CONCRETE NEGATIVE-CONTROL COUNTEREXAMPLE / REFUTATION THEOREMS
    ============================================================================ -/

/-- **Negative Control 1 (Negative-Weight Cycle Breaks Bellman Fixed Point & Diagonal Zero)**:
    A 2-vertex graph with edges `0 → 1` (weight `-1`) and `1 → 0` (weight `-1`) has a
    negative cycle of weight `-2`. Consequently:
    (a) `NoNegCycle` is refuted;
    (b) `fwClosure` produces `D*(0, 0) = -2 ≠ 0`;
    (c) `fwClosure` fails the Bellman fixed-point equation `I ⊕ (W ⊗ W*) ≠ W*`. -/
def negCycleGraph : TMat 2 := fun i j =>
  match i.val, j.val with
  | 0, 1 => Trop.fin (-1)
  | 1, 0 => Trop.fin (-1)
  | _, _ => Trop.inf

theorem neg_ctrl_1_negative_cycle_breaks_bellman_fixed_point :
    ¬ NoNegCycle negCycleGraph ∧
    fwClosure negCycleGraph ⟨0, by decide⟩ ⟨0, by decide⟩ = Trop.fin (-2) ∧
    matAdd matOne (matMul negCycleGraph (fwClosure negCycleGraph)) ≠ fwClosure negCycleGraph := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnc
    let cyc : Walk 2 ⟨0, by decide⟩ ⟨0, by decide⟩ :=
      .cons (v := ⟨1, by decide⟩) (.cons (.nil ⟨0, by decide⟩))
    have h := hnc ⟨0, by decide⟩ cyc
    have hw : cyc.weight negCycleGraph = Trop.fin (-2) := by decide
    rw [hw] at h
    exact absurd h (by decide)
  · decide
  · intro heq
    have h00 := congrArg (fun M => M ⟨0, by decide⟩ ⟨0, by decide⟩) heq
    have hlhs : matAdd matOne (matMul negCycleGraph (fwClosure negCycleGraph))
        ⟨0, by decide⟩ ⟨0, by decide⟩ = Trop.fin (-4) := by decide
    have hrhs : fwClosure negCycleGraph ⟨0, by decide⟩ ⟨0, by decide⟩ = Trop.fin (-2) := by decide
    rw [hlhs, hrhs] at h00
    exact absurd h00 (by decide)

/-- **Negative Control 2 (Buggy `(i, j, k)` Loop Order Fails APSP)**:
    Swapping the Floyd-Warshall loop nesting from `(k, i, j)` to `(i, j, k)` computes
    only 1-hop relaxations in a single sweep over `(i, j)` and misses multi-hop paths.
    On the 4-vertex chain `0 → 3` via `0 → 2 → 1 → 3` (weights `1 + 1 + 1 = 3`, with
    no direct edge `0 → 3`), the buggy `(i, j, k)` sweep leaves `(0, 3)` at `+∞` while
    `fwClosure` finds the exact shortest distance `3`. -/
def buggyIjkSweep {n : Nat} (W : TMat n) : TMat n :=
  let D0 := fwInit W
  fun i j => Trop.tadd (D0 i j) (finFoldAdd n (fun k => Trop.tmul (D0 i k) (D0 k j)))

def chainGraph4 : TMat 4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => Trop.fin 1
  | 2, 1 => Trop.fin 1
  | 1, 3 => Trop.fin 1
  | _, _ => Trop.inf

theorem neg_ctrl_2_buggy_ijk_loop_order_fails_apsp :
    buggyIjkSweep chainGraph4 ⟨0, by decide⟩ ⟨3, by decide⟩ = Trop.inf ∧
    fwClosure chainGraph4 ⟨0, by decide⟩ ⟨3, by decide⟩ = Trop.fin 3 ∧
    buggyIjkSweep chainGraph4 ≠ fwClosure chainGraph4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro heq
  have h := congrArg (fun M => M ⟨0, by decide⟩ ⟨3, by decide⟩) heq
  have h1 : buggyIjkSweep chainGraph4 ⟨0, by decide⟩ ⟨3, by decide⟩ = Trop.inf := by decide
  have h2 : fwClosure chainGraph4 ⟨0, by decide⟩ ⟨3, by decide⟩ = Trop.fin 3 := by decide
  rw [h1, h2] at h
  exact absurd h (by decide)

/-- **Negative Control 3 (Blocked Floyd-Warshall Omitting Schur Complement Update Fails)**:
    If Phase 3 of blocked Floyd-Warshall closes `D` directly (`fwClosure D`) instead of
    closing the Schur complement `D₁ = D ⊕ (C ⊗ A* ⊗ B)`, paths between right-block
    vertices that route through the left block `A` are lost. On a `2 + 2` graph with
    `2 → 0` (weight `1`), `0 → 1` (weight `1`), `1 → 3` (weight `1`), the buggy blocked
    algorithm leaves `(2, 3)` at `+∞` while `blockClosure 2 2` and `fwClosure` find `3`. -/
def buggyBlockClosureNoSchur (p q : Nat) (M : TMat (p + q)) : TMat (p + q) :=
  let A := blockAA M
  let B := blockAB M
  let C := blockBA M
  let D := blockBB M
  let Astar := fwClosure A
  let B1 := rmul Astar B
  let C1 := rmul C Astar
  -- BUG: omits Schur complement `rmul C1 B`, closing raw `D` directly!
  let Dstar := fwClosure D
  let Bstar := rmul B1 Dstar
  let Cstar := rmul Dstar C1
  let Astar2 := matAdd Astar (rmul Bstar C1)
  mkBlockMat Astar2 Bstar Cstar Dstar

def blockBridgeGraph : TMat (2 + 2) := fun i j =>
  match i.val, j.val with
  | 2, 0 => Trop.fin 1
  | 0, 1 => Trop.fin 1
  | 1, 3 => Trop.fin 1
  | _, _ => Trop.inf

theorem neg_ctrl_3_blocked_fw_omitting_schur_update_fails :
    buggyBlockClosureNoSchur 2 2 blockBridgeGraph ⟨2, by decide⟩ ⟨3, by decide⟩ = Trop.inf ∧
    blockClosure 2 2 blockBridgeGraph ⟨2, by decide⟩ ⟨3, by decide⟩ = Trop.fin 3 ∧
    fwClosure blockBridgeGraph ⟨2, by decide⟩ ⟨3, by decide⟩ = Trop.fin 3 ∧
    buggyBlockClosureNoSchur 2 2 blockBridgeGraph ≠ fwClosure blockBridgeGraph := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro heq
  have h := congrArg (fun M => M ⟨2, by decide⟩ ⟨3, by decide⟩) heq
  have h1 : buggyBlockClosureNoSchur 2 2 blockBridgeGraph ⟨2, by decide⟩ ⟨3, by decide⟩ = Trop.inf :=
    by decide
  have h2 : fwClosure blockBridgeGraph ⟨2, by decide⟩ ⟨3, by decide⟩ = Trop.fin 3 := by decide
  rw [h1, h2] at h
  exact absurd h (by decide)

/-- **Negative Control 4 (Premature Pivot Truncation `k < n` Misses Shortest Path)**:
    Stopping Floyd-Warshall after `k = 1` pivot on a 3-vertex graph `0 → 1 → 2`
    (weights `2` and `3`, direct edge `0 → 2` of weight `100`) leaves `(0, 2)` at `100`,
    whereas full closure `fwClosure` (`k = 3`) relaxes vertex `1` and finds `5`. -/
def triangleGraph3 : TMat 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => Trop.fin 2
  | 1, 2 => Trop.fin 3
  | 0, 2 => Trop.fin 100
  | _, _ => Trop.inf

theorem neg_ctrl_4_premature_pivot_truncation_misses_shortest_path :
    fwIter triangleGraph3 1 (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ = Trop.fin 100 ∧
    fwClosure triangleGraph3 ⟨0, by decide⟩ ⟨2, by decide⟩ = Trop.fin 5 ∧
    fwIter triangleGraph3 1 (by decide) ≠ fwClosure triangleGraph3 := by
  refine ⟨by decide, by decide, ?_⟩
  intro heq
  have h := congrArg (fun M => M ⟨0, by decide⟩ ⟨2, by decide⟩) heq
  have h1 : fwIter triangleGraph3 1 (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ = Trop.fin 100 :=
    by decide
  have h2 : fwClosure triangleGraph3 ⟨0, by decide⟩ ⟨2, by decide⟩ = Trop.fin 5 := by decide
  rw [h1, h2] at h
  exact absurd h (by decide)

/-! ============================================================================
    SECTION 9: ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

#print axioms ZedVerify.TropicalSemiringBellmanClosureSound.tropical_semiring_bellman_closure_sound
#print axioms ZedVerify.TropicalSemiringBellmanClosureSound.blockClosure_eq_fwClosure
#print axioms ZedVerify.TropicalSemiringBellmanClosureSound.neg_ctrl_1_negative_cycle_breaks_bellman_fixed_point
#print axioms ZedVerify.TropicalSemiringBellmanClosureSound.neg_ctrl_2_buggy_ijk_loop_order_fails_apsp
#print axioms ZedVerify.TropicalSemiringBellmanClosureSound.neg_ctrl_3_blocked_fw_omitting_schur_update_fails
#print axioms ZedVerify.TropicalSemiringBellmanClosureSound.neg_ctrl_4_premature_pivot_truncation_misses_shortest_path

end ZedVerify.TropicalSemiringBellmanClosureSound
