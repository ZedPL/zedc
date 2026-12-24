/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Automatic d-D Affine Wavefront Dynamic Programming Parallelization
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/AffineWavefrontDpSound.lean

  Complete zero-trust formal proofs covering Zed's automatic affine wavefront
  DP parallelization on a 2D `H × W` grid with dependence vectors
  `D = {(1, 0), (0, 1), (1, 1)}`, separating hyperplane normal `n = (1, 1)`,
  and anti-diagonal wavefront schedule `w(i, j) = i + j`, plus a general d-D
  affine separating-hyperplane lemma and two fail-closed negative-control
  counterexamples for the non-separating normal `n = (1, 0)`:

    Part 1 — d-D & 2D Affine Separating Hyperplane & Strict Wavefront Precedence
      - `dd_separating_implies_strict_order`
      - `nDiag_is_separating`
      - `affineTime_nDiag_eq_wavefront`
      - `separating_implies_strict_order`
      - `wavefront_strictly_earlier`
      - `wavefront_zero_intra_race`

    Part 2 — Zero Intra-Wavefront Data Races & Arbitrary Permutation Invariance
      - `evalCell_congr_deps`
      - `evalCell_congr_lt_wavefront`
      - `stepCell_comm_of_same_wavefront`
      - `execSchedule_wavefront_eq_par`
      - `wavefront_perm_invariant`

    Part 3 — Exact Equivalence to Lexicographical Row-Major Sequential Evaluation
      - `permuted_wavefront_exec_eq_dpSpec`
      - `wavefront_schedule_eq_dpSpec`
      - `rowMajor_exec_eq_dpSpec`
      - `wavefront_eq_rowMajor`
      - `permuted_wavefront_eq_rowMajor`

    Part 4 — Negative Controls (Non-Separating Normal `n = (1, 0)`)
      - `neg_non_separating_normal_intra_wavefront_race`
      - `neg_row_wavefront_race_diverges_from_rowMajor`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/AffineWavefrontDpSound.lean
-/

namespace ZedVerify.AffineWavefrontDpSound

/-! ============================================================================
    Part 1: d-D & 2D Affine Separating Hyperplane & Strict Wavefront Precedence
    ============================================================================ -/

/-- General `d`-D integer dot product on equal-length coordinate lists. -/
def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotList as bs

/-- Coordinate-wise difference of two `d`-D integer lattice points. -/
def subList : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a - b) :: subList as bs

private theorem dotList_sub (n dst src : List Int)
    (h1 : n.length = dst.length) (h2 : dst.length = src.length) :
    dotList n (subList dst src) = dotList n dst - dotList n src := by
  induction n generalizing dst src with
  | nil =>
    cases dst with
    | nil => cases src <;> simp [dotList]
    | cons _ _ => simp at h1
  | cons a as ih =>
    cases dst with
    | nil => simp at h1
    | cons x xs =>
      cases src with
      | nil => simp at h2
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at h1 h2
        simp only [dotList, subList]
        rw [ih xs ys h1 h2]
        have hDist : a * (x - y) = a * x - a * y := Int.mul_sub a x y
        omega

/-- **Theorem 1a (`dd_separating_implies_strict_order`)**:
    In arbitrary dimension `d`, if hyperplane normal `n` satisfies `n · d ≥ 1`
    for dependence vector `d = dst - src`, then `n · src < n · dst`. -/
theorem dd_separating_implies_strict_order
    (n dst src d : List Int)
    (hLen1 : n.length = dst.length)
    (hLen2 : dst.length = src.length)
    (hDiff : subList dst src = d)
    (hSep : dotList n d ≥ 1) :
    dotList n src < dotList n dst := by
  have hSub := dotList_sub n dst src hLen1 hLen2
  rw [hDiff] at hSub
  omega

/-- A 2D DP grid cell `(i, j)` with row `i` and column `j`. -/
abbrev Cell := Nat × Nat

/-- A 2D integer vector (dependence vector or hyperplane normal). -/
abbrev Vec2 := Int × Int

/-- Grid membership predicate for an `H × W` 2D DP table. -/
def InGrid (H W : Nat) (c : Cell) : Prop :=
  c.1 < H ∧ c.2 < W

/-- Canonical 2D DP dependence set `D = {(1, 0), (0, 1), (1, 1)}`. -/
def depSet : List Vec2 :=
  [(1, 0), (0, 1), (1, 1)]

/-- 2D integer dot product `n · d`. -/
def dot2 (n d : Vec2) : Int :=
  n.1 * d.1 + n.2 * d.2

/-- Hyperplane normal `n` separates dependence set `D` iff `n · d ≥ 1` for all `d ∈ D`. -/
def IsSeparatingHyperplane (n : Vec2) (D : List Vec2) : Prop :=
  ∀ d ∈ D, dot2 n d ≥ 1

/-- Anti-diagonal separating hyperplane normal `n = (1, 1)`. -/
def nDiag : Vec2 := (1, 1)

/-- Anti-diagonal wavefront index `w(i, j) = i + j`. -/
def wavefront (c : Cell) : Nat :=
  c.1 + c.2

/-- Affine schedule timestamp `t_n(i, j) = n · (i, j)`. -/
def affineTime (n : Vec2) (c : Cell) : Int :=
  dot2 n ((c.1 : Int), (c.2 : Int))

/-- Direct data-dependence relation: `dst` reads `src` via some `d ∈ D`. -/
def DependsOn (dst src : Cell) : Prop :=
  ∃ d ∈ depSet,
    (dst.1 : Int) - (src.1 : Int) = d.1 ∧
    (dst.2 : Int) - (src.2 : Int) = d.2

/-- **Theorem 1b (`nDiag_is_separating`)**:
    `n = (1, 1)` is a valid separating hyperplane for `D = {(1, 0), (0, 1), (1, 1)}`. -/
theorem nDiag_is_separating : IsSeparatingHyperplane nDiag depSet := by
  intro d hd
  simp only [depSet, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> decide

/-- **Theorem 1c (`affineTime_nDiag_eq_wavefront`)**:
    The affine schedule induced by `n = (1, 1)` equals the anti-diagonal wavefront `i + j`. -/
theorem affineTime_nDiag_eq_wavefront (c : Cell) :
    affineTime nDiag c = (wavefront c : Int) := by
  simp only [affineTime, nDiag, dot2, wavefront]
  omega

/-- **Theorem 1d (`separating_implies_strict_order`)**:
    Any separating hyperplane `n` for `D` assigns strictly earlier timestamps to
    every dependence source than to its consumer (`t_n(src) + 1 ≤ t_n(dst)`). -/
theorem separating_implies_strict_order
    (n : Vec2) (hSep : IsSeparatingHyperplane n depSet)
    {dst src : Cell} (hDep : DependsOn dst src) :
    affineTime n src < affineTime n dst := by
  rcases hDep with ⟨d, hd, h1, h2⟩
  have hPos : dot2 n d ≥ 1 := hSep d hd
  simp only [affineTime, dot2] at hPos ⊢
  have hEq : n.1 * (dst.1 : Int) + n.2 * (dst.2 : Int) -
             (n.1 * (src.1 : Int) + n.2 * (src.2 : Int)) =
             n.1 * d.1 + n.2 * d.2 := by
    rw [← h1, ← h2]
    have e1 : n.1 * ((dst.1 : Int) - (src.1 : Int)) =
              n.1 * (dst.1 : Int) - n.1 * (src.1 : Int) := Int.mul_sub _ _ _
    have e2 : n.2 * ((dst.2 : Int) - (src.2 : Int)) =
              n.2 * (dst.2 : Int) - n.2 * (src.2 : Int) := Int.mul_sub _ _ _
    omega
  omega

/-- **Theorem 1e (`wavefront_strictly_earlier`)**:
    Every cell `(i, j)` on wavefront `w` depends ONLY on cells on strictly earlier
    wavefronts `< w`. -/
theorem wavefront_strictly_earlier
    {dst src : Cell} (hDep : DependsOn dst src) :
    wavefront src < wavefront dst := by
  have h := separating_implies_strict_order nDiag nDiag_is_separating hDep
  rw [affineTime_nDiag_eq_wavefront, affineTime_nDiag_eq_wavefront] at h
  omega

/-- **Theorem 1f (`wavefront_zero_intra_race`)**:
    Two cells on the same anti-diagonal wavefront `w` have zero RAW/WAR
    dependencies in either direction (zero intra-wavefront data races). -/
theorem wavefront_zero_intra_race
    {c1 c2 : Cell} (hSame : wavefront c1 = wavefront c2) :
    ¬ DependsOn c1 c2 ∧ ¬ DependsOn c2 c1 := by
  constructor
  · intro hDep
    have hLt := wavefront_strictly_earlier hDep
    omega
  · intro hDep
    have hLt := wavefront_strictly_earlier hDep
    omega

/-- Any dependence source of an in-grid cell is also in-grid. -/
private theorem inGrid_of_dependsOn {H W : Nat} {dst src : Cell}
    (hIn : InGrid H W dst) (hDep : DependsOn dst src) :
    InGrid H W src := by
  rcases hIn with ⟨hi, hj⟩
  rcases hDep with ⟨d, hd, h1, h2⟩
  simp only [depSet, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> constructor <;> omega

/-! ============================================================================
    Part 2: 2D DP Semantics, Zero Intra-Wavefront Races & Permutation Invariance
    ============================================================================ -/

/-- A 2D DP table mapping grid coordinates to values of arbitrary type `α`. -/
abbrev Table (α : Type) := Cell → α

/-- Point update of cell `c` in table `T` with value `v`. -/
def writeCell {α : Type} (T : Table α) (c : Cell) (v : α) : Table α :=
  fun p => if p = c then v else T p

/-- A 2D DP recurrence kernel with dependence stencil `D = {(1, 0), (0, 1), (1, 1)}`.
    At cell `(i, j)`, `compute` receives the coordinates plus optional values from
    up `(i - 1, j)`, left `(i, j - 1)`, and diagonal `(i - 1, j - 1)`. -/
structure DpKernel (α : Type) where
  compute : Cell → Option α → Option α → Option α → α

/-- Evaluate the DP kernel at cell `c` against current table `T`. -/
def evalCell {α : Type} (K : DpKernel α) (T : Table α) (c : Cell) : α :=
  let up := match c.1 with
    | 0 => none
    | i' + 1 => some (T (i', c.2))
  let left := match c.2 with
    | 0 => none
    | j' + 1 => some (T (c.1, j'))
  let diag := match c.1, c.2 with
    | i' + 1, j' + 1 => some (T (i', j'))
    | _, _ => none
  K.compute c up left diag

/-- Execute a single cell update `T[c] := evalCell K T c`. -/
def stepCell {α : Type} (K : DpKernel α) (T : Table α) (c : Cell) : Table α :=
  writeCell T c (evalCell K T c)

/-- Execute a sequential list of cell updates in order. -/
def execSchedule {α : Type} (K : DpKernel α) (T : Table α) (sched : List Cell) : Table α :=
  sched.foldl (stepCell K) T

/-- Ideal synchronous parallel update of all cells in `xs` reading from snapshot `T`. -/
def parWavefrontStep {α : Type} (K : DpKernel α) (T : Table α) (xs : List Cell) : Table α :=
  fun p => if p ∈ xs then evalCell K T p else T p

private theorem dependsOn_up (i' j : Nat) : DependsOn (i' + 1, j) (i', j) := by
  refine ⟨(1, 0), by simp [depSet], ?_, ?_⟩ <;> omega

private theorem dependsOn_left (i j' : Nat) : DependsOn (i, j' + 1) (i, j') := by
  refine ⟨(0, 1), by simp [depSet], ?_, ?_⟩ <;> omega

private theorem dependsOn_diag (i' j' : Nat) : DependsOn (i' + 1, j' + 1) (i', j') := by
  refine ⟨(1, 1), by simp [depSet], ?_, ?_⟩ <;> omega

/-- **Theorem 2a (`evalCell_congr_deps`)**:
    `evalCell K T c` depends ONLY on table entries `src` with `DependsOn c src`. -/
theorem evalCell_congr_deps {α : Type} (K : DpKernel α) (T1 T2 : Table α) (c : Cell)
    (hAgree : ∀ src, DependsOn c src → T1 src = T2 src) :
    evalCell K T1 c = evalCell K T2 c := by
  rcases c with ⟨i, j⟩
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j' =>
      simp only [evalCell]
      rw [hAgree (0, j') (dependsOn_left 0 j')]
  | succ i' =>
    cases j with
    | zero =>
      simp only [evalCell]
      rw [hAgree (i', 0) (dependsOn_up i' 0)]
    | succ j' =>
      simp only [evalCell]
      rw [hAgree (i', j' + 1) (dependsOn_up i' (j' + 1))]
      rw [hAgree (i' + 1, j') (dependsOn_left (i' + 1) j')]
      rw [hAgree (i', j') (dependsOn_diag i' j')]

/-- **Theorem 2b (`evalCell_congr_lt_wavefront`)**:
    If `T1` and `T2` agree on all cells on strictly earlier wavefronts `< wavefront c`,
    then `evalCell K T1 c = evalCell K T2 c`. -/
theorem evalCell_congr_lt_wavefront {α : Type} (K : DpKernel α) (T1 T2 : Table α) (c : Cell)
    (hAgree : ∀ p, wavefront p < wavefront c → T1 p = T2 p) :
    evalCell K T1 c = evalCell K T2 c :=
  evalCell_congr_deps K T1 T2 c (fun _ hDep => hAgree _ (wavefront_strictly_earlier hDep))

/-- Writing a cell `c1` on the same wavefront as `c2` does not alter `evalCell` at `c2`. -/
private theorem evalCell_stepCell_same_wavefront {α : Type} (K : DpKernel α)
    (T : Table α) {c1 c2 : Cell} (hSame : wavefront c1 = wavefront c2) :
    evalCell K (stepCell K T c1) c2 = evalCell K T c2 := by
  apply evalCell_congr_deps
  intro src hDep
  have hNe : src ≠ c1 := by
    intro hEq
    subst hEq
    exact (wavefront_zero_intra_race hSame).2 hDep
  simp [stepCell, writeCell, hNe]

/-- **Theorem 2c (`stepCell_comm_of_same_wavefront`)**:
    Updates to any two cells on the same anti-diagonal wavefront commute. -/
theorem stepCell_comm_of_same_wavefront {α : Type} (K : DpKernel α)
    (T : Table α) {c1 c2 : Cell} (hSame : wavefront c1 = wavefront c2) :
    stepCell K (stepCell K T c1) c2 = stepCell K (stepCell K T c2) c1 := by
  funext p
  by_cases h12 : c1 = c2
  · subst h12; rfl
  · have hE2 : evalCell K (stepCell K T c1) c2 = evalCell K T c2 :=
      evalCell_stepCell_same_wavefront K T hSame
    have hE1 : evalCell K (stepCell K T c2) c1 = evalCell K T c1 :=
      evalCell_stepCell_same_wavefront K T hSame.symm
    change writeCell (stepCell K T c1) c2 (evalCell K (stepCell K T c1) c2) p =
           writeCell (stepCell K T c2) c1 (evalCell K (stepCell K T c2) c1) p
    rw [hE2, hE1]
    simp only [stepCell, writeCell]
    by_cases hp1 : p = c1
    · subst hp1
      simp [h12]
    · by_cases hp2 : p = c2
      · subst hp2
        simp [hp1]
      · simp [hp1, hp2]

/-- **Theorem 2d (`execSchedule_wavefront_eq_par`)**:
    Executing ANY list `xs` of cells all lying on wavefront `w` in sequential order
    produces the exact same table as the synchronous parallel wavefront update
    `parWavefrontStep K T xs`. -/
theorem execSchedule_wavefront_eq_par {α : Type} (K : DpKernel α)
    (T : Table α) (w : Nat) (xs : List Cell)
    (hAll : ∀ c ∈ xs, wavefront c = w) :
    execSchedule K T xs = parWavefrontStep K T xs := by
  induction xs generalizing T with
  | nil =>
    funext p
    simp [execSchedule, parWavefrontStep]
  | cons c rest ih =>
    have hc : wavefront c = w := hAll c (by simp)
    have hRest : ∀ x ∈ rest, wavefront x = w := fun x hx => hAll x (by simp [hx])
    have hStep : execSchedule K T (c :: rest) = execSchedule K (stepCell K T c) rest := rfl
    rw [hStep, ih (stepCell K T c) hRest]
    funext p
    simp only [parWavefrontStep, List.mem_cons]
    by_cases hpRest : p ∈ rest
    · have hpW : wavefront p = w := hRest p hpRest
      have hEval : evalCell K (stepCell K T c) p = evalCell K T p :=
        evalCell_stepCell_same_wavefront K T (hc.trans hpW.symm)
      simp [hpRest, hEval]
    · by_cases hpC : p = c
      · subst hpC
        simp [hpRest, stepCell, writeCell]
      · simp [hpRest, hpC, stepCell, writeCell]

/-- **Theorem 2e (`wavefront_perm_invariant`)**:
    Arbitrary parallel permutations `xs` and `ys` of the same wavefront `w`
    (covering the same set of cells on wavefront `w`) produce bit-identical
    output tables. -/
theorem wavefront_perm_invariant {α : Type} (K : DpKernel α)
    (T : Table α) (w : Nat) (xs ys : List Cell)
    (hXs : ∀ c ∈ xs, wavefront c = w)
    (hYs : ∀ c ∈ ys, wavefront c = w)
    (hSet : ∀ c, c ∈ xs ↔ c ∈ ys) :
    execSchedule K T xs = execSchedule K T ys := by
  rw [execSchedule_wavefront_eq_par K T w xs hXs,
      execSchedule_wavefront_eq_par K T w ys hYs]
  funext p
  simp only [parWavefrontStep]
  by_cases hp : p ∈ xs
  · have hp' : p ∈ ys := (hSet p).mp hp
    simp [hp, hp']
  · have hp' : p ∉ ys := fun h => hp ((hSet p).mpr h)
    simp [hp, hp']

/-! ============================================================================
    Part 3: Exact Equivalence to Lexicographical Row-Major Sequential Evaluation
    ============================================================================ -/

/-- Canonical, schedule-independent mathematical DP table on `H × W`, defined by
    well-founded recursion on `wavefront (i, j) = i + j`. -/
def dpSpec {α : Type} (K : DpKernel α) (H W : Nat) (init : Table α) : Cell → α
  | (i, j) =>
    if _h : i < H ∧ j < W then
      let up := match i with
        | 0 => none
        | i' + 1 => some (dpSpec K H W init (i', j))
      let left := match j with
        | 0 => none
        | j' + 1 => some (dpSpec K H W init (i, j'))
      let diag := match i, j with
        | i' + 1, j' + 1 => some (dpSpec K H W init (i', j'))
        | _, _ => none
      K.compute (i, j) up left diag
    else
      init (i, j)
termination_by c => c.1 + c.2

/-- Unfolding equation for `dpSpec` on any in-grid cell. -/
private theorem dpSpec_inGrid {α : Type} (K : DpKernel α) (H W : Nat) (init : Table α)
    {c : Cell} (hIn : InGrid H W c) :
    dpSpec K H W init c = evalCell K (dpSpec K H W init) c := by
  rcases c with ⟨i, j⟩
  rcases hIn with ⟨hi, hj⟩
  cases i <;> cases j <;> rw [dpSpec] <;> simp [evalCell, hi, hj]

/-- Unfolding equation for `dpSpec` on any out-of-grid cell. -/
private theorem dpSpec_outGrid {α : Type} (K : DpKernel α) (H W : Nat) (init : Table α)
    {c : Cell} (hOut : ¬ InGrid H W c) :
    dpSpec K H W init c = init c := by
  rcases c with ⟨i, j⟩
  rw [dpSpec]
  simp only [InGrid] at hOut
  simp only [hOut, dite_false]

/-- Cells of anti-diagonal wavefront `w` within the `H × W` grid. -/
def wavefrontCells (H W w : Nat) : List Cell :=
  (List.range H).filterMap fun i =>
    if i ≤ w then
      let j := w - i
      if j < W then some (i, j) else none
    else none

/-- Full anti-diagonal wavefront schedule covering `w = 0, 1, ..., H + W - 1`. -/
def wavefrontSchedule (H W : Nat) : List Cell :=
  (List.range (H + W)).flatMap (fun w => wavefrontCells H W w)

/-- Parameterized wavefront execution where each wavefront `w` may be executed
    in an arbitrary parallel permutation `perm w`. -/
def execPermutedWavefronts {α : Type} (K : DpKernel α) (H W : Nat)
    (init : Table α) (perm : Nat → List Cell) : Table α :=
  (List.range (H + W)).foldl (fun T w => execSchedule K T (perm w)) init

/-- Exact membership characterization of `wavefrontCells H W w`. -/
private theorem mem_wavefrontCells (H W w : Nat) (c : Cell) :
    c ∈ wavefrontCells H W w ↔ InGrid H W c ∧ wavefront c = w := by
  rcases c with ⟨i, j⟩
  simp only [wavefrontCells, List.mem_filterMap, List.mem_range, InGrid, wavefront]
  constructor
  · rintro ⟨i', hi', hSome⟩
    split at hSome
    · rename_i hLe
      split at hSome
      · rename_i hLt
        simp only [Option.some.injEq, Prod.mk.injEq] at hSome
        rcases hSome with ⟨rfl, rfl⟩
        exact ⟨⟨hi', hLt⟩, by omega⟩
      · simp at hSome
    · simp at hSome
  · rintro ⟨⟨hi, hj⟩, hEq⟩
    refine ⟨i, hi, ?_⟩
    have hLe : i ≤ w := by omega
    have hSub : w - i = j := by omega
    simp [hLe, hSub, hj]

/-- Fold invariant for executing wavefronts `0, 1, ..., k - 1` in arbitrary
    per-wavefront order `perm`. -/
private theorem permuted_wavefronts_prefix {α : Type} (K : DpKernel α) (H W : Nat)
    (init : Table α) (perm : Nat → List Cell)
    (hPerm : ∀ w c, c ∈ perm w ↔ InGrid H W c ∧ wavefront c = w)
    (k : Nat) :
    (∀ c, InGrid H W c → wavefront c < k →
      (List.range k).foldl (fun acc w => execSchedule K acc (perm w)) init c =
        dpSpec K H W init c) ∧
    (∀ c, ¬ InGrid H W c →
      (List.range k).foldl (fun acc w => execSchedule K acc (perm w)) init c = init c) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rcases ih with ⟨ihIn, ihOut⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hAll : ∀ c ∈ perm k, wavefront c = k := fun c hc => ((hPerm k c).mp hc).2
    rw [execSchedule_wavefront_eq_par K _ k (perm k) hAll]
    constructor
    · intro c hIn hLt
      simp only [parWavefrontStep]
      by_cases hMem : c ∈ perm k
      · simp only [hMem, ite_true]
        have hW : wavefront c = k := ((hPerm k c).mp hMem).2
        rw [dpSpec_inGrid K H W init hIn]
        apply evalCell_congr_deps
        intro src hDep
        have hSrcIn : InGrid H W src := inGrid_of_dependsOn hIn hDep
        have hSrcLt : wavefront src < k := by
          have := wavefront_strictly_earlier hDep
          omega
        exact ihIn src hSrcIn hSrcLt
      · simp only [hMem, ite_false]
        have hNe : wavefront c ≠ k := fun hEq => hMem ((hPerm k c).mpr ⟨hIn, hEq⟩)
        exact ihIn c hIn (by omega)
    · intro c hOut
      simp only [parWavefrontStep]
      have hNotMem : c ∉ perm k := fun hMem => hOut ((hPerm k c).mp hMem).1
      simp only [hNotMem, ite_false]
      exact ihOut c hOut

/-- **Theorem 3a (`permuted_wavefront_exec_eq_dpSpec`)**:
    Executing wavefronts `0 .. H + W - 1` in ANY arbitrary per-wavefront
    permutation `perm` computes the exact canonical DP table `dpSpec K H W init`. -/
theorem permuted_wavefront_exec_eq_dpSpec {α : Type} (K : DpKernel α) (H W : Nat)
    (init : Table α) (perm : Nat → List Cell)
    (hPerm : ∀ w c, c ∈ perm w ↔ InGrid H W c ∧ wavefront c = w) :
    execPermutedWavefronts K H W init perm = dpSpec K H W init := by
  have hPref := permuted_wavefronts_prefix K H W init perm hPerm (H + W)
  rcases hPref with ⟨hIn, hOut⟩
  funext c
  unfold execPermutedWavefronts
  by_cases hG : InGrid H W c
  · have hLt : wavefront c < H + W := by
      rcases hG with ⟨hi, hj⟩
      simp only [wavefront]
      omega
    exact hIn c hG hLt
  · rw [hOut c hG, dpSpec_outGrid K H W init hG]

private theorem foldl_flatMap {α β γ : Type} (f : α → β → α) (g : γ → List β)
    (xs : List γ) (init : α) :
    (xs.flatMap g).foldl f init = xs.foldl (fun acc x => (g x).foldl f acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    exact ih _

/-- **Theorem 3b (`wavefront_schedule_eq_dpSpec`)**:
    The concrete anti-diagonal `wavefrontSchedule H W` computes `dpSpec K H W init`. -/
theorem wavefront_schedule_eq_dpSpec {α : Type} (K : DpKernel α) (H W : Nat)
    (init : Table α) :
    execSchedule K init (wavefrontSchedule H W) = dpSpec K H W init := by
  unfold execSchedule wavefrontSchedule
  rw [foldl_flatMap]
  exact permuted_wavefront_exec_eq_dpSpec K H W init (wavefrontCells H W)
    (mem_wavefrontCells H W)

/-- Single row `i` cells `(i, 0), (i, 1), ..., (i, W - 1)` in column order. -/
def rowCells (i W : Nat) : List Cell :=
  (List.range W).map (fun j => (i, j))

/-- Lexicographical row-major sequential schedule over the `H × W` grid. -/
def rowMajorSchedule (H W : Nat) : List Cell :=
  (List.range H).flatMap (fun i => rowCells i W)

/-- Inner row-prefix invariant: executing columns `0 .. k - 1` of row `i`
    (given all earlier rows `< i` already match `dpSpec`) computes `dpSpec`
    on row `i` columns `< k` while preserving earlier rows and out-of-grid cells. -/
private theorem row_prefix_spec {α : Type} (K : DpKernel α) (H W : Nat)
    (init : Table α) (i : Nat) (hi : i < H)
    (T0 : Table α)
    (hPrev : ∀ c, InGrid H W c → c.1 < i → T0 c = dpSpec K H W init c)
    (hOut0 : ∀ c, ¬ InGrid H W c → T0 c = init c)
    (k : Nat) (hk : k ≤ W) :
    (∀ c, InGrid H W c → (c.1 < i ∨ (c.1 = i ∧ c.2 < k)) →
      execSchedule K T0 ((List.range k).map (fun j => (i, j))) c = dpSpec K H W init c) ∧
    (∀ c, ¬ InGrid H W c →
      execSchedule K T0 ((List.range k).map (fun j => (i, j))) c = init c) := by
  induction k with
  | zero =>
    constructor
    · intro c hIn hCond
      rcases hCond with hLt | ⟨_, hZero⟩
      · exact hPrev c hIn hLt
      · omega
    · exact hOut0
  | succ k ih =>
    rcases ih (by omega) with ⟨ihIn, ihOut⟩
    have hFold :
        execSchedule K T0 ((List.range (k + 1)).map (fun j => (i, j))) =
        stepCell K (execSchedule K T0 ((List.range k).map (fun j => (i, j)))) (i, k) := by
      simp [execSchedule, List.range_succ, List.map_append, List.foldl_append]
    rw [hFold]
    have hCurIn : InGrid H W (i, k) := ⟨hi, by omega⟩
    have hCurVal :
        evalCell K (execSchedule K T0 ((List.range k).map (fun j => (i, j)))) (i, k) =
          dpSpec K H W init (i, k) := by
      rw [dpSpec_inGrid K H W init hCurIn]
      apply evalCell_congr_deps
      intro src hDep
      have hSrcIn : InGrid H W src := inGrid_of_dependsOn hCurIn hDep
      have hLex : src.1 < i ∨ (src.1 = i ∧ src.2 < k) := by
        rcases hDep with ⟨d, hd, h1, h2⟩
        simp only [depSet, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> omega
      exact ihIn src hSrcIn hLex
    constructor
    · intro c hIn hCond
      simp only [stepCell, writeCell]
      by_cases hEq : c = (i, k)
      · subst hEq
        simpa using hCurVal
      · simp only [hEq, ite_false]
        have hPrevCond : c.1 < i ∨ (c.1 = i ∧ c.2 < k) := by
          rcases c with ⟨ci, cj⟩
          rcases hCond with hLt | ⟨rfl, hLt⟩
          · exact Or.inl hLt
          · right
            refine ⟨rfl, ?_⟩
            have : cj ≠ k := fun h => hEq (by rw [h])
            omega
        exact ihIn c hIn hPrevCond
    · intro c hOut
      simp only [stepCell, writeCell]
      have hNe : c ≠ (i, k) := fun hEq => hOut (hEq ▸ hCurIn)
      simp only [hNe, ite_false]
      exact ihOut c hOut

/-- Outer row-major prefix invariant: executing rows `0 .. r - 1` computes `dpSpec`
    on all in-grid cells with row `< r` and preserves out-of-grid cells. -/
private theorem rowMajor_prefix_spec {α : Type} (K : DpKernel α) (H W : Nat)
    (init : Table α) (r : Nat) (hr : r ≤ H) :
    (∀ c, InGrid H W c → c.1 < r →
      (List.range r).foldl (fun acc i => execSchedule K acc (rowCells i W)) init c =
        dpSpec K H W init c) ∧
    (∀ c, ¬ InGrid H W c →
      (List.range r).foldl (fun acc i => execSchedule K acc (rowCells i W)) init c = init c) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rcases ih (by omega) with ⟨ihIn, ihOut⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hRow := row_prefix_spec K H W init r (by omega)
      ((List.range r).foldl (fun acc i => execSchedule K acc (rowCells i W)) init)
      ihIn ihOut W (Nat.le_refl W)
    rcases hRow with ⟨hRowIn, hRowOut⟩
    constructor
    · intro c hIn hLt
      have hCond : c.1 < r ∨ (c.1 = r ∧ c.2 < W) := by
        rcases hIn with ⟨_, hj⟩
        omega
      exact hRowIn c hIn hCond
    · exact hRowOut

/-- **Theorem 3c (`rowMajor_exec_eq_dpSpec`)**:
    Lexicographical row-major sequential evaluation computes `dpSpec K H W init`. -/
theorem rowMajor_exec_eq_dpSpec {α : Type} (K : DpKernel α) (H W : Nat)
    (init : Table α) :
    execSchedule K init (rowMajorSchedule H W) = dpSpec K H W init := by
  unfold execSchedule rowMajorSchedule
  rw [foldl_flatMap]
  have hPref := rowMajor_prefix_spec K H W init H (Nat.le_refl H)
  rcases hPref with ⟨hIn, hOut⟩
  funext c
  by_cases hG : InGrid H W c
  · exact hIn c hG hG.1
  · rw [dpSpec_outGrid K H W init hG]
    exact hOut c hG

/-- **Theorem 3d (`wavefront_eq_rowMajor`)**:
    Anti-diagonal wavefront execution produces the EXACT same final table as
    lexicographical row-major sequential evaluation for any `H × W` grid,
    initial table `init`, and 2D DP kernel `K`. -/
theorem wavefront_eq_rowMajor {α : Type} (K : DpKernel α) (H W : Nat)
    (init : Table α) :
    execSchedule K init (wavefrontSchedule H W) =
    execSchedule K init (rowMajorSchedule H W) := by
  rw [wavefront_schedule_eq_dpSpec, rowMajor_exec_eq_dpSpec]

/-- **Theorem 3e (`permuted_wavefront_eq_rowMajor`)**:
    Wavefront execution under ANY arbitrary parallel intra-wavefront permutation
    `perm` produces the EXACT same final table as lexicographical row-major
    sequential evaluation. -/
theorem permuted_wavefront_eq_rowMajor {α : Type} (K : DpKernel α) (H W : Nat)
    (init : Table α) (perm : Nat → List Cell)
    (hPerm : ∀ w c, c ∈ perm w ↔ InGrid H W c ∧ wavefront c = w) :
    execPermutedWavefronts K H W init perm =
    execSchedule K init (rowMajorSchedule H W) := by
  rw [permuted_wavefront_exec_eq_dpSpec K H W init perm hPerm,
      rowMajor_exec_eq_dpSpec]

/-! ============================================================================
    Part 4: Negative Controls — Non-Separating Normal `n = (1, 0)`
    ============================================================================ -/

/-- Non-separating row-only hyperplane normal `n = (1, 0)`. -/
def nRow : Vec2 := (1, 0)

/-- **Negative Control 1 (`neg_non_separating_normal_intra_wavefront_race`)**:
    The non-separating normal `n = (1, 0)` violates `n · d ≥ 1` on `d = (0, 1)`
    (`n · (0, 1) = 0`), is NOT a separating hyperplane for `D`, and places
    dependent cells `(0, 0)` and `(0, 1)` on the SAME wavefront `0` (creating
    an intra-wavefront RAW data race). -/
theorem neg_non_separating_normal_intra_wavefront_race :
    dot2 nRow (0, 1) = 0 ∧
    ¬ IsSeparatingHyperplane nRow depSet ∧
    (affineTime nRow (0, 0) = affineTime nRow (0, 1) ∧ DependsOn (0, 1) (0, 0)) := by
  refine ⟨by decide, ?_, by decide, dependsOn_left 0 0⟩
  intro hSep
  have h := hSep (0, 1) (by simp [depSet])
  simp [nRow, dot2] at h

/-- Concrete 1D-along-row recurrence kernel that exposes the `n = (1, 0)` intra-wavefront
    race: `(0, 0) ↦ 1`, `(0, 1) ↦ T(0, 0) + 1`. -/
def raceKernel : DpKernel Nat where
  compute := fun _ _ left _ =>
    match left with
    | none => 1
    | some v => v + 1

/-- Zero-initialized table for the negative-control race witness. -/
def zeroTable : Table Nat := fun _ => 0

/-- **Negative Control 2 (`neg_row_wavefront_race_diverges_from_rowMajor`)**:
    Under the non-separating normal `n = (1, 0)`, row `0` (`[(0, 0), (0, 1)]`)
    is treated as a single parallel wavefront. Both:
    (a) executing row `0` in reversed intra-wavefront order `[(0, 1), (0, 0)]`, and
    (b) executing row `0` synchronously in parallel (`parWavefrontStep`)
    yield `T(0, 1) = 1 ≠ 2`, strictly diverging from lexicographical row-major
    sequential evaluation (`T(0, 1) = 2`). -/
theorem neg_row_wavefront_race_diverges_from_rowMajor :
    execSchedule raceKernel zeroTable [(0, 1), (0, 0)] ≠
      execSchedule raceKernel zeroTable (rowMajorSchedule 1 2) ∧
    parWavefrontStep raceKernel zeroTable [(0, 0), (0, 1)] ≠
      execSchedule raceKernel zeroTable (rowMajorSchedule 1 2) := by
  have hSched : rowMajorSchedule 1 2 = [(0, 0), (0, 1)] := by decide
  constructor
  · intro hEq
    have hVal := congrFun hEq (0, 1)
    rw [hSched] at hVal
    simp [execSchedule, stepCell, writeCell, evalCell, raceKernel, zeroTable] at hVal
  · intro hEq
    have hVal := congrFun hEq (0, 1)
    rw [hSched] at hVal
    simp [execSchedule, parWavefrontStep, stepCell, writeCell, evalCell,
          raceKernel, zeroTable] at hVal

/-! ============================================================================
    Zero-Trust Axiom Verification Guards (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.AffineWavefrontDpSound.dd_separating_implies_strict_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.dd_separating_implies_strict_order

/--
info: 'ZedVerify.AffineWavefrontDpSound.nDiag_is_separating' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.nDiag_is_separating

/--
info: 'ZedVerify.AffineWavefrontDpSound.affineTime_nDiag_eq_wavefront' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.affineTime_nDiag_eq_wavefront

/--
info: 'ZedVerify.AffineWavefrontDpSound.separating_implies_strict_order' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.separating_implies_strict_order

/--
info: 'ZedVerify.AffineWavefrontDpSound.wavefront_strictly_earlier' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.wavefront_strictly_earlier

/--
info: 'ZedVerify.AffineWavefrontDpSound.wavefront_zero_intra_race' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.wavefront_zero_intra_race

/--
info: 'ZedVerify.AffineWavefrontDpSound.evalCell_congr_deps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.evalCell_congr_deps

/--
info: 'ZedVerify.AffineWavefrontDpSound.evalCell_congr_lt_wavefront' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.evalCell_congr_lt_wavefront

/--
info: 'ZedVerify.AffineWavefrontDpSound.stepCell_comm_of_same_wavefront' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.stepCell_comm_of_same_wavefront

/--
info: 'ZedVerify.AffineWavefrontDpSound.execSchedule_wavefront_eq_par' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.execSchedule_wavefront_eq_par

/--
info: 'ZedVerify.AffineWavefrontDpSound.wavefront_perm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.wavefront_perm_invariant

/--
info: 'ZedVerify.AffineWavefrontDpSound.permuted_wavefront_exec_eq_dpSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.permuted_wavefront_exec_eq_dpSpec

/--
info: 'ZedVerify.AffineWavefrontDpSound.wavefront_schedule_eq_dpSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.wavefront_schedule_eq_dpSpec

/--
info: 'ZedVerify.AffineWavefrontDpSound.rowMajor_exec_eq_dpSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.rowMajor_exec_eq_dpSpec

/--
info: 'ZedVerify.AffineWavefrontDpSound.wavefront_eq_rowMajor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.wavefront_eq_rowMajor

/--
info: 'ZedVerify.AffineWavefrontDpSound.permuted_wavefront_eq_rowMajor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.permuted_wavefront_eq_rowMajor

/--
info: 'ZedVerify.AffineWavefrontDpSound.neg_non_separating_normal_intra_wavefront_race' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.neg_non_separating_normal_intra_wavefront_race

/--
info: 'ZedVerify.AffineWavefrontDpSound.neg_row_wavefront_race_diverges_from_rowMajor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AffineWavefrontDpSound.neg_row_wavefront_race_diverges_from_rowMajor

end ZedVerify.AffineWavefrontDpSound
