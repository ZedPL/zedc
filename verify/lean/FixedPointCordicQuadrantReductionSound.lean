/-
  CLAUDE_AUDIT G20 — Fixed-Point CORDIC Quadrant Range Reduction & Convergence Bound Soundness.

  Models & Formally Verifies (`zed/backend/mcu_full/cordic_fixed.zed`):
  1. Exact Q40 fixed-point constants (`Q40_ONE`, `Q40_HALF_PI`, `Q40_PI`, `Q40_TWO_PI`,
     `Q40_K_CIRC`, `CIRC_ITERS = 38`) and total shift-add angle table `atanQ40 (i : Nat)`.
  2. Volder/Walther CORDIC convergence criteria on the exact Q40 table:
     - Total angular span `totalSum atanQ40 38 ≥ Q40_HALF_PI` (covers `[-π/2, π/2]`).
     - Step-wise tail domination `atanQ40 k ≤ tailSum atanQ40 (k + 1) 38 + atanQ40 37`
       for every `k < 38`.
  3. Parametric & Q40 quadrant range reduction `reduceAngle`:
     - Euclidean-division folding into `z0 ∈ [-π, π)` and `zRed ∈ [-π/2, π/2]`.
     - Exact congruence `zIn = zRed + k * twoPi + m * pi` with `m = 0` iff `flip = false`
       and `m ∈ {-1, 1}` iff `flip = true`.
     - Full `2π`-periodicity, idempotence on `[-π/2, π/2]`, and 4-quadrant sign characterization.
  4. Trigonometric parity, quadrant reconstruction, and error-bound transfer:
     - Exact sine/cosine reconstruction soundness on any `TrigModel`.
     - Preservation of sine odd parity (`sin(-z) = -sin(z)`) and cosine even parity
       (`cos(-z) = cos(z)`) through folding and sign reconstruction.
     - Zero-amplification error-bound transfer: any `ε`-accurate kernel on `[-π/2, π/2]`
       remains `ε`-accurate on all `zIn : Int`.
  5. Executable shift-add circular CORDIC kernel (`cordicRunWith`, `cordicCircQ40`, `qRoundShift`,
     `cordicSinQ30`, `cordicCosQ30`):
     - General inductive residual-angle convergence theorem `|z_N| ≤ α_{N-1}`.
     - Instantiated Q40 convergence bound `|z_38| ≤ 8` (`2^-37 rad`, strictly sub-ULP in Q1.30).
     - Ties-to-even shift rounding odd parity and half-ULP error bound.
  6. Concrete negative-control refutation theorems (`¬ ...`) and executable `rfl`/`decide`
     witnesses matching `CLAUDE_AUDIT.md` G20 (`sin(3)`, `cos(3)`, `sin(100)`, `cos(100)`, etc.).

  Standalone zero-trust Lean 4.36 proof (Init only, zero Mathlib, zero custom axioms, zero incomplete proofs).
-/

namespace ZedVerify.FixedPointCordicQuadrantReductionSound

/-! ============================================================================
    PART 1: EXACT Q40 CONSTANTS & SHIFT-ADD ATAN TABLE (`cordic_fixed.zed`)
    ============================================================================ -/

def Q40_SHIFT : Nat := 40
def Q30_TO_Q40 : Nat := 10
def Q16_TO_Q40 : Nat := 24
def CIRC_ITERS : Nat := 38

def Q40_ONE : Int := 1099511627776
def Q40_K_CIRC : Int := 667681663043
def Q40_HALF_PI : Int := 1727108826179
def Q40_PI : Int := 3454217652358
def Q40_TWO_PI : Int := 6908435304715

/-- Exact Q40 `atan(2^-i)` table matching `atan_q40` in `zed/backend/mcu_full/cordic_fixed.zed`. -/
def atanQ40 (i : Nat) : Int :=
  match i with
  | 0 => 863554413089
  | 1 => 509785937287
  | 2 => 269356888665
  | 3 => 136729762476
  | 4 => 68630207382
  | 5 => 34348560106
  | 6 => 17178471287
  | 7 => 8589759836
  | 8 => 4294945451
  | 9 => 2147480917
  | 10 => 1073741483
  | 11 => 536870869
  | 12 => 268435451
  | 13 => 134217727
  | k => if k ≤ Q40_SHIFT then (2 : Int) ^ (Q40_SHIFT - k) else 0

/-- Tail sum `∑_{i = k}^{n - 1} α(i)` of an angle schedule `α`. -/
def tailSum (α : Nat → Int) (k n : Nat) : Int :=
  match n with
  | 0 => 0
  | m + 1 => if k ≤ m then tailSum α k m + α m else 0

/-- Total angular reach `∑_{i = 0}^{n - 1} α(i)` of an angle schedule `α`. -/
def totalSum (α : Nat → Int) (n : Nat) : Int := tailSum α 0 n

theorem q40_pi_eq_two_half_pi : Q40_PI = 2 * Q40_HALF_PI := by decide

theorem q40_two_pi_relation : Q40_TWO_PI = 2 * Q40_PI - 1 ∧ 0 < Q40_TWO_PI := by decide

theorem atanQ40_nonneg (i : Nat) : 0 ≤ atanQ40 i := by
  unfold atanQ40
  split <;> try omega
  split
  · exact Int.pow_nonneg (by decide)
  · omega

theorem atanQ40_last_circ : atanQ40 (CIRC_ITERS - 1) = 8 := by decide

/-- Helper: splitting `tailSum` at its left endpoint `k < n`. -/
theorem tailSum_eq_add_succ (α : Nat → Int) {k n : Nat} (hkn : k < n) :
    tailSum α k n = α k + tailSum α (k + 1) n := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold tailSum
    by_cases hkm : k = m
    · subst hkm
      have h2 : ¬ (k + 1 ≤ k) := by omega
      have h3 : tailSum α k k = 0 := by
        cases k with
        | zero => rfl
        | succ j =>
          unfold tailSum
          have : ¬ (j + 1 ≤ j) := by omega
          simp [this]
      simp [h2, h3]
    · have hlt : k < m := by omega
      have hle : k ≤ m := Nat.le_of_lt hlt
      have hle1 : k + 1 ≤ m := by omega
      simp [hle, hle1, ih hlt]
      omega

/-- Helper: `tailSum` is zero when `k ≥ n`. -/
theorem tailSum_eq_zero_of_ge (α : Nat → Int) {k n : Nat} (h : n ≤ k) :
    tailSum α k n = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold tailSum
    have hnot : ¬ (k ≤ m) := by omega
    simp [hnot]

/-- Total angular reach of the 38-step Q40 CORDIC table strictly covers `Q40_HALF_PI`. -/
theorem cordic_q40_total_reach_covers_half_pi :
    Q40_HALF_PI ≤ totalSum atanQ40 CIRC_ITERS := by decide

/-- Exact Volder/Walther tail-domination check on the 38-step Q40 `atanQ40` schedule. -/
def tailDomCheck (n : Nat) : Bool :=
  (List.range n).all fun k =>
    decide (atanQ40 k ≤ tailSum atanQ40 (k + 1) n + atanQ40 (n - 1))

theorem tailDomCheck_circ_true : tailDomCheck CIRC_ITERS = true := by decide

theorem atanQ40_tail_domination {k : Nat} (hk : k < CIRC_ITERS) :
    atanQ40 k ≤ tailSum atanQ40 (k + 1) CIRC_ITERS + atanQ40 (CIRC_ITERS - 1) := by
  have h := tailDomCheck_circ_true
  unfold tailDomCheck at h
  rw [List.all_eq_true] at h
  have hmem : k ∈ List.range CIRC_ITERS := List.mem_range.mpr hk
  exact of_decide_eq_true (h k hmem)

theorem atanQ40_antitone_circ {k : Nat} (hk : k < CIRC_ITERS) :
    atanQ40 (k + 1) ≤ atanQ40 k := by
  have h : (List.range CIRC_ITERS).all (fun i => decide (atanQ40 (i + 1) ≤ atanQ40 i)) = true := by
    decide
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h k (List.mem_range.mpr hk))

/-! ============================================================================
    PART 2: PARAMETRIC & Q40 QUADRANT RANGE REDUCTION
    ============================================================================ -/

/-- A fixed-point angular grid parameterizing `π/2`, `π`, and `2π` (covering both exact
    `twoPi = 2 * pi` grids and `cordic_fixed.zed`'s rounded `Q40_TWO_PI = 2 * Q40_PI - 1`). -/
structure AngleGrid where
  halfPi : Int
  pi : Int
  twoPi : Int
  halfPi_pos : 0 < halfPi
  pi_eq : pi = 2 * halfPi
  twoPi_lo : 3 * halfPi < twoPi
  twoPi_hi : twoPi ≤ 2 * pi

def q40Grid : AngleGrid where
  halfPi := Q40_HALF_PI
  pi := Q40_PI
  twoPi := Q40_TWO_PI
  halfPi_pos := by decide
  pi_eq := by decide
  twoPi_lo := by decide
  twoPi_hi := by decide

def exactQ40Grid : AngleGrid where
  halfPi := Q40_HALF_PI
  pi := Q40_PI
  twoPi := 2 * Q40_PI
  halfPi_pos := by decide
  pi_eq := by decide
  twoPi_lo := by decide
  twoPi_hi := by decide

theorem AngleGrid.pi_pos (g : AngleGrid) : 0 < g.pi := by
  have := g.halfPi_pos; have := g.pi_eq; omega

theorem AngleGrid.twoPi_pos (g : AngleGrid) : 0 < g.twoPi := by
  have := g.halfPi_pos; have := g.twoPi_lo; omega

/-- Canonical trigonometric quadrant classification after `2π` reduction into `[-π, π)`. -/
inductive Quadrant where
  | q1  -- [0, π/2]
  | q2  -- (π/2, π)
  | q3  -- [-π, -π/2)
  | q4  -- [-π/2, 0)
  deriving DecidableEq, Repr

/-- Output of fixed-point quadrant range reduction. -/
structure ReducedAngle where
  k : Int
  z0 : Int
  zRed : Int
  flip : Bool
  quad : Quadrant
  deriving DecidableEq, Repr

/-- Fixed-point quadrant range reduction matching `cordic_circ_scalar_q40` in `cordic_fixed.zed`.
    In Lean 4 `Init`, `/` and `%` on `Int` are Euclidean division (`Int.ediv`/`Int.emod`). -/
def reduceAngle (g : AngleGrid) (zIn : Int) : ReducedAngle :=
  let k := (zIn + g.pi) / g.twoPi
  let z0 := zIn - k * g.twoPi
  let flip := decide (z0 > g.halfPi ∨ z0 < -g.halfPi)
  let zRed :=
    if z0 > g.halfPi then z0 - g.pi
    else if z0 < -g.halfPi then z0 + g.pi
    else z0
  let quad :=
    if z0 > g.halfPi then .q2
    else if z0 < -g.halfPi then .q3
    else if z0 < 0 then .q4
    else .q1
  { k, z0, zRed, flip, quad }

def reduceAngleQ40 (zIn : Int) : ReducedAngle := reduceAngle q40Grid zIn

/-- First-stage `2π` reduction lands strictly in `[-π, π)`. -/
theorem reduceAngle_z0_bounds (g : AngleGrid) (zIn : Int) :
    -g.pi ≤ (reduceAngle g zIn).z0 ∧ (reduceAngle g zIn).z0 < g.pi := by
  unfold reduceAngle
  dsimp only
  have hpos : 0 < g.twoPi := g.twoPi_pos
  have hne : g.twoPi ≠ 0 := Int.ne_of_gt hpos
  have hdiv : g.twoPi * ((zIn + g.pi) / g.twoPi) + (zIn + g.pi) % g.twoPi = zIn + g.pi :=
    Int.mul_ediv_add_emod (zIn + g.pi) g.twoPi
  have hmod_lo : 0 ≤ (zIn + g.pi) % g.twoPi := Int.emod_nonneg (zIn + g.pi) hne
  have hmod_hi : (zIn + g.pi) % g.twoPi < g.twoPi := Int.emod_lt_of_pos (zIn + g.pi) hpos
  have htwo_hi : g.twoPi ≤ 2 * g.pi := g.twoPi_hi
  have hmul : ((zIn + g.pi) / g.twoPi) * g.twoPi = g.twoPi * ((zIn + g.pi) / g.twoPi) :=
    Int.mul_comm _ _
  omega

/-- Primary Range Reduction Soundness Theorem: every integer input angle `zIn` folds into
    `[-π/2, π/2]`. -/
theorem reduceAngle_zRed_in_half_pi (g : AngleGrid) (zIn : Int) :
    -g.halfPi ≤ (reduceAngle g zIn).zRed ∧ (reduceAngle g zIn).zRed ≤ g.halfPi := by
  have ⟨hlo, hhi⟩ := reduceAngle_z0_bounds g zIn
  have hpi : g.pi = 2 * g.halfPi := g.pi_eq
  unfold reduceAngle at hlo hhi ⊢
  dsimp only at hlo hhi ⊢
  split
  · omega
  · split <;> omega

/-- Exact modular congruence between `zIn` and `zRed` with half-turn multiplicity `m ∈ {-1, 0, 1}`. -/
theorem reduceAngle_congruence (g : AngleGrid) (zIn : Int) :
    ∃ m : Int,
      zIn = (reduceAngle g zIn).zRed + (reduceAngle g zIn).k * g.twoPi + m * g.pi ∧
      (if (reduceAngle g zIn).flip then (m = 1 ∨ m = -1) else m = 0) := by
  unfold reduceAngle
  dsimp only
  by_cases h1 : zIn - ((zIn + g.pi) / g.twoPi) * g.twoPi > g.halfPi
  · refine ⟨1, ?_, ?_⟩
    · simp [h1]; omega
    · simp [h1]
  · by_cases h2 : zIn - ((zIn + g.pi) / g.twoPi) * g.twoPi < -g.halfPi
    · refine ⟨-1, ?_, ?_⟩
      · simp [h1, h2]; omega
      · simp [h1, h2]
    · refine ⟨0, ?_, ?_⟩
      · simp [h1, h2]
      · simp [h1, h2]

/-- Angles already in `[-π/2, π/2]` are fixed points of `reduceAngle` with `k = 0` and `flip = false`. -/
theorem reduceAngle_fixed_on_half_pi (g : AngleGrid) {z : Int}
    (hlo : -g.halfPi ≤ z) (hhi : z ≤ g.halfPi) :
    (reduceAngle g z).zRed = z ∧ (reduceAngle g z).flip = false ∧ (reduceAngle g z).k = 0 := by
  have hpi : g.pi = 2 * g.halfPi := g.pi_eq
  have htwo_lo : 3 * g.halfPi < g.twoPi := g.twoPi_lo
  have hnonneg : 0 ≤ z + g.pi := by omega
  have hlt : z + g.pi < g.twoPi := by omega
  have hk0 : (z + g.pi) / g.twoPi = 0 := Int.ediv_eq_zero_of_lt hnonneg hlt
  unfold reduceAngle
  dsimp only
  rw [hk0]
  have hsub : z - 0 * g.twoPi = z := by omega
  rw [hsub]
  have hn1 : ¬ (z > g.halfPi) := by omega
  have hn2 : ¬ (z < -g.halfPi) := by omega
  simp [hn1, hn2]

/-- Idempotence of range reduction: reducing an already reduced angle is a no-op. -/
theorem reduceAngle_idempotent (g : AngleGrid) (zIn : Int) :
    (reduceAngle g (reduceAngle g zIn).zRed).zRed = (reduceAngle g zIn).zRed ∧
    (reduceAngle g (reduceAngle g zIn).zRed).flip = false := by
  have ⟨hlo, hhi⟩ := reduceAngle_zRed_in_half_pi g zIn
  have ⟨h1, h2, _⟩ := reduceAngle_fixed_on_half_pi g hlo hhi
  exact ⟨h1, h2⟩

/-- Exact `2π`-periodicity of quadrant range reduction for all integer turns `n : Int`. -/
theorem reduceAngle_periodic (g : AngleGrid) (zIn n : Int) :
    (reduceAngle g (zIn + n * g.twoPi)).z0 = (reduceAngle g zIn).z0 ∧
    (reduceAngle g (zIn + n * g.twoPi)).zRed = (reduceAngle g zIn).zRed ∧
    (reduceAngle g (zIn + n * g.twoPi)).flip = (reduceAngle g zIn).flip ∧
    (reduceAngle g (zIn + n * g.twoPi)).quad = (reduceAngle g zIn).quad := by
  have hpos : 0 < g.twoPi := g.twoPi_pos
  have hne : g.twoPi ≠ 0 := Int.ne_of_gt hpos
  have hadd : zIn + n * g.twoPi + g.pi = (zIn + g.pi) + n * g.twoPi := by omega
  have hk : (zIn + n * g.twoPi + g.pi) / g.twoPi = (zIn + g.pi) / g.twoPi + n := by
    rw [hadd, Int.add_mul_ediv_right _ _ hne]
  have hz0 : (zIn + n * g.twoPi) - ((zIn + g.pi) / g.twoPi + n) * g.twoPi =
      zIn - ((zIn + g.pi) / g.twoPi) * g.twoPi := by
    rw [Int.add_mul]; omega
  unfold reduceAngle
  dsimp only
  rw [hk, hz0]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Complete 4-quadrant sign and flip-bit characterization of `reduceAngle`. -/
theorem reduceAngle_quadrant_spec (g : AngleGrid) (zIn : Int) :
    let r := reduceAngle g zIn
    match r.quad with
    | .q1 => 0 ≤ r.zRed ∧ r.zRed ≤ g.halfPi ∧ r.flip = false
    | .q2 => -g.halfPi < r.zRed ∧ r.zRed < g.halfPi ∧ r.zRed < 0 ∧ r.flip = true
    | .q3 => 0 ≤ r.zRed ∧ r.zRed < g.halfPi ∧ r.flip = true
    | .q4 => -g.halfPi ≤ r.zRed ∧ r.zRed < 0 ∧ r.flip = false := by
  have ⟨hlo, hhi⟩ := reduceAngle_z0_bounds g zIn
  have hpi : g.pi = 2 * g.halfPi := g.pi_eq
  unfold reduceAngle at hlo hhi ⊢
  dsimp only at hlo hhi ⊢
  by_cases h1 : zIn - ((zIn + g.pi) / g.twoPi) * g.twoPi > g.halfPi
  · simp [h1]; omega
  · by_cases h2 : zIn - ((zIn + g.pi) / g.twoPi) * g.twoPi < -g.halfPi
    · simp [h1, h2]; omega
    · by_cases h3 : zIn - ((zIn + g.pi) / g.twoPi) * g.twoPi < 0
      · simp [h1, h2, h3]; omega
      · simp [h1, h2, h3]; omega

/-! ============================================================================
    PART 3: TRIGONOMETRIC PARITY, RECONSTRUCTION & ERROR-BOUND SOUNDNESS
    ============================================================================ -/

/-- Algebraic specification of sine and cosine on an `AngleGrid`. -/
structure TrigModel (g : AngleGrid) where
  sinFn : Int → Int
  cosFn : Int → Int
  sin_odd : ∀ z, sinFn (-z) = -sinFn z
  cos_even : ∀ z, cosFn (-z) = cosFn z
  sin_periodic : ∀ z n, sinFn (z + n * g.twoPi) = sinFn z
  cos_periodic : ∀ z n, cosFn (z + n * g.twoPi) = cosFn z
  sin_shift_pi : ∀ z, sinFn (z + g.pi) = -sinFn z
  cos_shift_pi : ∀ z, cosFn (z + g.pi) = -cosFn z
  sin_nonneg_q1 : ∀ z, 0 ≤ z → z ≤ g.halfPi → 0 ≤ sinFn z
  cos_nonneg_half_pi : ∀ z, -g.halfPi ≤ z → z ≤ g.halfPi → 0 ≤ cosFn z

theorem TrigModel.sin_sub_pi {g : AngleGrid} (T : TrigModel g) (z : Int) :
    T.sinFn (z - g.pi) = -T.sinFn z := by
  have h := T.sin_shift_pi (z - g.pi)
  have heq : z - g.pi + g.pi = z := by omega
  rw [heq] at h
  omega

theorem TrigModel.cos_sub_pi {g : AngleGrid} (T : TrigModel g) (z : Int) :
    T.cosFn (z - g.pi) = -T.cosFn z := by
  have h := T.cos_shift_pi (z - g.pi)
  have heq : z - g.pi + g.pi = z := by omega
  rw [heq] at h
  omega

/-- Quadrant sign reconstruction from reduced `(sin, cos)` and `flip` bit. -/
def reconstructSinCos (flip : Bool) (s c : Int) : Int × Int :=
  if flip then (-s, -c) else (s, c)

/-- Full range-reduced evaluation using any core `(coreSin, coreCos)` on `[-π/2, π/2]`. -/
def evalReduced (g : AngleGrid) (coreSin coreCos : Int → Int) (zIn : Int) : Int × Int :=
  let r := reduceAngle g zIn
  reconstructSinCos r.flip (coreSin r.zRed) (coreCos r.zRed)

/-- Exact Reconstruction Soundness Theorem: folding into `[-π/2, π/2]` followed by
    `reconstructSinCos` exactly recovers `(T.sinFn zIn, T.cosFn zIn)` for every `zIn : Int`. -/
theorem evalReduced_exact_sound (g : AngleGrid) (T : TrigModel g) (zIn : Int) :
    evalReduced g T.sinFn T.cosFn zIn = (T.sinFn zIn, T.cosFn zIn) := by
  have ⟨m, hcong, hm⟩ := reduceAngle_congruence g zIn
  unfold evalReduced reconstructSinCos
  dsimp only
  cases hflip : (reduceAngle g zIn).flip
  · rw [hflip] at hm
    simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
    subst hm
    have hz : zIn = (reduceAngle g zIn).zRed + (reduceAngle g zIn).k * g.twoPi := by omega
    conv => rhs; rw [hz, T.sin_periodic, T.cos_periodic]
  · rw [hflip] at hm
    simp only [↓reduceIte] at hm ⊢
    rcases hm with rfl | rfl
    · have hz : zIn = ((reduceAngle g zIn).zRed + g.pi) + (reduceAngle g zIn).k * g.twoPi := by omega
      conv => rhs; rw [hz, T.sin_periodic, T.cos_periodic, T.sin_shift_pi, T.cos_shift_pi]
    · have hz : zIn = ((reduceAngle g zIn).zRed - g.pi) + (reduceAngle g zIn).k * g.twoPi := by omega
      conv => rhs; rw [hz, T.sin_periodic, T.cos_periodic, T.sin_sub_pi, T.cos_sub_pi]

/-- Negation symmetry of `reduceAngle` on exact `2π = 2·π` grids:
    either `z0 = -π` (where `-(-π) = π` wraps to `-π`, keeping `zRed = 0` and `flip = true`)
    or `z0 ∈ (-π, π)` where `(-zIn)` maps to `-z0`, negating `zRed` and preserving `flip`. -/
theorem reduceAngle_neg_exact (g : AngleGrid) (hExact : g.twoPi = 2 * g.pi) (zIn : Int) :
    ((reduceAngle g zIn).z0 = -g.pi ∧
      (reduceAngle g (-zIn)).zRed = 0 ∧ (reduceAngle g zIn).zRed = 0 ∧
      (reduceAngle g (-zIn)).flip = true ∧ (reduceAngle g zIn).flip = true) ∨
    ((reduceAngle g (-zIn)).zRed = -(reduceAngle g zIn).zRed ∧
      (reduceAngle g (-zIn)).flip = (reduceAngle g zIn).flip) := by
  have ⟨hlo, hhi⟩ := reduceAngle_z0_bounds g zIn
  have hpi : g.pi = 2 * g.halfPi := g.pi_eq
  have hhp : 0 < g.halfPi := g.halfPi_pos
  have hz0_def : (reduceAngle g zIn).z0 = zIn - (reduceAngle g zIn).k * g.twoPi := rfl
  by_cases hneg_pi : (reduceAngle g zIn).z0 = -g.pi
  · left
    have hzIn : zIn = -g.pi + (reduceAngle g zIn).k * g.twoPi := by omega
    have hneg_zIn : -zIn = -g.pi + (1 - (reduceAngle g zIn).k) * g.twoPi := by
      have : (1 - (reduceAngle g zIn).k) * g.twoPi = g.twoPi - (reduceAngle g zIn).k * g.twoPi := by
        rw [Int.sub_mul, Int.one_mul]
      omega
    have hper := reduceAngle_periodic g (-g.pi) (1 - (reduceAngle g zIn).k)
    have hbase : (reduceAngle g (-g.pi)).zRed = 0 ∧ (reduceAngle g (-g.pi)).flip = true := by
      unfold reduceAngle
      dsimp only
      have h0 : (-g.pi + g.pi) / g.twoPi = 0 := by
        have : -g.pi + g.pi = 0 := by omega
        rw [this]; exact Int.zero_ediv g.twoPi
      rw [h0]
      have hsub : -g.pi - 0 * g.twoPi = -g.pi := by omega
      rw [hsub]
      have hn1 : ¬ (-g.pi > g.halfPi) := by omega
      have h2 : -g.pi < -g.halfPi := by omega
      simp [hn1, h2]; omega
    have hr_red : (reduceAngle g zIn).zRed = 0 ∧ (reduceAngle g zIn).flip = true := by
      have hp2 := reduceAngle_periodic g (-g.pi) (reduceAngle g zIn).k
      rw [← hzIn] at hp2
      exact ⟨hp2.2.1.trans hbase.1, hp2.2.2.1.trans hbase.2⟩
    refine ⟨hneg_pi, ?_, hr_red.1, ?_, hr_red.2⟩
    · rw [hneg_zIn]; exact hper.2.1.trans hbase.1
    · rw [hneg_zIn]; exact hper.2.2.1.trans hbase.2
  · right
    have hneg_zIn : -zIn = (-(reduceAngle g zIn).z0) + (-(reduceAngle g zIn).k) * g.twoPi := by
      have : (-(reduceAngle g zIn).k) * g.twoPi = -((reduceAngle g zIn).k * g.twoPi) :=
        Int.neg_mul (reduceAngle g zIn).k g.twoPi
      omega
    have hper := reduceAngle_periodic g (-(reduceAngle g zIn).z0) (-(reduceAngle g zIn).k)
    have hdiv0 : (-(reduceAngle g zIn).z0 + g.pi) / g.twoPi = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have hneg_eval : (reduceAngle g (-zIn)).zRed =
        (if -(reduceAngle g zIn).z0 > g.halfPi then -(reduceAngle g zIn).z0 - g.pi
         else if -(reduceAngle g zIn).z0 < -g.halfPi then -(reduceAngle g zIn).z0 + g.pi
         else -(reduceAngle g zIn).z0) ∧
        (reduceAngle g (-zIn)).flip =
          decide (-(reduceAngle g zIn).z0 > g.halfPi ∨ -(reduceAngle g zIn).z0 < -g.halfPi) := by
      rw [hneg_zIn, hper.2.1, hper.2.2.1]
      have hgen : ∀ w : Int, (w + g.pi) / g.twoPi = 0 →
          (reduceAngle g w).zRed = (if w > g.halfPi then w - g.pi else if w < -g.halfPi then w + g.pi else w) ∧
          (reduceAngle g w).flip = decide (w > g.halfPi ∨ w < -g.halfPi) := by
        intro w hw
        unfold reduceAngle; dsimp only; rw [hw]
        have hsub : w - 0 * g.twoPi = w := by omega
        rw [hsub]; exact ⟨rfl, rfl⟩
      exact hgen (-(reduceAngle g zIn).z0) hdiv0
    rw [hneg_eval.1, hneg_eval.2]
    change (if -(reduceAngle g zIn).z0 > g.halfPi then -(reduceAngle g zIn).z0 - g.pi
            else if -(reduceAngle g zIn).z0 < -g.halfPi then -(reduceAngle g zIn).z0 + g.pi
            else -(reduceAngle g zIn).z0) =
        -(if (reduceAngle g zIn).z0 > g.halfPi then (reduceAngle g zIn).z0 - g.pi
          else if (reduceAngle g zIn).z0 < -g.halfPi then (reduceAngle g zIn).z0 + g.pi
          else (reduceAngle g zIn).z0) ∧
      decide (-(reduceAngle g zIn).z0 > g.halfPi ∨ -(reduceAngle g zIn).z0 < -g.halfPi) =
      decide ((reduceAngle g zIn).z0 > g.halfPi ∨ (reduceAngle g zIn).z0 < -g.halfPi)
    constructor
    · by_cases hc1 : (reduceAngle g zIn).z0 > g.halfPi
      · have hc1' : ¬ (-(reduceAngle g zIn).z0 > g.halfPi) := by omega
        have hc2' : -(reduceAngle g zIn).z0 < -g.halfPi := by omega
        simp [hc1, hc1', hc2']; omega
      · by_cases hc2 : (reduceAngle g zIn).z0 < -g.halfPi
        · have hc1' : -(reduceAngle g zIn).z0 > g.halfPi := by omega
          simp [hc1, hc2, hc1']; omega
        · have hc1' : ¬ (-(reduceAngle g zIn).z0 > g.halfPi) := by omega
          have hc2' : ¬ (-(reduceAngle g zIn).z0 < -g.halfPi) := by omega
          simp [hc1, hc2, hc1', hc2']
    · by_cases hc1 : (reduceAngle g zIn).z0 > g.halfPi
      · have hc2' : -(reduceAngle g zIn).z0 < -g.halfPi := by omega
        simp [hc1, hc2']
      · by_cases hc2 : (reduceAngle g zIn).z0 < -g.halfPi
        · have hc1' : -(reduceAngle g zIn).z0 > g.halfPi := by omega
          simp [hc1, hc2, hc1']
        · have hc1' : ¬ (-(reduceAngle g zIn).z0 > g.halfPi) := by omega
          have hc2' : ¬ (-(reduceAngle g zIn).z0 < -g.halfPi) := by omega
          simp [hc1, hc2, hc1', hc2']

/-- Sine Odd Parity Preservation Theorem: if `coreSin` is odd on `[-π/2, π/2]`, then
    range-reduced `evalReduced` preserves odd parity `sin(-z) = -sin(z)` globally. -/
theorem evalReduced_preserves_sin_odd (g : AngleGrid) (hExact : g.twoPi = 2 * g.pi)
    (coreSin coreCos : Int → Int) (hOdd : ∀ z, coreSin (-z) = -coreSin z) (zIn : Int) :
    (evalReduced g coreSin coreCos (-zIn)).1 = -(evalReduced g coreSin coreCos zIn).1 := by
  have h0 : coreSin 0 = 0 := by
    have := hOdd 0
    have hz : -(0 : Int) = 0 := rfl
    rw [hz] at this
    omega
  unfold evalReduced reconstructSinCos
  dsimp only
  rcases reduceAngle_neg_exact g hExact zIn with ⟨_, hr1, hr2, hf1, hf2⟩ | ⟨hred, hfl⟩
  · rw [hr1, hr2, hf1, hf2, h0]; simp
  · rw [hred, hfl, hOdd]
    cases (reduceAngle g zIn).flip <;> simp

/-- Cosine Even Parity Preservation Theorem: if `coreCos` is even on `[-π/2, π/2]`, then
    range-reduced `evalReduced` preserves even parity `cos(-z) = cos(z)` globally. -/
theorem evalReduced_preserves_cos_even (g : AngleGrid) (hExact : g.twoPi = 2 * g.pi)
    (coreSin coreCos : Int → Int) (hEven : ∀ z, coreCos (-z) = coreCos z) (zIn : Int) :
    (evalReduced g coreSin coreCos (-zIn)).2 = (evalReduced g coreSin coreCos zIn).2 := by
  unfold evalReduced reconstructSinCos
  dsimp only
  rcases reduceAngle_neg_exact g hExact zIn with ⟨_, hr1, hr2, hf1, hf2⟩ | ⟨hred, hfl⟩
  · rw [hr1, hr2, hf1, hf2]
  · rw [hred, hfl, hEven]
    cases (reduceAngle g zIn).flip <;> rfl

/-- Quadrant Sign Preservation Theorem: reconstructed `(sin, cos)` has the exact trigonometric
    sign pattern in all 4 quadrants (`Q1: (+,+)`, `Q2: (+,-)`, `Q3: (-,-)`, `Q4: (-,+)`). -/
theorem evalReduced_quadrant_signs (g : AngleGrid) (T : TrigModel g) (zIn : Int) :
    let r := reduceAngle g zIn
    let res := evalReduced g T.sinFn T.cosFn zIn
    match r.quad with
    | .q1 => 0 ≤ res.1 ∧ 0 ≤ res.2
    | .q2 => 0 ≤ res.1 ∧ res.2 ≤ 0
    | .q3 => res.1 ≤ 0 ∧ res.2 ≤ 0
    | .q4 => res.1 ≤ 0 ∧ 0 ≤ res.2 := by
  have hspec := reduceAngle_quadrant_spec g zIn
  have ⟨hred_lo, hred_hi⟩ := reduceAngle_zRed_in_half_pi g zIn
  have hcos_nn : 0 ≤ T.cosFn (reduceAngle g zIn).zRed :=
    T.cos_nonneg_half_pi _ hred_lo hred_hi
  unfold evalReduced reconstructSinCos
  dsimp only at hspec ⊢
  cases hq : (reduceAngle g zIn).quad
  · rw [hq] at hspec
    have ⟨hz0, hzhi, hfl⟩ := hspec
    rw [hfl]
    exact ⟨T.sin_nonneg_q1 _ hz0 hzhi, hcos_nn⟩
  · rw [hq] at hspec
    have ⟨hzlo, _, hzneg, hfl⟩ := hspec
    rw [hfl]
    simp only [↓reduceIte]
    have hsin_neg : T.sinFn (reduceAngle g zIn).zRed ≤ 0 := by
      have hpos := T.sin_nonneg_q1 (-(reduceAngle g zIn).zRed) (by omega) (by omega)
      rw [T.sin_odd] at hpos
      omega
    exact ⟨by omega, by omega⟩
  · rw [hq] at hspec
    have ⟨hz0, hzhi, hfl⟩ := hspec
    rw [hfl]
    simp only [↓reduceIte]
    have hsin_nn := T.sin_nonneg_q1 _ hz0 (by omega)
    exact ⟨by omega, by omega⟩
  · rw [hq] at hspec
    have ⟨hzlo, hzneg, hfl⟩ := hspec
    rw [hfl]
    have hsin_neg : T.sinFn (reduceAngle g zIn).zRed ≤ 0 := by
      have hpos := T.sin_nonneg_q1 (-(reduceAngle g zIn).zRed) (by omega) (by omega)
      rw [T.sin_odd] at hpos
      omega
    exact ⟨hsin_neg, hcos_nn⟩

/-- Sign reconstruction is an exact isometry on `Int.natAbs` error. -/
theorem reconstructSinCos_error_isometry (flip : Bool) (s c sTrue cTrue : Int) :
    Int.natAbs ((reconstructSinCos flip s c).1 - (reconstructSinCos flip sTrue cTrue).1) =
      Int.natAbs (s - sTrue) ∧
    Int.natAbs ((reconstructSinCos flip s c).2 - (reconstructSinCos flip sTrue cTrue).2) =
      Int.natAbs (c - cTrue) := by
  unfold reconstructSinCos
  cases flip
  · exact ⟨rfl, rfl⟩
  · simp only [↓reduceIte]
    constructor
    · have : -s - -sTrue = -(s - sTrue) := by omega
      rw [this, Int.natAbs_neg]
    · have : -c - -cTrue = -(c - cTrue) := by omega
      rw [this, Int.natAbs_neg]

/-- Global Error-Bound Transfer Theorem: if `(coreSin, coreCos)` approximates `(T.sinFn, T.cosFn)`
    within `ε` on `[-π/2, π/2]`, then `evalReduced` approximates `(T.sinFn, T.cosFn)` within the
    EXACT same `ε` (zero error amplification) for ALL `zIn : Int`. -/
theorem evalReduced_error_bound_global (g : AngleGrid) (T : TrigModel g)
    (coreSin coreCos : Int → Int) (ε : Nat)
    (hCore : ∀ z, -g.halfPi ≤ z → z ≤ g.halfPi →
      Int.natAbs (coreSin z - T.sinFn z) ≤ ε ∧ Int.natAbs (coreCos z - T.cosFn z) ≤ ε)
    (zIn : Int) :
    Int.natAbs ((evalReduced g coreSin coreCos zIn).1 - T.sinFn zIn) ≤ ε ∧
    Int.natAbs ((evalReduced g coreSin coreCos zIn).2 - T.cosFn zIn) ≤ ε := by
  have hexact := evalReduced_exact_sound g T zIn
  have h1 : T.sinFn zIn = (evalReduced g T.sinFn T.cosFn zIn).1 := by rw [hexact]
  have h2 : T.cosFn zIn = (evalReduced g T.sinFn T.cosFn zIn).2 := by rw [hexact]
  rw [h1, h2]
  unfold evalReduced
  dsimp only
  have hiso := reconstructSinCos_error_isometry (reduceAngle g zIn).flip
    (coreSin (reduceAngle g zIn).zRed) (coreCos (reduceAngle g zIn).zRed)
    (T.sinFn (reduceAngle g zIn).zRed) (T.cosFn (reduceAngle g zIn).zRed)
  rw [hiso.1, hiso.2]
  have ⟨hlo, hhi⟩ := reduceAngle_zRed_in_half_pi g zIn
  exact hCore (reduceAngle g zIn).zRed hlo hhi

/-! ============================================================================
    PART 4: EXECUTABLE SHIFT-ADD CORDIC KERNEL & CONVERGENCE BOUND
    ============================================================================ -/

/-- Arithmetic right shift matching `cf_shr` (`Int.fdiv v (2^s)`). -/
def arithShr (v : Int) (s : Nat) : Int := Int.fdiv v ((2 : Int) ^ s)

/-- Ties-to-even arithmetic right shift matching `q_round_shift` in `cordic_fixed.zed`. -/
def qRoundShift (val : Int) (shift : Nat) : Int :=
  if shift = 0 then val
  else
    let neg := decide (val < 0)
    let mag : Nat := Int.natAbs val
    let q : Nat := mag / (2 ^ shift)
    let half : Nat := 2 ^ (shift - 1)
    let rem : Nat := mag % (2 ^ shift)
    let up : Bool := decide (rem > half ∨ (rem = half ∧ q % 2 = 1))
    let rq : Int := Int.ofNat (if up then q + 1 else q)
    if neg then -rq else rq

/-- Circular CORDIC shift-add iteration state `(x, y, z)`. -/
structure CordicState where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- Single shift-add circular CORDIC micro-rotation step with arbitrary angle schedule `α`. -/
def cordicStepWith (α : Nat → Int) (i : Nat) (st : CordicState) : CordicState :=
  let d : Int := if st.z ≥ 0 then 1 else -1
  { x := st.x - d * arithShr st.y i
    y := st.y + d * arithShr st.x i
    z := st.z - d * α i }

/-- Run `k` steps of shift-add CORDIC (`i = 0, 1, ..., k - 1`). -/
def cordicRunWith (α : Nat → Int) (k : Nat) (st0 : CordicState) : CordicState :=
  match k with
  | 0 => st0
  | j + 1 => cordicStepWith α j (cordicRunWith α j st0)

/-- Full Q40 circular CORDIC kernel returning `(sin_q40, cos_q40)` matching `cordic_circ_scalar_q40`. -/
def cordicCircQ40 (zIn : Int) : Int × Int :=
  let r := reduceAngleQ40 zIn
  let st := cordicRunWith atanQ40 CIRC_ITERS { x := Q40_K_CIRC, y := 0, z := r.zRed }
  reconstructSinCos r.flip st.y st.x

/-- Q1.30 sine matching `cordic_sin_q30` in `cordic_fixed.zed`. -/
def cordicSinQ30 (angleQ30 : Int) : Int :=
  qRoundShift (cordicCircQ40 (angleQ30 * (2 : Int) ^ Q30_TO_Q40)).1 Q30_TO_Q40

/-- Q1.30 cosine matching `cordic_cos_q30` in `cordic_fixed.zed`. -/
def cordicCosQ30 (angleQ30 : Int) : Int :=
  qRoundShift (cordicCircQ40 (angleQ30 * (2 : Int) ^ Q30_TO_Q40)).2 Q30_TO_Q40

/-- Q16.16 sine/cosine helper (rounding Q40 down by `24` bits) for `CLAUDE_AUDIT` G20 table checks. -/
def cordicSinQ16 (angleQ16 : Int) : Int :=
  qRoundShift (cordicCircQ40 (angleQ16 * (2 : Int) ^ Q16_TO_Q40)).1 Q16_TO_Q40

def cordicCosQ16 (angleQ16 : Int) : Int :=
  qRoundShift (cordicCircQ40 (angleQ16 * (2 : Int) ^ Q16_TO_Q40)).2 Q16_TO_Q40

/-- General CORDIC Residual Angle Invariant (Volder/Walther Convergence Theorem):
    Under step-wise tail domination `α i ≤ tailSum α (i+1) n + α (n-1)`,
    every initial angle with `|z_0| ≤ totalSum α n + α (n-1)` maintains the invariant
    `|z_k| ≤ tailSum α k n + α (n-1)` for all `k ≤ n`. -/
theorem cordic_residual_invariant (α : Nat → Int) (n : Nat) (st0 : CordicState)
    (hTail : ∀ i, i < n → α i ≤ tailSum α (i + 1) n + α (n - 1))
    (hInit : -(totalSum α n + α (n - 1)) ≤ st0.z ∧ st0.z ≤ totalSum α n + α (n - 1)) :
    ∀ k, k ≤ n →
      -(tailSum α k n + α (n - 1)) ≤ (cordicRunWith α k st0).z ∧
      (cordicRunWith α k st0).z ≤ tailSum α k n + α (n - 1) := by
  intro k hk
  induction k with
  | zero =>
    simpa [cordicRunWith, totalSum] using hInit
  | succ j ih =>
    have hj_lt : j < n := by omega
    have ⟨hlo, hhi⟩ := ih (Nat.le_of_lt hj_lt)
    have hsplit : tailSum α j n = α j + tailSum α (j + 1) n := tailSum_eq_add_succ α hj_lt
    have hdom : α j ≤ tailSum α (j + 1) n + α (n - 1) := hTail j hj_lt
    unfold cordicRunWith cordicStepWith
    dsimp only
    by_cases hge : (cordicRunWith α j st0).z ≥ 0
    · simp only [hge, ↓reduceIte, Int.one_mul]
      omega
    · simp only [hge, ↓reduceIte]
      have : (-1 : Int) * α j = -α j := by omega
      omega

/-- General Final Residual Bound: after `n` CORDIC iterations, `|z_n| ≤ α (n - 1)`. -/
theorem cordic_final_residual_bound (α : Nat → Int) (n : Nat) (st0 : CordicState)
    (hTail : ∀ i, i < n → α i ≤ tailSum α (i + 1) n + α (n - 1))
    (hInit : -(totalSum α n + α (n - 1)) ≤ st0.z ∧ st0.z ≤ totalSum α n + α (n - 1)) :
    -(α (n - 1)) ≤ (cordicRunWith α n st0).z ∧ (cordicRunWith α n st0).z ≤ α (n - 1) := by
  have h := cordic_residual_invariant α n st0 hTail hInit n (Nat.le_refl n)
  have hzero : tailSum α n n = 0 := tailSum_eq_zero_of_ge α (Nat.le_refl n)
  rw [hzero] at h
  omega

/-- Concrete Q40 CORDIC Convergence Theorem (`CLAUDE_AUDIT` G20):
    For EVERY integer input angle `zIn : Int`, after quadrant range reduction and 38 shift-add
    CORDIC iterations, the residual angle satisfies `-8 ≤ z_38 ≤ 8` (`≤ 2^-37 rad`). -/
theorem cordic_q40_convergence_bound (zIn : Int) :
    let r := reduceAngleQ40 zIn
    let st := cordicRunWith atanQ40 CIRC_ITERS { x := Q40_K_CIRC, y := 0, z := r.zRed }
    (-8) ≤ st.z ∧ st.z ≤ 8 := by
  dsimp only
  have ⟨hlo, hhi⟩ := reduceAngle_zRed_in_half_pi q40Grid zIn
  have hreach : Q40_HALF_PI ≤ totalSum atanQ40 CIRC_ITERS := cordic_q40_total_reach_covers_half_pi
  have hlast : atanQ40 (CIRC_ITERS - 1) = 8 := atanQ40_last_circ
  have hInit : -(totalSum atanQ40 CIRC_ITERS + atanQ40 (CIRC_ITERS - 1)) ≤ (reduceAngleQ40 zIn).zRed ∧
      (reduceAngleQ40 zIn).zRed ≤ totalSum atanQ40 CIRC_ITERS + atanQ40 (CIRC_ITERS - 1) := by
    change -Q40_HALF_PI ≤ (reduceAngleQ40 zIn).zRed at hlo
    change (reduceAngleQ40 zIn).zRed ≤ Q40_HALF_PI at hhi
    omega
  have hfin := cordic_final_residual_bound atanQ40 CIRC_ITERS
    { x := Q40_K_CIRC, y := 0, z := (reduceAngleQ40 zIn).zRed }
    (fun i hi => atanQ40_tail_domination hi) hInit
  rw [hlast] at hfin
  exact hfin

/-- The Q40 final angular residual (`≤ 8`) is strictly sub-ULP in Q1.30 (`1 ULP_Q30 = 2^10 = 1024`). -/
theorem cordic_q40_residual_sub_ulp_q30 (zIn : Int) :
    let r := reduceAngleQ40 zIn
    let st := cordicRunWith atanQ40 CIRC_ITERS { x := Q40_K_CIRC, y := 0, z := r.zRed }
    Int.natAbs st.z < 2 ^ Q30_TO_Q40 := by
  have ⟨hlo, hhi⟩ := cordic_q40_convergence_bound zIn
  have hulp : 2 ^ Q30_TO_Q40 = 1024 := by decide
  dsimp only
  omega

/-- Ties-to-even rounding shift `qRoundShift` preserves exact odd symmetry `qRoundShift (-v) s = -qRoundShift v s`. -/
theorem qRoundShift_odd (val : Int) (shift : Nat) :
    qRoundShift (-val) shift = -qRoundShift val shift := by
  unfold qRoundShift
  by_cases hs : shift = 0
  · simp [hs]
  · simp only [hs, ↓reduceIte, Int.natAbs_neg]
    by_cases hv : val = 0
    · subst hv; simp
    · by_cases hlt : val < 0
      · have hnot : ¬ (-val < 0) := by omega
        rw [decide_eq_false hnot, decide_eq_true hlt]
        simp
      · have hneg : -val < 0 := by omega
        rw [decide_eq_true hneg, decide_eq_false hlt]
        simp

/-- Ties-to-even rounding shift error bound: `|qRoundShift v s * 2^s - v| ≤ 2^(s-1)` for `s > 0`
    (at most `0.5 ULP` rounding error when converting Q40 → Q30 or Q40 → Q16). -/
theorem qRoundShift_half_ulp_bound (val : Int) {shift : Nat} (hs : 0 < shift) :
    Int.natAbs (qRoundShift val shift * (2 : Int) ^ shift - val) ≤ 2 ^ (shift - 1) := by
  have hne : shift ≠ 0 := Nat.ne_of_gt hs
  unfold qRoundShift
  simp only [hne, ↓reduceIte]
  have hpow : 2 ^ shift = 2 * 2 ^ (shift - 1) := by
    cases shift with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hdiv : 2 ^ shift * (Int.natAbs val / 2 ^ shift) + Int.natAbs val % 2 ^ shift = Int.natAbs val :=
    Nat.div_add_mod (Int.natAbs val) (2 ^ shift)
  have hrem_lt : Int.natAbs val % 2 ^ shift < 2 ^ shift :=
    Nat.mod_lt (Int.natAbs val) (Nat.pow_pos (by decide))
  have hpowZ : (2 : Int) ^ shift = ((2 ^ shift : Nat) : Int) := by simp
  have hmag_bound :
      Int.natAbs ((((if decide (Int.natAbs val % 2 ^ shift > 2 ^ (shift - 1) ∨
          (Int.natAbs val % 2 ^ shift = 2 ^ (shift - 1) ∧ (Int.natAbs val / 2 ^ shift) % 2 = 1)) then
          Int.natAbs val / 2 ^ shift + 1 else Int.natAbs val / 2 ^ shift) : Nat) : Int) * (2 : Int) ^ shift -
          ((Int.natAbs val : Nat) : Int)) ≤ 2 ^ (shift - 1) := by
    rw [hpowZ]
    by_cases hup : Int.natAbs val % 2 ^ shift > 2 ^ (shift - 1) ∨
        (Int.natAbs val % 2 ^ shift = 2 ^ (shift - 1) ∧ (Int.natAbs val / 2 ^ shift) % 2 = 1)
    · simp only [hup, decide_true, ↓reduceIte]
      have h1 : (Int.natAbs val / 2 ^ shift + 1) * 2 ^ shift =
          Int.natAbs val + (2 ^ shift - Int.natAbs val % 2 ^ shift) := by
        have hm : (Int.natAbs val / 2 ^ shift + 1) * 2 ^ shift =
            2 ^ shift * (Int.natAbs val / 2 ^ shift) + 2 ^ shift := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have hmul : (((Int.natAbs val / 2 ^ shift + 1 : Nat) : Int) * ((2 ^ shift : Nat) : Int)) -
          ((Int.natAbs val : Nat) : Int) = ((2 ^ shift - Int.natAbs val % 2 ^ shift : Nat) : Int) := by
        rw [← Int.natCast_mul, h1, Int.natCast_add]; omega
      rw [hmul, Int.natAbs_natCast]
      omega
    · simp only [hup, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : (Int.natAbs val / 2 ^ shift) * 2 ^ shift + Int.natAbs val % 2 ^ shift =
          Int.natAbs val := by
        rw [Nat.mul_comm]; exact hdiv
      have hmul : (((Int.natAbs val / 2 ^ shift : Nat) : Int) * ((2 ^ shift : Nat) : Int)) -
          ((Int.natAbs val : Nat) : Int) = -((Int.natAbs val % 2 ^ shift : Nat) : Int) := by
        rw [← Int.natCast_mul]; omega
      rw [hmul, Int.natAbs_neg, Int.natAbs_natCast]
      omega
  have hcast : ∀ n : Nat, Int.ofNat n = (n : Int) := fun _ => rfl
  simp only [hcast]
  by_cases hneg : val < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    have hval : val = -((Int.natAbs val : Nat) : Int) := by omega
    conv => lhs; arg 1; arg 2; rw [hval]
    have heq : ∀ a b : Int, -a * (2 : Int) ^ shift - -b = -(a * (2 : Int) ^ shift - b) := by
      intro a b; rw [Int.neg_mul]; omega
    rw [heq, Int.natAbs_neg]
    exact hmag_bound
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hval : val = ((Int.natAbs val : Nat) : Int) := by omega
    conv => lhs; arg 1; arg 2; rw [hval]
    exact hmag_bound

/-! ============================================================================
    PART 5: NEGATIVE-CONTROL REFUTATION THEOREMS (`¬ ...`)
    ============================================================================ -/

/-- Buggy Variant 1: Using truncating division `Int.tdiv` instead of Euclidean division `/`
    for `k = (zIn + pi) / twoPi`. -/
def buggyReduceTruncDiv (g : AngleGrid) (zIn : Int) : Int :=
  let k := Int.tdiv (zIn + g.pi) g.twoPi
  let z0 := zIn - k * g.twoPi
  if z0 > g.halfPi then z0 - g.pi
  else if z0 < -g.halfPi then z0 + g.pi
  else z0

/-- Negative Control 1: Truncating-division range reduction FAILS to keep `zRed ∈ [-π/2, π/2]`
    on negative angles! -/
theorem neg_ctrl_trunc_div_escapes_half_pi :
    ¬ (∀ zIn : Int, -Q40_HALF_PI ≤ buggyReduceTruncDiv q40Grid zIn ∧
        buggyReduceTruncDiv q40Grid zIn ≤ Q40_HALF_PI) := by
  intro h
  have hc := h (-Q40_PI - Q40_HALF_PI - 1)
  have hval : buggyReduceTruncDiv q40Grid (-Q40_PI - Q40_HALF_PI - 1) = -Q40_HALF_PI - 1 := by
    decide
  rw [hval] at hc
  omega

/-- Buggy Variant 2: Omitting the `flip` sign negation after folding into `[-π/2, π/2]`. -/
def buggyEvalNoFlip (g : AngleGrid) (coreSin coreCos : Int → Int) (zIn : Int) : Int × Int :=
  let r := reduceAngle g zIn
  (coreSin r.zRed, coreCos r.zRed)

/-- Minimal exact 4-point grid (`halfPi = 1`, `pi = 2`, `twoPi = 4`) for discrete trig refutations. -/
def unitGrid : AngleGrid where
  halfPi := 1
  pi := 2
  twoPi := 4
  halfPi_pos := by decide
  pi_eq := by decide
  twoPi_lo := by decide
  twoPi_hi := by decide

/-- Exact discrete `sin`/`cos` on `unitGrid`:
    `sin(0)=0, sin(1)=1, sin(2)=0, sin(3)=-1`; `cos(0)=1, cos(1)=0, cos(2)=-1, cos(3)=0`. -/
def unitSin (z : Int) : Int :=
  match z % 4 with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => -1

def unitCos (z : Int) : Int :=
  match z % 4 with
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | _ => 0

def unitTrigModel : TrigModel unitGrid where
  sinFn := unitSin
  cosFn := unitCos
  sin_odd := by
    intro z
    unfold unitSin
    have h1 := Int.mul_ediv_add_emod z 4
    have h2 := Int.mul_ediv_add_emod (-z) 4
    have hm1 : 0 ≤ z % 4 ∧ z % 4 < 4 := ⟨Int.emod_nonneg z (by decide), Int.emod_lt_of_pos z (by decide)⟩
    have hm2 : 0 ≤ (-z) % 4 ∧ (-z) % 4 < 4 := ⟨Int.emod_nonneg (-z) (by decide), Int.emod_lt_of_pos (-z) (by decide)⟩
    have hcases : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · have h' : (-z) % 4 = 0 := by omega
      simp [h, h']
    · have h' : (-z) % 4 = 3 := by omega
      simp [h, h']
    · have h' : (-z) % 4 = 2 := by omega
      simp [h, h']
    · have h' : (-z) % 4 = 1 := by omega
      simp [h, h']
  cos_even := by
    intro z
    unfold unitCos
    have h1 := Int.mul_ediv_add_emod z 4
    have h2 := Int.mul_ediv_add_emod (-z) 4
    have hm1 : 0 ≤ z % 4 ∧ z % 4 < 4 := ⟨Int.emod_nonneg z (by decide), Int.emod_lt_of_pos z (by decide)⟩
    have hm2 : 0 ≤ (-z) % 4 ∧ (-z) % 4 < 4 := ⟨Int.emod_nonneg (-z) (by decide), Int.emod_lt_of_pos (-z) (by decide)⟩
    have hcases : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · have h' : (-z) % 4 = 0 := by omega
      simp [h, h']
    · have h' : (-z) % 4 = 3 := by omega
      simp [h, h']
    · have h' : (-z) % 4 = 2 := by omega
      simp [h, h']
    · have h' : (-z) % 4 = 1 := by omega
      simp [h, h']
  sin_periodic := by
    intro z n; unfold unitSin; simp [unitGrid, Int.add_mul_emod_self_right]
  cos_periodic := by
    intro z n; unfold unitCos; simp [unitGrid, Int.add_mul_emod_self_right]
  sin_shift_pi := by
    intro z
    unfold unitSin
    have h1 := Int.mul_ediv_add_emod z 4
    have h2 := Int.mul_ediv_add_emod (z + 2) 4
    have hm1 : 0 ≤ z % 4 ∧ z % 4 < 4 := ⟨Int.emod_nonneg z (by decide), Int.emod_lt_of_pos z (by decide)⟩
    have hm2 : 0 ≤ (z + 2) % 4 ∧ (z + 2) % 4 < 4 :=
      ⟨Int.emod_nonneg (z + 2) (by decide), Int.emod_lt_of_pos (z + 2) (by decide)⟩
    have hcases : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    change (match (z + 2) % 4 with | 0 => 0 | 1 => 1 | 2 => 0 | _ => -1) =
      -(match z % 4 with | 0 => 0 | 1 => 1 | 2 => 0 | _ => -1)
    rcases hcases with h | h | h | h
    · have h' : (z + 2) % 4 = 2 := by omega
      simp [h, h']
    · have h' : (z + 2) % 4 = 3 := by omega
      simp [h, h']
    · have h' : (z + 2) % 4 = 0 := by omega
      simp [h, h']
    · have h' : (z + 2) % 4 = 1 := by omega
      simp [h, h']
  cos_shift_pi := by
    intro z
    unfold unitCos
    have h1 := Int.mul_ediv_add_emod z 4
    have h2 := Int.mul_ediv_add_emod (z + 2) 4
    have hm1 : 0 ≤ z % 4 ∧ z % 4 < 4 := ⟨Int.emod_nonneg z (by decide), Int.emod_lt_of_pos z (by decide)⟩
    have hm2 : 0 ≤ (z + 2) % 4 ∧ (z + 2) % 4 < 4 :=
      ⟨Int.emod_nonneg (z + 2) (by decide), Int.emod_lt_of_pos (z + 2) (by decide)⟩
    have hcases : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    change (match (z + 2) % 4 with | 0 => 1 | 1 => 0 | 2 => -1 | _ => 0) =
      -(match z % 4 with | 0 => 1 | 1 => 0 | 2 => -1 | _ => 0)
    rcases hcases with h | h | h | h
    · have h' : (z + 2) % 4 = 2 := by omega
      simp [h, h']
    · have h' : (z + 2) % 4 = 3 := by omega
      simp [h, h']
    · have h' : (z + 2) % 4 = 0 := by omega
      simp [h, h']
    · have h' : (z + 2) % 4 = 1 := by omega
      simp [h, h']
  sin_nonneg_q1 := by
    intro z h0 h1
    change 0 ≤ z at h0; change z ≤ 1 at h1
    have : z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl <;> decide
  cos_nonneg_half_pi := by
    intro z h0 h1
    change -1 ≤ z at h0; change z ≤ 1 at h1
    have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide

/-- Negative Control 2: Omitting sign flip breaks trigonometric reconstruction at `z = π`. -/
theorem neg_ctrl_missing_flip_breaks_reconstruction :
    ¬ (∀ zIn : Int, buggyEvalNoFlip unitGrid unitTrigModel.sinFn unitTrigModel.cosFn zIn =
        (unitTrigModel.sinFn zIn, unitTrigModel.cosFn zIn)) := by
  intro h
  have hc := h 2
  have hbug : buggyEvalNoFlip unitGrid unitTrigModel.sinFn unitTrigModel.cosFn 2 = (0, 1) := by
    decide
  have htrue : (unitTrigModel.sinFn 2, unitTrigModel.cosFn 2) = (0, -1) := by decide
  rw [hbug, htrue] at hc
  cases hc

/-- Buggy Variant 3: Negating only `sin` (forgetting `cos`) when `flip = true`. -/
def buggyEvalFlipSinOnly (g : AngleGrid) (coreSin coreCos : Int → Int) (zIn : Int) : Int × Int :=
  let r := reduceAngle g zIn
  if r.flip then (-coreSin r.zRed, coreCos r.zRed) else (coreSin r.zRed, coreCos r.zRed)

/-- Negative Control 3: Negating only `sin` on `flip = true` breaks cosine reconstruction in Q2/Q3. -/
theorem neg_ctrl_flip_sin_only_breaks_cos :
    ¬ (∀ zIn : Int, buggyEvalFlipSinOnly unitGrid unitTrigModel.sinFn unitTrigModel.cosFn zIn =
        (unitTrigModel.sinFn zIn, unitTrigModel.cosFn zIn)) := by
  intro h
  have hc := h 2
  have hbug : buggyEvalFlipSinOnly unitGrid unitTrigModel.sinFn unitTrigModel.cosFn 2 = (0, 1) := by
    decide
  have htrue : (unitTrigModel.sinFn 2, unitTrigModel.cosFn 2) = (0, -1) := by decide
  rw [hbug, htrue] at hc
  cases hc

/-- Negative Control 4: Skipping quadrant reduction fails CORDIC convergence because `π > θ_max`
    (`Q40_PI > totalSum atanQ40 38`), leaving a huge non-convergent residual angle `> 8`. -/
theorem neg_ctrl_unreduced_cordic_fails_convergence :
    ¬ (∀ zIn : Int,
        let st := cordicRunWith atanQ40 CIRC_ITERS { x := Q40_K_CIRC, y := 0, z := zIn }
        (-8) ≤ st.z ∧ st.z ≤ 8) := by
  intro h
  have hc := h Q40_PI
  have hbig : (cordicRunWith atanQ40 CIRC_ITERS { x := Q40_K_CIRC, y := 0, z := Q40_PI }).z > 8 := by
    decide
  omega

/-- Buggy Variant 5: Folding `z0 > halfPi` by adding `pi` instead of subtracting `pi`. -/
def buggyReduceWrongFoldSign (g : AngleGrid) (zIn : Int) : Int :=
  let k := (zIn + g.pi) / g.twoPi
  let z0 := zIn - k * g.twoPi
  if z0 > g.halfPi then z0 + g.pi
  else if z0 < -g.halfPi then z0 + g.pi
  else z0

/-- Negative Control 5: Adding `π` instead of subtracting `π` in Q2 escapes `[-π/2, π/2]`. -/
theorem neg_ctrl_wrong_fold_sign_escapes_half_pi :
    ¬ (∀ zIn : Int, -Q40_HALF_PI ≤ buggyReduceWrongFoldSign q40Grid zIn ∧
        buggyReduceWrongFoldSign q40Grid zIn ≤ Q40_HALF_PI) := by
  intro h
  have hc := h (Q40_HALF_PI + 1)
  have hval : buggyReduceWrongFoldSign q40Grid (Q40_HALF_PI + 1) = Q40_HALF_PI + 1 + Q40_PI := by
    decide
  rw [hval] at hc
  unfold Q40_HALF_PI Q40_PI at hc
  omega

/-! ============================================================================
    PART 6: EXECUTABLE `rfl` / `decide` WITNESSES (`CLAUDE_AUDIT` G20)
    ============================================================================ -/

/-- Witness 1: Exact Q1.30 `sin(0) = 0` and `cos(0) = 2^30 = 1073741824` within 1 ULP. -/
theorem witness_q30_zero :
    cordicSinQ30 0 = 0 ∧ Int.natAbs (cordicCosQ30 0 - 1073741824) ≤ 1 := by decide

/-- Witness 2: Quadrant reduction of `0`, `π/2`, `π`, `-π`, and `-3π/2` on `q40Grid`. -/
theorem witness_q40_quadrant_boundaries :
    (reduceAngleQ40 0).quad = .q1 ∧
    (reduceAngleQ40 Q40_HALF_PI).quad = .q1 ∧
    (reduceAngleQ40 Q40_HALF_PI).flip = false ∧
    (reduceAngleQ40 (Q40_HALF_PI + 1)).quad = .q2 ∧
    (reduceAngleQ40 (Q40_HALF_PI + 1)).flip = true ∧
    (reduceAngleQ40 (-Q40_HALF_PI - 1)).quad = .q3 ∧
    (reduceAngleQ40 (-Q40_HALF_PI - 1)).flip = true ∧
    (reduceAngleQ40 (-1)).quad = .q4 ∧
    (reduceAngleQ40 (-1)).flip = false := by decide

/-- Witness 3: `CLAUDE_AUDIT.md` G20 exact table for `sin(3)` (`9248`) and `cos(3)` (`-64880`) in Q16.16. -/
theorem witness_g20_sin_cos_3_q16 :
    Int.natAbs (cordicSinQ16 (3 * 65536) - 9248) ≤ 1 ∧
    Int.natAbs (cordicCosQ16 (3 * 65536) - (-64880)) ≤ 1 := by decide

/-- Witness 4: Multi-turn G20 audit angles `±100 rad` in Q16.16 (`sin(100) ≈ -33185`, `cos(100) ≈ 56513`),
    verifying both range reduction and sine-odd / cosine-even parity. -/
theorem witness_g20_multi_turn_100_q16 :
    Int.natAbs (cordicSinQ16 (100 * 65536) - (-33185)) ≤ 1 ∧
    Int.natAbs (cordicCosQ16 (100 * 65536) - 56513) ≤ 1 ∧
    Int.natAbs (cordicSinQ16 (-100 * 65536) - 33185) ≤ 1 ∧
    Int.natAbs (cordicCosQ16 (-100 * 65536) - 56513) ≤ 1 := by decide

/-- Residual angle helper for Q40 witnesses. -/
def q40FinalResidual (z : Int) : Int :=
  (cordicRunWith atanQ40 CIRC_ITERS { x := Q40_K_CIRC, y := 0, z := (reduceAngleQ40 z).zRed }).z

/-- Witness 5: Concrete Q1/Q2/Q3/Q4 final residual angles after 38 CORDIC steps are all in `[-8, 8]`. -/
theorem witness_q40_final_residuals :
    Int.natAbs (q40FinalResidual 0) ≤ 8 ∧
    Int.natAbs (q40FinalResidual Q40_HALF_PI) ≤ 8 ∧
    Int.natAbs (q40FinalResidual (3 * Q40_ONE)) ≤ 8 ∧
    Int.natAbs (q40FinalResidual (-3 * Q40_ONE)) ≤ 8 ∧
    Int.natAbs (q40FinalResidual (100 * Q40_ONE)) ≤ 8 := by decide

/-- Witness 6: Exact `rfl` witness for `unitGrid` quadrant reduction and reconstruction at all 4 quadrants. -/
theorem witness_unit_grid_four_quadrants :
    (evalReduced unitGrid unitSin unitCos 0 = (0, 1)) ∧
    (evalReduced unitGrid unitSin unitCos 1 = (1, 0)) ∧
    (evalReduced unitGrid unitSin unitCos 2 = (0, -1)) ∧
    (evalReduced unitGrid unitSin unitCos 3 = (-1, 0)) :=
  ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.FixedPointCordicQuadrantReductionSound
