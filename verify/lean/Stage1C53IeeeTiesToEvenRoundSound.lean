/-
  Wave 65 — Stage 1 C53 IEEE-754 Round-to-Nearest Ties-to-Even, Compile-Time Constant
  Folding, Negative-Zero Sign Preservation, and Explicit `ties: #away` Rounding Soundness
  (`verify/lean/Stage1C53IeeeTiesToEvenRoundSound.lean`).

  Standalone, zero-trust Lean 4.36.0 formalization (`CLAUDE_AUDIT C53`, pure `Init` only):
    1. Universal IEEE-754 integer rounding specs (`IsNearestTiesToEven`, `IsNearestTiesAway`)
       on exact dyadics `n / 2^k` and uniqueness.
    2. Exact equivalence (`↔`) of runtime `floor + half-to-even parity` (`rt_shim.c`
       `round_even`) with `IsNearestTiesToEven`, odd symmetry `RN(-x) = -RN(x)`, and
       even parity on every midpoint tie.
    3. Exact equivalence (`↔`) of explicit `ties: #away` (`roundTiesAwayFloor`) with
       `IsNearestTiesAway`, odd symmetry, and agreement with `#even` on non-midpoints.
    4. Bit-exact equivalence between Stage-1 sign-magnitude constant folding (`foldConstIeee`,
       `lower_f64_round.zed`) and two's-complement runtime evaluation (`evalRuntimeIeee`)
       across all finite dyadics, `±0.0`, `±∞`, `NaN`, and both `#even` / `#away` modes.
    5. Negative-zero (`-0.0`) sign preservation (`±0.0`, negative values rounding to zero,
       and `-0.5 ↦ -0.0` under `#even` vs `-0.5 ↦ -1` under `#away`).
    6. Six executable negative-control refutation theorems (`decide` / `rfl`).

  Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `partial`, or `native_decide`.
-/

namespace ZedVerify.Stage1C53IeeeTiesToEvenRoundSound

/-! ## 1. Tie Modes, Dyadic Helpers, and Universal IEEE-754 Specifications -/
inductive TieMode where | even | away deriving DecidableEq, Repr
def pow2Int (k : Nat) : Int := (2 ^ k : Nat)
theorem pow2Int_pos (k : Nat) : 0 < pow2Int k := Int.natCast_pos.mpr (Nat.two_pow_pos k)
theorem pow2Int_succ (k : Nat) : pow2Int (k + 1) = 2 * pow2Int k := by
  unfold pow2Int; rw [Nat.pow_succ]; omega
/-- Universal IEEE-754 round-to-nearest ties-to-even specification for `n / 2^k`. -/
def IsNearestTiesToEven (n : Int) (k : Nat) (m : Int) : Prop :=
  (∀ z : Int, Int.natAbs (n - m * pow2Int k) ≤ Int.natAbs (n - z * pow2Int k)) ∧
  (∀ z : Int, Int.natAbs (n - m * pow2Int k) = Int.natAbs (n - z * pow2Int k) →
    z ≠ m → m % 2 = 0)
/-- Universal IEEE-754 round-to-nearest ties-away-from-zero (`ties: #away`) spec. -/
def IsNearestTiesAway (n : Int) (k : Nat) (m : Int) : Prop :=
  (∀ z : Int, Int.natAbs (n - m * pow2Int k) ≤ Int.natAbs (n - z * pow2Int k)) ∧
  (∀ z : Int, Int.natAbs (n - m * pow2Int k) = Int.natAbs (n - z * pow2Int k) →
    z ≠ m → Int.natAbs z < Int.natAbs m)
private theorem mul_bound_ge {a b d : Int} (hab : b ≤ a) (hd : 0 < d) : b * d ≤ a * d :=
  Int.mul_le_mul_of_nonneg_right hab (by omega)
theorem isNearestTiesToEven_unique (n : Int) (k : Nat) {m₁ m₂ : Int}
    (h₁ : IsNearestTiesToEven n k m₁) (h₂ : IsNearestTiesToEven n k m₂) : m₁ = m₂ := by
  by_cases hEq : m₁ = m₂
  · exact hEq
  · have hd := Nat.le_antisymm (h₁.1 m₂) (h₂.1 m₁)
    have he1 := h₁.2 m₂ hd (Ne.symm hEq); have he2 := h₂.2 m₁ hd.symm hEq
    have hpos := pow2Int_pos k
    have hdiff_ne : (m₁ - m₂) * pow2Int k ≠ 0 := by
      intro hz; rcases Int.mul_eq_zero.mp hz with h0 | h0 <;> omega
    have hsub : (n - m₁ * pow2Int k) - (n - m₂ * pow2Int k) = (m₂ - m₁) * pow2Int k := by
      rw [Int.sub_mul]; omega
    have hsum : (n - m₁ * pow2Int k) + (n - m₂ * pow2Int k) = 2 * n - (m₁ + m₂) * pow2Int k := by
      rw [Int.add_mul]; omega
    have hopp : (n - m₁ * pow2Int k) + (n - m₂ * pow2Int k) = 0 := by
      have : (m₂ - m₁) * pow2Int k ≠ 0 := by
        intro hz; exact hdiff_ne (by rw [Int.sub_mul] at hz ⊢; omega)
      omega
    let mid : Int := (m₁ + m₂) / 2
    have hmid_mul : 2 * (mid * pow2Int k) = (m₁ + m₂) * pow2Int k := by
      rw [← Int.mul_assoc, show 2 * mid = m₁ + m₂ by omega]
    have hdist0 : n - mid * pow2Int k = 0 := by omega
    have hle := h₁.1 mid; rw [hdist0] at hle
    exact False.elim (hdiff_ne (by rw [Int.sub_mul]; omega))
theorem isNearestTiesAway_unique (n : Int) (k : Nat) {m₁ m₂ : Int}
    (h₁ : IsNearestTiesAway n k m₁) (h₂ : IsNearestTiesAway n k m₂) : m₁ = m₂ := by
  by_cases hEq : m₁ = m₂
  · exact hEq
  · have hd := Nat.le_antisymm (h₁.1 m₂) (h₂.1 m₁)
    have := h₁.2 m₂ hd (Ne.symm hEq); have := h₂.2 m₁ hd.symm hEq; omega

/-! ## 2. Runtime Floor Algorithms & Universal Equivalence Proofs -/
/-- Exact runtime floor + half-to-even parity check (`rt_shim.c` `round_even`). -/
def roundTiesEvenFloor (n : Int) : Nat → Int
  | 0 => n
  | k + 1 =>
    let d := pow2Int (k + 1); let half := pow2Int k; let fl := n / d; let rem := n % d
    if rem < half then fl else if rem > half then fl + 1
    else if fl % 2 != 0 then fl + 1 else fl
/-- Exact runtime floor + half-away-from-zero check (`round(x, ties: #away)`). -/
def roundTiesAwayFloor (n : Int) : Nat → Int
  | 0 => n
  | k + 1 =>
    let d := pow2Int (k + 1); let half := pow2Int k; let fl := n / d; let rem := n % d
    if rem < half then fl else if rem > half then fl + 1 else if n < 0 then fl else fl + 1
def roundFloorByMode : TieMode → Int → Nat → Int
  | .even, n, k => roundTiesEvenFloor n k
  | .away, n, k => roundTiesAwayFloor n k
private theorem div_mod_decomp (n : Int) (k : Nat) :
    n = (n / pow2Int (k + 1)) * pow2Int (k + 1) + n % pow2Int (k + 1) ∧
    0 ≤ n % pow2Int (k + 1) ∧ n % pow2Int (k + 1) < pow2Int (k + 1) := by
  have hd := pow2Int_pos (k + 1)
  have h1 := Int.mul_ediv_add_emod n (pow2Int (k + 1))
  rw [Int.mul_comm] at h1
  exact ⟨h1.symm, Int.emod_nonneg n (by omega), Int.emod_lt_of_pos n hd⟩
private theorem step_decomp {n fl d rem : Int} (hdec : n = fl * d + rem) (z : Int) :
    n - z * d = (fl - z) * d + rem := by rw [hdec, Int.sub_mul]; omega
private theorem dist_fl_opt {n fl d half rem : Int}
    (hdec : n = fl * d + rem) (hd2 : d = 2 * half) (hh : 0 < half)
    (hrem0 : 0 ≤ rem) (hremLe : rem ≤ half) :
    (∀ z, Int.natAbs (n - fl * d) ≤ Int.natAbs (n - z * d)) ∧
    (∀ z, Int.natAbs (n - fl * d) = Int.natAbs (n - z * d) → z ≠ fl →
      rem = half ∧ z = fl + 1) := by
  have hd : 0 < d := by omega
  have hfl : n - fl * d = rem := by rw [hdec]; omega
  refine ⟨fun z => ?_, fun z heq hne => ?_⟩
  · have hz := step_decomp hdec z
    rcases (show z ≤ fl - 1 ∨ z = fl ∨ z ≥ fl + 1 by omega) with h1 | h2 | h3
    · have := mul_bound_ge (show (1 : Int) ≤ fl - z by omega) hd; omega
    · rw [h2]; exact Nat.le_refl _
    · have := mul_bound_ge (show fl - z ≤ -1 by omega) hd; omega
  · have hz := step_decomp hdec z
    rcases (show z ≤ fl - 1 ∨ z = fl + 1 ∨ z ≥ fl + 2 by omega) with h1 | h2 | h3
    · have := mul_bound_ge (show (1 : Int) ≤ fl - z by omega) hd; omega
    · have : (fl - z) * d = -d := by rw [show fl - z = -1 by omega]; omega
      omega
    · have := mul_bound_ge (show fl - z ≤ -2 by omega) hd; omega
private theorem dist_fl1_opt {n fl d half rem : Int}
    (hdec : n = fl * d + rem) (hd2 : d = 2 * half) (hh : 0 < half)
    (hremGe : half ≤ rem) (hremLt : rem < d) :
    (∀ z, Int.natAbs (n - (fl + 1) * d) ≤ Int.natAbs (n - z * d)) ∧
    (∀ z, Int.natAbs (n - (fl + 1) * d) = Int.natAbs (n - z * d) → z ≠ fl + 1 →
      rem = half ∧ z = fl) := by
  have hd : 0 < d := by omega
  have hfl1 : n - (fl + 1) * d = rem - d := by rw [hdec, Int.add_mul]; omega
  refine ⟨fun z => ?_, fun z heq hne => ?_⟩
  · have hz := step_decomp hdec z
    rcases (show z ≤ fl ∨ z = fl + 1 ∨ z ≥ fl + 2 by omega) with h1 | h2 | h3
    · have := mul_bound_ge (show (0 : Int) ≤ fl - z by omega) hd; omega
    · rw [h2]; exact Nat.le_refl _
    · have := mul_bound_ge (show fl - z ≤ -2 by omega) hd; omega
  · have hz := step_decomp hdec z
    rcases (show z ≤ fl - 1 ∨ z = fl ∨ z ≥ fl + 2 by omega) with h1 | h2 | h3
    · have := mul_bound_ge (show (1 : Int) ≤ fl - z by omega) hd; omega
    · have : (fl - z) * d = 0 := by rw [show fl - z = 0 by omega]; omega
      omega
    · have := mul_bound_ge (show fl - z ≤ -2 by omega) hd; omega
/-- Main Theorem 1: `roundTiesEvenFloor` satisfies `IsNearestTiesToEven` universally. -/
theorem roundTiesEvenFloor_spec (n : Int) : ∀ k : Nat,
    IsNearestTiesToEven n k (roundTiesEvenFloor n k)
  | 0 => by
    refine ⟨fun z => by simp [roundTiesEvenFloor, pow2Int], fun z hd hne => ?_⟩
    simp [roundTiesEvenFloor, pow2Int] at hd hne ⊢; omega
  | k + 1 => by
    have hd2 := pow2Int_succ k; have hh := pow2Int_pos k
    have ⟨hdec, hrem0, hremLt⟩ := div_mod_decomp n k
    unfold roundTiesEvenFloor; dsimp only
    by_cases hlt : n % pow2Int (k + 1) < pow2Int k
    · simp only [hlt, ↓reduceIte]
      have ⟨hopt, htie⟩ := dist_fl_opt hdec hd2 hh hrem0 (by omega)
      exact ⟨hopt, fun z heq hne => by have := htie z heq hne; omega⟩
    · simp only [hlt, ↓reduceIte]
      by_cases hgt : n % pow2Int (k + 1) > pow2Int k
      · simp only [hgt, ↓reduceIte]
        have ⟨hopt, htie⟩ := dist_fl1_opt hdec hd2 hh (by omega) hremLt
        exact ⟨hopt, fun z heq hne => by have := htie z heq hne; omega⟩
      · simp only [hgt, ↓reduceIte]
        by_cases hodd : (n / pow2Int (k + 1) % 2 != 0) = true
        · simp only [hodd, ↓reduceIte]
          have hfodd : n / pow2Int (k + 1) % 2 ≠ 0 := fun he => by simp [he] at hodd
          exact ⟨(dist_fl1_opt hdec hd2 hh (by omega) hremLt).1, fun _ _ _ => by omega⟩
        · simp only [hodd]
          have hfeven : n / pow2Int (k + 1) % 2 = 0 := by
            cases hEq : (n / pow2Int (k + 1) % 2 == 0)
            · simp [bne, hEq] at hodd
            · exact eq_of_beq hEq
          exact ⟨(dist_fl_opt hdec hd2 hh hrem0 (by omega)).1, fun _ _ _ => hfeven⟩
theorem roundTiesEvenFloor_iff_spec (n : Int) (k : Nat) (m : Int) :
    m = roundTiesEvenFloor n k ↔ IsNearestTiesToEven n k m :=
  ⟨fun h => h ▸ roundTiesEvenFloor_spec n k,
   fun hm => isNearestTiesToEven_unique n k hm (roundTiesEvenFloor_spec n k)⟩
/-- Main Theorem 2: `roundTiesAwayFloor` satisfies `IsNearestTiesAway` universally. -/
theorem roundTiesAwayFloor_spec (n : Int) : ∀ k : Nat,
    IsNearestTiesAway n k (roundTiesAwayFloor n k)
  | 0 => by
    refine ⟨fun z => by simp [roundTiesAwayFloor, pow2Int], fun z hd hne => ?_⟩
    simp [roundTiesAwayFloor, pow2Int] at hd hne ⊢; omega
  | k + 1 => by
    have hd2 := pow2Int_succ k; have hh := pow2Int_pos k; have hd := pow2Int_pos (k + 1)
    have ⟨hdec, hrem0, hremLt⟩ := div_mod_decomp n k
    unfold roundTiesAwayFloor; dsimp only
    by_cases hlt : n % pow2Int (k + 1) < pow2Int k
    · simp only [hlt, ↓reduceIte]
      have ⟨hopt, htie⟩ := dist_fl_opt hdec hd2 hh hrem0 (by omega)
      exact ⟨hopt, fun z heq hne => by have := htie z heq hne; omega⟩
    · simp only [hlt, ↓reduceIte]
      by_cases hgt : n % pow2Int (k + 1) > pow2Int k
      · simp only [hgt, ↓reduceIte]
        have ⟨hopt, htie⟩ := dist_fl1_opt hdec hd2 hh (by omega) hremLt
        exact ⟨hopt, fun z heq hne => by have := htie z heq hne; omega⟩
      · simp only [hgt, ↓reduceIte]
        by_cases hneg : n < 0
        · simp only [hneg, ↓reduceIte]
          have hflNeg : n / pow2Int (k + 1) ≤ -1 := by
            by_cases hge : 0 ≤ n / pow2Int (k + 1)
            · have := mul_bound_ge hge hd; omega
            · omega
          have ⟨hopt, htie⟩ := dist_fl_opt hdec hd2 hh hrem0 (by omega)
          exact ⟨hopt, fun z heq hne => by have ⟨_, hz⟩ := htie z heq hne; omega⟩
        · simp only [hneg, ↓reduceIte]
          have hflNonneg : 0 ≤ n / pow2Int (k + 1) := by
            by_cases hlt0 : n / pow2Int (k + 1) ≤ -1
            · have := mul_bound_ge hlt0 hd; omega
            · omega
          have ⟨hopt, htie⟩ := dist_fl1_opt hdec hd2 hh (by omega) hremLt
          exact ⟨hopt, fun z heq hne => by have ⟨_, hz⟩ := htie z heq hne; omega⟩
theorem roundTiesAwayFloor_iff_spec (n : Int) (k : Nat) (m : Int) :
    m = roundTiesAwayFloor n k ↔ IsNearestTiesAway n k m :=
  ⟨fun h => h ▸ roundTiesAwayFloor_spec n k,
   fun hm => isNearestTiesAway_unique n k hm (roundTiesAwayFloor_spec n k)⟩
private theorem neg_dist_eq (n m d : Int) :
    Int.natAbs (-n - (-m) * d) = Int.natAbs (n - m * d) := by
  rw [show -n - (-m) * d = -(n - m * d) by rw [Int.neg_mul]; omega, Int.natAbs_neg]
private theorem neg_dist_eq' (n z d : Int) :
    Int.natAbs (-n - z * d) = Int.natAbs (n - (-z) * d) := by
  rw [show -n - z * d = -(n - (-z) * d) by rw [Int.neg_mul]; omega, Int.natAbs_neg]
/-- Odd-function symmetry for both `#even` and `#away`: `R(-x) = -R(x)`. -/
theorem roundTiesEvenFloor_neg (n : Int) (k : Nat) :
    roundTiesEvenFloor (-n) k = -(roundTiesEvenFloor n k) := by
  have hspec := roundTiesEvenFloor_spec n k
  refine ((roundTiesEvenFloor_iff_spec (-n) k (-(roundTiesEvenFloor n k))).mpr ?_).symm
  refine ⟨fun z => by rw [neg_dist_eq, neg_dist_eq']; exact hspec.1 (-z), fun z hd hne => ?_⟩
  rw [neg_dist_eq, neg_dist_eq'] at hd; have := hspec.2 (-z) hd (by omega); omega
theorem roundTiesAwayFloor_neg (n : Int) (k : Nat) :
    roundTiesAwayFloor (-n) k = -(roundTiesAwayFloor n k) := by
  have hspec := roundTiesAwayFloor_spec n k
  refine ((roundTiesAwayFloor_iff_spec (-n) k (-(roundTiesAwayFloor n k))).mpr ?_).symm
  refine ⟨fun z => by rw [neg_dist_eq, neg_dist_eq']; exact hspec.1 (-z), fun z hd hne => ?_⟩
  rw [neg_dist_eq, neg_dist_eq'] at hd
  have hlt := hspec.2 (-z) hd (by omega); rw [Int.natAbs_neg] at hlt ⊢; exact hlt
/-- Every exact midpoint `(q * 2^(k+1) + 2^k) / 2^(k+1)` rounds to an even integer. -/
theorem roundTiesEvenFloor_midpoint_even (q : Int) (k : Nat) :
    roundTiesEvenFloor (q * pow2Int (k + 1) + pow2Int k) (k + 1) % 2 = 0 := by
  have hd2 := pow2Int_succ k; have hh := pow2Int_pos k
  let x := q * pow2Int (k + 1) + pow2Int k
  let m := roundTiesEvenFloor x (k + 1)
  have hspec : IsNearestTiesToEven x (k + 1) m := roundTiesEvenFloor_spec x (k + 1)
  have ⟨hoptQ, htie⟩ := dist_fl_opt (show x = q * pow2Int (k + 1) + pow2Int k from rfl)
    hd2 hh (by omega) (by omega)
  have hq : Int.natAbs (x - q * pow2Int (k + 1)) = Int.natAbs (pow2Int k) := by
    rw [show x - q * pow2Int (k + 1) = pow2Int k by omega]
  have hq1 : Int.natAbs (x - (q + 1) * pow2Int (k + 1)) = Int.natAbs (pow2Int k) := by
    have hstep : x - (q + 1) * pow2Int (k + 1) = -pow2Int k := by
      dsimp only [x]; rw [Int.add_mul, Int.one_mul]; omega
    rw [hstep, Int.natAbs_neg]
  change m % 2 = 0
  by_cases hmq : m = q
  · rw [hmq] at hspec ⊢; exact hspec.2 (q + 1) (by rw [hq, hq1]) (by omega)
  · have ⟨_, hmq1⟩ := htie m (Nat.le_antisymm (hoptQ m) (hspec.1 q)) hmq
    rw [hmq1] at hspec ⊢; exact hspec.2 q (by rw [hq1, hq]) (by omega)
/-- `#even` and `#away` agree on all non-midpoints (including all exact integers). -/
theorem even_eq_away_non_midpoint (n : Int) (k : Nat)
    (hnt : ∀ k', k = k' + 1 → n % pow2Int (k' + 1) ≠ pow2Int k') :
    roundTiesEvenFloor n k = roundTiesAwayFloor n k := by
  cases k with
  | zero => rfl
  | succ k' =>
    have hne := hnt k' rfl
    unfold roundTiesEvenFloor roundTiesAwayFloor; dsimp only
    by_cases hlt : n % pow2Int (k' + 1) < pow2Int k'
    · simp [hlt]
    · simp [hlt, show n % pow2Int (k' + 1) > pow2Int k' by omega]

/-! ## 3. Compile-Time Constant Folding vs Runtime Floor + Negative-Zero Sign -/
inductive IeeeVal where
  | nan | inf (neg : Bool) | zero (neg : Bool) | finite (neg : Bool) (mant fsh : Nat)
  deriving DecidableEq, Repr
inductive IeeeRoundOut where
  | nan | inf (neg : Bool) | zero (neg : Bool) | intVal (n : Int)
  deriving DecidableEq, Repr
/-- Stage-1 sign-magnitude compile-time constant folder (`lower_f64_round.zed` C53). -/
def foldConstMag (mode : TieMode) (mant : Nat) : Nat → Nat
  | 0 => mant
  | fsh + 1 =>
    let d := 2 ^ (fsh + 1); let half := 2 ^ fsh; let imag := mant / d; let rem := mant % d
    let inc := match mode with
      | .even => if rem > half || (rem == half && imag % 2 == 1) then 1 else 0
      | .away => if rem ≥ half then 1 else 0
    imag + inc
def foldConstSigned (mode : TieMode) (neg : Bool) (mant fsh : Nat) : Int :=
  if neg then -(foldConstMag mode mant fsh : Int) else (foldConstMag mode mant fsh : Int)
def foldConstIeee (mode : TieMode) : IeeeVal → IeeeRoundOut
  | .nan => .nan | .inf neg => .inf neg | .zero neg => .zero neg
  | .finite neg mant fsh =>
    let mag := foldConstMag mode mant fsh
    if mag == 0 then .zero neg else .intVal (if neg then -(mag : Int) else (mag : Int))
def evalRuntimeIeee (mode : TieMode) : IeeeVal → IeeeRoundOut
  | .nan => .nan | .inf neg => .inf neg | .zero neg => .zero neg
  | .finite neg mant fsh =>
    let r := roundFloorByMode mode (if neg then -(mant : Int) else (mant : Int)) fsh
    if r == 0 then .zero neg else .intVal r
private theorem fold_step_even_eq (q r h : Nat) :
    ((q + if r > h || (r == h && q % 2 == 1) then 1 else 0 : Nat) : Int) =
      if (r : Int) < (h : Int) then (q : Int) else if (r : Int) > (h : Int) then (q : Int) + 1
      else if ((q : Int) % 2 != 0) then (q : Int) + 1 else (q : Int) := by
  by_cases hlt : r < h
  · have h1 : (r > h || (r == h && q % 2 == 1)) = false := by
      simp [show ¬ (r > h) by omega, show ¬ (r = h) by omega]
    rw [h1]; simp [show (r : Int) < (h : Int) by omega]
  · by_cases hgt : r > h
    · have h1 : (r > h || (r == h && q % 2 == 1)) = true := by simp [hgt]
      rw [h1]; simp [show ¬ ((r : Int) < (h : Int)) by omega, show (r : Int) > (h : Int) by omega]
    · have heq : r = h := by omega
      subst heq
      by_cases hpar : q % 2 = 1
      · rw [show (r > r || (r == r && q % 2 == 1)) = true by simp [hpar],
            show (((q : Int) % 2 != 0)) = true by simp [show (q : Int) % 2 = 1 by omega]]; simp
      · rw [show (r > r || (r == r && q % 2 == 1)) = false by simp [show q % 2 = 0 by omega],
            show (((q : Int) % 2 != 0)) = false by simp [show (q : Int) % 2 = 0 by omega]]; simp
private theorem fold_step_away_eq (q r h : Nat) :
    ((q + if r ≥ h then 1 else 0 : Nat) : Int) =
      if (r : Int) < (h : Int) then (q : Int) else if (r : Int) > (h : Int) then (q : Int) + 1
      else (q : Int) + 1 := by
  by_cases hlt : r < h
  · simp [show ¬ (r ≥ h) by omega, show (r : Int) < (h : Int) by omega]
  · by_cases hgt : r > h
    · simp [show r ≥ h by omega, show ¬ ((r : Int) < (h : Int)) by omega,
        show (r : Int) > (h : Int) by omega]
    · simp [show r ≥ h by omega, show ¬ ((r : Int) < (h : Int)) by omega,
        show ¬ ((r : Int) > (h : Int)) by omega]
theorem foldConstMag_eq_roundFloor_nonneg (mode : TieMode) (mant : Nat) : ∀ fsh : Nat,
    (foldConstMag mode mant fsh : Int) = roundFloorByMode mode (mant : Int) fsh
  | 0 => by cases mode <;> rfl
  | fsh + 1 => by
    have hdiv := (Int.natCast_ediv mant (2 ^ (fsh + 1))).symm
    have hmod := (Int.natCast_emod mant (2 ^ (fsh + 1))).symm
    cases mode with
    | even =>
      unfold foldConstMag roundFloorByMode roundTiesEvenFloor pow2Int; dsimp only
      rw [hdiv, hmod]; exact fold_step_even_eq _ _ _
    | away =>
      unfold foldConstMag roundFloorByMode roundTiesAwayFloor pow2Int; dsimp only
      rw [hdiv, hmod]; simp only [show ¬ ((mant : Int) < 0) by omega, ↓reduceIte]
      exact fold_step_away_eq _ _ _
/-- Main Theorem 3: Sign-magnitude constant folding = runtime floor rounding. -/
theorem foldConstSigned_eq_roundFloor (mode : TieMode) (neg : Bool) (mant fsh : Nat) :
    foldConstSigned mode neg mant fsh =
      roundFloorByMode mode (if neg then -(mant : Int) else (mant : Int)) fsh := by
  cases neg with
  | false => exact foldConstMag_eq_roundFloor_nonneg mode mant fsh
  | true =>
    simp only [foldConstSigned, ↓reduceIte]
    rw [foldConstMag_eq_roundFloor_nonneg mode mant fsh]
    cases mode with
    | even => exact (roundTiesEvenFloor_neg (mant : Int) fsh).symm
    | away => exact (roundTiesAwayFloor_neg (mant : Int) fsh).symm
/-- Main Theorem 4: End-to-end IEEE-754 compile-time folding = runtime evaluation. -/
theorem foldConstIeee_eq_evalRuntimeIeee (mode : TieMode) (v : IeeeVal) :
    foldConstIeee mode v = evalRuntimeIeee mode v := by
  cases v with
  | nan => rfl | inf _ => rfl | zero _ => rfl
  | finite neg mant fsh =>
    simp only [foldConstIeee, evalRuntimeIeee]
    have hEq := foldConstSigned_eq_roundFloor mode neg mant fsh
    unfold foldConstSigned at hEq; rw [← hEq]
    cases neg <;> by_cases hz : foldConstMag mode mant fsh = 0 <;> simp [hz]
/-- Main Theorem 5: Negative-zero sign preservation in both `#even` and `#away`. -/
theorem neg_zero_sign_preservation (mode : TieMode) :
    evalRuntimeIeee mode (.zero true) = .zero true ∧
    evalRuntimeIeee mode (.zero false) = .zero false ∧
    (∀ (mant fsh : Nat), roundFloorByMode mode (-(mant : Int)) fsh = 0 →
      evalRuntimeIeee mode (.finite true mant fsh) = .zero true) ∧
    (∀ (mant fsh : Nat), roundFloorByMode mode (mant : Int) fsh = 0 →
      evalRuntimeIeee mode (.finite false mant fsh) = .zero false) :=
  ⟨rfl, rfl, fun _ _ h0 => by simp [evalRuntimeIeee, h0],
   fun _ _ h0 => by simp [evalRuntimeIeee, h0]⟩
theorem neg_half_even_vs_away :
    evalRuntimeIeee .even (.finite true 1 1) = .zero true ∧
    evalRuntimeIeee .away (.finite true 1 1) = .intVal (-1) ∧
    foldConstIeee .even (.finite true 1 1) = .zero true ∧
    foldConstIeee .away (.finite true 1 1) = .intVal (-1) := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. Executable Negative-Control Refutations (`decide` / `rfl`) -/
def buggyFoldAlwaysAway (neg : Bool) (mant fsh : Nat) : IeeeRoundOut :=
  foldConstIeee .away (.finite neg mant fsh)
theorem refutation_1_buggy_away_breaks_ties_to_even :
    buggyFoldAlwaysAway false 1 1 = .intVal 1 ∧ foldConstIeee .even (.finite false 1 1) = .zero false ∧
    buggyFoldAlwaysAway false 5 1 = .intVal 3 ∧ foldConstIeee .even (.finite false 5 1) = .intVal 2 ∧
    ¬ IsNearestTiesToEven 5 1 3 := by
  refine ⟨rfl, rfl, rfl, rfl, fun h => ?_⟩
  have hEq := (roundTiesEvenFloor_iff_spec 5 1 3).mpr h; revert hEq; decide
def buggyDropNegZero (mode : TieMode) : IeeeVal → IeeeRoundOut
  | .nan => .nan | .inf neg => .inf neg | .zero _ => .zero false
  | .finite neg mant fsh =>
    let r := roundFloorByMode mode (if neg then -(mant : Int) else (mant : Int)) fsh
    if r == 0 then .zero false else .intVal r
theorem refutation_2_buggy_drop_neg_zero_loses_sign :
    buggyDropNegZero .even (.finite true 1 2) = .zero false ∧
    evalRuntimeIeee .even (.finite true 1 2) = .zero true ∧
    buggyDropNegZero .even (.finite true 1 1) = .zero false ∧
    evalRuntimeIeee .even (.finite true 1 1) = .zero true := ⟨rfl, rfl, rfl, rfl⟩
def buggyFloorPlusHalf (n : Int) : Nat → Int
  | 0 => n | k + 1 => (n + pow2Int k) / pow2Int (k + 1)
theorem refutation_3_naive_floor_plus_half_fails_both_modes :
    buggyFloorPlusHalf (-1) 1 = 0 ∧ buggyFloorPlusHalf 1 1 = 1 ∧
    buggyFloorPlusHalf (-1) 1 ≠ -(buggyFloorPlusHalf 1 1) ∧
    buggyFloorPlusHalf (-1) 1 ≠ roundTiesAwayFloor (-1) 1 ∧
    buggyFloorPlusHalf 1 1 ≠ roundTiesEvenFloor 1 1 := by decide
def buggyNegParityFold (neg : Bool) (mant : Nat) : Nat → Int
  | 0 => if neg then -(mant : Int) else (mant : Int)
  | fsh + 1 =>
    let d := 2 ^ (fsh + 1); let half := 2 ^ fsh; let imag := mant / d; let rem := mant % d
    let par := if neg then (imag + 1) % 2 else imag % 2
    let inc := if rem > half || (rem == half && par == 1) then 1 else 0
    if neg then -((imag + inc : Nat) : Int) else ((imag + inc : Nat) : Int)
theorem refutation_4_buggy_neg_parity_breaks_neg_midpoints :
    buggyNegParityFold true 1 1 = -1 ∧ foldConstSigned .even true 1 1 = 0 ∧
    buggyNegParityFold true 3 1 = -1 ∧ foldConstSigned .even true 3 1 = -2 := by decide
def buggyAwayIgnoresSign (n : Int) : Nat → Int
  | 0 => n | k + 1 => if n % pow2Int (k + 1) < pow2Int k then n / pow2Int (k + 1)
                      else n / pow2Int (k + 1) + 1
theorem refutation_5_buggy_away_ignores_neg_sign :
    buggyAwayIgnoresSign (-1) 1 = 0 ∧ roundTiesAwayFloor (-1) 1 = -1 ∧
    buggyAwayIgnoresSign (-3) 1 = -1 ∧ roundTiesAwayFloor (-3) 1 = -2 := by decide
/-- IEEE-754 `0.5 - 2^-54` ULP boundary (`2^53 - 1` / `2^54`) rounds to `±0.0`, never `±1`. -/
theorem refutation_6_half_minus_ulp_rounds_to_zero :
    let num : Nat := 2 ^ 53 - 1
    foldConstIeee .even (.finite false num 54) = .zero false ∧
    foldConstIeee .away (.finite false num 54) = .zero false ∧
    foldConstIeee .even (.finite true num 54) = .zero true ∧
    foldConstIeee .away (.finite true num 54) = .zero true := ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.Stage1C53IeeeTiesToEvenRoundSound
