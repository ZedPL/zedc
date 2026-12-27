/-!
# W103_FactorProductSoundness

Self-contained, stdlib-only Lean 4 formalization of trial-division prime-factor
list decomposition for natural numbers `n ≥ 1`.

Core kernel-checked theorems:
1. `trialFactors_prod`: for every `n ≥ 1`, `listProd (trialFactors n) = n`.
2. `trialFactors_ge_two`: every emitted factor `p ∈ trialFactors n` satisfies `2 ≤ p`.
3. `trialFactors_prime`: every emitted factor `p ∈ trialFactors n` is prime.
4. `trialFactors_sorted`: emitted factors are in non-decreasing order (`Sorted`).
5. `trialFactors_sound`: combined soundness theorem packaging all four properties.
6. `trialFactors_of_prime` / `trialFactors_nonempty`: structural properties.
7. Negative controls (`badDropRemainder_unsound`, `badEmitOne_unsound`,
   `badAdvanceDivisor_unsound`): counterexamples for broken invariants.
-/

namespace W103.FactorProductSoundness

/-! ## 1. List Product and Sortedness -/

/-- Multiplicative product of a list of natural numbers (empty product = 1). -/
def listProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * listProd ps

@[simp] theorem listProd_nil : listProd [] = 1 := rfl
@[simp] theorem listProd_cons (p : Nat) (ps : List Nat) :
    listProd (p :: ps) = p * listProd ps := rfl

theorem listProd_append (xs ys : List Nat) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih => simp only [List.cons_append, listProd_cons, ih, Nat.mul_assoc]

theorem listProd_pos {ps : List Nat} (h : ∀ p ∈ ps, 1 ≤ p) : 1 ≤ listProd ps := by
  induction ps with
  | nil => simp [listProd]
  | cons p ps ih =>
    have hp : 1 ≤ p := h p (List.mem_cons_self ..)
    have hps : 1 ≤ listProd ps := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simpa [listProd] using Nat.mul_le_mul hp hps

/-- Non-decreasing order predicate on lists of natural numbers. -/
inductive Sorted : List Nat → Prop
  | nil : Sorted []
  | cons {x : Nat} {xs : List Nat} :
      (∀ y ∈ xs, x ≤ y) → Sorted xs → Sorted (x :: xs)

theorem sorted_singleton (x : Nat) : Sorted [x] :=
  Sorted.cons (fun _ h => by cases h) Sorted.nil

/-! ## 2. Primality and Trial-Division Invariants -/

/-- A natural number `p` is prime iff `p ≥ 2` and it has no proper divisor `2 ≤ d < p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

/-- `n` has no divisor `k` in the half-open interval `[2, d)`. -/
def NoDivisorBelow (n d : Nat) : Prop :=
  ∀ k, 2 ≤ k → k < d → n % k ≠ 0

theorem noDivisorBelow_two (n : Nat) : NoDivisorBelow n 2 := by
  intro k hk hlt; omega

theorem noDivisorBelow_step {n d : Nat} (hnd : NoDivisorBelow n d) (hmod : n % d ≠ 0) :
    NoDivisorBelow n (d + 1) := by
  intro k hk hlt
  by_cases heq : k = d
  · subst heq; exact hmod
  · exact hnd k hk (by omega)

theorem mul_div_eq_of_mod_zero {n d : Nat} (hmod : n % d = 0) : d * (n / d) = n := by
  have hdm := Nat.div_add_mod n d
  rw [hmod, Nat.add_zero] at hdm
  exact hdm

theorem mod_zero_of_div_mod_zero {n d k : Nat} (hd : n % d = 0) (hk : (n / d) % k = 0) :
    n % k = 0 := by
  have h1 : d * (n / d) = n := mul_div_eq_of_mod_zero hd
  have h2 : k * ((n / d) / k) = n / d := mul_div_eq_of_mod_zero hk
  have h3 : k * (d * ((n / d) / k)) = n := by
    calc k * (d * ((n / d) / k))
        = (k * d) * ((n / d) / k) := (Nat.mul_assoc ..).symm
      _ = (d * k) * ((n / d) / k) := by rw [Nat.mul_comm k d]
      _ = d * (k * ((n / d) / k)) := Nat.mul_assoc ..
      _ = d * (n / d) := by rw [h2]
      _ = n := h1
  have hm := Nat.mul_mod_right k (d * ((n / d) / k))
  rwa [h3] at hm

theorem mod_zero_of_dvd_divisor {n d k : Nat} (hd : n % d = 0) (hk : d % k = 0) :
    n % k = 0 := by
  have h1 : d * (n / d) = n := mul_div_eq_of_mod_zero hd
  have h2 : k * (d / k) = d := mul_div_eq_of_mod_zero hk
  have h3 : k * ((d / k) * (n / d)) = n := by
    calc k * ((d / k) * (n / d))
        = (k * (d / k)) * (n / d) := (Nat.mul_assoc ..).symm
      _ = d * (n / d) := by rw [h2]
      _ = n := h1
  have hm := Nat.mul_mod_right k ((d / k) * (n / d))
  rwa [h3] at hm

theorem noDivisorBelow_div {n d : Nat} (hnd : NoDivisorBelow n d) (hmod : n % d = 0) :
    NoDivisorBelow (n / d) d :=
  fun k hk hlt hdiv => hnd k hk hlt (mod_zero_of_div_mod_zero hmod hdiv)

theorem isPrime_of_noDivisorBelow_self {d : Nat} (hd : 2 ≤ d) (hnd : NoDivisorBelow d d) :
    IsPrime d :=
  ⟨hd, hnd⟩

theorem isPrime_of_noDivisorBelow_sq {n d : Nat}
    (hn : 2 ≤ n) (hnd : NoDivisorBelow n d) (hsq : n < d * d) :
    IsPrime n := by
  refine ⟨hn, fun k hk hlt hmod => ?_⟩
  rcases Nat.lt_or_ge k d with hkd | hdk
  · exact hnd k hk hkd hmod
  · have hmul : k * (n / k) = n := mul_div_eq_of_mod_zero hmod
    have hq_ge2 : 2 ≤ n / k := by
      rcases Nat.lt_or_ge (n / k) 2 with hq | hq
      · rcases Nat.eq_zero_or_pos (n / k) with hq0 | hq1
        · rw [hq0, Nat.mul_zero] at hmul; omega
        · have hqeq : n / k = 1 := by omega
          rw [hqeq, Nat.mul_one] at hmul; omega
      · exact hq
    rcases Nat.lt_or_ge (n / k) d with hq_lt_d | hdq
    · have hmod_q : n % (n / k) = 0 := by
        have hq := Nat.mul_mod_right (n / k) k
        rwa [Nat.mul_comm, hmul] at hq
      exact hnd (n / k) hq_ge2 hq_lt_d hmod_q
    · have hdd : d * d ≤ k * (n / k) := Nat.mul_le_mul hdk hdq
      rw [hmul] at hdd
      omega

theorem not_isPrime_of_dvd {n d : Nat} (hd2 : 2 ≤ d) (hdlt : d < n) (hmod : n % d = 0) :
    ¬ IsPrime n :=
  fun ⟨_, hno⟩ => hno d hd2 hdlt hmod

/-- Helper lemma: if `2 ≤ d` and `d * d ≤ n`, then `d < n`. -/
private theorem lt_of_sq_le {n d : Nat} (hd : 2 ≤ d) (hsq : d * d ≤ n) : d < n := by
  have h1 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
  omega

/-! ## 3. Trial-Division Factorization Algorithm -/

/--
Structurally recursive trial-division worker with explicit step budget `fuel`.
When `n + (n - d) ≤ fuel`, the step budget is strictly sufficient to exhaust all
trial divisors up to `⌊√n⌋` without ever hitting `fuel = 0` prematurely.
-/
def trialDivFuel : Nat → Nat → Nat → List Nat
  | 0, n, _ => if 2 ≤ n then [n] else []
  | fuel + 1, n, d =>
    if 2 ≤ n ∧ 2 ≤ d ∧ d * d ≤ n then
      if n % d = 0 then
        d :: trialDivFuel fuel (n / d) d
      else
        trialDivFuel fuel n (d + 1)
    else if 2 ≤ n then
      [n]
    else
      []

/-- Trial-division prime factorization of a natural number `n`.
Returns `[]` for `n < 2` (in particular `trialFactors 1 = []`, whose product is `1`),
and the sorted list of prime factors for `n ≥ 2`. -/
def trialFactors (n : Nat) : List Nat :=
  if n < 2 then [] else trialDivFuel (2 * n) n 2

/-! ## 4. Soundness Proofs -/

/-- Product soundness for `trialDivFuel`: for every `fuel`, `n ≥ 1`, and `d ≥ 2`,
the product of `trialDivFuel fuel n d` equals `n`. -/
theorem trialDivFuel_prod (fuel : Nat) :
    ∀ n d, 1 ≤ n → 2 ≤ d → listProd (trialDivFuel fuel n d) = n := by
  induction fuel with
  | zero =>
    intro n d hn _
    simp only [trialDivFuel]
    split
    · simp [listProd]
    · simp only [listProd_nil]; omega
  | succ fuel ih =>
    intro n d hn hd
    simp only [trialDivFuel]
    split
    · rename_i h
      split
      · rename_i hmod
        have hlt_d : d < n := lt_of_sq_le h.2.1 h.2.2
        have hdiv_pos : 1 ≤ n / d := by
          have h1 : d / d ≤ n / d := Nat.div_le_div_right (Nat.le_of_lt hlt_d)
          rw [Nat.div_self (by omega)] at h1
          exact h1
        rw [listProd_cons, ih (n / d) d hdiv_pos hd]
        exact mul_div_eq_of_mod_zero hmod
      · exact ih n (d + 1) hn (by omega)
    · split
      · simp [listProd]
      · simp only [listProd_nil]; omega

/-- Every factor emitted by `trialDivFuel fuel n d` is at least `2` (for any `d ≥ 2`). -/
theorem trialDivFuel_ge_two (fuel : Nat) :
    ∀ n d, 2 ≤ d → ∀ p ∈ trialDivFuel fuel n d, 2 ≤ p := by
  induction fuel with
  | zero =>
    intro n d _ p hp
    simp only [trialDivFuel] at hp
    split at hp
    · rename_i hn2
      cases hp with
      | head => exact hn2
      | tail _ hmem => cases hmem
    · cases hp
  | succ fuel ih =>
    intro n d hd p hp
    simp only [trialDivFuel] at hp
    split at hp
    · split at hp
      · cases hp with
        | head => exact hd
        | tail _ hmem => exact ih (n / d) d hd p hmem
      · exact ih n (d + 1) (by omega) p hp
    · split at hp
      · rename_i hn2
        cases hp with
        | head => exact hn2
        | tail _ hmem => cases hmem
      · cases hp

/-- Lower-bound soundness for `trialDivFuel`: given `2 ≤ d` and `NoDivisorBelow n d`,
every emitted factor is `≥ d`. -/
theorem trialDivFuel_ge (fuel : Nat) :
    ∀ n d, 2 ≤ d → NoDivisorBelow n d → ∀ p ∈ trialDivFuel fuel n d, d ≤ p := by
  induction fuel with
  | zero =>
    intro n d _ hnd p hp
    simp only [trialDivFuel] at hp
    split at hp
    · rename_i hn2
      cases hp with
      | head =>
        rcases Nat.lt_or_ge n d with hlt | hge
        · exact False.elim (hnd n hn2 hlt (Nat.mod_self n))
        · exact hge
      | tail _ hmem => cases hmem
    · cases hp
  | succ fuel ih =>
    intro n d hd hnd p hp
    simp only [trialDivFuel] at hp
    split at hp
    · split at hp
      · rename_i hmod
        cases hp with
        | head => exact Nat.le_refl d
        | tail _ hmem => exact ih (n / d) d hd (noDivisorBelow_div hnd hmod) p hmem
      · rename_i hmod
        have hge := ih n (d + 1) (by omega) (noDivisorBelow_step hnd hmod) p hp
        omega
    · split at hp
      · rename_i hn2
        cases hp with
        | head =>
          rcases Nat.lt_or_ge n d with hlt | hge
          · exact False.elim (hnd n hn2 hlt (Nat.mod_self n))
          · exact hge
        | tail _ hmem => cases hmem
      · cases hp

/-- Primality soundness for `trialDivFuel`: given sufficient fuel `n + (n - d) ≤ fuel`,
`2 ≤ d`, and `NoDivisorBelow n d`, every emitted factor is prime. -/
theorem trialDivFuel_prime (fuel : Nat) :
    ∀ n d, n + (n - d) ≤ fuel → 2 ≤ d → NoDivisorBelow n d →
      ∀ p ∈ trialDivFuel fuel n d, IsPrime p := by
  induction fuel with
  | zero =>
    intro n d hfuel _ _ p hp
    have hn0 : n = 0 := by omega
    subst hn0; simp only [trialDivFuel] at hp; cases hp
  | succ fuel ih =>
    intro n d hfuel hd hnd p hp
    simp only [trialDivFuel] at hp
    split at hp
    · rename_i h
      split at hp
      · rename_i hmod
        cases hp with
        | head =>
          exact isPrime_of_noDivisorBelow_self hd
            (fun k hk hlt hkd => hnd k hk hlt (mod_zero_of_dvd_divisor hmod hkd))
        | tail _ hmem =>
          have hlt : n / d < n := Nat.div_lt_self (by omega) (by omega)
          exact ih (n / d) d (by omega) hd (noDivisorBelow_div hnd hmod) p hmem
      · rename_i hmod
        have hlt : d < n := lt_of_sq_le h.2.1 h.2.2
        exact ih n (d + 1) (by omega) (by omega) (noDivisorBelow_step hnd hmod) p hp
    · rename_i hnot
      split at hp
      · rename_i hn2
        cases hp with
        | head =>
          rcases Nat.lt_or_ge n (d * d) with hsq | hge
          · exact isPrime_of_noDivisorBelow_sq hn2 hnd hsq
          · exact False.elim (hnot ⟨hn2, hd, hge⟩)
        | tail _ hmem => cases hmem
      · cases hp

/-- Sortedness soundness for `trialDivFuel`: emitted factors are non-decreasing. -/
theorem trialDivFuel_sorted (fuel : Nat) :
    ∀ n d, 2 ≤ d → NoDivisorBelow n d → Sorted (trialDivFuel fuel n d) := by
  induction fuel with
  | zero =>
    intro n d _ _
    simp only [trialDivFuel]
    split
    · exact sorted_singleton n
    · exact Sorted.nil
  | succ fuel ih =>
    intro n d hd hnd
    simp only [trialDivFuel]
    split
    · split
      · rename_i hmod
        have hnd' : NoDivisorBelow (n / d) d := noDivisorBelow_div hnd hmod
        exact Sorted.cons (trialDivFuel_ge fuel (n / d) d hd hnd') (ih (n / d) d hd hnd')
      · rename_i hmod
        exact ih n (d + 1) (by omega) (noDivisorBelow_step hnd hmod)
    · split
      · exact sorted_singleton n
      · exact Sorted.nil

/-! ## 5. Top-Level Soundness Theorems -/

/-- **Main Theorem 1 (Product Soundness)**:
For every `n ≥ 1`, the product of `trialFactors n` equals `n`. -/
theorem trialFactors_prod (n : Nat) (hn : 1 ≤ n) :
    listProd (trialFactors n) = n := by
  unfold trialFactors
  split
  · have : n = 1 := by omega
    subst this; rfl
  · exact trialDivFuel_prod (2 * n) n 2 hn (by omega)

/-- **Main Theorem 2 (Factor Lower Bound)**:
Every factor in `trialFactors n` is `≥ 2`. -/
theorem trialFactors_ge_two (n : Nat) :
    ∀ p ∈ trialFactors n, 2 ≤ p := by
  unfold trialFactors
  split
  · intro p hp; cases hp
  · exact trialDivFuel_ge_two (2 * n) n 2 (by omega)

/-- **Main Theorem 3 (Factor Primality)**:
Every factor in `trialFactors n` is prime. -/
theorem trialFactors_prime (n : Nat) :
    ∀ p ∈ trialFactors n, IsPrime p := by
  unfold trialFactors
  split
  · intro p hp; cases hp
  · exact trialDivFuel_prime (2 * n) n 2 (by omega) (by omega) (noDivisorBelow_two n)

/-- **Main Theorem 4 (Non-Decreasing Order)**:
The prime factors emitted by `trialFactors n` are sorted in non-decreasing order. -/
theorem trialFactors_sorted (n : Nat) :
    Sorted (trialFactors n) := by
  unfold trialFactors
  split
  · exact Sorted.nil
  · exact trialDivFuel_sorted (2 * n) n 2 (by omega) (noDivisorBelow_two n)

/-- **Combined Soundness Package**:
For every `n ≥ 1`, `trialFactors n` multiplies to `n`, every element is `≥ 2`
and prime, and the factor list is sorted. -/
theorem trialFactors_sound (n : Nat) (hn : 1 ≤ n) :
    listProd (trialFactors n) = n ∧
    (∀ p ∈ trialFactors n, 2 ≤ p) ∧
    (∀ p ∈ trialFactors n, IsPrime p) ∧
    Sorted (trialFactors n) :=
  ⟨trialFactors_prod n hn, trialFactors_ge_two n, trialFactors_prime n, trialFactors_sorted n⟩

/-- Any integer `n ≥ 2` has at least one prime factor. -/
theorem trialFactors_nonempty {n : Nat} (hn : 2 ≤ n) :
    trialFactors n ≠ [] := by
  intro hempty
  have hprod := trialFactors_prod n (by omega)
  rw [hempty, listProd_nil] at hprod
  omega

/-- Every prime `p` factors as the singleton list `[p]`. -/
theorem trialDivFuel_of_prime (fuel : Nat) :
    ∀ p d, IsPrime p → 2 ≤ d → trialDivFuel fuel p d = [p] := by
  induction fuel with
  | zero => intro p d hp _; simp [trialDivFuel, hp.1]
  | succ fuel ih =>
    intro p d hp hd
    simp only [trialDivFuel]
    split
    · rename_i h
      have hmod : p % d ≠ 0 := hp.2 d hd (lt_of_sq_le h.2.1 h.2.2)
      simp only [hmod, ↓reduceIte]
      exact ih p (d + 1) hp (by omega)
    · simp [hp.1]

theorem trialFactors_of_prime {p : Nat} (hp : IsPrime p) :
    trialFactors p = [p] := by
  unfold trialFactors
  have hnot : ¬ (p < 2) := Nat.not_lt.mpr hp.1
  simp only [hnot, ↓reduceIte]
  exact trialDivFuel_of_prime (2 * p) p 2 hp (by omega)

/-! ## 6. Concrete Kernel-Reduced Witnesses -/

theorem ex_factors_1 : trialFactors 1 = [] := rfl
theorem ex_factors_2 : trialFactors 2 = [2] := rfl
theorem ex_factors_12 : trialFactors 12 = [2, 2, 3] := rfl
theorem ex_factors_60 : trialFactors 60 = [2, 2, 3, 5] := rfl
theorem ex_factors_97 : trialFactors 97 = [97] := rfl
theorem ex_factors_360 : trialFactors 360 = [2, 2, 2, 3, 3, 5] := rfl

/-! ## 7. Negative Controls (Counterexample Theorems) -/

/-- Buggy variant 1: drops the final prime remainder when `d * d > n`. -/
def badDropRemainderFuel : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, n, d =>
    if 2 ≤ n ∧ 2 ≤ d ∧ d * d ≤ n then
      if n % d = 0 then d :: badDropRemainderFuel fuel (n / d) d
      else badDropRemainderFuel fuel n (d + 1)
    else []

/-- Negative control 1: dropping the final remainder breaks product soundness (`n = 6`). -/
theorem badDropRemainder_unsound :
    ∃ n, 1 ≤ n ∧ listProd (badDropRemainderFuel (2 * n) n 2) ≠ n :=
  ⟨6, by omega, by decide⟩

/-- Buggy variant 2: prepends `1` to every factorization. -/
def badEmitOne (n : Nat) : List Nat :=
  1 :: trialFactors n

/-- Negative control 2: emitting `1` preserves product but violates `∀ p ∈ factors, 2 ≤ p`. -/
theorem badEmitOne_unsound :
    ∃ n, 1 ≤ n ∧ listProd (badEmitOne n) = n ∧ ¬ (∀ p ∈ badEmitOne n, 2 ≤ p) := by
  refine ⟨6, by omega, by decide, ?_⟩
  intro h
  have h1 : 2 ≤ 1 := h 1 (List.mem_cons_self ..)
  omega

/-- Buggy variant 3: advances `d` to `d + 1` after a division instead of retrying `d`. -/
def badAdvanceDivisorFuel : Nat → Nat → Nat → List Nat
  | 0, n, _ => if 2 ≤ n then [n] else []
  | fuel + 1, n, d =>
    if 2 ≤ n ∧ 2 ≤ d ∧ d * d ≤ n then
      if n % d = 0 then d :: badAdvanceDivisorFuel fuel (n / d) (d + 1)
      else badAdvanceDivisorFuel fuel n (d + 1)
    else if 2 ≤ n then [n] else []

/-- Negative control 3: advancing `d` on division emits composite factors (`n = 12 → [2, 6]`). -/
theorem badAdvanceDivisor_unsound :
    ∃ n, 1 ≤ n ∧ ¬ (∀ p ∈ badAdvanceDivisorFuel (2 * n) n 2, IsPrime p) := by
  refine ⟨12, by omega, ?_⟩
  intro h
  have hmem : 6 ∈ badAdvanceDivisorFuel 24 12 2 := by decide
  exact not_isPrime_of_dvd (d := 2) (by omega) (by omega) (by decide) (h 6 hmem)

end W103.FactorProductSoundness
