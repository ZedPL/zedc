/-
  ZedPL v0.9.1 Delta-Debugging (`ddmin`) Termination & 1-Minimality Soundness Proof
  Zero-trust standalone Lean 4 formalization (`Init` only, zero Mathlib, zero unproven assumptions).

  Models deterministic `ddmin` witness shrinking (aligned with `zed/lib/sim/shrink.zed` and
  `zed/tooling/self_fuzz/shrink_ast_ddmin.zed`) with ceiling chunk partitioning, subset and
  complement reduction phases, granularity doubling, and post-shrink 1-minimality verification.

  Mechanizes:
  1. Chunk geometry (`chunkSize`, `chunkLo`, `chunkHi`, `takeSlice`, `omitSlice`, `removeAt`)
     including strict length reduction and exact unit-granularity collapse (`n = xs.length`)
     to single-element deletion (`removeAt`).
  2. Subsequence preservation (`List.Sublist`) across all subset/complement reductions and
     full `ddmin` execution.
  3. Strict progress theorem: every non-terminal `ddminStep` either strictly decreases witness
     length, preserves length while strictly increasing effective granularity, or terminates.
  4. Strict well-founded measure descent (`ddminMeasure`) enabling total well-founded
     execution (`ddminLoop` / `ddmin`) without fuel.
  5. Preservation of the failing oracle predicate and non-increasing witness length.
  6. Unconditional 1-minimality (`IsOneMinimal`) at termination whenever the initial witness
     fails and the oracle is monotonic on empty (`oracle [] = false`).
  7. Soundness and completeness of the executable 1-minimality checker (`isOneMinimalBool_iff`).
  8. Negative-control counterexamples proving that `oracle [] = false` and `oracle xs = true`
     are strictly necessary, and that 1-minimality does not imply global minimality.
-/

namespace ZedVerify.DdminTerminationMin

/-- Deterministic failure oracle on list witnesses (`true` = failure reproduced). -/
abbrev Oracle (α : Type) := List α → Bool

/-- Monotonicity on empty: the empty witness never reproduces the failure. -/
def MonotonicOnEmpty (oracle : Oracle α) : Prop :=
  oracle [] = false

/-- Keep only the slice `[lo, hi)` of `xs`. -/
def takeSlice (xs : List α) (lo hi : Nat) : List α :=
  (xs.drop lo).take (hi - lo)

/-- Omit the slice `[lo, hi)` from `xs` (complement chunk). -/
def omitSlice (xs : List α) (lo hi : Nat) : List α :=
  xs.take lo ++ xs.drop hi

/-- Remove the single element at index `i`. -/
def removeAt (xs : List α) (i : Nat) : List α :=
  omitSlice xs i (i + 1)

/-- A witness `xs` is 1-minimal for `oracle` iff it fails and removing any single element passes. -/
def IsOneMinimal (oracle : Oracle α) (xs : List α) : Prop :=
  oracle xs = true ∧ ∀ i, i < xs.length → oracle (removeAt xs i) = false

/-- Ceiling chunk size `⌈len / n⌉` matching `zed/lib/sim/shrink.zed`. -/
def chunkSize (len n : Nat) : Nat :=
  if n = 0 then 1 else (len + n - 1) / n

/-- Lower index bound of chunk `idx` under `n`-way partitioning of a list of length `len`. -/
def chunkLo (len n idx : Nat) : Nat :=
  idx * chunkSize len n

/-- Upper index bound (clamped to `len`) of chunk `idx`. -/
def chunkHi (len n idx : Nat) : Nat :=
  min ((idx + 1) * chunkSize len n) len

/-- State of the deterministic `ddmin` shrinker. -/
structure DdminState (α : Type) where
  witness : List α
  gran    : Nat
  done    : Bool
  deriving DecidableEq, Repr

/-- Effective granularity clamped into `[min 2 len, len]` when `len ≥ 2`. -/
def effGran (s : DdminState α) : Nat :=
  min (max s.gran 2) s.witness.length

/-- Scalar well-founded termination measure on `DdminState`. -/
def ddminMeasure (s : DdminState α) : Nat :=
  if s.done then 0
  else
    let len := s.witness.length
    let n := effGran s
    len * (len + 2) + (len - n) + 1

/-! ## Section 1: Chunk Geometry, Slice Lengths, and Sublist Safety -/

theorem takeSlice_sublist (xs : List α) (lo hi : Nat) :
    List.Sublist (takeSlice xs lo hi) xs := by
  unfold takeSlice
  exact List.Sublist.trans (List.take_sublist (hi - lo) (xs.drop lo)) (List.drop_sublist lo xs)

theorem omitSlice_sublist (xs : List α) (lo hi : Nat) (h : lo ≤ hi) :
    List.Sublist (omitSlice xs lo hi) xs := by
  unfold omitSlice
  have hsplit : xs = xs.take lo ++ xs.drop lo := (List.take_append_drop lo xs).symm
  have hdrop : List.Sublist (xs.drop hi) (xs.drop lo) := by
    have hEq : hi = lo + (hi - lo) := by omega
    rw [hEq, ← List.drop_drop]
    exact List.drop_sublist (hi - lo) (xs.drop lo)
  conv => rhs; rw [hsplit]
  exact List.Sublist.append (List.Sublist.refl (xs.take lo)) hdrop

theorem takeSlice_length (xs : List α) (lo hi : Nat) (hhi : hi ≤ xs.length) :
    (takeSlice xs lo hi).length = hi - lo := by
  unfold takeSlice
  simp only [List.length_take, List.length_drop]
  omega

theorem takeSlice_length_lt (xs : List α) (lo hi : Nat)
    (hhi : hi ≤ xs.length) (hstrict : hi - lo < xs.length) :
    (takeSlice xs lo hi).length < xs.length := by
  rw [takeSlice_length xs lo hi hhi]
  exact hstrict

theorem omitSlice_length (xs : List α) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ xs.length) :
    (omitSlice xs lo hi).length = xs.length - (hi - lo) := by
  unfold omitSlice
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem omitSlice_length_lt (xs : List α) (lo hi : Nat)
    (hlo : lo < hi) (hhi : hi ≤ xs.length) :
    (omitSlice xs lo hi).length < xs.length := by
  rw [omitSlice_length xs lo hi (Nat.le_of_lt hlo) hhi]
  omega

theorem chunkHi_le (len n idx : Nat) : chunkHi len n idx ≤ len := by
  unfold chunkHi
  exact Nat.min_le_right _ _

theorem chunkSize_self (len : Nat) (hlen : 0 < len) : chunkSize len len = 1 := by
  unfold chunkSize
  have hne : len ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hlt : len - 1 < len := by omega
  have hadd : len + len - 1 = len + (len - 1) := by omega
  rw [hadd, Nat.add_div_left _ hlen, Nat.div_eq_of_lt hlt]

theorem chunkBounds_unit_eq_removeAt (xs : List α) (idx : Nat) (hidx : idx < xs.length) :
    chunkLo xs.length xs.length idx = idx ∧
    chunkHi xs.length xs.length idx = idx + 1 ∧
    omitSlice xs (chunkLo xs.length xs.length idx) (chunkHi xs.length xs.length idx) =
      removeAt xs idx := by
  have hlen : 0 < xs.length := Nat.lt_of_le_of_lt (Nat.zero_le idx) hidx
  have hcs : chunkSize xs.length xs.length = 1 := chunkSize_self xs.length hlen
  have hlo : chunkLo xs.length xs.length idx = idx := by
    unfold chunkLo
    rw [hcs, Nat.mul_one]
  have hhi : chunkHi xs.length xs.length idx = idx + 1 := by
    unfold chunkHi
    rw [hcs, Nat.mul_one]
    exact Nat.min_eq_left hidx
  refine ⟨hlo, hhi, ?_⟩
  rw [hlo, hhi]
  rfl

/-! ## Section 2: Subset & Complement Scanning Primitives -/

/-- Scan chunks `n - k, ..., n - 1` for a strictly smaller failing subset. -/
def scanSubsets (oracle : Oracle α) (xs : List α) (n : Nat) : Nat → Option (List α)
  | 0 => none
  | k + 1 =>
      let idx := n - (k + 1)
      let lo := chunkLo xs.length n idx
      let hi := chunkHi xs.length n idx
      if lo < hi && hi - lo < xs.length then
        let cand := takeSlice xs lo hi
        if oracle cand then some cand else scanSubsets oracle xs n k
      else
        scanSubsets oracle xs n k

/-- Scan chunks `n - k, ..., n - 1` for a strictly smaller failing complement. -/
def scanComplements (oracle : Oracle α) (xs : List α) (n : Nat) : Nat → Option (List α)
  | 0 => none
  | k + 1 =>
      let idx := n - (k + 1)
      let lo := chunkLo xs.length n idx
      let hi := chunkHi xs.length n idx
      if lo < hi then
        let cand := omitSlice xs lo hi
        if oracle cand then some cand else scanComplements oracle xs n k
      else
        scanComplements oracle xs n k

theorem scanSubsets_some (oracle : Oracle α) (xs : List α) (n k : Nat) (ys : List α)
    (h : scanSubsets oracle xs n k = some ys) :
    oracle ys = true ∧ ys.length < xs.length ∧ List.Sublist ys xs := by
  induction k with
  | zero =>
      simp only [scanSubsets] at h
      cases h
  | succ k ih =>
      simp only [scanSubsets] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        split at h
        · rename_i hor
          cases h
          have hhi : chunkHi xs.length n (n - (k + 1)) ≤ xs.length := chunkHi_le _ _ _
          exact ⟨hor,
            takeSlice_length_lt xs _ _ hhi hcond.2,
            takeSlice_sublist xs _ _⟩
        · exact ih h
      · exact ih h

theorem scanComplements_some (oracle : Oracle α) (xs : List α) (n k : Nat) (ys : List α)
    (h : scanComplements oracle xs n k = some ys) :
    oracle ys = true ∧ ys.length < xs.length ∧ List.Sublist ys xs := by
  induction k with
  | zero =>
      simp only [scanComplements] at h
      cases h
  | succ k ih =>
      simp only [scanComplements] at h
      split at h
      · rename_i hlo
        split at h
        · rename_i hor
          cases h
          have hhi : chunkHi xs.length n (n - (k + 1)) ≤ xs.length := chunkHi_le _ _ _
          exact ⟨hor,
            omitSlice_length_lt xs _ _ hlo hhi,
            omitSlice_sublist xs _ _ (Nat.le_of_lt hlo)⟩
        · exact ih h
      · exact ih h

theorem scanComplements_none_all_pass (oracle : Oracle α) (xs : List α) (n k : Nat)
    (hk : k ≤ n) (hnone : scanComplements oracle xs n k = none) :
    ∀ idx, n - k ≤ idx → idx < n →
      chunkLo xs.length n idx < chunkHi xs.length n idx →
      oracle (omitSlice xs (chunkLo xs.length n idx) (chunkHi xs.length n idx)) = false := by
  induction k with
  | zero =>
      intro idx hge hlt _
      omega
  | succ k ih =>
      intro idx hge hlt hlo
      simp only [scanComplements] at hnone
      by_cases heq : idx = n - (k + 1)
      · subst heq
        simp only [hlo, ↓reduceIte] at hnone
        cases hor : oracle (omitSlice xs (chunkLo xs.length n (n - (k + 1)))
            (chunkHi xs.length n (n - (k + 1))))
        · rfl
        · simp only [hor, ↓reduceIte] at hnone
          cases hnone
      · have hge' : n - k ≤ idx := by omega
        have hnone' : scanComplements oracle xs n k = none := by
          split at hnone
          · split at hnone
            · cases hnone
            · exact hnone
          · exact hnone
        exact ih (Nat.le_of_succ_le hk) hnone' idx hge' hlt hlo

/-! ## Section 3: Deterministic `ddmin` Transition, Strict Progress, and Measure Descent -/

/-- Single deterministic step of `ddmin`. -/
def ddminStep (oracle : Oracle α) (s : DdminState α) : DdminState α :=
  if s.done then
    s
  else if s.witness.length < 2 then
    { s with done := true }
  else
    match scanSubsets oracle s.witness (effGran s) (effGran s) with
    | some sub =>
        { witness := sub, gran := 2, done := false }
    | none =>
        match scanComplements oracle s.witness (effGran s) (effGran s) with
        | some comp =>
            { witness := comp, gran := max (effGran s - 1) 2, done := false }
        | none =>
            if effGran s < s.witness.length then
              { witness := s.witness, gran := min (2 * effGran s) s.witness.length, done := false }
            else
              { s with done := true }

/-- Progress classification for every non-terminal `ddminStep`. -/
def StrictProgress (s s' : DdminState α) : Prop :=
  s'.witness.length < s.witness.length ∨
  (s'.witness.length = s.witness.length ∧ effGran s < effGran s') ∨
  s'.done = true

theorem effGran_bounds (s : DdminState α) (hlen : 2 ≤ s.witness.length) :
    2 ≤ effGran s ∧ effGran s ≤ s.witness.length := by
  unfold effGran
  omega

theorem ddminStep_strict_progress (oracle : Oracle α) (s : DdminState α)
    (hnd : s.done = false) :
    StrictProgress s (ddminStep oracle s) := by
  unfold ddminStep
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Or.inr (Or.inr rfl)
  · rename_i hge2
    have hlen : 2 ≤ s.witness.length := by omega
    have hgb := effGran_bounds s hlen
    cases hsub : scanSubsets oracle s.witness (effGran s) (effGran s) with
    | some sub =>
        dsimp only
        have hlt := (scanSubsets_some oracle s.witness _ _ sub hsub).2.1
        exact Or.inl hlt
    | none =>
        dsimp only
        cases hcomp : scanComplements oracle s.witness (effGran s) (effGran s) with
        | some comp =>
            dsimp only
            have hlt := (scanComplements_some oracle s.witness _ _ comp hcomp).2.1
            exact Or.inl hlt
        | none =>
            dsimp only
            split
            · rename_i hlt
              right; left
              refine ⟨rfl, ?_⟩
              show effGran s < min (max (min (2 * effGran s) s.witness.length) 2) s.witness.length
              omega
            · exact Or.inr (Or.inr rfl)

private theorem rank_lt_of_len_lt (len' len gap' gap : Nat)
    (hlen : len' < len) (hgap' : gap' ≤ len') :
    len' * (len' + 2) + gap' + 1 < len * (len + 2) + gap + 1 := by
  have h1 : len' + 1 ≤ len := hlen
  have h2 : (len' + 1) * (len' + 3) ≤ len * (len + 2) :=
    Nat.mul_le_mul h1 (by omega)
  have h3 : len' * (len' + 2) + len' < (len' + 1) * (len' + 3) := by
    have ha : len' * (len' + 2) = len' * len' + 2 * len' := by
      rw [Nat.mul_add, Nat.mul_comm len' 2]
    have hb : (len' + 1) * (len' + 3) = len' * len' + 4 * len' + 3 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm len' 3]
      omega
    omega
  omega

theorem ddminStep_measure_lt (oracle : Oracle α) (s : DdminState α)
    (hnd : s.done = false) :
    ddminMeasure (ddminStep oracle s) < ddminMeasure s := by
  have hprog := ddminStep_strict_progress oracle s hnd
  rcases hprog with hlen | ⟨heq, hgran⟩ | hdone
  · unfold ddminMeasure
    simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    split
    · omega
    · exact rank_lt_of_len_lt _ _ _ _ hlen (Nat.sub_le _ _)
  · unfold ddminMeasure
    simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    split
    · omega
    · have hle : effGran (ddminStep oracle s) ≤ (ddminStep oracle s).witness.length := by
        unfold effGran
        exact Nat.min_le_right _ _
      rw [heq] at hle ⊢
      omega
  · unfold ddminMeasure
    simp only [hdone, hnd, Bool.false_eq_true, ↓reduceIte]
    omega

theorem ddminStep_preserves_failing (oracle : Oracle α) (s : DdminState α)
    (hfail : oracle s.witness = true) :
    oracle (ddminStep oracle s).witness = true := by
  unfold ddminStep
  split
  · exact hfail
  · split
    · exact hfail
    · cases hsub : scanSubsets oracle s.witness (effGran s) (effGran s) with
      | some sub =>
          dsimp only
          exact (scanSubsets_some oracle s.witness _ _ sub hsub).1
      | none =>
          dsimp only
          cases hcomp : scanComplements oracle s.witness (effGran s) (effGran s) with
          | some comp =>
              dsimp only
              exact (scanComplements_some oracle s.witness _ _ comp hcomp).1
          | none =>
              dsimp only
              split <;> exact hfail

theorem ddminStep_sublist (oracle : Oracle α) (s : DdminState α) :
    List.Sublist (ddminStep oracle s).witness s.witness := by
  unfold ddminStep
  split
  · exact List.Sublist.refl _
  · split
    · exact List.Sublist.refl _
    · cases hsub : scanSubsets oracle s.witness (effGran s) (effGran s) with
      | some sub =>
          dsimp only
          exact (scanSubsets_some oracle s.witness _ _ sub hsub).2.2
      | none =>
          dsimp only
          cases hcomp : scanComplements oracle s.witness (effGran s) (effGran s) with
          | some comp =>
              dsimp only
              exact (scanComplements_some oracle s.witness _ _ comp hcomp).2.2
          | none =>
              dsimp only
              split <;> exact List.Sublist.refl _

theorem ddminStep_length_le (oracle : Oracle α) (s : DdminState α) :
    (ddminStep oracle s).witness.length ≤ s.witness.length :=
  List.Sublist.length_le (ddminStep_sublist oracle s)

theorem ddminStep_done_implies_oneMinimal (oracle : Oracle α) (s : DdminState α)
    (hempty : MonotonicOnEmpty oracle)
    (hfail : oracle s.witness = true)
    (hnd : s.done = false)
    (hdone : (ddminStep oracle s).done = true) :
    IsOneMinimal oracle (ddminStep oracle s).witness := by
  unfold MonotonicOnEmpty at hempty
  unfold ddminStep at hdone ⊢
  simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hdone ⊢
  split at hdone
  · rename_i hlt2
    simp only [hlt2, ↓reduceIte]
    refine ⟨hfail, ?_⟩
    intro i hi
    cases hxs : s.witness with
    | nil =>
        rw [hxs] at hfail
        rw [hempty] at hfail
        cases hfail
    | cons x rest =>
        cases rest with
        | nil =>
            have hi0 : i = 0 := by
              rw [hxs] at hi
              simp only [List.length_cons, List.length_nil] at hi
              omega
            subst hi0
            simpa [removeAt, omitSlice] using hempty
        | cons y ys =>
            rw [hxs] at hlt2
            simp only [List.length_cons] at hlt2
            omega
  · rename_i hge2
    simp only [hge2, ↓reduceIte]
    have hlen : 2 ≤ s.witness.length := by omega
    have hgb := effGran_bounds s hlen
    cases hsub : scanSubsets oracle s.witness (effGran s) (effGran s) with
    | some sub =>
        simp only [hsub] at hdone
        cases hdone
    | none =>
        simp only [hsub] at hdone ⊢
        cases hcomp : scanComplements oracle s.witness (effGran s) (effGran s) with
        | some comp =>
            simp only [hcomp] at hdone
            cases hdone
        | none =>
            simp only [hcomp] at hdone ⊢
            split at hdone
            · cases hdone
            · rename_i hnotlt
              simp only [hnotlt, ↓reduceIte]
              have hneq : effGran s = s.witness.length := by omega
              refine ⟨hfail, ?_⟩
              intro idx hidx
              have hall := scanComplements_none_all_pass oracle s.witness (effGran s) (effGran s)
                (Nat.le_refl _) hcomp idx (by omega) (by omega)
              rw [hneq] at hall
              have hunit := chunkBounds_unit_eq_removeAt s.witness idx hidx
              rw [← hunit.2.2]
              exact hall (by omega)

/-! ## Section 4: Well-Founded Total `ddmin` Execution and Main Theorems -/

/-- Well-founded total `ddmin` loop, terminating by strict descent of `ddminMeasure`. -/
def ddminLoop (oracle : Oracle α) (s : DdminState α) : DdminState α :=
  if hnd : s.done = false then
    have _ : ddminMeasure (ddminStep oracle s) < ddminMeasure s :=
      ddminStep_measure_lt oracle s hnd
    ddminLoop oracle (ddminStep oracle s)
  else
    s
termination_by ddminMeasure s

/-- Top-level deterministic `ddmin` shrinker starting at granularity 2. -/
def ddmin (oracle : Oracle α) (xs : List α) : List α :=
  (ddminLoop oracle { witness := xs, gran := 2, done := false }).witness

theorem ddminLoop_terminates_done (oracle : Oracle α) (s : DdminState α) :
    (ddminLoop oracle s).done = true := by
  unfold ddminLoop
  split
  · rename_i hnd
    have _ : ddminMeasure (ddminStep oracle s) < ddminMeasure s :=
      ddminStep_measure_lt oracle s hnd
    exact ddminLoop_terminates_done oracle (ddminStep oracle s)
  · rename_i hdone
    cases h : s.done
    · exact absurd h hdone
    · rfl
termination_by ddminMeasure s

theorem ddminLoop_preserves_failing (oracle : Oracle α) (s : DdminState α)
    (hfail : oracle s.witness = true) :
    oracle (ddminLoop oracle s).witness = true := by
  unfold ddminLoop
  split
  · rename_i hnd
    have _ : ddminMeasure (ddminStep oracle s) < ddminMeasure s :=
      ddminStep_measure_lt oracle s hnd
    exact ddminLoop_preserves_failing oracle (ddminStep oracle s)
      (ddminStep_preserves_failing oracle s hfail)
  · exact hfail
termination_by ddminMeasure s

theorem ddminLoop_sublist (oracle : Oracle α) (s : DdminState α) :
    List.Sublist (ddminLoop oracle s).witness s.witness := by
  unfold ddminLoop
  split
  · rename_i hnd
    have _ : ddminMeasure (ddminStep oracle s) < ddminMeasure s :=
      ddminStep_measure_lt oracle s hnd
    exact List.Sublist.trans
      (ddminLoop_sublist oracle (ddminStep oracle s))
      (ddminStep_sublist oracle s)
  · exact List.Sublist.refl _
termination_by ddminMeasure s

theorem ddminLoop_oneMinimal (oracle : Oracle α) (s : DdminState α)
    (hempty : MonotonicOnEmpty oracle)
    (hfail : oracle s.witness = true)
    (hnd : s.done = false) :
    IsOneMinimal oracle (ddminLoop oracle s).witness := by
  unfold ddminLoop
  simp only [hnd, ↓reduceDIte]
  have _ : ddminMeasure (ddminStep oracle s) < ddminMeasure s :=
    ddminStep_measure_lt oracle s hnd
  have hfail' : oracle (ddminStep oracle s).witness = true :=
    ddminStep_preserves_failing oracle s hfail
  cases hdone' : (ddminStep oracle s).done with
  | true =>
      have hmin := ddminStep_done_implies_oneMinimal oracle s hempty hfail hnd hdone'
      unfold ddminLoop
      simp only [hdone', Bool.true_eq_false, ↓reduceDIte]
      exact hmin
  | false =>
      exact ddminLoop_oneMinimal oracle (ddminStep oracle s) hempty hfail' hdone'
termination_by ddminMeasure s

/-- Main Theorem: `ddmin` terminates at a 1-minimal failing subsequence of `xs`. -/
theorem ddmin_terminates_oneMinimal (oracle : Oracle α) (xs : List α)
    (hempty : MonotonicOnEmpty oracle)
    (hfail : oracle xs = true) :
    IsOneMinimal oracle (ddmin oracle xs) ∧
    List.Sublist (ddmin oracle xs) xs ∧
    (ddmin oracle xs).length ≤ xs.length ∧
    0 < (ddmin oracle xs).length := by
  have hmin : IsOneMinimal oracle (ddmin oracle xs) :=
    ddminLoop_oneMinimal oracle { witness := xs, gran := 2, done := false } hempty hfail rfl
  have hsub : List.Sublist (ddmin oracle xs) xs :=
    ddminLoop_sublist oracle { witness := xs, gran := 2, done := false }
  have hlen : (ddmin oracle xs).length ≤ xs.length := List.Sublist.length_le hsub
  have hpos : 0 < (ddmin oracle xs).length := by
    cases h : ddmin oracle xs with
    | nil =>
        have hf := hmin.1
        rw [h, hempty] at hf
        cases hf
    | cons _ _ =>
        simp only [List.length_cons]
        omega
  exact ⟨hmin, hsub, hlen, hpos⟩

/-! ## Section 5: Executable 1-Minimality Verifier Equivalence -/

/-- Executable checker matching the post-shrink verification loop in `zed/lib/sim/shrink.zed`. -/
def checkSingleDeletions (oracle : Oracle α) (xs : List α) : Nat → Bool
  | 0 => true
  | k + 1 =>
      !(oracle (removeAt xs k)) && checkSingleDeletions oracle xs k

/-- Executable 1-minimality predicate. -/
def isOneMinimalBool (oracle : Oracle α) (xs : List α) : Bool :=
  oracle xs && checkSingleDeletions oracle xs xs.length

theorem checkSingleDeletions_iff (oracle : Oracle α) (xs : List α) (k : Nat) :
    checkSingleDeletions oracle xs k = true ↔
      ∀ i, i < k → oracle (removeAt xs i) = false := by
  induction k with
  | zero =>
      simp only [checkSingleDeletions]
      exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => True.intro⟩
  | succ k ih =>
      simp only [checkSingleDeletions, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨hk, hrest⟩ i hi
        by_cases heq : i = k
        · subst heq; exact hk
        · exact ih.mp hrest i (by omega)
      · intro hall
        exact ⟨hall k (Nat.lt_succ_self k), ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))⟩

theorem isOneMinimalBool_iff (oracle : Oracle α) (xs : List α) :
    isOneMinimalBool oracle xs = true ↔ IsOneMinimal oracle xs := by
  unfold isOneMinimalBool IsOneMinimal
  simp only [Bool.and_eq_true, checkSingleDeletions_iff]

theorem ddmin_passes_executable_verifier (oracle : Oracle α) (xs : List α)
    (hempty : MonotonicOnEmpty oracle)
    (hfail : oracle xs = true) :
    isOneMinimalBool oracle (ddmin oracle xs) = true :=
  (isOneMinimalBool_iff oracle (ddmin oracle xs)).mpr
    (ddmin_terminates_oneMinimal oracle xs hempty hfail).1

/-! ## Section 6: Negative-Control Counterexamples -/

/-- Negative Control 1: Without `MonotonicOnEmpty` (`oracle [] = false`), `ddmin` can terminate
    on a non-1-minimal witness (here `[0]` when the oracle constantly returns `true`). -/
theorem neg_control_non_monotonic_empty_breaks_oneMinimal :
    ∃ (oracle : Oracle Nat) (xs : List Nat),
      oracle xs = true ∧
      ¬ MonotonicOnEmpty oracle ∧
      ¬ IsOneMinimal oracle (ddmin oracle xs) := by
  refine ⟨fun _ => true, [0], rfl, ?_, ?_⟩
  · intro h
    cases h
  · intro hmin
    have hstep :
        ddminStep (fun _ => true) { witness := [0], gran := 2, done := false } =
          { witness := [0], gran := 2, done := true } := rfl
    have hdd : ddmin (fun _ => true) [0] = [0] := by
      unfold ddmin
      rw [ddminLoop]
      simp only [↓reduceDIte, hstep]
      rw [ddminLoop]
      simp only [Bool.true_eq_false, ↓reduceDIte]
    rw [hdd] at hmin
    have h0 := hmin.2 0 (by decide)
    cases h0

/-- Negative Control 2: Without an initially failing witness (`oracle xs = true`),
    `ddmin` does not produce a 1-minimal failing witness. -/
theorem neg_control_passing_initial_not_oneMinimal :
    ∃ (oracle : Oracle Nat) (xs : List Nat),
      MonotonicOnEmpty oracle ∧
      oracle xs = false ∧
      ¬ IsOneMinimal oracle (ddmin oracle xs) := by
  refine ⟨fun _ => false, [0, 1], rfl, rfl, ?_⟩
  intro hmin
  have hf := hmin.1
  cases hf

/-- Negative Control 3: 1-minimality does not imply global minimality; with two disjoint
    failing cores `{1, 2}` and `{3}`, `[1, 2]` is a 1-minimal failing witness of length 2
    even though `[3]` is a strictly smaller failing witness of length 1. -/
theorem neg_control_oneMinimal_not_global_minimum :
    ∃ (oracle : Oracle Nat) (xs ys : List Nat),
      MonotonicOnEmpty oracle ∧
      IsOneMinimal oracle xs ∧
      oracle ys = true ∧
      ys.length < xs.length := by
  let oracle : Oracle Nat := fun zs =>
    (zs.contains 1 && zs.contains 2) || zs.contains 3
  refine ⟨oracle, [1, 2], [3], rfl, ?_, rfl, by decide⟩
  refine ⟨rfl, ?_⟩
  intro i hi
  have hi2 : i = 0 ∨ i = 1 := by
    simp only [List.length_cons, List.length_nil] at hi
    omega
  rcases hi2 with rfl | rfl <;> rfl

end ZedVerify.DdminTerminationMin
