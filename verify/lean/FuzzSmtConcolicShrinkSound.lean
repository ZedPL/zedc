/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Deterministic Delta-Debugging Minimal Counterexample Shrinker
  (Strict Size Decrease, Bounded Termination, Failing-Predicate Preservation & 1-Minimality)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FuzzSmtConcolicShrinkSound.lean
  Mirrors:
    - `zed/lib/sim/shrink.zed` (`omit_slice`, `ddmin_shrink`, `ShrinkOutcome`,
      1-minimality verifier loop)
    - `zed/tooling/doc_cover/test_shrink.zed` (`list_without_range`, `ddmin_complements`,
      Phase-1 binary halving + Phase-2 `ddmin` pipeline `shrink_list_by`)
    - `zed/selfhost/tests/ump_smt_fuzz_test.zed` (QF_LIA/QF_BV SMT & fuzz witness traces)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive proofs only;
  zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Slice Omission & Subsequence Algebra (`omitSlice`, `omitSliceLoop`)
      - Exact length decrease when `start < endIdx ≤ xs.length`
      - Sublist preservation (`List.Sublist (omitSlice xs start endIdx) xs`)
      - Equivalence between `xs.take start ++ xs.drop endIdx` and the index-filtering loop

    Part 2 — Deterministic Delta-Debugging Complement Scan (`ddminScan`)
      - Strict size decrease on every accepted candidate (`nextCur.length < cur.length`)
      - Exact failing-predicate preservation and `Sublist` inclusion
      - Oracle evaluation budget monotonicity (`used ≤ res.used ≤ maxIters`)
      - Unit-chunk completeness: an unbudgeted failed scan at `n = cur.length` proves
        every single-element deletion clears the failure (`1`-minimality)
      - Extensional determinism under equivalent predicates

    Part 3 — Unbounded Well-Founded Delta-Debugging (`ddminUnbounded`)
      - Quadratic-plus-gap ranking function `ddminMeasure len gran = len * len + (len - min gran len)`
      - Strict measure decrease on BOTH accepted shrink rounds AND granularity-refinement rounds
      - Fuel-free well-founded termination (`termination_by ddminMeasure cur.length gran`)
      - Explicit polynomial round bound (`rounds ≤ L * L + L + 1`) and oracle call bound
      - Automatic `1`-minimality upon termination whenever `minimal.length ≥ 2`

    Part 4 — Budget-Bounded `ddminShrink` & `1`-Minimality Verifier (Mirroring `shrink.zed`)
      - Exact model of `ddmin_shrink` + post-loop `ver` verifier
      - Failing-predicate preservation, `Sublist` integrity, strict `iterations ≤ maxIters`
      - Bounded rounds (`rounds ≤ L * L + L + 1`)
      - Soundness of `isOneMinimal = true`

    Part 5 — Phase-1 Binary Halving Pre-Pass & Composed Concolic/SMT Shrinker
      - `halveShrink` (strict halving on accepted steps, `≤ L` rounds, `fails` & `Sublist` preservation)
      - `concolicFullShrink` composing `halveShrink` + `ddminShrink`
      - Concrete SMT/concolic trace witness instantiation and executable kernel-checked theorem

    Part 6 — Master Combined Soundness Theorem (`fuzz_smt_concolic_shrink_master_sound`)

    Part 7 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
      - CE1: Non-failing initial input violates failing-predicate preservation
      - CE2: Omitting the `start < endIdx` guard stalls size decrease (`length` unchanged)
      - CE3: Exhausted `maxIters` budget preserves `fails` but breaks `1`-minimality
      - CE4: Flaky (non-deterministic) oracle breaks preservation on the true predicate
      - CE5: `1`-minimal witness is not necessarily a global minimum

  Verification command:
    lean --trust=0 -DwarningAsError=true verify/lean/FuzzSmtConcolicShrinkSound.lean
-/

namespace ZedVerify.FuzzSmtConcolicShrinkSound

/-! ## Part 1: Slice Omission & Subsequence Algebra -/

/-- Returns `xs` with elements at indices in `[start, endIdx)` omitted.
    Mirrors `omit_slice` in `zed/lib/sim/shrink.zed` and `list_without_range`
    in `zed/tooling/doc_cover/test_shrink.zed`. -/
def omitSlice {α : Type} (xs : List α) (start endIdx : Nat) : List α :=
  xs.take start ++ xs.drop endIdx

/-- Exact length formula for `omitSlice` when `start ≤ endIdx ≤ xs.length`. -/
theorem omitSlice_length_exact {α : Type} (xs : List α) (start endIdx : Nat)
    (hse : start ≤ endIdx) (he : endIdx ≤ xs.length) :
    (omitSlice xs start endIdx).length = xs.length - (endIdx - start) := by
  unfold omitSlice
  rw [List.length_append, List.length_take, List.length_drop]
  omega

/-- `omitSlice` never increases list length when `start ≤ endIdx`. -/
theorem omitSlice_length_le {α : Type} (xs : List α) (start endIdx : Nat)
    (hse : start ≤ endIdx) :
    (omitSlice xs start endIdx).length ≤ xs.length := by
  unfold omitSlice
  rw [List.length_append, List.length_take, List.length_drop]
  omega

/-- Strict length decrease: whenever a non-empty valid range `[start, endIdx)` is omitted
    (`start < endIdx` and `endIdx ≤ xs.length`), the resulting list is strictly shorter. -/
theorem omitSlice_length_lt {α : Type} (xs : List α) (start endIdx : Nat)
    (hlt : start < endIdx) (he : endIdx ≤ xs.length) :
    (omitSlice xs start endIdx).length < xs.length := by
  rw [omitSlice_length_exact xs start endIdx (Nat.le_of_lt hlt) he]
  omega

/-- Omitting a single valid index `j < xs.length` reduces length by exactly `1`. -/
theorem omitSlice_single_length {α : Type} (xs : List α) (j : Nat) (hj : j < xs.length) :
    (omitSlice xs j (j + 1)).length + 1 = xs.length := by
  have h := omitSlice_length_exact xs j (j + 1) (by omega) (by omega)
  omega

/-- Omitting an out-of-bounds range (`start ≥ xs.length`, `endIdx ≥ xs.length`) is a no-op. -/
theorem omitSlice_oob_eq {α : Type} (xs : List α) (start endIdx : Nat)
    (hs : xs.length ≤ start) (he : xs.length ≤ endIdx) :
    omitSlice xs start endIdx = xs := by
  unfold omitSlice
  rw [List.take_of_length_le hs, List.drop_of_length_le he, List.append_nil]

/-- `omitSlice xs start endIdx` is a `List.Sublist` of `xs` whenever `start ≤ endIdx`. -/
theorem omitSlice_sublist {α : Type} :
    ∀ (xs : List α) (start endIdx : Nat), start ≤ endIdx →
      List.Sublist (omitSlice xs start endIdx) xs
  | [], _, _, _ => by
      simp [omitSlice]
  | x :: xs, 0, 0, _ => by
      simp [omitSlice]
  | x :: xs, 0, endIdx + 1, _ => by
      simp only [omitSlice, List.take_zero, List.nil_append, List.drop_succ_cons]
      exact List.Sublist.cons x (omitSlice_sublist xs 0 endIdx (Nat.zero_le _))
  | x :: xs, start + 1, endIdx + 1, hse => by
      simp only [omitSlice, List.take_succ_cons, List.cons_append, List.drop_succ_cons]
      exact List.Sublist.cons_cons x (omitSlice_sublist xs start endIdx (Nat.le_of_succ_le_succ hse))

/-- Iterative index-filtering loop matching `omit_slice` in `zed/lib/sim/shrink.zed`. -/
def omitSliceLoopAux {α : Type} (start endIdx : Nat) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs =>
      if i < start || i ≥ endIdx then
        x :: omitSliceLoopAux start endIdx (i + 1) xs
      else
        omitSliceLoopAux start endIdx (i + 1) xs

def omitSliceLoop {α : Type} (xs : List α) (start endIdx : Nat) : List α :=
  omitSliceLoopAux start endIdx 0 xs

private theorem omitSliceLoopAux_shift {α : Type} (start endIdx i : Nat) (xs : List α)
    (hse : start ≤ endIdx) :
    omitSliceLoopAux start endIdx i xs =
      omitSlice xs (start - i) (endIdx - i) := by
  induction xs generalizing i with
  | nil => simp [omitSliceLoopAux, omitSlice]
  | cons x xs ih =>
      unfold omitSliceLoopAux
      by_cases hlt : i < start
      · have hcond : (i < start || decide (i ≥ endIdx)) = true := by simp [hlt]
        rw [hcond, ih (i + 1)]
        have h1 : start - i = (start - (i + 1)) + 1 := by omega
        have h2 : endIdx - i = (endIdx - (i + 1)) + 1 := by omega
        simp [omitSlice, h1, h2]
      · by_cases hge : i ≥ endIdx
        · have hcond : (decide (i < start) || decide (i ≥ endIdx)) = true := by simp [hge]
          rw [hcond, ih (i + 1)]
          have h1 : start - i = 0 := by omega
          have h2 : endIdx - i = 0 := by omega
          have h3 : start - (i + 1) = 0 := by omega
          have h4 : endIdx - (i + 1) = 0 := by omega
          simp [omitSlice, h1, h2, h3, h4]
        · have hcond : (decide (i < start) || decide (i ≥ endIdx)) = false := by
            simp [hlt, hge]
          rw [hcond, ih (i + 1)]
          have h1 : start - i = 0 := by omega
          have h2 : endIdx - i = (endIdx - (i + 1)) + 1 := by omega
          have h3 : start - (i + 1) = 0 := by omega
          simp [omitSlice, h1, h2, h3]

/-- Exact behavioral equivalence between the declarative `omitSlice` and the imperative
    index-filtering loop former helper omitSliceLoop (refactored/removed from `zed/lib/sim/shrink.zed`). -/
theorem omitSliceLoop_eq_omitSlice {α : Type} (xs : List α) (start endIdx : Nat)
    (hse : start ≤ endIdx) :
    omitSliceLoop xs start endIdx = omitSlice xs start endIdx := by
  unfold omitSliceLoop
  rw [omitSliceLoopAux_shift start endIdx 0 xs hse]
  simp

/-! ## Part 2: Deterministic Delta-Debugging Complement Scan -/

/-- Ceiling division `(a + b - 1) / b` for `b > 0`, returning `1` when `b = 0`.
    Mirrors `chunk = if n > 0 { (cur.len + n - 1) div n } else { 1 }`. -/
def ceilDiv (a b : Nat) : Nat :=
  if b > 0 then (a + b - 1) / b else 1

theorem ceilDiv_self_eq_one (m : Nat) (hm : m > 0) : ceilDiv m m = 1 := by
  unfold ceilDiv
  simp only [hm, ↓reduceIte]
  have h1 : m + m - 1 = 1 * m + (m - 1) := by omega
  rw [h1]
  have h2 : (1 * m + (m - 1)) / m = 1 + (m - 1) / m := by
    rw [Nat.add_comm (1 * m) (m - 1), Nat.add_mul_div_right _ _ hm, Nat.add_comm]
  rw [h2, Nat.div_eq_of_lt (by omega)]

/-- Optional oracle-evaluation budget check. -/
def withinBudget (budgetOpt : Option Nat) (used : Nat) : Bool :=
  match budgetOpt with
  | none => true
  | some maxIters => decide (used < maxIters)

/-- Result of scanning complement chunks in a single delta-debugging round. -/
structure DdminScanResult (α : Type) where
  found : Bool
  nextCur : List α
  used : Nat
  deriving Repr, DecidableEq

/-- Deterministic complement scan over `rem` remaining chunks starting at chunk index `idx`.
    Mirrors the inner `scan` loop in `zed/lib/sim/shrink.zed` (lines 45–58).
    When `budgetOpt = some maxIters`, stops if `used ≥ maxIters`;
    when `budgetOpt = none`, scans without an oracle call cap. -/
def ddminScan {α : Type} (cur : List α) (chunk : Nat) (budgetOpt : Option Nat)
    (fails : List α → Bool) : Nat → Nat → Nat → DdminScanResult α
  | 0, _, used => { found := false, nextCur := cur, used := used }
  | rem + 1, idx, used =>
      if !withinBudget budgetOpt used then
        { found := false, nextCur := cur, used := used }
      else
        let start := idx * chunk
        let endIdx := min (start + chunk) cur.length
        if start < endIdx then
          let comp := omitSlice cur start endIdx
          let used' := used + 1
          if fails comp then
            { found := true, nextCur := comp, used := used' }
          else
            ddminScan cur chunk budgetOpt fails rem (idx + 1) used'
        else
          ddminScan cur chunk budgetOpt fails rem (idx + 1) used

/-- **Core Strict Size Decrease & Preservation Invariant for `ddminScan`**:
    Whenever `ddminScan` accepts a complement (`res.found = true`):
    1. The accepted counterexample is strictly smaller: `res.nextCur.length < cur.length`.
    2. The accepted counterexample still triggers the failing predicate: `fails res.nextCur = true`.
    3. The accepted counterexample is a subsequence (`List.Sublist`) of `cur`.
    Whenever `ddminScan` rejects all chunks (`res.found = false`):
    4. `res.nextCur = cur`. -/
theorem ddminScan_invariants {α : Type} (cur : List α) (chunk : Nat) (budgetOpt : Option Nat)
    (fails : List α → Bool) :
    ∀ (rem idx used : Nat),
      let res := ddminScan cur chunk budgetOpt fails rem idx used
      (res.found = true →
        res.nextCur.length < cur.length ∧
        fails res.nextCur = true ∧
        List.Sublist res.nextCur cur) ∧
      (res.found = false → res.nextCur = cur) ∧
      used ≤ res.used ∧
      res.used ≤ used + rem := by
  intro rem
  induction rem with
  | zero =>
      intro idx used
      simp [ddminScan]
  | succ rem ih =>
      intro idx used
      unfold ddminScan
      dsimp only
      split
      · dsimp only
        refine ⟨by intro h; simp at h, by intro _; rfl, Nat.le_refl _, by omega⟩
      · split
        · rename_i hlt
          split
          · rename_i hfails
            dsimp only
            have hend : min (idx * chunk + chunk) cur.length ≤ cur.length := Nat.min_le_right _ _
            refine ⟨fun _ => ⟨omitSlice_length_lt cur _ _ hlt hend, hfails,
                               omitSlice_sublist cur _ _ (Nat.le_of_lt hlt)⟩,
                    by intro h; simp at h, by omega, by omega⟩
          · have ⟨h1, h2, h3, h4⟩ := ih (idx + 1) (used + 1)
            exact ⟨h1, h2, by omega, by omega⟩
        · have ⟨h1, h2, h3, h4⟩ := ih (idx + 1) used
          exact ⟨h1, h2, h3, by omega⟩

/-- **Strict Decrease on Accepted Step**: if `ddminScan` accepts a shrink, size strictly decreases. -/
theorem ddminScan_strict_decrease {α : Type} (cur : List α) (chunk : Nat) (budgetOpt : Option Nat)
    (fails : List α → Bool) (rem idx used : Nat)
    (hfound : (ddminScan cur chunk budgetOpt fails rem idx used).found = true) :
    (ddminScan cur chunk budgetOpt fails rem idx used).nextCur.length < cur.length :=
  ((ddminScan_invariants cur chunk budgetOpt fails rem idx used).1 hfound).1

/-- **Preservation of Failing Predicate across `ddminScan`**:
    If `fails cur = true`, then `fails res.nextCur = true` regardless of whether a shrink was found. -/
theorem ddminScan_preserves_fails {α : Type} (cur : List α) (chunk : Nat) (budgetOpt : Option Nat)
    (fails : List α → Bool) (rem idx used : Nat) (hf : fails cur = true) :
    fails (ddminScan cur chunk budgetOpt fails rem idx used).nextCur = true := by
  have ⟨h1, h2, _, _⟩ := ddminScan_invariants cur chunk budgetOpt fails rem idx used
  cases h : (ddminScan cur chunk budgetOpt fails rem idx used).found
  · rw [h2 h]; exact hf
  · exact (h1 h).2.1

/-- **Sublist Preservation across `ddminScan`**: `res.nextCur` is always a `List.Sublist` of `cur`. -/
theorem ddminScan_sublist {α : Type} (cur : List α) (chunk : Nat) (budgetOpt : Option Nat)
    (fails : List α → Bool) (rem idx used : Nat) :
    List.Sublist (ddminScan cur chunk budgetOpt fails rem idx used).nextCur cur := by
  have ⟨h1, h2, _, _⟩ := ddminScan_invariants cur chunk budgetOpt fails rem idx used
  cases h : (ddminScan cur chunk budgetOpt fails rem idx used).found
  · rw [h2 h]; exact List.Sublist.refl cur
  · exact (h1 h).2.2

/-- **Budget Respect for `ddminScan`**: when bounded by `some maxIters` and `used ≤ maxIters`,
    `res.used ≤ maxIters`. -/
theorem ddminScan_budget_le {α : Type} (cur : List α) (chunk maxIters : Nat)
    (fails : List α → Bool) :
    ∀ (rem idx used : Nat), used ≤ maxIters →
      (ddminScan cur chunk (some maxIters) fails rem idx used).used ≤ maxIters := by
  intro rem
  induction rem with
  | zero =>
      intro idx used hle
      simpa [ddminScan] using hle
  | succ rem ih =>
      intro idx used hle
      unfold ddminScan
      dsimp only
      split
      · exact hle
      · rename_i hwb
        have hltU : used < maxIters := by
          unfold withinBudget at hwb
          cases hdec : decide (used < maxIters)
          · simp [hdec] at hwb
          · exact of_decide_eq_true hdec
        split
        · split
          · dsimp only; omega
          · exact ih (idx + 1) (used + 1) (by omega)
        · exact ih (idx + 1) used hle

/-- **Unit-Chunk Completeness (1-Minimality Engine)**:
    When `ddminScan` runs with `chunk = 1` and no budget cutoff (`budgetOpt = none`),
    if `res.found = false`, then every single-element deletion `omitSlice cur j (j + 1)`
    for `idx ≤ j < idx + rem` (with `j < cur.length`) clears the failure (`fails ... = false`). -/
theorem ddminScan_unit_chunk_all_false {α : Type} (cur : List α) (fails : List α → Bool) :
    ∀ (rem idx used : Nat),
      (ddminScan cur 1 none fails rem idx used).found = false →
      ∀ j, idx ≤ j → j < idx + rem → j < cur.length →
        fails (omitSlice cur j (j + 1)) = false := by
  intro rem
  induction rem with
  | zero =>
      intro idx used _ j hlo hhi _
      omega
  | succ rem ih =>
      intro idx used hnf j hlo hhi hjlen
      unfold ddminScan at hnf
      simp only [withinBudget, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hnf
      by_cases hidxLen : idx < cur.length
      · have hmin : min (idx + 1) cur.length = idx + 1 := by omega
        have hlt : idx < min (idx + 1) cur.length := by omega
        simp only [hlt, ↓reduceIte] at hnf
        cases hf : fails (omitSlice cur idx (min (idx + 1) cur.length))
        · rw [hf] at hnf
          simp only [Bool.false_eq_true, ↓reduceIte] at hnf
          by_cases hjeq : j = idx
          · subst hjeq
            rwa [hmin] at hf
          · exact ih (idx + 1) (used + 1) hnf j (by omega) (by omega) hjlen
        · rw [hf] at hnf
          simp at hnf
      · omega

/-- **Extensional Determinism of `ddminScan`**: extensionally equal predicates yield
    identical scan results. -/
theorem ddminScan_deterministic {α : Type} (cur : List α) (chunk : Nat) (budgetOpt : Option Nat)
    (f1 f2 : List α → Bool) (heq : ∀ xs, f1 xs = f2 xs) :
    ∀ (rem idx used : Nat),
      ddminScan cur chunk budgetOpt f1 rem idx used =
      ddminScan cur chunk budgetOpt f2 rem idx used := by
  intro rem
  induction rem with
  | zero =>
      intro idx used; rfl
  | succ rem ih =>
      intro idx used
      unfold ddminScan
      dsimp only
      split
      · rfl
      · split
        · rw [heq]
          split
          · rfl
          · exact ih (idx + 1) (used + 1)
        · exact ih (idx + 1) used

/-! ## Part 3: Unbounded Well-Founded Delta-Debugging (`ddminUnbounded`) -/

/-- Well-founded ranking measure for delta-debugging:
    `Φ(len, gran) = len² + (len - min(gran, len))`.
    Strictly decreases by at least `1` on BOTH:
    - every accepted shrink (`len' < len`), AND
    - every granularity-doubling refinement (`len' = len` and `min(gran', len) > min(gran, len)`). -/
def ddminMeasure (len gran : Nat) : Nat :=
  len * len + (len - min gran len)

/-- Strict measure decrease on any accepted shrink (`len' < len`), regardless of `gran'`. -/
theorem ddminMeasure_shrink_lt (len len' gran gran' : Nat) (hlt : len' < len) :
    ddminMeasure len' gran' < ddminMeasure len gran := by
  unfold ddminMeasure
  have h1 : len' + 1 ≤ len := hlt
  have hsq : len' * len' + len' < len * len := by
    have hmul : len' * (len' + 1) ≤ (len - 1) * len :=
      Nat.mul_le_mul (by omega) h1
    have h1eq : len' * len' + len' = len' * (len' + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have h2eq : (len - 1) * len + len = len * len := by
      have : len - 1 + 1 = len := by omega
      calc (len - 1) * len + len
          = (len - 1) * len + 1 * len := by rw [Nat.one_mul]
        _ = (len - 1 + 1) * len := by rw [← Nat.add_mul]
        _ = len * len := by rw [this]
    omega
  omega

/-- Strict measure decrease on a granularity-doubling refinement round
    (`2 ≤ gran < len` implies `min(gran * 2, len) > gran`). -/
theorem ddminMeasure_refine_lt (len gran : Nat) (hg : 2 ≤ gran) (hlt : gran < len) :
    ddminMeasure len (min (gran * 2) len) < ddminMeasure len gran := by
  unfold ddminMeasure
  omega

/-- Strict measure decrease when clamping a degenerate granularity (`gran < 2 ≤ len`) up to `2`. -/
theorem ddminMeasure_clamp_lt (len gran : Nat) (hg : gran < 2) (hlen : 2 ≤ len) :
    ddminMeasure len (min 2 len) < ddminMeasure len gran := by
  unfold ddminMeasure
  omega

/-- Upper bound on the initial measure: `ddminMeasure len gran ≤ len * len + len`. -/
theorem ddminMeasure_le_quad (len gran : Nat) :
    ddminMeasure len gran ≤ len * len + len := by
  unfold ddminMeasure
  omega

/-- Output of unbounded delta-debugging. -/
structure UnboundedOutcome (α : Type) where
  minimal : List α
  rounds : Nat
  evals : Nat
  deriving Repr, DecidableEq

/-- Well-founded unbounded delta-debugging loop (pure total well-founded recursion, no fuel).
    Starts at `gran = 2` (`DDMIN_C[#minGran] = 2` in `zed/lib/sim/shrink.zed`) and terminates
    unconditionally because `ddminMeasure cur.length gran` strictly decreases on every recursive call. -/
def ddminUnboundedLoop {α : Type} (fails : List α → Bool)
    (cur : List α) (gran rounds evals : Nat) : UnboundedOutcome α :=
  if hlen : cur.length < 2 then
    { minimal := cur, rounds := rounds, evals := evals }
  else
    let n := min gran cur.length
    let chunk := ceilDiv cur.length n
    let scan := ddminScan cur chunk none fails n 0 evals
    if hfound : scan.found then
      let nextGran := max (n - 1) 2
      have _hdec : ddminMeasure scan.nextCur.length nextGran < ddminMeasure cur.length gran :=
        ddminMeasure_shrink_lt cur.length scan.nextCur.length gran nextGran
          (ddminScan_strict_decrease cur chunk none fails n 0 evals hfound)
      ddminUnboundedLoop fails scan.nextCur nextGran (rounds + 1) scan.used
    else
      if hdone : n ≥ cur.length then
        { minimal := cur, rounds := rounds + 1, evals := scan.used }
      else
        if hg : gran < 2 then
          have _hdec : ddminMeasure cur.length (min 2 cur.length) <
              ddminMeasure cur.length gran :=
            ddminMeasure_clamp_lt cur.length gran hg (by omega)
          ddminUnboundedLoop fails cur (min 2 cur.length) (rounds + 1) scan.used
        else
          have hneq : n = gran := by omega
          have _hdec : ddminMeasure cur.length (min (n * 2) cur.length) <
              ddminMeasure cur.length gran := by
            rw [hneq]
            exact ddminMeasure_refine_lt cur.length gran (by omega) (by omega)
          ddminUnboundedLoop fails cur (min (n * 2) cur.length) (rounds + 1) scan.used
termination_by ddminMeasure cur.length gran

/-- Entry point for unbounded deterministic delta-debugging starting at `gran = 2`. -/
def ddminUnbounded {α : Type} (schedule : List α) (fails : List α → Bool) : UnboundedOutcome α :=
  ddminUnboundedLoop fails schedule 2 0 0

/-- **Comprehensive Inductive Invariant for `ddminUnboundedLoop`**:
    1. Failing predicate preserved: `fails cur = true → fails res.minimal = true`
    2. Sublist preservation: `List.Sublist res.minimal cur`
    3. Size monotonicity: `res.minimal.length ≤ cur.length`
    4. Exact polynomial round bound: `res.rounds ≤ rounds + ddminMeasure cur.length gran + 1`
    5. Exact polynomial oracle evaluation bound:
       `res.evals ≤ evals + cur.length * (ddminMeasure cur.length gran + 1)`
    6. Automatic `1`-minimality whenever `res.minimal.length ≥ 2`:
       `∀ j < res.minimal.length, fails (omitSlice res.minimal j (j + 1)) = false` -/
theorem ddminUnboundedLoop_invariants {α : Type} (fails : List α → Bool)
    (cur : List α) (gran rounds evals : Nat) :
    (fails cur = true → fails (ddminUnboundedLoop fails cur gran rounds evals).minimal = true) ∧
    List.Sublist (ddminUnboundedLoop fails cur gran rounds evals).minimal cur ∧
    (ddminUnboundedLoop fails cur gran rounds evals).minimal.length ≤ cur.length ∧
    (ddminUnboundedLoop fails cur gran rounds evals).rounds ≤
      rounds + ddminMeasure cur.length gran + 1 ∧
    (ddminUnboundedLoop fails cur gran rounds evals).evals ≤
      evals + cur.length * (ddminMeasure cur.length gran + 1) ∧
    ((ddminUnboundedLoop fails cur gran rounds evals).minimal.length ≥ 2 →
      ∀ j, j < (ddminUnboundedLoop fails cur gran rounds evals).minimal.length →
        fails (omitSlice (ddminUnboundedLoop fails cur gran rounds evals).minimal j (j + 1)) = false) := by
  unfold ddminUnboundedLoop
  split
  · rename_i hlen
    dsimp only
    refine ⟨fun hf => hf, List.Sublist.refl cur, Nat.le_refl _, by omega, by omega,
            fun hge => by omega⟩
  · rename_i hlen
    dsimp only
    have hscanInv := ddminScan_invariants cur (ceilDiv cur.length (min gran cur.length))
      none fails (min gran cur.length) 0 evals
    dsimp only at hscanInv
    have hnle : min gran cur.length ≤ cur.length := Nat.min_le_right _ _
    have hdist : cur.length * (ddminMeasure cur.length gran + 1) =
        cur.length * ddminMeasure cur.length gran + cur.length := by
      rw [Nat.mul_add, Nat.mul_one]
    split
    · rename_i hfound
      have hlt := (hscanInv.1 hfound).1
      have hsubStep := (hscanInv.1 hfound).2.2
      have husedLe := hscanInv.2.2.2
      have hdec := ddminMeasure_shrink_lt cur.length
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none fails
          (min gran cur.length) 0 evals).nextCur.length
        gran (max (min gran cur.length - 1) 2) hlt
      have ih := ddminUnboundedLoop_invariants fails
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none fails
          (min gran cur.length) 0 evals).nextCur
        (max (min gran cur.length - 1) 2) (rounds + 1)
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none fails
          (min gran cur.length) 0 evals).used
      have hmul1 : (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none fails
          (min gran cur.length) 0 evals).nextCur.length *
          (ddminMeasure (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none fails
            (min gran cur.length) 0 evals).nextCur.length (max (min gran cur.length - 1) 2) + 1) ≤
          cur.length * ddminMeasure cur.length gran :=
        Nat.mul_le_mul (Nat.le_of_lt hlt) hdec
      exact ⟨fun hf => ih.1 (ddminScan_preserves_fails cur _ none fails _ 0 evals hf),
             List.Sublist.trans ih.2.1 hsubStep,
             Nat.le_trans ih.2.2.1 (Nat.le_of_lt hlt),
             by omega,
             by omega,
             ih.2.2.2.2.2⟩
    · rename_i hfound
      have hnf : (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none fails
          (min gran cur.length) 0 evals).found = false := by
        cases h : (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none fails
            (min gran cur.length) 0 evals).found
        · rfl
        · exact False.elim (hfound h)
      have husedLe := hscanInv.2.2.2
      split
      · rename_i hdone
        dsimp only
        have hneq : min gran cur.length = cur.length := by omega
        have hpos : cur.length > 0 := by omega
        have hchunk : ceilDiv cur.length (min gran cur.length) = 1 := by
          rw [hneq]
          exact ceilDiv_self_eq_one cur.length hpos
        have h1min : ∀ j, j < cur.length → fails (omitSlice cur j (j + 1)) = false := by
          intro j hj
          have hscanUnit : (ddminScan cur 1 none fails cur.length 0 evals).found = false := by
            rw [hchunk, hneq] at hnf
            exact hnf
          exact ddminScan_unit_chunk_all_false cur fails cur.length 0 evals hscanUnit j
            (Nat.zero_le j) (by omega) hj
        refine ⟨fun hf => hf, List.Sublist.refl cur, Nat.le_refl _, by omega, by omega,
                fun _ => h1min⟩
      · rename_i hdone
        split
        · rename_i hg
          have hdec := ddminMeasure_clamp_lt cur.length gran hg (by omega)
          have ih := ddminUnboundedLoop_invariants fails cur (min 2 cur.length) (rounds + 1)
            (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none fails
              (min gran cur.length) 0 evals).used
          have hmul1 : cur.length * (ddminMeasure cur.length (min 2 cur.length) + 1) ≤
              cur.length * ddminMeasure cur.length gran :=
            Nat.mul_le_mul_left cur.length hdec
          exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega, by omega, ih.2.2.2.2.2⟩
        · rename_i hg
          have hglt : gran < cur.length := by omega
          have hneq : min gran cur.length = gran := by omega
          have hdec : ddminMeasure cur.length (min (min gran cur.length * 2) cur.length) <
              ddminMeasure cur.length gran := by
            rw [hneq]
            exact ddminMeasure_refine_lt cur.length gran (by omega) hglt
          have ih := ddminUnboundedLoop_invariants fails cur
            (min (min gran cur.length * 2) cur.length) (rounds + 1)
            (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none fails
              (min gran cur.length) 0 evals).used
          have hmul1 : cur.length *
              (ddminMeasure cur.length (min (min gran cur.length * 2) cur.length) + 1) ≤
              cur.length * ddminMeasure cur.length gran :=
            Nat.mul_le_mul_left cur.length hdec
          exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega, by omega, ih.2.2.2.2.2⟩
termination_by ddminMeasure cur.length gran

/-- **Unbounded `ddmin` Preservation**: if `schedule` fails, the minimized witness fails. -/
theorem ddminUnbounded_preserves_fails {α : Type} (schedule : List α) (fails : List α → Bool)
    (hf : fails schedule = true) :
    fails (ddminUnbounded schedule fails).minimal = true :=
  (ddminUnboundedLoop_invariants fails schedule 2 0 0).1 hf

/-- **Unbounded `ddmin` Subsequence & Length Monotonicity**. -/
theorem ddminUnbounded_sublist_and_len {α : Type} (schedule : List α) (fails : List α → Bool) :
    List.Sublist (ddminUnbounded schedule fails).minimal schedule ∧
    (ddminUnbounded schedule fails).minimal.length ≤ schedule.length :=
  ⟨(ddminUnboundedLoop_invariants fails schedule 2 0 0).2.1,
   (ddminUnboundedLoop_invariants fails schedule 2 0 0).2.2.1⟩

/-- **Unbounded `ddmin` Bounded Termination**:
    Total rounds `≤ L² + L + 1` and total oracle evaluations `≤ L * (L² + L + 1)`. -/
theorem ddminUnbounded_bounded_termination {α : Type} (schedule : List α) (fails : List α → Bool) :
    (ddminUnbounded schedule fails).rounds ≤
      schedule.length * schedule.length + schedule.length + 1 ∧
    (ddminUnbounded schedule fails).evals ≤
      schedule.length * (schedule.length * schedule.length + schedule.length + 1) := by
  unfold ddminUnbounded
  have h := ddminUnboundedLoop_invariants fails schedule 2 0 0
  have hq := ddminMeasure_le_quad schedule.length 2
  have hmul := Nat.mul_le_mul_left schedule.length (Nat.add_le_add_right hq 1)
  exact ⟨by omega, by omega⟩

/-- **Unbounded `ddmin` Automatic 1-Minimality (for `minimal.length ≥ 2`)**. -/
theorem ddminUnbounded_one_minimal {α : Type} (schedule : List α) (fails : List α → Bool)
    (hge : (ddminUnbounded schedule fails).minimal.length ≥ 2) :
    ∀ j, j < (ddminUnbounded schedule fails).minimal.length →
      fails (omitSlice (ddminUnbounded schedule fails).minimal j (j + 1)) = false :=
  (ddminUnboundedLoop_invariants fails schedule 2 0 0).2.2.2.2.2 hge

/-- **Extensional Determinism of `ddminUnboundedLoop`**. -/
theorem ddminUnboundedLoop_deterministic {α : Type} (f1 f2 : List α → Bool)
    (heq : ∀ xs, f1 xs = f2 xs) (cur : List α) (gran rounds evals : Nat) :
    ddminUnboundedLoop f1 cur gran rounds evals =
    ddminUnboundedLoop f2 cur gran rounds evals := by
  unfold ddminUnboundedLoop
  split
  · rfl
  · rename_i hlen
    dsimp only
    have hscan := ddminScan_deterministic cur (ceilDiv cur.length (min gran cur.length))
      none f1 f2 heq (min gran cur.length) 0 evals
    rw [hscan]
    split
    · rename_i hfound
      have _hdec := ddminMeasure_shrink_lt cur.length
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) none f2
          (min gran cur.length) 0 evals).nextCur.length
        gran (max (min gran cur.length - 1) 2)
        (ddminScan_strict_decrease cur _ none f2 _ 0 evals hfound)
      exact ddminUnboundedLoop_deterministic f1 f2 heq _ _ _ _
    · split
      · rfl
      · rename_i hfound hdone
        split
        · rename_i hg
          have _hdec := ddminMeasure_clamp_lt cur.length gran hg (by omega)
          exact ddminUnboundedLoop_deterministic f1 f2 heq _ _ _ _
        · rename_i hg
          have hneq : min gran cur.length = gran := by omega
          have _hdec : ddminMeasure cur.length (min (min gran cur.length * 2) cur.length) <
              ddminMeasure cur.length gran := by
            rw [hneq]
            exact ddminMeasure_refine_lt cur.length gran (by omega) (by omega)
          exact ddminUnboundedLoop_deterministic f1 f2 heq _ _ _ _
termination_by ddminMeasure cur.length gran

theorem ddminUnbounded_deterministic {α : Type} (schedule : List α) (f1 f2 : List α → Bool)
    (heq : ∀ xs, f1 xs = f2 xs) :
    ddminUnbounded schedule f1 = ddminUnbounded schedule f2 :=
  ddminUnboundedLoop_deterministic f1 f2 heq schedule 2 0 0

/-! ## Part 4: Budget-Bounded `ddminShrink` & 1-Minimality Verifier (Mirroring `shrink.zed`) -/

/-- Outcome of budgeted 1-minimal delta-debugging.
    Mirrors `ShrinkOutcome` in `zed/lib/sim/shrink.zed`. -/
structure ShrinkOutcome (α : Type) where
  originalLen : Nat
  minimal : List α
  iterations : Nat
  rounds : Nat
  isOneMinimal : Bool
  deriving Repr, DecidableEq

/-- Intermediate state produced by the budgeted `ddmin` main loop. -/
private structure BudgetLoopState (α : Type) where
  cur : List α
  iters : Nat
  rounds : Nat
  deriving Repr, DecidableEq

/-- Well-founded budgeted `ddmin` loop mirroring lines 37–66 of `zed/lib/sim/shrink.zed`. -/
private def ddminBudgetLoop {α : Type} (maxIters : Nat) (fails : List α → Bool)
    (cur : List α) (gran iters rounds : Nat) : BudgetLoopState α :=
  if hstop : cur.length < 2 ∨ iters ≥ maxIters then
    { cur := cur, iters := iters, rounds := rounds }
  else
    let n := min gran cur.length
    let chunk := ceilDiv cur.length n
    let scan := ddminScan cur chunk (some maxIters) fails n 0 iters
    if hfound : scan.found then
      let nextGran := max (n - 1) 2
      have _hdec : ddminMeasure scan.nextCur.length nextGran < ddminMeasure cur.length gran :=
        ddminMeasure_shrink_lt cur.length scan.nextCur.length gran nextGran
          (ddminScan_strict_decrease cur chunk (some maxIters) fails n 0 iters hfound)
      ddminBudgetLoop maxIters fails scan.nextCur nextGran scan.used (rounds + 1)
    else
      if hdone : n ≥ cur.length then
        { cur := cur, iters := scan.used, rounds := rounds + 1 }
      else
        if hg : gran < 2 then
          have _hdec : ddminMeasure cur.length (min 2 cur.length) <
              ddminMeasure cur.length gran :=
            ddminMeasure_clamp_lt cur.length gran hg (by omega)
          ddminBudgetLoop maxIters fails cur (min 2 cur.length) scan.used (rounds + 1)
        else
          have hneq : n = gran := by omega
          have _hdec : ddminMeasure cur.length (min (n * 2) cur.length) <
              ddminMeasure cur.length gran := by
            rw [hneq]
            exact ddminMeasure_refine_lt cur.length gran (by omega) (by omega)
          ddminBudgetLoop maxIters fails cur (min (n * 2) cur.length) scan.used (rounds + 1)
termination_by ddminMeasure cur.length gran

/-- Post-loop 1-minimality verifier mirroring lines 67–75 of `zed/lib/sim/shrink.zed`.
    Checks every single-element deletion `omitSlice cur j (j + 1)` for `j < cur.length`
    within `maxIters`, returning `(isOneMinimal, totalIters)`. -/
def verifyOneMinimalAux {α : Type} (cur : List α) (maxIters : Nat) (fails : List α → Bool) :
    Nat → Nat → Nat → Bool × Nat
  | 0, _, used => (true, used)
  | rem + 1, j, used =>
      if used < maxIters then
        let subFails := fails (omitSlice cur j (j + 1))
        let used' := used + 1
        if subFails then
          (false, used')
        else
          verifyOneMinimalAux cur maxIters fails rem (j + 1) used'
      else
        (false, used)

def verifyOneMinimal {α : Type} (cur : List α) (maxIters used : Nat)
    (fails : List α → Bool) : Bool × Nat :=
  verifyOneMinimalAux cur maxIters fails cur.length 0 used

/-- Soundness & budget invariants of `verifyOneMinimalAux`. -/
theorem verifyOneMinimalAux_invariants {α : Type} (cur : List α) (maxIters : Nat)
    (fails : List α → Bool) :
    ∀ (rem j used : Nat), used ≤ maxIters →
      let (ok, used') := verifyOneMinimalAux cur maxIters fails rem j used
      used ≤ used' ∧ used' ≤ maxIters ∧
      (ok = true → ∀ k, j ≤ k → k < j + rem → fails (omitSlice cur k (k + 1)) = false) := by
  intro rem
  induction rem with
  | zero =>
      intro j used hle
      refine ⟨Nat.le_refl _, hle, fun _ k hlo hhi => by omega⟩
  | succ rem ih =>
      intro j used hle
      unfold verifyOneMinimalAux
      dsimp only
      split
      · rename_i hlt
        split
        · rename_i hsf
          refine ⟨by omega, by omega, fun h => by simp at h⟩
        · rename_i hsf
          have hsfFalse : fails (omitSlice cur j (j + 1)) = false := by
            cases h : fails (omitSlice cur j (j + 1)) <;> simp_all
          have ⟨h1, h2, h3⟩ := ih (j + 1) (used + 1) (by omega)
          refine ⟨by omega, h2, fun hok k hlo hhi => ?_⟩
          by_cases hkj : k = j
          · subst hkj; exact hsfFalse
          · exact h3 hok k (by omega) (by omega)
      · refine ⟨Nat.le_refl _, hle, fun h => by simp at h⟩

theorem verifyOneMinimalAux_deterministic {α : Type} (cur : List α) (maxIters : Nat)
    (f1 f2 : List α → Bool) (heq : ∀ xs, f1 xs = f2 xs) :
    ∀ (rem j used : Nat),
      verifyOneMinimalAux cur maxIters f1 rem j used =
      verifyOneMinimalAux cur maxIters f2 rem j used := by
  intro rem
  induction rem with
  | zero => intro j used; rfl
  | succ rem ih =>
      intro j used
      unfold verifyOneMinimalAux
      dsimp only
      split
      · rw [heq]
        split
        · rfl
        · exact ih (j + 1) (used + 1)
      · rfl

/-- Full budgeted 1-minimal delta-debugging shrinker mirroring `ddmin_shrink`
    in `zed/lib/sim/shrink.zed`. -/
def ddminShrink {α : Type} (schedule : List α) (maxIters : Nat)
    (fails : List α → Bool) : ShrinkOutcome α :=
  let lp := ddminBudgetLoop maxIters fails schedule 2 0 0
  let (ok, totalIters) := verifyOneMinimal lp.cur maxIters lp.iters fails
  { originalLen := schedule.length
    minimal := lp.cur
    iterations := totalIters
    rounds := lp.rounds
    isOneMinimal := ok }

private theorem ddminBudgetLoop_invariants {α : Type} (maxIters : Nat) (fails : List α → Bool)
    (cur : List α) (gran iters rounds : Nat) (hle : iters ≤ maxIters) :
    (fails cur = true → fails (ddminBudgetLoop maxIters fails cur gran iters rounds).cur = true) ∧
    List.Sublist (ddminBudgetLoop maxIters fails cur gran iters rounds).cur cur ∧
    (ddminBudgetLoop maxIters fails cur gran iters rounds).cur.length ≤ cur.length ∧
    iters ≤ (ddminBudgetLoop maxIters fails cur gran iters rounds).iters ∧
    (ddminBudgetLoop maxIters fails cur gran iters rounds).iters ≤ maxIters ∧
    (ddminBudgetLoop maxIters fails cur gran iters rounds).rounds ≤
      rounds + ddminMeasure cur.length gran + 1 := by
  unfold ddminBudgetLoop
  split
  · dsimp only
    exact ⟨fun hf => hf, List.Sublist.refl cur, Nat.le_refl _, Nat.le_refl _, hle, by omega⟩
  · rename_i hnotstop
    dsimp only
    have hscanInv := ddminScan_invariants cur (ceilDiv cur.length (min gran cur.length))
      (some maxIters) fails (min gran cur.length) 0 iters
    dsimp only at hscanInv
    have hscanLe := ddminScan_budget_le cur (ceilDiv cur.length (min gran cur.length))
      maxIters fails (min gran cur.length) 0 iters hle
    split
    · rename_i hfound
      have hlt := (hscanInv.1 hfound).1
      have hsubStep := (hscanInv.1 hfound).2.2
      have hdec := ddminMeasure_shrink_lt cur.length
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters) fails
          (min gran cur.length) 0 iters).nextCur.length
        gran (max (min gran cur.length - 1) 2) hlt
      have ih := ddminBudgetLoop_invariants maxIters fails
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters) fails
          (min gran cur.length) 0 iters).nextCur
        (max (min gran cur.length - 1) 2)
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters) fails
          (min gran cur.length) 0 iters).used
        (rounds + 1) hscanLe
      exact ⟨fun hf => ih.1 (ddminScan_preserves_fails cur _ (some maxIters) fails _ 0 iters hf),
             List.Sublist.trans ih.2.1 hsubStep,
             Nat.le_trans ih.2.2.1 (Nat.le_of_lt hlt),
             Nat.le_trans hscanInv.2.2.1 ih.2.2.2.1,
             ih.2.2.2.2.1,
             by omega⟩
    · split
      · dsimp only
        exact ⟨fun hf => hf, List.Sublist.refl cur, Nat.le_refl _,
               hscanInv.2.2.1, hscanLe, by omega⟩
      · rename_i hfound hdone
        split
        · rename_i hg
          have hdec := ddminMeasure_clamp_lt cur.length gran hg (by omega)
          have ih := ddminBudgetLoop_invariants maxIters fails cur (min 2 cur.length)
            (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters) fails
              (min gran cur.length) 0 iters).used
            (rounds + 1) hscanLe
          exact ⟨ih.1, ih.2.1, ih.2.2.1, Nat.le_trans hscanInv.2.2.1 ih.2.2.2.1,
                 ih.2.2.2.2.1, by omega⟩
        · rename_i hg
          have hglt : gran < cur.length := by omega
          have hneq : min gran cur.length = gran := by omega
          have hdec : ddminMeasure cur.length (min (min gran cur.length * 2) cur.length) <
              ddminMeasure cur.length gran := by
            rw [hneq]
            exact ddminMeasure_refine_lt cur.length gran (by omega) hglt
          have ih := ddminBudgetLoop_invariants maxIters fails cur
            (min (min gran cur.length * 2) cur.length)
            (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters) fails
              (min gran cur.length) 0 iters).used
            (rounds + 1) hscanLe
          exact ⟨ih.1, ih.2.1, ih.2.2.1, Nat.le_trans hscanInv.2.2.1 ih.2.2.2.1,
                 ih.2.2.2.2.1, by omega⟩
termination_by ddminMeasure cur.length gran

private theorem ddminBudgetLoop_deterministic {α : Type} (maxIters : Nat)
    (f1 f2 : List α → Bool) (heq : ∀ xs, f1 xs = f2 xs)
    (cur : List α) (gran iters rounds : Nat) :
    ddminBudgetLoop maxIters f1 cur gran iters rounds =
    ddminBudgetLoop maxIters f2 cur gran iters rounds := by
  unfold ddminBudgetLoop
  split
  · rfl
  · rename_i hnotstop
    dsimp only
    have hscan := ddminScan_deterministic cur (ceilDiv cur.length (min gran cur.length))
      (some maxIters) f1 f2 heq (min gran cur.length) 0 iters
    rw [hscan]
    split
    · rename_i hfound
      have _hdec := ddminMeasure_shrink_lt cur.length
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters) f2
          (min gran cur.length) 0 iters).nextCur.length
        gran (max (min gran cur.length - 1) 2)
        (ddminScan_strict_decrease cur _ (some maxIters) f2 _ 0 iters hfound)
      exact ddminBudgetLoop_deterministic maxIters f1 f2 heq _ _ _ _
    · split
      · rfl
      · rename_i hfound hdone
        split
        · rename_i hg
          have _hdec := ddminMeasure_clamp_lt cur.length gran hg (by omega)
          exact ddminBudgetLoop_deterministic maxIters f1 f2 heq _ _ _ _
        · rename_i hg
          have hneq : min gran cur.length = gran := by omega
          have _hdec : ddminMeasure cur.length (min (min gran cur.length * 2) cur.length) <
              ddminMeasure cur.length gran := by
            rw [hneq]
            exact ddminMeasure_refine_lt cur.length gran (by omega) (by omega)
          exact ddminBudgetLoop_deterministic maxIters f1 f2 heq _ _ _ _
termination_by ddminMeasure cur.length gran

/-- **Budgeted `ddminShrink` Preservation**: if `fails schedule = true`, then
    the returned minimized witness satisfies `fails outcome.minimal = true`. -/
theorem ddminShrink_preserves_fails {α : Type} (schedule : List α) (maxIters : Nat)
    (fails : List α → Bool) (hf : fails schedule = true) :
    fails (ddminShrink schedule maxIters fails).minimal = true :=
  (ddminBudgetLoop_invariants maxIters fails schedule 2 0 0 (Nat.zero_le _)).1 hf

/-- **Budgeted `ddminShrink` Sublist & Length Monotonicity**. -/
theorem ddminShrink_sublist_and_len {α : Type} (schedule : List α) (maxIters : Nat)
    (fails : List α → Bool) :
    List.Sublist (ddminShrink schedule maxIters fails).minimal schedule ∧
    (ddminShrink schedule maxIters fails).minimal.length ≤ schedule.length :=
  let h := ddminBudgetLoop_invariants maxIters fails schedule 2 0 0 (Nat.zero_le _)
  ⟨h.2.1, h.2.2.1⟩

/-- **Budgeted `ddminShrink` Strict Iteration & Round Bounds**:
    `iterations ≤ maxIters` and `rounds ≤ L² + L + 1`. -/
theorem ddminShrink_bounds {α : Type} (schedule : List α) (maxIters : Nat)
    (fails : List α → Bool) :
    (ddminShrink schedule maxIters fails).iterations ≤ maxIters ∧
    (ddminShrink schedule maxIters fails).rounds ≤
      schedule.length * schedule.length + schedule.length + 1 := by
  unfold ddminShrink
  dsimp only
  have hlp := ddminBudgetLoop_invariants maxIters fails schedule 2 0 0 (Nat.zero_le _)
  have hver := verifyOneMinimalAux_invariants
    (ddminBudgetLoop maxIters fails schedule 2 0 0).cur maxIters fails
    (ddminBudgetLoop maxIters fails schedule 2 0 0).cur.length 0
    (ddminBudgetLoop maxIters fails schedule 2 0 0).iters hlp.2.2.2.2.1
  have hq := ddminMeasure_le_quad schedule.length 2
  exact ⟨hver.2.1, by omega⟩

/-- **Budgeted `ddminShrink` 1-Minimality Verifier Soundness**:
    Whenever `outcome.isOneMinimal = true`, omitting ANY single element from `outcome.minimal`
    is guaranteed to clear the failing predicate. -/
theorem ddminShrink_verifier_sound {α : Type} (schedule : List α) (maxIters : Nat)
    (fails : List α → Bool)
    (h1m : (ddminShrink schedule maxIters fails).isOneMinimal = true) :
    ∀ j, j < (ddminShrink schedule maxIters fails).minimal.length →
      fails (omitSlice (ddminShrink schedule maxIters fails).minimal j (j + 1)) = false := by
  unfold ddminShrink at h1m ⊢
  dsimp only at h1m ⊢
  have hlp := ddminBudgetLoop_invariants maxIters fails schedule 2 0 0 (Nat.zero_le _)
  have hver := verifyOneMinimalAux_invariants
    (ddminBudgetLoop maxIters fails schedule 2 0 0).cur maxIters fails
    (ddminBudgetLoop maxIters fails schedule 2 0 0).cur.length 0
    (ddminBudgetLoop maxIters fails schedule 2 0 0).iters hlp.2.2.2.2.1
  intro j hj
  exact hver.2.2 h1m j (Nat.zero_le j) (by omega)

/-- **Budgeted `ddminShrink` Determinism**. -/
theorem ddminShrink_deterministic {α : Type} (schedule : List α) (maxIters : Nat)
    (f1 f2 : List α → Bool) (heq : ∀ xs, f1 xs = f2 xs) :
    ddminShrink schedule maxIters f1 = ddminShrink schedule maxIters f2 := by
  unfold ddminShrink verifyOneMinimal
  dsimp only
  rw [ddminBudgetLoop_deterministic maxIters f1 f2 heq schedule 2 0 0]
  rw [verifyOneMinimalAux_deterministic _ maxIters f1 f2 heq]

/-! ## Part 5: Phase-1 Binary Halving Pre-Pass & Concolic/SMT Witness Pipeline -/

/-- Single step of Phase-1 binary halving (mirroring `phase1` in
    `zed/tooling/doc_cover/test_shrink.zed` lines 351–361).
    Splits `cur` at `half = cur.length / 2`; prefers left half, else right half. -/
def halveStep {α : Type} (cur : List α) (fails : List α → Bool) : Option (List α) :=
  if cur.length ≤ 1 then
    none
  else
    let half := cur.length / 2
    let left := cur.take half
    if fails left then
      some left
    else
      let right := cur.drop half
      if fails right then
        some right
      else
        none

/-- Every accepted binary-halving step strictly decreases length, preserves `fails`,
    and returns a `List.Sublist` of `cur`. -/
theorem halveStep_strict_decrease {α : Type} (cur next : List α) (fails : List α → Bool)
    (hstep : halveStep cur fails = some next) :
    next.length < cur.length ∧ fails next = true ∧ List.Sublist next cur := by
  unfold halveStep at hstep
  split at hstep
  · simp at hstep
  · rename_i hgt
    dsimp only at hstep
    split at hstep
    · rename_i hfl
      injection hstep with heq
      subst heq
      refine ⟨by rw [List.length_take]; omega, hfl, ?_⟩
      have : cur.take (cur.length / 2) = omitSlice cur (cur.length / 2) cur.length := by
        simp [omitSlice]
      rw [this]
      exact omitSlice_sublist cur _ _ (by omega)
    · split at hstep
      · rename_i _ hfr
        injection hstep with heq
        subst heq
        refine ⟨by rw [List.length_drop]; omega, hfr, ?_⟩
        have : cur.drop (cur.length / 2) = omitSlice cur 0 (cur.length / 2) := by
          simp [omitSlice]
        rw [this]
        exact omitSlice_sublist cur 0 _ (Nat.zero_le _)
      · simp at hstep

/-- Well-founded Phase-1 binary halving loop (`termination_by cur.length`). -/
def halveShrinkLoop {α : Type} (fails : List α → Bool) (cur : List α) (steps : Nat) :
    List α × Nat :=
  match h : halveStep cur fails with
  | none => (cur, steps)
  | some next =>
      have _hlt : next.length < cur.length := (halveStep_strict_decrease cur next fails h).1
      halveShrinkLoop fails next (steps + 1)
termination_by cur.length

def halveShrink {α : Type} (schedule : List α) (fails : List α → Bool) : List α × Nat :=
  halveShrinkLoop fails schedule 0

theorem halveShrinkLoop_invariants {α : Type} (fails : List α → Bool)
    (cur : List α) (steps : Nat) :
    (fails cur = true → fails (halveShrinkLoop fails cur steps).1 = true) ∧
    List.Sublist (halveShrinkLoop fails cur steps).1 cur ∧
    (halveShrinkLoop fails cur steps).1.length ≤ cur.length ∧
    (halveShrinkLoop fails cur steps).2 ≤ steps + cur.length := by
  unfold halveShrinkLoop
  split
  · dsimp only
    exact ⟨fun hf => hf, List.Sublist.refl cur, Nat.le_refl _, by omega⟩
  · rename_i next h
    dsimp only
    have ⟨hlt, hfn, hsub⟩ := halveStep_strict_decrease cur next fails h
    have ih := halveShrinkLoop_invariants fails next (steps + 1)
    exact ⟨fun _ => ih.1 hfn,
           List.Sublist.trans ih.2.1 hsub,
           Nat.le_trans ih.2.2.1 (Nat.le_of_lt hlt),
           by omega⟩
termination_by cur.length

/-- Full two-phase concolic/SMT counterexample shrinker:
    Phase 1 (`halveShrink`) + Phase 2 (`ddminShrink`). -/
def concolicFullShrink {α : Type} (schedule : List α) (maxIters : Nat)
    (fails : List α → Bool) : ShrinkOutcome α :=
  let (p1, p1Steps) := halveShrink schedule fails
  let p2 := ddminShrink p1 maxIters fails
  { originalLen := schedule.length
    minimal := p2.minimal
    iterations := p2.iterations
    rounds := p1Steps + p2.rounds
    isOneMinimal := p2.isOneMinimal }

/-- **Full Two-Phase Concolic Shrinker Soundness**:
    Preserves `fails`, maintains `Sublist` & size monotonicity, respects `maxIters` in Phase 2,
    bounds total rounds by `L² + 2L + 1`, and guarantees `1`-minimality when `isOneMinimal = true`. -/
theorem concolicFullShrink_sound {α : Type} (schedule : List α) (maxIters : Nat)
    (fails : List α → Bool) (hf : fails schedule = true) :
    fails (concolicFullShrink schedule maxIters fails).minimal = true ∧
    List.Sublist (concolicFullShrink schedule maxIters fails).minimal schedule ∧
    (concolicFullShrink schedule maxIters fails).minimal.length ≤ schedule.length ∧
    (concolicFullShrink schedule maxIters fails).iterations ≤ maxIters ∧
    (concolicFullShrink schedule maxIters fails).rounds ≤
      schedule.length * schedule.length + 2 * schedule.length + 1 ∧
    ((concolicFullShrink schedule maxIters fails).isOneMinimal = true →
      ∀ j, j < (concolicFullShrink schedule maxIters fails).minimal.length →
        fails (omitSlice (concolicFullShrink schedule maxIters fails).minimal j (j + 1)) = false) := by
  unfold concolicFullShrink halveShrink
  dsimp only
  have hp1 := halveShrinkLoop_invariants fails schedule 0
  have hfp1 : fails (halveShrinkLoop fails schedule 0).1 = true := hp1.1 hf
  have hsub1 : List.Sublist (halveShrinkLoop fails schedule 0).1 schedule := hp1.2.1
  have hlen1 : (halveShrinkLoop fails schedule 0).1.length ≤ schedule.length := hp1.2.2.1
  have hsteps1 : (halveShrinkLoop fails schedule 0).2 ≤ schedule.length := by
    have := hp1.2.2.2; omega
  have hfp2 := ddminShrink_preserves_fails (halveShrinkLoop fails schedule 0).1 maxIters fails hfp1
  have ⟨hsub2, hlen2⟩ := ddminShrink_sublist_and_len (halveShrinkLoop fails schedule 0).1 maxIters fails
  have ⟨hit2, hrnd2⟩ := ddminShrink_bounds (halveShrinkLoop fails schedule 0).1 maxIters fails
  have hsq : (halveShrinkLoop fails schedule 0).1.length *
      (halveShrinkLoop fails schedule 0).1.length ≤ schedule.length * schedule.length :=
    Nat.mul_le_mul hlen1 hlen1
  refine ⟨hfp2, List.Sublist.trans hsub2 hsub1, Nat.le_trans hlen2 hlen1, hit2, by omega, ?_⟩
  exact ddminShrink_verifier_sound (halveShrinkLoop fails schedule 0).1 maxIters fails

/-- Concrete SMT / concolic trace event modeling a branch guard, QF_BV/QF_LIA assertion,
    or fault-injection step in `zedc`'s fuzz/SMT harness. -/
inductive ConcolicEvent where
  | branch (pc : Nat) (taken : Bool)
  | smtAssert (varId : Nat) (bound : Int)
  | faultInject (siteId : Nat)
  deriving Repr, DecidableEq

/-- Concrete 6-event concolic trace whose failure requires only two specific events
    (`smtAssert 1 0` and `faultInject 7`). -/
def sampleConcolicTrace : List ConcolicEvent :=
  [ .branch 10 true
  , .smtAssert 1 0
  , .branch 20 false
  , .branch 30 true
  , .faultInject 7
  , .branch 40 false ]

def sampleBugPredicate (xs : List ConcolicEvent) : Bool :=
  xs.contains (.smtAssert 1 0) && xs.contains (.faultInject 7)

/-- Single-step unfolding helper for concrete `ddminBudgetLoop` evaluation. -/
private theorem ddminBudgetLoop_step_found {α : Type} (maxIters : Nat) (fails : List α → Bool)
    (cur : List α) (gran iters rounds : Nat)
    (hnotstop : ¬(cur.length < 2 ∨ iters ≥ maxIters))
    (hfound : (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters)
      fails (min gran cur.length) 0 iters).found = true) :
    ddminBudgetLoop maxIters fails cur gran iters rounds =
      ddminBudgetLoop maxIters fails
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters)
          fails (min gran cur.length) 0 iters).nextCur
        (max (min gran cur.length - 1) 2)
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters)
          fails (min gran cur.length) 0 iters).used
        (rounds + 1) := by
  rw [ddminBudgetLoop]
  simp only [hnotstop, ↓reduceDIte, hfound]

private theorem ddminBudgetLoop_step_stop {α : Type} (maxIters : Nat) (fails : List α → Bool)
    (cur : List α) (gran iters rounds : Nat)
    (hstop : cur.length < 2 ∨ iters ≥ maxIters) :
    ddminBudgetLoop maxIters fails cur gran iters rounds =
      { cur := cur, iters := iters, rounds := rounds } := by
  rw [ddminBudgetLoop]
  simp only [hstop, ↓reduceDIte]

private theorem ddminBudgetLoop_step_done {α : Type} (maxIters : Nat) (fails : List α → Bool)
    (cur : List α) (gran iters rounds : Nat)
    (hnotstop : ¬(cur.length < 2 ∨ iters ≥ maxIters))
    (hnf : (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters)
      fails (min gran cur.length) 0 iters).found = false)
    (hdone : min gran cur.length ≥ cur.length) :
    ddminBudgetLoop maxIters fails cur gran iters rounds =
      { cur := cur
        iters := (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters)
          fails (min gran cur.length) 0 iters).used
        rounds := rounds + 1 } := by
  rw [ddminBudgetLoop]
  simp only [hnotstop, ↓reduceDIte, hnf, Bool.false_eq_true, hdone]

private theorem ddminBudgetLoop_step_refine {α : Type} (maxIters : Nat) (fails : List α → Bool)
    (cur : List α) (gran iters rounds : Nat)
    (hnotstop : ¬(cur.length < 2 ∨ iters ≥ maxIters))
    (hnf : (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters)
      fails (min gran cur.length) 0 iters).found = false)
    (hnotdone : ¬(min gran cur.length ≥ cur.length))
    (hge2 : ¬(gran < 2)) :
    ddminBudgetLoop maxIters fails cur gran iters rounds =
      ddminBudgetLoop maxIters fails cur
        (min (min gran cur.length * 2) cur.length)
        (ddminScan cur (ceilDiv cur.length (min gran cur.length)) (some maxIters)
          fails (min gran cur.length) 0 iters).used
        (rounds + 1) := by
  rw [ddminBudgetLoop]
  simp only [hnotstop, ↓reduceDIte, hnf, Bool.false_eq_true, hnotdone, hge2]

/-- Executable kernel-checked sanity check: `ddminShrink` shrinks the 6-event trace down to
    the exact 2-event minimal witness `[.smtAssert 1 0, .faultInject 7]` with `isOneMinimal = true`. -/
theorem sample_concolic_shrink_exact :
    (ddminShrink sampleConcolicTrace 64 sampleBugPredicate).minimal =
      [.smtAssert 1 0, .faultInject 7] ∧
    (ddminShrink sampleConcolicTrace 64 sampleBugPredicate).isOneMinimal = true ∧
    sampleBugPredicate (ddminShrink sampleConcolicTrace 64 sampleBugPredicate).minimal = true := by
  have hloop :
      ddminBudgetLoop 64 sampleBugPredicate sampleConcolicTrace 2 0 0 =
        { cur := [.smtAssert 1 0, .faultInject 7], iters := 12, rounds := 6 } := by
    -- Round 0 (len 6, gran 2): neither half triggers bug -> refine gran = 4 (iters = 2, rounds = 1)
    rw [ddminBudgetLoop_step_refine 64 sampleBugPredicate sampleConcolicTrace 2 0 0
          (by decide) (by decide) (by decide) (by decide)]
    change ddminBudgetLoop 64 sampleBugPredicate sampleConcolicTrace 4 2 1 = _
    -- Round 1 (len 6, gran 4): omitting [2..4) succeeds -> len 4, gran = 3 (iters = 4, rounds = 2)
    rw [ddminBudgetLoop_step_found 64 sampleBugPredicate sampleConcolicTrace 4 2 1
          (by decide) (by decide)]
    change ddminBudgetLoop 64 sampleBugPredicate
      [.branch 10 true, .smtAssert 1 0, .faultInject 7, .branch 40 false] 3 4 2 = _
    -- Round 2 (len 4, gran 3): chunk 2 misses -> refine gran = 4 (iters = 6, rounds = 3)
    rw [ddminBudgetLoop_step_refine 64 sampleBugPredicate _ 3 4 2
          (by decide) (by decide) (by decide) (by decide)]
    change ddminBudgetLoop 64 sampleBugPredicate
      [.branch 10 true, .smtAssert 1 0, .faultInject 7, .branch 40 false] 4 6 3 = _
    -- Round 3 (len 4, gran 4): omitting [0..1) succeeds -> len 3, gran = 3 (iters = 7, rounds = 4)
    rw [ddminBudgetLoop_step_found 64 sampleBugPredicate _ 4 6 3 (by decide) (by decide)]
    change ddminBudgetLoop 64 sampleBugPredicate
      [.smtAssert 1 0, .faultInject 7, .branch 40 false] 3 7 4 = _
    -- Round 4 (len 3, gran 3): omitting [2..3) succeeds -> len 2, gran = 2 (iters = 10, rounds = 5)
    rw [ddminBudgetLoop_step_found 64 sampleBugPredicate _ 3 7 4 (by decide) (by decide)]
    change ddminBudgetLoop 64 sampleBugPredicate
      [.smtAssert 1 0, .faultInject 7] 2 10 5 = _
    -- Round 5 (len 2, gran 2): both single-element deletions clear bug -> done (iters = 12, rounds = 6)
    exact ddminBudgetLoop_step_done 64 sampleBugPredicate _ 2 10 5
      (by decide) (by decide) (by decide)
  unfold ddminShrink
  dsimp only
  rw [hloop]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Part 6: Master Combined Soundness Theorem -/

/-- **Master Combined Soundness Theorem (`fuzz_smt_concolic_shrink_master_sound`)**:
    For any element type `α`, any initial failing counterexample `schedule : List α`
    (`fails schedule = true`), and any iteration budget `maxIters : Nat`:
    1. **Strict Size Decrease on Every Accepted Step**: every accepted `ddminScan` complement
       strictly decreases counterexample length (`nextCur.length < cur.length`), preserves
       `fails`, and is a `List.Sublist` of `cur`; likewise every accepted `halveStep`.
    2. **Bounded Termination (Unbounded `ddmin`)**: terminates unconditionally in
       `≤ L² + L + 1` rounds and `≤ L * (L² + L + 1)` oracle calls, preserving `fails`,
       `List.Sublist`, and guaranteeing `1`-minimality whenever `minimal.length ≥ 2`.
    3. **Bounded Termination & Verifier Soundness (Budgeted `ddminShrink`)**: terminates
       within `iterations ≤ maxIters` and `rounds ≤ L² + L + 1`, preserves `fails` and
       `List.Sublist`, and certifies `1`-minimality whenever `isOneMinimal = true`.
    4. **Composed Two-Phase Pipeline (`concolicFullShrink`)**: preserves `fails`, `List.Sublist`,
       strict budget bound, polynomial round bound `≤ L² + 2L + 1`, and `1`-minimality.
    5. **Extensional Determinism**: identical outputs for any extensionally equal predicate `fails'`. -/
theorem fuzz_smt_concolic_shrink_master_sound {α : Type}
    (schedule : List α) (maxIters : Nat) (fails : List α → Bool)
    (hf : fails schedule = true) :
    -- (1) Strict size decrease on every accepted complement scan step & halving step
    (∀ (cur : List α) (chunk : Nat) (budgetOpt : Option Nat) (rem idx used : Nat),
      (ddminScan cur chunk budgetOpt fails rem idx used).found = true →
      (ddminScan cur chunk budgetOpt fails rem idx used).nextCur.length < cur.length ∧
      fails (ddminScan cur chunk budgetOpt fails rem idx used).nextCur = true ∧
      List.Sublist (ddminScan cur chunk budgetOpt fails rem idx used).nextCur cur) ∧
    (∀ (cur next : List α), halveStep cur fails = some next →
      next.length < cur.length ∧ fails next = true ∧ List.Sublist next cur) ∧
    -- (2) Unbounded `ddmin`: preservation, sublist, polynomial termination, automatic 1-minimality
    (let u := ddminUnbounded schedule fails;
      fails u.minimal = true ∧
      List.Sublist u.minimal schedule ∧
      u.minimal.length ≤ schedule.length ∧
      u.rounds ≤ schedule.length * schedule.length + schedule.length + 1 ∧
      u.evals ≤ schedule.length * (schedule.length * schedule.length + schedule.length + 1) ∧
      (u.minimal.length ≥ 2 →
        ∀ j, j < u.minimal.length → fails (omitSlice u.minimal j (j + 1)) = false)) ∧
    -- (3) Budgeted `ddminShrink`: preservation, sublist, strict budget & round bounds, verifier soundness
    (let b := ddminShrink schedule maxIters fails;
      fails b.minimal = true ∧
      List.Sublist b.minimal schedule ∧
      b.minimal.length ≤ schedule.length ∧
      b.iterations ≤ maxIters ∧
      b.rounds ≤ schedule.length * schedule.length + schedule.length + 1 ∧
      (b.isOneMinimal = true →
        ∀ j, j < b.minimal.length → fails (omitSlice b.minimal j (j + 1)) = false)) ∧
    -- (4) Composed Phase-1 + Phase-2 `concolicFullShrink`
    (let c := concolicFullShrink schedule maxIters fails;
      fails c.minimal = true ∧
      List.Sublist c.minimal schedule ∧
      c.minimal.length ≤ schedule.length ∧
      c.iterations ≤ maxIters ∧
      c.rounds ≤ schedule.length * schedule.length + 2 * schedule.length + 1 ∧
      (c.isOneMinimal = true →
        ∀ j, j < c.minimal.length → fails (omitSlice c.minimal j (j + 1)) = false)) ∧
    -- (5) Extensional determinism
    (∀ fails' : List α → Bool, (∀ xs, fails xs = fails' xs) →
      ddminUnbounded schedule fails = ddminUnbounded schedule fails' ∧
      ddminShrink schedule maxIters fails = ddminShrink schedule maxIters fails') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cur chunk budgetOpt rem idx used hfound
    exact (ddminScan_invariants cur chunk budgetOpt fails rem idx used).1 hfound
  · intro cur next hstep
    exact halveStep_strict_decrease cur next fails hstep
  · have hpres := ddminUnbounded_preserves_fails schedule fails hf
    have ⟨hsub, hlen⟩ := ddminUnbounded_sublist_and_len schedule fails
    have ⟨hrnd, hev⟩ := ddminUnbounded_bounded_termination schedule fails
    exact ⟨hpres, hsub, hlen, hrnd, hev, ddminUnbounded_one_minimal schedule fails⟩
  · have hpres := ddminShrink_preserves_fails schedule maxIters fails hf
    have ⟨hsub, hlen⟩ := ddminShrink_sublist_and_len schedule maxIters fails
    have ⟨hit, hrnd⟩ := ddminShrink_bounds schedule maxIters fails
    exact ⟨hpres, hsub, hlen, hit, hrnd, ddminShrink_verifier_sound schedule maxIters fails⟩
  · exact concolicFullShrink_sound schedule maxIters fails hf
  · intro fails' heq
    exact ⟨ddminUnbounded_deterministic schedule fails fails' heq,
           ddminShrink_deterministic schedule maxIters fails fails' heq⟩

/-! ## Part 7: Constructive Negative-Control Counterexample Theorems -/

/-- **CE1 (Initial Failing Precondition Is Strictly Necessary)**:
    If `fails schedule = false` initially, `ddminShrink` does NOT manufacture a failing witness;
    `fails outcome.minimal ≠ true`. -/
theorem neg_ctrl_nonfailing_input_not_preserved :
    let schedule : List Nat := [1, 2, 3, 4]
    let fails : List Nat → Bool := fun _ => false
    fails schedule = false ∧
    ¬ (fails (ddminShrink schedule 32 fails).minimal = true) := by
  refine ⟨rfl, ?_⟩
  decide

/-- **CE2 (Non-Empty Slice Guard `start < endIdx` Is Strictly Necessary for Strict Decrease)**:
    When `idx * chunk ≥ cur.length` (e.g., `cur = [1, 2, 3]`, `start = 4`, `endIdx = 3`),
    omitting the `start < endIdx` guard produces `omitSlice cur start endIdx = cur`,
    which does NOT strictly decrease size (`¬ ((omitSlice cur start endIdx).length < cur.length)`). -/
theorem neg_ctrl_missing_nonempty_guard_stalls :
    let cur : List Nat := [1, 2, 3]
    let start := 4
    let endIdx := min (start + 2) cur.length
    omitSlice cur start endIdx = cur ∧
    ¬ ((omitSlice cur start endIdx).length < cur.length) := by
  refine ⟨?_, ?_⟩
  · exact omitSlice_oob_eq [1, 2, 3] 4 (min 6 3) (by decide) (by decide)
  · decide

/-- **CE3 (Exhausted Budget Preserves `fails` But Breaks 1-Minimality)**:
    With `maxIters = 1` on a 4-element redundant failing trace, `ddminShrink` still preserves
    `fails minimal = true` and `iterations ≤ 1`, yet `isOneMinimal = false` and there exists
    a redundant element whose removal still triggers the failure. -/
theorem neg_ctrl_insufficient_budget_breaks_one_minimality :
    let schedule : List Nat := [0, 1, 2, 3]
    let fails : List Nat → Bool := fun xs => xs.contains 3
    let out := ddminShrink schedule 1 fails
    fails out.minimal = true ∧
    out.iterations ≤ 1 ∧
    out.isOneMinimal = false ∧
    ¬ (∀ j, j < out.minimal.length → fails (omitSlice out.minimal j (j + 1)) = false) := by
  have hloop : ddminBudgetLoop 1 (fun xs => xs.contains 3) ([0, 1, 2, 3] : List Nat) 2 0 0 =
      { cur := [2, 3], iters := 1, rounds := 1 } := by
    rw [ddminBudgetLoop_step_found 1 (fun xs => xs.contains 3) [0, 1, 2, 3] 2 0 0
          (by decide) (by decide)]
    change ddminBudgetLoop 1 (fun xs => xs.contains 3) [2, 3] 2 1 1 = _
    exact ddminBudgetLoop_step_stop 1 (fun xs => xs.contains 3) [2, 3] 2 1 1 (by decide)
  have hout : ddminShrink ([0, 1, 2, 3] : List Nat) 1 (fun xs => xs.contains 3) =
      { originalLen := 4
        minimal := [2, 3]
        iterations := 1
        rounds := 1
        isOneMinimal := false } := by
    unfold ddminShrink
    dsimp only
    rw [hloop]
    rfl
  dsimp only
  rw [hout]
  refine ⟨rfl, by decide, rfl, ?_⟩
  intro hall
  have h0 := hall 0 (by decide)
  revert h0
  decide

/-- **CE4 (Flaky / Non-Deterministic Oracle Breaks Preservation on True Predicate)**:
    If a flaky oracle returns `true` on an empty/reduced list on its first call even though the
    true deterministic predicate `trueFails` is `false` on that candidate, a single unchecked
    flaky acceptance breaks failing-predicate preservation (`trueFails accepted ≠ true`). -/
theorem neg_ctrl_flaky_oracle_breaks_preservation :
    let trueFails : List Nat → Bool := fun xs => xs.contains 9
    let flakyOracle : Nat → List Nat → Bool := fun callIdx xs =>
      if callIdx == 0 then true else trueFails xs
    let schedule : List Nat := [9, 1]
    let accepted := omitSlice schedule 0 1
    trueFails schedule = true ∧
    flakyOracle 0 accepted = true ∧
    ¬ (trueFails accepted = true) := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- **CE5 (`1`-Minimal Witness Is Not Necessarily a Global Minimum)**:
    Under `fails xs := xs.contains 9 || (xs.contains 1 && xs.contains 2)`,
    the witness `[1, 2]` (length `2`) is provably `1`-minimal (removing either element clears
    the failure), yet a strictly smaller failing witness `[9]` (length `1`) exists —
    showing the exact mathematical boundary of `ddmin`'s `1`-minimality guarantee. -/
theorem neg_ctrl_one_minimal_not_global_minimum :
    let fails : List Nat → Bool := fun xs =>
      xs.contains 9 || (xs.contains 1 && xs.contains 2)
    let w : List Nat := [1, 2]
    let g : List Nat := [9]
    fails w = true ∧
    (∀ j, j < w.length → fails (omitSlice w j (j + 1)) = false) ∧
    fails g = true ∧
    g.length < w.length ∧
    ¬ (∀ xs : List Nat, fails xs = true → w.length ≤ xs.length) := by
  refine ⟨rfl, ?_, rfl, by decide, ?_⟩
  · intro j hj
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
        simp only [List.length_cons, List.length_nil] at hj
        omega
  · intro hglob
    have hle := hglob [9] rfl
    revert hle
    decide

end ZedVerify.FuzzSmtConcolicShrinkSound

#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.fuzz_smt_concolic_shrink_master_sound
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.ddminScan_strict_decrease
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.ddminUnbounded_bounded_termination
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.ddminUnbounded_preserves_fails
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.ddminUnbounded_one_minimal
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.ddminShrink_preserves_fails
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.ddminShrink_bounds
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.ddminShrink_verifier_sound
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.concolicFullShrink_sound
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.sample_concolic_shrink_exact
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.neg_ctrl_nonfailing_input_not_preserved
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.neg_ctrl_missing_nonempty_guard_stalls
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.neg_ctrl_insufficient_budget_breaks_one_minimality
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.neg_ctrl_flaky_oracle_breaks_preservation
#print axioms ZedVerify.FuzzSmtConcolicShrinkSound.neg_ctrl_one_minimal_not_global_minimum
