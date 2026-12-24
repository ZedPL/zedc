/-
  4x Counted Inner-Loop Unrolling & Strict IEEE-754 Order Preservation
  Zero-trust Lean 4.36.0 standalone soundness proof module for ZedPL/zedc.

  Repository: ZedPL/zedc
  Module: verify/lean/LoopUnrollStrictFloatSound.lean

  Complete zero-`sorry`, zero-`admit`, zero-custom-axiom formalization covering:

    Part 1 — Core Counted-Loop Semantics (`iterLoop`) & 4x Unrolling (`unrolledLoop4`)
      * `iterLoop_of_ge`, `iterLoop_step`, `iterLoop_step4`
      * `unrollMain4_of_ge`, `unrollMain4_step`
      * `unrollMain4_spec`
      * `unrolledLoop4_eq_iterLoop` (main equivalence for ALL `i, stop : Nat`)

    Part 2 — Exact Index Conservation, Trip Counts, Epilogue Bounds & All Remainder Classes
      * `unrollMain4_index_exact`
      * `unrollMain4_epilogue_bound`
      * `unrollMain4_total_steps_exact`
      * `unrolledLoop4_empty` (`n = 0`), `unrolledLoop4_len1` (`n = 1`),
        `unrolledLoop4_len2` (`n = 2`), `unrolledLoop4_len3` (`n = 3`),
        `unrolledLoop4_len4` (`n = 4`), `unrolledLoop4_4k_plus_r` (`n = 4k + r`)
      * `unrolledLoop4_branched_epilogue_eq`
      * `unrollMain4_four_lanes_in_bounds`

    Part 3 — Strict IEEE-754 Non-Associative `f64` Accumulators, Flat Arrays & Order Trace
      * `unrolledLoop4_strict_f64_dot_exact`
      * `unrolledLoop4_flat_array_recurrence_exact`
      * `unrolledLoop4_preserves_exact_order_trace`

    Part 4 — Fail-Closed Negative Controls & Executable Witnesses
      * `neg_reassoc_4way_accumulator_drifts` (Negative Control 1: IEEE-754 absorption drift)
      * `neg_missing_epilogue_drops_tail` (Negative Control 2: omitted scalar epilogue)
      * `neg_off_by_one_main_guard_oob` (Negative Control 3: `i + 3 ≤ stop` OOB overrun)
      * `neg_swapped_lane_order_breaks_recurrence` (Negative Control 4: lane permutation)
      * Executable `decide` & `#eval` witnesses covering `n = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9`

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/LoopUnrollStrictFloatSound.lean
-/

namespace ZedVerify.LoopUnrollStrictFloatSound

universe u

/-! ============================================================================
    Part 1: Core Counted-Loop Semantics (`iterLoop`) & 4x Unrolling (`unrolledLoop4`)
    ============================================================================ -/

/-- Structurally recursive driver for `iterLoop`: executes `n` sequential steps
    starting at index `i` (`f(i), f(i+1), ..., f(i+n-1)`).
    Structural recursion guarantees both exact termination and full kernel
    reducibility under `decide`. -/
def iterLoopGo {σ : Type u} (f : Nat → σ → σ) : Nat → Nat → σ → σ
  | 0,     _, s => s
  | n + 1, i, s => iterLoopGo f n (i + 1) (f i s)

/-- Exact sequential counted-loop execution:
    `while i < stop { s := f i s; i := i + 1 }`.
    Defined over an arbitrary state type `σ` with NO algebraic assumptions
    (no associativity, commutativity, or distributivity), covering strict
    IEEE-754 `f64` accumulators, flat-array mutations, and observable traces. -/
def iterLoop {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) : σ :=
  iterLoopGo f (stop - i) i init

/-- Single 4x-unrolled body executing `f(i), f(i+1), f(i+2), f(i+3)` in exact
    sequential order, with zero reassociation or lane reordering. -/
def step4 {σ : Type u} (f : Nat → σ → σ) (s : σ) (i : Nat) : σ :=
  f (i + 3) (f (i + 2) (f (i + 1) (f i s)))

/-- Structurally recursive driver for the 4x-unrolled main loop:
    runs `while i + 3 < stop { s := step4 f s i; i := i + 4 }` with fuel `fuel`.
    Whenever `stop - i ≤ fuel`, fuel never exhausts before the loop guard fails. -/
def unrollMain4Go {σ : Type u} (f : Nat → σ → σ) (stop : Nat) : Nat → Nat → σ → σ × Nat
  | 0,        i, s => (s, i)
  | fuel + 1, i, s =>
      if i + 3 < stop then
        unrollMain4Go f stop fuel (i + 4) (step4 f s i)
      else
        (s, i)

/-- 4x-unrolled main loop:
    `while i + 3 < stop { s := step4 f s i; i := i + 4 }`.
    Returns the post-main-loop `(state, index)` pair for the scalar epilogue. -/
def unrollMain4 {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) : σ × Nat :=
  unrollMain4Go f stop (stop - i) i init

/-- Complete 4x-unrolled counted loop: 4x main loop (`while i + 3 < stop`)
    followed by scalar epilogue (`while i < stop`). -/
def unrolledLoop4 {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) : σ :=
  let res := unrollMain4 f init i stop
  iterLoop f res.1 res.2 stop

/-- Theorem 1: When `stop ≤ i`, `iterLoop` executes 0 iterations and returns `init`. -/
theorem iterLoop_of_ge {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat)
    (h : stop ≤ i) :
    iterLoop f init i stop = init := by
  unfold iterLoop
  have hSub : stop - i = 0 := Nat.sub_eq_zero_of_le h
  rw [hSub]
  rfl

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.iterLoop_of_ge' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.iterLoop_of_ge

/-- Theorem 2: One-step unfolding of `iterLoop` when `i < stop`. -/
theorem iterLoop_step {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat)
    (h : i < stop) :
    iterLoop f init i stop = iterLoop f (f i init) (i + 1) stop := by
  unfold iterLoop
  have hSub : stop - i = (stop - (i + 1)) + 1 := by omega
  rw [hSub]
  rfl

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.iterLoop_step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.iterLoop_step

/-- Theorem 3: Four-step sequential unfolding of `iterLoop` when `i + 3 < stop`. -/
theorem iterLoop_step4 {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat)
    (h : i + 3 < stop) :
    iterLoop f init i stop = iterLoop f (step4 f init i) (i + 4) stop := by
  rw [iterLoop_step f init i stop (by omega)]
  rw [iterLoop_step f (f i init) (i + 1) stop (by omega)]
  rw [iterLoop_step f (f (i + 1) (f i init)) (i + 2) stop (by omega)]
  rw [iterLoop_step f (f (i + 2) (f (i + 1) (f i init))) (i + 3) stop (by omega)]
  rfl

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.iterLoop_step4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.iterLoop_step4

private theorem unrollMain4Go_fuel_irrel {σ : Type u} (f : Nat → σ → σ) (stop : Nat) :
    ∀ (fuel1 fuel2 i : Nat) (s : σ),
      stop - i ≤ fuel1 → stop - i ≤ fuel2 →
      unrollMain4Go f stop fuel1 i s = unrollMain4Go f stop fuel2 i s
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, i, s, h1, _ => by
      have hNot : ¬ (i + 3 < stop) := by omega
      simp [unrollMain4Go, hNot]
  | _ + 1, 0, i, s, _, h2 => by
      have hNot : ¬ (i + 3 < stop) := by omega
      simp [unrollMain4Go, hNot]
  | fuel1 + 1, fuel2 + 1, i, s, h1, h2 => by
      unfold unrollMain4Go
      by_cases hLt : i + 3 < stop
      · simp only [hLt, ↓reduceIte]
        exact unrollMain4Go_fuel_irrel f stop fuel1 fuel2 (i + 4) (step4 f s i)
          (by omega) (by omega)
      · simp only [hLt, ↓reduceIte]

/-- Theorem 4a: When `¬ (i + 3 < stop)`, `unrollMain4` exits immediately with `(init, i)`. -/
theorem unrollMain4_of_ge {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat)
    (h : ¬ (i + 3 < stop)) :
    unrollMain4 f init i stop = (init, i) := by
  unfold unrollMain4
  cases hSub : stop - i with
  | zero => rfl
  | succ k => simp [unrollMain4Go, h]

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_of_ge' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_of_ge

/-- Theorem 4b: When `i + 3 < stop`, `unrollMain4` executes one `step4` and advances `i` by `4`. -/
theorem unrollMain4_step {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat)
    (h : i + 3 < stop) :
    unrollMain4 f init i stop = unrollMain4 f (step4 f init i) (i + 4) stop := by
  unfold unrollMain4
  have hSub : stop - i = (stop - (i + 1)) + 1 := by omega
  rw [hSub]
  conv => lhs; unfold unrollMain4Go
  simp only [h, ↓reduceIte]
  exact unrollMain4Go_fuel_irrel f stop (stop - (i + 1)) (stop - (i + 4))
    (i + 4) (step4 f init i) (by omega) (by omega)

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_step

private theorem unrollMain4Go_spec {σ : Type u} (f : Nat → σ → σ) (stop : Nat) :
    ∀ (fuel i : Nat) (s : σ),
      stop - i ≤ fuel →
      let res := unrollMain4Go f stop fuel i s
      iterLoop f res.1 res.2 stop = iterLoop f s i stop
  | 0, i, s, hFuel => by
      rfl
  | fuel + 1, i, s, hFuel => by
      dsimp only
      unfold unrollMain4Go
      by_cases hLt : i + 3 < stop
      · simp only [hLt, ↓reduceIte]
        have ih := unrollMain4Go_spec f stop fuel (i + 4) (step4 f s i) (by omega)
        dsimp only at ih
        rw [ih]
        exact (iterLoop_step4 f s i stop hLt).symm
      · simp only [hLt, ↓reduceIte]

/-- Theorem 4c: Main-loop invariant connecting `unrollMain4` followed by `iterLoop`
    to the unoptimized `iterLoop` for all `i, stop : Nat`. -/
theorem unrollMain4_spec {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) :
    let res := unrollMain4 f init i stop
    iterLoop f res.1 res.2 stop = iterLoop f init i stop :=
  unrollMain4Go_spec f stop (stop - i) i init (Nat.le_refl _)

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_spec

/-- Theorem 5 (Main Soundness Theorem): For ALL arbitrary state types `σ`,
    arbitrary transition functions `f : Nat → σ → σ`, initial states `init : σ`,
    and loop bounds `i, stop : Nat`, 4x unrolling with scalar epilogue is
    bit-for-bit identical to the original counted loop `iterLoop`. -/
theorem unrolledLoop4_eq_iterLoop {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) :
    unrolledLoop4 f init i stop = iterLoop f init i stop :=
  unrollMain4_spec f init i stop

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_eq_iterLoop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_eq_iterLoop

/-! ============================================================================
    Part 2: Exact Index Conservation, Trip Counts, Epilogue Bounds & All Cases
    ============================================================================ -/

private theorem unrollMain4Go_index_exact {σ : Type u} (f : Nat → σ → σ) (stop : Nat) :
    ∀ (fuel i : Nat) (s : σ),
      stop - i ≤ fuel →
      (unrollMain4Go f stop fuel i s).2 = i + 4 * ((stop - i) / 4)
  | 0, i, s, hFuel => by
      simp [unrollMain4Go]
      omega
  | fuel + 1, i, s, hFuel => by
      unfold unrollMain4Go
      by_cases hLt : i + 3 < stop
      · simp only [hLt, ↓reduceIte]
        have ih := unrollMain4Go_index_exact f stop fuel (i + 4) (step4 f s i) (by omega)
        rw [ih]
        omega
      · simp only [hLt, ↓reduceIte]
        omega

/-- Theorem 6: `unrollMain4` advances the loop index by exactly `4 * ((stop - i) / 4)`. -/
theorem unrollMain4_index_exact {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) :
    (unrollMain4 f init i stop).2 = i + 4 * ((stop - i) / 4) :=
  unrollMain4Go_index_exact f stop (stop - i) i init (Nat.le_refl _)

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_index_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_index_exact

/-- Theorem 7: After `unrollMain4` exits, the remaining epilogue trip count is
    exact `(stop - i) % 4` and strictly less than `4`. -/
theorem unrollMain4_epilogue_bound {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) :
    stop - (unrollMain4 f init i stop).2 = (stop - i) % 4 ∧
    stop - (unrollMain4 f init i stop).2 < 4 := by
  rw [unrollMain4_index_exact]
  omega

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_epilogue_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_epilogue_bound

/-- Theorem 8: Total iterations executed across the 4x main loop and scalar
    epilogue equal `stop - i` exactly (zero dropped or extra iterations). -/
theorem unrollMain4_total_steps_exact {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) :
    4 * ((stop - i) / 4) + (stop - (unrollMain4 f init i stop).2) = stop - i := by
  rw [unrollMain4_index_exact]
  omega

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_total_steps_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_total_steps_exact

/-- Theorem 9a (`n = 0`): Empty or inverted range (`stop ≤ i`) executes 0 steps. -/
theorem unrolledLoop4_empty {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat)
    (h : stop ≤ i) :
    unrolledLoop4 f init i stop = init := by
  rw [unrolledLoop4_eq_iterLoop, iterLoop_of_ge f init i stop h]

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_empty' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_empty

/-- Theorem 9b (`n = 1`): Single-iteration range executes `f i init`. -/
theorem unrolledLoop4_len1 {σ : Type u} (f : Nat → σ → σ) (init : σ) (i : Nat) :
    unrolledLoop4 f init i (i + 1) = f i init := by
  rw [unrolledLoop4_eq_iterLoop]
  rw [iterLoop_step f init i (i + 1) (by omega)]
  rw [iterLoop_of_ge f (f i init) (i + 1) (i + 1) (by omega)]

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_len1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_len1

/-- Theorem 9c (`n = 2`): Two-iteration range executes `f (i + 1) (f i init)`. -/
theorem unrolledLoop4_len2 {σ : Type u} (f : Nat → σ → σ) (init : σ) (i : Nat) :
    unrolledLoop4 f init i (i + 2) = f (i + 1) (f i init) := by
  rw [unrolledLoop4_eq_iterLoop]
  rw [iterLoop_step f init i (i + 2) (by omega)]
  rw [iterLoop_step f (f i init) (i + 1) (i + 2) (by omega)]
  rw [iterLoop_of_ge f (f (i + 1) (f i init)) (i + 2) (i + 2) (by omega)]

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_len2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_len2

/-- Theorem 9d (`n = 3`): Three-iteration range executes `f (i + 2) (f (i + 1) (f i init))`. -/
theorem unrolledLoop4_len3 {σ : Type u} (f : Nat → σ → σ) (init : σ) (i : Nat) :
    unrolledLoop4 f init i (i + 3) = f (i + 2) (f (i + 1) (f i init)) := by
  rw [unrolledLoop4_eq_iterLoop]
  rw [iterLoop_step f init i (i + 3) (by omega)]
  rw [iterLoop_step f (f i init) (i + 1) (i + 3) (by omega)]
  rw [iterLoop_step f (f (i + 1) (f i init)) (i + 2) (i + 3) (by omega)]
  rw [iterLoop_of_ge f (f (i + 2) (f (i + 1) (f i init))) (i + 3) (i + 3) (by omega)]

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_len3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_len3

/-- Theorem 9e (`n = 4`): Exact single 4x block executes `step4 f init i` with 0 epilogue steps. -/
theorem unrolledLoop4_len4 {σ : Type u} (f : Nat → σ → σ) (init : σ) (i : Nat) :
    unrolledLoop4 f init i (i + 4) = step4 f init i := by
  rw [unrolledLoop4_eq_iterLoop]
  rw [iterLoop_step4 f init i (i + 4) (by omega)]
  rw [iterLoop_of_ge f (step4 f init i) (i + 4) (i + 4) (by omega)]

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_len4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_len4

/-- Theorem 9f (`n = 4k + r`): General `4k + r` (`r < 4`) decomposition splits
    `unrolledLoop4` cleanly at `i + 4 * k` into `k` main chunks followed by `r` scalar steps. -/
theorem unrolledLoop4_4k_plus_r {σ : Type u} (f : Nat → σ → σ) (init : σ) (i k r : Nat)
    (hr : r < 4) :
    let res := unrollMain4 f init i (i + (4 * k + r))
    res.2 = i + 4 * k ∧
    iterLoop f res.1 (i + 4 * k) (i + (4 * k + r)) = iterLoop f init i (i + (4 * k + r)) := by
  have hIdx : (unrollMain4 f init i (i + (4 * k + r))).2 = i + 4 * k := by
    rw [unrollMain4_index_exact]
    omega
  refine ⟨hIdx, ?_⟩
  have hSpec := unrollMain4_spec f init i (i + (4 * k + r))
  dsimp only at hSpec
  rw [hIdx] at hSpec
  exact hSpec

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_4k_plus_r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_4k_plus_r

/-- Straight-line branched epilogue (as emitted by codegen when unrolling the
    remainder `0..3` without a tail loop). -/
def epilogueBranched {σ : Type u} (f : Nat → σ → σ) (s : σ) (i stop : Nat) : σ :=
  match stop - i with
  | 0 => s
  | 1 => f i s
  | 2 => f (i + 1) (f i s)
  | _ => f (i + 2) (f (i + 1) (f i s))

/-- 4x unrolled loop using straight-line branched epilogue. -/
def unrolledLoop4Branched {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) : σ :=
  let res := unrollMain4 f init i stop
  epilogueBranched f res.1 res.2 stop

private theorem epilogueBranched_eq_iterLoop {σ : Type u} (f : Nat → σ → σ)
    (s : σ) (j stop : Nat) (hBound : stop - j < 4) :
    epilogueBranched f s j stop = iterLoop f s j stop := by
  unfold epilogueBranched
  cases hRem : stop - j with
  | zero =>
      rw [iterLoop_of_ge f s j stop (by omega)]
      rfl
  | succ r1 =>
      cases r1 with
      | zero =>
          have hEq : stop = j + 1 := by omega
          subst hEq
          rw [iterLoop_step f s j (j + 1) (by omega)]
          rw [iterLoop_of_ge f (f j s) (j + 1) (j + 1) (by omega)]
          rfl
      | succ r2 =>
          cases r2 with
          | zero =>
              have hEq : stop = j + 2 := by omega
              subst hEq
              rw [iterLoop_step f s j (j + 2) (by omega)]
              rw [iterLoop_step f (f j s) (j + 1) (j + 2) (by omega)]
              rw [iterLoop_of_ge f (f (j + 1) (f j s)) (j + 2) (j + 2) (by omega)]
              rfl
          | succ r3 =>
              cases r3 with
              | zero =>
                  have hEq : stop = j + 3 := by omega
                  subst hEq
                  rw [iterLoop_step f s j (j + 3) (by omega)]
                  rw [iterLoop_step f (f j s) (j + 1) (j + 3) (by omega)]
                  rw [iterLoop_step f (f (j + 1) (f j s)) (j + 2) (j + 3) (by omega)]
                  rw [iterLoop_of_ge f (f (j + 2) (f (j + 1) (f j s))) (j + 3) (j + 3) (by omega)]
                  rfl
              | succ _ =>
                  omega

/-- Theorem 10: Straight-line branched epilogue `unrolledLoop4Branched` is also
    identically equal to `iterLoop` for all `i, stop : Nat`. -/
theorem unrolledLoop4_branched_epilogue_eq {σ : Type u} (f : Nat → σ → σ) (init : σ)
    (i stop : Nat) :
    unrolledLoop4Branched f init i stop = iterLoop f init i stop := by
  unfold unrolledLoop4Branched
  have hBound := (unrollMain4_epilogue_bound f init i stop).2
  have hSpec := unrollMain4_spec f init i stop
  dsimp only at hSpec ⊢
  rw [epilogueBranched_eq_iterLoop f _ _ stop hBound, hSpec]

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_branched_epilogue_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_branched_epilogue_eq

/-- Theorem 11 (Hoisted Bounds-Check Safety): Inside the 4x main-loop body
    (`i + 3 < stop`), whenever `stop ≤ len`, all four array indices
    `i, i + 1, i + 2, i + 3` are strictly within `[0, len)`. -/
theorem unrollMain4_four_lanes_in_bounds (i stop len : Nat)
    (hGuard : i + 3 < stop) (hBound : stop ≤ len) :
    i < len ∧ i + 1 < len ∧ i + 2 < len ∧ i + 3 < len := by
  omega

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_four_lanes_in_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrollMain4_four_lanes_in_bounds

/-! ============================================================================
    Part 3: Strict IEEE-754 Non-Associative `f64` Accumulators & Flat Arrays
    ============================================================================ -/

/-- Raw 64-bit IEEE-754 binary64 bit pattern. -/
abbrev F64Bits := UInt64

/-- Abstract strict IEEE-754 binary64 arithmetic operations on raw 64-bit words.
    Intentionally carries ZERO algebraic laws (non-associative, non-commutative
    with respect to NaN payloads/signed zeros, no FMA contraction). -/
structure StrictF64Ops where
  fadd : F64Bits → F64Bits → F64Bits
  fsub : F64Bits → F64Bits → F64Bits
  fmul : F64Bits → F64Bits → F64Bits

/-- Strict IEEE-754 dot-product / reduction inner-loop body:
    `acc := fadd acc (fmul xs[i] ys[i])` (two separate roundings, exact order). -/
def dotKernel (ops : StrictF64Ops) (xs ys : List F64Bits) (i : Nat) (acc : F64Bits) : F64Bits :=
  ops.fadd acc (ops.fmul (xs.getD i 0) (ys.getD i 0))

/-- Theorem 12: 4x unrolling preserves the exact 64-bit IEEE-754 bit pattern of
    any strict `f64` dot-product / reduction loop with zero reassociation drift. -/
theorem unrolledLoop4_strict_f64_dot_exact (ops : StrictF64Ops) (xs ys : List F64Bits)
    (init : F64Bits) (i stop : Nat) :
    unrolledLoop4 (dotKernel ops xs ys) init i stop =
    iterLoop (dotKernel ops xs ys) init i stop :=
  unrolledLoop4_eq_iterLoop (dotKernel ops xs ys) init i stop

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_strict_f64_dot_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_strict_f64_dot_exact

/-- Combined state modeling an in-place flat `f64` array, a strict `f64`
    accumulator, and an exact iteration-order trace. -/
structure FlatF64State where
  acc   : F64Bits
  buf   : List F64Bits
  trace : List Nat
deriving DecidableEq, Repr

/-- Loop-carried flat-array recurrence kernel:
    reads `buf[i - 1]` and `buf[i]`, writes `next := fadd prev (fmul c cur)`
    back into `buf[i]`, accumulates `acc := fadd acc next`, and appends `i`
    to `trace`. -/
def recurrenceKernel (ops : StrictF64Ops) (c : F64Bits) (i : Nat) (st : FlatF64State) :
    FlatF64State :=
  let prev := if i == 0 then st.acc else st.buf.getD (i - 1) 0
  let cur  := st.buf.getD i 0
  let next := ops.fadd prev (ops.fmul c cur)
  { acc   := ops.fadd st.acc next
    buf   := st.buf.set i next
    trace := st.trace ++ [i] }

/-- Theorem 13: 4x unrolling preserves exact `(acc, buf, trace)` equality on
    loop-carried flat-array `f64` recurrences for all `i, stop : Nat`. -/
theorem unrolledLoop4_flat_array_recurrence_exact (ops : StrictF64Ops) (c : F64Bits)
    (st : FlatF64State) (i stop : Nat) :
    unrolledLoop4 (recurrenceKernel ops c) st i stop =
    iterLoop (recurrenceKernel ops c) st i stop :=
  unrolledLoop4_eq_iterLoop (recurrenceKernel ops c) st i stop

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_flat_array_recurrence_exact' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_flat_array_recurrence_exact

/-- Pure index-trace recorder kernel. -/
def traceStep (i : Nat) (tr : List Nat) : List Nat := tr ++ [i]

/-- Theorem 14: `unrolledLoop4` visits every index in the exact same chronological
    order as `iterLoop` (zero permutations, skips, or duplicates). -/
theorem unrolledLoop4_preserves_exact_order_trace (i stop : Nat) :
    unrolledLoop4 traceStep [] i stop = iterLoop traceStep [] i stop :=
  unrolledLoop4_eq_iterLoop traceStep [] i stop

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_preserves_exact_order_trace' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.unrolledLoop4_preserves_exact_order_trace

/-! ============================================================================
    Part 4: Fail-Closed Negative Controls & Executable Witnesses
    ============================================================================ -/

/-- Concrete non-associative floating-point absorption model (ULP threshold = 16):
    models binary64 absorption `2^53 + 1.0 = 2^53` while `1.0 + 1.0 + 1.0 + 1.0 = 4.0`
    and `2^53 + 4.0 = 2^53 + 4.0` (exact finite ULP rounding). -/
def ulpAbsorbAdd (a b : Nat) : Nat :=
  if a ≥ 16 ∧ b < 2 then a
  else if b ≥ 16 ∧ a < 2 then b
  else a + b

/-- Buggy 4x-unrolled reduction that reassociates the 4 lanes into a tree
    `acc ⊕ ((x₀ ⊕ x₁) ⊕ (x₂ ⊕ x₃))` (classic `-ffast-math` / unsafe vector reduction). -/
def buggyReassocStep4 (xs : List Nat) (acc : Nat) (i : Nat) : Nat :=
  let p01 := ulpAbsorbAdd (xs.getD i 0) (xs.getD (i + 1) 0)
  let p23 := ulpAbsorbAdd (xs.getD (i + 2) 0) (xs.getD (i + 3) 0)
  ulpAbsorbAdd acc (ulpAbsorbAdd p01 p23)

/-- Theorem 15 (Negative Control 1): Reassociating 4 lanes causes strict IEEE-754
    absorption drift (`20 ≠ 16`), whereas `unrolledLoop4` matches `iterLoop` (`16 = 16`). -/
theorem neg_reassoc_4way_accumulator_drifts :
    let xs : List Nat := [1, 1, 1, 1]
    let strictStep := fun i acc => ulpAbsorbAdd acc (xs.getD i 0)
    unrolledLoop4 strictStep 16 0 4 = iterLoop strictStep 16 0 4 ∧
    unrolledLoop4 strictStep 16 0 4 = 16 ∧
    buggyReassocStep4 xs 16 0 = 20 ∧
    buggyReassocStep4 xs 16 0 ≠ iterLoop strictStep 16 0 4 := by
  decide

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.neg_reassoc_4way_accumulator_drifts' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.neg_reassoc_4way_accumulator_drifts

/-- Buggy 4x unrolling that omits the scalar epilogue (`unrollMain4` only). -/
def buggyNoEpilogue {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) : σ :=
  (unrollMain4 f init i stop).1

/-- Theorem 16 (Negative Control 2): Omitting the scalar epilogue drops tail
    iterations `[4, 5]` on `n = 6`, diverging from `iterLoop`. -/
theorem neg_missing_epilogue_drops_tail :
    buggyNoEpilogue traceStep [] 0 6 = [0, 1, 2, 3] ∧
    iterLoop traceStep [] 0 6 = [0, 1, 2, 3, 4, 5] ∧
    buggyNoEpilogue traceStep [] 0 6 ≠ iterLoop traceStep [] 0 6 := by
  decide

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.neg_missing_epilogue_drops_tail' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.neg_missing_epilogue_drops_tail

/-- Buggy 4x main-loop driver using `i + 3 ≤ stop` instead of `i + 3 < stop`. -/
def buggyOffByOneMainGo {σ : Type u} (f : Nat → σ → σ) (stop : Nat) : Nat → Nat → σ → σ × Nat
  | 0,        i, s => (s, i)
  | fuel + 1, i, s =>
      if i + 3 ≤ stop then
        buggyOffByOneMainGo f stop fuel (i + 4) (step4 f s i)
      else
        (s, i)

def buggyOffByOneMain {σ : Type u} (f : Nat → σ → σ) (init : σ) (i stop : Nat) : σ × Nat :=
  buggyOffByOneMainGo f stop (stop + 1 - i) i init

/-- Theorem 17 (Negative Control 3): Using `i + 3 ≤ stop` overruns `stop = 3`
    by executing out-of-bounds index `3`, diverging from `iterLoop`. -/
theorem neg_off_by_one_main_guard_oob :
    (buggyOffByOneMain traceStep [] 0 3).1 = [0, 1, 2, 3] ∧
    iterLoop traceStep [] 0 3 = [0, 1, 2] ∧
    (buggyOffByOneMain traceStep [] 0 3).1 ≠ iterLoop traceStep [] 0 3 := by
  decide

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.neg_off_by_one_main_guard_oob' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.neg_off_by_one_main_guard_oob

/-- Buggy 4x body that swaps lane `i` and lane `i + 1`. -/
def buggySwappedStep4 {σ : Type u} (f : Nat → σ → σ) (s : σ) (i : Nat) : σ :=
  f (i + 3) (f (i + 2) (f i (f (i + 1) s)))

/-- Theorem 18 (Negative Control 4): Swapping lanes `i` and `i + 1` inside the
    4x body breaks strict order preservation on `n = 4`. -/
theorem neg_swapped_lane_order_breaks_recurrence :
    buggySwappedStep4 traceStep [] 0 = [1, 0, 2, 3] ∧
    iterLoop traceStep [] 0 4 = [0, 1, 2, 3] ∧
    buggySwappedStep4 traceStep [] 0 ≠ iterLoop traceStep [] 0 4 := by
  decide

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.neg_swapped_lane_order_breaks_recurrence' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.neg_swapped_lane_order_breaks_recurrence

/-- Theorem 19 (Executable Kernel Witness): Exhaustive `decide` verification across
    `n = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9` (including non-zero start indices and
    non-associative `ulpAbsorbAdd` state) confirming `unrolledLoop4 = unrolledLoop4Branched = iterLoop`. -/
theorem witness_all_remainder_classes_exact :
    let xs : List Nat := [1, 1, 2, 1, 1, 3, 1, 1, 1, 5]
    let f : Nat → Nat → Nat := fun i acc => ulpAbsorbAdd acc (xs.getD i 0)
    (List.range 10).all (fun n =>
      unrolledLoop4 f 16 0 n == iterLoop f 16 0 n &&
      unrolledLoop4Branched f 16 0 n == iterLoop f 16 0 n &&
      unrolledLoop4 traceStep [] 3 (3 + n) == iterLoop traceStep [] 3 (3 + n)) = true := by
  decide

/--
info: 'ZedVerify.LoopUnrollStrictFloatSound.witness_all_remainder_classes_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopUnrollStrictFloatSound.witness_all_remainder_classes_exact

/- Executable `#eval` witness on real IEEE-754 `Float` (`2^53 + 1.0` absorption):
   confirms bit-identical `Float.toBits` between `unrolledLoop4` and `iterLoop`
   for `n = 0..9`, while naive 4-way reassociation drifts on `n = 4`. -/
/--
info: (true, true)
-/
#guard_msgs in
#eval
  let big : Float := 9007199254740992.0  -- 2^53 (ULP = 2.0 in IEEE-754 binary64)
  let step : Nat → Float → Float := fun _ acc => acc + 1.0
  let allExact := (List.range 10).all fun n =>
    (unrolledLoop4 step big 0 n).toBits == (iterLoop step big 0 n).toBits
  let reassocDrifts :=
    (big + ((1.0 + 1.0) + (1.0 + 1.0))).toBits != (iterLoop step big 0 4).toBits
  (allExact, reassocDrifts)

end ZedVerify.LoopUnrollStrictFloatSound
