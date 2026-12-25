/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  P0-1 Countdown Loop Induction-Variable Lower Bound Soundness (`CC[#ge]` vs `CC[#g]`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RefineIvDownBoundSound.lean

  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed` (`find_loop_guard`, `refine_iv_down`)
    - `zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed` (`eval_static_scmp`, `fold_static_cmps`)
    - `zed/selfhost/stage1_driver/tests/p0_refine_iv_down_rtg_tests.zed`

  Proves (zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`):
    Part 1 — Countdown Loop Guard & Header/Body/Exit Reachability Semantics
      * `evalGuard_true_iff`, `evalGuard_false_iff`
      * `iterVal_reachable_ge`, `iterVal_reachable_gt`

    Part 2 — Non-Strict `CC[#ge]` (`while k >= bound; k' = k - step`, `step > 0`)
      * `ge_header_lower_bound_sound`  : inductive lower bound `min k0 (bound - step)` at header (including exit)
      * `ge_header_upper_bound_sound`  : inductive upper bound `k0` at header
      * `ge_body_lower_bound_sound`    : body-only invariant `k >= bound`
      * `ge_exit_exact_attainment`     : exact reachability of `bound - step` when `k0 = bound + n * step`
      * `ge_header_lower_bound_tight`  : universal tightness (no `δ > 0` strengthens `min k0 (bound - step)`)
      * `ge_zero_step1_tight_bound`    : canonical `bound = 0, step = 1` gives tight header/exit bound `-1`

    Part 3 — Strict `CC[#g]` (`while k > bound; k' = k - step`, `step > 0`)
      * `gt_header_lower_bound_sound`  : inductive lower bound `min k0 (bound + 1 - step)` at header (including exit)
      * `gt_header_upper_bound_sound`  : inductive upper bound `k0` at header
      * `gt_body_lower_bound_sound`    : body-only invariant `k >= bound + 1`
      * `gt_exit_exact_attainment`     : exact reachability of `bound + 1 - step` when `k0 = bound + 1 + n * step`
      * `gt_header_lower_bound_tight`  : universal tightness (no `δ > 0` strengthens `min k0 (bound + 1 - step)`)
      * `gt_zero_step1_tight_bound`    : canonical `bound = 0, step = 1` gives tight header/exit bound `0`

    Part 4 — Generalized `refine_iv_down` & `eval_static_scmp` Soundness
      * `gen_refine_iv_down_sound`     : soundness with entry interval `[lc, hc]`, `bound >= lvLo`, variable steps `0 <= step <= dm`, and optional non-negative shift/div backedges
      * `evalStaticScmpGe_sound`       : soundness of static `CC[#ge]` folding under valid interval bounds
      * `evalStaticScmpGt_sound`       : soundness of static `CC[#g]` folding under valid interval bounds
      * `fixed_ge_preserves_exit_cmp`  : fixed `refine_iv_down` (`lo = min lc (bound - step)`) never folds exit `k >= bound` to constant `1`

    Part 5 — Negative Controls (Unsoundness of Clamping `lo` to `0` on `k >= 0`)
      * `neg_clamp_zero_on_ge_unsound_k0_0`        : explicit counterexample at `k0 = 0, bound = 0, step = 1` (`k = -1 < 0`)
      * `neg_clamp_zero_on_ge_unsound_k0_10`       : canonical RTG counterexample at `k0 = 10, bound = 0, step = 1` (`k = -1 < 0`)
      * `neg_clamp_zero_folds_exit_to_const_true`  : `evalStaticScmpGe 0 10 0 0 = 1` disagrees with reachable exit `k = -1`
      * `neg_deleted_exit_diverges_while_orig_exits`: deleting the exit check causes non-termination while original loop exits at `-1`
      * `neg_clamp_zero_on_gt_step2_unsound`       : strict `k > 0` with `step = 2` reaches `-1 < 0`
      * `neg_mixed_shift_sub_without_guard_unsound`: omitting `!(sc.sd && sc.dm >= 0 && sub_lo < 0)` is unsound at `k = -1`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RefineIvDownBoundSound.lean
-/

namespace ZedVerify.RefineIvDownBoundSound

/-! ============================================================================
    Part 1: Guard Predicates (`CC[#ge]` vs `CC[#g]`) & Countdown Loop Semantics
    ============================================================================ -/

/-- Downward loop header comparison predicate, matching `find_loop_guard` in
    `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed`:
    - `.ge` corresponds to `CC[#ge]` (`phi >= bound`, `gk = 3`) or swapped `bound <= phi`.
    - `.gt` corresponds to `CC[#g]`  (`phi > bound`,  `gk = 2`) or swapped `bound < phi`. -/
inductive DownGuardCC where
  | ge
  | gt
  deriving DecidableEq, Repr

/-- Concrete boolean evaluation of a downward loop header guard `k >= bound` or `k > bound`. -/
def evalGuard (cc : DownGuardCC) (k bound : Int) : Bool :=
  match cc with
  | .ge => decide (k ≥ bound)
  | .gt => decide (k > bound)

/-- Exact minimum integer value of `k` that passes the header guard and enters the loop body. -/
def minEnteringValue (cc : DownGuardCC) (bound : Int) : Int :=
  match cc with
  | .ge => bound
  | .gt => bound + 1

/-- The guard passes iff `k ≥ minEnteringValue cc bound`. -/
theorem evalGuard_true_iff (cc : DownGuardCC) (k bound : Int) :
    evalGuard cc k bound = true ↔ k ≥ minEnteringValue cc bound := by
  cases cc <;> simp [evalGuard, minEnteringValue] <;> omega

/-- The guard fails (exiting the loop) iff `k < minEnteringValue cc bound`. -/
theorem evalGuard_false_iff (cc : DownGuardCC) (k bound : Int) :
    evalGuard cc k bound = false ↔ k < minEnteringValue cc bound := by
  cases cc <;> simp [evalGuard, minEnteringValue] <;> omega

/-- Operational header-reachability relation for the countdown loop:
    ```
    initial k = k0;
    while evalGuard cc k bound;
      k' = k - step;
    ```
    A value `k` is header-reachable if it is either the initial entry value `k0`
    or the post-step backedge value `k_prev - step` after a header-reachable
    `k_prev` passes the loop guard. Crucially, the final backedge that fails the
    guard and exits the loop STILL arrives at the loop header PHI! -/
inductive HeaderReachable (cc : DownGuardCC) (k0 bound step : Int) : Int → Prop where
  | init : HeaderReachable cc k0 bound step k0
  | backedge {k : Int} :
      HeaderReachable cc k0 bound step k →
      evalGuard cc k bound = true →
      HeaderReachable cc k0 bound step (k - step)

/-- Values of `k` that enter the loop body (header-reachable and guard holds). -/
def BodyReachable (cc : DownGuardCC) (k0 bound step k : Int) : Prop :=
  HeaderReachable cc k0 bound step k ∧ evalGuard cc k bound = true

/-- Values of `k` at loop exit (header-reachable and guard fails). -/
def ExitReachable (cc : DownGuardCC) (k0 bound step k : Int) : Prop :=
  HeaderReachable cc k0 bound step k ∧ evalGuard cc k bound = false

/-- Closed-form value after `n` downward steps of size `step` from `k0`. -/
def iterVal (k0 step : Int) (n : Nat) : Int :=
  k0 - (n : Int) * step

/-- Helper: stepping `n` times from `bound + n * step` reaches `bound` under `CC[#ge]`. -/
theorem iterVal_reachable_ge (bound step : Int) (hstep : step > 0) (n : Nat) :
    ∀ m : Nat, m ≤ n →
      HeaderReachable .ge (bound + (n : Int) * step) bound step
        (bound + ((n - m : Nat) : Int) * step) := by
  intro m
  induction m with
  | zero =>
    intro _
    simpa using (HeaderReachable.init (cc := .ge) (k0 := bound + (n : Int) * step)
      (bound := bound) (step := step))
  | succ m ih =>
    intro hle
    have hlt : m < n := hle
    have hprev := ih (Nat.le_of_lt hlt)
    have hge : bound + ((n - m : Nat) : Int) * step ≥ bound := by
      have hpos : ((n - m : Nat) : Int) ≥ 0 := Int.natCast_nonneg _
      have hmul : ((n - m : Nat) : Int) * step ≥ 0 := Int.mul_nonneg hpos (by omega)
      omega
    have hguard : evalGuard .ge (bound + ((n - m : Nat) : Int) * step) bound = true :=
      (evalGuard_true_iff .ge _ _).2 hge
    have hstep_eq :
        bound + ((n - m : Nat) : Int) * step - step =
        bound + ((n - (m + 1) : Nat) : Int) * step := by
      have hsub : ((n - m : Nat) : Int) = ((n - (m + 1) : Nat) : Int) + 1 := by omega
      rw [hsub]
      have hd : (((n - (m + 1) : Nat) : Int) + 1) * step =
          ((n - (m + 1) : Nat) : Int) * step + 1 * step := Int.add_mul _ _ _
      rw [hd]
      omega
    rw [← hstep_eq]
    exact HeaderReachable.backedge hprev hguard

/-- Helper: stepping `n` times from `(bound + 1) + n * step` reaches `bound + 1` under `CC[#g]`. -/
theorem iterVal_reachable_gt (bound step : Int) (hstep : step > 0) (n : Nat) :
    ∀ m : Nat, m ≤ n →
      HeaderReachable .gt (bound + 1 + (n : Int) * step) bound step
        (bound + 1 + ((n - m : Nat) : Int) * step) := by
  intro m
  induction m with
  | zero =>
    intro _
    simpa using (HeaderReachable.init (cc := .gt) (k0 := bound + 1 + (n : Int) * step)
      (bound := bound) (step := step))
  | succ m ih =>
    intro hle
    have hlt : m < n := hle
    have hprev := ih (Nat.le_of_lt hlt)
    have hgt : bound + 1 + ((n - m : Nat) : Int) * step ≥ bound + 1 := by
      have hpos : ((n - m : Nat) : Int) ≥ 0 := Int.natCast_nonneg _
      have hmul : ((n - m : Nat) : Int) * step ≥ 0 := Int.mul_nonneg hpos (by omega)
      omega
    have hguard : evalGuard .gt (bound + 1 + ((n - m : Nat) : Int) * step) bound = true :=
      (evalGuard_true_iff .gt _ _).2 hgt
    have hstep_eq :
        bound + 1 + ((n - m : Nat) : Int) * step - step =
        bound + 1 + ((n - (m + 1) : Nat) : Int) * step := by
      have hsub : ((n - m : Nat) : Int) = ((n - (m + 1) : Nat) : Int) + 1 := by omega
      rw [hsub]
      have hd : (((n - (m + 1) : Nat) : Int) + 1) * step =
          ((n - (m + 1) : Nat) : Int) * step + 1 * step := Int.add_mul _ _ _
      rw [hd]
      omega
    rw [← hstep_eq]
    exact HeaderReachable.backedge hprev hguard


/-! ============================================================================
    Part 2: Non-Strict `CC[#ge]` (`while k >= bound; k' = k - step`)
    ============================================================================ -/

/-- Tight inductive header lower bound for `initial k = k0; while k >= bound; k' = k - step`. -/
def refinedLowerBoundGe (k0 bound step : Int) : Int :=
  min k0 (bound - step)

/-- **Requirement 1 (Soundness)**: For `initial k = k0; while k >= bound; k' = k - step`
    (`step > 0`), every value `k` reachable at the loop header (including exit!) satisfies
    `k ≥ min k0 (bound - step)`. -/
theorem ge_header_lower_bound_sound (k0 bound step k : Int) (hstep : step > 0)
    (hreach : HeaderReachable .ge k0 bound step k) :
    k ≥ refinedLowerBoundGe k0 bound step := by
  have _ := hstep
  induction hreach with
  | init =>
    unfold refinedLowerBoundGe
    omega
  | @backedge k_prev _ hguard _ =>
    have hge : k_prev ≥ bound := (evalGuard_true_iff .ge k_prev bound).1 hguard
    unfold refinedLowerBoundGe
    omega

/-- Upper bound soundness for `CC[#ge]` countdown loops: every header-reachable `k ≤ k0`. -/
theorem ge_header_upper_bound_sound (k0 bound step k : Int) (hstep : step > 0)
    (hreach : HeaderReachable .ge k0 bound step k) :
    k ≤ k0 := by
  induction hreach with
  | init => omega
  | @backedge _ _ _ ih => omega

/-- Body-only lower bound: inside the loop body (after passing `k >= bound`), `k ≥ bound`. -/
theorem ge_body_lower_bound_sound (k0 bound step k : Int)
    (hbody : BodyReachable .ge k0 bound step k) :
    k ≥ bound :=
  (evalGuard_true_iff .ge k bound).1 hbody.2

/-- **Requirement 1 (Exact Exit Attainment)**: For any `bound`, `step > 0`, and `n : Nat`,
    starting at `k0 = bound + n * step`, the loop reaches `bound - step` at exit,
    and `bound - step = min k0 (bound - step)`. -/
theorem ge_exit_exact_attainment (bound step : Int) (hstep : step > 0) (n : Nat) :
    let k0 := bound + (n : Int) * step
    ExitReachable .ge k0 bound step (bound - step) ∧
    refinedLowerBoundGe k0 bound step = bound - step := by
  dsimp only
  have hreach_bound : HeaderReachable .ge (bound + (n : Int) * step) bound step bound := by
    have h := iterVal_reachable_ge bound step hstep n n (Nat.le_refl n)
    simpa using h
  have hguard_bound : evalGuard .ge bound bound = true :=
    (evalGuard_true_iff .ge bound bound).2 (by simp [minEnteringValue])
  have hreach_exit : HeaderReachable .ge (bound + (n : Int) * step) bound step (bound - step) :=
    HeaderReachable.backedge hreach_bound hguard_bound
  have hguard_exit : evalGuard .ge (bound - step) bound = false :=
    (evalGuard_false_iff .ge (bound - step) bound).2 (by simp [minEnteringValue]; omega)
  have hmin : refinedLowerBoundGe (bound + (n : Int) * step) bound step = bound - step := by
    unfold refinedLowerBoundGe
    have hpos : (n : Int) * step ≥ 0 := Int.mul_nonneg (Int.natCast_nonneg n) (by omega)
    omega
  exact ⟨⟨hreach_exit, hguard_exit⟩, hmin⟩

/-- **Requirement 1 (Universal Tightness)**: No `δ > 0` can strengthen `min k0 (bound - step)`
    into a universally sound header lower bound for `CC[#ge]` loops (for any `bound, step > 0`). -/
theorem ge_header_lower_bound_tight (bound step δ : Int) (hstep : step > 0) (hδ : δ > 0) :
    ∃ k0 k : Int,
      HeaderReachable .ge k0 bound step k ∧
      k < refinedLowerBoundGe k0 bound step + δ := by
  refine ⟨bound, bound - step, ?_, ?_⟩
  · have h := ge_exit_exact_attainment bound step hstep 0
    simpa using h.1.1
  · unfold refinedLowerBoundGe
    omega

/-- **Requirement 1 (Canonical `bound = 0, step = 1` Case)**:
    For `initial k = k0` (`k0 ≥ 0`), `while k >= 0; k' = k - 1`, the tight header lower bound
    (including exit) is `-1`, and `-1` is reached at loop exit. -/
theorem ge_zero_step1_tight_bound (k0 : Int) (hk0 : k0 ≥ 0) :
    refinedLowerBoundGe k0 0 1 = -1 ∧
    (∀ k, HeaderReachable .ge k0 0 1 k → k ≥ -1) ∧
    ExitReachable .ge k0 0 1 (-1) := by
  have hlo : refinedLowerBoundGe k0 0 1 = -1 := by
    unfold refinedLowerBoundGe
    omega
  refine ⟨hlo, ?_, ?_⟩
  · intro k hreach
    have h := ge_header_lower_bound_sound k0 0 1 k (by omega) hreach
    rw [hlo] at h
    exact h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk0
    have h := ge_exit_exact_attainment 0 1 (by omega) n
    have hk0_eq : (0 : Int) + (n : Int) * 1 = k0 := by omega
    rw [hk0_eq] at h
    simpa using h.1


/-! ============================================================================
    Part 3: Strict `CC[#g]` (`while k > bound; k' = k - step`)
    ============================================================================ -/

/-- Tight inductive header lower bound for `initial k = k0; while k > bound; k' = k - step`. -/
def refinedLowerBoundGt (k0 bound step : Int) : Int :=
  min k0 (bound + 1 - step)

/-- **Requirement 2 (Soundness)**: For strict `initial k = k0; while k > bound; k' = k - step`
    (`step > 0`), every value `k` reachable at the loop header (including exit!) satisfies
    `k ≥ min k0 (bound + 1 - step)`. -/
theorem gt_header_lower_bound_sound (k0 bound step k : Int) (hstep : step > 0)
    (hreach : HeaderReachable .gt k0 bound step k) :
    k ≥ refinedLowerBoundGt k0 bound step := by
  have _ := hstep
  induction hreach with
  | init =>
    unfold refinedLowerBoundGt
    omega
  | @backedge k_prev _ hguard _ =>
    have hgt : k_prev ≥ bound + 1 := (evalGuard_true_iff .gt k_prev bound).1 hguard
    unfold refinedLowerBoundGt
    omega

/-- Upper bound soundness for `CC[#g]` countdown loops: every header-reachable `k ≤ k0`. -/
theorem gt_header_upper_bound_sound (k0 bound step k : Int) (hstep : step > 0)
    (hreach : HeaderReachable .gt k0 bound step k) :
    k ≤ k0 := by
  induction hreach with
  | init => omega
  | @backedge _ _ _ ih => omega

/-- Body-only lower bound: inside the loop body (after passing `k > bound`), `k ≥ bound + 1`. -/
theorem gt_body_lower_bound_sound (k0 bound step k : Int)
    (hbody : BodyReachable .gt k0 bound step k) :
    k ≥ bound + 1 :=
  (evalGuard_true_iff .gt k bound).1 hbody.2

/-- **Requirement 2 (Exact Exit Attainment)**: For any `bound`, `step > 0`, and `n : Nat`,
    starting at `k0 = (bound + 1) + n * step`, the loop reaches `bound + 1 - step` at exit,
    and `bound + 1 - step = min k0 (bound + 1 - step)`. -/
theorem gt_exit_exact_attainment (bound step : Int) (hstep : step > 0) (n : Nat) :
    let k0 := bound + 1 + (n : Int) * step
    ExitReachable .gt k0 bound step (bound + 1 - step) ∧
    refinedLowerBoundGt k0 bound step = bound + 1 - step := by
  dsimp only
  have hreach_b1 : HeaderReachable .gt (bound + 1 + (n : Int) * step) bound step (bound + 1) := by
    have h := iterVal_reachable_gt bound step hstep n n (Nat.le_refl n)
    simpa using h
  have hguard_b1 : evalGuard .gt (bound + 1) bound = true :=
    (evalGuard_true_iff .gt (bound + 1) bound).2 (by simp [minEnteringValue])
  have hreach_exit :
      HeaderReachable .gt (bound + 1 + (n : Int) * step) bound step (bound + 1 - step) :=
    HeaderReachable.backedge hreach_b1 hguard_b1
  have hguard_exit : evalGuard .gt (bound + 1 - step) bound = false :=
    (evalGuard_false_iff .gt (bound + 1 - step) bound).2 (by simp [minEnteringValue]; omega)
  have hmin : refinedLowerBoundGt (bound + 1 + (n : Int) * step) bound step = bound + 1 - step := by
    unfold refinedLowerBoundGt
    have hpos : (n : Int) * step ≥ 0 := Int.mul_nonneg (Int.natCast_nonneg n) (by omega)
    omega
  exact ⟨⟨hreach_exit, hguard_exit⟩, hmin⟩

/-- **Requirement 2 (Universal Tightness)**: No `δ > 0` can strengthen `min k0 (bound + 1 - step)`
    into a universally sound header lower bound for `CC[#g]` loops (for any `bound, step > 0`). -/
theorem gt_header_lower_bound_tight (bound step δ : Int) (hstep : step > 0) (hδ : δ > 0) :
    ∃ k0 k : Int,
      HeaderReachable .gt k0 bound step k ∧
      k < refinedLowerBoundGt k0 bound step + δ := by
  refine ⟨bound + 1, bound + 1 - step, ?_, ?_⟩
  · have h := gt_exit_exact_attainment bound step hstep 0
    simpa using h.1.1
  · unfold refinedLowerBoundGt
    omega

/-- **Requirement 2 (Canonical `bound = 0, step = 1` Case)**:
    For strict `initial k = k0` (`k0 ≥ 0`), `while k > 0; k' = k - 1`, the tight header lower
    bound is `0`, and `0` is reached at exit (unlike `CC[#ge]`, `lo = 0` IS sound here!). -/
theorem gt_zero_step1_tight_bound (k0 : Int) (hk0 : k0 ≥ 0) :
    refinedLowerBoundGt k0 0 1 = 0 ∧
    (∀ k, HeaderReachable .gt k0 0 1 k → k ≥ 0) ∧
    ExitReachable .gt k0 0 1 0 := by
  have hlo : refinedLowerBoundGt k0 0 1 = 0 := by
    unfold refinedLowerBoundGt
    omega
  refine ⟨hlo, ?_, ?_⟩
  · intro k hreach
    have h := gt_header_lower_bound_sound k0 0 1 k (by omega) hreach
    rw [hlo] at h
    exact h
  · by_cases hzero : k0 = 0
    · subst hzero
      exact ⟨HeaderReachable.init, by simp [evalGuard]⟩
    · have hk1 : k0 - 1 ≥ 0 := by omega
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk1
      have h := gt_exit_exact_attainment 0 1 (by omega) n
      have hk0_eq : (0 : Int) + 1 + (n : Int) * 1 = k0 := by omega
      rw [hk0_eq] at h
      simpa using h.1


/-! ============================================================================
    Part 4: Generalized `refine_iv_down` & `eval_static_scmp` Soundness
    (Mirroring `ir_opt_int_range_loops.zed:367-419` and
               `ir_opt_int_range_guards.zed:306-416`)
    ============================================================================ -/

/-- Exact `sub_lo` formula from `ir_opt_int_range_loops.zed:414`:
    `sub_lo = lv_lo + (if gk == 2 then 1 else 0) - sc.dm`
    where `gk = 2` is `.gt` (`CC[#g]`) and `gk = 3` is `.ge` (`CC[#ge]`). -/
def subLo (cc : DownGuardCC) (lvLo dm : Int) : Int :=
  lvLo + (match cc with | .gt => 1 | .ge => 0) - dm

/-- Exact `refine_iv_down` header lower bound from `ir_opt_int_range_loops.zed:415-417`:
    returns `some (min lc blo)` when the side-condition `!(sd && hasSub && sub_lo < 0)` holds,
    and `none` (refuse refinement) otherwise. -/
def refineIvDownLo (cc : DownGuardCC) (lc lvLo dm : Int) (sd hasSub : Bool) : Option Int :=
  if sd && hasSub && decide (subLo cc lvLo dm < 0) then
    none
  else
    some (min lc (if sd then 0 else if hasSub then subLo cc lvLo dm else lc))

/-- Generalized multi-edge header reachability mirroring `refine_iv_down`:
    - Any entry value `k0 ∈ [lc, hc]` (`lc ≥ 0`).
    - Guarded subtractive backedges `k' = k - step` with `0 ≤ step ≤ dm`,
      guarded by `evalGuard cc k bound = true` for some `bound ≥ lvLo`.
    - Optional identity backedges `k' = k`.
    - Optional non-negative shift/div backedges (`sar`/`shr`/`div`) preserving `0 ≤ k' ≤ k`
      when `k ≥ 0` (active only when `sd = true`). -/
inductive GenHeaderReachable
    (cc : DownGuardCC) (lc hc lvLo dm : Int) (sd hasSub : Bool) : Int → Prop where
  | entry {k0 : Int} :
      lc ≤ k0 → k0 ≤ hc →
      GenHeaderReachable cc lc hc lvLo dm sd hasSub k0
  | idBackedge {k : Int} :
      GenHeaderReachable cc lc hc lvLo dm sd hasSub k →
      GenHeaderReachable cc lc hc lvLo dm sd hasSub k
  | subBackedge {k bound step : Int} :
      hasSub = true →
      GenHeaderReachable cc lc hc lvLo dm sd hasSub k →
      bound ≥ lvLo →
      evalGuard cc k bound = true →
      0 ≤ step → step ≤ dm →
      GenHeaderReachable cc lc hc lvLo dm sd hasSub (k - step)
  | sdBackedge {k k' : Int} :
      sd = true →
      GenHeaderReachable cc lc hc lvLo dm sd hasSub k →
      k ≥ 0 → 0 ≤ k' → k' ≤ k →
      GenHeaderReachable cc lc hc lvLo dm sd hasSub k'

/-- **Generalized `refine_iv_down` Soundness Theorem**:
    Whenever `refineIvDownLo cc lc lvLo dm sd hasSub = some lo` with `lc ≥ 0`,
    every reachable header value `k` satisfies `lo ≤ k ≤ hc`. -/
theorem gen_refine_iv_down_sound
    (cc : DownGuardCC) (lc hc lvLo dm lo k : Int) (sd hasSub : Bool)
    (hlc : lc ≥ 0)
    (hlo : refineIvDownLo cc lc lvLo dm sd hasSub = some lo)
    (hreach : GenHeaderReachable cc lc hc lvLo dm sd hasSub k) :
    lo ≤ k ∧ k ≤ hc := by
  unfold refineIvDownLo at hlo
  by_cases hbad : (sd && hasSub && decide (subLo cc lvLo dm < 0)) = true
  · simp [hbad] at hlo
  · simp [hbad] at hlo
    subst hlo
    induction hreach with
    | entry hge hle =>
      constructor
      · omega
      · exact hle
    | idBackedge _ ih => exact ih
    | @subBackedge k_prev bound step hhas _ hbv hguard hstep0 hstepdm ih =>
      have hmin : k_prev ≥ minEnteringValue cc bound :=
        (evalGuard_true_iff cc k_prev bound).1 hguard
      have hsub_ge : k_prev - step ≥ subLo cc lvLo dm := by
        cases cc <;> simp [minEnteringValue, subLo] at hmin ⊢ <;> omega
      constructor
      · cases sd
        · simp [hhas]
          omega
        · simp [hhas] at hbad ⊢
          omega
      · omega
    | @sdBackedge k_prev k' hsd _ _ hk'0 hk'le ih =>
      constructor
      · simp [hsd]
        omega
      · omega

/-- Exact `eval_static_scmp` for `CC[#ge]` from `ir_opt_int_range_guards.zed:306-307`:
    returns `1` (always true) if `la ≥ hb`, `0` (always false) if `ha < lb`, else `-1` (unknown). -/
def evalStaticScmpGe (la ha lb hb : Int) : Int :=
  if la ≥ hb then 1 else if ha < lb then 0 else -1

/-- Exact `eval_static_scmp` for `CC[#g]` from `ir_opt_int_range_guards.zed:308`:
    returns `1` (always true) if `la > hb`, `0` (always false) if `ha ≤ lb`, else `-1` (unknown). -/
def evalStaticScmpGt (la ha lb hb : Int) : Int :=
  if la > hb then 1 else if ha ≤ lb then 0 else -1

/-- Soundness of `evalStaticScmpGe` when `a ∈ [la, ha]` and `b ∈ [lb, hb]`. -/
theorem evalStaticScmpGe_sound (la ha lb hb a b : Int)
    (ha_in : la ≤ a ∧ a ≤ ha) (hb_in : lb ≤ b ∧ b ≤ hb) :
    (evalStaticScmpGe la ha lb hb = 1 → evalGuard .ge a b = true) ∧
    (evalStaticScmpGe la ha lb hb = 0 → evalGuard .ge a b = false) := by
  unfold evalStaticScmpGe
  constructor
  · intro h1
    split at h1
    · exact (evalGuard_true_iff .ge a b).2 (by simp [minEnteringValue]; omega)
    · split at h1 <;> omega
  · intro h0
    split at h0
    · omega
    · split at h0
      · exact (evalGuard_false_iff .ge a b).2 (by simp [minEnteringValue]; omega)
      · omega

/-- Soundness of `evalStaticScmpGt` when `a ∈ [la, ha]` and `b ∈ [lb, hb]`. -/
theorem evalStaticScmpGt_sound (la ha lb hb a b : Int)
    (ha_in : la ≤ a ∧ a ≤ ha) (hb_in : lb ≤ b ∧ b ≤ hb) :
    (evalStaticScmpGt la ha lb hb = 1 → evalGuard .gt a b = true) ∧
    (evalStaticScmpGt la ha lb hb = 0 → evalGuard .gt a b = false) := by
  unfold evalStaticScmpGt
  constructor
  · intro h1
    split at h1
    · exact (evalGuard_true_iff .gt a b).2 (by simp [minEnteringValue]; omega)
    · split at h1 <;> omega
  · intro h0
    split at h0
    · omega
    · split at h0
      · exact (evalGuard_false_iff .gt a b).2 (by simp [minEnteringValue]; omega)
      · omega

/-- **Exit-Preservation Theorem**: Under the fixed `CC[#ge]` lower bound
    `lo = min k0 (bound - step)` (`step > 0`), `evalStaticScmpGe lo k0 bound bound`
    NEVER folds the header exit check to constant `1`!
    Moreover, when `k0 ≥ bound`, it returns `-1` (dynamic check preserved). -/
theorem fixed_ge_preserves_exit_cmp (k0 bound step : Int) (hstep : step > 0) :
    evalStaticScmpGe (refinedLowerBoundGe k0 bound step) k0 bound bound ≠ 1 ∧
    (k0 ≥ bound → evalStaticScmpGe (refinedLowerBoundGe k0 bound step) k0 bound bound = -1) := by
  unfold evalStaticScmpGe refinedLowerBoundGe
  constructor
  · split
    · omega
    · split <;> omega
  · intro hk0
    split
    · omega
    · split <;> omega


/-! ============================================================================
    Part 5: Negative Controls — Clamping `lo` to `0` on `k >= 0` is UNSOUND
    ============================================================================ -/

/-- Exact pre-fix buggy lower-bound formula from `ir_opt_int_range_loops.zed:400/418`:
    `min(sc.lc, if sc.dm <= 1 then 0 else 0 - sc.dm)`. -/
def buggyClampLo (lc dm : Int) : Int :=
  min lc (if dm ≤ 1 then 0 else 0 - dm)

/-- **Requirement 3 (Explicit Counterexample #1: `k0 = 0, bound = 0, step = 1`)**:
    Clamping `lo` to `0` on `while k >= 0; k' = k - 1` is UNSOUND:
    `buggyClampLo 0 1 = 0`, yet `k = -1` is header-reachable (and exit-reachable)
    with `-1 < 0`. -/
theorem neg_clamp_zero_on_ge_unsound_k0_0 :
    buggyClampLo 0 1 = 0 ∧
    ExitReachable .ge 0 0 1 (-1) ∧
    ¬ (∀ k, HeaderReachable .ge 0 0 1 k → k ≥ buggyClampLo 0 1) := by
  have hbug : buggyClampLo 0 1 = 0 := by decide
  have hexit : ExitReachable .ge 0 0 1 (-1) := (ge_zero_step1_tight_bound 0 (by omega)).2.2
  refine ⟨hbug, hexit, ?_⟩
  intro hall
  have hge := hall (-1) hexit.1
  omega

/-- **Requirement 3 (Explicit Counterexample #2: `k0 = 10, bound = 0, step = 1`)**:
    Matches Test 1 of `p0_refine_iv_down_rtg_tests.zed`:
    `buggyClampLo 10 1 = 0`, yet `while k >= 0; k' = k - 1` starting at `k0 = 10`
    reaches `k = -1` at the header on exit, violating `k ≥ 0`. -/
theorem neg_clamp_zero_on_ge_unsound_k0_10 :
    buggyClampLo 10 1 = 0 ∧
    ExitReachable .ge 10 0 1 (-1) ∧
    ¬ (∀ k, HeaderReachable .ge 10 0 1 k → k ≥ buggyClampLo 10 1) := by
  have hbug : buggyClampLo 10 1 = 0 := by decide
  have hexit : ExitReachable .ge 10 0 1 (-1) := (ge_zero_step1_tight_bound 10 (by omega)).2.2
  refine ⟨hbug, hexit, ?_⟩
  intro hall
  have hge := hall (-1) hexit.1
  omega

/-- **Downstream Miscompilation Witness**:
    Feeding the unsound `buggyClampLo 10 1 = 0` into `evalStaticScmpGe` folds
    `IR_CMP(k, 0, CC[#ge])` to constant `1` (`true`), which contradicts the concrete
    evaluation `evalGuard .ge (-1) 0 = false` at the reachable exit state `k = -1`. -/
theorem neg_clamp_zero_folds_exit_to_const_true :
    evalStaticScmpGe (buggyClampLo 10 1) 10 0 0 = 1 ∧
    ExitReachable .ge 10 0 1 (-1) ∧
    evalGuard .ge (-1) 0 = false := by
  refine ⟨by decide, (ge_zero_step1_tight_bound 10 (by omega)).2.2, by decide⟩

/-- Header reachability of the miscompiled loop after `fold_static_cmps` replaces
    `IR_CMP(k, 0, CC[#ge])` with constant `true` (`IR_CONST_I64 1`). -/
inductive MiscompiledHeaderReachable (k0 step : Int) : Int → Prop where
  | init : MiscompiledHeaderReachable k0 step k0
  | backedge {k : Int} :
      MiscompiledHeaderReachable k0 step k →
      MiscompiledHeaderReachable k0 step (k - step)

/-- **Infinite-Loop Divergence Witness**:
    After the unsound fold deletes the `k >= 0` exit check, the loop visits `10 - n`
    for EVERY `n : Nat` (unbounded negative divergence, never exiting), whereas the
    original loop terminates at `ExitReachable .ge 10 0 1 (-1)`. -/
theorem neg_deleted_exit_diverges_while_orig_exits :
    ExitReachable .ge 10 0 1 (-1) ∧
    (∀ n : Nat, MiscompiledHeaderReachable 10 1 (10 - (n : Int))) := by
  refine ⟨(ge_zero_step1_tight_bound 10 (by omega)).2.2, ?_⟩
  intro n
  induction n with
  | zero =>
    simpa using (MiscompiledHeaderReachable.init (k0 := 10) (step := 1))
  | succ n ih =>
    have heq : (10 : Int) - (n : Int) - 1 = 10 - ((n + 1 : Nat) : Int) := by omega
    rw [← heq]
    exact MiscompiledHeaderReachable.backedge ih

/-- **Negative Control (Strict `CC[#g]` with `step = 2`)**:
    Even for strict `while k > 0; k' = k - 2`, clamping `lo` to `0` is unsound:
    starting at `k0 = 1`, the loop exits at `k = -1 < 0`, matching
    `refinedLowerBoundGt 1 0 2 = -1`. -/
theorem neg_clamp_zero_on_gt_step2_unsound :
    refinedLowerBoundGt 1 0 2 = -1 ∧
    ExitReachable .gt 1 0 2 (-1) ∧
    ¬ (∀ k, HeaderReachable .gt 1 0 2 k → k ≥ 0) := by
  have hlo : refinedLowerBoundGt 1 0 2 = -1 := by decide
  have hexit : ExitReachable .gt 1 0 2 (-1) := by
    have h := gt_exit_exact_attainment 0 2 (by omega) 0
    simpa using h.1
  refine ⟨hlo, hexit, ?_⟩
  intro hall
  have hge := hall (-1) hexit.1
  omega

/-- **Negative Control (Mixed `sar`/`div` + `sub` Backedges Without Side-Condition)**:
    Mirrors why `ir_opt_int_range_loops.zed:415` MUST guard `!(sc.sd && sc.dm >= 0 && sub_lo < 0)`.
    If a loop has `k >= 0` with both a `sar`/`div` backedge (`sd = true`) and `k' = k - 1`
    (`hasSub = true`, `dm = 1`), then `refineIvDownLo` refuses refinement (`none`), and
    unconditionally clamping `blo = 0` because `sd = true` is unsound at `k = -1`. -/
theorem neg_mixed_shift_sub_without_guard_unsound :
    refineIvDownLo .ge 10 0 1 true true = none ∧
    GenHeaderReachable .ge 10 10 0 1 true true (-1) ∧
    ¬ (∀ k, GenHeaderReachable .ge 10 10 0 1 true true k → k ≥ 0) := by
  have hnone : refineIvDownLo .ge 10 0 1 true true = none := by decide
  have hreach_neg1 : GenHeaderReachable .ge 10 10 0 1 true true (-1) := by
    have hstep_from : ∀ n : Nat, n ≤ 10 →
        GenHeaderReachable .ge 10 10 0 1 true true (10 - (n : Int)) := by
      intro n
      induction n with
      | zero =>
        intro _
        simpa using (GenHeaderReachable.entry (cc := .ge) (lc := 10) (hc := 10)
          (lvLo := 0) (dm := 1) (sd := true) (hasSub := true) (k0 := 10)
          (by omega) (by omega))
      | succ n ih =>
        intro hle
        have hprev := ih (by omega)
        have hguard : evalGuard .ge (10 - (n : Int)) 0 = true :=
          (evalGuard_true_iff .ge _ _).2 (by simp [minEnteringValue]; omega)
        have hstep := GenHeaderReachable.subBackedge (bound := 0) (step := 1)
          rfl hprev (by omega) hguard (by omega) (by omega)
        have heq : (10 : Int) - (n : Int) - 1 = 10 - ((n + 1 : Nat) : Int) := by omega
        rwa [heq] at hstep
    have h0 : GenHeaderReachable .ge 10 10 0 1 true true 0 := by
      simpa using hstep_from 10 (Nat.le_refl 10)
    have hguard0 : evalGuard .ge 0 0 = true := by decide
    have hneg1 := GenHeaderReachable.subBackedge (bound := 0) (step := 1)
      rfl h0 (by omega) hguard0 (by omega) (by omega)
    simpa using hneg1
  refine ⟨hnone, hreach_neg1, ?_⟩
  intro hall
  have hge := hall (-1) hreach_neg1
  omega


/-! ============================================================================
    Part 6: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.RefineIvDownBoundSound.evalGuard_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.evalGuard_true_iff

/--
info: 'ZedVerify.RefineIvDownBoundSound.evalGuard_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.evalGuard_false_iff

/--
info: 'ZedVerify.RefineIvDownBoundSound.iterVal_reachable_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.iterVal_reachable_ge

/--
info: 'ZedVerify.RefineIvDownBoundSound.iterVal_reachable_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.iterVal_reachable_gt

/--
info: 'ZedVerify.RefineIvDownBoundSound.ge_header_lower_bound_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.ge_header_lower_bound_sound

/--
info: 'ZedVerify.RefineIvDownBoundSound.ge_header_upper_bound_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.ge_header_upper_bound_sound

/--
info: 'ZedVerify.RefineIvDownBoundSound.ge_body_lower_bound_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.ge_body_lower_bound_sound

/--
info: 'ZedVerify.RefineIvDownBoundSound.ge_exit_exact_attainment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.ge_exit_exact_attainment

/--
info: 'ZedVerify.RefineIvDownBoundSound.ge_header_lower_bound_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.ge_header_lower_bound_tight

/--
info: 'ZedVerify.RefineIvDownBoundSound.ge_zero_step1_tight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.ge_zero_step1_tight_bound

/--
info: 'ZedVerify.RefineIvDownBoundSound.gt_header_lower_bound_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.gt_header_lower_bound_sound

/--
info: 'ZedVerify.RefineIvDownBoundSound.gt_header_upper_bound_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.gt_header_upper_bound_sound

/--
info: 'ZedVerify.RefineIvDownBoundSound.gt_body_lower_bound_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.gt_body_lower_bound_sound

/--
info: 'ZedVerify.RefineIvDownBoundSound.gt_exit_exact_attainment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.gt_exit_exact_attainment

/--
info: 'ZedVerify.RefineIvDownBoundSound.gt_header_lower_bound_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.gt_header_lower_bound_tight

/--
info: 'ZedVerify.RefineIvDownBoundSound.gt_zero_step1_tight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.gt_zero_step1_tight_bound

/--
info: 'ZedVerify.RefineIvDownBoundSound.gen_refine_iv_down_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.gen_refine_iv_down_sound

/--
info: 'ZedVerify.RefineIvDownBoundSound.evalStaticScmpGe_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.evalStaticScmpGe_sound

/--
info: 'ZedVerify.RefineIvDownBoundSound.evalStaticScmpGt_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.evalStaticScmpGt_sound

/--
info: 'ZedVerify.RefineIvDownBoundSound.fixed_ge_preserves_exit_cmp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.fixed_ge_preserves_exit_cmp

/--
info: 'ZedVerify.RefineIvDownBoundSound.neg_clamp_zero_on_ge_unsound_k0_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.neg_clamp_zero_on_ge_unsound_k0_0

/--
info: 'ZedVerify.RefineIvDownBoundSound.neg_clamp_zero_on_ge_unsound_k0_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.neg_clamp_zero_on_ge_unsound_k0_10

/--
info: 'ZedVerify.RefineIvDownBoundSound.neg_clamp_zero_folds_exit_to_const_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.neg_clamp_zero_folds_exit_to_const_true

/--
info: 'ZedVerify.RefineIvDownBoundSound.neg_deleted_exit_diverges_while_orig_exits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.neg_deleted_exit_diverges_while_orig_exits

/--
info: 'ZedVerify.RefineIvDownBoundSound.neg_clamp_zero_on_gt_step2_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.neg_clamp_zero_on_gt_step2_unsound

/--
info: 'ZedVerify.RefineIvDownBoundSound.neg_mixed_shift_sub_without_guard_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RefineIvDownBoundSound.neg_mixed_shift_sub_without_guard_unsound

end ZedVerify.RefineIvDownBoundSound
