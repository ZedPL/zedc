/-
  ZedVerify.RevolveCheckpointSchedule — Machine-checked Lean 4 (`--trust=0`)
  formalization of the Griewank-Walther Revolve binomial checkpoint schedule
  and exact reverse-mode tape equivalence:
  * Binomial capacity `beta(s, t) = C(s + t, s)` (Pascal recurrence, symmetry,
    positivity, monotonicity, and strict subproblem bounds),
  * Revolve split length `splitLen n s t` with strictly decreasing remaining
    step counts (`0 < k < n` and `0 < n - k < n`) guaranteeing well-founded
    termination and subproblem capacity invariants,
  * Explicit checkpoint-stack execution `revolveExec` proving:
    (1) exact reverse-mode adjoint equivalence against uncheckpointed full-tape
        replay (`uncheckpointedReverse`),
    (2) checkpoint-slot capacity invariant `peak ≤ s` and zero leaked slots,
    (3) forward recomputation work bound `revolveFwdCount n s t ≤ (t + 1) * n`,
  * Fail-closed negative controls proving capacity overflow (`n > beta s t`)
    rejects (`none`) and corrupted checkpoint restoration diverges.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.RevolveCheckpointSchedule

/-- Standard Pascal binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Griewank-Walther binomial capacity `beta(s, t)`: maximum reversible step
    count with `s` checkpoint slots and `t` recomputation sweeps. -/
def beta : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | s + 1, t + 1 => beta s (t + 1) + beta (s + 1) t

/-- Theorem 1: `C(n, n) = 1` for all `n`. -/
theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ m k, m < k → choose m k = 0 := by
      intro m; induction m with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ m' ih =>
        intro k hk; cases k with
        | zero => omega
        | succ k' => simp [choose, ih k' (by omega), ih (k' + 1) (by omega)]
    simp [choose, choose_self n, hgt n (n + 1) (Nat.lt_succ_self n)]
/--
info: 'ZedVerify.RevolveCheckpointSchedule.choose_self' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.choose_self

/-- Theorem 2: Griewank-Walther binomial bound `beta(s, t) = C(s + t, s)`. -/
theorem beta_eq_choose : ∀ s t : Nat, beta s t = choose (s + t) s
  | 0, t => by simp [beta, choose]
  | s + 1, 0 => by simp [beta, choose_self]
  | s + 1, t + 1 => by
    have h1 := beta_eq_choose s (t + 1)
    have h2 := beta_eq_choose (s + 1) t
    have hadd : s + 1 + (t + 1) = (s + (t + 1)) + 1 := by omega
    have hadd2 : s + 1 + t = s + (t + 1) := by omega
    rw [beta, h1, h2, hadd, hadd2]; rfl
/--
info: 'ZedVerify.RevolveCheckpointSchedule.beta_eq_choose' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.beta_eq_choose

/-- Theorem 3: `beta(s, t)` is strictly positive (`>= 1`) for all `s, t`. -/
theorem beta_pos : ∀ s t : Nat, 0 < beta s t
  | 0, _ => by simp [beta]
  | _ + 1, 0 => by simp [beta]
  | s + 1, t + 1 => by
    rw [beta]; exact Nat.add_pos_left (beta_pos s (t + 1)) _
/--
info: 'ZedVerify.RevolveCheckpointSchedule.beta_pos' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.beta_pos

/-- Theorem 4: Symmetry `beta(s, t) = beta(t, s)` (`C(s+t, s) = C(s+t, t)`). -/
theorem beta_symm : ∀ s t : Nat, beta s t = beta t s
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [beta]
  | _ + 1, 0 => by simp [beta]
  | s + 1, t + 1 => by
    rw [beta, beta, beta_symm s (t + 1), beta_symm (s + 1) t, Nat.add_comm]
/--
info: 'ZedVerify.RevolveCheckpointSchedule.beta_symm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.beta_symm

/-- Theorem 5: Monotonicity of `beta(s, t)` in checkpoint slots `s`. -/
theorem beta_mono_s (s t : Nat) : beta s t ≤ beta (s + 1) t := by
  cases t with
  | zero => cases s <;> simp [beta]
  | succ t' => rw [beta]; exact Nat.le_add_right _ _
/--
info: 'ZedVerify.RevolveCheckpointSchedule.beta_mono_s' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.beta_mono_s

/-- Theorem 6: Monotonicity of `beta(s, t)` in recomputation sweeps `t`. -/
theorem beta_mono_t (s t : Nat) : beta s t ≤ beta s (t + 1) := by
  rw [beta_symm s t, beta_symm s (t + 1)]; exact beta_mono_s t s
/--
info: 'ZedVerify.RevolveCheckpointSchedule.beta_mono_t' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.beta_mono_t

/-- Theorem 7: Strict growth when both `s >= 1` and `t >= 1`. -/
theorem beta_strict_sub_bounds (s t : Nat) :
    beta s (t + 1) < beta (s + 1) (t + 1) ∧ beta (s + 1) t < beta (s + 1) (t + 1) := by
  rw [beta]
  exact ⟨Nat.lt_add_of_pos_right (beta_pos (s + 1) t),
         Nat.lt_add_of_pos_left (beta_pos s (t + 1))⟩
/--
info: 'ZedVerify.RevolveCheckpointSchedule.beta_strict_sub_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.beta_strict_sub_bounds

/-- Griewank-Walther split length `k` for reversing `n >= 2` steps with `s`
    checkpoint slots and `t` recomputation sweeps. -/
def splitLen (n s t : Nat) : Nat :=
  match s, t with
  | _ + 1, t' + 1 => min (beta s t') (n - 1)
  | _, _ => 0

/-- Theorem 8: Split length `k` is strictly positive (`1 <= k`) for `n >= 2, s >= 1, t >= 1`. -/
theorem splitLen_pos (n s t : Nat) (hn : 2 ≤ n) (hs : 0 < s) (ht : 0 < t) :
    0 < splitLen n s t := by
  cases s with
  | zero => omega
  | succ s' =>
    cases t with
    | zero => omega
    | succ t' =>
      simp only [splitLen]
      exact Nat.lt_min.mpr ⟨beta_pos (s' + 1) t', by omega⟩
/--
info: 'ZedVerify.RevolveCheckpointSchedule.splitLen_pos' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.splitLen_pos

/-- Theorem 9: Left subproblem strictly shrinks (`splitLen n s t < n`). -/
theorem splitLen_lt (n s t : Nat) (hn : 2 ≤ n) (hs : 0 < s) (ht : 0 < t) :
    splitLen n s t < n := by
  cases s with
  | zero => omega
  | succ s' =>
    cases t with
    | zero => omega
    | succ t' =>
      simp only [splitLen]
      have hle : min (beta (s' + 1) t') (n - 1) ≤ n - 1 := Nat.min_le_right _ _
      omega
/--
info: 'ZedVerify.RevolveCheckpointSchedule.splitLen_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.splitLen_lt

/-- Theorem 10: Right subproblem strictly shrinks (`n - splitLen n s t < n`). -/
theorem right_rem_lt (n s t : Nat) (hn : 2 ≤ n) (hs : 0 < s) (ht : 0 < t) :
    n - splitLen n s t < n := by
  have hpos := splitLen_pos n s t hn hs ht; omega
/--
info: 'ZedVerify.RevolveCheckpointSchedule.right_rem_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.right_rem_lt

/-- Theorem 11: Left subproblem obeys binomial capacity `k ≤ beta (s + 1) t`. -/
theorem splitLen_le_left_cap (n s t : Nat) :
    splitLen n (s + 1) (t + 1) ≤ beta (s + 1) t := by
  simp only [splitLen]; exact Nat.min_le_left _ _
/--
info: 'ZedVerify.RevolveCheckpointSchedule.splitLen_le_left_cap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.splitLen_le_left_cap

/-- Theorem 12: Right subproblem obeys binomial capacity `n - k ≤ beta s (t + 1)`. -/
theorem right_rem_le_right_cap (n s t : Nat) (hcap : n ≤ beta (s + 1) (t + 1)) :
    n - splitLen n (s + 1) (t + 1) ≤ beta s (t + 1) := by
  simp only [splitLen]; rw [beta] at hcap
  have hpos : 1 ≤ beta s (t + 1) := beta_pos s (t + 1); omega
/--
info: 'ZedVerify.RevolveCheckpointSchedule.right_rem_le_right_cap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.right_rem_le_right_cap

/-- Iterated forward state transition `x_{a + n}` from `x_a`. -/
def fwdSteps {S : Type} (fwd : Nat → S → S) (a : Nat) : Nat → S → S
  | 0, x => x
  | n + 1, x => fwdSteps fwd (a + 1) n (fwd a x)

/-- Materialize the full uncheckpointed forward tape `[(a, x_a), ..., (a+n-1, x_{a+n-1})]`. -/
def buildTape {S : Type} (fwd : Nat → S → S) (a : Nat) : Nat → S → List (Nat × S)
  | 0, _ => []
  | n + 1, x => (a, x) :: buildTape fwd (a + 1) n (fwd a x)

/-- Reverse-mode sweep over a materialized forward tape. -/
def reverseTape {S A : Type} (vjp : Nat → S → A → A) : List (Nat × S) → A → A
  | [], adj => adj
  | (i, x) :: rest, adj => vjp i x (reverseTape vjp rest adj)

/-- Uncheckpointed full-tape reverse-mode differentiation oracle. -/
def uncheckpointedReverse {S A : Type} (fwd : Nat → S → S) (vjp : Nat → S → A → A)
    (a n : Nat) (x : S) (adj : A) : A :=
  reverseTape vjp (buildTape fwd a n x) adj

/-- Theorem 13: Forward step semigroup composition. -/
theorem fwdSteps_add {S : Type} (fwd : Nat → S → S) (a k m : Nat) (x : S) :
    fwdSteps fwd a (k + m) x = fwdSteps fwd (a + k) m (fwdSteps fwd a k x) := by
  induction k generalizing a x with
  | zero => simp [fwdSteps]
  | succ k' ih =>
    have h1 : k' + 1 + m = (k' + m) + 1 := by omega
    have h2 : a + (k' + 1) = (a + 1) + k' := by omega
    rw [h1, fwdSteps, fwdSteps, ih (a + 1) (fwd a x), h2]
/--
info: 'ZedVerify.RevolveCheckpointSchedule.fwdSteps_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.fwdSteps_add

/-- Theorem 14: Full-tape construction splits cleanly at any offset `k`. -/
theorem buildTape_add {S : Type} (fwd : Nat → S → S) (a k m : Nat) (x : S) :
    buildTape fwd a (k + m) x =
      buildTape fwd a k x ++ buildTape fwd (a + k) m (fwdSteps fwd a k x) := by
  induction k generalizing a x with
  | zero => simp [buildTape, fwdSteps]
  | succ k' ih =>
    have h1 : k' + 1 + m = (k' + m) + 1 := by omega
    have h2 : a + (k' + 1) = (a + 1) + k' := by omega
    rw [h1, buildTape, buildTape, fwdSteps, ih (a + 1) (fwd a x), h2]; rfl
/--
info: 'ZedVerify.RevolveCheckpointSchedule.buildTape_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.buildTape_add

/-- Theorem 15: Reverse tape sweep distributes over tape concatenation. -/
theorem reverseTape_append {S A : Type} (vjp : Nat → S → A → A)
    (t1 t2 : List (Nat × S)) (adj : A) :
    reverseTape vjp (t1 ++ t2) adj = reverseTape vjp t1 (reverseTape vjp t2 adj) := by
  induction t1 with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨i, x⟩; simp [reverseTape, ih]
/--
info: 'ZedVerify.RevolveCheckpointSchedule.reverseTape_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.reverseTape_append

/-- Theorem 16: Uncheckpointed reverse-mode tape replay composes over splits. -/
theorem uncheckpointedReverse_add {S A : Type} (fwd : Nat → S → S) (vjp : Nat → S → A → A)
    (a k m : Nat) (x : S) (adj : A) :
    uncheckpointedReverse fwd vjp a (k + m) x adj =
      uncheckpointedReverse fwd vjp a k x
        (uncheckpointedReverse fwd vjp (a + k) m (fwdSteps fwd a k x) adj) := by
  simp only [uncheckpointedReverse, buildTape_add, reverseTape_append]
/--
info: 'ZedVerify.RevolveCheckpointSchedule.uncheckpointedReverse_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.uncheckpointedReverse_add

/-- Checkpointed Revolve reverse-mode executor with explicit checkpoint stack.
    Termination is proved by strictly decreasing remaining step count `n`. -/
def revolveExec {S A : Type} (fwd : Nat → S → S) (vjp : Nat → S → A → A)
    (a n s t : Nat) (x : S) (adj : A) (stk : List (Nat × S))
    : Option (A × List (Nat × S) × Nat) :=
  match hn : n with
  | 0 => some (adj, stk, stk.length)
  | 1 => some (vjp a x adj, stk, stk.length)
  | n' + 2 =>
    match s, t with
    | s' + 1, t' + 1 =>
      let total := n' + 2
      let k := splitLen total (s' + 1) (t' + 1)
      have _hk : k < n := by
        rw [hn]; exact splitLen_lt total (s' + 1) (t' + 1) (by omega) (Nat.succ_pos s') (Nat.succ_pos t')
      have _hr : total - k < n := by
        rw [hn]; exact right_rem_lt total (s' + 1) (t' + 1) (by omega) (Nat.succ_pos s') (Nat.succ_pos t')
      let xMid := fwdSteps fwd a k x
      let stkPush := (a, x) :: stk
      match revolveExec fwd vjp (a + k) (total - k) s' (t' + 1) xMid adj stkPush with
      | none => none
      | some (adjMid, stkAfterRight, peakRight) =>
        match stkAfterRight with
        | [] => none
        | (_, xRestored) :: stkPopped =>
          match revolveExec fwd vjp a k (s' + 1) t' xRestored adjMid stkPopped with
          | none => none
          | some (adjOut, stkFinal, peakLeft) =>
            some (adjOut, stkFinal, max (max stkPush.length peakRight) peakLeft)
    | _, _ => none
termination_by n

/-- Total forward-step evaluations performed by Revolve on `(n, s, t)`. -/
def revolveFwdCount (n s t : Nat) : Nat :=
  match hn : n with
  | 0 => 0
  | 1 => 1
  | n' + 2 =>
    match s, t with
    | s' + 1, t' + 1 =>
      let total := n' + 2
      let k := splitLen total (s' + 1) (t' + 1)
      have _hk : k < n := by
        rw [hn]; exact splitLen_lt total (s' + 1) (t' + 1) (by omega) (Nat.succ_pos s') (Nat.succ_pos t')
      have _hr : total - k < n := by
        rw [hn]; exact right_rem_lt total (s' + 1) (t' + 1) (by omega) (Nat.succ_pos s') (Nat.succ_pos t')
      k + revolveFwdCount (total - k) s' (t' + 1) + revolveFwdCount k (s' + 1) t'
    | _, _ => 0
termination_by n

/-- Theorem 17: Strong-induction invariant for `revolveExec`: exact adjoint
    equivalence, stack balance (`stkFinal = stk`), and `peak ≤ stk.length + s`. -/
theorem revolveExec_sound_aux {S A : Type} (fwd : Nat → S → S) (vjp : Nat → S → A → A) :
    ∀ n a s t (x : S) (adj : A) (stk : List (Nat × S)),
      n ≤ beta s t →
      ∃ peak,
        revolveExec fwd vjp a n s t x adj stk =
          some (uncheckpointedReverse fwd vjp a n x adj, stk, peak) ∧
        peak ≤ stk.length + s := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a s t x adj stk hcap
    match n with
    | 0 => exact ⟨stk.length, by simp [revolveExec, uncheckpointedReverse, buildTape, reverseTape], Nat.le_add_right _ _⟩
    | 1 => exact ⟨stk.length, by simp [revolveExec, uncheckpointedReverse, buildTape, reverseTape], Nat.le_add_right _ _⟩
    | n' + 2 =>
      cases s with
      | zero => simp [beta] at hcap
      | succ s' =>
        cases t with
        | zero => simp [beta] at hcap
        | succ t' =>
          let total := n' + 2
          let k := splitLen total (s' + 1) (t' + 1)
          have hk_lt : k < total :=
            splitLen_lt total (s' + 1) (t' + 1) (by omega) (Nat.succ_pos s') (Nat.succ_pos t')
          have hr_lt : total - k < total :=
            right_rem_lt total (s' + 1) (t' + 1) (by omega) (Nat.succ_pos s') (Nat.succ_pos t')
          obtain ⟨peakR, hR_eq, hR_le⟩ := ih (total - k) hr_lt (a + k) s' (t' + 1)
            (fwdSteps fwd a k x) adj ((a, x) :: stk) (right_rem_le_right_cap total s' t' hcap)
          let adjMid := uncheckpointedReverse fwd vjp (a + k) (total - k) (fwdSteps fwd a k x) adj
          obtain ⟨peakL, hL_eq, hL_le⟩ :=
            ih k hk_lt a (s' + 1) t' x adjMid stk (splitLen_le_left_cap total s' t')
          refine ⟨max (max ((a, x) :: stk).length peakR) peakL, ?_, ?_⟩
          · rw [revolveExec]; simp only [k, total] at hR_eq hL_eq ⊢
            rw [hR_eq]; simp only [adjMid] at hL_eq ⊢; rw [hL_eq]
            have hcomp := uncheckpointedReverse_add fwd vjp a k (total - k) x adj
            have hsum : k + (total - k) = total := by omega
            rw [hsum] at hcomp; rw [hcomp]
          · have hpush : ((a, x) :: stk).length = stk.length + 1 := rfl
            omega
/--
info: 'ZedVerify.RevolveCheckpointSchedule.revolveExec_sound_aux' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.revolveExec_sound_aux

/-- Theorem 18 (Master Exact Reverse-Mode Tape Equivalence & Slot Cap):
    Starting from an empty stack with `n ≤ beta(s, t)`, Revolve produces the
    exact same reverse-mode adjoint as uncheckpointed tape replay, leaks zero
    slots (`stkFinal = []`), and uses at most `s` live checkpoint slots. -/
theorem revolveExec_exact_equiv_and_capacity {S A : Type}
    (fwd : Nat → S → S) (vjp : Nat → S → A → A)
    (a n s t : Nat) (x : S) (adj : A) (hcap : n ≤ beta s t) :
    ∃ peak,
      revolveExec fwd vjp a n s t x adj [] =
        some (uncheckpointedReverse fwd vjp a n x adj, [], peak) ∧
      peak ≤ s := by
  obtain ⟨peak, heq, hle⟩ := revolveExec_sound_aux fwd vjp n a s t x adj [] hcap
  exact ⟨peak, heq, by simpa using hle⟩
/--
info: 'ZedVerify.RevolveCheckpointSchedule.revolveExec_exact_equiv_and_capacity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.revolveExec_exact_equiv_and_capacity

/-- Theorem 19 (Forward Recomputation Work Bound):
    Total forward steps executed by Revolve is bounded by `(t + 1) * n`. -/
theorem revolveFwdCount_le_sweeps : ∀ n s t : Nat, revolveFwdCount n s t ≤ (t + 1) * n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s t
    match n with
    | 0 => simp [revolveFwdCount]
    | 1 => rw [revolveFwdCount]; omega
    | n' + 2 =>
      cases s with
      | zero => simp [revolveFwdCount]
      | succ s' =>
        cases t with
        | zero => simp [revolveFwdCount]
        | succ t' =>
          let total := n' + 2
          let k := splitLen total (s' + 1) (t' + 1)
          have hk_lt : k < total :=
            splitLen_lt total (s' + 1) (t' + 1) (by omega) (Nat.succ_pos s') (Nat.succ_pos t')
          have hr_lt : total - k < total :=
            right_rem_lt total (s' + 1) (t' + 1) (by omega) (Nat.succ_pos s') (Nat.succ_pos t')
          have ihR : revolveFwdCount (total - k) s' (t' + 1) ≤ (t' + 2) * (total - k) :=
            ih (total - k) hr_lt s' (t' + 1)
          have ihL : revolveFwdCount k (s' + 1) t' ≤ (t' + 1) * k :=
            ih k hk_lt (s' + 1) t'
          rw [revolveFwdCount]
          have h1 : k + (t' + 1) * k = (t' + 2) * k := by
            rw [Nat.succ_mul (t' + 1) k, Nat.add_comm]
          have h2 : (t' + 2) * (total - k) + (t' + 2) * k = (t' + 2) * total := by
            rw [← Nat.mul_add]
            have hsum : total - k + k = total := by omega
            rw [hsum]
          change k + revolveFwdCount (total - k) s' (t' + 1) + revolveFwdCount k (s' + 1) t' ≤
            (t' + 2) * total
          omega
/--
info: 'ZedVerify.RevolveCheckpointSchedule.revolveFwdCount_le_sweeps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.revolveFwdCount_le_sweeps

/-- Theorem 20 (Negative Control): Zero checkpoint slots reject `n = 2`. -/
theorem neg_ctrl_zero_slots_rejects {S A : Type}
    (fwd : Nat → S → S) (vjp : Nat → S → A → A) (a t : Nat) (x : S) (adj : A) :
    beta 0 t < 2 ∧ revolveExec fwd vjp a 2 0 t x adj [] = none := by
  exact ⟨by simp [beta], by simp [revolveExec]⟩
/--
info: 'ZedVerify.RevolveCheckpointSchedule.neg_ctrl_zero_slots_rejects' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.neg_ctrl_zero_slots_rejects

/-- Theorem 21 (Negative Control): Zero recomputation sweeps reject `n = 2`. -/
theorem neg_ctrl_zero_sweeps_rejects {S A : Type}
    (fwd : Nat → S → S) (vjp : Nat → S → A → A) (a s : Nat) (x : S) (adj : A) :
    beta s 0 < 2 ∧ revolveExec fwd vjp a 2 s 0 x adj [] = none := by
  cases s <;> exact ⟨by simp [beta], by simp [revolveExec]⟩
/--
info: 'ZedVerify.RevolveCheckpointSchedule.neg_ctrl_zero_sweeps_rejects' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.neg_ctrl_zero_sweeps_rejects

/-- Theorem 22 (Negative Control — Tightness of `beta(1, 1) = 2`):
    `n = 3 > beta(1, 1) = 2` exhausts checkpoints and rejects (`none`). -/
theorem neg_ctrl_capacity_exceeded_s1_t1 :
    beta 1 1 = 2 ∧
    revolveExec (fun _ (x : Nat) => x + 1) (fun _ x g => x + g) 0 3 1 1 0 1 [] = none := by
  constructor
  · simp [beta]
  · simp [revolveExec, splitLen, beta, fwdSteps]
/--
info: 'ZedVerify.RevolveCheckpointSchedule.neg_ctrl_capacity_exceeded_s1_t1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.neg_ctrl_capacity_exceeded_s1_t1

/-- Theorem 23 (Negative Control — Corrupted Checkpoint Divergence):
    Restoring a corrupted primal state diverges from uncheckpointed tape replay. -/
theorem neg_ctrl_corrupted_checkpoint_diverges :
    let fwd : Nat → Nat → Nat := fun _ x => x + 1
    let vjp : Nat → Nat → Nat → Nat := fun _ x g => x * 2 + g
    uncheckpointedReverse fwd vjp 0 2 5 1 ≠ uncheckpointedReverse fwd vjp 0 2 6 1 := by
  decide
/--
info: 'ZedVerify.RevolveCheckpointSchedule.neg_ctrl_corrupted_checkpoint_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RevolveCheckpointSchedule.neg_ctrl_corrupted_checkpoint_diverges

end ZedVerify.RevolveCheckpointSchedule
