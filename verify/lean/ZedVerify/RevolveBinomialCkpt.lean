/-
  ZedVerify.RevolveBinomialCkpt — Machine-checked Lean 4 (`--trust=0`) soundness
  proof of Griewank-Walther Revolve binomial checkpointing for ZedPL reverse-mode
  automatic differentiation (`vjp`/`grad`):
  * Recursive binomial capacity `revolveBeta (snaps reps : Nat) : Nat` with
    positivity, symmetry, monotonicity in `snaps` and `reps`, Pascal's binomial
    recurrence `C(snaps + reps, snaps)`, and exact values for small `(s, t)`.
  * Deterministic forward step `fwd : State -> State`, reverse VJP step
    `rev : State -> Adj -> Adj`, uncheckpointed full-tape pass `fullTapeRev`,
    and checkpointed divide-and-conquer pass `revolveRev` with slot budget `s`.
  * Master theorem `revolveRev_equiv_fullTapeRev`: bit-identical final adjoint to
    `fullTapeRev`, peak active checkpoints `<= snaps`, zero leaked slots, and
    forward recomputation bound `<= reps * steps`.
  * Fail-closed overflow rejection and concrete negative controls.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.RevolveBinomialCkpt

/-! ## Section 1: Binomial Capacity `revolveBeta` & Pascal Recurrence -/

/-- Griewank-Walther binomial capacity `revolveBeta snaps reps`: max reversible
    steps with `snaps` checkpoint slots and `reps` recomputation sweeps. -/
def revolveBeta (snaps reps : Nat) : Nat :=
  match snaps, reps with
  | 0, _ => 1
  | _, 0 => 1
  | s + 1, t + 1 => revolveBeta s (t + 1) + revolveBeta (s + 1) t

/-- Standard Pascal binomial coefficient `C(n, k)`. -/
def pascalBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => pascalBinom n k + pascalBinom n (k + 1)

/-- Theorem 1: `1 <= revolveBeta s t` for all `s, t`. -/
theorem revolveBeta_pos : ∀ s t : Nat, 1 ≤ revolveBeta s t
  | 0, _ => by simp [revolveBeta]
  | _ + 1, 0 => by simp [revolveBeta]
  | s + 1, t + 1 => by
    rw [revolveBeta]
    exact Nat.le_trans (revolveBeta_pos s (t + 1)) (Nat.le_add_right _ _)
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveBeta_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveBeta_pos

/-- Theorem 2: Symmetry `revolveBeta s t = revolveBeta t s`. -/
theorem revolveBeta_symm : ∀ s t : Nat, revolveBeta s t = revolveBeta t s
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [revolveBeta]
  | _ + 1, 0 => by simp [revolveBeta]
  | s + 1, t + 1 => by
    rw [revolveBeta, revolveBeta, revolveBeta_symm s (t + 1), revolveBeta_symm (s + 1) t,
      Nat.add_comm]
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveBeta_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveBeta_symm

/-- Theorem 3: Monotonicity of `revolveBeta` in checkpoint slots `snaps`. -/
theorem revolveBeta_mono_snaps (s1 s2 t : Nat) (h : s1 ≤ s2) :
    revolveBeta s1 t ≤ revolveBeta s2 t := by
  have hstep : ∀ s, revolveBeta s t ≤ revolveBeta (s + 1) t := by
    intro s
    cases t with
    | zero => cases s <;> simp [revolveBeta]
    | succ t' => rw [revolveBeta]; exact Nat.le_add_right _ _
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (hstep m)
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveBeta_mono_snaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveBeta_mono_snaps

/-- Theorem 4: Monotonicity of `revolveBeta` in recomputation budget `reps`. -/
theorem revolveBeta_mono_reps (s t1 t2 : Nat) (h : t1 ≤ t2) :
    revolveBeta s t1 ≤ revolveBeta s t2 := by
  rw [revolveBeta_symm s t1, revolveBeta_symm s t2]
  exact revolveBeta_mono_snaps t1 t2 s h
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveBeta_mono_reps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveBeta_mono_reps

/-- Theorem 5: Exact binomial identity `revolveBeta s t = C(s + t, s)`. -/
theorem revolveBeta_eq_pascalBinom : ∀ s t : Nat, revolveBeta s t = pascalBinom (s + t) s
  | 0, _ => by simp [revolveBeta, pascalBinom]
  | s + 1, 0 => by
    have hgt : ∀ n k, n < k → pascalBinom n k = 0 := by
      intro n; induction n with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ n' ih =>
        intro k hk; cases k with
        | zero => omega
        | succ k' => simp [pascalBinom, ih k' (by omega), ih (k' + 1) (by omega)]
    have hself : ∀ n, pascalBinom n n = 1 := by
      intro n; induction n with
      | zero => rfl
      | succ n' ih => rw [pascalBinom, ih, hgt n' (n' + 1) (Nat.lt_succ_self n')]
    simp [revolveBeta, hself]
  | s + 1, t + 1 => by
    have h1 := revolveBeta_eq_pascalBinom s (t + 1)
    have h2 := revolveBeta_eq_pascalBinom (s + 1) t
    have hsum1 : s + 1 + (t + 1) = (s + (t + 1)) + 1 := by omega
    have hsum2 : s + 1 + t = s + (t + 1) := by omega
    rw [revolveBeta, h1, h2, hsum1, hsum2, pascalBinom]
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveBeta_eq_pascalBinom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveBeta_eq_pascalBinom

/-- Theorem 6: `revolveBeta` matches Pascal's binomial recurrence and exact
    closed values for small `(s, t)`. -/
theorem revolveBeta_pascal_recurrence (s t : Nat) :
    revolveBeta (s + 1) (t + 1) =
      pascalBinom (s + t + 1) s + pascalBinom (s + t + 1) (s + 1) ∧
    revolveBeta s t = pascalBinom (s + t) s ∧
    revolveBeta 0 0 = 1 ∧ revolveBeta 1 1 = 2 ∧
    revolveBeta 1 2 = 3 ∧ revolveBeta 2 1 = 3 ∧
    revolveBeta 2 2 = 6 ∧ revolveBeta 2 3 = 10 ∧
    revolveBeta 3 2 = 10 ∧ revolveBeta 3 3 = 20 ∧
    revolveBeta 3 4 = 35 := by
  have hrec : revolveBeta (s + 1) (t + 1) =
      pascalBinom (s + t + 1) s + pascalBinom (s + t + 1) (s + 1) := by
    rw [revolveBeta, revolveBeta_eq_pascalBinom s (t + 1), revolveBeta_eq_pascalBinom (s + 1) t]
    have h1 : s + (t + 1) = s + t + 1 := by omega
    have h2 : s + 1 + t = s + t + 1 := by omega
    rw [h1, h2]
  refine ⟨hrec, revolveBeta_eq_pascalBinom s t, ?_⟩
  simp only [revolveBeta_eq_pascalBinom]
  decide
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveBeta_pascal_recurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveBeta_pascal_recurrence

/-! ## Section 2: Revolve Split Index & Subproblem Capacity Invariants -/

/-- Griewank-Walther split length `k` partitioning `steps >= 2` into left
    `[0, k)` with `(snaps, reps - 1)` and right `[k, steps)` with `(snaps - 1, reps)`. -/
def revolveSplit (steps snaps reps : Nat) : Nat :=
  match snaps, reps with
  | _ + 1, t' + 1 => min (revolveBeta snaps t') (steps - 1)
  | _, _ => 0

/-- Theorem 7: For `steps >= 2`, `revolveSplit` produces strictly smaller
    nonempty left and right subproblems. -/
theorem revolveSplit_bounds (steps s t : Nat) (hsteps : 2 ≤ steps) :
    1 ≤ revolveSplit steps (s + 1) (t + 1) ∧
    revolveSplit steps (s + 1) (t + 1) < steps ∧
    steps - revolveSplit steps (s + 1) (t + 1) < steps := by
  simp only [revolveSplit]
  have hpos : 1 ≤ revolveBeta (s + 1) t := revolveBeta_pos (s + 1) t
  have hge : 1 ≤ min (revolveBeta (s + 1) t) (steps - 1) := Nat.le_min.mpr ⟨hpos, by omega⟩
  have hle : min (revolveBeta (s + 1) t) (steps - 1) ≤ steps - 1 := Nat.min_le_right _ _
  exact ⟨hge, by omega, by omega⟩
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveSplit_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveSplit_bounds

/-- Theorem 8: Under `steps <= revolveBeta (s + 1) (t + 1)`, both left and right
    subproblems obey their respective binomial capacities. -/
theorem revolveSplit_cap (steps s t : Nat) (hcap : steps ≤ revolveBeta (s + 1) (t + 1)) :
    revolveSplit steps (s + 1) (t + 1) ≤ revolveBeta (s + 1) t ∧
    steps - revolveSplit steps (s + 1) (t + 1) ≤ revolveBeta s (t + 1) := by
  simp only [revolveSplit]
  rw [revolveBeta] at hcap
  have hpos : 1 ≤ revolveBeta s (t + 1) := revolveBeta_pos s (t + 1)
  exact ⟨Nat.min_le_left _ _, by omega⟩
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveSplit_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveSplit_cap

/-- Theorem 9: If `steps` overflows `revolveBeta (s + 1) (t + 1)`, the right
    subproblem strictly overflows `revolveBeta s (t + 1)`. -/
theorem revolveSplit_overflow_right (steps s t : Nat)
    (hov : revolveBeta (s + 1) (t + 1) < steps) :
    revolveBeta s (t + 1) < steps - revolveSplit steps (s + 1) (t + 1) := by
  simp only [revolveSplit]
  rw [revolveBeta] at hov
  have hpos : 1 ≤ revolveBeta s (t + 1) := revolveBeta_pos s (t + 1)
  omega
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveSplit_overflow_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveSplit_overflow_right

/-! ## Section 3: Deterministic Forward Step, Reverse VJP & Full-Tape Oracle -/

/-- Deterministic `n`-step forward primal iteration `fwd^n(x)`. -/
def fwdIter {State : Type} (fwd : State → State) : Nat → State → State
  | 0, x => x
  | n + 1, x => fwdIter fwd n (fwd x)

/-- Uncheckpointed full forward tape recording `[x_0, ..., x_{n-1}]`. -/
def buildFullTape {State : Type} (fwd : State → State) : Nat → State → List State
  | 0, _ => []
  | n + 1, x => x :: buildFullTape fwd n (fwd x)

/-- Reverse VJP sweep over a recorded forward tape (last-to-first). -/
def revOverTape {State Adj : Type} (rev : State → Adj → Adj) : List State → Adj → Adj
  | [], adj => adj
  | x :: rest, adj => rev x (revOverTape rev rest adj)

/-- Uncheckpointed full-tape reverse-mode AD pass (`vjp`/`grad` oracle). -/
def fullTapeRev {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj)
    (steps : Nat) (x0 : State) (adj0 : Adj) : Adj :=
  revOverTape rev (buildFullTape fwd steps x0) adj0

/-- Theorem 10: Forward primal iteration satisfies semigroup composition. -/
theorem fwdIter_add {State : Type} (fwd : State → State) (k m : Nat) (x : State) :
    fwdIter fwd (k + m) x = fwdIter fwd m (fwdIter fwd k x) := by
  induction k generalizing x with
  | zero => simp [fwdIter]
  | succ k' ih =>
    have h1 : k' + 1 + m = (k' + m) + 1 := by omega
    rw [h1, fwdIter, fwdIter, ih (fwd x)]
/-- info: 'ZedVerify.RevolveBinomialCkpt.fwdIter_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.fwdIter_add

/-- Theorem 11: Full forward tape splits at any step `k` and has length `k`. -/
theorem buildFullTape_add {State : Type} (fwd : State → State) (k m : Nat) (x : State) :
    buildFullTape fwd (k + m) x =
      buildFullTape fwd k x ++ buildFullTape fwd m (fwdIter fwd k x) ∧
    (buildFullTape fwd k x).length = k := by
  induction k generalizing x with
  | zero => simp [buildFullTape, fwdIter]
  | succ k' ih =>
    have h1 : k' + 1 + m = (k' + m) + 1 := by omega
    obtain ⟨hadd, hlen⟩ := ih (fwd x)
    exact ⟨by rw [h1, buildFullTape, buildFullTape, fwdIter, hadd]; rfl,
      by simp [buildFullTape, hlen]⟩
/-- info: 'ZedVerify.RevolveBinomialCkpt.buildFullTape_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.buildFullTape_add

/-- Theorem 12: Reverse VJP sweep distributes over tape concatenation. -/
theorem revOverTape_append {State Adj : Type} (rev : State → Adj → Adj)
    (t1 t2 : List State) (adj : Adj) :
    revOverTape rev (t1 ++ t2) adj = revOverTape rev t1 (revOverTape rev t2 adj) := by
  induction t1 with
  | nil => rfl
  | cons x rest ih => simp [revOverTape, ih]
/-- info: 'ZedVerify.RevolveBinomialCkpt.revOverTape_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revOverTape_append

/-- Theorem 13: Uncheckpointed `fullTapeRev` decomposes cleanly at any split `k`. -/
theorem fullTapeRev_split {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj)
    (k m : Nat) (x : State) (adj : Adj) :
    fullTapeRev fwd rev (k + m) x adj =
      fullTapeRev fwd rev k x (fullTapeRev fwd rev m (fwdIter fwd k x) adj) := by
  simp only [fullTapeRev, (buildFullTape_add fwd k m x).1, revOverTape_append]
/-- info: 'ZedVerify.RevolveBinomialCkpt.fullTapeRev_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.fullTapeRev_split

/-! ## Section 4: Checkpointed Revolve Reverse Pass & Exact Equivalence -/

/-- Execution trace of the checkpointed Revolve reverse pass: final adjoint,
    post-pass checkpoint stack, peak active slots, and recomputation steps. -/
structure RevolveTrace (State Adj : Type) where
  adj : Adj
  ckpts : List State
  peakSlots : Nat
  recompSteps : Nat
  deriving Repr, DecidableEq

/-- Stack-threaded Revolve divide-and-conquer reverse pass (`termination_by steps`). -/
def revolveRevAux {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj)
    (steps snaps reps : Nat) (x : State) (adj : Adj) (ckpts : List State)
    : Option (RevolveTrace State Adj) :=
  match hs : steps with
  | 0 => some ⟨adj, ckpts, ckpts.length, 0⟩
  | 1 => some ⟨rev x adj, ckpts, ckpts.length, 0⟩
  | n' + 2 =>
    match snaps, reps with
    | s' + 1, t' + 1 =>
      let total := n' + 2
      let k := revolveSplit total (s' + 1) (t' + 1)
      have _hk : k < steps := by rw [hs]; exact (revolveSplit_bounds total s' t' (by omega)).2.1
      have _hr : total - k < steps := by rw [hs]; exact (revolveSplit_bounds total s' t' (by omega)).2.2
      let ckptsPush := x :: ckpts
      match revolveRevAux fwd rev (total - k) s' (t' + 1) (fwdIter fwd k x) adj ckptsPush with
      | none => none
      | some trR =>
        match trR.ckpts with
        | [] => none
        | xRestored :: ckptsPop =>
          match revolveRevAux fwd rev k (s' + 1) t' xRestored trR.adj ckptsPop with
          | none => none
          | some trL =>
            some ⟨trL.adj, trL.ckpts, max (max ckptsPush.length trR.peakSlots) trL.peakSlots,
              k + trR.recompSteps + trL.recompSteps⟩
    | _, _ => none
termination_by steps

/-- Top-level checkpointed Revolve reverse pass with empty initial store and budget `snaps`. -/
def revolveRev {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj)
    (steps snaps reps : Nat) (x0 : State) (adj0 : Adj)
    : Option (RevolveTrace State Adj) :=
  revolveRevAux fwd rev steps snaps reps x0 adj0 []

/-- Theorem 14: Strong-induction invariant for `revolveRevAux`: exact adjoint
    equivalence, stack balance, active slot bound `<= ckpts.length + snaps`,
    and recomputation bound `<= reps * steps`. -/
theorem revolveRevAux_sound {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj) :
    ∀ steps snaps reps (x : State) (adj : Adj) (ckpts : List State),
      steps ≤ revolveBeta snaps reps →
      ∃ tr : RevolveTrace State Adj,
        revolveRevAux fwd rev steps snaps reps x adj ckpts = some tr ∧
        tr.adj = fullTapeRev fwd rev steps x adj ∧
        tr.peakSlots ≤ ckpts.length + snaps ∧
        tr.ckpts = ckpts ∧
        tr.recompSteps ≤ reps * steps := by
  intro steps
  induction steps using Nat.strongRecOn with
  | ind steps ih =>
    intro snaps reps x adj ckpts hcap
    match steps with
    | 0 => exact ⟨⟨adj, ckpts, ckpts.length, 0⟩, by simp [revolveRevAux], rfl,
        Nat.le_add_right _ _, rfl, Nat.zero_le _⟩
    | 1 => exact ⟨⟨rev x adj, ckpts, ckpts.length, 0⟩, by simp [revolveRevAux], rfl,
        Nat.le_add_right _ _, rfl, Nat.zero_le _⟩
    | n' + 2 =>
      cases snaps with
      | zero => simp [revolveBeta] at hcap
      | succ s' =>
        cases reps with
        | zero => simp [revolveBeta] at hcap
        | succ t' =>
          let total := n' + 2
          let k := revolveSplit total (s' + 1) (t' + 1)
          have hbd := revolveSplit_bounds total s' t' (by omega)
          have hcaps := revolveSplit_cap total s' t' hcap
          obtain ⟨trR, hR_eq, hR_adj, hR_peak, hR_stk, hR_rec⟩ :=
            ih (total - k) hbd.2.2 s' (t' + 1) (fwdIter fwd k x) adj (x :: ckpts) hcaps.2
          obtain ⟨trL, hL_eq, hL_adj, hL_peak, hL_stk, hL_rec⟩ :=
            ih k hbd.2.1 (s' + 1) t' x trR.adj ckpts hcaps.1
          refine ⟨⟨trL.adj, trL.ckpts, max (max (x :: ckpts).length trR.peakSlots) trL.peakSlots,
            k + trR.recompSteps + trL.recompSteps⟩, ?_, ?_, ?_, hL_stk, ?_⟩
          · rw [revolveRevAux]; simp only [k, total] at hR_eq hL_eq ⊢
            rw [hR_eq]; dsimp only; rw [hR_stk]; dsimp only; rw [hL_eq]
          · dsimp only; rw [hL_adj, hR_adj]
            have hcomp := fullTapeRev_split fwd rev k (total - k) x adj
            have hsum : k + (total - k) = total := by omega
            rw [hsum] at hcomp; exact hcomp.symm
          · dsimp only
            have hpush : (x :: ckpts).length = ckpts.length + 1 := rfl
            omega
          · change k + trR.recompSteps + trL.recompSteps ≤ (t' + 1) * total
            have hsum : total - k + k = total := by omega
            have hmul : (t' + 1) * (total - k) + (t' + 1) * k = (t' + 1) * total := by
              rw [← Nat.mul_add, hsum]
            have hleft : k + t' * k = (t' + 1) * k := by rw [Nat.succ_mul t' k, Nat.add_comm]
            omega
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveRevAux_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveRevAux_sound

/-- Theorem 15 (Master Soundness): For any deterministic `fwd`/`rev`, when
    `steps <= revolveBeta snaps reps`, `revolveRev` produces a bit-identical
    final adjoint to `fullTapeRev` using `<= snaps` active checkpoint slots,
    zero leaked slots, and `<= reps * steps` forward recomputations. -/
theorem revolveRev_equiv_fullTapeRev {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj)
    (steps snaps reps : Nat) (x0 : State) (adj0 : Adj)
    (hcap : steps ≤ revolveBeta snaps reps) :
    ∃ tr : RevolveTrace State Adj,
      revolveRev fwd rev steps snaps reps x0 adj0 = some tr ∧
      tr.adj = fullTapeRev fwd rev steps x0 adj0 ∧
      tr.peakSlots ≤ snaps ∧
      tr.ckpts = [] ∧
      tr.recompSteps ≤ reps * steps := by
  obtain ⟨tr, heq, hadj, hpeak, hstk, hrec⟩ :=
    revolveRevAux_sound fwd rev steps snaps reps x0 adj0 [] hcap
  exact ⟨tr, heq, hadj, by simpa using hpeak, hstk, hrec⟩
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveRev_equiv_fullTapeRev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveRev_equiv_fullTapeRev

/-- Theorem 16 (Fail-Closed Overflow): Any `steps > revolveBeta snaps reps`
    causes `revolveRevAux` to reject fail-closed (`none`). -/
theorem revolveRevAux_overflow_none {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj) :
    ∀ steps snaps reps (x : State) (adj : Adj) (ckpts : List State),
      revolveBeta snaps reps < steps →
      revolveRevAux fwd rev steps snaps reps x adj ckpts = none := by
  intro steps
  induction steps using Nat.strongRecOn with
  | ind steps ih =>
    intro snaps reps x adj ckpts hov
    match steps with
    | 0 => exact absurd hov (Nat.not_lt_zero _)
    | 1 => have hpos := revolveBeta_pos snaps reps; omega
    | n' + 2 =>
      cases snaps with
      | zero => simp [revolveRevAux]
      | succ s' =>
        cases reps with
        | zero => simp [revolveRevAux]
        | succ t' =>
          let total := n' + 2
          let k := revolveSplit total (s' + 1) (t' + 1)
          have hr_lt : total - k < total := (revolveSplit_bounds total s' t' (by omega)).2.2
          have hr_ov := revolveSplit_overflow_right total s' t' hov
          have hR := ih (total - k) hr_lt s' (t' + 1) (fwdIter fwd k x) adj (x :: ckpts) hr_ov
          rw [revolveRevAux]; simp only [k, total] at hR ⊢; rw [hR]
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveRevAux_overflow_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveRevAux_overflow_none

/-- Theorem 17: Top-level `revolveRev` rejects fail-closed on capacity overflow. -/
theorem revolveRev_overflow_none {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj)
    (steps snaps reps : Nat) (x0 : State) (adj0 : Adj)
    (hov : revolveBeta snaps reps < steps) :
    revolveRev fwd rev steps snaps reps x0 adj0 = none :=
  revolveRevAux_overflow_none fwd rev steps snaps reps x0 adj0 [] hov
/-- info: 'ZedVerify.RevolveBinomialCkpt.revolveRev_overflow_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.revolveRev_overflow_none

/-! ## Section 5: Fail-Closed Negative Controls -/

/-- Buggy divide-and-conquer split that drops the exact `fwdIter fwd k x0`
    split-state guard and passes an arbitrary split state `xMidBad`. -/
def buggySplitRev {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj)
    (k m : Nat) (x0 xMidBad : State) (adj0 : Adj) : Adj :=
  fullTapeRev fwd rev k x0 (fullTapeRev fwd rev m xMidBad adj0)

/-- Theorem 18 (Negative Control 1): With `snaps = 0`, capacity is fixed at `1`
    for all `reps`, so any `steps >= 2` exceeds single-step capacity and
    `revolveRev` rejects fail-closed (`none`). -/
theorem neg_ctrl_zero_snaps_exceeds_single_step {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj)
    (steps reps : Nat) (x0 : State) (adj0 : Adj) (hsteps : 2 ≤ steps) :
    revolveBeta 0 reps = 1 ∧
    revolveBeta 0 reps < steps ∧
    revolveRev fwd rev steps 0 reps x0 adj0 = none := by
  have hb : revolveBeta 0 reps = 1 := by simp [revolveBeta]
  have hlt : revolveBeta 0 reps < steps := by omega
  exact ⟨hb, hlt, revolveRev_overflow_none fwd rev steps 0 reps x0 adj0 hlt⟩
/-- info: 'ZedVerify.RevolveBinomialCkpt.neg_ctrl_zero_snaps_exceeds_single_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.neg_ctrl_zero_snaps_exceeds_single_step

/-- Theorem 19 (Negative Control 2): Dropping the exact split-state advance
    guard (`xMid = fwdIter fwd k x0`) and passing an off-by-one split state
    causes the reverse adjoint to strictly diverge from `fullTapeRev`. -/
theorem neg_ctrl_wrong_split_state_diverges :
    let fwd : Nat → Nat := (· + 1)
    let rev : Nat → Nat → Nat := fun x g => x * g + 1
    let xMidGood := fwdIter fwd 2 2
    let xMidBad := fwdIter fwd 1 2
    xMidBad ≠ xMidGood ∧
    buggySplitRev fwd rev 2 2 2 xMidGood 1 = fullTapeRev fwd rev 4 2 1 ∧
    buggySplitRev fwd rev 2 2 2 xMidBad 1 ≠ fullTapeRev fwd rev 4 2 1 := by
  decide
/-- info: 'ZedVerify.RevolveBinomialCkpt.neg_ctrl_wrong_split_state_diverges' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.neg_ctrl_wrong_split_state_diverges

/-- Theorem 20 (Negative Control 3): Zero recomputation budget (`reps = 0`)
    caps reversible steps at `1` and rejects any `steps >= 2` fail-closed. -/
theorem neg_ctrl_zero_reps_exceeds_single_step {State Adj : Type}
    (fwd : State → State) (rev : State → Adj → Adj)
    (steps snaps : Nat) (x0 : State) (adj0 : Adj) (hsteps : 2 ≤ steps) :
    revolveBeta snaps 0 = 1 ∧
    revolveBeta snaps 0 < steps ∧
    revolveRev fwd rev steps snaps 0 x0 adj0 = none := by
  have hb : revolveBeta snaps 0 = 1 := by cases snaps <;> simp [revolveBeta]
  have hlt : revolveBeta snaps 0 < steps := by omega
  exact ⟨hb, hlt, revolveRev_overflow_none fwd rev steps snaps 0 x0 adj0 hlt⟩
/-- info: 'ZedVerify.RevolveBinomialCkpt.neg_ctrl_zero_reps_exceeds_single_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.neg_ctrl_zero_reps_exceeds_single_step

/-- Theorem 21 (Negative Control 4 — Tight Boundary at `revolveBeta 1 1 = 2`):
    `steps = 2` matches `fullTapeRev` using `<= 1` checkpoint slot, whereas
    `steps = 3` overflows capacity and is rejected fail-closed (`none`). -/
theorem neg_ctrl_tight_capacity_s1_t1 :
    let fwd : Nat → Nat := (· + 1)
    let rev : Nat → Nat → Nat := fun x g => x * g + 1
    revolveBeta 1 1 = 2 ∧
    (∃ tr, revolveRev fwd rev 2 1 1 2 1 = some tr ∧
      tr.adj = fullTapeRev fwd rev 2 2 1 ∧ tr.peakSlots ≤ 1) ∧
    revolveRev fwd rev 3 1 1 2 1 = none := by
  have hb : revolveBeta 1 1 = 2 := by rw [revolveBeta_eq_pascalBinom]; decide
  refine ⟨hb, ?_, ?_⟩
  · obtain ⟨tr, h1, h2, h3, _, _⟩ :=
      revolveRev_equiv_fullTapeRev (· + 1) (fun x g => x * g + 1) 2 1 1 2 1 (by omega)
    exact ⟨tr, h1, h2, h3⟩
  · exact revolveRev_overflow_none (· + 1) (fun x g => x * g + 1) 3 1 1 2 1 (by omega)
/-- info: 'ZedVerify.RevolveBinomialCkpt.neg_ctrl_tight_capacity_s1_t1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RevolveBinomialCkpt.neg_ctrl_tight_capacity_s1_t1

end ZedVerify.RevolveBinomialCkpt
