/-
  Formal Zero-Trust Lean 4 Soundness Proof for `DbspPlanHandle`
  (`crates/zed-rt/src/dbsp_plan*.rs` and `zed/selfhost/rt/dbsp_plan*.zed`):
    1. Two-phase `prepare` / `commit` / `rollback` atomicity & phase discipline:
       - `prepare` + `rollback` (or cooperative abort / operator failure) leaves
         committed Z-set state and epoch bit-identical to the prior commit.
       - `prepare` + `commit` applies exact staged deltas and advances epoch by 1.
    2. Bilinear `AltNeu` incremental join equivalence over arbitrary integer-weighted
       Z-sets:
         `da * b + (a + da) * db = (a + da) * (b + db) - a * b`
       plus keyed equijoin equivalence and empty-delta zero-work bypass.
    3. Multi-wave Z-set stream integration & differentiation:
         `I(D(s)) = s`, `D(I(s)) = s`, linearity, and multi-wave incremental join
         `I(AltNeu(da, db)) = I(da) * I(db)` and `D(a * b) = AltNeu(D(a), D(b))`.
    4. Fail-closed negative controls (missing `da * db`, double-counted `da * db`,
       phase violations, rollback non-application).

  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.DbspPlanTwoPhase

/-! ## 1. Integer-Weighted Z-Set Algebra -/

/-- Arbitrary integer-weighted Z-set over domain `K`. -/
abbrev ZSet (K : Type) := K → Int

/-- Empty Z-set (zero weight everywhere). -/
def zZero {K : Type} : ZSet K := fun _ => 0

/-- Pointwise Z-set addition `a + b`. -/
def zAdd {K : Type} (a b : ZSet K) : ZSet K := fun k => a k + b k

/-- Pointwise Z-set additive inverse `-a`. -/
def zNeg {K : Type} (a : ZSet K) : ZSet K := fun k => -a k

/-- Pointwise Z-set subtraction `a - b`. -/
def zSub {K : Type} (a b : ZSet K) : ZSet K := fun k => a k - b k

/-- Pointwise Z-set bilinear product `a * b`. -/
def zMul {K : Type} (a b : ZSet K) : ZSet K := fun k => a k * b k

/-- Keyed equijoin product on `(k, l, r)` matching `ZArrangement::stream_join`. -/
def zEquijoin {K L R : Type} (A : K → L → Int) (B : K → R → Int) : K → L → R → Int :=
  fun k l r => A k l * B k r

theorem zAdd_zero_right {K : Type} (a : ZSet K) : zAdd a zZero = a := by
  funext k
  simp [zAdd, zZero]

/--
info: 'ZedVerify.DbspPlanTwoPhase.zAdd_zero_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.zAdd_zero_right

theorem zAdd_zero_left {K : Type} (a : ZSet K) : zAdd zZero a = a := by
  funext k
  simp [zAdd, zZero]

/--
info: 'ZedVerify.DbspPlanTwoPhase.zAdd_zero_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.zAdd_zero_left

theorem zAdd_comm {K : Type} (a b : ZSet K) : zAdd a b = zAdd b a := by
  funext k
  simp only [zAdd]
  omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.zAdd_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.zAdd_comm

theorem zAdd_assoc {K : Type} (a b c : ZSet K) :
    zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  funext k
  simp only [zAdd]
  omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.zAdd_assoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.zAdd_assoc

theorem zAdd_neg_cancel {K : Type} (a : ZSet K) : zAdd a (zNeg a) = zZero := by
  funext k
  simp only [zAdd, zNeg, zZero]
  omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.zAdd_neg_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.zAdd_neg_cancel

/-! ## 2. `Staged` (`AltNeu` Old/New Pair) & `DbspPlanHandle` Two-Phase Protocol -/

/-- Committed Z-set root plus optional staged successor (`dbsp_plan_ops::Staged`). -/
structure Staged (K : Type) where
  committed : ZSet K
  staged : Option (ZSet K)

/-- Fresh empty staged pair. -/
def Staged.empty {K : Type} : Staged K :=
  { committed := zZero, staged := none }

/-- Current-wave view `R^{new}` (`staged` if present, else `committed`). -/
def Staged.current {K : Type} (s : Staged K) : ZSet K :=
  match s.staged with
  | some next => next
  | none => s.committed

/-- Stage integration of `delta` onto `current` (`Staged::stage_integrate`). -/
def Staged.stageIntegrate {K : Type} (s : Staged K) (delta : ZSet K) : Staged K :=
  { s with staged := some (zAdd s.current delta) }

/-- Promote staged successor to committed root (`Staged::commit`, pure move). -/
def Staged.commit {K : Type} (s : Staged K) : Staged K :=
  match s.staged with
  | some next => { committed := next, staged := none }
  | none => s

/-- Discard staged successor without mutating `committed` (`rollback`). -/
def Staged.rollback {K : Type} (s : Staged K) : Staged K :=
  { s with staged := none }

/-- Transaction phase of `DbspPlanHandle` (`dbsp_plan_exec::Phase`). -/
inductive Phase where
  | openPhase
  | prepared
  deriving DecidableEq, Repr

/-- Cooperative abort hook decision (`dbsp_plan_exec::StepControl`). -/
inductive StepControl where
  | cont
  | abort
  deriving DecidableEq, Repr

/-- Materialized committed state snapshot (`dbsp_plan_exec::PlanStateSnapshot`). -/
structure PlanSnapshot (K : Type) where
  epoch : Nat
  arrangement : ZSet K
  integral : ZSet K

/-- Formal model of `DbspPlanHandle` (`crates/zed-rt/src/dbsp_plan_exec.rs`). -/
structure PlanHandle (K : Type) where
  phase : Phase
  epoch : Nat
  arrangement : Staged K
  integral : Staged K
  pending : ZSet K
  lastDelta : ZSet K
  preparedNoop : Bool

/-- Clean open-phase invariant: no staged roots exist while `phase = openPhase`. -/
def PlanHandle.CleanStaged {K : Type} (h : PlanHandle K) : Prop :=
  h.arrangement.staged = none ∧ h.integral.staged = none ∧ h.preparedNoop = false

/-- Materialize committed snapshot (independent of staged or pending state). -/
def PlanHandle.snapshot {K : Type} (h : PlanHandle K) : PlanSnapshot K :=
  { epoch := h.epoch
    arrangement := h.arrangement.committed
    integral := h.integral.committed }

/-- Stage input delta into the open epoch (`DbspPlanHandle::stage`). -/
def PlanHandle.stage {K : Type} (h : PlanHandle K) (delta : ZSet K) : Option (PlanHandle K) :=
  match h.phase with
  | .prepared => none
  | .openPhase => some { h with pending := zAdd h.pending delta }

/-- Infallible rollback discarding staged roots, pending input, and scratch delta. -/
def PlanHandle.rollback {K : Type} (h : PlanHandle K) : PlanHandle K :=
  if h.preparedNoop then
    { h with preparedNoop := false, phase := .openPhase }
  else
    { h with
      arrangement := h.arrangement.rollback
      integral := h.integral.rollback
      pending := zZero
      lastDelta := zZero
      phase := .openPhase
      preparedNoop := false }

/-- Two-phase `prepare` with cooperative abort / operator failure rollback.
    Returns `(nextHandle, ok)` mirroring self-hosted `plan_prepare_with`. -/
def PlanHandle.prepareWith {K : Type} (h : PlanHandle K)
    (ctrl : StepControl) (opFail : Bool) : Option (PlanHandle K × Bool) :=
  match h.phase with
  | .prepared => none
  | .openPhase =>
      let arr1 := h.arrangement.stageIntegrate h.pending
      let int1 := h.integral.stageIntegrate h.pending
      let stagedHandle : PlanHandle K :=
        { h with
          arrangement := arr1
          integral := int1
          pending := zZero
          lastDelta := h.pending
          phase := .prepared
          preparedNoop := false }
      if opFail || ctrl == .abort then
        some (stagedHandle.rollback, false)
      else
        some (stagedHandle, true)

/-- Fast-path `O(1)` empty-delta `prepare` (`prepared_noop = true`). -/
def PlanHandle.prepareNoop {K : Type} (h : PlanHandle K) : Option (PlanHandle K) :=
  match h.phase with
  | .prepared => none
  | .openPhase =>
      some { h with lastDelta := zZero, preparedNoop := true, phase := .prepared }

/-- Atomic `commit` promoting staged roots and sealing the epoch. -/
def PlanHandle.commit {K : Type} (h : PlanHandle K) : Option (PlanHandle K) :=
  match h.phase with
  | .openPhase => none
  | .prepared =>
      if h.preparedNoop then
        some { h with preparedNoop := false, epoch := h.epoch + 1, phase := .openPhase }
      else
        some { h with
          arrangement := h.arrangement.commit
          integral := h.integral.commit
          epoch := h.epoch + 1
          phase := .openPhase
          preparedNoop := false }

theorem staged_rollback_preserves_committed {K : Type} (s : Staged K) (delta : ZSet K) :
    (s.stageIntegrate delta).rollback.committed = s.committed := by
  rfl

/--
info: 'ZedVerify.DbspPlanTwoPhase.staged_rollback_preserves_committed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.staged_rollback_preserves_committed

theorem staged_commit_applies_exact_delta {K : Type} (s : Staged K) (delta : ZSet K)
    (hclean : s.staged = none) :
    (s.stageIntegrate delta).commit = { committed := zAdd s.committed delta, staged := none } := by
  simp [Staged.stageIntegrate, Staged.commit, Staged.current, hclean]

/--
info: 'ZedVerify.DbspPlanTwoPhase.staged_commit_applies_exact_delta' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.staged_commit_applies_exact_delta

theorem staged_empty_delta_commit_unchanged {K : Type} (s : Staged K)
    (hclean : s.staged = none) :
    (s.stageIntegrate zZero).commit.committed = s.committed := by
  rw [staged_commit_applies_exact_delta s zZero hclean]
  exact zAdd_zero_right s.committed

/--
info: 'ZedVerify.DbspPlanTwoPhase.staged_empty_delta_commit_unchanged' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.staged_empty_delta_commit_unchanged

theorem prepare_rollback_preserves_snapshot {K : Type} (h : PlanHandle K)
    (hopen : h.phase = .openPhase) :
    match h.prepareWith .cont false with
    | some (hPrep, true) =>
        hPrep.rollback.snapshot = h.snapshot ∧
        hPrep.rollback.phase = .openPhase ∧
        hPrep.rollback.CleanStaged
    | _ => False := by
  simp [PlanHandle.prepareWith, PlanHandle.rollback, PlanHandle.snapshot,
        PlanHandle.CleanStaged, Staged.stageIntegrate, Staged.rollback, hopen]

/--
info: 'ZedVerify.DbspPlanTwoPhase.prepare_rollback_preserves_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.prepare_rollback_preserves_snapshot

theorem prepare_abort_or_fail_preserves_snapshot {K : Type} (h : PlanHandle K)
    (hopen : h.phase = .openPhase) (ctrl : StepControl) (opFail : Bool)
    (habort : (opFail || ctrl == .abort) = true) :
    match h.prepareWith ctrl opFail with
    | some (hRolled, false) =>
        hRolled.snapshot = h.snapshot ∧
        hRolled.phase = .openPhase ∧
        hRolled.CleanStaged
    | _ => False := by
  simp [PlanHandle.prepareWith, PlanHandle.rollback, PlanHandle.snapshot,
        PlanHandle.CleanStaged, Staged.stageIntegrate, Staged.rollback, hopen, habort]

/--
info: 'ZedVerify.DbspPlanTwoPhase.prepare_abort_or_fail_preserves_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.prepare_abort_or_fail_preserves_snapshot

theorem prepare_commit_applies_exact_deltas {K : Type} (h : PlanHandle K)
    (hopen : h.phase = .openPhase) (hclean : h.CleanStaged) :
    match h.prepareWith .cont false with
    | some (hPrep, true) =>
        match hPrep.commit with
        | some hComm =>
            hComm.epoch = h.epoch + 1 ∧
            hComm.arrangement.committed = zAdd h.arrangement.committed h.pending ∧
            hComm.integral.committed = zAdd h.integral.committed h.pending ∧
            hComm.phase = .openPhase ∧
            hComm.CleanStaged
        | none => False
    | _ => False := by
  obtain ⟨harr, hint, _⟩ := hclean
  simp [PlanHandle.prepareWith, PlanHandle.commit, PlanHandle.CleanStaged,
        Staged.stageIntegrate, Staged.commit, Staged.current, hopen, harr, hint]

/--
info: 'ZedVerify.DbspPlanTwoPhase.prepare_commit_applies_exact_deltas' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.prepare_commit_applies_exact_deltas

theorem multi_stage_commit_applies_sum {K : Type} (h : PlanHandle K) (d1 d2 : ZSet K)
    (hopen : h.phase = .openPhase) (hclean : h.CleanStaged) (hpend : h.pending = zZero) :
    match h.stage d1 with
    | some h1 =>
        match h1.stage d2 with
        | some h2 =>
            match h2.prepareWith .cont false with
            | some (hPrep, true) =>
                match hPrep.commit with
                | some hComm =>
                    hComm.arrangement.committed = zAdd h.arrangement.committed (zAdd d1 d2) ∧
                    hComm.integral.committed = zAdd h.integral.committed (zAdd d1 d2)
                | none => False
            | _ => False
        | none => False
    | none => False := by
  obtain ⟨harr, hint, _⟩ := hclean
  simp [PlanHandle.stage, PlanHandle.prepareWith, PlanHandle.commit,
        Staged.stageIntegrate, Staged.commit, Staged.current,
        hopen, harr, hint, hpend, zAdd_zero_left]

/--
info: 'ZedVerify.DbspPlanTwoPhase.multi_stage_commit_applies_sum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.multi_stage_commit_applies_sum

theorem prepare_noop_commit_and_rollback {K : Type} (h : PlanHandle K)
    (hopen : h.phase = .openPhase) :
    match h.prepareNoop with
    | some hNoop =>
        hNoop.rollback.snapshot = h.snapshot ∧
        hNoop.rollback.phase = .openPhase ∧
        match hNoop.commit with
        | some hComm =>
            hComm.epoch = h.epoch + 1 ∧
            hComm.arrangement.committed = h.arrangement.committed ∧
            hComm.integral.committed = h.integral.committed ∧
            hComm.phase = .openPhase
        | none => False
    | none => False := by
  simp [PlanHandle.prepareNoop, PlanHandle.rollback, PlanHandle.commit,
        PlanHandle.snapshot, hopen]

/--
info: 'ZedVerify.DbspPlanTwoPhase.prepare_noop_commit_and_rollback' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.prepare_noop_commit_and_rollback

/-! ## 3. Bilinear `AltNeu` Incremental Join Equivalence -/

/-- Two-term `AltNeu` join delta matching `dbsp_plan_ops::join_delta`:
    `da * b + (a + da) * db` (old right `b` joined with `da`, new left `a + da` joined with `db`). -/
def altNeuDelta {K : Type} (a da b db : ZSet K) : ZSet K :=
  zAdd (zMul da b) (zMul (zAdd a da) db)

/-- Symmetric two-term `AltNeu` join delta: `a * db + da * (b + db)`. -/
def altNeuDeltaSym {K : Type} (a da b db : ZSet K) : ZSet K :=
  zAdd (zMul a db) (zMul da (zAdd b db))

/-- Full batch recomputation join delta: `(a + da) * (b + db) - a * b`. -/
def batchJoinDelta {K : Type} (a da b db : ZSet K) : ZSet K :=
  zSub (zMul (zAdd a da) (zAdd b db)) (zMul a b)

/-- Scalar integer bilinear identity used by all Z-set `AltNeu` theorems. -/
theorem int_alt_neu_eq_batch (a da b db : Int) :
    da * b + (a + da) * db = (a + da) * (b + db) - a * b := by
  have h1 : (a + da) * (b + db) = (a + da) * b + (a + da) * db := Int.mul_add (a + da) b db
  have h2 : (a + da) * b = a * b + da * b := Int.add_mul a da b
  omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.int_alt_neu_eq_batch' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.int_alt_neu_eq_batch

/-- Main Bilinear Theorem: `AltNeu` 2-term join delta equals full batch recomputation
    over arbitrary integer-weighted Z-sets. -/
theorem alt_neu_join_eq_batch_recompute {K : Type} (a da b db : ZSet K) :
    altNeuDelta a da b db = batchJoinDelta a da b db := by
  funext k
  exact int_alt_neu_eq_batch (a k) (da k) (b k) (db k)

/--
info: 'ZedVerify.DbspPlanTwoPhase.alt_neu_join_eq_batch_recompute' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.alt_neu_join_eq_batch_recompute

theorem alt_neu_join_eq_symmetric {K : Type} (a da b db : ZSet K) :
    altNeuDelta a da b db = altNeuDeltaSym a da b db := by
  funext k
  simp only [altNeuDelta, altNeuDeltaSym, zAdd, zMul]
  have h1 : (a k + da k) * db k = a k * db k + da k * db k := Int.add_mul (a k) (da k) (db k)
  have h2 : da k * (b k + db k) = da k * b k + da k * db k := Int.mul_add (da k) (b k) (db k)
  omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.alt_neu_join_eq_symmetric' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.alt_neu_join_eq_symmetric

/-- Keyed equijoin `AltNeu` delta matches full batch equijoin recomputation. -/
theorem alt_neu_equijoin_eq_batch {K L R : Type}
    (A dA : K → L → Int) (B dB : K → R → Int) :
    (fun k l r => zEquijoin dA B k l r +
                  zEquijoin (fun k' l' => A k' l' + dA k' l') dB k l r) =
    (fun k l r => zEquijoin (fun k' l' => A k' l' + dA k' l')
                            (fun k' r' => B k' r' + dB k' r') k l r -
                  zEquijoin A B k l r) := by
  funext k l r
  exact int_alt_neu_eq_batch (A k l) (dA k l) (B k r) (dB k r)

/--
info: 'ZedVerify.DbspPlanTwoPhase.alt_neu_equijoin_eq_batch' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.alt_neu_equijoin_eq_batch

/-- Empty-delta fast path in `join_delta`: `dl = 0 ∧ dr = 0 → AltNeu = 0`. -/
theorem alt_neu_join_empty_deltas_zero {K : Type} (a b : ZSet K) :
    altNeuDelta a zZero b zZero = zZero := by
  funext k
  simp [altNeuDelta, zAdd, zMul, zZero]

/--
info: 'ZedVerify.DbspPlanTwoPhase.alt_neu_join_empty_deltas_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.alt_neu_join_empty_deltas_zero

/-- Single-wave telescoping: `a * b + AltNeu(a, da, b, db) = (a + da) * (b + db)`. -/
theorem alt_neu_join_step_telescopes {K : Type} (a da b db : ZSet K) :
    zAdd (zMul a b) (altNeuDelta a da b db) = zMul (zAdd a da) (zAdd b db) := by
  funext k
  have h := int_alt_neu_eq_batch (a k) (da k) (b k) (db k)
  simp only [zAdd, zMul, altNeuDelta] at h ⊢
  omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.alt_neu_join_step_telescopes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.alt_neu_join_step_telescopes

/-! ## 4. Multi-Wave Z-Set Stream Integration & Differentiation (`I(D(s)) = s`, `D(I(s)) = s`) -/

/-- Discrete-time stream of Z-sets indexed by sealed wave/epoch `t : Nat`. -/
abbrev Stream (K : Type) := Nat → ZSet K

/-- Unit delay operator `z^{-1}` (`PlanOp::Delay` with `depth = 1`). -/
def zDelay {K : Type} (s : Stream K) : Stream K
  | 0 => zZero
  | t + 1 => s t

/-- Discrete differentiation operator `D(s)(t) = s(t) - z^{-1}(s)(t)`. -/
def zDiff {K : Type} (s : Stream K) : Stream K :=
  fun t => zSub (s t) (zDelay s t)

/-- Discrete integration operator `I(s)(t) = Σ_{i=0}^{t} s(i)`. -/
def zIntegrate {K : Type} (s : Stream K) : Stream K
  | 0 => s 0
  | t + 1 => zAdd (zIntegrate s t) (s (t + 1))

/-- Pointwise stream product `(a * b)(t) = a(t) * b(t)`. -/
def zStreamMul {K : Type} (a b : Stream K) : Stream K :=
  fun t => zMul (a t) (b t)

/-- Multi-wave incremental `AltNeu` join operator over delta streams `da`, `db`. -/
def zIncJoin {K : Type} (da db : Stream K) : Stream K :=
  fun t => altNeuDelta (zDelay (zIntegrate da) t) (da t) (zDelay (zIntegrate db) t) (db t)

/-- Fundamental DBSP Theorem 1: `I(D(s)) = s` across all waves `t : Nat`. -/
theorem integrate_diff_id {K : Type} (s : Stream K) :
    zIntegrate (zDiff s) = s := by
  funext t
  induction t with
  | zero =>
      funext k
      simp [zIntegrate, zDiff, zDelay, zSub, zZero]
  | succ t ih =>
      funext k
      simp only [zIntegrate, ih, zDiff, zDelay, zAdd, zSub]
      omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.integrate_diff_id' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.integrate_diff_id

/-- Fundamental DBSP Theorem 2: `D(I(s)) = s` across all waves `t : Nat`. -/
theorem diff_integrate_id {K : Type} (s : Stream K) :
    zDiff (zIntegrate s) = s := by
  funext t
  cases t with
  | zero =>
      funext k
      simp [zDiff, zIntegrate, zDelay, zSub, zZero]
  | succ t =>
      funext k
      simp only [zDiff, zIntegrate, zDelay, zAdd, zSub]
      omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.diff_integrate_id' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.diff_integrate_id

/-- Linearity of multi-wave integration: `I(s1 + s2) = I(s1) + I(s2)`. -/
theorem integrate_linear_add {K : Type} (s1 s2 : Stream K) :
    zIntegrate (fun t => zAdd (s1 t) (s2 t)) =
    fun t => zAdd (zIntegrate s1 t) (zIntegrate s2 t) := by
  funext t
  induction t with
  | zero =>
      rfl
  | succ t ih =>
      funext k
      simp only [zIntegrate, ih, zAdd]
      omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.integrate_linear_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.integrate_linear_add

/-- Linearity of multi-wave differentiation: `D(s1 + s2) = D(s1) + D(s2)`. -/
theorem diff_linear_add {K : Type} (s1 s2 : Stream K) :
    zDiff (fun t => zAdd (s1 t) (s2 t)) =
    fun t => zAdd (zDiff s1 t) (zDiff s2 t) := by
  funext t
  cases t with
  | zero =>
      funext k
      simp [zDiff, zDelay, zAdd, zSub, zZero]
  | succ t =>
      funext k
      simp only [zDiff, zDelay, zAdd, zSub]
      omega

/--
info: 'ZedVerify.DbspPlanTwoPhase.diff_linear_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.diff_linear_add

/-- Multi-Wave Incremental Join Soundness:
    `I(AltNeu(da, db)) = I(da) * I(db)` for every wave `t : Nat`. -/
theorem integrate_alt_neu_eq_stream_join {K : Type} (da db : Stream K) :
    zIntegrate (zIncJoin da db) = zStreamMul (zIntegrate da) (zIntegrate db) := by
  funext t
  induction t with
  | zero =>
      funext k
      simp [zIntegrate, zIncJoin, zStreamMul, altNeuDelta, zDelay, zAdd, zMul, zZero]
  | succ t ih =>
      change zAdd (zIntegrate (zIncJoin da db) t)
                  (altNeuDelta (zIntegrate da t) (da (t + 1)) (zIntegrate db t) (db (t + 1))) =
             zMul (zAdd (zIntegrate da t) (da (t + 1))) (zAdd (zIntegrate db t) (db (t + 1)))
      rw [ih]
      exact alt_neu_join_step_telescopes (zIntegrate da t) (da (t + 1))
                                         (zIntegrate db t) (db (t + 1))

/--
info: 'ZedVerify.DbspPlanTwoPhase.integrate_alt_neu_eq_stream_join' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.integrate_alt_neu_eq_stream_join

/-- Dual Incremental Join Theorem: `D(a * b) = AltNeu(D(a), D(b))` for all streams `a`, `b`. -/
theorem diff_stream_join_eq_alt_neu {K : Type} (a b : Stream K) :
    zDiff (zStreamMul a b) = zIncJoin (zDiff a) (zDiff b) := by
  have h := integrate_alt_neu_eq_stream_join (zDiff a) (zDiff b)
  rw [integrate_diff_id a, integrate_diff_id b] at h
  have hd := congrArg zDiff h
  rw [diff_integrate_id] at hd
  exact hd.symm

/--
info: 'ZedVerify.DbspPlanTwoPhase.diff_stream_join_eq_alt_neu' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.diff_stream_join_eq_alt_neu

/-! ## 5. Fail-Closed Negative Controls -/

/-- Negative Control 1: Naive `da * b + a * db` (missing `da * db`) is unsound. -/
theorem neg_ctrl_naive_old_old_misses_cross_term :
    zAdd (zMul (fun (_ : Unit) => (1 : Int)) (fun _ => 0))
         (zMul (fun (_ : Unit) => (0 : Int)) (fun _ => 1)) ≠
    batchJoinDelta (fun (_ : Unit) => (0 : Int)) (fun _ => 1)
                   (fun _ => 0) (fun _ => 1) := by
  intro h
  have hk := congrFun h ()
  simp [zAdd, zMul, zSub, batchJoinDelta] at hk

/--
info: 'ZedVerify.DbspPlanTwoPhase.neg_ctrl_naive_old_old_misses_cross_term' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.neg_ctrl_naive_old_old_misses_cross_term

/-- Negative Control 2: Double-counting `(a + da) * db + da * (b + db)` is unsound. -/
theorem neg_ctrl_new_new_double_counts_cross_term :
    zAdd (zMul (zAdd (fun (_ : Unit) => (0 : Int)) (fun _ => 1)) (fun _ => 1))
         (zMul (fun (_ : Unit) => (1 : Int)) (zAdd (fun _ => 0) (fun _ => 1))) ≠
    batchJoinDelta (fun (_ : Unit) => (0 : Int)) (fun _ => 1)
                   (fun _ => 0) (fun _ => 1) := by
  intro h
  have hk := congrFun h ()
  simp [zAdd, zMul, zSub, batchJoinDelta] at hk

/--
info: 'ZedVerify.DbspPlanTwoPhase.neg_ctrl_new_new_double_counts_cross_term' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.neg_ctrl_new_new_double_counts_cross_term

/-- Negative Control 3: `commit` without prior `prepare` is rejected (`none`). -/
theorem neg_ctrl_commit_without_prepare_rejected {K : Type} (h : PlanHandle K)
    (hopen : h.phase = .openPhase) :
    h.commit = none := by
  simp [PlanHandle.commit, hopen]

/--
info: 'ZedVerify.DbspPlanTwoPhase.neg_ctrl_commit_without_prepare_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.neg_ctrl_commit_without_prepare_rejected

/-- Negative Control 4: `stage` while a step is already `prepared` is rejected (`none`). -/
theorem neg_ctrl_stage_while_prepared_rejected {K : Type} (h : PlanHandle K) (d : ZSet K)
    (hprep : h.phase = .prepared) :
    h.stage d = none := by
  simp [PlanHandle.stage, hprep]

/--
info: 'ZedVerify.DbspPlanTwoPhase.neg_ctrl_stage_while_prepared_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.neg_ctrl_stage_while_prepared_rejected

/-- Negative Control 5: Rolling back a non-zero prepared delta does NOT apply it. -/
theorem neg_ctrl_rollback_does_not_apply_delta :
    ((Staged.empty (K := Unit)).stageIntegrate (fun _ => 1)).rollback.committed ≠
    zAdd (Staged.empty (K := Unit)).committed (fun _ => 1) := by
  intro h
  have hk := congrFun h ()
  simp [Staged.empty, Staged.stageIntegrate, Staged.rollback, zAdd, zZero] at hk

/--
info: 'ZedVerify.DbspPlanTwoPhase.neg_ctrl_rollback_does_not_apply_delta' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspPlanTwoPhase.neg_ctrl_rollback_does_not_apply_delta

end ZedVerify.DbspPlanTwoPhase
