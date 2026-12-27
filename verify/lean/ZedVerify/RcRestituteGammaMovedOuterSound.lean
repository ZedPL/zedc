/-
  Zero-Trust Lean 4 (`--trust=0`) Formal Proof of Perceus `Gamma` Moved-Outer
  Ownership Transfer Soundness (`zed/selfhost/zir/rc_restitute_plan.zed`,
  `zed/selfhost/zir/rc_insert.zed`, and
  `zed/selfhost/zir/rc_verify_ext.zed`):

  1. When an outer-region owned value `ov` is dead after a `Gamma` node
     (`!is_live_after_in(..., ov, pos)`), not a direct `Gamma` input, not
     already restituted, and demanded in owned mode by at least one branch,
     transferring `ov`'s single ownership token into EVERY branch
     (`plan.push_owned_outer(br, ov)`) preserves exact Perceus refcount balance
     (`RcState.live 0`) across all execution paths — zero leaks, zero
     double-frees, zero use-after-frees — and strictly saves 2 RC operations
     (1 `Dup` + 1 `Drop`) on every consuming branch with zero overhead on
     non-consuming branches.
  2. Concrete counterexample rejection theorems prove:
     - Omitting `ov` from any non-consuming branch (either unused or
       borrow-only) causes a memory leak (`RcState.fault (.leak 1)`).
     - Transferring a still-live-after-`Gamma` `ov` (`postGammaUses ≥ 1`)
       causes a use-after-free (`RcState.fault .useAfterFree`) on every path.
     - Double-transferring an already-restituted or direct-input value causes
       a double-free (`RcState.fault .doubleFree`).

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`,
  0 `sorry`, 0 custom axioms).
-/
namespace ZedVerify.RcRestituteGammaMovedOuterSound

/-! ## 1. Perceus Ownership Token & Operational Execution Model -/

/-- Exact Perceus reference-counting fault taxonomy. -/
inductive RcError where
  | leak (remaining : Nat)
  | doubleFree
  | useAfterFree
  deriving DecidableEq, Repr

/-- Operational state of a single heap-allocated value's reference count. -/
inductive RcState where
  | live (rc : Nat)
  | fault (err : RcError)
  deriving DecidableEq, Repr

/-- Primitive Perceus RC and usage events on a tracked outer value `ov`. -/
inductive RcOp where
  | dup
  | borrow
  | consume
  | drop
  deriving DecidableEq, Repr

/-- Single-step operational transition of `ov`'s ownership token count. -/
def stepRc (st : RcState) (op : RcOp) : RcState :=
  match st with
  | .fault e => .fault e
  | .live 0 =>
      match op with
      | .drop => .fault .doubleFree
      | .dup | .borrow | .consume => .fault .useAfterFree
  | .live (n + 1) =>
      match op with
      | .dup => .live (n + 2)
      | .borrow => .live (n + 1)
      | .consume | .drop => .live n

/-- Execute a sequential trace of `RcOp` events from an initial `RcState`. -/
def runTraceFrom : RcState → List RcOp → RcState
  | st, [] => st
  | st, op :: rest => runTraceFrom (stepRc st op) rest

/-- Execute a trace starting from `rc = init`. -/
def runTrace (ops : List RcOp) (init : Nat) : RcState :=
  runTraceFrom (.live init) ops

/-- End-of-scope leak check: `rc = 0` is balanced; `rc > 0` is a memory leak. -/
def checkBalanced : RcState → RcState
  | .live 0 => .live 0
  | .live (k + 1) => .fault (.leak (k + 1))
  | .fault e => .fault e

/-- Count explicit Perceus RC instructions (`dup` and `drop`) in a trace. -/
def rcOpCount : List RcOp → Nat
  | [] => 0
  | .dup :: rest => 1 + rcOpCount rest
  | .drop :: rest => 1 + rcOpCount rest
  | .borrow :: rest => rcOpCount rest
  | .consume :: rest => rcOpCount rest

theorem runTraceFrom_append (st : RcState) (a b : List RcOp) :
    runTraceFrom st (a ++ b) = runTraceFrom (runTraceFrom st a) b := by
  induction a generalizing st with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, runTraceFrom]
      exact ih (stepRc st op)

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_append' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_append

theorem runTraceFrom_fault (e : RcError) (ops : List RcOp) :
    runTraceFrom (.fault e) ops = .fault e := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
      simp only [runTraceFrom, stepRc]
      exact ih

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_fault' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_fault

theorem runTraceFrom_replicate_dup (k n : Nat) :
    runTraceFrom (.live (n + 1)) (List.replicate k .dup) = .live (n + 1 + k) := by
  induction k generalizing n with
  | zero => simp [List.replicate, runTraceFrom]
  | succ k ih =>
      simp only [List.replicate, runTraceFrom, stepRc]
      rw [ih (n + 1)]
      congr 1
      omega

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_replicate_dup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_replicate_dup

theorem runTraceFrom_replicate_borrow (r n : Nat) :
    runTraceFrom (.live (n + 1)) (List.replicate r .borrow) = .live (n + 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [List.replicate, runTraceFrom, stepRc]
      exact ih

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_replicate_borrow' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_replicate_borrow

theorem runTraceFrom_replicate_consume (k n : Nat) :
    runTraceFrom (.live (n + k)) (List.replicate k .consume) = .live n := by
  induction k generalizing n with
  | zero => simp [List.replicate, runTraceFrom]
  | succ k ih =>
      have hsucc : n + (k + 1) = (n + k) + 1 := by omega
      rw [hsucc]
      simp only [List.replicate, runTraceFrom, stepRc]
      exact ih n

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_replicate_consume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.runTraceFrom_replicate_consume

theorem rcOpCount_append (a b : List RcOp) :
    rcOpCount (a ++ b) = rcOpCount a + rcOpCount b := by
  induction a with
  | nil => simp [rcOpCount]
  | cons op rest ih =>
      cases op <;> simp [rcOpCount, ih, Nat.add_assoc]

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_append

theorem rcOpCount_replicate_dup (k : Nat) :
    rcOpCount (List.replicate k .dup) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate, rcOpCount, ih]
      omega

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_replicate_dup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_replicate_dup

theorem rcOpCount_replicate_borrow (r : Nat) :
    rcOpCount (List.replicate r .borrow) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [List.replicate, rcOpCount]
      exact ih

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_replicate_borrow' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_replicate_borrow

theorem rcOpCount_replicate_consume (k : Nat) :
    rcOpCount (List.replicate k .consume) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate, rcOpCount]
      exact ih

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_replicate_consume' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_replicate_consume

/-! ## 2. `Gamma` Node Specification & `plan_gamma_node` (`zed/selfhost/zir/rc_restitute_plan.zed`) -/

/-- Usage profile of outer value `ov` inside a single `Gamma` branch `br`. -/
structure BranchProfile where
  branchId : Nat
  ownedUses : Nat
  borrowedUses : Nat
  deriving DecidableEq, Repr

/-- Whether `ov` is captured (used in any mode) in branch `b`. -/
def BranchProfile.isUsed (b : BranchProfile) : Bool :=
  (b.ownedUses > 0) || (b.borrowedUses > 0)

/-- Whether branch `b` demands at least one owned reference to `ov`. -/
def BranchProfile.demandsOwned (b : BranchProfile) : Bool :=
  b.ownedUses > 0

/-- Full eligibility context for one outer value `ov` at a `Gamma` node,
    matching `zed/selfhost/zir/rc_restitute_plan.zed`. -/
structure GammaOuterSpec where
  ownedInOuter : Bool
  isDirectInput : Bool
  alreadyRestituted : Bool
  liveAfterGamma : Bool
  postGammaUses : Nat
  branches : List BranchProfile
  deriving DecidableEq, Repr

/-- Liveness consistency invariant: `liveAfterGamma` accurately reflects `postGammaUses > 0`. -/
def GammaOuterSpec.livenessWf (spec : GammaOuterSpec) : Prop :=
  spec.liveAfterGamma = decide (spec.postGammaUses > 0)

/-- `outer_cands` predicate (`zed/selfhost/zir/rc_restitute_plan.zed`). -/
def isOuterCandidate (spec : GammaOuterSpec) : Bool :=
  spec.ownedInOuter
    && !spec.isDirectInput
    && !spec.alreadyRestituted
    && !spec.liveAfterGamma
    && spec.branches.any BranchProfile.isUsed

/-- `demand_idx.branches_demand_owned` predicate (`zed/selfhost/zir/rc_restitute_plan.zed`). -/
def branchesDemandOwned (brs : List BranchProfile) : Bool :=
  brs.any BranchProfile.demandsOwned

/-- Combined decision predicate in `plan_gamma_node` (`zed/selfhost/zir/rc_restitute_plan.zed`). -/
def shouldMoveOuter (spec : GammaOuterSpec) : Bool :=
  isOuterCandidate spec && branchesDemandOwned spec.branches

/-- Output of `plan_gamma_node` for `ov`: whether `ov` is added to
    `plan.moved_outer[nid]` and which branch regions receive `push_owned_outer`. -/
structure TransferPlan where
  movedAtGamma : Bool
  ownedOuterBranches : List Nat
  deriving DecidableEq, Repr

/-- Exact specification of `zed/selfhost/zir/rc_restitute_plan.zed`:
    when `shouldMoveOuter spec` is true, move `ov` at `Gamma` AND call
    `plan.push_owned_outer(br, ov)` for EVERY branch `br` in `spec.branches`. -/
def planGammaMovedOuter (spec : GammaOuterSpec) : TransferPlan :=
  if shouldMoveOuter spec then
    { movedAtGamma := true
      ownedOuterBranches := spec.branches.map (·.branchId) }
  else
    { movedAtGamma := false
      ownedOuterBranches := [] }

/-! ## 3. Perceus Branch & Whole-Path Trace Compilation (`zed/selfhost/zir/rc_insert.zed`) -/

/-- Branch-local Perceus trace for `ov`, matching `zed/selfhost/zir/rc_insert/region.zed`
    (entry `Drop` for unused `owned_outer`) and `is_borrowed_in_region` (`zed/selfhost/zir/rc_insert/node.zed`). -/
def branchTrace (ownedInBranch : Bool) (b : BranchProfile) : List RcOp :=
  if ownedInBranch then
    match b.ownedUses with
    | 0 => List.replicate b.borrowedUses .borrow ++ [.drop]
    | k + 1 =>
        List.replicate k .dup
          ++ List.replicate b.borrowedUses .borrow
          ++ List.replicate (k + 1) .consume
  else
    List.replicate b.ownedUses .dup
      ++ List.replicate b.borrowedUses .borrow
      ++ List.replicate b.ownedUses .consume

/-- Post-`Gamma` trace in the outer region `rid`.
    When `movedAtGamma = true`, the outer region already surrendered its token
    at `Gamma`, so it emits no outer `Drop`; any remaining `postUses` touch `ov`
    directly. When `movedAtGamma = false`, the outer region retains ownership
    through `postUses` and emits `Drop(ov)` at last use. -/
def postGammaOuterTrace (movedAtGamma : Bool) (postUses : Nat) : List RcOp :=
  if movedAtGamma then
    List.replicate postUses .borrow
  else
    List.replicate postUses .borrow ++ [.drop]

/-- Full execution trace along a single dynamically chosen branch `b`. -/
def fullPathTrace (plan : TransferPlan) (b : BranchProfile) (postUses : Nat) : List RcOp :=
  branchTrace (plan.ownedOuterBranches.contains b.branchId) b
    ++ postGammaOuterTrace plan.movedAtGamma postUses

/-- Evaluate `ov`'s Perceus refcount along branch `b` starting from outer `rc = 1`,
    including end-of-scope leak checking. -/
def evalPath (plan : TransferPlan) (b : BranchProfile) (postUses : Nat) : RcState :=
  checkBalanced (runTrace (fullPathTrace plan b postUses) 1)

/-! ## 4. Main Soundness, Verifier-Invariant, and RC-Op Savings Theorems -/

/-- When `ov` is transferred into branch `b` (`ownedInBranch = true`),
    `b` consumes or drops `ov`'s single token cleanly to `rc = 0` for EVERY
    `(ownedUses, borrowedUses)` profile. -/
theorem branchTrace_owned_exact_zero (b : BranchProfile) :
    runTrace (branchTrace true b) 1 = .live 0 := by
  unfold runTrace branchTrace
  simp only [↓reduceIte]
  cases hk : b.ownedUses with
  | zero =>
      rw [runTraceFrom_append]
      have hbor := runTraceFrom_replicate_borrow b.borrowedUses 0
      simpa [runTraceFrom, stepRc] using congrArg (fun s => runTraceFrom s [.drop]) hbor
  | succ k =>
      rw [runTraceFrom_append, runTraceFrom_append]
      have hdup := runTraceFrom_replicate_dup k 0
      rw [hdup]
      have hadd : 0 + 1 + k = k + 1 := by omega
      rw [hadd]
      have hbor := runTraceFrom_replicate_borrow b.borrowedUses k
      rw [hbor]
      have hcons := runTraceFrom_replicate_consume (k + 1) 0
      simpa [Nat.zero_add] using hcons

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.branchTrace_owned_exact_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.branchTrace_owned_exact_zero

/-- When `ov` is NOT transferred into branch `b` (`ownedInBranch = false`, borrowed
    capture), `b` duplicates as needed and returns `rc = 1` intact to the outer region. -/
theorem branchTrace_borrowed_preserves_one (b : BranchProfile) :
    runTrace (branchTrace false b) 1 = .live 1 := by
  unfold runTrace branchTrace
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [runTraceFrom_append, runTraceFrom_append]
  have hdup := runTraceFrom_replicate_dup b.ownedUses 0
  rw [hdup]
  have hadd : 0 + 1 + b.ownedUses = b.ownedUses + 1 := by omega
  rw [hadd]
  have hbor := runTraceFrom_replicate_borrow b.borrowedUses b.ownedUses
  rw [hbor]
  have hcomm : b.ownedUses + 1 = 1 + b.ownedUses := by omega
  rw [hcomm]
  exact runTraceFrom_replicate_consume b.ownedUses 1

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.branchTrace_borrowed_preserves_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.branchTrace_borrowed_preserves_one

/-- `planGammaMovedOuter` calls `push_owned_outer` on EVERY branch `b ∈ spec.branches`. -/
theorem planGammaMovedOuter_push_every_branch (spec : GammaOuterSpec)
    (hmove : shouldMoveOuter spec = true) {b : BranchProfile} (hb : b ∈ spec.branches) :
    (planGammaMovedOuter spec).ownedOuterBranches.contains b.branchId = true := by
  unfold planGammaMovedOuter
  rw [hmove]
  simp only [↓reduceIte]
  rw [List.contains_iff_exists_mem_beq]
  exact ⟨b.branchId, List.mem_map_of_mem hb, beq_self_eq_true b.branchId⟩

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.planGammaMovedOuter_push_every_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.planGammaMovedOuter_push_every_branch

/-- If `shouldMoveOuter spec = true` and liveness is well-formed, then `postGammaUses = 0`. -/
theorem shouldMoveOuter_implies_dead_after (spec : GammaOuterSpec)
    (hwf : spec.livenessWf) (hmove : shouldMoveOuter spec = true) :
    spec.postGammaUses = 0 := by
  unfold shouldMoveOuter isOuterCandidate at hmove
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmove
  have hlive : spec.liveAfterGamma = false := hmove.1.1.2
  unfold GammaOuterSpec.livenessWf at hwf
  rw [hlive] at hwf
  cases h : spec.postGammaUses with
  | zero => rfl
  | succ m =>
      rw [h] at hwf
      simp at hwf

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.shouldMoveOuter_implies_dead_after' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.shouldMoveOuter_implies_dead_after

/-- MAIN SOUNDNESS THEOREM: For ANY well-formed `Gamma` outer-value specification
    and ANY branch `b ∈ spec.branches`, `planGammaMovedOuter` preserves exact Perceus
    refcount balance (`RcState.live 0`) — zero leaks, zero double-frees, zero UAFs. -/
theorem planGammaMovedOuter_sound_all_paths (spec : GammaOuterSpec)
    (hwf : spec.livenessWf) {b : BranchProfile} (hb : b ∈ spec.branches) :
    evalPath (planGammaMovedOuter spec) b spec.postGammaUses = .live 0 := by
  unfold evalPath fullPathTrace runTrace
  cases hmove : shouldMoveOuter spec with
  | true =>
      have hpost : spec.postGammaUses = 0 :=
        shouldMoveOuter_implies_dead_after spec hwf hmove
      have hmem : (planGammaMovedOuter spec).ownedOuterBranches.contains b.branchId = true :=
        planGammaMovedOuter_push_every_branch spec hmove hb
      have hmv : (planGammaMovedOuter spec).movedAtGamma = true := by
        simp [planGammaMovedOuter, hmove]
      rw [hmem, hmv, hpost]
      simp only [postGammaOuterTrace, ↓reduceIte, List.replicate, List.append_nil]
      have hbr := branchTrace_owned_exact_zero b
      unfold runTrace at hbr
      rw [hbr]
      rfl
  | false =>
      have hnotmem : (planGammaMovedOuter spec).ownedOuterBranches.contains b.branchId = false := by
        simp [planGammaMovedOuter, hmove]
      have hmv : (planGammaMovedOuter spec).movedAtGamma = false := by
        simp [planGammaMovedOuter, hmove]
      rw [hnotmem, hmv, runTraceFrom_append]
      have hbr := branchTrace_borrowed_preserves_one b
      unfold runTrace at hbr
      rw [hbr]
      simp only [postGammaOuterTrace, Bool.false_eq_true, ↓reduceIte, runTraceFrom_append]
      have hbor := runTraceFrom_replicate_borrow spec.postGammaUses 0
      rw [hbor]
      rfl

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.planGammaMovedOuter_sound_all_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.planGammaMovedOuter_sound_all_paths

/-- Explicit fault-freedom corollary: no leak, no double-free, no use-after-free
    on any execution path through `Gamma`. -/
theorem planGammaMovedOuter_fault_free (spec : GammaOuterSpec)
    (hwf : spec.livenessWf) {b : BranchProfile} (hb : b ∈ spec.branches) :
    (∀ k, evalPath (planGammaMovedOuter spec) b spec.postGammaUses ≠ .fault (.leak k))
      ∧ evalPath (planGammaMovedOuter spec) b spec.postGammaUses ≠ .fault .doubleFree
      ∧ evalPath (planGammaMovedOuter spec) b spec.postGammaUses ≠ .fault .useAfterFree := by
  have hok := planGammaMovedOuter_sound_all_paths spec hwf hb
  rw [hok]
  exact ⟨fun _ h => RcState.noConfusion h, fun h => RcState.noConfusion h, fun h => RcState.noConfusion h⟩

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.planGammaMovedOuter_fault_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.planGammaMovedOuter_fault_free

/-- Verifier conformance (`zed/selfhost/zir/rc_verify_ext.zed`): whenever `shouldMoveOuter spec = true`,
    `ov` is not a direct input, is live in at least one branch, is demanded in owned mode
    by at least one branch, and is pushed to every branch region. -/
theorem planGammaMovedOuter_satisfies_verify_ext (spec : GammaOuterSpec)
    (hmove : shouldMoveOuter spec = true) :
    spec.isDirectInput = false
      ∧ spec.alreadyRestituted = false
      ∧ spec.branches.any BranchProfile.isUsed = true
      ∧ spec.branches.any BranchProfile.demandsOwned = true
      ∧ ∀ b ∈ spec.branches,
          (planGammaMovedOuter spec).ownedOuterBranches.contains b.branchId = true := by
  have hcopy := hmove
  unfold shouldMoveOuter isOuterCandidate branchesDemandOwned at hmove
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmove
  refine ⟨hmove.1.1.1.1.2, hmove.1.1.1.2, hmove.1.2, hmove.2, ?_⟩
  intro b hb
  exact planGammaMovedOuter_push_every_branch spec hcopy hb

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.planGammaMovedOuter_satisfies_verify_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.planGammaMovedOuter_satisfies_verify_ext

/-- Borrowed-capture baseline plan (never moves `ov` into `Gamma`). -/
def borrowedBaselinePlan : TransferPlan :=
  { movedAtGamma := false, ownedOuterBranches := [] }

/-- Exact RC-op count for an owned-in-branch trace (`postUses = 0`). -/
theorem rcOpCount_owned_branch (b : BranchProfile) :
    rcOpCount (branchTrace true b) =
      if b.ownedUses = 0 then 1 else b.ownedUses - 1 := by
  unfold branchTrace
  simp only [↓reduceIte]
  cases hk : b.ownedUses with
  | zero =>
      simp [rcOpCount_append, rcOpCount_replicate_borrow, rcOpCount]
  | succ k =>
      simp [rcOpCount_append, rcOpCount_replicate_dup, rcOpCount_replicate_borrow,
        rcOpCount_replicate_consume]

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_owned_branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_owned_branch

/-- Exact RC-op count for the borrowed-capture baseline (`postUses = 0`):
    `b.ownedUses` dups inside branch + `1` outer drop after `Gamma`. -/
theorem rcOpCount_borrowed_baseline (b : BranchProfile) :
    rcOpCount (fullPathTrace borrowedBaselinePlan b 0) = b.ownedUses + 1 := by
  unfold fullPathTrace borrowedBaselinePlan branchTrace postGammaOuterTrace
  simp [rcOpCount_append, rcOpCount_replicate_dup, rcOpCount_replicate_borrow,
    rcOpCount_replicate_consume, rcOpCount]

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_borrowed_baseline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.rcOpCount_borrowed_baseline

/-- Monotonicity & strict RC-op savings: moving `ov` into `Gamma` NEVER increases
    RC ops on any branch, and strictly saves 2 RC ops (1 `Dup` + 1 `Drop`) on every
    consuming branch (`b.ownedUses ≥ 1`). -/
theorem moved_outer_rc_ops_savings (spec : GammaOuterSpec)
    (hmove : shouldMoveOuter spec = true) {b : BranchProfile} (hb : b ∈ spec.branches) :
    rcOpCount (fullPathTrace (planGammaMovedOuter spec) b 0)
      ≤ rcOpCount (fullPathTrace borrowedBaselinePlan b 0)
    ∧ (b.ownedUses ≥ 1 →
        rcOpCount (fullPathTrace (planGammaMovedOuter spec) b 0) + 2
          = rcOpCount (fullPathTrace borrowedBaselinePlan b 0)) := by
  have hmem := planGammaMovedOuter_push_every_branch spec hmove hb
  have hmv : (planGammaMovedOuter spec).movedAtGamma = true := by
    simp [planGammaMovedOuter, hmove]
  have hmoved :
      rcOpCount (fullPathTrace (planGammaMovedOuter spec) b 0) =
        if b.ownedUses = 0 then 1 else b.ownedUses - 1 := by
    unfold fullPathTrace
    rw [hmem, hmv]
    simp [postGammaOuterTrace, rcOpCount_owned_branch]
  have hbase := rcOpCount_borrowed_baseline b
  simp only [hmoved, hbase]
  split <;> exact ⟨by omega, fun _ => by omega⟩

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.moved_outer_rc_ops_savings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.moved_outer_rc_ops_savings

/-! ## 5. Counterexample Rejection Theorems (Leak, Use-After-Free, Double-Free) -/

/-- Buggy Planner A: moves `ov` at `Gamma`, but only calls `push_owned_outer` on
    branches that demand an owned reference (`demandsOwned`), omitting non-consuming
    branches (both unused and borrow-only). -/
def buggyPlanOmitNonConsuming (spec : GammaOuterSpec) : TransferPlan :=
  if shouldMoveOuter spec then
    { movedAtGamma := true
      ownedOuterBranches :=
        (spec.branches.filter BranchProfile.demandsOwned).map (·.branchId) }
  else
    { movedAtGamma := false
      ownedOuterBranches := [] }

/-- General leak theorem: if `ov` is moved at `Gamma` (`movedAtGamma = true`),
    dead after `Gamma` (`postUses = 0`), and omitted from branch `b`'s
    `ownedOuterBranches`, then executing branch `b` ALWAYS leaks 1 ownership token! -/
theorem omitted_branch_leaks (plan : TransferPlan) (b : BranchProfile)
    (hmv : plan.movedAtGamma = true)
    (homit : plan.ownedOuterBranches.contains b.branchId = false) :
    evalPath plan b 0 = .fault (.leak 1) := by
  unfold evalPath fullPathTrace runTrace
  rw [homit, hmv]
  simp only [postGammaOuterTrace, ↓reduceIte, List.replicate, List.append_nil]
  have hbr := branchTrace_borrowed_preserves_one b
  unfold runTrace at hbr
  rw [hbr]
  rfl

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.omitted_branch_leaks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.omitted_branch_leaks

/-- Concrete branch witnesses for Counterexample 1 (omitting non-consuming branches). -/
def cxConsumingBranch : BranchProfile := ⟨0, 1, 0⟩
def cxUnusedBranch : BranchProfile := ⟨1, 0, 0⟩
def cxBorrowedBranch : BranchProfile := ⟨2, 0, 2⟩

def cxOmitUnusedSpec : GammaOuterSpec :=
  { ownedInOuter := true
    isDirectInput := false
    alreadyRestituted := false
    liveAfterGamma := false
    postGammaUses := 0
    branches := [cxConsumingBranch, cxUnusedBranch] }

def cxOmitBorrowedSpec : GammaOuterSpec :=
  { ownedInOuter := true
    isDirectInput := false
    alreadyRestituted := false
    liveAfterGamma := false
    postGammaUses := 0
    branches := [cxConsumingBranch, cxBorrowedBranch] }

/-- Concrete Counterexample 1a: omitting an unused branch from `push_owned_outer`
    leaks `ov` (`RcState.fault (.leak 1)`), whereas `planGammaMovedOuter` balances to `0`. -/
theorem counterexample_omit_unused_branch_leaks :
    evalPath (buggyPlanOmitNonConsuming cxOmitUnusedSpec) cxUnusedBranch 0 = .fault (.leak 1)
      ∧ evalPath (planGammaMovedOuter cxOmitUnusedSpec) cxUnusedBranch 0 = .live 0 := by
  decide

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_omit_unused_branch_leaks' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_omit_unused_branch_leaks

/-- Concrete Counterexample 1b: omitting a borrow-only branch from `push_owned_outer`
    also leaks `ov` (`RcState.fault (.leak 1)`), whereas `planGammaMovedOuter` balances to `0`. -/
theorem counterexample_omit_borrowed_branch_leaks :
    evalPath (buggyPlanOmitNonConsuming cxOmitBorrowedSpec) cxBorrowedBranch 0 = .fault (.leak 1)
      ∧ evalPath (planGammaMovedOuter cxOmitBorrowedSpec) cxBorrowedBranch 0 = .live 0 := by
  decide

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_omit_borrowed_branch_leaks' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_omit_borrowed_branch_leaks

/-- Buggy Planner B: ignores `!is_live_after_in(..., ov, pos)` (`!spec.liveAfterGamma`)
    and moves a still-live-after-`Gamma` outer value into every branch anyway. -/
def buggyPlanIgnoreLiveAfter (spec : GammaOuterSpec) : TransferPlan :=
  if spec.ownedInOuter
      && !spec.isDirectInput
      && !spec.alreadyRestituted
      && spec.branches.any BranchProfile.isUsed
      && branchesDemandOwned spec.branches then
    { movedAtGamma := true
      ownedOuterBranches := spec.branches.map (·.branchId) }
  else
    { movedAtGamma := false
      ownedOuterBranches := [] }

/-- General use-after-free theorem: if `ov` is moved into branch `b` (`movedAtGamma = true`,
    `ownedInBranch = true`) while `postUses ≥ 1`, then branch `b` frees `ov` to `rc = 0`
    and the first post-`Gamma` use in the outer region ALWAYS faults with `.useAfterFree`! -/
theorem live_after_gamma_move_uaf (plan : TransferPlan) (b : BranchProfile) (postUses : Nat)
    (hmv : plan.movedAtGamma = true)
    (hmem : plan.ownedOuterBranches.contains b.branchId = true)
    (hpost : postUses ≥ 1) :
    evalPath plan b postUses = .fault .useAfterFree := by
  cases postUses with
  | zero => omega
  | succ m =>
      unfold evalPath fullPathTrace runTrace
      rw [hmem, hmv, runTraceFrom_append]
      have hbr := branchTrace_owned_exact_zero b
      unfold runTrace at hbr
      rw [hbr]
      simp only [postGammaOuterTrace, ↓reduceIte, List.replicate, runTraceFrom, stepRc]
      rw [runTraceFrom_fault]
      rfl

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.live_after_gamma_move_uaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.live_after_gamma_move_uaf

def cxLiveAfterSpec : GammaOuterSpec :=
  { ownedInOuter := true
    isDirectInput := false
    alreadyRestituted := false
    liveAfterGamma := true
    postGammaUses := 1
    branches := [cxConsumingBranch, cxUnusedBranch] }

/-- Concrete Counterexample 2a: moving a live-after-`Gamma` value causes a use-after-free
    on the consuming branch (`RcState.fault .useAfterFree`), whereas `planGammaMovedOuter`
    rejects the move and balances cleanly to `RcState.live 0`. -/
theorem counterexample_live_after_consuming_branch_uaf :
    evalPath (buggyPlanIgnoreLiveAfter cxLiveAfterSpec) cxConsumingBranch 1 = .fault .useAfterFree
      ∧ evalPath (planGammaMovedOuter cxLiveAfterSpec) cxConsumingBranch 1 = .live 0 := by
  decide

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_live_after_consuming_branch_uaf' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_live_after_consuming_branch_uaf

/-- Concrete Counterexample 2b: moving a live-after-`Gamma` value ALSO causes a
    use-after-free on the unused branch (which drops `ov` at entry before the post-`Gamma`
    use), whereas `planGammaMovedOuter` balances cleanly to `RcState.live 0`. -/
theorem counterexample_live_after_unused_branch_uaf :
    evalPath (buggyPlanIgnoreLiveAfter cxLiveAfterSpec) cxUnusedBranch 1 = .fault .useAfterFree
      ∧ evalPath (planGammaMovedOuter cxLiveAfterSpec) cxUnusedBranch 1 = .live 0 := by
  decide

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_live_after_unused_branch_uaf' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_live_after_unused_branch_uaf

/-- Counterexample 3 (direct-input / already-restituted overlap): if an already-consumed
    ownership token (`rc` reduced to `0` by the direct input or prior restitution) is
    also moved via `moved_outer` into a branch, any trailing drop faults with `.doubleFree`. -/
theorem double_transfer_causes_double_free (b : BranchProfile) :
    checkBalanced (runTrace (branchTrace true b ++ [.drop]) 1) = .fault .doubleFree := by
  unfold runTrace
  rw [runTraceFrom_append]
  have hbr := branchTrace_owned_exact_zero b
  unfold runTrace at hbr
  rw [hbr]
  rfl

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.double_transfer_causes_double_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.double_transfer_causes_double_free

/-- Concrete witness for Counterexample 3 on `cxConsumingBranch`. -/
theorem counterexample_double_transfer_double_free :
    checkBalanced (runTrace (branchTrace true cxConsumingBranch ++ [.drop]) 1)
      = .fault .doubleFree := by
  decide

/-- info: 'ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_double_transfer_double_free' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RcRestituteGammaMovedOuterSound.counterexample_double_transfer_double_free

end ZedVerify.RcRestituteGammaMovedOuterSound
