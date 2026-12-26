/-
  Wave 86 — Distributed Cross-Node `#lost` Failure Atom Propagation &
  `#idempotent(key)` Wave Deduplication Soundness
  (`verify/lean/ClusterCrossNodeLostPartitionSound.lean`).

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Mirrors:
    - `zed/backend/dist_exec/calm_lost_rtg.zed`
        (`DistNodeStatus`, `lost_eval_edge`, `cl_lost_seed_tasks`,
         `cl_lost_fixed_point`, `lost_propagate_dag`, `WaveLineageRecord`,
         `rtg_verify_lineage_chain`, `IdempotentResult`, `IdempotentLedger`,
         `idempotent_apply_wave`)
    - `zed/lib/cluster/naiad_ship.zed`
        (`WorkerStatus`, `#lost` partition propagation & recovery)

  Formally proves in standalone zero-trust Lean 4.36.0 (`Init` only):
    Part 1 — Cross-Node Edge Liveness & `#lost` Failure Atom Algebra
    Part 2 — Distributed Task DAG, Cross-Node Partition Seeding, & Fixed-Point
             `#lost` Propagation + Wave-Level Fail-Closed Status
    Part 3 — Tamper-Evident Wave Lineage Chains & `#idempotent(key)` At-Most-Once
             Wave Deduplication Ledger (Including Arbitrary Retry Streams)
    Part 4 — Coupled Cluster Wave Dispatch (`#lost`-Before-Ledger Isolation &
             Post-Partition Heal Recovery)
    Part 5 — Concrete Negative-Control Counterexample / Refutation Theorems (4)
    Part 6 — Master Soundness Theorem & Zero-Trust `#print axioms` Audit

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/ClusterCrossNodeLostPartitionSound.lean
-/

namespace ZedVerify.ClusterCrossNodeLostPartitionSound

/-! ============================================================================
    Part 1: Cross-Node Edge Liveness & `#lost` Failure Atom Algebra
    ============================================================================ -/

/-- Distributed node/wave liveness status (`#ok` or fail-closed `#lost`).
    Mirrors `type DistNodeStatus = #ok | #lost` in `calm_lost_rtg.zed`. -/
inductive DistNodeStatus where
  | ok
  | lost
  deriving DecidableEq, Repr

/-- Information/failure ordering on `DistNodeStatus`: `.ok ≤ .ok`, `.ok ≤ .lost`, `.lost ≤ .lost`. -/
def DistNodeStatus.le : DistNodeStatus → DistNodeStatus → Prop
  | .ok, _ => True
  | .lost, .lost => True
  | .lost, .ok => False

theorem DistNodeStatus.le_refl (s : DistNodeStatus) : s.le s := by
  cases s <;> trivial

theorem DistNodeStatus.le_trans {a b c : DistNodeStatus}
    (hab : a.le b) (hbc : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp_all [DistNodeStatus.le]

theorem DistNodeStatus.le_antisymm {a b : DistNodeStatus}
    (hab : a.le b) (hba : b.le a) : a = b := by
  cases a <;> cases b <;> simp_all [DistNodeStatus.le]

/-- Evaluates fail-closed liveness across a single edge `(srcNode -> dstNode)`.
    Returns `#lost` if the source is `#lost`, destination worker is dead,
    or a cross-node link (`srcNode ≠ dstNode`) is down (`linkUp = false`).
    Mirrors `lost_eval_edge` in `calm_lost_rtg.zed`. -/
def lostEvalEdge
    (srcStatus : DistNodeStatus)
    (srcNode dstNode : Nat)
    (linkUp dstAlive : Bool) : DistNodeStatus :=
  match srcStatus with
  | .lost => .lost
  | .ok => if !dstAlive || (srcNode != dstNode && !linkUp) then .lost else .ok

theorem lostEvalEdge_src_lost (srcNode dstNode : Nat) (linkUp dstAlive : Bool) :
    lostEvalEdge .lost srcNode dstNode linkUp dstAlive = .lost := rfl

theorem lostEvalEdge_dst_dead (srcStatus : DistNodeStatus) (srcNode dstNode : Nat) (linkUp : Bool) :
    lostEvalEdge srcStatus srcNode dstNode linkUp false = .lost := by
  cases srcStatus <;> rfl

theorem lostEvalEdge_cross_partition
    (srcStatus : DistNodeStatus) (srcNode dstNode : Nat) (dstAlive : Bool)
    (hCross : srcNode ≠ dstNode) :
    lostEvalEdge srcStatus srcNode dstNode false dstAlive = .lost := by
  cases srcStatus with
  | lost => rfl
  | ok =>
    have hNe : (srcNode != dstNode) = true := bne_iff_ne.mpr hCross
    cases dstAlive <;> simp [lostEvalEdge, hNe]

theorem lostEvalEdge_local_ignores_link (node : Nat) (linkUp : Bool) :
    lostEvalEdge .ok node node linkUp true = .ok := by
  simp [lostEvalEdge]

/-- Exact characterization of when a single edge evaluates to `#ok`. -/
theorem lostEvalEdge_ok_iff
    (srcStatus : DistNodeStatus) (srcNode dstNode : Nat) (linkUp dstAlive : Bool) :
    lostEvalEdge srcStatus srcNode dstNode linkUp dstAlive = .ok ↔
      srcStatus = .ok ∧ dstAlive = true ∧ (srcNode = dstNode ∨ linkUp = true) := by
  cases srcStatus with
  | lost =>
    simp [lostEvalEdge]
  | ok =>
    cases dstAlive with
    | false =>
      simp [lostEvalEdge]
    | true =>
      cases linkUp with
      | true =>
        simp [lostEvalEdge]
      | false =>
        simp only [lostEvalEdge, Bool.not_true, Bool.false_or, Bool.not_false, Bool.and_true,
          true_and, Bool.false_eq_true, or_false]
        by_cases hEq : srcNode = dstNode
        · subst hEq
          simp
        · have hNe : (srcNode != dstNode) = true := bne_iff_ne.mpr hEq
          simp [hNe, hEq]

/-- `lostEvalEdge` is monotone in `srcStatus` (once `#lost`, never recovers to `#ok`). -/
theorem lostEvalEdge_mono_src
    {s1 s2 : DistNodeStatus} (hLe : s1.le s2)
    (srcNode dstNode : Nat) (linkUp dstAlive : Bool) :
    (lostEvalEdge s1 srcNode dstNode linkUp dstAlive).le
      (lostEvalEdge s2 srcNode dstNode linkUp dstAlive) := by
  cases s1 <;> cases s2
  · exact DistNodeStatus.le_refl _
  · cases (lostEvalEdge .ok srcNode dstNode linkUp dstAlive) <;> trivial
  · exact False.elim hLe
  · exact DistNodeStatus.le_refl _

/-! ============================================================================
    Part 2: Distributed Task DAG, Cross-Node Partition Seeding, & Fixed-Point
            `#lost` Propagation
    ============================================================================ -/

/-- A directed dependency edge `(src -> dst)` in a distributed task DAG,
    annotated with whether the network link for this edge is partitioned. -/
structure TaskEdge where
  src : Nat
  dst : Nat
  partitioned : Bool
  deriving DecidableEq, Repr

/-- Distributed task graph assigned across physical cluster worker nodes. -/
structure ClusterDag where
  numTasks : Nat
  taskNode : Nat → Nat
  edges : List TaskEdge
  workerAlive : Nat → Bool

/-- True iff edge `e` crosses distinct physical cluster nodes. -/
def isCrossNode (dag : ClusterDag) (e : TaskEdge) : Bool :=
  dag.taskNode e.src != dag.taskNode e.dst

/-- Initial `#lost` seed valuation for task `v`: true iff `v`'s worker is dead
    or an incoming cross-node edge into `v` is partitioned.
    Mirrors `cl_lost_seed_tasks` in `calm_lost_rtg.zed`. -/
def seedLost (dag : ClusterDag) (v : Nat) : Bool :=
  !(dag.workerAlive (dag.taskNode v)) ||
    dag.edges.any (fun e => (e.dst == v) && isCrossNode dag e && e.partitioned)

/-- One monotone propagation step along all DAG edges.
    Mirrors the inner edge loop of `cl_lost_fixed_point`. -/
def propStep (dag : ClusterDag) (lost : Nat → Bool) (v : Nat) : Bool :=
  lost v || dag.edges.any (fun e => (e.dst == v) && lost e.src)

/-- Bounded iterative fixed-point propagation for `k` rounds. -/
def propIter (dag : ClusterDag) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, lost => lost
  | k + 1, lost => propIter dag k (propStep dag lost)

/-- Final `#lost` valuation after `dag.numTasks` propagation rounds from `seedLost`. -/
def finalLost (dag : ClusterDag) : Nat → Bool :=
  propIter dag dag.numTasks (seedLost dag)

/-- Bounded-length reachability in `dag`: `ReachableIn dag k u v` holds iff
    there is a directed path from `u` to `v` of length at most `k`. -/
inductive ReachableIn (dag : ClusterDag) : Nat → Nat → Nat → Prop where
  | refl (k : Nat) (u : Nat) : ReachableIn dag k u u
  | step {k : Nat} {u w v : Nat} (e : TaskEdge)
      (hMem : e ∈ dag.edges) (hSrc : e.src = u) (hDst : e.dst = w)
      (hRest : ReachableIn dag k w v) :
      ReachableIn dag (k + 1) u v

theorem ReachableIn.mono {dag : ClusterDag} {k1 k2 u v : Nat}
    (hLe : k1 ≤ k2) (hReach : ReachableIn dag k1 u v) :
    ReachableIn dag k2 u v := by
  induction hReach generalizing k2 with
  | refl _ u => exact ReachableIn.refl k2 u
  | @step k u w v e hMem hSrc hDst _ ih =>
    cases k2 with
    | zero => omega
    | succ k2' =>
      exact ReachableIn.step e hMem hSrc hDst (ih (Nat.le_of_succ_le_succ hLe))

theorem ReachableIn.snoc {dag : ClusterDag} {k u w v : Nat}
    (hReach : ReachableIn dag k u w) (e : TaskEdge)
    (hMem : e ∈ dag.edges) (hSrc : e.src = w) (hDst : e.dst = v) :
    ReachableIn dag (k + 1) u v := by
  induction hReach with
  | refl k' u' =>
    exact ReachableIn.step e hMem hSrc hDst (ReachableIn.refl k' v)
  | @step k' a b c e' hMem' hSrc' hDst' _ ih =>
    exact ReachableIn.step e' hMem' hSrc' hDst' (ih hSrc)

theorem propStep_extensive (dag : ClusterDag) (lost : Nat → Bool) (v : Nat)
    (hLost : lost v = true) : propStep dag lost v = true := by
  simp [propStep, hLost]

theorem propStep_monotone (dag : ClusterDag) {l1 l2 : Nat → Bool}
    (hSub : ∀ x, l1 x = true → l2 x = true) (v : Nat)
    (h1 : propStep dag l1 v = true) : propStep dag l2 v = true := by
  simp only [propStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
  rcases h1 with hv | ⟨e, hMem, hDst, hSrc⟩
  · exact Or.inl (hSub v hv)
  · exact Or.inr ⟨e, hMem, hDst, hSub e.src hSrc⟩

theorem propStep_edge (dag : ClusterDag) (lost : Nat → Bool) (e : TaskEdge)
    (hMem : e ∈ dag.edges) (hSrc : lost e.src = true) :
    propStep dag lost e.dst = true := by
  simp only [propStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact Or.inr ⟨e, hMem, rfl, hSrc⟩

theorem propIter_extensive (dag : ClusterDag) (k : Nat) (lost : Nat → Bool) (v : Nat)
    (hLost : lost v = true) : propIter dag k lost v = true := by
  induction k generalizing lost with
  | zero => exact hLost
  | succ k ih => exact ih (propStep dag lost) (propStep_extensive dag lost v hLost)

theorem propIter_monotone (dag : ClusterDag) (k : Nat) {l1 l2 : Nat → Bool}
    (hSub : ∀ x, l1 x = true → l2 x = true) (v : Nat)
    (h1 : propIter dag k l1 v = true) : propIter dag k l2 v = true := by
  induction k generalizing l1 l2 with
  | zero => exact hSub v h1
  | succ k ih =>
    exact ih (fun x hx => propStep_monotone dag hSub x hx) h1

/-- Soundness & completeness of `k`-step `#lost` propagation:
    `propIter dag k lost v = true` iff some initially `#lost` task `u` reaches `v`
    in at most `k` directed edges. -/
theorem propIter_iff_reachableIn (dag : ClusterDag) (k : Nat) (lost : Nat → Bool) (v : Nat) :
    propIter dag k lost v = true ↔ ∃ u, lost u = true ∧ ReachableIn dag k u v := by
  induction k generalizing lost with
  | zero =>
    constructor
    · intro h
      exact ⟨v, h, ReachableIn.refl 0 v⟩
    · rintro ⟨u, hu, hReach⟩
      cases hReach
      exact hu
  | succ k ih =>
    rw [propIter, ih (propStep dag lost)]
    constructor
    · rintro ⟨w, hw, hReach⟩
      simp only [propStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
      rcases hw with hLostW | ⟨e, hMem, hDst, hLostSrc⟩
      · exact ⟨w, hLostW, ReachableIn.mono (Nat.le_succ k) hReach⟩
      · exact ⟨e.src, hLostSrc, ReachableIn.step e hMem rfl hDst hReach⟩
    · rintro ⟨u, hu, hReach⟩
      cases hReach with
      | refl _ _ =>
        exact ⟨v, propStep_extensive dag lost v hu, ReachableIn.refl k v⟩
      | @step _ _ w _ e hMem hSrc hDst hRest =>
        subst hSrc
        subst hDst
        exact ⟨e.dst, propStep_edge dag lost e hMem hu, hRest⟩

theorem seedLost_dead_worker (dag : ClusterDag) (v : Nat)
    (hDead : dag.workerAlive (dag.taskNode v) = false) :
    seedLost dag v = true := by
  simp [seedLost, hDead]

theorem seedLost_partitioned_cross_edge (dag : ClusterDag) (e : TaskEdge)
    (hMem : e ∈ dag.edges)
    (hCross : dag.taskNode e.src ≠ dag.taskNode e.dst)
    (hPart : e.partitioned = true) :
    seedLost dag e.dst = true := by
  simp only [seedLost, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    isCrossNode, bne_iff_ne]
  exact Or.inr ⟨e, hMem, ⟨rfl, hCross⟩, hPart⟩

/-- Any task `v` reachable within `dag.numTasks` hops from a task `u` on a dead worker
    is guaranteed to be marked `#lost` in `finalLost`. -/
theorem finalLost_propagates_dead_worker_downstream
    (dag : ClusterDag) {u v : Nat}
    (hDead : dag.workerAlive (dag.taskNode u) = false)
    (hReach : ReachableIn dag dag.numTasks u v) :
    finalLost dag v = true := by
  rw [finalLost, propIter_iff_reachableIn]
  exact ⟨u, seedLost_dead_worker dag u hDead, hReach⟩

/-- Any task `v` reachable within `dag.numTasks` hops from the destination of a partitioned
    cross-node edge `e` is guaranteed to be marked `#lost` in `finalLost`. -/
theorem finalLost_propagates_cross_partition_downstream
    (dag : ClusterDag) {e : TaskEdge} {v : Nat}
    (hMem : e ∈ dag.edges)
    (hCross : dag.taskNode e.src ≠ dag.taskNode e.dst)
    (hPart : e.partitioned = true)
    (hReach : ReachableIn dag dag.numTasks e.dst v) :
    finalLost dag v = true := by
  rw [finalLost, propIter_iff_reachableIn]
  exact ⟨e.dst, seedLost_partitioned_cross_edge dag e hMem hCross hPart, hReach⟩

/-- Contrapositive safety: if `finalLost dag v = false`, then every ancestor `u`
    within `dag.numTasks` hops runs on a live worker and has no partitioned incoming
    cross-node edge. -/
theorem finalLost_false_implies_ancestors_healthy
    (dag : ClusterDag) {v : Nat} (hHealthy : finalLost dag v = false) :
    ∀ u, ReachableIn dag dag.numTasks u v →
      dag.workerAlive (dag.taskNode u) = true ∧
      ∀ e ∈ dag.edges, e.dst = u → dag.taskNode e.src ≠ dag.taskNode e.dst → e.partitioned = false := by
  intro u hReach
  have hNotTrue : finalLost dag v ≠ true := by simp [hHealthy]
  constructor
  · cases hAlive : dag.workerAlive (dag.taskNode u) with
    | true => rfl
    | false =>
      exact False.elim (hNotTrue (finalLost_propagates_dead_worker_downstream dag hAlive hReach))
  · intro e hMem hDst hCross
    cases hPart : e.partitioned with
    | false => rfl
    | true =>
      subst hDst
      exact False.elim
        (hNotTrue (finalLost_propagates_cross_partition_downstream dag hMem hCross hPart hReach))

/-- Wave-level fail-closed status: `#lost` if any task in the wave is `#lost`
    OR any cross-node edge in the DAG is partitioned.
    Mirrors `wave_status: if lc > 0 || ec.lost_cross > 0 then #lost else #ok`. -/
def waveLostStatus (dag : ClusterDag) (tasks : List Nat) : DistNodeStatus :=
  if tasks.any (fun v => finalLost dag v) ||
     dag.edges.any (fun e => isCrossNode dag e && e.partitioned) then
    .lost
  else
    .ok

theorem waveLostStatus_fail_closed_on_lost_task
    (dag : ClusterDag) (tasks : List Nat) {v : Nat}
    (hIn : v ∈ tasks) (hLost : finalLost dag v = true) :
    waveLostStatus dag tasks = .lost := by
  have hAny : tasks.any (fun x => finalLost dag x) = true :=
    List.any_eq_true.mpr ⟨v, hIn, hLost⟩
  simp [waveLostStatus, hAny]

theorem waveLostStatus_fail_closed_on_cross_partition
    (dag : ClusterDag) (tasks : List Nat) {e : TaskEdge}
    (hMem : e ∈ dag.edges)
    (hCross : dag.taskNode e.src ≠ dag.taskNode e.dst)
    (hPart : e.partitioned = true) :
    waveLostStatus dag tasks = .lost := by
  have hAny : dag.edges.any (fun x => isCrossNode dag x && x.partitioned) = true := by
    refine List.any_eq_true.mpr ⟨e, hMem, ?_⟩
    simp [isCrossNode, bne_iff_ne, hCross, hPart]
  simp [waveLostStatus, hAny]

theorem waveLostStatus_ok_implies_all_healthy
    (dag : ClusterDag) (tasks : List Nat)
    (hOk : waveLostStatus dag tasks = .ok) :
    (∀ v ∈ tasks, finalLost dag v = false) ∧
    (∀ e ∈ dag.edges, dag.taskNode e.src ≠ dag.taskNode e.dst → e.partitioned = false) := by
  unfold waveLostStatus at hOk
  split at hOk
  · cases hOk
  · rename_i hCond
    simp only [Bool.or_eq_true, not_or] at hCond
    rcases hCond with ⟨hTasks, hEdges⟩
    constructor
    · intro v hIn
      cases hv : finalLost dag v with
      | false => rfl
      | true =>
        exact False.elim (hTasks (List.any_eq_true.mpr ⟨v, hIn, hv⟩))
    · intro e hMem hCross
      cases hp : e.partitioned with
      | false => rfl
      | true =>
        apply False.elim
        apply hEdges
        refine List.any_eq_true.mpr ⟨e, hMem, ?_⟩
        simp [isCrossNode, bne_iff_ne, hCross, hp]

/-! ============================================================================
    Part 3: Tamper-Evident Wave Lineage Chains & `#idempotent(key)`
            At-Most-Once Wave Deduplication Ledger
    ============================================================================ -/

/-- Tamper-evident per-wave lineage and idempotency token record.
    Mirrors `struct WaveLineageRecord` in `calm_lost_rtg.zed`. -/
structure WaveLineageRecord where
  waveId : Nat
  epoch : Nat
  loopIter : Nat
  rank : Nat
  parentLineageHash : Nat
  lineageHash : Nat
  idempotencyKey : Nat
  deriving DecidableEq, Repr

/-- Recursive lineage-chain checker starting from `(expectedParent, expectedWaveId)`. -/
def verifyChainFrom
    (keyFn : Nat → Nat → Nat → Nat → Nat)
    (expectedParent expectedWaveId : Nat) : List WaveLineageRecord → Bool
  | [] => true
  | r :: rs =>
    (r.waveId == expectedWaveId) &&
    (r.parentLineageHash == expectedParent) &&
    decide (r.lineageHash > 0) &&
    (r.idempotencyKey == keyFn r.lineageHash r.epoch r.loopIter r.rank) &&
    verifyChainFrom keyFn r.lineageHash (expectedWaveId + 1) rs

/-- Verifies parent-hash linkage and `#idempotent(key)` integrity across a wave
    lineage chain; fails closed (`false`) on an empty chain or any gap/tamper.
    Mirrors `rtg_verify_lineage_chain` in `calm_lost_rtg.zed`. -/
def verifyLineageChain
    (keyFn : Nat → Nat → Nat → Nat → Nat)
    (chain : List WaveLineageRecord) : Bool :=
  match chain with
  | [] => false
  | _ :: _ => verifyChainFrom keyFn 0 1 chain

theorem verifyLineageChain_empty_false (keyFn : Nat → Nat → Nat → Nat → Nat) :
    verifyLineageChain keyFn [] = false := rfl

theorem verifyLineageChain_head_valid
    (keyFn : Nat → Nat → Nat → Nat → Nat)
    (r : WaveLineageRecord) (rs : List WaveLineageRecord)
    (hOk : verifyLineageChain keyFn (r :: rs) = true) :
    r.waveId = 1 ∧
    r.parentLineageHash = 0 ∧
    r.lineageHash > 0 ∧
    r.idempotencyKey = keyFn r.lineageHash r.epoch r.loopIter r.rank := by
  simp only [verifyLineageChain, verifyChainFrom, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hOk
  exact ⟨hOk.1.1.1.1, hOk.1.1.1.2, hOk.1.1.2, hOk.1.2⟩

theorem verifyChainFrom_adjacent_link
    (keyFn : Nat → Nat → Nat → Nat → Nat)
    (p w : Nat) (r1 r2 : WaveLineageRecord) (rs : List WaveLineageRecord)
    (hOk : verifyChainFrom keyFn p w (r1 :: r2 :: rs) = true) :
    r2.parentLineageHash = r1.lineageHash ∧
    r2.waveId = r1.waveId + 1 ∧
    r1.lineageHash > 0 ∧
    r2.lineageHash > 0 := by
  simp only [verifyChainFrom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨hw1, _⟩, hpos1⟩, _⟩, ⟨⟨⟨⟨hw2, hpar2⟩, hpos2⟩, _⟩, _⟩⟩
  exact ⟨hpar2, by omega, hpos1, hpos2⟩

/-- One committed entry in the `#idempotent(key)` worker/coordinator ledger. -/
structure LedgerEntry where
  key : Nat
  lineageHash : Nat
  digest : Nat
  deriving DecidableEq, Repr

/-- Outcome of applying a wave under `#idempotent(key)` at-most-once deduplication.
    Mirrors `type IdempotentResult` in `calm_lost_rtg.zed`. -/
inductive IdempotentResult where
  | executed (key digest : Nat)
  | idempotent (key cachedDigest : Nat)
  | lineageMismatch
  deriving DecidableEq, Repr

/-- Worker/coordinator ledger tracking applied `#idempotent(key)` wave digests,
    lineage hashes, and exact execution/dedup/mismatch accounting. -/
structure IdempotentLedger where
  entries : List LedgerEntry
  execCount : Nat
  dedupHits : Nat
  mismatchCount : Nat
  deriving DecidableEq, Repr

/-- Empty initial `#idempotent(key)` ledger. -/
def emptyLedger : IdempotentLedger :=
  { entries := [], execCount := 0, dedupHits := 0, mismatchCount := 0 }

/-- Key lookup in the ledger entry list. -/
def ledgerLookup : List LedgerEntry → Nat → Option LedgerEntry
  | [], _ => none
  | e :: es, k => if e.key == k then some e else ledgerLookup es k

theorem ledgerLookup_some_key {es : List LedgerEntry} {k : Nat} {e : LedgerEntry}
    (h : ledgerLookup es k = some e) : e.key = k := by
  induction es with
  | nil => simp [ledgerLookup] at h
  | cons hd tl ih =>
    unfold ledgerLookup at h
    split at h
    · rename_i hEq
      cases h
      exact beq_iff_eq.mp hEq
    · exact ih h

theorem ledgerLookup_some_mem {es : List LedgerEntry} {k : Nat} {e : LedgerEntry}
    (h : ledgerLookup es k = some e) : e ∈ es := by
  induction es with
  | nil => simp [ledgerLookup] at h
  | cons hd tl ih =>
    unfold ledgerLookup at h
    split at h
    · cases h
      exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)

/-- Key uniqueness invariant on the ledger entry list. -/
inductive UniqueKeys : List LedgerEntry → Prop where
  | nil : UniqueKeys []
  | cons {e : LedgerEntry} {es : List LedgerEntry}
      (hFresh : ledgerLookup es e.key = none)
      (hRest : UniqueKeys es) :
      UniqueKeys (e :: es)

/-- Well-formedness invariant for `IdempotentLedger`:
    keys are unique and `execCount` equals the exact number of committed entries. -/
structure LedgerWellFormed (l : IdempotentLedger) : Prop where
  unique : UniqueKeys l.entries
  exec_eq_len : l.execCount = l.entries.length

theorem emptyLedger_wellFormed : LedgerWellFormed emptyLedger :=
  ⟨UniqueKeys.nil, rfl⟩

/-- Applies a wave `(key, lineageHash, waveDigest)` under at-most-once
    `#idempotent(key)` semantics.
    - First arrival for `key`: records `(key, lineageHash, waveDigest)`, increments
      `execCount`, and returns `.executed key waveDigest`.
    - Retry with matching `lineageHash`: leaves `entries` and `execCount` unchanged,
      increments `dedupHits`, and returns `.idempotent key prev.digest`.
    - Replay with conflicting `lineageHash`: fails closed with `.lineageMismatch`,
      leaving `entries`, `execCount`, and `dedupHits` unchanged.
    Mirrors `idempotent_apply_wave` in `calm_lost_rtg.zed`. -/
def idempotentApplyWave
    (ledger : IdempotentLedger)
    (key lineageHash waveDigest : Nat) : IdempotentLedger × IdempotentResult :=
  match ledgerLookup ledger.entries key with
  | none =>
    let entry : LedgerEntry := { key := key, lineageHash := lineageHash, digest := waveDigest }
    let next : IdempotentLedger := {
      entries := entry :: ledger.entries
      execCount := ledger.execCount + 1
      dedupHits := ledger.dedupHits
      mismatchCount := ledger.mismatchCount
    }
    (next, .executed key waveDigest)
  | some prev =>
    if prev.lineageHash != lineageHash then
      let next : IdempotentLedger := {
        entries := ledger.entries
        execCount := ledger.execCount
        dedupHits := ledger.dedupHits
        mismatchCount := ledger.mismatchCount + 1
      }
      (next, .lineageMismatch)
    else
      let next : IdempotentLedger := {
        entries := ledger.entries
        execCount := ledger.execCount
        dedupHits := ledger.dedupHits + 1
        mismatchCount := ledger.mismatchCount
      }
      (next, .idempotent key prev.digest)

theorem idempotentApplyWave_preserves_wellFormed
    (l : IdempotentLedger) (k h d : Nat)
    (hWf : LedgerWellFormed l) :
    LedgerWellFormed (idempotentApplyWave l k h d).1 := by
  cases hLook : ledgerLookup l.entries k with
  | none =>
    simp only [idempotentApplyWave, hLook]
    refine ⟨UniqueKeys.cons hLook hWf.unique, ?_⟩
    simp [hWf.exec_eq_len]
  | some prev =>
    simp only [idempotentApplyWave, hLook]
    split
    · exact ⟨hWf.unique, hWf.exec_eq_len⟩
    · exact ⟨hWf.unique, hWf.exec_eq_len⟩

/-- First execution of a fresh key commits `(k, h, d)` and increments `execCount` by 1. -/
theorem idempotentApplyWave_first_executes
    (l : IdempotentLedger) (k h d : Nat)
    (hFresh : ledgerLookup l.entries k = none) :
    let res := idempotentApplyWave l k h d
    res.2 = .executed k d ∧
    res.1.execCount = l.execCount + 1 ∧
    res.1.dedupHits = l.dedupHits ∧
    ledgerLookup res.1.entries k = some { key := k, lineageHash := h, digest := d } := by
  simp [idempotentApplyWave, hFresh, ledgerLookup]

/-- Any retry with a matching `lineageHash` deduplicates to the originally cached digest
    (even if the retry carries a different `d'`), without incrementing `execCount`. -/
theorem idempotentApplyWave_retry_deduplicates
    (l : IdempotentLedger) (k h d' : Nat) (prev : LedgerEntry)
    (hLook : ledgerLookup l.entries k = some prev)
    (hLin : prev.lineageHash = h) :
    let res := idempotentApplyWave l k h d'
    res.2 = .idempotent k prev.digest ∧
    res.1.entries = l.entries ∧
    res.1.execCount = l.execCount ∧
    res.1.dedupHits = l.dedupHits + 1 := by
  simp [idempotentApplyWave, hLook, hLin]

/-- Any replay with a conflicting `lineageHash` fails closed with `.lineageMismatch`,
    preserving `entries`, `execCount`, and `dedupHits`. -/
theorem idempotentApplyWave_lineage_mismatch_fails_closed
    (l : IdempotentLedger) (k h d' : Nat) (prev : LedgerEntry)
    (hLook : ledgerLookup l.entries k = some prev)
    (hNe : prev.lineageHash ≠ h) :
    let res := idempotentApplyWave l k h d'
    res.2 = .lineageMismatch ∧
    res.1.entries = l.entries ∧
    res.1.execCount = l.execCount ∧
    res.1.dedupHits = l.dedupHits ∧
    res.1.mismatchCount = l.mismatchCount + 1 := by
  have hBne : (prev.lineageHash != h) = true := bne_iff_ne.mpr hNe
  simp [idempotentApplyWave, hLook, hBne]

/-- Append-only immutability: once `k` is committed as `prev`, no subsequent
    `idempotentApplyWave` (for any key `k'`, lineage `h'`, digest `d'`) can ever
    erase or overwrite `prev`. -/
theorem idempotentApplyWave_entry_immutable
    (l : IdempotentLedger) (k k' h' d' : Nat) (prev : LedgerEntry)
    (hLook : ledgerLookup l.entries k = some prev) :
    ledgerLookup (idempotentApplyWave l k' h' d').1.entries k = some prev := by
  cases hLook' : ledgerLookup l.entries k' with
  | none =>
    have hNe : k' ≠ k := by
      intro hEq
      subst hEq
      rw [hLook'] at hLook
      cases hLook
    have hBeq : (k' == k) = false := beq_false_of_ne hNe
    simp [idempotentApplyWave, hLook', ledgerLookup, hBeq, hLook]
  | some p' =>
    simp only [idempotentApplyWave, hLook']
    split <;> exact hLook

/-- Exact single-step accounting conservation. -/
theorem idempotentApplyWave_conservation (l : IdempotentLedger) (k h d : Nat) :
    let l' := (idempotentApplyWave l k h d).1
    l'.execCount + l'.dedupHits + l'.mismatchCount =
      l.execCount + l.dedupHits + l.mismatchCount + 1 := by
  cases hLook : ledgerLookup l.entries k with
  | none =>
    simp only [idempotentApplyWave, hLook]
    omega
  | some prev =>
    simp only [idempotentApplyWave, hLook]
    split <;> dsimp <;> omega

/-- A wave delivery request `(key, lineageHash, waveDigest)` in a retry stream. -/
structure WaveRequest where
  key : Nat
  lineageHash : Nat
  waveDigest : Nat
  deriving DecidableEq, Repr

/-- Applies a sequence of wave deliveries/retries to an `IdempotentLedger`. -/
def applyWaveStream (l : IdempotentLedger) : List WaveRequest → IdempotentLedger × List IdempotentResult
  | [] => (l, [])
  | req :: rest =>
    let (l1, r1) := idempotentApplyWave l req.key req.lineageHash req.waveDigest
    let (l2, rs) := applyWaveStream l1 rest
    (l2, r1 :: rs)

theorem applyWaveStream_preserves_wellFormed
    (l : IdempotentLedger) (reqs : List WaveRequest)
    (hWf : LedgerWellFormed l) :
    LedgerWellFormed (applyWaveStream l reqs).1 := by
  induction reqs generalizing l with
  | nil => exact hWf
  | cons req rest ih =>
    simp only [applyWaveStream]
    exact ih (idempotentApplyWave l req.key req.lineageHash req.waveDigest).1
      (idempotentApplyWave_preserves_wellFormed l req.key req.lineageHash req.waveDigest hWf)

theorem applyWaveStream_entry_immutable
    (l : IdempotentLedger) (reqs : List WaveRequest) (k : Nat) (prev : LedgerEntry)
    (hLook : ledgerLookup l.entries k = some prev) :
    ledgerLookup (applyWaveStream l reqs).1.entries k = some prev := by
  induction reqs generalizing l with
  | nil => exact hLook
  | cons req rest ih =>
    simp only [applyWaveStream]
    exact ih _ (idempotentApplyWave_entry_immutable l k req.key req.lineageHash req.waveDigest prev hLook)

theorem applyWaveStream_conservation (l : IdempotentLedger) (reqs : List WaveRequest) :
    let l' := (applyWaveStream l reqs).1
    l'.execCount + l'.dedupHits + l'.mismatchCount =
      l.execCount + l.dedupHits + l.mismatchCount + reqs.length := by
  induction reqs generalizing l with
  | nil => simp [applyWaveStream]
  | cons req rest ih =>
    simp only [applyWaveStream, List.length_cons]
    have hStep := idempotentApplyWave_conservation l req.key req.lineageHash req.waveDigest
    have hRest := ih (idempotentApplyWave l req.key req.lineageHash req.waveDigest).1
    omega

/-- Repeating `n` retries of an already-committed wave `(k, h, _)` never increments
    `execCount`, increments `dedupHits` by exactly `n`, and returns `.idempotent k prev.digest`
    on every retry. -/
theorem applyWaveStream_repeat_retries_zero_reexec
    (l : IdempotentLedger) (k h d : Nat) (prev : LedgerEntry)
    (hLook : ledgerLookup l.entries k = some prev)
    (hLin : prev.lineageHash = h)
    (n : Nat) :
    let res := applyWaveStream l (List.replicate n { key := k, lineageHash := h, waveDigest := d })
    res.1.entries = l.entries ∧
    res.1.execCount = l.execCount ∧
    res.1.dedupHits = l.dedupHits + n ∧
    res.2 = List.replicate n (.idempotent k prev.digest) := by
  induction n generalizing l with
  | zero =>
    simp [applyWaveStream]
  | succ n ih =>
    simp only [List.replicate_succ, applyWaveStream]
    have hOne := idempotentApplyWave_retry_deduplicates l k h d prev hLook hLin
    rcases hOne with ⟨hRes, hEnt, hExec, hDedup⟩
    have hLook1 : ledgerLookup (idempotentApplyWave l k h d).1.entries k = some prev := by
      simpa [hEnt] using hLook
    have hRest := ih (idempotentApplyWave l k h d).1 hLook1
    rcases hRest with ⟨hEnt2, hExec2, hDedup2, hOut2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hEnt2.trans hEnt
    · exact hExec2.trans hExec
    · omega
    · simp [hRes, hOut2]

/-- End-to-end at-most-once retry theorem: delivering a fresh wave `(k, h, d)`
    followed by `n` retries executes it **exact once** (`execCount` + 1),
    produces `n` `.idempotent k d` hits, and preserves the cached digest `d`. -/
theorem applyWaveStream_initial_plus_n_retries_at_most_once
    (l : IdempotentLedger) (k h d : Nat)
    (hFresh : ledgerLookup l.entries k = none)
    (n : Nat) :
    let req : WaveRequest := { key := k, lineageHash := h, waveDigest := d }
    let res := applyWaveStream l (req :: List.replicate n req)
    res.1.execCount = l.execCount + 1 ∧
    res.1.dedupHits = l.dedupHits + n ∧
    res.2 = .executed k d :: List.replicate n (.idempotent k d) := by
  simp only [applyWaveStream]
  have hFirst := idempotentApplyWave_first_executes l k h d hFresh
  rcases hFirst with ⟨hR1, hExec1, hDedup1, hLook1⟩
  have hTail :=
    applyWaveStream_repeat_retries_zero_reexec
      (idempotentApplyWave l k h d).1 k h d
      { key := k, lineageHash := h, digest := d }
      hLook1 rfl n
  rcases hTail with ⟨_, hExec2, hDedup2, hOut2⟩
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · simp [hR1, hOut2]

/-! ============================================================================
    Part 4: Coupled Cluster Wave Dispatch — `#lost`-Before-Ledger Isolation &
            Post-Partition Recovery
    ============================================================================ -/

/-- Outcome of dispatching a distributed wave across a `ClusterDag` with
    `#lost` partition checking and `#idempotent(key)` deduplication. -/
inductive ClusterWaveOutcome where
  | committed (key digest : Nat)
  | deduplicated (key cachedDigest : Nat)
  | lostPartition
  | lineageMismatch
  deriving DecidableEq, Repr

/-- Dispatches a wave `(key, lineageHash, waveDigest)` over `dag` and `tasks`.
    Crucial safety ordering: evaluates `waveLostStatus dag tasks` **before**
    touching the `#idempotent(key)` ledger, so `#lost` partitions fail closed
    without poisoning `key`. -/
def dispatchClusterWave
    (dag : ClusterDag) (tasks : List Nat)
    (ledger : IdempotentLedger)
    (key lineageHash waveDigest : Nat) : IdempotentLedger × ClusterWaveOutcome :=
  match waveLostStatus dag tasks with
  | .lost => (ledger, .lostPartition)
  | .ok =>
    match idempotentApplyWave ledger key lineageHash waveDigest with
    | (next, .executed k d) => (next, .committed k d)
    | (next, .idempotent k d) => (next, .deduplicated k d)
    | (next, .lineageMismatch) => (next, .lineageMismatch)

/-- A `#lost` partition fails closed and leaves the `#idempotent(key)` ledger
    bit-for-bit unchanged (no key poisoning). -/
theorem dispatchClusterWave_lost_preserves_ledger
    (dag : ClusterDag) (tasks : List Nat) (ledger : IdempotentLedger)
    (key lineageHash waveDigest : Nat)
    (hLost : waveLostStatus dag tasks = .lost) :
    dispatchClusterWave dag tasks ledger key lineageHash waveDigest =
      (ledger, .lostPartition) := by
  simp [dispatchClusterWave, hLost]

theorem dispatchClusterWave_dead_worker_fails_closed
    (dag : ClusterDag) (tasks : List Nat) (ledger : IdempotentLedger)
    (key lineageHash waveDigest : Nat) {u v : Nat}
    (hDead : dag.workerAlive (dag.taskNode u) = false)
    (hReach : ReachableIn dag dag.numTasks u v)
    (hIn : v ∈ tasks) :
    dispatchClusterWave dag tasks ledger key lineageHash waveDigest =
      (ledger, .lostPartition) := by
  have hTaskLost : finalLost dag v = true :=
    finalLost_propagates_dead_worker_downstream dag hDead hReach
  have hWaveLost : waveLostStatus dag tasks = .lost :=
    waveLostStatus_fail_closed_on_lost_task dag tasks hIn hTaskLost
  exact dispatchClusterWave_lost_preserves_ledger dag tasks ledger key lineageHash waveDigest hWaveLost

theorem dispatchClusterWave_cross_partition_fails_closed
    (dag : ClusterDag) (tasks : List Nat) (ledger : IdempotentLedger)
    (key lineageHash waveDigest : Nat) {e : TaskEdge}
    (hMem : e ∈ dag.edges)
    (hCross : dag.taskNode e.src ≠ dag.taskNode e.dst)
    (hPart : e.partitioned = true) :
    dispatchClusterWave dag tasks ledger key lineageHash waveDigest =
      (ledger, .lostPartition) := by
  have hWaveLost : waveLostStatus dag tasks = .lost :=
    waveLostStatus_fail_closed_on_cross_partition dag tasks hMem hCross hPart
  exact dispatchClusterWave_lost_preserves_ledger dag tasks ledger key lineageHash waveDigest hWaveLost

theorem dispatchClusterWave_preserves_wellFormed
    (dag : ClusterDag) (tasks : List Nat) (ledger : IdempotentLedger)
    (key lineageHash waveDigest : Nat)
    (hWf : LedgerWellFormed ledger) :
    LedgerWellFormed (dispatchClusterWave dag tasks ledger key lineageHash waveDigest).1 := by
  unfold dispatchClusterWave
  cases waveLostStatus dag tasks with
  | lost => exact hWf
  | ok =>
    have hStep := idempotentApplyWave_preserves_wellFormed ledger key lineageHash waveDigest hWf
    cases hApp : idempotentApplyWave ledger key lineageHash waveDigest with
    | mk next res =>
      rw [hApp] at hStep
      cases res <;> exact hStep

/-- End-to-end partition-then-heal retry soundness:
    1. Dispatching `(k, h, d)` while `dagPart` is `#lost` returns `.lostPartition`
       with zero ledger mutation.
    2. Retrying `(k, h, d)` after the partition heals (`dagHealed` is `#ok`) commits
       cleanly with `.committed k d` and increments `execCount` by 1.
    3. A third duplicate retry `(k, h, dRetry)` returns `.deduplicated k d` (preserving
       the committed digest `d`) with zero additional execution. -/
theorem dispatchClusterWave_lost_then_healed_retry_commits
    (dagPart dagHealed : ClusterDag) (tasks : List Nat)
    (ledger : IdempotentLedger) (k h d dRetry : Nat)
    (hPartLost : waveLostStatus dagPart tasks = .lost)
    (hHealedOk : waveLostStatus dagHealed tasks = .ok)
    (hFresh : ledgerLookup ledger.entries k = none) :
    let step1 := dispatchClusterWave dagPart tasks ledger k h d
    let step2 := dispatchClusterWave dagHealed tasks step1.1 k h d
    let step3 := dispatchClusterWave dagHealed tasks step2.1 k h dRetry
    step1 = (ledger, .lostPartition) ∧
    step2.2 = .committed k d ∧
    step3.2 = .deduplicated k d ∧
    step3.1.execCount = ledger.execCount + 1 ∧
    step3.1.dedupHits = ledger.dedupHits + 1 := by
  have h1 : dispatchClusterWave dagPart tasks ledger k h d = (ledger, .lostPartition) :=
    dispatchClusterWave_lost_preserves_ledger dagPart tasks ledger k h d hPartLost
  have hApp2 := idempotentApplyWave_first_executes ledger k h d hFresh
  rcases hApp2 with ⟨hRes2, hExec2, hDedup2, hLook2⟩
  let l2 := (idempotentApplyWave ledger k h d).1
  have hPair2 : idempotentApplyWave ledger k h d = (l2, .executed k d) := by
    cases hEq : idempotentApplyWave ledger k h d with
    | mk a b =>
      simp only [l2, hEq] at hRes2 ⊢
      rw [hRes2]
  have hStep2 : dispatchClusterWave dagHealed tasks ledger k h d = (l2, .committed k d) := by
    simp [dispatchClusterWave, hHealedOk, hPair2]
  have hApp3 :=
    idempotentApplyWave_retry_deduplicates l2 k h dRetry
      { key := k, lineageHash := h, digest := d } hLook2 rfl
  rcases hApp3 with ⟨hRes3, _, hExec3, hDedup3⟩
  let l3 := (idempotentApplyWave l2 k h dRetry).1
  have hPair3 : idempotentApplyWave l2 k h dRetry = (l3, .idempotent k d) := by
    cases hEq : idempotentApplyWave l2 k h dRetry with
    | mk a b =>
      simp only [l3, hEq] at hRes3 ⊢
      rw [hRes3]
  have hStep3 : dispatchClusterWave dagHealed tasks l2 k h dRetry = (l3, .deduplicated k d) := by
    simp [dispatchClusterWave, hHealedOk, hPair3]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · simp [h1, hStep2]
  · simp [h1, hStep2, hStep3]
  · simp only [h1, hStep2, hStep3]
    exact hExec3.trans hExec2
  · simp only [h1, hStep2, hStep3]
    rw [hDedup3, hDedup2]

/-! ============================================================================
    Part 5: Concrete Negative-Control Counterexample / Refutation Theorems
    ============================================================================ -/

/-- Buggy edge evaluator #1: ignores cross-node link partition (`linkUp = false`). -/
def buggyEvalEdgeIgnoreLink
    (srcStatus : DistNodeStatus) (_srcNode _dstNode : Nat) (_linkUp dstAlive : Bool) : DistNodeStatus :=
  match srcStatus with
  | .lost => .lost
  | .ok => if !dstAlive then .lost else .ok

/-- Negative Control 1: Omitting the cross-node link check silently masks a network
    partition between node 0 and node 1, returning `#ok` where fail-closed semantics
    requires `#lost`. -/
theorem neg_control_unfiltered_edge_ignores_cross_partition :
    buggyEvalEdgeIgnoreLink .ok 0 1 false true = .ok ∧
    lostEvalEdge .ok 0 1 false true = .lost ∧
    buggyEvalEdgeIgnoreLink .ok 0 1 false true ≠ lostEvalEdge .ok 0 1 false true := by
  decide

/-- Buggy wave applier #2: executes unconditionally without checking `#idempotent(key)`. -/
def buggyApplyWaveNoDedup
    (ledger : IdempotentLedger) (key lineageHash waveDigest : Nat) :
    IdempotentLedger × IdempotentResult :=
  let entry : LedgerEntry := { key := key, lineageHash := lineageHash, digest := waveDigest }
  ({ entries := entry :: ledger.entries
     execCount := ledger.execCount + 1
     dedupHits := ledger.dedupHits
     mismatchCount := ledger.mismatchCount },
   .executed key waveDigest)

/-- Negative Control 2: Skipping `#idempotent(key)` deduplication causes a single retry
    to double-execute (`execCount = 2 ≠ 1`), whereas `idempotentApplyWave` executes once. -/
theorem neg_control_missing_idempotency_ledger_double_executes :
    let (b1, _) := buggyApplyWaveNoDedup emptyLedger 101 5001 777
    let (b2, _) := buggyApplyWaveNoDedup b1 101 5001 777
    let (g1, _) := idempotentApplyWave emptyLedger 101 5001 777
    let (g2, r2) := idempotentApplyWave g1 101 5001 777
    b2.execCount = 2 ∧
    g2.execCount = 1 ∧
    r2 = .idempotent 101 777 ∧
    b2.execCount ≠ g2.execCount := by
  decide

/-- Buggy wave applier #3: deduplicates by `key` alone without verifying `lineageHash`. -/
def buggyApplyWaveIgnoreLineage
    (ledger : IdempotentLedger) (key lineageHash waveDigest : Nat) :
    IdempotentLedger × IdempotentResult :=
  match ledgerLookup ledger.entries key with
  | none =>
    let entry : LedgerEntry := { key := key, lineageHash := lineageHash, digest := waveDigest }
    ({ entries := entry :: ledger.entries
       execCount := ledger.execCount + 1
       dedupHits := ledger.dedupHits
       mismatchCount := ledger.mismatchCount },
     .executed key waveDigest)
  | some prev =>
    ({ ledger with dedupHits := ledger.dedupHits + 1 }, .idempotent key prev.digest)

/-- Negative Control 3: Ignoring `lineageHash` on `#idempotent(key)` lookup silently
    accepts a tampered replay (`lineageHash = 5002 ≠ 5001`) as `.idempotent`, whereas
    `idempotentApplyWave` fails closed with `.lineageMismatch`. -/
theorem neg_control_unchecked_lineage_accepts_tampered_replay :
    let (l1, _) := idempotentApplyWave emptyLedger 101 5001 777
    let (_, rBuggy) := buggyApplyWaveIgnoreLineage l1 101 5002 777
    let (_, rSound) := idempotentApplyWave l1 101 5002 777
    rBuggy = .idempotent 101 777 ∧
    rSound = .lineageMismatch ∧
    rBuggy ≠ rSound := by
  decide

/-- Buggy cluster dispatcher #4: poisons the `#idempotent(key)` ledger with sentinel
    digest `0` during a `#lost` partition before returning `.lostPartition`. -/
def buggyDispatchPoisonOnLost
    (dag : ClusterDag) (tasks : List Nat) (ledger : IdempotentLedger)
    (key lineageHash waveDigest : Nat) : IdempotentLedger × ClusterWaveOutcome :=
  match waveLostStatus dag tasks with
  | .lost =>
    let (poisoned, _) := idempotentApplyWave ledger key lineageHash 0
    (poisoned, .lostPartition)
  | .ok =>
    match idempotentApplyWave ledger key lineageHash waveDigest with
    | (next, .executed k d) => (next, .committed k d)
    | (next, .idempotent k d) => (next, .deduplicated k d)
    | (next, .lineageMismatch) => (next, .lineageMismatch)

/-- Negative Control 4: Recording a sentinel digest in the ledger during a `#lost`
    partition permanently poisons `key`, so a post-heal retry returns the corrupted
    digest `0` instead of committing the real wave digest `777`. -/
theorem neg_control_poisoned_ledger_blocks_post_partition_recovery :
    let dagPart : ClusterDag := {
      numTasks := 2
      taskNode := fun i => i
      edges := [{ src := 0, dst := 1, partitioned := true }]
      workerAlive := fun _ => true
    }
    let dagHealed : ClusterDag := {
      numTasks := 2
      taskNode := fun i => i
      edges := [{ src := 0, dst := 1, partitioned := false }]
      workerAlive := fun _ => true
    }
    let (b1, _) := buggyDispatchPoisonOnLost dagPart [0, 1] emptyLedger 101 5001 777
    let (_, bOut2) := buggyDispatchPoisonOnLost dagHealed [0, 1] b1 101 5001 777
    let (g1, gOut1) := dispatchClusterWave dagPart [0, 1] emptyLedger 101 5001 777
    let (_, gOut2) := dispatchClusterWave dagHealed [0, 1] g1 101 5001 777
    gOut1 = .lostPartition ∧
    bOut2 = .deduplicated 101 0 ∧
    gOut2 = .committed 101 777 ∧
    bOut2 ≠ gOut2 := by
  decide

/-! ============================================================================
    Part 6: Master Soundness Theorem & Zero-Trust Axiom Verification
    ============================================================================ -/

/-- Master Soundness Theorem for Distributed Cross-Node `#lost` Failure Atom
    Propagation and `#idempotent(key)` Wave Deduplication Across Retries. -/
theorem cluster_cross_node_lost_partition_idempotent_master_sound :
    -- (1) Exact fail-closed single-edge `#lost` characterization
    (∀ srcStatus srcNode dstNode linkUp dstAlive,
      lostEvalEdge srcStatus srcNode dstNode linkUp dstAlive = .ok ↔
        srcStatus = .ok ∧ dstAlive = true ∧ (srcNode = dstNode ∨ linkUp = true)) ∧
    -- (2) Dead-worker `#lost` propagation across DAG reachability
    (∀ (dag : ClusterDag) (u v : Nat),
      dag.workerAlive (dag.taskNode u) = false →
      ReachableIn dag dag.numTasks u v →
      finalLost dag v = true) ∧
    -- (3) Partitioned cross-node edge `#lost` propagation across DAG reachability
    (∀ (dag : ClusterDag) (e : TaskEdge) (v : Nat),
      e ∈ dag.edges →
      dag.taskNode e.src ≠ dag.taskNode e.dst →
      e.partitioned = true →
      ReachableIn dag dag.numTasks e.dst v →
      finalLost dag v = true) ∧
    -- (4) `#idempotent(key)` ledger well-formedness & append-only entry immutability
    (∀ (l : IdempotentLedger) (k h d : Nat),
      LedgerWellFormed l → LedgerWellFormed (idempotentApplyWave l k h d).1) ∧
    (∀ (l : IdempotentLedger) (k k' h' d' : Nat) (prev : LedgerEntry),
      ledgerLookup l.entries k = some prev →
      ledgerLookup (idempotentApplyWave l k' h' d').1.entries k = some prev) ∧
    -- (5) At-most-once execution across `1 + n` retry deliveries
    (∀ (l : IdempotentLedger) (k h d n : Nat),
      ledgerLookup l.entries k = none →
      let req : WaveRequest := { key := k, lineageHash := h, waveDigest := d }
      let res := applyWaveStream l (req :: List.replicate n req)
      res.1.execCount = l.execCount + 1 ∧
      res.1.dedupHits = l.dedupHits + n ∧
      res.2 = .executed k d :: List.replicate n (.idempotent k d)) ∧
    -- (6) Fail-closed lineage-mismatch rejection on tampered replays
    (∀ (l : IdempotentLedger) (k h d' : Nat) (prev : LedgerEntry),
      ledgerLookup l.entries k = some prev →
      prev.lineageHash ≠ h →
      (idempotentApplyWave l k h d').2 = .lineageMismatch ∧
      (idempotentApplyWave l k h d').1.entries = l.entries ∧
      (idempotentApplyWave l k h d').1.execCount = l.execCount) ∧
    -- (7) Coupled `#lost`-before-ledger isolation & post-partition heal recovery
    (∀ (dagPart dagHealed : ClusterDag) (tasks : List Nat)
       (l : IdempotentLedger) (k h d dRetry : Nat),
      waveLostStatus dagPart tasks = .lost →
      waveLostStatus dagHealed tasks = .ok →
      ledgerLookup l.entries k = none →
      let step1 := dispatchClusterWave dagPart tasks l k h d
      let step2 := dispatchClusterWave dagHealed tasks step1.1 k h d
      let step3 := dispatchClusterWave dagHealed tasks step2.1 k h dRetry
      step1 = (l, .lostPartition) ∧
      step2.2 = .committed k d ∧
      step3.2 = .deduplicated k d ∧
      step3.1.execCount = l.execCount + 1) ∧
    -- (8) Exact stream accounting conservation
    (∀ (l : IdempotentLedger) (reqs : List WaveRequest),
      let l' := (applyWaveStream l reqs).1
      l'.execCount + l'.dedupHits + l'.mismatchCount =
        l.execCount + l.dedupHits + l.mismatchCount + reqs.length) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro srcStatus srcNode dstNode linkUp dstAlive
    exact lostEvalEdge_ok_iff srcStatus srcNode dstNode linkUp dstAlive
  · intro dag u v hDead hReach
    exact finalLost_propagates_dead_worker_downstream dag hDead hReach
  · intro dag e v hMem hCross hPart hReach
    exact finalLost_propagates_cross_partition_downstream dag hMem hCross hPart hReach
  · intro l k h d hWf
    exact idempotentApplyWave_preserves_wellFormed l k h d hWf
  · intro l k k' h' d' prev hLook
    exact idempotentApplyWave_entry_immutable l k k' h' d' prev hLook
  · intro l k h d n hFresh
    exact applyWaveStream_initial_plus_n_retries_at_most_once l k h d hFresh n
  · intro l k h d' prev hLook hNe
    have hM := idempotentApplyWave_lineage_mismatch_fails_closed l k h d' prev hLook hNe
    exact ⟨hM.1, hM.2.1, hM.2.2.1⟩
  · intro dagPart dagHealed tasks l k h d dRetry hLost hOk hFresh
    have hRec :=
      dispatchClusterWave_lost_then_healed_retry_commits
        dagPart dagHealed tasks l k h d dRetry hLost hOk hFresh
    exact ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1⟩
  · intro l reqs
    exact applyWaveStream_conservation l reqs

end ZedVerify.ClusterCrossNodeLostPartitionSound

#print axioms ZedVerify.ClusterCrossNodeLostPartitionSound.cluster_cross_node_lost_partition_idempotent_master_sound
