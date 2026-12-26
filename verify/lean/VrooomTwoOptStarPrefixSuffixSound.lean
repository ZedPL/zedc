/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  VROOOM Inter-Route 2-opt* O(1) Prefix/Suffix Time-Window, Capacity &
  Forward-Time-Slack Concatenation Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & VROOOM routing core)
  Source:     zed/lib/vrooom/vrptw_time_windows.zed
  Module:     verify/lean/VrooomTwoOptStarPrefixSuffixSound.lean

  Proves that O(1) prefix/suffix concatenation (Vidal et al. time-window +
  capacity + travel-cost semigroup and Savelsbergh forward-time-slack) for
  inter-route 2-opt* tail exchanges is sound and complete with respect to full
  O(n) route simulation — including exact equality between O(1) concatenated
  forward-time-slack and O(n) Savelsbergh forward-time-slack (both backward-DP
  and direct cumulative-wait formulations), exact capacity & travel-cost
  conservation, O(n) prefix/suffix table precomputation soundness, equivalence
  with `tw_check_two_opt_star_o1`, six negative-control refutation theorems,
  and executable `rfl`/`decide` witnesses.

  Pure Lean 4.36 core + `Init` (ZERO external imports), zero-trust
  (`--trust=0 -DwarningAsError=true`), kernel-checked formal proofs:
  0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `partial`,
  0 `unsafe`, 0 `opaque`, 0 `implemented_by`, 0 warnings.
-/

namespace ZedVerify.VrooomTwoOptStarPrefixSuffixSound

/-! ## Part 1: CVRPTW Instance & Ground-Truth O(n) Route Simulation -/

/-- Node specification for CVRPTW: time window `[twOpen, twClose]`, non-negative
    service duration `serviceTime`, and non-negative customer `demand`. -/
structure NodeSpec where
  twOpen      : Nat
  twClose     : Nat
  serviceTime : Nat
  demand      : Nat
deriving DecidableEq, Repr

/-- Immutable CVRPTW instance with vehicle capacity `capacity`, node specs, and
    an arbitrary (possibly asymmetric, possibly non-metric) non-negative
    travel-time matrix. Node `0` is the depot. -/
structure CvrptwInstance where
  numNodes   : Nat
  capacity   : Nat
  node       : Nat → NodeSpec
  travelTime : Nat → Nat → Nat

/-- Ground-truth O(n) forward time-window simulation of a non-empty node sequence
    `seg` entered at arrival time `arrTime`. Returns `some depTime` (departure time
    from the last node) iff every node in `seg` is visited within `[twOpen, twClose]`. -/
def simSegTw (inst : CvrptwInstance) : Nat → List Nat → Option Nat
  | _, [] => none
  | arrTime, [u] =>
    let nd := inst.node u
    if arrTime ≤ nd.twClose ∧ nd.twOpen ≤ nd.twClose then
      some (max arrTime nd.twOpen + nd.serviceTime)
    else
      none
  | arrTime, u :: v :: rest =>
    let nd := inst.node u
    if arrTime ≤ nd.twClose ∧ nd.twOpen ≤ nd.twClose then
      let dep := max arrTime nd.twOpen + nd.serviceTime
      simSegTw inst (dep + inst.travelTime u v) (v :: rest)
    else
      none

/-- Ground-truth O(n) cumulative demand of a node sequence. -/
def simSegLoad (inst : CvrptwInstance) : List Nat → Nat
  | [] => 0
  | u :: rest => (inst.node u).demand + simSegLoad inst rest

/-- Ground-truth O(n) cumulative travel time along a node sequence. -/
def simSegTravel (inst : CvrptwInstance) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | u :: v :: rest => inst.travelTime u v + simSegTravel inst (v :: rest)

/-- Full depot-to-depot node visit sequence `0 :: r ++ [0]` for customer list `r`. -/
def fullRoute (r : List Nat) : List Nat :=
  0 :: (r ++ [0])

/-- Ground-truth O(n) time-window simulation of route `r` departing depot `0`
    at `(node 0).twOpen`. -/
def simRouteTw (inst : CvrptwInstance) (r : List Nat) : Option Nat :=
  simSegTw inst (inst.node 0).twOpen (fullRoute r)

/-- Ground-truth O(n) total load of route `r`. -/
def simRouteLoad (inst : CvrptwInstance) (r : List Nat) : Nat :=
  simSegLoad inst (fullRoute r)

/-- Ground-truth O(n) total travel time of route `r`. -/
def simRouteTravel (inst : CvrptwInstance) (r : List Nat) : Nat :=
  simSegTravel inst (fullRoute r)

/-- Ground-truth time-window feasibility of route `r`. -/
abbrev TwFeasible (inst : CvrptwInstance) (r : List Nat) : Prop :=
  (simRouteTw inst r).isSome = true

/-- Ground-truth capacity feasibility of route `r`. -/
abbrev CapFeasible (inst : CvrptwInstance) (r : List Nat) : Prop :=
  simRouteLoad inst r ≤ inst.capacity

/-- Combined ground-truth CVRPTW feasibility of route `r`. -/
abbrev RouteFeasible (inst : CvrptwInstance) (r : List Nat) : Prop :=
  TwFeasible inst r ∧ CapFeasible inst r

theorem simSegTw_append_nonempty (inst : CvrptwInstance) :
    ∀ (s1 : List Nat) (u2 : Nat) (s2 : List Nat) (t : Nat) (hne : s1 ≠ []),
      simSegTw inst t (s1 ++ (u2 :: s2)) =
        match simSegTw inst t s1 with
        | none => none
        | some dep1 =>
          simSegTw inst (dep1 + inst.travelTime (s1.getLast hne) u2) (u2 :: s2)
  | [], _, _, _, hne => absurd rfl hne
  | [u1], u2, s2, t, _ => by
    simp only [List.singleton_append, simSegTw, List.getLast_singleton]
    split <;> rfl
  | u1 :: u1' :: r1, u2, s2, t, _ => by
    have hne' : u1' :: r1 ≠ [] := List.cons_ne_nil _ _
    have hlast : (u1 :: u1' :: r1).getLast (List.cons_ne_nil _ _) = (u1' :: r1).getLast hne' := rfl
    rw [hlast]
    simp only [List.cons_append, simSegTw]
    split
    · exact simSegTw_append_nonempty inst (u1' :: r1) u2 s2 _ hne'
    · rfl

theorem simSegLoad_append (inst : CvrptwInstance) :
    ∀ (s1 s2 : List Nat),
      simSegLoad inst (s1 ++ s2) = simSegLoad inst s1 + simSegLoad inst s2
  | [], s2 => by simp [simSegLoad]
  | u :: r1, s2 => by
    simp only [List.cons_append, simSegLoad, simSegLoad_append inst r1 s2]
    omega

theorem simSegTravel_append_nonempty (inst : CvrptwInstance) :
    ∀ (s1 : List Nat) (u2 : Nat) (s2 : List Nat) (hne : s1 ≠ []),
      simSegTravel inst (s1 ++ (u2 :: s2)) =
        simSegTravel inst s1 + inst.travelTime (s1.getLast hne) u2 +
          simSegTravel inst (u2 :: s2)
  | [], _, _, hne => absurd rfl hne
  | [u1], u2, s2, _ => by
    simp [simSegTravel]
  | u1 :: u1' :: r1, u2, s2, _ => by
    have hne' : u1' :: r1 ≠ [] := List.cons_ne_nil _ _
    have hlast : (u1 :: u1' :: r1).getLast (List.cons_ne_nil _ _) = (u1' :: r1).getLast hne' := rfl
    rw [hlast]
    simp only [List.cons_append, simSegTravel]
    rw [← List.cons_append, simSegTravel_append_nonempty inst (u1' :: r1) u2 s2 hne']
    omega

/-! ## Part 2: Ground-Truth O(n) Savelsbergh Forward Time Slack (Backward-DP & Direct Scan) -/

/-- Ground-truth O(n) Savelsbergh forward time slack at the start of service of the first
    node in `seg`, computed by the exact backward-DP recurrence from `vrptw_time_windows.zed`
    (`tw_propagate_route`):
      `F_u = min (twClose_u - es_u) (wait_v + F_v)`
    where `es_u = max arr twOpen_u` and `wait_v = max arr_v twOpen_v - arr_v`. -/
def simBackwardForwardSlack (inst : CvrptwInstance) : Nat → List Nat → Nat
  | _, [] => 0
  | arr, [u] =>
    let nd := inst.node u
    let es := max arr nd.twOpen
    nd.twClose - es
  | arr, u :: v :: rest =>
    let ndu := inst.node u
    let ndv := inst.node v
    let esu := max arr ndu.twOpen
    let arrv := esu + ndu.serviceTime + inst.travelTime u v
    let esv := max arrv ndv.twOpen
    let wv := esv - arrv
    min (ndu.twClose - esu) (wv + simBackwardForwardSlack inst arrv (v :: rest))

/-- Helper for direct O(n) Savelsbergh forward-time-slack scan with running cumulative
    waiting time `cumWait` (mirroring `tw_forward_slack_direct` in `vrptw_time_windows.zed`). -/
def simDirectForwardSlackAux (inst : CvrptwInstance) : Nat → Nat → List Nat → Nat
  | _, _, [] => 0
  | arr, cumWait, [u] =>
    let nd := inst.node u
    let es := max arr nd.twOpen
    (nd.twClose - es) + cumWait
  | arr, cumWait, u :: v :: rest =>
    let ndu := inst.node u
    let ndv := inst.node v
    let esu := max arr ndu.twOpen
    let arrv := esu + ndu.serviceTime + inst.travelTime u v
    let esv := max arrv ndv.twOpen
    let wv := esv - arrv
    min ((ndu.twClose - esu) + cumWait)
        (simDirectForwardSlackAux inst arrv (cumWait + wv) (v :: rest))

/-- Ground-truth direct O(n) Savelsbergh forward time slack:
    `F_0 = min_{j ≥ 0} ((twClose_j - es_j) + ∑_{k=1}^{j} wait_k)`. -/
def simDirectForwardSlack (inst : CvrptwInstance) (arr : Nat) (seg : List Nat) : Nat :=
  simDirectForwardSlackAux inst arr 0 seg

/-- Ground-truth arrival-time forward slack (`wait_0 + F_0`): maximum delay to arrival time `arr`
    at the first node of `seg` that keeps every time window in `seg` satisfied. -/
def simArrForwardSlack (inst : CvrptwInstance) : Nat → List Nat → Nat
  | _, [] => 0
  | arr, u :: rest =>
    let es := max arr (inst.node u).twOpen
    (es - arr) + simBackwardForwardSlack inst arr (u :: rest)

/-- Ground-truth O(n) route-level Savelsbergh forward time slack at depot `0`
    (departing at `(node 0).twOpen`, where initial waiting time is `0`). -/
def simRouteForwardSlack (inst : CvrptwInstance) (r : List Nat) : Nat :=
  simBackwardForwardSlack inst (inst.node 0).twOpen (fullRoute r)

/-- Ground-truth O(n) route-level direct Savelsbergh forward time slack at depot `0`. -/
def simRouteDirectForwardSlack (inst : CvrptwInstance) (r : List Nat) : Nat :=
  simDirectForwardSlack inst (inst.node 0).twOpen (fullRoute r)

theorem simDirectForwardSlackAux_add_shift (inst : CvrptwInstance) :
    ∀ (seg : List Nat) (arr c : Nat),
      seg ≠ [] →
      simDirectForwardSlackAux inst arr c seg =
        c + simBackwardForwardSlack inst arr seg
  | [], _, _, hne => absurd rfl hne
  | [u], arr, c, _ => by
    simp only [simDirectForwardSlackAux, simBackwardForwardSlack]
    omega
  | u :: v :: rest, arr, c, _ => by
    simp only [simDirectForwardSlackAux, simBackwardForwardSlack]
    have ih := simDirectForwardSlackAux_add_shift inst (v :: rest)
      (max arr (inst.node u).twOpen + (inst.node u).serviceTime + inst.travelTime u v)
      (c + (max (max arr (inst.node u).twOpen + (inst.node u).serviceTime + inst.travelTime u v)
            (inst.node v).twOpen -
            (max arr (inst.node u).twOpen + (inst.node u).serviceTime + inst.travelTime u v)))
      (List.cons_ne_nil _ _)
    rw [ih]
    omega

/-- Exact equivalence of Savelsbergh's direct cumulative-wait formula and backward-DP
    recurrence on all non-empty segments. -/
theorem simDirectForwardSlack_eq_simBackwardForwardSlack (inst : CvrptwInstance)
    (arr : Nat) (seg : List Nat) (hne : seg ≠ []) :
    simDirectForwardSlack inst arr seg = simBackwardForwardSlack inst arr seg := by
  unfold simDirectForwardSlack
  rw [simDirectForwardSlackAux_add_shift inst seg arr 0 hne]
  omega

/-! ## Part 3: O(1) Prefix/Suffix Segment Summary Semigroup (TW + Capacity + Travel) -/

/-- Exact O(1) monoidal/semigroup summary for a non-empty route segment `σ` from `first` to `last`:
    - `minDur`: pure service + travel duration across `σ` (zero waiting),
    - `earliestDep`: earliest departure time from `last` (entering `first` at `t = 0`),
    - `latestArr`: latest feasible arrival time at `first` preserving all windows in `σ`,
    - `load`: cumulative demand of all nodes in `σ`,
    - `travel`: cumulative travel time along all edges in `σ`,
    - `twFeasible`: whether `σ` admits any feasible arrival time. -/
structure SegSummary where
  first       : Nat
  last        : Nat
  minDur      : Nat
  earliestDep : Nat
  latestArr   : Nat
  load        : Nat
  travel      : Nat
  twFeasible  : Bool
deriving DecidableEq, Repr

/-- Well-formedness invariant: pure duration never exceeds earliest departure. -/
def SegSummary.WF (s : SegSummary) : Prop :=
  s.minDur ≤ s.earliestDep

/-- O(1) singleton summary for node `u`. -/
def singletonSummary (inst : CvrptwInstance) (u : Nat) : SegSummary :=
  let nd := inst.node u
  { first       := u
    last        := u
    minDur      := nd.serviceTime
    earliestDep := nd.twOpen + nd.serviceTime
    latestArr   := nd.twClose
    load        := nd.demand
    travel      := 0
    twFeasible  := decide (nd.twOpen ≤ nd.twClose) }

/-- O(1) associative concatenation of two segment summaries across edge `(s1.last, s2.first)`. -/
def concatSummary (inst : CvrptwInstance) (s1 s2 : SegSummary) : SegSummary :=
  let tau := inst.travelTime s1.last s2.first
  let ok := s1.twFeasible && s2.twFeasible && decide (s1.earliestDep + tau ≤ s2.latestArr)
  { first       := s1.first
    last        := s2.last
    minDur      := s1.minDur + tau + s2.minDur
    earliestDep := max (s1.earliestDep + tau + s2.minDur) s2.earliestDep
    latestArr   := min s1.latestArr (s2.latestArr - (s1.minDur + tau))
    load        := s1.load + s2.load
    travel      := s1.travel + tau + s2.travel
    twFeasible  := ok }

/-- Specification summary of a non-empty node sequence. -/
def summarizeSeg (inst : CvrptwInstance) : List Nat → SegSummary
  | [] =>
    { first := 0, last := 0, minDur := 0, earliestDep := 0,
      latestArr := 0, load := 0, travel := 0, twFeasible := false }
  | [u] => singletonSummary inst u
  | u :: v :: rest => concatSummary inst (singletonSummary inst u) (summarizeSeg inst (v :: rest))

theorem singletonSummary_wf (inst : CvrptwInstance) (u : Nat) :
    (singletonSummary inst u).WF := by
  simp only [SegSummary.WF, singletonSummary]
  omega

theorem concatSummary_wf (inst : CvrptwInstance) (s1 s2 : SegSummary) (h1 : s1.WF) :
    (concatSummary inst s1 s2).WF := by
  simp only [SegSummary.WF, concatSummary] at h1 ⊢
  omega

theorem summarizeSeg_wf (inst : CvrptwInstance) :
    ∀ (seg : List Nat), (summarizeSeg inst seg).WF
  | [] => by simp [SegSummary.WF, summarizeSeg]
  | [u] => singletonSummary_wf inst u
  | u :: v :: rest => concatSummary_wf inst _ _ (singletonSummary_wf inst u)

theorem summarizeSeg_first (inst : CvrptwInstance) :
    ∀ (u : Nat) (rest : List Nat), (summarizeSeg inst (u :: rest)).first = u
  | _, [] => rfl
  | _, _ :: _ => rfl

theorem summarizeSeg_last (inst : CvrptwInstance) :
    ∀ (seg : List Nat) (hne : seg ≠ []),
      (summarizeSeg inst seg).last = seg.getLast hne
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: v :: rest, _ => summarizeSeg_last inst (v :: rest) (List.cons_ne_nil _ _)

/-- Exact semigroup associativity of `concatSummary` across all 8 fields (TW, load, travel). -/
theorem concatSummary_assoc (inst : CvrptwInstance) (s1 s2 s3 : SegSummary)
    (h2 : s2.WF) :
    concatSummary inst (concatSummary inst s1 s2) s3 =
    concatSummary inst s1 (concatSummary inst s2 s3) := by
  simp only [SegSummary.WF] at h2
  simp only [concatSummary]
  congr 1
  · omega
  · omega
  · omega
  · omega
  · omega
  · cases hf1 : s1.twFeasible <;> cases hf2 : s2.twFeasible <;> cases hf3 : s3.twFeasible <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true]
    · by_cases hA : s1.earliestDep + inst.travelTime s1.last s2.first ≤ s2.latestArr <;>
      by_cases hB : s2.earliestDep + inst.travelTime s2.last s3.first ≤ s3.latestArr <;>
      by_cases hC :
        max (s1.earliestDep + inst.travelTime s1.last s2.first + s2.minDur) s2.earliestDep +
          inst.travelTime s2.last s3.first ≤ s3.latestArr <;>
      by_cases hD :
        s1.earliestDep + inst.travelTime s1.last s2.first ≤
          min s2.latestArr (s3.latestArr - (s2.minDur + inst.travelTime s2.last s3.first)) <;>
      simp [hA, hB, hC, hD] <;> omega

/-- Homomorphism: summarizing `s1 ++ (u2 :: s2)` equals `concatSummary` of the parts. -/
theorem summarizeSeg_append (inst : CvrptwInstance) :
    ∀ (s1 : List Nat) (u2 : Nat) (s2 : List Nat),
      s1 ≠ [] →
      summarizeSeg inst (s1 ++ (u2 :: s2)) =
        concatSummary inst (summarizeSeg inst s1) (summarizeSeg inst (u2 :: s2))
  | [], _, _, hne => absurd rfl hne
  | [u1], u2, s2, _ => rfl
  | u1 :: u1' :: r1, u2, s2, _ => by
    have hne' : u1' :: r1 ≠ [] := List.cons_ne_nil _ _
    simp only [List.cons_append, summarizeSeg]
    rw [← List.cons_append, summarizeSeg_append inst (u1' :: r1) u2 s2 hne']
    rw [concatSummary_assoc inst (singletonSummary inst u1) (summarizeSeg inst (u1' :: r1))
          (summarizeSeg inst (u2 :: s2)) (summarizeSeg_wf inst (u1' :: r1))]

/-! ## Part 4: Master Semantic Equivalence (`SegSummary` ↔ Ground-Truth O(n) Simulation) -/

/-- Exact load equivalence: `(summarizeSeg inst seg).load = simSegLoad inst seg`. -/
theorem summarizeSeg_load_eq_simSegLoad (inst : CvrptwInstance) :
    ∀ (seg : List Nat), (summarizeSeg inst seg).load = simSegLoad inst seg
  | [] => rfl
  | [u] => by simp [summarizeSeg, singletonSummary, simSegLoad]
  | u :: v :: rest => by
    simp only [summarizeSeg, concatSummary, singletonSummary, simSegLoad,
      summarizeSeg_load_eq_simSegLoad inst (v :: rest)]

/-- Exact travel-time equivalence: `(summarizeSeg inst seg).travel = simSegTravel inst seg`. -/
theorem summarizeSeg_travel_eq_simSegTravel (inst : CvrptwInstance) :
    ∀ (seg : List Nat), (summarizeSeg inst seg).travel = simSegTravel inst seg
  | [] => rfl
  | [u] => rfl
  | u :: v :: rest => by
    simp only [summarizeSeg, concatSummary, singletonSummary, simSegTravel,
      summarizeSeg_first, summarizeSeg_travel_eq_simSegTravel inst (v :: rest)]
    omega

/-- Exact time-window transfer characterization:
    `simSegTw inst t seg = some d` iff
    `s.twFeasible = true ∧ t ≤ s.latestArr ∧ d = max (t + s.minDur) s.earliestDep`. -/
theorem simSegTw_eq_some_iff (inst : CvrptwInstance) :
    ∀ (seg : List Nat) (t d : Nat),
      seg ≠ [] →
      (simSegTw inst t seg = some d ↔
        (summarizeSeg inst seg).twFeasible = true ∧
        t ≤ (summarizeSeg inst seg).latestArr ∧
        d = max (t + (summarizeSeg inst seg).minDur) (summarizeSeg inst seg).earliestDep)
  | [], _, _, hne => absurd rfl hne
  | [u], t, d, _ => by
    simp only [simSegTw, summarizeSeg, singletonSummary, decide_eq_true_eq]
    split
    · next h =>
      constructor
      · intro heq
        injection heq with hd
        refine ⟨h.2, h.1, ?_⟩
        omega
      · intro ⟨_, _, hd⟩
        congr 1
        omega
    · next h =>
      constructor
      · intro hc; exact absurd hc (by simp)
      · intro ⟨h1, h2, _⟩; exact absurd ⟨h2, h1⟩ h
  | u :: v :: rest, t, d, _ => by
    have hne : v :: rest ≠ [] := List.cons_ne_nil _ _
    have ih := simSegTw_eq_some_iff inst (v :: rest)
    have hwf := summarizeSeg_wf inst (v :: rest)
    simp only [SegSummary.WF] at hwf
    simp only [simSegTw, summarizeSeg, concatSummary, singletonSummary,
      summarizeSeg_first, Bool.and_eq_true, decide_eq_true_eq]
    split
    · next h =>
      rw [ih _ d hne]
      constructor
      · intro ⟨hfv, htv, hdv⟩
        refine ⟨⟨⟨h.2, hfv⟩, ?_⟩, ?_, ?_⟩ <;> omega
      · intro ⟨⟨⟨_, hfv⟩, hlink⟩, htl, hdd⟩
        refine ⟨hfv, ?_, ?_⟩ <;> omega
    · next h =>
      constructor
      · intro hc; exact absurd hc (by simp)
      · intro ⟨⟨⟨hu, _⟩, _⟩, htl, _⟩
        exact absurd ⟨by omega, hu⟩ h

/-- Corollary: `simSegTw inst t seg` succeeds iff `s.twFeasible = true ∧ t ≤ s.latestArr`. -/
theorem simSegTw_isSome_iff (inst : CvrptwInstance) (seg : List Nat) (t : Nat) (hne : seg ≠ []) :
    (simSegTw inst t seg).isSome = true ↔
      (summarizeSeg inst seg).twFeasible = true ∧ t ≤ (summarizeSeg inst seg).latestArr := by
  constructor
  · intro h
    cases hval : simSegTw inst t seg with
    | none => rw [hval] at h; exact absurd h (by decide)
    | some d =>
      have ⟨hf, hle, _⟩ := (simSegTw_eq_some_iff inst seg t d hne).mp hval
      exact ⟨hf, hle⟩
  · intro ⟨hf, hle⟩
    have hsome := (simSegTw_eq_some_iff inst seg t
      (max (t + (summarizeSeg inst seg).minDur) (summarizeSeg inst seg).earliestDep) hne).mpr
      ⟨hf, hle, rfl⟩
    rw [hsome]
    rfl

/-- Starting any segment `u :: rest` at `(node u).twOpen` never exceeds `earliestDep`
    with pure duration `twOpen + minDur`. -/
theorem twOpen_add_minDur_le_earliestDep (inst : CvrptwInstance) :
    ∀ (u : Nat) (rest : List Nat),
      (inst.node u).twOpen + (summarizeSeg inst (u :: rest)).minDur ≤
        (summarizeSeg inst (u :: rest)).earliestDep
  | u, [] => by
    simp only [summarizeSeg, singletonSummary]
    omega
  | u, v :: rest => by
    simp only [summarizeSeg, concatSummary, singletonSummary]
    omega

/-- Any TW-feasible segment `u :: rest` satisfies `(node u).twOpen ≤ latestArr`. -/
theorem summarizeSeg_twFeasible_imp_twOpen_le_latestArr (inst : CvrptwInstance) :
    ∀ (u : Nat) (rest : List Nat),
      (summarizeSeg inst (u :: rest)).twFeasible = true →
      (inst.node u).twOpen ≤ (summarizeSeg inst (u :: rest)).latestArr
  | u, [] => by
    simp only [summarizeSeg, singletonSummary, decide_eq_true_eq]
    intro h; exact h
  | u, v :: rest => by
    intro h
    simp only [summarizeSeg, concatSummary, singletonSummary, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨hu, _⟩, hlink⟩
    have hlink' := of_decide_eq_true hlink
    omega

/-- For any TW-feasible prefix `0 :: P`, the O(n) simulated departure time from `0 :: P`
    when departing depot `0` at `(node 0).twOpen` equals `(summarizeSeg inst (0 :: P)).earliestDep`. -/
theorem simSegTw_prefix_eq_earliestDep (inst : CvrptwInstance) (P : List Nat)
    (hf : (summarizeSeg inst (0 :: P)).twFeasible = true) :
    simSegTw inst (inst.node 0).twOpen (0 :: P) =
      some (summarizeSeg inst (0 :: P)).earliestDep := by
  have hle := summarizeSeg_twFeasible_imp_twOpen_le_latestArr inst 0 P hf
  have hdur := twOpen_add_minDur_le_earliestDep inst 0 P
  exact (simSegTw_eq_some_iff inst (0 :: P) (inst.node 0).twOpen
    (summarizeSeg inst (0 :: P)).earliestDep (List.cons_ne_nil _ _)).mpr
    ⟨hf, hle, by omega⟩

/-! ## Part 5: Exact Equality of O(1) Forward Time Slack and Full O(n) Simulation -/

/-- Exact equality between O(n) Savelsbergh backward-DP forward time slack and the
    O(1) segment summary formula `latestArr - max arr twOpen` for every feasible segment. -/
theorem simBackwardForwardSlack_eq_latestArr_sub_start (inst : CvrptwInstance) :
    ∀ (u : Nat) (rest : List Nat) (arr : Nat),
      (simSegTw inst arr (u :: rest)).isSome = true →
      simBackwardForwardSlack inst arr (u :: rest) =
        (summarizeSeg inst (u :: rest)).latestArr - max arr (inst.node u).twOpen
  | u, [], arr, hfeas => by
    simp only [simBackwardForwardSlack, summarizeSeg, singletonSummary]
  | u, v :: rest, arr, hfeas => by
    have hfeas' := (simSegTw_isSome_iff inst (u :: v :: rest) arr (List.cons_ne_nil _ _)).mp hfeas
    simp only [summarizeSeg, concatSummary, singletonSummary, summarizeSeg_first,
      Bool.and_eq_true, decide_eq_true_eq] at hfeas'
    have ⟨⟨⟨hu, hfv⟩, hlink⟩, htl⟩ := hfeas'
    let esu := max arr (inst.node u).twOpen
    let tau := inst.travelTime u v
    let arrv := esu + (inst.node u).serviceTime + tau
    have harrv_le : arrv ≤ (summarizeSeg inst (v :: rest)).latestArr := by
      have h1 : arr ≤ (summarizeSeg inst (v :: rest)).latestArr - ((inst.node u).serviceTime + tau) :=
        Nat.le_trans htl (Nat.min_le_right _ _)
      omega
    have hfeas_v : (simSegTw inst arrv (v :: rest)).isSome = true :=
      (simSegTw_isSome_iff inst (v :: rest) arrv (List.cons_ne_nil _ _)).mpr ⟨hfv, harrv_le⟩
    have ih := simBackwardForwardSlack_eq_latestArr_sub_start inst v rest arrv hfeas_v
    have hopen_v := summarizeSeg_twFeasible_imp_twOpen_le_latestArr inst v rest hfv
    simp only [simBackwardForwardSlack, summarizeSeg, concatSummary, singletonSummary,
      summarizeSeg_first]
    rw [ih]
    omega

/-- Exact equality between O(n) Savelsbergh direct cumulative-wait forward time slack and
    `latestArr - max arr twOpen` for every feasible segment. -/
theorem simDirectForwardSlack_eq_latestArr_sub_start (inst : CvrptwInstance)
    (u : Nat) (rest : List Nat) (arr : Nat)
    (hfeas : (simSegTw inst arr (u :: rest)).isSome = true) :
    simDirectForwardSlack inst arr (u :: rest) =
      (summarizeSeg inst (u :: rest)).latestArr - max arr (inst.node u).twOpen := by
  rw [simDirectForwardSlack_eq_simBackwardForwardSlack inst arr (u :: rest) (List.cons_ne_nil _ _)]
  exact simBackwardForwardSlack_eq_latestArr_sub_start inst u rest arr hfeas

/-- Exact equality between O(n) arrival-time forward slack (`wait_0 + F_0`) and
    `latestArr - arr` for every feasible segment. -/
theorem simArrForwardSlack_eq_latestArr_sub_arr (inst : CvrptwInstance)
    (u : Nat) (rest : List Nat) (arr : Nat)
    (hfeas : (simSegTw inst arr (u :: rest)).isSome = true) :
    simArrForwardSlack inst arr (u :: rest) =
      (summarizeSeg inst (u :: rest)).latestArr - arr := by
  have hfeas' := (simSegTw_isSome_iff inst (u :: rest) arr (List.cons_ne_nil _ _)).mp hfeas
  have hopen := summarizeSeg_twFeasible_imp_twOpen_le_latestArr inst u rest hfeas'.1
  simp only [simArrForwardSlack]
  rw [simBackwardForwardSlack_eq_latestArr_sub_start inst u rest arr hfeas]
  omega

/-- Exact delay-tolerance theorem: for any feasible segment `seg` at arrival time `arr`,
    delaying arrival by `δ` keeps the entire segment feasible iff `δ ≤ simArrForwardSlack`. -/
theorem simArrForwardSlack_exact_delay_tolerance (inst : CvrptwInstance)
    (u : Nat) (rest : List Nat) (arr δ : Nat)
    (hfeas : (simSegTw inst arr (u :: rest)).isSome = true) :
    (simSegTw inst (arr + δ) (u :: rest)).isSome = true ↔
      δ ≤ simArrForwardSlack inst arr (u :: rest) := by
  have hbase := (simSegTw_isSome_iff inst (u :: rest) arr (List.cons_ne_nil _ _)).mp hfeas
  rw [simSegTw_isSome_iff inst (u :: rest) (arr + δ) (List.cons_ne_nil _ _)]
  rw [simArrForwardSlack_eq_latestArr_sub_arr inst u rest arr hfeas]
  constructor
  · intro ⟨_, hle⟩; omega
  · intro hδ; exact ⟨hbase.1, by omega⟩

/-- O(1) concatenated route forward-time-slack from prefix summary `p` and suffix summary `s`. -/
def o1ConcatRouteForwardSlack (inst : CvrptwInstance) (p s : SegSummary) : Nat :=
  (concatSummary inst p s).latestArr - (inst.node 0).twOpen

/-- O(1) concatenated seam forward-time-slack at the start of suffix `s` after prefix `p`. -/
def o1ConcatSeamForwardSlack (inst : CvrptwInstance) (p s : SegSummary) : Nat :=
  s.latestArr - max (p.earliestDep + inst.travelTime p.last s.first) (inst.node s.first).twOpen

/-- Master Forward-Time-Slack Concatenation Theorem (Route Level):
    For any prefix `P` and suffix `S` forming a TW-feasible route `P ++ S`, the O(1)
    concatenated forward time slack from `(summarizeSeg (0 :: P), summarizeSeg (S ++ [0]))`
    equals BOTH the full O(n) backward-DP Savelsbergh forward time slack AND the full O(n)
    direct cumulative-wait Savelsbergh forward time slack of `P ++ S`. -/
theorem o1ConcatRouteForwardSlack_eq_simRouteForwardSlack (inst : CvrptwInstance)
    (P S : List Nat) (hfeas : TwFeasible inst (P ++ S)) :
    o1ConcatRouteForwardSlack inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) =
      simRouteForwardSlack inst (P ++ S) ∧
    o1ConcatRouteForwardSlack inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) =
      simRouteDirectForwardSlack inst (P ++ S) := by
  have hsplit : fullRoute (P ++ S) = (0 :: P) ++ (S ++ [0]) := by
    simp [fullRoute, List.append_assoc]
  have hne_s : S ++ [0] ≠ [] := List.append_ne_nil_of_right_ne_nil S (List.cons_ne_nil 0 [])
  obtain ⟨u, srest, hs⟩ := List.exists_cons_of_ne_nil hne_s
  have hsum :
      summarizeSeg inst (fullRoute (P ++ S)) =
        concatSummary inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) := by
    rw [hsplit, hs]
    exact summarizeSeg_append inst (0 :: P) u srest (List.cons_ne_nil _ _)
  have hbwd := simBackwardForwardSlack_eq_latestArr_sub_start inst 0 ((P ++ S) ++ [0])
    (inst.node 0).twOpen hfeas
  have hdir := simDirectForwardSlack_eq_latestArr_sub_start inst 0 ((P ++ S) ++ [0])
    (inst.node 0).twOpen hfeas
  have hmax : max (inst.node 0).twOpen (inst.node 0).twOpen = (inst.node 0).twOpen :=
    Nat.max_self _
  unfold o1ConcatRouteForwardSlack simRouteForwardSlack simRouteDirectForwardSlack fullRoute at *
  rw [← hsum, hbwd, hdir, hmax]
  exact ⟨rfl, rfl⟩

/-- Master Forward-Time-Slack Concatenation Theorem (Seam Level):
    At the concatenation seam between prefix `0 :: P` and suffix `S ++ [0]`, the O(1)
    seam forward time slack equals the full O(n) Savelsbergh forward time slack of `S ++ [0]`
    at the simulated arrival time from `0 :: P`. -/
theorem o1ConcatSeamForwardSlack_eq_simSeamForwardSlack (inst : CvrptwInstance)
    (P S : List Nat) (hfeas : TwFeasible inst (P ++ S)) :
    ∃ depP : Nat,
      simSegTw inst (inst.node 0).twOpen (0 :: P) = some depP ∧
      let u := (S ++ [0]).head (List.append_ne_nil_of_right_ne_nil S (List.cons_ne_nil 0 []))
      let arrSeam := depP + inst.travelTime ((0 :: P).getLast (List.cons_ne_nil _ _)) u
      o1ConcatSeamForwardSlack inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) =
        simBackwardForwardSlack inst arrSeam (S ++ [0]) ∧
      o1ConcatSeamForwardSlack inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) =
        simDirectForwardSlack inst arrSeam (S ++ [0]) := by
  have hsplit : fullRoute (P ++ S) = (0 :: P) ++ (S ++ [0]) := by
    simp [fullRoute, List.append_assoc]
  have hne_s : S ++ [0] ≠ [] := List.append_ne_nil_of_right_ne_nil S (List.cons_ne_nil 0 [])
  obtain ⟨u, srest, hs⟩ := List.exists_cons_of_ne_nil hne_s
  have htw : (simSegTw inst (inst.node 0).twOpen ((0 :: P) ++ (u :: srest))).isSome = true := by
    simpa [TwFeasible, simRouteTw, hsplit, hs] using hfeas
  rw [simSegTw_append_nonempty inst (0 :: P) u srest (inst.node 0).twOpen (List.cons_ne_nil _ _)] at htw
  cases hpref : simSegTw inst (inst.node 0).twOpen (0 :: P) with
  | none =>
    simp [hpref] at htw
  | some depP =>
    simp only [hpref] at htw
    have hpf_is : (simSegTw inst (inst.node 0).twOpen (0 :: P)).isSome = true := by
      rw [hpref]; rfl
    have hpf_tw := ((simSegTw_isSome_iff inst (0 :: P) (inst.node 0).twOpen (List.cons_ne_nil _ _)).mp hpf_is).1
    have hdep_eq : depP = (summarizeSeg inst (0 :: P)).earliestDep := by
      have h1 := simSegTw_prefix_eq_earliestDep inst P hpf_tw
      rw [hpref] at h1
      injection h1
    refine ⟨depP, rfl, ?_⟩
    have hbwd := simBackwardForwardSlack_eq_latestArr_sub_start inst u srest
      (depP + inst.travelTime ((0 :: P).getLast (List.cons_ne_nil _ _)) u) htw
    have hdir := simDirectForwardSlack_eq_latestArr_sub_start inst u srest
      (depP + inst.travelTime ((0 :: P).getLast (List.cons_ne_nil _ _)) u) htw
    rw [hdep_eq] at hbwd hdir
    simp only [o1ConcatSeamForwardSlack, hs, List.head_cons,
      summarizeSeg_first, summarizeSeg_last inst (0 :: P) (List.cons_ne_nil _ _), hdep_eq]
    rw [hbwd, hdir]
    exact ⟨rfl, rfl⟩

/-- Exact delay tolerance of `o1ConcatRouteForwardSlack`: delaying depot departure of `P ++ S`
    by `δ` remains TW-feasible iff `δ ≤ o1ConcatRouteForwardSlack`. -/
theorem o1ConcatRouteForwardSlack_exact_delay_tolerance (inst : CvrptwInstance)
    (P S : List Nat) (δ : Nat) (hfeas : TwFeasible inst (P ++ S)) :
    (simSegTw inst ((inst.node 0).twOpen + δ) (fullRoute (P ++ S))).isSome = true ↔
      δ ≤ o1ConcatRouteForwardSlack inst
            (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) := by
  have hEq := (o1ConcatRouteForwardSlack_eq_simRouteForwardSlack inst P S hfeas).1
  rw [hEq]
  have htol := simArrForwardSlack_exact_delay_tolerance inst 0 ((P ++ S) ++ [0])
    (inst.node 0).twOpen δ hfeas
  have hwait0 : simArrForwardSlack inst (inst.node 0).twOpen (0 :: ((P ++ S) ++ [0])) =
      simRouteForwardSlack inst (P ++ S) := by
    simp only [simArrForwardSlack, simRouteForwardSlack, fullRoute, Nat.max_self, Nat.sub_self,
      Nat.zero_add]
  rw [hwait0] at htol
  exact htol

/-! ## Part 6: O(n) Prefix & Suffix Table Builders and Precomputation Soundness -/

/-- Auxiliary O(n) left-to-right prefix table builder. -/
def buildPrefixTableAux (inst : CvrptwInstance) : SegSummary → List Nat → List SegSummary
  | cur, [] => [cur]
  | cur, u :: rest =>
    cur :: buildPrefixTableAux inst (concatSummary inst cur (singletonSummary inst u)) rest

/-- O(n) prefix summary table for a non-empty route sequence `seq`:
    entry `k` equals `summarizeSeg inst (seq.take (k + 1))`. -/
def buildPrefixTable (inst : CvrptwInstance) : List Nat → List SegSummary
  | [] => []
  | u :: rest => buildPrefixTableAux inst (singletonSummary inst u) rest

/-- O(n) suffix summary table for a non-empty route sequence `seq`:
    entry `k` equals `summarizeSeg inst (seq.drop k)`. -/
def buildSuffixTable (inst : CvrptwInstance) : List Nat → List SegSummary
  | [] => []
  | [u] => [singletonSummary inst u]
  | u :: v :: rest =>
    let tail := buildSuffixTable inst (v :: rest)
    match tail with
    | [] => [singletonSummary inst u]
    | hd :: _ => concatSummary inst (singletonSummary inst u) hd :: tail

theorem buildPrefixTableAux_length (inst : CvrptwInstance) :
    ∀ (cur : SegSummary) (rest : List Nat),
      (buildPrefixTableAux inst cur rest).length = rest.length + 1
  | _, [] => rfl
  | cur, u :: rest => by
    simp [buildPrefixTableAux, buildPrefixTableAux_length inst _ rest]

theorem buildPrefixTable_length (inst : CvrptwInstance) :
    ∀ (seq : List Nat), (buildPrefixTable inst seq).length = seq.length
  | [] => rfl
  | u :: rest => by
    simp [buildPrefixTable, buildPrefixTableAux_length]

theorem buildSuffixTable_length (inst : CvrptwInstance) :
    ∀ (seq : List Nat), (buildSuffixTable inst seq).length = seq.length
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    have hlen := buildSuffixTable_length inst (v :: rest)
    simp only [buildSuffixTable]
    cases htail : buildSuffixTable inst (v :: rest) with
    | nil =>
      rw [htail] at hlen
      simp at hlen
    | cons hd tl =>
      rw [htail] at hlen
      simp only [List.length_cons] at hlen ⊢
      omega

theorem buildPrefixTableAux_getElem (inst : CvrptwInstance) :
    ∀ (pref rest : List Nat) (_ : pref ≠ []) (k : Nat)
      (hk : k < (buildPrefixTableAux inst (summarizeSeg inst pref) rest).length),
      (buildPrefixTableAux inst (summarizeSeg inst pref) rest)[k] =
        summarizeSeg inst (pref ++ rest.take k)
  | pref, [], _, 0, _ => by
    simp [buildPrefixTableAux]
  | pref, [], _, k + 1, hk => by
    simp [buildPrefixTableAux] at hk
  | pref, u :: rest, _, 0, _ => by
    simp [buildPrefixTableAux]
  | pref, u :: rest, hne, k + 1, hk => by
    simp only [buildPrefixTableAux, List.getElem_cons_succ, List.take_succ_cons]
    have hcat :
        concatSummary inst (summarizeSeg inst pref) (singletonSummary inst u) =
          summarizeSeg inst (pref ++ [u]) := by
      exact (summarizeSeg_append inst pref u [] hne).symm
    have hne' : pref ++ [u] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [u]
    have hk' : k < (buildPrefixTableAux inst (summarizeSeg inst (pref ++ [u])) rest).length := by
      rw [buildPrefixTableAux_length]
      simp only [buildPrefixTableAux, List.length_cons, buildPrefixTableAux_length] at hk
      omega
    have ih := buildPrefixTableAux_getElem inst (pref ++ [u]) rest hne' k hk'
    have hsimp :
        (buildPrefixTableAux inst
          (concatSummary inst (summarizeSeg inst pref) (singletonSummary inst u)) rest)[k]'(by
            rw [buildPrefixTableAux_length]
            simp only [buildPrefixTableAux, List.length_cons, buildPrefixTableAux_length] at hk
            omega) =
        (buildPrefixTableAux inst (summarizeSeg inst (pref ++ [u])) rest)[k]'hk' := by
      simp only [hcat]
    rw [hsimp, ih, List.append_assoc, List.singleton_append]

/-- Exact soundness of O(n) prefix table precomputation:
    for any route `r` and cut `k ≤ r.length`, `(buildPrefixTable inst (fullRoute r))[k]`
    equals `summarizeSeg inst (0 :: r.take k)`. -/
theorem buildPrefixTable_route_sound (inst : CvrptwInstance) (r : List Nat) (k : Nat)
    (hk : k ≤ r.length) :
    (buildPrefixTable inst (fullRoute r))[k]'(by
      rw [buildPrefixTable_length]; simp [fullRoute]; omega) =
      summarizeSeg inst (0 :: r.take k) := by
  have htake : (r ++ [0]).take k = r.take k := by
    rw [List.take_append_of_le_length hk]
  simp only [fullRoute, buildPrefixTable]
  have hspec := buildPrefixTableAux_getElem inst [0] (r ++ [0]) (List.cons_ne_nil _ _) k (by
    rw [buildPrefixTableAux_length]; simp; omega)
  simpa [summarizeSeg, htake] using hspec

theorem buildSuffixTable_head (inst : CvrptwInstance) :
    ∀ (u : Nat) (rest : List Nat),
      (buildSuffixTable inst (u :: rest)).head? = some (summarizeSeg inst (u :: rest))
  | u, [] => rfl
  | u, v :: rest => by
    have ih := buildSuffixTable_head inst v rest
    simp only [buildSuffixTable]
    cases htail : buildSuffixTable inst (v :: rest) with
    | nil =>
      rw [htail] at ih
      simp at ih
    | cons hd tl =>
      rw [htail] at ih
      simp only [List.head?_cons, Option.some.injEq] at ih
      subst ih
      rfl

theorem buildSuffixTable_cons_cons (inst : CvrptwInstance) (u v : Nat) (rest : List Nat) :
    buildSuffixTable inst (u :: v :: rest) =
      concatSummary inst (singletonSummary inst u) (summarizeSeg inst (v :: rest)) ::
        buildSuffixTable inst (v :: rest) := by
  have hhd := buildSuffixTable_head inst v rest
  simp only [buildSuffixTable]
  cases htail : buildSuffixTable inst (v :: rest) with
  | nil =>
    rw [htail] at hhd
    simp at hhd
  | cons hd tl =>
    rw [htail] at hhd
    simp only [List.head?_cons, Option.some.injEq] at hhd
    rw [hhd]

theorem buildSuffixTable_getElem (inst : CvrptwInstance) :
    ∀ (seq : List Nat) (k : Nat) (hk : k < (buildSuffixTable inst seq).length),
      (buildSuffixTable inst seq)[k] = summarizeSeg inst (seq.drop k)
  | [], _, hk => by simp [buildSuffixTable] at hk
  | [u], 0, _ => rfl
  | [u], k + 1, hk => by simp [buildSuffixTable] at hk
  | u :: v :: rest, 0, _ => by
    simp only [buildSuffixTable_cons_cons, List.getElem_cons_zero, List.drop_zero, summarizeSeg]
  | u :: v :: rest, k + 1, hk => by
    simp only [buildSuffixTable_cons_cons, List.getElem_cons_succ, List.drop_succ_cons]
    have hk' : k < (buildSuffixTable inst (v :: rest)).length := by
      rw [buildSuffixTable_cons_cons, List.length_cons] at hk
      omega
    exact buildSuffixTable_getElem inst (v :: rest) k hk'

/-- Exact soundness of O(n) suffix table precomputation:
    for any route `r` and cut `k ≤ r.length`, `(buildSuffixTable inst (fullRoute r))[k + 1]`
    equals `summarizeSeg inst (r.drop k ++ [0])`. -/
theorem buildSuffixTable_route_sound (inst : CvrptwInstance) (r : List Nat) (k : Nat)
    (hk : k ≤ r.length) :
    (buildSuffixTable inst (fullRoute r))[k + 1]'(by
      rw [buildSuffixTable_length]; simp [fullRoute]; omega) =
      summarizeSeg inst (r.drop k ++ [0]) := by
  have hdrop : (fullRoute r).drop (k + 1) = r.drop k ++ [0] := by
    simp [fullRoute, List.drop_append_of_le_length hk]
  rw [buildSuffixTable_getElem, hdrop]

/-! ## Part 7: Inter-Route 2-opt* O(1) Evaluation Soundness & Completeness -/

/-- O(1) time-window feasibility check for a concatenated route `p ++ s`. -/
def evalConcatTwO1 (inst : CvrptwInstance) (p s : SegSummary) : Bool :=
  let j := concatSummary inst p s
  j.twFeasible && decide ((inst.node 0).twOpen ≤ j.latestArr)

/-- O(1) capacity feasibility check for a concatenated route `p ++ s`. -/
def evalConcatCapO1 (inst : CvrptwInstance) (p s : SegSummary) : Bool :=
  decide ((concatSummary inst p s).load ≤ inst.capacity)

/-- O(1) combined CVRPTW (time-window + capacity) feasibility check for `p ++ s`. -/
def evalConcatRouteO1 (inst : CvrptwInstance) (p s : SegSummary) : Bool :=
  evalConcatTwO1 inst p s && evalConcatCapO1 inst p s

/-- O(1) inter-route 2-opt* feasibility check for exchanging tails `(sA, sB)`
    between routes `(pA, sA)` and `(pB, sB)`, producing `(pA ++ sB)` and `(pB ++ sA)`. -/
def evalTwoOptStarO1 (inst : CvrptwInstance) (pA _sA pB _sB : SegSummary) : Bool :=
  evalConcatRouteO1 inst pA _sB && evalConcatRouteO1 inst pB _sA

/-- O(1) table-indexed inter-route 2-opt* feasibility check using precomputed
    prefix/suffix tables of routes `rA` and `rB` at cut indices `cutA`, `cutB`. -/
def evalTwoOptStarTablesO1 (inst : CvrptwInstance)
    (prefA suffA prefB suffB : List SegSummary) (cutA cutB : Nat) : Bool :=
  match prefA[cutA]?, suffB[cutB + 1]?, prefB[cutB]?, suffA[cutA + 1]? with
  | some pA, some sB, some pB, some sA =>
    evalConcatRouteO1 inst pA sB && evalConcatRouteO1 inst pB sA
  | _, _, _, _ => false

/-- O(1) exact time-window soundness & completeness for prefix/suffix concatenation. -/
theorem evalConcatTwO1_sound_and_complete (inst : CvrptwInstance) (P S : List Nat) :
    evalConcatTwO1 inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) = true ↔
      TwFeasible inst (P ++ S) := by
  have hsplit : fullRoute (P ++ S) = (0 :: P) ++ (S ++ [0]) := by
    simp [fullRoute, List.append_assoc]
  have hne_s : S ++ [0] ≠ [] := List.append_ne_nil_of_right_ne_nil S (List.cons_ne_nil 0 [])
  obtain ⟨u, srest, hs⟩ := List.exists_cons_of_ne_nil hne_s
  have hsum :
      concatSummary inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) =
        summarizeSeg inst (fullRoute (P ++ S)) := by
    rw [hsplit, hs]
    exact (summarizeSeg_append inst (0 :: P) u srest (List.cons_ne_nil _ _)).symm
  unfold evalConcatTwO1 TwFeasible simRouteTw
  rw [hsum, Bool.and_eq_true, decide_eq_true_eq]
  exact (simSegTw_isSome_iff inst (fullRoute (P ++ S)) (inst.node 0).twOpen
    (List.cons_ne_nil _ _)).symm

/-- O(1) exact capacity soundness & completeness for prefix/suffix concatenation. -/
theorem evalConcatCapO1_sound_and_complete (inst : CvrptwInstance) (P S : List Nat) :
    evalConcatCapO1 inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) = true ↔
      CapFeasible inst (P ++ S) := by
  have hsplit : fullRoute (P ++ S) = (0 :: P) ++ (S ++ [0]) := by
    simp [fullRoute, List.append_assoc]
  unfold evalConcatCapO1 CapFeasible simRouteLoad
  simp only [concatSummary, decide_eq_true_eq,
    summarizeSeg_load_eq_simSegLoad, hsplit, simSegLoad_append]

/-- O(1) exact combined CVRPTW soundness & completeness for prefix/suffix concatenation. -/
theorem evalConcatRouteO1_sound_and_complete (inst : CvrptwInstance) (P S : List Nat) :
    evalConcatRouteO1 inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) = true ↔
      RouteFeasible inst (P ++ S) := by
  unfold evalConcatRouteO1 RouteFeasible
  rw [Bool.and_eq_true, evalConcatTwO1_sound_and_complete, evalConcatCapO1_sound_and_complete]

/-- Master Inter-Route 2-opt* O(1) Soundness & Completeness Theorem:
    O(1) prefix/suffix concatenation accepts `(P_A, S_A) × (P_B, S_B)` iff BOTH offspring
    routes `P_A ++ S_B` and `P_B ++ S_A` are CVRPTW-feasible under full O(n) simulation. -/
theorem evalTwoOptStarO1_sound_and_complete (inst : CvrptwInstance)
    (PA SA PB SB : List Nat) :
    evalTwoOptStarO1 inst
      (summarizeSeg inst (0 :: PA)) (summarizeSeg inst (SA ++ [0]))
      (summarizeSeg inst (0 :: PB)) (summarizeSeg inst (SB ++ [0])) = true ↔
      RouteFeasible inst (PA ++ SB) ∧ RouteFeasible inst (PB ++ SA) := by
  unfold evalTwoOptStarO1
  rw [Bool.and_eq_true,
    evalConcatRouteO1_sound_and_complete inst PA SB,
    evalConcatRouteO1_sound_and_complete inst PB SA]

/-- Master Table-Indexed 2-opt* O(1) Soundness & Completeness Theorem:
    Using precomputed O(n) prefix/suffix tables for routes `rA` and `rB`, cutting at
    `cutA ≤ rA.length` and `cutB ≤ rB.length` matches full O(n) simulation of
    `(rA.take cutA ++ rB.drop cutB)` and `(rB.take cutB ++ rA.drop cutA)`. -/
theorem evalTwoOptStarTablesO1_sound_and_complete (inst : CvrptwInstance)
    (rA rB : List Nat) (cutA cutB : Nat)
    (hA : cutA ≤ rA.length) (hB : cutB ≤ rB.length) :
    evalTwoOptStarTablesO1 inst
      (buildPrefixTable inst (fullRoute rA)) (buildSuffixTable inst (fullRoute rA))
      (buildPrefixTable inst (fullRoute rB)) (buildSuffixTable inst (fullRoute rB))
      cutA cutB = true ↔
      RouteFeasible inst (rA.take cutA ++ rB.drop cutB) ∧
      RouteFeasible inst (rB.take cutB ++ rA.drop cutA) := by
  have hpA_len : cutA < (buildPrefixTable inst (fullRoute rA)).length := by
    rw [buildPrefixTable_length]; simp [fullRoute]; omega
  have hsB_len : cutB + 1 < (buildSuffixTable inst (fullRoute rB)).length := by
    rw [buildSuffixTable_length]; simp [fullRoute]; omega
  have hpB_len : cutB < (buildPrefixTable inst (fullRoute rB)).length := by
    rw [buildPrefixTable_length]; simp [fullRoute]; omega
  have hsA_len : cutA + 1 < (buildSuffixTable inst (fullRoute rA)).length := by
    rw [buildSuffixTable_length]; simp [fullRoute]; omega
  unfold evalTwoOptStarTablesO1
  rw [List.getElem?_eq_getElem hpA_len, List.getElem?_eq_getElem hsB_len,
      List.getElem?_eq_getElem hpB_len, List.getElem?_eq_getElem hsA_len]
  rw [buildPrefixTable_route_sound inst rA cutA hA,
      buildSuffixTable_route_sound inst rB cutB hB,
      buildPrefixTable_route_sound inst rB cutB hB,
      buildSuffixTable_route_sound inst rA cutA hA]
  rw [Bool.and_eq_true,
      evalConcatRouteO1_sound_and_complete inst (rA.take cutA) (rB.drop cutB),
      evalConcatRouteO1_sound_and_complete inst (rB.take cutB) (rA.drop cutA)]

/-- Exact conservation of total load across an inter-route 2-opt* tail exchange. -/
theorem twoOptStar_total_load_conserved (inst : CvrptwInstance) (PA SA PB SB : List Nat) :
    simRouteLoad inst (PA ++ SB) + simRouteLoad inst (PB ++ SA) =
      simRouteLoad inst (PA ++ SA) + simRouteLoad inst (PB ++ SB) := by
  simp only [simRouteLoad, fullRoute, simSegLoad, simSegLoad_append]
  omega

/-- Exact O(1) travel-cost equality for a concatenated route `P ++ S`. -/
theorem concatSummary_travel_eq_simRouteTravel (inst : CvrptwInstance) (P S : List Nat) :
    (concatSummary inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0]))).travel =
      simRouteTravel inst (P ++ S) := by
  have hsplit : fullRoute (P ++ S) = (0 :: P) ++ (S ++ [0]) := by
    simp [fullRoute, List.append_assoc]
  have hne_s : S ++ [0] ≠ [] := List.append_ne_nil_of_right_ne_nil S (List.cons_ne_nil 0 [])
  obtain ⟨u, srest, hs⟩ := List.exists_cons_of_ne_nil hne_s
  have hsum :
      concatSummary inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) =
        summarizeSeg inst (fullRoute (P ++ S)) := by
    rw [hsplit, hs]
    exact (summarizeSeg_append inst (0 :: P) u srest (List.cons_ne_nil _ _)).symm
  rw [hsum, summarizeSeg_travel_eq_simSegTravel]
  rfl

/-- Exact 4-edge travel-cost identity for inter-route 2-opt* (valid for arbitrary asymmetric
    non-metric travel-time matrices). -/
theorem twoOptStar_travel_four_edge_identity (inst : CvrptwInstance) (PA SA PB SB : List Nat) :
    let aU := (0 :: PA).getLast (List.cons_ne_nil _ _)
    let aV := (SA ++ [0]).head (List.append_ne_nil_of_right_ne_nil SA (List.cons_ne_nil 0 []))
    let bU := (0 :: PB).getLast (List.cons_ne_nil _ _)
    let bV := (SB ++ [0]).head (List.append_ne_nil_of_right_ne_nil SB (List.cons_ne_nil 0 []))
    simRouteTravel inst (PA ++ SB) + simRouteTravel inst (PB ++ SA) +
      inst.travelTime aU aV + inst.travelTime bU bV =
    simRouteTravel inst (PA ++ SA) + simRouteTravel inst (PB ++ SB) +
      inst.travelTime aU bV + inst.travelTime bU aV := by
  have hneA : SA ++ [0] ≠ [] := List.append_ne_nil_of_right_ne_nil SA (List.cons_ne_nil 0 [])
  have hneB : SB ++ [0] ≠ [] := List.append_ne_nil_of_right_ne_nil SB (List.cons_ne_nil 0 [])
  obtain ⟨aV, sArest, hsA⟩ := List.exists_cons_of_ne_nil hneA
  obtain ⟨bV, sBrest, hsB⟩ := List.exists_cons_of_ne_nil hneB
  have h1 : fullRoute (PA ++ SB) = (0 :: PA) ++ (bV :: sBrest) := by
    simp [fullRoute, List.append_assoc, hsB]
  have h2 : fullRoute (PB ++ SA) = (0 :: PB) ++ (aV :: sArest) := by
    simp [fullRoute, List.append_assoc, hsA]
  have h3 : fullRoute (PA ++ SA) = (0 :: PA) ++ (aV :: sArest) := by
    simp [fullRoute, List.append_assoc, hsA]
  have h4 : fullRoute (PB ++ SB) = (0 :: PB) ++ (bV :: sBrest) := by
    simp [fullRoute, List.append_assoc, hsB]
  simp only [simRouteTravel, h1, h2, h3, h4, hsA, hsB, List.head_cons,
    simSegTravel_append_nonempty inst (0 :: PA) _ _ (List.cons_ne_nil _ _),
    simSegTravel_append_nonempty inst (0 :: PB) _ _ (List.cons_ne_nil _ _)]
  omega

/-- Exact equivalence with `tw_check_two_opt_star_o1` in `zed/lib/vrooom/vrptw_time_windows.zed`:
    when parent routes `PA ++ SA` and `PB ++ SB` are TW-feasible, checking
      `max arr_ab (node bV).twOpen ≤ sB.latestArr ∧ max arr_ba (node aV).twOpen ≤ sA.latestArr`
    is equivalent to full O(n) TW feasibility of both offspring routes `PA ++ SB` and `PB ++ SA`. -/
theorem vrptw_zed_two_opt_star_check_equiv (inst : CvrptwInstance)
    (PA SA PB SB : List Nat)
    (hA : TwFeasible inst (PA ++ SA))
    (hB : TwFeasible inst (PB ++ SB)) :
    let pA := summarizeSeg inst (0 :: PA)
    let sA := summarizeSeg inst (SA ++ [0])
    let pB := summarizeSeg inst (0 :: PB)
    let sB := summarizeSeg inst (SB ++ [0])
    let arrAB := pA.earliestDep + inst.travelTime pA.last sB.first
    let arrBA := pB.earliestDep + inst.travelTime pB.last sA.first
    (max arrAB (inst.node sB.first).twOpen ≤ sB.latestArr ∧
     max arrBA (inst.node sA.first).twOpen ≤ sA.latestArr) ↔
      (TwFeasible inst (PA ++ SB) ∧ TwFeasible inst (PB ++ SA)) := by
  have hA' := (evalConcatTwO1_sound_and_complete inst PA SA).mpr hA
  have hB' := (evalConcatTwO1_sound_and_complete inst PB SB).mpr hB
  simp only [evalConcatTwO1, concatSummary, Bool.and_eq_true, decide_eq_true_eq] at hA' hB'
  have hpA_f : (summarizeSeg inst (0 :: PA)).twFeasible = true := hA'.1.1.1
  have hsA_f : (summarizeSeg inst (SA ++ [0])).twFeasible = true := hA'.1.1.2
  have hpB_f : (summarizeSeg inst (0 :: PB)).twFeasible = true := hB'.1.1.1
  have hsB_f : (summarizeSeg inst (SB ++ [0])).twFeasible = true := hB'.1.1.2
  have hneA : SA ++ [0] ≠ [] := List.append_ne_nil_of_right_ne_nil SA (List.cons_ne_nil 0 [])
  have hneB : SB ++ [0] ≠ [] := List.append_ne_nil_of_right_ne_nil SB (List.cons_ne_nil 0 [])
  obtain ⟨aV, sArest, hsA⟩ := List.exists_cons_of_ne_nil hneA
  obtain ⟨bV, sBrest, hsB⟩ := List.exists_cons_of_ne_nil hneB
  have hopenA : (inst.node aV).twOpen ≤ (summarizeSeg inst (aV :: sArest)).latestArr :=
    summarizeSeg_twFeasible_imp_twOpen_le_latestArr inst aV sArest (by simpa [hsA] using hsA_f)
  have hopenB : (inst.node bV).twOpen ≤ (summarizeSeg inst (bV :: sBrest)).latestArr :=
    summarizeSeg_twFeasible_imp_twOpen_le_latestArr inst bV sBrest (by simpa [hsB] using hsB_f)
  have hdurA := twOpen_add_minDur_le_earliestDep inst 0 PA
  have hdurB := twOpen_add_minDur_le_earliestDep inst 0 PB
  rw [← evalConcatTwO1_sound_and_complete inst PA SB,
      ← evalConcatTwO1_sound_and_complete inst PB SA]
  simp only [evalConcatTwO1, concatSummary, Bool.and_eq_true, decide_eq_true_eq,
    hpA_f, hsA_f, hpB_f, hsB_f, true_and]
  have hfirstA : (summarizeSeg inst (SA ++ [0])).first = aV := by
    rw [hsA]; exact summarizeSeg_first inst aV sArest
  have hfirstB : (summarizeSeg inst (SB ++ [0])).first = bV := by
    rw [hsB]; exact summarizeSeg_first inst bV sBrest
  have hopenA' : (inst.node (summarizeSeg inst (SA ++ [0])).first).twOpen ≤
      (summarizeSeg inst (SA ++ [0])).latestArr := by
    rw [hfirstA, hsA]; exact hopenA
  have hopenB' : (inst.node (summarizeSeg inst (SB ++ [0])).first).twOpen ≤
      (summarizeSeg inst (SB ++ [0])).latestArr := by
    rw [hfirstB, hsB]; exact hopenB
  have hpA_open : (inst.node 0).twOpen ≤ (summarizeSeg inst (0 :: PA)).latestArr :=
    summarizeSeg_twFeasible_imp_twOpen_le_latestArr inst 0 PA hpA_f
  have hpB_open : (inst.node 0).twOpen ≤ (summarizeSeg inst (0 :: PB)).latestArr :=
    summarizeSeg_twFeasible_imp_twOpen_le_latestArr inst 0 PB hpB_f
  constructor
  · intro ⟨hAB, hBA⟩
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro ⟨⟨hAB, _⟩, ⟨hBA, _⟩⟩
    exact ⟨by omega, by omega⟩

/-- Involution of inter-route 2-opt*: applying 2-opt* twice at the same prefix/suffix splits
    recovers the exact original routes and O(1) feasibility verdict. -/
theorem twoOptStar_involution (inst : CvrptwInstance) (PA SA PB SB : List Nat) :
    evalTwoOptStarO1 inst
      (summarizeSeg inst (0 :: PA)) (summarizeSeg inst (SB ++ [0]))
      (summarizeSeg inst (0 :: PB)) (summarizeSeg inst (SA ++ [0])) = true ↔
      RouteFeasible inst (PA ++ SA) ∧ RouteFeasible inst (PB ++ SB) := by
  exact evalTwoOptStarO1_sound_and_complete inst PA SB PB SA

/-- Both offspring forward time slacks simultaneously match O(n) simulation whenever
    `evalTwoOptStarO1` accepts the move. -/
theorem twoOptStar_both_offspring_forward_slack_exact (inst : CvrptwInstance)
    (PA SA PB SB : List Nat)
    (hok : evalTwoOptStarO1 inst
      (summarizeSeg inst (0 :: PA)) (summarizeSeg inst (SA ++ [0]))
      (summarizeSeg inst (0 :: PB)) (summarizeSeg inst (SB ++ [0])) = true) :
    o1ConcatRouteForwardSlack inst
      (summarizeSeg inst (0 :: PA)) (summarizeSeg inst (SB ++ [0])) =
      simRouteForwardSlack inst (PA ++ SB) ∧
    o1ConcatRouteForwardSlack inst
      (summarizeSeg inst (0 :: PB)) (summarizeSeg inst (SA ++ [0])) =
      simRouteForwardSlack inst (PB ++ SA) := by
  have ⟨hAB, hBA⟩ := (evalTwoOptStarO1_sound_and_complete inst PA SA PB SB).mp hok
  exact ⟨(o1ConcatRouteForwardSlack_eq_simRouteForwardSlack inst PA SB hAB.1).1,
         (o1ConcatRouteForwardSlack_eq_simRouteForwardSlack inst PB SA hBA.1).1⟩

/-! ## Part 8: Concrete Negative-Control Refutation Theorems (Proving Buggy Variants Fail) -/

/-- Buggy variant 1: drops the capacity check and only checks time windows. -/
def buggyEvalTwoOptStarNoCap (inst : CvrptwInstance) (pA _sA pB _sB : SegSummary) : Bool :=
  evalConcatTwO1 inst pA _sB && evalConcatTwO1 inst pB _sA

/-- Instance for Negative Control 1: wide time windows, capacity `Q = 10`,
    demands `d(1)=6, d(2)=3, d(3)=2, d(4)=6`.
    Parents `[1, 2]` (load 9 ≤ 10) and `[3, 4]` (load 8 ≤ 10) are feasible,
    but 2-opt* offspring `[1, 4]` has load 12 > 10. -/
def negInstCapOverflow : CvrptwInstance where
  numNodes := 5
  capacity := 10
  node := fun
    | 0 => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
    | 1 => { twOpen := 0, twClose := 200, serviceTime := 5, demand := 6 }
    | 2 => { twOpen := 0, twClose := 200, serviceTime := 5, demand := 3 }
    | 3 => { twOpen := 0, twClose := 200, serviceTime := 5, demand := 2 }
    | 4 => { twOpen := 0, twClose := 200, serviceTime := 5, demand := 6 }
    | _ => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
  travelTime := fun _ _ => 5

/-- Negative Control 1: dropping the capacity check is unsound — it falsely accepts
    a 2-opt* move whose offspring `[1, 4]` overflows vehicle capacity. -/
theorem neg_ctrl_1_dropping_capacity_unsound :
    ¬ (∀ (inst : CvrptwInstance) (PA SA PB SB : List Nat),
        buggyEvalTwoOptStarNoCap inst
          (summarizeSeg inst (0 :: PA)) (summarizeSeg inst (SA ++ [0]))
          (summarizeSeg inst (0 :: PB)) (summarizeSeg inst (SB ++ [0])) = true →
        RouteFeasible inst (PA ++ SB) ∧ RouteFeasible inst (PB ++ SA)) := by
  intro h
  have hbug :
      buggyEvalTwoOptStarNoCap negInstCapOverflow
        (summarizeSeg negInstCapOverflow [0, 1]) (summarizeSeg negInstCapOverflow [2, 0])
        (summarizeSeg negInstCapOverflow [0, 3]) (summarizeSeg negInstCapOverflow [4, 0]) = true := by
    rfl
  have ⟨⟨_, hcap⟩, _⟩ := h negInstCapOverflow [1] [2] [3] [4] hbug
  simp [CapFeasible, simRouteLoad, fullRoute, simSegLoad, negInstCapOverflow] at hcap

/-- Buggy variant 2: checks only the first node of each suffix (`arr ≤ twClose(s.first)`)
    instead of the full suffix `latestArr`. -/
def buggyEvalConcatLocalWindowOnly (inst : CvrptwInstance) (p s : SegSummary) : Bool :=
  p.twFeasible && s.twFeasible &&
    decide (p.earliestDep + inst.travelTime p.last s.first ≤ (inst.node s.first).twClose) &&
    decide (p.load + s.load ≤ inst.capacity)

/-- Instance for Negative Control 2:
    Route A = `[1, 2]` (node 1 finishes at 30), Route B = `[3, 4, 5]`.
    Node 4 has wide window `[0, 50]`, service 5; node 5 has tight window `[0, 35]`.
    Entering suffix `[4, 5, 0]` from prefix `[0, 1]` arrives at node 4 at `t = 35 ≤ 50`
    (local window OK!), but arrives at node 5 at `t = 45 > 35` (downstream ripple fails!). -/
def negInstLocalWindowRipple : CvrptwInstance where
  numNodes := 6
  capacity := 100
  node := fun
    | 0 => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
    | 1 => { twOpen := 25, twClose := 30, serviceTime := 5, demand := 1 }
    | 2 => { twOpen := 0, twClose := 200, serviceTime := 5, demand := 1 }
    | 3 => { twOpen := 0, twClose := 10, serviceTime := 5, demand := 1 }
    | 4 => { twOpen := 0, twClose := 50, serviceTime := 5, demand := 1 }
    | 5 => { twOpen := 0, twClose := 35, serviceTime := 5, demand := 1 }
    | _ => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
  travelTime := fun _ _ => 5

/-- Negative Control 2: checking only the first suffix node's local window is unsound —
    it misses downstream time-window ripple violations. -/
theorem neg_ctrl_2_local_window_only_unsound :
    ¬ (∀ (inst : CvrptwInstance) (P S : List Nat),
        buggyEvalConcatLocalWindowOnly inst
          (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) = true →
        RouteFeasible inst (P ++ S)) := by
  intro h
  have hbug :
      buggyEvalConcatLocalWindowOnly negInstLocalWindowRipple
        (summarizeSeg negInstLocalWindowRipple [0, 1])
        (summarizeSeg negInstLocalWindowRipple [4, 5, 0]) = true := by
    rfl
  have ⟨htw, _⟩ := h negInstLocalWindowRipple [1] [4, 5] hbug
  simp [TwFeasible, simRouteTw, fullRoute, simSegTw, negInstLocalWindowRipple] at htw

/-- Buggy variant 3: naive forward time slack that omits cumulative waiting absorption
    (`min_{j} (twClose_j - es_j)` instead of `min_{j} (twClose_j - es_j + cumWait_j)`). -/
def buggyNaiveForwardSlackNoWait (inst : CvrptwInstance) : Nat → List Nat → Nat
  | _, [] => 0
  | arr, [u] =>
    let nd := inst.node u
    nd.twClose - max arr nd.twOpen
  | arr, u :: v :: rest =>
    let ndu := inst.node u
    let esu := max arr ndu.twOpen
    let arrv := esu + ndu.serviceTime + inst.travelTime u v
    min (ndu.twClose - esu) (buggyNaiveForwardSlackNoWait inst arrv (v :: rest))

/-- Instance for Negative Control 3:
    Route `[1, 2]`: depot `0` has `[0, 100]`, node `1` has `[0, 50]` (service 5),
    node `2` has `[30, 32]` (service 5), travel time = 5.
    Arriving at node 2 at `t = 15` incurs waiting `w_2 = 15`, absorbing up to 15 units of delay!
    True forward slack at depot `0` is `17`, while naive slack without waiting gives `2`. -/
def negInstWaitAbsorb : CvrptwInstance where
  numNodes := 3
  capacity := 100
  node := fun
    | 0 => { twOpen := 0, twClose := 100, serviceTime := 0, demand := 0 }
    | 1 => { twOpen := 0, twClose := 50, serviceTime := 5, demand := 1 }
    | 2 => { twOpen := 30, twClose := 32, serviceTime := 5, demand := 1 }
    | _ => { twOpen := 0, twClose := 100, serviceTime := 0, demand := 0 }
  travelTime := fun _ _ => 5

/-- Negative Control 3: omitting waiting-time absorption fails to match true O(n)
    Savelsbergh forward time slack. -/
theorem neg_ctrl_3_naive_slack_without_wait_unsound :
    ¬ (∀ (inst : CvrptwInstance) (r : List Nat),
        TwFeasible inst r →
        buggyNaiveForwardSlackNoWait inst (inst.node 0).twOpen (fullRoute r) =
          simRouteForwardSlack inst r) := by
  intro h
  have hfeas : TwFeasible negInstWaitAbsorb [1, 2] := by rfl
  have heq := h negInstWaitAbsorb [1, 2] hfeas
  simp [buggyNaiveForwardSlackNoWait, simRouteForwardSlack, simBackwardForwardSlack,
        fullRoute, negInstWaitAbsorb] at heq

/-- Buggy variant 4: checks only the first offspring route `PA ++ SB` and ignores `PB ++ SA`. -/
def buggyEvalTwoOptStarOneSideOnly (inst : CvrptwInstance) (pA _sA _pB sB : SegSummary) : Bool :=
  evalConcatRouteO1 inst pA sB

/-- Instance for Negative Control 4:
    `PA = [1]`, `SA = [2]`, `PB = [3]`, `SB = [4]`.
    `[1, 4]` is feasible, while `[3, 2]` violates node 2's tight window `[0, 15]`. -/
def negInstOneSideOnly : CvrptwInstance where
  numNodes := 5
  capacity := 100
  node := fun
    | 0 => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
    | 1 => { twOpen := 0, twClose := 50, serviceTime := 5, demand := 1 }
    | 2 => { twOpen := 0, twClose := 15, serviceTime := 5, demand := 1 }
    | 3 => { twOpen := 30, twClose := 40, serviceTime := 5, demand := 1 }
    | 4 => { twOpen := 0, twClose := 100, serviceTime := 5, demand := 1 }
    | _ => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
  travelTime := fun _ _ => 5

/-- Negative Control 4: checking only one offspring route is unsound — the second
    offspring `PB ++ SA` can fail time windows. -/
theorem neg_ctrl_4_one_side_only_unsound :
    ¬ (∀ (inst : CvrptwInstance) (PA SA PB SB : List Nat),
        buggyEvalTwoOptStarOneSideOnly inst
          (summarizeSeg inst (0 :: PA)) (summarizeSeg inst (SA ++ [0]))
          (summarizeSeg inst (0 :: PB)) (summarizeSeg inst (SB ++ [0])) = true →
        RouteFeasible inst (PA ++ SB) ∧ RouteFeasible inst (PB ++ SA)) := by
  intro h
  have hbug :
      buggyEvalTwoOptStarOneSideOnly negInstOneSideOnly
        (summarizeSeg negInstOneSideOnly [0, 1]) (summarizeSeg negInstOneSideOnly [2, 0])
        (summarizeSeg negInstOneSideOnly [0, 3]) (summarizeSeg negInstOneSideOnly [4, 0]) = true := by
    rfl
  have ⟨_, ⟨htwBA, _⟩⟩ := h negInstOneSideOnly [1] [2] [3] [4] hbug
  simp [TwFeasible, simRouteTw, fullRoute, simSegTw, negInstOneSideOnly] at htwBA

/-- Buggy variant 5: looks up reversed edge `travelTime s.first p.last` instead of
    directed edge `travelTime p.last s.first` (assumes symmetric travel matrix). -/
def buggyConcatSummaryReversedEdge (inst : CvrptwInstance) (s1 s2 : SegSummary) : SegSummary :=
  let tau := inst.travelTime s2.first s1.last
  let ok := s1.twFeasible && s2.twFeasible && decide (s1.earliestDep + tau ≤ s2.latestArr)
  { first       := s1.first
    last        := s2.last
    minDur      := s1.minDur + tau + s2.minDur
    earliestDep := max (s1.earliestDep + tau + s2.minDur) s2.earliestDep
    latestArr   := min s1.latestArr (s2.latestArr - (s1.minDur + tau))
    load        := s1.load + s2.load
    travel      := s1.travel + tau + s2.travel
    twFeasible  := ok }

/-- Instance for Negative Control 5: asymmetric travel times `travelTime 1 2 = 50`,
    `travelTime 2 1 = 1`. Node 2 closes at `t = 20`. -/
def negInstAsymmetric : CvrptwInstance where
  numNodes := 3
  capacity := 100
  node := fun
    | 0 => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
    | 1 => { twOpen := 0, twClose := 50, serviceTime := 5, demand := 1 }
    | 2 => { twOpen := 0, twClose := 20, serviceTime := 5, demand := 1 }
    | _ => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
  travelTime := fun u v =>
    if u = 1 ∧ v = 2 then 50 else 1

/-- Negative Control 5: assuming symmetric travel times (reversed edge lookup) is unsound
    on asymmetric CVRPTW instances. -/
theorem neg_ctrl_5_reversed_edge_asymmetric_unsound :
    ¬ (∀ (inst : CvrptwInstance) (P S : List Nat),
        let j := buggyConcatSummaryReversedEdge inst
          (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0]))
        (j.twFeasible && decide ((inst.node 0).twOpen ≤ j.latestArr)) = true →
        TwFeasible inst (P ++ S)) := by
  intro h
  have hbug :
      let j := buggyConcatSummaryReversedEdge negInstAsymmetric
        (summarizeSeg negInstAsymmetric [0, 1]) (summarizeSeg negInstAsymmetric [2, 0])
      (j.twFeasible && decide ((negInstAsymmetric.node 0).twOpen ≤ j.latestArr)) = true := by
    rfl
  have htw := h negInstAsymmetric [1] [2] hbug
  simp [TwFeasible, simRouteTw, fullRoute, simSegTw, negInstAsymmetric] at htw

/-- Buggy variant 6: checks the seam inequality `p.earliestDep + tau ≤ s.latestArr`
    while omitting `p.twFeasible && s.twFeasible`. -/
def buggyEvalConcatSkipParentFeas (inst : CvrptwInstance) (p s : SegSummary) : Bool :=
  decide (p.earliestDep + inst.travelTime p.last s.first ≤ s.latestArr) &&
    decide (p.load + s.load ≤ inst.capacity)

/-- Instance for Negative Control 6: node 1 has an invalid/inverted time window
    `twOpen = 50 > twClose = 10`, while node 2 has `[0, 200]`. -/
def negInstBadParent : CvrptwInstance where
  numNodes := 3
  capacity := 100
  node := fun
    | 0 => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
    | 1 => { twOpen := 50, twClose := 10, serviceTime := 5, demand := 1 }
    | 2 => { twOpen := 0, twClose := 200, serviceTime := 5, demand := 1 }
    | _ => { twOpen := 0, twClose := 200, serviceTime := 0, demand := 0 }
  travelTime := fun _ _ => 5

/-- Negative Control 6: omitting `p.twFeasible && s.twFeasible` is unsound — it falsely
    accepts concatenation with an already-infeasible prefix. -/
theorem neg_ctrl_6_skip_parent_feas_unsound :
    ¬ (∀ (inst : CvrptwInstance) (P S : List Nat),
        buggyEvalConcatSkipParentFeas inst
          (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) = true →
        RouteFeasible inst (P ++ S)) := by
  intro h
  have hbug :
      buggyEvalConcatSkipParentFeas negInstBadParent
        (summarizeSeg negInstBadParent [0, 1]) (summarizeSeg negInstBadParent [2, 0]) = true := by
    rfl
  have ⟨htw, _⟩ := h negInstBadParent [1] [2] hbug
  simp [TwFeasible, simRouteTw, fullRoute, simSegTw, negInstBadParent] at htw

/-! ## Part 9: Executable `rfl` / `decide` Witnesses -/

/-- Concrete asymmetric CVRPTW instance for positive 2-opt* witnesses.
    Routes `rA = [1, 2]` and `rB = [3, 4]`, capacity `Q = 15`.
    2-opt* at `cutA = 1, cutB = 1` produces `rAB = [1, 4]` and `rBA = [3, 2]`. -/
def witnessInstPos : CvrptwInstance where
  numNodes := 5
  capacity := 15
  node := fun
    | 0 => { twOpen := 0, twClose := 120, serviceTime := 0, demand := 0 }
    | 1 => { twOpen := 5, twClose := 25, serviceTime := 4, demand := 6 }
    | 2 => { twOpen := 30, twClose := 60, serviceTime := 5, demand := 5 }
    | 3 => { twOpen := 10, twClose := 30, serviceTime := 3, demand := 7 }
    | 4 => { twOpen := 28, twClose := 55, serviceTime := 6, demand := 8 }
    | _ => { twOpen := 0, twClose := 120, serviceTime := 0, demand := 0 }
  travelTime := fun u v =>
    match u, v with
    | 0, 1 => 6
    | 1, 2 => 10
    | 2, 0 => 8
    | 0, 3 => 7
    | 3, 4 => 12
    | 4, 0 => 9
    | 1, 4 => 7
    | 3, 2 => 11
    | _, _ => 15

/-- Witness 1: O(1) table-indexed 2-opt* accepts `[1, 4]` & `[3, 2]` on `witnessInstPos`,
    matching O(n) time-window, load, and travel simulation. -/
theorem witness_1_two_opt_star_feasible_rfl :
    evalTwoOptStarTablesO1 witnessInstPos
      (buildPrefixTable witnessInstPos (fullRoute [1, 2]))
      (buildSuffixTable witnessInstPos (fullRoute [1, 2]))
      (buildPrefixTable witnessInstPos (fullRoute [3, 4]))
      (buildSuffixTable witnessInstPos (fullRoute [3, 4]))
      1 1 = true ∧
    simRouteTw witnessInstPos [1, 4] = some 43 ∧
    simRouteTw witnessInstPos [3, 2] = some 43 ∧
    simRouteLoad witnessInstPos [1, 4] = 14 ∧
    simRouteLoad witnessInstPos [3, 2] = 12 ∧
    simRouteTravel witnessInstPos [1, 4] = 22 ∧
    simRouteTravel witnessInstPos [3, 2] = 26 := by
  decide

/-- Witness 2: O(1) concatenated forward time slack equals O(n) backward-DP and direct
    Savelsbergh forward time slack for BOTH 2-opt* offspring routes (`[1, 4]` and `[3, 2]`). -/
theorem witness_2_concat_forward_slack_exact_rfl :
    o1ConcatRouteForwardSlack witnessInstPos
      (summarizeSeg witnessInstPos [0, 1]) (summarizeSeg witnessInstPos [4, 0]) = 19 ∧
    simRouteForwardSlack witnessInstPos [1, 4] = 19 ∧
    simRouteDirectForwardSlack witnessInstPos [1, 4] = 19 ∧
    o1ConcatRouteForwardSlack witnessInstPos
      (summarizeSeg witnessInstPos [0, 3]) (summarizeSeg witnessInstPos [2, 0]) = 23 ∧
    simRouteForwardSlack witnessInstPos [3, 2] = 23 ∧
    simRouteDirectForwardSlack witnessInstPos [3, 2] = 23 := by
  decide

/-- Witness 3: Exact delay-tolerance boundary on offspring `[1, 4]` (slack = 19):
    delay `δ = 19` succeeds, while `δ = 20` fails! -/
theorem witness_3_exact_delay_boundary_rfl :
    (simSegTw witnessInstPos 19 (fullRoute [1, 4])).isSome = true ∧
    simSegTw witnessInstPos 20 (fullRoute [1, 4]) = none := by
  decide

/-- Witness 4: Waiting-time absorption witness (`negInstWaitAbsorb`):
    true O(1) & O(n) forward slack is `17` (not naive `2`), `δ = 17` succeeds, `δ = 18` fails. -/
theorem witness_4_wait_absorption_rfl :
    o1ConcatRouteForwardSlack negInstWaitAbsorb
      (summarizeSeg negInstWaitAbsorb [0, 1]) (summarizeSeg negInstWaitAbsorb [2, 0]) = 17 ∧
    simRouteForwardSlack negInstWaitAbsorb [1, 2] = 17 ∧
    buggyNaiveForwardSlackNoWait negInstWaitAbsorb 0 (fullRoute [1, 2]) = 2 ∧
    (simSegTw negInstWaitAbsorb 17 (fullRoute [1, 2])).isSome = true ∧
    simSegTw negInstWaitAbsorb 18 (fullRoute [1, 2]) = none := by
  decide

/-- Witness 5: O(1) table-indexed 2-opt* rejects capacity overflow on `negInstCapOverflow`. -/
theorem witness_5_capacity_reject_rfl :
    evalTwoOptStarTablesO1 negInstCapOverflow
      (buildPrefixTable negInstCapOverflow (fullRoute [1, 2]))
      (buildSuffixTable negInstCapOverflow (fullRoute [1, 2]))
      (buildPrefixTable negInstCapOverflow (fullRoute [3, 4]))
      (buildSuffixTable negInstCapOverflow (fullRoute [3, 4]))
      1 1 = false ∧
    simRouteLoad negInstCapOverflow [1, 4] = 12 := by
  decide

/-- Witness 6: O(1) table-indexed 2-opt* rejects downstream TW ripple on `negInstLocalWindowRipple`. -/
theorem witness_6_downstream_ripple_reject_rfl :
    evalTwoOptStarTablesO1 negInstLocalWindowRipple
      (buildPrefixTable negInstLocalWindowRipple (fullRoute [1, 2]))
      (buildSuffixTable negInstLocalWindowRipple (fullRoute [1, 2]))
      (buildPrefixTable negInstLocalWindowRipple (fullRoute [3, 4, 5]))
      (buildSuffixTable negInstLocalWindowRipple (fullRoute [3, 4, 5]))
      1 1 = false ∧
    simRouteTw negInstLocalWindowRipple [1, 4, 5] = none := by
  decide

/-! ## Part 10: Master Consolidated Soundness Theorem -/

/-- Master Soundness Theorem for VROOOM Inter-Route 2-opt* O(1) Prefix/Suffix
    Time-Window, Capacity & Forward-Time-Slack Concatenation. -/
theorem vrooom_two_opt_star_prefix_suffix_o1_master_sound :
    -- 1. Semigroup associativity across all fields (TW, capacity, travel)
    (∀ (inst : CvrptwInstance) (s1 s2 s3 : SegSummary),
      s2.WF →
      concatSummary inst (concatSummary inst s1 s2) s3 =
        concatSummary inst s1 (concatSummary inst s2 s3)) ∧
    -- 2. Exact O(1) concatenated forward time slack = O(n) Savelsbergh backward-DP & direct scan
    (∀ (inst : CvrptwInstance) (P S : List Nat),
      TwFeasible inst (P ++ S) →
      o1ConcatRouteForwardSlack inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) =
        simRouteForwardSlack inst (P ++ S) ∧
      o1ConcatRouteForwardSlack inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) =
        simRouteDirectForwardSlack inst (P ++ S)) ∧
    -- 3. Exact delay-tolerance characterization of O(1) concatenated forward time slack
    (∀ (inst : CvrptwInstance) (P S : List Nat) (δ : Nat),
      TwFeasible inst (P ++ S) →
      ((simSegTw inst ((inst.node 0).twOpen + δ) (fullRoute (P ++ S))).isSome = true ↔
        δ ≤ o1ConcatRouteForwardSlack inst
              (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])))) ∧
    -- 4. Exact O(1) inter-route 2-opt* feasibility soundness & completeness (summary & table)
    ((∀ (inst : CvrptwInstance) (PA SA PB SB : List Nat),
        evalTwoOptStarO1 inst
          (summarizeSeg inst (0 :: PA)) (summarizeSeg inst (SA ++ [0]))
          (summarizeSeg inst (0 :: PB)) (summarizeSeg inst (SB ++ [0])) = true ↔
          RouteFeasible inst (PA ++ SB) ∧ RouteFeasible inst (PB ++ SA)) ∧
     (∀ (inst : CvrptwInstance) (rA rB : List Nat) (cutA cutB : Nat),
        cutA ≤ rA.length → cutB ≤ rB.length →
        (evalTwoOptStarTablesO1 inst
          (buildPrefixTable inst (fullRoute rA)) (buildSuffixTable inst (fullRoute rA))
          (buildPrefixTable inst (fullRoute rB)) (buildSuffixTable inst (fullRoute rB))
          cutA cutB = true ↔
          RouteFeasible inst (rA.take cutA ++ rB.drop cutB) ∧
          RouteFeasible inst (rB.take cutB ++ rA.drop cutA)))) ∧
    -- 5. Exact load conservation & 4-edge travel-cost identity
    ((∀ (inst : CvrptwInstance) (PA SA PB SB : List Nat),
        simRouteLoad inst (PA ++ SB) + simRouteLoad inst (PB ++ SA) =
          simRouteLoad inst (PA ++ SA) + simRouteLoad inst (PB ++ SB)) ∧
     (∀ (inst : CvrptwInstance) (P S : List Nat),
        (concatSummary inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0]))).travel =
          simRouteTravel inst (P ++ S))) ∧
    -- 6. Six concrete negative-control refutation theorems
    ((¬ ∀ (inst : CvrptwInstance) (PA SA PB SB : List Nat),
          buggyEvalTwoOptStarNoCap inst
            (summarizeSeg inst (0 :: PA)) (summarizeSeg inst (SA ++ [0]))
            (summarizeSeg inst (0 :: PB)) (summarizeSeg inst (SB ++ [0])) = true →
          RouteFeasible inst (PA ++ SB) ∧ RouteFeasible inst (PB ++ SA)) ∧
     (¬ ∀ (inst : CvrptwInstance) (P S : List Nat),
          buggyEvalConcatLocalWindowOnly inst
            (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) = true →
          RouteFeasible inst (P ++ S)) ∧
     (¬ ∀ (inst : CvrptwInstance) (r : List Nat),
          TwFeasible inst r →
          buggyNaiveForwardSlackNoWait inst (inst.node 0).twOpen (fullRoute r) =
            simRouteForwardSlack inst r) ∧
     (¬ ∀ (inst : CvrptwInstance) (PA SA PB SB : List Nat),
          buggyEvalTwoOptStarOneSideOnly inst
            (summarizeSeg inst (0 :: PA)) (summarizeSeg inst (SA ++ [0]))
            (summarizeSeg inst (0 :: PB)) (summarizeSeg inst (SB ++ [0])) = true →
          RouteFeasible inst (PA ++ SB) ∧ RouteFeasible inst (PB ++ SA)) ∧
     (¬ ∀ (inst : CvrptwInstance) (P S : List Nat),
          let j := buggyConcatSummaryReversedEdge inst
            (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0]))
          (j.twFeasible && decide ((inst.node 0).twOpen ≤ j.latestArr)) = true →
          TwFeasible inst (P ++ S)) ∧
     (¬ ∀ (inst : CvrptwInstance) (P S : List Nat),
          buggyEvalConcatSkipParentFeas inst
            (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) = true →
          RouteFeasible inst (P ++ S))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact concatSummary_assoc
  · exact o1ConcatRouteForwardSlack_eq_simRouteForwardSlack
  · exact o1ConcatRouteForwardSlack_exact_delay_tolerance
  · exact ⟨evalTwoOptStarO1_sound_and_complete, evalTwoOptStarTablesO1_sound_and_complete⟩
  · exact ⟨twoOptStar_total_load_conserved, concatSummary_travel_eq_simRouteTravel⟩
  · exact ⟨neg_ctrl_1_dropping_capacity_unsound,
           neg_ctrl_2_local_window_only_unsound,
           neg_ctrl_3_naive_slack_without_wait_unsound,
           neg_ctrl_4_one_side_only_unsound,
           neg_ctrl_5_reversed_edge_asymmetric_unsound,
           neg_ctrl_6_skip_parent_feas_unsound⟩

end ZedVerify.VrooomTwoOptStarPrefixSuffixSound

#print axioms ZedVerify.VrooomTwoOptStarPrefixSuffixSound.vrooom_two_opt_star_prefix_suffix_o1_master_sound
#print axioms ZedVerify.VrooomTwoOptStarPrefixSuffixSound.o1ConcatRouteForwardSlack_eq_simRouteForwardSlack
#print axioms ZedVerify.VrooomTwoOptStarPrefixSuffixSound.o1ConcatSeamForwardSlack_eq_simSeamForwardSlack
#print axioms ZedVerify.VrooomTwoOptStarPrefixSuffixSound.evalTwoOptStarTablesO1_sound_and_complete
#print axioms ZedVerify.VrooomTwoOptStarPrefixSuffixSound.vrptw_zed_two_opt_star_check_equiv
