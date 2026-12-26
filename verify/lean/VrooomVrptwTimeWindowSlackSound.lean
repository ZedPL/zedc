/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  VROOOM VRPTW Forward/Backward Time-Window Slack &
  O(1) Move Feasibility Evaluation Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & VROOOM routing core)
  Source:     zed/lib/vrooom/cvrp_local_search.zed
  Module:     verify/lean/VrooomVrptwTimeWindowSlackSound.lean

  Pure Lean 4 core + `Init` (ZERO external imports), zero-trust
  (`--trust=0 -DwarningAsError=true`), kernel-checked formal proofs:
  0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `partial`,
  0 `unsafe`, 0 `opaque`, 0 `implemented_by`, 0 warnings.
-/

namespace ZedVerify.VrooomVrptwTimeWindowSlackSound

/-! ## Part 1: VRPTW Instance & Ground-Truth O(n) Route Time-Window Semantics -/

/-- Node time-window & service specification mirroring `CvrpNode` in
    `zed/lib/vrooom/cvrp_local_search.zed`.
    Arrival before `twOpen` incurs waiting until `twOpen`; arrival after `twClose` is infeasible. -/
structure VrptwNode where
  twOpen      : Nat
  twClose     : Nat
  serviceTime : Nat
deriving DecidableEq, Repr

/-- Immutable VRPTW instance with node time windows and an arbitrary (possibly asymmetric,
    possibly non-metric) non-negative travel-time matrix. Node `0` is the depot. -/
structure VrptwInstance where
  numNodes   : Nat
  node       : Nat → VrptwNode
  travelTime : Nat → Nat → Nat

/-- Well-formedness predicate for a VRPTW instance: at least one customer and every node's
    time window is non-empty (`twOpen ≤ twClose`). -/
def VrptwInstance.Valid (inst : VrptwInstance) : Prop :=
  2 ≤ inst.numNodes ∧
  ∀ u, u < inst.numNodes → (inst.node u).twOpen ≤ (inst.node u).twClose

/-- Symmetry predicate on the travel-time matrix. -/
def VrptwInstance.SymmetricTravel (inst : VrptwInstance) : Prop :=
  ∀ u v, inst.travelTime u v = inst.travelTime v u

/-- Ground-truth O(n) forward time-window evaluation of a non-empty node sequence
    `u :: rest` when arriving at node `u` at time `arrTime`.
    Returns `some depTime` (departure time from the final node in the sequence) iff
    every node in `u :: rest` is visited within `[twOpen, twClose]`, and `none` otherwise. -/
def evalSeg (inst : VrptwInstance) : Nat → List Nat → Option Nat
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
      evalSeg inst (dep + inst.travelTime u v) (v :: rest)
    else
      none

/-- Full node visit sequence of a customer route `r`: starts at depot `0`, visits `r`,
    and returns to depot `0`. -/
def fullRouteNodes (r : List Nat) : List Nat :=
  0 :: (r ++ [0])

/-- Ground-truth O(n) evaluation of a vehicle route `r` departing depot `0` at `(node 0).twOpen`. -/
def evalRoute (inst : VrptwInstance) (r : List Nat) : Option Nat :=
  evalSeg inst (inst.node 0).twOpen (fullRouteNodes r)

/-- A route `r` is time-window feasible iff its O(n) ground-truth evaluation succeeds. -/
abbrev RouteFeasible (inst : VrptwInstance) (r : List Nat) : Prop :=
  (evalRoute inst r).isSome = true

theorem evalSeg_append_nonempty (inst : VrptwInstance) :
    ∀ (s1 : List Nat) (u2 : Nat) (s2 : List Nat) (t : Nat) (hne : s1 ≠ []),
      evalSeg inst t (s1 ++ (u2 :: s2)) =
        match evalSeg inst t s1 with
        | none => none
        | some dep1 =>
          evalSeg inst (dep1 + inst.travelTime (s1.getLast hne) u2) (u2 :: s2)
  | [], _, _, _, hne => absurd rfl hne
  | [u1], u2, s2, t, _ => by
    simp only [List.singleton_append, evalSeg, List.getLast_singleton]
    split <;> rfl
  | u1 :: u1' :: r1, u2, s2, t, _ => by
    have hne' : u1' :: r1 ≠ [] := List.cons_ne_nil _ _
    have hlast : (u1 :: u1' :: r1).getLast (List.cons_ne_nil _ _) = (u1' :: r1).getLast hne' := rfl
    rw [hlast]
    simp only [List.cons_append, evalSeg]
    split
    · exact evalSeg_append_nonempty inst (u1' :: r1) u2 s2 _ hne'
    · rfl

/-! ## Part 2: Vidal / Savelsbergh Time-Window Segment Summary Semigroup (O(1) Concatenation) -/

/-- Exact 3-parameter time-window transfer summary for a non-empty route segment `σ`
    from `first` to `last`:
    - `minDur`: pure service + travel duration across `σ` (zero waiting),
    - `earliestDep`: earliest possible departure time from `last` (when entering at `t = 0`),
    - `latestArr`: latest feasible arrival time at `first` preserving all windows in `σ`,
    - `feasible`: whether `σ` admits any feasible arrival time (`∃ t, evalSeg inst t σ ≠ none`).

    Semantics: for any arrival time `t`, `evalSeg inst t σ = some d` iff
    `feasible = true ∧ t ≤ latestArr`, in which case `d = max (t + minDur) earliestDep`. -/
structure TwSummary where
  first       : Nat
  last        : Nat
  minDur      : Nat
  earliestDep : Nat
  latestArr   : Nat
  feasible    : Bool
deriving DecidableEq, Repr

/-- Well-formedness invariant on `TwSummary`: pure duration never exceeds earliest departure
    (since `earliestDep` includes non-negative `twOpen` waiting). -/
def TwSummary.WF (s : TwSummary) : Prop :=
  s.minDur ≤ s.earliestDep

/-- O(1) summary for a single node `u`. -/
def singletonSummary (inst : VrptwInstance) (u : Nat) : TwSummary :=
  let nd := inst.node u
  { first       := u
    last        := u
    minDur      := nd.serviceTime
    earliestDep := nd.twOpen + nd.serviceTime
    latestArr   := nd.twClose
    feasible    := decide (nd.twOpen ≤ nd.twClose) }

/-- O(1) associative concatenation of two segment summaries across edge `(s1.last, s2.first)`. -/
def concatSummary (inst : VrptwInstance) (s1 s2 : TwSummary) : TwSummary :=
  let tau := inst.travelTime s1.last s2.first
  let ok := s1.feasible && s2.feasible && decide (s1.earliestDep + tau ≤ s2.latestArr)
  { first       := s1.first
    last        := s2.last
    minDur      := s1.minDur + tau + s2.minDur
    earliestDep := max (s1.earliestDep + tau + s2.minDur) s2.earliestDep
    latestArr   := min s1.latestArr (s2.latestArr - (s1.minDur + tau))
    feasible    := ok }

/-- Linear-time summary of a non-empty node sequence (used as specification for prefix/suffix tables). -/
def summarizeSeg (inst : VrptwInstance) : List Nat → TwSummary
  | [] =>
    { first := 0, last := 0, minDur := 0, earliestDep := 0, latestArr := 0, feasible := false }
  | [u] => singletonSummary inst u
  | u :: v :: rest => concatSummary inst (singletonSummary inst u) (summarizeSeg inst (v :: rest))

theorem singletonSummary_wf (inst : VrptwInstance) (u : Nat) :
    (singletonSummary inst u).WF := by
  simp only [TwSummary.WF, singletonSummary]
  omega

theorem concatSummary_wf (inst : VrptwInstance) (s1 s2 : TwSummary) (h1 : s1.WF) :
    (concatSummary inst s1 s2).WF := by
  simp only [TwSummary.WF, concatSummary] at h1 ⊢
  omega

theorem summarizeSeg_wf (inst : VrptwInstance) :
    ∀ (seg : List Nat), (summarizeSeg inst seg).WF
  | [] => by simp [TwSummary.WF, summarizeSeg]
  | [u] => singletonSummary_wf inst u
  | u :: v :: rest => concatSummary_wf inst _ _ (singletonSummary_wf inst u)

theorem summarizeSeg_first (inst : VrptwInstance) :
    ∀ (u : Nat) (rest : List Nat), (summarizeSeg inst (u :: rest)).first = u
  | _, [] => rfl
  | _, _ :: _ => rfl

theorem summarizeSeg_last (inst : VrptwInstance) :
    ∀ (seg : List Nat) (hne : seg ≠ []),
      (summarizeSeg inst seg).last = seg.getLast hne
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: v :: rest, _ => summarizeSeg_last inst (v :: rest) (List.cons_ne_nil _ _)

/-- Exact semigroup associativity of `concatSummary` for all well-formed segment summaries. -/
theorem concatSummary_assoc (inst : VrptwInstance) (s1 s2 s3 : TwSummary)
    (h2 : s2.WF) :
    concatSummary inst (concatSummary inst s1 s2) s3 =
    concatSummary inst s1 (concatSummary inst s2 s3) := by
  simp only [TwSummary.WF] at h2
  simp only [concatSummary]
  congr 1
  · omega
  · omega
  · omega
  · cases hf1 : s1.feasible <;> cases hf2 : s2.feasible <;> cases hf3 : s3.feasible <;>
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

/-- Homomorphism: summarizing a concatenation of two non-empty segments equals `concatSummary`
    of their individual summaries. -/
theorem summarizeSeg_append (inst : VrptwInstance) :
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

/-! ## Part 3: Master Semantic Equivalence (`evalSeg` ↔ `TwSummary`) -/

/-- Exact characterization of `evalSeg` by `TwSummary` for any non-empty segment:
    `evalSeg inst t seg = some d` iff `s.feasible = true ∧ t ≤ s.latestArr ∧ d = max (t + s.minDur) s.earliestDep`. -/
theorem evalSeg_eq_some_iff (inst : VrptwInstance) :
    ∀ (seg : List Nat) (t d : Nat),
      seg ≠ [] →
      (evalSeg inst t seg = some d ↔
        (summarizeSeg inst seg).feasible = true ∧
        t ≤ (summarizeSeg inst seg).latestArr ∧
        d = max (t + (summarizeSeg inst seg).minDur) (summarizeSeg inst seg).earliestDep)
  | [], _, _, hne => absurd rfl hne
  | [u], t, d, _ => by
    simp only [evalSeg, summarizeSeg, singletonSummary, decide_eq_true_eq]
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
    have ih := evalSeg_eq_some_iff inst (v :: rest)
    simp only [evalSeg, summarizeSeg, concatSummary, singletonSummary,
               summarizeSeg_first inst v rest]
    split
    · next h =>
      rw [ih (max t (inst.node u).twOpen + (inst.node u).serviceTime + inst.travelTime u v) d hne]
      constructor
      · intro ⟨hf2, hle2, hd⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨h.2, hf2⟩, by omega⟩
        · omega
        · omega
      · intro ⟨hf12, hle12, hd⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf12
        refine ⟨hf12.1.2, ?_, ?_⟩
        · omega
        · omega
    · next h =>
      constructor
      · intro hc; exact absurd hc (by simp)
      · intro ⟨hf12, hle12, _⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf12
        have h1 : t ≤ (inst.node u).twClose := by omega
        exact absurd ⟨h1, hf12.1.1⟩ h

/-- Exact feasibility equivalence for any non-empty segment. -/
theorem evalSeg_isSome_iff (inst : VrptwInstance) (seg : List Nat) (t : Nat) (hne : seg ≠ []) :
    (evalSeg inst t seg).isSome = true ↔
      (summarizeSeg inst seg).feasible = true ∧ t ≤ (summarizeSeg inst seg).latestArr := by
  constructor
  · intro h
    cases heq : evalSeg inst t seg with
    | none => rw [heq] at h; simp at h
    | some d =>
      have hspec := (evalSeg_eq_some_iff inst seg t d hne).mp heq
      exact ⟨hspec.1, hspec.2.1⟩
  · intro ⟨hf, hle⟩
    have heq := (evalSeg_eq_some_iff inst seg t
      (max (t + (summarizeSeg inst seg).minDur) (summarizeSeg inst seg).earliestDep) hne).mpr
      ⟨hf, hle, rfl⟩
    rw [heq]; rfl

/-- For any segment starting at node `u`, entering at `(node u).twOpen` achieves
    departure time equal to `earliestDep` (no push-forward beyond `earliestDep`). -/
theorem twOpen_add_minDur_le_earliestDep (inst : VrptwInstance) :
    ∀ (u : Nat) (rest : List Nat),
      (inst.node u).twOpen + (summarizeSeg inst (u :: rest)).minDur ≤
        (summarizeSeg inst (u :: rest)).earliestDep
  | u, [] => by
    simp only [summarizeSeg, singletonSummary]
    omega
  | u, v :: rest => by
    simp only [summarizeSeg, concatSummary, singletonSummary]
    omega

/-- Full-route feasibility equivalence: a route `r` is feasible iff the summary of `0 :: r ++ [0]`
    is feasible and `(node 0).twOpen ≤ latestArr`. -/
theorem routeFeasible_iff_summary (inst : VrptwInstance) (r : List Nat) :
    RouteFeasible inst r ↔
      (summarizeSeg inst (fullRouteNodes r)).feasible = true ∧
      (inst.node 0).twOpen ≤ (summarizeSeg inst (fullRouteNodes r)).latestArr := by
  unfold RouteFeasible evalRoute fullRouteNodes
  exact evalSeg_isSome_iff inst (0 :: (r ++ [0])) (inst.node 0).twOpen (List.cons_ne_nil _ _)

/-- For any segment `u :: rest`, `feasible = true` already implies
    `(node u).twOpen ≤ latestArr`. -/
theorem feasible_implies_twOpen_le_latestArr (inst : VrptwInstance) :
    ∀ (u : Nat) (rest : List Nat),
      (summarizeSeg inst (u :: rest)).feasible = true →
      (inst.node u).twOpen ≤ (summarizeSeg inst (u :: rest)).latestArr
  | u, [], hf => by
    simp only [summarizeSeg, singletonSummary, decide_eq_true_eq] at hf ⊢
    exact hf
  | u, v :: rest, hf => by
    simp only [summarizeSeg, concatSummary, singletonSummary, Bool.and_eq_true] at hf ⊢
    rcases hf with ⟨⟨hopen, _⟩, hlink⟩
    have hopen' := of_decide_eq_true hopen
    have hlink' := of_decide_eq_true hlink
    omega

/-- Simplified full-route feasibility equivalence:
    `RouteFeasible inst r ↔ (summarizeSeg inst (fullRouteNodes r)).feasible = true`. -/
theorem routeFeasible_iff_summary_feasible (inst : VrptwInstance) (r : List Nat) :
    RouteFeasible inst r ↔ (summarizeSeg inst (fullRouteNodes r)).feasible = true := by
  rw [routeFeasible_iff_summary]
  constructor
  · intro h; exact h.1
  · intro hf
    exact ⟨hf, feasible_implies_twOpen_le_latestArr inst 0 (r ++ [0]) hf⟩

/-! ## Part 4: Forward Time-Window Slack (Savelsbergh 1992) & Waiting Absorption -/

/-- Savelsbergh's forward time-window slack of a suffix summary `s` at arrival time `arrTime`:
    the exact maximum delay `δ` that can be added to `arrTime` without violating any
    time window in the suffix. -/
def forwardSlack (s : TwSummary) (arrTime : Nat) : Nat :=
  s.latestArr - arrTime

/-- Exact Delay Tolerance Theorem:
    For any feasible segment `seg` currently entered at `arrTime ≤ latestArr`, adding delay `δ`
    preserves time-window feasibility IF AND ONLY IF `δ ≤ forwardSlack (summarizeSeg inst seg) arrTime`. -/
theorem forwardSlack_exact_delay_tolerance (inst : VrptwInstance) (seg : List Nat)
    (arrTime δ : Nat) (hne : seg ≠ [])
    (hfeas : (summarizeSeg inst seg).feasible = true)
    (harr : arrTime ≤ (summarizeSeg inst seg).latestArr) :
    (evalSeg inst (arrTime + δ) seg).isSome = true ↔
      δ ≤ forwardSlack (summarizeSeg inst seg) arrTime := by
  rw [evalSeg_isSome_iff inst seg (arrTime + δ) hne]
  unfold forwardSlack
  constructor
  · intro ⟨_, hle⟩; omega
  · intro hδ; exact ⟨hfeas, by omega⟩

/-- Monotonicity: arriving earlier never breaks time-window feasibility. -/
theorem evalSeg_earlier_arrival_feasible (inst : VrptwInstance) (seg : List Nat)
    (t1 t2 : Nat) (hne : seg ≠ []) (hle : t1 ≤ t2)
    (h2 : (evalSeg inst t2 seg).isSome = true) :
    (evalSeg inst t1 seg).isSome = true := by
  rw [evalSeg_isSome_iff inst seg t2 hne] at h2
  rw [evalSeg_isSome_iff inst seg t1 hne]
  exact ⟨h2.1, Nat.le_trans hle h2.2⟩

/-- Monotonicity: departure time is monotone non-decreasing in arrival time. -/
theorem evalSeg_departure_monotone (inst : VrptwInstance) (seg : List Nat)
    (t1 t2 d1 d2 : Nat) (hne : seg ≠ []) (hle : t1 ≤ t2)
    (h1 : evalSeg inst t1 seg = some d1) (h2 : evalSeg inst t2 seg = some d2) :
    d1 ≤ d2 := by
  have hs1 := (evalSeg_eq_some_iff inst seg t1 d1 hne).mp h1
  have hs2 := (evalSeg_eq_some_iff inst seg t2 d2 hne).mp h2
  omega

/-- Waiting Absorption Theorem:
    If the delayed arrival `arrTime + δ` still satisfies `arrTime + δ + minDur ≤ earliestDep`,
    then downstream waiting completely absorbs the delay and the segment departure time is unchanged. -/
theorem waiting_absorbs_delay (inst : VrptwInstance) (seg : List Nat)
    (arrTime δ : Nat) (hne : seg ≠ [])
    (hfeas : (summarizeSeg inst seg).feasible = true)
    (harrδ : arrTime + δ ≤ (summarizeSeg inst seg).latestArr)
    (habsorb : arrTime + δ + (summarizeSeg inst seg).minDur ≤ (summarizeSeg inst seg).earliestDep) :
    evalSeg inst (arrTime + δ) seg = evalSeg inst arrTime seg := by
  have h1 := (evalSeg_eq_some_iff inst seg (arrTime + δ) (summarizeSeg inst seg).earliestDep hne).mpr
    ⟨hfeas, harrδ, by omega⟩
  have h2 := (evalSeg_eq_some_iff inst seg arrTime (summarizeSeg inst seg).earliestDep hne).mpr
    ⟨hfeas, by omega, by omega⟩
  rw [h1, h2]

/-! ## Part 5: O(n) Forward Prefix & Backward Suffix Precomputation Tables -/

/-- Forward prefix node sequence `0 :: r.take k` (nodes from depot up to the `k`-th customer). -/
def routePrefixNodes (r : List Nat) (k : Nat) : List Nat :=
  0 :: r.take k

/-- Backward suffix node sequence `r.drop k ++ [0]` (remaining customers from index `k` to depot). -/
def routeSuffixNodes (r : List Nat) (k : Nat) : List Nat :=
  r.drop k ++ [0]

/-- Splitting `fullRouteNodes r` at any index `k` yields `routePrefixNodes r k ++ routeSuffixNodes r k`. -/
theorem fullRouteNodes_split (r : List Nat) (k : Nat) :
    fullRouteNodes r = routePrefixNodes r k ++ routeSuffixNodes r k := by
  unfold fullRouteNodes routePrefixNodes routeSuffixNodes
  rw [List.cons_append, ← List.append_assoc, List.take_append_drop]

/-- O(n) forward pass: computes prefix summaries `[fwd[0], fwd[1], ..., fwd[r.length]]`
    where `fwd[k] = summarizeSeg inst (0 :: r.take k)`. -/
def buildForwardTableAux (inst : VrptwInstance) (acc : TwSummary) : List Nat → List TwSummary
  | [] => [acc]
  | c :: cs => acc :: buildForwardTableAux inst (concatSummary inst acc (singletonSummary inst c)) cs

def buildForwardTable (inst : VrptwInstance) (r : List Nat) : List TwSummary :=
  buildForwardTableAux inst (singletonSummary inst 0) r

/-- O(n) backward pass: computes suffix summaries `[bwd[0], bwd[1], ..., bwd[r.length]]`
    where `bwd[k] = summarizeSeg inst (r.drop k ++ [0])`. -/
def buildBackwardTable (inst : VrptwInstance) : List Nat → List TwSummary
  | [] => [singletonSummary inst 0]
  | c :: cs =>
    let rest := buildBackwardTable inst cs
    let headSummary :=
      match rest with
      | [] => singletonSummary inst c
      | s :: _ => concatSummary inst (singletonSummary inst c) s
    headSummary :: rest

theorem buildForwardTableAux_length (inst : VrptwInstance) (acc : TwSummary) :
    ∀ (r : List Nat), (buildForwardTableAux inst acc r).length = r.length + 1
  | [] => rfl
  | _ :: cs => by simp [buildForwardTableAux, buildForwardTableAux_length inst _ cs]

theorem buildForwardTable_length (inst : VrptwInstance) (r : List Nat) :
    (buildForwardTable inst r).length = r.length + 1 :=
  buildForwardTableAux_length inst _ r

theorem buildBackwardTable_length (inst : VrptwInstance) :
    ∀ (r : List Nat), (buildBackwardTable inst r).length = r.length + 1
  | [] => rfl
  | _ :: cs => by simp [buildBackwardTable, buildBackwardTable_length inst cs]

theorem buildForwardTableAux_getElem (inst : VrptwInstance) :
    ∀ (r : List Nat) (pref : List Nat) (_hp : pref ≠ []) (k : Nat) (hk : k ≤ r.length),
      (buildForwardTableAux inst (summarizeSeg inst pref) r)[k]'(by
        rw [buildForwardTableAux_length]; omega) =
      summarizeSeg inst (pref ++ r.take k)
  | [], pref, _, 0, _ => by simp [buildForwardTableAux]
  | [], _, _, k + 1, hk => by simp at hk
  | c :: cs, pref, _, 0, _ => by simp [buildForwardTableAux]
  | c :: cs, pref, hp, k + 1, hk => by
    simp only [buildForwardTableAux, List.getElem_cons_succ, List.take_succ_cons]
    have hstep :
        concatSummary inst (summarizeSeg inst pref) (singletonSummary inst c) =
        summarizeSeg inst (pref ++ [c]) := by
      rw [summarizeSeg_append inst pref c [] hp]
      rfl
    have hp' : pref ++ [c] ≠ [] := by simp
    have hk' : k ≤ cs.length := by simp at hk; omega
    have hrec := buildForwardTableAux_getElem inst cs (pref ++ [c]) hp' k hk'
    simpa only [hstep, List.append_assoc, List.singleton_append] using hrec

/-- Forward table correctness: `fwd[k]` is bit-for-bit identical to `summarizeSeg inst (routePrefixNodes r k)`. -/
theorem buildForwardTable_sound (inst : VrptwInstance) (r : List Nat) (k : Nat) (hk : k ≤ r.length) :
    (buildForwardTable inst r)[k]'(by rw [buildForwardTable_length]; omega) =
      summarizeSeg inst (routePrefixNodes r k) := by
  have h := buildForwardTableAux_getElem inst r [0] (List.cons_ne_nil _ _) k hk
  simpa [buildForwardTable, routePrefixNodes, summarizeSeg] using h

theorem buildBackwardTable_head (inst : VrptwInstance) :
    ∀ (r : List Nat),
      (buildBackwardTable inst r)[0]'(by rw [buildBackwardTable_length]; omega) =
        summarizeSeg inst (r ++ [0])
  | [] => rfl
  | c :: cs => by
    have ih := buildBackwardTable_head inst cs
    simp only [buildBackwardTable, List.getElem_cons_zero]
    cases hrest : buildBackwardTable inst cs with
    | nil =>
      have hlen := buildBackwardTable_length inst cs
      rw [hrest] at hlen; simp at hlen
    | cons s ss =>
      simp only [hrest, List.getElem_cons_zero] at ih
      rw [ih]
      cases cs with
      | nil => rfl
      | cons _ _ => rfl

/-- Backward table correctness: `bwd[k]` is bit-for-bit identical to `summarizeSeg inst (routeSuffixNodes r k)`. -/
theorem buildBackwardTable_sound (inst : VrptwInstance) :
    ∀ (r : List Nat) (k : Nat) (hk : k ≤ r.length),
      (buildBackwardTable inst r)[k]'(by rw [buildBackwardTable_length]; omega) =
        summarizeSeg inst (routeSuffixNodes r k)
  | r, 0, _ => by
    simpa [routeSuffixNodes] using buildBackwardTable_head inst r
  | [], k + 1, hk => by simp at hk
  | c :: cs, k + 1, hk => by
    have hk' : k ≤ cs.length := by simp at hk; omega
    simpa [buildBackwardTable, routeSuffixNodes] using buildBackwardTable_sound inst cs k hk'

/-! ## Part 6: O(1) Local-Search Move Feasibility Evaluators (Sound & Complete `↔`) -/

/-- O(1) check for concatenating a prefix summary `fwdP` (starting at depot `0`) and a
    suffix summary `bwdS` (ending at depot `0`) directly across edge `(fwdP.last, bwdS.first)`. -/
def evalJoinO1 (inst : VrptwInstance) (fwdP bwdS : TwSummary) : Bool :=
  (concatSummary inst fwdP bwdS).feasible

/-- O(1) explicit scalar formula for `evalJoinO1`:
    both summaries feasible AND `fwdP.earliestDep + travelTime fwdP.last bwdS.first ≤ bwdS.latestArr`. -/
theorem evalJoinO1_explicit_scalar (inst : VrptwInstance) (fwdP bwdS : TwSummary) :
    evalJoinO1 inst fwdP bwdS =
      (fwdP.feasible && bwdS.feasible &&
        decide (fwdP.earliestDep + inst.travelTime fwdP.last bwdS.first ≤ bwdS.latestArr)) := rfl

/-- O(1) customer removal evaluator: removing customer `c` between prefix `P` and suffix `S`
    is equivalent to joining `fwdP` directly with `bwdS`. -/
def evalRemoveO1 (inst : VrptwInstance) (fwdP bwdS : TwSummary) : Bool :=
  evalJoinO1 inst fwdP bwdS

/-- O(1) customer insertion evaluator: inserting customer `c` between prefix `P` and suffix `S`. -/
def evalInsertO1 (inst : VrptwInstance) (fwdP : TwSummary) (c : Nat) (bwdS : TwSummary) : Bool :=
  (concatSummary inst (concatSummary inst fwdP (singletonSummary inst c)) bwdS).feasible

/-- O(1) explicit scalar form of `evalInsertO1`:
    checks `fwdP`, `bwdS`, `c`'s window, arrival at `c` (`arrC ≤ twClose c`), and
    departure from `c` plus travel to `bwdS.first` against `bwdS.latestArr`. -/
theorem evalInsertO1_explicit_scalar (inst : VrptwInstance) (fwdP : TwSummary) (c : Nat)
    (bwdS : TwSummary) :
    evalInsertO1 inst fwdP c bwdS = true ↔
      fwdP.feasible = true ∧
      bwdS.feasible = true ∧
      (inst.node c).twOpen ≤ (inst.node c).twClose ∧
      let arrC := fwdP.earliestDep + inst.travelTime fwdP.last c
      arrC ≤ (inst.node c).twClose ∧
      max arrC (inst.node c).twOpen + (inst.node c).serviceTime +
        inst.travelTime c bwdS.first ≤ bwdS.latestArr := by
  simp only [evalInsertO1, concatSummary, singletonSummary, Bool.and_eq_true]
  constructor
  · intro h
    rcases h with ⟨⟨⟨⟨hfP, htwC⟩, harrC⟩, hfS⟩, hdepC⟩
    have htwC' := of_decide_eq_true htwC
    have harrC' := of_decide_eq_true harrC
    have hdepC' := of_decide_eq_true hdepC
    refine ⟨hfP, hfS, htwC', harrC', ?_⟩
    omega
  · intro ⟨hfP, hfS, htwC, harrC, hdepC⟩
    refine ⟨⟨⟨⟨hfP, decide_eq_true htwC⟩, decide_eq_true harrC⟩, hfS⟩, decide_eq_true ?_⟩
    omega

/-- O(1) inter-route relocate evaluator: move customer `c` from route `R1 = P1 ++ [c] ++ S1`
    into route `R2 = P2 ++ S2`. -/
def evalRelocateInterO1 (inst : VrptwInstance)
    (fwdP1 bwdS1 fwdP2 : TwSummary) (c : Nat) (bwdS2 : TwSummary) : Bool :=
  evalRemoveO1 inst fwdP1 bwdS1 && evalInsertO1 inst fwdP2 c bwdS2

/-- O(1) inter-route 2-opt* evaluator: swap tails of `R1 = P1 ++ S1` and `R2 = P2 ++ S2`
    to obtain `R1' = P1 ++ S2` and `R2' = P2 ++ S1`. -/
def evalTwoOptStarO1 (inst : VrptwInstance)
    (fwdP1 bwdS1 fwdP2 bwdS2 : TwSummary) : Bool :=
  evalJoinO1 inst fwdP1 bwdS2 && evalJoinO1 inst fwdP2 bwdS1

/-- O(1) intra-route 2-opt evaluator: reverse middle segment `M` in `P ++ M ++ S → P ++ M.reverse ++ S`
    using precomputed summary `revM` of `M.reverse`. -/
def evalIntraTwoOptO1 (inst : VrptwInstance) (fwdP revM bwdS : TwSummary) : Bool :=
  (concatSummary inst (concatSummary inst fwdP revM) bwdS).feasible

/-- O(1) inter-route 1-1 swap evaluator: swap customer `u` from `P1 ++ [u] ++ S1`
    with customer `v` from `P2 ++ [v] ++ S2`. -/
def evalSwapInterO1 (inst : VrptwInstance)
    (fwdP1 bwdS1 : TwSummary) (u : Nat) (fwdP2 bwdS2 : TwSummary) (v : Nat) : Bool :=
  evalInsertO1 inst fwdP1 v bwdS1 && evalInsertO1 inst fwdP2 u bwdS2

/-- O(1) Or-Opt segment relocate evaluator: move contiguous segment `M` (summary `segM`)
    from `P1 ++ M ++ S1` into `P2 ++ S2`. -/
def evalOrOptInterO1 (inst : VrptwInstance)
    (fwdP1 bwdS1 fwdP2 segM bwdS2 : TwSummary) : Bool :=
  evalJoinO1 inst fwdP1 bwdS1 &&
    (concatSummary inst (concatSummary inst fwdP2 segM) bwdS2).feasible

/-- Soundness & completeness (`↔`) of `evalJoinO1` / `evalRemoveO1`. -/
theorem evalJoinO1_sound_and_complete (inst : VrptwInstance) (P S : List Nat) :
    evalJoinO1 inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (S ++ [0])) = true ↔
      RouteFeasible inst (P ++ S) := by
  rw [routeFeasible_iff_summary_feasible]
  unfold evalJoinO1 fullRouteNodes
  have h1 : 0 :: P ≠ [] := List.cons_ne_nil _ _
  cases hS : S with
  | nil =>
    have heq : 0 :: ((P ++ []) ++ [0]) = (0 :: P) ++ [0] := by simp
    rw [heq, summarizeSeg_append inst (0 :: P) 0 [] h1]
    simp
  | cons s ss =>
    have heq : 0 :: ((P ++ (s :: ss)) ++ [0]) = (0 :: P) ++ (s :: (ss ++ [0])) := by simp
    rw [heq, summarizeSeg_append inst (0 :: P) s (ss ++ [0]) h1]
    simp

/-- Soundness & completeness (`↔`) of `evalRemoveO1` using O(n) precomputed forward/backward tables. -/
theorem evalRemoveO1_table_sound_and_complete (inst : VrptwInstance) (r : List Nat)
    (i : Nat) (hi : i < r.length) :
    let fwd := buildForwardTable inst r
    let bwd := buildBackwardTable inst r
    evalRemoveO1 inst
      (fwd[i]'(by rw [buildForwardTable_length]; omega))
      (bwd[i + 1]'(by rw [buildBackwardTable_length]; omega)) = true ↔
      RouteFeasible inst (r.take i ++ r.drop (i + 1)) := by
  simp only
  rw [buildForwardTable_sound inst r i (by omega),
      buildBackwardTable_sound inst r (i + 1) (by omega)]
  exact evalJoinO1_sound_and_complete inst (r.take i) (r.drop (i + 1))

/-- Soundness & completeness (`↔`) of `evalInsertO1`. -/
theorem evalInsertO1_sound_and_complete (inst : VrptwInstance) (P S : List Nat) (c : Nat) :
    evalInsertO1 inst (summarizeSeg inst (0 :: P)) c (summarizeSeg inst (S ++ [0])) = true ↔
      RouteFeasible inst (P ++ [c] ++ S) := by
  rw [routeFeasible_iff_summary_feasible]
  unfold evalInsertO1 fullRouteNodes
  have hP : 0 :: P ≠ [] := List.cons_ne_nil _ _
  have hPc : (0 :: P) ++ [c] ≠ [] := by simp
  have hmid : concatSummary inst (summarizeSeg inst (0 :: P)) (singletonSummary inst c) =
      summarizeSeg inst ((0 :: P) ++ [c]) := by
    rw [summarizeSeg_append inst (0 :: P) c [] hP]
    rfl
  rw [hmid]
  cases hS : S with
  | nil =>
    have heq : 0 :: ((P ++ [c] ++ []) ++ [0]) = ((0 :: P) ++ [c]) ++ [0] := by simp
    rw [heq, summarizeSeg_append inst ((0 :: P) ++ [c]) 0 [] hPc]
    simp
  | cons s ss =>
    have heq : 0 :: ((P ++ [c] ++ (s :: ss)) ++ [0]) = ((0 :: P) ++ [c]) ++ (s :: (ss ++ [0])) := by
      simp [List.append_assoc]
    rw [heq, summarizeSeg_append inst ((0 :: P) ++ [c]) s (ss ++ [0]) hPc]
    simp

/-- Soundness & completeness (`↔`) of `evalInsertO1` using O(n) precomputed forward/backward tables. -/
theorem evalInsertO1_table_sound_and_complete (inst : VrptwInstance) (r : List Nat)
    (i : Nat) (hi : i ≤ r.length) (c : Nat) :
    let fwd := buildForwardTable inst r
    let bwd := buildBackwardTable inst r
    evalInsertO1 inst
      (fwd[i]'(by rw [buildForwardTable_length]; omega)) c
      (bwd[i]'(by rw [buildBackwardTable_length]; omega)) = true ↔
      RouteFeasible inst (r.take i ++ [c] ++ r.drop i) := by
  simp only
  rw [buildForwardTable_sound inst r i hi, buildBackwardTable_sound inst r i hi]
  exact evalInsertO1_sound_and_complete inst (r.take i) (r.drop i) c

/-- Soundness & completeness (`↔`) of `evalRelocateInterO1`. -/
theorem evalRelocateInterO1_sound_and_complete (inst : VrptwInstance)
    (P1 S1 P2 S2 : List Nat) (c : Nat) :
    evalRelocateInterO1 inst
      (summarizeSeg inst (0 :: P1)) (summarizeSeg inst (S1 ++ [0]))
      (summarizeSeg inst (0 :: P2)) c (summarizeSeg inst (S2 ++ [0])) = true ↔
      RouteFeasible inst (P1 ++ S1) ∧ RouteFeasible inst (P2 ++ [c] ++ S2) := by
  unfold evalRelocateInterO1 evalRemoveO1
  rw [Bool.and_eq_true,
      evalJoinO1_sound_and_complete inst P1 S1,
      evalInsertO1_sound_and_complete inst P2 S2 c]

/-- Soundness & completeness (`↔`) of `evalTwoOptStarO1`. -/
theorem evalTwoOptStarO1_sound_and_complete (inst : VrptwInstance)
    (P1 S1 P2 S2 : List Nat) :
    evalTwoOptStarO1 inst
      (summarizeSeg inst (0 :: P1)) (summarizeSeg inst (S1 ++ [0]))
      (summarizeSeg inst (0 :: P2)) (summarizeSeg inst (S2 ++ [0])) = true ↔
      RouteFeasible inst (P1 ++ S2) ∧ RouteFeasible inst (P2 ++ S1) := by
  unfold evalTwoOptStarO1
  rw [Bool.and_eq_true,
      evalJoinO1_sound_and_complete inst P1 S2,
      evalJoinO1_sound_and_complete inst P2 S1]

/-- Helper: general 3-segment concatenation `0 :: P ++ M ++ S ++ [0]` for non-empty `M`. -/
theorem evalThreeSegO1_sound_and_complete (inst : VrptwInstance)
    (P M S : List Nat) (hM : M ≠ []) :
    (concatSummary inst
      (concatSummary inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst M))
      (summarizeSeg inst (S ++ [0]))).feasible = true ↔
      RouteFeasible inst (P ++ M ++ S) := by
  rw [routeFeasible_iff_summary_feasible]
  unfold fullRouteNodes
  cases hM' : M with
  | nil => exact absurd hM' hM
  | cons m ms =>
    have hP : 0 :: P ≠ [] := List.cons_ne_nil _ _
    have hPM : (0 :: P) ++ (m :: ms) ≠ [] := by simp
    have h1 : concatSummary inst (summarizeSeg inst (0 :: P)) (summarizeSeg inst (m :: ms)) =
        summarizeSeg inst ((0 :: P) ++ (m :: ms)) := by
      rw [summarizeSeg_append inst (0 :: P) m ms hP]
    rw [h1]
    cases hS : S with
    | nil =>
      have heq : 0 :: ((P ++ (m :: ms) ++ []) ++ [0]) = ((0 :: P) ++ (m :: ms)) ++ [0] := by
        simp [List.append_assoc]
      rw [heq, summarizeSeg_append inst ((0 :: P) ++ (m :: ms)) 0 [] hPM]
      simp
    | cons s ss =>
      have heq : 0 :: ((P ++ (m :: ms) ++ (s :: ss)) ++ [0]) =
          ((0 :: P) ++ (m :: ms)) ++ (s :: (ss ++ [0])) := by
        simp [List.append_assoc]
      rw [heq, summarizeSeg_append inst ((0 :: P) ++ (m :: ms)) s (ss ++ [0]) hPM]
      simp

/-- Soundness & completeness (`↔`) of `evalIntraTwoOptO1` (reversing non-empty subsegment `M`). -/
theorem evalIntraTwoOptO1_sound_and_complete (inst : VrptwInstance)
    (P M S : List Nat) (hM : M ≠ []) :
    evalIntraTwoOptO1 inst
      (summarizeSeg inst (0 :: P))
      (summarizeSeg inst M.reverse)
      (summarizeSeg inst (S ++ [0])) = true ↔
      RouteFeasible inst (P ++ M.reverse ++ S) := by
  have hMrev : M.reverse ≠ [] := by
    intro h
    have := List.length_reverse (as := M)
    rw [h] at this
    exact hM (List.eq_nil_of_length_eq_zero this.symm)
  exact evalThreeSegO1_sound_and_complete inst P M.reverse S hMrev

/-- Soundness & completeness (`↔`) of `evalSwapInterO1`. -/
theorem evalSwapInterO1_sound_and_complete (inst : VrptwInstance)
    (P1 S1 : List Nat) (u : Nat) (P2 S2 : List Nat) (v : Nat) :
    evalSwapInterO1 inst
      (summarizeSeg inst (0 :: P1)) (summarizeSeg inst (S1 ++ [0])) u
      (summarizeSeg inst (0 :: P2)) (summarizeSeg inst (S2 ++ [0])) v = true ↔
      RouteFeasible inst (P1 ++ [v] ++ S1) ∧ RouteFeasible inst (P2 ++ [u] ++ S2) := by
  unfold evalSwapInterO1
  rw [Bool.and_eq_true,
      evalInsertO1_sound_and_complete inst P1 S1 v,
      evalInsertO1_sound_and_complete inst P2 S2 u]

/-- Soundness & completeness (`↔`) of `evalOrOptInterO1` for any non-empty moved chain `M`. -/
theorem evalOrOptInterO1_sound_and_complete (inst : VrptwInstance)
    (P1 S1 P2 M S2 : List Nat) (hM : M ≠ []) :
    evalOrOptInterO1 inst
      (summarizeSeg inst (0 :: P1)) (summarizeSeg inst (S1 ++ [0]))
      (summarizeSeg inst (0 :: P2)) (summarizeSeg inst M) (summarizeSeg inst (S2 ++ [0])) = true ↔
      RouteFeasible inst (P1 ++ S1) ∧ RouteFeasible inst (P2 ++ M ++ S2) := by
  unfold evalOrOptInterO1
  rw [Bool.and_eq_true,
      evalJoinO1_sound_and_complete inst P1 S1,
      evalThreeSegO1_sound_and_complete inst P2 M S2 hM]

/-! ## Part 7: Concrete Negative-Control Refutation Theorems -/

/-- Negative-control instance 1: inserting customer `3` at the start of route `[1, 2]`
    satisfies both `3`'s own window and immediate successor `1`'s window, yet pushes
    downstream customer `2` past `twClose 2 = 25`. -/
def negInstRipple : VrptwInstance where
  numNodes := 4
  node
    | 0 => { twOpen := 0,  twClose := 100, serviceTime := 0 }
    | 1 => { twOpen := 0,  twClose := 20,  serviceTime := 5 }
    | 2 => { twOpen := 0,  twClose := 25,  serviceTime := 5 }
    | 3 => { twOpen := 0,  twClose := 15,  serviceTime := 10 }
    | _ => { twOpen := 0,  twClose := 0,   serviceTime := 0 }
  travelTime
    | u, v => if u = v then 0 else 5

/-- Negative Control 1: Local adjacency check passes (both `3` and `1` meet their own windows),
    yet the ripple pushes downstream customer `2` to arrival `30 > 25`.
    `evalInsertO1` catches the violation via backward-propagated `bwdS.latestArr = 15`. -/
theorem neg_ctrl_local_window_ok_but_suffix_violated :
    RouteFeasible negInstRipple [1, 2] ∧
    (5 ≤ (negInstRipple.node 3).twClose ∧ 20 ≤ (negInstRipple.node 1).twClose) ∧
    ¬ RouteFeasible negInstRipple [3, 1, 2] ∧
    evalInsertO1 negInstRipple
      (summarizeSeg negInstRipple [0]) 3 (summarizeSeg negInstRipple [1, 2, 0]) = false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Negative-control instance 2: symmetric travel times (`travelTime u v = travelTime v u`),
    feasible route `[1, 2]`, yet reversed route `[2, 1]` violates customer `1`'s window. -/
def negInstSymReverse : VrptwInstance where
  numNodes := 3
  node
    | 0 => { twOpen := 0,  twClose := 100, serviceTime := 0 }
    | 1 => { twOpen := 0,  twClose := 10,  serviceTime := 5 }
    | 2 => { twOpen := 20, twClose := 30,  serviceTime := 5 }
    | _ => { twOpen := 0,  twClose := 0,   serviceTime := 0 }
  travelTime
    | u, v => if u = v then 0 else 4

/-- Negative Control 2: Even under a symmetric travel-time matrix, reversing a feasible segment
    `[1, 2]` into `[2, 1]` breaks time windows; `evalIntraTwoOptO1` rejects it. -/
theorem neg_ctrl_symmetric_travel_reverse_infeasible :
    negInstSymReverse.SymmetricTravel ∧
    RouteFeasible negInstSymReverse [1, 2] ∧
    ¬ RouteFeasible negInstSymReverse [2, 1] ∧
    evalIntraTwoOptO1 negInstSymReverse
      (summarizeSeg negInstSymReverse [0])
      (summarizeSeg negInstSymReverse [1, 2].reverse)
      (summarizeSeg negInstSymReverse [0]) = false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro u v
  simp only [negInstSymReverse]
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h']

/-- Negative Control 3: Tightness of forward time-window slack (`forwardSlack = 5`):
    on `negInstRipple` suffix `[1, 2, 0]` entered at `arrTime = 10`, delay `δ = 5` is feasible
    while delay `δ = 6 = forwardSlack + 1` is infeasible. -/
theorem neg_ctrl_slack_exceeded_by_one_breaks_feasibility :
    forwardSlack (summarizeSeg negInstRipple [1, 2, 0]) 10 = 5 ∧
    (evalSeg negInstRipple (10 + 5) [1, 2, 0]).isSome = true ∧
    evalSeg negInstRipple (10 + 6) [1, 2, 0] = none := by
  refine ⟨by decide, by decide, by decide⟩

/-- Negative-control instance 4: inter-route 2-opt* where `R1' = P1 ++ S2` is feasible,
    but `R2' = P2 ++ S1` exceeds depot closing time `twClose 0 = 30`. -/
def negInstTwoOptStar : VrptwInstance where
  numNodes := 5
  node
    | 0 => { twOpen := 0,  twClose := 30, serviceTime := 0 }
    | 1 => { twOpen := 0,  twClose := 20, serviceTime := 2 }
    | 2 => { twOpen := 0,  twClose := 20, serviceTime := 10 }
    | 3 => { twOpen := 15, twClose := 25, serviceTime := 5 }
    | 4 => { twOpen := 0,  twClose := 25, serviceTime := 2 }
    | _ => { twOpen := 0,  twClose := 0,  serviceTime := 0 }
  travelTime
    | u, v => if u = v then 0 else 4

/-- Negative Control 4: Inter-route 2-opt* where first cross-route `[1, 4]` is feasible
    yet second cross-route `[3, 2]` returns to depot at `38 > 30`; `evalTwoOptStarO1` rejects. -/
theorem neg_ctrl_two_opt_star_one_side_feasible_other_fails :
    RouteFeasible negInstTwoOptStar [1, 2] ∧
    RouteFeasible negInstTwoOptStar [3, 4] ∧
    RouteFeasible negInstTwoOptStar [1, 4] ∧
    ¬ RouteFeasible negInstTwoOptStar [3, 2] ∧
    evalTwoOptStarO1 negInstTwoOptStar
      (summarizeSeg negInstTwoOptStar [0, 1]) (summarizeSeg negInstTwoOptStar [2, 0])
      (summarizeSeg negInstTwoOptStar [0, 3]) (summarizeSeg negInstTwoOptStar [4, 0]) = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Negative-control instance 5: non-metric travel times where direct arc `0 → 2` takes `25`
    while detour `0 → 1 → 2` takes `5 + 0 + 5 = 10`, so removing `1` from feasible route `[1, 2]`
    causes `[2]` to miss `twClose 2 = 20`. -/
def negInstNonMetricRemove : VrptwInstance where
  numNodes := 3
  node
    | 0 => { twOpen := 0, twClose := 100, serviceTime := 0 }
    | 1 => { twOpen := 0, twClose := 20,  serviceTime := 0 }
    | 2 => { twOpen := 0, twClose := 20,  serviceTime := 5 }
    | _ => { twOpen := 0, twClose := 0,   serviceTime := 0 }
  travelTime
    | 0, 2 => 25
    | u, v => if u = v then 0 else 5

/-- Negative Control 5: Under non-metric travel times, even removing a customer from a feasible
    route can break time-window feasibility; `evalRemoveO1` is necessary and rejects it. -/
theorem neg_ctrl_removing_customer_breaks_non_metric_tw :
    RouteFeasible negInstNonMetricRemove [1, 2] ∧
    ¬ RouteFeasible negInstNonMetricRemove [2] ∧
    evalRemoveO1 negInstNonMetricRemove
      (summarizeSeg negInstNonMetricRemove [0])
      (summarizeSeg negInstNonMetricRemove [2, 0]) = false := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## Part 8: Master Soundness Theorem -/

/-- Master Soundness Theorem for VROOOM VRPTW Forward/Backward Time-Window Slack &
    O(1) Move Feasibility Evaluation:
    1. Exact semantic equivalence (`↔`) between O(n) `evalSeg` and 3-parameter `TwSummary`.
    2. Exact semigroup associativity of `concatSummary` for well-formed summaries.
    3. Exact forward time-window slack delay tolerance (`↔`) and waiting-absorption invariance.
    4. O(n) forward prefix and backward suffix table exactness for all route split indices.
    5. Exact O(1) soundness & completeness (`↔`) for customer removal, customer insertion,
       inter-route relocate, inter-route 2-opt*, intra-route 2-opt, inter-route 1-1 swap,
       and inter-route Or-opt segment relocation.
    6. All 5 negative-control refutations confirm downstream ripple checking, reversal
       directionality, exact slack tightness, dual-route 2-opt* gating, and non-metric removal checks. -/
theorem vrooom_vrptw_time_window_slack_o1_master_sound :
    -- 1. Exact segment transfer-function characterization
    (∀ (inst : VrptwInstance) (seg : List Nat) (t d : Nat),
      seg ≠ [] →
      (evalSeg inst t seg = some d ↔
        (summarizeSeg inst seg).feasible = true ∧
        t ≤ (summarizeSeg inst seg).latestArr ∧
        d = max (t + (summarizeSeg inst seg).minDur) (summarizeSeg inst seg).earliestDep)) ∧
    -- 2. Associative semigroup law on well-formed summaries
    (∀ (inst : VrptwInstance) (s1 s2 s3 : TwSummary),
      s2.WF →
      concatSummary inst (concatSummary inst s1 s2) s3 =
      concatSummary inst s1 (concatSummary inst s2 s3)) ∧
    -- 3. Forward slack exact delay tolerance & waiting absorption
    ((∀ (inst : VrptwInstance) (seg : List Nat) (arrTime δ : Nat),
      seg ≠ [] →
      (summarizeSeg inst seg).feasible = true →
      arrTime ≤ (summarizeSeg inst seg).latestArr →
      ((evalSeg inst (arrTime + δ) seg).isSome = true ↔
        δ ≤ forwardSlack (summarizeSeg inst seg) arrTime)) ∧
     (∀ (inst : VrptwInstance) (seg : List Nat) (arrTime δ : Nat),
      seg ≠ [] →
      (summarizeSeg inst seg).feasible = true →
      arrTime + δ ≤ (summarizeSeg inst seg).latestArr →
      arrTime + δ + (summarizeSeg inst seg).minDur ≤ (summarizeSeg inst seg).earliestDep →
      evalSeg inst (arrTime + δ) seg = evalSeg inst arrTime seg)) ∧
    -- 4. O(n) forward prefix & backward suffix table exactness
    ((∀ (inst : VrptwInstance) (r : List Nat) (k : Nat) (hk : k ≤ r.length),
      (buildForwardTable inst r)[k]'(by rw [buildForwardTable_length]; omega) =
        summarizeSeg inst (routePrefixNodes r k)) ∧
     (∀ (inst : VrptwInstance) (r : List Nat) (k : Nat) (hk : k ≤ r.length),
      (buildBackwardTable inst r)[k]'(by rw [buildBackwardTable_length]; omega) =
        summarizeSeg inst (routeSuffixNodes r k))) ∧
    -- 5. O(1) move evaluators soundness & completeness (↔)
    ((∀ (inst : VrptwInstance) (r : List Nat) (i : Nat) (hi : i < r.length),
      evalRemoveO1 inst
        ((buildForwardTable inst r)[i]'(by rw [buildForwardTable_length]; omega))
        ((buildBackwardTable inst r)[i + 1]'(by rw [buildBackwardTable_length]; omega)) = true ↔
        RouteFeasible inst (r.take i ++ r.drop (i + 1))) ∧
     (∀ (inst : VrptwInstance) (r : List Nat) (i : Nat) (hi : i ≤ r.length) (c : Nat),
      evalInsertO1 inst
        ((buildForwardTable inst r)[i]'(by rw [buildForwardTable_length]; omega)) c
        ((buildBackwardTable inst r)[i]'(by rw [buildBackwardTable_length]; omega)) = true ↔
        RouteFeasible inst (r.take i ++ [c] ++ r.drop i)) ∧
     (∀ (inst : VrptwInstance) (P1 S1 P2 S2 : List Nat) (c : Nat),
      evalRelocateInterO1 inst
        (summarizeSeg inst (0 :: P1)) (summarizeSeg inst (S1 ++ [0]))
        (summarizeSeg inst (0 :: P2)) c (summarizeSeg inst (S2 ++ [0])) = true ↔
        RouteFeasible inst (P1 ++ S1) ∧ RouteFeasible inst (P2 ++ [c] ++ S2)) ∧
     (∀ (inst : VrptwInstance) (P1 S1 P2 S2 : List Nat),
      evalTwoOptStarO1 inst
        (summarizeSeg inst (0 :: P1)) (summarizeSeg inst (S1 ++ [0]))
        (summarizeSeg inst (0 :: P2)) (summarizeSeg inst (S2 ++ [0])) = true ↔
        RouteFeasible inst (P1 ++ S2) ∧ RouteFeasible inst (P2 ++ S1)) ∧
     (∀ (inst : VrptwInstance) (P M S : List Nat),
      M ≠ [] →
      (evalIntraTwoOptO1 inst
        (summarizeSeg inst (0 :: P))
        (summarizeSeg inst M.reverse)
        (summarizeSeg inst (S ++ [0])) = true ↔
        RouteFeasible inst (P ++ M.reverse ++ S))) ∧
     (∀ (inst : VrptwInstance) (P1 S1 : List Nat) (u : Nat) (P2 S2 : List Nat) (v : Nat),
      evalSwapInterO1 inst
        (summarizeSeg inst (0 :: P1)) (summarizeSeg inst (S1 ++ [0])) u
        (summarizeSeg inst (0 :: P2)) (summarizeSeg inst (S2 ++ [0])) v = true ↔
        RouteFeasible inst (P1 ++ [v] ++ S1) ∧ RouteFeasible inst (P2 ++ [u] ++ S2)) ∧
     (∀ (inst : VrptwInstance) (P1 S1 P2 M S2 : List Nat),
      M ≠ [] →
      (evalOrOptInterO1 inst
        (summarizeSeg inst (0 :: P1)) (summarizeSeg inst (S1 ++ [0]))
        (summarizeSeg inst (0 :: P2)) (summarizeSeg inst M)
        (summarizeSeg inst (S2 ++ [0])) = true ↔
        RouteFeasible inst (P1 ++ S1) ∧ RouteFeasible inst (P2 ++ M ++ S2)))) ∧
    -- 6. Five concrete negative-control refutation theorems
    ((¬ RouteFeasible negInstRipple [3, 1, 2] ∧
      evalInsertO1 negInstRipple
        (summarizeSeg negInstRipple [0]) 3 (summarizeSeg negInstRipple [1, 2, 0]) = false) ∧
     (negInstSymReverse.SymmetricTravel ∧
      ¬ RouteFeasible negInstSymReverse [2, 1] ∧
      evalIntraTwoOptO1 negInstSymReverse
        (summarizeSeg negInstSymReverse [0])
        (summarizeSeg negInstSymReverse [1, 2].reverse)
        (summarizeSeg negInstSymReverse [0]) = false) ∧
     (forwardSlack (summarizeSeg negInstRipple [1, 2, 0]) 10 = 5 ∧
      (evalSeg negInstRipple (10 + 5) [1, 2, 0]).isSome = true ∧
      evalSeg negInstRipple (10 + 6) [1, 2, 0] = none) ∧
     (RouteFeasible negInstTwoOptStar [1, 4] ∧
      ¬ RouteFeasible negInstTwoOptStar [3, 2] ∧
      evalTwoOptStarO1 negInstTwoOptStar
        (summarizeSeg negInstTwoOptStar [0, 1]) (summarizeSeg negInstTwoOptStar [2, 0])
        (summarizeSeg negInstTwoOptStar [0, 3]) (summarizeSeg negInstTwoOptStar [4, 0]) = false) ∧
     (RouteFeasible negInstNonMetricRemove [1, 2] ∧
      ¬ RouteFeasible negInstNonMetricRemove [2] ∧
      evalRemoveO1 negInstNonMetricRemove
        (summarizeSeg negInstNonMetricRemove [0])
        (summarizeSeg negInstNonMetricRemove [2, 0]) = false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact evalSeg_eq_some_iff
  · exact concatSummary_assoc
  · exact ⟨forwardSlack_exact_delay_tolerance, waiting_absorbs_delay⟩
  · exact ⟨buildForwardTable_sound, buildBackwardTable_sound⟩
  · exact ⟨evalRemoveO1_table_sound_and_complete,
           evalInsertO1_table_sound_and_complete,
           evalRelocateInterO1_sound_and_complete,
           evalTwoOptStarO1_sound_and_complete,
           evalIntraTwoOptO1_sound_and_complete,
           evalSwapInterO1_sound_and_complete,
           evalOrOptInterO1_sound_and_complete⟩
  · exact ⟨⟨neg_ctrl_local_window_ok_but_suffix_violated.2.2.1,
            neg_ctrl_local_window_ok_but_suffix_violated.2.2.2⟩,
           ⟨neg_ctrl_symmetric_travel_reverse_infeasible.1,
            neg_ctrl_symmetric_travel_reverse_infeasible.2.2.1,
            neg_ctrl_symmetric_travel_reverse_infeasible.2.2.2⟩,
           neg_ctrl_slack_exceeded_by_one_breaks_feasibility,
           ⟨neg_ctrl_two_opt_star_one_side_feasible_other_fails.2.2.1,
            neg_ctrl_two_opt_star_one_side_feasible_other_fails.2.2.2.1,
            neg_ctrl_two_opt_star_one_side_feasible_other_fails.2.2.2.2⟩,
           neg_ctrl_removing_customer_breaks_non_metric_tw⟩

end ZedVerify.VrooomVrptwTimeWindowSlackSound

#print axioms ZedVerify.VrooomVrptwTimeWindowSlackSound.vrooom_vrptw_time_window_slack_o1_master_sound
