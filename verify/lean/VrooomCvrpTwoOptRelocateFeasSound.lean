/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  VROOOM CVRP 2-Opt & Relocate Local-Search Moves
  Preserving Route Capacity, Visit Completeness, and Strict Cost Descent

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & VROOOM routing core)
  Source:     zed/lib/vrooom/cvrp_local_search.zed
  Module:     verify/lean/VrooomCvrpTwoOptRelocateFeasSound.lean

  Pure Lean 4 core + `Init` (ZERO external imports), zero-trust
  (`--trust=0 -DwarningAsError=true`), kernel-checked formal proofs:
  0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `partial`,
  0 `unsafe`, 0 `opaque`, 0 `implemented_by`, 0 warnings.
-/

namespace ZedVerify.VrooomCvrpTwoOptRelocateFeasSound

/-! ## Part 1: CVRP Instance, Route & Solution Semantics -/

/-- A single vehicle route: ordered sequence of customer IDs `1 .. numNodes - 1`
    with implicit depot (`0`) departure and return (`0 -> c_1 -> ... -> c_k -> 0`). -/
abbrev Route := List Nat

/-- A CVRP solution: list of vehicle routes. -/
abbrev Solution := List Route

/-- Immutable CVRP instance mirroring `CvrpProblem` in `zed/lib/vrooom/cvrp_local_search.zed`.
    Node `0` is the depot; nodes `1 .. numNodes - 1` are customers.
    Costs and demands are non-negative (`Nat`), supporting arbitrary asymmetric cost matrices. -/
structure CvrpInstance where
  numNodes : Nat
  capacity : Nat
  demand   : Nat → Nat
  cost     : Nat → Nat → Nat

/-- Well-formedness predicate matching `cvrp_validate_problem` for CVRP capacity constraints:
    at least one customer (`numNodes ≥ 2`), strictly positive vehicle capacity (`capacity > 0`),
    zero depot demand (`demand 0 = 0`), and every customer's demand fits in a single vehicle. -/
def CvrpInstance.Valid (inst : CvrpInstance) : Prop :=
  2 ≤ inst.numNodes ∧
  0 < inst.capacity ∧
  inst.demand 0 = 0 ∧
  ∀ c, 1 ≤ c → c < inst.numNodes → inst.demand c ≤ inst.capacity

/-- Symmetry predicate for undirected CVRP cost matrices. -/
def CvrpInstance.SymmetricCost (inst : CvrpInstance) : Prop :=
  ∀ u v, inst.cost u v = inst.cost v u

/-- Valid customer ID predicate (`1 ≤ c < numNodes`). -/
def ValidCustomer (inst : CvrpInstance) (c : Nat) : Prop :=
  1 ≤ c ∧ c < inst.numNodes

/-- Total customer demand served by a route (`load` in `cvrp_eval_route`). -/
def routeLoad (inst : CvrpInstance) : Route → Nat
  | [] => 0
  | c :: cs => inst.demand c + routeLoad inst cs

/-- Travel cost from `prev` through intermediate customers `r` to terminal node `dest`. -/
def routeCostEnd (inst : CvrpInstance) (prev dest : Nat) : Route → Nat
  | [] => inst.cost prev dest
  | c :: cs => inst.cost prev c + routeCostEnd inst c dest cs

/-- Remaining travel cost of a route suffix starting from node `prev` and returning to depot `0`. -/
def routeCostFrom (inst : CvrpInstance) (prev : Nat) (r : Route) : Nat :=
  routeCostEnd inst prev 0 r

/-- Total travel cost of a route with implicit depot `0` start and return (`cvrp_eval_route`).
    An empty route incurs zero cost, matching `route.len == 0` in `cvrp_eval_route`. -/
def routeCost (inst : CvrpInstance) : Route → Nat
  | [] => 0
  | c :: cs => inst.cost 0 c + routeCostFrom inst c cs

/-- Total cost of a CVRP solution: sum of all route costs. -/
def solutionCost (inst : CvrpInstance) : Solution → Nat
  | [] => 0
  | r :: rs => routeCost inst r + solutionCost inst rs

/-- Removes empty routes from a solution, matching `compact_routes` in `cvrp_local_search.zed`. -/
def compactRoutes : Solution → Solution
  | [] => []
  | r :: rs => if r.isEmpty then compactRoutes rs else r :: compactRoutes rs

/-- Multiplicity of node ID `c` in route `r`. -/
def countInRoute (c : Nat) : Route → Nat
  | [] => 0
  | x :: xs => (if x = c then 1 else 0) + countInRoute c xs

/-- Multiplicity of node ID `c` across all routes in solution `sol`. -/
def countInSolution (c : Nat) : Solution → Nat
  | [] => 0
  | r :: rs => countInRoute c r + countInSolution c rs

/-! ## Part 2: Feasibility Invariants (Capacity, Valid Customers, Visit Completeness) -/

/-- Every entry in route `r` is a valid customer ID `1 ≤ c < inst.numNodes`. -/
def RouteValidCustomers (inst : CvrpInstance) (r : Route) : Prop :=
  ∀ c, c ∈ r → ValidCustomer inst c

/-- Route `r` respects vehicle capacity (`routeLoad inst r ≤ inst.capacity`). -/
def RouteCapFeasible (inst : CvrpInstance) (r : Route) : Prop :=
  routeLoad inst r ≤ inst.capacity

/-- Single-route CVRP feasibility: valid customer IDs and capacity compliance. -/
def RouteFeasible (inst : CvrpInstance) (r : Route) : Prop :=
  RouteValidCustomers inst r ∧ RouteCapFeasible inst r

/-- Visit completeness and exact-once coverage (matching `cvrp_verify_solution`):
    every valid customer `1 ≤ c < numNodes` is visited exactly once across all routes,
    and no non-customer ID (`c = 0` or `c ≥ numNodes`) appears in any route. -/
def VisitComplete (inst : CvrpInstance) (sol : Solution) : Prop :=
  (∀ c, ValidCustomer inst c → countInSolution c sol = 1) ∧
  (∀ c, ¬ ValidCustomer inst c → countInSolution c sol = 0)

/-- Full CVRP solution feasibility: exact-once visit completeness across all customers
    and capacity feasibility on every route in the solution. -/
def SolutionFeasible (inst : CvrpInstance) (sol : Solution) : Prop :=
  VisitComplete inst sol ∧ (∀ r, r ∈ sol → RouteCapFeasible inst r)

/-! ## Part 3: Core Algebraic Conservation Lemmas -/

theorem routeLoad_append (inst : CvrpInstance) (a b : Route) :
    routeLoad inst (a ++ b) = routeLoad inst a + routeLoad inst b := by
  induction a with
  | nil => simp [routeLoad]
  | cons x xs ih =>
    simp only [List.cons_append, routeLoad, ih]
    omega

theorem routeLoad_reverse (inst : CvrpInstance) (r : Route) :
    routeLoad inst r.reverse = routeLoad inst r := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, routeLoad_append, routeLoad, ih]
    omega

theorem countInRoute_append (c : Nat) (a b : Route) :
    countInRoute c (a ++ b) = countInRoute c a + countInRoute c b := by
  induction a with
  | nil => simp [countInRoute]
  | cons x xs ih =>
    simp only [List.cons_append, countInRoute, ih]
    omega

theorem countInRoute_reverse (c : Nat) (r : Route) :
    countInRoute c r.reverse = countInRoute c r := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, countInRoute_append, countInRoute, ih]
    omega

theorem countInRoute_pos_of_mem {c : Nat} {r : Route} (h : c ∈ r) :
    1 ≤ countInRoute c r := by
  induction r with
  | nil => contradiction
  | cons x xs ih =>
    simp only [countInRoute]
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      simp
    | inr hmem =>
      have hih := ih hmem
      omega

theorem countInSolution_pos_of_mem {c : Nat} {r : Route} {sol : Solution}
    (hr : r ∈ sol) (hc : c ∈ r) : 1 ≤ countInSolution c sol := by
  induction sol with
  | nil => contradiction
  | cons s ss ih =>
    simp only [countInSolution]
    cases List.mem_cons.mp hr with
    | inl heq =>
      subst heq
      have hpos := countInRoute_pos_of_mem hc
      omega
    | inr hmem =>
      have hih := ih hmem
      omega

theorem visitComplete_implies_validCustomers (inst : CvrpInstance) (sol : Solution)
    (hvc : VisitComplete inst sol) :
    ∀ r, r ∈ sol → RouteValidCustomers inst r := by
  intro r hr c hc
  by_cases hval : ValidCustomer inst c
  · exact hval
  · exfalso
    have hzero := hvc.2 c hval
    have hpos := countInSolution_pos_of_mem hr hc
    omega

theorem solutionFeasible_implies_all_routes_feasible (inst : CvrpInstance) (sol : Solution)
    (hfeas : SolutionFeasible inst sol) :
    ∀ r, r ∈ sol → RouteFeasible inst r := by
  intro r hr
  exact ⟨visitComplete_implies_validCustomers inst sol hfeas.1 r hr, hfeas.2 r hr⟩

theorem countInSolution_compactRoutes (c : Nat) (sol : Solution) :
    countInSolution c (compactRoutes sol) = countInSolution c sol := by
  induction sol with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil =>
      simp [compactRoutes, countInSolution, countInRoute, ih]
    | cons x xs =>
      simp [compactRoutes, countInSolution, ih]

theorem solutionCost_compactRoutes (inst : CvrpInstance) (sol : Solution) :
    solutionCost inst (compactRoutes sol) = solutionCost inst sol := by
  induction sol with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil =>
      simp [compactRoutes, solutionCost, routeCost, ih]
    | cons x xs =>
      simp [compactRoutes, solutionCost, ih]

theorem mem_of_mem_compactRoutes {r : Route} {sol : Solution}
    (h : r ∈ compactRoutes sol) : r ∈ sol := by
  induction sol with
  | nil => simp [compactRoutes] at h
  | cons s ss ih =>
    cases s with
    | nil =>
      simp [compactRoutes] at h
      exact List.mem_cons_of_mem [] (ih h)
    | cons x xs =>
      simp [compactRoutes] at h
      cases h with
      | inl heq => exact heq ▸ List.mem_cons_self
      | inr hmem => exact List.mem_cons_of_mem (x :: xs) (ih hmem)

theorem compactRoutes_preserves_visitComplete (inst : CvrpInstance) (sol : Solution)
    (hvc : VisitComplete inst sol) : VisitComplete inst (compactRoutes sol) := by
  constructor
  · intro c hc
    rw [countInSolution_compactRoutes]
    exact hvc.1 c hc
  · intro c hc
    rw [countInSolution_compactRoutes]
    exact hvc.2 c hc

theorem compactRoutes_preserves_feasible (inst : CvrpInstance) (sol : Solution)
    (hfeas : SolutionFeasible inst sol) : SolutionFeasible inst (compactRoutes sol) := by
  refine ⟨compactRoutes_preserves_visitComplete inst sol hfeas.1, ?_⟩
  intro r hr
  exact hfeas.2 r (mem_of_mem_compactRoutes hr)

/-! ### List Update (`List.set`) Conservation Laws -/

theorem countInSolution_set (c : Nat) (sol : Solution) (i : Nat) (r' : Route)
    (hi : i < sol.length) :
    countInSolution c (sol.set i r') + countInRoute c (sol[i]'hi) =
      countInSolution c sol + countInRoute c r' := by
  induction sol generalizing i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, countInSolution]
      omega
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, countInSolution]
      have hk : k < ss.length := by simp at hi; omega
      have hih := ih k hk
      omega

theorem solutionCost_set (inst : CvrpInstance) (sol : Solution) (i : Nat) (r' : Route)
    (hi : i < sol.length) :
    solutionCost inst (sol.set i r') + routeCost inst (sol[i]'hi) =
      solutionCost inst sol + routeCost inst r' := by
  induction sol generalizing i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, solutionCost]
      omega
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, solutionCost]
      have hk : k < ss.length := by simp at hi; omega
      have hih := ih k hk
      omega

theorem forall_mem_set {P : Route → Prop} (sol : Solution) (i : Nat) (r' : Route)
    (hall : ∀ r, r ∈ sol → P r) (hr' : P r') :
    ∀ r, r ∈ sol.set i r' → P r := by
  induction sol generalizing i with
  | nil =>
    intro r hr
    simp at hr
  | cons s ss ih =>
    cases i with
    | zero =>
      intro r hr
      simp only [List.set_cons_zero, List.mem_cons] at hr
      cases hr with
      | inl heq => exact heq ▸ hr'
      | inr hmem => exact hall r (List.mem_cons_of_mem s hmem)
    | succ k =>
      intro r hr
      simp only [List.set_cons_succ, List.mem_cons] at hr
      cases hr with
      | inl heq => exact heq ▸ hall s List.mem_cons_self
      | inr hmem =>
        exact ih k (fun x hx => hall x (List.mem_cons_of_mem s hx)) r hmem

theorem countInSolution_set_two (c : Nat) (sol : Solution) (ra rb : Nat) (a' b' : Route)
    (hra : ra < sol.length) (hrb : rb < sol.length) (hne : ra ≠ rb) :
    countInSolution c ((sol.set ra a').set rb b') +
        countInRoute c (sol[ra]'hra) + countInRoute c (sol[rb]'hrb) =
      countInSolution c sol + countInRoute c a' + countInRoute c b' := by
  have hrb' : rb < (sol.set ra a').length := by simp [hrb]
  have h1 := countInSolution_set c sol ra a' hra
  have h2 := countInSolution_set c (sol.set ra a') rb b' hrb'
  have hget : (sol.set ra a')[rb]'hrb' = sol[rb]'hrb := List.getElem_set_ne hne hrb'
  rw [hget] at h2
  omega

theorem solutionCost_set_two (inst : CvrpInstance) (sol : Solution) (ra rb : Nat) (a' b' : Route)
    (hra : ra < sol.length) (hrb : rb < sol.length) (hne : ra ≠ rb) :
    solutionCost inst ((sol.set ra a').set rb b') +
        routeCost inst (sol[ra]'hra) + routeCost inst (sol[rb]'hrb) =
      solutionCost inst sol + routeCost inst a' + routeCost inst b' := by
  have hrb' : rb < (sol.set ra a').length := by simp [hrb]
  have h1 := solutionCost_set inst sol ra a' hra
  have h2 := solutionCost_set inst (sol.set ra a') rb b' hrb'
  have hget : (sol.set ra a')[rb]'hrb' = sol[rb]'hrb := List.getElem_set_ne hne hrb'
  rw [hget] at h2
  omega

theorem forall_mem_set_two {P : Route → Prop} (sol : Solution) (ra rb : Nat) (a' b' : Route)
    (hall : ∀ r, r ∈ sol → P r) (ha' : P a') (hb' : P b') :
    ∀ r, r ∈ (sol.set ra a').set rb b' → P r := by
  exact forall_mem_set (sol.set ra a') rb b' (forall_mem_set sol ra a' hall ha') hb'

/-! ### Symmetric Cost Reversal Identity -/

theorem routeCostEnd_append_singleton (inst : CvrpInstance) (prev dest x : Nat) (xs : Route) :
    routeCostEnd inst prev dest (xs ++ [x]) =
      routeCostEnd inst prev x xs + inst.cost x dest := by
  induction xs generalizing prev with
  | nil => simp [routeCostEnd]
  | cons y ys ih =>
    simp only [List.cons_append, routeCostEnd, ih]
    omega

theorem routeCostEnd_reverse_sym (inst : CvrpInstance) (hsym : inst.SymmetricCost)
    (prev dest : Nat) (r : Route) :
    routeCostEnd inst prev dest r.reverse = routeCostEnd inst dest prev r := by
  induction r generalizing prev dest with
  | nil =>
    simp only [List.reverse_nil, routeCostEnd]
    exact hsym prev dest
  | cons c cs ih =>
    simp only [List.reverse_cons, routeCostEnd_append_singleton, routeCostEnd]
    rw [ih prev c, hsym c dest]
    omega

theorem routeCost_reverse_symmetric (inst : CvrpInstance) (hsym : inst.SymmetricCost) (r : Route) :
    routeCost inst r.reverse = routeCost inst r := by
  cases r with
  | nil => rfl
  | cons c cs =>
    have h1 := routeCostEnd_reverse_sym inst hsym 0 0 (c :: cs)
    simp only [List.reverse_cons] at h1 ⊢
    cases hrev : cs.reverse with
    | nil =>
      have hcs : cs = [] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst hcs
      rfl
    | cons y ys =>
      simp only [List.cons_append, routeCost, routeCostFrom] at ⊢
      rw [hrev] at h1
      simpa [List.cons_append, routeCostEnd] using h1

/-! ## Part 4: Route-Level Primitives (2-Opt Reversal, Inter-2-Opt* Split, Relocate Remove/Insert) -/

/-- Reverses the inclusive subsegment `[lo .. hi]` of route `r`, matching `reverse_sub`
    in `zed/lib/vrooom/cvrp_local_search.zed`. -/
def reverseSub (r : Route) (lo hi : Nat) : Route :=
  r.take lo ++ ((r.drop lo).take (hi + 1 - lo)).reverse ++ r.drop (hi + 1)

/-- Splits `r` into prefix `[0 .. lo)`, middle `[lo .. hi]`, and suffix `[hi + 1 .. len)`. -/
theorem route_split_three (r : Route) (lo hi : Nat) (hlo : lo ≤ hi + 1) :
    r.take lo ++ (r.drop lo).take (hi + 1 - lo) ++ r.drop (hi + 1) = r := by
  have h1 : (r.drop lo).take (hi + 1 - lo) ++ (r.drop lo).drop (hi + 1 - lo) = r.drop lo :=
    List.take_append_drop (hi + 1 - lo) (r.drop lo)
  have h2 : (r.drop lo).drop (hi + 1 - lo) = r.drop (hi + 1) := by
    rw [List.drop_drop]
    have hsum : lo + (hi + 1 - lo) = hi + 1 := by omega
    rw [hsum]
  rw [h2] at h1
  rw [List.append_assoc, h1, List.take_append_drop]

theorem reverseSub_preserves_count (c : Nat) (r : Route) (lo hi : Nat) (hlo : lo ≤ hi + 1) :
    countInRoute c (reverseSub r lo hi) = countInRoute c r := by
  unfold reverseSub
  rw [countInRoute_append, countInRoute_append, countInRoute_reverse]
  have hsplit := route_split_three r lo hi hlo
  have hcount := congrArg (countInRoute c) hsplit
  rw [countInRoute_append, countInRoute_append] at hcount
  exact hcount

theorem reverseSub_preserves_routeLoad (inst : CvrpInstance) (r : Route) (lo hi : Nat)
    (hlo : lo ≤ hi + 1) :
    routeLoad inst (reverseSub r lo hi) = routeLoad inst r := by
  unfold reverseSub
  rw [routeLoad_append, routeLoad_append, routeLoad_reverse]
  have hsplit := route_split_three r lo hi hlo
  have hload := congrArg (routeLoad inst) hsplit
  rw [routeLoad_append, routeLoad_append] at hload
  exact hload

theorem reverseSub_preserves_capFeasible (inst : CvrpInstance) (r : Route) (lo hi : Nat)
    (hlo : lo ≤ hi + 1) (hcap : RouteCapFeasible inst r) :
    RouteCapFeasible inst (reverseSub r lo hi) := by
  unfold RouteCapFeasible at *
  rw [reverseSub_preserves_routeLoad inst r lo hi hlo]
  exact hcap

/-- Removes customer at index `ia` from route `r`, matching `concat_ints(slice(0,ia), slice(ia+1,len))`
    in `ls_relocate` (`zed/lib/vrooom/cvrp_local_search.zed`). -/
def removeAt (r : Route) (ia : Nat) : Route :=
  r.take ia ++ r.drop (ia + 1)

/-- Inserts customer `cid` at position `pos` in route `r`, matching `ls_rel_rb`. -/
def insertAt (r : Route) (pos cid : Nat) : Route :=
  r.take pos ++ [cid] ++ r.drop pos

theorem route_split_at (r : Route) (ia : Nat) (hia : ia < r.length) :
    r.take ia ++ [r[ia]'hia] ++ r.drop (ia + 1) = r := by
  have hdrop : r.drop ia = r[ia]'hia :: r.drop (ia + 1) := List.drop_eq_getElem_cons hia
  have h := List.take_append_drop ia r
  rw [hdrop] at h
  simp only [List.append_assoc, List.singleton_append]
  exact h

theorem removeAt_count (c : Nat) (r : Route) (ia : Nat) (hia : ia < r.length) :
    countInRoute c (removeAt r ia) + (if r[ia]'hia = c then 1 else 0) = countInRoute c r := by
  have hsplit := congrArg (countInRoute c) (route_split_at r ia hia)
  unfold removeAt
  rw [countInRoute_append]
  rw [countInRoute_append, countInRoute_append] at hsplit
  simp only [countInRoute] at hsplit
  omega

theorem removeAt_routeLoad (inst : CvrpInstance) (r : Route) (ia : Nat) (hia : ia < r.length) :
    routeLoad inst (removeAt r ia) + inst.demand (r[ia]'hia) = routeLoad inst r := by
  have hsplit := congrArg (routeLoad inst) (route_split_at r ia hia)
  unfold removeAt
  rw [routeLoad_append]
  rw [routeLoad_append, routeLoad_append] at hsplit
  simp only [routeLoad] at hsplit
  omega

theorem removeAt_preserves_capFeasible (inst : CvrpInstance) (r : Route) (ia : Nat)
    (hia : ia < r.length) (hcap : RouteCapFeasible inst r) :
    RouteCapFeasible inst (removeAt r ia) := by
  unfold RouteCapFeasible at *
  have h := removeAt_routeLoad inst r ia hia
  omega

theorem insertAt_count (c : Nat) (r : Route) (pos cid : Nat) :
    countInRoute c (insertAt r pos cid) =
      countInRoute c r + (if cid = c then 1 else 0) := by
  unfold insertAt
  rw [countInRoute_append, countInRoute_append]
  have htd := congrArg (countInRoute c) (List.take_append_drop pos r)
  rw [countInRoute_append] at htd
  simp only [countInRoute]
  omega

theorem insertAt_routeLoad (inst : CvrpInstance) (r : Route) (pos cid : Nat) :
    routeLoad inst (insertAt r pos cid) = routeLoad inst r + inst.demand cid := by
  unfold insertAt
  rw [routeLoad_append, routeLoad_append]
  have htd := congrArg (routeLoad inst) (List.take_append_drop pos r)
  rw [routeLoad_append] at htd
  simp only [routeLoad]
  omega

theorem interTwoOpt_preserves_count_pair (c : Nat) (ra rb : Route) (ia ib : Nat) :
    countInRoute c (ra.take ia ++ rb.drop ib) + countInRoute c (rb.take ib ++ ra.drop ia) =
      countInRoute c ra + countInRoute c rb := by
  rw [countInRoute_append, countInRoute_append]
  have ha := congrArg (countInRoute c) (List.take_append_drop ia ra)
  have hb := congrArg (countInRoute c) (List.take_append_drop ib rb)
  rw [countInRoute_append] at ha hb
  omega

theorem interTwoOpt_preserves_load_sum (inst : CvrpInstance) (ra rb : Route) (ia ib : Nat) :
    routeLoad inst (ra.take ia ++ rb.drop ib) + routeLoad inst (rb.take ib ++ ra.drop ia) =
      routeLoad inst ra + routeLoad inst rb := by
  rw [routeLoad_append, routeLoad_append]
  have ha := congrArg (routeLoad inst) (List.take_append_drop ia ra)
  have hb := congrArg (routeLoad inst) (List.take_append_drop ib rb)
  rw [routeLoad_append] at ha hb
  omega

theorem intraRelocate_preserves_count (c : Nat) (r : Route) (ia pos : Nat) (hia : ia < r.length) :
    countInRoute c (insertAt (removeAt r ia) pos (r[ia]'hia)) = countInRoute c r := by
  rw [insertAt_count]
  exact removeAt_count c r ia hia

theorem intraRelocate_preserves_routeLoad (inst : CvrpInstance) (r : Route) (ia pos : Nat)
    (hia : ia < r.length) :
    routeLoad inst (insertAt (removeAt r ia) pos (r[ia]'hia)) = routeLoad inst r := by
  rw [insertAt_routeLoad]
  exact removeAt_routeLoad inst r ia hia

theorem interRelocate_preserves_count_pair (c : Nat) (ra rb : Route) (ia pos : Nat)
    (hia : ia < ra.length) :
    countInRoute c (removeAt ra ia) + countInRoute c (insertAt rb pos (ra[ia]'hia)) =
      countInRoute c ra + countInRoute c rb := by
  rw [insertAt_count]
  have hrem := removeAt_count c ra ia hia
  omega

theorem interRelocate_preserves_load_sum (inst : CvrpInstance) (ra rb : Route) (ia pos : Nat)
    (hia : ia < ra.length) :
    routeLoad inst (removeAt ra ia) + routeLoad inst (insertAt rb pos (ra[ia]'hia)) =
      routeLoad inst ra + routeLoad inst rb := by
  rw [insertAt_routeLoad]
  have hrem := removeAt_routeLoad inst ra ia hia
  omega

/-! ## Part 5: Individual Local-Search Move Soundness Theorems -/

/-- Intra-route 2-opt (`ls_intra_2opt`): preserves visit completeness, preserves route capacity
    automatically, and achieves strict cost descent whenever the candidate route has lower cost. -/
theorem intraTwoOpt_sound (inst : CvrpInstance) (sol : Solution)
    (ri lo hi : Nat) (hri : ri < sol.length) (hlo : lo < hi) (_hhi : hi < (sol[ri]'hri).length)
    (hfeas : SolutionFeasible inst sol)
    (hdesc : routeCost inst (reverseSub (sol[ri]'hri) lo hi) < routeCost inst (sol[ri]'hri)) :
    SolutionFeasible inst (sol.set ri (reverseSub (sol[ri]'hri) lo hi)) ∧
    solutionCost inst (sol.set ri (reverseSub (sol[ri]'hri) lo hi)) < solutionCost inst sol := by
  have hlo' : lo ≤ hi + 1 := by omega
  have hvc : VisitComplete inst (sol.set ri (reverseSub (sol[ri]'hri) lo hi)) := by
    constructor
    · intro c hc
      have hset := countInSolution_set c sol ri (reverseSub (sol[ri]'hri) lo hi) hri
      have hrev := reverseSub_preserves_count c (sol[ri]'hri) lo hi hlo'
      have horig := hfeas.1.1 c hc
      omega
    · intro c hc
      have hset := countInSolution_set c sol ri (reverseSub (sol[ri]'hri) lo hi) hri
      have hrev := reverseSub_preserves_count c (sol[ri]'hri) lo hi hlo'
      have horig := hfeas.1.2 c hc
      omega
  have hcap : ∀ r, r ∈ sol.set ri (reverseSub (sol[ri]'hri) lo hi) → RouteCapFeasible inst r := by
    apply forall_mem_set sol ri (reverseSub (sol[ri]'hri) lo hi) hfeas.2
    exact reverseSub_preserves_capFeasible inst (sol[ri]'hri) lo hi hlo'
      (hfeas.2 (sol[ri]'hri) (List.getElem_mem hri))
  have hcost : solutionCost inst (sol.set ri (reverseSub (sol[ri]'hri) lo hi)) <
      solutionCost inst sol := by
    have hset := solutionCost_set inst sol ri (reverseSub (sol[ri]'hri) lo hi) hri
    omega
  exact ⟨⟨hvc, hcap⟩, hcost⟩

/-- Inter-route 2-opt* (`ls_inter_2opt`): given capacity-checked recombined routes `ca`, `cb`
    and strict pair-cost improvement, preserves visit completeness, route capacity, and strict
    total cost descent through `compactRoutes`. -/
theorem interTwoOpt_sound (inst : CvrpInstance) (sol : Solution)
    (ra rb ia ib : Nat) (hra : ra < sol.length) (hrb : rb < sol.length) (hne : ra ≠ rb)
    (hfeas : SolutionFeasible inst sol)
    (hcapA : RouteCapFeasible inst ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib))
    (hcapB : RouteCapFeasible inst ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia))
    (hdesc :
      routeCost inst ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib) +
        routeCost inst ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia) <
      routeCost inst (sol[ra]'hra) + routeCost inst (sol[rb]'hrb)) :
    SolutionFeasible inst
      (compactRoutes ((sol.set ra ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib)).set rb
        ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia))) ∧
    solutionCost inst
      (compactRoutes ((sol.set ra ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib)).set rb
        ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia))) <
      solutionCost inst sol := by
  have hvcRaw :
      VisitComplete inst
        ((sol.set ra ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib)).set rb
          ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia)) := by
    constructor
    · intro c hc
      have hset := countInSolution_set_two c sol ra rb
        ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib)
        ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia) hra hrb hne
      have hpair := interTwoOpt_preserves_count_pair c (sol[ra]'hra) (sol[rb]'hrb) ia ib
      have horig := hfeas.1.1 c hc
      omega
    · intro c hc
      have hset := countInSolution_set_two c sol ra rb
        ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib)
        ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia) hra hrb hne
      have hpair := interTwoOpt_preserves_count_pair c (sol[ra]'hra) (sol[rb]'hrb) ia ib
      have horig := hfeas.1.2 c hc
      omega
  have hcapRaw :
      ∀ r, r ∈ ((sol.set ra ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib)).set rb
        ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia)) → RouteCapFeasible inst r :=
    forall_mem_set_two sol ra rb
      ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib)
      ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia) hfeas.2 hcapA hcapB
  have hfeasComp :=
    compactRoutes_preserves_feasible inst _ ⟨hvcRaw, hcapRaw⟩
  have hcost :
      solutionCost inst
        (compactRoutes ((sol.set ra ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib)).set rb
          ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia))) <
        solutionCost inst sol := by
    rw [solutionCost_compactRoutes]
    have hset := solutionCost_set_two inst sol ra rb
      ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib)
      ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia) hra hrb hne
    omega
  exact ⟨hfeasComp, hcost⟩

/-- Intra-route relocate (`ls_relocate` when `ra = rb`): preserves visit completeness,
    preserves route capacity automatically, and achieves strict cost descent. -/
theorem intraRelocate_sound (inst : CvrpInstance) (sol : Solution)
    (ri ia pos : Nat) (hri : ri < sol.length) (hia : ia < (sol[ri]'hri).length)
    (hfeas : SolutionFeasible inst sol)
    (hdesc :
      routeCost inst (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia)) <
      routeCost inst (sol[ri]'hri)) :
    SolutionFeasible inst (sol.set ri (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia))) ∧
    solutionCost inst (sol.set ri (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia))) <
      solutionCost inst sol := by
  have hvc : VisitComplete inst
      (sol.set ri (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia))) := by
    constructor
    · intro c hc
      have hset := countInSolution_set c sol ri
        (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia)) hri
      have hrel := intraRelocate_preserves_count c (sol[ri]'hri) ia pos hia
      have horig := hfeas.1.1 c hc
      omega
    · intro c hc
      have hset := countInSolution_set c sol ri
        (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia)) hri
      have hrel := intraRelocate_preserves_count c (sol[ri]'hri) ia pos hia
      have horig := hfeas.1.2 c hc
      omega
  have hcap : ∀ r, r ∈ sol.set ri (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia)) →
      RouteCapFeasible inst r := by
    apply forall_mem_set sol ri
      (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia)) hfeas.2
    unfold RouteCapFeasible
    rw [intraRelocate_preserves_routeLoad inst (sol[ri]'hri) ia pos hia]
    exact hfeas.2 (sol[ri]'hri) (List.getElem_mem hri)
  have hcost :
      solutionCost inst (sol.set ri (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia))) <
        solutionCost inst sol := by
    have hset := solutionCost_set inst sol ri
      (insertAt (removeAt (sol[ri]'hri) ia) pos ((sol[ri]'hri)[ia]'hia)) hri
    omega
  exact ⟨⟨hvc, hcap⟩, hcost⟩

/-- Inter-route relocate (`ls_relocate` when `ra ≠ rb`): source-route capacity is preserved
    automatically by customer removal; given destination capacity check and strict pair-cost
    improvement, preserves visit completeness, route capacity, and strict total cost descent
    through `compactRoutes`. -/
theorem interRelocate_sound (inst : CvrpInstance) (sol : Solution)
    (ra rb ia pos : Nat) (hra : ra < sol.length) (hrb : rb < sol.length) (hne : ra ≠ rb)
    (hia : ia < (sol[ra]'hra).length)
    (hfeas : SolutionFeasible inst sol)
    (hcapDst : RouteCapFeasible inst (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia)))
    (hdesc :
      routeCost inst (removeAt (sol[ra]'hra) ia) +
        routeCost inst (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia)) <
      routeCost inst (sol[ra]'hra) + routeCost inst (sol[rb]'hrb)) :
    SolutionFeasible inst
      (compactRoutes ((sol.set ra (removeAt (sol[ra]'hra) ia)).set rb
        (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia)))) ∧
    solutionCost inst
      (compactRoutes ((sol.set ra (removeAt (sol[ra]'hra) ia)).set rb
        (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia)))) <
      solutionCost inst sol := by
  have hvcRaw :
      VisitComplete inst
        ((sol.set ra (removeAt (sol[ra]'hra) ia)).set rb
          (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia))) := by
    constructor
    · intro c hc
      have hset := countInSolution_set_two c sol ra rb
        (removeAt (sol[ra]'hra) ia)
        (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia)) hra hrb hne
      have hpair := interRelocate_preserves_count_pair c (sol[ra]'hra) (sol[rb]'hrb) ia pos hia
      have horig := hfeas.1.1 c hc
      omega
    · intro c hc
      have hset := countInSolution_set_two c sol ra rb
        (removeAt (sol[ra]'hra) ia)
        (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia)) hra hrb hne
      have hpair := interRelocate_preserves_count_pair c (sol[ra]'hra) (sol[rb]'hrb) ia pos hia
      have horig := hfeas.1.2 c hc
      omega
  have hcapSrc : RouteCapFeasible inst (removeAt (sol[ra]'hra) ia) :=
    removeAt_preserves_capFeasible inst (sol[ra]'hra) ia hia
      (hfeas.2 (sol[ra]'hra) (List.getElem_mem hra))
  have hcapRaw :
      ∀ r, r ∈ ((sol.set ra (removeAt (sol[ra]'hra) ia)).set rb
        (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia))) → RouteCapFeasible inst r :=
    forall_mem_set_two sol ra rb
      (removeAt (sol[ra]'hra) ia)
      (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia)) hfeas.2 hcapSrc hcapDst
  have hfeasComp :=
    compactRoutes_preserves_feasible inst _ ⟨hvcRaw, hcapRaw⟩
  have hcost :
      solutionCost inst
        (compactRoutes ((sol.set ra (removeAt (sol[ra]'hra) ia)).set rb
          (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia)))) <
        solutionCost inst sol := by
    rw [solutionCost_compactRoutes]
    have hset := solutionCost_set_two inst sol ra rb
      (removeAt (sol[ra]'hra) ia)
      (insertAt (sol[rb]'hrb) pos ((sol[ra]'hra)[ia]'hia)) hra hrb hne
    omega
  exact ⟨hfeasComp, hcost⟩

/-! ## Part 6: Unified Fail-Closed Local-Search Move IR & Multi-Step Trajectory Soundness -/

/-- Formal IR of the 4 CVRP 2-opt and relocate local-search moves in `cvrp_local_search.zed`. -/
inductive LocalSearchMove where
  | intraTwoOpt   (ri lo hi : Nat)
  | interTwoOpt   (ra rb ia ib : Nat)
  | intraRelocate (ri ia pos : Nat)
  | interRelocate (ra rb ia pos : Nat)
  deriving DecidableEq, Repr

/-- Fail-closed move executor mirroring the feasibility & strict-descent guards of
    `ls_intra_2opt`, `ls_inter_2opt`, and `ls_relocate` in `zed/lib/vrooom/cvrp_local_search.zed`.
    Returns `some sol'` iff all index bounds, capacity guards, and strict cost-descent guards hold. -/
def applyMove (inst : CvrpInstance) (sol : Solution) : LocalSearchMove → Option Solution
  | .intraTwoOpt ri lo hi =>
      if hri : ri < sol.length then
        let r := sol[ri]'hri
        if lo < hi && hi < r.length then
          let cand := reverseSub r lo hi
          if routeCost inst cand < routeCost inst r then
            some (sol.set ri cand)
          else none
        else none
      else none
  | .interTwoOpt ra rb ia ib =>
      if hra : ra < sol.length then
        if hrb : rb < sol.length then
          if ra ≠ rb then
            let rA := sol[ra]'hra
            let rB := sol[rb]'hrb
            if ia ≤ rA.length && ib ≤ rB.length then
              let ca := rA.take ia ++ rB.drop ib
              let cb := rB.take ib ++ rA.drop ia
              if routeLoad inst ca ≤ inst.capacity && routeLoad inst cb ≤ inst.capacity then
                if routeCost inst ca + routeCost inst cb < routeCost inst rA + routeCost inst rB then
                  some (compactRoutes ((sol.set ra ca).set rb cb))
                else none
              else none
            else none
          else none
        else none
      else none
  | .intraRelocate ri ia pos =>
      if hri : ri < sol.length then
        let r := sol[ri]'hri
        if hia : ia < r.length then
          let rem := removeAt r ia
          if pos ≤ rem.length then
            let cand := insertAt rem pos (r[ia]'hia)
            if routeCost inst cand < routeCost inst r then
              some (sol.set ri cand)
            else none
          else none
        else none
      else none
  | .interRelocate ra rb ia pos =>
      if hra : ra < sol.length then
        if hrb : rb < sol.length then
          if ra ≠ rb then
            let rA := sol[ra]'hra
            let rB := sol[rb]'hrb
            if hia : ia < rA.length then
              if pos ≤ rB.length then
                let rem := removeAt rA ia
                let cand := insertAt rB pos (rA[ia]'hia)
                if routeLoad inst cand ≤ inst.capacity then
                  if routeCost inst rem + routeCost inst cand < routeCost inst rA + routeCost inst rB then
                    some (compactRoutes ((sol.set ra rem).set rb cand))
                  else none
                else none
              else none
            else none
          else none
        else none
      else none

/-- Unified single-step soundness theorem for `applyMove`: any accepted move preserves
    visit completeness, route capacity feasibility, and achieves strict total cost descent. -/
theorem applyMove_sound (inst : CvrpInstance) (sol sol' : Solution) (m : LocalSearchMove)
    (hfeas : SolutionFeasible inst sol)
    (happ : applyMove inst sol m = some sol') :
    SolutionFeasible inst sol' ∧ solutionCost inst sol' < solutionCost inst sol := by
  cases m with
  | intraTwoOpt ri lo hi =>
    simp only [applyMove] at happ
    split at happ
    · rename_i hri
      split at happ
      · rename_i hbounds
        have hlo : lo < hi := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
          exact hbounds.1
        have hhi : hi < (sol[ri]'hri).length := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
          exact hbounds.2
        split at happ
        · rename_i hdesc
          injection happ with heq
          subst heq
          exact intraTwoOpt_sound inst sol ri lo hi hri hlo hhi hfeas hdesc
        · contradiction
      · contradiction
    · contradiction
  | interTwoOpt ra rb ia ib =>
    simp only [applyMove] at happ
    split at happ
    · rename_i hra
      split at happ
      · rename_i hrb
        split at happ
        · rename_i hne
          split at happ
          · split at happ
            · rename_i hcaps
              have hcapA : RouteCapFeasible inst ((sol[ra]'hra).take ia ++ (sol[rb]'hrb).drop ib) := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcaps
                exact hcaps.1
              have hcapB : RouteCapFeasible inst ((sol[rb]'hrb).take ib ++ (sol[ra]'hra).drop ia) := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcaps
                exact hcaps.2
              split at happ
              · rename_i hdesc
                injection happ with heq
                subst heq
                exact interTwoOpt_sound inst sol ra rb ia ib hra hrb hne hfeas hcapA hcapB hdesc
              · contradiction
            · contradiction
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | intraRelocate ri ia pos =>
    simp only [applyMove] at happ
    split at happ
    · rename_i hri
      split at happ
      · rename_i hia
        split at happ
        · split at happ
          · rename_i hdesc
            injection happ with heq
            subst heq
            exact intraRelocate_sound inst sol ri ia pos hri hia hfeas hdesc
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  | interRelocate ra rb ia pos =>
    simp only [applyMove] at happ
    split at happ
    · rename_i hra
      split at happ
      · rename_i hrb
        split at happ
        · rename_i hne
          split at happ
          · rename_i hia
            split at happ
            · split at happ
              · rename_i hcapDst
                split at happ
                · rename_i hdesc
                  injection happ with heq
                  subst heq
                  exact interRelocate_sound inst sol ra rb ia pos hra hrb hne hia hfeas hcapDst hdesc
                · contradiction
              · contradiction
            · contradiction
          · contradiction
        · contradiction
      · contradiction
    · contradiction

/-- Multi-step local search execution: applies each move if accepted, otherwise retains state. -/
def runMoves (inst : CvrpInstance) (sol : Solution) : List LocalSearchMove → Solution
  | [] => sol
  | m :: ms =>
      match applyMove inst sol m with
      | some sol' => runMoves inst sol' ms
      | none      => runMoves inst sol ms

/-- Multi-step soundness: any sequence of local-search move proposals preserves solution
    feasibility and monotonically non-increases total solution cost. -/
theorem runMoves_sound (inst : CvrpInstance) (sol : Solution) (moves : List LocalSearchMove)
    (hfeas : SolutionFeasible inst sol) :
    SolutionFeasible inst (runMoves inst sol moves) ∧
    solutionCost inst (runMoves inst sol moves) ≤ solutionCost inst sol := by
  induction moves generalizing sol with
  | nil => exact ⟨hfeas, Nat.le_refl _⟩
  | cons m ms ih =>
    simp only [runMoves]
    cases h : applyMove inst sol m with
    | none => exact ih sol hfeas
    | some sol' =>
      dsimp only
      obtain ⟨hfeas', hlt⟩ := applyMove_sound inst sol sol' m hfeas h
      obtain ⟨hfeasF, hleF⟩ := ih sol' hfeas'
      exact ⟨hfeasF, by omega⟩

/-- Inductive witness that every move in `moves` is accepted, stepping from `sol` to `solFinal`. -/
inductive AcceptedTrace (inst : CvrpInstance) :
    Solution → List LocalSearchMove → Solution → Prop where
  | nil (sol : Solution) : AcceptedTrace inst sol [] sol
  | cons {sol sol' solFinal : Solution} {m : LocalSearchMove} {ms : List LocalSearchMove}
      (hstep : applyMove inst sol m = some sol')
      (hrest : AcceptedTrace inst sol' ms solFinal) :
      AcceptedTrace inst sol (m :: ms) solFinal

/-- Finite termination & cumulative strict descent theorem: every accepted local-search trace
    reduces total cost by at least `moves.length`, bounding the maximum number of improving
    iterations by `solutionCost inst sol`. -/
theorem acceptedTrace_sound_and_termination_bound (inst : CvrpInstance)
    (sol solFinal : Solution) (moves : List LocalSearchMove)
    (hfeas : SolutionFeasible inst sol)
    (htrace : AcceptedTrace inst sol moves solFinal) :
    SolutionFeasible inst solFinal ∧
    solutionCost inst solFinal + moves.length ≤ solutionCost inst sol ∧
    moves.length ≤ solutionCost inst sol := by
  induction htrace with
  | nil s =>
    exact ⟨hfeas, by simp, Nat.zero_le _⟩
  | @cons s s' sF m ms hstep _hrest ih =>
    obtain ⟨hfeas', hlt⟩ := applyMove_sound inst s s' m hfeas hstep
    obtain ⟨hfeasF, hsum, _⟩ := ih hfeas'
    refine ⟨hfeasF, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

theorem acceptedTrace_nonempty_strict_descent (inst : CvrpInstance)
    (sol solFinal : Solution) (moves : List LocalSearchMove)
    (hfeas : SolutionFeasible inst sol)
    (htrace : AcceptedTrace inst sol moves solFinal)
    (hne : moves ≠ []) :
    solutionCost inst solFinal < solutionCost inst sol := by
  obtain ⟨_, hsum, _⟩ := acceptedTrace_sound_and_termination_bound inst sol solFinal moves hfeas htrace
  have hpos : 0 < moves.length := by
    cases moves with
    | nil => contradiction
    | cons _ _ => simp
  omega

/-! ## Part 7: Clarke-Wright Singleton Initialization Bridge -/

/-- Builds singleton routes `[1], [2], ..., [k]`, matching `init_r` in `cvrp_clarke_wright`. -/
def singletonRoutes : Nat → Solution
  | 0 => []
  | k + 1 => singletonRoutes k ++ [[k + 1]]

/-- Initial singleton CVRP solution for an `n`-node instance (`1 .. n - 1`). -/
def singletonInit (n : Nat) : Solution :=
  singletonRoutes (n - 1)

theorem countInSolution_append (c : Nat) (s1 s2 : Solution) :
    countInSolution c (s1 ++ s2) = countInSolution c s1 + countInSolution c s2 := by
  induction s1 with
  | nil => simp [countInSolution]
  | cons r rs ih =>
    simp only [List.cons_append, countInSolution, ih]
    omega

theorem countInSolution_singletonRoutes (c k : Nat) :
    countInSolution c (singletonRoutes k) = if 1 ≤ c ∧ c ≤ k then 1 else 0 := by
  induction k with
  | zero =>
    simp only [singletonRoutes, countInSolution]
    split
    · omega
    · rfl
  | succ m ih =>
    simp only [singletonRoutes, countInSolution_append, ih, countInSolution, countInRoute]
    by_cases h1 : m + 1 = c
    · subst h1
      simp
    · by_cases h2 : 1 ≤ c ∧ c ≤ m
      · have h3 : 1 ≤ c ∧ c ≤ m + 1 := ⟨h2.1, by omega⟩
        simp [h1, h2, h3]
      · have h3 : ¬ (1 ≤ c ∧ c ≤ m + 1) := by omega
        simp [h1, h2, h3]

theorem mem_singletonRoutes {r : Route} {k : Nat} (hr : r ∈ singletonRoutes k) :
    ∃ c, 1 ≤ c ∧ c ≤ k ∧ r = [c] := by
  induction k with
  | zero => simp [singletonRoutes] at hr
  | succ m ih =>
    simp only [singletonRoutes, List.mem_append, List.mem_singleton] at hr
    cases hr with
    | inl hprev =>
      obtain ⟨c, h1, h2, heq⟩ := ih hprev
      exact ⟨c, h1, by omega, heq⟩
    | inr heq =>
      exact ⟨m + 1, by omega, Nat.le_refl _, heq⟩

/-- Every valid CVRP instance starts with a provably feasible singleton initialization. -/
theorem singletonInit_feasible (inst : CvrpInstance) (hvalid : inst.Valid) :
    SolutionFeasible inst (singletonInit inst.numNodes) := by
  obtain ⟨hn, _hcap, _hdep, hdem⟩ := hvalid
  constructor
  · constructor
    · intro c hc
      unfold singletonInit
      rw [countInSolution_singletonRoutes]
      have hcond : 1 ≤ c ∧ c ≤ inst.numNodes - 1 := by
        unfold ValidCustomer at hc
        omega
      simp [hcond]
    · intro c hc
      unfold singletonInit
      rw [countInSolution_singletonRoutes]
      have hcond : ¬ (1 ≤ c ∧ c ≤ inst.numNodes - 1) := by
        unfold ValidCustomer at hc
        omega
      simp [hcond]
  · intro r hr
    obtain ⟨c, h1, h2, heq⟩ := mem_singletonRoutes hr
    subst heq
    unfold RouteCapFeasible
    simp only [routeLoad]
    have hlt : c < inst.numNodes := by omega
    have hd := hdem c h1 hlt
    omega

/-! ## Part 8: Concrete Negative-Control Counterexamples & Refutation Theorems -/

/-- Concrete 3-customer CVRP instance (`Q = 10`, demands `[0, 6, 5, 4]`) where moving customer `1`
    into route `[2, 3]` lowers travel cost (`12 < 14`) but overflows capacity (`15 > 10`). -/
def negInstCapRelocate : CvrpInstance where
  numNodes := 4
  capacity := 10
  demand   := fun
    | 1 => 6
    | 2 => 5
    | 3 => 4
    | _ => 0
  cost     := fun u v =>
    match u, v with
    | 0, 1 => 4 | 1, 0 => 4
    | 0, 2 => 2 | 2, 0 => 2
    | 0, 3 => 2 | 3, 0 => 2
    | 1, 2 => 1 | 2, 1 => 1
    | 2, 3 => 2 | 3, 2 => 2
    | _, _ => 10

/-- Negative Control 1: An unguarded inter-route relocate that lowers cost overflows vehicle
    capacity (`15 > 10`), violating `SolutionFeasible`, and `applyMove` rejects it (`= none`). -/
theorem neg_ctrl_unguarded_inter_relocate_violates_capacity :
    let sol : Solution := [[1], [2, 3]]
    let unguardedSol : Solution := compactRoutes ((sol.set 0 []).set 1 [1, 2, 3])
    SolutionFeasible negInstCapRelocate sol ∧
    solutionCost negInstCapRelocate unguardedSol < solutionCost negInstCapRelocate sol ∧
    ¬ SolutionFeasible negInstCapRelocate unguardedSol ∧
    applyMove negInstCapRelocate sol (.interRelocate 0 1 0 0) = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · constructor
      · intro c hc
        simp only [ValidCustomer, negInstCapRelocate] at hc
        have : c = 1 ∨ c = 2 ∨ c = 3 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      · intro c hc
        simp only [ValidCustomer, negInstCapRelocate] at hc
        simp only [countInSolution, countInRoute]
        have h1 : 1 ≠ c := by omega
        have h2 : 2 ≠ c := by omega
        have h3 : 3 ≠ c := by omega
        simp [h1, h2, h3]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (unfold RouteCapFeasible; decide)
  · decide
  · intro hfeas
    have hmem : [1, 2, 3] ∈ compactRoutes (([[1], [2, 3]].set 0 []).set 1 [1, 2, 3]) := by decide
    have hcap := hfeas.2 [1, 2, 3] hmem
    unfold RouteCapFeasible at hcap
    have hload : routeLoad negInstCapRelocate [1, 2, 3] = 15 := by decide
    have hq : negInstCapRelocate.capacity = 10 := rfl
    omega
  · decide

/-- Concrete 4-customer CVRP instance (`Q = 10`, demands `[0, 6, 4, 6, 4]`) where an unguarded
    inter-route 2-opt* tail swap produces route `[1, 3, 4]` with load `16 > 10`. -/
def negInstCapTwoOpt : CvrpInstance where
  numNodes := 5
  capacity := 10
  demand   := fun
    | 1 => 6
    | 2 => 4
    | 3 => 6
    | 4 => 4
    | _ => 0
  cost     := fun u v =>
    match u, v with
    | 0, 1 => 2 | 1, 0 => 2
    | 0, 2 => 1 | 2, 0 => 1
    | 0, 3 => 5 | 3, 0 => 5
    | 0, 4 => 2 | 4, 0 => 2
    | 1, 2 => 8 | 2, 1 => 8
    | 1, 3 => 1 | 3, 1 => 1
    | 3, 4 => 1 | 4, 3 => 1
    | _, _ => 10

/-- Negative Control 2: An unguarded inter-route 2-opt* move that lowers cost (`8 < 19`) overflows
    capacity (`16 > 10`), violating `SolutionFeasible`, and `applyMove` rejects it (`= none`). -/
theorem neg_ctrl_unguarded_inter_two_opt_violates_capacity :
    let sol : Solution := [[1, 2], [3, 4]]
    let ca : Route := [1, 2].take 1 ++ [3, 4].drop 0
    let cb : Route := [3, 4].take 0 ++ [1, 2].drop 1
    let unguardedSol : Solution := compactRoutes ((sol.set 0 ca).set 1 cb)
    SolutionFeasible negInstCapTwoOpt sol ∧
    solutionCost negInstCapTwoOpt unguardedSol < solutionCost negInstCapTwoOpt sol ∧
    ¬ SolutionFeasible negInstCapTwoOpt unguardedSol ∧
    applyMove negInstCapTwoOpt sol (.interTwoOpt 0 1 1 0) = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · constructor
      · intro c hc
        simp only [ValidCustomer, negInstCapTwoOpt] at hc
        have : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · intro c hc
        simp only [ValidCustomer, negInstCapTwoOpt] at hc
        simp only [countInSolution, countInRoute]
        have h1 : 1 ≠ c := by omega
        have h2 : 2 ≠ c := by omega
        have h3 : 3 ≠ c := by omega
        have h4 : 4 ≠ c := by omega
        simp [h1, h2, h3, h4]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (unfold RouteCapFeasible; decide)
  · decide
  · intro hfeas
    have hmem : [1, 3, 4] ∈ compactRoutes (([[1, 2], [3, 4]].set 0 ([1, 2].take 1 ++ [3, 4].drop 0)).set 1 ([3, 4].take 0 ++ [1, 2].drop 1)) := by decide
    have hcap := hfeas.2 [1, 3, 4] hmem
    unfold RouteCapFeasible at hcap
    have hload : routeLoad negInstCapTwoOpt [1, 3, 4] = 16 := by decide
    have hq : negInstCapTwoOpt.capacity = 10 := rfl
    omega
  · decide

/-- Concrete symmetric 2-customer instance (`Q = 10`) where reversing `[1, 2]` to `[2, 1]` has
    zero cost delta (`delta = 0`), refuting strict descent and demonstrating cycle rejection. -/
def negInstZeroDelta : CvrpInstance where
  numNodes := 3
  capacity := 10
  demand   := fun
    | 1 => 3
    | 2 => 3
    | _ => 0
  cost     := fun u v =>
    match u, v with
    | 0, 1 => 3 | 1, 0 => 3
    | 0, 2 => 3 | 2, 0 => 3
    | 1, 2 => 2 | 2, 1 => 2
    | _, _ => 0

/-- Negative Control 3: Zero-delta intra-route 2-opt reversal (`[1, 2]` -> `[2, 1]`) does not
    strictly decrease cost (`8 = 8`), and `applyMove` rejects it (`= none`) to prevent 2-cycles. -/
theorem neg_ctrl_zero_delta_move_rejected :
    let sol : Solution := [[1, 2]]
    let revSol : Solution := [reverseSub [1, 2] 0 1]
    solutionCost negInstZeroDelta revSol = solutionCost negInstZeroDelta sol ∧
    ¬ (solutionCost negInstZeroDelta revSol < solutionCost negInstZeroDelta sol) ∧
    applyMove negInstZeroDelta sol (.intraTwoOpt 0 0 1) = none := by
  refine ⟨by decide, by decide, by decide⟩

/-- Negative Control 4: Duplicating a customer (`[[1, 2], [2, 3]]`) or dropping a customer
    (`[[1], [3]]`) violates `VisitComplete` and `SolutionFeasible`. -/
theorem neg_ctrl_duplicate_or_dropped_customer_infeasible :
    let solDup  : Solution := [[1, 2], [2, 3]]
    let solDrop : Solution := [[1], [3]]
    ¬ VisitComplete negInstCapRelocate solDup ∧
    ¬ SolutionFeasible negInstCapRelocate solDup ∧
    ¬ VisitComplete negInstCapRelocate solDrop ∧
    ¬ SolutionFeasible negInstCapRelocate solDrop := by
  have hdup : ¬ VisitComplete negInstCapRelocate [[1, 2], [2, 3]] := by
    intro hvc
    have h2 := hvc.1 2 (by simp only [ValidCustomer, negInstCapRelocate]; omega)
    have hcnt : countInSolution 2 [[1, 2], [2, 3]] = 2 := by decide
    omega
  have hdrop : ¬ VisitComplete negInstCapRelocate [[1], [3]] := by
    intro hvc
    have h2 := hvc.1 2 (by simp only [ValidCustomer, negInstCapRelocate]; omega)
    have hcnt : countInSolution 2 [[1], [3]] = 0 := by decide
    omega
  exact ⟨hdup, fun hf => hdup hf.1, hdrop, fun hf => hdrop hf.1⟩

/-- Concrete asymmetric 2-customer instance (`cost 1 2 = 1`, `cost 2 1 = 9`) where reversing
    `[1, 2]` to `[2, 1]` strictly increases cost (`13 > 5`). -/
def negInstAsymmetric : CvrpInstance where
  numNodes := 3
  capacity := 10
  demand   := fun
    | 1 => 2
    | 2 => 2
    | _ => 0
  cost     := fun u v =>
    match u, v with
    | 0, 1 => 2 | 1, 0 => 2
    | 0, 2 => 2 | 2, 0 => 2
    | 1, 2 => 1
    | 2, 1 => 9
    | _, _ => 0

/-- Negative Control 5: Under asymmetric costs, reversing `[1, 2]` strictly increases cost
    (`13 > 5`), refuting cost invariance of reversal and proving `applyMove` rejects it. -/
theorem neg_ctrl_asymmetric_intra_two_opt_cost_increases :
    let sol : Solution := [[1, 2]]
    let revSol : Solution := [reverseSub [1, 2] 0 1]
    solutionCost negInstAsymmetric sol < solutionCost negInstAsymmetric revSol ∧
    applyMove negInstAsymmetric sol (.intraTwoOpt 0 0 1) = none := by
  exact ⟨by decide, by decide⟩

/-! ## Part 9: Master Soundness Theorem & Zero-Trust Axiom Verification -/

/-- Master soundness theorem for VROOOM CVRP 2-opt and relocate local search:
    1. Singleton initialization is feasible for every valid CVRP instance.
    2. Intra-route 2-opt, inter-route 2-opt*, intra-route relocate, and inter-route relocate
       individually preserve visit completeness, route capacity, and strict cost descent.
    3. Unified fail-closed `applyMove` preserves feasibility and guarantees strict cost descent.
    4. Multi-step `runMoves` preserves feasibility and monotone non-increasing cost, while any
       accepted trace satisfies the finite termination bound `moves.length ≤ solutionCost inst sol`.
    5. Under symmetric cost matrices, full route reversal is cost-invariant.
    6. All 5 negative-control counterexamples confirm capacity, zero-delta, visit-completeness,
       and asymmetric cost-increase guards are necessary and enforced. -/
theorem vrooom_cvrp_two_opt_relocate_feas_master_sound :
    -- 1. Singleton initialization feasibility
    (∀ (inst : CvrpInstance), inst.Valid → SolutionFeasible inst (singletonInit inst.numNodes)) ∧
    -- 2. Unified single-step move soundness (intra/inter 2-opt & intra/inter relocate)
    (∀ (inst : CvrpInstance) (sol sol' : Solution) (m : LocalSearchMove),
      SolutionFeasible inst sol →
      applyMove inst sol m = some sol' →
      SolutionFeasible inst sol' ∧ solutionCost inst sol' < solutionCost inst sol) ∧
    -- 3. Multi-step trajectory feasibility & monotonicity
    (∀ (inst : CvrpInstance) (sol : Solution) (moves : List LocalSearchMove),
      SolutionFeasible inst sol →
      SolutionFeasible inst (runMoves inst sol moves) ∧
      solutionCost inst (runMoves inst sol moves) ≤ solutionCost inst sol) ∧
    -- 4. Accepted-trace finite termination bound & cumulative strict descent
    (∀ (inst : CvrpInstance) (sol solFinal : Solution) (moves : List LocalSearchMove),
      SolutionFeasible inst sol →
      AcceptedTrace inst sol moves solFinal →
      SolutionFeasible inst solFinal ∧
      solutionCost inst solFinal + moves.length ≤ solutionCost inst sol ∧
      moves.length ≤ solutionCost inst sol) ∧
    -- 5. Symmetric cost matrix route-reversal invariance
    (∀ (inst : CvrpInstance) (r : Route),
      inst.SymmetricCost → routeCost inst r.reverse = routeCost inst r) ∧
    -- 6. Negative-control counterexamples & refutations
    ((¬ SolutionFeasible negInstCapRelocate (compactRoutes (([[1], [2, 3]].set 0 []).set 1 [1, 2, 3])) ∧
      applyMove negInstCapRelocate [[1], [2, 3]] (.interRelocate 0 1 0 0) = none) ∧
     (¬ SolutionFeasible negInstCapTwoOpt
        (compactRoutes (([[1, 2], [3, 4]].set 0 ([1, 2].take 1 ++ [3, 4].drop 0)).set 1
          ([3, 4].take 0 ++ [1, 2].drop 1))) ∧
      applyMove negInstCapTwoOpt [[1, 2], [3, 4]] (.interTwoOpt 0 1 1 0) = none) ∧
     (¬ (solutionCost negInstZeroDelta [reverseSub [1, 2] 0 1] <
          solutionCost negInstZeroDelta [[1, 2]]) ∧
      applyMove negInstZeroDelta [[1, 2]] (.intraTwoOpt 0 0 1) = none) ∧
     (¬ SolutionFeasible negInstCapRelocate [[1, 2], [2, 3]] ∧
      ¬ SolutionFeasible negInstCapRelocate [[1], [3]]) ∧
     (solutionCost negInstAsymmetric [[1, 2]] <
        solutionCost negInstAsymmetric [reverseSub [1, 2] 0 1] ∧
      applyMove negInstAsymmetric [[1, 2]] (.intraTwoOpt 0 0 1) = none)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact singletonInit_feasible
  · exact applyMove_sound
  · exact runMoves_sound
  · exact acceptedTrace_sound_and_termination_bound
  · intro inst r hsym
    exact routeCost_reverse_symmetric inst hsym r
  · exact ⟨⟨neg_ctrl_unguarded_inter_relocate_violates_capacity.2.2.1,
            neg_ctrl_unguarded_inter_relocate_violates_capacity.2.2.2⟩,
           ⟨neg_ctrl_unguarded_inter_two_opt_violates_capacity.2.2.1,
            neg_ctrl_unguarded_inter_two_opt_violates_capacity.2.2.2⟩,
           ⟨neg_ctrl_zero_delta_move_rejected.2.1,
            neg_ctrl_zero_delta_move_rejected.2.2⟩,
           ⟨neg_ctrl_duplicate_or_dropped_customer_infeasible.2.1,
            neg_ctrl_duplicate_or_dropped_customer_infeasible.2.2.2⟩,
           neg_ctrl_asymmetric_intra_two_opt_cost_increases⟩

end ZedVerify.VrooomCvrpTwoOptRelocateFeasSound

#print axioms ZedVerify.VrooomCvrpTwoOptRelocateFeasSound.vrooom_cvrp_two_opt_relocate_feas_master_sound
