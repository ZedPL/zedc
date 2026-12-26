/-
  Wave w90 — Autonomous Zero-Trust Lean 4.36 Formal Soundness Proof (`w90_lean_14_z24_mcmf_pot`)
  Repository: ZedPL/zedc
  Module: verify/lean/MinCostMaxFlowJohnsonPotentialSound.lean

  CLAUDE_AUDIT Z24 (`zed/lib/graph/min_cost_max_flow.zed` & `min_cost_max_flow_helpers.zed`):
  Formal soundness theorem suite for Successive Shortest-Path (SSP) Minimum-Cost Maximum-Flow
  with Johnson reduced-cost potentials.

  Main theorems proved:
  1. Johnson Reduced-Cost Preservation: After every Dijkstra shortest-path phase with the Z24
     explicit-reachability `maxD` potential update (`mcmf_update_potentials`) and every
     bottleneck augmentation along a tight shortest augmenting path (`mcmf_augment_path`),
     reduced costs `w + pot u - pot v` remain non-negative on EVERY positive-capacity residual
     edge (including newly created reverse residual edges, which have reduced cost `0`).
  2. Flow Conservation & Capacity Invariant: Starting from zero flow, every augmentation along
     a simple `src -> sink` residual walk preserves `0 ≤ flow ≤ cap`, `rc + bc = init_cap`,
     and exact flow conservation (`netBalance src = F`, `netBalance sink = -F`, and
     `netBalance v = 0` for all `v ≠ src, sink`), with exact additive cost `cost + bn * pathCost`.
  3. Global Minimum-Cost Optimality (Complementary Slackness / Weak Duality): Any feasible flow
     `f` of value `F` admitting a Johnson potential `pot` with non-negative residual reduced
     costs has `totalCost f ≤ totalCost f'` for EVERY feasible flow `f'` of the same value `F`,
     and admits no negative-cost residual cycle.
  4. Multi-Step SSP Master Theorem: Inductive soundness over arbitrary finite SSP augmentation
     traces, plus monotonicity of marginal path cost (convexity of the min-cost flow curve).
  5. Concrete Negative Controls (`¬ ...`) refuting buggy variants: zero-shift on unreachable
     vertices, non-shortest-path augmentation, finite `2^61 - 1` `INF` distance sentinel (Z24),
     negative-cost cycles, unbalanced flows, and suboptimal flows.
  6. Executable `decide`/`rfl` witnesses covering multi-step SSP, Bellman-Ford negative-cost
     initialization, unreachable-vertex `maxD` shifting, Z24 BigInt costs beyond `2^61`/`2^63`,
     reverse-edge cancellation, and bipartite assignment.

  Zero external dependencies (pure Lean 4 `Init` only; zero `sorry`, `admit`, `axiom`,
  `unsafe`, `implemented_by`, `partial`, or `native_decide`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/MinCostMaxFlowJohnsonPotentialSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/MinCostMaxFlowJohnsonPotentialSound.lean
-/

namespace ZedVerify.MinCostMaxFlowJohnsonPotentialSound

/-! ## Section 1: Residual Network Model & Basic Half-Edge Operations -/

/-- An original directed edge `src -> dst` with non-negative capacity `cap` and exact integer
    unit cost `cost` (matching `McmfNetwork` forward half-edge `2*k` and reverse `2*k + 1`). -/
structure OrigEdge where
  src : Nat
  dst : Nat
  cap : Int
  cost : Int
  deriving DecidableEq, Repr

/-- Half-edge orientation: `fwd` corresponds to `2*k`, `rev` corresponds to `2*k + 1`. -/
inductive Dir where
  | fwd
  | rev
  deriving DecidableEq, Repr

/-- Flip a half-edge orientation (`mcmf_rev_edge`). -/
def Dir.flip : Dir → Dir
  | .fwd => .rev
  | .rev => .fwd

/-- A residual half-edge reference `(idx, dir)` into an `OrigEdge` table. -/
structure ResEdge where
  idx : Nat
  dir : Dir
  deriving DecidableEq, Repr

/-- Paired reverse residual half-edge (`mcmf_rev_edge`). -/
def ResEdge.flip (e : ResEdge) : ResEdge :=
  { idx := e.idx, dir := e.dir.flip }

/-- Tail vertex of a residual half-edge. -/
def resSrc (oe : OrigEdge) : Dir → Nat
  | .fwd => oe.src
  | .rev => oe.dst

/-- Head vertex of a residual half-edge. -/
def resDst (oe : OrigEdge) : Dir → Nat
  | .fwd => oe.dst
  | .rev => oe.src

/-- Unit cost of a residual half-edge (`cost[2*k] = w`, `cost[2*k+1] = -w`). -/
def resCost (oe : OrigEdge) : Dir → Int
  | .fwd => oe.cost
  | .rev => -oe.cost

/-- Residual capacity of a half-edge given flow `f` on original edge `oe`:
    forward residual capacity is `oe.cap - f`, reverse residual capacity is `f`. -/
def resCap (oe : OrigEdge) (f : Int) : Dir → Int
  | .fwd => oe.cap - f
  | .rev => f

/-- Signed flow delta applied to original edge `k` when pushing `bn` units along direction `d`. -/
def dirDelta (d : Dir) (bn : Int) : Int :=
  match d with
  | .fwd => bn
  | .rev => -bn

/-- Well-formedness of an `OrigEdge` list with vertex count `n`: all endpoints in `0..<n`
    and all initial capacities non-negative. -/
def ValidEdges (n : Nat) (edges : List OrigEdge) : Prop :=
  ∀ k (hk : k < edges.length),
    (edges[k]'hk).src < n ∧ (edges[k]'hk).dst < n ∧ 0 ≤ (edges[k]'hk).cap

/-- Primal capacity feasibility of a flow assignment `flow : Nat → Int`. -/
def FeasibleCap (edges : List OrigEdge) (flow : Nat → Int) : Prop :=
  ∀ k (hk : k < edges.length), 0 ≤ flow k ∧ flow k ≤ (edges[k]'hk).cap

/-! ## Section 2: Johnson Reduced Costs & Algebraic Identities -/

/-- Johnson reduced cost of a directed edge `u -> v` with unit cost `w` under potential `pot`. -/
def reducedCost (pot : Nat → Int) (u v : Nat) (w : Int) : Int :=
  w + pot u - pot v

/-- Johnson reduced cost of a residual half-edge `(oe, d)` under potential `pot`. -/
def edgeReducedCost (pot : Nat → Int) (oe : OrigEdge) (d : Dir) : Int :=
  reducedCost pot (resSrc oe d) (resDst oe d) (resCost oe d)

/-- Complementary slackness / Johnson feasibility invariant: every positive-capacity residual
    half-edge has non-negative reduced cost. -/
def ReducedCostsNonNeg (edges : List OrigEdge) (flow : Nat → Int) (pot : Nat → Int) : Prop :=
  ∀ k (hk : k < edges.length) (d : Dir),
    0 < resCap (edges[k]'hk) (flow k) d →
    0 ≤ edgeReducedCost pot (edges[k]'hk) d

/-- Theorem 1: Flipping a half-edge orientation is involutive. -/
theorem dir_flip_involutive (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

/-- Theorem 2: Residual capacity sum `rc + bc = init_cap` holds unconditionally for all `f`. -/
theorem resCap_sum_eq_cap (oe : OrigEdge) (f : Int) :
    resCap oe f .fwd + resCap oe f .rev = oe.cap := by
  simp [resCap]

/-- Theorem 3: `FeasibleCap` is equivalent to non-negative forward and reverse residual capacities. -/
theorem feasibleCap_iff_resCap_nonneg (edges : List OrigEdge) (flow : Nat → Int) :
    FeasibleCap edges flow ↔
      ∀ k (hk : k < edges.length) (d : Dir), 0 ≤ resCap (edges[k]'hk) (flow k) d := by
  constructor
  · intro h k hk d
    have ⟨h0, h1⟩ := h k hk
    cases d <;> simp [resCap] <;> omega
  · intro h k hk
    have hf := h k hk .fwd
    have hr := h k hk .rev
    simp [resCap] at hf hr
    omega

/-- Theorem 4: Antisymmetry of Johnson reduced cost under edge reversal. -/
theorem reducedCost_flip (pot : Nat → Int) (u v : Nat) (w : Int) :
    reducedCost pot v u (-w) = -(reducedCost pot u v w) := by
  simp [reducedCost]
  omega

/-- Theorem 5: Antisymmetry of `edgeReducedCost` under half-edge flip. -/
theorem edgeReducedCost_flip (pot : Nat → Int) (oe : OrigEdge) (d : Dir) :
    edgeReducedCost pot oe d.flip = -(edgeReducedCost pot oe d) := by
  cases d <;> simp [edgeReducedCost, Dir.flip, resSrc, resDst, resCost, reducedCost] <;> omega

/-- Theorem 6: Under the zero potential, reduced cost equals raw edge cost. -/
theorem reducedCost_zero_pot (u v : Nat) (w : Int) :
    reducedCost (fun _ => 0) u v w = w := by
  simp [reducedCost]

/-- Theorem 7: Uniform constant shift of all potentials leaves every reduced cost invariant. -/
theorem reducedCost_shift_invariant (pot : Nat → Int) (c : Int) (u v : Nat) (w : Int) :
    reducedCost (fun x => pot x + c) u v w = reducedCost pot u v w := by
  simp [reducedCost]
  omega

/-- Theorem 8: If both a half-edge and its reverse have non-negative reduced cost, both are `0`. -/
theorem edgeReducedCost_zero_of_both_nonneg (pot : Nat → Int) (oe : OrigEdge) (d : Dir)
    (h1 : 0 ≤ edgeReducedCost pot oe d)
    (h2 : 0 ≤ edgeReducedCost pot oe d.flip) :
    edgeReducedCost pot oe d = 0 := by
  rw [edgeReducedCost_flip] at h2
  omega

/-- Theorem 9: Bellman-Ford fixed-point condition implies `ReducedCostsNonNeg`. -/
theorem reducedCostsNonNeg_of_bellman_ford_fixedpoint
    (edges : List OrigEdge) (flow : Nat → Int) (pot : Nat → Int)
    (hbf : ∀ k (hk : k < edges.length) (d : Dir),
      0 < resCap (edges[k]'hk) (flow k) d →
      pot (resDst (edges[k]'hk) d) ≤ pot (resSrc (edges[k]'hk) d) + resCost (edges[k]'hk) d) :
    ReducedCostsNonNeg edges flow pot := by
  intro k hk d hpos
  have h := hbf k hk d hpos
  simp only [edgeReducedCost, reducedCost]
  omega

/-- Theorem 10: If all original edge costs are non-negative, zero flow and zero potential
    satisfy `ReducedCostsNonNeg`. -/
theorem reducedCostsNonNeg_zero_of_nonneg_costs (edges : List OrigEdge)
    (hcost : ∀ k (hk : k < edges.length), 0 ≤ (edges[k]'hk).cost) :
    ReducedCostsNonNeg edges (fun _ => 0) (fun _ => 0) := by
  intro k hk d hpos
  cases d
  · simp only [edgeReducedCost, resCost, reducedCost]
    have hc := hcost k hk
    omega
  · simp [resCap] at hpos

/-! ## Section 3: Z24 Johnson Potential Update & Post-Augmentation Non-Negativity -/

/-- Exact Z24 Johnson potential update (`mcmf_update_potentials`):
    reachable vertices shift by their Dijkstra shortest-path distance `dist v`;
    unreachable vertices shift by `maxD = max({0} ∪ {dist v | reached v})`. -/
def updatePot (pot dist : Nat → Int) (reached : Nat → Bool) (maxD : Int) : Nat → Int :=
  fun v => pot v + if reached v then dist v else maxD

/-- Shortest-path certificate produced by Dijkstra over non-negative Johnson reduced costs
    without any finite `INF` sentinel (using explicit `reached : Nat → Bool`). -/
structure DijkstraCert (edges : List OrigEdge) (flow pot : Nat → Int)
    (src : Nat) (dist : Nat → Int) (reached : Nat → Bool) (maxD : Int) : Prop where
  reached_src : reached src = true
  dist_src : dist src = 0
  dist_nonneg : ∀ v, reached v = true → 0 ≤ dist v
  maxD_nonneg : 0 ≤ maxD
  maxD_ge : ∀ v, reached v = true → dist v ≤ maxD
  reach_closed : ∀ k (hk : k < edges.length) (d : Dir),
    0 < resCap (edges[k]'hk) (flow k) d →
    reached (resSrc (edges[k]'hk) d) = true →
    reached (resDst (edges[k]'hk) d) = true
  triangle_ineq : ∀ k (hk : k < edges.length) (d : Dir),
    0 < resCap (edges[k]'hk) (flow k) d →
    reached (resSrc (edges[k]'hk) d) = true →
    reached (resDst (edges[k]'hk) d) = true →
    dist (resDst (edges[k]'hk) d) ≤
      dist (resSrc (edges[k]'hk) d) + edgeReducedCost pot (edges[k]'hk) d

/-- A residual half-edge `(k, d)` is tight with respect to Dijkstra distances if both endpoints
    are reached and the shortest-path triangle inequality holds with equality. -/
def IsTightEdge (edges : List OrigEdge) (pot dist : Nat → Int) (reached : Nat → Bool)
    (k : Nat) (hk : k < edges.length) (d : Dir) : Prop :=
  reached (resSrc (edges[k]'hk) d) = true ∧
  reached (resDst (edges[k]'hk) d) = true ∧
  dist (resDst (edges[k]'hk) d) =
    dist (resSrc (edges[k]'hk) d) + edgeReducedCost pot (edges[k]'hk) d

/-- Theorem 11: Pre-augmentation Johnson potential update preserves `ReducedCostsNonNeg`
    across all 4 reachability quadrants `(reached u, reached v)`. -/
theorem updatePot_preserves_reducedCostsNonNeg
    (edges : List OrigEdge) (flow pot dist : Nat → Int) (reached : Nat → Bool)
    (src : Nat) (maxD : Int)
    (hrc : ReducedCostsNonNeg edges flow pot)
    (hdijk : DijkstraCert edges flow pot src dist reached maxD) :
    ReducedCostsNonNeg edges flow (updatePot pot dist reached maxD) := by
  intro k hk d hpos
  have hrc0 := hrc k hk d hpos
  simp only [edgeReducedCost, reducedCost, updatePot] at hrc0 ⊢
  cases hu : reached (resSrc (edges[k]'hk) d)
  · cases hv : reached (resDst (edges[k]'hk) d)
    · -- Unreachable -> Unreachable: maxD cancels out
      simp
      omega
    · -- Unreachable -> Reachable: maxD >= dist v
      have hmd := hdijk.maxD_ge (resDst (edges[k]'hk) d) hv
      simp
      omega
  · -- Reachable u => v must also be reachable
    have hv : reached (resDst (edges[k]'hk) d) = true := hdijk.reach_closed k hk d hpos hu
    have htri := hdijk.triangle_ineq k hk d hpos hu hv
    simp only [edgeReducedCost, reducedCost] at htri
    simp [hv]
    omega

/-- Theorem 12: Every tight shortest-path edge has updated reduced cost identically `0`. -/
theorem updatePot_tight_edge_zero
    (edges : List OrigEdge) (pot dist : Nat → Int) (reached : Nat → Bool) (maxD : Int)
    (k : Nat) (hk : k < edges.length) (d : Dir)
    (htight : IsTightEdge edges pot dist reached k hk d) :
    edgeReducedCost (updatePot pot dist reached maxD) (edges[k]'hk) d = 0 := by
  rcases htight with ⟨hu, hv, heq⟩
  simp only [edgeReducedCost, reducedCost, updatePot] at heq ⊢
  simp [hu, hv]
  omega

/-- Theorem 13: The reverse half-edge of any tight shortest-path edge also has updated
    reduced cost identically `0`. -/
theorem updatePot_tight_rev_edge_zero
    (edges : List OrigEdge) (pot dist : Nat → Int) (reached : Nat → Bool) (maxD : Int)
    (k : Nat) (hk : k < edges.length) (d : Dir)
    (htight : IsTightEdge edges pot dist reached k hk d) :
    edgeReducedCost (updatePot pot dist reached maxD) (edges[k]'hk) d.flip = 0 := by
  rw [edgeReducedCost_flip, updatePot_tight_edge_zero edges pot dist reached maxD k hk d htight]
  omega

/-- Predicate capturing that `flow'` is obtained from `flow` by augmenting only along tight
    shortest-path half-edges: any half-edge whose residual capacity strictly increases must be
    the reverse of a tight half-edge. -/
def TightAugmentation (edges : List OrigEdge) (flow flow' pot dist : Nat → Int)
    (reached : Nat → Bool) : Prop :=
  ∀ k (hk : k < edges.length) (d : Dir),
    resCap (edges[k]'hk) (flow k) d < resCap (edges[k]'hk) (flow' k) d →
    IsTightEdge edges pot dist reached k hk d.flip

/-- Theorem 14 (Core Z24 Theorem): After updating potentials via `updatePot` and performing any
    `TightAugmentation` (such as pushing bottleneck flow along a Dijkstra shortest augmenting path),
    `ReducedCostsNonNeg` holds on EVERY positive-capacity residual edge in the updated network. -/
theorem updatePot_and_tight_aug_preserves_reducedCostsNonNeg
    (edges : List OrigEdge) (flow flow' pot dist : Nat → Int) (reached : Nat → Bool)
    (src : Nat) (maxD : Int)
    (hrc : ReducedCostsNonNeg edges flow pot)
    (hdijk : DijkstraCert edges flow pot src dist reached maxD)
    (haug : TightAugmentation edges flow flow' pot dist reached) :
    ReducedCostsNonNeg edges flow' (updatePot pot dist reached maxD) := by
  intro k hk d hpos'
  by_cases hpos : 0 < resCap (edges[k]'hk) (flow k) d
  · exact updatePot_preserves_reducedCostsNonNeg edges flow pot dist reached src maxD hrc hdijk
      k hk d hpos
  · have hinc : resCap (edges[k]'hk) (flow k) d < resCap (edges[k]'hk) (flow' k) d := by omega
    have htight_flip := haug k hk d hinc
    have hzero := updatePot_tight_rev_edge_zero edges pot dist reached maxD k hk d.flip htight_flip
    rw [dir_flip_involutive] at hzero
    omega

/-! ## Section 4: Directed Walks, Potential Telescoping, Cycles & Cost-Curve Convexity -/

/-- Raw unit cost of a residual walk `P : List ResEdge`. -/
def walkCost (edges : List OrigEdge) : List ResEdge → Int
  | [] => 0
  | e :: rest =>
    (match edges[e.idx]? with
     | some oe => resCost oe e.dir
     | none => 0) + walkCost edges rest

/-- Sum of Johnson reduced costs along a residual walk `P : List ResEdge`. -/
def walkReducedCost (edges : List OrigEdge) (pot : Nat → Int) : List ResEdge → Int
  | [] => 0
  | e :: rest =>
    (match edges[e.idx]? with
     | some oe => edgeReducedCost pot oe e.dir
     | none => 0) + walkReducedCost edges pot rest

/-- `IsWalk edges u v P` certifies that `P` is a valid directed residual walk from `u` to `v`. -/
inductive IsWalk (edges : List OrigEdge) : Nat → Nat → List ResEdge → Prop where
  | nil (u : Nat) : IsWalk edges u u []
  | cons {u v w : Nat} {e : ResEdge} {rest : List ResEdge}
      (hk : e.idx < edges.length)
      (hsrc : resSrc (edges[e.idx]'hk) e.dir = u)
      (hdst : resDst (edges[e.idx]'hk) e.dir = v)
      (hrest : IsWalk edges v w rest) :
      IsWalk edges u w (e :: rest)

/-- Every half-edge on walk `P` has strictly positive residual capacity under `flow`. -/
def WalkPositiveCap (edges : List OrigEdge) (flow : Nat → Int) (P : List ResEdge) : Prop :=
  ∀ e ∈ P, ∃ (hk : e.idx < edges.length), 0 < resCap (edges[e.idx]'hk) (flow e.idx) e.dir

/-- Every half-edge on walk `P` is tight with respect to Dijkstra distances. -/
def WalkTight (edges : List OrigEdge) (pot dist : Nat → Int) (reached : Nat → Bool)
    (P : List ResEdge) : Prop :=
  ∀ e ∈ P, ∃ (hk : e.idx < edges.length), IsTightEdge edges pot dist reached e.idx hk e.dir

/-- Theorem 15: Potential telescoping identity along any directed walk `u -> v`. -/
theorem walkReducedCost_telescope (edges : List OrigEdge) (pot : Nat → Int)
    {u v : Nat} {P : List ResEdge} (hw : IsWalk edges u v P) :
    walkReducedCost edges pot P = walkCost edges P + pot u - pot v := by
  induction hw with
  | nil u =>
    simp [walkReducedCost, walkCost]
  | @cons u v w e rest hk hsrc hdst hrest ih =>
    simp only [walkReducedCost, walkCost, List.getElem?_eq_getElem hk,
               edgeReducedCost, reducedCost, hsrc, hdst, ih]
    have h1 : resCost (edges[e.idx]'hk) e.dir + pot u - pot v +
        (walkCost edges rest + pot v - pot w) =
        resCost (edges[e.idx]'hk) e.dir + walkCost edges rest + pot u - pot w := by
      omega
    exact h1

/-- Theorem 16: Along any closed walk (cycle) `u -> u`, reduced cost equals raw cost. -/
theorem cycle_reducedCost_eq_cost (edges : List OrigEdge) (pot : Nat → Int)
    {u : Nat} {C : List ResEdge} (hc : IsWalk edges u u C) :
    walkReducedCost edges pot C = walkCost edges C := by
  have h := walkReducedCost_telescope edges pot hc
  omega

/-- Helper: If every edge in `P` has non-negative reduced cost, then `walkReducedCost ≥ 0`. -/
theorem walkReducedCost_nonneg_of_posCap (edges : List OrigEdge) (flow pot : Nat → Int)
    (P : List ResEdge)
    (hrc : ReducedCostsNonNeg edges flow pot)
    (hpos : WalkPositiveCap edges flow P) :
    0 ≤ walkReducedCost edges pot P := by
  induction P with
  | nil => simp [walkReducedCost]
  | cons e rest ih =>
    have ⟨hk, hcap⟩ := hpos e (by simp)
    have hrest : WalkPositiveCap edges flow rest := fun x hx => hpos x (by simp [hx])
    have h1 := hrc e.idx hk e.dir hcap
    have h2 := ih hrest
    simp only [walkReducedCost, List.getElem?_eq_getElem hk]
    omega

/-- Theorem 17: Complementary slackness (`ReducedCostsNonNeg`) rules out negative-cost
    positive-capacity residual cycles. -/
theorem no_negative_residual_cycle (edges : List OrigEdge) (flow pot : Nat → Int)
    {u : Nat} {C : List ResEdge}
    (hrc : ReducedCostsNonNeg edges flow pot)
    (hwalk : IsWalk edges u u C)
    (hpos : WalkPositiveCap edges flow C) :
    0 ≤ walkCost edges C := by
  rw [← cycle_reducedCost_eq_cost edges pot hwalk]
  exact walkReducedCost_nonneg_of_posCap edges flow pot C hrc hpos

/-- Helper: Any tight walk has total updated reduced cost `0`. -/
theorem walkReducedCost_tight_zero (edges : List OrigEdge) (pot dist : Nat → Int)
    (reached : Nat → Bool) (maxD : Int) (P : List ResEdge)
    (htight : WalkTight edges pot dist reached P) :
    walkReducedCost edges (updatePot pot dist reached maxD) P = 0 := by
  induction P with
  | nil => simp [walkReducedCost]
  | cons e rest ih =>
    have ⟨hk, ht⟩ := htight e (by simp)
    have hrest : WalkTight edges pot dist reached rest := fun x hx => htight x (by simp [hx])
    have h1 := updatePot_tight_edge_zero edges pot dist reached maxD e.idx hk e.dir ht
    have h2 := ih hrest
    simp only [walkReducedCost, List.getElem?_eq_getElem hk]
    omega

/-- Theorem 18: For any tight shortest augmenting path `P` from `src` to `sink`, its raw unit
    cost equals the updated potential difference `pot' sink - pot' src`. -/
theorem shortest_path_cost_eq_pot_diff (edges : List OrigEdge) (pot dist : Nat → Int)
    (reached : Nat → Bool) (maxD : Int) {src sink : Nat} {P : List ResEdge}
    (hwalk : IsWalk edges src sink P)
    (htight : WalkTight edges pot dist reached P) :
    walkCost edges P =
      updatePot pot dist reached maxD sink - updatePot pot dist reached maxD src := by
  have htel := walkReducedCost_telescope edges (updatePot pot dist reached maxD) hwalk
  have hzero := walkReducedCost_tight_zero edges pot dist reached maxD P htight
  omega

/-- Theorem 19 (Cost-Curve Convexity / Marginal Cost Monotonicity):
    When `sink` is reachable with `dist src = 0` and `dist sink ≥ 0`, the updated potential
    difference `pot' sink - pot' src` is non-decreasing across successive SSP iterations. -/
theorem marginal_cost_monotone (pot dist : Nat → Int) (reached : Nat → Bool) (maxD : Int)
    (src sink : Nat)
    (hsrc_r : reached src = true) (hsrc_d : dist src = 0)
    (hsink_r : reached sink = true) (hsink_d : 0 ≤ dist sink) :
    pot sink - pot src ≤
      updatePot pot dist reached maxD sink - updatePot pot dist reached maxD src := by
  simp only [updatePot, hsrc_r, hsink_r, ↓reduceIte, hsrc_d]
  omega

/-! ## Section 5: Flow Conservation, Total Cost & Walk Augmentation Soundness -/

/-- Exact net outflow (`outflow - inflow`) at vertex `v` induced by `edges` and `flow`. -/
def netBalanceAux (flow : Nat → Int) (v : Nat) : List OrigEdge → Nat → Int
  | [], _ => 0
  | oe :: rest, k =>
    (if oe.src == v then flow k else 0) - (if oe.dst == v then flow k else 0) +
      netBalanceAux flow v rest (k + 1)

/-- Net outflow at vertex `v` across all edges in `edges`. -/
def netBalance (edges : List OrigEdge) (flow : Nat → Int) (v : Nat) : Int :=
  netBalanceAux flow v edges 0

/-- Exact total cost `∑_k flow(k) * cost_k`. -/
def totalCostAux (flow : Nat → Int) : List OrigEdge → Nat → Int
  | [], _ => 0
  | oe :: rest, k => flow k * oe.cost + totalCostAux flow rest (k + 1)

/-- Total flow cost across all edges in `edges`. -/
def totalCost (edges : List OrigEdge) (flow : Nat → Int) : Int :=
  totalCostAux flow edges 0

/-- Exact flow conservation for an `src -> sink` flow of value `F`. -/
def FlowConservation (edges : List OrigEdge) (flow : Nat → Int)
    (src sink : Nat) (F : Int) : Prop :=
  ∀ v, netBalance edges flow v = if v = src then F else if v = sink then -F else 0

/-- Update `flow` by pushing `bn` units along a single residual half-edge `e`. -/
def augmentOne (flow : Nat → Int) (e : ResEdge) (bn : Int) : Nat → Int :=
  fun k => if k = e.idx then flow k + dirDelta e.dir bn else flow k

/-- Update `flow` by pushing `bn` units sequentially along every half-edge in walk `P`. -/
def augmentWalk (flow : Nat → Int) (P : List ResEdge) (bn : Int) : Nat → Int :=
  match P with
  | [] => flow
  | e :: rest => augmentWalk (augmentOne flow e bn) rest bn

/-- Theorem 20: Zero flow satisfies `FeasibleCap` whenever all initial capacities are non-negative. -/
theorem zeroFlow_feasibleCap (n : Nat) (edges : List OrigEdge) (hval : ValidEdges n edges) :
    FeasibleCap edges (fun _ => 0) := by
  intro k hk
  exact ⟨Int.le_refl 0, (hval k hk).2.2⟩

/-- Helper: `netBalanceAux` for zero flow is `0`. -/
theorem netBalanceAux_zero (v : Nat) (edges : List OrigEdge) (idx : Nat) :
    netBalanceAux (fun _ => 0) v edges idx = 0 := by
  induction edges generalizing idx with
  | nil => rfl
  | cons oe rest ih =>
    simp [netBalanceAux, ih]

/-- Theorem 21: Zero flow satisfies `FlowConservation` with value `0`. -/
theorem zeroFlow_conservation (edges : List OrigEdge) (src sink : Nat) :
    FlowConservation edges (fun _ => 0) src sink 0 := by
  intro v
  simp only [netBalance, netBalanceAux_zero]
  split <;> simp

/-- Helper: `totalCostAux` for zero flow is `0`. -/
theorem totalCostAux_zero (edges : List OrigEdge) (idx : Nat) :
    totalCostAux (fun _ => 0) edges idx = 0 := by
  induction edges generalizing idx with
  | nil => rfl
  | cons oe rest ih =>
    simp [totalCostAux, ih]

/-- Theorem 22: Zero flow has total cost `0`. -/
theorem zeroFlow_totalCost (edges : List OrigEdge) :
    totalCost edges (fun _ => 0) = 0 :=
  totalCostAux_zero edges 0

/-- Helper: Effect of `augmentOne` on `netBalanceAux` when `e.idx < idx` (unaffected suffix). -/
theorem netBalanceAux_augmentOne_lt (flow : Nat → Int) (e : ResEdge) (bn : Int)
    (v : Nat) (edges : List OrigEdge) (idx : Nat) (hlt : e.idx < idx) :
    netBalanceAux (augmentOne flow e bn) v edges idx = netBalanceAux flow v edges idx := by
  induction edges generalizing idx with
  | nil => rfl
  | cons oe rest ih =>
    have hne : idx ≠ e.idx := by omega
    simp only [netBalanceAux, augmentOne, hne, ↓reduceIte]
    rw [ih (idx + 1) (by omega)]

/-- Helper: Exact delta of `netBalanceAux` under `augmentOne` when `idx ≤ e.idx < idx + len`. -/
theorem netBalanceAux_augmentOne (flow : Nat → Int) (e : ResEdge) (bn : Int)
    (v : Nat) (edges : List OrigEdge) (idx : Nat)
    (hle : idx ≤ e.idx) (hlt : e.idx < idx + edges.length) :
    netBalanceAux (augmentOne flow e bn) v edges idx =
      netBalanceAux flow v edges idx +
        (if resSrc (edges[e.idx - idx]'(by omega)) e.dir = v then bn else 0) -
        (if resDst (edges[e.idx - idx]'(by omega)) e.dir = v then bn else 0) := by
  induction edges generalizing idx with
  | nil => simp at hlt; omega
  | cons oe rest ih =>
    by_cases heq : idx = e.idx
    · subst heq
      simp only [netBalanceAux, augmentOne, ↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
      rw [netBalanceAux_augmentOne_lt flow e bn v rest (e.idx + 1) (by omega)]
      cases e.dir <;>
        simp only [dirDelta, resSrc, resDst, beq_iff_eq] <;>
        by_cases h1 : oe.src = v <;> by_cases h2 : oe.dst = v <;>
        simp [h1, h2] <;> omega
    · have hle' : idx + 1 ≤ e.idx := by omega
      have hlt' : e.idx < (idx + 1) + rest.length := by simp at hlt; omega
      have ih' := ih (idx + 1) hle' hlt'
      have hidx_eq : e.idx - idx = (e.idx - (idx + 1)) + 1 := by omega
      simp only [netBalanceAux, augmentOne, heq, ↓reduceIte]
      rw [ih']
      have hget : (oe :: rest)[e.idx - idx]'(by omega) = rest[e.idx - (idx + 1)]'(by omega) := by
        simp [hidx_eq]
      rw [hget]
      omega

/-- Theorem 23: Augmenting one residual edge `e` (`u -> v`) by `bn` adds `+bn` to `netBalance u`,
    `-bn` to `netBalance v`, and `0` to every other vertex. -/
theorem netBalance_augmentOne (edges : List OrigEdge) (flow : Nat → Int) (e : ResEdge) (bn : Int)
    (v : Nat) (hk : e.idx < edges.length) :
    netBalance edges (augmentOne flow e bn) v =
      netBalance edges flow v +
        (if resSrc (edges[e.idx]'hk) e.dir = v then bn else 0) -
        (if resDst (edges[e.idx]'hk) e.dir = v then bn else 0) := by
  simpa [netBalance] using netBalanceAux_augmentOne flow e bn v edges 0 (Nat.zero_le _) (by simpa)

/-- Theorem 24: Augmenting along any directed walk `P` from `u` to `w` by `bn` telescopes
    intermediate balances to `0`, shifting only `u` by `+bn` and `w` by `-bn`. -/
theorem netBalance_augmentWalk (edges : List OrigEdge) (flow : Nat → Int) (bn : Int)
    {u w : Nat} {P : List ResEdge} (hwalk : IsWalk edges u w P) (v : Nat) :
    netBalance edges (augmentWalk flow P bn) v =
      netBalance edges flow v + (if u = v then bn else 0) - (if w = v then bn else 0) := by
  induction hwalk generalizing flow with
  | nil u =>
    simp [augmentWalk]
  | @cons u m w e rest hk hsrc hdst hrest ih =>
    simp only [augmentWalk]
    rw [ih (augmentOne flow e bn)]
    rw [netBalance_augmentOne edges flow e bn v hk, hsrc, hdst]
    by_cases h1 : u = v <;> by_cases h2 : m = v <;> by_cases h3 : w = v <;>
      simp [h1, h2, h3] <;> omega

/-- Theorem 25 (Flow Conservation Preservation): Augmenting a conserved flow of value `F` along
    any `src -> sink` residual walk by `bn` preserves exact flow conservation with value `F + bn`. -/
theorem augmentWalk_preserves_conservation (edges : List OrigEdge) (flow : Nat → Int)
    (src sink : Nat) (F bn : Int) (hne : src ≠ sink)
    (hcons : FlowConservation edges flow src sink F)
    {P : List ResEdge} (hwalk : IsWalk edges src sink P) :
    FlowConservation edges (augmentWalk flow P bn) src sink (F + bn) := by
  intro v
  rw [netBalance_augmentWalk edges flow bn hwalk v, hcons v]
  by_cases hs : v = src
  · have hns : sink ≠ src := fun h => hne h.symm
    simp [hs, hns]
  · by_cases ht : v = sink
    · simp [ht, hne]
      omega
    · have hs' : ¬ (src = v) := fun h => hs h.symm
      have ht' : ¬ (sink = v) := fun h => ht h.symm
      simp [hs, ht, hs', ht']

/-- Helper: `totalCostAux` is unaffected when `e.idx < idx`. -/
theorem totalCostAux_augmentOne_lt (flow : Nat → Int) (e : ResEdge) (bn : Int)
    (edges : List OrigEdge) (idx : Nat) (hlt : e.idx < idx) :
    totalCostAux (augmentOne flow e bn) edges idx = totalCostAux flow edges idx := by
  induction edges generalizing idx with
  | nil => rfl
  | cons oe rest ih =>
    have hne : idx ≠ e.idx := by omega
    simp only [totalCostAux, augmentOne, hne, ↓reduceIte]
    rw [ih (idx + 1) (by omega)]

/-- Helper: Exact delta of `totalCostAux` under `augmentOne`. -/
theorem totalCostAux_augmentOne (flow : Nat → Int) (e : ResEdge) (bn : Int)
    (edges : List OrigEdge) (idx : Nat)
    (hle : idx ≤ e.idx) (hlt : e.idx < idx + edges.length) :
    totalCostAux (augmentOne flow e bn) edges idx =
      totalCostAux flow edges idx + bn * resCost (edges[e.idx - idx]'(by omega)) e.dir := by
  induction edges generalizing idx with
  | nil => simp at hlt; omega
  | cons oe rest ih =>
    by_cases heq : idx = e.idx
    · subst heq
      simp only [totalCostAux, augmentOne, ↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
      rw [totalCostAux_augmentOne_lt flow e bn rest (e.idx + 1) (by omega)]
      cases e.dir
      · simp only [dirDelta, resCost]
        have hmul : (flow e.idx + bn) * oe.cost = flow e.idx * oe.cost + bn * oe.cost :=
          Int.add_mul (flow e.idx) bn oe.cost
        omega
      · simp only [dirDelta, resCost]
        have hmul : (flow e.idx + -bn) * oe.cost = flow e.idx * oe.cost + (-bn) * oe.cost :=
          Int.add_mul (flow e.idx) (-bn) oe.cost
        have hneg1 : (-bn) * oe.cost = -(bn * oe.cost) := Int.neg_mul bn oe.cost
        have hneg2 : bn * (-oe.cost) = -(bn * oe.cost) := Int.mul_neg bn oe.cost
        omega
    · have hle' : idx + 1 ≤ e.idx := by omega
      have hlt' : e.idx < (idx + 1) + rest.length := by simp at hlt; omega
      have ih' := ih (idx + 1) hle' hlt'
      have hidx_eq : e.idx - idx = (e.idx - (idx + 1)) + 1 := by omega
      simp only [totalCostAux, augmentOne, heq, ↓reduceIte]
      rw [ih']
      have hget : (oe :: rest)[e.idx - idx]'(by omega) = rest[e.idx - (idx + 1)]'(by omega) := by
        simp [hidx_eq]
      rw [hget]
      omega

/-- Theorem 26: Pushing `bn` units along walk `P` shifts `totalCost` by exactly `bn * walkCost P`. -/
theorem totalCost_augmentWalk (edges : List OrigEdge) (flow : Nat → Int) (bn : Int)
    {u w : Nat} {P : List ResEdge} (hwalk : IsWalk edges u w P) :
    totalCost edges (augmentWalk flow P bn) = totalCost edges flow + bn * walkCost edges P := by
  induction hwalk generalizing flow with
  | nil u =>
    simp [augmentWalk, walkCost]
  | @cons u m w e rest hk _ _ hrest ih =>
    simp only [augmentWalk, walkCost, List.getElem?_eq_getElem hk]
    rw [ih (augmentOne flow e bn)]
    have h1 : totalCost edges (augmentOne flow e bn) =
        totalCost edges flow + bn * resCost (edges[e.idx]'hk) e.dir := by
      simpa [totalCost] using totalCostAux_augmentOne flow e bn edges 0 (Nat.zero_le _) (by simpa)
    rw [h1]
    have hdist : bn * (resCost (edges[e.idx]'hk) e.dir + walkCost edges rest) =
        bn * resCost (edges[e.idx]'hk) e.dir + bn * walkCost edges rest :=
      Int.mul_add bn (resCost (edges[e.idx]'hk) e.dir) (walkCost edges rest)
    omega

/-- Edge-index distinctness: a simple residual walk uses each original edge index at most once. -/
def EdgeIdxDisjoint : List ResEdge → Prop
  | [] => True
  | e :: rest => (∀ x ∈ rest, x.idx ≠ e.idx) ∧ EdgeIdxDisjoint rest

/-- Bottleneck bound: `0 ≤ bn` and `bn ≤ resCap` on every half-edge of `P`. -/
def WalkBottleneckOk (edges : List OrigEdge) (flow : Nat → Int) (P : List ResEdge) (bn : Int) :
    Prop :=
  0 ≤ bn ∧ ∀ e ∈ P, ∃ (hk : e.idx < edges.length), bn ≤ resCap (edges[e.idx]'hk) (flow e.idx) e.dir

/-- Helper: `augmentWalk` does not touch edge index `k` if `k` does not appear in `P`. -/
theorem augmentWalk_eq_of_not_mem (flow : Nat → Int) (P : List ResEdge) (bn : Int) (k : Nat)
    (hnot : ∀ e ∈ P, e.idx ≠ k) :
    augmentWalk flow P bn k = flow k := by
  induction P generalizing flow with
  | nil => rfl
  | cons e rest ih =>
    have hne : k ≠ e.idx := fun h => hnot e (by simp) h.symm
    simp only [augmentWalk]
    rw [ih (augmentOne flow e bn) (fun x hx => hnot x (by simp [hx]))]
    simp [augmentOne, hne]

/-- Theorem 27: Pushing bottleneck `bn` along an edge-index-disjoint walk preserves `FeasibleCap`. -/
theorem augmentWalk_preserves_feasibleCap (edges : List OrigEdge) (flow : Nat → Int)
    (P : List ResEdge) (bn : Int)
    (hcap : FeasibleCap edges flow)
    (hdisj : EdgeIdxDisjoint P)
    (hbn : WalkBottleneckOk edges flow P bn) :
    FeasibleCap edges (augmentWalk flow P bn) := by
  induction P generalizing flow with
  | nil => exact hcap
  | cons e rest ih =>
    rcases hdisj with ⟨hfresh, hdisj_rest⟩
    rcases hbn with ⟨hbn0, hbn_edges⟩
    have ⟨hk_e, hbn_e⟩ := hbn_edges e (by simp)
    have hcap1 : FeasibleCap edges (augmentOne flow e bn) := by
      intro k hk
      by_cases heq : k = e.idx
      · subst heq
        have ⟨hf0, hf1⟩ := hcap e.idx hk
        cases hdir : e.dir <;>
          simp only [hdir, augmentOne, ↓reduceIte, dirDelta, resCap] at hbn_e ⊢ <;> omega
      · simp only [augmentOne, heq, ↓reduceIte]
        exact hcap k hk
    have hbn_rest : WalkBottleneckOk edges (augmentOne flow e bn) rest bn := by
      refine ⟨hbn0, fun x hx => ?_⟩
      have ⟨hk_x, hbn_x⟩ := hbn_edges x (by simp [hx])
      have hne : x.idx ≠ e.idx := hfresh x hx
      refine ⟨hk_x, ?_⟩
      simpa [augmentOne, hne] using hbn_x
    exact ih (augmentOne flow e bn) hcap1 hdisj_rest hbn_rest

/-- Theorem 28: Augmenting by `bn ≥ 0` along a tight edge-index-disjoint walk satisfies
    `TightAugmentation` (every edge whose residual capacity increases is the reverse of a tight edge). -/
theorem augmentWalk_is_tightAugmentation (edges : List OrigEdge) (flow pot dist : Nat → Int)
    (reached : Nat → Bool) (P : List ResEdge) (bn : Int)
    (hbn0 : 0 ≤ bn)
    (hdisj : EdgeIdxDisjoint P)
    (htight : WalkTight edges pot dist reached P) :
    TightAugmentation edges flow (augmentWalk flow P bn) pot dist reached := by
  induction P generalizing flow with
  | nil =>
    intro k hk d hinc
    simp [augmentWalk] at hinc
  | cons e rest ih =>
    rcases hdisj with ⟨hfresh, hdisj_rest⟩
    have ⟨hk_e, ht_e⟩ := htight e (by simp)
    have htight_rest : WalkTight edges pot dist reached rest :=
      fun x hx => htight x (by simp [hx])
    intro k hk d hinc
    by_cases heq : k = e.idx
    · subst heq
      have hnot : ∀ x ∈ rest, x.idx ≠ e.idx := hfresh
      have hval := augmentWalk_eq_of_not_mem (augmentOne flow e bn) rest bn e.idx hnot
      simp only [augmentWalk] at hinc
      rw [hval] at hinc
      simp only [augmentOne, ↓reduceIte] at hinc
      cases hde : e.dir <;> cases hd : d <;>
        simp [hde, hd, dirDelta, resCap] at hinc
      · omega
      · -- e.dir = fwd, d = rev => d.flip = fwd = e.dir
        simpa [Dir.flip, hde] using ht_e
      · -- e.dir = rev, d = fwd => d.flip = rev = e.dir
        simpa [Dir.flip, hde] using ht_e
      · omega
    · have hsame : augmentOne flow e bn k = flow k := by simp [augmentOne, heq]
      simp only [augmentWalk] at hinc
      have hinc' : resCap (edges[k]'hk) (augmentOne flow e bn k) d <
          resCap (edges[k]'hk) (augmentWalk (augmentOne flow e bn) rest bn k) d := by
        simpa [hsame] using hinc
      exact ih (augmentOne flow e bn) hdisj_rest htight_rest k hk d hinc'

/-! ## Section 6: Global Minimum-Cost Optimality & Multi-Step SSP Master Theorem -/

/-- Sum over all vertices `v < n` of `pot v * netBalance edges flow v`. -/
def vertexPotBalanceSum (n : Nat) (edges : List OrigEdge) (flow pot : Nat → Int) : Int :=
  (List.range n).foldl (fun acc v => acc + pot v * netBalance edges flow v) 0

/-- Edge-wise potential pairing `∑_k flow(k) * (pot u_k - pot v_k)`. -/
def edgePotDiffSumAux (flow pot : Nat → Int) : List OrigEdge → Nat → Int
  | [], _ => 0
  | oe :: rest, k => flow k * (pot oe.src - pot oe.dst) + edgePotDiffSumAux flow pot rest (k + 1)

/-- Edge-wise potential pairing across all edges. -/
def edgePotDiffSum (edges : List OrigEdge) (flow pot : Nat → Int) : Int :=
  edgePotDiffSumAux flow pot edges 0

/-- Edge-wise reduced-cost pairing `∑_k (flow' k - flow k) * reducedCost pot u_k v_k w_k`. -/
def diffReducedCostSumAux (flow flow' pot : Nat → Int) : List OrigEdge → Nat → Int
  | [], _ => 0
  | oe :: rest, k =>
    (flow' k - flow k) * reducedCost pot oe.src oe.dst oe.cost +
      diffReducedCostSumAux flow flow' pot rest (k + 1)

/-- Helper: `foldl` linear shift lemma. -/
theorem foldl_add_init {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

/-- Helper: `foldl` additivity. -/
theorem foldl_add_distrib {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_init rest (fun x => f x + g x) (0 + (f a + g a))]
    rw [foldl_add_init rest f (0 + f a)]
    rw [foldl_add_init rest g (0 + g a)]
    rw [ih]
    omega

/-- Helper: Sum of a Dirac indicator over `List.range n` for `u < n`. -/
theorem foldl_range_indicator (n u : Nat) (val : Int) (hu : u < n) :
    (List.range n).foldl (fun acc v => acc + (if u == v then val else 0)) 0 = val := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases heq : u = m
    · subst heq
      have hzero : (List.range u).foldl (fun acc v => acc + (if u == v then val else 0)) 0 = 0 := by
        have hgen : ∀ l : List Nat, (∀ x ∈ l, (u == x) = false) →
            l.foldl (fun acc v => acc + (if u == v then val else 0)) 0 = 0 := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a rest ihr =>
            intro hmem
            have ha : (u == a) = false := hmem a (by simp)
            simp only [List.foldl_cons, ha, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
            exact ihr (fun x hx => hmem x (by simp [hx]))
        exact hgen (List.range u)
          (fun x hx => by rw [List.mem_range] at hx; exact beq_false_of_ne (by omega))
      rw [hzero]
      simp
    · have hu' : u < m := by omega
      have hne : (u == m) = false := beq_false_of_ne heq
      rw [ih hu', hne]
      simp

/-- Helper: Single-edge vertex-potential balance sum equals `f * (pot u - pot v)`. -/
theorem foldl_range_single_edge (n u v : Nat) (f : Int) (pot : Nat → Int)
    (hu : u < n) (hv : v < n) :
    (List.range n).foldl
      (fun acc x => acc + pot x * ((if u == x then f else 0) - (if v == x then f else 0))) 0 =
      f * (pot u - pot v) := by
  have hrew : ∀ x, pot x * ((if u == x then f else 0) - (if v == x then f else 0)) =
      (if u == x then f * pot u else 0) + (if v == x then -(f * pot v) else 0) := by
    intro x
    by_cases h1 : u = x <;> by_cases h2 : v = x
    · subst h1; subst h2; simp; omega
    · subst h1
      have h2' : (v == u) = false := beq_false_of_ne h2
      simp [h2', Int.mul_comm]
    · subst h2
      have h1' : (u == v) = false := beq_false_of_ne h1
      simp [h1', Int.mul_neg, Int.mul_comm]
    · have h1' : (u == x) = false := beq_false_of_ne h1
      have h2' : (v == x) = false := beq_false_of_ne h2
      simp [h1', h2']
  have hcong : (List.range n).foldl
      (fun acc x => acc + pot x * ((if u == x then f else 0) - (if v == x then f else 0))) 0 =
      (List.range n).foldl
      (fun acc x => acc + ((if u == x then f * pot u else 0) +
        (if v == x then -(f * pot v) else 0))) 0 := by
    congr 1; funext acc x; rw [hrew x]
  rw [hcong, foldl_add_distrib, foldl_range_indicator n u _ hu, foldl_range_indicator n v _ hv]
  have hdist : f * (pot u - pot v) = f * pot u - f * pot v := Int.mul_sub f (pot u) (pot v)
  omega

/-- Theorem 29 (Discrete Divergence / Potential-Balance Identity):
    For any valid network, `∑_{v < n} pot v * netBalance v = ∑_k flow k * (pot u_k - pot v_k)`. -/
theorem vertexPotBalanceSum_eq_edgePotDiffSum (n : Nat) (edges : List OrigEdge)
    (flow pot : Nat → Int) (hval : ValidEdges n edges) :
    vertexPotBalanceSum n edges flow pot = edgePotDiffSum edges flow pot := by
  have hgen : ∀ (es : List OrigEdge) (idx : Nat),
      (∀ k (hk : k < es.length), (es[k]'hk).src < n ∧ (es[k]'hk).dst < n) →
      (List.range n).foldl (fun acc v => acc + pot v * netBalanceAux flow v es idx) 0 =
        edgePotDiffSumAux flow pot es idx := by
    intro es
    induction es with
    | nil =>
      intro idx _
      simp only [netBalanceAux, edgePotDiffSumAux, Int.mul_zero]
      have hz : ∀ (l : List Nat), l.foldl (fun acc (_ : Nat) => acc + (0 : Int)) 0 = 0 := by
        intro l; induction l with | nil => rfl | cons _ r ihr => simpa using ihr
      exact hz (List.range n)
    | cons oe rest ih =>
      intro idx hbounds
      have h0 := hbounds 0 (by simp)
      have hrest : ∀ k (hk : k < rest.length), (rest[k]'hk).src < n ∧ (rest[k]'hk).dst < n :=
        fun k hk => hbounds (k + 1) (by simp; omega)
      simp only [netBalanceAux, edgePotDiffSumAux]
      have hsplit : (List.range n).foldl
          (fun acc v => acc + pot v *
            ((if oe.src == v then flow idx else 0) - (if oe.dst == v then flow idx else 0) +
              netBalanceAux flow v rest (idx + 1))) 0 =
          (List.range n).foldl
          (fun acc v => acc +
            (pot v * ((if oe.src == v then flow idx else 0) - (if oe.dst == v then flow idx else 0)) +
              pot v * netBalanceAux flow v rest (idx + 1))) 0 := by
        congr 1; funext acc v; rw [Int.mul_add]
      rw [hsplit, foldl_add_distrib, foldl_range_single_edge n oe.src oe.dst (flow idx) pot h0.1 h0.2,
          ih (idx + 1) hrest]
  exact hgen edges 0 (fun k hk => ⟨(hval k hk).1, (hval k hk).2.1⟩)

/-- Helper: Exact algebraic decomposition of `diffReducedCostSumAux`. -/
theorem diffReducedCostSumAux_decomp (flow flow' pot : Nat → Int) (edges : List OrigEdge)
    (idx : Nat) :
    diffReducedCostSumAux flow flow' pot edges idx =
      (totalCostAux flow' edges idx - totalCostAux flow edges idx) +
      (edgePotDiffSumAux flow' pot edges idx - edgePotDiffSumAux flow pot edges idx) := by
  induction edges generalizing idx with
  | nil => simp [diffReducedCostSumAux, totalCostAux, edgePotDiffSumAux]
  | cons oe rest ih =>
    simp only [diffReducedCostSumAux, totalCostAux, edgePotDiffSumAux, reducedCost]
    rw [ih (idx + 1)]
    have h1 : (flow' idx - flow idx) * (oe.cost + pot oe.src - pot oe.dst) =
        (flow' idx - flow idx) * oe.cost + (flow' idx - flow idx) * (pot oe.src - pot oe.dst) := by
      have heq : oe.cost + pot oe.src - pot oe.dst = oe.cost + (pot oe.src - pot oe.dst) := by omega
      rw [heq, Int.mul_add]
    have h2 : (flow' idx - flow idx) * oe.cost = flow' idx * oe.cost - flow idx * oe.cost :=
      Int.sub_mul (flow' idx) (flow idx) oe.cost
    have h3 : (flow' idx - flow idx) * (pot oe.src - pot oe.dst) =
        flow' idx * (pot oe.src - pot oe.dst) - flow idx * (pot oe.src - pot oe.dst) :=
      Int.sub_mul (flow' idx) (flow idx) (pot oe.src - pot oe.dst)
    omega

/-- Helper: Under `ReducedCostsNonNeg` and `FeasibleCap` for both `flow` and `flow'`,
    every term of `diffReducedCostSumAux` is non-negative. -/
theorem diffReducedCostSumAux_nonneg (edges : List OrigEdge) (flow flow' pot : Nat → Int)
    (idx : Nat)
    (hcap : ∀ k (hk : k < edges.length), 0 ≤ flow (idx + k) ∧ flow (idx + k) ≤ (edges[k]'hk).cap)
    (hcap' : ∀ k (hk : k < edges.length), 0 ≤ flow' (idx + k) ∧ flow' (idx + k) ≤ (edges[k]'hk).cap)
    (hrc : ∀ k (hk : k < edges.length) (d : Dir),
      0 < resCap (edges[k]'hk) (flow (idx + k)) d →
      0 ≤ edgeReducedCost pot (edges[k]'hk) d) :
    0 ≤ diffReducedCostSumAux flow flow' pot edges idx := by
  induction edges generalizing idx with
  | nil => simp [diffReducedCostSumAux]
  | cons oe rest ih =>
    simp only [diffReducedCostSumAux]
    have h0 := hcap 0 (by simp)
    have h0' := hcap' 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0 h0'
    have hterm : 0 ≤ (flow' idx - flow idx) * reducedCost pot oe.src oe.dst oe.cost := by
      by_cases hgt : flow idx < flow' idx
      · have hpos : 0 < resCap oe (flow idx) .fwd := by simp [resCap]; omega
        have hrc_f := hrc 0 (by simp) .fwd (by simpa using hpos)
        simp only [List.getElem_cons_zero, edgeReducedCost, resSrc, resDst, resCost] at hrc_f
        exact Int.mul_nonneg (by omega) hrc_f
      · by_cases hlt : flow' idx < flow idx
        · have hpos : 0 < resCap oe (flow idx) .rev := by simp [resCap]; omega
          have hrc_r := hrc 0 (by simp) .rev (by simpa using hpos)
          simp only [List.getElem_cons_zero, edgeReducedCost, resSrc, resDst, resCost,
            reducedCost] at hrc_r
          have hle : reducedCost pot oe.src oe.dst oe.cost ≤ 0 := by
            simp only [reducedCost]; omega
          have hmul : 0 ≤ (-(flow' idx - flow idx)) * (-(reducedCost pot oe.src oe.dst oe.cost)) :=
            Int.mul_nonneg (by omega) (by omega)
          rw [Int.neg_mul_neg] at hmul
          exact hmul
        · have heq : flow' idx - flow idx = 0 := by omega
          simp [heq]
    have hrest := ih (idx + 1)
      (fun k hk => by
        have h := hcap (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        have hidx : idx + (k + 1) = idx + 1 + k := by omega
        rwa [hidx] at h)
      (fun k hk => by
        have h := hcap' (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        have hidx : idx + (k + 1) = idx + 1 + k := by omega
        rwa [hidx] at h)
      (fun k hk d hp => by
        have hidx : idx + (k + 1) = idx + 1 + k := by omega
        have hp' : 0 < resCap ((oe :: rest)[k + 1]'(by simp; omega)) (flow (idx + (k + 1))) d := by
          simp only [List.getElem_cons_succ]
          rwa [hidx]
        have h := hrc (k + 1) (by simp; omega) d hp'
        simp only [List.getElem_cons_succ] at h
        exact h)
    omega

/-- Theorem 30 (Global Minimum-Cost Flow Optimality from Complementary Slackness):
    If `flow` is a feasible `src -> sink` flow of value `F` with a Johnson potential `pot`
    satisfying `ReducedCostsNonNeg`, then for EVERY feasible `src -> sink` flow `flow'` of
    the same value `F`, `totalCost edges flow ≤ totalCost edges flow'`. -/
theorem mcmf_global_optimality_of_complementary_slackness
    (n : Nat) (edges : List OrigEdge) (flow flow' pot : Nat → Int) (src sink : Nat) (F : Int)
    (hval : ValidEdges n edges)
    (hcap : FeasibleCap edges flow)
    (hcons : FlowConservation edges flow src sink F)
    (hrc : ReducedCostsNonNeg edges flow pot)
    (hcap' : FeasibleCap edges flow')
    (hcons' : FlowConservation edges flow' src sink F) :
    totalCost edges flow ≤ totalCost edges flow' := by
  have hnonneg : 0 ≤ diffReducedCostSumAux flow flow' pot edges 0 :=
    diffReducedCostSumAux_nonneg edges flow flow' pot 0
      (fun k hk => by simpa using hcap k hk)
      (fun k hk => by simpa using hcap' k hk)
      (fun k hk d hp => hrc k hk d (by simpa [Nat.zero_add] using hp))
  have hdec := diffReducedCostSumAux_decomp flow flow' pot edges 0
  have hbal_eq : vertexPotBalanceSum n edges flow' pot = vertexPotBalanceSum n edges flow pot := by
    simp only [vertexPotBalanceSum]
    congr 1; funext acc v
    rw [hcons v, hcons' v]
  rw [vertexPotBalanceSum_eq_edgePotDiffSum n edges flow' pot hval,
      vertexPotBalanceSum_eq_edgePotDiffSum n edges flow pot hval] at hbal_eq
  simp only [totalCost, edgePotDiffSum] at hbal_eq ⊢
  omega

/-- Complete SSP solver state carrying flow function, Johnson potentials, accumulated flow value,
    and accumulated total cost. -/
structure SspState where
  flow : Nat → Int
  pot : Nat → Int
  flowVal : Int
  costVal : Int

/-- Complete SSP invariant maintained after every augmentation iteration. -/
structure SspInvariant (n : Nat) (edges : List OrigEdge) (src sink : Nat) (st : SspState) : Prop where
  feasible : FeasibleCap edges st.flow
  conserved : FlowConservation edges st.flow src sink st.flowVal
  reducedNonNeg : ReducedCostsNonNeg edges st.flow st.pot
  costExact : st.costVal = totalCost edges st.flow

/-- One certified SSP augmentation step (Dijkstra certificate + tight simple `src -> sink`
    augmenting path + bottleneck `bn`). -/
structure SspStepCert (edges : List OrigEdge) (src sink : Nat) (st : SspState) where
  dist : Nat → Int
  reached : Nat → Bool
  maxD : Int
  path : List ResEdge
  bn : Int
  dijk : DijkstraCert edges st.flow st.pot src dist reached maxD
  walk : IsWalk edges src sink path
  disj : EdgeIdxDisjoint path
  tight : WalkTight edges st.pot dist reached path
  bnOk : WalkBottleneckOk edges st.flow path bn

/-- Apply a certified SSP step to produce the next solver state. -/
def applySspStep (edges : List OrigEdge) (st : SspState)
    {src sink : Nat} (step : SspStepCert edges src sink st) : SspState :=
  { flow := augmentWalk st.flow step.path step.bn
    pot := updatePot st.pot step.dist step.reached step.maxD
    flowVal := st.flowVal + step.bn
    costVal := st.costVal + step.bn * walkCost edges step.path }

/-- Theorem 31 (Single-Step SSP Invariant Preservation):
    Every certified SSP iteration preserves `SspInvariant` (capacity bounds, flow conservation,
    non-negative Johnson reduced costs on all residual edges, and exact cost accounting). -/
theorem ssp_single_step_sound (n : Nat) (edges : List OrigEdge) (src sink : Nat) (hne : src ≠ sink)
    (st : SspState) (hinv : SspInvariant n edges src sink st)
    (step : SspStepCert edges src sink st) :
    SspInvariant n edges src sink (applySspStep edges st step) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact augmentWalk_preserves_feasibleCap edges st.flow step.path step.bn
      hinv.feasible step.disj step.bnOk
  · exact augmentWalk_preserves_conservation edges st.flow src sink st.flowVal step.bn hne
      hinv.conserved step.walk
  · have hta := augmentWalk_is_tightAugmentation edges st.flow st.pot step.dist step.reached
      step.path step.bn step.bnOk.1 step.disj step.tight
    exact updatePot_and_tight_aug_preserves_reducedCostsNonNeg edges st.flow
      (augmentWalk st.flow step.path step.bn) st.pot step.dist step.reached src step.maxD
      hinv.reducedNonNeg step.dijk hta
  · simp only [applySspStep]
    rw [totalCost_augmentWalk edges st.flow step.bn step.walk, hinv.costExact]

/-- Inductive multi-step SSP execution trace from `st0` to `stFinal`. -/
inductive SspTrace (edges : List OrigEdge) (src sink : Nat) : SspState → SspState → Prop where
  | refl (st : SspState) : SspTrace edges src sink st st
  | step {st0 st1 : SspState} (c : SspStepCert edges src sink st0)
      (hrest : SspTrace edges src sink (applySspStep edges st0 c) st1) :
      SspTrace edges src sink st0 st1

/-- Theorem 32 (Multi-Step SSP Master Soundness Theorem):
    Starting from zero flow and any valid initial Johnson potential `pot0` (such as the
    Bellman-Ford fixed point or zero potential for non-negative costs), after ANY finite number
    of successive shortest-path augmentations to `stFinal`:
    1. Reduced costs remain non-negative on every positive-capacity residual edge,
    2. Capacity bounds (`0 ≤ flow ≤ cap`) and flow conservation hold for `stFinal.flowVal`,
    3. `stFinal.costVal = totalCost edges stFinal.flow`,
    4. `stFinal.flow` is globally minimum-cost among ALL feasible flows of value `stFinal.flowVal`,
    5. No positive-capacity negative-cost residual cycle exists. -/
theorem ssp_multi_step_master_sound (n : Nat) (edges : List OrigEdge) (src sink : Nat)
    (hne : src ≠ sink) (hval : ValidEdges n edges) (pot0 : Nat → Int)
    (hrc0 : ReducedCostsNonNeg edges (fun _ => 0) pot0)
    (stFinal : SspState)
    (htrace : SspTrace edges src sink
      { flow := fun _ => 0, pot := pot0, flowVal := 0, costVal := 0 } stFinal) :
    ReducedCostsNonNeg edges stFinal.flow stFinal.pot ∧
    FeasibleCap edges stFinal.flow ∧
    FlowConservation edges stFinal.flow src sink stFinal.flowVal ∧
    stFinal.costVal = totalCost edges stFinal.flow ∧
    (∀ flow', FeasibleCap edges flow' →
      FlowConservation edges flow' src sink stFinal.flowVal →
      totalCost edges stFinal.flow ≤ totalCost edges flow') ∧
    (∀ u C, IsWalk edges u u C → WalkPositiveCap edges stFinal.flow C → 0 ≤ walkCost edges C) := by
  have hinit : SspInvariant n edges src sink
      { flow := fun _ => 0, pot := pot0, flowVal := 0, costVal := 0 } :=
    ⟨zeroFlow_feasibleCap n edges hval,
     zeroFlow_conservation edges src sink,
     hrc0,
     (zeroFlow_totalCost edges).symm⟩
  have htrace_inv : ∀ st0 st1, SspTrace edges src sink st0 st1 →
      SspInvariant n edges src sink st0 → SspInvariant n edges src sink st1 := by
    intro st0 st1 htr
    induction htr with
    | refl _ => intro h; exact h
    | step c _ ih => intro h; exact ih (ssp_single_step_sound n edges src sink hne _ h c)
  have hfinal : SspInvariant n edges src sink stFinal := htrace_inv _ _ htrace hinit
  refine ⟨hfinal.reducedNonNeg, hfinal.feasible, hfinal.conserved, hfinal.costExact, ?_, ?_⟩
  · intro flow' hcap' hcons'
    exact mcmf_global_optimality_of_complementary_slackness n edges stFinal.flow flow' stFinal.pot
      src sink stFinal.flowVal hval hfinal.feasible hfinal.conserved hfinal.reducedNonNeg
      hcap' hcons'
  · intro u C hwalk hpos
    exact no_negative_residual_cycle edges stFinal.flow stFinal.pot hfinal.reducedNonNeg hwalk hpos

/-! ## Section 7: Concrete Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy potential update that leaves unreachable vertices unshifted (`shift = 0`) instead of
    shifting them by `maxD`. -/
def buggyUpdatePotZeroUnreached (pot dist : Nat → Int) (reached : Nat → Bool) : Nat → Int :=
  fun v => pot v + if reached v then dist v else 0

/-- Negative Control 1: Leaving unreachable vertices unshifted (`shift = 0`) violates
    `ReducedCostsNonNeg` on an edge from unreachable `u = 2` to reachable `v = 1` (`dist 1 = 5`). -/
theorem neg_ctrl_1_unreached_zero_shift_breaks_reduced_cost :
    let edges : List OrigEdge :=
      [ { src := 0, dst := 1, cap := 1, cost := 5 }
      , { src := 2, dst := 1, cap := 1, cost := 1 } ]
    let flow : Nat → Int := fun _ => 0
    let pot : Nat → Int := fun _ => 0
    let dist : Nat → Int := fun v => if v = 1 then 5 else 0
    let reached : Nat → Bool := fun v => v == 0 || v == 1
    ¬ ReducedCostsNonNeg edges flow (buggyUpdatePotZeroUnreached pot dist reached) := by
  intro edges flow pot dist reached hrc
  have h := hrc 1 (by decide) .fwd (by decide)
  simp [edges, pot, dist, reached, edgeReducedCost, resSrc, resDst, resCost,
        reducedCost, buggyUpdatePotZeroUnreached] at h

/-- Negative Control 2: Augmenting along a non-shortest (non-tight) edge `0 -> 1` (cost `10`)
    when the shortest path has distance `3` creates a reverse residual edge with strictly negative
    reduced cost `-7`, breaking `ReducedCostsNonNeg`. -/
theorem neg_ctrl_2_non_shortest_aug_breaks_reduced_cost :
    let edges : List OrigEdge :=
      [ { src := 0, dst := 1, cap := 1, cost := 3 }
      , { src := 0, dst := 1, cap := 1, cost := 10 } ]
    let pot : Nat → Int := fun _ => 0
    let dist : Nat → Int := fun v => if v = 1 then 3 else 0
    let reached : Nat → Bool := fun v => v == 0 || v == 1
    let pot' := updatePot pot dist reached 3
    let buggyFlow : Nat → Int := fun k => if k = 1 then 1 else 0
    ¬ ReducedCostsNonNeg edges buggyFlow pot' := by
  intro edges pot dist reached pot' buggyFlow hrc
  have h := hrc 1 (by decide) .rev (by decide)
  simp [edges, pot, dist, reached, pot', edgeReducedCost, resSrc, resDst, resCost,
        reducedCost, updatePot] at h

/-- Buggy Z24 finite-sentinel reachability test (`INF = 2^61 - 1`): treats any path whose total
    cost is `≥ MCMF_INF` as unreachable. -/
def MCMF_INF : Int := 2305843009213693951

def MCMF_MAX_CAP : Int := 1000000000000000

def buggyFiniteInfReachable (pathCostVal : Int) : Bool :=
  pathCostVal < MCMF_INF

/-- Negative Control 3 (Z24 Root Cause): A finite `2^61 - 1` distance sentinel falsely rejects
    the valid 2,400-edge `CLAUDE_AUDIT` Z24 path (`cost = 2400 * 10^15 > 2^61 - 1`) as unreachable,
    whereas exact integer distance with explicit `reached : Bool` has no cost ceiling. -/
theorem neg_ctrl_3_finite_inf_sentinel_rejects_z24_high_cost_path :
    ¬ (buggyFiniteInfReachable (2400 * MCMF_MAX_CAP) = true) := by
  decide

/-- Negative Control 4: A positive-capacity negative-cost cycle (`0 -> 1` cost `-3`,
    `1 -> 0` cost `1`, cycle cost `-2 < 0`) admits NO Johnson potential satisfying
    `ReducedCostsNonNeg`, proving why Bellman-Ford must fail closed with `#negCycle`. -/
theorem neg_ctrl_4_negative_cycle_refutes_any_potential :
    let edges : List OrigEdge :=
      [ { src := 0, dst := 1, cap := 1, cost := -3 }
      , { src := 1, dst := 0, cap := 1, cost := 1 } ]
    ¬ ∃ pot : Nat → Int, ReducedCostsNonNeg edges (fun _ => 0) pot := by
  intro edges ⟨pot, hrc⟩
  have h0 := hrc 0 (by decide) .fwd (by decide)
  have h1 := hrc 1 (by decide) .fwd (by decide)
  simp [edges, edgeReducedCost, resSrc, resDst, resCost, reducedCost] at h0 h1
  omega

/-- Negative Control 5: A flow that violates intermediate vertex conservation (`netBalance 1 = 1 ≠ 0`)
    is refuted by `FlowConservation`. -/
theorem neg_ctrl_5_unbalanced_flow_refutes_conservation :
    let edges : List OrigEdge :=
      [ { src := 0, dst := 1, cap := 2, cost := 1 }
      , { src := 1, dst := 2, cap := 2, cost := 1 } ]
    let badFlow : Nat → Int := fun k => if k = 0 then 1 else 2
    ¬ FlowConservation edges badFlow 0 2 1 := by
  intro edges badFlow hcons
  have h1 := hcons 1
  simp [edges, badFlow, netBalance, netBalanceAux] at h1

/-- Negative Control 6: A feasible flow of value `1` routed on an expensive edge (`cost 10`) while
    a cheaper parallel edge (`cost 3`) remains unsaturated admits NO Johnson potential satisfying
    `ReducedCostsNonNeg` (complementary slackness refutes suboptimal flows). -/
theorem neg_ctrl_6_suboptimal_flow_refutes_complementary_slackness :
    let edges : List OrigEdge :=
      [ { src := 0, dst := 1, cap := 1, cost := 3 }
      , { src := 0, dst := 1, cap := 1, cost := 10 } ]
    let suboptFlow : Nat → Int := fun k => if k = 1 then 1 else 0
    ¬ ∃ pot : Nat → Int, ReducedCostsNonNeg edges suboptFlow pot := by
  intro edges suboptFlow ⟨pot, hrc⟩
  have h0 := hrc 0 (by decide) .fwd (by decide)
  have h1 := hrc 1 (by decide) .rev (by decide)
  simp [edges, edgeReducedCost, resSrc, resDst, resCost, reducedCost] at h0 h1
  omega

/-! ## Section 8: Executable Verifier & `rfl`/`decide` Witnesses -/

/-- Executable list-indexed lookup with default `0`. -/
def getI (xs : List Int) (i : Nat) : Int :=
  xs.getD i 0

/-- Executable list-indexed reachability lookup with default `false`. -/
def getB (xs : List Bool) (i : Nat) : Bool :=
  xs.getD i false

/-- Executable Z24 `mcmf_update_potentials` over finite `List Int` / `List Bool` arrays. -/
def execUpdatePot (pot dist : List Int) (reached : List Bool) : List Int :=
  let maxD := (List.range pot.length).foldl
    (fun md v => if getB reached v && getI dist v > md then getI dist v else md) 0
  (List.range pot.length).map
    (fun v => getI pot v + if getB reached v then getI dist v else maxD)

/-- Executable flow augmentation along a residual walk `P` over `List Int`. -/
def execAugmentWalk (flows : List Int) (P : List ResEdge) (bn : Int) : List Int :=
  P.foldl (fun fs e => fs.set e.idx (getI fs e.idx + dirDelta e.dir bn)) flows

/-- Executable primal + dual optimality verifier mirroring `mcmf_verify_optimality`:
    checks capacity bounds, exact flow conservation at every vertex `0..<n`, exact total cost,
    and `reducedCost ≥ 0` on every positive-capacity forward and reverse residual half-edge. -/
def execVerifyOptimality (n : Nat) (edges : List OrigEdge) (flows pot : List Int)
    (src sink : Nat) (flowVal costVal : Int) : Bool :=
  let capOk := (List.range edges.length).all fun k =>
    match edges[k]? with
    | some oe =>
      let f := getI flows k
      0 ≤ f && f ≤ oe.cap && oe.src < n && oe.dst < n
    | none => false
  let costOk :=
    (List.range edges.length).foldl
      (fun acc k =>
        match edges[k]? with
        | some oe => acc + getI flows k * oe.cost
        | none => acc) 0 == costVal
  let consOk := (List.range n).all fun v =>
    let bal := (List.range edges.length).foldl
      (fun acc k =>
        match edges[k]? with
        | some oe =>
          let f := getI flows k
          acc + (if oe.src == v then f else 0) - (if oe.dst == v then f else 0)
        | none => acc) 0
    let want : Int := if v == src then flowVal else if v == sink then -flowVal else 0
    bal == want
  let rcOk := (List.range edges.length).all fun k =>
    match edges[k]? with
    | some oe =>
      let f := getI flows k
      let fwdOk := !(oe.cap - f > 0) || (oe.cost + getI pot oe.src - getI pot oe.dst ≥ 0)
      let revOk := !(f > 0) || (-oe.cost + getI pot oe.dst - getI pot oe.src ≥ 0)
      fwdOk && revOk
    | none => false
  capOk && costOk && consOk && rcOk

/-- Witness 1: Two-step SSP trace on a 4-vertex diamond network (`0 -> 1 -> 3` cost `2`,
    `0 -> 2 -> 3` cost `4`), verifying Johnson potential updates, flow conservation, and
    complementary slackness at both intermediate and final states. -/
theorem witness_1_diamond_two_step_ssp :
    let edges : List OrigEdge :=
      [ { src := 0, dst := 1, cap := 1, cost := 1 }
      , { src := 1, dst := 3, cap := 1, cost := 1 }
      , { src := 0, dst := 2, cap := 1, cost := 2 }
      , { src := 2, dst := 3, cap := 1, cost := 2 } ]
    let f0 := [0, 0, 0, 0]
    let p0 := [0, 0, 0, 0]
    -- Step 1: shortest path 0 -> 1 -> 3 (dist = [0, 1, 2, 2]), push bn = 1
    let p1 := execUpdatePot p0 [0, 1, 2, 2] [true, true, true, true]
    let f1 := execAugmentWalk f0 [{ idx := 0, dir := .fwd }, { idx := 1, dir := .fwd }] 1
    -- Step 2: shortest path 0 -> 2 -> 3 (reduced dist = [0, 0, 0, 2]), push bn = 1
    let p2 := execUpdatePot p1 [0, 0, 0, 2] [true, false, true, true]
    let f2 := execAugmentWalk f1 [{ idx := 2, dir := .fwd }, { idx := 3, dir := .fwd }] 1
    execVerifyOptimality 4 edges f0 p0 0 3 0 0 = true ∧
    execVerifyOptimality 4 edges f1 p1 0 3 1 2 = true ∧
    execVerifyOptimality 4 edges f2 p2 0 3 2 6 = true := by
  decide

/-- Witness 2: Negative edge cost (`0 -> 1` cost `-5`) initialized with Bellman-Ford potentials
    `[0, -5, -2, -1]`, followed by shortest-path augmentation verifying non-negative reduced costs
    and exact minimum cost `-2`. -/
theorem witness_2_negative_cost_bellman_ford_init :
    let edges : List OrigEdge :=
      [ { src := 0, dst := 1, cap := 2, cost := -5 }
      , { src := 1, dst := 2, cap := 2, cost := 3 }
      , { src := 2, dst := 3, cap := 2, cost := 1 } ]
    let f0 := [0, 0, 0]
    let p0 := [0, -5, -2, -1]
    let p1 := execUpdatePot p0 [0, 0, 0, 0] [true, true, true, true]
    let f1 := execAugmentWalk f0
      [{ idx := 0, dir := .fwd }, { idx := 1, dir := .fwd }, { idx := 2, dir := .fwd }] 2
    execVerifyOptimality 4 edges f0 p0 0 3 0 0 = true ∧
    execVerifyOptimality 4 edges f1 p1 0 3 2 (-2) = true := by
  decide

/-- Witness 3: Unreachable vertex `u = 2` with edge `2 -> 1` (cost `1`) into reachable vertex `1`
    (`dist 1 = 5`): Z24 `execUpdatePot` shifts `u = 2` by `maxD = 5`, keeping reduced cost `1 ≥ 0`. -/
theorem witness_3_unreachable_vertex_maxd_shift :
    let edges : List OrigEdge :=
      [ { src := 0, dst := 1, cap := 1, cost := 5 }
      , { src := 2, dst := 1, cap := 1, cost := 1 } ]
    let p1 := execUpdatePot [0, 0, 0] [0, 5, 0] [true, true, false]
    let f1 := execAugmentWalk [0, 0] [{ idx := 0, dir := .fwd }] 1
    p1 = [0, 5, 5] ∧ execVerifyOptimality 3 edges f1 p1 0 1 1 5 = true := by
  decide

/-- Witness 4 (Z24 BigInt Cost Beyond `2^61` and `2^63`): Exact integer arithmetic handles
    `2400 * 10^15 > 2^61 - 1` and `10000 * 10^15 > 2^63 - 1` without overflow or false cutoff. -/
theorem witness_4_z24_high_cost_beyond_2pow61_and_2pow63 :
    2400 * MCMF_MAX_CAP > MCMF_INF ∧
    10000 * MCMF_MAX_CAP > (9223372036854775807 : Int) ∧
    execVerifyOptimality 2
      [{ src := 0, dst := 1, cap := 1, cost := 2400 * MCMF_MAX_CAP }]
      [1] [0, 2400 * MCMF_MAX_CAP] 0 1 1 (2400 * MCMF_MAX_CAP) = true := by
  decide

/-- Witness 5: Reverse-edge cancellation (Suurballe / Braess-style 4-vertex network):
    Step 1 pushes `1` along `0 -> 1 -> 2 -> 3` (cost `1 + 1 + 1 = 3`);
    Step 2 pushes `1` along `0 -> 2` (fwd), `2 -> 1` (rev of `1 -> 2`!), `1 -> 3` (fwd),
    cancelling edge `1 -> 2` back to flow `0` and achieving optimal total flow `2`, cost `8`. -/
theorem witness_5_reverse_edge_cancellation :
    let edges : List OrigEdge :=
      [ { src := 0, dst := 1, cap := 1, cost := 1 }  -- idx 0
      , { src := 1, dst := 2, cap := 1, cost := 1 }  -- idx 1
      , { src := 2, dst := 3, cap := 1, cost := 1 }  -- idx 2
      , { src := 0, dst := 2, cap := 1, cost := 3 }  -- idx 3
      , { src := 1, dst := 3, cap := 1, cost := 3 } ] -- idx 4
    let f0 := [0, 0, 0, 0, 0]
    let p0 := [0, 0, 0, 0]
    -- Step 1: dist = [0, 1, 2, 3], push 1 on 0->1->2->3
    let p1 := execUpdatePot p0 [0, 1, 2, 3] [true, true, true, true]
    let f1 := execAugmentWalk f0
      [{ idx := 0, dir := .fwd }, { idx := 1, dir := .fwd }, { idx := 2, dir := .fwd }] 1
    -- Step 2: reduced costs under p1=[0,1,2,3]:
    --   0->2 (idx 3): 3+0-2 = 1; rev 2->1 (idx 1): -1+2-1 = 0; 1->3 (idx 4): 3+1-3 = 1
    --   dist = [0, 1, 1, 2], push 1 on 0->2 (fwd), 2->1 (rev), 1->3 (fwd)
    let p2 := execUpdatePot p1 [0, 1, 1, 2] [true, true, true, true]
    let f2 := execAugmentWalk f1
      [{ idx := 3, dir := .fwd }, { idx := 1, dir := .rev }, { idx := 4, dir := .fwd }] 1
    f2 = [1, 0, 1, 1, 1] ∧
    execVerifyOptimality 4 edges f1 p1 0 3 1 3 = true ∧
    execVerifyOptimality 4 edges f2 p2 0 3 2 8 = true := by
  decide

/-- Witness 6: 2x2 minimum-cost bipartite assignment (`[[1, 4], [2, 3]]` -> optimal cost `1 + 3 = 4`)
    modeled as a 6-vertex MCMF network (`src = 4`, `sink = 5`, rows `{0, 1}`, cols `{2, 3}`). -/
theorem witness_6_bipartite_assignment_2x2 :
    let edges : List OrigEdge :=
      [ { src := 4, dst := 0, cap := 1, cost := 0 } -- 0: src -> r0
      , { src := 4, dst := 1, cap := 1, cost := 0 } -- 1: src -> r1
      , { src := 0, dst := 2, cap := 1, cost := 1 } -- 2: r0 -> c0 (cost 1)
      , { src := 0, dst := 3, cap := 1, cost := 4 } -- 3: r0 -> c1 (cost 4)
      , { src := 1, dst := 2, cap := 1, cost := 2 } -- 4: r1 -> c0 (cost 2)
      , { src := 1, dst := 3, cap := 1, cost := 3 } -- 5: r1 -> c1 (cost 3)
      , { src := 2, dst := 5, cap := 1, cost := 0 } -- 6: c0 -> sink
      , { src := 3, dst := 5, cap := 1, cost := 0 } ] -- 7: c1 -> sink
    -- Optimal flow assigns r0->c0 (cost 1) and r1->c1 (cost 3), total cost 4.
    -- Final Johnson potentials: [r0=0, r1=0, c0=1, c1=3, src=0, sink=3]
    let fOpt := [1, 1, 1, 0, 0, 1, 1, 1]
    let pOpt := [0, 0, 1, 3, 0, 3]
    execVerifyOptimality 6 edges fOpt pOpt 4 5 2 4 = true := by
  decide

end ZedVerify.MinCostMaxFlowJohnsonPotentialSound

#print axioms ZedVerify.MinCostMaxFlowJohnsonPotentialSound.updatePot_and_tight_aug_preserves_reducedCostsNonNeg
#print axioms ZedVerify.MinCostMaxFlowJohnsonPotentialSound.augmentWalk_preserves_conservation
#print axioms ZedVerify.MinCostMaxFlowJohnsonPotentialSound.mcmf_global_optimality_of_complementary_slackness
#print axioms ZedVerify.MinCostMaxFlowJohnsonPotentialSound.ssp_multi_step_master_sound
