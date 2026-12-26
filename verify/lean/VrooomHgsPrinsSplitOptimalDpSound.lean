/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  VROOOM Hybrid Genetic Search (HGS) Prins `Split` Linear-Time DP Decoder Soundness
  Proving Shortest-Path Feasibility in the Auxiliary DAG Equals
  Minimum-Cost Feasible CVRP Partition of a Giant Tour

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & VROOOM routing core)
  Module:     verify/lean/VrooomHgsPrinsSplitOptimalDpSound.lean

  Pure Lean 4 core + `Init` (ZERO external imports), zero-trust
  (`--trust=0 -DwarningAsError=true`), kernel-checked formal proofs:
  0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `partial`,
  0 `unsafe`, 0 `opaque`, 0 `implemented_by`, 0 warnings.
-/

namespace ZedVerify.VrooomHgsPrinsSplitOptimalDpSound

/-! ## Part 1: CVRP Instance, Giant Tour & Route Cost/Load Semantics -/

/-- A single vehicle route: ordered sequence of customer IDs with implicit
    depot (`0`) departure and return (`0 -> c_1 -> ... -> c_k -> 0`). -/
abbrev Route := List Nat

/-- A CVRP giant tour (permutation / sequence of customers to be partitioned). -/
abbrev GiantTour := List Nat

/-- A CVRP solution: list of vehicle routes. -/
abbrev Solution := List Route

/-- Immutable CVRP instance with vehicle capacity `capacity`, non-negative
    customer demands `demand`, and general (possibly asymmetric) non-negative
    travel cost matrix `cost` with depot node `0`. -/
structure CvrpInstance where
  capacity : Nat
  demand   : Nat → Nat
  cost     : Nat → Nat → Nat

/-- Total customer demand served by a route. -/
def routeLoad (inst : CvrpInstance) : Route → Nat
  | []      => 0
  | c :: cs => inst.demand c + routeLoad inst cs

/-- Travel cost from `prev` through remaining customers `r` back to depot `0`. -/
def routeCostFrom (inst : CvrpInstance) (prev : Nat) : Route → Nat
  | []      => inst.cost prev 0
  | c :: cs => inst.cost prev c + routeCostFrom inst c cs

/-- Total travel cost of a route with implicit depot `0` start and return.
    An empty route incurs zero cost. -/
def routeCost (inst : CvrpInstance) : Route → Nat
  | []      => 0
  | c :: cs => inst.cost 0 c + routeCostFrom inst c cs

/-- Total travel cost of a CVRP solution (sum of route costs). -/
def solutionCost (inst : CvrpInstance) : Solution → Nat
  | []      => 0
  | r :: rs => routeCost inst r + solutionCost inst rs

/-- Contiguous half-open slice `tour[i .. j)` of a giant tour. -/
def slice (tour : GiantTour) (i j : Nat) : Route :=
  (tour.drop i).take (j - i)

/-- Every customer in the giant tour individually fits in a single vehicle. -/
def EveryCustomerFits (inst : CvrpInstance) (tour : GiantTour) : Prop :=
  ∀ c ∈ tour, inst.demand c ≤ inst.capacity

/-- Theorem 1: Route load distributes additively over list concatenation. -/
theorem routeLoad_append (inst : CvrpInstance) (r1 r2 : Route) :
    routeLoad inst (r1 ++ r2) = routeLoad inst r1 + routeLoad inst r2 := by
  induction r1 with
  | nil => simp [routeLoad]
  | cons c cs ih =>
    simp [routeLoad, ih, Nat.add_assoc]

/-- Theorem 2: Solution cost distributes additively over route-list concatenation. -/
theorem solutionCost_append (inst : CvrpInstance) (s1 s2 : Solution) :
    solutionCost inst (s1 ++ s2) = solutionCost inst s1 + solutionCost inst s2 := by
  induction s1 with
  | nil => simp [solutionCost]
  | cons r rs ih =>
    simp [solutionCost, ih, Nat.add_assoc]

/-- Theorem 3: Length of a valid slice `tour[i .. j)` is exactly `j - i`. -/
theorem slice_length (tour : GiantTour) {i j : Nat} (hj : j ≤ tour.length) :
    (slice tour i j).length = j - i := by
  unfold slice
  rw [List.length_take, List.length_drop]
  omega

/-- Theorem 4: A valid slice `tour[i .. j)` with `i < j ≤ tour.length` is non-empty. -/
theorem slice_ne_nil (tour : GiantTour) {i j : Nat} (hij : i < j) (hj : j ≤ tour.length) :
    slice tour i j ≠ [] := by
  intro h
  have hlen := slice_length tour (i := i) hj
  rw [h] at hlen
  simp at hlen
  omega

/-- Theorem 5: Adjacent slices concatenate cleanly (`tour[i .. j) ++ tour[j .. k) = tour[i .. k)`). -/
theorem slice_append (tour : GiantTour) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    slice tour i j ++ slice tour j k = slice tour i k := by
  unfold slice
  have hdrop : tour.drop j = (tour.drop i).drop (j - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdrop]
  have hsplit : k - i = (j - i) + (k - j) := by omega
  rw [hsplit]
  exact (List.take_add (l := tour.drop i) (i := j - i) (j := k - j)).symm

/-- Theorem 6: `tour.drop u` splits into `slice tour u j ++ tour.drop j` for `u ≤ j ≤ tour.length`. -/
theorem drop_eq_slice_append_drop (tour : GiantTour) {u j : Nat} (huj : u ≤ j) :
    tour.drop u = slice tour u j ++ tour.drop j := by
  unfold slice
  have hdrop : tour.drop j = (tour.drop u).drop (j - u) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdrop, List.take_append_drop]

/-- Theorem 7: `slice tour 0 tour.length = tour`. -/
theorem slice_zero_length (tour : GiantTour) :
    slice tour 0 tour.length = tour := by
  simp [slice]

/-- Theorem 8: Taking the prefix of `tour.drop u` of length `r.length` when `r ++ rest = tour.drop u`
    recovers `r` as `slice tour u (u + r.length)`. -/
theorem slice_of_append_eq_drop (tour : GiantTour) {u : Nat} {r rest : List Nat}
    (h : r ++ rest = tour.drop u) :
    slice tour u (u + r.length) = r := by
  unfold slice
  have hsub : u + r.length - u = r.length := by omega
  rw [hsub, ← h, List.take_left]

/-- Theorem 9: Dropping `r.length` from `r ++ rest = tour.drop u` yields `tour.drop (u + r.length) = rest`. -/
theorem drop_of_append_eq_drop (tour : GiantTour) {u : Nat} {r rest : List Nat}
    (h : r ++ rest = tour.drop u) :
    tour.drop (u + r.length) = rest := by
  have h1 : tour.drop (u + r.length) = (tour.drop u).drop r.length := by
    rw [List.drop_drop]
  rw [h1, ← h, List.drop_left]

/-! ## Part 2: Feasible CVRP Partitions of a Giant Tour -/

/-- A CVRP partition `P` of a giant tour `tour` is feasible iff:
    1. Its flattened customer sequence equals `tour` (exact order-preserving cover).
    2. Every route in `P` is non-empty.
    3. Every route in `P` respects the vehicle capacity `inst.capacity`. -/
def FeasiblePartition (inst : CvrpInstance) (tour : GiantTour) (P : Solution) : Prop :=
  P.flatten = tour ∧
  (∀ r ∈ P, r ≠ []) ∧
  (∀ r ∈ P, routeLoad inst r ≤ inst.capacity)

/-- Decidable check for `FeasiblePartition` (for executable witnesses and validation). -/
def isFeasiblePartition (inst : CvrpInstance) (tour : GiantTour) (P : Solution) : Bool :=
  (P.flatten == tour) &&
  P.all (fun r => !r.isEmpty && decide (routeLoad inst r ≤ inst.capacity))

/-- Theorem 10: `isFeasiblePartition` is sound and complete for `FeasiblePartition`. -/
theorem isFeasiblePartition_eq_true_iff (inst : CvrpInstance) (tour : GiantTour) (P : Solution) :
    isFeasiblePartition inst tour P = true ↔ FeasiblePartition inst tour P := by
  unfold isFeasiblePartition FeasiblePartition
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
             List.isEmpty_eq_false_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hflat, hall⟩
    refine ⟨hflat, fun r hr => (hall r hr).1, fun r hr => (hall r hr).2⟩
  · rintro ⟨hflat, hne, hcap⟩
    exact ⟨hflat, fun r hr => ⟨hne r hr, hcap r hr⟩⟩

/-- Theorem 11: The empty solution is a feasible partition of the empty giant tour. -/
theorem feasiblePartition_nil (inst : CvrpInstance) :
    FeasiblePartition inst [] [] := by
  simp [FeasiblePartition]

/-- Theorem 12: Consing a non-empty, capacity-feasible route onto a feasible partition
    yields a feasible partition of the concatenated tour. -/
theorem feasiblePartition_cons (inst : CvrpInstance) {r : Route} {rest : GiantTour} {P : Solution}
    (hne : r ≠ []) (hcap : routeLoad inst r ≤ inst.capacity)
    (hP : FeasiblePartition inst rest P) :
    FeasiblePartition inst (r ++ rest) (r :: P) := by
  rcases hP with ⟨hflat, hPne, hPcap⟩
  refine ⟨by simp [hflat], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hne
    · exact hPne x hx
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hcap
    · exact hPcap x hx

/-- Theorem 13: Every giant tour where each individual customer fits in one vehicle
    admits at least one feasible CVRP partition (singleton routes). -/
theorem feasiblePartition_exists_of_fits (inst : CvrpInstance) (tour : GiantTour)
    (hfits : EveryCustomerFits inst tour) :
    ∃ P, FeasiblePartition inst tour P := by
  induction tour with
  | nil => exact ⟨[], feasiblePartition_nil inst⟩
  | cons c cs ih =>
    have hc : inst.demand c ≤ inst.capacity := hfits c (by simp)
    have hcs : EveryCustomerFits inst cs := fun x hx => hfits x (by simp [hx])
    obtain ⟨P, hP⟩ := ih hcs
    refine ⟨[c] :: P, ?_⟩
    have h1 := feasiblePartition_cons inst (r := [c]) (rest := cs) (P := P)
      (by simp) (by simp [routeLoad, hc]) hP
    simpa using h1

/-! ## Part 3: Prins Auxiliary DAG & Exact Bijection with Feasible CVRP Partitions -/

/-- Arc weight of edge `(i, j)` in the Prins auxiliary DAG: the CVRP route cost
    of serving customers `tour[i .. j)` in a single vehicle trip from depot `0` and back. -/
def arcCost (inst : CvrpInstance) (tour : GiantTour) (i j : Nat) : Nat :=
  routeCost inst (slice tour i j)

/-- Feasibility predicate for directed arc `(i, j)` in the Prins auxiliary DAG. -/
def DagEdge (inst : CvrpInstance) (tour : GiantTour) (i j : Nat) : Prop :=
  i < j ∧ j ≤ tour.length ∧ routeLoad inst (slice tour i j) ≤ inst.capacity

/-- Executable boolean decision procedure for `DagEdge`. -/
def dagEdgeBool (inst : CvrpInstance) (tour : GiantTour) (i j : Nat) : Bool :=
  decide (i < j) && decide (j ≤ tour.length) &&
  decide (routeLoad inst (slice tour i j) ≤ inst.capacity)

/-- Theorem 14: `dagEdgeBool` exactly reflects `DagEdge`. -/
theorem dagEdgeBool_eq_true_iff (inst : CvrpInstance) (tour : GiantTour) (i j : Nat) :
    dagEdgeBool inst tour i j = true ↔ DagEdge inst tour i j := by
  unfold dagEdgeBool DagEdge
  simp [Bool.and_eq_true, and_assoc]

/-- Inductive definition of a valid directed path from vertex `u` to vertex `v`
    in the Prins auxiliary DAG, carrying its explicit edge sequence `es`. -/
inductive DagPath (inst : CvrpInstance) (tour : GiantTour) :
    Nat → Nat → List (Nat × Nat) → Prop where
  | nil (u : Nat) (hu : u ≤ tour.length) :
      DagPath inst tour u u []
  | cons {i j v : Nat} {es : List (Nat × Nat)}
      (hedge : DagEdge inst tour i j)
      (hrest : DagPath inst tour j v es) :
      DagPath inst tour i v ((i, j) :: es)

/-- Total cost of a path in the Prins auxiliary DAG. -/
def pathCost (inst : CvrpInstance) (tour : GiantTour) : List (Nat × Nat) → Nat
  | []            => 0
  | (i, j) :: es  => arcCost inst tour i j + pathCost inst tour es

/-- Decode a DAG edge sequence into a CVRP solution (list of routes). -/
def pathToPartition (tour : GiantTour) : List (Nat × Nat) → Solution
  | []           => []
  | (i, j) :: es => slice tour i j :: pathToPartition tour es

/-- Encode a CVRP partition starting at tour index `u` into a DAG edge sequence. -/
def partitionToPath (u : Nat) : Solution → List (Nat × Nat)
  | []      => []
  | r :: rs => (u, u + r.length) :: partitionToPath (u + r.length) rs

/-- Theorem 15: Concatenating two compatible DAG paths yields a valid DAG path. -/
theorem dagPath_append {inst : CvrpInstance} {tour : GiantTour}
    {u v w : Nat} {es1 es2 : List (Nat × Nat)}
    (h1 : DagPath inst tour u v es1) (h2 : DagPath inst tour v w es2) :
    DagPath inst tour u w (es1 ++ es2) := by
  induction h1 with
  | nil _ _ => simpa using h2
  | cons hedge _ ih => exact DagPath.cons hedge (ih h2)

/-- Theorem 16: `pathCost` distributes additively over path concatenation. -/
theorem pathCost_append (inst : CvrpInstance) (tour : GiantTour)
    (es1 es2 : List (Nat × Nat)) :
    pathCost inst tour (es1 ++ es2) = pathCost inst tour es1 + pathCost inst tour es2 := by
  induction es1 with
  | nil => simp [pathCost]
  | cons e es ih =>
    rcases e with ⟨i, j⟩
    simp [pathCost, ih, Nat.add_assoc]

/-- Theorem 17: DAG monotonicity — any valid path `u -> v` satisfies `u ≤ v ≤ tour.length`. -/
theorem dagPath_le {inst : CvrpInstance} {tour : GiantTour}
    {u v : Nat} {es : List (Nat × Nat)} (h : DagPath inst tour u v es) :
    u ≤ v ∧ v ≤ tour.length := by
  induction h with
  | nil u hu => exact ⟨Nat.le_refl u, hu⟩
  | cons hedge _ ih =>
    rcases hedge with ⟨hij, _, _⟩
    exact ⟨Nat.le_trans (Nat.le_of_lt hij) ih.1, ih.2⟩

/-- Theorem 18: DAG acyclicity — no non-empty valid path starts and ends at the same vertex. -/
theorem dagPath_acyclic {inst : CvrpInstance} {tour : GiantTour}
    {u : Nat} {es : List (Nat × Nat)} (h : DagPath inst tour u u es) :
    es = [] := by
  cases h with
  | nil _ _ => rfl
  | cons hedge hrest =>
    have hle := (dagPath_le hrest).1
    have hij := hedge.1
    omega

/-- Theorem 19 (DAG-to-Partition Soundness): Every valid DAG path `u -> n` decodes
    to a feasible CVRP partition of `tour.drop u` with identical total cost. -/
theorem dagPath_to_feasiblePartition {inst : CvrpInstance} {tour : GiantTour}
    {u : Nat} {es : List (Nat × Nat)}
    (h : DagPath inst tour u tour.length es) :
    FeasiblePartition inst (tour.drop u) (pathToPartition tour es) ∧
    solutionCost inst (pathToPartition tour es) = pathCost inst tour es := by
  generalize hv : tour.length = v at h
  induction h with
  | nil u _ =>
    subst hv
    simp [pathToPartition, pathCost, solutionCost, feasiblePartition_nil]
  | cons hedge hrest ih =>
    subst hv
    obtain ⟨hfeasRest, hcostRest⟩ := ih rfl
    rcases hedge with ⟨hij, hjlen, hcap⟩
    have hne : slice tour _ _ ≠ [] := slice_ne_nil tour hij hjlen
    have hdrop := drop_eq_slice_append_drop tour (Nat.le_of_lt hij)
    constructor
    · rw [hdrop]
      exact feasiblePartition_cons inst hne hcap hfeasRest
    · simp [pathToPartition, solutionCost, pathCost, arcCost, hcostRest]

/-- Theorem 20 (Full-Tour DAG-to-Partition Soundness): Every `0 -> n` path in the
    Prins auxiliary DAG decodes to a feasible CVRP partition of `tour` with exact cost equality. -/
theorem dagPath_zero_to_feasiblePartition {inst : CvrpInstance} {tour : GiantTour}
    {es : List (Nat × Nat)} (h : DagPath inst tour 0 tour.length es) :
    FeasiblePartition inst tour (pathToPartition tour es) ∧
    solutionCost inst (pathToPartition tour es) = pathCost inst tour es := by
  simpa using dagPath_to_feasiblePartition h

/-- Theorem 21 (Partition-to-DAG Completeness): Every feasible CVRP partition of `tour.drop u`
    encodes to a valid DAG path `u -> n` with identical total cost. -/
theorem feasiblePartition_to_dagPath {inst : CvrpInstance} {tour : GiantTour}
    {u : Nat} {P : Solution} (hu : u ≤ tour.length)
    (hP : FeasiblePartition inst (tour.drop u) P) :
    DagPath inst tour u tour.length (partitionToPath u P) ∧
    pathCost inst tour (partitionToPath u P) = solutionCost inst P := by
  induction P generalizing u with
  | nil =>
    rcases hP with ⟨hflat, _, _⟩
    simp only [List.flatten_nil] at hflat
    have hlen : (tour.drop u).length = 0 := by rw [← hflat]; rfl
    rw [List.length_drop] at hlen
    have heq : u = tour.length := by omega
    subst heq
    exact ⟨DagPath.nil _ (Nat.le_refl _), rfl⟩
  | cons r rs ih =>
    rcases hP with ⟨hflat, hne, hcap⟩
    simp only [List.flatten_cons] at hflat
    have hrne : r ≠ [] := hne r (by simp)
    have hrcap : routeLoad inst r ≤ inst.capacity := hcap r (by simp)
    have hrlen_pos : 0 < r.length := by
      cases r with
      | nil => exact absurd rfl hrne
      | cons _ _ => simp
    have hdroplen : r.length + rs.flatten.length = tour.length - u := by
      have := congrArg List.length hflat
      simpa [List.length_append, List.length_drop] using this
    have hjle : u + r.length ≤ tour.length := by omega
    have hslice : slice tour u (u + r.length) = r := slice_of_append_eq_drop tour hflat
    have hrestDrop : tour.drop (u + r.length) = rs.flatten := drop_of_append_eq_drop tour hflat
    have hedge : DagEdge inst tour u (u + r.length) := by
      refine ⟨by omega, hjle, ?_⟩
      rw [hslice]
      exact hrcap
    have hP_rs : FeasiblePartition inst (tour.drop (u + r.length)) rs := by
      refine ⟨hrestDrop.symm, fun x hx => hne x (by simp [hx]), fun x hx => hcap x (by simp [hx])⟩
    obtain ⟨hpath_rs, hcost_rs⟩ := ih hjle hP_rs
    refine ⟨DagPath.cons hedge hpath_rs, ?_⟩
    simp [partitionToPath, pathCost, solutionCost, arcCost, hslice, hcost_rs]

/-- Theorem 22 (Full-Tour Partition-to-DAG Completeness): Every feasible CVRP partition
    of `tour` maps to a `0 -> n` path in the Prins auxiliary DAG with identical cost. -/
theorem feasiblePartition_to_dagPath_zero {inst : CvrpInstance} {tour : GiantTour}
    {P : Solution} (hP : FeasiblePartition inst tour P) :
    DagPath inst tour 0 tour.length (partitionToPath 0 P) ∧
    pathCost inst tour (partitionToPath 0 P) = solutionCost inst P := by
  exact feasiblePartition_to_dagPath (Nat.zero_le _) (by simpa using hP)

/-- Theorem 23 (Round-Trip Bijection: Partition -> Path -> Partition). -/
theorem pathToPartition_partitionToPath (tour : GiantTour) {u : Nat} {P : Solution}
    (hflat : P.flatten = tour.drop u) :
    pathToPartition tour (partitionToPath u P) = P := by
  induction P generalizing u with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatten_cons] at hflat
    have hslice := slice_of_append_eq_drop tour hflat
    have hdrop := drop_of_append_eq_drop tour hflat
    simp only [partitionToPath, pathToPartition, hslice]
    congr 1
    exact ih hdrop.symm

/-- Theorem 24 (Round-Trip Bijection: Path -> Partition -> Path). -/
theorem partitionToPath_pathToPartition {inst : CvrpInstance} {tour : GiantTour}
    {u v : Nat} {es : List (Nat × Nat)} (h : DagPath inst tour u v es) :
    partitionToPath u (pathToPartition tour es) = es := by
  induction h with
  | nil _ _ => rfl
  | @cons i j _ _ hedge _ ih =>
    rcases hedge with ⟨hij, hjlen, _⟩
    have hlen : (slice tour i j).length = j - i := slice_length tour (i := i) hjlen
    have hadd : i + (slice tour i j).length = j := by rw [hlen]; omega
    simp only [pathToPartition, partitionToPath, hadd]
    congr 1

/-! ## Part 4: Executable Prins `Split` Dynamic Program & Exact Shortest-Path Optimality -/

/-- Extended non-negative integer cost (`none` = `+∞`, `some c` = finite cost `c`). -/
abbrev OptCost := Option Nat

/-- Ordering on `OptCost` (`some c1 ≤ some c2 ↔ c1 ≤ c2`, `some c ≤ none`, `none ≤ none`). -/
def OptLe : OptCost → OptCost → Prop
  | _, none          => True
  | none, some _     => False
  | some a, some b   => a ≤ b

/-- Minimum of two extended costs. -/
def optMin : OptCost → OptCost → OptCost
  | none, b          => b
  | a, none          => a
  | some a, some b   => some (Nat.min a b)

/-- Theorem 25: `OptLe` is reflexive. -/
theorem optLe_refl (a : OptCost) : OptLe a a := by
  cases a with
  | none => trivial
  | some n => exact Nat.le_refl n

/-- Theorem 26: `OptLe` is transitive. -/
theorem optLe_trans {a b c : OptCost} (hab : OptLe a b) (hbc : OptLe b c) : OptLe a c := by
  cases a <;> cases b <;> cases c <;> simp_all [OptLe]
  exact Nat.le_trans hab hbc

/-- Theorem 27: `optMin a b ≤ a` and `optMin a b ≤ b`. -/
theorem optMin_le_left (a b : OptCost) : OptLe (optMin a b) a := by
  cases a <;> cases b <;> simp [optMin, OptLe]
  exact Nat.min_le_left _ _

theorem optMin_le_right (a b : OptCost) : OptLe (optMin a b) b := by
  cases a <;> cases b <;> simp [optMin, OptLe]
  exact Nat.min_le_right _ _

/-- Theorem 28: Greatest lower bound property of `optMin`. -/
theorem le_optMin {x a b : OptCost} (ha : OptLe x a) (hb : OptLe x b) :
    OptLe x (optMin a b) := by
  cases x <;> cases a <;> cases b <;> simp_all [optMin, OptLe]
  exact Nat.le_min.mpr ⟨ha, hb⟩

/-- Executable DP candidate combining a predecessor cost `prev` with edge `(i, j)`. -/
def relaxEdge (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → OptCost) (i j : Nat) : OptCost :=
  if dagEdgeBool inst tour i j then
    (dpPrev i).map (· + arcCost inst tour i j)
  else
    none

/-- Scan predecessors `0, 1, ..., limit - 1` to compute the minimum incoming transition to `j`. -/
def scanPredecessors (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → OptCost) (j : Nat) : Nat → OptCost
  | 0     => none
  | m + 1 => optMin (scanPredecessors inst tour dpPrev j m) (relaxEdge inst tour dpPrev m j)

/-- Structurally recursive bottom-up Prins `Split` DP table:
    `prinsDpTable inst tour k` holds exact optimal costs for vertices `0 .. k`. -/
def prinsDpTable (inst : CvrpInstance) (tour : GiantTour) : Nat → (Nat → OptCost)
  | 0     => fun i => if i = 0 then some 0 else none
  | j + 1 =>
    let prev := prinsDpTable inst tour j
    let val := scanPredecessors inst tour prev (j + 1) (j + 1)
    fun i => if i = j + 1 then val else prev i

/-- Executable forward Prins `Split` DP value at vertex `j`. -/
def prinsDp (inst : CvrpInstance) (tour : GiantTour) (j : Nat) : OptCost :=
  prinsDpTable inst tour j j

/-- Helper: Table stability — for `i ≤ j`, `prinsDpTable inst tour j i = prinsDp inst tour i`. -/
theorem prinsDpTable_eq_prinsDp (inst : CvrpInstance) (tour : GiantTour) {i j : Nat} (hij : i ≤ j) :
    prinsDpTable inst tour j i = prinsDp inst tour i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; rfl
  | succ k ih =>
    by_cases heq : i = k + 1
    · subst heq; rfl
    · have hle : i ≤ k := by omega
      simp [prinsDpTable, heq, ih hle]

/-- Helper: `scanPredecessors` depends only on `dpPrev` values strictly below `m`. -/
theorem scanPredecessors_congr (inst : CvrpInstance) (tour : GiantTour)
    (f g : Nat → OptCost) (j m : Nat) (h : ∀ i < m, f i = g i) :
    scanPredecessors inst tour f j m = scanPredecessors inst tour g j m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    simp only [scanPredecessors]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    unfold relaxEdge
    rw [h r (Nat.lt_succ_self r)]

/-- Unfolding equation for `prinsDp` at `0` and `j + 1`. -/
theorem prinsDp_zero (inst : CvrpInstance) (tour : GiantTour) :
    prinsDp inst tour 0 = some 0 := rfl

theorem prinsDp_succ (inst : CvrpInstance) (tour : GiantTour) (j : Nat) :
    prinsDp inst tour (j + 1) =
    scanPredecessors inst tour (prinsDp inst tour) (j + 1) (j + 1) := by
  unfold prinsDp
  simp only [prinsDpTable, ite_true]
  exact scanPredecessors_congr inst tour (prinsDpTable inst tour j) (prinsDp inst tour)
    (j + 1) (j + 1) (fun i hi => prinsDpTable_eq_prinsDp inst tour (by omega))

/-- Executable path-reconstructing Prins `Split` DP: returns `some (path, cost)`
    for the optimal `0 -> j` path in the auxiliary DAG, or `none` if unreachable. -/
def pickBestPath : Option (List (Nat × Nat) × Nat) → Option (List (Nat × Nat) × Nat) →
    Option (List (Nat × Nat) × Nat)
  | none, b => b
  | a, none => a
  | some (p1, c1), some (p2, c2) => if c1 ≤ c2 then some (p1, c1) else some (p2, c2)

def relaxEdgePath (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → Option (List (Nat × Nat) × Nat)) (i j : Nat) :
    Option (List (Nat × Nat) × Nat) :=
  if dagEdgeBool inst tour i j then
    match dpPrev i with
    | none        => none
    | some (p, c) => some (p ++ [(i, j)], c + arcCost inst tour i j)
  else
    none

def scanPredecessorsPath (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → Option (List (Nat × Nat) × Nat)) (j : Nat) :
    Nat → Option (List (Nat × Nat) × Nat)
  | 0     => none
  | m + 1 => pickBestPath
      (scanPredecessorsPath inst tour dpPrev j m)
      (relaxEdgePath inst tour dpPrev m j)

def prinsDpPathTable (inst : CvrpInstance) (tour : GiantTour) :
    Nat → (Nat → Option (List (Nat × Nat) × Nat))
  | 0     => fun i => if i = 0 then some ([], 0) else none
  | j + 1 =>
    let prev := prinsDpPathTable inst tour j
    let val := scanPredecessorsPath inst tour prev (j + 1) (j + 1)
    fun i => if i = j + 1 then val else prev i

def prinsDpPath (inst : CvrpInstance) (tour : GiantTour) (j : Nat) :
    Option (List (Nat × Nat) × Nat) :=
  prinsDpPathTable inst tour j j

theorem prinsDpPathTable_eq_prinsDpPath (inst : CvrpInstance) (tour : GiantTour)
    {i j : Nat} (hij : i ≤ j) :
    prinsDpPathTable inst tour j i = prinsDpPath inst tour i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; rfl
  | succ k ih =>
    by_cases heq : i = k + 1
    · subst heq; rfl
    · have hle : i ≤ k := by omega
      simp [prinsDpPathTable, heq, ih hle]

theorem scanPredecessorsPath_congr (inst : CvrpInstance) (tour : GiantTour)
    (f g : Nat → Option (List (Nat × Nat) × Nat)) (j m : Nat) (h : ∀ i < m, f i = g i) :
    scanPredecessorsPath inst tour f j m = scanPredecessorsPath inst tour g j m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    simp only [scanPredecessorsPath]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    unfold relaxEdgePath
    rw [h r (Nat.lt_succ_self r)]

theorem prinsDpPath_zero (inst : CvrpInstance) (tour : GiantTour) :
    prinsDpPath inst tour 0 = some ([], 0) := rfl

theorem prinsDpPath_succ (inst : CvrpInstance) (tour : GiantTour) (j : Nat) :
    prinsDpPath inst tour (j + 1) =
    scanPredecessorsPath inst tour (prinsDpPath inst tour) (j + 1) (j + 1) := by
  unfold prinsDpPath
  simp only [prinsDpPathTable, ite_true]
  exact scanPredecessorsPath_congr inst tour (prinsDpPathTable inst tour j) (prinsDpPath inst tour)
    (j + 1) (j + 1) (fun i hi => prinsDpPathTable_eq_prinsDpPath inst tour (by omega))

/-- Full executable Prins `Split` decoder returning the optimal CVRP route partition. -/
def prinsSplitDecode (inst : CvrpInstance) (tour : GiantTour) : Option Solution :=
  (prinsDpPath inst tour tour.length).map (fun (es, _) => pathToPartition tour es)

/-- Theorem 29: `scanPredecessors` is a lower bound on every predecessor `i < m`. -/
theorem scanPredecessors_le (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → OptCost) (j m i : Nat) (hi : i < m) :
    OptLe (scanPredecessors inst tour dpPrev j m) (relaxEdge inst tour dpPrev i j) := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [scanPredecessors]
    by_cases hik : i = k
    · subst hik
      exact optMin_le_right _ _
    · have hlt : i < k := by omega
      exact optLe_trans (optMin_le_left _ _) (ih hlt)

/-- Theorem 30: If `scanPredecessors ... m = some c`, then some predecessor `i < m`
    attains cost `c` via a valid DAG edge `(i, j)`. -/
theorem scanPredecessors_eq_some_witness (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → OptCost) (j m c : Nat)
    (h : scanPredecessors inst tour dpPrev j m = some c) :
    ∃ i < m, ∃ ci, DagEdge inst tour i j ∧ dpPrev i = some ci ∧ ci + arcCost inst tour i j = c := by
  induction m generalizing c with
  | zero => simp [scanPredecessors] at h
  | succ k ih =>
    simp only [scanPredecessors] at h
    cases hleft : scanPredecessors inst tour dpPrev j k with
    | none =>
      rw [hleft] at h
      simp only [optMin] at h
      unfold relaxEdge at h
      split at h
      · rename_i hedge
        cases hprev : dpPrev k with
        | none => simp [hprev] at h
        | some ck =>
          simp [hprev] at h
          exact ⟨k, Nat.lt_succ_self k, ck, (dagEdgeBool_eq_true_iff _ _ _ _).mp hedge, hprev, h⟩
      · simp at h
    | some c1 =>
      rw [hleft] at h
      cases hright : relaxEdge inst tour dpPrev k j with
      | none =>
        rw [hright] at h
        simp only [optMin, Option.some.injEq] at h
        subst h
        obtain ⟨i, hik, ci, hedge, hprev, hsum⟩ := ih c1 hleft
        exact ⟨i, Nat.lt_succ_of_lt hik, ci, hedge, hprev, hsum⟩
      | some c2 =>
        rw [hright] at h
        simp only [optMin, Option.some.injEq] at h
        by_cases hle : c1 ≤ c2
        · have hc : c1 = c := by unfold Nat.min at h; omega
          subst hc
          obtain ⟨i, hik, ci, hedge, hprev, hsum⟩ := ih c1 hleft
          exact ⟨i, Nat.lt_succ_of_lt hik, ci, hedge, hprev, hsum⟩
        · have hc : c2 = c := by unfold Nat.min at h; omega
          subst hc
          unfold relaxEdge at hright
          split at hright
          · rename_i hedge
            cases hprev : dpPrev k with
            | none => simp [hprev] at hright
            | some ck =>
              simp [hprev] at hright
              exact ⟨k, Nat.lt_succ_self k, ck, (dagEdgeBool_eq_true_iff _ _ _ _).mp hedge, hprev, hright⟩
          · simp at hright

/-- Helper: Any `DagPath` ending at `v` with `es ≠ []` can be split at its last edge `(i, v)`. -/
theorem dagPath_split_last {inst : CvrpInstance} {tour : GiantTour}
    {u v : Nat} {es : List (Nat × Nat)}
    (h : DagPath inst tour u v es) (hne : es ≠ []) :
    ∃ i es', DagPath inst tour u i es' ∧ DagEdge inst tour i v ∧
      es = es' ++ [(i, v)] ∧ pathCost inst tour es = pathCost inst tour es' + arcCost inst tour i v := by
  induction h with
  | nil _ _ => exact absurd rfl hne
  | cons hedge hrest ih =>
    cases hrest with
    | nil j hj =>
      refine ⟨_, [], DagPath.nil _ (Nat.le_trans (Nat.le_of_lt hedge.1) hj), hedge, by simp, ?_⟩
      simp [pathCost]
    | cons hedge2 hrest2 =>
      obtain ⟨i, es', hp, he, hlist, hcost⟩ := ih (by simp)
      refine ⟨i, (_, _) :: es', DagPath.cons hedge hp, he, by simp [hlist], ?_⟩
      simp only [pathCost] at hcost ⊢
      omega

/-- Theorem 31 (DP Optimality / Lower Bound): For EVERY valid DAG path `0 -> v`,
    `prinsDp inst tour v ≤ some (pathCost inst tour es)`. -/
theorem prinsDp_le_pathCost {inst : CvrpInstance} {tour : GiantTour}
    {v : Nat} {es : List (Nat × Nat)}
    (h : DagPath inst tour 0 v es) :
    OptLe (prinsDp inst tour v) (some (pathCost inst tour es)) := by
  induction v using Nat.strongRecOn generalizing es with
  | ind v ih =>
    cases v with
    | zero =>
      have hes : es = [] := dagPath_acyclic h
      subst hes
      rw [prinsDp_zero]
      simp [pathCost, OptLe]
    | succ k =>
      have hne : es ≠ [] := by
        intro hnil
        subst hnil
        cases h
      obtain ⟨i, es', hpath_i, hedge_i, _, hcost⟩ := dagPath_split_last h hne
      have hi_lt : i < k + 1 := hedge_i.1
      have hdp_i : OptLe (prinsDp inst tour i) (some (pathCost inst tour es')) := ih i hi_lt hpath_i
      have hscan : OptLe (prinsDp inst tour (k + 1)) (relaxEdge inst tour (prinsDp inst tour) i (k + 1)) := by
        rw [prinsDp_succ]
        exact scanPredecessors_le inst tour (prinsDp inst tour) (k + 1) (k + 1) i hi_lt
      have hrelax : OptLe (relaxEdge inst tour (prinsDp inst tour) i (k + 1)) (some (pathCost inst tour es)) := by
        unfold relaxEdge
        have hbool : dagEdgeBool inst tour i (k + 1) = true :=
          (dagEdgeBool_eq_true_iff inst tour i (k + 1)).mpr hedge_i
        rw [hbool]
        simp only [ite_true]
        cases hdpi_val : prinsDp inst tour i with
        | none =>
          rw [hdpi_val] at hdp_i
          exact False.elim hdp_i
        | some ci =>
          rw [hdpi_val] at hdp_i
          simp only [OptLe] at hdp_i
          simp only [Option.map_some, OptLe]
          omega
      exact optLe_trans hscan hrelax

/-- Theorem 32 (DP Feasibility / Achievability): Whenever `prinsDp inst tour v = some c`,
    there exists a valid DAG path `0 -> v` of exact cost `c`. -/
theorem prinsDp_eq_some_witness (inst : CvrpInstance) (tour : GiantTour)
    (v c : Nat) (h : prinsDp inst tour v = some c) :
    ∃ es, DagPath inst tour 0 v es ∧ pathCost inst tour es = c := by
  induction v using Nat.strongRecOn generalizing c with
  | ind v ih =>
    cases v with
    | zero =>
      rw [prinsDp_zero] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨[], DagPath.nil 0 (Nat.zero_le _), rfl⟩
    | succ k =>
      rw [prinsDp_succ] at h
      obtain ⟨i, hi_lt, ci, hedge, hprev, hsum⟩ :=
        scanPredecessors_eq_some_witness inst tour (prinsDp inst tour) (k + 1) (k + 1) c h
      obtain ⟨es', hpath_i, hcost_i⟩ := ih i hi_lt ci hprev
      refine ⟨es' ++ [(i, k + 1)], ?_, ?_⟩
      · exact dagPath_append hpath_i (DagPath.cons hedge (DagPath.nil (k + 1) hedge.2.1))
      · rw [pathCost_append, hcost_i]
        simp [pathCost, hsum]

/-- Theorem 33 (Path-Reconstructing DP Cost Agreement): `prinsDpPath` always agrees in cost
    with `prinsDp`. -/
theorem prinsDpPath_cost_eq (inst : CvrpInstance) (tour : GiantTour) (v : Nat) :
    (prinsDpPath inst tour v).map Prod.snd = prinsDp inst tour v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    cases v with
    | zero =>
      rw [prinsDpPath_zero, prinsDp_zero]
      rfl
    | succ k =>
      rw [prinsDpPath_succ, prinsDp_succ]
      suffices ∀ m ≤ k + 1,
          (scanPredecessorsPath inst tour (prinsDpPath inst tour) (k + 1) m).map Prod.snd =
          scanPredecessors inst tour (prinsDp inst tour) (k + 1) m from this (k + 1) (Nat.le_refl _)
      intro m hm
      induction m with
      | zero => rfl
      | succ r ihr =>
        simp only [scanPredecessorsPath, scanPredecessors]
        have hleft := ihr (Nat.le_of_succ_le hm)
        have hright : (relaxEdgePath inst tour (prinsDpPath inst tour) r (k + 1)).map Prod.snd =
            relaxEdge inst tour (prinsDp inst tour) r (k + 1) := by
          unfold relaxEdgePath relaxEdge
          split
          · have hri := ih r (by omega)
            cases hrp : prinsDpPath inst tour r with
            | none =>
              rw [hrp] at hri
              simp at hri
              rw [← hri]
              rfl
            | some pc =>
              rcases pc with ⟨p, c⟩
              rw [hrp] at hri
              simp at hri
              rw [← hri]
              rfl
          · rfl
        rw [← hleft, ← hright]
        cases scanPredecessorsPath inst tour (prinsDpPath inst tour) (k + 1) r with
        | none => rfl
        | some pc1 =>
          rcases pc1 with ⟨p1, c1⟩
          cases relaxEdgePath inst tour (prinsDpPath inst tour) r (k + 1) with
          | none => rfl
          | some pc2 =>
            rcases pc2 with ⟨p2, c2⟩
            simp only [pickBestPath, optMin, Option.map_some]
            by_cases hle : c1 ≤ c2
            · simp [hle, Nat.min_eq_left hle]
            · have hlt : c2 ≤ c1 := by omega
              simp [hle, Nat.min_eq_right hlt]

/-- Theorem 34 (Path-Reconstructing DP Validity): Every path returned by `prinsDpPath inst tour v`
    is a valid `0 -> v` DAG path whose `pathCost` equals the returned cost. -/
theorem prinsDpPath_valid (inst : CvrpInstance) (tour : GiantTour) (v : Nat)
    (es : List (Nat × Nat)) (c : Nat)
    (h : prinsDpPath inst tour v = some (es, c)) :
    DagPath inst tour 0 v es ∧ pathCost inst tour es = c := by
  induction v using Nat.strongRecOn generalizing es c with
  | ind v ih =>
    cases v with
    | zero =>
      rw [prinsDpPath_zero] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨DagPath.nil 0 (Nat.zero_le _), rfl⟩
    | succ k =>
      rw [prinsDpPath_succ] at h
      suffices ∀ m ≤ k + 1, ∀ es c,
          scanPredecessorsPath inst tour (prinsDpPath inst tour) (k + 1) m = some (es, c) →
          DagPath inst tour 0 (k + 1) es ∧ pathCost inst tour es = c from
        this (k + 1) (Nat.le_refl _) es c h
      intro m hm
      induction m with
      | zero =>
        intro _ _ h0
        simp [scanPredecessorsPath] at h0
      | succ r ihr =>
        intro es c hstep
        simp only [scanPredecessorsPath] at hstep
        cases hL : scanPredecessorsPath inst tour (prinsDpPath inst tour) (k + 1) r with
        | none =>
          rw [hL] at hstep
          simp only [pickBestPath] at hstep
          unfold relaxEdgePath at hstep
          split at hstep
          · rename_i hedge
            cases hrp : prinsDpPath inst tour r with
            | none => simp [hrp] at hstep
            | some pc =>
              rcases pc with ⟨p, cp⟩
              simp only [hrp, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              have hedge' := (dagEdgeBool_eq_true_iff _ _ _ _).mp hedge
              obtain ⟨hp, hcp⟩ := ih r (by omega) p cp hrp
              exact ⟨dagPath_append hp (DagPath.cons hedge' (DagPath.nil _ hedge'.2.1)),
                     by rw [pathCost_append, hcp]; simp [pathCost]⟩
          · simp at hstep
        | some pc1 =>
          rcases pc1 with ⟨p1, c1⟩
          rw [hL] at hstep
          cases hR : relaxEdgePath inst tour (prinsDpPath inst tour) r (k + 1) with
          | none =>
            rw [hR] at hstep
            simp only [pickBestPath, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            exact ihr (Nat.le_of_succ_le hm) p1 c1 hL
          | some pc2 =>
            rcases pc2 with ⟨p2, c2⟩
            rw [hR] at hstep
            simp only [pickBestPath] at hstep
            by_cases hle : c1 ≤ c2
            · simp only [hle, ite_true, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              exact ihr (Nat.le_of_succ_le hm) p1 c1 hL
            · simp only [hle, ite_false, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              unfold relaxEdgePath at hR
              split at hR
              · rename_i hedge
                cases hrp : prinsDpPath inst tour r with
                | none => simp [hrp] at hR
                | some pc =>
                  rcases pc with ⟨p, cp⟩
                  simp only [hrp, Option.some.injEq, Prod.mk.injEq] at hR
                  rcases hR with ⟨rfl, rfl⟩
                  have hedge' := (dagEdgeBool_eq_true_iff _ _ _ _).mp hedge
                  obtain ⟨hp, hcp⟩ := ih r (by omega) p cp hrp
                  exact ⟨dagPath_append hp (DagPath.cons hedge' (DagPath.nil _ hedge'.2.1)),
                         by rw [pathCost_append, hcp]; simp [pathCost]⟩
              · simp at hR

/-! ## Part 5: Master Equivalence Theorem (Auxiliary DAG Shortest Path = Optimal CVRP Partition) -/

/-- Theorem 35 (Master Soundness & Optimality Theorem for Prins `Split`):
    1. If `prinsDp inst tour tour.length = some optC`, then:
       - `prinsSplitDecode inst tour` returns `some P*` with `FeasiblePartition inst tour P*`
         and `solutionCost inst P* = optC`, AND
       - For EVERY feasible CVRP partition `P` of `tour`, `optC ≤ solutionCost inst P`.
    2. If `prinsDp inst tour tour.length = none`, then NO feasible CVRP partition of `tour` exists. -/
theorem prinsSplit_master_sound_and_optimal (inst : CvrpInstance) (tour : GiantTour) :
    (∀ optC, prinsDp inst tour tour.length = some optC →
      ∃ Pstar, prinsSplitDecode inst tour = some Pstar ∧
               FeasiblePartition inst tour Pstar ∧
               solutionCost inst Pstar = optC ∧
               ∀ P, FeasiblePartition inst tour P → optC ≤ solutionCost inst P) ∧
    (prinsDp inst tour tour.length = none →
      ∀ P, ¬ FeasiblePartition inst tour P) := by
  constructor
  · intro optC hdp
    have hmap := prinsDpPath_cost_eq inst tour tour.length
    rw [hdp] at hmap
    cases hpath : prinsDpPath inst tour tour.length with
    | none => simp [hpath] at hmap
    | some pc =>
      rcases pc with ⟨es, c⟩
      rw [hpath] at hmap
      simp only [Option.map_some, Option.some.injEq] at hmap
      subst hmap
      obtain ⟨hdag, hpcost⟩ := prinsDpPath_valid inst tour tour.length es c hpath
      obtain ⟨hfeas, hsolcost⟩ := dagPath_zero_to_feasiblePartition hdag
      refine ⟨pathToPartition tour es, ?_, hfeas, by rw [hsolcost, hpcost], ?_⟩
      · simp [prinsSplitDecode, hpath]
      · intro P hP
        obtain ⟨hdagP, hcostP⟩ := feasiblePartition_to_dagPath_zero hP
        have hle := prinsDp_le_pathCost hdagP
        rw [hdp, hcostP] at hle
        exact hle
  · intro hnone P hP
    obtain ⟨hdagP, _⟩ := feasiblePartition_to_dagPath_zero hP
    have hle := prinsDp_le_pathCost hdagP
    rw [hnone] at hle
    exact hle

/-- Theorem 36 (Total Feasibility Guarantee): Whenever every customer in `tour`
    individually fits in one vehicle, Prins `Split` ALWAYS succeeds and returns
    a globally optimal feasible CVRP partition. -/
theorem prinsSplit_total_of_fits (inst : CvrpInstance) (tour : GiantTour)
    (hfits : EveryCustomerFits inst tour) :
    ∃ Pstar, prinsSplitDecode inst tour = some Pstar ∧
             FeasiblePartition inst tour Pstar ∧
             ∀ P, FeasiblePartition inst tour P → solutionCost inst Pstar ≤ solutionCost inst P := by
  obtain ⟨P0, hP0⟩ := feasiblePartition_exists_of_fits inst tour hfits
  cases hdp : prinsDp inst tour tour.length with
  | none =>
    exact False.elim ((prinsSplit_master_sound_and_optimal inst tour).2 hdp P0 hP0)
  | some optC =>
    obtain ⟨Pstar, hdec, hfeas, hcost, hopt⟩ :=
      (prinsSplit_master_sound_and_optimal inst tour).1 optC hdp
    exact ⟨Pstar, hdec, hfeas, fun P hP => by rw [hcost]; exact hopt P hP⟩

/-! ## Part 6: Linear-Time O(n) Vidal (2016) HGS `Split` Prefix-Sum & Monotone-Deque Invariants -/

/-- Prefix sum of customer demands `cumDemand inst tour k = routeLoad inst (tour.take k)`. -/
def cumDemand (inst : CvrpInstance) (tour : GiantTour) (k : Nat) : Nat :=
  routeLoad inst (tour.take k)

/-- Internal chain travel cost of a non-empty customer sequence `c_1 -> c_2 -> ... -> c_m`
    (without depot departure or depot return). -/
def chainCost (inst : CvrpInstance) : Route → Nat
  | []            => 0
  | [_]           => 0
  | c1 :: c2 :: r => inst.cost c1 c2 + chainCost inst (c2 :: r)

/-- Prefix sum of consecutive inter-customer distances along the giant tour:
    `cumDist inst tour k = chainCost inst (tour.take k)`. -/
def cumDist (inst : CvrpInstance) (tour : GiantTour) (k : Nat) : Nat :=
  chainCost inst (tour.take k)

/-- Theorem 37 (O(1) Prefix-Sum Load Identity):
    `routeLoad inst (slice tour i j) = cumDemand inst tour j - cumDemand inst tour i`
    for all `i ≤ j`. -/
theorem routeLoad_slice_eq_cumDemand_sub (inst : CvrpInstance) (tour : GiantTour)
    {i j : Nat} (hij : i ≤ j) :
    routeLoad inst (slice tour i j) = cumDemand inst tour j - cumDemand inst tour i := by
  unfold cumDemand
  have htake : tour.take j = tour.take i ++ slice tour i j := by
    have h1 := slice_append tour (Nat.zero_le i) hij
    simpa [slice] using h1.symm
  rw [htake, routeLoad_append]
  omega

/-- Helper: `getLastD` on a cons list shifts the fallback element to the head. -/
theorem getLastD_cons (x a : Nat) (xs : List Nat) :
    (x :: xs).getLastD a = xs.getLastD x := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    simp [List.getLastD]

/-- Helper: `routeCostFrom` decomposes as `chainCost` plus the final return-to-depot leg. -/
theorem routeCostFrom_eq_chainCost_add_return (inst : CvrpInstance) (c : Nat) (cs : Route) :
    routeCostFrom inst c cs = chainCost inst (c :: cs) + inst.cost (cs.getLastD c) 0 := by
  induction cs generalizing c with
  | nil => simp [routeCostFrom, chainCost, List.getLastD]
  | cons c2 cs2 ih =>
    simp only [routeCostFrom, chainCost, getLastD_cons]
    rw [ih c2]
    omega

/-- Helper: `chainCost` splits across `(a :: l1) ++ (b :: l2)`. -/
theorem chainCost_append_cons (inst : CvrpInstance) (a : Nat) (l1 : Route) (b : Nat) (l2 : Route) :
    chainCost inst ((a :: l1) ++ (b :: l2)) =
    chainCost inst (a :: l1) + inst.cost (l1.getLastD a) b + chainCost inst (b :: l2) := by
  induction l1 generalizing a with
  | nil => simp [chainCost, List.getLastD]
  | cons x xs ih =>
    simp only [List.cons_append, chainCost, getLastD_cons]
    have hrec := ih x
    simp only [List.cons_append] at hrec
    omega

/-- Helper: `chainCost (tour.take j)` splits at any `i < j ≤ tour.length`. -/
theorem cumDist_split (inst : CvrpInstance) (tour : GiantTour)
    {i j : Nat} (hij : i < j) (hj : j ≤ tour.length) :
    cumDist inst tour j =
      cumDist inst tour (i + 1) + chainCost inst (slice tour i j) := by
  unfold cumDist
  have hi_lt_len : i < tour.length := Nat.lt_of_lt_of_le hij hj
  have hslice_eq : slice tour i j = tour[i] :: slice tour (i + 1) j := by
    unfold slice
    have hdrop : tour.drop i = tour[i] :: tour.drop (i + 1) := List.drop_eq_getElem_cons hi_lt_len
    rw [hdrop]
    have hsub : j - i = (j - (i + 1)) + 1 := by omega
    rw [hsub]
    rfl
  have htake_i1 : tour.take (i + 1) = tour.take i ++ [tour[i]] := by
    have h1 := slice_append tour (Nat.zero_le i) (Nat.le_succ i)
    have hs1 : slice tour i (i + 1) = [tour[i]] := by
      unfold slice
      have hdrop : tour.drop i = tour[i] :: tour.drop (i + 1) := List.drop_eq_getElem_cons hi_lt_len
      have hsub : i + 1 - i = 1 := by omega
      rw [hsub, hdrop]
      rfl
    rw [hs1] at h1
    simp only [slice, List.drop_zero, Nat.sub_zero] at h1
    exact h1.symm
  have htake_j : tour.take j = tour.take i ++ (tour[i] :: slice tour (i + 1) j) := by
    have h1 := slice_append tour (Nat.zero_le i) (Nat.le_of_lt hij)
    rw [hslice_eq] at h1
    simpa [slice] using h1.symm
  rw [htake_j, htake_i1, hslice_eq]
  cases hti : tour.take i with
  | nil => simp [chainCost]
  | cons a as =>
    rw [chainCost_append_cons, chainCost_append_cons]
    simp [chainCost, Nat.add_assoc]

/-- Theorem 38 (O(1) Vidal Prefix-Sum Arc-Cost Separation Identity):
    For every `i < j ≤ tour.length`, the auxiliary DAG arc weight separates into
    an `i`-only term (`cost 0 tour[i] - cumDist (i+1)`) and a `j`-only term
    (`cumDist j + cost tour[j-1] 0`), expressed in exact `Nat` arithmetic without underflow:
    `arcCost inst tour i j + cumDist inst tour (i + 1) =
     inst.cost 0 tour[i] + cumDist inst tour j + inst.cost tour[j - 1] 0`. -/
theorem arcCost_prefix_sum_separation (inst : CvrpInstance) (tour : GiantTour)
    {i j : Nat} (hij : i < j) (hj : j ≤ tour.length) :
    arcCost inst tour i j + cumDist inst tour (i + 1) =
    inst.cost 0 (tour[i]'(Nat.lt_of_lt_of_le hij hj)) +
    cumDist inst tour j +
    inst.cost (tour[j - 1]'(by omega)) 0 := by
  unfold arcCost
  have hi_lt_len : i < tour.length := Nat.lt_of_lt_of_le hij hj
  have hslice_eq : slice tour i j = tour[i] :: slice tour (i + 1) j := by
    unfold slice
    have hdrop : tour.drop i = tour[i] :: tour.drop (i + 1) := List.drop_eq_getElem_cons hi_lt_len
    rw [hdrop]
    have hsub : j - i = (j - (i + 1)) + 1 := by omega
    rw [hsub]
    rfl
  have hlast : (slice tour (i + 1) j).getLastD tour[i] = tour[j - 1]'(by omega) := by
    have hne : slice tour i j ≠ [] := slice_ne_nil tour hij hj
    have hlen : (slice tour i j).length = j - i := slice_length tour (i := i) hj
    have hget : (slice tour i j)[j - i - 1]'(by omega) = tour[j - 1]'(by omega) := by
      unfold slice
      rw [List.getElem_take, List.getElem_drop]
      congr 1
      omega
    have hlast_eq : (slice tour i j).getLast hne = (slice tour i j)[j - i - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    have hgetLastD : (slice tour (i + 1) j).getLastD tour[i] = (slice tour i j).getLast hne := by
      generalize htail : slice tour (i + 1) j = t
      rw [htail] at hslice_eq
      cases t with
      | nil =>
        simp [List.getLastD, hslice_eq]
      | cons x xs =>
        simp only [hslice_eq, List.getLast_cons_cons]
        clear hslice_eq hne hlen hget hlast_eq htail
        induction xs generalizing x with
        | nil => simp [List.getLastD]
        | cons y ys ih =>
          rw [getLastD_cons]
          exact ih y
    rw [hgetLastD, hlast_eq, hget]
  rw [hslice_eq, routeCost, routeCostFrom_eq_chainCost_add_return, hlast]
  have hcd := cumDist_split inst tour hij hj
  rw [hslice_eq] at hcd
  omega

/-- Theorem 39 (Monotone-Deque Front-Pop Soundness — Capacity Monotonicity):
    Because customer demands are non-negative, if predecessor `i` is capacity-infeasible
    for `j`, then `i` is capacity-infeasible for ALL future `j' ≥ j`!
    Thus popping `i` from the front of the monotone deque never discards a future feasible edge. -/
theorem deque_front_pop_sound (inst : CvrpInstance) (tour : GiantTour)
    {i j j' : Nat} (hij : i ≤ j) (hjj' : j ≤ j')
    (hinfeas : inst.capacity < routeLoad inst (slice tour i j)) :
    inst.capacity < routeLoad inst (slice tour i j') := by
  have hsplit := slice_append tour hij hjj'
  rw [← hsplit, routeLoad_append]
  omega

/-- Theorem 40 (Capacity Monotonicity in Predecessor Index `i`):
    If `i1 ≤ i2 ≤ j` and `(i1, j)` is capacity-feasible, then `(i2, j)` is ALSO capacity-feasible. -/
theorem capacity_monotone_in_pred (inst : CvrpInstance) (tour : GiantTour)
    {i1 i2 j : Nat} (h12 : i1 ≤ i2) (h2j : i2 ≤ j)
    (hfeas1 : routeLoad inst (slice tour i1 j) ≤ inst.capacity) :
    routeLoad inst (slice tour i2 j) ≤ inst.capacity := by
  have hsplit := slice_append tour h12 h2j
  rw [← hsplit, routeLoad_append] at hfeas1
  omega

/-- Vidal dominance predicate: predecessor `i2` dominates earlier predecessor `i1`
    (`i1 < i2`) when `V[i2] + cost(0, T[i2]) - cumDist[i2+1] ≤ V[i1] + cost(0, T[i1]) - cumDist[i1+1]`,
    written cleanly in subtraction-free `Nat` form. -/
def VidalDominates (inst : CvrpInstance) (tour : GiantTour)
    (V : Nat → Nat) (i1 i2 : Nat)
    (h1 : i1 < tour.length) (h2 : i2 < tour.length) : Prop :=
  V i2 + inst.cost 0 (tour[i2]'h2) + cumDist inst tour (i1 + 1) ≤
  V i1 + inst.cost 0 (tour[i1]'h1) + cumDist inst tour (i2 + 1)

/-- Theorem 41 (Monotone-Deque Back-Pop Soundness — Vidal Dominance Pruning):
    If `i1 < i2` and `VidalDominates inst tour V i1 i2`, then for EVERY future index `j > i2`
    where `(i1, j)` is a feasible DAG edge:
    1. `(i2, j)` is ALSO a feasible DAG edge, AND
    2. `V i2 + arcCost inst tour i2 j ≤ V i1 + arcCost inst tour i1 j`.
    Hence popping `i1` from the back of the monotone deque preserves exact shortest-path optimality! -/
theorem deque_back_pop_dominance_sound (inst : CvrpInstance) (tour : GiantTour)
    (V : Nat → Nat) {i1 i2 j : Nat}
    (h12 : i1 < i2) (h2j : i2 < j) (hj : j ≤ tour.length)
    (hdom : VidalDominates inst tour V i1 i2
      (Nat.lt_trans h12 (Nat.lt_of_lt_of_le h2j hj))
      (Nat.lt_of_lt_of_le h2j hj))
    (hedge1 : DagEdge inst tour i1 j) :
    DagEdge inst tour i2 j ∧
    V i2 + arcCost inst tour i2 j ≤ V i1 + arcCost inst tour i1 j := by
  have hedge2 : DagEdge inst tour i2 j :=
    ⟨h2j, hj, capacity_monotone_in_pred inst tour (Nat.le_of_lt h12) (Nat.le_of_lt h2j) hedge1.2.2⟩
  have hsep1 := arcCost_prefix_sum_separation inst tour (Nat.lt_trans h12 h2j) hj
  have hsep2 := arcCost_prefix_sum_separation inst tour h2j hj
  unfold VidalDominates at hdom
  exact ⟨hedge2, by omega⟩

/-- Executable linear-time Vidal monotone-deque DP (`vidalLinearSplitCost`):
    Maintains a deque of candidate predecessors in strictly increasing index order
    with strictly increasing potential `f(i) = V[i] + cost(0, T[i]) - cumDist[i+1]`.
    Each index `0 .. n-1` is pushed once and popped at most once (`O(n)` total work). -/
def popFrontInfeasible (inst : CvrpInstance) (tour : GiantTour) (j : Nat) :
    List Nat → List Nat
  | []      => []
  | i :: is =>
    if decide (routeLoad inst (slice tour i j) ≤ inst.capacity) then
      i :: is
    else
      popFrontInfeasible inst tour j is

def dominatesBool (inst : CvrpInstance) (tour : GiantTour)
    (V : Nat → Nat) (i1 i2 : Nat) : Bool :=
  match tour[i1]?, tour[i2]? with
  | some c1, some c2 =>
    decide (V i2 + inst.cost 0 c2 + cumDist inst tour (i1 + 1) ≤
            V i1 + inst.cost 0 c1 + cumDist inst tour (i2 + 1))
  | _, _ => false

def popBackDominatedRev (inst : CvrpInstance) (tour : GiantTour)
    (V : Nat → Nat) (iNew : Nat) : List Nat → List Nat
  | []      => []
  | i :: is =>
    if dominatesBool inst tour V i iNew then
      popBackDominatedRev inst tour V iNew is
    else
      i :: is

def pushBackDominated (inst : CvrpInstance) (tour : GiantTour)
    (V : Nat → Nat) (dq : List Nat) (iNew : Nat) : List Nat :=
  (iNew :: popBackDominatedRev inst tour V iNew dq.reverse).reverse

/-- Step `j` (`1 ≤ j ≤ tour.length`) of Vidal's linear-time monotone-deque Split,
    returning updated `(V_table, deque)` when every customer fits. -/
def vidalLinearStep (inst : CvrpInstance) (tour : GiantTour)
    (state : (Nat → Nat) × List Nat) (j : Nat) : (Nat → Nat) × List Nat :=
  let (V, dq0) := state
  let dq1 := popFrontInfeasible inst tour j dq0
  let bestVal :=
    match dq1 with
    | []     => 0
    | i :: _ => V i + arcCost inst tour i j
  let V' := fun k => if k = j then bestVal else V k
  let dq2 := if j < tour.length then pushBackDominated inst tour V' dq1 j else dq1
  (V', dq2)

/-- Executable Vidal O(n) Split returning optimal CVRP tour cost. -/
def vidalLinearSplitCost (inst : CvrpInstance) (tour : GiantTour) : Nat :=
  let initV : Nat → Nat := fun _ => 0
  let initDq : List Nat := if 0 < tour.length then [0] else []
  let finalState := (List.range tour.length).foldl
    (fun st idx => vidalLinearStep inst tour st (idx + 1))
    (initV, initDq)
  finalState.1 tour.length

/-! ## Part 7: Negative-Control Refutation Theorems (`¬ ...`, Buggy Variants Fail) -/

/-- Buggy Variant 1: Greedy first-fit packing along the giant tour (packs as many
    customers as possible into the current route before returning to depot). -/
def greedySplitAux (inst : CvrpInstance) (cur : Route) (curLoad : Nat) :
    GiantTour → Solution
  | [] => if cur.isEmpty then [] else [cur]
  | c :: cs =>
    if curLoad + inst.demand c ≤ inst.capacity then
      greedySplitAux inst (cur ++ [c]) (curLoad + inst.demand c) cs
    else
      cur :: greedySplitAux inst [c] (inst.demand c) cs

def greedySplit (inst : CvrpInstance) (tour : GiantTour) : Solution :=
  greedySplitAux inst [] 0 tour

/-- Concrete 3-customer counterexample where greedy packing is strictly suboptimal:
    Capacity = 4, demands = [2, 2, 2], depot = 0.
    Customer 1 is near depot (cost 0<->1 = 1); customers 2 and 3 are far from depot
    (cost 0<->2 = 10, 0<->3 = 10) but adjacent to each other (cost 2<->3 = 1),
    while cost 1<->2 = 10.
    - Greedy packs `[1, 2]` (cost 1 + 10 + 10 = 21) and `[3]` (cost 10 + 10 = 20) => total 41.
    - Prins Split packs `[1]` (cost 1 + 1 = 2) and `[2, 3]` (cost 10 + 1 + 10 = 21) => total 23. -/
def counterexGreedyInst : CvrpInstance where
  capacity := 4
  demand
    | 1 => 2
    | 2 => 2
    | 3 => 2
    | _ => 0
  cost u v :=
    match u, v with
    | 0, 1 | 1, 0 => 1
    | 0, 2 | 2, 0 => 10
    | 0, 3 | 3, 0 => 10
    | 1, 2 | 2, 1 => 10
    | 2, 3 | 3, 2 => 1
    | _, _        => 10

def counterexGreedyTour : GiantTour := [1, 2, 3]

/-- Theorem 42 (Negative Control 1): Greedy first-fit packing is NOT optimal for CVRP giant-tour splitting. -/
theorem refutation_greedy_not_optimal :
    ¬ (∀ inst tour, EveryCustomerFits inst tour →
        ∀ P, FeasiblePartition inst tour P →
          solutionCost inst (greedySplit inst tour) ≤ solutionCost inst P) := by
  intro hall
  have hfits : EveryCustomerFits counterexGreedyInst counterexGreedyTour := by
    intro c hc
    simp [counterexGreedyTour] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hP : FeasiblePartition counterexGreedyInst counterexGreedyTour [[1], [2, 3]] := by
    exact (isFeasiblePartition_eq_true_iff _ _ _).mp (by decide)
  have hle := hall counterexGreedyInst counterexGreedyTour hfits [[1], [2, 3]] hP
  have hgt : solutionCost counterexGreedyInst [[1], [2, 3]] <
             solutionCost counterexGreedyInst (greedySplit counterexGreedyInst counterexGreedyTour) := by
    decide
  omega

/-- Buggy Variant 2: Unconstrained split (forgets capacity check, puts whole tour in one route). -/
def unconstrainedSplit (tour : GiantTour) : Solution :=
  if tour.isEmpty then [] else [tour]

/-- Theorem 43 (Negative Control 2): Omitting the capacity check violates CVRP feasibility. -/
theorem refutation_unconstrained_infeasible :
    ¬ (∀ inst tour, EveryCustomerFits inst tour →
        FeasiblePartition inst tour (unconstrainedSplit tour)) := by
  intro hall
  have hfits : EveryCustomerFits counterexGreedyInst counterexGreedyTour := by
    intro c hc
    simp [counterexGreedyTour] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hfeas := hall counterexGreedyInst counterexGreedyTour hfits
  have hcap : routeLoad counterexGreedyInst counterexGreedyTour ≤ counterexGreedyInst.capacity :=
    hfeas.2.2 counterexGreedyTour (by simp [unconstrainedSplit, counterexGreedyTour])
  have hviol : counterexGreedyInst.capacity < routeLoad counterexGreedyInst counterexGreedyTour := by
    decide
  omega

/-- Buggy Variant 3: Off-by-one capacity guard (`routeLoad < capacity` instead of `≤`). -/
def buggyStrictCapEdgeBool (inst : CvrpInstance) (tour : GiantTour) (i j : Nat) : Bool :=
  decide (i < j) && decide (j ≤ tour.length) &&
  decide (routeLoad inst (slice tour i j) < inst.capacity)

def buggyStrictCapRelax (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → OptCost) (i j : Nat) : OptCost :=
  if buggyStrictCapEdgeBool inst tour i j then
    (dpPrev i).map (· + arcCost inst tour i j)
  else
    none

def buggyStrictCapScan (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → OptCost) (j : Nat) : Nat → OptCost
  | 0     => none
  | m + 1 => optMin (buggyStrictCapScan inst tour dpPrev j m) (buggyStrictCapRelax inst tour dpPrev m j)

def buggyStrictCapDpTable (inst : CvrpInstance) (tour : GiantTour) : Nat → (Nat → OptCost)
  | 0     => fun i => if i = 0 then some 0 else none
  | j + 1 =>
    let prev := buggyStrictCapDpTable inst tour j
    let val := buggyStrictCapScan inst tour prev (j + 1) (j + 1)
    fun i => if i = j + 1 then val else prev i

def buggyStrictCapDp (inst : CvrpInstance) (tour : GiantTour) (j : Nat) : OptCost :=
  buggyStrictCapDpTable inst tour j j

/-- Theorem 44 (Negative Control 3): Off-by-one strict capacity check `<` rejects a valid
    optimal full-truckload route (`demand = capacity`) and fails to match Prins `Split`. -/
theorem refutation_strict_cap_off_by_one :
    ¬ (∀ inst tour, buggyStrictCapDp inst tour tour.length = prinsDp inst tour tour.length) := by
  intro hall
  have h := hall counterexGreedyInst counterexGreedyTour
  have hne : buggyStrictCapDp counterexGreedyInst counterexGreedyTour counterexGreedyTour.length ≠
             prinsDp counterexGreedyInst counterexGreedyTour counterexGreedyTour.length := by
    decide
  exact hne h

/-- Theorem 45 (Negative Control 4): Naive deque dominance comparing only `V[i2] ≤ V[i1]`
    (forgetting the `cost(0, T[i]) - cumDist[i+1]` offset in Vidal's dominance criterion) is UNSOUND. -/
theorem refutation_naive_deque_dominance_unsound :
    ¬ (∀ (inst : CvrpInstance) (tour : GiantTour) (V : Nat → Nat) (i1 i2 j : Nat),
        i1 < i2 → i2 < j → j ≤ tour.length →
        V i2 ≤ V i1 →
        V i2 + arcCost inst tour i2 j ≤ V i1 + arcCost inst tour i1 j) := by
  intro hall
  let badInst : CvrpInstance := {
    capacity := 10
    demand := fun _ => 1
    cost := fun u v =>
      match u, v with
      | 0, 1 => 1
      | 1, 2 => 1
      | 0, 2 => 20
      | 2, 0 => 1
      | _, _ => 1
  }
  let badTour : GiantTour := [1, 2]
  have h := hall badInst badTour (fun _ => 0) 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have hgt : 0 + arcCost badInst badTour 0 2 < 0 + arcCost badInst badTour 1 2 := by decide
  omega

/-- Buggy Variant 5: Omitting the depot return leg `cost(T[j-1], 0)` from auxiliary DAG arc weights. -/
def buggyNoReturnArcCost (inst : CvrpInstance) (tour : GiantTour) (i j : Nat) : Nat :=
  match slice tour i j with
  | []      => 0
  | c :: cs => inst.cost 0 c + chainCost inst (c :: cs)

def buggyNoReturnRelax (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → OptCost) (i j : Nat) : OptCost :=
  if dagEdgeBool inst tour i j then
    (dpPrev i).map (· + buggyNoReturnArcCost inst tour i j)
  else
    none

def buggyNoReturnScan (inst : CvrpInstance) (tour : GiantTour)
    (dpPrev : Nat → OptCost) (j : Nat) : Nat → OptCost
  | 0     => none
  | m + 1 => optMin (buggyNoReturnScan inst tour dpPrev j m) (buggyNoReturnRelax inst tour dpPrev m j)

def buggyNoReturnDpTable (inst : CvrpInstance) (tour : GiantTour) : Nat → (Nat → OptCost)
  | 0     => fun i => if i = 0 then some 0 else none
  | j + 1 =>
    let prev := buggyNoReturnDpTable inst tour j
    let val := buggyNoReturnScan inst tour prev (j + 1) (j + 1)
    fun i => if i = j + 1 then val else prev i

def buggyNoReturnDp (inst : CvrpInstance) (tour : GiantTour) (j : Nat) : OptCost :=
  buggyNoReturnDpTable inst tour j j

/-- Theorem 46 (Negative Control 5): Dropping the return-to-depot leg from DAG arc weights
    disagrees with the true optimal CVRP partition cost. -/
theorem refutation_missing_depot_return :
    ¬ (∀ inst tour, buggyNoReturnDp inst tour tour.length = prinsDp inst tour tour.length) := by
  intro hall
  have h := hall counterexGreedyInst counterexGreedyTour
  have hne : buggyNoReturnDp counterexGreedyInst counterexGreedyTour counterexGreedyTour.length ≠
             prinsDp counterexGreedyInst counterexGreedyTour counterexGreedyTour.length := by
    decide
  exact hne h

/-! ## Part 8: Executable `rfl` / `decide` Witnesses -/

/-- A 4-customer CVRP benchmark instance for executable Prins Split witnesses. -/
def benchInst4 : CvrpInstance where
  capacity := 5
  demand
    | 1 => 2
    | 2 => 3
    | 3 => 2
    | 4 => 3
    | _ => 0
  cost u v :=
    match u, v with
    | 0, 1 | 1, 0 => 3
    | 0, 2 | 2, 0 => 4
    | 0, 3 | 3, 0 => 6
    | 0, 4 | 4, 0 => 5
    | 1, 2 | 2, 1 => 2
    | 2, 3 | 3, 2 => 8
    | 3, 4 | 4, 3 => 2
    | _, _        => 10

def benchTour4 : GiantTour := [1, 2, 3, 4]

/-- Witness 1: Prins `Split` DP computes exact optimal cost `22` on the 4-customer instance
    (`[1, 2]` costs 3+2+4=9; `[3, 4]` costs 6+2+5=13; total = 22). -/
theorem witness_prinsDp_bench4 :
    prinsDp benchInst4 benchTour4 benchTour4.length = some 22 := rfl

/-- Witness 2: Path-reconstructing Prins `Split` decodes the exact optimal partition `[[1, 2], [3, 4]]`. -/
theorem witness_prinsSplitDecode_bench4 :
    prinsSplitDecode benchInst4 benchTour4 = some [[1, 2], [3, 4]] := rfl

/-- Witness 3: The decoded optimal partition passes the decidable `FeasiblePartition` checker. -/
theorem witness_decoded_feasible_bench4 :
    isFeasiblePartition benchInst4 benchTour4 [[1, 2], [3, 4]] = true := by decide

/-- Witness 4: Vidal linear-time monotone-deque `Split` matches full Prins `Split` DP (`22`)
    on `benchInst4` and (`23`) on `counterexGreedyInst`. -/
theorem witness_vidal_linear_matches_dp :
    vidalLinearSplitCost benchInst4 benchTour4 = 22 ∧
    vidalLinearSplitCost counterexGreedyInst counterexGreedyTour = 23 := by
  exact ⟨rfl, rfl⟩

/-- Witness 5: Greedy packing gives cost `41` vs Prins `Split` optimal cost `23` on `counterexGreedyInst`. -/
theorem witness_greedy_vs_prins :
    solutionCost counterexGreedyInst (greedySplit counterexGreedyInst counterexGreedyTour) = 41 ∧
    prinsDp counterexGreedyInst counterexGreedyTour counterexGreedyTour.length = some 23 := by
  exact ⟨rfl, rfl⟩

/-- Witness 6: Infeasible instance (customer demand `6 > capacity 5`) is cleanly rejected with `none`. -/
def infeasibleInst : CvrpInstance where
  capacity := 5
  demand
    | 1 => 6
    | _ => 1
  cost _ _ := 1

theorem witness_infeasible_returns_none :
    prinsDp infeasibleInst [1] 1 = none ∧ prinsSplitDecode infeasibleInst [1] = none := by
  exact ⟨rfl, rfl⟩

end ZedVerify.VrooomHgsPrinsSplitOptimalDpSound
