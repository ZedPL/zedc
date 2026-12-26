/-
  Wave 94 — Kintex-7 Static Timing Analysis (STA) Topological Slack & Criticality Monotonicity
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Kintex7StaTopologicalSlackSound.lean

  Standalone zero-trust Lean 4.36 formalization (Init only, no Mathlib) proving
  the soundness, completeness, and criticality monotonicity of topological Static
  Timing Analysis (STA) over weighted combinational timing DAGs for Kintex-7:

    1. Kintex-7 Timing Primitives & Weighted Timing DAG:
       Speed-grade delay primitives (`K7TimingCell`), weighted directed edges,
       `TimingDag` with launch/capture endpoints and clock period, plus
       `TopoOrdered`, `NonNegWeights`, and `ValidEndpoints`.
    2. Extended Integer Semilattices (`Option Int`):
       Exact upper-bound, lower-bound, witness-extraction, and pointwise
       monotonicity laws for `optMax` (-∞) and `optMin` (+∞) over `List.foldl`.
    3. Weighted DAG Path Semantics & Strict Acyclicity:
       Inductive `DagPath g u v d`, concatenation (`append`/`snoc`), topological
       order monotonicity (`u ≤ v`, strict `u < v` on non-empty paths),
       acyclicity (`no_cycle_of_topo`), and `AllPathsWithinPeriod g`.
    4. Executable Topological Forward Arrival Time & Backward Required Time:
       Fuel-stabilized topological DP (`arrivalTime` forward, `requiredTime`
       backward) with exact fixed-point equations, proved both sound
       (`arrivalTime_ge_of_path`, `requiredTime_le_of_path`) and tight
       (`arrivalTime_achievable`, `requiredTime_achievable`).
    5. Slack, WNS, and Main Closure Equivalence (`slack ≥ 0 ↔ ∀ path, delay ≤ T`):
       - `nodeSlack_bounds_and_achieves_path_through`
       - `all_node_slacks_nonneg_iff_all_paths_within_period`
       - `capture_slacks_nonneg_iff_all_paths_within_period`
       - `launch_slacks_nonneg_iff_all_paths_within_period`
       - `wns_nonneg_iff_all_paths_within_period`
       - `timingClosedBool_eq_true_iff_all_paths_within_period`
    6. Criticality Monotonicity:
       - Edge-weight perturbation monotonicity (`arrivalTime_mono_weights`,
         `requiredTime_antimono_weights`, `nodeSlack_antimono_weights`,
         `edgeSlack_antimono_weights`, `wns_antimono_weights`,
         `isCritical_mono_weights`, `criticalityDeficit_mono_weights`).
       - Clock-period scaling monotonicity (`nodeSlack_shift_clockPeriod`,
         `isCritical_mono_tighter_clockPeriod`, `timingClosed_mono_clockPeriod`).
       - Edge-addition / subgraph monotonicity (`arrivalTime_mono_edges`,
         `requiredTime_antimono_edges`, `nodeSlack_antimono_edges`,
         `isCritical_mono_edges`).
       - Critical-edge substructure (`edgeSlack_ge_nodeSlack_src`,
         `edgeSlack_ge_nodeSlack_dst`, `critical_edge_implies_critical_endpoints`).
    7. Kintex-7 Effective Clock Budget, Concrete Executable Witnesses &
       Fail-Closed Negative Controls.

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/Kintex7StaTopologicalSlackSound.lean
-/

namespace ZedVerify.Kintex7StaTopologicalSlackSound

/-! ## Section 1: Kintex-7 Timing Primitives & Weighted Timing DAG -/

/-- Representative Xilinx 7-series (Kintex-7 -1 speed grade) combinational and
    sequential timing arc classes modeled by Zed's OpenXC7 STA engine. -/
inductive K7TimingCell where
  | fdreCkQ          -- Flip-flop clock-to-Q launch delay
  | lut6             -- 6-input LUT combinational delay
  | carry4           -- Fast carry chain 4-bit propagation
  | muxf7            -- Slice F7 mux delay
  | muxf8            -- Slice F8 mux delay
  | dsp48e1          -- DSP48E1 multiplier/accumulator combinational path
  | bram18           -- RAMB18E1 read-to-output delay
  | netInterconnect  -- Programmable interconnect routing hop
  deriving DecidableEq, Repr

/-- Nominal picosecond delay table for Kintex-7 -1 timing arcs. -/
def k7CellDelayPs : K7TimingCell → Int
  | .fdreCkQ         => 456
  | .lut6            => 124
  | .carry4          => 114
  | .muxf7           => 218
  | .muxf8           => 296
  | .dsp48e1         => 1840
  | .bram18          => 2150
  | .netInterconnect => 320

theorem k7CellDelayPs_nonneg (c : K7TimingCell) : 0 ≤ k7CellDelayPs c := by
  cases c <;> decide

/-- Kintex-7 clock constraint parameters (all in picoseconds). -/
structure K7ClockConstraint where
  periodPs      : Int
  setupPs       : Int
  uncertaintyPs : Int
  skewPs        : Int
  deriving DecidableEq, Repr

/-- Effective capture budget available to combinational data paths:
    `T_eff = T_clk - T_setup - T_uncert + T_skew`. -/
def K7ClockConstraint.effectivePeriod (c : K7ClockConstraint) : Int :=
  c.periodPs - c.setupPs - c.uncertaintyPs + c.skewPs

/-- A directed weighted timing arc `src → dst` with delay `weight` (ps). -/
structure WeightedEdge where
  src    : Nat
  dst    : Nat
  weight : Int
  deriving DecidableEq, Repr

/-- A weighted timing DAG with numbered nodes `0 .. numNodes - 1`, directed
    weighted arcs, launch startpoints, capture endpoints, and clock period. -/
structure TimingDag where
  numNodes     : Nat
  edges        : List WeightedEdge
  launchNodes  : List Nat
  captureNodes : List Nat
  clockPeriod  : Int
  deriving DecidableEq, Repr

/-- Topological ordering invariant: every edge strictly increases node index
    and stays within `0 .. numNodes - 1`. -/
def TopoOrdered (g : TimingDag) : Prop :=
  ∀ e ∈ g.edges, e.src < e.dst ∧ e.dst < g.numNodes

/-- Non-negative arc delay invariant. -/
def NonNegWeights (g : TimingDag) : Prop :=
  ∀ e ∈ g.edges, 0 ≤ e.weight

/-- All declared launch and capture nodes are valid node indices. -/
def ValidEndpoints (g : TimingDag) : Prop :=
  (∀ s ∈ g.launchNodes, s < g.numNodes) ∧
  (∀ t ∈ g.captureNodes, t < g.numNodes)

/-! ## Section 2: Extended Integer Semilattices (`Option Int`) & Pairwise List Relation -/

/-- Self-contained pairwise list relation (Init-only replacement for `List.Forall₂`). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β}
      (hab : R a b) (hrest : ListRel R as bs) :
      ListRel R (a :: as) (b :: bs)

theorem ListRel.imp {α β : Type} {R S : α → β → Prop}
    (h : ∀ a b, R a b → S a b) {as : List α} {bs : List β}
    (hrel : ListRel R as bs) : ListRel S as bs := by
  induction hrel with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel.cons (h _ _ hab) ih

theorem ListRel.flip {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (hrel : ListRel R as bs) : ListRel (fun b a => R a b) bs as := by
  induction hrel with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel.cons hab ih

theorem ListRel.refl {α : Type} {R : α → α → Prop}
    (h : ∀ a, R a a) (xs : List α) : ListRel R xs xs := by
  induction xs with
  | nil => exact ListRel.nil
  | cons x _ ih => exact ListRel.cons (h x) ih

/-- Maximum in `Option Int` where `none` represents `-∞`. -/
def optMax : Option Int → Option Int → Option Int
  | none, y => y
  | x, none => x
  | some a, some b => some (if a ≥ b then a else b)

/-- Minimum in `Option Int` where `none` represents `+∞`. -/
def optMin : Option Int → Option Int → Option Int
  | none, y => y
  | x, none => x
  | some a, some b => some (if a ≤ b then a else b)

/-- Order on `Option Int` with `none = -∞` (`x ≤_max y`). -/
def OptLeMax : Option Int → Option Int → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a ≤ b

/-- Order on `Option Int` with `none = +∞` (`x ≤_min y`). -/
def OptLeMin : Option Int → Option Int → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

theorem OptLeMax.refl (x : Option Int) : OptLeMax x x := by
  cases x with
  | none => trivial
  | some a => exact Int.le_refl a

theorem OptLeMax.trans {x y z : Option Int} (h1 : OptLeMax x y) (h2 : OptLeMax y z) :
    OptLeMax x z := by
  cases x <;> cases y <;> cases z <;> simp [OptLeMax] at h1 h2 ⊢
  omega

theorem OptLeMin.refl (x : Option Int) : OptLeMin x x := by
  cases x with
  | none => trivial
  | some a => exact Int.le_refl a

theorem OptLeMin.trans {x y z : Option Int} (h1 : OptLeMin x y) (h2 : OptLeMin y z) :
    OptLeMin x z := by
  cases x <;> cases y <;> cases z <;> simp [OptLeMin] at h1 h2 ⊢
  omega

theorem optMax_none_right (x : Option Int) : optMax x none = x := by
  cases x <;> rfl

theorem optMin_none_right (x : Option Int) : optMin x none = x := by
  cases x <;> rfl

theorem optMax_le_left (x y : Option Int) : OptLeMax x (optMax x y) := by
  cases x <;> cases y <;> simp [optMax, OptLeMax]
  split <;> omega

theorem optMax_le_right (x y : Option Int) : OptLeMax y (optMax x y) := by
  cases x <;> cases y <;> simp [optMax, OptLeMax]
  split <;> omega

theorem optMax_lub {x y z : Option Int} (hx : OptLeMax x z) (hy : OptLeMax y z) :
    OptLeMax (optMax x y) z := by
  cases x <;> cases y <;> cases z <;> simp [optMax, OptLeMax] at hx hy ⊢
  · exact hy
  · exact hx
  · split <;> omega

theorem optMax_mono {x₁ x₂ y₁ y₂ : Option Int}
    (hx : OptLeMax x₁ x₂) (hy : OptLeMax y₁ y₂) :
    OptLeMax (optMax x₁ y₁) (optMax x₂ y₂) :=
  optMax_lub
    (OptLeMax.trans hx (optMax_le_left x₂ y₂))
    (OptLeMax.trans hy (optMax_le_right x₂ y₂))

theorem optMax_eq_some_cases {x y : Option Int} {v : Int}
    (h : optMax x y = some v) : x = some v ∨ y = some v := by
  cases x <;> cases y <;> simp [optMax] at h
  · exact Or.inr (congrArg some h)
  · exact Or.inl (congrArg some h)
  · split at h
    · exact Or.inl (congrArg some h)
    · exact Or.inr (congrArg some h)

theorem optMin_left_le (x y : Option Int) : OptLeMin (optMin x y) x := by
  cases x <;> cases y <;> simp [optMin, OptLeMin]
  split <;> omega

theorem optMin_right_le (x y : Option Int) : OptLeMin (optMin x y) y := by
  cases x <;> cases y <;> simp [optMin, OptLeMin]
  split <;> omega

theorem optMin_glb {x y z : Option Int} (hx : OptLeMin z x) (hy : OptLeMin z y) :
    OptLeMin z (optMin x y) := by
  cases x <;> cases y <;> cases z <;> simp [optMin, OptLeMin] at hx hy ⊢
  · exact hy
  · exact hx
  · split <;> omega

theorem optMin_mono {x₁ x₂ y₁ y₂ : Option Int}
    (hx : OptLeMin x₁ x₂) (hy : OptLeMin y₁ y₂) :
    OptLeMin (optMin x₁ y₁) (optMin x₂ y₂) :=
  optMin_glb
    (OptLeMin.trans (optMin_left_le x₁ y₁) hx)
    (OptLeMin.trans (optMin_right_le x₁ y₁) hy)

theorem optMin_eq_some_cases {x y : Option Int} {v : Int}
    (h : optMin x y = some v) : x = some v ∨ y = some v := by
  cases x <;> cases y <;> simp [optMin] at h
  · exact Or.inr (congrArg some h)
  · exact Or.inl (congrArg some h)
  · split at h
    · exact Or.inl (congrArg some h)
    · exact Or.inr (congrArg some h)

/-- Fold maximum over a list using `optMax`. -/
def foldOptMax {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α) : Option Int :=
  xs.foldl (fun acc x => optMax acc (f x)) init

/-- Fold minimum over a list using `optMin`. -/
def foldOptMin {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α) : Option Int :=
  xs.foldl (fun acc x => optMin acc (f x)) init

theorem foldOptMax_const_none {α : Type} (init : Option Int) (xs : List α) :
    foldOptMax (fun _ => none) init xs = init := by
  induction xs generalizing init with
  | nil => rfl
  | cons _ ys ih =>
    simp only [foldOptMax, List.foldl]
    rw [optMax_none_right]
    exact ih init

theorem foldOptMin_const_none {α : Type} (init : Option Int) (xs : List α) :
    foldOptMin (fun _ => none) init xs = init := by
  induction xs generalizing init with
  | nil => rfl
  | cons _ ys ih =>
    simp only [foldOptMin, List.foldl]
    rw [optMin_none_right]
    exact ih init

theorem foldOptMax_ge_init {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α) :
    OptLeMax init (foldOptMax f init xs) := by
  induction xs generalizing init with
  | nil => exact OptLeMax.refl init
  | cons x xs ih =>
    simp only [foldOptMax, List.foldl]
    exact OptLeMax.trans (optMax_le_left init (f x)) (ih (optMax init (f x)))

theorem foldOptMax_ge_elem {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α)
    {x : α} (hx : x ∈ xs) : OptLeMax (f x) (foldOptMax f init xs) := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [foldOptMax, List.foldl]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact OptLeMax.trans (optMax_le_right init (f x)) (foldOptMax_ge_init f (optMax init (f x)) ys)
    · exact ih (optMax init (f y)) hmem

theorem foldOptMax_lub {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α)
    (bound : Option Int) (hinit : OptLeMax init bound)
    (helems : ∀ x ∈ xs, OptLeMax (f x) bound) :
    OptLeMax (foldOptMax f init xs) bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
    simp only [foldOptMax, List.foldl]
    apply ih
    · exact optMax_lub hinit (helems y (List.mem_cons_self ..))
    · intro x hx
      exact helems x (List.mem_cons_of_mem y hx)

theorem foldOptMax_witness {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α)
    {v : Int} (h : foldOptMax f init xs = some v) :
    init = some v ∨ ∃ x ∈ xs, f x = some v := by
  induction xs generalizing init with
  | nil => exact Or.inl h
  | cons y ys ih =>
    simp only [foldOptMax, List.foldl] at h
    rcases ih (optMax init (f y)) h with hacc | ⟨x, hx, hfx⟩
    · rcases optMax_eq_some_cases hacc with hinit | hfy
      · exact Or.inl hinit
      · exact Or.inr ⟨y, List.mem_cons_self .., hfy⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, hfx⟩

theorem foldOptMax_mono_zip {α β : Type} (f : α → Option Int) (g : β → Option Int)
    (init₁ init₂ : Option Int) (xs : List α) (ys : List β)
    (hinit : OptLeMax init₁ init₂)
    (hrel : ListRel (fun x y => OptLeMax (f x) (g y)) xs ys) :
    OptLeMax (foldOptMax f init₁ xs) (foldOptMax g init₂ ys) := by
  induction hrel generalizing init₁ init₂ with
  | nil => exact hinit
  | cons hxy _ ih =>
    simp only [foldOptMax, List.foldl]
    exact ih (optMax init₁ (f _)) (optMax init₂ (g _)) (optMax_mono hinit hxy)

theorem foldOptMax_congr {α : Type} (f g : α → Option Int) (init : Option Int) (xs : List α)
    (hfg : ∀ x ∈ xs, f x = g x) :
    foldOptMax f init xs = foldOptMax g init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons y ys ih =>
    simp only [foldOptMax, List.foldl]
    rw [hfg y (List.mem_cons_self ..)]
    apply ih
    intro x hx
    exact hfg x (List.mem_cons_of_mem y hx)

theorem foldOptMin_le_init {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α) :
    OptLeMin (foldOptMin f init xs) init := by
  induction xs generalizing init with
  | nil => exact OptLeMin.refl init
  | cons x xs ih =>
    simp only [foldOptMin, List.foldl]
    exact OptLeMin.trans (ih (optMin init (f x))) (optMin_left_le init (f x))

theorem foldOptMin_le_elem {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α)
    {x : α} (hx : x ∈ xs) : OptLeMin (foldOptMin f init xs) (f x) := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [foldOptMin, List.foldl]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact OptLeMin.trans (foldOptMin_le_init f (optMin init (f x)) ys) (optMin_right_le init (f x))
    · exact ih (optMin init (f y)) hmem

theorem foldOptMin_glb {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α)
    (bound : Option Int) (hinit : OptLeMin bound init)
    (helems : ∀ x ∈ xs, OptLeMin bound (f x)) :
    OptLeMin bound (foldOptMin f init xs) := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
    simp only [foldOptMin, List.foldl]
    apply ih
    · exact optMin_glb hinit (helems y (List.mem_cons_self ..))
    · intro x hx
      exact helems x (List.mem_cons_of_mem y hx)

theorem foldOptMin_witness {α : Type} (f : α → Option Int) (init : Option Int) (xs : List α)
    {v : Int} (h : foldOptMin f init xs = some v) :
    init = some v ∨ ∃ x ∈ xs, f x = some v := by
  induction xs generalizing init with
  | nil => exact Or.inl h
  | cons y ys ih =>
    simp only [foldOptMin, List.foldl] at h
    rcases ih (optMin init (f y)) h with hacc | ⟨x, hx, hfx⟩
    · rcases optMin_eq_some_cases hacc with hinit | hfy
      · exact Or.inl hinit
      · exact Or.inr ⟨y, List.mem_cons_self .., hfy⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, hfx⟩

theorem foldOptMin_mono_zip {α β : Type} (f : α → Option Int) (g : β → Option Int)
    (init₁ init₂ : Option Int) (xs : List α) (ys : List β)
    (hinit : OptLeMin init₁ init₂)
    (hrel : ListRel (fun x y => OptLeMin (f x) (g y)) xs ys) :
    OptLeMin (foldOptMin f init₁ xs) (foldOptMin g init₂ ys) := by
  induction hrel generalizing init₁ init₂ with
  | nil => exact hinit
  | cons hxy _ ih =>
    simp only [foldOptMin, List.foldl]
    exact ih (optMin init₁ (f _)) (optMin init₂ (g _)) (optMin_mono hinit hxy)

theorem foldOptMin_congr {α : Type} (f g : α → Option Int) (init : Option Int) (xs : List α)
    (hfg : ∀ x ∈ xs, f x = g x) :
    foldOptMin f init xs = foldOptMin g init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons y ys ih =>
    simp only [foldOptMin, List.foldl]
    rw [hfg y (List.mem_cons_self ..)]
    apply ih
    intro x hx
    exact hfg x (List.mem_cons_of_mem y hx)

theorem optMin_map_add (x y : Option Int) (δ : Int) :
    optMin (x.map (· + δ)) (y.map (· + δ)) = (optMin x y).map (· + δ) := by
  cases x <;> cases y <;> simp [optMin]
  split <;> rfl

theorem foldOptMin_map_add {α : Type} (f : α → Option Int) (init : Option Int)
    (xs : List α) (δ : Int) :
    foldOptMin (fun x => (f x).map (· + δ)) (init.map (· + δ)) xs =
      (foldOptMin f init xs).map (· + δ) := by
  induction xs generalizing init with
  | nil => rfl
  | cons y ys ih =>
    simp only [foldOptMin, List.foldl]
    rw [optMin_map_add]
    exact ih (optMin init (f y))

/-! ## Section 3: Weighted DAG Path Semantics & Strict Acyclicity -/

/-- Inductive directed path relation `DagPath g u v d`: there exists a path
    from node `u` to node `v` in `g` whose total accumulated weight is `d`. -/
inductive DagPath (g : TimingDag) : Nat → Nat → Int → Prop where
  | nil (u : Nat) : DagPath g u u 0
  | cons {u v w : Nat} {d : Int} (e : WeightedEdge)
      (he : e ∈ g.edges) (hsrc : e.src = u) (hdst : e.dst = v)
      (rest : DagPath g v w d) :
      DagPath g u w (e.weight + d)

/-- Concatenation of two paths sums their delays. -/
theorem DagPath.append {g : TimingDag} {u v w : Nat} {d₁ d₂ : Int}
    (p₁ : DagPath g u v d₁) (p₂ : DagPath g v w d₂) :
    DagPath g u w (d₁ + d₂) := by
  induction p₁ with
  | nil _ =>
    simpa using p₂
  | cons e he hsrc hdst _ ih =>
    have h := DagPath.cons e he hsrc hdst (ih p₂)
    simpa [Int.add_assoc] using h

/-- Appending a single edge to the end of a path. -/
theorem DagPath.snoc {g : TimingDag} {u v w : Nat} {d : Int}
    (p : DagPath g u v d) (e : WeightedEdge) (he : e ∈ g.edges)
    (hsrc : e.src = v) (hdst : e.dst = w) :
    DagPath g u w (d + e.weight) := by
  have h1 : DagPath g v w (e.weight + 0) := DagPath.cons e he hsrc hdst (DagPath.nil w)
  have h2 : DagPath g v w e.weight := by simpa using h1
  exact DagPath.append p h2

/-- Under `TopoOrdered g`, every path is non-decreasing in node index. -/
theorem DagPath.le_of_topo {g : TimingDag} (htopo : TopoOrdered g)
    {u v : Nat} {d : Int} (p : DagPath g u v d) : u ≤ v := by
  induction p with
  | nil _ => exact Nat.le_refl _
  | cons e he hsrc hdst _ ih =>
    have hlt : e.src < e.dst := (htopo e he).1
    omega

/-- Any non-empty path in a topologically ordered DAG strictly increases node index. -/
theorem DagPath.lt_of_topo_step {g : TimingDag} (htopo : TopoOrdered g)
    {u v w : Nat} {d : Int} (e : WeightedEdge) (he : e ∈ g.edges)
    (hsrc : e.src = u) (hdst : e.dst = v) (rest : DagPath g v w d) :
    u < w := by
  have h1 : e.src < e.dst := (htopo e he).1
  have h2 : v ≤ w := rest.le_of_topo htopo
  omega

/-- Strict acyclicity: no non-empty cycle exists in a `TopoOrdered` DAG. -/
theorem DagPath.no_cycle_of_topo {g : TimingDag} (htopo : TopoOrdered g)
    {u v : Nat} {d : Int} (e : WeightedEdge) (he : e ∈ g.edges)
    (hsrc : e.src = u) (hdst : e.dst = v) (rest : DagPath g v u d) :
    False := by
  have hlt := DagPath.lt_of_topo_step htopo e he hsrc hdst rest
  omega

/-- Non-negative edge weights imply non-negative path delays. -/
theorem DagPath.nonneg_of_nonnegWeights {g : TimingDag} (hnn : NonNegWeights g)
    {u v : Nat} {d : Int} (p : DagPath g u v d) : 0 ≤ d := by
  induction p with
  | nil _ => exact Int.le_refl 0
  | cons e he _ _ _ ih =>
    have hw := hnn e he
    omega

/-- A complete combinational timing path from a launch node to a capture node. -/
def LaunchToCapturePath (g : TimingDag) (s t : Nat) (d : Int) : Prop :=
  s ∈ g.launchNodes ∧ t ∈ g.captureNodes ∧ DagPath g s t d

/-- Timing closure specification: every launch-to-capture path has delay at most `clockPeriod`. -/
def AllPathsWithinPeriod (g : TimingDag) : Prop :=
  ∀ s t d, LaunchToCapturePath g s t d → d ≤ g.clockPeriod

/-- Path preservation under edge inclusion (`g₁.edges ⊆ g₂.edges`). -/
theorem DagPath.mono_edges {g₁ g₂ : TimingDag}
    (hsub : ∀ e ∈ g₁.edges, e ∈ g₂.edges)
    {u v : Nat} {d : Int} (p : DagPath g₁ u v d) :
    DagPath g₂ u v d := by
  induction p with
  | nil u => exact DagPath.nil u
  | cons e he hsrc hdst _ ih =>
    exact DagPath.cons e (hsub e he) hsrc hdst ih

/-! ## Section 4: Topological Forward Arrival Time & Backward Required Time -/

/-- Base arrival time at node `v`: `some 0` if `v` is a launch node, `-∞` (`none`) otherwise. -/
def arrivalBase (g : TimingDag) (v : Nat) : Option Int :=
  if v ∈ g.launchNodes then some 0 else none

/-- Fuel-indexed forward topological arrival time DP. -/
def arrivalAux : Nat → TimingDag → Nat → Option Int
  | 0, g, v => arrivalBase g v
  | fuel + 1, g, v =>
    foldOptMax
      (fun e =>
        if e.dst == v && e.src < v then
          (arrivalAux fuel g e.src).map (· + e.weight)
        else
          none)
      (arrivalBase g v)
      g.edges

/-- Stabilization theorem: once `fuel ≥ v`, `arrivalAux fuel g v` is independent of `fuel`. -/
theorem arrivalAux_eq_of_ge (g : TimingDag) :
    ∀ (v : Nat) (fuel : Nat), v ≤ fuel → arrivalAux fuel g v = arrivalAux v g v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro fuel hge
    cases v with
    | zero =>
      cases fuel with
      | zero => rfl
      | succ f =>
        simp only [arrivalAux]
        have hzero : ∀ e ∈ g.edges,
            (if e.dst == 0 && e.src < 0 then (arrivalAux f g e.src).map (· + e.weight) else none) =
              none := by
          intro e _
          simp
        rw [foldOptMax_congr _ (fun _ => none) _ _ hzero]
        exact foldOptMax_const_none (arrivalBase g 0) g.edges
    | succ v' =>
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [arrivalAux]
        apply foldOptMax_congr
        intro e _
        by_cases hcond : e.dst == v' + 1 && e.src < v' + 1
        · simp only [hcond, ↓reduceIte]
          have hlt : e.src < v' + 1 := by
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            exact hcond.2
          have hf : e.src ≤ f := by omega
          have hv : e.src ≤ v' := by omega
          rw [ih e.src hlt f hf, ih e.src hlt v' hv]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- Forward arrival time at node `v` (executable topological DP). -/
def arrivalTime (g : TimingDag) (v : Nat) : Option Int :=
  arrivalAux v g v

/-- Exact fixed-point unfolding equation for `arrivalTime`. -/
theorem arrivalTime_eq (g : TimingDag) (v : Nat) :
    arrivalTime g v =
      foldOptMax
        (fun e =>
          if e.dst == v && e.src < v then
            (arrivalTime g e.src).map (· + e.weight)
          else
            none)
        (arrivalBase g v)
        g.edges := by
  have hstep : arrivalTime g v = arrivalAux (v + 1) g v :=
    (arrivalAux_eq_of_ge g v (v + 1) (Nat.le_succ v)).symm
  rw [hstep]
  simp only [arrivalAux]
  apply foldOptMax_congr
  intro e _
  by_cases hcond : e.dst == v && e.src < v
  · simp only [hcond, ↓reduceIte]
    have hlt : e.src < v := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact hcond.2
    rw [arrivalAux_eq_of_ge g e.src v (Nat.le_of_lt hlt)]
    rfl
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- Launch nodes always have arrival time at least `0`. -/
theorem arrivalTime_ge_launch (g : TimingDag) {s : Nat} (hs : s ∈ g.launchNodes) :
    OptLeMax (some 0) (arrivalTime g s) := by
  rw [arrivalTime_eq]
  have hbase : arrivalBase g s = some 0 := by simp [arrivalBase, hs]
  rw [← hbase]
  exact foldOptMax_ge_init _ _ _

/-- Relaxation inequality along any topologically ordered edge `e`. -/
theorem arrivalTime_edge_relax (g : TimingDag) (htopo : TopoOrdered g)
    {e : WeightedEdge} (he : e ∈ g.edges) :
    OptLeMax ((arrivalTime g e.src).map (· + e.weight)) (arrivalTime g e.dst) := by
  rw [arrivalTime_eq g e.dst]
  have hlt : e.src < e.dst := (htopo e he).1
  have hge := foldOptMax_ge_elem
    (fun e' =>
      if e'.dst == e.dst && e'.src < e.dst then
        (arrivalTime g e'.src).map (· + e'.weight)
      else
        none)
    (arrivalBase g e.dst) g.edges he
  simp only [beq_self_eq_true, Bool.true_and, decide_eq_true hlt, ↓reduceIte] at hge
  exact hge

/-- Forward Arrival Soundness (Upper Bound):
    For every path from a launch node `s` to `v` with delay `d`,
    `arrivalTime g v = some a` with `d ≤ a`. -/
theorem arrivalTime_ge_of_path (g : TimingDag) (htopo : TopoOrdered g)
    {s v : Nat} {d : Int} (hs : s ∈ g.launchNodes) (p : DagPath g s v d) :
    ∃ a, arrivalTime g v = some a ∧ d ≤ a := by
  suffices ∀ {u w : Nat} {dp : Int}, DagPath g u w dp →
      ∀ {a₀ : Int}, arrivalTime g u = some a₀ →
      ∃ a, arrivalTime g w = some a ∧ a₀ + dp ≤ a by
    have h0 := arrivalTime_ge_launch g hs
    cases ha0 : arrivalTime g s with
    | none => rw [ha0] at h0; exact False.elim h0
    | some a₀ =>
      rw [ha0] at h0
      simp only [OptLeMax] at h0
      rcases this p ha0 with ⟨a, ha, hle⟩
      exact ⟨a, ha, by omega⟩
  intro u w dp hp
  induction hp with
  | nil u =>
    intro a₀ ha₀
    exact ⟨a₀, ha₀, by omega⟩
  | cons e he hsrc hdst _ ih =>
    intro a₀ ha₀
    subst hsrc
    subst hdst
    have hrel := arrivalTime_edge_relax g htopo he
    rw [ha₀] at hrel
    simp only [Option.map_some] at hrel
    cases hav : arrivalTime g e.dst with
    | none => rw [hav] at hrel; exact False.elim hrel
    | some av =>
      rw [hav] at hrel
      simp only [OptLeMax] at hrel
      rcases ih hav with ⟨a, ha, hle⟩
      exact ⟨a, ha, by omega⟩

/-- Forward Arrival Completeness (Achievability / Tightness):
    If `arrivalTime g v = some a`, there exists an actual path from some
    launch node `s ∈ g.launchNodes` to `v` with exact delay `a`. -/
theorem arrivalTime_achievable (g : TimingDag) :
    ∀ (v : Nat) (a : Int), arrivalTime g v = some a →
      ∃ s ∈ g.launchNodes, DagPath g s v a := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro a ha
    rw [arrivalTime_eq] at ha
    rcases foldOptMax_witness _ _ _ ha with hbase | ⟨e, he, hfe⟩
    · simp only [arrivalBase] at hbase
      split at hbase
      · rename_i hmem
        injection hbase with h0
        subst h0
        exact ⟨v, hmem, DagPath.nil v⟩
      · cases hbase
    · by_cases hcond : e.dst == v && e.src < v
      · simp only [hcond, ↓reduceIte] at hfe
        have hdst : e.dst = v := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          exact hcond.1
        have hlt : e.src < v := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          exact hcond.2
        cases hsrcA : arrivalTime g e.src with
        | none => rw [hsrcA] at hfe; cases hfe
        | some a₀ =>
          rw [hsrcA] at hfe
          simp only [Option.map_some, Option.some.injEq] at hfe
          rcases ih e.src hlt a₀ hsrcA with ⟨s, hs, p⟩
          refine ⟨s, hs, ?_⟩
          rw [← hfe]
          exact DagPath.snoc p e he rfl hdst
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hfe
        cases hfe

/-! ### Backward Topological Required Time -/

/-- Base required time at node `u`: `some clockPeriod` if `u` is a capture node,
    `+∞` (`none`) otherwise. -/
def requiredBase (g : TimingDag) (u : Nat) : Option Int :=
  if u ∈ g.captureNodes then some g.clockPeriod else none

/-- Fuel-indexed backward topological required time DP. -/
def requiredAux : Nat → TimingDag → Nat → Option Int
  | 0, g, u => requiredBase g u
  | fuel + 1, g, u =>
    foldOptMin
      (fun e =>
        if e.src == u && u < e.dst && e.dst < g.numNodes then
          (requiredAux fuel g e.dst).map (· - e.weight)
        else
          none)
      (requiredBase g u)
      g.edges

/-- Stabilization theorem: once `fuel ≥ g.numNodes - u`, `requiredAux fuel g u` is independent of `fuel`. -/
theorem requiredAux_eq_of_ge (g : TimingDag) :
    ∀ (d : Nat) (u : Nat), g.numNodes - u = d →
      ∀ (fuel : Nat), d ≤ fuel → requiredAux fuel g u = requiredAux d g u := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u hd fuel hge
    cases d with
    | zero =>
      cases fuel with
      | zero => rfl
      | succ f =>
        simp only [requiredAux]
        have hzero : ∀ e ∈ g.edges,
            (if e.src == u && u < e.dst && e.dst < g.numNodes then
              (requiredAux f g e.dst).map (· - e.weight)
            else none) = none := by
          intro e _
          have hfalse : (e.src == u && u < e.dst && e.dst < g.numNodes) = false := by
            cases h1 : (e.src == u) <;> cases h2 : decide (u < e.dst) <;>
              cases h3 : decide (e.dst < g.numNodes) <;> simp_all
            omega
          simp [hfalse]
        rw [foldOptMin_congr _ (fun _ => none) _ _ hzero]
        exact foldOptMin_const_none (requiredBase g u) g.edges
    | succ d' =>
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [requiredAux]
        apply foldOptMin_congr
        intro e _
        by_cases hcond : e.src == u && u < e.dst && e.dst < g.numNodes
        · simp only [hcond, ↓reduceIte]
          have hbounds : u < e.dst ∧ e.dst < g.numNodes := by
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            exact ⟨hcond.1.2, hcond.2⟩
          have hdd : g.numNodes - e.dst < d' + 1 := by omega
          have hf : g.numNodes - e.dst ≤ f := by omega
          have hd' : g.numNodes - e.dst ≤ d' := by omega
          rw [ih (g.numNodes - e.dst) hdd e.dst rfl f hf,
              ih (g.numNodes - e.dst) hdd e.dst rfl d' hd']
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- Backward required time at node `u` (executable reverse-topological DP). -/
def requiredTime (g : TimingDag) (u : Nat) : Option Int :=
  requiredAux (g.numNodes - u) g u

/-- Exact fixed-point unfolding equation for `requiredTime`. -/
theorem requiredTime_eq (g : TimingDag) (u : Nat) :
    requiredTime g u =
      foldOptMin
        (fun e =>
          if e.src == u && u < e.dst && e.dst < g.numNodes then
            (requiredTime g e.dst).map (· - e.weight)
          else
            none)
        (requiredBase g u)
        g.edges := by
  have hstep : requiredTime g u = requiredAux ((g.numNodes - u) + 1) g u :=
    (requiredAux_eq_of_ge g (g.numNodes - u) u rfl ((g.numNodes - u) + 1) (Nat.le_succ _)).symm
  rw [hstep]
  simp only [requiredAux]
  apply foldOptMin_congr
  intro e _
  by_cases hcond : e.src == u && u < e.dst && e.dst < g.numNodes
  · simp only [hcond, ↓reduceIte]
    have hbounds : u < e.dst ∧ e.dst < g.numNodes := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact ⟨hcond.1.2, hcond.2⟩
    have hle : g.numNodes - e.dst ≤ g.numNodes - u := by omega
    rw [requiredAux_eq_of_ge g (g.numNodes - e.dst) e.dst rfl (g.numNodes - u) hle]
    rfl
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- Capture nodes always have required time at most `g.clockPeriod`. -/
theorem requiredTime_le_capture (g : TimingDag) {t : Nat} (ht : t ∈ g.captureNodes) :
    OptLeMin (requiredTime g t) (some g.clockPeriod) := by
  rw [requiredTime_eq]
  have hbase : requiredBase g t = some g.clockPeriod := by simp [requiredBase, ht]
  rw [← hbase]
  exact foldOptMin_le_init _ _ _

/-- Backward relaxation inequality along any topologically ordered edge `e`. -/
theorem requiredTime_edge_relax (g : TimingDag) (htopo : TopoOrdered g)
    {e : WeightedEdge} (he : e ∈ g.edges) :
    OptLeMin (requiredTime g e.src) ((requiredTime g e.dst).map (· - e.weight)) := by
  rw [requiredTime_eq g e.src]
  have hlt := htopo e he
  have hle := foldOptMin_le_elem
    (fun e' =>
      if e'.src == e.src && e.src < e'.dst && e'.dst < g.numNodes then
        (requiredTime g e'.dst).map (· - e'.weight)
      else
        none)
    (requiredBase g e.src) g.edges he
  simp only [beq_self_eq_true, decide_eq_true hlt.1, decide_eq_true hlt.2,
    Bool.and_self, ↓reduceIte] at hle
  exact hle

/-- Backward Required Soundness (Lower Bound):
    For every path from `u` to a capture node `t` with delay `d`,
    `requiredTime g u = some r` with `r ≤ g.clockPeriod - d`. -/
theorem requiredTime_le_of_path (g : TimingDag) (htopo : TopoOrdered g)
    {u t : Nat} {d : Int} (ht : t ∈ g.captureNodes) (p : DagPath g u t d) :
    ∃ r, requiredTime g u = some r ∧ r ≤ g.clockPeriod - d := by
  induction p with
  | nil u =>
    have hcap := requiredTime_le_capture g ht
    cases hru : requiredTime g u with
    | none => rw [hru] at hcap; exact False.elim hcap
    | some r =>
      rw [hru] at hcap
      simp only [OptLeMin] at hcap
      exact ⟨r, rfl, by omega⟩
  | cons e he hsrc hdst _ ih =>
    subst hsrc
    subst hdst
    rcases ih ht with ⟨r_dst, hr_dst, hle_dst⟩
    have hrel := requiredTime_edge_relax g htopo he
    rw [hr_dst] at hrel
    simp only [Option.map_some] at hrel
    cases hru : requiredTime g e.src with
    | none => rw [hru] at hrel; exact False.elim hrel
    | some r_src =>
      rw [hru] at hrel
      simp only [OptLeMin] at hrel
      exact ⟨r_src, rfl, by omega⟩

/-- Backward Required Completeness (Achievability / Tightness):
    If `requiredTime g u = some r`, there exists an actual path from `u` to some
    capture node `t ∈ g.captureNodes` with exact delay `g.clockPeriod - r`. -/
theorem requiredTime_achievable (g : TimingDag) :
    ∀ (d : Nat) (u : Nat), g.numNodes - u = d →
      ∀ (r : Int), requiredTime g u = some r →
        ∃ t ∈ g.captureNodes, DagPath g u t (g.clockPeriod - r) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u hd r hr
    rw [requiredTime_eq] at hr
    rcases foldOptMin_witness _ _ _ hr with hbase | ⟨e, he, hfe⟩
    · simp only [requiredBase] at hbase
      split at hbase
      · rename_i hmem
        injection hbase with hT
        subst hT
        refine ⟨u, hmem, ?_⟩
        simpa using DagPath.nil (g := g) u
      · cases hbase
    · by_cases hcond : e.src == u && u < e.dst && e.dst < g.numNodes
      · simp only [hcond, ↓reduceIte] at hfe
        have hsrc : e.src = u := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          exact hcond.1.1
        have hlt : u < e.dst := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          exact hcond.1.2
        have hbound : e.dst < g.numNodes := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          exact hcond.2
        cases hdstR : requiredTime g e.dst with
        | none => rw [hdstR] at hfe; cases hfe
        | some r_dst =>
          rw [hdstR] at hfe
          simp only [Option.map_some, Option.some.injEq] at hfe
          have hdd : g.numNodes - e.dst < d := by omega
          rcases ih (g.numNodes - e.dst) hdd e.dst rfl r_dst hdstR with ⟨t, ht, p⟩
          refine ⟨t, ht, ?_⟩
          have hp := DagPath.cons e he hsrc rfl p
          have heq : e.weight + (g.clockPeriod - r_dst) = g.clockPeriod - r := by omega
          rwa [heq] at hp
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hfe
        cases hfe

theorem requiredTime_achievable' (g : TimingDag) {u : Nat} {r : Int}
    (hr : requiredTime g u = some r) :
    ∃ t ∈ g.captureNodes, DagPath g u t (g.clockPeriod - r) :=
  requiredTime_achievable g (g.numNodes - u) u rfl r hr

/-! ## Section 5: Slack, WNS, and Main Closure Equivalence -/

/-- Optional subtraction `r - a` for slack computation. -/
def optSub (r a : Option Int) : Option Int :=
  match r, a with
  | some rv, some av => some (rv - av)
  | _, _ => none

/-- Node slack: `slack(u) = required(u) - arrival(u)`. -/
def nodeSlack (g : TimingDag) (u : Nat) : Option Int :=
  optSub (requiredTime g u) (arrivalTime g u)

/-- Edge slack: `slack(u → v) = required(v) - arrival(u) - weight(u → v)`. -/
def edgeSlack (g : TimingDag) (e : WeightedEdge) : Option Int :=
  match requiredTime g e.dst, arrivalTime g e.src with
  | some r, some a => some (r - a - e.weight)
  | _, _ => none

/-- Worst Negative Slack (WNS) across all capture endpoints (`none` if no
    capture endpoint is reachable from any launch node). -/
def wns (g : TimingDag) : Option Int :=
  foldOptMin (nodeSlack g) none g.captureNodes

/-- Exact characterization of `nodeSlack g u`:
    1. Every launch-to-capture path passing through `u` has total delay `≤ T - sl`.
    2. There exists a launch-to-capture path passing through `u` with delay `= T - sl`. -/
theorem nodeSlack_bounds_and_achieves_path_through (g : TimingDag) (htopo : TopoOrdered g)
    {u : Nat} {sl : Int} (hsl : nodeSlack g u = some sl) :
    (∀ s t d₁ d₂, s ∈ g.launchNodes → t ∈ g.captureNodes →
      DagPath g s u d₁ → DagPath g u t d₂ → d₁ + d₂ ≤ g.clockPeriod - sl) ∧
    (∃ s t d₁ d₂, s ∈ g.launchNodes ∧ t ∈ g.captureNodes ∧
      DagPath g s u d₁ ∧ DagPath g u t d₂ ∧ d₁ + d₂ = g.clockPeriod - sl) := by
  simp only [nodeSlack, optSub] at hsl
  cases hr : requiredTime g u with
  | none => rw [hr] at hsl; cases hsl
  | some r =>
    rw [hr] at hsl
    cases ha : arrivalTime g u with
    | none => rw [ha] at hsl; cases hsl
    | some a =>
      rw [ha] at hsl
      injection hsl with hslEq
      constructor
      · intro s t d₁ d₂ hs ht p₁ p₂
        rcases arrivalTime_ge_of_path g htopo hs p₁ with ⟨a', ha', hle1⟩
        rcases requiredTime_le_of_path g htopo ht p₂ with ⟨r', hr', hle2⟩
        rw [ha] at ha'; injection ha' with haEq; subst haEq
        rw [hr] at hr'; injection hr' with hrEq; subst hrEq
        omega
      · rcases arrivalTime_achievable g u a ha with ⟨s, hs, p₁⟩
        rcases requiredTime_achievable' g hr with ⟨t, ht, p₂⟩
        exact ⟨s, t, a, g.clockPeriod - r, hs, ht, p₁, p₂, by omega⟩

/-- Main Theorem 1 (All-Nodes Slack Closure Equivalence):
    Every active node has `slack ≥ 0` if and only if every launch-to-capture
    path delay is at most `clockPeriod`. -/
theorem all_node_slacks_nonneg_iff_all_paths_within_period (g : TimingDag)
    (htopo : TopoOrdered g) (hvalid : ValidEndpoints g) :
    (∀ u < g.numNodes, ∀ sl, nodeSlack g u = some sl → 0 ≤ sl) ↔
      AllPathsWithinPeriod g := by
  constructor
  · intro hall s t d ⟨hs, ht, p⟩
    rcases arrivalTime_ge_of_path g htopo hs p with ⟨a, ha, hleA⟩
    rcases requiredTime_le_of_path g htopo ht (DagPath.nil t) with ⟨r, hr, hleR⟩
    have hsl : nodeSlack g t = some (r - a) := by
      simp [nodeSlack, optSub, hr, ha]
    have htBound : t < g.numNodes := hvalid.2 t ht
    have hnonneg : 0 ≤ r - a := hall t htBound (r - a) hsl
    omega
  · intro hpaths u _ sl hsl
    rcases (nodeSlack_bounds_and_achieves_path_through g htopo hsl).2 with
      ⟨s, t, d₁, d₂, hs, ht, p₁, p₂, hsum⟩
    have hfull : LaunchToCapturePath g s t (d₁ + d₂) :=
      ⟨hs, ht, DagPath.append p₁ p₂⟩
    have hle := hpaths s t (d₁ + d₂) hfull
    omega

/-- Main Theorem 2 (Endpoint / Capture Slack Closure Equivalence):
    Every capture endpoint has `slack ≥ 0` if and only if every launch-to-capture
    path delay is at most `clockPeriod`. -/
theorem capture_slacks_nonneg_iff_all_paths_within_period (g : TimingDag)
    (htopo : TopoOrdered g) :
    (∀ t ∈ g.captureNodes, ∀ sl, nodeSlack g t = some sl → 0 ≤ sl) ↔
      AllPathsWithinPeriod g := by
  constructor
  · intro hall s t d ⟨hs, ht, p⟩
    rcases arrivalTime_ge_of_path g htopo hs p with ⟨a, ha, hleA⟩
    rcases requiredTime_le_of_path g htopo ht (DagPath.nil t) with ⟨r, hr, hleR⟩
    have hsl : nodeSlack g t = some (r - a) := by
      simp [nodeSlack, optSub, hr, ha]
    have hnonneg : 0 ≤ r - a := hall t ht (r - a) hsl
    omega
  · intro hpaths t _ sl hsl
    rcases (nodeSlack_bounds_and_achieves_path_through g htopo hsl).2 with
      ⟨s, t', d₁, d₂, hs, ht', p₁, p₂, hsum⟩
    have hle := hpaths s t' (d₁ + d₂) ⟨hs, ht', DagPath.append p₁ p₂⟩
    omega

/-- Main Theorem 3 (Startpoint / Launch Slack Closure Equivalence):
    Every launch startpoint has `slack ≥ 0` if and only if every launch-to-capture
    path delay is at most `clockPeriod`. -/
theorem launch_slacks_nonneg_iff_all_paths_within_period (g : TimingDag)
    (htopo : TopoOrdered g) :
    (∀ s ∈ g.launchNodes, ∀ sl, nodeSlack g s = some sl → 0 ≤ sl) ↔
      AllPathsWithinPeriod g := by
  constructor
  · intro hall s t d ⟨hs, ht, p⟩
    rcases arrivalTime_ge_of_path g htopo hs (DagPath.nil s) with ⟨a, ha, hleA⟩
    rcases requiredTime_le_of_path g htopo ht p with ⟨r, hr, hleR⟩
    have hsl : nodeSlack g s = some (r - a) := by
      simp [nodeSlack, optSub, hr, ha]
    have hnonneg : 0 ≤ r - a := hall s hs (r - a) hsl
    omega
  · intro hpaths s _ sl hsl
    rcases (nodeSlack_bounds_and_achieves_path_through g htopo hsl).2 with
      ⟨s', t, d₁, d₂, hs', ht, p₁, p₂, hsum⟩
    have hle := hpaths s' t (d₁ + d₂) ⟨hs', ht, DagPath.append p₁ p₂⟩
    omega

/-- Main Theorem 4 (WNS Closure Equivalence):
    `wns g ≥ 0` (when defined) if and only if every launch-to-capture path
    delay is at most `clockPeriod`. -/
theorem wns_nonneg_iff_all_paths_within_period (g : TimingDag)
    (htopo : TopoOrdered g) :
    (∀ w, wns g = some w → 0 ≤ w) ↔ AllPathsWithinPeriod g := by
  rw [← capture_slacks_nonneg_iff_all_paths_within_period g htopo]
  constructor
  · intro hwns t ht sl hsl
    have hle := foldOptMin_le_elem (nodeSlack g) none g.captureNodes ht
    rw [hsl] at hle
    cases hw : wns g with
    | none =>
      simp only [wns] at hw
      rw [hw] at hle
      exact False.elim hle
    | some w =>
      have hw0 := hwns w hw
      simp only [wns] at hw
      rw [hw] at hle
      simp only [OptLeMin] at hle
      omega
  · intro hcap w hw
    rcases foldOptMin_witness (nodeSlack g) none g.captureNodes hw with hinit | ⟨t, ht, hst⟩
    · cases hinit
    · exact hcap t ht w hst

/-- Executable Boolean timing closure checker over capture endpoints. -/
def timingClosedBool (g : TimingDag) : Bool :=
  g.captureNodes.all fun t =>
    match nodeSlack g t with
    | some sl => decide (0 ≤ sl)
    | none => true

/-- Soundness and completeness of the executable Boolean STA closure check. -/
theorem timingClosedBool_eq_true_iff_all_paths_within_period (g : TimingDag)
    (htopo : TopoOrdered g) :
    timingClosedBool g = true ↔ AllPathsWithinPeriod g := by
  rw [← capture_slacks_nonneg_iff_all_paths_within_period g htopo]
  simp only [timingClosedBool, List.all_eq_true]
  constructor
  · intro h t ht sl hsl
    have h1 := h t ht
    rw [hsl] at h1
    simpa using h1
  · intro h t ht
    cases hsl : nodeSlack g t with
    | none => rfl
    | some sl =>
      simp [h t ht sl hsl]

/-! ## Section 6: Criticality Monotonicity -/

/-- Structural weight dominance between two timing DAGs sharing the same
    topology, endpoints, and clock period, where every edge in `g₂` has
    delay at least that of the corresponding edge in `g₁`. -/
structure EdgeWeightsLe (g₁ g₂ : TimingDag) : Prop where
  sameNodes   : g₁.numNodes = g₂.numNodes
  sameLaunch  : g₁.launchNodes = g₂.launchNodes
  sameCapture : g₁.captureNodes = g₂.captureNodes
  samePeriod  : g₁.clockPeriod = g₂.clockPeriod
  edgesLe     : ListRel
                  (fun e₁ e₂ => e₁.src = e₂.src ∧ e₁.dst = e₂.dst ∧ e₁.weight ≤ e₂.weight)
                  g₁.edges g₂.edges

/-- A node `u` is `τ`-critical if its slack is defined and at most `τ`. -/
def IsCritical (g : TimingDag) (u : Nat) (τ : Int) : Prop :=
  ∃ sl, nodeSlack g u = some sl ∧ sl ≤ τ

/-- An edge `e` is `τ`-critical if its edge slack is defined and at most `τ`. -/
def IsCriticalEdge (g : TimingDag) (e : WeightedEdge) (τ : Int) : Prop :=
  ∃ sl, edgeSlack g e = some sl ∧ sl ≤ τ

/-- Criticality deficit at node `u`: `-slack(u) = arrival(u) - required(u)`.
    Larger values indicate higher timing criticality (positive = setup violation). -/
def criticalityDeficit (g : TimingDag) (u : Nat) : Option Int :=
  (nodeSlack g u).map (fun sl => -sl)

/-- 6.1a: Forward arrival time is monotonically non-decreasing in edge weights. -/
theorem arrivalAux_mono_weights {g₁ g₂ : TimingDag} (hle : EdgeWeightsLe g₁ g₂) :
    ∀ (fuel v : Nat), OptLeMax (arrivalAux fuel g₁ v) (arrivalAux fuel g₂ v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro v
    simp only [arrivalAux, arrivalBase, hle.sameLaunch]
    exact OptLeMax.refl _
  | succ f ih =>
    intro v
    simp only [arrivalAux]
    apply foldOptMax_mono_zip
    · simp only [arrivalBase, hle.sameLaunch]
      exact OptLeMax.refl _
    · apply ListRel.imp _ hle.edgesLe
      intro e₁ e₂ ⟨hsrc, hdst, hw⟩
      rw [hsrc, hdst]
      by_cases hcond : e₂.dst == v && e₂.src < v
      · simp only [hcond, ↓reduceIte]
        have hrec := ih e₂.src
        cases h1 : arrivalAux f g₁ e₂.src <;> cases h2 : arrivalAux f g₂ e₂.src
        · trivial
        · trivial
        · rw [h1, h2] at hrec; exact False.elim hrec
        · rw [h1, h2] at hrec; simp only [OptLeMax] at hrec; simp only [Option.map_some, OptLeMax]; omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        trivial

theorem arrivalTime_mono_weights {g₁ g₂ : TimingDag} (hle : EdgeWeightsLe g₁ g₂) (v : Nat) :
    OptLeMax (arrivalTime g₁ v) (arrivalTime g₂ v) :=
  arrivalAux_mono_weights hle v v

/-- 6.1b: Backward required time is monotonically non-increasing (antitone) in edge weights. -/
theorem requiredAux_antimono_weights {g₁ g₂ : TimingDag} (hle : EdgeWeightsLe g₁ g₂) :
    ∀ (fuel u : Nat), OptLeMin (requiredAux fuel g₂ u) (requiredAux fuel g₁ u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u
    simp only [requiredAux, requiredBase, hle.sameCapture, hle.samePeriod]
    exact OptLeMin.refl _
  | succ f ih =>
    intro u
    simp only [requiredAux]
    apply foldOptMin_mono_zip
    · simp only [requiredBase, hle.sameCapture, hle.samePeriod]
      exact OptLeMin.refl _
    · apply ListRel.imp _ hle.edgesLe.flip
      intro e₂ e₁ ⟨hsrc, hdst, hw⟩
      rw [hsrc, hdst, hle.sameNodes]
      by_cases hcond : e₂.src == u && u < e₂.dst && e₂.dst < g₂.numNodes
      · simp only [hcond, ↓reduceIte]
        have hrec := ih e₂.dst
        cases h2 : requiredAux f g₂ e₂.dst <;> cases h1 : requiredAux f g₁ e₂.dst
        · trivial
        · rw [h2, h1] at hrec; exact False.elim hrec
        · trivial
        · rw [h2, h1] at hrec; simp only [OptLeMin] at hrec; simp only [Option.map_some, OptLeMin]; omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        trivial

theorem requiredTime_antimono_weights {g₁ g₂ : TimingDag} (hle : EdgeWeightsLe g₁ g₂) (u : Nat) :
    OptLeMin (requiredTime g₂ u) (requiredTime g₁ u) := by
  simp only [requiredTime, hle.sameNodes]
  exact requiredAux_antimono_weights hle (g₂.numNodes - u) u

/-- Helper: combining `OptLeMax a₁ a₂` and `OptLeMin r₂ r₁` gives `OptLeMin (optSub r₂ a₂) (optSub r₁ a₁)`. -/
theorem slack_opt_antimono {r₁ a₁ r₂ a₂ : Option Int}
    (ha : OptLeMax a₁ a₂) (hr : OptLeMin r₂ r₁) :
    OptLeMin (optSub r₂ a₂) (optSub r₁ a₁) := by
  unfold optSub
  cases r₁ with
  | none => trivial
  | some rv1 =>
    cases a₁ with
    | none => trivial
    | some av1 =>
      cases r₂ with
      | none => exact False.elim hr
      | some rv2 =>
        cases a₂ with
        | none => exact False.elim ha
        | some av2 =>
          simp only [OptLeMax] at ha
          simp only [OptLeMin] at hr ⊢
          omega

/-- 6.1c: Node slack is monotonically non-increasing (antitone) in edge weights. -/
theorem nodeSlack_antimono_weights {g₁ g₂ : TimingDag} (hle : EdgeWeightsLe g₁ g₂)
    (u : Nat) :
    OptLeMin (nodeSlack g₂ u) (nodeSlack g₁ u) :=
  slack_opt_antimono (arrivalTime_mono_weights hle u) (requiredTime_antimono_weights hle u)

/-- 6.1d: WNS is monotonically non-increasing (antitone) in edge weights. -/
theorem wns_antimono_weights {g₁ g₂ : TimingDag} (hle : EdgeWeightsLe g₁ g₂) :
    OptLeMin (wns g₂) (wns g₁) := by
  simp only [wns, hle.sameCapture]
  apply foldOptMin_mono_zip
  · exact OptLeMin.refl none
  · exact ListRel.refl (fun t => nodeSlack_antimono_weights hle t) g₂.captureNodes

/-- 6.1e: Criticality Monotonicity Theorem (Weight Perturbation):
    Increasing any subset of edge delays preserves or expands the set of `τ`-critical nodes. -/
theorem isCritical_mono_weights {g₁ g₂ : TimingDag} (hle : EdgeWeightsLe g₁ g₂)
    {u : Nat} {τ : Int} (hcrit : IsCritical g₁ u τ) :
    IsCritical g₂ u τ := by
  rcases hcrit with ⟨sl₁, hsl₁, hle1⟩
  have hmono := nodeSlack_antimono_weights hle u
  rw [hsl₁] at hmono
  cases hsl₂ : nodeSlack g₂ u with
  | none => rw [hsl₂] at hmono; exact False.elim hmono
  | some sl₂ =>
    rw [hsl₂] at hmono
    simp only [OptLeMin] at hmono
    exact ⟨sl₂, hsl₂, by omega⟩

/-- 6.1f: Criticality Deficit Monotonicity Theorem:
    Increasing edge delays monotonically increases `criticalityDeficit` at every node. -/
theorem criticalityDeficit_mono_weights {g₁ g₂ : TimingDag} (hle : EdgeWeightsLe g₁ g₂)
    (u : Nat) :
    OptLeMax (criticalityDeficit g₁ u) (criticalityDeficit g₂ u) := by
  have hmono := nodeSlack_antimono_weights hle u
  simp only [criticalityDeficit]
  cases h1 : nodeSlack g₁ u with
  | none => trivial
  | some sl₁ =>
    cases h2 : nodeSlack g₂ u with
    | none => rw [h1, h2] at hmono; exact False.elim hmono
    | some sl₂ =>
      rw [h1, h2] at hmono
      simp only [OptLeMin] at hmono
      simp only [Option.map_some, OptLeMax]
      omega

/-- 6.1g: Edge slack is antitone in edge weights for corresponding arcs. -/
theorem edgeSlack_antimono_weights {g₁ g₂ : TimingDag} (hle : EdgeWeightsLe g₁ g₂)
    {e₁ e₂ : WeightedEdge} (hsrc : e₁.src = e₂.src) (hdst : e₁.dst = e₂.dst)
    (hw : e₁.weight ≤ e₂.weight) :
    OptLeMin (edgeSlack g₂ e₂) (edgeSlack g₁ e₁) := by
  have ha := arrivalTime_mono_weights hle e₁.src
  have hr := requiredTime_antimono_weights hle e₁.dst
  rw [hsrc] at ha
  rw [hdst] at hr
  simp only [edgeSlack, hsrc, hdst]
  cases hr1 : requiredTime g₁ e₂.dst with
  | none => trivial
  | some r1 =>
    cases ha1 : arrivalTime g₁ e₂.src with
    | none => trivial
    | some a1 =>
      cases hr2 : requiredTime g₂ e₂.dst with
      | none => rw [hr1, hr2] at hr; exact False.elim hr
      | some r2 =>
        cases ha2 : arrivalTime g₂ e₂.src with
        | none => rw [ha1, ha2] at ha; exact False.elim ha
        | some a2 =>
          rw [hr1, hr2] at hr; simp only [OptLeMin] at hr
          rw [ha1, ha2] at ha; simp only [OptLeMax] at ha
          simp only [OptLeMin]
          omega

/-! ### 6.2 Clock-Period Scaling Monotonicity -/

/-- Replacing `clockPeriod` leaves `arrivalTime` unchanged. -/
theorem arrivalAux_clockPeriod_invariant (g : TimingDag) (T : Int) :
    ∀ (fuel v : Nat),
      arrivalAux fuel { g with clockPeriod := T } v = arrivalAux fuel g v := by
  intro fuel
  induction fuel with
  | zero => intro v; rfl
  | succ f ih =>
    intro v
    simp only [arrivalAux]
    apply foldOptMax_congr
    intro e _
    by_cases hcond : e.dst == v && e.src < v
    · simp only [hcond, ↓reduceIte, ih e.src]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

theorem arrivalTime_clockPeriod_invariant (g : TimingDag) (T : Int) (v : Nat) :
    arrivalTime { g with clockPeriod := T } v = arrivalTime g v :=
  arrivalAux_clockPeriod_invariant g T v v

/-- Shifting `clockPeriod` by `δ = T - g.clockPeriod` shifts every `requiredTime` by `+δ`. -/
theorem requiredAux_shift_clockPeriod (g : TimingDag) (T : Int) :
    ∀ (fuel u : Nat),
      requiredAux fuel { g with clockPeriod := T } u =
        (requiredAux fuel g u).map (· + (T - g.clockPeriod)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u
    simp only [requiredAux, requiredBase]
    split <;> simp <;> omega
  | succ f ih =>
    intro u
    simp only [requiredAux]
    have hbase : requiredBase { g with clockPeriod := T } u =
        (requiredBase g u).map (· + (T - g.clockPeriod)) := by
      simp only [requiredBase]
      split <;> simp <;> omega
    rw [hbase, ← foldOptMin_map_add]
    apply foldOptMin_congr
    intro e _
    by_cases hcond : e.src == u && u < e.dst && e.dst < g.numNodes
    · simp only [hcond, ↓reduceIte, ih e.dst]
      cases requiredAux f g e.dst with
      | none => rfl
      | some r => simp; omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem requiredTime_shift_clockPeriod (g : TimingDag) (T : Int) (u : Nat) :
    requiredTime { g with clockPeriod := T } u =
      (requiredTime g u).map (· + (T - g.clockPeriod)) :=
  requiredAux_shift_clockPeriod g T (g.numNodes - u) u

/-- Shifting `clockPeriod` shifts every `nodeSlack` by `T - g.clockPeriod`. -/
theorem nodeSlack_shift_clockPeriod (g : TimingDag) (T : Int) (u : Nat) :
    nodeSlack { g with clockPeriod := T } u =
      (nodeSlack g u).map (· + (T - g.clockPeriod)) := by
  simp only [nodeSlack, optSub, requiredTime_shift_clockPeriod, arrivalTime_clockPeriod_invariant]
  cases requiredTime g u <;> cases arrivalTime g u <;> simp
  omega

/-- Tightening the clock period (`T₂ ≤ g.clockPeriod`) monotonically expands criticality. -/
theorem isCritical_mono_tighter_clockPeriod (g : TimingDag) {T₂ : Int}
    (hT : T₂ ≤ g.clockPeriod) {u : Nat} {τ : Int} (hcrit : IsCritical g u τ) :
    IsCritical { g with clockPeriod := T₂ } u τ := by
  rcases hcrit with ⟨sl, hsl, hle⟩
  refine ⟨sl + (T₂ - g.clockPeriod), ?_, by omega⟩
  rw [nodeSlack_shift_clockPeriod, hsl]
  rfl

/-- Relaxing the clock period preserves timing closure. -/
theorem timingClosed_mono_clockPeriod (g : TimingDag) {T₂ : Int}
    (hT : g.clockPeriod ≤ T₂) (hclosed : AllPathsWithinPeriod g) :
    AllPathsWithinPeriod { g with clockPeriod := T₂ } := by
  intro s t d ⟨hs, ht, p⟩
  have p' : DagPath g s t d := DagPath.mono_edges (g₁ := { g with clockPeriod := T₂ }) (g₂ := g) (fun _ he => he) p
  have hle := hclosed s t d ⟨hs, ht, p'⟩
  show d ≤ T₂
  omega

/-! ### 6.3 Edge-Addition (Subgraph) Monotonicity -/

/-- `g₁` is a spanning subgraph of `g₂` (same nodes, endpoints, and clock period,
    with `g₁.edges ⊆ g₂.edges`). -/
structure SubgraphOf (g₁ g₂ : TimingDag) : Prop where
  sameNodes   : g₁.numNodes = g₂.numNodes
  sameLaunch  : g₁.launchNodes = g₂.launchNodes
  sameCapture : g₁.captureNodes = g₂.captureNodes
  samePeriod  : g₁.clockPeriod = g₂.clockPeriod
  edgesSub    : ∀ e ∈ g₁.edges, e ∈ g₂.edges

/-- Adding timing arcs can only increase forward arrival time. -/
theorem arrivalTime_mono_edges {g₁ g₂ : TimingDag}
    (hsub : SubgraphOf g₁ g₂) (htopo₂ : TopoOrdered g₂) (v : Nat) :
    OptLeMax (arrivalTime g₁ v) (arrivalTime g₂ v) := by
  cases h1 : arrivalTime g₁ v with
  | none => trivial
  | some a₁ =>
    rcases arrivalTime_achievable g₁ v a₁ h1 with ⟨s, hs, p⟩
    have hs₂ : s ∈ g₂.launchNodes := by rwa [← hsub.sameLaunch]
    have p₂ : DagPath g₂ s v a₁ := p.mono_edges hsub.edgesSub
    rcases arrivalTime_ge_of_path g₂ htopo₂ hs₂ p₂ with ⟨a₂, ha₂, hle⟩
    rw [ha₂]
    exact hle

/-- Adding timing arcs can only decrease backward required time. -/
theorem requiredTime_antimono_edges {g₁ g₂ : TimingDag}
    (hsub : SubgraphOf g₁ g₂) (htopo₂ : TopoOrdered g₂) (u : Nat) :
    OptLeMin (requiredTime g₂ u) (requiredTime g₁ u) := by
  cases h1 : requiredTime g₁ u with
  | none => trivial
  | some r₁ =>
    rcases requiredTime_achievable' g₁ h1 with ⟨t, ht, p⟩
    have ht₂ : t ∈ g₂.captureNodes := by rwa [← hsub.sameCapture]
    have p₂ : DagPath g₂ u t (g₁.clockPeriod - r₁) := p.mono_edges hsub.edgesSub
    rcases requiredTime_le_of_path g₂ htopo₂ ht₂ p₂ with ⟨r₂, hr₂, hle⟩
    rw [hr₂]
    simp only [OptLeMin]
    rw [← hsub.samePeriod] at hle
    omega

/-- Adding timing arcs can only decrease node slack. -/
theorem nodeSlack_antimono_edges {g₁ g₂ : TimingDag}
    (hsub : SubgraphOf g₁ g₂) (htopo₂ : TopoOrdered g₂) (u : Nat) :
    OptLeMin (nodeSlack g₂ u) (nodeSlack g₁ u) :=
  slack_opt_antimono
    (arrivalTime_mono_edges hsub htopo₂ u)
    (requiredTime_antimono_edges hsub htopo₂ u)

/-- Adding timing arcs monotonically preserves or expands node criticality. -/
theorem isCritical_mono_edges {g₁ g₂ : TimingDag}
    (hsub : SubgraphOf g₁ g₂) (htopo₂ : TopoOrdered g₂)
    {u : Nat} {τ : Int} (hcrit : IsCritical g₁ u τ) :
    IsCritical g₂ u τ := by
  rcases hcrit with ⟨sl₁, hsl₁, hle1⟩
  have hmono := nodeSlack_antimono_edges hsub htopo₂ u
  rw [hsl₁] at hmono
  cases hsl₂ : nodeSlack g₂ u with
  | none => rw [hsl₂] at hmono; exact False.elim hmono
  | some sl₂ =>
    rw [hsl₂] at hmono
    simp only [OptLeMin] at hmono
    exact ⟨sl₂, hsl₂, by omega⟩

/-! ### 6.4 Critical-Edge Substructure Monotonicity -/

/-- Every edge's slack is at least its source node's slack. -/
theorem edgeSlack_ge_nodeSlack_src (g : TimingDag) (htopo : TopoOrdered g)
    {e : WeightedEdge} (he : e ∈ g.edges) :
    OptLeMin (nodeSlack g e.src) (edgeSlack g e) := by
  have hrel := requiredTime_edge_relax g htopo he
  simp only [nodeSlack, optSub, edgeSlack]
  cases hrv : requiredTime g e.dst with
  | none => trivial
  | some rv =>
    cases hau : arrivalTime g e.src with
    | none => trivial
    | some au =>
      cases hru : requiredTime g e.src with
      | none => rw [hru, hrv] at hrel; exact False.elim hrel
      | some ru =>
        rw [hru, hrv] at hrel
        simp only [Option.map_some, OptLeMin] at hrel ⊢
        omega

/-- Every edge's slack is at least its destination node's slack. -/
theorem edgeSlack_ge_nodeSlack_dst (g : TimingDag) (htopo : TopoOrdered g)
    {e : WeightedEdge} (he : e ∈ g.edges) :
    OptLeMin (nodeSlack g e.dst) (edgeSlack g e) := by
  have hrel := arrivalTime_edge_relax g htopo he
  simp only [nodeSlack, optSub, edgeSlack]
  cases hrv : requiredTime g e.dst with
  | none => trivial
  | some rv =>
    cases hau : arrivalTime g e.src with
    | none => trivial
    | some au =>
      cases hav : arrivalTime g e.dst with
      | none => rw [hau, hav] at hrel; exact False.elim hrel
      | some av =>
        rw [hau, hav] at hrel
        simp only [Option.map_some, OptLeMax] at hrel
        simp only [OptLeMin]
        omega

/-- Criticality propagation: if an edge `e` is `τ`-critical, then BOTH its
    source node `e.src` and destination node `e.dst` are `τ`-critical. -/
theorem critical_edge_implies_critical_endpoints (g : TimingDag) (htopo : TopoOrdered g)
    {e : WeightedEdge} (he : e ∈ g.edges) {τ : Int} (hcrit : IsCriticalEdge g e τ) :
    IsCritical g e.src τ ∧ IsCritical g e.dst τ := by
  rcases hcrit with ⟨sl_e, hsl_e, hle_e⟩
  have hsrc := edgeSlack_ge_nodeSlack_src g htopo he
  have hdst := edgeSlack_ge_nodeSlack_dst g htopo he
  rw [hsl_e] at hsrc hdst
  constructor
  · cases h1 : nodeSlack g e.src with
    | none => rw [h1] at hsrc; exact False.elim hsrc
    | some sl_s =>
      rw [h1] at hsrc; simp only [OptLeMin] at hsrc
      exact ⟨sl_s, h1, by omega⟩
  · cases h2 : nodeSlack g e.dst with
    | none => rw [h2] at hdst; exact False.elim hdst
    | some sl_d =>
      rw [h2] at hdst; simp only [OptLeMin] at hdst
      exact ⟨sl_d, h2, by omega⟩

/-! ## Section 7: Kintex-7 Effective Clock Budget, Executable Witnesses & Negative Controls -/

/-- Build a Kintex-7 timing DAG using `K7ClockConstraint.effectivePeriod`. -/
def mkK7Dag (numNodes : Nat) (edges : List WeightedEdge)
    (launchNodes captureNodes : List Nat) (clk : K7ClockConstraint) : TimingDag :=
  { numNodes := numNodes
    edges := edges
    launchNodes := launchNodes
    captureNodes := captureNodes
    clockPeriod := clk.effectivePeriod }

/-- Kintex-7 effective-period timing closure theorem:
    WNS is non-negative iff every combinational path delay plus setup and clock
    uncertainty minus clock skew fits within the nominal clock period. -/
theorem k7_wns_nonneg_iff_setup_met (numNodes : Nat) (edges : List WeightedEdge)
    (launchNodes captureNodes : List Nat) (clk : K7ClockConstraint)
    (htopo : TopoOrdered (mkK7Dag numNodes edges launchNodes captureNodes clk)) :
    (∀ w, wns (mkK7Dag numNodes edges launchNodes captureNodes clk) = some w → 0 ≤ w) ↔
      (∀ s t d, LaunchToCapturePath (mkK7Dag numNodes edges launchNodes captureNodes clk) s t d →
        d + clk.setupPs + clk.uncertaintyPs - clk.skewPs ≤ clk.periodPs) := by
  rw [wns_nonneg_iff_all_paths_within_period _ htopo]
  simp only [AllPathsWithinPeriod, mkK7Dag, K7ClockConstraint.effectivePeriod]
  constructor <;> intro h s t d hp <;> have h1 := h s t d hp <;> omega

/-! ### Executable Kintex-7 STA Witnesses -/

/-- 200 MHz Kintex-7 clock constraint (5000 ps period, 180 ps setup, 90 ps uncertainty, 20 ps skew). -/
def k7Clk200MHz : K7ClockConstraint :=
  { periodPs := 5000, setupPs := 180, uncertaintyPs := 90, skewPs := 20 }

/-- 500 MHz Kintex-7 clock constraint (2000 ps period, same margins). -/
def k7Clk500MHz : K7ClockConstraint :=
  { periodPs := 2000, setupPs := 180, uncertaintyPs := 90, skewPs := 20 }

/-- Reconvergent Kintex-7 diamond DAG:
    Node 0 (launch FDRE) → Node 1 (LUT6+net: 444 ps) → Node 3 (MUXF7+net: 538 ps)
                         → Node 2 (DSP48E1+net: 2160 ps) → Node 3 (LUT6+net: 444 ps)
    Node 3 → Node 4 (capture FDRE, net: 320 ps).
    Fast branch total: 444 + 538 + 320 = 1302 ps.
    Slow (critical) branch total: 2160 + 444 + 320 = 2924 ps. -/
def k7DiamondEdges : List WeightedEdge :=
  [ { src := 0, dst := 1, weight := k7CellDelayPs .lut6 + k7CellDelayPs .netInterconnect }
  , { src := 1, dst := 3, weight := k7CellDelayPs .muxf7 + k7CellDelayPs .netInterconnect }
  , { src := 0, dst := 2, weight := k7CellDelayPs .dsp48e1 + k7CellDelayPs .netInterconnect }
  , { src := 2, dst := 3, weight := k7CellDelayPs .lut6 + k7CellDelayPs .netInterconnect }
  , { src := 3, dst := 4, weight := k7CellDelayPs .netInterconnect } ]

def k7Diamond200 : TimingDag :=
  mkK7Dag 5 k7DiamondEdges [0] [4] k7Clk200MHz

def k7Diamond500 : TimingDag :=
  mkK7Dag 5 k7DiamondEdges [0] [4] k7Clk500MHz

theorem witness_k7Diamond200_effective_period :
    k7Diamond200.clockPeriod = 4750 := by rfl

theorem witness_k7Diamond200_arrival_end :
    arrivalTime k7Diamond200 4 = some 2924 := by rfl

theorem witness_k7Diamond200_required_start :
    requiredTime k7Diamond200 0 = some 1826 := by rfl

theorem witness_k7Diamond200_wns :
    wns k7Diamond200 = some 1826 := by rfl

theorem witness_k7Diamond200_closed :
    timingClosedBool k7Diamond200 = true := by rfl

/-- On the 200 MHz diamond, the DSP branch (node 2) has tighter slack (1826 ps)
    than the fast LUT6/MUXF7 branch (node 1, slack 3448 ps). -/
theorem witness_k7Diamond200_branch_slacks :
    nodeSlack k7Diamond200 2 = some 1826 ∧ nodeSlack k7Diamond200 1 = some 3448 := by
  decide

/-- Under 500 MHz (effective period 1750 ps), the exact same DAG violates setup
    with WNS = 1750 - 2924 = -1174 ps. -/
theorem witness_k7Diamond500_wns_violation :
    wns k7Diamond500 = some (-1174) ∧ timingClosedBool k7Diamond500 = false := by
  decide

/-- Perturbed diamond where interconnect on the fast branch increases by +2000 ps,
    causing the fast branch to become the new critical path (3302 ps > 2924 ps)
    and monotonically reducing WNS from 1826 ps to 1448 ps. -/
def k7DiamondPerturbedEdges : List WeightedEdge :=
  [ { src := 0, dst := 1, weight := k7CellDelayPs .lut6 + k7CellDelayPs .netInterconnect + 2000 }
  , { src := 1, dst := 3, weight := k7CellDelayPs .muxf7 + k7CellDelayPs .netInterconnect }
  , { src := 0, dst := 2, weight := k7CellDelayPs .dsp48e1 + k7CellDelayPs .netInterconnect }
  , { src := 2, dst := 3, weight := k7CellDelayPs .lut6 + k7CellDelayPs .netInterconnect }
  , { src := 3, dst := 4, weight := k7CellDelayPs .netInterconnect } ]

def k7DiamondPerturbed200 : TimingDag :=
  mkK7Dag 5 k7DiamondPerturbedEdges [0] [4] k7Clk200MHz

theorem witness_k7Diamond_criticality_monotonicity :
    wns k7DiamondPerturbed200 = some 1448 ∧
    nodeSlack k7DiamondPerturbed200 1 = some 1448 ∧
    nodeSlack k7DiamondPerturbed200 2 = some 1826 := by
  decide

/-! ### Fail-Closed Negative Controls -/

/-- Buggy forward arrival engine that mistakenly takes `optMin` instead of `optMax`. -/
def buggyMinArrivalAux : Nat → TimingDag → Nat → Option Int
  | 0, g, v => arrivalBase g v
  | fuel + 1, g, v =>
    foldOptMin
      (fun e =>
        if e.dst == v && e.src < v then
          (buggyMinArrivalAux fuel g e.src).map (· + e.weight)
        else
          none)
      (arrivalBase g v)
      g.edges

/-- Negative Control 1: `buggyMinArrivalAux` computes 1302 ps on `k7Diamond500`
    (effective period 1750 ps) and falsely reports timing closure, missing the
    real 2924 ps setup violation! -/
theorem neg_control_buggy_min_arrival_misses_violation :
    buggyMinArrivalAux 4 k7Diamond500 4 = some 1302 ∧
    (1302 : Int) ≤ k7Diamond500.clockPeriod ∧
    timingClosedBool k7Diamond500 = false := by
  decide

/-- Negative Control 2: A non-topologically-ordered backward edge (`2 → 1`)
    is ignored by single-pass `e.src < v` forward propagation, proving why
    `TopoOrdered g` is an essential hypothesis of the soundness theorem. -/
def nonTopoDag : TimingDag :=
  { numNodes := 3
    edges := [ { src := 0, dst := 2, weight := 1000 }
             , { src := 2, dst := 1, weight := 1000 } ]
    launchNodes := [0]
    captureNodes := [1]
    clockPeriod := 1500 }

theorem neg_control_non_topo_misses_backward_edge :
    arrivalTime nonTopoDag 1 = none ∧
    timingClosedBool nonTopoDag = true ∧
    ¬ TopoOrdered nonTopoDag := by
  refine ⟨rfl, rfl, ?_⟩
  intro htopo
  have h := htopo { src := 2, dst := 1, weight := 1000 } (by simp [nonTopoDag])
  simp at h

end ZedVerify.Kintex7StaTopologicalSlackSound
