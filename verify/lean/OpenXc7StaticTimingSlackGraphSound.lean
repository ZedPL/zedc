/-
  Wave 88 — OpenXC7 Kintex-7 Static Timing Analysis (STA) DAG Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OpenXc7StaticTimingSlackGraphSound.lean

  Standalone zero-trust Lean 4.36 formalization (Init only, no Mathlib) proving
  the soundness and completeness of topological Static Timing Analysis (STA)
  for OpenXC7 Kintex-7 combinational timing DAGs:

    1. Option-Int Semilattice & Fold Algebra:
       Exact upper/lower bound and witness-extraction laws for `optMax` (-∞)
       and `optMin` (+∞) over edge folds.
    2. Combinational Path Semantics & Topological Acyclicity:
       Inductive path relation `CombPath g u v d`, path concatenation, strict
       acyclicity under `TopoOrdered g`, non-negative delay monotonicity, and
       exact setup-violation semantics (`ZeroSetupViolations g ↔ ¬ HasSetupViolation g`).
    3. Executable Topological Forward Arrival Time (`arrivalTable` / `arrival`):
       Linear-pass topological DP from node `0` to `numNodes - 1`, proved both
       sound (`arrival_upper_bound_path`: upper-bounds every launch-to-node path)
       and tight (`arrival_achievable_path`: realized by an actual longest path).
    4. Executable Topological Backward Required Time (`requiredTable` / `required`):
       Linear-pass reverse-topological DP from `numNodes - 1` down to `0`, proved
       both sound (`required_lower_bound_path`: lower-bounds every node-to-capture
       budget) and tight (`required_achievable_path`: realized by an actual
       tightest downstream path).
    5. Slack, Endpoint Closure, WNS, and Kintex-7 Clock/Delay Monotonicity:
       - `slack = required - arrival` (`slack_eq_sub`)
       - `endpoint_slack_nonneg_implies_zero_setup_violations`
       - `zero_setup_violations_implies_all_slacks_nonneg`
       - `endpoint_slack_iff_all_nodes_slack_iff_zero_violations`
       - `startpoint_slack_nonneg_implies_zero_setup_violations`
       - `node_slack_bounds_all_paths_through_node` & `critical_path_achieves_slack`
       - `endpointSlackNonNeg_sound_complete` (executable Bool decision procedure)
       - `wns_nonneg_iff_zero_setup_violations`
       - `kintex7_clock_period_scaling_preserves_closure`
    6. Fail-Closed Negative-Control Refutations (5 concrete counterexamples):
       - Buggy `min` arrival engine misses a reconvergent setup violation.
       - Buggy `max` required engine misses a fanout setup violation.
       - Buggy reversed slack sign (`arrival - required`) masks a setup violation.
       - Non-topologically-ordered backward edge causes single-pass STA to miss a violation.
       - Omitted Kintex-7 `setupPs + uncertaintyPs` margin masks a real setup violation.
    7. Executable `rfl`/`decide` Kintex-7 STA Witnesses (6 concrete circuits).

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/OpenXc7StaticTimingSlackGraphSound.lean
-/

namespace ZedVerify.OpenXc7StaticTimingSlackGraphSound

/-! ## Section 1: Option-Int Semilattice & Fold Algebra -/

/-- Maximum in the `Option Int` lattice where `none` represents `-∞`. -/
def optMax : Option Int → Option Int → Option Int
  | none, y => y
  | x, none => x
  | some a, some b => some (if a ≥ b then a else b)

/-- Minimum in the `Option Int` lattice where `none` represents `+∞`. -/
def optMin : Option Int → Option Int → Option Int
  | none, y => y
  | x, none => x
  | some a, some b => some (if a ≤ b then a else b)

/-- Shift an optional arrival time forward by an edge delay `d`. -/
def optAdd (x : Option Int) (d : Int) : Option Int :=
  match x with
  | none => none
  | some a => some (a + d)

/-- Shift an optional required time backward by an edge delay `d`. -/
def optSub (x : Option Int) (d : Int) : Option Int :=
  match x with
  | none => none
  | some r => some (r - d)

/-- Slack = required - arrival, defined when both are finite. -/
def optSlack (req arr : Option Int) : Option Int :=
  match req, arr with
  | some r, some a => some (r - a)
  | _, _ => none

theorem optMax_ge_left {x y : Option Int} {a : Int} (hx : x = some a) :
    ∃ m, optMax x y = some m ∧ a ≤ m := by
  subst hx
  cases y with
  | none => exact ⟨a, rfl, Int.le_refl a⟩
  | some b =>
    unfold optMax
    by_cases h : a ≥ b
    · simp [h]
    · simp [h]
      omega

theorem optMax_ge_right {x y : Option Int} {b : Int} (hy : y = some b) :
    ∃ m, optMax x y = some m ∧ b ≤ m := by
  subst hy
  cases x with
  | none => exact ⟨b, rfl, Int.le_refl b⟩
  | some a =>
    unfold optMax
    by_cases h : a ≥ b
    · exact ⟨a, by simp [h], h⟩
    · exact ⟨b, by simp [h], Int.le_refl b⟩

theorem optMax_eq_some_cases {x y : Option Int} {m : Int} (h : optMax x y = some m) :
    x = some m ∨ y = some m := by
  cases x with
  | none => exact Or.inr h
  | some a =>
    cases y with
    | none => exact Or.inl h
    | some b =>
      unfold optMax at h
      by_cases hab : a ≥ b
      · simp [hab] at h
        exact Or.inl (congrArg some h)
      · simp [hab] at h
        exact Or.inr (congrArg some h)

theorem optMin_le_left {x y : Option Int} {a : Int} (hx : x = some a) :
    ∃ m, optMin x y = some m ∧ m ≤ a := by
  subst hx
  cases y with
  | none => exact ⟨a, rfl, Int.le_refl a⟩
  | some b =>
    unfold optMin
    by_cases h : a ≤ b
    · simp [h]
    · simp [h]
      omega

theorem optMin_le_right {x y : Option Int} {b : Int} (hy : y = some b) :
    ∃ m, optMin x y = some m ∧ m ≤ b := by
  subst hy
  cases x with
  | none => exact ⟨b, rfl, Int.le_refl b⟩
  | some a =>
    unfold optMin
    by_cases h : a ≤ b
    · exact ⟨a, by simp [h], h⟩
    · exact ⟨b, by simp [h], Int.le_refl b⟩

theorem optMin_eq_some_cases {x y : Option Int} {m : Int} (h : optMin x y = some m) :
    x = some m ∨ y = some m := by
  cases x with
  | none => exact Or.inr h
  | some a =>
    cases y with
    | none => exact Or.inl h
    | some b =>
      unfold optMin at h
      by_cases hab : a ≤ b
      · simp [hab] at h
        exact Or.inl (congrArg some h)
      · simp [hab] at h
        exact Or.inr (congrArg some h)

theorem optMax_foldl_ge_init {α : Type} (f : α → Option Int) :
    ∀ (xs : List α) (init : Option Int) (a : Int),
      init = some a →
      ∃ m, xs.foldl (fun acc x => optMax acc (f x)) init = some m ∧ a ≤ m
  | [], init, a, hinit => ⟨a, hinit, Int.le_refl a⟩
  | x :: xs, init, a, hinit => by
    simp only [List.foldl_cons]
    obtain ⟨m1, hm1, hle1⟩ := optMax_ge_left (y := f x) hinit
    obtain ⟨m2, hm2, hle2⟩ := optMax_foldl_ge_init f xs (optMax init (f x)) m1 hm1
    exact ⟨m2, hm2, Int.le_trans hle1 hle2⟩

theorem optMax_foldl_ge_mem {α : Type} (f : α → Option Int) :
    ∀ (xs : List α) (init : Option Int) (x : α) (b : Int),
      x ∈ xs → f x = some b →
      ∃ m, xs.foldl (fun acc y => optMax acc (f y)) init = some m ∧ b ≤ m
  | [], _, _, _, hmem, _ => nomatch hmem
  | y :: ys, init, x, b, hmem, hfx => by
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hmem with
    | inl hxy =>
      subst hxy
      obtain ⟨m1, hm1, hle1⟩ := optMax_ge_right (x := init) hfx
      obtain ⟨m2, hm2, hle2⟩ := optMax_foldl_ge_init f ys (optMax init (f x)) m1 hm1
      exact ⟨m2, hm2, Int.le_trans hle1 hle2⟩
    | inr htail =>
      exact optMax_foldl_ge_mem f ys (optMax init (f y)) x b htail hfx

theorem optMax_foldl_witness {α : Type} (f : α → Option Int) :
    ∀ (xs : List α) (init : Option Int) (m : Int),
      xs.foldl (fun acc y => optMax acc (f y)) init = some m →
      init = some m ∨ ∃ x, x ∈ xs ∧ f x = some m
  | [], init, m, h => Or.inl h
  | y :: ys, init, m, h => by
    simp only [List.foldl_cons] at h
    cases optMax_foldl_witness f ys (optMax init (f y)) m h with
    | inl hhead =>
      cases optMax_eq_some_cases hhead with
      | inl hinit => exact Or.inl hinit
      | inr hfy => exact Or.inr ⟨y, List.mem_cons_self, hfy⟩
    | inr htail =>
      obtain ⟨x, hxmem, hfx⟩ := htail
      exact Or.inr ⟨x, List.mem_cons_of_mem y hxmem, hfx⟩

theorem optMin_foldl_le_init {α : Type} (f : α → Option Int) :
    ∀ (xs : List α) (init : Option Int) (a : Int),
      init = some a →
      ∃ m, xs.foldl (fun acc x => optMin acc (f x)) init = some m ∧ m ≤ a
  | [], init, a, hinit => ⟨a, hinit, Int.le_refl a⟩
  | x :: xs, init, a, hinit => by
    simp only [List.foldl_cons]
    obtain ⟨m1, hm1, hle1⟩ := optMin_le_left (y := f x) hinit
    obtain ⟨m2, hm2, hle2⟩ := optMin_foldl_le_init f xs (optMin init (f x)) m1 hm1
    exact ⟨m2, hm2, Int.le_trans hle2 hle1⟩

theorem optMin_foldl_le_mem {α : Type} (f : α → Option Int) :
    ∀ (xs : List α) (init : Option Int) (x : α) (b : Int),
      x ∈ xs → f x = some b →
      ∃ m, xs.foldl (fun acc y => optMin acc (f y)) init = some m ∧ m ≤ b
  | [], _, _, _, hmem, _ => nomatch hmem
  | y :: ys, init, x, b, hmem, hfx => by
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hmem with
    | inl hxy =>
      subst hxy
      obtain ⟨m1, hm1, hle1⟩ := optMin_le_right (x := init) hfx
      obtain ⟨m2, hm2, hle2⟩ := optMin_foldl_le_init f ys (optMin init (f x)) m1 hm1
      exact ⟨m2, hm2, Int.le_trans hle2 hle1⟩
    | inr htail =>
      exact optMin_foldl_le_mem f ys (optMin init (f y)) x b htail hfx

theorem optMin_foldl_witness {α : Type} (f : α → Option Int) :
    ∀ (xs : List α) (init : Option Int) (m : Int),
      xs.foldl (fun acc y => optMin acc (f y)) init = some m →
      init = some m ∨ ∃ x, x ∈ xs ∧ f x = some m
  | [], init, m, h => Or.inl h
  | y :: ys, init, m, h => by
    simp only [List.foldl_cons] at h
    cases optMin_foldl_witness f ys (optMin init (f y)) m h with
    | inl hhead =>
      cases optMin_eq_some_cases hhead with
      | inl hinit => exact Or.inl hinit
      | inr hfy => exact Or.inr ⟨y, List.mem_cons_self, hfy⟩
    | inr htail =>
      obtain ⟨x, hxmem, hfx⟩ := htail
      exact Or.inr ⟨x, List.mem_cons_of_mem y hxmem, hfx⟩

/-! ## Section 2: OpenXC7 Kintex-7 Timing Graph & Combinational Path Semantics -/

/-- Directed combinational timing arc (cell + PIP routing delay in picoseconds). -/
structure TimingEdge where
  src   : Nat
  dst   : Nat
  delay : Int
  deriving DecidableEq, Repr

/-- OpenXC7 Kintex-7 STA timing graph over nodes `0 .. numNodes - 1`. -/
structure TimingGraph where
  numNodes   : Nat
  edges      : List TimingEdge
  launchAt   : Nat → Option Int
  captureReq : Nat → Option Int

/-- Kintex-7 synchronous clock domain timing parameters (in picoseconds). -/
structure Kintex7ClockSpec where
  periodPs      : Int
  clkToQPs      : Int
  setupPs       : Int
  skewPs        : Int
  uncertaintyPs : Int
  deriving DecidableEq, Repr

/-- Endpoint capture required time for a Kintex-7 synchronous register D-pin. -/
def Kintex7ClockSpec.endpointRequired (clk : Kintex7ClockSpec) : Int :=
  clk.periodPs - clk.setupPs + clk.skewPs - clk.uncertaintyPs

/-- Topological ordering invariant: every combinational arc goes strictly forward
    and stays within `0 .. numNodes - 1`. -/
def TopoOrdered (g : TimingGraph) : Prop :=
  ∀ e ∈ g.edges, e.src < e.dst ∧ e.dst < g.numNodes

/-- Physical non-negative arc delay invariant. -/
def NonNegDelays (g : TimingGraph) : Prop :=
  ∀ e ∈ g.edges, 0 ≤ e.delay

/-- Combinational path from node `u` to node `v` with total accumulated delay `d`. -/
inductive CombPath (g : TimingGraph) : Nat → Nat → Int → Prop where
  | refl (v : Nat) (hv : v < g.numNodes) : CombPath g v v 0
  | step {u v w : Nat} {d2 : Int} (e : TimingEdge)
      (he : e ∈ g.edges) (hsrc : e.src = u) (hdst : e.dst = v)
      (hrest : CombPath g v w d2) :
      CombPath g u w (e.delay + d2)

theorem combPath_endpoints_lt {g : TimingGraph} (htopo : TopoOrdered g)
    {u v : Nat} {d : Int} (hp : CombPath g u v d) :
    u < g.numNodes ∧ v < g.numNodes := by
  induction hp with
  | refl v hv => exact ⟨hv, hv⟩
  | step e he hsrc _ _ ih =>
    have hlt := htopo e he
    exact ⟨by omega, ih.2⟩

theorem combPath_trans {g : TimingGraph} {u v w : Nat} {d1 d2 : Int}
    (p1 : CombPath g u v d1) (p2 : CombPath g v w d2) :
    CombPath g u w (d1 + d2) := by
  induction p1 with
  | refl _ _ =>
    simpa [Int.zero_add] using p2
  | step e he hsrc hdst _ ih =>
    have h := CombPath.step e he hsrc hdst (ih p2)
    simpa [Int.add_assoc] using h

theorem combPath_snoc {g : TimingGraph} {u v w : Nat} {d1 : Int}
    (htopo : TopoOrdered g) (p : CombPath g u v d1)
    (e : TimingEdge) (he : e ∈ g.edges) (hsrc : e.src = v) (hdst : e.dst = w) :
    CombPath g u w (d1 + e.delay) := by
  have hw : w < g.numNodes := hdst ▸ (htopo e he).2
  have p2 : CombPath g v w (e.delay + 0) :=
    CombPath.step e he hsrc hdst (CombPath.refl w hw)
  have h := combPath_trans p p2
  simpa [Int.add_zero] using h

theorem combPath_topo_le {g : TimingGraph} (htopo : TopoOrdered g)
    {u v : Nat} {d : Int} (hp : CombPath g u v d) :
    u ≤ v := by
  induction hp with
  | refl _ _ => exact Nat.le_refl _
  | step e he hsrc hdst _ ih =>
    have hlt := htopo e he
    omega

/-- Topological ordering rules out all non-empty combinational cycles. -/
theorem combPath_acyclic {g : TimingGraph} (htopo : TopoOrdered g)
    {u v : Nat} {d : Int} (hp : CombPath g u v d)
    (e : TimingEdge) (he : e ∈ g.edges) (hsrc : e.src = v) (hdst : e.dst = u) :
    False := by
  have hle := combPath_topo_le htopo hp
  have hlt := htopo e he
  omega

theorem combPath_nonneg_delay {g : TimingGraph} (hnn : NonNegDelays g)
    {u v : Nat} {d : Int} (hp : CombPath g u v d) :
    0 ≤ d := by
  induction hp with
  | refl _ _ => exact Int.le_refl 0
  | step e he _ _ _ ih =>
    have hd := hnn e he
    omega

/-- A specific path `s →* t` of delay `d` satisfies setup timing. -/
def PathSetupOk (g : TimingGraph) (s t : Nat) (d : Int) : Prop :=
  ∀ a0 req, g.launchAt s = some a0 → g.captureReq t = some req → a0 + d ≤ req

/-- Zero setup violations across every combinational path in the timing graph. -/
def ZeroSetupViolations (g : TimingGraph) : Prop :=
  ∀ s t d, CombPath g s t d → PathSetupOk g s t d

/-- Existence of at least one setup violation along a combinational path. -/
def HasSetupViolation (g : TimingGraph) : Prop :=
  ∃ s t d a0 req,
    CombPath g s t d ∧ g.launchAt s = some a0 ∧ g.captureReq t = some req ∧ req < a0 + d

theorem zeroSetupViolations_iff_no_violation (g : TimingGraph) :
    ZeroSetupViolations g ↔ ¬ HasSetupViolation g := by
  constructor
  · intro hok ⟨s, t, d, a0, req, hp, hl, hc, hlt⟩
    have hle := hok s t d hp a0 req hl hc
    omega
  · intro hno s t d hp a0 req hl hc
    by_cases hle : a0 + d ≤ req
    · exact hle
    · exfalso
      exact hno ⟨s, t, d, a0, req, hp, hl, hc, by omega⟩

/-! ## Section 3: Executable Topological Forward Arrival Time -/

/-- One step of the forward arrival sweep for node `v = tbl.length`. -/
def stepArrival (g : TimingGraph) (tbl : List (Option Int)) : Option Int :=
  let v := tbl.length
  g.edges.foldl (fun acc e =>
    optMax acc (if e.dst == v && e.src < v then
      match tbl[e.src]? with
      | some a => optAdd a e.delay
      | none => none
    else none)) (g.launchAt v)

/-- Build the forward arrival-time table for nodes `0 .. k - 1`. -/
def arrivalTableAux (g : TimingGraph) : Nat → List (Option Int)
  | 0 => []
  | k + 1 =>
    let tbl := arrivalTableAux g k
    tbl ++ [stepArrival g tbl]

/-- Executable forward arrival-time table for all nodes `0 .. g.numNodes - 1`. -/
def arrivalTable (g : TimingGraph) : List (Option Int) :=
  arrivalTableAux g g.numNodes

/-- Lookup the computed forward arrival time of node `v`. -/
def arrival (g : TimingGraph) (v : Nat) : Option Int :=
  match (arrivalTable g)[v]? with
  | some a => a
  | none => none

theorem arrivalTableAux_length (g : TimingGraph) :
    ∀ k, (arrivalTableAux g k).length = k
  | 0 => rfl
  | k + 1 => by
    simp [arrivalTableAux, arrivalTableAux_length g k]

theorem arrivalTable_length (g : TimingGraph) :
    (arrivalTable g).length = g.numNodes :=
  arrivalTableAux_length g g.numNodes

theorem arrivalTableAux_getElem_lt (g : TimingGraph) :
    ∀ (k v : Nat), v < k →
      (arrivalTableAux g (k + 1))[v]? = (arrivalTableAux g k)[v]? := by
  intro k v hvk
  simp only [arrivalTableAux]
  have hlen : v < (arrivalTableAux g k).length := by
    rw [arrivalTableAux_length]
    exact hvk
  exact List.getElem?_append_left hlen

theorem arrivalTableAux_getElem_eq (g : TimingGraph) (k : Nat) :
    (arrivalTableAux g (k + 1))[k]? = some (stepArrival g (arrivalTableAux g k)) := by
  simp only [arrivalTableAux]
  have hlen : (arrivalTableAux g k).length = k := arrivalTableAux_length g k
  rw [List.getElem?_append_right (by omega)]
  simp [hlen]

theorem arrivalTableAux_getElem_le (g : TimingGraph) :
    ∀ (m k v : Nat), v < k → k ≤ m →
      (arrivalTableAux g m)[v]? = (arrivalTableAux g k)[v]? := by
  intro m
  induction m with
  | zero =>
    intro k v hvk hkm
    omega
  | succ m ih =>
    intro k v hvk hkm
    by_cases hEq : k = m + 1
    · subst hEq
      rfl
    · have hk_le : k ≤ m := by omega
      rw [arrivalTableAux_getElem_lt g m v (by omega)]
      exact ih k v hvk hk_le

theorem arrival_eq_table_get (g : TimingGraph) {v : Nat} (hv : v < g.numNodes) :
    (arrivalTable g)[v]? = some (arrival g v) := by
  unfold arrival
  have hlen : v < (arrivalTable g).length := by
    rw [arrivalTable_length]
    exact hv
  cases hget : (arrivalTable g)[v]? with
  | none =>
    exfalso
    have hge := List.getElem?_eq_none_iff.mp hget
    omega
  | some a => rfl

/-- Exact DP recurrence satisfied by the executable forward arrival table. -/
theorem arrival_unfold (g : TimingGraph) {v : Nat} (hv : v < g.numNodes) :
    arrival g v =
      g.edges.foldl (fun acc e =>
        optMax acc (if e.dst == v && e.src < v then optAdd (arrival g e.src) e.delay else none))
        (g.launchAt v) := by
  have h1 : (arrivalTable g)[v]? = (arrivalTableAux g (v + 1))[v]? :=
    arrivalTableAux_getElem_le g g.numNodes (v + 1) v (Nat.lt_succ_self v) hv
  rw [arrivalTableAux_getElem_eq] at h1
  have h2 := arrival_eq_table_get g hv
  rw [h1] at h2
  have hstep : arrival g v = stepArrival g (arrivalTableAux g v) := Option.some.inj h2.symm
  rw [hstep]
  unfold stepArrival
  have hlen : (arrivalTableAux g v).length = v := arrivalTableAux_length g v
  rw [hlen]
  have hfun : ∀ (es : List TimingEdge) (init : Option Int),
      es.foldl (fun acc e =>
        optMax acc (if e.dst == v && e.src < v then
          match (arrivalTableAux g v)[e.src]? with
          | some a => optAdd a e.delay
          | none => none
        else none)) init =
      es.foldl (fun acc e =>
        optMax acc (if e.dst == v && e.src < v then optAdd (arrival g e.src) e.delay else none))
        init := by
    intro es
    induction es with
    | nil => intro init; rfl
    | cons e es ih =>
      intro init
      simp only [List.foldl_cons]
      have hterm :
          (if e.dst == v && e.src < v then
            match (arrivalTableAux g v)[e.src]? with
            | some a => optAdd a e.delay
            | none => none
          else none) =
          (if e.dst == v && e.src < v then optAdd (arrival g e.src) e.delay else none) := by
        by_cases hc : e.dst == v && e.src < v
        · simp only [hc, ↓reduceIte]
          have hsrc_lt : e.src < v := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact hc.2
          have hget1 : (arrivalTable g)[e.src]? = (arrivalTableAux g v)[e.src]? :=
            arrivalTableAux_getElem_le g g.numNodes v e.src hsrc_lt (Nat.le_of_lt hv)
          have hget2 := arrival_eq_table_get g (Nat.lt_trans hsrc_lt hv)
          rw [hget1] at hget2
          rw [hget2]
        · simp [hc]
      rw [hterm]
      exact ih _
  exact hfun g.edges (g.launchAt v)

theorem arrival_ge_launch (g : TimingGraph) {v : Nat} (hv : v < g.numNodes)
    {a0 : Int} (hl : g.launchAt v = some a0) :
    ∃ av, arrival g v = some av ∧ a0 ≤ av := by
  rw [arrival_unfold g hv]
  exact optMax_foldl_ge_init
    (fun e => if e.dst == v && e.src < v then optAdd (arrival g e.src) e.delay else none)
    g.edges (g.launchAt v) a0 hl

theorem arrival_edge_relax {g : TimingGraph} (htopo : TopoOrdered g)
    {e : TimingEdge} (he : e ∈ g.edges) {au : Int} (hau : arrival g e.src = some au) :
    ∃ av, arrival g e.dst = some av ∧ au + e.delay ≤ av := by
  have hlt := htopo e he
  rw [arrival_unfold g hlt.2]
  have hf : (if e.dst == e.dst && e.src < e.dst then optAdd (arrival g e.src) e.delay else none) =
      some (au + e.delay) := by
    simp [hlt.1, hau, optAdd]
  exact optMax_foldl_ge_mem
    (fun e' => if e'.dst == e.dst && e'.src < e.dst then optAdd (arrival g e'.src) e'.delay else none)
    g.edges (g.launchAt e.dst) e (au + e.delay) he hf

/-- Forward Arrival Soundness: for every combinational path `s →* v` of delay `d`
    starting from a launch time `a0`, the computed arrival time at `v` exists and
    upper-bounds `a0 + d`. -/
theorem arrival_upper_bound_path {g : TimingGraph} (htopo : TopoOrdered g)
    {s v : Nat} {d : Int} (hp : CombPath g s v d)
    {a0 : Int} (hl : g.launchAt s = some a0) :
    ∃ av, arrival g v = some av ∧ a0 + d ≤ av := by
  induction hp generalizing a0 with
  | refl v hv =>
    obtain ⟨av, hav, hle⟩ := arrival_ge_launch g hv hl
    exact ⟨av, hav, by omega⟩
  | step e he hsrc hdst hrest ih =>
    have hlt := htopo e he
    have hs_lt : e.src < g.numNodes := Nat.lt_trans hlt.1 hlt.2
    obtain ⟨au, hau, hle_u⟩ := arrival_ge_launch g (hsrc ▸ hs_lt) hl
    obtain ⟨av, hav, hle_v⟩ := arrival_edge_relax htopo he (hsrc.symm ▸ hau)
    have hpush : ∀ {x y : Nat} {d' : Int}, CombPath g x y d' →
        ∀ {ax : Int}, arrival g x = some ax →
        ∃ ay, arrival g y = some ay ∧ ax + d' ≤ ay := by
      intro x y d' hp'
      induction hp' with
      | refl z _ =>
        intro az haz
        exact ⟨az, haz, by omega⟩
      | step e' he' hsrc' hdst' _ ih' =>
        intro ax hax
        obtain ⟨aw, haw, hle_w⟩ := arrival_edge_relax htopo he' (hsrc'.symm ▸ hax)
        obtain ⟨ay, hay, hle_y⟩ := ih' (hdst' ▸ haw)
        exact ⟨ay, hay, by omega⟩
    obtain ⟨aw, haw, hle_w⟩ := hpush hrest (hdst ▸ hav)
    exact ⟨aw, haw, by omega⟩

/-- Forward Arrival Tightness (Exactness): every finite arrival time `av` at node `v`
    is realized by an actual startpoint-to-`v` combinational path of total arrival `av`. -/
theorem arrival_achievable_path {g : TimingGraph} (htopo : TopoOrdered g) :
    ∀ (v : Nat), v < g.numNodes → ∀ (av : Int), arrival g v = some av →
      ∃ s a0 d, g.launchAt s = some a0 ∧ CombPath g s v d ∧ a0 + d = av := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv av hav
    rw [arrival_unfold g hv] at hav
    cases optMax_foldl_witness
      (fun e => if e.dst == v && e.src < v then optAdd (arrival g e.src) e.delay else none)
      g.edges (g.launchAt v) av hav with
    | inl hlaunch =>
      exact ⟨v, av, 0, hlaunch, CombPath.refl v hv, by omega⟩
    | inr hedge =>
      obtain ⟨e, hemem, hfe⟩ := hedge
      by_cases hc : e.dst == v && e.src < v
      · simp only [hc, ↓reduceIte] at hfe
        have hdst : e.dst = v := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          exact hc.1
        have hsrc_lt : e.src < v := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          exact hc.2
        cases hau : arrival g e.src with
        | none =>
          simp [hau, optAdd] at hfe
        | some au =>
          simp only [hau, optAdd, Option.some.injEq] at hfe
          obtain ⟨s, a0, d1, hls, hp1, hsum⟩ :=
            ih e.src hsrc_lt (Nat.lt_trans hsrc_lt hv) au hau
          have hp2 : CombPath g s v (d1 + e.delay) :=
            combPath_snoc htopo hp1 e hemem rfl hdst
          exact ⟨s, a0, d1 + e.delay, hls, hp2, by omega⟩
      · simp [hc] at hfe

/-- Forward Arrival Exactness Theorem: `arrival g v` equals the exact longest-path
    arrival time across all combinational paths from startpoints to `v`. -/
theorem arrival_exact_longest_path {g : TimingGraph} (htopo : TopoOrdered g)
    {v : Nat} (hv : v < g.numNodes) {av : Int} (hav : arrival g v = some av) :
    (∀ s a0 d, g.launchAt s = some a0 → CombPath g s v d → a0 + d ≤ av) ∧
    (∃ s a0 d, g.launchAt s = some a0 ∧ CombPath g s v d ∧ a0 + d = av) := by
  constructor
  · intro s a0 d hl hp
    obtain ⟨av', hav', hle⟩ := arrival_upper_bound_path htopo hp hl
    rw [hav] at hav'
    have hEq := Option.some.inj hav'
    omega
  · exact arrival_achievable_path htopo v hv av hav

/-! ## Section 4: Executable Topological Backward Required Time -/

/-- One step of the reverse-topological required-time sweep.
    `tbl` holds required times for nodes `v + 1 .. g.numNodes - 1`
    where node `w` (`v + 1 ≤ w < g.numNodes`) sits at index `w - (v + 1)`. -/
def stepRequired (g : TimingGraph) (v : Nat) (tbl : List (Option Int)) : Option Int :=
  g.edges.foldl (fun acc e =>
    optMin acc (if e.src == v && v < e.dst then
      match tbl[e.dst - (v + 1)]? with
      | some r => optSub r e.delay
      | none => none
    else none)) (g.captureReq v)

/-- Build the suffix required-time table for nodes `g.numNodes - k .. g.numNodes - 1`. -/
def requiredTableAux (g : TimingGraph) : Nat → List (Option Int)
  | 0 => []
  | k + 1 =>
    let tbl := requiredTableAux g k
    let v := g.numNodes - (k + 1)
    stepRequired g v tbl :: tbl

/-- Executable backward required-time table for all nodes `0 .. g.numNodes - 1`. -/
def requiredTable (g : TimingGraph) : List (Option Int) :=
  requiredTableAux g g.numNodes

/-- Lookup the computed backward required time of node `v`. -/
def required (g : TimingGraph) (v : Nat) : Option Int :=
  match (requiredTable g)[v]? with
  | some r => r
  | none => none

theorem requiredTableAux_length (g : TimingGraph) :
    ∀ k, (requiredTableAux g k).length = k
  | 0 => rfl
  | k + 1 => by
    simp [requiredTableAux, requiredTableAux_length g k]

theorem requiredTable_length (g : TimingGraph) :
    (requiredTable g).length = g.numNodes :=
  requiredTableAux_length g g.numNodes

theorem requiredTableAux_getElem_eq (g : TimingGraph) (k : Nat) :
    (requiredTableAux g (k + 1))[0]? =
      some (stepRequired g (g.numNodes - (k + 1)) (requiredTableAux g k)) := rfl

theorem requiredTableAux_getElem_succ (g : TimingGraph) (k i : Nat) :
    (requiredTableAux g (k + 1))[i + 1]? = (requiredTableAux g k)[i]? := rfl

theorem requiredTableAux_getElem_shift (g : TimingGraph) :
    ∀ (m k i : Nat), k ≤ m →
      (requiredTableAux g m)[(m - k) + i]? = (requiredTableAux g k)[i]? := by
  intro m
  induction m with
  | zero =>
    intro k i hkm
    have hk : k = 0 := by omega
    subst hk
    rfl
  | succ m ih =>
    intro k i hkm
    by_cases hEq : k = m + 1
    · subst hEq
      simp
    · have hk_le : k ≤ m := by omega
      have hidx : (m + 1 - k) + i = (m - k + i) + 1 := by omega
      rw [hidx, requiredTableAux_getElem_succ]
      exact ih k i hk_le

theorem required_eq_table_get (g : TimingGraph) {v : Nat} (hv : v < g.numNodes) :
    (requiredTable g)[v]? = some (required g v) := by
  unfold required
  have hlen : v < (requiredTable g).length := by
    rw [requiredTable_length]
    exact hv
  cases hget : (requiredTable g)[v]? with
  | none =>
    exfalso
    have hge := List.getElem?_eq_none_iff.mp hget
    omega
  | some r => rfl

/-- Exact backward DP recurrence satisfied by the executable required-time table. -/
theorem required_unfold (g : TimingGraph) {v : Nat} (hv : v < g.numNodes) :
    required g v =
      g.edges.foldl (fun acc e =>
        optMin acc (if e.src == v && v < e.dst && e.dst < g.numNodes then
          optSub (required g e.dst) e.delay
        else none))
        (g.captureReq v) := by
  let k := g.numNodes - v - 1
  have hk1 : k + 1 = g.numNodes - v := by omega
  have hkn : k + 1 ≤ g.numNodes := by omega
  have hshift := requiredTableAux_getElem_shift g g.numNodes (k + 1) 0 hkn
  have hv_idx : g.numNodes - (k + 1) + 0 = v := by omega
  rw [hv_idx] at hshift
  have hget := required_eq_table_get g hv
  unfold requiredTable at hget
  rw [hshift, requiredTableAux_getElem_eq] at hget
  have hv_eq : g.numNodes - (k + 1) = v := by omega
  rw [hv_eq] at hget
  have hstep : required g v = stepRequired g v (requiredTableAux g k) :=
    Option.some.inj hget.symm
  rw [hstep]
  unfold stepRequired
  have hfun : ∀ (es : List TimingEdge) (init : Option Int),
      es.foldl (fun acc e =>
        optMin acc (if e.src == v && v < e.dst then
          match (requiredTableAux g k)[e.dst - (v + 1)]? with
          | some r => optSub r e.delay
          | none => none
        else none)) init =
      es.foldl (fun acc e =>
        optMin acc (if e.src == v && v < e.dst && e.dst < g.numNodes then
          optSub (required g e.dst) e.delay
        else none)) init := by
    intro es
    induction es with
    | nil => intro init; rfl
    | cons e es ih =>
      intro init
      simp only [List.foldl_cons]
      have hterm :
          (if e.src == v && v < e.dst then
            match (requiredTableAux g k)[e.dst - (v + 1)]? with
            | some r => optSub r e.delay
            | none => none
          else none) =
          (if e.src == v && v < e.dst && e.dst < g.numNodes then
            optSub (required g e.dst) e.delay
          else none) := by
        by_cases hc1 : e.src == v && v < e.dst
        · simp only [hc1, ↓reduceIte, Bool.true_and]
          have hv_lt : v < e.dst := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
            exact hc1.2
          by_cases hdst_lt : e.dst < g.numNodes
          · simp only [hdst_lt, decide_true, ↓reduceIte]
            have hsh := requiredTableAux_getElem_shift g g.numNodes k (e.dst - (v + 1)) (by omega)
            have hidx : g.numNodes - k + (e.dst - (v + 1)) = e.dst := by omega
            rw [hidx] at hsh
            have hget_dst := required_eq_table_get g hdst_lt
            unfold requiredTable at hget_dst
            rw [hsh] at hget_dst
            rw [hget_dst]
          · have hge : (requiredTableAux g k).length ≤ e.dst - (v + 1) := by
              rw [requiredTableAux_length]
              omega
            rw [List.getElem?_eq_none hge]
            simp [hdst_lt]
        · simp [hc1]
      rw [hterm]
      exact ih _
  exact hfun g.edges (g.captureReq v)

theorem required_le_capture (g : TimingGraph) {v : Nat} (hv : v < g.numNodes)
    {r0 : Int} (hc : g.captureReq v = some r0) :
    ∃ rv, required g v = some rv ∧ rv ≤ r0 := by
  rw [required_unfold g hv]
  exact optMin_foldl_le_init
    (fun e => if e.src == v && v < e.dst && e.dst < g.numNodes then
      optSub (required g e.dst) e.delay else none)
    g.edges (g.captureReq v) r0 hc

theorem required_edge_relax {g : TimingGraph} (htopo : TopoOrdered g)
    {e : TimingEdge} (he : e ∈ g.edges) {rv : Int} (hrv : required g e.dst = some rv) :
    ∃ ru, required g e.src = some ru ∧ ru ≤ rv - e.delay := by
  have hlt := htopo e he
  have hsrc_lt : e.src < g.numNodes := Nat.lt_trans hlt.1 hlt.2
  rw [required_unfold g hsrc_lt]
  have hf :
      (if e.src == e.src && e.src < e.dst && e.dst < g.numNodes then
        optSub (required g e.dst) e.delay else none) =
      some (rv - e.delay) := by
    simp [hlt.1, hlt.2, hrv, optSub]
  exact optMin_foldl_le_mem
    (fun e' => if e'.src == e.src && e.src < e'.dst && e'.dst < g.numNodes then
      optSub (required g e'.dst) e'.delay else none)
    g.edges (g.captureReq e.src) e (rv - e.delay) he hf

/-- Backward Required Soundness: for every combinational path `u →* t` of delay `d`
    ending at a capture requirement `rt`, the computed required time at `u` exists
    and is at most `rt - d`. -/
theorem required_lower_bound_path {g : TimingGraph} (htopo : TopoOrdered g)
    {u t : Nat} {d : Int} (hp : CombPath g u t d)
    {rt : Int} (hc : g.captureReq t = some rt) :
    ∃ ru, required g u = some ru ∧ ru ≤ rt - d := by
  induction hp with
  | refl v hv =>
    obtain ⟨rv, hrv, hle⟩ := required_le_capture g hv hc
    exact ⟨rv, hrv, by omega⟩
  | step e he hsrc hdst _ ih =>
    obtain ⟨rv, hrv, hle_v⟩ := ih hc
    obtain ⟨ru, hru, hle_u⟩ := required_edge_relax htopo he (hdst.symm ▸ hrv)
    exact ⟨ru, hsrc ▸ hru, by omega⟩

/-- Backward Required Tightness (Exactness): every finite required time `ru` at `u`
    is realized by an actual `u`-to-endpoint combinational path of budget `rt - d = ru`. -/
theorem required_achievable_path (g : TimingGraph) :
    ∀ (rem : Nat) (u : Nat), u < g.numNodes → g.numNodes - u ≤ rem →
      ∀ (ru : Int), required g u = some ru →
      ∃ t rt d, g.captureReq t = some rt ∧ CombPath g u t d ∧ ru = rt - d := by
  intro rem
  induction rem with
  | zero =>
    intro u hu hrem
    omega
  | succ rem ih =>
    intro u hu hrem ru hru
    rw [required_unfold g hu] at hru
    cases optMin_foldl_witness
      (fun e => if e.src == u && u < e.dst && e.dst < g.numNodes then
        optSub (required g e.dst) e.delay else none)
      g.edges (g.captureReq u) ru hru with
    | inl hcap =>
      exact ⟨u, ru, 0, hcap, CombPath.refl u hu, by omega⟩
    | inr hedge =>
      obtain ⟨e, hemem, hfe⟩ := hedge
      by_cases hc : e.src == u && u < e.dst && e.dst < g.numNodes
      · simp only [hc, ↓reduceIte] at hfe
        have hsrc : e.src = u := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          exact hc.1.1
        have hu_lt : u < e.dst := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          exact hc.1.2
        have hdst_lt : e.dst < g.numNodes := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          exact hc.2
        cases hrv : required g e.dst with
        | none =>
          simp [hrv, optSub] at hfe
        | some rv =>
          simp only [hrv, optSub, Option.some.injEq] at hfe
          obtain ⟨t, rt, d2, hct, hp2, hreq⟩ :=
            ih e.dst hdst_lt (by omega) rv hrv
          have hp1 : CombPath g u t (e.delay + d2) :=
            CombPath.step e hemem hsrc rfl hp2
          exact ⟨t, rt, e.delay + d2, hct, hp1, by omega⟩
      · simp [hc] at hfe

/-- Backward Required Exactness Theorem: `required g u` equals the exact minimum
    `rt - d` over all combinational paths from `u` to capture endpoints. -/
theorem required_exact_tightest_bound {g : TimingGraph} (htopo : TopoOrdered g)
    {u : Nat} (hu : u < g.numNodes) {ru : Int} (hru : required g u = some ru) :
    (∀ t rt d, g.captureReq t = some rt → CombPath g u t d → ru ≤ rt - d) ∧
    (∃ t rt d, g.captureReq t = some rt ∧ CombPath g u t d ∧ ru = rt - d) := by
  constructor
  · intro t rt d hc hp
    obtain ⟨ru', hru', hle⟩ := required_lower_bound_path htopo hp hc
    rw [hru] at hru'
    have hEq := Option.some.inj hru'
    omega
  · exact required_achievable_path g g.numNodes u hu (Nat.sub_le _ _) ru hru

/-! ## Section 5: Slack, Endpoint Closure, WNS, and Kintex-7 Monotonicity -/

/-- Node slack `required(v) - arrival(v)`. -/
def slack (g : TimingGraph) (v : Nat) : Option Int :=
  optSlack (required g v) (arrival g v)

/-- Worst Negative Slack (minimum finite slack across all nodes `0 .. g.numNodes - 1`). -/
def wnsAux (g : TimingGraph) : Nat → Option Int
  | 0 => none
  | k + 1 => optMin (wnsAux g k) (slack g k)

def wns (g : TimingGraph) : Option Int :=
  wnsAux g g.numNodes

/-- Executable Boolean check: every capture endpoint with finite slack has `0 ≤ slack`. -/
def endpointSlackNonNegAux (g : TimingGraph) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      match g.captureReq k, slack g k with
      | some _, some s => decide (0 ≤ s)
      | _, _ => true
    ok && endpointSlackNonNegAux g k

def endpointSlackNonNeg (g : TimingGraph) : Bool :=
  endpointSlackNonNegAux g g.numNodes

/-- Executable Boolean check: every node with finite slack has `0 ≤ slack`. -/
def allNodesSlackNonNegAux (g : TimingGraph) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      match slack g k with
      | some s => decide (0 ≤ s)
      | none => true
    ok && allNodesSlackNonNegAux g k

def allNodesSlackNonNeg (g : TimingGraph) : Bool :=
  allNodesSlackNonNegAux g g.numNodes

theorem slack_eq_sub {g : TimingGraph} {v : Nat} {r a : Int}
    (hr : required g v = some r) (ha : arrival g v = some a) :
    slack g v = some (r - a) := by
  simp [slack, optSlack, hr, ha]

theorem slack_nonneg_iff_arrival_le_required {g : TimingGraph} {v : Nat} {r a : Int}
    (hr : required g v = some r) (ha : arrival g v = some a) :
    (∃ s, slack g v = some s ∧ 0 ≤ s) ↔ a ≤ r := by
  rw [slack_eq_sub hr ha]
  constructor
  · rintro ⟨s, hs, h0⟩
    have hEq := Option.some.inj hs
    omega
  · intro hle
    exact ⟨r - a, rfl, by omega⟩

/-- Every combinational path passing through `v` (`s →* v →* t`) has path margin
    at least `slack(v)`. -/
theorem node_slack_bounds_all_paths_through_node {g : TimingGraph} (htopo : TopoOrdered g)
    {s v t : Nat} {d1 d2 a0 rt sv : Int}
    (hp1 : CombPath g s v d1) (hp2 : CombPath g v t d2)
    (hl : g.launchAt s = some a0) (hc : g.captureReq t = some rt)
    (hs : slack g v = some sv) :
    sv ≤ rt - (a0 + (d1 + d2)) := by
  unfold slack optSlack at hs
  cases hrv : required g v with
  | none => simp [hrv] at hs
  | some rv =>
    cases hav : arrival g v with
    | none => simp [hrv, hav] at hs
    | some av =>
      simp only [hrv, hav, Option.some.injEq] at hs
      obtain ⟨av', hav', hle_a⟩ := arrival_upper_bound_path htopo hp1 hl
      obtain ⟨rv', hrv', hle_r⟩ := required_lower_bound_path htopo hp2 hc
      rw [hav] at hav'
      rw [hrv] at hrv'
      have haEq := Option.some.inj hav'
      have hrEq := Option.some.inj hrv'
      omega

/-- Critical Path Realization: for any node `v` with finite slack `sv`, there exists
    a full startpoint-to-endpoint path passing through `v` whose exact path slack
    equals `sv`. -/
theorem critical_path_achieves_slack {g : TimingGraph} (htopo : TopoOrdered g)
    {v : Nat} (hv : v < g.numNodes) {sv : Int} (hs : slack g v = some sv) :
    ∃ s t a0 rt d1 d2,
      g.launchAt s = some a0 ∧ g.captureReq t = some rt ∧
      CombPath g s v d1 ∧ CombPath g v t d2 ∧
      rt - (a0 + (d1 + d2)) = sv := by
  unfold slack optSlack at hs
  cases hrv : required g v with
  | none => simp [hrv] at hs
  | some rv =>
    cases hav : arrival g v with
    | none => simp [hrv, hav] at hs
    | some av =>
      simp only [hrv, hav, Option.some.injEq] at hs
      obtain ⟨s, a0, d1, hls, hp1, hsum1⟩ := arrival_achievable_path htopo v hv av hav
      obtain ⟨t, rt, d2, hct, hp2, hsum2⟩ :=
        required_achievable_path g g.numNodes v hv (Nat.sub_le _ _) rv hrv
      exact ⟨s, t, a0, rt, d1, d2, hls, hct, hp1, hp2, by omega⟩

/-- MAIN THEOREM 1 (Endpoint Slack Soundness):
    In a topologically ordered OpenXC7 STA DAG, non-negative slack on every capture
    endpoint implies ZERO setup violations on every combinational path. -/
theorem endpoint_slack_nonneg_implies_zero_setup_violations
    {g : TimingGraph} (htopo : TopoOrdered g)
    (hend : ∀ t rt st, t < g.numNodes → g.captureReq t = some rt →
      slack g t = some st → 0 ≤ st) :
    ZeroSetupViolations g := by
  intro s t d hp a0 rt hl hc
  have ht_lt : t < g.numNodes := (combPath_endpoints_lt htopo hp).2
  obtain ⟨at_, hat, hle_a⟩ := arrival_upper_bound_path htopo hp hl
  obtain ⟨rt_, hrt, hle_r⟩ := required_le_capture g ht_lt hc
  have hst : slack g t = some (rt_ - at_) := slack_eq_sub hrt hat
  have hnonneg : 0 ≤ rt_ - at_ := hend t rt (rt_ - at_) ht_lt hc hst
  omega

/-- MAIN THEOREM 2 (Universal Node Slack Completeness):
    If a topologically ordered timing graph has zero setup violations, then every
    node `v < g.numNodes` with finite slack has non-negative slack. -/
theorem zero_setup_violations_implies_all_slacks_nonneg
    {g : TimingGraph} (htopo : TopoOrdered g)
    (hzero : ZeroSetupViolations g) :
    ∀ v sv, v < g.numNodes → slack g v = some sv → 0 ≤ sv := by
  intro v sv hv hsv
  obtain ⟨s, t, a0, rt, d1, d2, hls, hct, hp1, hp2, hEq⟩ :=
    critical_path_achieves_slack htopo hv hsv
  have hp : CombPath g s t (d1 + d2) := combPath_trans hp1 hp2
  have hle := hzero s t (d1 + d2) hp a0 rt hls hct
  omega

/-- MAIN THEOREM 3 (Three-Way STA Closure Equivalence):
    Non-negative endpoint slack ↔ non-negative slack on all nodes ↔ zero setup violations. -/
theorem endpoint_slack_iff_all_nodes_slack_iff_zero_violations
    {g : TimingGraph} (htopo : TopoOrdered g) :
    ((∀ t rt st, t < g.numNodes → g.captureReq t = some rt → slack g t = some st → 0 ≤ st) ↔
     (∀ v sv, v < g.numNodes → slack g v = some sv → 0 ≤ sv)) ∧
    ((∀ v sv, v < g.numNodes → slack g v = some sv → 0 ≤ sv) ↔
     ZeroSetupViolations g) := by
  constructor
  · constructor
    · intro hend
      exact zero_setup_violations_implies_all_slacks_nonneg htopo
        (endpoint_slack_nonneg_implies_zero_setup_violations htopo hend)
    · intro hall t _ st ht _ hst
      exact hall t st ht hst
  · constructor
    · intro hall
      exact endpoint_slack_nonneg_implies_zero_setup_violations htopo
        (fun t _ st ht _ hst => hall t st ht hst)
    · exact zero_setup_violations_implies_all_slacks_nonneg htopo

/-- MAIN THEOREM 4 (Dual Startpoint Slack Soundness):
    Non-negative slack on every launch startpoint also implies zero setup violations. -/
theorem startpoint_slack_nonneg_implies_zero_setup_violations
    {g : TimingGraph} (htopo : TopoOrdered g)
    (hstart : ∀ s a0 ss, s < g.numNodes → g.launchAt s = some a0 →
      slack g s = some ss → 0 ≤ ss) :
    ZeroSetupViolations g := by
  intro s t d hp a0 rt hl hc
  have hs_lt : s < g.numNodes := (combPath_endpoints_lt htopo hp).1
  obtain ⟨as_, has, hle_a⟩ := arrival_ge_launch g hs_lt hl
  obtain ⟨rs_, hrs, hle_r⟩ := required_lower_bound_path htopo hp hc
  have hss : slack g s = some (rs_ - as_) := slack_eq_sub hrs has
  have hnonneg : 0 ≤ rs_ - as_ := hstart s a0 (rs_ - as_) hs_lt hl hss
  omega

theorem endpointSlackNonNegAux_iff (g : TimingGraph) :
    ∀ k, endpointSlackNonNegAux g k = true ↔
      (∀ t rt st, t < k → g.captureReq t = some rt → slack g t = some st → 0 ≤ st)
  | 0 => by
    constructor
    · intro _ t _ _ ht; omega
    · intro _; rfl
  | k + 1 => by
    simp only [endpointSlackNonNegAux, Bool.and_eq_true]
    rw [endpointSlackNonNegAux_iff g k]
    constructor
    · rintro ⟨hk, hprev⟩ t rt st ht hcap hst
      by_cases hEq : t = k
      · subst hEq
        simp [hcap, hst] at hk
        exact hk
      · exact hprev t rt st (by omega) hcap hst
    · intro hall
      constructor
      · cases hcap : g.captureReq k with
        | none => rfl
        | some rt =>
          cases hst : slack g k with
          | none => rfl
          | some st =>
            simp only [decide_eq_true_eq]
            exact hall k rt st (Nat.lt_succ_self k) hcap hst
      · intro t rt st ht hcap hst
        exact hall t rt st (Nat.lt_succ_of_lt ht) hcap hst

/-- MAIN THEOREM 5 (Executable Endpoint Checker Soundness & Completeness):
    `endpointSlackNonNeg g = true ↔ ZeroSetupViolations g` under `TopoOrdered g`. -/
theorem endpointSlackNonNeg_sound_complete {g : TimingGraph} (htopo : TopoOrdered g) :
    endpointSlackNonNeg g = true ↔ ZeroSetupViolations g := by
  unfold endpointSlackNonNeg
  rw [endpointSlackNonNegAux_iff]
  have hiff := endpoint_slack_iff_all_nodes_slack_iff_zero_violations htopo
  exact Iff.trans hiff.1 hiff.2

theorem allNodesSlackNonNegAux_iff (g : TimingGraph) :
    ∀ k, allNodesSlackNonNegAux g k = true ↔
      (∀ v sv, v < k → slack g v = some sv → 0 ≤ sv)
  | 0 => by
    constructor
    · intro _ v _ hv; omega
    · intro _; rfl
  | k + 1 => by
    simp only [allNodesSlackNonNegAux, Bool.and_eq_true]
    rw [allNodesSlackNonNegAux_iff g k]
    constructor
    · rintro ⟨hk, hprev⟩ v sv hv hsv
      by_cases hEq : v = k
      · subst hEq
        simp [hsv] at hk
        exact hk
      · exact hprev v sv (by omega) hsv
    · intro hall
      constructor
      · cases hsv : slack g k with
        | none => rfl
        | some sv =>
          simp only [decide_eq_true_eq]
          exact hall k sv (Nat.lt_succ_self k) hsv
      · intro v sv hv hsv
        exact hall v sv (Nat.lt_succ_of_lt hv) hsv

theorem allNodesSlackNonNeg_iff_endpointSlackNonNeg {g : TimingGraph} (htopo : TopoOrdered g) :
    allNodesSlackNonNeg g = true ↔ endpointSlackNonNeg g = true := by
  unfold allNodesSlackNonNeg endpointSlackNonNeg
  rw [allNodesSlackNonNegAux_iff, endpointSlackNonNegAux_iff]
  exact (endpoint_slack_iff_all_nodes_slack_iff_zero_violations htopo).1.symm

theorem wnsAux_le_node (g : TimingGraph) :
    ∀ k v sv, v < k → slack g v = some sv → ∃ w, wnsAux g k = some w ∧ w ≤ sv
  | 0, _, _, hv, _ => by omega
  | k + 1, v, sv, hv, hsv => by
    simp only [wnsAux]
    by_cases hEq : v = k
    · subst hEq
      exact optMin_le_right hsv
    · obtain ⟨w1, hw1, hle1⟩ := wnsAux_le_node g k v sv (by omega) hsv
      obtain ⟨w2, hw2, hle2⟩ := optMin_le_left (y := slack g k) hw1
      exact ⟨w2, hw2, Int.le_trans hle2 hle1⟩

theorem wnsAux_witness (g : TimingGraph) :
    ∀ k w, wnsAux g k = some w → ∃ v, v < k ∧ slack g v = some w
  | 0, _, h => by cases h
  | k + 1, w, h => by
    simp only [wnsAux] at h
    cases optMin_eq_some_cases h with
    | inl hprev =>
      obtain ⟨v, hv, hsv⟩ := wnsAux_witness g k w hprev
      exact ⟨v, Nat.lt_succ_of_lt hv, hsv⟩
    | inr hcurr =>
      exact ⟨k, Nat.lt_succ_self k, hcurr⟩

/-- MAIN THEOREM 6 (WNS Closure Equivalence):
    Worst Negative Slack is non-negative (or `none`) if and only if the timing
    graph has zero setup violations. -/
theorem wns_nonneg_iff_zero_setup_violations {g : TimingGraph} (htopo : TopoOrdered g) :
    (∀ w, wns g = some w → 0 ≤ w) ↔ ZeroSetupViolations g := by
  rw [← (endpoint_slack_iff_all_nodes_slack_iff_zero_violations htopo).2]
  constructor
  · intro hwns v sv hv hsv
    obtain ⟨w, hw, hle⟩ := wnsAux_le_node g g.numNodes v sv hv hsv
    have h0 := hwns w hw
    omega
  · intro hall w hw
    obtain ⟨v, hv, hsv⟩ := wnsAux_witness g g.numNodes w hw
    exact hall v w hv hsv

/-- Shift all capture requirements upward by `delta ≥ 0` (e.g., relaxing Kintex-7 clock period). -/
def relaxClockGraph (g : TimingGraph) (delta : Int) : TimingGraph :=
  { g with captureReq := fun v => optAdd (g.captureReq v) delta }

theorem relaxClockGraph_topo {g : TimingGraph} (htopo : TopoOrdered g) (delta : Int) :
    TopoOrdered (relaxClockGraph g delta) := htopo

theorem combPath_relaxClockGraph_iff (g : TimingGraph) (delta : Int)
    {u v : Nat} {d : Int} :
    CombPath (relaxClockGraph g delta) u v d ↔ CombPath g u v d := by
  constructor
  · intro hp
    induction hp with
    | refl v hv => exact CombPath.refl v hv
    | step e he hsrc hdst _ ih => exact CombPath.step e he hsrc hdst ih
  · intro hp
    induction hp with
    | refl v hv => exact CombPath.refl v hv
    | step e he hsrc hdst _ ih => exact CombPath.step e he hsrc hdst ih

/-- MAIN THEOREM 7 (Kintex-7 Clock Period Relaxation Monotonicity):
    Relaxing the clock period by `delta ≥ 0` preserves zero setup violations and
    non-negative endpoint slack. -/
theorem kintex7_clock_period_scaling_preserves_closure
    {g : TimingGraph} (htopo : TopoOrdered g) {delta : Int} (hdelta : 0 ≤ delta)
    (hzero : ZeroSetupViolations g) :
    ZeroSetupViolations (relaxClockGraph g delta) ∧
    endpointSlackNonNeg (relaxClockGraph g delta) = true := by
  have hzero' : ZeroSetupViolations (relaxClockGraph g delta) := by
    intro s t d hp a0 req' hl hc'
    have hp0 : CombPath g s t d := (combPath_relaxClockGraph_iff g delta).mp hp
    simp only [relaxClockGraph, optAdd] at hc'
    cases hcap : g.captureReq t with
    | none => simp [hcap] at hc'
    | some req0 =>
      simp only [hcap, Option.some.injEq] at hc'
      have hle := hzero s t d hp0 a0 req0 hl hcap
      omega
  exact ⟨hzero', (endpointSlackNonNeg_sound_complete (relaxClockGraph_topo htopo delta)).mpr hzero'⟩

/-- Clock period arithmetic monotonicity on `Kintex7ClockSpec`. -/
theorem kintex7_clock_spec_period_mono (c1 c2 : Kintex7ClockSpec)
    (hp : c1.periodPs ≤ c2.periodPs) (hs : c2.setupPs ≤ c1.setupPs)
    (hsk : c1.skewPs ≤ c2.skewPs) (hu : c2.uncertaintyPs ≤ c1.uncertaintyPs) :
    c1.endpointRequired ≤ c2.endpointRequired := by
  unfold Kintex7ClockSpec.endpointRequired
  omega

/-! ## Section 6: Fail-Closed Negative-Control Refutation Theorems -/

/-- Buggy Variant 1: Uses `optMin` (shortest path) instead of `optMax` (longest path)
    during forward arrival computation. -/
def buggyMinStepArrival (g : TimingGraph) (tbl : List (Option Int)) : Option Int :=
  let v := tbl.length
  g.edges.foldl (fun acc e =>
    optMin acc (if e.dst == v && e.src < v then
      match tbl[e.src]? with
      | some a => optAdd a e.delay
      | none => none
    else none)) (g.launchAt v)

def buggyMinArrivalTableAux (g : TimingGraph) : Nat → List (Option Int)
  | 0 => []
  | k + 1 =>
    let tbl := buggyMinArrivalTableAux g k
    tbl ++ [buggyMinStepArrival g tbl]

def buggyMinArrival (g : TimingGraph) (v : Nat) : Option Int :=
  match (buggyMinArrivalTableAux g g.numNodes)[v]? with
  | some a => a
  | none => none

def buggyMinSlack (g : TimingGraph) (v : Nat) : Option Int :=
  optSlack (required g v) (buggyMinArrival g v)

def buggyMinEndpointOk (g : TimingGraph) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 =>
      let ok :=
        match g.captureReq k, buggyMinSlack g k with
        | some _, some s => decide (0 ≤ s)
        | _, _ => true
      ok && go k
  go g.numNodes

/-- Diamond DAG: fast branch (0→1→3, delay 400 ps) passes 1000 ps budget,
    slow branch (0→2→3, delay 1500 ps) violates 1000 ps budget. -/
def negDiamondGraph : TimingGraph where
  numNodes := 4
  edges := [
    { src := 0, dst := 1, delay := 200 },
    { src := 1, dst := 3, delay := 200 },
    { src := 0, dst := 2, delay := 800 },
    { src := 2, dst := 3, delay := 700 }
  ]
  launchAt := fun v => if v == 0 then some 0 else none
  captureReq := fun v => if v == 3 then some 1000 else none

/-- Negative Control 1: Buggy `min`-arrival STA falsely reports timing closure on
    a topologically ordered diamond DAG that has a 500 ps setup violation. -/
theorem neg_buggy_min_arrival_misses_setup_violation :
    ¬ (∀ g, TopoOrdered g → buggyMinEndpointOk g = true → ZeroSetupViolations g) := by
  intro hbug
  have htopo : TopoOrdered negDiamondGraph := by
    intro e he
    simp [negDiamondGraph] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  have hok : buggyMinEndpointOk negDiamondGraph = true := by decide
  have hzero := hbug negDiamondGraph htopo hok
  have hp : CombPath negDiamondGraph 0 3 (800 + (700 + 0)) :=
    CombPath.step { src := 0, dst := 2, delay := 800 } (by simp [negDiamondGraph]) rfl rfl
      (CombPath.step { src := 2, dst := 3, delay := 700 } (by simp [negDiamondGraph]) rfl rfl
        (CombPath.refl 3 (by decide)))
  have hle := hzero 0 3 (800 + (700 + 0)) hp 0 1000 rfl rfl
  omega

/-- Buggy Variant 2: Uses `optMax` instead of `optMin` for backward required time. -/
def buggyMaxStepRequired (g : TimingGraph) (v : Nat) (tbl : List (Option Int)) : Option Int :=
  g.edges.foldl (fun acc e =>
    optMax acc (if e.src == v && v < e.dst then
      match tbl[e.dst - (v + 1)]? with
      | some r => optSub r e.delay
      | none => none
    else none)) (g.captureReq v)

def buggyMaxRequiredTableAux (g : TimingGraph) : Nat → List (Option Int)
  | 0 => []
  | k + 1 =>
    let tbl := buggyMaxRequiredTableAux g k
    let v := g.numNodes - (k + 1)
    buggyMaxStepRequired g v tbl :: tbl

def buggyMaxRequired (g : TimingGraph) (v : Nat) : Option Int :=
  match (buggyMaxRequiredTableAux g g.numNodes)[v]? with
  | some r => r
  | none => none

def buggyMaxStartpointOk (g : TimingGraph) : Bool :=
  match g.launchAt 0, optSlack (buggyMaxRequired g 0) (arrival g 0) with
  | some _, some s => decide (0 ≤ s)
  | _, _ => true

/-- Fanout DAG: node 0 fans out to endpoint 1 (loose budget 2000 ps, delay 300 ps)
    and endpoint 2 (tight budget 500 ps, delay 900 ps -> 400 ps violation). -/
def negFanoutGraph : TimingGraph where
  numNodes := 3
  edges := [
    { src := 0, dst := 1, delay := 300 },
    { src := 0, dst := 2, delay := 900 }
  ]
  launchAt := fun v => if v == 0 then some 0 else none
  captureReq := fun v =>
    if v == 1 then some 2000 else if v == 2 then some 500 else none

/-- Negative Control 2: Buggy `max`-required STA falsely certifies startpoint 0
    as clean despite a 400 ps setup violation on branch 0 → 2. -/
theorem neg_buggy_max_required_misses_setup_violation :
    ¬ (∀ g, TopoOrdered g → buggyMaxStartpointOk g = true → ZeroSetupViolations g) := by
  intro hbug
  have htopo : TopoOrdered negFanoutGraph := by
    intro e he
    simp [negFanoutGraph] at he
    rcases he with rfl | rfl <;> decide
  have hok : buggyMaxStartpointOk negFanoutGraph = true := by decide
  have hzero := hbug negFanoutGraph htopo hok
  have hp : CombPath negFanoutGraph 0 2 (900 + 0) :=
    CombPath.step { src := 0, dst := 2, delay := 900 } (by simp [negFanoutGraph]) rfl rfl
      (CombPath.refl 2 (by decide))
  have hle := hzero 0 2 (900 + 0) hp 0 500 rfl rfl
  omega

/-- Buggy Variant 3: Reversed slack sign `arrival - required` instead of `required - arrival`. -/
def buggyReversedSlack (g : TimingGraph) (v : Nat) : Option Int :=
  match required g v, arrival g v with
  | some r, some a => some (a - r)
  | _, _ => none

/-- Negative Control 3: Reversed slack sign reports `+500 ps` on `negDiamondGraph`
    endpoint 3 even though there is a 500 ps setup violation. -/
theorem neg_buggy_reversed_slack_sign_misses_violation :
    ¬ (∀ g, TopoOrdered g →
        (∀ t rt st, t < g.numNodes → g.captureReq t = some rt →
          buggyReversedSlack g t = some st → 0 ≤ st) →
        ZeroSetupViolations g) := by
  intro hbug
  have htopo : TopoOrdered negDiamondGraph := by
    intro e he
    simp [negDiamondGraph] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  have hrev : ∀ t rt st, t < negDiamondGraph.numNodes →
      negDiamondGraph.captureReq t = some rt →
      buggyReversedSlack negDiamondGraph t = some st → 0 ≤ st := by
    intro t rt st ht hcap hst
    have ht3 : t = 3 := by
      simp [negDiamondGraph] at hcap
      exact hcap.1
    subst ht3
    have hval : buggyReversedSlack negDiamondGraph 3 = some 500 := by decide
    rw [hval] at hst
    have hEq := Option.some.inj hst
    omega
  have hzero := hbug negDiamondGraph htopo hrev
  have hp : CombPath negDiamondGraph 0 3 (800 + (700 + 0)) :=
    CombPath.step { src := 0, dst := 2, delay := 800 } (by simp [negDiamondGraph]) rfl rfl
      (CombPath.step { src := 2, dst := 3, delay := 700 } (by simp [negDiamondGraph]) rfl rfl
        (CombPath.refl 3 (by decide)))
  have hle := hzero 0 3 (800 + (700 + 0)) hp 0 1000 rfl rfl
  omega

/-- Non-topologically ordered DAG: path 0 → 2 → 1 → 3 has backward-indexed edge 2 → 1. -/
def negNonTopoGraph : TimingGraph where
  numNodes := 4
  edges := [
    { src := 0, dst := 2, delay := 700 },
    { src := 2, dst := 1, delay := 600 },
    { src := 1, dst := 3, delay := 500 }
  ]
  launchAt := fun v => if v == 0 then some 0 else none
  captureReq := fun v => if v == 3 then some 1000 else none

/-- Negative Control 4: Without `TopoOrdered g`, the single-pass topological sweep
    drops backward-indexed edge `2 → 1` and falsely returns `endpointSlackNonNeg = true`
    even though path `0 → 2 → 1 → 3` has delay 1800 ps > 1000 ps. -/
theorem neg_non_topo_edge_causes_missed_violation :
    ¬ (∀ g, endpointSlackNonNeg g = true → ZeroSetupViolations g) := by
  intro hbug
  have hok : endpointSlackNonNeg negNonTopoGraph = true := by decide
  have hzero := hbug negNonTopoGraph hok
  have hp : CombPath negNonTopoGraph 0 3 (700 + (600 + (500 + 0))) :=
    CombPath.step { src := 0, dst := 2, delay := 700 } (by simp [negNonTopoGraph]) rfl rfl
      (CombPath.step { src := 2, dst := 1, delay := 600 } (by simp [negNonTopoGraph]) rfl rfl
        (CombPath.step { src := 1, dst := 3, delay := 500 } (by simp [negNonTopoGraph]) rfl rfl
          (CombPath.refl 3 (by decide))))
  have hle := hzero 0 3 (700 + (600 + (500 + 0))) hp 0 1000 rfl rfl
  omega

/-- Negative Control 5: Omitting Kintex-7 `setupPs + uncertaintyPs` from the endpoint
    required budget falsely certifies a 200 MHz (5000 ps) path whose arrival is 4850 ps
    against a true Kintex-7 requirement of `5000 - 180 + 0 - 120 = 4700 ps`. -/
def kintex7_200mhz_spec : Kintex7ClockSpec :=
  { periodPs := 5000, clkToQPs := 450, setupPs := 180, skewPs := 0, uncertaintyPs := 120 }

def negNoSetupMarginGraph (useTrueReq : Bool) : TimingGraph where
  numNodes := 2
  edges := [{ src := 0, dst := 1, delay := 4400 }]
  launchAt := fun v => if v == 0 then some kintex7_200mhz_spec.clkToQPs else none
  captureReq := fun v =>
    if v == 1 then
      some (if useTrueReq then kintex7_200mhz_spec.endpointRequired else kintex7_200mhz_spec.periodPs)
    else none

theorem neg_omitted_setup_margin_misses_kintex7_violation :
    endpointSlackNonNeg (negNoSetupMarginGraph false) = true ∧
    endpointSlackNonNeg (negNoSetupMarginGraph true) = false ∧
    ¬ ZeroSetupViolations (negNoSetupMarginGraph true) := by
  refine ⟨by decide, by decide, ?_⟩
  intro hzero
  have hp : CombPath (negNoSetupMarginGraph true) 0 1 (4400 + 0) :=
    CombPath.step { src := 0, dst := 1, delay := 4400 } (by simp [negNoSetupMarginGraph]) rfl rfl
      (CombPath.refl 1 (by decide))
  have hle := hzero 0 1 (4400 + 0) hp 450 4700 rfl rfl
  omega

/-! ## Section 7: Executable `rfl` / `decide` Kintex-7 STA Witnesses -/

/-- Witness 1: 5-node Kintex-7 FF → LUT6 → CARRY4 → LUT6 → FF chain at 100 MHz (10000 ps).
    Launch clk-to-Q = 450 ps, endpoint required = 9700 ps, total path = 2650 ps, slack = +7050 ps. -/
def kintex7ChainGraph : TimingGraph where
  numNodes := 5
  edges := [
    { src := 0, dst := 1, delay := 550 }, -- PIP + LUT6
    { src := 1, dst := 2, delay := 350 }, -- CARRY4
    { src := 2, dst := 3, delay := 600 }, -- PIP + LUT6
    { src := 3, dst := 4, delay := 700 }  -- PIP to FF D-pin
  ]
  launchAt := fun v => if v == 0 then some 450 else none
  captureReq := fun v => if v == 4 then some 9700 else none

theorem witness_kintex7_lut6_carry4_chain_clean :
    arrivalTable kintex7ChainGraph = [some 450, some 1000, some 1350, some 1950, some 2650] ∧
    requiredTable kintex7ChainGraph = [some 7500, some 8050, some 8400, some 9000, some 9700] ∧
    slack kintex7ChainGraph 4 = some 7050 ∧
    wns kintex7ChainGraph = some 7050 ∧
    endpointSlackNonNeg kintex7ChainGraph = true := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- Witness 2: 6-node reconvergent Kintex-7 diamond (fast LUT6 vs slow DSP48E1 branch). -/
def kintex7DiamondCleanGraph : TimingGraph where
  numNodes := 6
  edges := [
    { src := 0, dst := 1, delay := 400 },
    { src := 1, dst := 4, delay := 500 },
    { src := 0, dst := 2, delay := 1200 }, -- DSP48E1
    { src := 2, dst := 3, delay := 900 },  -- routing
    { src := 3, dst := 4, delay := 600 },  -- LUT6 mux
    { src := 4, dst := 5, delay := 450 }   -- net to FF D-pin
  ]
  launchAt := fun v => if v == 0 then some 450 else none
  captureReq := fun v => if v == 5 then some 4700 else none

theorem witness_kintex7_diamond_critical_path :
    arrival kintex7DiamondCleanGraph 4 = some 3150 ∧
    arrival kintex7DiamondCleanGraph 5 = some 3600 ∧
    slack kintex7DiamondCleanGraph 1 = some 2900 ∧
    slack kintex7DiamondCleanGraph 2 = some 1100 ∧
    wns kintex7DiamondCleanGraph = some 1100 ∧
    endpointSlackNonNeg kintex7DiamondCleanGraph = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Witness 3: 4-node 250 MHz (4000 ps period, req = 3700 ps) path with -450 ps violation. -/
def kintex7ViolationGraph : TimingGraph where
  numNodes := 4
  edges := [
    { src := 0, dst := 1, delay := 1500 },
    { src := 1, dst := 2, delay := 1200 },
    { src := 2, dst := 3, delay := 1000 }
  ]
  launchAt := fun v => if v == 0 then some 450 else none
  captureReq := fun v => if v == 3 then some 3700 else none

theorem witness_kintex7_setup_violation_detected :
    arrival kintex7ViolationGraph 3 = some 4150 ∧
    slack kintex7ViolationGraph 3 = some (-450) ∧
    wns kintex7ViolationGraph = some (-450) ∧
    endpointSlackNonNeg kintex7ViolationGraph = false := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-- Witness 4: Multi-startpoint, multi-endpoint shared-cone fanout DAG verifying
    backward `optMin` tightness across endpoints 3 and 4. -/
def kintex7MultiEndpointGraph : TimingGraph where
  numNodes := 5
  edges := [
    { src := 0, dst := 2, delay := 600 },
    { src := 1, dst := 2, delay := 900 },
    { src := 2, dst := 3, delay := 500 },
    { src := 2, dst := 4, delay := 1100 }
  ]
  launchAt := fun v => if v == 0 then some 300 else if v == 1 then some 200 else none
  captureReq := fun v => if v == 3 then some 2500 else if v == 4 then some 2400 else none

theorem witness_kintex7_multi_endpoint_fanout :
    arrival kintex7MultiEndpointGraph 2 = some 1100 ∧
    required kintex7MultiEndpointGraph 2 = some 1300 ∧
    slack kintex7MultiEndpointGraph 2 = some 200 ∧
    wns kintex7MultiEndpointGraph = some 200 ∧
    endpointSlackNonNeg kintex7MultiEndpointGraph = true := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- Witness 5: Graph containing an unreachable / isolated node (`node 2`) whose
    arrival, required, and slack are all `none`. -/
def kintex7UnreachableNodeGraph : TimingGraph where
  numNodes := 3
  edges := [{ src := 0, dst := 1, delay := 500 }]
  launchAt := fun v => if v == 0 then some 400 else none
  captureReq := fun v => if v == 1 then some 2000 else none

theorem witness_kintex7_unreachable_node_none :
    arrival kintex7UnreachableNodeGraph 2 = none ∧
    required kintex7UnreachableNodeGraph 2 = none ∧
    slack kintex7UnreachableNodeGraph 2 = none ∧
    endpointSlackNonNeg kintex7UnreachableNodeGraph = true := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-- Witness 6: Exact zero-slack boundary (`arrival = required = 2500 ps`, `slack = 0`). -/
def kintex7ZeroSlackBoundaryGraph : TimingGraph where
  numNodes := 2
  edges := [{ src := 0, dst := 1, delay := 2050 }]
  launchAt := fun v => if v == 0 then some 450 else none
  captureReq := fun v => if v == 1 then some 2500 else none

theorem witness_kintex7_zero_slack_boundary :
    arrival kintex7ZeroSlackBoundaryGraph 1 = some 2500 ∧
    required kintex7ZeroSlackBoundaryGraph 1 = some 2500 ∧
    slack kintex7ZeroSlackBoundaryGraph 1 = some 0 ∧
    wns kintex7ZeroSlackBoundaryGraph = some 0 ∧
    endpointSlackNonNeg kintex7ZeroSlackBoundaryGraph = true := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/-! ## Section 8: Master Soundness Theorem & Zero-Trust Axiom Audit -/

theorem openxc7_sta_timing_slack_graph_master :
    (∀ g, TopoOrdered g → ∀ v, v < g.numNodes → ∀ av, arrival g v = some av →
      (∀ s a0 d, g.launchAt s = some a0 → CombPath g s v d → a0 + d ≤ av) ∧
      (∃ s a0 d, g.launchAt s = some a0 ∧ CombPath g s v d ∧ a0 + d = av)) ∧
    (∀ g, TopoOrdered g → ∀ u, u < g.numNodes → ∀ ru, required g u = some ru →
      (∀ t rt d, g.captureReq t = some rt → CombPath g u t d → ru ≤ rt - d) ∧
      (∃ t rt d, g.captureReq t = some rt ∧ CombPath g u t d ∧ ru = rt - d)) ∧
    (∀ g, TopoOrdered g →
      (∀ t rt st, t < g.numNodes → g.captureReq t = some rt → slack g t = some st → 0 ≤ st) →
      ZeroSetupViolations g) ∧
    (∀ g, TopoOrdered g → (endpointSlackNonNeg g = true ↔ ZeroSetupViolations g)) ∧
    (∀ g, TopoOrdered g → ((∀ w, wns g = some w → 0 ≤ w) ↔ ZeroSetupViolations g)) ∧
    (∀ g, TopoOrdered g → ∀ delta, 0 ≤ delta → ZeroSetupViolations g →
      ZeroSetupViolations (relaxClockGraph g delta) ∧
      endpointSlackNonNeg (relaxClockGraph g delta) = true) ∧
    (¬ (∀ g, TopoOrdered g → buggyMinEndpointOk g = true → ZeroSetupViolations g)) ∧
    (¬ (∀ g, TopoOrdered g → buggyMaxStartpointOk g = true → ZeroSetupViolations g)) ∧
    (¬ (∀ g, TopoOrdered g →
        (∀ t rt st, t < g.numNodes → g.captureReq t = some rt →
          buggyReversedSlack g t = some st → 0 ≤ st) →
        ZeroSetupViolations g)) ∧
    (¬ (∀ g, endpointSlackNonNeg g = true → ZeroSetupViolations g)) ∧
    (endpointSlackNonNeg (negNoSetupMarginGraph false) = true ∧
     endpointSlackNonNeg (negNoSetupMarginGraph true) = false ∧
     ¬ ZeroSetupViolations (negNoSetupMarginGraph true)) :=
  ⟨fun _ htopo _ hv _ hav => arrival_exact_longest_path htopo hv hav,
   fun _ htopo _ hu _ hru => required_exact_tightest_bound htopo hu hru,
   fun _ htopo hend => endpoint_slack_nonneg_implies_zero_setup_violations htopo hend,
   fun _ htopo => endpointSlackNonNeg_sound_complete htopo,
   fun _ htopo => wns_nonneg_iff_zero_setup_violations htopo,
   fun _ htopo _ hd hz => kintex7_clock_period_scaling_preserves_closure htopo hd hz,
   neg_buggy_min_arrival_misses_setup_violation,
   neg_buggy_max_required_misses_setup_violation,
   neg_buggy_reversed_slack_sign_misses_violation,
   neg_non_topo_edge_causes_missed_violation,
   neg_omitted_setup_margin_misses_kintex7_violation⟩

#print axioms openxc7_sta_timing_slack_graph_master

end ZedVerify.OpenXc7StaticTimingSlackGraphSound
