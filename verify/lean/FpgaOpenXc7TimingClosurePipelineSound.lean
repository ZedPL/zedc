/-
  Wave w85 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w85_lean_15_openxc7_retime`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FpgaOpenXc7TimingClosurePipelineSound.lean

  OpenXC7 / Xilinx Kintex-7 (`xc7k325tffg900-2`) DSP48E1 / BRAM36 Pipeline Retiming:
    1. Kintex-7 DSP48E1 (`AREG`/`BREG`/`MREG`/`PREG`) & RAMB36E1 (`DOA_REG`/`DOB_REG`)
       architectural pipeline configurations and picosecond timing delay model.
    2. Synchronous Dataflow Graph (SDFG) & Leiserson-Saxe Retiming IR:
       legal retiming predicate, identity/composition/invertibility, telescoping path
       weight conservation, cycle register-count invariance, and combinational loop
       freedom preservation.
    3. Cycle-Accurate Dataflow Stream Semantics:
       universal retiming semantic preservation (`retime_preserves_valid_execution`),
       zero-latency boundary-preserving I/O exactness, `L`-cycle pipelined latency
       shift exactness, and causal zero-initialization preservation.
    4. Concrete Kintex-7 RAMB36E1 -> DSP48E1 3-Stage Pipelined MAC State Machine:
       synchronous active-high reset determinism, AXI-Stream `ce` backpressure stall
       invariance, exact 3-cycle latency equivalence to the unretimed golden MAC,
       and arbitrary stall-trace reduction.
    5. Picosecond Static Timing Analysis (STA), Setup Slack Closure & Hold Safety:
       combinational path cutting by register insertion, clock-period monotonicity,
       general timing-closure theorem, and concrete 250 MHz (4000 ps) Kintex-7
       BRAM36+DSP48E1 setup closure (`setupSlackPs ≥ 1300 ps`) and hold safety.
    6. Master Soundness Theorem (`openxc7_kintex7_dsp48_bram36_retiming_sound`).
    7. Five Concrete Negative-Control Counterexample / Refutation Theorems.
    8. Kernel `#print axioms` verification.

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.FpgaOpenXc7TimingClosurePipelineSound

/-! ============================================================================
    SECTION 1: KINTEX-7 DSP48E1 / RAMB36E1 PRIMITIVE & TIMING CONSTANTS
    ============================================================================ -/

/-- Kintex-7 (`xc7k325t-2`) architectural primitive categories modeled in OpenXC7. -/
inductive PrimitiveKind where
  | ioPort   : PrimitiveKind
  | lut6     : PrimitiveKind
  | fdre     : PrimitiveKind
  | dsp48e1  : PrimitiveKind
  | ramb36e1 : PrimitiveKind
  deriving DecidableEq, Repr

/-- DSP48E1 internal pipeline register configuration (UG479 / `openxc7_dsp48_bram_synth.zed`). -/
structure Dsp48PipeCfg where
  areg : Nat
  breg : Nat
  mreg : Nat
  preg : Nat
  deriving DecidableEq, Repr

/-- Legal Kintex-7 DSP48E1 register bounds: `AREG, BREG ∈ {0,1,2}`, `MREG, PREG ∈ {0,1}`. -/
def Dsp48PipeCfg.valid (c : Dsp48PipeCfg) : Prop :=
  c.areg ≤ 2 ∧ c.breg ≤ 2 ∧ c.mreg ≤ 1 ∧ c.preg ≤ 1

/-- RAMB36E1 (`BRAM36`) output register configuration (`DOA_REG`, `DOB_REG` ∈ {0,1}). -/
structure Bram36PipeCfg where
  doaReg : Nat
  dobReg : Nat
  deriving DecidableEq, Repr

/-- Legal Kintex-7 RAMB36E1 output register bounds. -/
def Bram36PipeCfg.valid (c : Bram36PipeCfg) : Prop :=
  c.doaReg ≤ 1 ∧ c.dobReg ≤ 1

/-- Representative Kintex-7 (`xc7k325t-2`) picosecond timing constants (DS182). -/
def tClkToQPs     : Nat := 380
def tSetupPs      : Nat := 220
def tHoldPs       : Nat := 120
def clockSkewPs   : Nat := 150
def tMinRoutePs   : Nat := 200
def period250MHz  : Nat := 4000

/-- Worst-case internal combinational delay (ps) through a DSP48E1 slice as a function of
    enabled pipeline registers (`MREG` splits 25x18 multiply from 48-bit post-adder;
    `PREG` registers the 48-bit output). -/
def dsp48CombDelayPs (c : Dsp48PipeCfg) : Nat :=
  match c.mreg, c.preg with
  | 0, 0 => 3450   -- Unpipelined: A/B -> 25x18 mult -> 48-bit post-add -> P output
  | 0, 1 => 2950   -- Output registered only: mult + post-add in one cycle
  | 1, 0 => 2100   -- MREG enabled, combinational post-add to fabric
  | _, _ => 1750   -- Fully pipelined (MREG=1, PREG=1): max stage delay

/-- Worst-case RAMB36E1 synchronous read clock-to-out / combinational tail delay (ps). -/
def bram36ReadDelayPs (c : Bram36PipeCfg) : Nat :=
  match c.doaReg with
  | 0 => 1950      -- Unregistered BRAM array output (`DOA_REG = 0`)
  | _ => 750       -- Registered output (`DOA_REG = 1`)

/-- Unpipelined DSP48E1 configuration (`AREG=0, BREG=0, MREG=0, PREG=0`). -/
def dsp48Unpipelined : Dsp48PipeCfg := { areg := 0, breg := 0, mreg := 0, preg := 0 }

/-- Fully pipelined 3-stage DSP48E1 configuration (`AREG=1, BREG=1, MREG=1, PREG=1`). -/
def dsp48Pipelined3 : Dsp48PipeCfg := { areg := 1, breg := 1, mreg := 1, preg := 1 }

/-- Unregistered RAMB36E1 output (`DOA_REG=0`). -/
def bram36Unreg : Bram36PipeCfg := { doaReg := 0, dobReg := 0 }

/-- Registered RAMB36E1 output (`DOA_REG=1, DOB_REG=1`). -/
def bram36Reg : Bram36PipeCfg := { doaReg := 1, dobReg := 1 }

theorem dsp48Pipelined3_valid : dsp48Pipelined3.valid := by
  simp [Dsp48PipeCfg.valid, dsp48Pipelined3]

theorem bram36Reg_valid : bram36Reg.valid := by
  simp [Bram36PipeCfg.valid, bram36Reg]

/-- Enabling `MREG = 1` and `PREG = 1` strictly reduces worst-case DSP48E1 combinational delay
    for any valid configuration missing either `MREG` or `PREG`. -/
theorem dsp48_pipeline_reduces_comb_delay (c : Dsp48PipeCfg)
    (hvalid : c.valid) (hm : c.mreg = 0 ∨ c.preg = 0) :
    dsp48CombDelayPs dsp48Pipelined3 < dsp48CombDelayPs c := by
  rcases hvalid with ⟨_, _, hm1, hp1⟩
  unfold dsp48CombDelayPs dsp48Pipelined3
  rcases hm with hm0 | hp0
  · rw [hm0]
    have hp : c.preg = 0 ∨ c.preg = 1 := by omega
    rcases hp with h0 | h1
    · simp [h0]
    · simp [h1]
  · rw [hp0]
    have hm' : c.mreg = 0 ∨ c.mreg = 1 := by omega
    rcases hm' with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Enabling `DOA_REG = 1` strictly reduces RAMB36E1 clock-to-out path delay. -/
theorem bram36_doareg_reduces_delay :
    bram36ReadDelayPs bram36Reg < bram36ReadDelayPs bram36Unreg := by
  decide

/-! ============================================================================
    SECTION 2: SYNCHRONOUS DATAFLOW GRAPH (SDFG) & LEISERSON-SAXE RETIMING IR
    ============================================================================ -/

/-- Directed edge in a synchronous dataflow circuit graph.
    `weight` is the non-negative count of pipeline registers (`FDRE` / internal
    DSP48E1 / BRAM36 registers) on the edge; `wireDelayPs` is routing delay in ps. -/
structure Edge where
  src         : Nat
  dst         : Nat
  weight      : Nat
  wireDelayPs : Nat
  deriving DecidableEq, Repr

/-- Node descriptor in a synchronous dataflow circuit graph. -/
structure NodeSpec where
  id          : Nat
  kind        : PrimitiveKind
  combDelayPs : Nat
  isInput     : Bool
  isOutput    : Bool
  deriving DecidableEq, Repr

/-- Synchronous Dataflow Graph (SDFG) representing an OpenXC7 RTL datapath. -/
structure CircuitGraph where
  nodes : List NodeSpec
  edges : List Edge
  deriving DecidableEq, Repr

/-- A Leiserson-Saxe retiming vector assigns an integer lag `r(v)` to each node `v`. -/
abbrev Retiming := Nat → Int

/-- Retiming legality predicate:
    Every edge `e = (u -> v)` retains non-negative register weight
    `w'(e) = w(e) + r(v) - r(u) ≥ 0`. -/
def RetimingLegal (G : CircuitGraph) (r : Retiming) : Prop :=
  ∀ e ∈ G.edges, (0 : Int) ≤ (e.weight : Int) + r e.dst - r e.src

/-- Zero-latency I/O boundary preservation: primary inputs and outputs have lag `0`. -/
def IoBoundaryZero (G : CircuitGraph) (r : Retiming) : Prop :=
  ∀ n ∈ G.nodes, (n.isInput = true ∨ n.isOutput = true) → r n.id = 0

/-- Uniform `L`-cycle pipelined I/O boundary: inputs have lag `0`, outputs have lag `L`. -/
def IoBoundaryPipelined (G : CircuitGraph) (r : Retiming) (L : Nat) : Prop :=
  (∀ n ∈ G.nodes, n.isInput = true → r n.id = 0) ∧
  (∀ n ∈ G.nodes, n.isOutput = true → r n.id = (L : Int))

/-- Apply a retiming vector `r` to a single edge `e`.
    When `RetimingLegal G r` holds, `((e.weight : Int) + r e.dst - r e.src).toNat`
    is exact with zero truncation. -/
def retimeEdge (r : Retiming) (e : Edge) : Edge :=
  { e with weight := ((e.weight : Int) + r e.dst - r e.src).toNat }

/-- Apply a retiming vector `r` to an entire `CircuitGraph`. -/
def retimeGraph (G : CircuitGraph) (r : Retiming) : CircuitGraph :=
  { G with edges := G.edges.map (retimeEdge r) }

/-- Exact integer weight lemma for a legally retimed edge. -/
theorem retimeEdge_weight_int {r : Retiming} {e : Edge}
    (hleg : (0 : Int) ≤ (e.weight : Int) + r e.dst - r e.src) :
    ((retimeEdge r e).weight : Int) = (e.weight : Int) + r e.dst - r e.src := by
  unfold retimeEdge
  dsimp only
  omega

/-- Zero retiming vector `r(v) = 0`. -/
def zeroRetiming : Retiming := fun _ => 0

/-- Zero retiming is always legal. -/
theorem zeroRetiming_legal (G : CircuitGraph) : RetimingLegal G zeroRetiming := by
  intro e _
  unfold zeroRetiming
  omega

/-- Zero retiming is the exact identity on edges. -/
theorem retimeEdge_zero (e : Edge) : retimeEdge zeroRetiming e = e := by
  unfold retimeEdge zeroRetiming
  cases e with
  | mk src dst w d =>
    simp only [Edge.mk.injEq, true_and, and_true]
    omega

/-- Zero retiming is the exact identity on circuit graphs. -/
theorem retimeGraph_zero (G : CircuitGraph) : retimeGraph G zeroRetiming = G := by
  unfold retimeGraph
  have hmap : G.edges.map (retimeEdge zeroRetiming) = G.edges := by
    induction G.edges with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, retimeEdge_zero, ih]
  rw [hmap]

/-- Pointwise sum of two retiming vectors. -/
def addRetiming (r1 r2 : Retiming) : Retiming := fun v => r1 v + r2 v

/-- Pointwise negation of a retiming vector. -/
def negRetiming (r : Retiming) : Retiming := fun v => -r v

/-- Composition of two sequential legal retimings equals a single combined retiming `r1 + r2`. -/
theorem retimeEdge_comp {r1 r2 : Retiming} {e : Edge}
    (h1 : (0 : Int) ≤ (e.weight : Int) + r1 e.dst - r1 e.src) :
    retimeEdge r2 (retimeEdge r1 e) = retimeEdge (addRetiming r1 r2) e := by
  have hw1 : ((retimeEdge r1 e).weight : Int) = (e.weight : Int) + r1 e.dst - r1 e.src :=
    retimeEdge_weight_int h1
  unfold retimeEdge addRetiming
  dsimp only at hw1 ⊢
  congr 1
  omega

theorem retimeGraph_comp (G : CircuitGraph) (r1 r2 : Retiming)
    (h1 : RetimingLegal G r1) :
    retimeGraph (retimeGraph G r1) r2 = retimeGraph G (addRetiming r1 r2) := by
  unfold retimeGraph
  dsimp only
  congr 1
  rw [List.map_map]
  have hforall : ∀ e ∈ G.edges, (retimeEdge r2 ∘ retimeEdge r1) e = retimeEdge (addRetiming r1 r2) e := by
    intro e he
    exact retimeEdge_comp (h1 e he)
  exact List.map_congr_left hforall

/-- Legal retiming is exactly invertible by `negRetiming r`. -/
theorem retimeGraph_inv (G : CircuitGraph) (r : Retiming) (hleg : RetimingLegal G r) :
    retimeGraph (retimeGraph G r) (negRetiming r) = G := by
  rw [retimeGraph_comp G r (negRetiming r) hleg]
  have hsum : addRetiming r (negRetiming r) = zeroRetiming := by
    funext v
    unfold addRetiming negRetiming zeroRetiming
    omega
  rw [hsum, retimeGraph_zero]

/-! ### Directed Paths, Telescoping Path Weights, and Cycle Invariance -/

/-- A directed path from `u` to `v` in `G`, represented as a chain of edges in `G.edges`. -/
inductive DirPath (G : CircuitGraph) : Nat → Nat → Type where
  | nil  (v : Nat) : DirPath G v v
  | cons {u w v : Nat} (e : Edge) (he : e ∈ G.edges)
      (hsrc : e.src = u) (hdst : e.dst = w) (rest : DirPath G w v) : DirPath G u v

/-- Total register weight along a directed path. -/
def DirPath.weight {G : CircuitGraph} {u v : Nat} : DirPath G u v → Nat
  | .nil _ => 0
  | .cons e _ _ _ rest => e.weight + rest.weight

/-- Lift a directed path in `G` to the corresponding path in `retimeGraph G r`. -/
def DirPath.retime {G : CircuitGraph} (r : Retiming) {u v : Nat} :
    DirPath G u v → DirPath (retimeGraph G r) u v
  | .nil w => .nil w
  | .cons e he hsrc hdst rest =>
    .cons (retimeEdge r e)
      (List.mem_map_of_mem (f := retimeEdge r) he)
      hsrc hdst (rest.retime r)

/-- **Telescoping Path Weight Theorem (Leiserson-Saxe Lemma 1)**:
    For any directed path `p` from `u` to `v` and any legal retiming `r`,
    the retimed path register count shifts by exactly `r(v) - r(u)`. -/
theorem pathWeight_retime_telescope {G : CircuitGraph} {r : Retiming}
    (hleg : RetimingLegal G r) {u v : Nat} (p : DirPath G u v) :
    ((p.retime r).weight : Int) = (p.weight : Int) + r v - r u := by
  induction p with
  | nil w =>
    simp only [DirPath.retime, DirPath.weight]
    omega
  | cons e he hsrc hdst rest ih =>
    simp only [DirPath.retime, DirPath.weight]
    have hw : ((retimeEdge r e).weight : Int) = (e.weight : Int) + r e.dst - r e.src :=
      retimeEdge_weight_int (hleg e he)
    rw [hsrc, hdst] at hw
    omega

/-- **Cycle Register-Count Invariance Theorem (Leiserson-Saxe Lemma 2)**:
    Every directed cycle `c` from `v` back to `v` has the EXACT SAME total register count
    before and after any legal retiming `r`. -/
theorem cycleWeight_retime_invariant {G : CircuitGraph} {r : Retiming}
    (hleg : RetimingLegal G r) {v : Nat} (c : DirPath G v v) :
    (c.retime r).weight = c.weight := by
  have h := pathWeight_retime_telescope hleg c
  omega

/-- A directed path is non-empty (has at least one edge). -/
def DirPath.nonEmpty {G : CircuitGraph} {u v : Nat} : DirPath G u v → Prop
  | .nil _ => False
  | .cons _ _ _ _ _ => True

/-- `CombLoopFree G`: every non-empty directed cycle in `G` contains at least one register. -/
def CombLoopFree (G : CircuitGraph) : Prop :=
  ∀ (v : Nat) (c : DirPath G v v), c.nonEmpty → 1 ≤ c.weight

/-- Existence of a preimage path in `G` for any path in `retimeGraph G r`, preserving
    non-emptiness and satisfying the telescoping weight relation. -/
theorem exists_preimage_path {G : CircuitGraph} {r : Retiming}
    (hleg : RetimingLegal G r) {u v : Nat} (p' : DirPath (retimeGraph G r) u v) :
    ∃ p : DirPath G u v,
      (p'.nonEmpty → p.nonEmpty) ∧
      ((p'.weight : Int) = (p.weight : Int) + r v - r u) := by
  induction p' with
  | nil w =>
    exact ⟨.nil w, fun h => h, by simp [DirPath.weight]⟩
  | cons e' he' hsrc hdst rest ih =>
    rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
    rcases ih with ⟨pRest, _, hRestW⟩
    refine ⟨.cons e he hsrc hdst pRest, fun _ => trivial, ?_⟩
    simp only [DirPath.weight]
    have hw : ((retimeEdge r e).weight : Int) = (e.weight : Int) + r e.dst - r e.src :=
      retimeEdge_weight_int (hleg e he)
    have hrsrc : r e.src = r _ := congrArg r hsrc
    have hrdst : r e.dst = r _ := congrArg r hdst
    omega

/-- **Combinational Loop Freedom Preservation**:
    If `G` has no combinational loops, then `retimeGraph G r` has no combinational loops
    for ANY legal retiming `r`. -/
theorem retime_preserves_comb_loop_freedom {G : CircuitGraph} {r : Retiming}
    (hleg : RetimingLegal G r) (hloop : CombLoopFree G) :
    CombLoopFree (retimeGraph G r) := by
  intro v c' hne'
  rcases exists_preimage_path hleg c' with ⟨c, hne, hw⟩
  have hc : 1 ≤ c.weight := hloop v c (hne hne')
  omega

/-! ============================================================================
    SECTION 3: CYCLE-ACCURATE DATAFLOW STREAM SEMANTICS & RETIMING EQUIVALENCE
    ============================================================================ -/

/-- A synchronous signal stream maps every integer clock cycle `t : Int` to an `Int` value. -/
abbrev Stream := Int → Int

/-- A causal signal stream is zero-initialized before cycle `0` (`∀ t < 0, s t = 0`). -/
def Stream.causal (s : Stream) : Prop :=
  ∀ t : Int, t < 0 → s t = 0

/-- A semantic interpretation assigns each node ID `v` a pure combinational transfer
    function `fn v : List Int → Int` over its incoming edge samples. -/
abbrev NodeSemantics := Nat → List Int → Int

/-- Incoming edges targeting node `v`, preserving graph edge order. -/
def inEdges (G : CircuitGraph) (v : Nat) : List Edge :=
  G.edges.filter (fun e => e.dst == v)

/-- Evaluate a node's incoming edge values at cycle `t` under signal assignment `S`. -/
def sampleInputs (G : CircuitGraph) (S : Nat → Stream) (v : Nat) (t : Int) : List Int :=
  (inEdges G v).map (fun e => S e.src (t - (e.weight : Int)))

/-- `ValidExecution G sem S`: signal assignment `S` is a valid cycle-accurate execution
    of graph `G` under node semantics `sem` if every non-input node satisfies its
    combinational dataflow equation at every cycle `t : Int`. -/
def ValidExecution (G : CircuitGraph) (sem : NodeSemantics) (S : Nat → Stream) : Prop :=
  ∀ n ∈ G.nodes, n.isInput = false →
    ∀ t : Int, S n.id t = sem n.id (sampleInputs G S n.id t)

/-- Retimed signal assignment: shift node `v`'s stream by its lag `r v`. -/
def retimeSignal (r : Retiming) (S : Nat → Stream) : Nat → Stream :=
  fun v t => S v (t - r v)

/-- Helper: filtering `retimeGraph G r` edges by `dst == v` commutes with `retimeEdge r`. -/
theorem inEdges_retimeGraph (G : CircuitGraph) (r : Retiming) (v : Nat) :
    inEdges (retimeGraph G r) v = (inEdges G v).map (retimeEdge r) := by
  unfold inEdges retimeGraph
  dsimp only
  induction G.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filter_cons]
    have hdst : (retimeEdge r e).dst = e.dst := rfl
    rw [hdst]
    cases (e.dst == v) <;> simp [ih]

/-- Key algebraic identity: sampling a retimed edge `(u -> v)` at cycle `t` under
    `retimeSignal r S` equals sampling the original edge at cycle `t - r v` under `S`. -/
theorem sampleInputs_retime {G : CircuitGraph} {r : Retiming}
    (hleg : RetimingLegal G r) (S : Nat → Stream) (v : Nat) (t : Int) :
    sampleInputs (retimeGraph G r) (retimeSignal r S) v t =
    sampleInputs G S v (t - r v) := by
  unfold sampleInputs
  rw [inEdges_retimeGraph, List.map_map]
  apply List.map_congr_left
  intro e he
  have heG : e ∈ G.edges := (List.mem_filter.mp he).1
  have hdst : e.dst = v := beq_iff_eq.mp (List.mem_filter.mp he).2
  have hw : ((retimeEdge r e).weight : Int) = (e.weight : Int) + r e.dst - r e.src :=
    retimeEdge_weight_int (hleg e heG)
  unfold retimeSignal Function.comp
  dsimp only
  have hsrc : (retimeEdge r e).src = e.src := rfl
  rw [hsrc, hw, hdst]
  congr 1
  omega

/-- **Universal Cycle-Accurate Dataflow Preservation Theorem**:
    If `S` is a valid cycle-accurate execution of `G` and `r` is any legal retiming,
    then `retimeSignal r S` is a valid cycle-accurate execution of `retimeGraph G r`. -/
theorem retime_preserves_valid_execution {G : CircuitGraph} {r : Retiming}
    {sem : NodeSemantics} {S : Nat → Stream}
    (hleg : RetimingLegal G r) (hexec : ValidExecution G sem S) :
    ValidExecution (retimeGraph G r) sem (retimeSignal r S) := by
  intro n hn hnotIn t
  have hnG : n ∈ G.nodes := hn
  rw [sampleInputs_retime hleg S n.id t]
  unfold retimeSignal
  exact hexec n hnG hnotIn (t - r n.id)

/-- **Zero-Latency Boundary-Preserving I/O Exactness**:
    When `r` assigns lag `0` to all primary I/O ports, the retimed circuit produces
    the EXACT SAME output value at every cycle `t : Int` as the original circuit. -/
theorem retime_zero_latency_io_exact {G : CircuitGraph} {r : Retiming}
    (hio : IoBoundaryZero G r) (S : Nat → Stream)
    (n : NodeSpec) (hn : n ∈ G.nodes) (hport : n.isInput = true ∨ n.isOutput = true)
    (t : Int) :
    retimeSignal r S n.id t = S n.id t := by
  unfold retimeSignal
  rw [hio n hn hport]
  congr 1
  omega

/-- **Pipelined `L`-Cycle Latency-Shift Exactness**:
    When inputs have lag `0` and outputs have lag `L` (pipeline insertion), the retimed
    circuit's output at cycle `t + L` equals the original circuit's output at cycle `t`
    for ALL `t : Int`, while input streams remain unshifted. -/
theorem retime_pipelined_latency_shift {G : CircuitGraph} {r : Retiming} {L : Nat}
    (hio : IoBoundaryPipelined G r L) (S : Nat → Stream) :
    (∀ n ∈ G.nodes, n.isInput = true → ∀ t : Int, retimeSignal r S n.id t = S n.id t) ∧
    (∀ n ∈ G.nodes, n.isOutput = true → ∀ t : Int, retimeSignal r S n.id (t + (L : Int)) = S n.id t) := by
  constructor
  · intro n hn hin t
    unfold retimeSignal
    rw [hio.1 n hn hin]
    congr 1
    omega
  · intro n hn hout t
    unfold retimeSignal
    rw [hio.2 n hn hout]
    congr 1
    omega

/-- **Forward-Retiming Causal Initialization Preservation**:
    If `r(v) ≥ 0` for all nodes `v` (forward pipeline register insertion) and the
    original streams are causal (`∀ t < 0, S v t = 0`), then all retimed streams
    remain causal with zero non-causal lookahead. -/
theorem retime_causal_init_preserved {r : Retiming} {S : Nat → Stream}
    (hfwd : ∀ v, (0 : Int) ≤ r v)
    (hcausal : ∀ v, (S v).causal) :
    ∀ v, (retimeSignal r S v).causal := by
  intro v t ht
  unfold retimeSignal
  have hr : (0 : Int) ≤ r v := hfwd v
  exact hcausal v (t - r v) (by omega)

/-! ============================================================================
    SECTION 4: CONCRETE KINTEX-7 RAMB36E1 -> DSP48E1 3-STAGE PIPELINED MAC
    ============================================================================ -/

/-- Synchronous input stimulus for the Kintex-7 BRAM36 -> DSP48E1 MAC datapath. -/
structure MacCycleIn where
  rst   : Bool
  ce    : Bool
  addrA : Nat
  bIn   : Int
  cIn   : Int
  deriving DecidableEq, Repr

/-- Golden combinational reference (0-latency BRAM read + 25x18 multiply + 48-bit add). -/
def goldenMacComb (bram : Nat → Int) (inp : MacCycleIn) : Int :=
  (bram inp.addrA) * inp.bIn + inp.cIn

/-- Concrete Kintex-7 3-stage retimed hardware state:
    - Stage 1: `doaReg` (`RAMB36E1` `DOA_REG=1`), `bReg` (`DSP48E1` `BREG=1`), `cReg1` (balancing FF)
    - Stage 2: `mReg` (`DSP48E1` `MREG=1`), `cReg2` (balancing FF)
    - Stage 3: `pReg` (`DSP48E1` `PREG=1`) -/
structure Kintex7MacPipeState where
  doaReg : Int
  bReg   : Int
  cReg1  : Int
  mReg   : Int
  cReg2  : Int
  pReg   : Int
  deriving DecidableEq, Repr

/-- Zeroed synchronous reset state for the 3-stage Kintex-7 pipeline. -/
def kintex7MacResetState : Kintex7MacPipeState :=
  { doaReg := 0, bReg := 0, cReg1 := 0, mReg := 0, cReg2 := 0, pReg := 0 }

/-- Single clock-edge transition of the retimed Kintex-7 RAMB36E1 + DSP48E1 3-stage MAC.
    Synchronous active-high `rst` has priority over `ce` (matching Xilinx `FDRE`/DSP48E1). -/
def stepKintex7MacPipe (bram : Nat → Int) (st : Kintex7MacPipeState)
    (inp : MacCycleIn) : Kintex7MacPipeState :=
  if inp.rst then
    kintex7MacResetState
  else if inp.ce then
    { doaReg := bram inp.addrA
      bReg   := inp.bIn
      cReg1  := inp.cIn
      mReg   := st.doaReg * st.bReg
      cReg2  := st.cReg1
      pReg   := st.mReg + st.cReg2 }
  else
    st

/-- Multi-cycle execution of the retimed Kintex-7 pipeline over an input trace. -/
def runKintex7MacPipe (bram : Nat → Int) (st : Kintex7MacPipeState)
    (trace : List MacCycleIn) : Kintex7MacPipeState :=
  trace.foldl (stepKintex7MacPipe bram) st

/-- **Synchronous Reset Determinism**:
    Asserting `rst = true` for 1 cycle drives ANY power-on state `st` to the exact
    deterministic `kintex7MacResetState`. -/
theorem kintex7_pipe_reset_deterministic (bram : Nat → Int) (st : Kintex7MacPipeState)
    (ce : Bool) (addrA : Nat) (bIn cIn : Int) :
    stepKintex7MacPipe bram st { rst := true, ce := ce, addrA := addrA, bIn := bIn, cIn := cIn } =
    kintex7MacResetState := by
  simp [stepKintex7MacPipe]

/-- **AXI-Stream Backpressure Stall Invariance**:
    When `rst = false` and `ce = false`, all 6 pipeline registers hold their exact state. -/
theorem kintex7_pipe_stall_invariant (bram : Nat → Int) (st : Kintex7MacPipeState)
    (addrA : Nat) (bIn cIn : Int) :
    stepKintex7MacPipe bram st { rst := false, ce := false, addrA := addrA, bIn := bIn, cIn := cIn } =
    st := by
  simp [stepKintex7MacPipe]

/-- Filter out stalled cycles (`rst = false ∧ ce = false`) from an arbitrary trace. -/
def stripStallCycles (trace : List MacCycleIn) : List MacCycleIn :=
  trace.filter (fun inp => inp.rst || inp.ce)

/-- **Arbitrary Stall-Trace Reduction Theorem**:
    Inserting or removing any number of AXI-Stream backpressure stall cycles
    (`rst = false, ce = false`) leaves the final pipeline state completely unchanged. -/
theorem kintex7_pipe_stall_trace_equiv (bram : Nat → Int)
    (st : Kintex7MacPipeState) (trace : List MacCycleIn) :
    runKintex7MacPipe bram st trace =
    runKintex7MacPipe bram st (stripStallCycles trace) := by
  induction trace generalizing st with
  | nil => rfl
  | cons inp rest ih =>
    unfold runKintex7MacPipe stripStallCycles at ih ⊢
    simp only [List.foldl_cons, List.filter_cons]
    cases hr : inp.rst
    · cases hc : inp.ce
      · simp only [Bool.or_self, stepKintex7MacPipe, hr, hc, Bool.false_eq_true, ↓reduceIte]
        exact ih st
      · simp only [Bool.false_or]
        exact ih (stepKintex7MacPipe bram st inp)
    · simp only [Bool.true_or]
      exact ih (stepKintex7MacPipe bram st inp)

/-- **Exact 3-Cycle Pipeline Latency Equivalence Theorem**:
    Feeding stimulus `x0` followed by any two active cycles `x1, x2` (with `rst = false, ce = true`)
    produces `pReg = goldenMacComb bram x0` after exactly 3 clock edges, regardless of the
    prior pipeline state `st`. -/
theorem kintex7_pipe_3cycle_latency_exact (bram : Nat → Int) (st : Kintex7MacPipeState)
    (x0 x1 x2 : MacCycleIn)
    (hr0 : x0.rst = false) (hc0 : x0.ce = true)
    (hr1 : x1.rst = false) (hc1 : x1.ce = true)
    (hr2 : x2.rst = false) (hc2 : x2.ce = true) :
    (runKintex7MacPipe bram st [x0, x1, x2]).pReg = goldenMacComb bram x0 := by
  simp [runKintex7MacPipe, stepKintex7MacPipe, goldenMacComb, hr0, hc0, hr1, hc1, hr2, hc2]

/-! ============================================================================
    SECTION 5: PICOSECOND STATIC TIMING ANALYSIS (STA) & SETUP/HOLD CLOSURE
    ============================================================================ -/

/-- Lookup node combinational delay by ID (defaults to `0` if absent). -/
def nodeDelayPs (G : CircuitGraph) (v : Nat) : Nat :=
  match G.nodes.find? (fun n => n.id == v) with
  | some n => n.combDelayPs
  | none   => 0

/-- A **combinational path** in `G` is a directed path whose every edge has `weight = 0`
    (no pipeline register separating launch and capture). -/
inductive CombPath (G : CircuitGraph) : Nat → Nat → Type where
  | single (v : Nat) : CombPath G v v
  | step {u w v : Nat} (e : Edge) (he : e ∈ G.edges)
      (hw0 : e.weight = 0) (hsrc : e.src = u) (hdst : e.dst = w)
      (rest : CombPath G w v) : CombPath G u v

/-- Total combinational logic + wire propagation delay (ps) along a `CombPath`. -/
def CombPath.delayPs {G : CircuitGraph} {u v : Nat} : CombPath G u v → Nat
  | .single w => nodeDelayPs G w
  | .step e _ _ _ _ rest => nodeDelayPs G e.src + e.wireDelayPs + rest.delayPs

/-- Setup arrival time (ps) along a combinational path: `T_clk_to_q + T_comb_path`. -/
def setupArrivalPs {G : CircuitGraph} {u v : Nat} (p : CombPath G u v) : Nat :=
  tClkToQPs + p.delayPs

/-- Setup timing slack (ps) at clock period `periodPs` (signed `Int` so negative slack
    explicitly witnesses a setup timing violation). -/
def setupSlackPs (periodPs : Nat) {G : CircuitGraph} {u v : Nat} (p : CombPath G u v) : Int :=
  (periodPs : Int) - (tSetupPs : Int) - (clockSkewPs : Int) - (setupArrivalPs p : Int)

/-- `TimingClosed periodPs G`: every combinational path in `G` has non-negative setup slack. -/
def TimingClosed (periodPs : Nat) (G : CircuitGraph) : Prop :=
  ∀ (u v : Nat) (p : CombPath G u v), (0 : Int) ≤ setupSlackPs periodPs p

/-- Hold timing slack (ps) for a registered stage with minimum routing delay `minPathPs`. -/
def holdSlackPs (minPathPs : Nat) : Int :=
  (tClkToQPs : Int) + (minPathPs : Int) - (tHoldPs : Int) - (clockSkewPs : Int)

/-- **Combinational Edge Cutting Theorem**:
    If a retiming vector assigns strictly positive lag difference `r(dst) > r(src)` across
    a zero-weight edge `e`, then `retimeEdge r e` has `weight ≥ 1` (breaking the combinational path). -/
theorem retime_cuts_zero_weight_edge {r : Retiming} {e : Edge}
    (hinc : r e.src < r e.dst) :
    1 ≤ (retimeEdge r e).weight := by
  unfold retimeEdge
  dsimp only
  omega

/-- **Clock Period Monotonicity Theorem**:
    Relaxing the clock period (`period1 ≤ period2`) monotonically increases setup slack
    and preserves `TimingClosed`. -/
theorem setupSlack_mono_period {period1 period2 : Nat} (hper : period1 ≤ period2)
    {G : CircuitGraph} {u v : Nat} (p : CombPath G u v) :
    setupSlackPs period1 p ≤ setupSlackPs period2 p := by
  unfold setupSlackPs
  omega

theorem timingClosed_mono_period {period1 period2 : Nat} (hper : period1 ≤ period2)
    {G : CircuitGraph} (hclosed : TimingClosed period1 G) :
    TimingClosed period2 G := by
  intro u v p
  have h1 := hclosed u v p
  have h2 := setupSlack_mono_period hper p
  omega

/-- **Registered-Cut Timing Closure Theorem**:
    If every edge in `G` has `weight ≥ 1` (all inter-node boundaries are registered) and
    every node's intrinsic stage delay satisfies `tClkToQPs + nodeDelayPs G v + tSetupPs + clockSkewPs ≤ periodPs`,
    then `TimingClosed periodPs G` holds for EVERY combinational path in `G`. -/
theorem timingClosed_of_all_edges_registered (periodPs : Nat) (G : CircuitGraph)
    (hreg : ∀ e ∈ G.edges, 1 ≤ e.weight)
    (hnode : ∀ v : Nat, tClkToQPs + nodeDelayPs G v + tSetupPs + clockSkewPs ≤ periodPs) :
    TimingClosed periodPs G := by
  intro u v p
  cases p with
  | single =>
    unfold setupSlackPs setupArrivalPs CombPath.delayPs
    have hu := hnode u
    omega
  | step e he hw0 _ _ _ =>
    have hge := hreg e he
    omega

/-- **Kintex-7 Hold Safety Theorem**:
    Under Kintex-7 minimum routing delay (`tMinRoutePs = 200 ps`) and bounded clock skew
    (`clockSkewPs = 150 ps`), every registered stage has strictly positive hold slack (`+310 ps`). -/
theorem kintex7_hold_safe (minPathPs : Nat) (hmin : tMinRoutePs ≤ minPathPs) :
    (0 : Int) ≤ holdSlackPs minPathPs := by
  unfold holdSlackPs tClkToQPs tHoldPs clockSkewPs tMinRoutePs at *
  omega

/-! ### Concrete Kintex-7 BRAM36 -> DSP48E1 Datapath Graph & 250 MHz Timing Closure -/

/-- Node IDs for the concrete OpenXC7 Kintex-7 BRAM36 -> DSP48E1 MAC datapath:
    - `0`: Primary input (`addrA`, `bIn`, `cIn`)
    - `1`: `RAMB36E1` synchronous read array (`DOA_REG` boundary)
    - `2`: `DSP48E1` 25x18 multiplier stage (`MREG` boundary)
    - `3`: `DSP48E1` 48-bit post-adder / accumulator (`PREG` boundary)
    - `4`: Primary output (`p_out`) -/
def xc7kUnretimedNodes : List NodeSpec :=
  [ { id := 0, kind := .ioPort,   combDelayPs := 0,    isInput := true,  isOutput := false }
  , { id := 1, kind := .ramb36e1, combDelayPs := 1950, isInput := false, isOutput := false }
  , { id := 2, kind := .dsp48e1,  combDelayPs := 1750, isInput := false, isOutput := false }
  , { id := 3, kind := .dsp48e1,  combDelayPs := 1100, isInput := false, isOutput := false }
  , { id := 4, kind := .ioPort,   combDelayPs := 0,    isInput := false, isOutput := true  } ]

/-- Unretimed graph edges:
    - `0 -> 1` (weight 1: BRAM address register), wire 300 ps
    - `1 -> 2` (weight 0: combinational BRAM->DSP mult path!), wire 420 ps
    - `2 -> 3` (weight 0: combinational mult->post-add path!), wire 0 ps (internal DSP)
    - `3 -> 4` (weight 0: combinational output!), wire 280 ps
    - `0 -> 2` (weight 1: B input register), wire 300 ps
    - `0 -> 3` (weight 1: C input register), wire 300 ps -/
def xc7kUnretimedEdges : List Edge :=
  [ { src := 0, dst := 1, weight := 1, wireDelayPs := 300 }
  , { src := 1, dst := 2, weight := 0, wireDelayPs := 420 }
  , { src := 2, dst := 3, weight := 0, wireDelayPs := 0   }
  , { src := 3, dst := 4, weight := 0, wireDelayPs := 280 }
  , { src := 0, dst := 2, weight := 1, wireDelayPs := 300 }
  , { src := 0, dst := 3, weight := 1, wireDelayPs := 300 } ]

def xc7kUnretimedGraph : CircuitGraph :=
  { nodes := xc7kUnretimedNodes, edges := xc7kUnretimedEdges }

/-- OpenXC7 pipeline retiming vector achieving 250 MHz closure with uniform `L = 3` output latency:
    - `r(0) = 0` (primary inputs unshifted)
    - `r(1) = 0` (`RAMB36E1` read at stage 1)
    - `r(2) = 1` (`DOA_REG=1`, `BREG=1` inserted before 25x18 multiplier)
    - `r(3) = 2` (`MREG=1` inserted before 48-bit post-adder, `C` balanced to 2 cycles)
    - `r(4) = 3` (`PREG=1` inserted before primary output) -/
def xc7kRetimingVec : Retiming
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | _ => 0

/-- The retimed Kintex-7 BRAM36 -> DSP48E1 circuit graph. -/
def xc7kRetimedGraph : CircuitGraph :=
  retimeGraph xc7kUnretimedGraph xc7kRetimingVec

/-- `xc7kRetimingVec` is a legal Leiserson-Saxe retiming of `xc7kUnretimedGraph`. -/
theorem xc7k_retiming_legal : RetimingLegal xc7kUnretimedGraph xc7kRetimingVec := by
  intro e he
  unfold xc7kUnretimedGraph xc7kUnretimedEdges at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `xc7kRetimingVec` has uniform `L = 3` pipelined I/O boundary. -/
theorem xc7k_retiming_io_pipelined3 : IoBoundaryPipelined xc7kUnretimedGraph xc7kRetimingVec 3 := by
  constructor
  · intro n hn hin
    unfold xc7kUnretimedGraph xc7kUnretimedNodes at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp_all [xc7kRetimingVec]
  · intro n hn hout
    unfold xc7kUnretimedGraph xc7kUnretimedNodes at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp_all [xc7kRetimingVec]

/-- `xc7kRetimingVec` is forward-only (`∀ v, 0 ≤ r v`). -/
theorem xc7k_retiming_forward : ∀ v : Nat, (0 : Int) ≤ xc7kRetimingVec v := by
  intro v
  match v with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n + 5 => simp [xc7kRetimingVec]

/-- Every edge in `xc7kRetimedGraph` has `weight ≥ 1` (all combinational inter-primitive paths cut). -/
theorem xc7k_retimed_all_edges_registered :
    ∀ e ∈ xc7kRetimedGraph.edges, 1 ≤ e.weight := by
  intro e he
  unfold xc7kRetimedGraph retimeGraph xc7kUnretimedGraph xc7kUnretimedEdges at he
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every node in `xc7kRetimedGraph` has intrinsic delay `≤ 1950 ps`. -/
theorem xc7k_retimed_node_delay_bound (v : Nat) :
    nodeDelayPs xc7kRetimedGraph v ≤ 1950 := by
  unfold nodeDelayPs xc7kRetimedGraph retimeGraph xc7kUnretimedGraph xc7kUnretimedNodes
  match v with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n + 5 =>
    simp [List.find?]

/-- **Concrete 250 MHz (`periodPs = 4000`) Setup Timing Closure Theorem**:
    Every combinational path in `xc7kRetimedGraph` achieves at least `+1300 ps` of setup
    slack at 250 MHz (`4000 ps`), proving full setup timing closure. -/
theorem xc7k_retimed_timing_closed_250mhz :
    TimingClosed period250MHz xc7kRetimedGraph := by
  apply timingClosed_of_all_edges_registered period250MHz xc7kRetimedGraph
  · exact xc7k_retimed_all_edges_registered
  · intro v
    have hnd := xc7k_retimed_node_delay_bound v
    unfold tClkToQPs tSetupPs clockSkewPs period250MHz
    omega

/-- Stronger quantitative slack guarantee: every combinational path in `xc7kRetimedGraph`
    has setup slack `≥ +1300 ps` at 250 MHz (`4000 ps`). -/
theorem xc7k_retimed_setup_slack_ge_1300 (u v : Nat) (p : CombPath xc7kRetimedGraph u v) :
    (1300 : Int) ≤ setupSlackPs period250MHz p := by
  cases p with
  | single =>
    unfold setupSlackPs setupArrivalPs CombPath.delayPs tClkToQPs tSetupPs clockSkewPs period250MHz
    have hnd := xc7k_retimed_node_delay_bound u
    omega
  | step e he hw0 _ _ _ =>
    have hge := xc7k_retimed_all_edges_registered e he
    omega

/-! ============================================================================
    SECTION 6: MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Master Soundness Theorem (`openxc7_kintex7_dsp48_bram36_retiming_sound`)**:
    For any synchronous dataflow graph `G` with legal retiming `r`, any valid cycle-accurate
    execution `S` under semantics `sem`, and the concrete OpenXC7 Kintex-7 (`xc7k325t-2`)
    RAMB36E1 -> DSP48E1 3-stage pipeline:
      (1) `retimeGraph G r` preserves cycle register counts and combinational loop freedom.
      (2) `retimeSignal r S` is a valid cycle-accurate execution of `retimeGraph G r`;
          if `IoBoundaryZero G r`, I/O streams are cycle-for-cycle identical;
          if `IoBoundaryPipelined G r L`, outputs match at exact latency shift `L`.
      (3) The concrete Kintex-7 3-stage RAMB36E1+DSP48E1 MAC hardware pipeline is
          reset-deterministic, AXI-Stream `ce` stall-invariant across arbitrary traces,
          and cycle-accurately computes `goldenMacComb` with exact 3-cycle latency.
      (4) The retimed Kintex-7 BRAM36+DSP48E1 datapath (`xc7kRetimedGraph`) is legally
          retimed with forward-only `L = 3` pipelining, achieves 250 MHz (`4000 ps`)
          setup timing closure with `≥ +1300 ps` slack on every combinational path,
          and satisfies Kintex-7 hold timing safety (`≥ 0 ps` hold slack). -/
theorem openxc7_kintex7_dsp48_bram36_retiming_sound
    (G : CircuitGraph) (r : Retiming) (sem : NodeSemantics) (S : Nat → Stream)
    (hleg : RetimingLegal G r)
    (hloop : CombLoopFree G)
    (hexec : ValidExecution G sem S)
    (bram : Nat → Int) (st : Kintex7MacPipeState)
    (trace : List MacCycleIn)
    (x0 x1 x2 : MacCycleIn)
    (hr0 : x0.rst = false) (hc0 : x0.ce = true)
    (hr1 : x1.rst = false) (hc1 : x1.ce = true)
    (hr2 : x2.rst = false) (hc2 : x2.ce = true) :
    -- (1) Structural invariants: cycle-weight invariance & combinational loop freedom
    (∀ (v : Nat) (c : DirPath G v v), (c.retime r).weight = c.weight) ∧
    CombLoopFree (retimeGraph G r) ∧
    -- (2) Cycle-accurate dataflow stream semantics preservation
    ValidExecution (retimeGraph G r) sem (retimeSignal r S) ∧
    -- (3) Concrete Kintex-7 BRAM36 + DSP48E1 3-stage MAC stall-invariance & 3-cycle exactness
    runKintex7MacPipe bram st trace = runKintex7MacPipe bram st (stripStallCycles trace) ∧
    (runKintex7MacPipe bram st [x0, x1, x2]).pReg = goldenMacComb bram x0 ∧
    -- (4) Concrete OpenXC7 Kintex-7 250 MHz setup timing closure (≥ +1300 ps) & hold safety
    RetimingLegal xc7kUnretimedGraph xc7kRetimingVec ∧
    TimingClosed period250MHz xc7kRetimedGraph ∧
    (∀ (u v : Nat) (p : CombPath xc7kRetimedGraph u v), (1300 : Int) ≤ setupSlackPs period250MHz p) ∧
    (0 : Int) ≤ holdSlackPs tMinRoutePs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v c
    exact cycleWeight_retime_invariant hleg c
  · exact retime_preserves_comb_loop_freedom hleg hloop
  · exact retime_preserves_valid_execution hleg hexec
  · exact kintex7_pipe_stall_trace_equiv bram st trace
  · exact kintex7_pipe_3cycle_latency_exact bram st x0 x1 x2 hr0 hc0 hr1 hc1 hr2 hc2
  · exact xc7k_retiming_legal
  · exact xc7k_retimed_timing_closed_250mhz
  · exact xc7k_retimed_setup_slack_ge_1300
  · exact kintex7_hold_safe tMinRoutePs (Nat.le_refl _)

/-! ============================================================================
    SECTION 7: FIVE CONCRETE NEGATIVE-CONTROL COUNTEREXAMPLE / REFUTATION THEOREMS
    ============================================================================ -/

/-- **Negative Control 1 (Illegal Retiming — Negative Edge Weight)**:
    Pulling a register backward across `1 -> 2` (`r(1) = 1, r(2) = 0`) when `w(1 -> 2) = 0`
    demands `-1` registers on the BRAM36 -> DSP48E1 edge, which is strictly refuted by `RetimingLegal`. -/
def badNegWeightRetiming : Retiming
  | 1 => 1
  | _ => 0

theorem neg_ctrl_1_negative_edge_weight_illegal :
    ¬ RetimingLegal xc7kUnretimedGraph badNegWeightRetiming := by
  intro hleg
  have he : ({ src := 1, dst := 2, weight := 0, wireDelayPs := 420 } : Edge) ∈ xc7kUnretimedGraph.edges := by
    unfold xc7kUnretimedGraph xc7kUnretimedEdges
    simp
  have h := hleg _ he
  simp [badNegWeightRetiming] at h

/-- **Negative Control 2 (Unretimed BRAM36 -> DSP48E1 Fails 250 MHz Setup Timing)**:
    The unretimed combinational path `1 -> 2 -> 3 -> 4` (BRAM36 `DOA_REG=0` -> DSP48E1
    `MREG=0, PREG=0` -> output) has total arrival time `5880 ps` vs required `3630 ps`,
    yielding strictly negative setup slack (`-2250 ps < 0`) and refuting `TimingClosed period250MHz`. -/
def unretimedCriticalPath : CombPath xc7kUnretimedGraph 1 4 :=
  .step { src := 1, dst := 2, weight := 0, wireDelayPs := 420 }
    (by unfold xc7kUnretimedGraph xc7kUnretimedEdges; simp) rfl rfl rfl
    (.step { src := 2, dst := 3, weight := 0, wireDelayPs := 0 }
      (by unfold xc7kUnretimedGraph xc7kUnretimedEdges; simp) rfl rfl rfl
      (.step { src := 3, dst := 4, weight := 0, wireDelayPs := 280 }
        (by unfold xc7kUnretimedGraph xc7kUnretimedEdges; simp) rfl rfl rfl
        (.single 4)))

theorem neg_ctrl_2_unretimed_dsp_bram_fails_250mhz_setup :
    setupSlackPs period250MHz unretimedCriticalPath < 0 ∧
    ¬ TimingClosed period250MHz xc7kUnretimedGraph := by
  have hneg : setupSlackPs period250MHz unretimedCriticalPath < 0 := by
    decide
  refine ⟨hneg, ?_⟩
  intro hclosed
  have hge := hclosed 1 4 unretimedCriticalPath
  omega

/-- **Negative Control 3 (Unbalanced Reconvergent Fanout Breaks Cycle-Accurate Equivalence)**:
    In the Kintex-7 pipeline, if `DOA_REG` is enabled (`A` delayed by 1) while `BREG` is omitted
    (forgetting to balance the `B` operand path), multiplying mismatched cycles breaks
    equivalence with `goldenMacComb` on a concrete stimulus sequence. -/
def stepUnbalancedBuggyPipe (bram : Nat → Int) (st : Kintex7MacPipeState)
    (inp : MacCycleIn) : Kintex7MacPipeState :=
  if inp.rst then
    kintex7MacResetState
  else if inp.ce then
    { doaReg := bram inp.addrA
      bReg   := inp.bIn
      cReg1  := inp.cIn
      -- BUG: uses current `inp.bIn` instead of balanced `st.bReg`!
      mReg   := st.doaReg * inp.bIn
      cReg2  := st.cReg1
      pReg   := st.mReg + st.cReg2 }
  else
    st

theorem neg_ctrl_3_unbalanced_reconvergent_retime_breaks_equiv :
    let bram : Nat → Int := fun a => (a : Int) + 2
    let x0 : MacCycleIn := { rst := false, ce := true, addrA := 1, bIn := 10, cIn := 5 }
    let x1 : MacCycleIn := { rst := false, ce := true, addrA := 2, bIn := 20, cIn := 0 }
    let x2 : MacCycleIn := { rst := false, ce := true, addrA := 3, bIn := 30, cIn := 0 }
    let buggyOut := ([x0, x1, x2].foldl (stepUnbalancedBuggyPipe bram) kintex7MacResetState).pReg
    buggyOut ≠ goldenMacComb bram x0 := by
  decide

/-- **Negative Control 4 (Ungated `MREG` During AXI-Stream Stall Corrupts Pipeline State)**:
    Dropping `ce` gating on `mReg` during a stall cycle (`rst = false, ce = false`) overwrites
    an in-flight multiplier result and violates `kintex7_pipe_stall_invariant`. -/
def stepUngatedMregBuggy (bram : Nat → Int) (st : Kintex7MacPipeState)
    (inp : MacCycleIn) : Kintex7MacPipeState :=
  if inp.rst then
    kintex7MacResetState
  else if inp.ce then
    stepKintex7MacPipe bram st inp
  else
    -- BUG: `mReg` is not gated by `ce`, so it overwrites with `st.doaReg * st.bReg` during stall!
    { st with mReg := st.doaReg * st.bReg }

theorem neg_ctrl_4_ungated_mreg_corrupts_stall_state :
    let bram : Nat → Int := fun _ => 0
    let st : Kintex7MacPipeState :=
      { doaReg := 7, bReg := 6, cReg1 := 0, mReg := 99, cReg2 := 0, pReg := 0 }
    let stallIn : MacCycleIn := { rst := false, ce := false, addrA := 0, bIn := 0, cIn := 0 }
    stepUngatedMregBuggy bram st stallIn ≠ st := by
  decide

/-- **Negative Control 5 (Combinational Feedback Loop Cannot Be Retimed Acyclic)**:
    A zero-weight feedback loop (e.g., an unpipelined `PREG=0` DSP48E1 accumulator loop
    `0 -> 0` with `weight = 0`) has cycle weight `0` under EVERY legal Leiserson-Saxe
    retiming vector `r`, proving that retiming alone cannot break a zero-register feedback loop. -/
def combLoopGraph : CircuitGraph :=
  { nodes := [ { id := 0, kind := .dsp48e1, combDelayPs := 1750, isInput := false, isOutput := false } ]
  , edges := [ { src := 0, dst := 0, weight := 0, wireDelayPs := 100 } ] }

def combLoopCycle : DirPath combLoopGraph 0 0 :=
  .cons { src := 0, dst := 0, weight := 0, wireDelayPs := 100 }
    (by unfold combLoopGraph; simp) rfl rfl (.nil 0)

theorem neg_ctrl_5_comb_loop_cannot_be_retimed_acyclic :
    ∀ r : Retiming, RetimingLegal combLoopGraph r →
      (combLoopCycle.retime r).weight = 0 ∧ ¬ CombLoopFree (retimeGraph combLoopGraph r) := by
  intro r hleg
  have hw : (combLoopCycle.retime r).weight = 0 := by
    rw [cycleWeight_retime_invariant hleg combLoopCycle]
    rfl
  refine ⟨hw, ?_⟩
  intro hfree
  have hge := hfree 0 (combLoopCycle.retime r) trivial
  omega

/-! ============================================================================
    SECTION 8: ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

#print axioms ZedVerify.FpgaOpenXc7TimingClosurePipelineSound.openxc7_kintex7_dsp48_bram36_retiming_sound

end ZedVerify.FpgaOpenXc7TimingClosurePipelineSound
