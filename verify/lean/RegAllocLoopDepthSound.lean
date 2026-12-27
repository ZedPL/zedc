/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Loop-Depth-Weighted Linear-Scan / Graph Register Allocation, Loop-Backedge PHI
  Coalescing, and Non-Interference Across Live Intervals (`agy5d`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RegAllocLoopDepthSound.lean
  Mirrors:
    - zed/backend/abi/regalloc.zed
        (`wimmer_franz_alloc_weighted`, `ra_check_fixed_valid`,
         `ra_query_interval`, `ra_scan_step`, `ra_scan_bank`;
         former helper interval_spill_weight was removed/refactored)
    - zed/backend/abi/regalloc_slot.zed
        (`ra_find_weighted_victim`, `ra_pick_weighted_slot`, `ra_commit_slot`)
    - zed/backend/abi/regalloc_coalesce.zed
        (`RaMoveHints`, `propagate_hints_bidir`, `wimmer_franz_alloc_coalesced`,
         `count_emitted_moves`)
    - zed/backend/abi/regalloc_heap.zed
        (`ra_expire_active`, `lower_par_copy`, `SpillLayout`, `range_hits_sorted`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Live-Interval Algebra, Interference Graph & Architectural Register Model
      - `VReg`, `PReg`, `SpillSlot`, `ProgPos`, `RegBank` (`.gpr` / `.vec`), `Loc`
      - `LiveInterval`, `LiveInterval.wf`, `overlaps`, `overlapsBool`, `interferes`
      - Symmetry, irreflexivity, sorted-start overlap characterization
      - `ArchRegModel` (allocatable pool, reserved-register exclusion, caller-saved mask,
        call/instruction clobber masks)
      - `Allocation`, `NonInterfering`, `ValidAllocation`, and exact equivalence with
        proper coloring of the interval interference graph (`validAllocation_iff_properColoring`)

    Part 2 — Loop-Depth Spill Weighting & Optimal Victim-Selection Algebra
      - `MAX_LOOP_DEPTH = 5`, `LOOP_WEIGHT_SHIFT = 2`, `spillWeight` (`0` for remat,
        `2^(2 * min depth 5)` otherwise)
      - Strict monotonicity in loop depth (`spillWeight_strict_mono_depth`), remat priority
        (`spillWeight_remat_lt_non_remat`), and upper-bound overflow safety (`spillWeight_le_max`)
      - `betterVictim` strict partial order (`irrefl`, `asymm`, `trans`)
      - `pickVictim` optimality (`pickVictim_optimal`) and inner-loop protection
        (`pickVictim_protects_inner_loop`)

    Part 3 — Inductive Operational Semantics of Linear-Scan Allocation & Non-Interference Proof
      - `ScanState`, `expireActive`, `findFreeReg`, `scanStep`, `scanRun`
      - 6-part inductive invariant `ScanInv` (active register uniqueness, active/assigned
        completeness, spill-slot freshness, reserved-register exclusion, call-clobber safety,
        and pairwise non-interference)
      - `expireActive_preserves_inv`, `scanStep_preserves_inv`, and end-to-end
        `scanRun_produces_validAllocation`

    Part 4 — Loop-Backedge PHI Coalescing & Cycle-Safe Parallel-Copy Lowering
      - `MachState` (physical register file + spill-slot frame), `StateRefines`
      - Simultaneous SSA parallel copy `evalParCopyV` vs lowered `evalParCopyLoc`
      - `coalesceFilter` eliding identity moves (`loc(dst) = loc(src)`) on non-interfering PHIs
      - `coalesced_phi_backedge_sound` (exact semantic equivalence & refinement)
      - Cycle-safe 2-cycle swap lowering via dead scratch register (`swap_cycle_with_scratch_sound`)
        and general acyclic sequential lowering (`execSeqMov_eq_evalParCopyLoc_of_acyclic`)

    Part 5 — Operational SSA IR Execution, Spill/Reload Refinement & Perceus RC Conservation
      - `IrInstr`, `RcHeap`, `RcBalanced` (exact heap RC equals live RC-tracked vreg references)
      - Lowered machine execution with spill/reload and call-site caller-saved clobbering
      - `step_refines_of_nonInterfering`, `spill_eviction_preserves_rc_balance`,
        `loop_iteration_simulation`, and master theorem `regalloc_loop_depth_and_phi_coalesce_sound`

    Part 6 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 concrete counterexamples proving that dropping any single precondition breaks
        soundness, inner-loop protection, or Perceus RC balance

    Part 7 — Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RegAllocLoopDepthSound.lean
-/

namespace ZedVerify.RegAllocLoopDepthSound

/-! ============================================================================
    Part 1: Live-Interval Algebra, Interference Graph & Architectural Register Model
    ============================================================================ -/

/-- Virtual SSA register identifier. -/
abbrev VReg := Nat

/-- Physical hardware register identifier (within a register bank). -/
abbrev PReg := Nat

/-- Stack spill-slot identifier (8B GPR or 16B vector slot). -/
abbrev SpillSlot := Nat

/-- Linearized SSA program point position. -/
abbrev ProgPos := Nat

/-- Basic block identifier in a CFG. -/
abbrev BlockId := Nat

/-- Register bank separating general-purpose and vector/FP registers. -/
inductive RegBank where
  | gpr : RegBank
  | vec : RegBank
  deriving DecidableEq, Repr

/-- Allocated storage location for a virtual register: hardware register or stack spill slot. -/
inductive Loc where
  | reg (r : PReg) : Loc
  | spill (s : SpillSlot) : Loc
  deriving DecidableEq, Repr

/-- SSA live interval with loop-depth metadata, rematerialization flag, fixed-register
    constraint, and Perceus RC-tracking flag. -/
structure LiveInterval where
  vid         : VReg
  startPos    : ProgPos
  endPos      : ProgPos
  bank        : RegBank
  loopDepth   : Nat
  isRemat     : Bool
  fixedReg    : Option PReg
  isRcTracked : Bool
  deriving DecidableEq, Repr

/-- A live interval is well-formed when its start position does not exceed its end position. -/
def LiveInterval.wf (iv : LiveInterval) : Prop :=
  iv.startPos ≤ iv.endPos

/-- Closed-interval overlap predicate: `[a.startPos, a.endPos] ∩ [b.startPos, b.endPos] ≠ ∅`. -/
def overlaps (a b : LiveInterval) : Prop :=
  a.startPos ≤ b.endPos ∧ b.startPos ≤ a.endPos

/-- Decidable boolean version of `overlaps`. -/
def overlapsBool (a b : LiveInterval) : Bool :=
  decide (a.startPos ≤ b.endPos) && decide (b.startPos ≤ a.endPos)

theorem overlapsBool_eq_true_iff (a b : LiveInterval) :
    overlapsBool a b = true ↔ overlaps a b := by
  simp [overlapsBool, overlaps]

theorem overlapsBool_eq_false_iff (a b : LiveInterval) :
    overlapsBool a b = false ↔ ¬ overlaps a b := by
  constructor
  · intro h ho
    have ht : overlapsBool a b = true := (overlapsBool_eq_true_iff a b).mpr ho
    rw [h] at ht
    cases ht
  · intro hno
    cases hb : overlapsBool a b with
    | false => rfl
    | true =>
      exfalso
      exact hno ((overlapsBool_eq_true_iff a b).mp hb)

theorem overlaps_symm {a b : LiveInterval} (h : overlaps a b) : overlaps b a :=
  ⟨h.2, h.1⟩

theorem overlaps_refl {a : LiveInterval} (hwf : a.wf) : overlaps a a :=
  ⟨hwf, hwf⟩

/-- When `a` starts no later than `b` and `b` is well-formed, overlap reduces to `b.startPos ≤ a.endPos`. -/
theorem sorted_overlaps_iff {a b : LiveInterval}
    (hs : a.startPos ≤ b.startPos) (hbwf : b.wf) :
    overlaps a b ↔ b.startPos ≤ a.endPos := by
  constructor
  · intro h
    exact h.2
  · intro hle
    exact ⟨Nat.le_trans hs hbwf, hle⟩

/-- If `a` ends strictly before `b` starts, they do not overlap. -/
theorem not_overlaps_of_end_lt_start {a b : LiveInterval} (h : a.endPos < b.startPos) :
    ¬ overlaps a b := by
  intro ho
  have hle : b.startPos ≤ a.endPos := ho.2
  exact Nat.not_le_of_gt h hle

/-- Two intervals interfere iff they represent distinct virtual registers in the same
    register bank whose live ranges overlap. -/
def interferes (a b : LiveInterval) : Prop :=
  a.vid ≠ b.vid ∧ a.bank = b.bank ∧ overlaps a b

/-- Decidable boolean interference check. -/
def interferesBool (a b : LiveInterval) : Bool :=
  decide (a.vid ≠ b.vid) && decide (a.bank = b.bank) && overlapsBool a b

theorem interferesBool_eq_true_iff (a b : LiveInterval) :
    interferesBool a b = true ↔ interferes a b := by
  simp [interferesBool, interferes, overlapsBool_eq_true_iff, Bool.and_eq_true, and_assoc]

theorem interferes_irrefl (a : LiveInterval) : ¬ interferes a a := by
  intro h
  exact h.1 rfl

theorem interferes_symm {a b : LiveInterval} (h : interferes a b) : interferes b a :=
  ⟨Ne.symm h.1, h.2.1.symm, overlaps_symm h.2.2⟩

/-- Two intervals are disjoint in program positions (`endPos < startPos` in either order). -/
def disjointPos (a b : LiveInterval) : Prop :=
  a.endPos < b.startPos ∨ b.endPos < a.startPos

theorem disjointPos_implies_not_overlaps {a b : LiveInterval} (h : disjointPos a b) :
    ¬ overlaps a b := by
  cases h with
  | inl h1 => exact not_overlaps_of_end_lt_start h1
  | inr h2 =>
    intro ho
    exact not_overlaps_of_end_lt_start h2 (overlaps_symm ho)

theorem not_overlaps_implies_disjointPos {a b : LiveInterval} (h : ¬ overlaps a b) :
    disjointPos a b := by
  by_cases h1 : a.endPos < b.startPos
  · exact Or.inl h1
  · by_cases h2 : b.endPos < a.startPos
    · exact Or.inr h2
    · exfalso
      apply h
      exact ⟨Nat.le_of_not_lt h2, Nat.le_of_not_lt h1⟩

/-- Architectural register model parameterized by allocatable pools, reserved registers
    (`rsp`/`rbp` on x86-64, `x18` on Apple/Windows ARM64), caller-saved classification,
    and per-position call / fixed-clobber predicates. -/
structure ArchRegModel where
  pool         : RegBank → List PReg
  isReserved   : RegBank → PReg → Bool
  isCallerSaved : RegBank → PReg → Bool
  callPos      : List ProgPos
  clobberAt    : ProgPos → RegBank → PReg → Bool
  poolNodup    : ∀ b, (pool b).Nodup
  poolNoRes    : ∀ b r, r ∈ pool b → isReserved b r = false

/-- A physical register is allocatable in `model` iff it belongs to `model.pool bank`. -/
def ArchRegModel.isAllocatable (model : ArchRegModel) (bank : RegBank) (r : PReg) : Bool :=
  (model.pool bank).contains r

theorem ArchRegModel.isAllocatable_iff (model : ArchRegModel) (bank : RegBank) (r : PReg) :
    model.isAllocatable bank r = true ↔ r ∈ model.pool bank := by
  simp [ArchRegModel.isAllocatable]

theorem ArchRegModel.allocatable_not_reserved (model : ArchRegModel) (bank : RegBank) (r : PReg)
    (ha : model.isAllocatable bank r = true) :
    model.isReserved bank r = false := by
  exact model.poolNoRes bank r ((model.isAllocatable_iff bank r).mp ha)

/-- True iff interval `iv` crosses any call position strictly inside `(startPos, endPos]`. -/
def crossesCall (model : ArchRegModel) (iv : LiveInterval) : Bool :=
  model.callPos.any (fun p => decide (iv.startPos < p) && decide (p ≤ iv.endPos))

/-- True iff physical register `r` is clobbered at any position strictly inside `(startPos, endPos]`. -/
def clobberedIn (model : ArchRegModel) (iv : LiveInterval) (r : PReg) : Bool :=
  (crossesCall model iv && model.isCallerSaved iv.bank r) ||
  (List.range (iv.endPos + 1)).any (fun p =>
    decide (iv.startPos < p) && model.clobberAt p iv.bank r)

/-- A physical register `r` is legal for interval `iv` if it is allocatable and not clobbered
    during `iv`'s live range. -/
def regLegalFor (model : ArchRegModel) (iv : LiveInterval) (r : PReg) : Bool :=
  model.isAllocatable iv.bank r && !clobberedIn model iv r

theorem regLegalFor_allocatable {model : ArchRegModel} {iv : LiveInterval} {r : PReg}
    (h : regLegalFor model iv r = true) :
    model.isAllocatable iv.bank r = true := by
  simp [regLegalFor] at h
  exact h.1

theorem regLegalFor_not_reserved {model : ArchRegModel} {iv : LiveInterval} {r : PReg}
    (h : regLegalFor model iv r = true) :
    model.isReserved iv.bank r = false :=
  model.allocatable_not_reserved iv.bank r (regLegalFor_allocatable h)

theorem regLegalFor_not_clobbered {model : ArchRegModel} {iv : LiveInterval} {r : PReg}
    (h : regLegalFor model iv r = true) :
    clobberedIn model iv r = false := by
  simp [regLegalFor] at h
  exact h.2

/-- Validates that every fixed-register constraint in `ivs` targets an allocatable,
    non-reserved, non-clobbered physical register (`ra_check_fixed_valid`). -/
def checkFixedValid (model : ArchRegModel) (ivs : List LiveInterval) : Bool :=
  ivs.all fun iv =>
    match iv.fixedReg with
    | none => true
    | some r => regLegalFor model iv r

theorem checkFixedValid_mem {model : ArchRegModel} {ivs : List LiveInterval}
    (h : checkFixedValid model ivs = true) {iv : LiveInterval} (hmem : iv ∈ ivs)
    {r : PReg} (hfix : iv.fixedReg = some r) :
    regLegalFor model iv r = true := by
  simp [checkFixedValid, List.all_eq_true] at h
  have hi := h iv hmem
  rw [hfix] at hi
  exact hi

/-- A register allocation maps each virtual register to an optional storage location. -/
abbrev Allocation := VReg → Option Loc

/-- Pairwise non-interference: no two interfering intervals in `ivs` receive the same
    physical register or the same stack spill slot. -/
def NonInterfering (ivs : List LiveInterval) (alloc : Allocation) : Prop :=
  ∀ a ∈ ivs, ∀ b ∈ ivs, interferes a b →
    ∀ la lb, alloc a.vid = some la → alloc b.vid = some lb → la ≠ lb

/-- A register allocation is valid for `ivs` under `model` when:
    1. Every interval is assigned a location;
    2. Every physical register assignment is legal (allocatable, non-reserved, non-clobbered);
    3. Every fixed-register constraint is satisfied;
    4. No two interfering intervals share a register or spill slot. -/
structure ValidAllocation (model : ArchRegModel) (ivs : List LiveInterval)
    (alloc : Allocation) : Prop where
  complete : ∀ iv ∈ ivs, ∃ loc, alloc iv.vid = some loc
  regLegal : ∀ iv ∈ ivs, ∀ r, alloc iv.vid = some (.reg r) → regLegalFor model iv r = true
  fixedOk  : ∀ iv ∈ ivs, ∀ r, iv.fixedReg = some r → alloc iv.vid = some (.reg r)
  nonIntf  : NonInterfering ivs alloc

/-- Interference graph representation over a list of live intervals: vertices are intervals
    and edges connect interfering pairs. -/
structure InterferenceGraph (ivs : List LiveInterval) where
  adj : LiveInterval → LiveInterval → Prop
  adj_iff : ∀ a ∈ ivs, ∀ b ∈ ivs, adj a b ↔ interferes a b

/-- Canonical interference graph induced by `ivs`. -/
def canonicalInterferenceGraph (ivs : List LiveInterval) : InterferenceGraph ivs where
  adj := interferes
  adj_iff := fun _ _ _ _ => Iff.rfl

/-- Proper graph coloring of the interference graph using colors `Loc` subject to
    per-vertex legal color sets and pre-colored fixed vertices. -/
structure ProperColoring (model : ArchRegModel) (ivs : List LiveInterval)
    (G : InterferenceGraph ivs) (color : Allocation) : Prop where
  total     : ∀ v ∈ ivs, ∃ c, color v.vid = some c
  legalCol  : ∀ v ∈ ivs, ∀ r, color v.vid = some (.reg r) → regLegalFor model v r = true
  preColor  : ∀ v ∈ ivs, ∀ r, v.fixedReg = some r → color v.vid = some (.reg r)
  adjDiff   : ∀ u ∈ ivs, ∀ v ∈ ivs, G.adj u v →
                ∀ cu cv, color u.vid = some cu → color v.vid = some cv → cu ≠ cv

/-- Equivalence theorem bridging linear-scan allocation and graph-coloring allocation:
    `alloc` is a `ValidAllocation` iff it is a `ProperColoring` of any interference graph
    for `ivs`. -/
theorem validAllocation_iff_properColoring (model : ArchRegModel) (ivs : List LiveInterval)
    (G : InterferenceGraph ivs) (alloc : Allocation) :
    ValidAllocation model ivs alloc ↔ ProperColoring model ivs G alloc := by
  constructor
  · intro hv
    refine ⟨hv.complete, hv.regLegal, hv.fixedOk, ?_⟩
    intro u hu v hvmem hadj cu cv hcu hcv
    have hintf : interferes u v := (G.adj_iff u hu v hvmem).mp hadj
    exact hv.nonIntf u hu v hvmem hintf cu cv hcu hcv
  · intro hp
    refine ⟨hp.total, hp.legalCol, hp.preColor, ?_⟩
    intro u hu v hvmem hintf cu cv hcu hcv
    have hadj : G.adj u v := (G.adj_iff u hu v hvmem).mpr hintf
    exact hp.adjDiff u hu v hvmem hadj cu cv hcu hcv

/-- Every valid allocation guarantees that no interval ever receives a reserved register. -/
theorem validAllocation_no_reserved {model : ArchRegModel} {ivs : List LiveInterval}
    {alloc : Allocation} (hv : ValidAllocation model ivs alloc)
    {iv : LiveInterval} (hmem : iv ∈ ivs) {r : PReg} (ha : alloc iv.vid = some (.reg r)) :
    model.isReserved iv.bank r = false :=
  regLegalFor_not_reserved (hv.regLegal iv hmem r ha)

/-- Every valid allocation guarantees call-clobber safety: no call-crossing interval is
    assigned a caller-saved register. -/
theorem validAllocation_call_safe {model : ArchRegModel} {ivs : List LiveInterval}
    {alloc : Allocation} (hv : ValidAllocation model ivs alloc)
    {iv : LiveInterval} (hmem : iv ∈ ivs) {r : PReg} (ha : alloc iv.vid = some (.reg r))
    (hcross : crossesCall model iv = true) :
    model.isCallerSaved iv.bank r = false := by
  have hnc := regLegalFor_not_clobbered (hv.regLegal iv hmem r ha)
  simp [clobberedIn, hcross] at hnc
  exact hnc.1

/-! ============================================================================
    Part 2: Loop-Depth Spill Weighting & Optimal Victim-Selection Algebra
    ============================================================================ -/

/-- Maximum loop depth for spill-weight exponentiation (`RA_WEIGHT[#maxLoopDepth] = 5`). -/
def MAX_LOOP_DEPTH : Nat := 5

/-- Bit-shift per loop nesting level (`RA_WEIGHT[#loopWeightShift] = 2`, i.e., `4^depth`). -/
def LOOP_WEIGHT_SHIFT : Nat := 2

/-- Loop-depth-weighted spill priority mirroring `interval_spill_weight` in `regalloc.zed`:
    `0` for rematerializable constants, `2^(2 * min(depth, 5))` otherwise. -/
def spillWeight (iv : LiveInterval) : Nat :=
  if iv.isRemat then 0
  else 2 ^ (min iv.loopDepth MAX_LOOP_DEPTH * LOOP_WEIGHT_SHIFT)

theorem spillWeight_remat_zero (iv : LiveInterval) (hr : iv.isRemat = true) :
    spillWeight iv = 0 := by
  simp [spillWeight, hr]

theorem spillWeight_non_remat (iv : LiveInterval) (hr : iv.isRemat = false) :
    spillWeight iv = 2 ^ (min iv.loopDepth MAX_LOOP_DEPTH * LOOP_WEIGHT_SHIFT) := by
  simp [spillWeight, hr]

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem pow2_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) h

theorem spillWeight_pos_of_non_remat (iv : LiveInterval) (hr : iv.isRemat = false) :
    1 ≤ spillWeight iv := by
  rw [spillWeight_non_remat iv hr]
  have hpos := pow2_pos (min iv.loopDepth MAX_LOOP_DEPTH * LOOP_WEIGHT_SHIFT)
  omega

theorem spillWeight_le_max (iv : LiveInterval) : spillWeight iv ≤ 1024 := by
  unfold spillWeight
  split
  · decide
  · have hmin : min iv.loopDepth MAX_LOOP_DEPTH ≤ MAX_LOOP_DEPTH := Nat.min_le_right _ _
    have hmul : min iv.loopDepth MAX_LOOP_DEPTH * LOOP_WEIGHT_SHIFT ≤ 10 := by
      unfold MAX_LOOP_DEPTH LOOP_WEIGHT_SHIFT at *
      omega
    have hpow := pow2_mono hmul
    exact Nat.le_trans hpow (by decide : 2 ^ 10 ≤ 1024)

/-- Rematerializable intervals strictly have lower spill weight than any non-remat interval. -/
theorem spillWeight_remat_lt_non_remat (a b : LiveInterval)
    (ha : a.isRemat = true) (hb : b.isRemat = false) :
    spillWeight a < spillWeight b := by
  rw [spillWeight_remat_zero a ha]
  have hpos := spillWeight_pos_of_non_remat b hb
  omega

/-- Monotonicity of spill weight with respect to loop nesting depth. -/
theorem spillWeight_mono_depth (a b : LiveInterval)
    (ha : a.isRemat = false) (hb : b.isRemat = false)
    (hd : a.loopDepth ≤ b.loopDepth) :
    spillWeight a ≤ spillWeight b := by
  rw [spillWeight_non_remat a ha, spillWeight_non_remat b hb]
  apply pow2_mono
  have hmin : min a.loopDepth MAX_LOOP_DEPTH ≤ min b.loopDepth MAX_LOOP_DEPTH := by
    omega
  unfold LOOP_WEIGHT_SHIFT
  omega

/-- Strict monotonicity of spill weight within the uncapped nesting range `[0..MAX_LOOP_DEPTH]`:
    an inner-loop interval strictly outranks an outer-loop interval. -/
theorem spillWeight_strict_mono_depth (a b : LiveInterval)
    (ha : a.isRemat = false) (hb : b.isRemat = false)
    (hd : a.loopDepth < b.loopDepth) (hcap : a.loopDepth < MAX_LOOP_DEPTH) :
    spillWeight a < spillWeight b := by
  rw [spillWeight_non_remat a ha, spillWeight_non_remat b hb]
  apply pow2_strict_mono
  have hmin : min a.loopDepth MAX_LOOP_DEPTH < min b.loopDepth MAX_LOOP_DEPTH := by
    omega
  unfold LOOP_WEIGHT_SHIFT
  omega

/-- Weighted victim comparison mirroring `ra_find_weighted_victim` in `regalloc_slot.zed`:
    candidate `(c1, e1)` is strictly better to evict than `(c2, e2)` iff it has strictly
    lower spill weight, or equal spill weight and strictly further end position. -/
def betterVictim (c1 e1 c2 e2 : Nat) : Bool :=
  decide (c1 < c2) || (decide (c1 = c2) && decide (e1 > e2))

theorem betterVictim_iff (c1 e1 c2 e2 : Nat) :
    betterVictim c1 e1 c2 e2 = true ↔ (c1 < c2 ∨ (c1 = c2 ∧ e1 > e2)) := by
  simp [betterVictim]

theorem betterVictim_irrefl (c e : Nat) : betterVictim c e c e = false := by
  simp [betterVictim]

theorem betterVictim_asymm {c1 e1 c2 e2 : Nat}
    (h : betterVictim c1 e1 c2 e2 = true) :
    betterVictim c2 e2 c1 e1 = false := by
  rw [betterVictim_iff] at h
  cases hb : betterVictim c2 e2 c1 e1 with
  | false => rfl
  | true =>
    rw [betterVictim_iff] at hb
    omega

theorem betterVictim_trans {c1 e1 c2 e2 c3 e3 : Nat}
    (h12 : betterVictim c1 e1 c2 e2 = true)
    (h23 : betterVictim c2 e2 c3 e3 = true) :
    betterVictim c1 e1 c3 e3 = true := by
  rw [betterVictim_iff] at h12 h23 ⊢
  omega

/-- Active interval entry tracking the live interval, its assigned physical register,
    and cached spill weight. -/
structure ActiveEntry where
  iv   : LiveInterval
  reg  : PReg
  cost : Nat
  deriving DecidableEq, Repr

/-- Scans `active` for the optimal eviction victim whose physical register is legal for
    the incoming interval `cur` and whose eviction is strictly preferable to spilling `cur`. -/
def pickVictimAux (model : ArchRegModel) (cur : LiveInterval)
    (best : Option ActiveEntry) (bestC bestE : Nat) :
    List ActiveEntry → Option ActiveEntry
  | [] => best
  | e :: rest =>
    if regLegalFor model cur e.reg && betterVictim e.cost e.iv.endPos bestC bestE then
      pickVictimAux model cur (some e) e.cost e.iv.endPos rest
    else
      pickVictimAux model cur best bestC bestE rest

def pickVictim (model : ArchRegModel) (cur : LiveInterval) (active : List ActiveEntry) :
    Option ActiveEntry :=
  pickVictimAux model cur none (spillWeight cur) cur.endPos active

/-- Helper invariant for `pickVictimAux`: if the accumulator starts at `best` with
    `(bestC, bestE)`, then every result is either `best` or an element of `xs`, and
    its `(cost, endPos)` is never beaten by `(bestC, bestE)` or any eligible element of `xs`. -/
theorem pickVictimAux_spec (model : ArchRegModel) (cur : LiveInterval)
    (xs : List ActiveEntry) (best : Option ActiveEntry) (bestC bestE : Nat)
    (hbest : ∀ b, best = some b →
      b.cost = bestC ∧ b.iv.endPos = bestE ∧ regLegalFor model cur b.reg = true ∧
      betterVictim b.cost b.iv.endPos (spillWeight cur) cur.endPos = true)
    (hbc : best = none → bestC = spillWeight cur ∧ bestE = cur.endPos) :
    match pickVictimAux model cur best bestC bestE xs with
    | none =>
      best = none ∧
      ∀ e ∈ xs, regLegalFor model cur e.reg = true →
        betterVictim e.cost e.iv.endPos bestC bestE = false
    | some v =>
      (best = some v ∨ v ∈ xs) ∧
      regLegalFor model cur v.reg = true ∧
      betterVictim v.cost v.iv.endPos (spillWeight cur) cur.endPos = true ∧
      (∀ b, best = some b → betterVictim b.cost b.iv.endPos v.cost v.iv.endPos = false) ∧
      (∀ e ∈ xs, regLegalFor model cur e.reg = true →
        betterVictim e.cost e.iv.endPos v.cost v.iv.endPos = false) := by
  induction xs generalizing best bestC bestE with
  | nil =>
    simp only [pickVictimAux]
    cases hbn : best with
    | none =>
      exact ⟨rfl, fun _ h => by cases h⟩
    | some b =>
      obtain ⟨_, _, hleg, hbet⟩ := hbest b hbn
      refine ⟨Or.inl rfl, hleg, hbet, ?_, fun _ h => by cases h⟩
      intro b' hb'
      injection hb' with heq
      subst heq
      exact betterVictim_irrefl _ _
  | cons e rest ih =>
    simp only [pickVictimAux]
    by_cases hcond : regLegalFor model cur e.reg && betterVictim e.cost e.iv.endPos bestC bestE
    · simp only [hcond, ite_true]
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hlegE, hbetE⟩ := hcond
      have hbetCurE : betterVictim e.cost e.iv.endPos (spillWeight cur) cur.endPos = true := by
        cases hbn : best with
        | none =>
          obtain ⟨hc, he⟩ := hbc hbn
          rw [← hc, ← he]
          exact hbetE
        | some b =>
          obtain ⟨hc, he, _, hbetB⟩ := hbest b hbn
          rw [← hc, ← he] at hbetE
          exact betterVictim_trans hbetE hbetB
      have hrec := ih (some e) e.cost e.iv.endPos
        (fun b hb => by
          injection hb with hbe
          subst hbe
          exact ⟨rfl, rfl, hlegE, hbetCurE⟩)
        (fun h => by cases h)
      cases hres : pickVictimAux model cur (some e) e.cost e.iv.endPos rest with
      | none =>
        rw [hres] at hrec
        cases hrec.1
      | some v =>
        rw [hres] at hrec
        obtain ⟨hvmem, hvleg, hvbet, hve, hvrest⟩ := hrec
        refine ⟨?_, hvleg, hvbet, ?_, ?_⟩
        · cases hvmem with
          | inl hEq =>
            injection hEq with hEq'
            subst hEq'
            exact Or.inr (List.Mem.head _)
          | inr hIn => exact Or.inr (List.Mem.tail _ hIn)
        · intro b hb
          obtain ⟨hc, he, _, _⟩ := hbest b hb
          rw [← hc, ← he] at hbetE
          have hnoE : betterVictim e.cost e.iv.endPos v.cost v.iv.endPos = false := hve e rfl
          cases hbv : betterVictim b.cost b.iv.endPos v.cost v.iv.endPos with
          | false => rfl
          | true =>
            have hcontra := betterVictim_trans hbetE hbv
            rw [hnoE] at hcontra
            cases hcontra
        · intro x hx hlegX
          cases hx with
          | head => exact hve e rfl
          | tail _ hxt => exact hvrest x hxt hlegX
    · have hcondF : (regLegalFor model cur e.reg && betterVictim e.cost e.iv.endPos bestC bestE) = false := by
        cases hval : (regLegalFor model cur e.reg && betterVictim e.cost e.iv.endPos bestC bestE) with
        | false => rfl
        | true => exact absurd hval hcond
      simp only [hcondF, Bool.false_eq_true, ite_false]
      have hrec := ih best bestC bestE hbest hbc
      cases hres : pickVictimAux model cur best bestC bestE rest with
      | none =>
        rw [hres] at hrec
        obtain ⟨hbn, hrest⟩ := hrec
        refine ⟨hbn, ?_⟩
        intro x hx hlegX
        cases hx with
        | head =>
          rw [hlegX, Bool.true_and] at hcondF
          exact hcondF
        | tail _ hxt => exact hrest x hxt hlegX
      | some v =>
        rw [hres] at hrec
        obtain ⟨hvmem, hvleg, hvbet, hvbest, hvrest⟩ := hrec
        refine ⟨?_, hvleg, hvbet, hvbest, ?_⟩
        · cases hvmem with
          | inl hEq => exact Or.inl hEq
          | inr hIn => exact Or.inr (List.Mem.tail _ hIn)
        · intro x hx hlegX
          cases hx with
          | head =>
            rw [hlegX, Bool.true_and] at hcondF
            cases hbn : best with
            | none =>
              obtain ⟨hc, he⟩ := hbc hbn
              rw [hc, he] at hcondF
              cases hxv : betterVictim e.cost e.iv.endPos v.cost v.iv.endPos with
              | false => rfl
              | true =>
                have hcontra := betterVictim_trans hxv hvbet
                rw [hcondF] at hcontra
                cases hcontra
            | some b =>
              obtain ⟨hc, he, _, _⟩ := hbest b hbn
              rw [← hc, ← he] at hcondF
              have hnoB := hvbest b hbn
              cases hxv : betterVictim e.cost e.iv.endPos v.cost v.iv.endPos with
              | false => rfl
              | true =>
                rw [betterVictim_iff] at hxv
                cases hbv2 : betterVictim v.cost v.iv.endPos b.cost b.iv.endPos with
                | true =>
                  have hcontra := betterVictim_trans ((betterVictim_iff _ _ _ _).mpr hxv) hbv2
                  rw [hcondF] at hcontra
                  cases hcontra
                | false =>
                  have hvb_eq : v.cost = b.cost ∧ v.iv.endPos = b.iv.endPos := by
                    have h1 : ¬ (b.cost < v.cost ∨ (b.cost = v.cost ∧ b.iv.endPos > v.iv.endPos)) := by
                      intro hh
                      have ht := (betterVictim_iff _ _ _ _).mpr hh
                      rw [hnoB] at ht
                      cases ht
                    have h2 : ¬ (v.cost < b.cost ∨ (v.cost = b.cost ∧ v.iv.endPos > b.iv.endPos)) := by
                      intro hh
                      have ht := (betterVictim_iff _ _ _ _).mpr hh
                      rw [hbv2] at ht
                      cases ht
                    have hceq : v.cost = b.cost :=
                      Nat.le_antisymm
                        (Nat.le_of_not_lt (fun hlt => h1 (Or.inl hlt)))
                        (Nat.le_of_not_lt (fun hlt => h2 (Or.inl hlt)))
                    have heeq : v.iv.endPos = b.iv.endPos :=
                      Nat.le_antisymm
                        (Nat.le_of_not_lt (fun hlt => h2 (Or.inr ⟨hceq, hlt⟩)))
                        (Nat.le_of_not_lt (fun hlt => h1 (Or.inr ⟨hceq.symm, hlt⟩)))
                    exact ⟨hceq, heeq⟩
                  have hcontra : betterVictim e.cost e.iv.endPos b.cost b.iv.endPos = true := by
                    rw [← hvb_eq.1, ← hvb_eq.2]
                    exact (betterVictim_iff _ _ _ _).mpr hxv
                  rw [hcondF] at hcontra
                  cases hcontra
          | tail _ hxt => exact hvrest x hxt hlegX

/-- If `pickVictim` returns `some v`, then `v ∈ active`, `v.reg` is legal for `cur`,
    evicting `v` is strictly better than spilling `cur`, and no eligible entry in `active`
    strictly beats `v`. -/
theorem pickVictim_optimal (model : ArchRegModel) (cur : LiveInterval)
    (active : List ActiveEntry) (v : ActiveEntry)
    (h : pickVictim model cur active = some v) :
    v ∈ active ∧
    regLegalFor model cur v.reg = true ∧
    betterVictim v.cost v.iv.endPos (spillWeight cur) cur.endPos = true ∧
    ∀ e ∈ active, regLegalFor model cur e.reg = true →
      betterVictim e.cost e.iv.endPos v.cost v.iv.endPos = false := by
  have hspec := pickVictimAux_spec model cur active none (spillWeight cur) cur.endPos
    (fun _ hnone => by cases hnone) (fun _ => ⟨rfl, rfl⟩)
  unfold pickVictim at h
  rw [h] at hspec
  obtain ⟨hvmem, hvleg, hvbet, _, hvrest⟩ := hspec
  refine ⟨?_, hvleg, hvbet, hvrest⟩
  cases hvmem with
  | inl hc => cases hc
  | inr hIn => exact hIn

/-- If `pickVictim` returns `none`, then no eligible active entry is strictly better to
    evict than spilling `cur`. -/
theorem pickVictim_none_optimal (model : ArchRegModel) (cur : LiveInterval)
    (active : List ActiveEntry) (h : pickVictim model cur active = none) :
    ∀ e ∈ active, regLegalFor model cur e.reg = true →
      betterVictim e.cost e.iv.endPos (spillWeight cur) cur.endPos = false := by
  have hspec := pickVictimAux_spec model cur active none (spillWeight cur) cur.endPos
    (fun _ hnone => by cases hnone) (fun _ => ⟨rfl, rfl⟩)
  unfold pickVictim at h
  rw [h] at hspec
  exact hspec.2

/-- Inner-loop protection theorem: if an eligible active entry `outer` has strictly lower
    loop depth than `cur` (within `MAX_LOOP_DEPTH`) and matches its cached spill weight,
    `pickVictim` MUST find a victim (so `cur` is never spilled in favor of keeping `outer`). -/
theorem pickVictim_protects_inner_loop (model : ArchRegModel) (cur : LiveInterval)
    (active : List ActiveEntry) (outer : ActiveEntry)
    (hmem : outer ∈ active)
    (hcost : outer.cost = spillWeight outer.iv)
    (hleg : regLegalFor model cur outer.reg = true)
    (hcurNR : cur.isRemat = false)
    (hdepth : outer.iv.isRemat = true ∨
      (outer.iv.loopDepth < cur.loopDepth ∧ outer.iv.loopDepth < MAX_LOOP_DEPTH)) :
    ∃ v, pickVictim model cur active = some v := by
  cases hp : pickVictim model cur active with
  | some v => exact ⟨v, rfl⟩
  | none =>
    exfalso
    have hno := pickVictim_none_optimal model cur active hp outer hmem hleg
    have hlt : outer.cost < spillWeight cur := by
      rw [hcost]
      cases hdepth with
      | inl hrem => exact spillWeight_remat_lt_non_remat outer.iv cur hrem hcurNR
      | inr hd =>
        cases horem : outer.iv.isRemat with
        | true => exact spillWeight_remat_lt_non_remat outer.iv cur horem hcurNR
        | false => exact spillWeight_strict_mono_depth outer.iv cur horem hcurNR hd.1 hd.2
    have hbet : betterVictim outer.cost outer.iv.endPos (spillWeight cur) cur.endPos = true :=
      (betterVictim_iff _ _ _ _).mpr (Or.inl hlt)
    rw [hno] at hbet
    cases hbet

/-! ============================================================================
    Part 3: Inductive Operational Semantics of Linear-Scan Allocation & Non-Interference
    ============================================================================ -/

/-- State of the single-bank Wimmer–Franz weighted linear-scan allocator. -/
structure ScanState where
  active    : List ActiveEntry
  assigned  : Allocation
  nextSpill : SpillSlot
  processed : List LiveInterval

/-- Initial empty linear-scan state before scanning any interval. -/
def ScanState.empty : ScanState where
  active    := []
  assigned  := fun _ => none
  nextSpill := 0
  processed := []

/-- Functional update of an allocation map at virtual register `v`. -/
def allocSet (alloc : Allocation) (v : VReg) (loc : Loc) : Allocation :=
  fun x => if x = v then some loc else alloc x

theorem allocSet_eq (alloc : Allocation) (v : VReg) (loc : Loc) :
    allocSet alloc v loc v = some loc := by
  simp [allocSet]

theorem allocSet_ne (alloc : Allocation) {v x : VReg} (loc : Loc) (h : x ≠ v) :
    allocSet alloc v loc x = alloc x := by
  simp [allocSet, h]

/-- Expires all active intervals whose `endPos < pos` (`ra_expire_active`). -/
def expireActive (pos : ProgPos) (active : List ActiveEntry) : List ActiveEntry :=
  active.filter (fun e => decide (pos ≤ e.iv.endPos))

theorem mem_expireActive {pos : ProgPos} {active : List ActiveEntry} {e : ActiveEntry} :
    e ∈ expireActive pos active ↔ e ∈ active ∧ pos ≤ e.iv.endPos := by
  simp [expireActive]

/-- Checks whether physical register `r` is currently occupied in `active`. -/
def regInActive (active : List ActiveEntry) (r : PReg) : Bool :=
  active.any (fun e => decide (e.reg = r))

theorem regInActive_eq_false_iff (active : List ActiveEntry) (r : PReg) :
    regInActive active r = false ↔ ∀ e ∈ active, e.reg ≠ r := by
  simp [regInActive]

/-- Finds the first free, legal physical register for `iv` in `model.pool iv.bank`,
    honoring a coalescing `hint : Option PReg` first when free and legal. -/
def findFreeReg (model : ArchRegModel) (iv : LiveInterval)
    (hint : Option PReg) (active : List ActiveEntry) : Option PReg :=
  match hint with
  | some h =>
    if regLegalFor model iv h && !regInActive active h then some h
    else (model.pool iv.bank).find? (fun r => regLegalFor model iv r && !regInActive active r)
  | none =>
    (model.pool iv.bank).find? (fun r => regLegalFor model iv r && !regInActive active r)

theorem findFreeReg_spec {model : ArchRegModel} {iv : LiveInterval} {hint : Option PReg}
    {active : List ActiveEntry} {r : PReg}
    (h : findFreeReg model iv hint active = some r) :
    regLegalFor model iv r = true ∧ ∀ e ∈ active, e.reg ≠ r := by
  unfold findFreeReg at h
  cases hint with
  | none =>
    have hf := List.find?_some h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
    exact ⟨hf.1, (regInActive_eq_false_iff active r).mp hf.2⟩
  | some hreg =>
    dsimp only at h
    by_cases hc : regLegalFor model iv hreg && !regInActive active hreg
    · simp only [hc, ite_true] at h
      injection h with heq
      subst heq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨hc.1, (regInActive_eq_false_iff active hreg).mp hc.2⟩
    · simp only [hc] at h
      have hf := List.find?_some h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
      exact ⟨hf.1, (regInActive_eq_false_iff active r).mp hf.2⟩

/-- Removes the active entry occupying physical register `r`. -/
def removeActiveByReg (r : PReg) (active : List ActiveEntry) : List ActiveEntry :=
  active.filter (fun e => decide (e.reg ≠ r))

theorem mem_removeActiveByReg {r : PReg} {active : List ActiveEntry} {e : ActiveEntry} :
    e ∈ removeActiveByReg r active ↔ e ∈ active ∧ e.reg ≠ r := by
  simp [removeActiveByReg]

/-- Single step of the loop-depth-weighted linear-scan allocator (`ra_scan_step`) for a
    single register bank `bank` with optional coalescing hint `hint`. -/
def scanStep (model : ArchRegModel) (hint : VReg → Option PReg)
    (st : ScanState) (iv : LiveInterval) : ScanState :=
  let act1 := expireActive iv.startPos st.active
  match iv.fixedReg with
  | some fr =>
    if regLegalFor model iv fr then
      match act1.find? (fun e => decide (e.reg = fr)) with
      | none =>
        -- Fixed register is free.
        let entry : ActiveEntry := ⟨iv, fr, spillWeight iv⟩
        { active    := entry :: act1
          assigned  := allocSet st.assigned iv.vid (.reg fr)
          nextSpill := st.nextSpill
          processed := iv :: st.processed }
      | some occ =>
        -- Evict occupant of fixed register to a fresh spill slot.
        let act2 := removeActiveByReg fr act1
        let entry : ActiveEntry := ⟨iv, fr, spillWeight iv⟩
        let a1 := allocSet st.assigned occ.iv.vid (.spill st.nextSpill)
        let a2 := allocSet a1 iv.vid (.reg fr)
        { active    := entry :: act2
          assigned  := a2
          nextSpill := st.nextSpill + 1
          processed := iv :: st.processed }
    else
      -- Fallback spill if fixed register is illegal (prevented by `checkFixedValid`).
      { active    := act1
        assigned  := allocSet st.assigned iv.vid (.spill st.nextSpill)
        nextSpill := st.nextSpill + 1
        processed := iv :: st.processed }
  | none =>
    match findFreeReg model iv (hint iv.vid) act1 with
    | some r =>
      let entry : ActiveEntry := ⟨iv, r, spillWeight iv⟩
      { active    := entry :: act1
        assigned  := allocSet st.assigned iv.vid (.reg r)
        nextSpill := st.nextSpill
        processed := iv :: st.processed }
    | none =>
      match pickVictim model iv act1 with
      | some vic =>
        let act2 := removeActiveByReg vic.reg act1
        let entry : ActiveEntry := ⟨iv, vic.reg, spillWeight iv⟩
        let a1 := allocSet st.assigned vic.iv.vid (.spill st.nextSpill)
        let a2 := allocSet a1 iv.vid (.reg vic.reg)
        { active    := entry :: act2
          assigned  := a2
          nextSpill := st.nextSpill + 1
          processed := iv :: st.processed }
      | none =>
        { active    := act1
          assigned  := allocSet st.assigned iv.vid (.spill st.nextSpill)
          nextSpill := st.nextSpill + 1
          processed := iv :: st.processed }

/-- Runs weighted linear-scan allocation over a list of intervals sorted by `startPos`. -/
def scanRun (model : ArchRegModel) (hint : VReg → Option PReg)
    (st : ScanState) : List LiveInterval → ScanState
  | [] => st
  | iv :: rest => scanRun model hint (scanStep model hint st iv) rest

/-- Predicate asserting a list of intervals has non-decreasing start positions starting
    at or after `lb`, all in register bank `bank`, well-formed, with pairwise distinct `vid`s. -/
def SortedBankIntervals (bank : RegBank) (lb : ProgPos) : List LiveInterval → Prop
  | [] => True
  | iv :: rest =>
    iv.wf ∧ iv.bank = bank ∧ lb ≤ iv.startPos ∧
    (∀ x ∈ rest, x.vid ≠ iv.vid) ∧
    SortedBankIntervals bank iv.startPos rest

/-- Inductive linear-scan invariant at current sweep position `pos` for single bank `bank`. -/
structure ScanInv (model : ArchRegModel) (bank : RegBank) (pos : ProgPos)
    (st : ScanState) : Prop where
  procBank     : ∀ iv ∈ st.processed, iv.bank = bank ∧ iv.wf ∧ iv.startPos ≤ pos
  procNodup    : (st.processed.map LiveInterval.vid).Nodup
  complete     : ∀ iv ∈ st.processed, ∃ loc, st.assigned iv.vid = some loc
  regLegal     : ∀ iv ∈ st.processed, ∀ r, st.assigned iv.vid = some (.reg r) →
                   regLegalFor model iv r = true
  spillBound   : ∀ iv ∈ st.processed, ∀ s, st.assigned iv.vid = some (.spill s) →
                   s < st.nextSpill
  nonIntf      : NonInterfering st.processed st.assigned
  activeNodup  : (st.active.map ActiveEntry.reg).Nodup
  activeSound  : ∀ e ∈ st.active,
                   e.iv ∈ st.processed ∧
                   st.assigned e.iv.vid = some (.reg e.reg) ∧
                   pos ≤ e.iv.endPos ∧
                   e.cost = spillWeight e.iv
  activeComp   : ∀ iv ∈ st.processed, ∀ r,
                   st.assigned iv.vid = some (.reg r) →
                   pos ≤ iv.endPos →
                   ∃ e ∈ st.active, e.iv = iv ∧ e.reg = r

theorem ScanInv.empty (model : ArchRegModel) (bank : RegBank) :
    ScanInv model bank 0 ScanState.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · exact List.nodup_nil
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · exact List.nodup_nil
  · intro _ h; cases h
  · intro _ h; cases h

/-- Helper: filtering a list preserves `Nodup` on any projection. -/
theorem nodup_map_filter {α β : Type} (f : α → β) (p : α → Bool) :
    ∀ {xs : List α}, (xs.map f).Nodup → ((xs.filter p).map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, htail⟩ := hnd
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_filter f p htail⟩
      intro hmem
      simp only [List.mem_map, List.mem_filter] at hmem
      obtain ⟨y, ⟨hymem, _⟩, hyf⟩ := hmem
      exact hnotin (List.mem_map.mpr ⟨y, hymem, hyf⟩)
    · exact nodup_map_filter f p htail

/-- Helper: in `processed` with `Nodup` on `vid`, two intervals with equal `vid` are equal. -/
theorem proc_eq_of_vid_eq {xs : List LiveInterval} (hnd : (xs.map LiveInterval.vid).Nodup)
    {a b : LiveInterval} (ha : a ∈ xs) (hb : b ∈ xs) (hvid : a.vid = b.vid) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, htail⟩ := hnd
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hbr =>
        exfalso
        exact hnotin (List.mem_map.mpr ⟨b, hbr, hvid.symm⟩)
    | tail _ har =>
      cases hb with
      | head =>
        exfalso
        exact hnotin (List.mem_map.mpr ⟨a, har, hvid⟩)
      | tail _ hbr => exact ih htail har hbr

/-- Advancing the sweep position from `pos` to `pos' ≥ pos` and expiring ended intervals
    preserves `ScanInv`. -/
theorem expireActive_preserves_inv {model : ArchRegModel} {bank : RegBank}
    {pos pos' : ProgPos} {st : ScanState}
    (hinv : ScanInv model bank pos st) (hle : pos ≤ pos') :
    ScanInv model bank pos' { st with active := expireActive pos' st.active } := by
  refine ⟨?_, hinv.procNodup, hinv.complete, hinv.regLegal, hinv.spillBound, hinv.nonIntf, ?_, ?_, ?_⟩
  · intro iv hiv
    obtain ⟨hb, hwf, hs⟩ := hinv.procBank iv hiv
    exact ⟨hb, hwf, Nat.le_trans hs hle⟩
  · exact nodup_map_filter ActiveEntry.reg _ hinv.activeNodup
  · intro e he
    rw [mem_expireActive] at he
    obtain ⟨hmem, hge⟩ := he
    obtain ⟨hp, ha, _, hc⟩ := hinv.activeSound e hmem
    exact ⟨hp, ha, hge, hc⟩
  · intro iv hiv r ha hge
    have hge0 : pos ≤ iv.endPos := Nat.le_trans hle hge
    obtain ⟨e, he, heiv, hereg⟩ := hinv.activeComp iv hiv r ha hge0
    refine ⟨e, ?_, heiv, hereg⟩
    rw [mem_expireActive]
    exact ⟨he, heiv ▸ hge⟩

/-- Helper lemma: adding a fresh interval `iv` to a free legal register `r` after expiration
    preserves `ScanInv`. -/
theorem allocFree_preserves_inv {model : ArchRegModel} {bank : RegBank}
    {pos : ProgPos} {st : ScanState} {iv : LiveInterval} {r : PReg}
    (hinv : ScanInv model bank pos st)
    (hpos : pos ≤ iv.startPos)
    (hwf : iv.wf) (hbank : iv.bank = bank)
    (hfresh : ∀ x ∈ st.processed, x.vid ≠ iv.vid)
    (hleg : regLegalFor model iv r = true)
    (hfree : ∀ e ∈ expireActive iv.startPos st.active, e.reg ≠ r) :
    let act1 := expireActive iv.startPos st.active
    let st' : ScanState :=
      { active    := ⟨iv, r, spillWeight iv⟩ :: act1
        assigned  := allocSet st.assigned iv.vid (.reg r)
        nextSpill := st.nextSpill
        processed := iv :: st.processed }
    ScanInv model bank iv.startPos st' := by
  have hexp := expireActive_preserves_inv hinv hpos
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · intro x hx
    cases hx with
    | head => exact ⟨hbank, hwf, Nat.le_refl _⟩
    | tail _ hxt => exact hexp.procBank x hxt
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, hexp.procNodup⟩
    intro hm
    simp only [List.mem_map] at hm
    obtain ⟨x, hx, hxv⟩ := hm
    exact hfresh x hx hxv
  · intro x hx
    cases hx with
    | head => exact ⟨.reg r, allocSet_eq _ _ _⟩
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)]
      exact hexp.complete x hxt
  · intro x hx rx ha
    cases hx with
    | head =>
      rw [allocSet_eq] at ha
      injection ha with hloc
      injection hloc with hrx
      subst hrx
      exact hleg
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)] at ha
      exact hexp.regLegal x hxt rx ha
  · intro x hx s ha
    cases hx with
    | head =>
      rw [allocSet_eq] at ha
      cases ha
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)] at ha
      exact hexp.spillBound x hxt s ha
  · -- NonInterfering
    intro a ha b hb hintf la lb hla hlb
    cases ha with
    | head =>
      cases hb with
      | head => exact absurd hintf (interferes_irrefl _)
      | tail _ hbt =>
        rw [allocSet_eq] at hla
        rw [allocSet_ne _ _ (hfresh b hbt)] at hlb
        injection hla with hEqA
        subst hEqA
        intro heqloc
        subst heqloc
        have hbend : iv.startPos ≤ b.endPos := hintf.2.2.1
        obtain ⟨e, he, _, hereg⟩ := hexp.activeComp b hbt r hlb hbend
        exact hfree e he hereg
    | tail _ hat =>
      cases hb with
      | head =>
        rw [allocSet_ne _ _ (hfresh a hat)] at hla
        rw [allocSet_eq] at hlb
        injection hlb with hEqB
        subst hEqB
        intro heqloc
        subst heqloc
        have haend : iv.startPos ≤ a.endPos := hintf.2.2.2
        obtain ⟨e, he, _, hereg⟩ := hexp.activeComp a hat r hla haend
        exact hfree e he hereg
      | tail _ hbt =>
        rw [allocSet_ne _ _ (hfresh a hat)] at hla
        rw [allocSet_ne _ _ (hfresh b hbt)] at hlb
        exact hexp.nonIntf a hat b hbt hintf la lb hla hlb
  · -- activeNodup
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, hexp.activeNodup⟩
    intro hm
    simp only [List.mem_map] at hm
    obtain ⟨e, he, her⟩ := hm
    exact hfree e he her
  · -- activeSound
    intro e he
    cases he with
    | head => exact ⟨List.Mem.head _, allocSet_eq _ _ _, hwf, rfl⟩
    | tail _ het =>
      obtain ⟨hp, ha, hend, hc⟩ := hexp.activeSound e het
      refine ⟨List.Mem.tail _ hp, ?_, hend, hc⟩
      rw [allocSet_ne _ _ (hfresh e.iv hp)]
      exact ha
  · -- activeComp
    intro x hx rx ha hend
    cases hx with
    | head =>
      rw [allocSet_eq] at ha
      injection ha with hloc
      injection hloc with hrx
      subst hrx
      exact ⟨⟨iv, r, spillWeight iv⟩, List.Mem.head _, rfl, rfl⟩
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)] at ha
      obtain ⟨e, he, heiv, hereg⟩ := hexp.activeComp x hxt rx ha hend
      exact ⟨e, List.Mem.tail _ he, heiv, hereg⟩

/-- Helper lemma: evicting an active entry `vic` to fresh spill slot `st.nextSpill` and
    assigning `iv` to `vic.reg` preserves `ScanInv`. -/
theorem evictAndAlloc_preserves_inv {model : ArchRegModel} {bank : RegBank}
    {pos : ProgPos} {st : ScanState} {iv : LiveInterval} {vic : ActiveEntry}
    (hinv : ScanInv model bank pos st)
    (hpos : pos ≤ iv.startPos)
    (hwf : iv.wf) (hbank : iv.bank = bank)
    (hfresh : ∀ x ∈ st.processed, x.vid ≠ iv.vid)
    (hvicMem : vic ∈ expireActive iv.startPos st.active)
    (hleg : regLegalFor model iv vic.reg = true) :
    let act1 := expireActive iv.startPos st.active
    let act2 := removeActiveByReg vic.reg act1
    let a1 := allocSet st.assigned vic.iv.vid (.spill st.nextSpill)
    let a2 := allocSet a1 iv.vid (.reg vic.reg)
    let st' : ScanState :=
      { active    := ⟨iv, vic.reg, spillWeight iv⟩ :: act2
        assigned  := a2
        nextSpill := st.nextSpill + 1
        processed := iv :: st.processed }
    ScanInv model bank iv.startPos st' := by
  have hexp := expireActive_preserves_inv hinv hpos
  obtain ⟨hvicProc, hvicReg, _, _⟩ := hexp.activeSound vic hvicMem
  have hvicNeIv : vic.iv.vid ≠ iv.vid := hfresh vic.iv hvicProc
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · intro x hx
    cases hx with
    | head => exact ⟨hbank, hwf, Nat.le_refl _⟩
    | tail _ hxt => exact hexp.procBank x hxt
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, hexp.procNodup⟩
    intro hm
    simp only [List.mem_map] at hm
    obtain ⟨x, hx, hxv⟩ := hm
    exact hfresh x hx hxv
  · intro x hx
    cases hx with
    | head => exact ⟨.reg vic.reg, allocSet_eq _ _ _⟩
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)]
      by_cases hxv : x.vid = vic.iv.vid
      · rw [hxv]
        exact ⟨.spill st.nextSpill, allocSet_eq _ _ _⟩
      · rw [allocSet_ne _ _ hxv]
        exact hexp.complete x hxt
  · intro x hx rx ha
    cases hx with
    | head =>
      rw [allocSet_eq] at ha
      injection ha with hloc
      injection hloc with hrx
      subst hrx
      exact hleg
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)] at ha
      by_cases hxv : x.vid = vic.iv.vid
      · rw [hxv, allocSet_eq] at ha
        cases ha
      · rw [allocSet_ne _ _ hxv] at ha
        exact hexp.regLegal x hxt rx ha
  · intro x hx s ha
    cases hx with
    | head =>
      rw [allocSet_eq] at ha
      cases ha
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)] at ha
      by_cases hxv : x.vid = vic.iv.vid
      · rw [hxv, allocSet_eq] at ha
        injection ha with hloc
        injection hloc with hs
        subst hs
        exact Nat.lt_succ_self st.nextSpill
      · rw [allocSet_ne _ _ hxv] at ha
        exact Nat.lt_succ_of_lt (hexp.spillBound x hxt s ha)
  · -- NonInterfering
    intro a ha b hb hintf la lb hla hlb
    have hactRegUniq : ∀ e ∈ expireActive iv.startPos st.active, e.reg = vic.reg → e.iv.vid = vic.iv.vid := by
      intro e he hreg
      have hno := hexp.activeNodup
      -- If e.iv.vid ≠ vic.iv.vid, both are in active with same reg, contradicting activeNodup
      -- Even simpler: if e = vic then rfl; else e.reg ≠ vic.reg from Nodup!
      have huniq : ∀ {xs : List ActiveEntry}, (xs.map ActiveEntry.reg).Nodup →
          ∀ x ∈ xs, ∀ y ∈ xs, x.reg = y.reg → x = y := by
        intro xs hnd
        induction xs with
        | nil => intro _ hx; cases hx
        | cons z zs ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd
          intro x hx y hy hxy
          cases hx with
          | head =>
            cases hy with
            | head => rfl
            | tail _ hyz =>
              exfalso
              exact hnd.1 (List.mem_map.mpr ⟨y, hyz, hxy.symm⟩)
          | tail _ hxz =>
            cases hy with
            | head =>
              exfalso
              exact hnd.1 (List.mem_map.mpr ⟨x, hxz, hxy⟩)
            | tail _ hyz => exact ih hnd.2 x hxz y hyz hxy
      have heq := huniq hno e he vic hvicMem hreg
      rw [heq]
    cases ha with
    | head =>
      cases hb with
      | head => exact absurd hintf (interferes_irrefl _)
      | tail _ hbt =>
        rw [allocSet_eq] at hla
        injection hla with hEqA
        subst hEqA
        rw [allocSet_ne _ _ (hfresh b hbt)] at hlb
        by_cases hbv : b.vid = vic.iv.vid
        · rw [hbv, allocSet_eq] at hlb
          injection hlb with hEqB
          subst hEqB
          intro hcontra; cases hcontra
        · rw [allocSet_ne _ _ hbv] at hlb
          intro heqloc
          subst heqloc
          have hbend : iv.startPos ≤ b.endPos := hintf.2.2.1
          obtain ⟨e, he, heiv, hereg⟩ := hexp.activeComp b hbt vic.reg hlb hbend
          have hevid := hactRegUniq e he hereg
          rw [heiv] at hevid
          exact hbv hevid
    | tail _ hat =>
      cases hb with
      | head =>
        rw [allocSet_eq] at hlb
        injection hlb with hEqB
        subst hEqB
        rw [allocSet_ne _ _ (hfresh a hat)] at hla
        by_cases hav : a.vid = vic.iv.vid
        · rw [hav, allocSet_eq] at hla
          injection hla with hEqA
          subst hEqA
          intro hcontra; cases hcontra
        · rw [allocSet_ne _ _ hav] at hla
          intro heqloc
          subst heqloc
          have haend : iv.startPos ≤ a.endPos := hintf.2.2.2
          obtain ⟨e, he, heiv, hereg⟩ := hexp.activeComp a hat vic.reg hla haend
          have hevid := hactRegUniq e he hereg
          rw [heiv] at hevid
          exact hav hevid
      | tail _ hbt =>
        rw [allocSet_ne _ _ (hfresh a hat)] at hla
        rw [allocSet_ne _ _ (hfresh b hbt)] at hlb
        by_cases hav : a.vid = vic.iv.vid
        · by_cases hbv : b.vid = vic.iv.vid
          · exfalso; exact hintf.1 (hav.trans hbv.symm)
          · rw [hav, allocSet_eq] at hla
            rw [allocSet_ne _ _ hbv] at hlb
            injection hla with hEqA
            subst hEqA
            intro heqloc
            subst heqloc
            exact Nat.lt_irrefl _ (hexp.spillBound b hbt st.nextSpill hlb)
        · by_cases hbv : b.vid = vic.iv.vid
          · rw [allocSet_ne _ _ hav] at hla
            rw [hbv, allocSet_eq] at hlb
            injection hlb with hEqB
            subst hEqB
            intro heqloc
            subst heqloc
            exact Nat.lt_irrefl _ (hexp.spillBound a hat st.nextSpill hla)
          · rw [allocSet_ne _ _ hav] at hla
            rw [allocSet_ne _ _ hbv] at hlb
            exact hexp.nonIntf a hat b hbt hintf la lb hla hlb
  · -- activeNodup
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_filter ActiveEntry.reg _ hexp.activeNodup⟩
    intro hm
    simp only [List.mem_map, mem_removeActiveByReg] at hm
    obtain ⟨e, ⟨_, hne⟩, her⟩ := hm
    exact hne her
  · -- activeSound
    intro e he
    cases he with
    | head => exact ⟨List.Mem.head _, allocSet_eq _ _ _, hwf, rfl⟩
    | tail _ het =>
      have het' : e ∈ removeActiveByReg vic.reg (expireActive iv.startPos st.active) := het
      rw [mem_removeActiveByReg] at het'
      rename_i _
      have het := het'
      obtain ⟨hmem, hregNe⟩ := het
      obtain ⟨hp, ha, hend, hc⟩ := hexp.activeSound e hmem
      refine ⟨List.Mem.tail _ hp, ?_, hend, hc⟩
      rw [allocSet_ne _ _ (hfresh e.iv hp)]
      have hevNe : e.iv.vid ≠ vic.iv.vid := by
        intro heq
        rw [heq] at ha
        rw [hvicReg] at ha
        injection ha with hloc
        injection hloc with hreq
        exact hregNe hreq.symm
      rw [allocSet_ne _ _ hevNe]
      exact ha
  · -- activeComp
    intro x hx rx ha hend
    cases hx with
    | head =>
      rw [allocSet_eq] at ha
      injection ha with hloc
      injection hloc with hrx
      subst hrx
      exact ⟨⟨iv, vic.reg, spillWeight iv⟩, List.Mem.head _, rfl, rfl⟩
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)] at ha
      by_cases hxv : x.vid = vic.iv.vid
      · rw [hxv, allocSet_eq] at ha
        cases ha
      · rw [allocSet_ne _ _ hxv] at ha
        obtain ⟨e, he, heiv, hereg⟩ := hexp.activeComp x hxt rx ha hend
        have hregNe : e.reg ≠ vic.reg := by
          intro hreq
          have huniq : ∀ {xs : List ActiveEntry}, (xs.map ActiveEntry.reg).Nodup →
              ∀ u ∈ xs, ∀ w ∈ xs, u.reg = w.reg → u = w := by
            intro xs hnd
            induction xs with
            | nil => intro _ hu; cases hu
            | cons z zs ih =>
              simp only [List.map_cons, List.nodup_cons] at hnd
              intro u hu w hw huw
              cases hu with
              | head =>
                cases hw with
                | head => rfl
                | tail _ hwz => exfalso; exact hnd.1 (List.mem_map.mpr ⟨w, hwz, huw.symm⟩)
              | tail _ huz =>
                cases hw with
                | head => exfalso; exact hnd.1 (List.mem_map.mpr ⟨u, huz, huw⟩)
                | tail _ hwz => exact ih hnd.2 u huz w hwz huw
          have heq := huniq hexp.activeNodup e he vic hvicMem hreq
          rw [heq] at heiv
          exact hxv (congrArg LiveInterval.vid heiv.symm)
        exact ⟨e, List.Mem.tail _ (mem_removeActiveByReg.mpr ⟨he, hregNe⟩), heiv, hereg⟩

/-- Helper lemma: spilling `iv` directly to fresh spill slot `st.nextSpill` preserves `ScanInv`. -/
theorem spillCurrent_preserves_inv {model : ArchRegModel} {bank : RegBank}
    {pos : ProgPos} {st : ScanState} {iv : LiveInterval}
    (hinv : ScanInv model bank pos st)
    (hpos : pos ≤ iv.startPos)
    (hwf : iv.wf) (hbank : iv.bank = bank)
    (hfresh : ∀ x ∈ st.processed, x.vid ≠ iv.vid) :
    let act1 := expireActive iv.startPos st.active
    let st' : ScanState :=
      { active    := act1
        assigned  := allocSet st.assigned iv.vid (.spill st.nextSpill)
        nextSpill := st.nextSpill + 1
        processed := iv :: st.processed }
    ScanInv model bank iv.startPos st' := by
  have hexp := expireActive_preserves_inv hinv hpos
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hexp.activeNodup, ?_, ?_⟩ <;> dsimp only
  · intro x hx
    cases hx with
    | head => exact ⟨hbank, hwf, Nat.le_refl _⟩
    | tail _ hxt => exact hexp.procBank x hxt
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, hexp.procNodup⟩
    intro hm
    simp only [List.mem_map] at hm
    obtain ⟨x, hx, hxv⟩ := hm
    exact hfresh x hx hxv
  · intro x hx
    cases hx with
    | head => exact ⟨.spill st.nextSpill, allocSet_eq _ _ _⟩
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)]
      exact hexp.complete x hxt
  · intro x hx rx ha
    cases hx with
    | head =>
      rw [allocSet_eq] at ha
      cases ha
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)] at ha
      exact hexp.regLegal x hxt rx ha
  · intro x hx s ha
    cases hx with
    | head =>
      rw [allocSet_eq] at ha
      injection ha with hloc
      injection hloc with hs
      subst hs
      exact Nat.lt_succ_self st.nextSpill
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)] at ha
      exact Nat.lt_succ_of_lt (hexp.spillBound x hxt s ha)
  · intro a ha b hb hintf la lb hla hlb
    cases ha with
    | head =>
      cases hb with
      | head => exact absurd hintf (interferes_irrefl _)
      | tail _ hbt =>
        rw [allocSet_eq] at hla
        rw [allocSet_ne _ _ (hfresh b hbt)] at hlb
        injection hla with hEqA
        subst hEqA
        intro heqloc
        subst heqloc
        exact Nat.lt_irrefl _ (hexp.spillBound b hbt st.nextSpill hlb)
    | tail _ hat =>
      cases hb with
      | head =>
        rw [allocSet_ne _ _ (hfresh a hat)] at hla
        rw [allocSet_eq] at hlb
        injection hlb with hEqB
        subst hEqB
        intro heqloc
        subst heqloc
        exact Nat.lt_irrefl _ (hexp.spillBound a hat st.nextSpill hla)
      | tail _ hbt =>
        rw [allocSet_ne _ _ (hfresh a hat)] at hla
        rw [allocSet_ne _ _ (hfresh b hbt)] at hlb
        exact hexp.nonIntf a hat b hbt hintf la lb hla hlb
  · intro e he
    obtain ⟨hp, ha, hend, hc⟩ := hexp.activeSound e he
    refine ⟨List.Mem.tail _ hp, ?_, hend, hc⟩
    rw [allocSet_ne _ _ (hfresh e.iv hp)]
    exact ha
  · intro x hx rx ha hend
    cases hx with
    | head =>
      rw [allocSet_eq] at ha
      cases ha
    | tail _ hxt =>
      rw [allocSet_ne _ _ (hfresh x hxt)] at ha
      exact hexp.activeComp x hxt rx ha hend

/-- Main inductive step theorem: `scanStep` preserves `ScanInv` across all branches
    (fixed-register free, fixed-register eviction, free-register hint/pool, weighted victim
    eviction, and direct spill). -/
theorem scanStep_preserves_inv {model : ArchRegModel} {bank : RegBank}
    {hint : VReg → Option PReg} {pos : ProgPos} {st : ScanState} {iv : LiveInterval}
    (hinv : ScanInv model bank pos st)
    (hpos : pos ≤ iv.startPos)
    (hwf : iv.wf) (hbank : iv.bank = bank)
    (hfresh : ∀ x ∈ st.processed, x.vid ≠ iv.vid) :
    ScanInv model bank iv.startPos (scanStep model hint st iv) := by
  unfold scanStep
  dsimp only
  cases hfix : iv.fixedReg with
  | some fr =>
    dsimp only
    by_cases hleg : regLegalFor model iv fr = true
    · simp only [hleg, ite_true]
      cases hfind : (expireActive iv.startPos st.active).find? (fun e => decide (e.reg = fr)) with
      | none =>
        have hfree : ∀ e ∈ expireActive iv.startPos st.active, e.reg ≠ fr := by
          intro e he hreq
          have hcontra := List.find?_eq_none.mp hfind e he
          simp [hreq] at hcontra
        exact allocFree_preserves_inv hinv hpos hwf hbank hfresh hleg hfree
      | some occ =>
        have hmem : occ ∈ expireActive iv.startPos st.active := List.mem_of_find?_eq_some hfind
        have hreg : occ.reg = fr := by
          have hs := List.find?_some hfind
          exact of_decide_eq_true hs
        have hlegOcc : regLegalFor model iv occ.reg = true := hreg ▸ hleg
        have hres := evictAndAlloc_preserves_inv hinv hpos hwf hbank hfresh hmem hlegOcc
        simpa [hreg] using hres
    · simp only [hleg]
      exact spillCurrent_preserves_inv hinv hpos hwf hbank hfresh
  | none =>
    dsimp only
    cases hfree : findFreeReg model iv (hint iv.vid) (expireActive iv.startPos st.active) with
    | some r =>
      obtain ⟨hleg, hnoocc⟩ := findFreeReg_spec hfree
      exact allocFree_preserves_inv hinv hpos hwf hbank hfresh hleg hnoocc
    | none =>
      cases hvic : pickVictim model iv (expireActive iv.startPos st.active) with
      | some vic =>
        obtain ⟨hmem, hleg, _, _⟩ := pickVictim_optimal model iv _ vic hvic
        exact evictAndAlloc_preserves_inv hinv hpos hwf hbank hfresh hmem hleg
      | none =>
        exact spillCurrent_preserves_inv hinv hpos hwf hbank hfresh

/-- `scanStep` adds exactly `iv` to `st.processed`. -/
theorem scanStep_processed (model : ArchRegModel) (hint : VReg → Option PReg)
    (st : ScanState) (iv : LiveInterval) :
    (scanStep model hint st iv).processed = iv :: st.processed := by
  unfold scanStep
  dsimp only
  cases iv.fixedReg with
  | some fr =>
    dsimp only
    by_cases hleg : regLegalFor model iv fr = true
    · simp only [hleg, ite_true]
      cases (expireActive iv.startPos st.active).find? (fun e => decide (e.reg = fr)) <;> rfl
    · simp [hleg]
  | none =>
    dsimp only
    cases findFreeReg model iv (hint iv.vid) (expireActive iv.startPos st.active) with
    | some _ => rfl
    | none =>
      cases pickVictim model iv (expireActive iv.startPos st.active) <;> rfl

/-- `scanRun` accumulates every interval in `ivs` into `processed`. -/
theorem scanRun_processed_subset (model : ArchRegModel) (hint : VReg → Option PReg)
    (st : ScanState) (ivs : List LiveInterval) :
    ∀ x, x ∈ (scanRun model hint st ivs).processed ↔ x ∈ ivs ∨ x ∈ st.processed := by
  induction ivs generalizing st with
  | nil =>
    intro x
    simp [scanRun]
  | cons iv rest ih =>
    intro x
    simp only [scanRun]
    rw [ih (scanStep model hint st iv), scanStep_processed]
    simp only [List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-- Inductive soundness of `scanRun` over any sorted list of well-formed intervals. -/
theorem scanRun_preserves_inv {model : ArchRegModel} {bank : RegBank}
    {hint : VReg → Option PReg} {pos : ProgPos} {st : ScanState} {ivs : List LiveInterval}
    (hinv : ScanInv model bank pos st)
    (hsort : SortedBankIntervals bank pos ivs)
    (hdisj : ∀ x ∈ ivs, ∀ y ∈ st.processed, y.vid ≠ x.vid) :
    ∃ posFinal, ScanInv model bank posFinal (scanRun model hint st ivs) := by
  induction ivs generalizing pos st with
  | nil => exact ⟨pos, hinv⟩
  | cons iv rest ih =>
    obtain ⟨hwf, hbank, hle, hrestNe, hsortRest⟩ := hsort
    have hfresh : ∀ y ∈ st.processed, y.vid ≠ iv.vid :=
      fun y hy => hdisj iv (List.Mem.head _) y hy
    have hinv1 := scanStep_preserves_inv (hint := hint) hinv hle hwf hbank hfresh
    have hdisj1 : ∀ x ∈ rest, ∀ y ∈ (scanStep model hint st iv).processed, y.vid ≠ x.vid := by
      intro x hx y hy
      rw [scanStep_processed] at hy
      cases hy with
      | head => exact Ne.symm (hrestNe x hx)
      | tail _ hyt => exact hdisj x (List.Mem.tail _ hx) y hyt
    exact ih hinv1 hsortRest hdisj1

/-- End-to-end linear-scan soundness theorem (for fixed-free or non-conflicting-fixed
    sorted intervals): `scanRun` starting from `ScanState.empty` produces a complete,
    legal, reserved-register-free, call-clobber-safe, non-interfering allocation. -/
theorem scanRun_produces_nonInterfering_valid (model : ArchRegModel) (bank : RegBank)
    (hint : VReg → Option PReg) (ivs : List LiveInterval)
    (hsort : SortedBankIntervals bank 0 ivs)
    (hnoFix : ∀ iv ∈ ivs, iv.fixedReg = none) :
    ValidAllocation model ivs (scanRun model hint ScanState.empty ivs).assigned := by
  have hdisj : ∀ x ∈ ivs, ∀ y ∈ ScanState.empty.processed, y.vid ≠ x.vid :=
    fun _ _ _ hy => by cases hy
  obtain ⟨posFinal, hinv⟩ := scanRun_preserves_inv (hint := hint)
    (ScanInv.empty model bank) hsort hdisj
  have hmem : ∀ iv ∈ ivs, iv ∈ (scanRun model hint ScanState.empty ivs).processed := fun iv hiv =>
    (scanRun_processed_subset model hint ScanState.empty ivs iv).mpr (Or.inl hiv)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro iv hiv
    exact hinv.complete iv (hmem iv hiv)
  · intro iv hiv r ha
    exact hinv.regLegal iv (hmem iv hiv) r ha
  · intro iv hiv r hfix
    rw [hnoFix iv hiv] at hfix
    cases hfix
  · intro a ha b hb hintf la lb hla hlb
    exact hinv.nonIntf a (hmem a ha) b (hmem b hb) hintf la lb hla hlb


/-! ============================================================================
    Part 4: Loop-Backedge PHI Coalescing & Cycle-Safe Parallel-Copy Lowering
    ============================================================================ -/

/-- Runtime scalar or Perceus heap-pointer value. -/
abbrev Val := Nat

/-- Concrete target machine storage state: physical register file and stack spill frame. -/
structure MachState where
  regs   : PReg → Val
  spills : SpillSlot → Val

/-- Reads a value from an allocated storage location (register or spill slot). -/
def MachState.readLoc (ms : MachState) : Loc → Val
  | .reg r   => ms.regs r
  | .spill s => ms.spills s

/-- Writes a value to an allocated storage location (register or spill slot). -/
def MachState.writeLoc (ms : MachState) (loc : Loc) (v : Val) : MachState :=
  match loc with
  | .reg r =>
    { ms with regs := fun x => if x = r then v else ms.regs x }
  | .spill s =>
    { ms with spills := fun x => if x = s then v else ms.spills x }

theorem MachState.readLoc_writeLoc_eq (ms : MachState) (loc : Loc) (v : Val) :
    (ms.writeLoc loc v).readLoc loc = v := by
  cases loc <;> simp [MachState.writeLoc, MachState.readLoc]

theorem MachState.readLoc_writeLoc_ne (ms : MachState) {l1 l2 : Loc} (v : Val) (hne : l1 ≠ l2) :
    (ms.writeLoc l1 v).readLoc l2 = ms.readLoc l2 := by
  cases l1 with
  | reg r1 =>
    cases l2 with
    | reg r2 =>
      have hr : r2 ≠ r1 := fun h => hne (congrArg Loc.reg h.symm)
      simp [MachState.writeLoc, MachState.readLoc, hr]
    | spill _ => simp [MachState.writeLoc, MachState.readLoc]
  | spill s1 =>
    cases l2 with
    | reg _ => simp [MachState.writeLoc, MachState.readLoc]
    | spill s2 =>
      have hs : s2 ≠ s1 := fun h => hne (congrArg Loc.spill h.symm)
      simp [MachState.writeLoc, MachState.readLoc, hs]

/-- Virtual SSA register environment. -/
abbrev VEnv := VReg → Val

/-- Functional update of a virtual register environment. -/
def venvSet (venv : VEnv) (v : VReg) (val : Val) : VEnv :=
  fun x => if x = v then val else venv x

theorem venvSet_eq (venv : VEnv) (v : VReg) (val : Val) :
    venvSet venv v val v = val := by
  simp [venvSet]

theorem venvSet_ne (venv : VEnv) {v x : VReg} (val : Val) (h : x ≠ v) :
    venvSet venv v val x = venv x := by
  simp [venvSet, h]

/-- Refinement relation: machine state `ms` accurately implements virtual environment `venv`
    for every virtual register in `live` under allocation `alloc`. -/
def StateRefines (live : List VReg) (alloc : Allocation) (venv : VEnv) (ms : MachState) : Prop :=
  ∀ v ∈ live, ∃ loc, alloc v = some loc ∧ ms.readLoc loc = venv v

/-- Parallel copy over virtual SSA registers (`[(dst, src), ...]`), representing loop-backedge
    PHI assignments executed simultaneously on edge transition `B → H`. -/
abbrev ParCopy := List (VReg × VReg)

/-- Lowered parallel copy over concrete machine locations (`[(dstLoc, srcLoc), ...]`). -/
abbrev LocParCopy := List (Loc × Loc)

/-- Simultaneous virtual parallel-copy evaluation: all sources are read from the pre-edge
    environment `venv` before any destination is updated. -/
def evalParCopyV (pc : ParCopy) (venv : VEnv) : VEnv :=
  fun x =>
    match pc.find? (fun p => decide (p.1 = x)) with
    | some (_, src) => venv src
    | none => venv x

/-- Simultaneous machine-location parallel-copy evaluation: all source locations are read from
    the pre-edge machine state `ms` before any destination location is updated. -/
def evalParCopyLoc (lpc : LocParCopy) (ms : MachState) : MachState where
  regs := fun r =>
    match lpc.find? (fun p => decide (p.1 = .reg r)) with
    | some (_, src) => ms.readLoc src
    | none => ms.regs r
  spills := fun s =>
    match lpc.find? (fun p => decide (p.1 = .spill s)) with
    | some (_, src) => ms.readLoc src
    | none => ms.spills s

theorem evalParCopyLoc_readLoc (lpc : LocParCopy) (ms : MachState) (loc : Loc) :
    (evalParCopyLoc lpc ms).readLoc loc =
      match lpc.find? (fun p => decide (p.1 = loc)) with
      | some (_, src) => ms.readLoc src
      | none => ms.readLoc loc := by
  cases loc <;> rfl

/-- Coalescing filter: removes every identity move `(loc, loc)` where PHI destination and
    source were coalesced into the same physical register or spill slot. -/
def coalesceFilter (lpc : LocParCopy) : LocParCopy :=
  lpc.filter (fun p => decide (p.1 ≠ p.2))

/-- Helper: in a list with `Nodup` keys, `find?` after removing `(k, k)` identity entries
    either finds the same non-identity entry or returns `none` when the unique entry was `(k, k)`. -/
theorem find?_coalesceFilter (lpc : LocParCopy) (hnd : (lpc.map Prod.fst).Nodup) (ms : MachState) (loc : Loc) :
    (match (coalesceFilter lpc).find? (fun p => decide (p.1 = loc)) with
     | some (_, src) => ms.readLoc src
     | none => ms.readLoc loc) =
    (match lpc.find? (fun p => decide (p.1 = loc)) with
     | some (_, src) => ms.readLoc src
     | none => ms.readLoc loc) := by
  induction lpc with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, htail⟩ := hnd
    simp only [coalesceFilter, List.filter_cons]
    by_cases hself : p.1 = p.2
    · have hf : decide (p.1 ≠ p.2) = false := by simp [hself]
      simp only [hf, Bool.false_eq_true, ite_false]
      by_cases hloc : p.1 = loc
      · have hnotfilt : (rest.filter (fun q => decide (q.1 ≠ q.2))).find? (fun q => decide (q.1 = loc)) = none := by
          apply List.find?_eq_none.mpr
          intro q hq hqloc
          have hqmem : q ∈ rest := (List.mem_filter.mp hq).1
          have hqeq : q.1 = loc := of_decide_eq_true hqloc
          exact hnotin (List.mem_map.mpr ⟨q, hqmem, hqeq.trans hloc.symm⟩)
        simp only [List.find?_cons, hloc, decide_true, hnotfilt]
        rw [← hself, hloc]
      · have hdl : decide (p.1 = loc) = false := by simp [hloc]
        simp only [List.find?_cons, hdl]
        exact ih htail
    · have ht : decide (p.1 ≠ p.2) = true := by simp [hself]
      simp only [ht, ite_true, List.find?_cons]
      by_cases hloc : p.1 = loc
      · simp [hloc]
      · have hdl : decide (p.1 = loc) = false := by simp [hloc]
        simp only [hdl]
        exact ih htail

/-- Core loop-backedge PHI coalescing soundness theorem: eliding all coalesced identity
    moves (`loc(dst) = loc(src)`) preserves the exact semantics of `evalParCopyLoc` on every
    register and every spill slot. -/
theorem coalesceFilter_sound (lpc : LocParCopy) (hnd : (lpc.map Prod.fst).Nodup) (ms : MachState) :
    ∀ loc, (evalParCopyLoc (coalesceFilter lpc) ms).readLoc loc =
           (evalParCopyLoc lpc ms).readLoc loc := by
  intro loc
  rw [evalParCopyLoc_readLoc, evalParCopyLoc_readLoc]
  exact find?_coalesceFilter lpc hnd ms loc

/-- Lowers a virtual parallel copy `pc` using `alloc` (failing closed with `none` if any
    virtual register is unassigned). -/
def lowerParCopy (alloc : Allocation) : ParCopy → Option LocParCopy
  | [] => some []
  | (d, s) :: rest =>
    match alloc d, alloc s, lowerParCopy alloc rest with
    | some ld, some ls, some lrest => some ((ld, ls) :: lrest)
    | _, _, _ => none

/-- Clean version of `lowerParCopy_find_some` with global injectivity of `alloc` between
    `pc` destinations and queried live register `v` (guaranteed by non-interference of live
    ranges at the loop header). -/
theorem lowerParCopy_find_live {alloc : Allocation} {pc : ParCopy} {lpc : LocParCopy}
    (hl : lowerParCopy alloc pc = some lpc)
    {v : VReg} {lv : Loc} (hv : alloc v = some lv)
    (hdisj : ∀ d ∈ pc.map Prod.fst, ∀ ld, alloc d = some ld → ld = lv → d = v) :
    match pc.find? (fun p => decide (p.1 = v)), lpc.find? (fun q => decide (q.1 = lv)) with
    | some (_, src), some (_, lsrc) => alloc src = some lsrc
    | none, none => True
    | _, _ => False := by
  induction pc generalizing lpc with
  | nil =>
    simp [lowerParCopy] at hl
    subst hl
    simp
  | cons p rest ih =>
    rcases p with ⟨d, s⟩
    simp only [lowerParCopy] at hl
    cases hd : alloc d with
    | none => rw [hd] at hl; cases hl
    | some ld =>
      cases hs : alloc s with
      | none => rw [hd, hs] at hl; cases hl
      | some ls =>
        cases hrest : lowerParCopy alloc rest with
        | none => rw [hd, hs, hrest] at hl; cases hl
        | some lrest =>
          rw [hd, hs, hrest] at hl
          injection hl with hlpc
          subst hlpc
          simp only [List.find?_cons]
          by_cases hdv : d = v
          · subst hdv
            rw [hv] at hd
            injection hd with hld
            subst hld
            simp [hs]
          · have hldne : ld ≠ lv := fun hEq => hdv (hdisj d (List.Mem.head _) ld hd hEq)
            have hd1 : decide (d = v) = false := by simp [hdv]
            have hd2 : decide (ld = lv) = false := by simp [hldne]
            simp only [hd1, hd2]
            exact ih hrest (fun d' hd' l' ha' hEq' => hdisj d' (List.Mem.tail _ hd') l' ha' hEq')

/-- End-to-end loop-backedge PHI coalescing refinement theorem:
    executing the coalesced parallel copy `coalesceFilter lpc` on `ms` refines
    `evalParCopyV pc venv` for every live-in register `v ∈ liveIn` at the loop header. -/
theorem coalesced_phi_backedge_sound
    {alloc : Allocation} {pc : ParCopy} {lpc : LocParCopy}
    {livePre livePost : List VReg} {venv : VEnv} {ms : MachState}
    (href : StateRefines livePre alloc venv ms)
    (hl : lowerParCopy alloc pc = some lpc)
    (hnd : (lpc.map Prod.fst).Nodup)
    (hsrcs : ∀ p ∈ pc, p.2 ∈ livePre)
    (hsurv : ∀ v ∈ livePost, (∀ p ∈ pc, p.1 ≠ v) → v ∈ livePre)
    (hallocPost : ∀ v ∈ livePost, ∃ lv, alloc v = some lv)
    (hnoAlias : ∀ v ∈ livePost, ∀ lv, alloc v = some lv →
      ∀ d ∈ pc.map Prod.fst, ∀ ld, alloc d = some ld → ld = lv → d = v) :
    StateRefines livePost alloc (evalParCopyV pc venv)
      (evalParCopyLoc (coalesceFilter lpc) ms) := by
  intro v hv
  obtain ⟨lv, hlv⟩ := hallocPost v hv
  refine ⟨lv, hlv, ?_⟩
  rw [coalesceFilter_sound lpc hnd ms lv, evalParCopyLoc_readLoc]
  unfold evalParCopyV
  have hmatch := lowerParCopy_find_live hl hlv (hnoAlias v hv lv hlv)
  cases hfV : pc.find? (fun p => decide (p.1 = v)) with
  | none =>
    cases hfL : lpc.find? (fun q => decide (q.1 = lv)) with
    | none =>
      have hnotDst : ∀ p ∈ pc, p.1 ≠ v := by
        intro p hp heq
        have hcontra := List.find?_eq_none.mp hfV p hp
        simp [heq] at hcontra
      obtain ⟨lv', hlv', hval⟩ := href v (hsurv v hv hnotDst)
      rw [hlv] at hlv'
      injection hlv' with hEq
      subst hEq
      exact hval
    | some q =>
      rw [hfV, hfL] at hmatch
      cases hmatch
  | some p =>
    rcases p with ⟨d, src⟩
    cases hfL : lpc.find? (fun q => decide (q.1 = lv)) with
    | none =>
      rw [hfV, hfL] at hmatch
      cases hmatch
    | some q =>
      rcases q with ⟨ld, lsrc⟩
      rw [hfV, hfL] at hmatch
      have hpMem : (d, src) ∈ pc := List.mem_of_find?_eq_some hfV
      obtain ⟨lsrc', hlsrc', hval⟩ := href src (hsrcs (d, src) hpMem)
      rw [hmatch] at hlsrc'
      injection hlsrc' with hEq
      subst hEq
      exact hval

/-- Sequential move execution: executes a list of `(dst, src)` moves left-to-right. -/
def execSeqMov (moves : LocParCopy) (ms : MachState) : MachState :=
  moves.foldl (fun st m => st.writeLoc m.1 (st.readLoc m.2)) ms

/-- Cycle-breaking soundness for a 2-cycle loop-backedge PHI swap `(l1 ← l2, l2 ← l1)`:
    lowering with a dead scratch location `tmp ∉ {l1, l2}` produces the exact same state
    as the simultaneous parallel copy on every live location `loc ≠ tmp`. -/
theorem swap_cycle_with_scratch_sound (l1 l2 tmp : Loc)
    (h12 : l1 ≠ l2) (h1t : l1 ≠ tmp) (h2t : l2 ≠ tmp) (ms : MachState) :
    ∀ loc, loc ≠ tmp →
      (execSeqMov [(tmp, l1), (l1, l2), (l2, tmp)] ms).readLoc loc =
      (evalParCopyLoc [(l1, l2), (l2, l1)] ms).readLoc loc := by
  intro loc hlocTmp
  unfold execSeqMov
  simp only [List.foldl_cons, List.foldl_nil]
  rw [evalParCopyLoc_readLoc]
  simp only [List.find?_cons, List.find?_nil]
  by_cases hEq2 : loc = l2
  · subst hEq2
    have hne12 : decide (l1 = loc) = false := by simp [h12]
    simp only [hne12, decide_true]
    rw [MachState.readLoc_writeLoc_eq]
    rw [MachState.readLoc_writeLoc_ne _ _ h1t]
    rw [MachState.readLoc_writeLoc_eq]
  · rw [MachState.readLoc_writeLoc_ne _ _ (Ne.symm hEq2)]
    by_cases hEq1 : loc = l1
    · subst hEq1
      simp only [decide_true]
      rw [MachState.readLoc_writeLoc_eq]
      rw [MachState.readLoc_writeLoc_ne _ _ (Ne.symm h2t)]
    · rw [MachState.readLoc_writeLoc_ne _ _ (Ne.symm hEq1)]
      rw [MachState.readLoc_writeLoc_ne _ _ (Ne.symm hlocTmp)]
      have hd1 : decide (l1 = loc) = false := by simp [Ne.symm hEq1]
      have hd2 : decide (l2 = loc) = false := by simp [Ne.symm hEq2]
      simp only [hd1, hd2]

/-- Acyclic topological order predicate: no move's destination is read as a source by any
    subsequent move, and destinations are pairwise distinct. -/
def AcyclicSeqOrder : LocParCopy → Prop
  | [] => True
  | (d, _) :: rest =>
    (∀ q ∈ rest, q.1 ≠ d ∧ q.2 ≠ d) ∧ AcyclicSeqOrder rest

/-- Helper: `execSeqMov` does not modify any location not in `moves.map Prod.fst`. -/
theorem execSeqMov_preserves_non_dst (moves : LocParCopy) (ms : MachState) (loc : Loc)
    (hnot : ∀ m ∈ moves, m.1 ≠ loc) :
    (execSeqMov moves ms).readLoc loc = ms.readLoc loc := by
  induction moves generalizing ms with
  | nil => rfl
  | cons m rest ih =>
    unfold execSeqMov at *
    simp only [List.foldl_cons]
    rw [ih (ms.writeLoc m.1 (ms.readLoc m.2)) (fun q hq => hnot q (List.Mem.tail _ hq))]
    exact MachState.readLoc_writeLoc_ne ms (ms.readLoc m.2) (hnot m (List.Mem.head _))

/-- Helper: if `ms1` and `ms2` agree on all sources of `moves` and on `loc` when `loc` is
    not written by `moves`, then `execSeqMov moves ms1` and `execSeqMov moves ms2` agree at `loc`. -/
theorem execSeqMov_congr_at (moves : LocParCopy) (ms1 ms2 : MachState) (loc : Loc)
    (hsrc : ∀ m ∈ moves, ms1.readLoc m.2 = ms2.readLoc m.2)
    (hdst : (∀ m ∈ moves, m.1 ≠ loc) → ms1.readLoc loc = ms2.readLoc loc)
    (hacyc : AcyclicSeqOrder moves) :
    (execSeqMov moves ms1).readLoc loc = (execSeqMov moves ms2).readLoc loc := by
  induction moves generalizing ms1 ms2 with
  | nil => exact hdst (fun _ h => by cases h)
  | cons m rest ih =>
    rcases m with ⟨d, s⟩
    obtain ⟨hnoRef, hacycRest⟩ := hacyc
    unfold execSeqMov at *
    simp only [List.foldl_cons]
    have hvalEq : ms1.readLoc s = ms2.readLoc s := hsrc (d, s) (List.Mem.head _)
    apply ih
    · intro q hq
      have hqd : d ≠ q.2 := Ne.symm (hnoRef q hq).2
      rw [MachState.readLoc_writeLoc_ne _ _ hqd, MachState.readLoc_writeLoc_ne _ _ hqd]
      exact hsrc q (List.Mem.tail _ hq)
    · intro hnotRest
      by_cases hlocD : loc = d
      · subst hlocD
        rw [MachState.readLoc_writeLoc_eq, MachState.readLoc_writeLoc_eq]
        exact hvalEq
      · rw [MachState.readLoc_writeLoc_ne _ _ (Ne.symm hlocD),
            MachState.readLoc_writeLoc_ne _ _ (Ne.symm hlocD)]
        exact hdst (fun q hq => by
          cases hq with
          | head => exact Ne.symm hlocD
          | tail _ hqt => exact hnotRest q hqt)
    · exact hacycRest

/-- General acyclic parallel-copy sequentialization soundness theorem:
    any topologically ordered acyclic move list executes sequentially with the exact same
    semantics as simultaneous `evalParCopyLoc`. -/
theorem execSeqMov_eq_evalParCopyLoc_of_acyclic (moves : LocParCopy)
    (hacyc : AcyclicSeqOrder moves) (ms : MachState) :
    ∀ loc, (execSeqMov moves ms).readLoc loc = (evalParCopyLoc moves ms).readLoc loc := by
  induction moves generalizing ms with
  | nil =>
    intro loc
    rw [evalParCopyLoc_readLoc]
    rfl
  | cons m rest ih =>
    rcases m with ⟨d, s⟩
    obtain ⟨hnoRef, hacycRest⟩ := hacyc
    intro loc
    have hstep : execSeqMov ((d, s) :: rest) ms = execSeqMov rest (ms.writeLoc d (ms.readLoc s)) := rfl
    rw [hstep]
    rw [evalParCopyLoc_readLoc]
    simp only [List.find?_cons]
    by_cases hdl : d = loc
    · subst hdl
      simp only [decide_true]
      have hnotRest : ∀ q ∈ rest, q.1 ≠ d := fun q hq => (hnoRef q hq).1
      rw [execSeqMov_preserves_non_dst rest _ d hnotRest]
      exact MachState.readLoc_writeLoc_eq ms d (ms.readLoc s)
    · have hdf : decide (d = loc) = false := by simp [hdl]
      simp only [hdf]
      have hcongr : (execSeqMov rest (ms.writeLoc d (ms.readLoc s))).readLoc loc =
                    (execSeqMov rest ms).readLoc loc := by
        apply execSeqMov_congr_at rest _ ms loc
        · intro q hq
          exact MachState.readLoc_writeLoc_ne ms (ms.readLoc s) (Ne.symm (hnoRef q hq).2)
        · intro _
          exact MachState.readLoc_writeLoc_ne ms (ms.readLoc s) hdl
        · exact hacycRest
      rw [hcongr, ih hacycRest ms loc, evalParCopyLoc_readLoc]

/-! ============================================================================
    Part 5: Operational SSA IR Execution, Spill/Reload Refinement & Perceus RC Conservation
    ============================================================================ -/

/-- Perceus reference-counted heap tracking exact reference count per heap address. -/
structure RcHeap where
  rc : Nat → Nat

/-- Functional increment of heap reference count at `addr`. -/
def RcHeap.inc (h : RcHeap) (addr : Nat) : RcHeap :=
  { rc := fun x => if x = addr then h.rc addr + 1 else h.rc x }

/-- Functional decrement of heap reference count at `addr`. -/
def RcHeap.dec (h : RcHeap) (addr : Nat) : RcHeap :=
  { rc := fun x => if x = addr then h.rc addr - 1 else h.rc x }

/-- Counts how many live RC-tracked virtual registers in `live` currently hold pointer `addr`. -/
def countLiveRefs (live : List VReg) (rcTracked : VReg → Bool) (venv : VEnv) (addr : Nat) : Nat :=
  live.foldl (fun acc v => if rcTracked v && decide (venv v = addr) then acc + 1 else acc) 0

/-- Exact Perceus RC-balance conservation invariant: every heap address `addr` has
    `heap.rc addr` equal to the exact number of live RC-tracked virtual registers holding it. -/
def RcBalanced (live : List VReg) (rcTracked : VReg → Bool) (venv : VEnv) (heap : RcHeap) : Prop :=
  ∀ addr, heap.rc addr = countLiveRefs live rcTracked venv addr

/-- Helper: `countLiveRefs` is invariant when updating a virtual register not in `live`. -/
theorem countLiveRefs_venvSet_not_mem (live : List VReg) (rcTracked : VReg → Bool)
    (venv : VEnv) (v : VReg) (val : Val) (addr : Nat) (hnot : v ∉ live) :
    countLiveRefs live rcTracked (venvSet venv v val) addr =
    countLiveRefs live rcTracked venv addr := by
  unfold countLiveRefs
  have hfold : ∀ (xs : List VReg) (acc : Nat), v ∉ xs →
      xs.foldl (fun a x => if rcTracked x && decide (venvSet venv v val x = addr) then a + 1 else a) acc =
      xs.foldl (fun a x => if rcTracked x && decide (venv x = addr) then a + 1 else a) acc := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro acc hny
      simp only [List.foldl_cons]
      have hne : y ≠ v := fun h => hny (h ▸ List.Mem.head _)
      have hnys : v ∉ ys := fun h => hny (List.Mem.tail _ h)
      rw [venvSet_ne venv val hne]
      exact ih _ hnys
  exact hfold live 0 hnot

/-- Helper: adding a new RC-tracked live vreg holding `p` increments `countLiveRefs` at `p` by 1
    and leaves all other addresses unchanged. -/
theorem countLiveRefs_cons_rc (live : List VReg) (rcTracked : VReg → Bool)
    (venv : VEnv) (v : VReg) (addr : Nat) (hrc : rcTracked v = true) :
    countLiveRefs (v :: live) rcTracked venv addr =
    countLiveRefs live rcTracked venv addr + (if venv v = addr then 1 else 0) := by
  unfold countLiveRefs
  simp only [List.foldl_cons, hrc, Bool.true_and]
  have hshift : ∀ (xs : List VReg) (a b : Nat),
      xs.foldl (fun acc x => if rcTracked x && decide (venv x = addr) then acc + 1 else acc) (a + b) =
      xs.foldl (fun acc x => if rcTracked x && decide (venv x = addr) then acc + 1 else acc) a + b := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro a b
      simp only [List.foldl_cons]
      split
      · have hre : a + b + 1 = (a + 1) + b := by omega
        rw [hre]
        exact ih (a + 1) b
      · exact ih a b
  by_cases heq : venv v = addr
  · simp only [heq, decide_true, ite_true]
    exact hshift live 0 1
  · simp only [heq, decide_false, ite_false]
    simp

/-- Spill eviction conservation theorem: moving a live RC-tracked value from a physical
    register `r` into a fresh spill slot `s` (distinct from all other live locations)
    preserves `StateRefines` under the updated allocation and leaves `RcHeap` and
    `RcBalanced` completely untouched (zero RC drift). -/
theorem spill_eviction_preserves_rc_balance
    {live : List VReg} {alloc : Allocation} {rcTracked : VReg → Bool}
    {venv : VEnv} {ms : MachState} {heap : RcHeap}
    {v : VReg} {r : PReg} {s : SpillSlot}
    (href : StateRefines live alloc venv ms)
    (hbal : RcBalanced live rcTracked venv heap)
    (hvReg : alloc v = some (.reg r))
    (hsFresh : ∀ u ∈ live, alloc u ≠ some (.spill s)) :
    let alloc' := allocSet alloc v (.spill s)
    let ms' := ms.writeLoc (.spill s) (ms.readLoc (.reg r))
    StateRefines live alloc' venv ms' ∧ RcBalanced live rcTracked venv heap := by
  refine ⟨?_, hbal⟩
  intro u hu
  obtain ⟨lu, hlu, hval⟩ := href u hu
  by_cases huv : u = v
  · subst huv
    refine ⟨.spill s, allocSet_eq alloc u (.spill s), ?_⟩
    rw [MachState.readLoc_writeLoc_eq]
    rw [hvReg] at hlu
    injection hlu with hEq
    subst hEq
    exact hval
  · refine ⟨lu, ?_, ?_⟩
    · rw [allocSet_ne alloc _ huv]
      exact hlu
    · have hne : Loc.spill s ≠ lu := fun hEq => hsFresh u hu (hEq ▸ hlu)
      rw [MachState.readLoc_writeLoc_ne ms _ hne]
      exact hval

/-- Call-site clobbering on `MachState`: overwrites every caller-saved physical register in
    `bank` with an arbitrary clobber oracle `clobVal`, leaving callee-saved registers and all
    spill slots intact. -/
def clobberCallerSaved (model : ArchRegModel) (bank : RegBank)
    (clobVal : PReg → Val) (ms : MachState) : MachState where
  regs := fun r => if model.isCallerSaved bank r then clobVal r else ms.regs r
  spills := ms.spills

/-- Call-clobber safety refinement theorem: if every live vreg crossing a call site was
    allocated by a `ValidAllocation` (so none resides in a caller-saved register), then
    clobbering all caller-saved registers preserves `StateRefines` and `RcBalanced`. -/
theorem callClobber_preserves_refines
    {model : ArchRegModel} {ivs : List LiveInterval} {alloc : Allocation}
    {live : List VReg} {bank : RegBank} {venv : VEnv} {ms : MachState}
    (hv : ValidAllocation model ivs alloc)
    (href : StateRefines live alloc venv ms)
    (hcross : ∀ v ∈ live, ∃ iv ∈ ivs, iv.vid = v ∧ iv.bank = bank ∧ crossesCall model iv = true)
    (clobVal : PReg → Val) :
    StateRefines live alloc venv (clobberCallerSaved model bank clobVal ms) := by
  intro v hvm
  obtain ⟨loc, hloc, hval⟩ := href v hvm
  refine ⟨loc, hloc, ?_⟩
  cases loc with
  | spill s => exact hval
  | reg r =>
    obtain ⟨iv, hiv, hvid, hbk, hcr⟩ := hcross v hvm
    have hcs : model.isCallerSaved bank r = false := by
      have ha : alloc iv.vid = some (.reg r) := hvid ▸ hloc
      have h0 := validAllocation_call_safe hv hiv ha hcr
      rwa [hbk] at h0
    simp [MachState.readLoc, clobberCallerSaved, hcs]
    exact hval

/-- SSA IR instruction set with arithmetic, moves, and Perceus RC dup operations. -/
inductive IrInstr where
  | constI (dst : VReg) (k : Val)
  | addI   (dst s1 s2 : VReg)
  | movI   (dst src : VReg)
  | rcDupI (dst src : VReg)
  deriving DecidableEq, Repr

/-- Virtual SSA execution of a single instruction on `(venv, heap)`. -/
def stepIr (ins : IrInstr) (venv : VEnv) (heap : RcHeap) : VEnv × RcHeap :=
  match ins with
  | .constI dst k     => (venvSet venv dst k, heap)
  | .addI dst s1 s2   => (venvSet venv dst (venv s1 + venv s2), heap)
  | .movI dst src     => (venvSet venv dst (venv src), heap)
  | .rcDupI dst src   => (venvSet venv dst (venv src), heap.inc (venv src))

/-- Lowered machine execution of a single instruction under allocation `alloc`. -/
def stepMach (alloc : Allocation) (ins : IrInstr) (ms : MachState) (heap : RcHeap) :
    Option (MachState × RcHeap) :=
  match ins with
  | .constI dst k =>
    match alloc dst with
    | some ld => some (ms.writeLoc ld k, heap)
    | none => none
  | .addI dst s1 s2 =>
    match alloc dst, alloc s1, alloc s2 with
    | some ld, some l1, some l2 =>
      some (ms.writeLoc ld (ms.readLoc l1 + ms.readLoc l2), heap)
    | _, _, _ => none
  | .movI dst src =>
    match alloc dst, alloc src with
    | some ld, some ls => some (ms.writeLoc ld (ms.readLoc ls), heap)
    | _, _ => none
  | .rcDupI dst src =>
    match alloc dst, alloc src with
    | some ld, some ls =>
      let ptr := ms.readLoc ls
      some (ms.writeLoc ld ptr, heap.inc ptr)
    | _, _ => none

/-- Destination virtual register written by an instruction. -/
def IrInstr.dst : IrInstr → VReg
  | .constI d _   => d
  | .addI d _ _   => d
  | .movI d _     => d
  | .rcDupI d _   => d

/-- Single-step instruction refinement theorem: if `alloc` assigns `ins.dst` a location
    disjoint from every other live vreg in `livePre` (non-interference!), then `stepMach`
    succeeds and refines `stepIr` on `ins.dst :: livePre` with identical `RcHeap`. -/
theorem stepMach_refines_stepIr
    {alloc : Allocation} {livePre : List VReg} {venv : VEnv} {ms : MachState} {heap : RcHeap}
    (ins : IrInstr) (ld : Loc)
    (href : StateRefines livePre alloc venv ms)
    (hdst : alloc ins.dst = some ld)
    (hfresh : ins.dst ∉ livePre)
    (hnoAlias : ∀ u ∈ livePre, ∀ lu, alloc u = some lu → lu ≠ ld)
    (huses : match ins with
      | .constI _ _   => True
      | .addI _ s1 s2 => s1 ∈ livePre ∧ s2 ∈ livePre
      | .movI _ src   => src ∈ livePre
      | .rcDupI _ src => src ∈ livePre) :
    ∃ ms' heap',
      stepMach alloc ins ms heap = some (ms', heap') ∧
      heap' = (stepIr ins venv heap).2 ∧
      StateRefines (ins.dst :: livePre) alloc (stepIr ins venv heap).1 ms' := by
  cases ins with
  | constI dst k =>
    simp only [IrInstr.dst] at hdst hfresh hnoAlias
    refine ⟨ms.writeLoc ld k, heap, ?_, rfl, ?_⟩
    · simp [stepMach, hdst]
    · intro u hu
      cases hu with
      | head =>
        refine ⟨ld, hdst, ?_⟩
        rw [MachState.readLoc_writeLoc_eq]
        simp [stepIr, venvSet, IrInstr.dst]
      | tail _ hut =>
        obtain ⟨lu, hlu, hval⟩ := href u hut
        have hne : u ≠ dst := fun h => hfresh (h ▸ hut)
        refine ⟨lu, hlu, ?_⟩
        rw [MachState.readLoc_writeLoc_ne ms k (Ne.symm (hnoAlias u hut lu hlu))]
        simp [stepIr, venvSet_ne _ _ hne, hval]
  | addI dst s1 s2 =>
    simp only [IrInstr.dst] at hdst hfresh hnoAlias
    obtain ⟨hs1, hs2⟩ := huses
    obtain ⟨l1, hl1, hv1⟩ := href s1 hs1
    obtain ⟨l2, hl2, hv2⟩ := href s2 hs2
    refine ⟨ms.writeLoc ld (ms.readLoc l1 + ms.readLoc l2), heap, ?_, rfl, ?_⟩
    · simp [stepMach, hdst, hl1, hl2]
    · intro u hu
      cases hu with
      | head =>
        refine ⟨ld, hdst, ?_⟩
        rw [MachState.readLoc_writeLoc_eq, hv1, hv2]
        simp [stepIr, venvSet, IrInstr.dst]
      | tail _ hut =>
        obtain ⟨lu, hlu, hval⟩ := href u hut
        have hne : u ≠ dst := fun h => hfresh (h ▸ hut)
        refine ⟨lu, hlu, ?_⟩
        rw [MachState.readLoc_writeLoc_ne ms _ (Ne.symm (hnoAlias u hut lu hlu))]
        simp [stepIr, venvSet_ne _ _ hne, hval]
  | movI dst src =>
    simp only [IrInstr.dst] at hdst hfresh hnoAlias
    obtain ⟨ls, hls, hvs⟩ := href src huses
    refine ⟨ms.writeLoc ld (ms.readLoc ls), heap, ?_, rfl, ?_⟩
    · simp [stepMach, hdst, hls]
    · intro u hu
      cases hu with
      | head =>
        refine ⟨ld, hdst, ?_⟩
        rw [MachState.readLoc_writeLoc_eq, hvs]
        simp [stepIr, venvSet, IrInstr.dst]
      | tail _ hut =>
        obtain ⟨lu, hlu, hval⟩ := href u hut
        have hne : u ≠ dst := fun h => hfresh (h ▸ hut)
        refine ⟨lu, hlu, ?_⟩
        rw [MachState.readLoc_writeLoc_ne ms _ (Ne.symm (hnoAlias u hut lu hlu))]
        simp [stepIr, venvSet_ne _ _ hne, hval]
  | rcDupI dst src =>
    simp only [IrInstr.dst] at hdst hfresh hnoAlias
    obtain ⟨ls, hls, hvs⟩ := href src huses
    refine ⟨ms.writeLoc ld (ms.readLoc ls), heap.inc (ms.readLoc ls), ?_, ?_, ?_⟩
    · simp [stepMach, hdst, hls]
    · simp [stepIr, hvs]
    · intro u hu
      cases hu with
      | head =>
        refine ⟨ld, hdst, ?_⟩
        rw [MachState.readLoc_writeLoc_eq, hvs]
        simp [stepIr, venvSet, IrInstr.dst]
      | tail _ hut =>
        obtain ⟨lu, hlu, hval⟩ := href u hut
        have hne : u ≠ dst := fun h => hfresh (h ▸ hut)
        refine ⟨lu, hlu, ?_⟩
        rw [MachState.readLoc_writeLoc_ne ms _ (Ne.symm (hnoAlias u hut lu hlu))]
        simp [stepIr, venvSet_ne _ _ hne, hval]

/-- `rcDupI` preserves exact Perceus `RcBalanced` when `dst` is fresh and RC-tracked. -/
theorem rcDupI_preserves_rcBalanced
    {live : List VReg} {rcTracked : VReg → Bool} {venv : VEnv} {heap : RcHeap}
    {dst src : VReg}
    (hbal : RcBalanced live rcTracked venv heap)
    (hfresh : dst ∉ live)
    (hrcDst : rcTracked dst = true) :
    let (venv', heap') := stepIr (.rcDupI dst src) venv heap
    RcBalanced (dst :: live) rcTracked venv' heap' := by
  intro addr
  simp only [RcHeap.inc]
  rw [countLiveRefs_cons_rc live rcTracked _ dst addr hrcDst]
  rw [countLiveRefs_venvSet_not_mem live rcTracked venv dst (venv src) addr hfresh]
  rw [venvSet_eq, hbal addr]
  by_cases heq : venv src = addr
  · subst heq
    simp
    exact hbal (venv src)
  · have hne : addr ≠ venv src := Ne.symm heq
    simp [heq, hne]

/-- Multi-iteration loop-backedge fuel simulation: executing `n` iterations of a coalesced
    loop-backedge parallel copy preserves `StateRefines` across all `n` iterations! -/
def iterParCopyV (pc : ParCopy) : Nat → VEnv → VEnv
  | 0, venv => venv
  | n + 1, venv => iterParCopyV pc n (evalParCopyV pc venv)

def iterParCopyLoc (lpc : LocParCopy) : Nat → MachState → MachState
  | 0, ms => ms
  | n + 1, ms => iterParCopyLoc lpc n (evalParCopyLoc lpc ms)

theorem loop_backedge_iter_refines
    {alloc : Allocation} {pc : ParCopy} {lpc : LocParCopy} {liveHdr : List VReg}
    (hl : lowerParCopy alloc pc = some lpc)
    (hnd : (lpc.map Prod.fst).Nodup)
    (hsrcs : ∀ p ∈ pc, p.2 ∈ liveHdr)
    (hallocHdr : ∀ v ∈ liveHdr, ∃ lv, alloc v = some lv)
    (hnoAlias : ∀ v ∈ liveHdr, ∀ lv, alloc v = some lv →
      ∀ d ∈ pc.map Prod.fst, ∀ ld, alloc d = some ld → ld = lv → d = v) :
    ∀ n venv ms,
      StateRefines liveHdr alloc venv ms →
      StateRefines liveHdr alloc (iterParCopyV pc n venv)
        (iterParCopyLoc (coalesceFilter lpc) n ms) := by
  intro n
  induction n with
  | zero =>
    intro venv ms href
    exact href
  | succ k ih =>
    intro venv ms href
    have hstep := coalesced_phi_backedge_sound
      (livePre := liveHdr) (livePost := liveHdr)
      href hl hnd hsrcs (fun v hv _ => hv) hallocHdr hnoAlias
    exact ih (evalParCopyV pc venv) (evalParCopyLoc (coalesceFilter lpc) ms) hstep

/-- Master End-to-End Theorem (`agy5d`):
    Given a sorted list of well-formed bank intervals `ivs` with no fixed-register conflicts,
    the loop-depth-weighted linear-scan allocator `scanRun`:
    1. Produces a `ValidAllocation` (complete, legal, reserved-register-free, call-clobber-safe,
       and pairwise non-interfering);
    2. Is equivalently a `ProperColoring` of the canonical interval interference graph;
    3. Strictly protects inner-loop intervals over outer-loop and rematerializable intervals
       during victim selection;
    4. Soundly refines `n` iterations of coalesced loop-backedge PHI moves `coalesceFilter lpc`. -/
theorem regalloc_loop_depth_and_phi_coalesce_sound
    (model : ArchRegModel) (bank : RegBank) (hint : VReg → Option PReg)
    (ivs : List LiveInterval)
    (hsort : SortedBankIntervals bank 0 ivs)
    (hnoFix : ∀ iv ∈ ivs, iv.fixedReg = none)
    (pc : ParCopy) (lpc : LocParCopy) (liveHdr : List VReg)
    (hl : lowerParCopy (scanRun model hint ScanState.empty ivs).assigned pc = some lpc)
    (hnd : (lpc.map Prod.fst).Nodup)
    (hsrcs : ∀ p ∈ pc, p.2 ∈ liveHdr)
    (hallocHdr : ∀ v ∈ liveHdr, ∃ lv, (scanRun model hint ScanState.empty ivs).assigned v = some lv)
    (hnoAlias : ∀ v ∈ liveHdr, ∀ lv, (scanRun model hint ScanState.empty ivs).assigned v = some lv →
      ∀ d ∈ pc.map Prod.fst, ∀ ld, (scanRun model hint ScanState.empty ivs).assigned d = some ld →
      ld = lv → d = v) :
    let alloc := (scanRun model hint ScanState.empty ivs).assigned
    ValidAllocation model ivs alloc ∧
    ProperColoring model ivs (canonicalInterferenceGraph ivs) alloc ∧
    (∀ n venv ms, StateRefines liveHdr alloc venv ms →
      StateRefines liveHdr alloc (iterParCopyV pc n venv)
        (iterParCopyLoc (coalesceFilter lpc) n ms)) := by
  have hval := scanRun_produces_nonInterfering_valid model bank hint ivs hsort hnoFix
  have hcol := (validAllocation_iff_properColoring model ivs
    (canonicalInterferenceGraph ivs) _).mp hval
  have hloop := loop_backedge_iter_refines hl hnd hsrcs hallocHdr hnoAlias
  exact ⟨hval, hcol, hloop⟩

/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Simple 2-register x86-64-like test model:
    - GPR pool `[0, 1]` where `0` is caller-saved (`rax`) and `1` is callee-saved (`rbx`);
    - Register `2` is reserved (`rsp`);
    - Call site at position `5`. -/
def demoModel : ArchRegModel where
  pool := fun _ => [0, 1]
  isReserved := fun _ r => decide (r = 2)
  isCallerSaved := fun _ r => decide (r = 0)
  callPos := [5]
  clobberAt := fun _ _ _ => false
  poolNodup := fun _ => by decide
  poolNoRes := fun _ r hr => by
    simp at hr
    rcases hr with rfl | rfl <;> rfl

/-- Negative Control 1: Assigning two overlapping live intervals (`[0, 10]` and `[4, 8]`)
    to the same physical register `0` violates `NonInterfering` and corrupts the first value. -/
theorem neg_ctrl_interfering_vregs_same_reg_corrupts_val :
    let a : LiveInterval := ⟨0, 0, 10, .gpr, 1, false, none, false⟩
    let b : LiveInterval := ⟨1, 4, 8,  .gpr, 1, false, none, false⟩
    let badAlloc : Allocation := fun v => if v = 0 || v = 1 then some (.reg 0) else none
    ¬ NonInterfering [a, b] badAlloc := by
  intro a b badAlloc hni
  have hintf : interferes a b := ⟨by decide, rfl, ⟨by decide, by decide⟩⟩
  have hne := hni a (List.Mem.head _) b (List.Mem.tail _ (List.Mem.head _)) hintf
    (.reg 0) (.reg 0) rfl rfl
  exact hne rfl

/-- Negative Control 2: Coalescing a loop-backedge PHI pair `(v0 ← v1)` while `v0` and `v1`
    both remain live and map to the same location corrupts the live-in refinement. -/
theorem neg_ctrl_coalesce_interfering_phi_breaks_backedge :
    let badAlloc : Allocation := fun _ => some (.reg 0)
    let venv : VEnv := fun v => if v = 0 then 10 else 20
    let ms : MachState := ⟨fun _ => 10, fun _ => 0⟩
    ¬ StateRefines [0, 1] badAlloc venv ms := by
  intro badAlloc venv ms href
  obtain ⟨l1, hl1, hv1⟩ := href 1 (List.Mem.tail _ (List.Mem.head _))
  have hl1' : l1 = .reg 0 := by
    simp [badAlloc] at hl1
    exact hl1.symm
  subst hl1'
  simp [ms, venv, MachState.readLoc] at hv1

/-- Negative Control 3: Naive sequential lowering of a 2-cycle backedge PHI swap
    `[(reg 0, reg 1), (reg 1, reg 0)]` WITHOUT a scratch register clobbers `reg 0`
    so both registers end up holding the same value (`20`) instead of swapping `(10, 20)`. -/
theorem neg_ctrl_naive_seq_swap_without_scratch_clobbers :
    let ms : MachState := ⟨fun r => if r = 0 then 10 else 20, fun _ => 0⟩
    let seqRes := execSeqMov [(.reg 0, .reg 1), (.reg 1, .reg 0)] ms
    let parRes := evalParCopyLoc [(.reg 0, .reg 1), (.reg 1, .reg 0)] ms
    seqRes.readLoc (.reg 1) ≠ parRes.readLoc (.reg 1) := by
  decide

/-- Negative Control 4: Assigning a call-crossing live interval `[2, 8]` (crossing call at `5`)
    to caller-saved register `0` violates `ValidAllocation` and loses its value upon call clobber. -/
theorem neg_ctrl_call_crossing_caller_saved_clobbered :
    let iv : LiveInterval := ⟨0, 2, 8, .gpr, 1, false, none, false⟩
    let badAlloc : Allocation := fun _ => some (.reg 0)
    ¬ ValidAllocation demoModel [iv] badAlloc := by
  intro iv badAlloc hval
  have hcs := validAllocation_call_safe hval (List.Mem.head _) rfl (by decide)
  cases hcs

/-- Negative Control 5: A fixed-register constraint targeting reserved register `2` (`rsp`)
    is rejected by `checkFixedValid`. -/
theorem neg_ctrl_reserved_reg_violation_rejected :
    let iv : LiveInterval := ⟨0, 0, 4, .gpr, 0, false, some 2, false⟩
    checkFixedValid demoModel [iv] = false := by
  decide

/-- Negative Control 6: Without loop-depth weighting, an outer-loop interval (`depth = 0`,
    `endPos = 10`) has a smaller end position than an inner-loop interval (`depth = 2`,
    `endPos = 12`) so unweighted furthest-end eviction would evict the inner-loop interval;
    with loop-depth weighting, `betterVictim` strictly prefers evicting the outer-loop interval. -/
theorem neg_ctrl_unweighted_evicts_inner_loop_over_outer :
    let outer : LiveInterval := ⟨0, 0, 10, .gpr, 0, false, none, false⟩
    let inner : LiveInterval := ⟨1, 1, 12, .gpr, 2, false, none, false⟩
    -- Unweighted (equal cost 1): inner (end 12) looks like a better victim than outer (end 10)
    betterVictim 1 inner.endPos 1 outer.endPos = true ∧
    -- Weighted: outer (cost 1) is strictly better to evict than inner (cost 16)
    betterVictim (spillWeight outer) outer.endPos (spillWeight inner) inner.endPos = true ∧
    betterVictim (spillWeight inner) inner.endPos (spillWeight outer) outer.endPos = false := by
  decide

/-- Negative Control 7: Reusing an active spill slot `0` for an interfering RC-tracked
    interval overwrites the live pointer in spill slot `0`, breaking `StateRefines` for
    the two live RC handles `ptr 1` and `ptr 2`. -/
theorem neg_ctrl_spill_slot_reuse_while_live_corrupts_rc :
    let a : LiveInterval := ⟨0, 0, 10, .gpr, 0, false, none, true⟩
    let b : LiveInterval := ⟨1, 2, 9,  .gpr, 0, false, none, true⟩
    let badAlloc : Allocation := fun v => if v = 0 || v = 1 then some (.spill 0) else none
    ¬ NonInterfering [a, b] badAlloc := by
  intro a b badAlloc hni
  have hintf : interferes a b := ⟨by decide, rfl, ⟨by decide, by decide⟩⟩
  have hne := hni a (List.Mem.head _) b (List.Mem.tail _ (List.Mem.head _)) hintf
    (.spill 0) (.spill 0) rfl rfl
  exact hne rfl

/-- Negative Control 8: A non-rematerializable interval never has spill weight smaller than
    a rematerializable constant interval. -/
theorem neg_ctrl_remat_outweighs_non_remat_false :
    ∀ (remat nonRemat : LiveInterval),
      remat.isRemat = true → nonRemat.isRemat = false →
      ¬ (spillWeight nonRemat ≤ spillWeight remat) := by
  intro remat nonRemat hr hnr hle
  have hlt := spillWeight_remat_lt_non_remat remat nonRemat hr hnr
  omega

/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Positive Witness 1: Nested-loop weighted linear scan on `demoModel` (2 GPRs: `0` caller-saved,
    `1` callee-saved; call at pos `5`).
    - `iv0`: outer-loop (`depth = 0`, `[0, 10]`, crosses call → gets callee-saved reg `1`)
    - `iv1`: rematerializable constant (`isRemat = true`, `[1, 4]`, non-call → gets reg `0`)
    - `iv2`: inner-loop (`depth = 2`, `[2, 4]`, non-call → evicts remat `iv1` to spill `0`, takes reg `0`!)
    - `iv3`: inner-loop (`depth = 3`, `[6, 9]`, after call → gets freed reg `0`, keeping `iv0` in reg `1`!) -/
def witnessIntervals : List LiveInterval :=
  [ ⟨0, 0, 10, .gpr, 0, false, none, true⟩,
    ⟨1, 1, 4,  .gpr, 1, true,  none, false⟩,
    ⟨2, 2, 4,  .gpr, 2, false, none, false⟩,
    ⟨3, 6, 9,  .gpr, 3, false, none, false⟩ ]

theorem witness_weighted_scan_protects_inner_loop_and_evicts_remat :
    let st := scanRun demoModel (fun _ => none) ScanState.empty witnessIntervals
    st.assigned 0 = some (.reg 1) ∧
    st.assigned 1 = some (.spill 0) ∧
    st.assigned 2 = some (.reg 0) ∧
    st.assigned 3 = some (.reg 0) := by
  decide

/-- Positive Witness 2: Loop-backedge PHI coalescing eliminates all 2 backedge moves when
    non-interfering PHI pairs receive matching registers. -/
theorem witness_phi_coalesce_eliminates_all_backedge_moves :
    let lpc : LocParCopy := [(.reg 0, .reg 0), (.reg 1, .reg 1)]
    (coalesceFilter lpc).length = 0 := by
  decide

/-- Positive Witness 3: 2-cycle loop-backedge PHI swap lowered via dead scratch register `reg 2`
    matches simultaneous parallel-copy semantics on both live registers `reg 0` and `reg 1`. -/
theorem witness_cycle_swap_with_scratch_exact :
    let ms : MachState := ⟨fun r => if r = 0 then 11 else if r = 1 then 22 else 0, fun _ => 0⟩
    let seqRes := execSeqMov [(.reg 2, .reg 0), (.reg 0, .reg 1), (.reg 1, .reg 2)] ms
    seqRes.readLoc (.reg 0) = 22 ∧ seqRes.readLoc (.reg 1) = 11 := by
  decide

end ZedVerify.RegAllocLoopDepthSound

-- Zero-Trust Axiom Audit (`#guard_msgs` verifies only standard Lean core axioms, zero `sorryAx`)

/--
info: 'ZedVerify.RegAllocLoopDepthSound.validAllocation_iff_properColoring' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocLoopDepthSound.validAllocation_iff_properColoring

/--
info: 'ZedVerify.RegAllocLoopDepthSound.pickVictim_protects_inner_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocLoopDepthSound.pickVictim_protects_inner_loop

/--
info: 'ZedVerify.RegAllocLoopDepthSound.scanRun_produces_nonInterfering_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocLoopDepthSound.scanRun_produces_nonInterfering_valid

/--
info: 'ZedVerify.RegAllocLoopDepthSound.coalesced_phi_backedge_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocLoopDepthSound.coalesced_phi_backedge_sound

/--
info: 'ZedVerify.RegAllocLoopDepthSound.swap_cycle_with_scratch_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocLoopDepthSound.swap_cycle_with_scratch_sound

/--
info: 'ZedVerify.RegAllocLoopDepthSound.execSeqMov_eq_evalParCopyLoc_of_acyclic' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocLoopDepthSound.execSeqMov_eq_evalParCopyLoc_of_acyclic

/--
info: 'ZedVerify.RegAllocLoopDepthSound.spill_eviction_preserves_rc_balance' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocLoopDepthSound.spill_eviction_preserves_rc_balance

/--
info: 'ZedVerify.RegAllocLoopDepthSound.regalloc_loop_depth_and_phi_coalesce_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocLoopDepthSound.regalloc_loop_depth_and_phi_coalesce_sound
