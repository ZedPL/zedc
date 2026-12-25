/-
  Wave 44 — G16 SPIR-V Structured Loop Merge Validation Soundness
  (`w44_lean_gpug16spirvmultiexitloopmergesound`).

  Formalizes SPIR-V structured loop merge validation (audit item G16) for
  `zed/backend/gpu_full/zir_spv_cfg_check.zed` and `kernel_verify_cfg.zed`:
  every branch inside a natural loop targeting a selection merge, loop merge,
  or loop continue block implies a valid SPIR-V structured exit CFG, and
  non-structured multi-exit loops are provably rejected.

  Pure Lean 4.36 core (`Init` only), zero external imports, `--trust=0`.
-/

namespace ZedVerify.GpuG16SpirvMultiExitLoopMergeSound

/-! ============================================================================
    PART 1: SPIR-V CONTROL-FLOW GRAPH, WALK SEMANTICS & DOMINANCE
    ============================================================================ -/

/-- Block terminator matching Low-ZIR / SPIR-V structured CFG terminators. -/
inductive Term where
  | ret
  | jmp (t0 : Nat)
  | brIf (t0 t1 : Nat)
  deriving DecidableEq, Repr

/-- Outgoing successor targets of a block terminator. -/
def Term.targets : Term → List Nat
  | .ret        => []
  | .jmp t0     => [t0]
  | .brIf t0 t1 => [t0, t1]

/-- Finite SPIR-V control-flow graph with `numBlocks` blocks (`0 .. numBlocks - 1`). -/
structure SpvCfg where
  numBlocks : Nat
  entry     : Nat := 0
  entryLt   : entry < numBlocks
  term      : Nat → Term

/-- Directed CFG edge `u → v` between valid in-bounds basic blocks. -/
def SpvCfg.Edge (G : SpvCfg) (u v : Nat) : Prop :=
  u < G.numBlocks ∧ v < G.numBlocks ∧ v ∈ (G.term u).targets

/-- Non-empty directed walk from `u` to `w` recording visited blocks in `p`. -/
inductive Walk (G : SpvCfg) : Nat → Nat → List Nat → Prop where
  | nil {u : Nat} (hu : u < G.numBlocks) : Walk G u u [u]
  | cons {u v w : Nat} {p : List Nat}
      (he : G.Edge u v) (hw : Walk G v w p) : Walk G u w (u :: p)

/-- The starting vertex of a walk is a member of its vertex list. -/
theorem Walk.start_mem {G : SpvCfg} {u w : Nat} {p : List Nat}
    (hw : Walk G u w p) : u ∈ p := by
  cases hw with
  | nil _ => exact List.mem_cons_self
  | cons _ _ => exact List.mem_cons_self

/-- The ending vertex of a walk is a member of its vertex list. -/
theorem Walk.end_mem {G : SpvCfg} {u w : Nat} {p : List Nat}
    (hw : Walk G u w p) : w ∈ p := by
  induction hw with
  | nil _ => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- First-principles semantic dominance: `d` dominates `u` iff every walk from
    `G.entry` to `u` visits `d`. -/
def SpvCfg.Dom (G : SpvCfg) (d u : Nat) : Prop :=
  ∀ p, Walk G G.entry u p → d ∈ p

/-- Semantic dominance is reflexive. -/
theorem SpvCfg.dom_refl (G : SpvCfg) (u : Nat) : G.Dom u u :=
  fun _ hw => hw.end_mem

/-! ============================================================================
    PART 2: SPIR-V STRUCTURED LOOP MERGE SPECIFICATION & VALIDATION (G16)
    ============================================================================ -/

/-- SPIR-V structured loop descriptor: header, continue block, optional
    `OpLoopMerge` block (`none` for unreachable merge), natural loop membership
    `inLoop`, and optional per-block `OpSelectionMerge` targets inside the loop. -/
structure LoopSpec where
  hdr      : Nat
  cont     : Nat
  merge    : Option Nat
  inLoop   : Nat → Bool
  selMerge : Nat → Option Nat

/-- G16 structured branch-target predicate for an edge `u → v` originating inside
    loop `L`: target `v` must be an internal loop body block, the loop continue
    block, a header back-edge, a declared selection merge block (inside the loop
    or equal to the loop merge), or the declared `OpLoopMerge` block. -/
def StructuredLoopEdge (L : LoopSpec) (u v : Nat) : Prop :=
  (L.inLoop v = true ∧ v ≠ L.hdr) ∨
  (v = L.cont ∧ L.inLoop v = true) ∨
  (v = L.hdr ∧ L.inLoop v = true) ∨
  (L.selMerge u = some v ∧ (L.inLoop v = true ∨ L.merge = some v)) ∨
  (L.merge = some v)

/-- Complete G16 SPIR-V structured loop merge validity predicate. -/
structure LoopMergeValid (G : SpvCfg) (L : LoopSpec) : Prop where
  hdr_lt        : L.hdr < G.numBlocks
  hdr_in        : L.inLoop L.hdr = true
  cont_lt       : L.cont < G.numBlocks
  cont_in       : L.inLoop L.cont = true
  inLoop_lt     : ∀ u, L.inLoop u = true → u < G.numBlocks
  hdr_dom_body  : ∀ u, L.inLoop u = true → G.Dom L.hdr u
  merge_well    : ∀ m, L.merge = some m →
                    m < G.numBlocks ∧ L.inLoop m = false ∧ m ≠ L.cont ∧ G.Dom L.hdr m
  edges_valid   : ∀ u v, L.inLoop u = true → G.Edge u v → StructuredLoopEdge L u v

/-- Target SPIR-V structured exit CFG property established by G16 validation. -/
structure ValidSpirvStructuredExit (G : SpvCfg) (L : LoopSpec) : Prop where
  exit_is_merge  : ∀ u v, L.inLoop u = true → G.Edge u v → L.inLoop v = false →
                     L.merge = some v
  unique_exit    : ∀ u1 v1 u2 v2,
                     L.inLoop u1 = true → G.Edge u1 v1 → L.inLoop v1 = false →
                     L.inLoop u2 = true → G.Edge u2 v2 → L.inLoop v2 = false →
                     v1 = v2
  walk_via_merge : ∀ u w p, L.inLoop u = true → L.inLoop w = false → Walk G u w p →
                     ∃ m, L.merge = some m ∧ m ∈ p
  hdr_dom_merge  : ∀ m, L.merge = some m → G.Dom L.hdr m
  hdr_dom_cont   : G.Dom L.hdr L.cont

/-! ============================================================================
    PART 3: PRESERVATION, SOUNDNESS & MULTI-EXIT REJECTION THEOREMS
    ============================================================================ -/

/-- Theorem 1: Any structured loop edge leaving `L.inLoop` must target `L.merge`. -/
theorem structuredLoopEdge_exit_eq_merge {L : LoopSpec} {u v : Nat}
    (hEdge : StructuredLoopEdge L u v) (hOut : L.inLoop v = false) :
    L.merge = some v := by
  rcases hEdge with ⟨hIn, _⟩ | ⟨_, hIn⟩ | ⟨_, hIn⟩ | ⟨_, hIn | hM⟩ | hM
  · rw [hOut] at hIn; cases hIn
  · rw [hOut] at hIn; cases hIn
  · rw [hOut] at hIn; cases hIn
  · rw [hOut] at hIn; cases hIn
  · exact hM
  · exact hM

/-- Theorem 2 (Single-Exit Convergence): Under `LoopMergeValid`, any two exit
    edges leaving the loop must target the exact same merge block. -/
theorem loopMergeValid_unique_exit {G : SpvCfg} {L : LoopSpec}
    (hVal : LoopMergeValid G L) {u1 v1 u2 v2 : Nat}
    (hu1 : L.inLoop u1 = true) (he1 : G.Edge u1 v1) (hv1 : L.inLoop v1 = false)
    (hu2 : L.inLoop u2 = true) (he2 : G.Edge u2 v2) (hv2 : L.inLoop v2 = false) :
    v1 = v2 := by
  have hm1 := structuredLoopEdge_exit_eq_merge (hVal.edges_valid u1 v1 hu1 he1) hv1
  have hm2 := structuredLoopEdge_exit_eq_merge (hVal.edges_valid u2 v2 hu2 he2) hv2
  rw [hm1] at hm2
  injection hm2

/-- Theorem 3 (Unreachable-Merge Closure): If `L.merge = none`, a G16-valid loop
    has no outgoing CFG edge to any block outside `L.inLoop`. -/
theorem loopMergeValid_unreachable_merge_no_exit {G : SpvCfg} {L : LoopSpec}
    (hVal : LoopMergeValid G L) (hNone : L.merge = none)
    {u v : Nat} (hu : L.inLoop u = true) (he : G.Edge u v) :
    L.inLoop v = true := by
  cases hV : L.inLoop v with
  | true => rfl
  | false =>
    have hm := structuredLoopEdge_exit_eq_merge (hVal.edges_valid u v hu he) hV
    rw [hNone] at hm
    cases hm

/-- Theorem 4 (One-Step Preservation): Taking any CFG edge from inside a G16-valid
    loop either remains inside `L` (preserving header dominance) or exits
    directly to `OpLoopMerge` (also dominated by `L.hdr`). -/
theorem loopMergeValid_step_preservation {G : SpvCfg} {L : LoopSpec}
    (hVal : LoopMergeValid G L) {u v : Nat}
    (hu : L.inLoop u = true) (he : G.Edge u v) :
    (L.inLoop v = true ∧ G.Dom L.hdr v) ∨
    (L.merge = some v ∧ L.inLoop v = false ∧ G.Dom L.hdr v) := by
  cases hV : L.inLoop v with
  | true => exact Or.inl ⟨rfl, hVal.hdr_dom_body v hV⟩
  | false =>
    have hm := structuredLoopEdge_exit_eq_merge (hVal.edges_valid u v hu he) hV
    have hWell := hVal.merge_well v hm
    exact Or.inr ⟨hm, rfl, hWell.2.2.2⟩

/-- Theorem 5 (Multi-Step Walk Preservation): Any walk starting inside a G16-valid
    loop and ending outside the loop must pass through the `OpLoopMerge` block. -/
theorem loopMergeValid_walk_exit_passes_merge {G : SpvCfg} {L : LoopSpec}
    (hVal : LoopMergeValid G L) {u w : Nat} {p : List Nat}
    (hw : Walk G u w p) (hu : L.inLoop u = true) (hOut : L.inLoop w = false) :
    ∃ m, L.merge = some m ∧ m ∈ p := by
  induction hw with
  | nil _ => rw [hu] at hOut; cases hOut
  | @cons a b c tail he htail ih =>
    cases hB : L.inLoop b with
    | true =>
      obtain ⟨m, hm, hMem⟩ := ih hB hOut
      exact ⟨m, hm, List.mem_cons_of_mem a hMem⟩
    | false =>
      have hm := structuredLoopEdge_exit_eq_merge (hVal.edges_valid a b hu he) hB
      exact ⟨b, hm, List.mem_cons_of_mem a htail.start_mem⟩

/-- Theorem 6 (Main G16 Soundness): `LoopMergeValid` implies the full SPIR-V
    structured exit CFG property `ValidSpirvStructuredExit`. -/
theorem loopMergeValid_implies_structured_exit {G : SpvCfg} {L : LoopSpec}
    (hVal : LoopMergeValid G L) : ValidSpirvStructuredExit G L where
  exit_is_merge := fun u v hu he hv =>
    structuredLoopEdge_exit_eq_merge (hVal.edges_valid u v hu he) hv
  unique_exit := fun _ _ _ _ hu1 he1 hv1 hu2 he2 hv2 =>
    loopMergeValid_unique_exit hVal hu1 he1 hv1 hu2 he2 hv2
  walk_via_merge := fun _ _ _ hu hOut hw =>
    loopMergeValid_walk_exit_passes_merge hVal hw hu hOut
  hdr_dom_merge := fun m hm => (hVal.merge_well m hm).2.2.2
  hdr_dom_cont := hVal.hdr_dom_body L.cont hVal.cont_in

/-- Theorem 7 (Non-Structured Multi-Exit Rejection): Any loop with two distinct
    exit targets `v1 ≠ v2` leaving `L.inLoop` fails BOTH `LoopMergeValid` and
    `ValidSpirvStructuredExit`, regardless of `L.merge` or `L.selMerge`. -/
theorem non_structured_multi_exit_rejected {G : SpvCfg} {L : LoopSpec}
    {u1 v1 u2 v2 : Nat}
    (hu1 : L.inLoop u1 = true) (he1 : G.Edge u1 v1) (hv1 : L.inLoop v1 = false)
    (hu2 : L.inLoop u2 = true) (he2 : G.Edge u2 v2) (hv2 : L.inLoop v2 = false)
    (hne : v1 ≠ v2) :
    ¬ LoopMergeValid G L ∧ ¬ ValidSpirvStructuredExit G L :=
  ⟨fun hVal => hne (loopMergeValid_unique_exit hVal hu1 he1 hv1 hu2 he2 hv2),
   fun hExit => hne (hExit.unique_exit u1 v1 u2 v2 hu1 he1 hv1 hu2 he2 hv2)⟩

/-! ============================================================================
    PART 4: EXECUTABLE G16 VALIDATOR vs. BUGGY VALIDATOR & SOUNDNESS
    ============================================================================ -/

/-- Executable G16 check for a single outgoing edge `u → v` from a loop block. -/
def checkStructuredEdgeG16 (L : LoopSpec) (u v : Nat) : Bool :=
  (L.inLoop v && decide (v ≠ L.hdr)) ||
  (decide (v = L.cont) && L.inLoop v) ||
  (decide (v = L.hdr) && L.inLoop v) ||
  (decide (L.selMerge u = some v) && (L.inLoop v || decide (L.merge = some v))) ||
  decide (L.merge = some v)

/-- Soundness of `checkStructuredEdgeG16` with respect to `StructuredLoopEdge`. -/
theorem checkStructuredEdgeG16_sound {L : LoopSpec} {u v : Nat}
    (h : checkStructuredEdgeG16 L u v = true) : StructuredLoopEdge L u v := by
  simp only [checkStructuredEdgeG16, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Executable G16 SPIR-V loop merge validator (with sound dominance table `dom`). -/
def checkLoopMergeG16 (G : SpvCfg) (L : LoopSpec) (dom : Nat → Nat → Bool) : Bool :=
  decide (L.hdr < G.numBlocks) && L.inLoop L.hdr &&
  decide (L.cont < G.numBlocks) && L.inLoop L.cont &&
  (match L.merge with
   | none   => true
   | some m => decide (m < G.numBlocks) && !L.inLoop m && decide (m ≠ L.cont) && dom L.hdr m) &&
  (List.range G.numBlocks).all (fun u =>
    if L.inLoop u then
      dom L.hdr u &&
      (G.term u).targets.all (fun v =>
        decide (v < G.numBlocks) && checkStructuredEdgeG16 L u v)
    else true)

/-- Buggy pre-G16 validator: checks header/continue/merge dominance and checks
    ONLY the header's outgoing edges, missing secondary body exits. -/
def checkLoopMergeBuggy (G : SpvCfg) (L : LoopSpec) (dom : Nat → Nat → Bool) : Bool :=
  decide (L.hdr < G.numBlocks) && L.inLoop L.hdr &&
  decide (L.cont < G.numBlocks) && L.inLoop L.cont &&
  (match L.merge with
   | none   => true
   | some m => decide (m < G.numBlocks) && !L.inLoop m && decide (m ≠ L.cont) && dom L.hdr m) &&
  (G.term L.hdr).targets.all (fun v =>
    decide (v < G.numBlocks) && checkStructuredEdgeG16 L L.hdr v)

/-- Soundness condition on a boolean dominance table `dom`. -/
def DomSound (G : SpvCfg) (dom : Nat → Nat → Bool) : Prop :=
  ∀ d u, dom d u = true → G.Dom d u

/-- Theorem 8 (Executable G16 Validator Soundness): When `dom` is sound and
    `inLoop` is bounded by `G.numBlocks`, `checkLoopMergeG16 = true` implies
    `LoopMergeValid G L` and `ValidSpirvStructuredExit G L`. -/
theorem checkLoopMergeG16_sound {G : SpvCfg} {L : LoopSpec}
    {dom : Nat → Nat → Bool}
    (hDom : DomSound G dom)
    (hBnd : ∀ u, L.inLoop u = true → u < G.numBlocks)
    (hChk : checkLoopMergeG16 G L dom = true) :
    LoopMergeValid G L ∧ ValidSpirvStructuredExit G L := by
  simp only [checkLoopMergeG16, Bool.and_eq_true, decide_eq_true_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hHdrLt, hHdrIn⟩, hContLt⟩, hContIn⟩, hMergeChk⟩, hAll⟩
  have hAllSpec : ∀ u, u < G.numBlocks →
      (if L.inLoop u = true then
        dom L.hdr u &&
        (G.term u).targets.all (fun v =>
          decide (v < G.numBlocks) && checkStructuredEdgeG16 L u v)
      else true) = true :=
    fun u hu => List.all_eq_true.mp hAll u (List.mem_range.mpr hu)
  have hVal : LoopMergeValid G L := {
    hdr_lt := hHdrLt
    hdr_in := hHdrIn
    cont_lt := hContLt
    cont_in := hContIn
    inLoop_lt := hBnd
    hdr_dom_body := fun u hu => by
      have hU := hAllSpec u (hBnd u hu)
      simp only [hu, ↓reduceIte, Bool.and_eq_true] at hU
      exact hDom L.hdr u hU.1
    merge_well := fun m hm => by
      rw [hm] at hMergeChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hMergeChk
      rcases hMergeChk with ⟨⟨⟨hMLt, hMOut⟩, hMNe⟩, hMDom⟩
      exact ⟨hMLt, hMOut, hMNe, hDom L.hdr m hMDom⟩
    edges_valid := fun u v hu he => by
      have hU := hAllSpec u (hBnd u hu)
      simp only [hu, ↓reduceIte, Bool.and_eq_true] at hU
      have hV := List.all_eq_true.mp hU.2 v he.2.2
      simp only [Bool.and_eq_true] at hV
      exact checkStructuredEdgeG16_sound hV.2
  }
  exact ⟨hVal, loopMergeValid_implies_structured_exit hVal⟩

/-! ============================================================================
    PART 5: CONCRETE POSITIVE CONTROL & ADVERSARIAL NEGATIVE CONTROLS
    ============================================================================ -/

/-- Positive Control CFG: structured loop with `break` and `continue` joining
    single `OpLoopMerge` (`0->1`, `1->2,5`, `2->3,5`, `3->4`, `4->1`, `5=ret`). -/
def cfgPosStructured : SpvCfg where
  numBlocks := 6
  entry := 0
  entryLt := by decide
  term := fun | 0 => .jmp 1 | 1 => .brIf 2 5 | 2 => .brIf 3 5
              | 3 => .jmp 4 | 4 => .jmp 1 | _ => .ret

def loopPosStructured : LoopSpec where
  hdr := 1
  cont := 4
  merge := some 5
  inLoop := fun b => decide (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)
  selMerge := fun b => if b = 2 then some 5 else none

def domPos : Nat → Nat → Bool := fun d u =>
  decide (d = 0 ∨ d = u ∨ (d = 1 ∧ u ≥ 1 ∧ u < 6))

/-- Theorem 9 (Positive Control): Structured loop with body `break` targeting
    `OpLoopMerge(5)` and continue target `4` passes `checkLoopMergeG16`. -/
theorem pos_ctrl_structured_break_and_continue_accepted :
    checkLoopMergeG16 cfgPosStructured loopPosStructured domPos = true := by
  decide

/-- Negative Control 1 CFG (`mk_unstructured_multi_exit_fn` from
    `audit_g14_g13_spv_cuda_rtg_tests.zed`):
    `0->1,5`, `1->2,4`, `2->3,5`, `3->1`, `4->6`, `5->6`, `6=ret`. -/
def cfgNegMultiExit : SpvCfg where
  numBlocks := 7
  entry := 0
  entryLt := by decide
  term := fun | 0 => .brIf 1 5 | 1 => .brIf 2 4 | 2 => .brIf 3 5
              | 3 => .jmp 1 | 4 => .jmp 6 | 5 => .jmp 6 | _ => .ret

def loopNegMultiExit : LoopSpec where
  hdr := 1
  cont := 3
  merge := some 4
  inLoop := fun b => decide (b = 1 ∨ b = 2 ∨ b = 3)
  selMerge := fun _ => none

def domNeg1 : Nat → Nat → Bool := fun d u =>
  decide (d = 0 ∨ d = u ∨ (d = 1 ∧ (u = 2 ∨ u = 3 ∨ u = 4)))

/-- Theorem 10 (Negative Control 1 — 7-block multi-exit loop):
    Buggy header-only validator falsely accepts (`= true`), whereas G16 rejects
    (`= false`) AND neither `LoopMergeValid` nor `ValidSpirvStructuredExit` holds. -/
theorem neg_ctrl_unstructured_multi_exit_g16_rejects_buggy_accepts :
    checkLoopMergeBuggy cfgNegMultiExit loopNegMultiExit domNeg1 = true ∧
    checkLoopMergeG16 cfgNegMultiExit loopNegMultiExit domNeg1 = false ∧
    ¬ LoopMergeValid cfgNegMultiExit loopNegMultiExit ∧
    ¬ ValidSpirvStructuredExit cfgNegMultiExit loopNegMultiExit := by
  have hRej := non_structured_multi_exit_rejected
    (G := cfgNegMultiExit) (L := loopNegMultiExit) (u1 := 1) (v1 := 4) (u2 := 2) (v2 := 5)
    rfl ⟨by decide, by decide, by decide⟩ rfl
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide)
  exact ⟨by decide, by decide, hRej.1, hRej.2⟩

/-- Negative Control 2 CFG: body side-exit bypassing `OpLoopMerge(4)`:
    `0->1`, `1->2,4`, `2->3,5`, `3->1`, `4=ret`, `5=ret`. -/
def cfgNegSideExit : SpvCfg where
  numBlocks := 6
  entry := 0
  entryLt := by decide
  term := fun | 0 => .jmp 1 | 1 => .brIf 2 4 | 2 => .brIf 3 5
              | 3 => .jmp 1 | _ => .ret

def loopNegSideExit (m : Option Nat) : LoopSpec where
  hdr := 1
  cont := 3
  merge := m
  inLoop := fun b => decide (b = 1 ∨ b = 2 ∨ b = 3)
  selMerge := fun _ => none

def domNeg2 : Nat → Nat → Bool := fun d u =>
  decide (d = 0 ∨ d = u ∨ (d = 1 ∧ u ≥ 1 ∧ u < 6))

/-- Theorem 11 (Negative Control 2 — Body Side-Exit Bypassing `OpLoopMerge`):
    Buggy validator falsely accepts `merge = some 4`, whereas G16 rejects it,
    and NO choice of `merge : Option Nat` can make the multi-exit loop valid. -/
theorem neg_ctrl_body_side_exit_bypasses_merge_rejected :
    checkLoopMergeBuggy cfgNegSideExit (loopNegSideExit (some 4)) domNeg2 = true ∧
    checkLoopMergeG16 cfgNegSideExit (loopNegSideExit (some 4)) domNeg2 = false ∧
    ∀ m : Option Nat,
      ¬ LoopMergeValid cfgNegSideExit (loopNegSideExit m) ∧
      ¬ ValidSpirvStructuredExit cfgNegSideExit (loopNegSideExit m) := by
  refine ⟨by decide, by decide, fun m => ?_⟩
  exact non_structured_multi_exit_rejected
    (G := cfgNegSideExit) (L := loopNegSideExit m) (u1 := 1) (v1 := 4) (u2 := 2) (v2 := 5)
    rfl ⟨by decide, by decide, by decide⟩ rfl
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide)

/-! ============================================================================
    PART 6: KERNEL DEPENDENCY AUDITS (`#print axioms`)
    ============================================================================ -/

#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.structuredLoopEdge_exit_eq_merge
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.loopMergeValid_unique_exit
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.loopMergeValid_unreachable_merge_no_exit
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.loopMergeValid_step_preservation
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.loopMergeValid_walk_exit_passes_merge
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.loopMergeValid_implies_structured_exit
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.non_structured_multi_exit_rejected
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.checkLoopMergeG16_sound
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.pos_ctrl_structured_break_and_continue_accepted
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.neg_ctrl_unstructured_multi_exit_g16_rejects_buggy_accepts
#print axioms ZedVerify.GpuG16SpirvMultiExitLoopMergeSound.neg_ctrl_body_side_exit_bypasses_merge_rejected

end ZedVerify.GpuG16SpirvMultiExitLoopMergeSound
