/-
  Wave 49 — G14 + G16 SPIR-V Structured CFG & G12 + G13 Post-Dominator Barrier Uniformity Soundness
  (`verify/lean/GpuG14G16SpirvStructuredCfgSound.lean`).

  Formalizes and proves two core GPU SPIR-V verification properties for ZedPL's
  `zed/backend/gpu_full/zir_spv_cfg_check.zed`, `kernel_verify_cfg.zed`, and
  `kernel_verify_pdom.zed`:
    1. SPIR-V Structured Loop & Selection CFG Soundness (G14 + G16):
       Models CFGs with `OpLoopMerge(merge, cont)` and `OpSelectionMerge(selMerge)`
       annotations and post-dominator trees; proves that the structured-exit
       validation predicate (every exit edge leaving a selection headed inside a
       loop targets `selMerge`, `loopMerge`, or `loopCont`) accepts single-merge
       structured loop breaks (G14) while strictly rejecting every unstructured
       multi-exit selection (G16).
    2. Post-Dominator Barrier Uniformity Soundness (G12 + G13):
       Models control dependence via immediate post-dominators (`ipdom`) and
       thread-divergent sources (`tid`, atomics, subgroup scans, `OpPhi` at
       divergent joins); proves that when no divergent branch controls a barrier
       block, all active threads in the workgroup reach the barrier uniformly
       (deadlock-free), with concrete positive and negative witnesses.

  Pure Lean 4.36 core (`Init` only), zero external imports, `--trust=0`.
-/

namespace ZedVerify.GpuG14G16SpirvStructuredCfgSound

/-! ============================================================================
    PART 1: SPIR-V CFG, MERGE ANNOTATIONS, WALKS & POST-DOMINATOR TREES
    ============================================================================ -/

/-- Block terminator matching SPIR-V structured CFG terminators. -/
inductive Term where
  | ret
  | jmp (t0 : Nat)
  | brIf (t0 t1 : Nat)
  deriving DecidableEq

/-- Outgoing successor targets of a block terminator. -/
def Term.targets : Term → List Nat
  | .ret        => []
  | .jmp t0     => [t0]
  | .brIf t0 t1 => [t0, t1]

/-- SPIR-V structured control-flow merge annotation attached to a header block. -/
inductive MergeAnnot where
  | none
  | loopMerge (merge cont : Nat)
  | selectionMerge (selMerge : Nat)
  deriving DecidableEq

/-- Finite SPIR-V control-flow graph with `numBlocks` blocks (`0 .. numBlocks - 1`). -/
structure SpvCfg where
  numBlocks : Nat
  entry     : Nat := 0
  entryLt   : entry < numBlocks
  term      : Nat → Term
  annot     : Nat → MergeAnnot

/-- Directed CFG edge `u → v` between valid in-bounds basic blocks. -/
def SpvCfg.Edge (G : SpvCfg) (u v : Nat) : Prop :=
  u < G.numBlocks ∧ v < G.numBlocks ∧ v ∈ (G.term u).targets

/-- A block is a function exit block iff it is in bounds and terminates with `ret`. -/
def SpvCfg.IsExit (G : SpvCfg) (u : Nat) : Prop :=
  u < G.numBlocks ∧ G.term u = .ret

/-- Non-empty directed walk from `u` to `w` recording visited blocks in `p`. -/
inductive Walk (G : SpvCfg) : Nat → Nat → List Nat → Prop where
  | nil {u : Nat} (hu : u < G.numBlocks) : Walk G u u [u]
  | cons {u v w : Nat} {p : List Nat}
      (he : G.Edge u v) (hw : Walk G v w p) : Walk G u w (u :: p)

theorem Walk.start_mem {G : SpvCfg} {u w : Nat} {p : List Nat}
    (hw : Walk G u w p) : u ∈ p := by
  cases hw with
  | nil _ => exact List.mem_cons_self
  | cons _ _ => exact List.mem_cons_self

theorem Walk.end_mem {G : SpvCfg} {u w : Nat} {p : List Nat}
    (hw : Walk G u w p) : w ∈ p := by
  induction hw with
  | nil _ => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Walk.length_pos {G : SpvCfg} {u w : Nat} {p : List Nat}
    (hw : Walk G u w p) : 1 ≤ p.length := by
  cases hw with
  | nil _ => exact Nat.le_refl 1
  | cons _ _ => simp

/-- Concatenate two walks sharing an endpoint `v`, avoiding duplicate `v`. -/
theorem Walk.glue {G : SpvCfg} {u v w : Nat} {p q : List Nat}
    (hp : Walk G u v p) (hq : Walk G v w q) :
    ∃ r, Walk G u w r ∧ (∀ x, x ∈ r ↔ x ∈ p ∨ x ∈ q) ∧ r.length + 1 = p.length + q.length := by
  induction hp with
  | nil _ =>
    refine ⟨q, hq, fun x => ?_, by simp; omega⟩
    exact ⟨fun hx => Or.inr hx, fun hx => by
      rcases hx with hx | hx
      · simp only [List.mem_singleton] at hx; exact hx ▸ hq.start_mem
      · exact hx⟩
  | cons he _ ih =>
    rcases ih hq with ⟨r, hr, hmem, hlen⟩
    refine ⟨_ :: r, Walk.cons he hr, fun x => ?_, by simp only [List.length_cons]; omega⟩
    simp only [List.mem_cons, hmem, or_assoc]

/-- Split a walk at any visited vertex `x ∈ p` into prefix and suffix walks. -/
theorem Walk.split_at {G : SpvCfg} {u w x : Nat} {p : List Nat}
    (hw : Walk G u w p) (hx : x ∈ p) :
    ∃ q r, Walk G u x q ∧ Walk G x w r ∧
      (∀ y, y ∈ q → y ∈ p) ∧ (∀ y, y ∈ r → y ∈ p) ∧
      q.length + r.length = p.length + 1 := by
  induction hw with
  | nil hu =>
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨[x], [x], Walk.nil hu, Walk.nil hu, fun _ h => h, fun _ h => h, rfl⟩
  | @cons a b c tail he htail ih =>
    by_cases hax : x = a
    · subst hax
      exact ⟨[x], x :: tail, Walk.nil he.1, Walk.cons he htail,
        fun _ hy => by simp only [List.mem_singleton] at hy; exact hy ▸ List.mem_cons_self,
        fun _ hy => hy, by simp; omega⟩
    · rcases List.mem_cons.mp hx with rfl | hxTail
      · exact absurd rfl hax
      · rcases ih hxTail with ⟨q, r, hq, hr, hqp, hrp, hlen⟩
        refine ⟨a :: q, r, Walk.cons he hq, hr, ?_, fun y hy => List.mem_cons_of_mem _ (hrp y hy),
          by simp only [List.length_cons]; omega⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hqp y hyq)

/-- Semantic dominance: `d` dominates `u` iff every walk from `G.entry` to `u` visits `d`. -/
def SpvCfg.Dom (G : SpvCfg) (d u : Nat) : Prop :=
  ∀ p, Walk G G.entry u p → d ∈ p

theorem SpvCfg.dom_refl (G : SpvCfg) (u : Nat) : G.Dom u u :=
  fun _ hw => hw.end_mem

theorem SpvCfg.dom_trans {G : SpvCfg} {a b c : Nat}
    (hab : G.Dom a b) (hbc : G.Dom b c) : G.Dom a c := by
  intro p hp
  rcases hp.split_at (hbc p hp) with ⟨q, _, hq, _, hqp, _, _⟩
  exact hqp a (hab q hq)

/-- Semantic post-dominance: `p` post-dominates `u` iff every exit walk from `u` visits `p`. -/
def SpvCfg.PostDom (G : SpvCfg) (p u : Nat) : Prop :=
  ∀ e path, G.IsExit e → Walk G u e path → p ∈ path

theorem SpvCfg.postDom_refl (G : SpvCfg) (u : Nat) : G.PostDom u u :=
  fun _ _ _ hw => hw.start_mem

theorem SpvCfg.postDom_trans {G : SpvCfg} {a b c : Nat}
    (hab : G.PostDom a b) (hbc : G.PostDom b c) : G.PostDom a c := by
  intro e path he hw
  rcases hw.split_at (hbc e path he hw) with ⟨_, r, _, hr, _, hrp, _⟩
  exact hrp a (hab e r he hr)

theorem SpvCfg.postDom_succ_of_ne {G : SpvCfg} {p u v : Nat}
    (hpd : G.PostDom p u) (hne : p ≠ u) (he : G.Edge u v) : G.PostDom p v := by
  intro e path hex hw
  rcases List.mem_cons.mp (hpd e (u :: path) hex (Walk.cons he hw)) with hpu | hpPath
  · exact absurd hpu hne
  · exact hpPath

/-- Immediate post-dominator tree certificate (`ipdom` map, matching Cooper-Harvey-Kennedy
    output in `kernel_verify_pdom.zed`). `ipdom u = none` represents virtual EXIT. -/
structure IpdomTree (G : SpvCfg) where
  ipdom     : Nat → Option Nat
  ipdom_lt  : ∀ u p, ipdom u = some p → p < G.numBlocks
  ipdom_ne  : ∀ u p, ipdom u = some p → p ≠ u
  sound     : ∀ u p, ipdom u = some p → G.PostDom p u
  nearest   : ∀ u p q, ipdom u = some p → G.PostDom q u → q ≠ u → G.PostDom q p
  exit_none : ∀ u, G.IsExit u → ipdom u = none

theorem IpdomTree.succ_postDom_ipdom {G : SpvCfg} (T : IpdomTree G) {u v p : Nat}
    (hip : T.ipdom u = some p) (he : G.Edge u v) : G.PostDom p v :=
  SpvCfg.postDom_succ_of_ne (T.sound u p hip) (T.ipdom_ne u p hip) he

/-! ============================================================================
    PART 2: SPIR-V STRUCTURED LOOP & SELECTION CFG SOUNDNESS (G14 + G16)
    ============================================================================ -/

/-- SPIR-V structured loop construct descriptor (`OpLoopMerge(merge, cont)`). -/
structure LoopConstruct where
  hdr    : Nat
  merge  : Nat
  cont   : Nat
  inLoop : Nat → Bool

/-- Well-formedness of a SPIR-V structured loop construct in CFG `G`. -/
structure LoopWellFormed (G : SpvCfg) (L : LoopConstruct) : Prop where
  annot_loop : G.annot L.hdr = .loopMerge L.merge L.cont
  hdr_lt     : L.hdr < G.numBlocks
  merge_lt   : L.merge < G.numBlocks
  cont_lt    : L.cont < G.numBlocks
  hdr_in     : L.inLoop L.hdr = true
  cont_in    : L.inLoop L.cont = true
  merge_out  : L.inLoop L.merge = false
  merge_ne_c : L.merge ≠ L.cont
  inLoop_lt  : ∀ u, L.inLoop u = true → u < G.numBlocks
  hdr_dom    : ∀ u, L.inLoop u = true → G.Dom L.hdr u

/-- SPIR-V structured selection construct descriptor (`OpSelectionMerge(selMerge)`). -/
structure SelConstruct where
  hdr      : Nat
  selMerge : Nat
  inSel    : Nat → Bool

/-- Well-formedness of a selection construct `S` headed inside loop `L`. -/
structure SelInLoopWellFormed (G : SpvCfg) (L : LoopConstruct) (S : SelConstruct) : Prop where
  annot_sel    : G.annot S.hdr = .selectionMerge S.selMerge
  hdr_in_loop  : L.inLoop S.hdr = true
  hdr_in_sel   : S.inSel S.hdr = true
  merge_out    : S.inSel S.selMerge = false
  merge_lt     : S.selMerge < G.numBlocks
  interior_ok  : ∀ u, S.inSel u = true → u < G.numBlocks ∧ L.inLoop u = true ∧ G.Dom S.hdr u

/-- Allowed target for an exit edge leaving selection `S` headed inside loop `L`:
    `S.selMerge`, `L.merge` (structured `break`), or `L.cont` (structured `continue`). -/
def StructuredSelExitTarget (L : LoopConstruct) (S : SelConstruct) (v : Nat) : Prop :=
  v = S.selMerge ∨ v = L.merge ∨ v = L.cont

/-- G14/G16 structured-exit validation predicate. -/
def StructuredSelExitValid (G : SpvCfg) (L : LoopConstruct) (S : SelConstruct) : Prop :=
  ∀ u v, S.inSel u = true → G.Edge u v → S.inSel v = false → StructuredSelExitTarget L S v

/-- Decidable executable structured-exit validator (mirroring `zir_spv_cfg_check.zed`). -/
def checkStructuredSelExit (G : SpvCfg) (L : LoopConstruct) (S : SelConstruct) : Bool :=
  (List.range G.numBlocks).all fun u =>
    if S.inSel u then
      (G.term u).targets.all fun v =>
        if v < G.numBlocks && !S.inSel v then
          decide (v = S.selMerge ∨ v = L.merge ∨ v = L.cont)
        else true
    else true

/-- Theorem 1: Executable validator `checkStructuredSelExit` is sound and complete. -/
theorem checkStructuredSelExit_iff (G : SpvCfg) (L : LoopConstruct) (S : SelConstruct) :
    checkStructuredSelExit G L S = true ↔ StructuredSelExitValid G L S := by
  unfold checkStructuredSelExit StructuredSelExitValid StructuredSelExitTarget
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h u v huIn ⟨huLt, hvLt, hvTgt⟩ hvOut
    have hu := h u huLt
    simp only [huIn, ite_true, List.all_eq_true] at hu
    have hv := hu v hvTgt
    simp only [hvLt, hvOut, Bool.not_false, Bool.and_true, decide_true, ite_true,
      decide_eq_true_eq] at hv
    exact hv
  · intro h u huLt
    cases huIn : S.inSel u with
    | false => simp
    | true =>
      simp only [ite_true, List.all_eq_true]
      intro v hvTgt
      by_cases hvLt : v < G.numBlocks
      · cases hvIn : S.inSel v with
        | true => simp [hvLt]
        | false =>
          simp only [hvLt, Bool.not_false, Bool.and_true, decide_true, ite_true,
            decide_eq_true_eq]
          exact h u v huIn ⟨huLt, hvLt, hvTgt⟩ hvIn
      · simp [hvLt]

/-- Theorem 2 (Structured Selection Walk Decomposition):
    Every walk starting inside `S` and ending outside `S` passes through
    `{S.selMerge, L.merge, L.cont}`. -/
theorem structured_sel_walk_first_exit {G : SpvCfg} {L : LoopConstruct} {S : SelConstruct}
    (hVal : StructuredSelExitValid G L S)
    {u w : Nat} {p : List Nat}
    (hu : S.inSel u = true) (hw : S.inSel w = false) (hwalk : Walk G u w p) :
    ∃ v, v ∈ p ∧ StructuredSelExitTarget L S v := by
  induction hwalk with
  | nil _ => rw [hu] at hw; cases hw
  | @cons a b c tail he htail ih =>
    cases hb : S.inSel b with
    | false => exact ⟨b, List.mem_cons_of_mem _ htail.start_mem, hVal a b hu he hb⟩
    | true =>
      rcases ih hb hw with ⟨v, hvMem, hvTgt⟩
      exact ⟨v, List.mem_cons_of_mem _ hvMem, hvTgt⟩

/-- Theorem 3 (G14 Single-Merge Loop Break Soundness):
    When `L.inLoop S.selMerge = true`, every edge leaving `S` and escaping `L`
    MUST target `L.merge`. -/
theorem structured_sel_loop_escape_unique {G : SpvCfg} {L : LoopConstruct} {S : SelConstruct}
    (hL : LoopWellFormed G L) (hS : SelInLoopWellFormed G L S)
    (hVal : StructuredSelExitValid G L S) (hSelInLoop : L.inLoop S.selMerge = true)
    {u v : Nat} (hu : S.inSel u = true) (he : G.Edge u v) (hvOutLoop : L.inLoop v = false) :
    v = L.merge := by
  have hvOutSel : S.inSel v = false := by
    cases hvs : S.inSel v with
    | false => rfl
    | true =>
      have hInL := (hS.interior_ok v hvs).2.1
      rw [hInL] at hvOutLoop; cases hvOutLoop
  rcases hVal u v hu he hvOutSel with rfl | rfl | rfl
  · rw [hSelInLoop] at hvOutLoop; cases hvOutLoop
  · rfl
  · rw [hL.cont_in] at hvOutLoop; cases hvOutLoop

/-- Theorem 4 (No Multi-Exit Loop Escapes from Structured Selection): -/
theorem structured_sel_no_multi_exit_escape {G : SpvCfg} {L : LoopConstruct} {S : SelConstruct}
    (hL : LoopWellFormed G L) (hS : SelInLoopWellFormed G L S)
    (hVal : StructuredSelExitValid G L S) (hSelInLoop : L.inLoop S.selMerge = true)
    {u1 v1 u2 v2 : Nat}
    (hu1 : S.inSel u1 = true) (he1 : G.Edge u1 v1) (hv1 : L.inLoop v1 = false)
    (hu2 : S.inSel u2 = true) (he2 : G.Edge u2 v2) (hv2 : L.inLoop v2 = false) :
    v1 = v2 :=
  (structured_sel_loop_escape_unique hL hS hVal hSelInLoop hu1 he1 hv1).trans
    (structured_sel_loop_escape_unique hL hS hVal hSelInLoop hu2 he2 hv2).symm

/-- Theorem 5 (G16 Unstructured Multi-Exit Selection Rejection): -/
theorem unstructured_multi_exit_rejected {G : SpvCfg} {L : LoopConstruct} {S : SelConstruct}
    {u v : Nat} (hu : S.inSel u = true) (he : G.Edge u v) (hvOut : S.inSel v = false)
    (hneSel : v ≠ S.selMerge) (hneMerge : v ≠ L.merge) (hneCont : v ≠ L.cont) :
    ¬ StructuredSelExitValid G L S ∧ checkStructuredSelExit G L S = false := by
  have hNot : ¬ StructuredSelExitValid G L S := fun hVal => by
    rcases hVal u v hu he hvOut with h | h | h
    · exact hneSel h
    · exact hneMerge h
    · exact hneCont h
  refine ⟨hNot, ?_⟩
  cases hchk : checkStructuredSelExit G L S with
  | false => rfl
  | true => exact absurd ((checkStructuredSelExit_iff G L S).mp hchk) hNot

/-- Theorem 6 (Selection Merge Post-Dominance):
    If every exit from `S` targets `S.selMerge` and no `ret` lies inside `S`, then
    `S.selMerge` post-dominates every block inside `S`. -/
theorem structured_sel_only_merge_postdom {G : SpvCfg} {S : SelConstruct}
    (hOnlyMerge : ∀ u v, S.inSel u = true → G.Edge u v → S.inSel v = false → v = S.selMerge)
    (hNoRet : ∀ e, G.IsExit e → S.inSel e = false)
    {u : Nat} (hu : S.inSel u = true) :
    G.PostDom S.selMerge u := by
  intro e path hex hwalk
  have heOut : S.inSel e = false := hNoRet e hex
  induction hwalk with
  | nil _ => rw [hu] at heOut; cases heOut
  | @cons a b c tail he htail ih =>
    cases hb : S.inSel b with
    | false =>
      have hbm : b = S.selMerge := hOnlyMerge a b hu he hb
      exact List.mem_cons_of_mem _ (hbm ▸ htail.start_mem)
    | true =>
      exact List.mem_cons_of_mem _ (ih hb hex heOut)

/-! ============================================================================
    PART 3: CONCRETE POSITIVE (G14) & NEGATIVE (G16) WITNESSES
    ============================================================================ -/

/-- Positive Witness 1 (G14): Single-merge structured loop break.
    `0->1`, `1(OpLoopMerge 5 4)->{2,5}`, `2(OpSelectionMerge 3)->{5(break),3}`, `3->4->1`, `5=ret`. -/
def g14Cfg : SpvCfg where
  numBlocks := 6; entry := 0; entryLt := by decide
  term := fun | 0 => .jmp 1 | 1 => .brIf 2 5 | 2 => .brIf 5 3
              | 3 => .jmp 4 | 4 => .jmp 1 | _ => .ret
  annot := fun | 1 => .loopMerge 5 4 | 2 => .selectionMerge 3 | _ => .none

def g14Loop : LoopConstruct :=
  ⟨1, 5, 4, fun b => decide (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)⟩

def g14Sel : SelConstruct := ⟨2, 3, fun b => decide (b = 2)⟩

/-- Theorem 7 (Positive Control — G14 Single-Merge Loop Break Accepted): -/
theorem pos_ctrl_g14_single_merge_break_accepted :
    checkStructuredSelExit g14Cfg g14Loop g14Sel = true ∧
    StructuredSelExitValid g14Cfg g14Loop g14Sel := by
  have hchk : checkStructuredSelExit g14Cfg g14Loop g14Sel = true := by decide
  exact ⟨hchk, (checkStructuredSelExit_iff g14Cfg g14Loop g14Sel).mp hchk⟩

/-- Positive Witness 2 (G14): Structured selection inside loop with BOTH `break` (to 6)
    and `continue` (to 5). -/
def g14BreakContCfg : SpvCfg where
  numBlocks := 7; entry := 0; entryLt := by decide
  term := fun | 0 => .jmp 1 | 1 => .brIf 2 6 | 2 => .brIf 3 4
              | 3 => .jmp 6 | 4 => .jmp 5 | 5 => .jmp 1 | _ => .ret
  annot := fun | 1 => .loopMerge 6 5 | 2 => .selectionMerge 5 | _ => .none

def g14BreakContLoop : LoopConstruct :=
  ⟨1, 6, 5, fun b => decide (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5)⟩

def g14BreakContSel : SelConstruct :=
  ⟨2, 5, fun b => decide (b = 2 ∨ b = 3 ∨ b = 4)⟩

/-- Theorem 8 (Positive Control — G14 Structured Break + Continue Accepted): -/
theorem pos_ctrl_g14_break_and_continue_accepted :
    checkStructuredSelExit g14BreakContCfg g14BreakContLoop g14BreakContSel = true ∧
    StructuredSelExitValid g14BreakContCfg g14BreakContLoop g14BreakContSel := by
  have hchk : checkStructuredSelExit g14BreakContCfg g14BreakContLoop g14BreakContSel = true := by
    decide
  exact ⟨hchk, (checkStructuredSelExit_iff g14BreakContCfg g14BreakContLoop g14BreakContSel).mp hchk⟩

/-- Negative Witness (G16): Unstructured multi-exit selection inside loop (`2 -> 6 ∉ {3, 5, 4}`). -/
def g16Cfg : SpvCfg where
  numBlocks := 7; entry := 0; entryLt := by decide
  term := fun | 0 => .jmp 1 | 1 => .brIf 2 5 | 2 => .brIf 6 3
              | 3 => .jmp 4 | 4 => .jmp 1 | _ => .ret
  annot := fun | 1 => .loopMerge 5 4 | 2 => .selectionMerge 3 | _ => .none

def g16Loop : LoopConstruct :=
  ⟨1, 5, 4, fun b => decide (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)⟩

def g16Sel : SelConstruct := ⟨2, 3, fun b => decide (b = 2)⟩

/-- Theorem 9 (Negative Control — G16 Unstructured Multi-Exit Selection Rejected): -/
theorem neg_ctrl_g16_unstructured_multi_exit_rejected :
    ¬ StructuredSelExitValid g16Cfg g16Loop g16Sel ∧
    checkStructuredSelExit g16Cfg g16Loop g16Sel = false :=
  unstructured_multi_exit_rejected
    (G := g16Cfg) (L := g16Loop) (S := g16Sel) (u := 2) (v := 6)
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) (by decide) (by decide)

/-! ============================================================================
    PART 4: CONTROL DEPENDENCE VIA IPDOM & THREAD-DIVERGENT SOURCES (G12 + G13)
    ============================================================================ -/

/-- Primitive thread-divergent value sources in SPIR-V compute kernels (G12 + G13). -/
inductive DivSource where
  | tid
  | atomicOp
  | subgroupScan
  | phiAtDivJoin (joinBlk : Nat)
  deriving DecidableEq

/-- Value def-use and branch-condition model for divergence analysis. -/
structure DivModel where
  seedSource : Nat → Option DivSource
  uses       : Nat → Nat → Prop
  brCond     : Nat → Option Nat

/-- Inductive thread-divergence taint closure over `tid`, atomics, subgroup scans,
    `OpPhi` at divergent join blocks, and def-use edges. -/
inductive IsDivergent (D : DivModel) (divBlk : Nat → Prop) : Nat → Prop where
  | of_tid {v : Nat} (h : D.seedSource v = some .tid) : IsDivergent D divBlk v
  | of_atomic {v : Nat} (h : D.seedSource v = some .atomicOp) : IsDivergent D divBlk v
  | of_subgroup_scan {v : Nat} (h : D.seedSource v = some .subgroupScan) : IsDivergent D divBlk v
  | of_phi_div_join {v j : Nat}
      (h : D.seedSource v = some (.phiAtDivJoin j)) (hj : divBlk j) : IsDivergent D divBlk v
  | of_use {u v : Nat} (hu : IsDivergent D divBlk u) (huse : D.uses u v) : IsDivergent D divBlk v

/-- Theorem 10 (Monotonicity of Divergence Taint): -/
theorem isDivergent_mono {D : DivModel} {db1 db2 : Nat → Prop}
    (hsub : ∀ b, db1 b → db2 b) {v : Nat} (hv : IsDivergent D db1 v) :
    IsDivergent D db2 v := by
  induction hv with
  | of_tid h => exact IsDivergent.of_tid h
  | of_atomic h => exact IsDivergent.of_atomic h
  | of_subgroup_scan h => exact IsDivergent.of_subgroup_scan h
  | of_phi_div_join h hj => exact IsDivergent.of_phi_div_join h (hsub _ hj)
  | of_use _ huse ih => exact IsDivergent.of_use ih huse

/-- A block `d` is a divergent branch when its branch condition value is divergent. -/
def DivBranch (D : DivModel) (divBlk : Nat → Prop) (d : Nat) : Prop :=
  ∃ v, D.brCond d = some v ∧ IsDivergent D divBlk v

/-- Standard control dependence: `b` does not post-dominate `d`, yet post-dominates
    some successor `s` of `d`. -/
def ControlDep (G : SpvCfg) (d b : Nat) : Prop :=
  ∃ s, G.Edge d s ∧ ¬ G.PostDom b d ∧ G.PostDom b s

/-- Immediate-post-dominator bounded divergence region (matching `spv_mark_div_region`
    in `kernel_verify_cfg.zed`): `b` is reachable from some successor `s` of `d`
    without crossing `ipdom d`. -/
def InDivRegion (G : SpvCfg) (ipdom : Nat → Option Nat) (d b : Nat) : Prop :=
  ∃ s p, G.Edge d s ∧ Walk G s b p ∧ (∀ m, ipdom d = some m → m ∉ p)

/-- Theorem 11 (Control-Dependent Block Cannot Post-Dominate `ipdom`): -/
theorem controlDep_not_postDom_ipdom {G : SpvCfg} (T : IpdomTree G) {d b m : Nat}
    (hcd : ControlDep G d b) (hip : T.ipdom d = some m) :
    ¬ G.PostDom b m ∧ m ≠ b := by
  rcases hcd with ⟨_, _, hNotPdD, _⟩
  have hNotPdM : ¬ G.PostDom b m := fun hbm =>
    hNotPdD (SpvCfg.postDom_trans hbm (T.sound d m hip))
  exact ⟨hNotPdM, fun hEq => hNotPdM (hEq ▸ SpvCfg.postDom_refl G m)⟩

/-- Along any walk from `u` to `b` with `m ≠ b`, either there is a sub-walk `u → b`
    avoiding `m`, or a prefix walk `u → m` avoiding `b`. -/
theorem walk_first_hit_dichotomy {G : SpvCfg} {u b m : Nat} {w : List Nat}
    (hw : Walk G u b w) (hne : m ≠ b) :
    (∃ q, Walk G u b q ∧ m ∉ q) ∨ (∃ q1, Walk G u m q1 ∧ b ∉ q1) := by
  induction hw with
  | nil hu =>
    exact Or.inl ⟨[_], Walk.nil hu, by simp [hne]⟩
  | @cons a x z tail heax htail ih =>
    by_cases ham : a = m
    · subst ham
      exact Or.inr ⟨[_], Walk.nil heax.1, by simp [Ne.symm hne]⟩
    · by_cases haz : a = z
      · subst haz
        exact Or.inl ⟨[_], Walk.nil heax.1, by simp [Ne.symm ham]⟩
      · rcases ih hne with ⟨q, hq, hmq⟩ | ⟨q1, hq1, hbq1⟩
        · exact Or.inl ⟨a :: q, Walk.cons heax hq, by simp [List.mem_cons, Ne.symm ham, hmq]⟩
        · exact Or.inr ⟨a :: q1, Walk.cons heax hq1, by simp [List.mem_cons, Ne.symm haz, hbq1]⟩

/-- Theorem 12 (Bridge — Control Dependence Implies `ipdom`-Region Membership):
    Proves `spv_mark_div_region` soundly captures every control-dependent block. -/
theorem controlDep_implies_inDivRegion {G : SpvCfg} (T : IpdomTree G) {d b : Nat}
    (hcd : ControlDep G d b)
    (hReachExit : ∀ s, G.Edge d s → ∃ e p, G.IsExit e ∧ Walk G s e p) :
    InDivRegion G T.ipdom d b := by
  rcases hcd with ⟨s, he, hNotPdD, hPdS⟩
  rcases hReachExit s he with ⟨e, p, hex, hw⟩
  rcases hw.split_at (hPdS e p hex hw) with ⟨q0, _, hq0, _, _, _, _⟩
  cases hip : T.ipdom d with
  | none =>
    exact ⟨s, q0, he, hq0, fun _ hnone => by rw [hip] at hnone; cases hnone⟩
  | some m =>
    have ⟨hNotPdM, hne⟩ := controlDep_not_postDom_ipdom T ⟨s, he, hNotPdD, hPdS⟩ hip
    rcases walk_first_hit_dichotomy hq0 hne with ⟨q, hq, hmq⟩ | ⟨q1, hq1, hbq1⟩
    · exact ⟨s, q, he, hq, fun m' hm' => by rw [hip] at hm'; cases hm'; exact hmq⟩
    · exfalso
      apply hNotPdM
      intro e2 p2 hex2 hw2
      rcases hq1.glue hw2 with ⟨comb, hcomb, hcmem, _⟩
      rcases (hcmem b).mp (hPdS e2 comb hex2 hcomb) with hbIn1 | hbIn2
      · exact absurd hbIn1 hbq1
      · exact hbIn2

/-! ============================================================================
    PART 5: WORKGROUP BARRIER UNIFORMITY & DEADLOCK-FREEDOM (G12 + G13)
    ============================================================================ -/

/-- A walk respects a thread's deterministic branch-choice function `choice` when
    every step `u → v` along the walk satisfies `v = choice u`. -/
inductive FollowsChoice (choice : Nat → Nat) : List Nat → Prop where
  | nil : FollowsChoice choice []
  | single (u : Nat) : FollowsChoice choice [u]
  | cons {u v : Nat} {rest : List Nat}
      (hstep : v = choice u) (hrest : FollowsChoice choice (v :: rest)) :
      FollowsChoice choice (u :: v :: rest)

/-- Splitting a choice-respecting walk at `x ∈ p` preserves `FollowsChoice` and
    satisfies `q.length + r.length = p.length + 1`. -/
theorem Walk.split_choice {G : SpvCfg} {choice : Nat → Nat} {u w x : Nat} {p : List Nat}
    (hw : Walk G u w p) (hch : FollowsChoice choice p) (hx : x ∈ p) :
    ∃ q r, Walk G u x q ∧ Walk G x w r ∧
      FollowsChoice choice q ∧ FollowsChoice choice r ∧
      (∀ y, y ∈ q → y ∈ p) ∧ (∀ y, y ∈ r → y ∈ p) ∧
      q.length + r.length = p.length + 1 := by
  induction hw with
  | nil hu =>
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨[x], [x], Walk.nil hu, Walk.nil hu, FollowsChoice.single x, FollowsChoice.single x,
      fun _ h => h, fun _ h => h, rfl⟩
  | @cons a b c tail he htail ih =>
    cases htail with
    | nil hb =>
      cases hch with
      | cons hstep _ =>
        by_cases hax : x = a
        · subst hax
          exact ⟨[x], [x, b], Walk.nil he.1, Walk.cons he (Walk.nil hb),
            FollowsChoice.single x, FollowsChoice.cons hstep (FollowsChoice.single b),
            fun _ hy => by simp only [List.mem_singleton] at hy; exact hy ▸ List.mem_cons_self,
            fun _ hy => hy, rfl⟩
        · rcases List.mem_cons.mp hx with rfl | hxB
          · exact absurd rfl hax
          · simp only [List.mem_singleton] at hxB; subst hxB
            exact ⟨[a, x], [x], Walk.cons he (Walk.nil hb), Walk.nil hb,
              FollowsChoice.cons hstep (FollowsChoice.single x), FollowsChoice.single x,
              fun _ hy => hy,
              fun _ hy => by simp only [List.mem_singleton] at hy; exact hy ▸ by simp, rfl⟩
    | cons he2 htail' =>
      cases hch with
      | cons hstep hrest =>
        by_cases hax : x = a
        · subst hax
          exact ⟨[x], _, Walk.nil he.1, Walk.cons he (Walk.cons he2 htail'),
            FollowsChoice.single x, FollowsChoice.cons hstep hrest,
            fun _ hy => by simp only [List.mem_singleton] at hy; exact hy ▸ List.mem_cons_self,
            fun _ hy => hy, by simp; omega⟩
        · rcases List.mem_cons.mp hx with rfl | hxTail
          · exact absurd rfl hax
          · rcases ih hrest hxTail with ⟨q, r, hq, hr, hqch, hrch, hqp, hrp, hlen⟩
            have hqCons : FollowsChoice choice (a :: q) := by
              cases hq with
              | nil _ => exact FollowsChoice.cons hstep (FollowsChoice.single _)
              | cons _ _ => exact FollowsChoice.cons hstep hqch
            refine ⟨a :: q, r, Walk.cons he hq, hr, hqCons, hrch, ?_,
              fun y hy => List.mem_cons_of_mem _ (hrp y hy),
              by simp only [List.length_cons] at hlen ⊢; omega⟩
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hyq
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hqp y hyq)

/-- Gluing two choice-respecting walks at their shared endpoint preserves `FollowsChoice`. -/
theorem Walk.glue_choice {G : SpvCfg} {choice : Nat → Nat} {u v w : Nat} {p q : List Nat}
    (hp : Walk G u v p) (hq : Walk G v w q)
    (hcp : FollowsChoice choice p) (hcq : FollowsChoice choice q) :
    ∃ r, Walk G u w r ∧ FollowsChoice choice r ∧
      (∀ x, x ∈ r ↔ x ∈ p ∨ x ∈ q) ∧ r.length + 1 = p.length + q.length := by
  induction hp with
  | nil _ =>
    refine ⟨q, hq, hcq, fun x => ?_, by simp; omega⟩
    exact ⟨fun hx => Or.inr hx, fun hx => by
      rcases hx with hx | hx
      · simp only [List.mem_singleton] at hx; exact hx ▸ hq.start_mem
      · exact hx⟩
  | @cons a b z tail he htail ih =>
    cases htail with
    | nil _ =>
      cases hcp with
      | cons hstep _ =>
        have hcons : FollowsChoice choice (a :: q) := by
          cases hq with
          | nil _ => exact FollowsChoice.cons hstep (FollowsChoice.single _)
          | cons _ _ => exact FollowsChoice.cons hstep hcq
        refine ⟨a :: q, Walk.cons he hq, hcons, fun x => ?_, by simp; omega⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro hx
          rcases hx with rfl | hxq
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hxq
        · intro hx
          rcases hx with (rfl | rfl) | hxq
          · exact Or.inl rfl
          · exact Or.inr hq.start_mem
          · exact Or.inr hxq
    | cons he2 htail' =>
      cases hcp with
      | cons hstep hrest =>
        rcases ih hq hrest with ⟨r, hr, hcr, hmem, hlen⟩
        have hcons : FollowsChoice choice (a :: r) := by
          cases hr with
          | nil _ => exact FollowsChoice.cons hstep (FollowsChoice.single _)
          | cons _ _ => exact FollowsChoice.cons hstep hcr
        refine ⟨a :: r, Walk.cons he hr, hcons, fun x => ?_,
          by simp only [List.length_cons] at hlen ⊢; omega⟩
        simp only [List.mem_cons, hmem, or_assoc]

/-- Workgroup execution model for `wgSize` active threads in CFG `G` with divergent
    branch classifier `divBranch : Nat → Bool`. -/
structure WorkgroupExec (G : SpvCfg) (wgSize : Nat) (divBranch : Nat → Bool) where
  choice         : Fin wgSize → Nat → Nat
  exitBlk        : Fin wgSize → Nat
  trace          : Fin wgSize → List Nat
  exit_valid     : ∀ t, G.IsExit (exitBlk t)
  trace_walk     : ∀ t, Walk G G.entry (exitBlk t) (trace t)
  trace_choice   : ∀ t, FollowsChoice (choice t) (trace t)
  uniform_branch : ∀ u, divBranch u = false → ∀ t1 t2, choice t1 u = choice t2 u

/-- Barrier uniformity (deadlock-freedom): all active threads in the workgroup agree
    on whether barrier block `b` is reached. -/
def BarrierUniform {G : SpvCfg} {wgSize : Nat} {divBranch : Nat → Bool}
    (W : WorkgroupExec G wgSize divBranch) (b : Nat) : Prop :=
  ∀ t1 t2, b ∈ W.trace t1 ↔ b ∈ W.trace t2

/-- Theorem 13 (Post-Dominator Barrier Reachability Transfer Lemma):
    Proved by strong induction on `p1.length`. -/
theorem barrier_reach_transfer {G : SpvCfg} (T : IpdomTree G)
    {divBranch : Nat → Bool} {c1 c2 : Nat → Nat} {b : Nat}
    (hUnif : ∀ u, divBranch u = false → c1 u = c2 u)
    (hNoDiv : ∀ d, divBranch d = true → ¬ InDivRegion G T.ipdom d b) :
    ∀ n u e1 e2 p1 p2,
      p1.length ≤ n →
      G.IsExit e1 → G.IsExit e2 →
      Walk G u e1 p1 → Walk G u e2 p2 →
      FollowsChoice c1 p1 → FollowsChoice c2 p2 →
      b ∈ p1 → b ∈ p2 := by
  intro n
  induction n with
  | zero =>
    intro u e1 e2 p1 p2 hlen _ _ hw1 _ _ _ _
    have hpos := hw1.length_pos
    omega
  | succ n ih =>
    intro u e1 e2 p1 p2 hlen hex1 hex2 hw1 hw2 hc1 hc2 hb1
    cases hw1 with
    | nil _ =>
      simp only [List.mem_singleton] at hb1
      exact hb1 ▸ hw2.start_mem
    | @cons _ s1 _ p1' he1 htail1 =>
      by_cases hbu : b = u
      · exact hbu ▸ hw2.start_mem
      · rcases List.mem_cons.mp hb1 with rfl | hb1'
        · exact absurd rfl hbu
        · cases hw2 with
          | nil _ =>
            have htgt := he1.2.2
            rw [hex2.2] at htgt; cases htgt
          | @cons _ s2 _ p2' he2 htail2 =>
            have ⟨hs1, hc1'⟩ : s1 = c1 u ∧ FollowsChoice c1 p1' := by
              cases htail1 <;> cases hc1 with | cons hst hrest => exact ⟨hst, hrest⟩
            have ⟨hs2, hc2'⟩ : s2 = c2 u ∧ FollowsChoice c2 p2' := by
              cases htail2 <;> cases hc2 with | cons hst hrest => exact ⟨hst, hrest⟩
            cases hdiv : divBranch u with
            | false =>
              have hsEq : s1 = s2 := hs1.trans ((hUnif u hdiv).trans hs2.symm)
              subst hsEq
              have hlen' : p1'.length ≤ n := by simp only [List.length_cons] at hlen; omega
              exact List.mem_cons_of_mem _
                (ih s1 e1 e2 p1' p2' hlen' hex1 hex2 htail1 htail2 hc1' hc2' hb1')
            | true =>
              rcases htail1.split_choice hc1' hb1' with
                ⟨q, r, hq, hr, hqc, hrc, _, _, hqrLen⟩
              cases hip : T.ipdom u with
              | none =>
                exact absurd
                  ⟨s1, q, he1, hq, fun _ hnone => by rw [hip] at hnone; cases hnone⟩
                  (hNoDiv u hdiv)
              | some m =>
                have hmInQ : m ∈ q := by
                  by_cases hmQ : m ∈ q
                  · exact hmQ
                  · exact absurd
                      ⟨s1, q, he1, hq, fun m' hm' => by rw [hip] at hm'; cases hm'; exact hmQ⟩
                      (hNoDiv u hdiv)
                rcases hq.split_choice hqc hmInQ with
                  ⟨q1, q2, hq1, hq2, _, hq2c, _, _, hq12Len⟩
                rcases hq2.glue_choice hr hq2c hrc with
                  ⟨p1m, hp1m, hp1mc, hp1mMem, hp1mLen⟩
                have hq1Pos := hq1.length_pos
                have hp1mLe : p1m.length ≤ n := by
                  simp only [List.length_cons] at hlen; omega
                have hbInP1m : b ∈ p1m := (hp1mMem b).mpr (Or.inr hr.start_mem)
                have hmInP2 : m ∈ u :: p2' :=
                  T.sound u m hip e2 (u :: p2') hex2 (Walk.cons he2 htail2)
                rcases (Walk.cons he2 htail2).split_choice hc2 hmInP2 with
                  ⟨_, p2m, _, hp2m, _, hp2mc, _, hp2mSub, _⟩
                exact hp2mSub b (ih m e1 e2 p1m p2m hp1mLe hex1 hex2 hp1m hp2m hp1mc hp2mc hbInP1m)

/-- Theorem 14 (Main Theorem — Post-Dominator Barrier Uniformity / Deadlock-Freedom, G12 + G13):
    If no divergent branch has barrier `b` in its `ipdom`-bounded divergence region,
    all active threads in the workgroup reach `b` uniformly (deadlock-free). -/
theorem barrier_uniform_deadlock_free {G : SpvCfg} (T : IpdomTree G)
    {wgSize : Nat} {divBranch : Nat → Bool}
    (W : WorkgroupExec G wgSize divBranch) {b : Nat}
    (hNoDiv : ∀ d, divBranch d = true → ¬ InDivRegion G T.ipdom d b) :
    BarrierUniform W b := by
  intro t1 t2
  constructor
  · intro hb1
    exact barrier_reach_transfer T (fun u hu => W.uniform_branch u hu t1 t2) hNoDiv
      (W.trace t1).length G.entry (W.exitBlk t1) (W.exitBlk t2)
      (W.trace t1) (W.trace t2) (Nat.le_refl _)
      (W.exit_valid t1) (W.exit_valid t2) (W.trace_walk t1) (W.trace_walk t2)
      (W.trace_choice t1) (W.trace_choice t2) hb1
  · intro hb2
    exact barrier_reach_transfer T (fun u hu => W.uniform_branch u hu t2 t1) hNoDiv
      (W.trace t2).length G.entry (W.exitBlk t2) (W.exitBlk t1)
      (W.trace t2) (W.trace t1) (Nat.le_refl _)
      (W.exit_valid t2) (W.exit_valid t1) (W.trace_walk t2) (W.trace_walk t1)
      (W.trace_choice t2) (W.trace_choice t1) hb2

/-- Corollary: If any active thread reaches barrier `b`, EVERY active thread reaches `b`. -/
theorem barrier_all_threads_arrive {G : SpvCfg} (T : IpdomTree G)
    {wgSize : Nat} {divBranch : Nat → Bool}
    (W : WorkgroupExec G wgSize divBranch) {b : Nat}
    (hNoDiv : ∀ d, divBranch d = true → ¬ InDivRegion G T.ipdom d b)
    (t0 : Fin wgSize) (h0 : b ∈ W.trace t0) :
    ∀ t : Fin wgSize, b ∈ W.trace t :=
  fun t => (barrier_uniform_deadlock_free T W hNoDiv t0 t).mp h0

/-! ============================================================================
    PART 6: CONCRETE G12 + G13 BARRIER UNIFORMITY & DEADLOCK WITNESSES
    ============================================================================ -/

/-- Positive Witness (G12): Divergent `tid` diamond reconverging at `ipdom(0) = 3`
    BEFORE barrier block `4`: `0 -> {1, 2}`, `1 -> 3`, `2 -> 3`, `3 -> 4`, `4 = ret`. -/
def g12UniformBarrierCfg : SpvCfg where
  numBlocks := 5; entry := 0; entryLt := by decide
  term := fun | 0 => .brIf 1 2 | 1 => .jmp 3 | 2 => .jmp 3 | 3 => .jmp 4 | _ => .ret
  annot := fun | 0 => .selectionMerge 3 | _ => .none

def g12UniformIpdomFn : Nat → Option Nat
  | 0 => some 3 | 1 => some 3 | 2 => some 3 | 3 => some 4 | _ => none

/-- Theorem 15 (Positive Control — Barrier After Divergent Diamond Reconvergence): -/
theorem pos_ctrl_g12_barrier_after_ipdom_safe :
    ¬ InDivRegion g12UniformBarrierCfg g12UniformIpdomFn 0 4 := by
  intro ⟨s, p, he, hw, hAvoid⟩
  have hNo3 : 3 ∉ p := hAvoid 3 rfl
  have hs : s = 1 ∨ s = 2 := by
    have ht := he.2.2
    simp only [g12UniformBarrierCfg, Term.targets, List.mem_cons, List.not_mem_nil, or_false] at ht
    exact ht
  rcases hs with rfl | rfl <;>
    cases hw with
    | @cons _ v _ _ he1 hw1 =>
      have hv : v = 3 := by
        have ht := he1.2.2
        simp only [g12UniformBarrierCfg, Term.targets, List.mem_singleton] at ht
        exact ht
      subst hv
      exact hNo3 (List.mem_cons_of_mem _ hw1.start_mem)

/-- Negative Witness (G12): Divergent `tid` branch guarding barrier block `1`:
    `0(div tid) -> {1(barrier), 2(bypass)}`, `1 -> 3`, `2 -> 3`, `3 = ret`. -/
def g12DivTidBarrierCfg : SpvCfg where
  numBlocks := 4; entry := 0; entryLt := by decide
  term := fun | 0 => .brIf 1 2 | 1 => .jmp 3 | 2 => .jmp 3 | _ => .ret
  annot := fun | 0 => .selectionMerge 3 | _ => .none

def g12DivTidIpdomFn : Nat → Option Nat
  | 0 => some 3 | 1 => some 3 | 2 => some 3 | _ => none

/-- 2-thread workgroup execution exhibiting a barrier deadlock in `g12DivTidBarrierCfg`. -/
def g12DeadlockExec : WorkgroupExec g12DivTidBarrierCfg 2 (fun u => decide (u = 0)) where
  choice := fun t u => if u = 0 then (if t.val = 0 then 1 else 2) else 3
  exitBlk := fun _ => 3
  trace := fun t => if t.val = 0 then [0, 1, 3] else [0, 2, 3]
  exit_valid := fun _ => ⟨by decide, rfl⟩
  trace_walk := fun t => by
    rcases t with ⟨v, hv⟩
    match v with
    | 0 =>
      exact Walk.cons ⟨by decide, by decide, by decide⟩
        (Walk.cons ⟨by decide, by decide, by decide⟩ (Walk.nil (by decide)))
    | 1 =>
      exact Walk.cons ⟨by decide, by decide, by decide⟩
        (Walk.cons ⟨by decide, by decide, by decide⟩ (Walk.nil (by decide)))
    | _ + 2 => omega
  trace_choice := fun t => by
    rcases t with ⟨v, hv⟩
    match v with
    | 0 => exact FollowsChoice.cons rfl (FollowsChoice.cons rfl (FollowsChoice.single 3))
    | 1 => exact FollowsChoice.cons rfl (FollowsChoice.cons rfl (FollowsChoice.single 3))
    | _ + 2 => omega
  uniform_branch := fun u hu _ _ => by
    have hne : u ≠ 0 := fun h => by subst h; simp at hu
    simp [hne]

/-- Theorem 16 (Negative Control — G12 Divergent `tid` Barrier Deadlock Detected): -/
theorem neg_ctrl_g12_divergent_tid_barrier_deadlock :
    InDivRegion g12DivTidBarrierCfg g12DivTidIpdomFn 0 1 ∧
    ¬ BarrierUniform g12DeadlockExec 1 := by
  constructor
  · exact ⟨1, [1], ⟨by decide, by decide, by decide⟩, Walk.nil (by decide),
      fun m hm => by simp only [g12DivTidIpdomFn, Option.some.injEq] at hm; subst hm; decide⟩
  · intro hUnif
    have h0 : 1 ∈ g12DeadlockExec.trace ⟨0, by decide⟩ := by decide
    have h1 : 1 ∈ g12DeadlockExec.trace ⟨1, by decide⟩ :=
      (hUnif ⟨0, by decide⟩ ⟨1, by decide⟩).mp h0
    simp [g12DeadlockExec] at h1

/-- Negative Witness (G13): `OpPhi` at divergent join block `3` taints value `10`,
    which flows via def-use to branch condition `11` at block `4`. -/
def g13DivPhiModel : DivModel where
  seedSource := fun | 1 => some .tid | 10 => some (.phiAtDivJoin 3) | _ => none
  uses := fun u v => u = 10 ∧ v = 11
  brCond := fun | 0 => some 1 | 4 => some 11 | _ => none

/-- Theorem 17 (Negative Control — G13 `OpPhi` at Divergent Join Propagates Divergence): -/
theorem neg_ctrl_g13_divergent_phi_join_taints_branch :
    DivBranch g13DivPhiModel (fun j => j = 3) 4 :=
  ⟨11, rfl, IsDivergent.of_use (IsDivergent.of_phi_div_join (j := 3) rfl rfl) ⟨rfl, rfl⟩⟩

/-! ============================================================================
    PART 7: KERNEL DEPENDENCY AUDITS (`#print axioms`)
    ============================================================================ -/

#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.checkStructuredSelExit_iff
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.structured_sel_walk_first_exit
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.structured_sel_loop_escape_unique
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.structured_sel_no_multi_exit_escape
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.unstructured_multi_exit_rejected
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.structured_sel_only_merge_postdom
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.pos_ctrl_g14_single_merge_break_accepted
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.pos_ctrl_g14_break_and_continue_accepted
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.neg_ctrl_g16_unstructured_multi_exit_rejected
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.isDivergent_mono
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.controlDep_not_postDom_ipdom
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.controlDep_implies_inDivRegion
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.barrier_reach_transfer
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.barrier_uniform_deadlock_free
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.barrier_all_threads_arrive
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.pos_ctrl_g12_barrier_after_ipdom_safe
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.neg_ctrl_g12_divergent_tid_barrier_deadlock
#print axioms ZedVerify.GpuG14G16SpirvStructuredCfgSound.neg_ctrl_g13_divergent_phi_join_taints_branch

end ZedVerify.GpuG14G16SpirvStructuredCfgSound
