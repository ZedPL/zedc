/-
  Zero-Trust Lean 4 Proofs: x86-64 ABI, Cold-Stub Loop Align, & Scheduler Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64AbiColdSound.lean

  Formal zero-trust proofs covering three `x64_full` backend soundness pillars plus
  fail-closed negative-control counterexample theorems:

    Part 1 — `loop_align` Cold-Stub Filter Soundness (`zed/backend/x64_full/loop_align.zed`,
             commit `9f9c843e`)
      - Positive:
          * `cold_stub_not_loop_header`
          * `main_path_backedge_is_loop_header`
          * `nested_inner_loop_in_detached_else_is_loop_header`
          * `reachable_backedge_is_loop_header`
      - Negative Control:
          * `neg_naive_backward_branch_misclassifies_cold_stub`

    Part 2 — Basic-Block Dependency-DAG Reordering Soundness
      - Positive:
          * `independent_inst_swap_sound`
          * `bb_adjacent_swap_sound`
          * `bb_dag_schedule_sound`
      - Negative Controls:
          * `neg_raw_swap_diverges`
          * `neg_waw_swap_diverges`

    Part 3 — SysV x86-64 Stack 16-Byte Alignment & Callee-Saved Preservation
             (`zed/backend/x64_full/lower_abi.zed`, `zed/backend/x64_full/regalloc.zed`)
      - Positive:
          * `sysv_framed_prologue_call_align16`
          * `sysv_base_aligned_prologue_align16`
          * `sysv_prologue_epilogue_restores_callee_saved`
      - Negative Controls:
          * `neg_unaligned_frame_violates_call_align16`
          * `neg_forward_pop_corrupts_callee_saved`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64AbiColdSound.lean
-/

namespace ZedVerify.X64AbiColdSound

/-! ============================================================================
    Part 1: `loop_align` Cold-Stub Filter Soundness (`9f9c843e`)
    ============================================================================ -/

/-- Decoded instruction terminator classification matching `is_uncond_term` in
    `zed/backend/x64_full/loop_align_cfg.zed`. -/
inductive TermKind where
  | fallthrough  -- normal instruction or conditional branch
  | uncondDirect -- `ret`, `jmp_rel32`, or `ud2` (no fall-through, direct/none)
  | uncondInd    -- `jmp_reg` (no fall-through, indirect jump table)
  deriving DecidableEq, Repr

/-- Returns `true` iff the instruction is an unconditional terminator with no fall-through. -/
def TermKind.isUncond : TermKind → Bool
  | .fallthrough => false
  | .uncondDirect => true
  | .uncondInd => true

/-- Returns `true` iff the instruction is an indirect jump (`OP[#jmp_reg]`). -/
def TermKind.isIndirect : TermKind → Bool
  | .uncondInd => true
  | _ => false

/-- Minimal decoded instruction record for `find_loop_headers`. -/
structure DecInst where
  pc : Nat
  term : TermKind
  branchTgt : Option Nat
  deriving DecidableEq, Repr

/-- Detached-block predecessor PC upper bound tracked by `find_loop_headers` (`9f9c843e`):
    - `.unbounded` corresponds to `NOP_K[#none]` (`-1`), reachable from entry/back-edge/indirect jump;
    - `.bounded c` corresponds to a non-negative PC upper bound `c`;
    - `.unreachable` corresponds to sentinel `-2` (immediately after a non-indirect terminator
      with no incoming local branch targeting this PC). -/
inductive PredCap where
  | unbounded
  | bounded (c : Nat)
  | unreachable
  deriving DecidableEq, Repr

/-- Computes `max_pred_pc` for target `tgtPc` across a decoded stream, returning `none`
    when no local branch targets `tgtPc` (sentinel `-2` in `loop_align.zed`). -/
def maxPredPc (stream : List DecInst) (tgtPc : Nat) : Option Nat :=
  stream.foldl (fun acc inst =>
    match inst.branchTgt with
    | some t =>
      if t == tgtPc then
        match acc with
        | none => some inst.pc
        | some prev => some (Nat.max prev inst.pc)
      else
        acc
    | none => acc) none

/-- Exact `cap1` transition from former helper find_loop_headers (refactored/removed from `zed/backend/x64_full/loop_align.zed`). -/
def stepCap (cap : PredCap) (prevTerm prevInd : Bool) (pc : Nat) (mp : Option Nat) : PredCap :=
  if prevTerm then
    match mp with
    | none => if prevInd then .unbounded else .unreachable
    | some m => if m >= pc then .unbounded else .bounded m
  else
    match cap with
    | .unbounded => .unbounded
    | .unreachable =>
      match mp with
      | none => .unreachable
      | some m => if m >= pc then .unbounded else .bounded m
    | .bounded c =>
      match mp with
      | none => .bounded c
      | some m => if m >= pc then .unbounded else .bounded (Nat.max c m)

/-- Loop-header eligibility predicate `cap1 == NOP_K[#none] || cap1 >= tgt`. -/
def allowsLoopHeader (cap : PredCap) (tgt : Nat) : Bool :=
  match cap with
  | .unbounded => true
  | .bounded c => c >= tgt
  | .unreachable => false

/-- Full `find_loop_headers` scan state. -/
structure ScanState where
  hdrs : List Nat
  cap : PredCap
  prevTerm : Bool
  prevInd : Bool
  deriving DecidableEq, Repr

/-- Single instruction step of `find_loop_headers` given a `maxPred` oracle. -/
def scanStep (mpOf : Nat → Option Nat) (st : ScanState) (inst : DecInst) : ScanState :=
  let mp := mpOf inst.pc
  let cap1 := stepCap st.cap st.prevTerm st.prevInd inst.pc mp
  let hdrs1 :=
    match inst.branchTgt with
    | some tgt =>
      if tgt > 0 && tgt < inst.pc && allowsLoopHeader cap1 tgt then
        if st.hdrs.contains tgt then st.hdrs else st.hdrs ++ [tgt]
      else
        st.hdrs
    | none => st.hdrs
  { hdrs := hdrs1
    cap := cap1
    prevTerm := inst.term.isUncond
    prevInd := inst.term.isIndirect }

/-- Runs `find_loop_headers` over an instruction stream from initial entry state. -/
def findLoopHeaders (stream : List DecInst) : List Nat :=
  let init : ScanState := { hdrs := [], cap := .unbounded, prevTerm := false, prevInd := false }
  (stream.foldl (scanStep (maxPredPc stream)) init).hdrs

/-- Naive pre-`9f9c843e` detector that classifies every backward branch target `0 < tgt < pc`. -/
def naiveFindLoopHeaders (stream : List DecInst) : List Nat :=
  stream.foldl (fun hdrs inst =>
    match inst.branchTgt with
    | some tgt =>
      if tgt > 0 && tgt < inst.pc then
        if hdrs.contains tgt then hdrs else hdrs ++ [tgt]
      else hdrs
    | none => hdrs) []

/-- Predicate stating that `cap` is strictly bounded below `tgt` (or unreachable). -/
def CapStrictlyBelow (cap : PredCap) (tgt : Nat) : Prop :=
  match cap with
  | .unbounded => False
  | .bounded c => c < tgt
  | .unreachable => True

/-- Helper: stepping across an instruction whose `maxPred` is `< tgt` (and `tgt < pc`)
    preserves `CapStrictlyBelow cap tgt`. -/
private theorem stepCap_preserves_below
    (cap : PredCap) (prevTerm prevInd : Bool) (pc tgt : Nat) (mp : Option Nat)
    (hPrevOk : prevTerm = false → CapStrictlyBelow cap tgt)
    (hNotInd : prevTerm = true → prevInd = false)
    (hPcGt : tgt < pc)
    (hMpBelow : match mp with | none => True | some m => m < tgt) :
    CapStrictlyBelow (stepCap cap prevTerm prevInd pc mp) tgt := by
  cases hpt : prevTerm with
  | true =>
    have hpi : prevInd = false := hNotInd hpt
    simp only [stepCap, hpi, ↓reduceIte]
    cases mp with
    | none => simp [CapStrictlyBelow]
    | some m =>
      simp only [CapStrictlyBelow] at hMpBelow ⊢
      have hLt : ¬ (m >= pc) := by omega
      simp [hLt, hMpBelow]
  | false =>
    have hCap : CapStrictlyBelow cap tgt := hPrevOk hpt
    simp only [stepCap, Bool.false_eq_true, ↓reduceIte]
    cases cap with
    | unbounded => simp [CapStrictlyBelow] at hCap
    | unreachable =>
      cases mp with
      | none => simp [CapStrictlyBelow]
      | some m =>
        simp only [CapStrictlyBelow] at hMpBelow ⊢
        have hLt : ¬ (m >= pc) := by omega
        simp [hLt, hMpBelow]
    | bounded c =>
      simp only [CapStrictlyBelow] at hCap
      cases mp with
      | none => simp [CapStrictlyBelow, hCap]
      | some m =>
        simp only [CapStrictlyBelow] at hMpBelow ⊢
        have hLt : ¬ (m >= pc) := by omega
        simp only [hLt, ↓reduceIte]
        exact Nat.max_lt.mpr ⟨hCap, hMpBelow⟩

/-- Helper: running `scanStep` over a contiguous cold-stub body (all PCs `> tgt`,
    all incoming predecessors `< tgt`, no indirect terminators) maintains
    `CapStrictlyBelow st.cap tgt` and `st.prevInd = false`. -/
private theorem scan_cold_stub_preserves_below
    (mpOf : Nat → Option Nat) (tgt : Nat) (stubBody : List DecInst) :
    ∀ st : ScanState,
      (st.prevTerm = false → CapStrictlyBelow st.cap tgt) →
      (st.prevTerm = true → st.prevInd = false) →
      (∀ inst ∈ stubBody,
        tgt < inst.pc ∧
        inst.term.isIndirect = false ∧
        (match mpOf inst.pc with | none => True | some m => m < tgt)) →
      let st' := stubBody.foldl (scanStep mpOf) st
      (st'.prevTerm = false → CapStrictlyBelow st'.cap tgt) ∧
      (st'.prevTerm = true → st'.prevInd = false) := by
  induction stubBody with
  | nil =>
    intro st hCap hInd _
    exact ⟨hCap, hInd⟩
  | cons inst rest ih =>
    intro st hCap hInd hAll
    have hHead := hAll inst (List.mem_cons_self ..)
    have hRest : ∀ x ∈ rest,
        tgt < x.pc ∧
        x.term.isIndirect = false ∧
        (match mpOf x.pc with | none => True | some m => m < tgt) :=
      fun x hx => hAll x (List.mem_cons_of_mem inst hx)
    simp only [List.foldl]
    apply ih (scanStep mpOf st inst)
    · intro _
      simp only [scanStep]
      exact stepCap_preserves_below st.cap st.prevTerm st.prevInd inst.pc tgt (mpOf inst.pc)
        hCap hInd hHead.1 hHead.2.2
    · intro _
      simp only [scanStep, hHead.2.1]
    · exact hRest

/-- **Theorem 1a (`cold_stub_not_loop_header`)**:
    An out-of-line cold stub placed after a non-indirect unconditional terminator
    (`prevTerm = true`, `prevInd = false`), whose instructions all lie at `pc > tgt`
    with every incoming local branch originating strictly before `tgt` (`maxPred < tgt`),
    ends at its resume jump with `cap` strictly below `tgt` (or `.unreachable`).
    Therefore `allowsLoopHeader cap1 tgt = false`, and the resume jump is NEVER
    classified as a loop header! -/
theorem cold_stub_not_loop_header
    (mpOf : Nat → Option Nat) (tgt : Nat)
    (st0 : ScanState) (stubPrefix : List DecInst) (resumeInst : DecInst)
    (hStartTerm : st0.prevTerm = true)
    (hStartNotInd : st0.prevInd = false)
    (hPrefix : ∀ inst ∈ stubPrefix,
      tgt < inst.pc ∧
      inst.term.isIndirect = false ∧
      (match mpOf inst.pc with | none => True | some m => m < tgt))
    (hResumePc : tgt < resumeInst.pc)
    (hResumeMp : match mpOf resumeInst.pc with | none => True | some m => m < tgt) :
    let stBefore := stubPrefix.foldl (scanStep mpOf) st0
    let cap1 := stepCap stBefore.cap stBefore.prevTerm stBefore.prevInd
                  resumeInst.pc (mpOf resumeInst.pc)
    CapStrictlyBelow cap1 tgt ∧ allowsLoopHeader cap1 tgt = false := by
  have hInv := scan_cold_stub_preserves_below mpOf tgt stubPrefix st0
    (fun h => by simp [hStartTerm] at h)
    (fun _ => hStartNotInd)
    hPrefix
  dsimp only at hInv ⊢
  have hCap1 : CapStrictlyBelow
      (stepCap (stubPrefix.foldl (scanStep mpOf) st0).cap
        (stubPrefix.foldl (scanStep mpOf) st0).prevTerm
        (stubPrefix.foldl (scanStep mpOf) st0).prevInd
        resumeInst.pc (mpOf resumeInst.pc)) tgt :=
    stepCap_preserves_below _ _ _ resumeInst.pc tgt (mpOf resumeInst.pc)
      hInv.1 hInv.2 hResumePc hResumeMp
  refine ⟨hCap1, ?_⟩
  cases hC : stepCap (stubPrefix.foldl (scanStep mpOf) st0).cap
      (stubPrefix.foldl (scanStep mpOf) st0).prevTerm
      (stubPrefix.foldl (scanStep mpOf) st0).prevInd
      resumeInst.pc (mpOf resumeInst.pc) with
  | unbounded => simp [hC, CapStrictlyBelow] at hCap1
  | unreachable => simp [allowsLoopHeader]
  | bounded c =>
    simp only [hC, CapStrictlyBelow] at hCap1
    simp only [allowsLoopHeader]
    exact decide_eq_false (by omega)

/-- Predicate stating that `cap` permits `tgt` as a loop header (`cap = unbounded` or `cap >= tgt`). -/
def CapAtLeast (cap : PredCap) (tgt : Nat) : Prop :=
  match cap with
  | .unbounded => True
  | .bounded c => tgt ≤ c
  | .unreachable => False

/-- Helper: stepping across a non-terminator instruction preserves `CapAtLeast cap tgt`
    when `prevTerm = false`. -/
private theorem stepCap_at_least_preserved
    (cap : PredCap) (prevInd : Bool) (pc tgt : Nat) (mp : Option Nat)
    (hCap : CapAtLeast cap tgt) :
    CapAtLeast (stepCap cap false prevInd pc mp) tgt := by
  simp only [stepCap, Bool.false_eq_true, ↓reduceIte]
  cases cap with
  | unbounded => trivial
  | unreachable => exact False.elim hCap
  | bounded c =>
    simp only [CapAtLeast] at hCap
    cases mp with
    | none => exact hCap
    | some m =>
      by_cases hGe : m >= pc
      · simp [hGe, CapAtLeast]
      · simp only [hGe, ↓reduceIte, CapAtLeast]
        exact Nat.le_trans hCap (Nat.le_max_left c m)

/-- Helper: scanning a terminator-free body starting from `prevTerm = false` and
    `CapAtLeast st.cap tgt` preserves both `prevTerm = false` and `CapAtLeast st.cap tgt`. -/
private theorem scan_fallthrough_preserves_at_least
    (mpOf : Nat → Option Nat) (tgt : Nat) (body : List DecInst) :
    ∀ st : ScanState,
      st.prevTerm = false →
      CapAtLeast st.cap tgt →
      (∀ inst ∈ body, inst.term = .fallthrough) →
      let st' := body.foldl (scanStep mpOf) st
      st'.prevTerm = false ∧ CapAtLeast st'.cap tgt := by
  induction body with
  | nil =>
    intro st hPt hCap _
    exact ⟨hPt, hCap⟩
  | cons inst rest ih =>
    intro st hPt hCap hAll
    have hHead : inst.term = .fallthrough := hAll inst (List.mem_cons_self ..)
    have hRest : ∀ x ∈ rest, x.term = .fallthrough :=
      fun x hx => hAll x (List.mem_cons_of_mem inst hx)
    simp only [List.foldl]
    apply ih (scanStep mpOf st inst)
    · simp [scanStep, hHead, TermKind.isUncond]
    · simp only [scanStep, hPt]
      exact stepCap_at_least_preserved st.cap st.prevInd inst.pc tgt (mpOf inst.pc) hCap
    · exact hRest

/-- **Theorem 1b1 (`reachable_backedge_is_loop_header`)**:
    Whenever the scan reaches a backward branch targeting `tgt` (`0 < tgt < backInst.pc`)
    with `cap1` satisfying `CapAtLeast cap1 tgt` (`cap1 = .unbounded` or `cap1 = .bounded c`
    with `c >= tgt`), `allowsLoopHeader cap1 tgt = true` and `tgt` IS recorded in `hdrs`! -/
theorem reachable_backedge_is_loop_header
    (mpOf : Nat → Option Nat) (st : ScanState) (backInst : DecInst) (tgt : Nat)
    (hTgt : backInst.branchTgt = some tgt)
    (hPos : 0 < tgt)
    (hBack : tgt < backInst.pc)
    (hCap : CapAtLeast
      (stepCap st.cap st.prevTerm st.prevInd backInst.pc (mpOf backInst.pc)) tgt) :
    allowsLoopHeader
      (stepCap st.cap st.prevTerm st.prevInd backInst.pc (mpOf backInst.pc)) tgt = true ∧
    tgt ∈ (scanStep mpOf st backInst).hdrs := by
  have hAllow : allowsLoopHeader
      (stepCap st.cap st.prevTerm st.prevInd backInst.pc (mpOf backInst.pc)) tgt = true := by
    cases hC : stepCap st.cap st.prevTerm st.prevInd backInst.pc (mpOf backInst.pc) with
    | unbounded => rfl
    | unreachable => simp [hC, CapAtLeast] at hCap
    | bounded c =>
      simp only [hC, CapAtLeast] at hCap
      simp only [allowsLoopHeader]
      exact decide_eq_true hCap
  refine ⟨hAllow, ?_⟩
  simp only [scanStep, hTgt, hAllow, decide_eq_true hPos, decide_eq_true hBack,
             Bool.and_self, ↓reduceIte]
  cases hMem : st.hdrs.contains tgt with
  | true =>
    simp only [↓reduceIte]
    exact List.mem_of_elem_eq_true hMem
  | false =>
    simp

/-- **Theorem 1b2 (`main_path_backedge_is_loop_header`)**:
    Any backward branch on the main fall-through path (starting from `.unbounded`,
    no intervening unconditional terminators) is ALWAYS classified as a loop header. -/
theorem main_path_backedge_is_loop_header
    (mpOf : Nat → Option Nat) (body : List DecInst) (backInst : DecInst) (tgt : Nat)
    (hBody : ∀ inst ∈ body, inst.term = .fallthrough)
    (hTgt : backInst.branchTgt = some tgt)
    (hPos : 0 < tgt)
    (hBack : tgt < backInst.pc) :
    let init : ScanState := { hdrs := [], cap := .unbounded, prevTerm := false, prevInd := false }
    let stFinal := (body ++ [backInst]).foldl (scanStep mpOf) init
    tgt ∈ stFinal.hdrs := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  let init : ScanState := { hdrs := [], cap := .unbounded, prevTerm := false, prevInd := false }
  have hInv := scan_fallthrough_preserves_at_least mpOf tgt body init rfl trivial hBody
  dsimp only at hInv
  have hStepCap : CapAtLeast
      (stepCap (body.foldl (scanStep mpOf) init).cap
        (body.foldl (scanStep mpOf) init).prevTerm
        (body.foldl (scanStep mpOf) init).prevInd
        backInst.pc (mpOf backInst.pc)) tgt := by
    rw [hInv.1]
    exact stepCap_at_least_preserved _ _ backInst.pc tgt (mpOf backInst.pc) hInv.2
  exact (reachable_backedge_is_loop_header mpOf _ backInst tgt hTgt hPos hBack hStepCap).2

/-- **Theorem 1b3 (`nested_inner_loop_in_detached_else_is_loop_header`)**:
    Even inside a detached `else` block (entered immediately after an unconditional
    terminator, `st0.prevTerm = true`, `st0.prevInd = false`, with bounded `cap`),
    a nested inner loop whose header `innerHdr` has a back-edge from `innerBack`
    (`innerBack.pc >= innerHdr.pc`, hence `maxPred innerHdr.pc = some m` with
    `m >= innerHdr.pc`) immediately promotes `cap` to `.unbounded` at `innerHdr`
    and classifies `innerHdr.pc` as a loop header when reaching `innerBack`! -/
theorem nested_inner_loop_in_detached_else_is_loop_header
    (mpOf : Nat → Option Nat) (st0 : ScanState)
    (innerHdr : DecInst) (innerBody : List DecInst) (innerBack : DecInst)
    (hHdrFall : innerHdr.term = .fallthrough)
    (hHdrPos : 0 < innerHdr.pc)
    (hHdrMp : ∃ m, mpOf innerHdr.pc = some m ∧ m >= innerHdr.pc)
    (hBody : ∀ inst ∈ innerBody, inst.term = .fallthrough)
    (hBackTgt : innerBack.branchTgt = some innerHdr.pc)
    (hBackGt : innerHdr.pc < innerBack.pc) :
    let stFinal := (innerHdr :: (innerBody ++ [innerBack])).foldl (scanStep mpOf) st0
    innerHdr.pc ∈ stFinal.hdrs := by
  simp only [List.foldl_cons, List.foldl_append, List.foldl_nil]
  rcases hHdrMp with ⟨m, hMpEq, hMpGe⟩
  have hHdrCap : (scanStep mpOf st0 innerHdr).cap = .unbounded := by
    simp only [scanStep, hMpEq, stepCap]
    cases st0.prevTerm with
    | true =>
      simp [hMpGe]
    | false =>
      cases st0.cap with
      | unbounded => rfl
      | unreachable => simp [hMpGe]
      | bounded c => simp [hMpGe]
  have hHdrPrev : (scanStep mpOf st0 innerHdr).prevTerm = false := by
    simp [scanStep, hHdrFall, TermKind.isUncond]
  have hAtLeast0 : CapAtLeast (scanStep mpOf st0 innerHdr).cap innerHdr.pc := by
    rw [hHdrCap]; trivial
  have hInv := scan_fallthrough_preserves_at_least mpOf innerHdr.pc innerBody
    (scanStep mpOf st0 innerHdr) hHdrPrev hAtLeast0 hBody
  dsimp only at hInv
  have hStepCap : CapAtLeast
      (stepCap (innerBody.foldl (scanStep mpOf) (scanStep mpOf st0 innerHdr)).cap
        (innerBody.foldl (scanStep mpOf) (scanStep mpOf st0 innerHdr)).prevTerm
        (innerBody.foldl (scanStep mpOf) (scanStep mpOf st0 innerHdr)).prevInd
        innerBack.pc (mpOf innerBack.pc)) innerHdr.pc := by
    rw [hInv.1]
    exact stepCap_at_least_preserved _ _ innerBack.pc innerHdr.pc (mpOf innerBack.pc) hInv.2
  exact (reachable_backedge_is_loop_header mpOf _ innerBack innerHdr.pc
    hBackTgt hHdrPos hBackGt hStepCap).2

/--
info: 'ZedVerify.X64AbiColdSound.cold_stub_not_loop_header' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.cold_stub_not_loop_header

/--
info: 'ZedVerify.X64AbiColdSound.reachable_backedge_is_loop_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.reachable_backedge_is_loop_header

/--
info: 'ZedVerify.X64AbiColdSound.main_path_backedge_is_loop_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.main_path_backedge_is_loop_header

/--
info: 'ZedVerify.X64AbiColdSound.nested_inner_loop_in_detached_else_is_loop_header' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.nested_inner_loop_in_detached_else_is_loop_header

/-- **Negative Control 1 (`neg_naive_backward_branch_misclassifies_cold_stub`)**:
    Concrete decoded function stream containing:
    - Real outer hot loop header at `pc = 4` (back-edge at `pc = 16 -> 4`);
    - Forward overflow guard at `pc = 8 -> 30` jumping to an out-of-line cold stub
      placed after `ret` (`pc = 20`);
    - Cold stub at `pc = 30..34` with backward resume jump `pc = 34 -> 12` (where `8 < 12`);
    - Detached `else` block at `pc = 40..48` (entered from `pc = 2 -> 40`) containing
      a real nested inner loop with header `pc = 44` and back-edge `pc = 48 -> 44`.
    Proves:
    1. The naive pre-`9f9c843e` detector spuriously includes cold-stub resume target `12`;
    2. The `9f9c843e` `findLoopHeaders` excludes `12` while keeping BOTH real loop
       headers (`4` and nested `44`)! -/
theorem neg_naive_backward_branch_misclassifies_cold_stub :
    let stream : List DecInst := [
      { pc := 0,  term := .fallthrough,  branchTgt := none },
      { pc := 2,  term := .fallthrough,  branchTgt := some 40 },  -- forward branch to detached else
      { pc := 4,  term := .fallthrough,  branchTgt := none },     -- real outer loop header
      { pc := 8,  term := .fallthrough,  branchTgt := some 30 },  -- overflow guard to cold stub
      { pc := 12, term := .fallthrough,  branchTgt := none },     -- cold-stub resume target (NOT a loop!)
      { pc := 16, term := .fallthrough,  branchTgt := some 4 },   -- real outer loop back-edge
      { pc := 20, term := .uncondDirect, branchTgt := none },     -- ret
      { pc := 30, term := .fallthrough,  branchTgt := none },     -- cold stub entry (pred = 8 < 12)
      { pc := 34, term := .uncondDirect, branchTgt := some 12 },  -- cold stub resume jump
      { pc := 40, term := .fallthrough,  branchTgt := none },     -- detached else entry (pred = 2)
      { pc := 44, term := .fallthrough,  branchTgt := none },     -- real nested inner loop header
      { pc := 48, term := .fallthrough,  branchTgt := some 44 },  -- real nested inner loop back-edge
      { pc := 52, term := .uncondDirect, branchTgt := none }      -- ret
    ]
    naiveFindLoopHeaders stream = [4, 12, 44] ∧
    findLoopHeaders stream = [4, 44] ∧
    12 ∈ naiveFindLoopHeaders stream ∧
    12 ∉ findLoopHeaders stream := by
  decide

/--
info: 'ZedVerify.X64AbiColdSound.neg_naive_backward_branch_misclassifies_cold_stub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.neg_naive_backward_branch_misclassifies_cold_stub


/-! ============================================================================
    Part 2: Basic-Block Dependency-DAG Reordering Soundness
    ============================================================================ -/

/-- Small register-file + addressable memory machine state for basic-block scheduling. -/
structure MachState where
  regs : Nat → Int
  mem  : Nat → Int

/-- Functional update on a `Nat → Int` map. -/
def updateMap (f : Nat → Int) (k : Nat) (v : Int) : Nat → Int :=
  fun x => if x == k then v else f x

/-- Helper: reading a key `r ≠ k` after `updateMap f k v` returns `f r`. -/
private theorem updateMap_ne (f : Nat → Int) (k r : Nat) (v : Int) (hNe : r ≠ k) :
    updateMap f k v r = f r := by
  simp [updateMap, beq_false_of_ne hNe]

/-- Non-branch x86-64 basic-block instructions over registers and static memory slots. -/
inductive BbInst where
  | movRR  (dst src : Nat)
  | movImm (dst : Nat) (imm : Int)
  | addRR  (dst src : Nat)
  | subRR  (dst src : Nat)
  | mulRR  (dst src : Nat)
  | load   (dst slot : Nat)
  | store  (slot src : Nat)
  | nop
  deriving DecidableEq, Repr

/-- Register read set of a basic-block instruction. -/
def BbInst.readRegs : BbInst → List Nat
  | .movRR _ src => [src]
  | .movImm _ _  => []
  | .addRR dst src => [dst, src]
  | .subRR dst src => [dst, src]
  | .mulRR dst src => [dst, src]
  | .load _ _    => []
  | .store _ src => [src]
  | .nop         => []

/-- Register write set of a basic-block instruction. -/
def BbInst.writeRegs : BbInst → List Nat
  | .movRR dst _ => [dst]
  | .movImm dst _ => [dst]
  | .addRR dst _ => [dst]
  | .subRR dst _ => [dst]
  | .mulRR dst _ => [dst]
  | .load dst _  => [dst]
  | .store _ _   => []
  | .nop         => []

/-- Memory-slot read set of a basic-block instruction. -/
def BbInst.readMem : BbInst → List Nat
  | .load _ slot => [slot]
  | _            => []

/-- Memory-slot write set of a basic-block instruction. -/
def BbInst.writeMem : BbInst → List Nat
  | .store slot _ => [slot]
  | _             => []

/-- Disjointness of two resource sets. -/
def SetsDisjoint (xs ys : List Nat) : Prop :=
  ∀ x, x ∈ xs → x ∉ ys

/-- Two instructions have no Read-After-Write (RAW), Write-After-Read (WAR),
    or Write-After-Write (WAW) hazard on either registers or memory. -/
def Independent (i1 i2 : BbInst) : Prop :=
  -- No RAW: i1 writes nothing that i2 reads
  SetsDisjoint i1.writeRegs i2.readRegs ∧
  SetsDisjoint i1.writeMem i2.readMem ∧
  -- No WAR: i2 writes nothing that i1 reads
  SetsDisjoint i1.readRegs i2.writeRegs ∧
  SetsDisjoint i1.readMem i2.writeMem ∧
  -- No WAW: i1 and i2 write disjoint registers and memory slots
  SetsDisjoint i1.writeRegs i2.writeRegs ∧
  SetsDisjoint i1.writeMem i2.writeMem

/-- Single-instruction operational semantics on `MachState`. -/
def evalBbInst (st : MachState) : BbInst → MachState
  | .movRR dst src => { st with regs := updateMap st.regs dst (st.regs src) }
  | .movImm dst imm => { st with regs := updateMap st.regs dst imm }
  | .addRR dst src => { st with regs := updateMap st.regs dst (st.regs dst + st.regs src) }
  | .subRR dst src => { st with regs := updateMap st.regs dst (st.regs dst - st.regs src) }
  | .mulRR dst src => { st with regs := updateMap st.regs dst (st.regs dst * st.regs src) }
  | .load dst slot => { st with regs := updateMap st.regs dst (st.mem slot) }
  | .store slot src => { st with mem := updateMap st.mem slot (st.regs src) }
  | .nop => st

/-- Basic-block operational semantics (sequential left-to-right execution). -/
def evalBb (st : MachState) (bb : List BbInst) : MachState :=
  bb.foldl evalBbInst st

/-- Frame lemma (registers): `evalBbInst st i` leaves every register outside `i.writeRegs` unchanged. -/
private theorem evalBbInst_regs_outside (i : BbInst) (st : MachState) (r : Nat)
    (hNotW : r ∉ i.writeRegs) :
    (evalBbInst st i).regs r = st.regs r := by
  cases i <;> simp only [BbInst.writeRegs, evalBbInst] at hNotW ⊢
  · exact updateMap_ne _ _ _ _ (by simpa using hNotW)
  · exact updateMap_ne _ _ _ _ (by simpa using hNotW)
  · exact updateMap_ne _ _ _ _ (by simpa using hNotW)
  · exact updateMap_ne _ _ _ _ (by simpa using hNotW)
  · exact updateMap_ne _ _ _ _ (by simpa using hNotW)
  · exact updateMap_ne _ _ _ _ (by simpa using hNotW)

/-- Frame lemma (memory): `evalBbInst st i` leaves every memory slot outside `i.writeMem` unchanged. -/
private theorem evalBbInst_mem_outside (i : BbInst) (st : MachState) (a : Nat)
    (hNotW : a ∉ i.writeMem) :
    (evalBbInst st i).mem a = st.mem a := by
  cases i <;> simp only [BbInst.writeMem, evalBbInst] at hNotW ⊢
  exact updateMap_ne _ _ _ _ (by simpa using hNotW)

/-- Read-set congruence (registers): if `s1` and `s2` agree on `i.readRegs` and `i.readMem`,
    then `evalBbInst s1 i` and `evalBbInst s2 i` write the exact same value to every `r ∈ i.writeRegs`. -/
private theorem evalBbInst_regs_write_congr (i : BbInst) (s1 s2 : MachState)
    (hR : ∀ r ∈ i.readRegs, s1.regs r = s2.regs r)
    (hM : ∀ a ∈ i.readMem, s1.mem a = s2.mem a)
    (r : Nat) (hW : r ∈ i.writeRegs) :
    (evalBbInst s1 i).regs r = (evalBbInst s2 i).regs r := by
  cases i with
  | movRR dst src =>
    simp only [BbInst.readRegs, BbInst.writeRegs, evalBbInst] at hR hW ⊢
    have hEq : r = dst := by simpa using hW
    subst hEq
    simp only [updateMap, beq_self_eq_true, ↓reduceIte]
    exact hR src (by simp)
  | movImm dst imm =>
    simp only [BbInst.writeRegs, evalBbInst] at hW ⊢
    have hEq : r = dst := by simpa using hW
    subst hEq
    simp only [updateMap, beq_self_eq_true, ↓reduceIte]
  | addRR dst src =>
    simp only [BbInst.readRegs, BbInst.writeRegs, evalBbInst] at hR hW ⊢
    have hEq : r = dst := by simpa using hW
    subst hEq
    simp only [updateMap, beq_self_eq_true, ↓reduceIte]
    rw [hR r (by simp), hR src (by simp)]
  | subRR dst src =>
    simp only [BbInst.readRegs, BbInst.writeRegs, evalBbInst] at hR hW ⊢
    have hEq : r = dst := by simpa using hW
    subst hEq
    simp only [updateMap, beq_self_eq_true, ↓reduceIte]
    rw [hR r (by simp), hR src (by simp)]
  | mulRR dst src =>
    simp only [BbInst.readRegs, BbInst.writeRegs, evalBbInst] at hR hW ⊢
    have hEq : r = dst := by simpa using hW
    subst hEq
    simp only [updateMap, beq_self_eq_true, ↓reduceIte]
    rw [hR r (by simp), hR src (by simp)]
  | load dst slot =>
    simp only [BbInst.readMem, BbInst.writeRegs, evalBbInst] at hM hW ⊢
    have hEq : r = dst := by simpa using hW
    subst hEq
    simp only [updateMap, beq_self_eq_true, ↓reduceIte]
    exact hM slot (by simp)
  | store _ _ => simp [BbInst.writeRegs] at hW
  | nop => simp [BbInst.writeRegs] at hW

/-- Read-set congruence (memory): if `s1` and `s2` agree on `i.readRegs` and `i.readMem`,
    then `evalBbInst s1 i` and `evalBbInst s2 i` write the exact same value to every `a ∈ i.writeMem`. -/
private theorem evalBbInst_mem_write_congr (i : BbInst) (s1 s2 : MachState)
    (hR : ∀ r ∈ i.readRegs, s1.regs r = s2.regs r)
    (hM : ∀ a ∈ i.readMem, s1.mem a = s2.mem a)
    (a : Nat) (hW : a ∈ i.writeMem) :
    (evalBbInst s1 i).mem a = (evalBbInst s2 i).mem a := by
  cases i with
  | store slot src =>
    simp only [BbInst.readRegs, BbInst.writeMem, evalBbInst] at hR hW ⊢
    have hEq : a = slot := by simpa using hW
    subst hEq
    simp only [updateMap, beq_self_eq_true, ↓reduceIte]
    exact hR src (by simp)
  | movRR _ _ => simp [BbInst.writeMem] at hW
  | movImm _ _ => simp [BbInst.writeMem] at hW
  | addRR _ _ => simp [BbInst.writeMem] at hW
  | subRR _ _ => simp [BbInst.writeMem] at hW
  | mulRR _ _ => simp [BbInst.writeMem] at hW
  | load _ _ => simp [BbInst.writeMem] at hW
  | nop => simp [BbInst.writeMem] at hW

/-- **Theorem 2a (`independent_inst_swap_sound`)**:
    Swapping any two adjacent non-branch instructions `i1, i2` with disjoint RAW,
    WAR, and WAW register and memory sets produces the exact same `MachState`! -/
theorem independent_inst_swap_sound (i1 i2 : BbInst) (hInd : Independent i1 i2)
    (st : MachState) :
    evalBbInst (evalBbInst st i1) i2 = evalBbInst (evalBbInst st i2) i1 := by
  rcases hInd with ⟨hRawR, hRawM, hWarR, hWarM, hWawR, hWawM⟩
  have hAgreeI2R : ∀ r ∈ i2.readRegs, (evalBbInst st i1).regs r = st.regs r := by
    intro r hr
    exact evalBbInst_regs_outside i1 st r (fun hw => hRawR r hw hr)
  have hAgreeI2M : ∀ a ∈ i2.readMem, (evalBbInst st i1).mem a = st.mem a := by
    intro a ha
    exact evalBbInst_mem_outside i1 st a (fun hw => hRawM a hw ha)
  have hAgreeI1R : ∀ r ∈ i1.readRegs, (evalBbInst st i2).regs r = st.regs r := by
    intro r hr
    exact evalBbInst_regs_outside i2 st r (fun hw => hWarR r hr hw)
  have hAgreeI1M : ∀ a ∈ i1.readMem, (evalBbInst st i2).mem a = st.mem a := by
    intro a ha
    exact evalBbInst_mem_outside i2 st a (fun hw => hWarM a ha hw)
  have hRegsEq : (evalBbInst (evalBbInst st i1) i2).regs =
                 (evalBbInst (evalBbInst st i2) i1).regs := by
    funext r
    by_cases hw2 : r ∈ i2.writeRegs
    · have hNotW1 : r ∉ i1.writeRegs := fun hw1 => hWawR r hw1 hw2
      rw [evalBbInst_regs_write_congr i2 _ st hAgreeI2R hAgreeI2M r hw2]
      rw [evalBbInst_regs_outside i1 _ r hNotW1]
    · rw [evalBbInst_regs_outside i2 _ r hw2]
      by_cases hw1 : r ∈ i1.writeRegs
      · rw [evalBbInst_regs_write_congr i1 _ st hAgreeI1R hAgreeI1M r hw1]
      · rw [evalBbInst_regs_outside i1 _ r hw1, evalBbInst_regs_outside i1 _ r hw1,
            evalBbInst_regs_outside i2 _ r hw2]
  have hMemEq : (evalBbInst (evalBbInst st i1) i2).mem =
                (evalBbInst (evalBbInst st i2) i1).mem := by
    funext a
    by_cases hw2 : a ∈ i2.writeMem
    · have hNotW1 : a ∉ i1.writeMem := fun hw1 => hWawM a hw1 hw2
      rw [evalBbInst_mem_write_congr i2 _ st hAgreeI2R hAgreeI2M a hw2]
      rw [evalBbInst_mem_outside i1 _ a hNotW1]
    · rw [evalBbInst_mem_outside i2 _ a hw2]
      by_cases hw1 : a ∈ i1.writeMem
      · rw [evalBbInst_mem_write_congr i1 _ st hAgreeI1R hAgreeI1M a hw1]
      · rw [evalBbInst_mem_outside i1 _ a hw1, evalBbInst_mem_outside i1 _ a hw1,
            evalBbInst_mem_outside i2 _ a hw2]
  cases hL : evalBbInst (evalBbInst st i1) i2 with | mk regsL memL =>
  cases hR : evalBbInst (evalBbInst st i2) i1 with | mk regsR memR =>
  rw [hL, hR] at hRegsEq hMemEq
  simp only [MachState.mk.injEq]
  exact ⟨hRegsEq, hMemEq⟩

/-- **Theorem 2b (`bb_adjacent_swap_sound`)**:
    Swapping two adjacent independent instructions anywhere inside a basic block
    `pre ++ [i1, i2] ++ post` yields the exact same final `MachState`. -/
theorem bb_adjacent_swap_sound (pre post : List BbInst) (i1 i2 : BbInst)
    (hInd : Independent i1 i2) (st : MachState) :
    evalBb st (pre ++ [i1, i2] ++ post) = evalBb st (pre ++ [i2, i1] ++ post) := by
  simp only [evalBb, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [independent_inst_swap_sound i1 i2 hInd]

/-- Inductive relation capturing any basic-block schedule reachable by zero or more
    valid adjacent independent instruction swaps (e.g. any topological sort of the
    basic-block dependency DAG). -/
inductive ValidSchedule : List BbInst → List BbInst → Prop where
  | refl (bb : List BbInst) : ValidSchedule bb bb
  | swap (pre post : List BbInst) (i1 i2 : BbInst) (hInd : Independent i1 i2) :
      ValidSchedule (pre ++ [i1, i2] ++ post) (pre ++ [i2, i1] ++ post)
  | trans {b1 b2 b3 : List BbInst} :
      ValidSchedule b1 b2 → ValidSchedule b2 b3 → ValidSchedule b1 b3

/-- **Theorem 2c (`bb_dag_schedule_sound`)**:
    Every basic-block schedule obtained by any finite sequence of valid adjacent
    independent swaps preserves the exact final `MachState`. -/
theorem bb_dag_schedule_sound {b1 b2 : List BbInst} (hSched : ValidSchedule b1 b2)
    (st : MachState) :
    evalBb st b1 = evalBb st b2 := by
  induction hSched with
  | refl _ => rfl
  | swap pre post i1 i2 hInd => exact bb_adjacent_swap_sound pre post i1 i2 hInd st
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/--
info: 'ZedVerify.X64AbiColdSound.independent_inst_swap_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.independent_inst_swap_sound

/--
info: 'ZedVerify.X64AbiColdSound.bb_adjacent_swap_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.bb_adjacent_swap_sound

/--
info: 'ZedVerify.X64AbiColdSound.bb_dag_schedule_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.bb_dag_schedule_sound

/-- **Negative Control 2a (`neg_raw_swap_diverges`)**:
    Swapping two RAW-dependent instructions (`r0 := 5; r1 := r1 + r0`) violates
    `Independent` and diverges on `r1` (`15 ≠ 10`)! -/
theorem neg_raw_swap_diverges :
    let i1 := BbInst.movImm 0 5
    let i2 := BbInst.addRR 1 0
    let st0 : MachState := { regs := updateMap (fun _ => 0) 1 10, mem := fun _ => 0 }
    ¬ Independent i1 i2 ∧
    (evalBb st0 [i1, i2]).regs 1 = 15 ∧
    (evalBb st0 [i2, i1]).regs 1 = 10 ∧
    (evalBb st0 [i1, i2]).regs 1 ≠ (evalBb st0 [i2, i1]).regs 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hInd
    exact hInd.1 0 (by simp [BbInst.writeRegs]) (by simp [BbInst.readRegs])
  · decide
  · decide
  · decide

/-- **Negative Control 2b (`neg_waw_swap_diverges`)**:
    Swapping two WAW-dependent instructions (`r0 := 5; r0 := 9`) violates
    `Independent` and diverges on `r0` (`9 ≠ 5`)! -/
theorem neg_waw_swap_diverges :
    let i1 := BbInst.movImm 0 5
    let i2 := BbInst.movImm 0 9
    let st0 : MachState := { regs := fun _ => 0, mem := fun _ => 0 }
    ¬ Independent i1 i2 ∧
    (evalBb st0 [i1, i2]).regs 0 = 9 ∧
    (evalBb st0 [i2, i1]).regs 0 = 5 ∧
    (evalBb st0 [i1, i2]).regs 0 ≠ (evalBb st0 [i2, i1]).regs 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hInd
    exact hInd.2.2.2.2.1 0 (by simp [BbInst.writeRegs]) (by simp [BbInst.writeRegs])
  · decide
  · decide
  · decide

/--
info: 'ZedVerify.X64AbiColdSound.neg_raw_swap_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.neg_raw_swap_diverges

/--
info: 'ZedVerify.X64AbiColdSound.neg_waw_swap_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.neg_waw_swap_diverges


/-! ============================================================================
    Part 3: SysV x86-64 Stack 16-Byte Alignment & Callee-Saved Preservation
    ============================================================================ -/

/-- Architectural x86-64 machine state for SysV ABI prologue/epilogue verification:
    - `rsp` : 64-bit stack pointer (modeled as `Int` for exact byte-address arithmetic)
    - `rbp` : 64-bit frame pointer
    - `regs`: general-purpose register file (indexed by register ID `0..15`)
    - `stack`: byte-addressed stack memory (`Int → Int`, storing 8-byte slots at `rsp`) -/
structure AbiState where
  rsp   : Int
  rbp   : Int
  regs  : Nat → Int
  stack : Int → Int

/-- Functional update on byte-addressed stack memory. -/
def writeStack (m : Int → Int) (addr val : Int) : Int → Int :=
  fun a => if a == addr then val else m a

/-- `push rbp` (`rsp -= 8; [rsp] := rbp`). -/
def execPushRbp (st : AbiState) : AbiState :=
  let rsp' := st.rsp - 8
  { st with rsp := rsp', stack := writeStack st.stack rsp' st.rbp }

/-- `mov rbp, rsp`. -/
def execMovRbpRsp (st : AbiState) : AbiState :=
  { st with rbp := st.rsp }

/-- `pop rbp` (`rbp := [rsp]; rsp += 8`). -/
def execPopRbp (st : AbiState) : AbiState :=
  { st with rbp := st.stack st.rsp, rsp := st.rsp + 8 }

/-- `push reg` (`rsp -= 8; [rsp] := regs reg`). -/
def execPushReg (st : AbiState) (r : Nat) : AbiState :=
  let rsp' := st.rsp - 8
  { st with rsp := rsp', stack := writeStack st.stack rsp' (st.regs r) }

/-- `pop reg` (`regs reg := [rsp]; rsp += 8`). -/
def execPopReg (st : AbiState) (r : Nat) : AbiState :=
  { st with regs := updateMap st.regs r (st.stack st.rsp), rsp := st.rsp + 8 }

/-- `sub rsp, frame`. -/
def execSubRsp (st : AbiState) (frame : Nat) : AbiState :=
  { st with rsp := st.rsp - (frame : Int) }

/-- `add rsp, frame`. -/
def execAddRsp (st : AbiState) (frame : Nat) : AbiState :=
  { st with rsp := st.rsp + (frame : Int) }

/-- Pushes a list of callee-saved registers in order `c_0, c_1, ..., c_{k-1}`. -/
def execPushRegs (st : AbiState) (calleeRegs : List Nat) : AbiState :=
  calleeRegs.foldl execPushReg st

/-- Pops a list of callee-saved registers in order. -/
def execPopRegs (st : AbiState) (calleeRegs : List Nat) : AbiState :=
  calleeRegs.foldl execPopReg st

/-- Fixed-frame SysV x86-64 prologue matching `emit_prologue_opt(frameless := false)`
    in `zed/backend/x64_full/lower_abi.zed`:
    `push rbp; mov rbp, rsp; push c_0..c_{k-1}; sub rsp, frame`. -/
def execPrologue (st : AbiState) (calleeRegs : List Nat) (frame : Nat) : AbiState :=
  execSubRsp (execPushRegs (execMovRbpRsp (execPushRbp st)) calleeRegs) frame

/-- Matching fixed-frame SysV x86-64 epilogue:
    `add rsp, frame; pop c_{k-1}..c_0; pop rbp`. -/
def execEpilogue (st : AbiState) (calleeRegs : List Nat) (frame : Nat) : AbiState :=
  execPopRbp (execPopRegs (execAddRsp st frame) calleeRegs.reverse)

/-- Folding helper for `execPushRegs` on `r :: rs`. -/
private theorem execPushRegs_cons (st : AbiState) (r : Nat) (rs : List Nat) :
    execPushRegs st (r :: rs) = execPushRegs (execPushReg st r) rs := rfl

/-- Folding helper for `execPopRegs` on `(r :: rs).reverse`. -/
private theorem execPopRegs_reverse_cons (st : AbiState) (r : Nat) (rs : List Nat) :
    execPopRegs st (r :: rs).reverse = execPopReg (execPopRegs st rs.reverse) r := by
  simp [execPopRegs, List.reverse_cons]

/-- Helper: `execPushRegs` decrements `rsp` by `8 * calleeRegs.length`. -/
private theorem execPushRegs_rsp (calleeRegs : List Nat) :
    ∀ st : AbiState, (execPushRegs st calleeRegs).rsp = st.rsp - 8 * (calleeRegs.length : Int) := by
  induction calleeRegs with
  | nil => intro st; simp [execPushRegs]
  | cons r rs ih =>
    intro st
    rw [execPushRegs_cons, ih (execPushReg st r)]
    simp only [execPushReg, List.length_cons]
    omega

/-- Exact `rsp` after `execPrologue`: `st.rsp - ((k + 1) * 8 + frame)`. -/
theorem execPrologue_rsp (st : AbiState) (calleeRegs : List Nat) (frame : Nat) :
    (execPrologue st calleeRegs frame).rsp =
      st.rsp - (((calleeRegs.length + 1) * 8 + frame : Nat) : Int) := by
  simp only [execPrologue, execSubRsp, execMovRbpRsp, execPushRbp]
  rw [execPushRegs_rsp]
  push_cast
  omega

/-- **Theorem 3a (`sysv_framed_prologue_call_align16`)**:
    Under SysV AMD64 calling convention, `call` pushes an 8-byte return address onto a
    16-byte-aligned caller stack, so at function entry `st.rsp % 16 = 8`.
    After `push rbp; mov rbp, rsp; push k callee regs; sub rsp, frame`, every `call`
    site inside the fixed frame observes `rsp % 16 = 0` whenever `(k * 8 + frame) % 16 = 0`
    (which is identically the invariant enforced by `regalloc.zed`:
    `sub_rsp = aligned_total - k * 8` where `aligned_total % 16 = 0`)! -/
theorem sysv_framed_prologue_call_align16
    (st : AbiState) (calleeRegs : List Nat) (frame : Nat)
    (hEntryAlign : st.rsp % 16 = 8)
    (hFrameAlign : (calleeRegs.length * 8 + frame) % 16 = 0) :
    (execPrologue st calleeRegs frame).rsp % 16 = 0 := by
  rw [execPrologue_rsp]
  omega

/-- **Theorem 3b (`sysv_base_aligned_prologue_align16`)**:
    From any 16-byte-aligned stack base (`st.rsp % 16 = 0`), executing
    `push rbp; mov rbp, rsp; push k callee regs; sub rsp, frame` preserves
    `rsp % 16 = 0` whenever `((k + 1) * 8 + frame) % 16 = 0`!
    Equivalently, for a frameless function entered via `call` (`st.rsp % 16 = 8`),
    `push k callee regs; sub rsp, frame` achieves `rsp % 16 = 0` iff
    `((k + 1) * 8 + frame) % 16 = 0`. -/
theorem sysv_base_aligned_prologue_align16
    (st : AbiState) (calleeRegs : List Nat) (frame : Nat)
    (hBaseAlign : st.rsp % 16 = 0)
    (hTotalAlign : ((calleeRegs.length + 1) * 8 + frame) % 16 = 0) :
    (execPrologue st calleeRegs frame).rsp % 16 = 0 := by
  rw [execPrologue_rsp]
  omega

/-- Helper: `execPushRegs` never modifies any stack slot at address `a ≥ st.rsp`. -/
private theorem execPushRegs_stack_above (calleeRegs : List Nat) :
    ∀ (st : AbiState) (a : Int), st.rsp ≤ a →
      (execPushRegs st calleeRegs).stack a = st.stack a := by
  induction calleeRegs with
  | nil => intro st a _; rfl
  | cons r rs ih =>
    intro st a hGe
    rw [execPushRegs_cons, ih (execPushReg st r) a (by simp [execPushReg]; omega)]
    simp only [execPushReg, writeStack]
    have hNe : (a == st.rsp - 8) = false := beq_false_of_ne (by omega)
    simp [hNe]

/-- Helper: `execPopRegs` never modifies stack memory. -/
private theorem execPopRegs_stack (regs : List Nat) :
    ∀ st : AbiState, (execPopRegs st regs).stack = st.stack := by
  induction regs with
  | nil => intro st; rfl
  | cons r rs ih =>
    intro st
    simp only [execPopRegs, List.foldl_cons]
    exact ih (execPopReg st r)

/-- Core LIFO restoration lemma: if `stPushed = execPushRegs st0 calleeRegs`, and
    `stAfterBody` has the same `rsp` as `stPushed` and agrees with `stPushed.stack` on
    every saved-register slot `[stPushed.rsp, st0.rsp)`, then popping `calleeRegs.reverse`
    restores `rsp = st0.rsp` and restores EVERY register `r ∈ calleeRegs` to `st0.regs r`
    (assuming `calleeRegs` has no duplicates)! -/
private theorem push_then_body_then_pop_restores
    (calleeRegs : List Nat) :
    ∀ (st0 stAfter : AbiState),
      calleeRegs.Nodup →
      stAfter.rsp = (execPushRegs st0 calleeRegs).rsp →
      (∀ a : Int, (execPushRegs st0 calleeRegs).rsp ≤ a → a < st0.rsp →
        stAfter.stack a = (execPushRegs st0 calleeRegs).stack a) →
      (execPopRegs stAfter calleeRegs.reverse).rsp = st0.rsp ∧
      (∀ r ∈ calleeRegs, (execPopRegs stAfter calleeRegs.reverse).regs r = st0.regs r) := by
  induction calleeRegs with
  | nil =>
    intro st0 stAfter _ hRsp _
    simp only [List.reverse_nil, execPopRegs, List.foldl_nil, execPushRegs] at hRsp ⊢
    exact ⟨hRsp, fun _ h => nomatch h⟩
  | cons r rs ih =>
    intro st0 stAfter hNodup hRsp hStackEq
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotInRs, hNodupRs⟩
    let st1 := execPushReg st0 r
    have hRsp1 : stAfter.rsp = (execPushRegs st1 rs).rsp := by
      simpa [execPushRegs_cons, st1] using hRsp
    have hStack1 : ∀ a : Int, (execPushRegs st1 rs).rsp ≤ a → a < st1.rsp →
        stAfter.stack a = (execPushRegs st1 rs).stack a := by
      intro a hLo hHi
      have hHi0 : a < st0.rsp := by simp [st1, execPushReg] at hHi; omega
      simpa [execPushRegs_cons, st1] using hStackEq a (by
        simpa [execPushRegs_cons, st1] using hLo) hHi0
    have hIh := ih st1 stAfter hNodupRs hRsp1 hStack1
    rw [execPopRegs_reverse_cons]
    have hPopRsp : (execPopRegs stAfter rs.reverse).rsp = st1.rsp := hIh.1
    have hPopStack : (execPopRegs stAfter rs.reverse).stack st1.rsp = st0.regs r := by
      rw [execPopRegs_stack]
      have hLo : (execPushRegs st0 (r :: rs)).rsp ≤ st1.rsp := by
        rw [execPushRegs_rsp]; simp [st1, execPushReg]; omega
      have hHi : st1.rsp < st0.rsp := by simp [st1, execPushReg]; omega
      rw [hStackEq st1.rsp hLo hHi]
      rw [execPushRegs_cons]
      change (execPushRegs st1 rs).stack st1.rsp = st0.regs r
      rw [execPushRegs_stack_above rs st1 st1.rsp (Int.le_refl _)]
      simp [st1, execPushReg, writeStack]
    constructor
    · -- rsp restoration
      simp only [execPopReg]
      rw [hPopRsp]
      simp only [st1, execPushReg]
      omega
    · -- callee-saved register restoration
      intro q hq
      cases List.mem_cons.mp hq with
      | inl hEq =>
        subst hEq
        simp only [execPopReg, updateMap, beq_self_eq_true, ↓reduceIte]
        rw [hPopRsp]
        exact hPopStack
      | inr hInRs =>
        have hNe : q ≠ r := fun h => hNotInRs (h ▸ hInRs)
        simp only [execPopReg]
        rw [updateMap_ne _ r q _ hNe]
        have hRegQ := hIh.2 q hInRs
        simpa [st1, execPushReg] using hRegQ

/-- **Theorem 3c (`sysv_prologue_epilogue_restores_callee_saved`)**:
    For any fixed-frame SysV x86-64 function with distinct callee-saved registers
    `calleeRegs` and frame size `frame`:
    Suppose after `execPrologue st0 calleeRegs frame`, an arbitrary function body
    executes (potentially clobbering ALL registers and modifying any local stack
    slot `< stAfterPrologue.rsp + frame`) and arrives at the epilogue with:
    1. `stBody.rsp = stAfterPrologue.rsp` (balanced stack discipline), and
    2. the saved-register + saved-`rbp` area `[stAfterPrologue.rsp + frame, st0.rsp)`
       untouched.
    Then `execEpilogue stBody calleeRegs frame` restores:
    - `final.rsp = st0.rsp`,
    - `final.rbp = st0.rbp`, and
    - `∀ r ∈ calleeRegs, final.regs r = st0.regs r`! -/
theorem sysv_prologue_epilogue_restores_callee_saved
    (st0 stBody : AbiState) (calleeRegs : List Nat) (frame : Nat)
    (hNodup : calleeRegs.Nodup)
    (hBodyRsp : stBody.rsp = (execPrologue st0 calleeRegs frame).rsp)
    (hSavedAreaIntact : ∀ a : Int,
      (execPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ a →
      a < st0.rsp →
      stBody.stack a = (execPrologue st0 calleeRegs frame).stack a) :
    let stFinal := execEpilogue stBody calleeRegs frame
    stFinal.rsp = st0.rsp ∧
    stFinal.rbp = st0.rbp ∧
    (∀ r ∈ calleeRegs, stFinal.regs r = st0.regs r) := by
  let stRbp := execMovRbpRsp (execPushRbp st0)
  let stAfterAdd := execAddRsp stBody frame
  have hAddRsp : stAfterAdd.rsp = (execPushRegs stRbp calleeRegs).rsp := by
    simp only [stAfterAdd, execAddRsp, hBodyRsp, execPrologue, execSubRsp, stRbp]
    omega
  have hAddStack : ∀ a : Int, (execPushRegs stRbp calleeRegs).rsp ≤ a → a < stRbp.rsp →
      stAfterAdd.stack a = (execPushRegs stRbp calleeRegs).stack a := by
    intro a hLo hHi
    have hLo' : (execPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ a := by
      simp only [execPrologue, execSubRsp, stRbp] at hLo ⊢; omega
    have hHi' : a < st0.rsp := by
      simp only [stRbp, execMovRbpRsp, execPushRbp] at hHi; omega
    simpa [stAfterAdd, execAddRsp, execPrologue, execSubRsp, stRbp] using
      hSavedAreaIntact a hLo' hHi'
  have hPopRegs := push_then_body_then_pop_restores calleeRegs stRbp stAfterAdd
    hNodup hAddRsp hAddStack
  have hRbpSlot : (execPopRegs stAfterAdd calleeRegs.reverse).stack stRbp.rsp = st0.rbp := by
    rw [execPopRegs_stack]
    have hLo : (execPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ stRbp.rsp := by
      rw [execPrologue_rsp]
      simp only [stRbp, execMovRbpRsp, execPushRbp]
      push_cast; omega
    have hHi : stRbp.rsp < st0.rsp := by
      simp [stRbp, execMovRbpRsp, execPushRbp]; omega
    have hEq := hSavedAreaIntact stRbp.rsp hLo hHi
    simp only [stAfterAdd, execAddRsp]
    rw [hEq]
    simp only [execPrologue, execSubRsp]
    rw [execPushRegs_stack_above calleeRegs stRbp stRbp.rsp (Int.le_refl _)]
    simp [stRbp, execMovRbpRsp, execPushRbp, writeStack]
  refine ⟨?_, ?_, ?_⟩
  · -- final.rsp = st0.rsp
    simp only [execEpilogue, execPopRbp]
    change (execPopRegs stAfterAdd calleeRegs.reverse).rsp + 8 = st0.rsp
    rw [hPopRegs.1]
    simp only [stRbp, execMovRbpRsp, execPushRbp]
    omega
  · -- final.rbp = st0.rbp
    simp only [execEpilogue, execPopRbp]
    change (execPopRegs stAfterAdd calleeRegs.reverse).stack
      (execPopRegs stAfterAdd calleeRegs.reverse).rsp = st0.rbp
    rw [hPopRegs.1]
    exact hRbpSlot
  · -- ∀ r ∈ calleeRegs, final.regs r = st0.regs r
    intro r hr
    simp only [execEpilogue, execPopRbp]
    change (execPopRegs stAfterAdd calleeRegs.reverse).regs r = st0.regs r
    have hR := hPopRegs.2 r hr
    simpa [stRbp, execMovRbpRsp, execPushRbp] using hR

/--
info: 'ZedVerify.X64AbiColdSound.execPrologue_rsp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.execPrologue_rsp

/--
info: 'ZedVerify.X64AbiColdSound.sysv_framed_prologue_call_align16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.sysv_framed_prologue_call_align16

/--
info: 'ZedVerify.X64AbiColdSound.sysv_base_aligned_prologue_align16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.sysv_base_aligned_prologue_align16

/--
info: 'ZedVerify.X64AbiColdSound.sysv_prologue_epilogue_restores_callee_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.sysv_prologue_epilogue_restores_callee_saved

/-- **Negative Control 3a (`neg_unaligned_frame_violates_call_align16`)**:
    With `k = 1` callee-saved register (`rbx = 3`) and `frame = 0` (`k * 8 + frame = 8 ≢ 0 mod 16`),
    a SysV `call`-entry stack (`rsp = 1000`, `1000 % 16 = 8`) becomes `rsp = 984` after the
    prologue, giving `984 % 16 = 8 ≠ 0` — violating SysV AMD64 16-byte alignment at `call` sites! -/
theorem neg_unaligned_frame_violates_call_align16 :
    let st0 : AbiState := { rsp := 1000, rbp := 2000, regs := fun _ => 0, stack := fun _ => 0 }
    let stAfter := execPrologue st0 [3] 0
    st0.rsp % 16 = 8 ∧
    stAfter.rsp = 984 ∧
    stAfter.rsp % 16 = 8 ∧
    stAfter.rsp % 16 ≠ 0 := by
  decide

/-- **Negative Control 3b (`neg_forward_pop_corrupts_callee_saved`)**:
    Popping 2 callee-saved registers `[3, 12]` (`rbx`, `r12`) in forward order instead of
    reverse LIFO order `[12, 3]` swaps their values (`rbx` gets `r12`'s entry value `222`
    instead of `111`), corrupting the caller's callee-saved registers! -/
theorem neg_forward_pop_corrupts_callee_saved :
    let initRegs := updateMap (updateMap (fun _ => 0) 3 111) 12 222
    let st0 : AbiState := { rsp := 1000, rbp := 2000, regs := initRegs, stack := fun _ => 0 }
    let stPro := execPrologue st0 [3, 12] 16
    let stBadEpi := execPopRbp (execPopRegs (execAddRsp stPro 16) [3, 12])
    st0.regs 3 = 111 ∧
    st0.regs 12 = 222 ∧
    stBadEpi.regs 3 = 222 ∧
    stBadEpi.regs 12 = 111 ∧
    stBadEpi.regs 3 ≠ st0.regs 3 := by
  decide

/--
info: 'ZedVerify.X64AbiColdSound.neg_unaligned_frame_violates_call_align16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.neg_unaligned_frame_violates_call_align16

/--
info: 'ZedVerify.X64AbiColdSound.neg_forward_pop_corrupts_callee_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64AbiColdSound.neg_forward_pop_corrupts_callee_saved

end ZedVerify.X64AbiColdSound
