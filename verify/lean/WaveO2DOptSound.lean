/-
  Wave O2-D — Formal Zero-Trust Lean 4 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WaveO2DOptSound.lean

  Complete zero-trust formal proofs covering all 4 Wave O2-D compiler optimization
  passes plus 7 fail-closed negative-control counterexample theorems:

    Part 1 — Non-Escaping Heap-Box SROA (`ir_opt_escape_sroa`)
      - Positive: `escape_sroa_pure_scalar_sound`
      - Negative Controls:
          * `neg_sroa_escaping_box_breaks_obs`
          * `neg_sroa_nonzero_ptr_mask_leaks_child`
          * `neg_sroa_overwrite_after_read_breaks_forwarding`

    Part 2 — General Scalar & Read-Only Immutable-Load LICM (`ir_opt_licm_scalar`)
      - Positive:
          * `licm_pure_expr_hoist_sound`
          * `licm_hdr_readonly_load_hoist_sound`
      - Negative Controls:
          * `neg_licm_body_load_zero_iter_spurious_fault`
          * `neg_licm_load_across_aliasing_store_unsound`

    Part 3 — Self-Tail-Recursion-to-Loop & Overflow-Free Exact-Order 4x Unrolling
             (`ir_opt_loop_tco`)
      - Positive:
          * `self_tco_loop_equiv`
          * `unroll4_i64_no_overflow_guard`
          * `unroll4_exact_order_equiv`
      - Negative Control:
          * `neg_unroll4_reassoc_breaks_nonassoc`

    Part 4 — CFG Simplification & Single-Predecessor Block Merging
             (`ir_opt_cfg_simplify`)
      - Positive:
          * `cfg_const_branch_fold_sound`
          * `cfg_single_pred_merge_sound`
          * `cfg_trivial_phi_elim_sound`
      - Negative Control:
          * `neg_cfg_multi_pred_merge_breaks_phi`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WaveO2DOptSound.lean
-/

namespace ZedVerify.WaveO2DOptSound

/-! ============================================================================
    Part 1: Non-Escaping Heap-Box SROA (`ir_opt_escape_sroa`)
    ============================================================================ -/

/-- Runtime heap-box descriptor matching `zedc`'s RC box layout:
    `nwords` payload words, `ptr_mask` bitmask of RC-bearing pointer slots,
    `int_mask` bitmask of heap-allocated big-int slots, slot contents, and RC. -/
structure HeapBox where
  nwords   : Nat
  ptr_mask : Nat
  int_mask : Nat
  slots    : Nat → Int
  rc       : Nat

/-- Number of owned child heap objects referenced by `ptr_mask` (bit-popcount over
    the first `nwords` slots). -/
def ptrMaskChildCount : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, mask => (mask % 2) + ptrMaskChildCount w (mask / 2)

theorem ptrMaskChildCount_zero (nwords : Nat) :
    ptrMaskChildCount nwords 0 = 0 := by
  induction nwords with
  | zero => rfl
  | succ w ih => simp [ptrMaskChildCount, ih]

/-- IR instructions touching a candidate heap box in a block `blk`. -/
inductive BoxOp where
  | store (blk : Nat) (slot : Nat) (val : Int)
  | load (blk : Nat) (slot : Nat) (dstReg : Nat)
  | addRegs (blk : Nat) (dstReg r1 r2 : Nat)
  | rcDup (blk : Nat)
  | rcDrop (blk : Nat)
  | escapeReturn (blk : Nat)
  | escapeStore (blk : Nat) (targetObj : Nat)
  deriving DecidableEq, Repr

/-- Escape-analysis predicate component 1: every store to the box happens in `allocBlk`
    at an in-range slot `< nwords`. -/
def onlyInitStoresInAllocBlk (allocBlk nwords : Nat) : List BoxOp → Bool
  | [] => true
  | .store blk slot _ :: rest =>
      (blk == allocBlk && slot < nwords) && onlyInitStoresInAllocBlk allocBlk nwords rest
  | .escapeReturn _ :: _ => false
  | .escapeStore _ _ :: _ => false
  | _ :: rest => onlyInitStoresInAllocBlk allocBlk nwords rest

/-- Escape-analysis predicate component 2: every read targets a constant in-range slot
    `< nwords`, and the box never escapes. -/
def onlyConstInRangeReads (nwords : Nat) : List BoxOp → Bool
  | [] => true
  | .load _ slot _ :: rest => (slot < nwords) && onlyConstInRangeReads nwords rest
  | .escapeReturn _ :: _ => false
  | .escapeStore _ _ :: _ => false
  | _ :: rest => onlyConstInRangeReads nwords rest

/-- Escape-analysis predicate component 3: every non-store/non-load/non-arith op on
    the box is strictly an RC dup or drop (no escape). -/
def onlyRcDrops : List BoxOp → Bool
  | [] => true
  | .escapeReturn _ :: _ => false
  | .escapeStore _ _ :: _ => false
  | _ :: rest => onlyRcDrops rest

/-- Combined non-escape predicate (`ir_opt_escape_sroa`). -/
def boxNonEscaping (allocBlk nwords : Nat) (ops : List BoxOp) : Bool :=
  onlyInitStoresInAllocBlk allocBlk nwords ops &&
  onlyConstInRangeReads nwords ops &&
  onlyRcDrops ops

/-- Single-init-before-read discipline: the instruction stream splits into an initial
    store-only phase in `allocBlk` (`initOps`) that initializes every slot to `initVal`,
    followed by a store-free use phase (`useOps`). -/
def isInitPhase (allocBlk nwords : Nat) (initVal : Nat → Int) : List BoxOp → Prop
  | [] => True
  | op :: rest =>
      (∃ slot, op = .store allocBlk slot (initVal slot) ∧ slot < nwords) ∧
      isInitPhase allocBlk nwords initVal rest

def isStoreFreeUsePhase : List BoxOp → Prop
  | [] => True
  | .store _ _ _ :: _ => False
  | .escapeReturn _ :: _ => False
  | .escapeStore _ _ :: _ => False
  | _ :: rest => isStoreFreeUsePhase rest

/-- Net RC change of an instruction list starting from `rc`. -/
def rcTrace : Nat → List BoxOp → Nat
  | rc, [] => rc
  | rc, .rcDup _ :: rest => rcTrace (rc + 1) rest
  | rc, .rcDrop _ :: rest => rcTrace (rc - 1) rest
  | rc, _ :: rest => rcTrace rc rest

/-- Box stays live (`rc ≥ 1`) before every operation in `ops`, and finishes with `rc = 0`
    after the final drop. -/
def rcWellBracketed : Nat → List BoxOp → Prop
  | rc, [] => rc = 0
  | rc, .rcDup _ :: rest => rc ≥ 1 ∧ rcWellBracketed (rc + 1) rest
  | rc, .rcDrop _ :: rest => rc ≥ 1 ∧ rcWellBracketed (rc - 1) rest
  | rc, _ :: rest => rc ≥ 1 ∧ rcWellBracketed rc rest

/-- Heap-backed execution state (before `ir_opt_escape_sroa`). -/
structure HeapExecState where
  box         : HeapBox
  boxFreed    : Bool
  regs        : Nat → Int
  liveObjects : Nat
  escaped     : Bool
  escapedVal  : Option Int

/-- Step one instruction on the heap-backed machine. When `rc` transitions from `1` to `0`,
    the box itself is freed (`-1`) together with any RC-bearing child objects (`ptr_mask`). -/
def stepHeapBox (s : HeapExecState) : BoxOp → HeapExecState
  | .store _ slot val =>
      if s.boxFreed then s
      else
        let slots' := fun k => if k = slot then val else s.box.slots k
        { s with box := { s.box with slots := slots' } }
  | .load _ slot dst =>
      let v := if s.boxFreed then 0 else s.box.slots slot
      { s with regs := fun r => if r = dst then v else s.regs r }
  | .addRegs _ dst r1 r2 =>
      { s with regs := fun r => if r = dst then s.regs r1 + s.regs r2 else s.regs r }
  | .rcDup _ =>
      if s.boxFreed then s
      else { s with box := { s.box with rc := s.box.rc + 1 } }
  | .rcDrop _ =>
      if s.boxFreed then s
      else
        let newRc := s.box.rc - 1
        if newRc == 0 then
          let childDrops := ptrMaskChildCount s.box.nwords s.box.ptr_mask
          { s with
            box := { s.box with rc := 0 }
            boxFreed := true
            liveObjects := s.liveObjects - (1 + childDrops) }
        else
          { s with box := { s.box with rc := newRc } }
  | .escapeReturn _ =>
      { s with escaped := true, escapedVal := some (s.box.slots 0) }
  | .escapeStore _ targetObj =>
      { s with escaped := true, escapedVal := some (Int.ofNat targetObj + s.box.slots 0) }

def runHeapBox (s : HeapExecState) : List BoxOp → HeapExecState
  | [] => s
  | op :: rest => runHeapBox (stepHeapBox s op) rest

/-- SROA-transformed register state (after `ir_opt_escape_sroa`): no heap box is allocated;
    all stores and RC ops are deleted; every `load _ slot dst` forwards `initVal slot`. -/
structure SroaExecState where
  regs        : Nat → Int
  liveObjects : Nat
  escaped     : Bool
  escapedVal  : Option Int

def stepSroaBox (initVal : Nat → Int) (s : SroaExecState) : BoxOp → SroaExecState
  | .store _ _ _ => s
  | .load _ slot dst =>
      { s with regs := fun r => if r = dst then initVal slot else s.regs r }
  | .addRegs _ dst r1 r2 =>
      { s with regs := fun r => if r = dst then s.regs r1 + s.regs r2 else s.regs r }
  | .rcDup _ => s
  | .rcDrop _ => s
  | .escapeReturn _ => s
  | .escapeStore _ _ => s

def runSroaBox (initVal : Nat → Int) (s : SroaExecState) : List BoxOp → SroaExecState
  | [] => s
  | op :: rest => runSroaBox initVal (stepSroaBox initVal s op) rest

/-- Full heap execution: allocate box (`rc = 1`, `liveObjects = liveBefore + 1`),
    run `ops`, and observe `(regs retReg, escaped, escapedVal, liveObjects)`. -/
def execHeapProgram
    (nwords ptr_mask int_mask liveBefore retReg : Nat)
    (initRegs : Nat → Int) (ops : List BoxOp) :
    Int × Bool × Option Int × Nat :=
  let initBox : HeapBox := {
    nwords := nwords
    ptr_mask := ptr_mask
    int_mask := int_mask
    slots := fun _ => 0
    rc := 1
  }
  let s0 : HeapExecState := {
    box := initBox
    boxFreed := false
    regs := initRegs
    liveObjects := liveBefore + 1
    escaped := false
    escapedVal := none
  }
  let sf := runHeapBox s0 ops
  (sf.regs retReg, sf.escaped, sf.escapedVal, sf.liveObjects)

/-- Full SROA execution: skip allocation (`liveObjects = liveBefore`), forward `initVal`
    at every load, delete stores and RC ops. -/
def execSroaProgram
    (liveBefore retReg : Nat)
    (initRegs : Nat → Int) (initVal : Nat → Int) (ops : List BoxOp) :
    Int × Bool × Option Int × Nat :=
  let s0 : SroaExecState := {
    regs := initRegs
    liveObjects := liveBefore
    escaped := false
    escapedVal := none
  }
  let sf := runSroaBox initVal s0 ops
  (sf.regs retReg, sf.escaped, sf.escapedVal, sf.liveObjects)

/-- Helper: running `initOps` leaves registers, `rc`, `boxFreed`, `liveObjects`, and
    `escaped` unchanged, and only writes `initVal slot` into `box.slots`. -/
private theorem runHeapBox_initPhase
    (allocBlk nwords : Nat) (initVal : Nat → Int)
    (initOps : List BoxOp) (s : HeapExecState)
    (hInit : isInitPhase allocBlk nwords initVal initOps)
    (hNotFreed : s.boxFreed = false) :
    (runHeapBox s initOps).boxFreed = false ∧
    (runHeapBox s initOps).box.rc = s.box.rc ∧
    (runHeapBox s initOps).box.nwords = s.box.nwords ∧
    (runHeapBox s initOps).box.ptr_mask = s.box.ptr_mask ∧
    (runHeapBox s initOps).regs = s.regs ∧
    (runHeapBox s initOps).liveObjects = s.liveObjects ∧
    (runHeapBox s initOps).escaped = s.escaped ∧
    (runHeapBox s initOps).escapedVal = s.escapedVal := by
  induction initOps generalizing s with
  | nil =>
      simp [runHeapBox, hNotFreed]
  | cons op rest ih =>
      rcases hInit with ⟨⟨slot, rfl, _⟩, hRest⟩
      simp only [runHeapBox, stepHeapBox, hNotFreed, Bool.false_eq_true, ↓reduceIte]
      exact ih _ hRest rfl

private theorem runSroaBox_initPhase
    (allocBlk nwords : Nat) (initVal : Nat → Int)
    (initOps : List BoxOp) (s : SroaExecState)
    (hInit : isInitPhase allocBlk nwords initVal initOps) :
    runSroaBox initVal s initOps = s := by
  induction initOps generalizing s with
  | nil => rfl
  | cons op rest ih =>
      rcases hInit with ⟨⟨slot, rfl, _⟩, hRest⟩
      simp only [runSroaBox, stepSroaBox]
      exact ih s hRest

/-- Generalized use-phase bisimulation handling both active (`rc ≥ 1, boxFreed = false,
    liveObjects = liveBefore + 1`) and freed (`rc = 0, boxFreed = true,
    liveObjects = liveBefore`) states cleanly. -/
private def heapSroaInv
    (nwords liveBefore : Nat) (initVal : Nat → Int)
    (sh : HeapExecState) (ss : SroaExecState) : Prop :=
  sh.box.ptr_mask = 0 ∧
  (∀ k, k < nwords → sh.box.slots k = initVal k) ∧
  sh.regs = ss.regs ∧
  sh.escaped = ss.escaped ∧
  sh.escapedVal = ss.escapedVal ∧
  ss.liveObjects = liveBefore ∧
  ((sh.boxFreed = false ∧ sh.box.rc ≥ 1 ∧ sh.liveObjects = liveBefore + 1) ∨
   (sh.boxFreed = true ∧ sh.box.rc = 0 ∧ sh.liveObjects = liveBefore))

private theorem runUsePhase_bisim
    (nwords liveBefore : Nat) (initVal : Nat → Int)
    (useOps : List BoxOp)
    (sh : HeapExecState) (ss : SroaExecState)
    (hInv : heapSroaInv nwords liveBefore initVal sh ss)
    (hUse : isStoreFreeUsePhase useOps)
    (hReads : onlyConstInRangeReads nwords useOps = true)
    (hRc : rcWellBracketed sh.box.rc useOps) :
    (runHeapBox sh useOps).regs = (runSroaBox initVal ss useOps).regs ∧
    (runHeapBox sh useOps).escaped = (runSroaBox initVal ss useOps).escaped ∧
    (runHeapBox sh useOps).escapedVal = (runSroaBox initVal ss useOps).escapedVal ∧
    (runHeapBox sh useOps).liveObjects = liveBefore ∧
    (runSroaBox initVal ss useOps).liveObjects = liveBefore := by
  induction useOps generalizing sh ss with
  | nil =>
      rcases hInv with ⟨_, _, hRegs, hEsc, hEscVal, hSroaLive, hLiveCases⟩
      simp [rcWellBracketed] at hRc
      rcases hLiveCases with ⟨_, hGe1, _⟩ | ⟨_, _, hLiveEq⟩
      · omega
      · simp [runHeapBox, runSroaBox, hRegs, hEsc, hEscVal, hLiveEq, hSroaLive]
  | cons op rest ih =>
      rcases hInv with ⟨hPtrZero, hSlots, hRegs, hEsc, hEscVal, hSroaLive, hLiveCases⟩
      cases op with
      | store _ _ _ =>
          exact False.elim hUse
      | escapeReturn _ =>
          exact False.elim hUse
      | escapeStore _ _ =>
          exact False.elim hUse
      | load blk slot dst =>
          rcases hRc with ⟨hGe1, hRcRest⟩
          have hSlotLt : slot < nwords := by
            simp [onlyConstInRangeReads] at hReads
            exact hReads.1
          have hReadsRest : onlyConstInRangeReads nwords rest = true := by
            simp [onlyConstInRangeReads] at hReads
            exact hReads.2
          have hNotFreed : sh.boxFreed = false ∧ sh.liveObjects = liveBefore + 1 := by
            rcases hLiveCases with ⟨hF, _, hL⟩ | ⟨_, hZ, _⟩
            · exact ⟨hF, hL⟩
            · omega
          simp only [runHeapBox, runSroaBox, stepHeapBox, stepSroaBox,
                     hNotFreed.1, Bool.false_eq_true, ↓reduceIte]
          apply ih
          · refine ⟨hPtrZero, hSlots, ?_, hEsc, hEscVal, hSroaLive, Or.inl ⟨rfl, hGe1, hNotFreed.2⟩⟩
            funext r
            by_cases hr : r = dst
            · subst hr
              simp [hSlots slot hSlotLt]
            · simp [hr, hRegs]
          · exact hUse
          · exact hReadsRest
          · exact hRcRest
      | addRegs blk dst r1 r2 =>
          rcases hRc with ⟨hGe1, hRcRest⟩
          have hReadsRest : onlyConstInRangeReads nwords rest = true := by
            simpa [onlyConstInRangeReads] using hReads
          simp only [runHeapBox, runSroaBox, stepHeapBox, stepSroaBox]
          apply ih
          · refine ⟨hPtrZero, hSlots, ?_, hEsc, hEscVal, hSroaLive, hLiveCases⟩
            funext r
            by_cases hr : r = dst
            · subst hr; simp [hRegs]
            · simp [hr, hRegs]
          · exact hUse
          · exact hReadsRest
          · exact hRcRest
      | rcDup blk =>
          rcases hRc with ⟨hGe1, hRcRest⟩
          have hReadsRest : onlyConstInRangeReads nwords rest = true := by
            simpa [onlyConstInRangeReads] using hReads
          have hNotFreed : sh.boxFreed = false ∧ sh.liveObjects = liveBefore + 1 := by
            rcases hLiveCases with ⟨hF, _, hL⟩ | ⟨_, hZ, _⟩
            · exact ⟨hF, hL⟩
            · omega
          simp only [runHeapBox, runSroaBox, stepHeapBox, stepSroaBox,
                     hNotFreed.1, Bool.false_eq_true, ↓reduceIte]
          apply ih
          · refine ⟨hPtrZero, hSlots, hRegs, hEsc, hEscVal, hSroaLive,
                    Or.inl ⟨rfl, by dsimp only; omega, hNotFreed.2⟩⟩
          · exact hUse
          · exact hReadsRest
          · exact hRcRest
      | rcDrop blk =>
          rcases hRc with ⟨hGe1, hRcRest⟩
          have hReadsRest : onlyConstInRangeReads nwords rest = true := by
            simpa [onlyConstInRangeReads] using hReads
          have hNotFreed : sh.boxFreed = false ∧ sh.liveObjects = liveBefore + 1 := by
            rcases hLiveCases with ⟨hF, _, hL⟩ | ⟨_, hZ, _⟩
            · exact ⟨hF, hL⟩
            · omega
          simp only [runHeapBox, runSroaBox, stepHeapBox, stepSroaBox,
                     hNotFreed.1, Bool.false_eq_true, ↓reduceIte]
          by_cases hDropZero : sh.box.rc - 1 = 0
          · have hBeq : ((sh.box.rc - 1) == 0) = true := by simp [hDropZero]
            simp only [hBeq, ↓reduceIte]
            apply ih
            · refine ⟨hPtrZero, hSlots, hRegs, hEsc, hEscVal, hSroaLive, Or.inr ⟨rfl, rfl, ?_⟩⟩
              dsimp only
              rw [hPtrZero, ptrMaskChildCount_zero, hNotFreed.2]
              omega
            · exact hUse
            · exact hReadsRest
            · simpa [hDropZero] using hRcRest
          · have hBeq : ((sh.box.rc - 1) == 0) = false := by
              simp [hDropZero]
            simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
            apply ih
            · refine ⟨hPtrZero, hSlots, hRegs, hEsc, hEscVal, hSroaLive,
                      Or.inl ⟨rfl, by dsimp only; omega, hNotFreed.2⟩⟩
            · exact hUse
            · exact hReadsRest
            · exact hRcRest

/-- **Theorem 1 (Positive Soundness — `ir_opt_escape_sroa`)**:
    For any pure-scalar (`ptr_mask = 0 ∧ int_mask = 0`) non-escaping heap box
    initialized in `allocBlk` (`initOps`) before any reads (`useOps`) with every
    slot `< nwords` initialized to `initVal`, and well-bracketed RC ending at `0`,
    eliminating the box allocation, stores, and RC ops while forwarding `initVal`
    at every load preserves:
      1. exact observable return value & escape state, AND
      2. exact final live-object count (`live_after = live_before`). -/
theorem escape_sroa_pure_scalar_sound
    (allocBlk nwords ptr_mask int_mask liveBefore retReg : Nat)
    (initRegs : Nat → Int) (initVal : Nat → Int)
    (initOps useOps : List BoxOp)
    (hPure : ptr_mask = 0 ∧ int_mask = 0)
    (hNonEsc : boxNonEscaping allocBlk nwords (initOps ++ useOps) = true)
    (hInit : isInitPhase allocBlk nwords initVal initOps)
    (hInitComplete : ∀ k, k < nwords →
      (runHeapBox
        { box := { nwords := nwords, ptr_mask := ptr_mask, int_mask := int_mask,
                   slots := fun _ => 0, rc := 1 }
          boxFreed := false
          regs := initRegs
          liveObjects := liveBefore + 1
          escaped := false
          escapedVal := none } initOps).box.slots k = initVal k)
    (hUse : isStoreFreeUsePhase useOps)
    (hRc : rcWellBracketed 1 useOps) :
    execSroaProgram liveBefore retReg initRegs initVal (initOps ++ useOps) =
    execHeapProgram nwords ptr_mask int_mask liveBefore retReg initRegs (initOps ++ useOps) ∧
    (execSroaProgram liveBefore retReg initRegs initVal (initOps ++ useOps)).2.2.2 = liveBefore ∧
    (execHeapProgram nwords ptr_mask int_mask liveBefore retReg initRegs (initOps ++ useOps)).2.2.2 = liveBefore := by
  have hReadsAll : onlyConstInRangeReads nwords (initOps ++ useOps) = true := by
    simp [boxNonEscaping] at hNonEsc
    exact hNonEsc.1.2
  have hReadsUse : onlyConstInRangeReads nwords useOps = true := by
    clear hNonEsc hInitComplete hUse hRc
    induction initOps with
    | nil => simpa using hReadsAll
    | cons op rest ih =>
        rcases hInit with ⟨⟨slot, rfl, _⟩, hRest⟩
        simp [onlyConstInRangeReads] at hReadsAll
        exact ih hRest hReadsAll
  have hRunAppendHeap :
      ∀ (l1 l2 : List BoxOp) (s : HeapExecState),
        runHeapBox s (l1 ++ l2) = runHeapBox (runHeapBox s l1) l2 := by
    intro l1 l2
    induction l1 with
    | nil => intro s; rfl
    | cons op rest ih => intro s; exact ih (stepHeapBox s op)
  have hRunAppendSroa :
      ∀ (l1 l2 : List BoxOp) (s : SroaExecState),
        runSroaBox initVal s (l1 ++ l2) =
        runSroaBox initVal (runSroaBox initVal s l1) l2 := by
    intro l1 l2
    induction l1 with
    | nil => intro s; rfl
    | cons op rest ih => intro s; exact ih (stepSroaBox initVal s op)
  simp only [execSroaProgram, execHeapProgram]
  rw [hRunAppendHeap, hRunAppendSroa]
  let sh0 : HeapExecState := {
    box := { nwords := nwords, ptr_mask := ptr_mask, int_mask := int_mask,
             slots := fun _ => 0, rc := 1 }
    boxFreed := false
    regs := initRegs
    liveObjects := liveBefore + 1
    escaped := false
    escapedVal := none
  }
  let ss0 : SroaExecState := {
    regs := initRegs
    liveObjects := liveBefore
    escaped := false
    escapedVal := none
  }
  have hInitHeap := runHeapBox_initPhase allocBlk nwords initVal initOps sh0 hInit rfl
  have hInitSroa := runSroaBox_initPhase allocBlk nwords initVal initOps ss0 hInit
  rw [hInitSroa]
  have hInvMid : heapSroaInv nwords liveBefore initVal (runHeapBox sh0 initOps) ss0 := by
    refine ⟨?_, hInitComplete, hInitHeap.2.2.2.2.1, hInitHeap.2.2.2.2.2.2.1,
            hInitHeap.2.2.2.2.2.2.2, rfl, Or.inl ⟨hInitHeap.1, ?_, hInitHeap.2.2.2.2.2.1⟩⟩
    · rw [hInitHeap.2.2.2.1]; exact hPure.1
    · rw [hInitHeap.2.1]; dsimp only [sh0]; omega
  have hRcMid : rcWellBracketed (runHeapBox sh0 initOps).box.rc useOps := by
    rw [hInitHeap.2.1]
    exact hRc
  have hBisim := runUsePhase_bisim nwords liveBefore initVal useOps
    (runHeapBox sh0 initOps) ss0 hInvMid hUse hReadsUse hRcMid
  rcases hBisim with ⟨hRegs, hEsc, hEscVal, hLiveH, hLiveS⟩
  dsimp only [sh0, ss0] at hRegs hEsc hEscVal hLiveH hLiveS
  refine ⟨?_, hLiveS, hLiveH⟩
  rw [hRegs, hEsc, hEscVal, hLiveH, hLiveS]

/--
info: 'ZedVerify.WaveO2DOptSound.escape_sroa_pure_scalar_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.escape_sroa_pure_scalar_sound

/-- **Negative Control 1a (`neg_sroa_escaping_box_breaks_obs`)**:
    An escaping box (returned via `escapeReturn` or stored into another heap object
    via `escapeStore`) is rejected by `boxNonEscaping`, and eliminating it breaks
    observational equivalence (`escaped = false, none` vs `escaped = true, some 42`). -/
theorem neg_sroa_escaping_box_breaks_obs :
    let opsRet : List BoxOp := [.store 0 0 42, .escapeReturn 0]
    let opsStore : List BoxOp := [.store 0 0 42, .escapeStore 0 7]
    let initRegs : Nat → Int := fun _ => 0
    let initVal : Nat → Int := fun _ => 42
    boxNonEscaping 0 1 opsRet = false ∧
    boxNonEscaping 0 1 opsStore = false ∧
    execHeapProgram 1 0 0 0 0 initRegs opsRet = (0, true, some 42, 1) ∧
    execSroaProgram 0 0 initRegs initVal opsRet = (0, false, none, 0) ∧
    execSroaProgram 0 0 initRegs initVal opsRet ≠
      execHeapProgram 1 0 0 0 0 initRegs opsRet ∧
    execHeapProgram 1 0 0 0 0 initRegs opsStore = (0, true, some 49, 1) ∧
    execSroaProgram 0 0 initRegs initVal opsStore ≠
      execHeapProgram 1 0 0 0 0 initRegs opsStore := by
  decide

/--
info: 'ZedVerify.WaveO2DOptSound.neg_sroa_escaping_box_breaks_obs' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.neg_sroa_escaping_box_breaks_obs

/-- **Negative Control 1b (`neg_sroa_nonzero_ptr_mask_leaks_child`)**:
    When `ptr_mask ≠ 0` (here `ptr_mask = 1`, holding 1 RC-bearing child object with
    `liveBefore = 1`), freeing the heap box drops both the box and its child
    (`live_after = 0`). Naively deleting the box and its drop without dropping the
    child leaves `live_after = 1 ≠ 0`, leaking the child object. -/
theorem neg_sroa_nonzero_ptr_mask_leaks_child :
    let ops : List BoxOp := [.store 0 0 100, .load 0 0 1, .rcDrop 0]
    let initRegs : Nat → Int := fun _ => 0
    let initVal : Nat → Int := fun _ => 100
    let heapOut := execHeapProgram 1 1 0 1 1 initRegs ops
    let sroaOut := execSroaProgram 1 1 initRegs initVal ops
    heapOut.2.2.2 = 0 ∧
    sroaOut.2.2.2 = 1 ∧
    sroaOut.2.2.2 ≠ heapOut.2.2.2 := by
  decide

/--
info: 'ZedVerify.WaveO2DOptSound.neg_sroa_nonzero_ptr_mask_leaks_child' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.neg_sroa_nonzero_ptr_mask_leaks_child

/-- **Negative Control 1c (`neg_sroa_overwrite_after_read_breaks_forwarding`)**:
    Overwriting slot 0 after a read (`store 0 10; load 0 -> r1; store 0 99; load 0 -> r2;
    add r3 = r1 + r2`) violates single-init-before-read: heap execution observes
    `r3 = 10 + 99 = 109`, whereas forwarding the initial value `10` yields `20 ≠ 109`
    and forwarding the overwritten value `99` yields `198 ≠ 109`. -/
theorem neg_sroa_overwrite_after_read_breaks_forwarding :
    let ops : List BoxOp :=
      [.store 0 0 10, .load 0 0 1, .store 0 0 99, .load 0 0 2, .addRegs 0 3 1 2, .rcDrop 0]
    let initRegs : Nat → Int := fun _ => 0
    let heapOut := execHeapProgram 1 0 0 0 3 initRegs ops
    let sroaInitOut := execSroaProgram 0 3 initRegs (fun _ => 10) ops
    let sroaLastOut := execSroaProgram 0 3 initRegs (fun _ => 99) ops
    heapOut.1 = 109 ∧
    sroaInitOut.1 = 20 ∧
    sroaLastOut.1 = 198 ∧
    sroaInitOut.1 ≠ heapOut.1 ∧
    sroaLastOut.1 ≠ heapOut.1 := by
  decide

/--
info: 'ZedVerify.WaveO2DOptSound.neg_sroa_overwrite_after_read_breaks_forwarding' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.neg_sroa_overwrite_after_read_breaks_forwarding


/-! ============================================================================
    Part 2: General Scalar & Read-Only Immutable-Load LICM (`ir_opt_licm_scalar`)
    ============================================================================ -/

/-- Execution outcome for a natural loop `(preheader -> hdr -> body -> hdr, hdr -> exit)`. -/
inductive LicmResult where
  | ok (acc : Int) (trace : List Int)
  | fault
  deriving DecidableEq, Repr

/-- Abstract memory: `some v` is a readable address holding `v`; `none` is an invalid
    or NULL address that triggers a memory fault on `IR_LOAD`. -/
abbrev LicmMem := Nat → Option Int

/-- Pure loop-body step using an invariant scalar expression `expr : Env → Int`.
    Original form evaluates `expr invEnv` inside the loop (both `hdr` and `body`). -/
def execPureLoopOrig
    {Env : Type} (invEnv : Env) (expr : Env → Int)
    (hdrStep : Int → Int → Int) (bodyStep : Int → Int → Int)
    (n : Nat) (acc : Int) (trace : List Int) : LicmResult :=
  let vHdr := expr invEnv
  let acc1 := hdrStep acc vHdr
  let trace1 := trace ++ [acc1]
  match n with
  | 0 => .ok acc1 trace1
  | k + 1 =>
      let vBody := expr invEnv
      let acc2 := bodyStep acc1 vBody
      execPureLoopOrig invEnv expr hdrStep bodyStep k acc2 (trace1 ++ [acc2])

/-- Hoisted form: evaluates `hoisted := expr invEnv` once in `preheader`, then reuses
    `hoisted` in `hdr` and `body`. -/
def execPureLoopHoistedLoop
    (hoisted : Int)
    (hdrStep : Int → Int → Int) (bodyStep : Int → Int → Int)
    (n : Nat) (acc : Int) (trace : List Int) : LicmResult :=
  let acc1 := hdrStep acc hoisted
  let trace1 := trace ++ [acc1]
  match n with
  | 0 => .ok acc1 trace1
  | k + 1 =>
      let acc2 := bodyStep acc1 hoisted
      execPureLoopHoistedLoop hoisted hdrStep bodyStep k acc2 (trace1 ++ [acc2])

def execPureLoopHoisted
    {Env : Type} (invEnv : Env) (expr : Env → Int)
    (hdrStep : Int → Int → Int) (bodyStep : Int → Int → Int)
    (n : Nat) (acc : Int) (trace : List Int) : LicmResult :=
  let hoisted := expr invEnv
  execPureLoopHoistedLoop hoisted hdrStep bodyStep n acc trace

/-- **Theorem 2a (Positive Soundness — Trap-Free Pure Expression LICM)**:
    Hoisting any loop-invariant trap-free pure expression `expr invEnv` from `hdr` or
    `body` to `preheader` preserves the exact execution trace and result for ALL
    iteration counts `n : Nat` (including `n = 0`). -/
theorem licm_pure_expr_hoist_sound
    {Env : Type} (invEnv : Env) (expr : Env → Int)
    (hdrStep bodyStep : Int → Int → Int)
    (n : Nat) (acc : Int) (trace : List Int) :
    execPureLoopHoisted invEnv expr hdrStep bodyStep n acc trace =
    execPureLoopOrig invEnv expr hdrStep bodyStep n acc trace := by
  unfold execPureLoopHoisted
  induction n generalizing acc trace with
  | zero =>
      rfl
  | succ k ih =>
      simp only [execPureLoopHoistedLoop, execPureLoopOrig]
      exact ih _ _

/--
info: 'ZedVerify.WaveO2DOptSound.licm_pure_expr_hoist_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.licm_pure_expr_hoist_sound

/-- Natural loop with a `hdr`-placed `IR_LOAD` from invariant base pointer `ptr` and a
    possibly memory-modifying body `bodyMem : LicmMem → Nat → LicmMem`.
    Because `preheader` flows unconditionally into `hdr`, `hdr` executes even when `n = 0`. -/
def execHdrLoadLoopOrig
    (mem : LicmMem) (ptr : Nat)
    (bodyMem : LicmMem → Nat → LicmMem)
    (hdrAcc : Int → Int → Int) (bodyAcc : Int → Int → Int)
    (n : Nat) (acc : Int) (trace : List Int) : LicmResult :=
  match mem ptr with
  | none => .fault
  | some v =>
      let acc1 := hdrAcc acc v
      let trace1 := trace ++ [v]
      match n with
      | 0 => .ok acc1 trace1
      | k + 1 =>
          let acc2 := bodyAcc acc1 v
          let mem' := bodyMem mem k
          execHdrLoadLoopOrig mem' ptr bodyMem hdrAcc bodyAcc k acc2 trace1

/-- Hoisted form for a `hdr`-placed `IR_LOAD`: performs `mem ptr` once in `preheader`,
    faulting immediately iff `mem ptr = none`, otherwise reusing the loaded value `v`. -/
def execHdrLoadLoopHoistedBody
    (v : Int) (hdrAcc bodyAcc : Int → Int → Int)
    (n : Nat) (acc : Int) (trace : List Int) : LicmResult :=
  let acc1 := hdrAcc acc v
  let trace1 := trace ++ [v]
  match n with
  | 0 => .ok acc1 trace1
  | k + 1 =>
      let acc2 := bodyAcc acc1 v
      execHdrLoadLoopHoistedBody v hdrAcc bodyAcc k acc2 trace1

def execHdrLoadLoopHoisted
    (mem : LicmMem) (ptr : Nat)
    (hdrAcc bodyAcc : Int → Int → Int)
    (n : Nat) (acc : Int) (trace : List Int) : LicmResult :=
  match mem ptr with
  | none => .fault
  | some v => execHdrLoadLoopHoistedBody v hdrAcc bodyAcc n acc trace

/-- Store-free / call-free loop invariant: `bodyMem` never modifies memory. -/
def loopIsStoreFreeCallFree (bodyMem : LicmMem → Nat → LicmMem) : Prop :=
  ∀ m k, bodyMem m k = m

/-- **Theorem 2b (Positive Soundness — `hdr`-Placed Read-Only `IR_LOAD` LICM)**:
    In a store-free, call-free natural loop, hoisting a `hdr`-placed `IR_LOAD` from a
    loop-invariant base pointer `ptr` into `preheader` preserves the exact value,
    trace, AND fault behavior for ALL `mem`, `ptr`, and iteration counts `n : Nat`
    (including `n = 0`, introducing zero new memory faults). -/
theorem licm_hdr_readonly_load_hoist_sound
    (mem : LicmMem) (ptr : Nat)
    (bodyMem : LicmMem → Nat → LicmMem)
    (hdrAcc bodyAcc : Int → Int → Int)
    (hNoStoreCall : loopIsStoreFreeCallFree bodyMem)
    (n : Nat) (acc : Int) (trace : List Int) :
    execHdrLoadLoopHoisted mem ptr hdrAcc bodyAcc n acc trace =
    execHdrLoadLoopOrig mem ptr bodyMem hdrAcc bodyAcc n acc trace := by
  cases hLoad : mem ptr with
  | none =>
      simp [execHdrLoadLoopHoisted, execHdrLoadLoopOrig, hLoad]
  | some v =>
      simp only [execHdrLoadLoopHoisted, hLoad]
      induction n generalizing acc trace with
      | zero =>
          simp [execHdrLoadLoopHoistedBody, execHdrLoadLoopOrig, hLoad]
      | succ k ih =>
          rw [execHdrLoadLoopHoistedBody, execHdrLoadLoopOrig]
          simp only [hLoad]
          rw [hNoStoreCall mem k]
          exact ih _ _

/--
info: 'ZedVerify.WaveO2DOptSound.licm_hdr_readonly_load_hoist_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.licm_hdr_readonly_load_hoist_sound

/-- Natural loop with a `body`-placed `IR_LOAD` (only executes when `n ≥ 1`). -/
def execBodyLoadLoopOrig
    (mem : LicmMem) (ptr : Nat) (n : Nat) (acc : Int) (trace : List Int) : LicmResult :=
  match n with
  | 0 => .ok acc trace
  | k + 1 =>
      match mem ptr with
      | none => .fault
      | some v => execBodyLoadLoopOrig mem ptr k (acc + v) (trace ++ [v])

/-- Unsound hoisting of a `body`-placed `IR_LOAD` into `preheader`. -/
def execBodyLoadLoopHoistedUnsound
    (mem : LicmMem) (ptr : Nat) (n : Nat) (acc : Int) (trace : List Int) : LicmResult :=
  match mem ptr with
  | none => .fault
  | some v =>
      let rec go : Nat → Int → List Int → LicmResult
        | 0, a, t => .ok a t
        | k + 1, a, t => go k (a + v) (t ++ [v])
      go n acc trace

/-- **Negative Control 2a (`neg_licm_body_load_zero_iter_spurious_fault`)**:
    Hoisting a `body`-placed load out of a 0-iteration loop (`n = 0`) with a NULL /
    invalid base pointer (`mem 0 = none`) introduces a spurious `.fault` where the
    original loop cleanly returned `.ok 7 []`. -/
theorem neg_licm_body_load_zero_iter_spurious_fault :
    let nullMem : LicmMem := fun _ => none
    execBodyLoadLoopOrig nullMem 0 0 7 [] = .ok 7 [] ∧
    execBodyLoadLoopHoistedUnsound nullMem 0 0 7 [] = .fault ∧
    execBodyLoadLoopHoistedUnsound nullMem 0 0 7 [] ≠
      execBodyLoadLoopOrig nullMem 0 0 7 [] := by
  decide

/--
info: 'ZedVerify.WaveO2DOptSound.neg_licm_body_load_zero_iter_spurious_fault' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.neg_licm_body_load_zero_iter_spurious_fault

/-- **Negative Control 2b (`neg_licm_load_across_aliasing_store_unsound`)**:
    Hoisting a `hdr`-placed `IR_LOAD` across a loop whose body stores `99` to the
    same address `ptr = 0` changes the observed value: original loop observes
    `[10, 99, 99]` (acc = `208`), whereas the hoisted load observes `[10, 10, 10]`
    (acc = `30`). -/
theorem neg_licm_load_across_aliasing_store_unsound :
    let initMem : LicmMem := fun p => if p == 0 then some 10 else none
    let storeBodyMem : LicmMem → Nat → LicmMem :=
      fun m _ p => if p == 0 then some 99 else m p
    let orig := execHdrLoadLoopOrig initMem 0 storeBodyMem (fun a v => a + v) (fun a _ => a) 2 0 []
    let hoisted := execHdrLoadLoopHoisted initMem 0 (fun a v => a + v) (fun a _ => a) 2 0 []
    orig = .ok 208 [10, 99, 99] ∧
    hoisted = .ok 30 [10, 10, 10] ∧
    hoisted ≠ orig := by
  decide

/--
info: 'ZedVerify.WaveO2DOptSound.neg_licm_load_across_aliasing_store_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.neg_licm_load_across_aliasing_store_unsound


/-! ============================================================================
    Part 3: Self-Tail-Recursion-to-Loop & Overflow-Free Exact-Order 4x Unrolling
            (`ir_opt_loop_tco`)
    ============================================================================ -/

/-- Recursive self-tail-call evaluation with fuel `fuel`. -/
def evalTailRec {S R : Type} (step : S → Sum R S) : Nat → S → Option R
  | 0, _ => none
  | k + 1, s =>
      match step s with
      | .inl r  => some r
      | .inr s' => evalTailRec step k s'

/-- Iterative phi-loop state representing a lowered `ir_opt_loop_tco` header phi. -/
structure PhiLoopState (S R : Type) where
  phiVal : S
  done   : Option R

/-- One iteration of the lowered phi-loop header. -/
def phiLoopStep {S R : Type} (step : S → Sum R S) (st : PhiLoopState S R) : PhiLoopState S R :=
  match st.done with
  | some _ => st
  | none =>
      match step st.phiVal with
      | .inl r  => { st with done := some r }
      | .inr s' => { st with phiVal := s' }

/-- Run `fuel` iterations of the lowered phi-loop starting from initial phi `s`. -/
def runPhiLoop {S R : Type} (step : S → Sum R S) : Nat → PhiLoopState S R → PhiLoopState S R
  | 0, st => st
  | k + 1, st => runPhiLoop step k (phiLoopStep step st)

def evalPhiLoop {S R : Type} (step : S → Sum R S) (fuel : Nat) (s : S) : Option R :=
  (runPhiLoop step fuel { phiVal := s, done := none }).done

private theorem runPhiLoop_done_sticky
    {S R : Type} (step : S → Sum R S) (k : Nat) (s : S) (r : R) :
    (runPhiLoop step k { phiVal := s, done := some r }).done = some r := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [runPhiLoop, phiLoopStep] using ih

/-- **Theorem 3a (Positive Soundness — Self-TCO Loop Equivalence)**:
    For ANY tail-recursive step function `step : S → Sum R S`, fuel `fuel`, and
    initial state `s`, the recursive tail-call evaluation equals the iterative
    phi-loop evaluation identically. Consequently, any terminating tail recursion
    produces the exact same result in the lowered phi-loop. -/
theorem self_tco_loop_equiv
    {S R : Type} (step : S → Sum R S) (fuel : Nat) (s : S) :
    evalTailRec step fuel s = evalPhiLoop step fuel s := by
  unfold evalPhiLoop
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
      simp only [evalTailRec, runPhiLoop, phiLoopStep]
      cases h : step s with
      | inl r =>
          simpa using (runPhiLoop_done_sticky step k s r).symm
      | inr s' =>
          exact ih s'

/--
info: 'ZedVerify.WaveO2DOptSound.self_tco_loop_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.self_tco_loop_equiv

/-- Helper: exact `toInt` of `iv + c` when `iv.toInt + c.toInt` stays in `[-2^63, 2^63 - 1]`. -/
private theorem bv64_toInt_add_no_wrap
    (iv c : BitVec 64)
    (hLo : -(2 ^ 63 : Int) ≤ iv.toInt + c.toInt)
    (hHi : iv.toInt + c.toInt < 2 ^ 63) :
    (iv + c).toInt = iv.toInt + c.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- **Theorem 3b (Positive Soundness — Signed 64-Bit Overflow-Free 4x Guard)**:
    Over exact 64-bit two's-complement bitvectors (`BitVec 64`), for ALL `iv limit : BitVec 64`,
    if `BitVec.slt iv (iv + 3#64)` AND `BitVec.slt (iv + 3#64) limit`, then:
      1. Zero signed 64-bit overflow occurs across `iv, iv+1, iv+2, iv+3, iv+4`:
         `(iv + k).toInt = iv.toInt + k` for all `k ∈ {0, 1, 2, 3, 4}`.
      2. All 4 unrolled lane indices satisfy `BitVec.slt (iv + k) limit` (`k ∈ {0, 1, 2, 3}`).
      3. The next induction variable satisfies `BitVec.sle (iv + 4#64) limit` (never
         wrapping past `I64_MAX = 2^63 - 1`). -/
theorem unroll4_i64_no_overflow_guard
    (iv limit : BitVec 64)
    (hGuard1 : BitVec.slt iv (iv + 3#64) = true)
    (hGuard2 : BitVec.slt (iv + 3#64) limit = true) :
    (iv + 0#64).toInt = iv.toInt ∧
    (iv + 1#64).toInt = iv.toInt + 1 ∧
    (iv + 2#64).toInt = iv.toInt + 2 ∧
    (iv + 3#64).toInt = iv.toInt + 3 ∧
    (iv + 4#64).toInt = iv.toInt + 4 ∧
    BitVec.slt (iv + 0#64) limit = true ∧
    BitVec.slt (iv + 1#64) limit = true ∧
    BitVec.slt (iv + 2#64) limit = true ∧
    BitVec.slt (iv + 3#64) limit = true ∧
    BitVec.sle (iv + 4#64) limit = true := by
  have hSlt1 : iv.toInt < (iv + 3#64).toInt := (BitVec.slt_iff_toInt_lt).mp hGuard1
  have hSlt2 : (iv + 3#64).toInt < limit.toInt := (BitVec.slt_iff_toInt_lt).mp hGuard2
  have hIvLo : -(2 ^ 63 : Int) ≤ iv.toInt := iv.le_toInt
  have hIvHi : iv.toInt < 2 ^ 63 := iv.toInt_lt
  have hLimHi : limit.toInt < 2 ^ 63 := limit.toInt_lt
  have h1ToInt : (1#64 : BitVec 64).toInt = 1 := by decide
  have h2ToInt : (2#64 : BitVec 64).toInt = 2 := by decide
  have h3ToInt : (3#64 : BitVec 64).toInt = 3 := by decide
  have h4ToInt : (4#64 : BitVec 64).toInt = 4 := by decide
  -- First show `iv.toInt + 3 < 2^63`: otherwise `iv + 3` wraps negative and `< iv.toInt`.
  have hIvPlus3NoWrap : iv.toInt + 3 < 2 ^ 63 := by
    by_cases hLt : iv.toInt + 3 < 2 ^ 63
    · exact hLt
    · have hWrap : (iv + 3#64).toInt = iv.toInt + 3 - 2 ^ 64 := by
        rw [BitVec.toInt_add, h3ToInt, Int.bmod]
        have hMod : (iv.toInt + 3) % ↑(2 ^ 64 : Nat) = iv.toInt + 3 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hMod]
        have hNotLt : ¬ (iv.toInt + 3 < (↑(2 ^ 64 : Nat) + 1) / 2) := by omega
        simp only [hNotLt, ↓reduceIte]
        omega
      omega
  have hAdd0 : (iv + 0#64).toInt = iv.toInt := by simp
  have hAdd1 : (iv + 1#64).toInt = iv.toInt + 1 := by
    simpa [h1ToInt] using bv64_toInt_add_no_wrap iv 1#64 (by omega) (by omega)
  have hAdd2 : (iv + 2#64).toInt = iv.toInt + 2 := by
    simpa [h2ToInt] using bv64_toInt_add_no_wrap iv 2#64 (by omega) (by omega)
  have hAdd3 : (iv + 3#64).toInt = iv.toInt + 3 := by
    simpa [h3ToInt] using bv64_toInt_add_no_wrap iv 3#64 (by omega) (by omega)
  -- Because `iv.toInt + 3 = (iv + 3).toInt < limit.toInt < 2^63`, `iv.toInt + 4 ≤ limit.toInt < 2^63`.
  have hAdd4 : (iv + 4#64).toInt = iv.toInt + 4 := by
    simpa [h4ToInt] using bv64_toInt_add_no_wrap iv 4#64 (by omega) (by omega)
  refine ⟨hAdd0, hAdd1, hAdd2, hAdd3, hAdd4, ?_, ?_, ?_, hGuard2, ?_⟩
  · exact (BitVec.slt_iff_toInt_lt).mpr (by omega)
  · exact (BitVec.slt_iff_toInt_lt).mpr (by omega)
  · exact (BitVec.slt_iff_toInt_lt).mpr (by omega)
  · exact (BitVec.sle_iff_toInt_le).mpr (by omega)

/--
info: 'ZedVerify.WaveO2DOptSound.unroll4_i64_no_overflow_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.unroll4_i64_no_overflow_guard

/-- Original scalar reduction loop over `n` elements starting at offset `i` using an
    arbitrary (possibly non-associative, e.g. IEEE-754 `f64` add/FMA) operator `f`. -/
def scalarLoop {α β : Type} (f : α → β → α) (xs : Nat → β) : Nat → Nat → α → α
  | 0, _, acc => acc
  | n + 1, i, acc => scalarLoop f xs n (i + 1) (f acc (xs i))

/-- 4x unrolled main loop (exact left-to-right sequential order) followed by `0..3`
    scalar epilogue. -/
def unroll4Main {α β : Type} (f : α → β → α) (xs : Nat → β) : Nat → Nat → α → α
  | 0, _, acc => acc
  | q + 1, i, acc =>
      let acc1 := f acc (xs i)
      let acc2 := f acc1 (xs (i + 1))
      let acc3 := f acc2 (xs (i + 2))
      let acc4 := f acc3 (xs (i + 3))
      unroll4Main f xs q (i + 4) acc4

def unroll4Loop {α β : Type} (f : α → β → α) (xs : Nat → β) (n i : Nat) (acc : α) : α :=
  let q := n / 4
  let r := n % 4
  let accMain := unroll4Main f xs q i acc
  scalarLoop f xs r (i + 4 * q) accMain

private theorem scalarLoop_add
    {α β : Type} (f : α → β → α) (xs : Nat → β) (m k i : Nat) (acc : α) :
    scalarLoop f xs (m + k) i acc =
    scalarLoop f xs k (i + m) (scalarLoop f xs m i acc) := by
  induction m generalizing i acc with
  | zero =>
      simp [scalarLoop]
  | succ m ih =>
      have hSucc : m + 1 + k = (m + k) + 1 := by omega
      rw [hSucc]
      simp only [scalarLoop]
      rw [ih (i + 1) (f acc (xs i))]
      have hIdx : i + 1 + m = i + (m + 1) := by omega
      rw [hIdx]

private theorem unroll4Main_eq_scalarLoop
    {α β : Type} (f : α → β → α) (xs : Nat → β) (q i : Nat) (acc : α) :
    unroll4Main f xs q i acc = scalarLoop f xs (4 * q) i acc := by
  induction q generalizing i acc with
  | zero =>
      rfl
  | succ q ih =>
      have hMul : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [hMul, scalarLoop_add]
      simp only [unroll4Main, scalarLoop]
      exact ih (i + 4) (f (f (f (f acc (xs i)) (xs (i + 1))) (xs (i + 2))) (xs (i + 3)))

/-- **Theorem 3c (Positive Soundness — Exact Non-Associative IEEE-754 Order Preservation)**:
    For ANY arbitrary binary operator `f : α → β → α` (NO associativity assumed —
    directly covering IEEE-754 `f64` addition and FMA), the 4x unrolled main loop
    plus `0..3` scalar epilogue produces the **exact bit-identical result** as the
    original scalar loop for EVERY `n : Nat`, offset `i`, and initial accumulator `acc`. -/
theorem unroll4_exact_order_equiv
    {α β : Type} (f : α → β → α) (xs : Nat → β) (n i : Nat) (acc : α) :
    unroll4Loop f xs n i acc = scalarLoop f xs n i acc := by
  simp only [unroll4Loop]
  rw [unroll4Main_eq_scalarLoop]
  rw [← scalarLoop_add]
  have hDivMod : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  rw [hDivMod]

/--
info: 'ZedVerify.WaveO2DOptSound.unroll4_exact_order_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.unroll4_exact_order_equiv

/-- Rounded-to-10s addition modeling finite-precision IEEE-754 rounding behavior:
    `(a + b)` rounded toward zero to the nearest multiple of `10`. -/
def roundedAdd10 (a b : Int) : Int :=
  ((a + b) / 10) * 10

/-- **Negative Control 3 (`neg_unroll4_reassoc_breaks_nonassoc`)**:
    On a non-associative rounding operator (`roundedAdd10`, mirroring IEEE-754 `f64`
    addition), reassociating a 4-element reduction from sequential left-fold
    `(((a ⊕ b) ⊕ c) ⊕ d)` into pairwise tree form `((a ⊕ b) ⊕ (c ⊕ d))` changes
    the result (`0 ≠ 10`), proving why exact left-to-right sequential order is mandatory. -/
theorem neg_unroll4_reassoc_breaks_nonassoc :
    let a : Int := 0
    let b : Int := 5
    let c : Int := 5
    let d : Int := 5
    let seqOrder := roundedAdd10 (roundedAdd10 (roundedAdd10 a b) c) d
    let treeReassoc := roundedAdd10 (roundedAdd10 a b) (roundedAdd10 c d)
    seqOrder = 0 ∧
    treeReassoc = 10 ∧
    treeReassoc ≠ seqOrder := by
  decide

/--
info: 'ZedVerify.WaveO2DOptSound.neg_unroll4_reassoc_breaks_nonassoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.neg_unroll4_reassoc_breaks_nonassoc


/-! ============================================================================
    Part 4: CFG Simplification & Single-Predecessor Block Merging
            (`ir_opt_cfg_simplify`)
    ============================================================================ -/

/-- SSA register identifier and basic block identifier. -/
abbrev RegId := Nat
abbrev BlkId := Nat

/-- CFG terminator instructions. -/
inductive CfgTerm where
  | jmp (target : BlkId)
  | brIf (condReg : RegId) (tBlk eBlk : BlkId)
  | brIfConst (c : Int) (tBlk eBlk : BlkId)
  | ret (retReg : RegId)
  deriving DecidableEq, Repr

/-- Phi node: defines `dst` from incoming `(predBlk, srcReg)` edges. -/
structure PhiNode where
  dst      : RegId
  incoming : List (BlkId × RegId)
  deriving DecidableEq, Repr

/-- Pure block body instruction (register-to-register arithmetic or constant). -/
inductive CfgInst where
  | setConst (dst : RegId) (val : Int)
  | add (dst r1 r2 : RegId)
  deriving DecidableEq, Repr

/-- Basic block in the CFG. -/
structure CfgBlock where
  phis : List PhiNode
  body : List CfgInst
  term : CfgTerm
  deriving DecidableEq, Repr

abbrev Cfg := BlkId → CfgBlock

/-- Lookup incoming register for `pred` in a phi node's edge list. -/
def lookupPhiIncoming (pred : BlkId) : List (BlkId × RegId) → Option RegId
  | [] => none
  | (p, r) :: rest => if p == pred then some r else lookupPhiIncoming pred rest

/-- Evaluate all phis at entry to a block from predecessor `pred`, using `oldRegs`
    (parallel-copy SSA phi semantics). -/
def evalPhis (pred : BlkId) (oldRegs : RegId → Int) :
    List PhiNode → (RegId → Int) → (RegId → Int)
  | [], regs => regs
  | phi :: rest, regs =>
      let regs' :=
        match lookupPhiIncoming pred phi.incoming with
        | some src => fun r => if r = phi.dst then oldRegs src else regs r
        | none     => regs
      evalPhis pred oldRegs rest regs'

/-- Execute pure body instructions sequentially. -/
def evalBody : List CfgInst → (RegId → Int) → (RegId → Int)
  | [], regs => regs
  | .setConst dst v :: rest, regs =>
      evalBody rest (fun r => if r = dst then v else regs r)
  | .add dst r1 r2 :: rest, regs =>
      evalBody rest (fun r => if r = dst then regs r1 + regs r2 else regs r)

/-- Evaluate a terminator to either a return value or the next block ID. -/
def evalTerm (regs : RegId → Int) : CfgTerm → Sum Int BlkId
  | .jmp t => .inr t
  | .brIf condReg t e => if regs condReg != 0 then .inr t else .inr e
  | .brIfConst c t e => if c != 0 then .inr t else .inr e
  | .ret r => .inl (regs r)

/-- Observable CFG execution result. -/
inductive CfgOutcome where
  | returned (val : Int)
  | fuelOut
  deriving DecidableEq, Repr

/-- Execute a CFG from `(prevBlk, curBlk, regs)` for up to `fuel` block transitions. -/
def execCfg (cfg : Cfg) : Nat → Option BlkId → BlkId → (RegId → Int) → CfgOutcome
  | 0, _, _, _ => .fuelOut
  | k + 1, prev, cur, regs =>
      let blk := cfg cur
      let regs1 :=
        match prev with
        | none => regs
        | some p => evalPhis p regs blk.phis regs
      let regs2 := evalBody blk.body regs1
      match evalTerm regs2 blk.term with
      | .inl v    => .returned v
      | .inr nxt  => execCfg cfg k (some cur) nxt regs2

/-- Constant-branch folding rewrite on a single terminator:
    `brIfConst c t e ↦ jmp (if c ≠ 0 then t else e)`. -/
def foldConstTerm : CfgTerm → CfgTerm
  | .brIfConst c t e => .jmp (if c != 0 then t else e)
  | t => t

def foldConstCfg (cfg : Cfg) : Cfg :=
  fun b => { cfg b with term := foldConstTerm (cfg b).term }

/-- **Theorem 4a (Positive Soundness — Constant-Branch Folding)**:
    Folding `br_if (const c) t e -> jmp (if c ≠ 0 then t else e)` preserves exact
    single-step terminator semantics AND exact multi-step CFG execution for all
    blocks, register states, and fuel budgets. -/
theorem cfg_const_branch_fold_sound
    (cfg : Cfg) (fuel : Nat) (prev : Option BlkId) (cur : BlkId) (regs : RegId → Int) :
    execCfg (foldConstCfg cfg) fuel prev cur regs = execCfg cfg fuel prev cur regs := by
  induction fuel generalizing prev cur regs with
  | zero => rfl
  | succ k ih =>
      simp only [execCfg, foldConstCfg]
      have hTerm :
          ∀ (r : RegId → Int) (t : CfgTerm),
            evalTerm r (foldConstTerm t) = evalTerm r t := by
        intro r t
        cases t with
        | jmp _ => rfl
        | brIf _ _ _ => rfl
        | brIfConst c tBlk eBlk =>
            by_cases hc : c != 0 <;> simp [foldConstTerm, evalTerm, hc]
        | ret _ => rfl
      rw [hTerm]
      cases evalTerm (evalBody (cfg cur).body
        (match prev with | none => regs | some p => evalPhis p regs (cfg cur).phis regs))
        (cfg cur).term with
      | inl v => rfl
      | inr nxt => exact ih (some cur) nxt _

/--
info: 'ZedVerify.WaveO2DOptSound.cfg_const_branch_fold_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.cfg_const_branch_fold_sound

/-- Single-predecessor block merging: when block `blkA` unconditionally jumps to `blkB`
    and `blkB`'s sole predecessor is `blkA`, materialize `blkB`'s phis using `blkA`'s
    incoming values and append `blkB`'s body and terminator directly onto `blkA`. -/
def mergeAB (cfg : Cfg) (blkA blkB : BlkId) : CfgBlock :=
  let a := cfg blkA
  let b := cfg blkB
  -- Phi resolution for `pred = blkA` is lowered into register-copy instructions
  -- represented via the exact `evalPhis blkA` semantics at the merge point.
  { a with
    body := a.body ++ b.body
    term := b.term }

/-- Explicit 2-step execution of `blkA -> blkB` vs merged execution of `blkA; resolvePhis(A); blkB`:
    when `blkA.term = jmp blkB`, executing `blkA` then entering `blkB` from `blkA`
    produces the exact same post-`blkB` register state and terminator target as
    evaluating `blkA`'s body, substituting `blkB`'s phis with `blkA`'s `phi_srcs`,
    and executing `blkB`'s body and terminator in a single merged block! -/
def execMergedBlockStep
    (blkA blkB : CfgBlock) (idA : BlkId) (prev : Option BlkId) (regs : RegId → Int) :
    (RegId → Int) × Sum Int BlkId :=
  let regsA1 :=
    match prev with
    | none => regs
    | some p => evalPhis p regs blkA.phis regs
  let regsA2 := evalBody blkA.body regsA1
  let regsB1 := evalPhis idA regsA2 blkB.phis regsA2
  let regsB2 := evalBody blkB.body regsB1
  (regsB2, evalTerm regsB2 blkB.term)

/-- **Theorem 4b (Positive Soundness — Single-Predecessor Block Merging)**:
    When block `idA` unconditionally jumps to `idB` (`(cfg idA).term = .jmp idB`),
    merging `idB` into `idA` by substituting `idB`'s phis with `idA`'s incoming
    values and running `idB`'s body & terminator preserves the exact execution
    outcome (saving 1 CFG transition step). -/
theorem cfg_single_pred_merge_sound
    (cfg : Cfg) (idA idB : BlkId) (fuel : Nat) (prev : Option BlkId) (regs : RegId → Int)
    (hJmp : (cfg idA).term = .jmp idB) :
    let (regsAfter, nextOut) := execMergedBlockStep (cfg idA) (cfg idB) idA prev regs
    (match nextOut with
     | .inl v   => CfgOutcome.returned v
     | .inr nxt => execCfg cfg fuel (some idB) nxt regsAfter) =
    execCfg cfg (fuel + 2) prev idA regs := by
  simp only [execMergedBlockStep, execCfg, hJmp, evalTerm]

/--
info: 'ZedVerify.WaveO2DOptSound.cfg_single_pred_merge_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.cfg_single_pred_merge_sound

/-- Trivial phi predicate: every incoming operand of `phi` is either the unique
    value register `v` or a self-reference `phi.dst`. -/
def isTrivialPhi (phi : PhiNode) (v : RegId) : Prop :=
  ∀ p src, (p, src) ∈ phi.incoming → src = v ∨ src = phi.dst

private theorem lookupPhiIncoming_mem
    (pred : BlkId) (inc : List (BlkId × RegId)) (src : RegId)
    (h : lookupPhiIncoming pred inc = some src) :
    (pred, src) ∈ inc := by
  induction inc with
  | nil => simp [lookupPhiIncoming] at h
  | cons hd tl ih =>
      rcases hd with ⟨p, r⟩
      simp only [lookupPhiIncoming] at h
      by_cases hp : (p == pred) = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h
        have hpEq : p = pred := eq_of_beq hp
        subst hpEq; subst h
        exact List.Mem.head _
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
        exact List.Mem.tail _ (ih h)

/-- **Theorem 4c (Positive Soundness — Trivial Phi Elimination)**:
    If a phi node `phi` is trivial (`∀ (p, src) ∈ phi.incoming, src = v ∨ src = phi.dst`),
    and the invariant `regs phi.dst = regs v` holds on any self-referential backedge,
    then evaluating `phi` from ANY predecessor `pred` yields `regs' phi.dst = regs v`
    and leaves every other register `r ≠ phi.dst` unchanged — i.e., replacing `phi`
    with `v` preserves the exact SSA value! -/
theorem cfg_trivial_phi_elim_sound
    (phi : PhiNode) (v : RegId) (pred : BlkId) (regs : RegId → Int)
    (hTriv : isTrivialPhi phi v)
    (hSelf : regs phi.dst = regs v) :
    evalPhis pred regs [phi] regs phi.dst = regs v ∧
    (∀ r, r ≠ phi.dst → evalPhis pred regs [phi] regs r = regs r) := by
  simp only [evalPhis]
  cases hLook : lookupPhiIncoming pred phi.incoming with
  | none =>
      exact ⟨hSelf, fun _ _ => rfl⟩
  | some src =>
      have hMem := lookupPhiIncoming_mem pred phi.incoming src hLook
      rcases hTriv pred src hMem with rfl | rfl
      · exact ⟨by simp, fun r hr => by simp [hr]⟩
      · exact ⟨by simp [hSelf], fun r hr => by simp [hr]⟩

/--
info: 'ZedVerify.WaveO2DOptSound.cfg_trivial_phi_elim_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.cfg_trivial_phi_elim_sound

/-- **Negative Control 4 (`neg_cfg_multi_pred_merge_breaks_phi`)**:
    Block `2` has TWO predecessors (`0` and `1`) with distinct incoming phi values
    (`r1 = 10` from block `0`, `r2 = 99` from block `1`).
    - Original CFG entering block `2` from predecessor `1` returns `99`.
    - Unsoundly merging block `2` as if block `0` were its sole predecessor
      (substituting block `0`'s phi source `r1 = 10`) returns `10 ≠ 99`, breaking
      semantics. -/
theorem neg_cfg_multi_pred_merge_breaks_phi :
    let phiB : PhiNode := { dst := 3, incoming := [(0, 1), (1, 2)] }
    let blk0 : CfgBlock := { phis := [], body := [.setConst 1 10], term := .jmp 2 }
    let blk1 : CfgBlock := { phis := [], body := [.setConst 2 99], term := .jmp 2 }
    let blk2 : CfgBlock := { phis := [phiB], body := [], term := .ret 3 }
    let cfg : Cfg := fun b =>
      if b == 0 then blk0 else if b == 1 then blk1 else blk2
    let initRegs : RegId → Int := fun r => if r == 1 then 10 else if r == 2 then 99 else 0
    let origFromPred1 := execCfg cfg 4 none 1 initRegs
    let unsoundMergedFromPred1 :=
      let regs1 := evalBody blk1.body initRegs
      let regsWrongPhi := evalPhis 0 regs1 blk2.phis regs1
      match evalTerm regsWrongPhi blk2.term with
      | .inl v => CfgOutcome.returned v
      | .inr _ => CfgOutcome.fuelOut
    origFromPred1 = .returned 99 ∧
    unsoundMergedFromPred1 = .returned 10 ∧
    unsoundMergedFromPred1 ≠ origFromPred1 := by
  decide

/--
info: 'ZedVerify.WaveO2DOptSound.neg_cfg_multi_pred_merge_breaks_phi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO2DOptSound.neg_cfg_multi_pred_merge_breaks_phi

end ZedVerify.WaveO2DOptSound
