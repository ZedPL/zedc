/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-Block Small-Helper Inlining (`ir_opt_inline_multi`) Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MultiBlockInlineSound.lean
  Mirrors:
    zed/selfhost/stage1_driver/ir_opt_inline.zed (`inline_multi_block_call`,
      `call_site_ok`, `scan_callee_meta`)
    zed/selfhost/stage1_driver/ir_opt_inline_multi.zed
      (`inline_callee_targets_blk0`, `emit_mapped_inst`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing exact semantic preservation of
  multi-block small-helper function inlining:

    Part 1 — Multi-Block CFG IR, Register/RC Heap State & Operational Semantics
      - `Inst`, `Term`, `Block`, `MachineState`, `Outcome`
      - `stepInst`, `stepInsts`, `applyPhis`, `evalCfg`
      - `stepInsts_append`, `evalCfg_mono`

    Part 2 — Multi-Block Inlining Transformation (`inlineMulti`) & Renaming
      - `renameInst`, `remapCalleeTerm`, `cloneCalleeBlock`
      - `CallSiteSpec`, `CalleeCfg`, `CalleeClosed`, `CalleeNoEntryBackedge`
      - `buildInlinedBlocksM1` (`m = 1` entry trampoline)
      - `buildInlinedBlocksM0` (`m = 0` fused entry when `¬ calleeTargetsBlk0`)

    Part 3 — Lock-Step Multi-Block Simulation & Semantic Preservation
      - `StateRel` (callee vreg agreement + caller live vreg preservation + exact RC equality)
      - `stepInst_rename_sim`, `stepInsts_rename_sim`, `applyPhisFrom_rename_sim`
      - `SimOutcome`, `callee_multi_block_sim`, `callee_multi_block_sim_return_exact`
      - `inline_multi_m1_sound`: full caller prefix + trampoline + multi-block callee + continuation
      - `inline_multi_m0_sound`: fused-entry (`m = 0`) soundness under `CalleeNoEntryBackedge`

    Part 4 — Perceus RC Balance Preservation & Post-Inline RC Cancellation
      - `rcDeltaInst`, `rcDeltaInsts`, `stepInst_rc_delta`, `stepInsts_rc_delta`
      - `rcDeltaInsts_rename`, `CalleeRcBalanced`
      - `inline_multi_preserves_rc_balance_return`, `_trap`, `_throw`
      - `rc_inc_dec_cancel_sound` (`[rcInc h, rcDec h] ≡ []`)

    Part 5 — Exact `ir_opt_inline.zed` Indexing, Block-Layout & Guard Verification
      - `gvMap`, `fvMap`, `mapBlk` injectivity and pairwise disjointness
      - `m = 1` and `m = 0` block-index disjointness with `contBlk = cb + kBlks + m`
      - `CallSiteGuards` (`@cryptosafe`, `host_features`, non-recursion, budget bounds)

    Part 6 — Fail-Closed Negative-Control Counterexamples (`¬ ...`)
      - `neg_vreg_collision_clobbers_caller_live`
      - `neg_missing_blk0_trampoline_reexecutes_prefix`
      - `neg_missing_phi_merge_multi_return_unsound`
      - `neg_dropped_trap_edge_unsound`
      - `neg_rc_dec_inc_reorder_unsound`
      - `neg_unbalanced_rc_on_return_branch_leaks`

    Part 7 — Kernel-Checked Executable Witnesses (`by decide`)
      - Diamond multi-return callee with balanced RC ops (both branches)
      - Loop callee targeting block 0 (`m = 1` trampoline)
      - Mid-block trap and escaping `throwTo` routed to caller unwind handler

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MultiBlockInlineSound.lean
-/

namespace ZedVerify.MultiBlockInlineSound

/-! ============================================================================
    Part 1: Multi-Block CFG IR, Register/RC Heap State & Operational Semantics
    ============================================================================ -/

/-- Virtual register (SSA value index). -/
abbrev VReg := Nat

/-- Basic block identifier. -/
abbrev BlockId := Nat

/-- Reference-counted heap object identifier. -/
abbrev HeapId := Nat

/-- Exception or trap tag identifier. -/
abbrev ExcTag := Nat

/-- Runtime scalar/handle word value. -/
abbrev Val := Int

/-- Reserved trap tag for reference-count underflow (`rcDec` when RC = 0). -/
def RC_UNDERFLOW_TAG : ExcTag := 9001

/-- Straight-line Low-ZIR instructions modeled inside basic blocks. -/
inductive Inst where
  | const   (dst : VReg) (k : Val)
  | mov     (dst : VReg) (src : VReg)
  | add     (dst : VReg) (lhs rhs : VReg)
  | sub     (dst : VReg) (lhs rhs : VReg)
  | cmpLt   (dst : VReg) (lhs rhs : VReg)
  | rcInc   (obj : HeapId)
  | rcDec   (obj : HeapId)
  | mayTrap (cond : VReg) (tag : ExcTag)
  deriving DecidableEq, Repr

/-- Basic-block terminators, including parallel PHI edge assignments (`jmp`),
    conditional branches (`brIf`), multi-block returns (`ret`), unconditional
    traps (`trap`), and structured exception/unwind edges (`throwTo`). -/
inductive Term where
  | jmp     (target : BlockId) (phis : List (VReg × VReg))
  | brIf    (cond : VReg) (thenBlk : BlockId) (elseBlk : BlockId)
  | ret     (rv : VReg)
  | trap    (tag : ExcTag)
  | throwTo (tag : ExcTag) (handler : Option BlockId)
  deriving DecidableEq, Repr

/-- A single CFG basic block: straight-line instructions followed by a terminator. -/
structure Block where
  insts : List Inst
  term  : Term
  deriving DecidableEq, Repr

/-- Total register file and Perceus RC heap table. -/
structure MachineState where
  regs : VReg → Val
  rc   : HeapId → Nat

/-- Functional register update. -/
def setReg (regs : VReg → Val) (r : VReg) (v : Val) : VReg → Val :=
  fun x => if x = r then v else regs x

theorem setReg_self (regs : VReg → Val) (r : VReg) (v : Val) :
    setReg regs r v r = v := by
  simp [setReg]

theorem setReg_ne (regs : VReg → Val) (r x : VReg) (v : Val) (h : x ≠ r) :
    setReg regs r v x = regs x := by
  simp [setReg, h]

/-- Functional RC increment on heap object `obj`. -/
def incRc (rc : HeapId → Nat) (obj : HeapId) : HeapId → Nat :=
  fun h => if h = obj then rc h + 1 else rc h

/-- Functional RC decrement on heap object `obj` (guarded by `rc obj > 0` in `stepInst`). -/
def decRc (rc : HeapId → Nat) (obj : HeapId) : HeapId → Nat :=
  fun h => if h = obj then rc h - 1 else rc h

/-- Single-instruction step; returns `Except.error (tag, rc)` on trap/RC underflow,
    preserving the exact RC heap snapshot at the point of the fault. -/
def stepInst (st : MachineState) : Inst → Except (ExcTag × (HeapId → Nat)) MachineState
  | .const dst k =>
      .ok { st with regs := setReg st.regs dst k }
  | .mov dst src =>
      .ok { st with regs := setReg st.regs dst (st.regs src) }
  | .add dst lhs rhs =>
      .ok { st with regs := setReg st.regs dst (st.regs lhs + st.regs rhs) }
  | .sub dst lhs rhs =>
      .ok { st with regs := setReg st.regs dst (st.regs lhs - st.regs rhs) }
  | .cmpLt dst lhs rhs =>
      .ok { st with regs := setReg st.regs dst (if st.regs lhs < st.regs rhs then 1 else 0) }
  | .rcInc obj =>
      .ok { st with rc := incRc st.rc obj }
  | .rcDec obj =>
      if st.rc obj = 0 then
        .error (RC_UNDERFLOW_TAG, st.rc)
      else
        .ok { st with rc := decRc st.rc obj }
  | .mayTrap cond tag =>
      if st.regs cond = 0 then
        .error (tag, st.rc)
      else
        .ok st

/-- Execute a list of instructions sequentially, stopping immediately at the first trap. -/
def stepInsts (st : MachineState) : List Inst → Except (ExcTag × (HeapId → Nat)) MachineState
  | [] => .ok st
  | i :: rest =>
      match stepInst st i with
      | .error e => .error e
      | .ok st' => stepInsts st' rest

theorem stepInsts_append (st : MachineState) (xs ys : List Inst) :
    stepInsts st (xs ++ ys) =
      match stepInsts st xs with
      | .error e => .error e
      | .ok st' => stepInsts st' ys := by
  induction xs generalizing st with
  | nil => simp [stepInsts]
  | cons x xs ih =>
    simp only [List.cons_append, stepInsts]
    cases stepInst st x with
    | error e => rfl
    | ok st' => exact ih st'

/-- Parallel PHI / block-parameter assignment on a `jmp` edge:
    all source vregs are read from the pre-jump register file `oldRegs`. -/
def applyPhisFrom (oldRegs : VReg → Val) (curRegs : VReg → Val) :
    List (VReg × VReg) → (VReg → Val)
  | [] => curRegs
  | (d, s) :: rest => applyPhisFrom oldRegs (setReg curRegs d (oldRegs s)) rest

def applyPhis (regs : VReg → Val) (phis : List (VReg × VReg)) : VReg → Val :=
  applyPhisFrom regs regs phis

/-- Observable outcome of evaluating a CFG function. -/
inductive Outcome where
  | returned  (val : Val) (st : MachineState)
  | trapped   (tag : ExcTag) (rc : HeapId → Nat)
  | threw     (tag : ExcTag) (rc : HeapId → Nat)
  | stuck
  | outOfFuel

/-- Fuel-indexed big-step operational semantics for a multi-block CFG. -/
def evalCfg (fuel : Nat) (blocks : BlockId → Option Block)
    (cur : BlockId) (st : MachineState) : Outcome :=
  match fuel with
  | 0 => .outOfFuel
  | n + 1 =>
      match blocks cur with
      | none => .stuck
      | some blk =>
          match stepInsts st blk.insts with
          | .error (tag, rc') => .trapped tag rc'
          | .ok st' =>
              match blk.term with
              | .jmp target phis =>
                  evalCfg n blocks target { st' with regs := applyPhis st'.regs phis }
              | .brIf cond tBlk eBlk =>
                  evalCfg n blocks (if st'.regs cond ≠ 0 then tBlk else eBlk) st'
              | .ret rv =>
                  .returned (st'.regs rv) st'
              | .trap tag =>
                  .trapped tag st'.rc
              | .throwTo _ (some hBlk) =>
                  evalCfg n blocks hBlk st'
              | .throwTo tag none =>
                  .threw tag st'.rc

/-- Fuel monotonicity: once `evalCfg` reaches any terminating outcome (`≠ .outOfFuel`),
    providing additional fuel produces the exact same outcome. -/
theorem evalCfg_mono (blocks : BlockId → Option Block) :
    ∀ (f1 f2 : Nat) (cur : BlockId) (st : MachineState),
      f1 ≤ f2 →
      evalCfg f1 blocks cur st ≠ .outOfFuel →
      evalCfg f2 blocks cur st = evalCfg f1 blocks cur st := by
  intro f1
  induction f1 with
  | zero =>
    intro _ _ _ _ hne
    exact False.elim (hne rfl)
  | succ n ih =>
    intro f2 cur st hle hne
    cases f2 with
    | zero => omega
    | succ m =>
      have hnm : n ≤ m := Nat.le_of_succ_le_succ hle
      simp only [evalCfg] at hne ⊢
      cases hBlk : blocks cur with
      | none => rfl
      | some blk =>
        simp only [hBlk] at hne ⊢
        cases hStep : stepInsts st blk.insts with
        | error e => rfl
        | ok st' =>
          simp only [hStep] at hne ⊢
          cases hTerm : blk.term with
          | jmp target phis =>
            simp only [hTerm] at hne ⊢
            exact ih m target { st' with regs := applyPhis st'.regs phis } hnm hne
          | brIf cond tBlk eBlk =>
            simp only [hTerm] at hne ⊢
            exact ih m (if st'.regs cond ≠ 0 then tBlk else eBlk) st' hnm hne
          | ret rv => rfl
          | trap tag => rfl
          | throwTo tag handler =>
            cases handler with
            | none => rfl
            | some hBlk =>
              simp only [hTerm] at hne ⊢
              exact ih m hBlk st' hnm hne

/-- Register-value destination (if any) written by an instruction. -/
def instDst? : Inst → Option VReg
  | .const dst _     => some dst
  | .mov dst _       => some dst
  | .add dst _ _     => some dst
  | .sub dst _ _     => some dst
  | .cmpLt dst _ _   => some dst
  | .rcInc _         => none
  | .rcDec _         => none
  | .mayTrap _ _     => none

/-- All vregs written by a terminator (PHI destinations). -/
def termWrites : Term → List VReg
  | .jmp _ phis => phis.map Prod.fst
  | _           => []

/-- All successor block IDs directly targeted by a terminator. -/
def termTargets : Term → List BlockId
  | .jmp t _          => [t]
  | .brIf _ t e       => [t, e]
  | .ret _            => []
  | .trap _           => []
  | .throwTo _ someH  => match someH with | some h => [h] | none => []

/-! ============================================================================
    Part 2: Multi-Block Inlining Transformation (`inlineMulti`) & Renaming
    ============================================================================ -/

/-- Rename all vregs inside an instruction using `vmap`. -/
def renameInst (vmap : VReg → VReg) : Inst → Inst
  | .const dst k       => .const (vmap dst) k
  | .mov dst src       => .mov (vmap dst) (vmap src)
  | .add dst lhs rhs   => .add (vmap dst) (vmap lhs) (vmap rhs)
  | .sub dst lhs rhs   => .sub (vmap dst) (vmap lhs) (vmap rhs)
  | .cmpLt dst lhs rhs => .cmpLt (vmap dst) (vmap lhs) (vmap rhs)
  | .rcInc obj         => .rcInc obj
  | .rcDec obj         => .rcDec obj
  | .mayTrap cond tag  => .mayTrap (vmap cond) tag

/-- Remap a callee terminator for multi-block inlining:
    - `jmp` / `brIf` remap block targets via `bmap` and vregs via `vmap`.
    - `ret rv` is rewritten to `jmp contBlk [(contBp, vmap rv)]`, merging all
      callee return blocks into a single continuation PHI block.
    - `trap tag` is preserved verbatim.
    - `throwTo tag (some h)` remaps `h` to `bmap h` (intra-callee handler).
    - `throwTo tag none` routes escaping exceptions to `callHandler` (caller unwind
      handler, or `none` if exceptions propagate out of the caller). -/
def remapCalleeTerm (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (contBlk : BlockId) (contBp : VReg) (callHandler : Option BlockId) : Term → Term
  | .jmp target phis =>
      .jmp (bmap target) (phis.map (fun p => (vmap p.1, vmap p.2)))
  | .brIf cond tBlk eBlk =>
      .brIf (vmap cond) (bmap tBlk) (bmap eBlk)
  | .ret rv =>
      .jmp contBlk [(contBp, vmap rv)]
  | .trap tag =>
      .trap tag
  | .throwTo tag (some hBlk) =>
      .throwTo tag (some (bmap hBlk))
  | .throwTo tag none =>
      .throwTo tag callHandler

/-- Clone a single callee basic block with fresh vregs/labels and multi-return PHI merge. -/
def cloneCalleeBlock (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (contBlk : BlockId) (contBp : VReg) (callHandler : Option BlockId)
    (blk : Block) : Block :=
  { insts := blk.insts.map (renameInst vmap)
    term  := remapCalleeTerm vmap bmap contBlk contBp callHandler blk.term }

/-- Caller call-site split specification:
    the caller block `cb` is split around `dst := call callee(args)` into
    `preInsts` (before the call) and `contBlk` (running `postInsts` + `postTerm`
    with `contBp` receiving the callee's return value). -/
structure CallSiteSpec where
  cb          : BlockId
  preInsts    : List Inst
  callDst     : VReg
  callHandler : Option BlockId
  contBlk     : BlockId
  contBp      : VReg
  contBlock   : Block

/-- A multi-block callee CFG with an explicit domain predicate `inCalleeBlk`
    (e.g., `fun b => b < kBlks`) and entry block `entry`. -/
structure CalleeCfg where
  entry       : BlockId
  blocks      : BlockId → Option Block
  inCalleeBlk : BlockId → Prop

/-- Callee CFG is closed under internal branch/jump/handler edges. -/
def CalleeClosed (g : CalleeCfg) : Prop :=
  g.inCalleeBlk g.entry ∧
  ∀ b blk, g.inCalleeBlk b → g.blocks b = some blk →
    ∀ t ∈ termTargets blk.term, g.inCalleeBlk t

/-- Predicate: no block in callee `g` jumps, branches, or unwinds back to `g.entry`
    (corresponds to `!callee_targets_blk0(g)` in `ir_opt_inline.zed`). -/
def CalleeNoEntryBackedge (g : CalleeCfg) : Prop :=
  ∀ b blk, g.inCalleeBlk b → g.blocks b = some blk →
    g.entry ∉ termTargets blk.term

/-- All vregs written in callee `g` are mapped outside `callerLive` and away from `contBp`. -/
def CalleeWritesDisjointFrom (g : CalleeCfg) (vmap : VReg → VReg)
    (callerLive : VReg → Prop) (contBp : VReg) : Prop :=
  ∀ b blk, g.inCalleeBlk b → g.blocks b = some blk →
    (∀ i ∈ blk.insts, ∀ d, instDst? i = some d →
      ¬ callerLive (vmap d) ∧ vmap d ≠ contBp) ∧
    (∀ d ∈ termWrites blk.term,
      ¬ callerLive (vmap d) ∧ vmap d ≠ contBp)

/-- `vmap` is injective on all vregs written in `g`: no distinct callee vreg `v`
    collides with any written destination `vmap d`. -/
def VMapInjectiveOnWrites (g : CalleeCfg) (vmap : VReg → VReg) : Prop :=
  ∀ b blk, g.inCalleeBlk b → g.blocks b = some blk →
    (∀ i ∈ blk.insts, ∀ d, instDst? i = some d → ∀ v, vmap v = vmap d → v = d) ∧
    (∀ d ∈ termWrites blk.term, ∀ v, vmap v = vmap d → v = d)

/-- Block-mapping contract for `m = 1`: every callee block `gb` in `g`'s domain
    is present at `bmap gb` as its exact clone. -/
def ContainsClonedCallee (g : CalleeCfg) (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (contBlk : BlockId) (contBp : VReg) (callHandler : Option BlockId)
    (inlinedBlocks : BlockId → Option Block) : Prop :=
  ∀ gb, g.inCalleeBlk gb →
    inlinedBlocks (bmap gb) =
      (g.blocks gb).map (cloneCalleeBlock vmap bmap contBlk contBp callHandler)

/-- Block-mapping contract for `m = 0` (fused entry): every non-entry callee block
    `gb ≠ g.entry` is cloned at `bmap gb`, while `g.entry` is fused directly into `cb`. -/
def ContainsClonedCalleeNonEntry (g : CalleeCfg) (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (contBlk : BlockId) (contBp : VReg) (callHandler : Option BlockId)
    (inlinedBlocks : BlockId → Option Block) : Prop :=
  ∀ gb, g.inCalleeBlk gb → gb ≠ g.entry →
    inlinedBlocks (bmap gb) =
      (g.blocks gb).map (cloneCalleeBlock vmap bmap contBlk contBp callHandler)

/-- Concrete `m = 1` inlined CFG builder (with explicit entry trampoline from `cb` to `bmap g.entry`). -/
def buildInlinedBlocksM1
    (callerBlocks : BlockId → Option Block)
    (site : CallSiteSpec)
    (g : CalleeCfg)
    (kBlks : Nat)
    (vmap : VReg → VReg)
    (bmap : BlockId → BlockId)
    (bmapInv : BlockId → Option BlockId) : BlockId → Option Block :=
  fun b =>
    if b = site.cb then
      some { insts := site.preInsts, term := .jmp (bmap g.entry) [] }
    else if b = site.contBlk then
      some site.contBlock
    else
      match bmapInv b with
      | some gb =>
          if gb < kBlks then
            (g.blocks gb).map (cloneCalleeBlock vmap bmap site.contBlk site.contBp site.callHandler)
          else
            callerBlocks b
      | none =>
          callerBlocks b

/-- Concrete `m = 0` inlined CFG builder (fuses callee entry block into `site.cb`). -/
def buildInlinedBlocksM0
    (callerBlocks : BlockId → Option Block)
    (site : CallSiteSpec)
    (g : CalleeCfg)
    (gEntryBlk : Block)
    (kBlks : Nat)
    (vmap : VReg → VReg)
    (bmap : BlockId → BlockId)
    (bmapInv : BlockId → Option BlockId) : BlockId → Option Block :=
  fun b =>
    if b = site.cb then
      let clonedEntry := cloneCalleeBlock vmap bmap site.contBlk site.contBp site.callHandler gEntryBlk
      some { insts := site.preInsts ++ clonedEntry.insts, term := clonedEntry.term }
    else if b = site.contBlk then
      some site.contBlock
    else
      match bmapInv b with
      | some gb =>
          if gb < kBlks ∧ gb ≠ g.entry then
            (g.blocks gb).map (cloneCalleeBlock vmap bmap site.contBlk site.contBp site.callHandler)
          else
            callerBlocks b
      | none =>
          callerBlocks b

/-! ============================================================================
    Part 3: Lock-Step Multi-Block Simulation & Semantic Preservation
    ============================================================================ -/

/-- Simulation relation between the callee's isolated execution state `calleeSt`
    and the inlined execution state `inlinedSt`:
    1. Every callee vreg `v` has the same value in `inlinedSt` at `vmap v`.
    2. Every caller live vreg `u` retains its pre-call value `callerRegs u`.
    3. The Perceus RC heap table is identical (`inlinedSt.rc = calleeSt.rc`). -/
structure StateRel (vmap : VReg → VReg) (callerLive : VReg → Prop)
    (callerRegs : VReg → Val) (calleeSt inlinedSt : MachineState) : Prop where
  calleeAgree : ∀ v, inlinedSt.regs (vmap v) = calleeSt.regs v
  callerPres  : ∀ u, callerLive u → inlinedSt.regs u = callerRegs u
  rcEq        : inlinedSt.rc = calleeSt.rc

private theorem setReg_stateRel
    {vmap : VReg → VReg} {callerLive : VReg → Prop} {callerRegs : VReg → Val}
    {calleeSt inlinedSt : MachineState}
    (hRel : StateRel vmap callerLive callerRegs calleeSt inlinedSt)
    {d : VReg} {val : Val}
    (hInj : ∀ v, vmap v = vmap d → v = d)
    (hDisj : ¬ callerLive (vmap d)) :
    StateRel vmap callerLive callerRegs
      { calleeSt with regs := setReg calleeSt.regs d val }
      { inlinedSt with regs := setReg inlinedSt.regs (vmap d) val } := by
  refine ⟨?_, ?_, hRel.rcEq⟩
  · intro v
    by_cases hvd : v = d
    · subst hvd
      simp [setReg]
    · have hne : vmap v ≠ vmap d := fun heq => hvd (hInj v heq)
      simp [setReg, hvd, hne, hRel.calleeAgree v]
  · intro u hu
    have hne : u ≠ vmap d := fun heq => hDisj (heq ▸ hu)
    simp [setReg, hne, hRel.callerPres u hu]

/-- Single-instruction lock-step simulation under vreg renaming. -/
theorem stepInst_rename_sim
    {vmap : VReg → VReg} {callerLive : VReg → Prop} {callerRegs : VReg → Val}
    {calleeSt inlinedSt : MachineState}
    (hRel : StateRel vmap callerLive callerRegs calleeSt inlinedSt)
    (inst : Inst)
    (hInj : ∀ d, instDst? inst = some d → ∀ v, vmap v = vmap d → v = d)
    (hDisj : ∀ d, instDst? inst = some d → ¬ callerLive (vmap d)) :
    match stepInst calleeSt inst, stepInst inlinedSt (renameInst vmap inst) with
    | .ok c', .ok i' => StateRel vmap callerLive callerRegs c' i'
    | .error e1, .error e2 => e1 = e2
    | _, _ => False := by
  cases inst with
  | const dst k =>
    simp only [stepInst, renameInst]
    exact setReg_stateRel hRel (hInj dst rfl) (hDisj dst rfl)
  | mov dst src =>
    simp only [stepInst, renameInst, hRel.calleeAgree src]
    exact setReg_stateRel hRel (hInj dst rfl) (hDisj dst rfl)
  | add dst lhs rhs =>
    simp only [stepInst, renameInst, hRel.calleeAgree lhs, hRel.calleeAgree rhs]
    exact setReg_stateRel hRel (hInj dst rfl) (hDisj dst rfl)
  | sub dst lhs rhs =>
    simp only [stepInst, renameInst, hRel.calleeAgree lhs, hRel.calleeAgree rhs]
    exact setReg_stateRel hRel (hInj dst rfl) (hDisj dst rfl)
  | cmpLt dst lhs rhs =>
    simp only [stepInst, renameInst, hRel.calleeAgree lhs, hRel.calleeAgree rhs]
    exact setReg_stateRel hRel (hInj dst rfl) (hDisj dst rfl)
  | rcInc obj =>
    simp only [stepInst, renameInst]
    exact ⟨hRel.calleeAgree, hRel.callerPres, by rw [hRel.rcEq]⟩
  | rcDec obj =>
    simp only [stepInst, renameInst, hRel.rcEq]
    by_cases hz : calleeSt.rc obj = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      exact ⟨hRel.calleeAgree, hRel.callerPres, rfl⟩
  | mayTrap cond tag =>
    simp only [stepInst, renameInst, hRel.calleeAgree cond, hRel.rcEq]
    by_cases hz : calleeSt.regs cond = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      exact hRel

/-- Instruction-list lock-step simulation under vreg renaming. -/
theorem stepInsts_rename_sim
    {vmap : VReg → VReg} {callerLive : VReg → Prop} {callerRegs : VReg → Val}
    (insts : List Inst)
    {calleeSt inlinedSt : MachineState}
    (hRel : StateRel vmap callerLive callerRegs calleeSt inlinedSt)
    (hInj : ∀ i ∈ insts, ∀ d, instDst? i = some d → ∀ v, vmap v = vmap d → v = d)
    (hDisj : ∀ i ∈ insts, ∀ d, instDst? i = some d → ¬ callerLive (vmap d)) :
    match stepInsts calleeSt insts, stepInsts inlinedSt (insts.map (renameInst vmap)) with
    | .ok c', .ok i' => StateRel vmap callerLive callerRegs c' i'
    | .error e1, .error e2 => e1 = e2
    | _, _ => False := by
  induction insts generalizing calleeSt inlinedSt with
  | nil =>
    simp only [List.map_nil, stepInsts]
    exact hRel
  | cons i rest ih =>
    simp only [List.map_cons, stepInsts]
    have hStep := stepInst_rename_sim hRel i
      (fun d hd => hInj i (by simp) d hd)
      (fun d hd => hDisj i (by simp) d hd)
    cases hc : stepInst calleeSt i with
    | error e1 =>
      rw [hc] at hStep
      cases hi : stepInst inlinedSt (renameInst vmap i) with
      | error e2 =>
        rw [hi] at hStep
        exact hStep
      | ok i' =>
        rw [hi] at hStep
        exact False.elim hStep
    | ok c' =>
      rw [hc] at hStep
      cases hi : stepInst inlinedSt (renameInst vmap i) with
      | error e2 =>
        rw [hi] at hStep
        exact False.elim hStep
      | ok i' =>
        rw [hi] at hStep
        exact ih hStep
          (fun j hj => hInj j (by simp [hj]))
          (fun j hj => hDisj j (by simp [hj]))

/-- Parallel PHI assignment lock-step simulation under vreg renaming. -/
theorem applyPhisFrom_rename_sim
    {vmap : VReg → VReg} {callerLive : VReg → Prop} {callerRegs : VReg → Val}
    {oldCalleeRegs oldInlinedRegs : VReg → Val}
    (hOldAgree : ∀ v, oldInlinedRegs (vmap v) = oldCalleeRegs v)
    (phis : List (VReg × VReg))
    {curCalleeRegs curInlinedRegs : VReg → Val}
    (hCurAgree : ∀ v, curInlinedRegs (vmap v) = curCalleeRegs v)
    (hCurPres : ∀ u, callerLive u → curInlinedRegs u = callerRegs u)
    (hInj : ∀ d ∈ phis.map Prod.fst, ∀ v, vmap v = vmap d → v = d)
    (hDisj : ∀ d ∈ phis.map Prod.fst, ¬ callerLive (vmap d)) :
    (∀ v, applyPhisFrom oldInlinedRegs curInlinedRegs
            (phis.map (fun p => (vmap p.1, vmap p.2))) (vmap v) =
          applyPhisFrom oldCalleeRegs curCalleeRegs phis v) ∧
    (∀ u, callerLive u →
          applyPhisFrom oldInlinedRegs curInlinedRegs
            (phis.map (fun p => (vmap p.1, vmap p.2))) u = callerRegs u) := by
  induction phis generalizing curCalleeRegs curInlinedRegs with
  | nil =>
    exact ⟨hCurAgree, hCurPres⟩
  | cons p rest ih =>
    rcases p with ⟨d, s⟩
    simp only [List.map_cons, applyPhisFrom]
    have hInjD : ∀ v, vmap v = vmap d → v = d := hInj d (by simp)
    have hDisjD : ¬ callerLive (vmap d) := hDisj d (by simp)
    have hNextAgree : ∀ v,
        setReg curInlinedRegs (vmap d) (oldInlinedRegs (vmap s)) (vmap v) =
        setReg curCalleeRegs d (oldCalleeRegs s) v := by
      intro v
      rw [hOldAgree s]
      by_cases hvd : v = d
      · subst hvd; simp [setReg]
      · have hne : vmap v ≠ vmap d := fun heq => hvd (hInjD v heq)
        simp [setReg, hvd, hne, hCurAgree v]
    have hNextPres : ∀ u, callerLive u →
        setReg curInlinedRegs (vmap d) (oldInlinedRegs (vmap s)) u = callerRegs u := by
      intro u hu
      have hne : u ≠ vmap d := fun heq => hDisjD (heq ▸ hu)
      simp [setReg, hne, hCurPres u hu]
    exact ih hNextAgree hNextPres
      (fun d' hd' => hInj d' (by simp [hd']))
      (fun d' hd' => hDisj d' (by simp [hd']))

/-- Semantic simulation postcondition relating an uninlined callee `Outcome` to the
    inlined CFG's execution `inlinedOut`:
    - Normal returns from ANY callee return block merge into `contBlk` with
      `iCont.regs contBp = rv`, exact RC heap `c'.rc`, and all `callerLive` vregs intact.
    - Traps preserve exact `(tag, rc')`.
    - Uncaught throws preserve exact `(tag, rc')` when `callHandler = none`, or jump
      directly to `hBlk` with `rc'` and `callerLive` intact when `callHandler = some hBlk`. -/
def SimOutcome
    (callerLive : VReg → Prop) (callerRegs : VReg → Val)
    (contBlk : BlockId) (contBp : VReg) (callHandler : Option BlockId)
    (inlinedBlocks : BlockId → Option Block) (fuelCont : Nat)
    (calleeOut inlinedOut : Outcome) : Prop :=
  match calleeOut with
  | .returned rv c' =>
      ∃ (remFuel : Nat) (iCont : MachineState),
        fuelCont ≤ remFuel ∧
        iCont.regs contBp = rv ∧
        iCont.rc = c'.rc ∧
        (∀ u, callerLive u → iCont.regs u = callerRegs u) ∧
        inlinedOut = evalCfg remFuel inlinedBlocks contBlk iCont
  | .trapped tag rc' =>
      inlinedOut = .trapped tag rc'
  | .threw tag rc' =>
      match callHandler with
      | none =>
          inlinedOut = .threw tag rc'
      | some hBlk =>
          ∃ (remFuel : Nat) (iH : MachineState),
            fuelCont ≤ remFuel ∧
            iH.rc = rc' ∧
            (∀ u, callerLive u → iH.regs u = callerRegs u) ∧
            inlinedOut = evalCfg remFuel inlinedBlocks hBlk iH
  | .stuck =>
      inlinedOut = .stuck
  | .outOfFuel =>
      True

/-- **Master Theorem 3a (`callee_multi_block_sim`)**:
    Lock-step multi-block simulation of any cloned callee CFG `g` inside `inlinedBlocks`. -/
theorem callee_multi_block_sim
    (g : CalleeCfg)
    (vmap : VReg → VReg)
    (bmap : BlockId → BlockId)
    (callerLive : VReg → Prop)
    (callerRegs : VReg → Val)
    (contBlk : BlockId)
    (contBp : VReg)
    (callHandler : Option BlockId)
    (inlinedBlocks : BlockId → Option Block)
    (hClosed : CalleeClosed g)
    (hCloned : ContainsClonedCallee g vmap bmap contBlk contBp callHandler inlinedBlocks)
    (hInj : VMapInjectiveOnWrites g vmap)
    (hDisj : CalleeWritesDisjointFrom g vmap callerLive contBp)
    (hContBpDisj : ¬ callerLive contBp)
    (fuelCallee fuelCont : Nat) :
    ∀ (gb : BlockId) (calleeSt inlinedSt : MachineState),
      g.inCalleeBlk gb →
      StateRel vmap callerLive callerRegs calleeSt inlinedSt →
      SimOutcome callerLive callerRegs contBlk contBp callHandler inlinedBlocks fuelCont
        (evalCfg fuelCallee g.blocks gb calleeSt)
        (evalCfg (fuelCallee + fuelCont) inlinedBlocks (bmap gb) inlinedSt) := by
  induction fuelCallee with
  | zero =>
    intro gb calleeSt inlinedSt _ _
    simp [evalCfg, SimOutcome]
  | succ n ih =>
    intro gb calleeSt inlinedSt hInGb hRel
    have hFuel : n + 1 + fuelCont = (n + fuelCont) + 1 := by omega
    have hBlkEq := hCloned gb hInGb
    cases hGb : g.blocks gb with
    | none =>
      simp only [evalCfg, hFuel, hBlkEq, hGb, Option.map_none, SimOutcome]
    | some blk =>
      have hInjBlk := hInj gb blk hInGb hGb
      have hDisjBlk := hDisj gb blk hInGb hGb
      have hTargets := hClosed.2 gb blk hInGb hGb
      have hInstSim := stepInsts_rename_sim blk.insts hRel hInjBlk.1
        (fun i hi d hd => (hDisjBlk.1 i hi d hd).1)
      simp only [evalCfg, hFuel, hBlkEq, hGb, Option.map_some, cloneCalleeBlock]
      cases hStepC : stepInsts calleeSt blk.insts with
      | error e1 =>
        rw [hStepC] at hInstSim
        cases hStepI : stepInsts inlinedSt (blk.insts.map (renameInst vmap)) with
        | error e2 =>
          rw [hStepI] at hInstSim
          rcases e1 with ⟨tag1, rc1⟩
          rcases e2 with ⟨tag2, rc2⟩
          cases hInstSim
          simp [SimOutcome]
        | ok i' =>
          rw [hStepI] at hInstSim
          exact False.elim hInstSim
      | ok c' =>
        rw [hStepC] at hInstSim
        cases hStepI : stepInsts inlinedSt (blk.insts.map (renameInst vmap)) with
        | error e2 =>
          rw [hStepI] at hInstSim
          exact False.elim hInstSim
        | ok i' =>
          rw [hStepI] at hInstSim
          cases hTerm : blk.term with
          | jmp target phis =>
            simp only [remapCalleeTerm]
            have hInT : g.inCalleeBlk target := hTargets target (by simp [hTerm, termTargets])
            have hPhiDisj : ∀ d ∈ phis.map Prod.fst, ¬ callerLive (vmap d) := by
              intro d hd
              have h := hDisjBlk.2 d (by simpa [hTerm, termWrites] using hd)
              exact h.1
            have hPhiSim := applyPhisFrom_rename_sim hInstSim.calleeAgree phis
              hInstSim.calleeAgree hInstSim.callerPres
              (by simpa [hTerm, termWrites] using hInjBlk.2)
              hPhiDisj
            have hRel' : StateRel vmap callerLive callerRegs
                { c' with regs := applyPhis c'.regs phis }
                { i' with regs := applyPhis i'.regs (phis.map (fun p => (vmap p.1, vmap p.2))) } :=
              ⟨hPhiSim.1, hPhiSim.2, hInstSim.rcEq⟩
            exact ih target _ _ hInT hRel'
          | brIf cond tBlk eBlk =>
            simp only [remapCalleeTerm, hInstSim.calleeAgree cond]
            by_cases hCond : c'.regs cond ≠ 0
            · simp [hCond]
              have hInT : g.inCalleeBlk tBlk := hTargets tBlk (by simp [hTerm, termTargets])
              exact ih tBlk c' i' hInT hInstSim
            · simp [hCond]
              have hInE : g.inCalleeBlk eBlk := hTargets eBlk (by simp [hTerm, termTargets])
              exact ih eBlk c' i' hInE hInstSim
          | ret rv =>
            simp only [remapCalleeTerm, SimOutcome]
            refine ⟨n + fuelCont, { i' with regs := applyPhis i'.regs [(contBp, vmap rv)] },
              by omega, ?_, ?_, ?_, rfl⟩
            · simp [applyPhis, applyPhisFrom, setReg, hInstSim.calleeAgree rv]
            · exact hInstSim.rcEq
            · intro u hu
              have hne : u ≠ contBp := fun heq => hContBpDisj (heq ▸ hu)
              simp [applyPhis, applyPhisFrom, setReg, hne, hInstSim.callerPres u hu]
          | trap tag =>
            simp only [remapCalleeTerm, SimOutcome, hInstSim.rcEq]
          | throwTo tag handler =>
            cases handler with
            | some hBlk =>
              simp only [remapCalleeTerm]
              have hInH : g.inCalleeBlk hBlk := hTargets hBlk (by simp [hTerm, termTargets])
              exact ih hBlk c' i' hInH hInstSim
            | none =>
              simp only [remapCalleeTerm, SimOutcome]
              cases callHandler with
              | none =>
                simp only [hInstSim.rcEq]
              | some chBlk =>
                exact ⟨n + fuelCont, i', by omega, hInstSim.rcEq, hInstSim.callerPres, rfl⟩

/-- **Corollary 3b (`callee_multi_block_sim_return_exact`)**:
    When `g` returns `rv` with state `c'` and the caller continuation terminates within
    `fuelCont`, the inlined execution equals `evalCfg fuelCont inlinedBlocks contBlk iCont`
    with exact `contBp = rv`, exact RC heap `c'.rc`, and all caller live vregs preserved. -/
theorem callee_multi_block_sim_return_exact
    (g : CalleeCfg) (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (callerLive : VReg → Prop) (callerRegs : VReg → Val)
    (contBlk : BlockId) (contBp : VReg) (callHandler : Option BlockId)
    (inlinedBlocks : BlockId → Option Block)
    (hClosed : CalleeClosed g)
    (hCloned : ContainsClonedCallee g vmap bmap contBlk contBp callHandler inlinedBlocks)
    (hInj : VMapInjectiveOnWrites g vmap)
    (hDisj : CalleeWritesDisjointFrom g vmap callerLive contBp)
    (hContBpDisj : ¬ callerLive contBp)
    (fuelCallee fuelCont : Nat) (gb : BlockId) (calleeSt inlinedSt : MachineState)
    (hInGb : g.inCalleeBlk gb)
    (hRel : StateRel vmap callerLive callerRegs calleeSt inlinedSt)
    (rv : Val) (c' : MachineState)
    (hRet : evalCfg fuelCallee g.blocks gb calleeSt = .returned rv c') :
    ∃ iCont : MachineState,
      iCont.regs contBp = rv ∧
      iCont.rc = c'.rc ∧
      (∀ u, callerLive u → iCont.regs u = callerRegs u) ∧
      (evalCfg fuelCont inlinedBlocks contBlk iCont ≠ .outOfFuel →
        evalCfg (fuelCallee + fuelCont) inlinedBlocks (bmap gb) inlinedSt =
          evalCfg fuelCont inlinedBlocks contBlk iCont) := by
  have hSim := callee_multi_block_sim g vmap bmap callerLive callerRegs contBlk contBp
    callHandler inlinedBlocks hClosed hCloned hInj hDisj hContBpDisj
    fuelCallee fuelCont gb calleeSt inlinedSt hInGb hRel
  rw [hRet] at hSim
  rcases hSim with ⟨remFuel, iCont, hLe, hBp, hRc, hLive, hEval⟩
  refine ⟨iCont, hBp, hRc, hLive, fun hTerm => ?_⟩
  rw [hEval]
  exact evalCfg_mono inlinedBlocks fuelCont remFuel contBlk iCont hLe hTerm

/-- **Theorem 3c (`inline_multi_m1_sound`)**:
    End-to-end semantic preservation of `m = 1` multi-block inlining from the caller
    call-site block `cb` (executing `preInsts`, taking the entry trampoline to `bmap g.entry`,
    running the cloned multi-block callee, and merging all return blocks into `contBlk`
    or propagating traps/unwind edges). -/
theorem inline_multi_m1_sound
    (g : CalleeCfg) (site : CallSiteSpec)
    (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (callerLive : VReg → Prop)
    (inlinedBlocks : BlockId → Option Block)
    (hCb : inlinedBlocks site.cb = some { insts := site.preInsts, term := .jmp (bmap g.entry) [] })
    (hClosed : CalleeClosed g)
    (hCloned : ContainsClonedCallee g vmap bmap site.contBlk site.contBp site.callHandler inlinedBlocks)
    (hInj : VMapInjectiveOnWrites g vmap)
    (hDisj : CalleeWritesDisjointFrom g vmap callerLive site.contBp)
    (hContBpDisj : ¬ callerLive site.contBp)
    (st0 stPre calleeSt0 : MachineState)
    (hPre : stepInsts st0 site.preInsts = .ok stPre)
    (hEntryRel : StateRel vmap callerLive stPre.regs calleeSt0 stPre)
    (fuelCallee fuelCont : Nat) :
    SimOutcome callerLive stPre.regs site.contBlk site.contBp site.callHandler inlinedBlocks fuelCont
      (evalCfg fuelCallee g.blocks g.entry calleeSt0)
      (evalCfg (fuelCallee + fuelCont + 1) inlinedBlocks site.cb st0) := by
  have hStepCb :
      evalCfg (fuelCallee + fuelCont + 1) inlinedBlocks site.cb st0 =
      evalCfg (fuelCallee + fuelCont) inlinedBlocks (bmap g.entry) stPre := by
    simp only [evalCfg, hCb, hPre, applyPhis, applyPhisFrom]
  rw [hStepCb]
  exact callee_multi_block_sim g vmap bmap callerLive stPre.regs
    site.contBlk site.contBp site.callHandler inlinedBlocks
    hClosed hCloned hInj hDisj hContBpDisj
    fuelCallee fuelCont g.entry calleeSt0 stPre hClosed.1 hEntryRel

/-- Helper simulation for `m = 0`: once control is in any non-entry callee block `gb ≠ g.entry`
    and `CalleeNoEntryBackedge g` holds, execution never re-enters `g.entry` and only ever
    visits non-entry cloned blocks `ContainsClonedCalleeNonEntry`. -/
theorem callee_non_entry_sim_m0
    (g : CalleeCfg)
    (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (callerLive : VReg → Prop) (callerRegs : VReg → Val)
    (contBlk : BlockId) (contBp : VReg) (callHandler : Option BlockId)
    (inlinedBlocks : BlockId → Option Block)
    (hClosed : CalleeClosed g)
    (hNoBack : CalleeNoEntryBackedge g)
    (hClonedNE : ContainsClonedCalleeNonEntry g vmap bmap contBlk contBp callHandler inlinedBlocks)
    (hInj : VMapInjectiveOnWrites g vmap)
    (hDisj : CalleeWritesDisjointFrom g vmap callerLive contBp)
    (hContBpDisj : ¬ callerLive contBp)
    (fuelCallee fuelCont : Nat) :
    ∀ (gb : BlockId) (calleeSt inlinedSt : MachineState),
      g.inCalleeBlk gb →
      gb ≠ g.entry →
      StateRel vmap callerLive callerRegs calleeSt inlinedSt →
      SimOutcome callerLive callerRegs contBlk contBp callHandler inlinedBlocks fuelCont
        (evalCfg fuelCallee g.blocks gb calleeSt)
        (evalCfg (fuelCallee + fuelCont) inlinedBlocks (bmap gb) inlinedSt) := by
  induction fuelCallee with
  | zero =>
    intro gb calleeSt inlinedSt _ _ _
    simp [evalCfg, SimOutcome]
  | succ n ih =>
    intro gb calleeSt inlinedSt hInGb hNeEntry hRel
    have hFuel : n + 1 + fuelCont = (n + fuelCont) + 1 := by omega
    have hBlkEq := hClonedNE gb hInGb hNeEntry
    cases hGb : g.blocks gb with
    | none =>
      simp only [evalCfg, hFuel, hBlkEq, hGb, Option.map_none, SimOutcome]
    | some blk =>
      have hInjBlk := hInj gb blk hInGb hGb
      have hDisjBlk := hDisj gb blk hInGb hGb
      have hTargets := hClosed.2 gb blk hInGb hGb
      have hNotEntry := hNoBack gb blk hInGb hGb
      have hInstSim := stepInsts_rename_sim blk.insts hRel hInjBlk.1
        (fun i hi d hd => (hDisjBlk.1 i hi d hd).1)
      simp only [evalCfg, hFuel, hBlkEq, hGb, Option.map_some, cloneCalleeBlock]
      cases hStepC : stepInsts calleeSt blk.insts with
      | error e1 =>
        rw [hStepC] at hInstSim
        cases hStepI : stepInsts inlinedSt (blk.insts.map (renameInst vmap)) with
        | error e2 =>
          rw [hStepI] at hInstSim
          rcases e1 with ⟨tag1, rc1⟩
          rcases e2 with ⟨tag2, rc2⟩
          cases hInstSim
          simp [SimOutcome]
        | ok i' =>
          rw [hStepI] at hInstSim
          exact False.elim hInstSim
      | ok c' =>
        rw [hStepC] at hInstSim
        cases hStepI : stepInsts inlinedSt (blk.insts.map (renameInst vmap)) with
        | error e2 =>
          rw [hStepI] at hInstSim
          exact False.elim hInstSim
        | ok i' =>
          rw [hStepI] at hInstSim
          cases hTerm : blk.term with
          | jmp target phis =>
            simp only [remapCalleeTerm]
            have hInT : g.inCalleeBlk target := hTargets target (by simp [hTerm, termTargets])
            have hTNe : target ≠ g.entry := fun heq => hNotEntry (by simp [hTerm, termTargets, heq])
            have hPhiDisj : ∀ d ∈ phis.map Prod.fst, ¬ callerLive (vmap d) := by
              intro d hd
              have h := hDisjBlk.2 d (by simpa [hTerm, termWrites] using hd)
              exact h.1
            have hPhiSim := applyPhisFrom_rename_sim hInstSim.calleeAgree phis
              hInstSim.calleeAgree hInstSim.callerPres
              (by simpa [hTerm, termWrites] using hInjBlk.2)
              hPhiDisj
            have hRel' : StateRel vmap callerLive callerRegs
                { c' with regs := applyPhis c'.regs phis }
                { i' with regs := applyPhis i'.regs (phis.map (fun p => (vmap p.1, vmap p.2))) } :=
              ⟨hPhiSim.1, hPhiSim.2, hInstSim.rcEq⟩
            exact ih target _ _ hInT hTNe hRel'
          | brIf cond tBlk eBlk =>
            simp only [remapCalleeTerm, hInstSim.calleeAgree cond]
            by_cases hCond : c'.regs cond ≠ 0
            · simp [hCond]
              have hInT : g.inCalleeBlk tBlk := hTargets tBlk (by simp [hTerm, termTargets])
              have hTNe : tBlk ≠ g.entry := fun heq => hNotEntry (by simp [hTerm, termTargets, heq])
              exact ih tBlk c' i' hInT hTNe hInstSim
            · simp [hCond]
              have hInE : g.inCalleeBlk eBlk := hTargets eBlk (by simp [hTerm, termTargets])
              have hENe : eBlk ≠ g.entry := fun heq => hNotEntry (by simp [hTerm, termTargets, heq])
              exact ih eBlk c' i' hInE hENe hInstSim
          | ret rv =>
            simp only [remapCalleeTerm, SimOutcome]
            refine ⟨n + fuelCont, { i' with regs := applyPhis i'.regs [(contBp, vmap rv)] },
              by omega, ?_, ?_, ?_, rfl⟩
            · simp [applyPhis, applyPhisFrom, setReg, hInstSim.calleeAgree rv]
            · exact hInstSim.rcEq
            · intro u hu
              have hne : u ≠ contBp := fun heq => hContBpDisj (heq ▸ hu)
              simp [applyPhis, applyPhisFrom, setReg, hne, hInstSim.callerPres u hu]
          | trap tag =>
            simp only [remapCalleeTerm, SimOutcome, hInstSim.rcEq]
          | throwTo tag handler =>
            cases handler with
            | some hBlk =>
              simp only [remapCalleeTerm]
              have hInH : g.inCalleeBlk hBlk := hTargets hBlk (by simp [hTerm, termTargets])
              have hHNe : hBlk ≠ g.entry := fun heq => hNotEntry (by simp [hTerm, termTargets, heq])
              exact ih hBlk c' i' hInH hHNe hInstSim
            | none =>
              simp only [remapCalleeTerm, SimOutcome]
              cases callHandler with
              | none =>
                simp only [hInstSim.rcEq]
              | some chBlk =>
                exact ⟨n + fuelCont, i', by omega, hInstSim.rcEq, hInstSim.callerPres, rfl⟩

/-- **Theorem 3d (`inline_multi_m0_sound`)**:
    End-to-end semantic preservation of the `m = 0` fused-entry optimization
    (when `!callee_targets_blk0(g)` / `CalleeNoEntryBackedge g` holds):
    fusing `g.entry` directly into `cb` (`preInsts ++ clonedEntry.insts`) avoids
    the trampoline jump (saving 1 step) while preserving exact return values,
    caller live registers, traps, exception edges, and Perceus RC counts. -/
theorem inline_multi_m0_sound
    (g : CalleeCfg) (gEntryBlk : Block) (site : CallSiteSpec)
    (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (callerLive : VReg → Prop)
    (inlinedBlocks : BlockId → Option Block)
    (hEntry : g.blocks g.entry = some gEntryBlk)
    (hCb : inlinedBlocks site.cb =
      some { insts := site.preInsts ++ gEntryBlk.insts.map (renameInst vmap)
             term  := remapCalleeTerm vmap bmap site.contBlk site.contBp site.callHandler gEntryBlk.term })
    (hClosed : CalleeClosed g)
    (hNoBack : CalleeNoEntryBackedge g)
    (hClonedNE : ContainsClonedCalleeNonEntry g vmap bmap site.contBlk site.contBp site.callHandler inlinedBlocks)
    (hInj : VMapInjectiveOnWrites g vmap)
    (hDisj : CalleeWritesDisjointFrom g vmap callerLive site.contBp)
    (hContBpDisj : ¬ callerLive site.contBp)
    (st0 stPre calleeSt0 : MachineState)
    (hPre : stepInsts st0 site.preInsts = .ok stPre)
    (hEntryRel : StateRel vmap callerLive stPre.regs calleeSt0 stPre)
    (fuelCallee fuelCont : Nat) :
    SimOutcome callerLive stPre.regs site.contBlk site.contBp site.callHandler inlinedBlocks fuelCont
      (evalCfg (fuelCallee + 1) g.blocks g.entry calleeSt0)
      (evalCfg (fuelCallee + fuelCont + 1) inlinedBlocks site.cb st0) := by
  have hInjBlk := hInj g.entry gEntryBlk hClosed.1 hEntry
  have hDisjBlk := hDisj g.entry gEntryBlk hClosed.1 hEntry
  have hTargets := hClosed.2 g.entry gEntryBlk hClosed.1 hEntry
  have hNotEntry := hNoBack g.entry gEntryBlk hClosed.1 hEntry
  have hInstSim := stepInsts_rename_sim gEntryBlk.insts hEntryRel hInjBlk.1
    (fun i hi d hd => (hDisjBlk.1 i hi d hd).1)
  simp only [evalCfg, hEntry, hCb, stepInsts_append, hPre]
  cases hStepC : stepInsts calleeSt0 gEntryBlk.insts with
  | error e1 =>
    rw [hStepC] at hInstSim
    cases hStepI : stepInsts stPre (gEntryBlk.insts.map (renameInst vmap)) with
    | error e2 =>
      rw [hStepI] at hInstSim
      rcases e1 with ⟨tag1, rc1⟩
      rcases e2 with ⟨tag2, rc2⟩
      cases hInstSim
      simp [SimOutcome]
    | ok i' =>
      rw [hStepI] at hInstSim
      exact False.elim hInstSim
  | ok c' =>
    rw [hStepC] at hInstSim
    cases hStepI : stepInsts stPre (gEntryBlk.insts.map (renameInst vmap)) with
    | error e2 =>
      rw [hStepI] at hInstSim
      exact False.elim hInstSim
    | ok i' =>
      rw [hStepI] at hInstSim
      cases hTerm : gEntryBlk.term with
      | jmp target phis =>
        simp only [remapCalleeTerm]
        have hInT : g.inCalleeBlk target := hTargets target (by simp [hTerm, termTargets])
        have hTNe : target ≠ g.entry := fun heq => hNotEntry (by simp [hTerm, termTargets, heq])
        have hPhiDisj : ∀ d ∈ phis.map Prod.fst, ¬ callerLive (vmap d) := by
          intro d hd
          have h := hDisjBlk.2 d (by simpa [hTerm, termWrites] using hd)
          exact h.1
        have hPhiSim := applyPhisFrom_rename_sim hInstSim.calleeAgree phis
          hInstSim.calleeAgree hInstSim.callerPres
          (by simpa [hTerm, termWrites] using hInjBlk.2)
          hPhiDisj
        have hRel' : StateRel vmap callerLive stPre.regs
            { c' with regs := applyPhis c'.regs phis }
            { i' with regs := applyPhis i'.regs (phis.map (fun p => (vmap p.1, vmap p.2))) } :=
          ⟨hPhiSim.1, hPhiSim.2, hInstSim.rcEq⟩
        exact callee_non_entry_sim_m0 g vmap bmap callerLive stPre.regs
          site.contBlk site.contBp site.callHandler inlinedBlocks
          hClosed hNoBack hClonedNE hInj hDisj hContBpDisj
          fuelCallee fuelCont target _ _ hInT hTNe hRel'
      | brIf cond tBlk eBlk =>
        simp only [remapCalleeTerm, hInstSim.calleeAgree cond]
        by_cases hCond : c'.regs cond ≠ 0
        · simp [hCond]
          have hInT : g.inCalleeBlk tBlk := hTargets tBlk (by simp [hTerm, termTargets])
          have hTNe : tBlk ≠ g.entry := fun heq => hNotEntry (by simp [hTerm, termTargets, heq])
          exact callee_non_entry_sim_m0 g vmap bmap callerLive stPre.regs
            site.contBlk site.contBp site.callHandler inlinedBlocks
            hClosed hNoBack hClonedNE hInj hDisj hContBpDisj
            fuelCallee fuelCont tBlk c' i' hInT hTNe hInstSim
        · simp [hCond]
          have hInE : g.inCalleeBlk eBlk := hTargets eBlk (by simp [hTerm, termTargets])
          have hENe : eBlk ≠ g.entry := fun heq => hNotEntry (by simp [hTerm, termTargets, heq])
          exact callee_non_entry_sim_m0 g vmap bmap callerLive stPre.regs
            site.contBlk site.contBp site.callHandler inlinedBlocks
            hClosed hNoBack hClonedNE hInj hDisj hContBpDisj
            fuelCallee fuelCont eBlk c' i' hInE hENe hInstSim
      | ret rv =>
        simp only [remapCalleeTerm, SimOutcome]
        refine ⟨fuelCallee + fuelCont, { i' with regs := applyPhis i'.regs [(site.contBp, vmap rv)] },
          by omega, ?_, ?_, ?_, rfl⟩
        · simp [applyPhis, applyPhisFrom, setReg, hInstSim.calleeAgree rv]
        · exact hInstSim.rcEq
        · intro u hu
          have hne : u ≠ site.contBp := fun heq => hContBpDisj (heq ▸ hu)
          simp [applyPhis, applyPhisFrom, setReg, hne, hInstSim.callerPres u hu]
      | trap tag =>
        simp only [remapCalleeTerm, SimOutcome, hInstSim.rcEq]
      | throwTo tag handler =>
        cases handler with
        | some hBlk =>
          simp only [remapCalleeTerm]
          have hInH : g.inCalleeBlk hBlk := hTargets hBlk (by simp [hTerm, termTargets])
          have hHNe : hBlk ≠ g.entry := fun heq => hNotEntry (by simp [hTerm, termTargets, heq])
          exact callee_non_entry_sim_m0 g vmap bmap callerLive stPre.regs
            site.contBlk site.contBp site.callHandler inlinedBlocks
            hClosed hNoBack hClonedNE hInj hDisj hContBpDisj
            fuelCallee fuelCont hBlk c' i' hInH hHNe hInstSim
        | none =>
          simp only [remapCalleeTerm, SimOutcome]
          cases site.callHandler with
          | none =>
            simp only [hInstSim.rcEq]
          | some chBlk =>
            exact ⟨fuelCallee + fuelCont, i', by omega, hInstSim.rcEq, hInstSim.callerPres, rfl⟩

/-! ============================================================================
    Part 4: Perceus RC Balance Preservation & Post-Inline RC Cancellation
    ============================================================================ -/

/-- Exact integer RC delta of a single instruction on heap object `obj`. -/
def rcDeltaInst (inst : Inst) (obj : HeapId) : Int :=
  match inst with
  | .rcInc h => if h = obj then 1 else 0
  | .rcDec h => if h = obj then -1 else 0
  | _        => 0

/-- Exact integer RC delta of an instruction sequence on heap object `obj`. -/
def rcDeltaInsts (insts : List Inst) (obj : HeapId) : Int :=
  insts.foldl (fun acc i => acc + rcDeltaInst i obj) 0

private theorem foldl_add_shift (xs : List Inst) (obj : HeapId) (init : Int) :
    xs.foldl (fun acc i => acc + rcDeltaInst i obj) init =
      init + xs.foldl (fun acc i => acc + rcDeltaInst i obj) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init + rcDeltaInst x obj), ih (0 + rcDeltaInst x obj)]
    omega

theorem rcDeltaInsts_cons (i : Inst) (rest : List Inst) (obj : HeapId) :
    rcDeltaInsts (i :: rest) obj = rcDeltaInst i obj + rcDeltaInsts rest obj := by
  unfold rcDeltaInsts
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_add_shift rest obj (rcDeltaInst i obj)

/-- Renaming vregs leaves every instruction's Perceus RC delta invariant. -/
theorem rcDeltaInsts_rename (vmap : VReg → VReg) (insts : List Inst) (obj : HeapId) :
    rcDeltaInsts (insts.map (renameInst vmap)) obj = rcDeltaInsts insts obj := by
  induction insts with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, rcDeltaInsts_cons, rcDeltaInsts_cons, ih]
    cases i <;> rfl

/-- Exact single-instruction RC accounting law. -/
theorem stepInst_rc_delta (st st' : MachineState) (inst : Inst)
    (hStep : stepInst st inst = .ok st') (obj : HeapId) :
    (st'.rc obj : Int) = (st.rc obj : Int) + rcDeltaInst inst obj := by
  cases inst with
  | const _ _ | mov _ _ | add _ _ _ | sub _ _ _ | cmpLt _ _ _ =>
    simp only [stepInst] at hStep
    cases hStep
    simp [rcDeltaInst]
  | rcInc h =>
    simp only [stepInst] at hStep
    cases hStep
    simp only [incRc, rcDeltaInst]
    by_cases heq : obj = h
    · subst heq; simp
    · have hne : h ≠ obj := fun e => heq e.symm
      simp [heq, hne]
  | rcDec h =>
    simp only [stepInst] at hStep
    by_cases hz : st.rc h = 0
    · simp [hz] at hStep
    · simp only [hz, ↓reduceIte] at hStep
      cases hStep
      simp only [decRc, rcDeltaInst]
      by_cases heq : obj = h
      · subst heq
        have hpos : st.rc obj ≥ 1 := Nat.pos_of_ne_zero hz
        simp only [↓reduceIte]
        omega
      · have hne : h ≠ obj := fun e => heq e.symm
        simp [heq, hne]
  | mayTrap cond tag =>
    simp only [stepInst] at hStep
    by_cases hz : st.regs cond = 0
    · simp [hz] at hStep
    · simp only [hz, ↓reduceIte] at hStep
      cases hStep
      simp [rcDeltaInst]

/-- Exact instruction-list RC accounting law. -/
theorem stepInsts_rc_delta (insts : List Inst) :
    ∀ (st st' : MachineState),
      stepInsts st insts = .ok st' →
      ∀ obj : HeapId, (st'.rc obj : Int) = (st.rc obj : Int) + rcDeltaInsts insts obj := by
  induction insts with
  | nil =>
    intro st st' hStep obj
    simp only [stepInsts] at hStep
    cases hStep
    simp [rcDeltaInsts]
  | cons i rest ih =>
    intro st st' hStep obj
    simp only [stepInsts] at hStep
    cases h1 : stepInst st i with
    | error e => rw [h1] at hStep; cases hStep
    | ok stMid =>
      rw [h1] at hStep
      have hDelta1 := stepInst_rc_delta st stMid i h1 obj
      have hDeltaRest := ih stMid st' hStep obj
      rw [rcDeltaInsts_cons]
      omega

/-- Callee Perceus RC balance contract:
    normal returns shift every heap object `obj` by `netRet obj` (e.g., `0` for
    borrowed handles, `-1` for consumed owned parameters), while trapping/throwing
    paths shift by `netExc obj`. -/
structure CalleeRcBalanced (g : CalleeCfg) (netRet netExc : HeapId → Int) : Prop where
  onReturn : ∀ fuel st rv c',
    evalCfg fuel g.blocks g.entry st = .returned rv c' →
    ∀ obj, (c'.rc obj : Int) = (st.rc obj : Int) + netRet obj
  onTrap : ∀ fuel st tag rc',
    evalCfg fuel g.blocks g.entry st = .trapped tag rc' →
    ∀ obj, (rc' obj : Int) = (st.rc obj : Int) + netExc obj
  onThrow : ∀ fuel st tag rc',
    evalCfg fuel g.blocks g.entry st = .threw tag rc' →
    ∀ obj, (rc' obj : Int) = (st.rc obj : Int) + netExc obj

/-- **Theorem 4a (`inline_multi_preserves_rc_balance_return`)**:
    Multi-block inlining preserves the callee's exact Perceus RC balance across
    ALL merged return paths into the continuation block `contBlk`. -/
theorem inline_multi_preserves_rc_balance_return
    (g : CalleeCfg) (site : CallSiteSpec)
    (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (callerLive : VReg → Prop) (inlinedBlocks : BlockId → Option Block)
    (netRet netExc : HeapId → Int)
    (hBal : CalleeRcBalanced g netRet netExc)
    (hCb : inlinedBlocks site.cb = some { insts := site.preInsts, term := .jmp (bmap g.entry) [] })
    (hClosed : CalleeClosed g)
    (hCloned : ContainsClonedCallee g vmap bmap site.contBlk site.contBp site.callHandler inlinedBlocks)
    (hInj : VMapInjectiveOnWrites g vmap)
    (hDisj : CalleeWritesDisjointFrom g vmap callerLive site.contBp)
    (hContBpDisj : ¬ callerLive site.contBp)
    (st0 stPre calleeSt0 : MachineState)
    (hPre : stepInsts st0 site.preInsts = .ok stPre)
    (hEntryRel : StateRel vmap callerLive stPre.regs calleeSt0 stPre)
    (fuelCallee fuelCont : Nat) (rv : Val) (c' : MachineState)
    (hRet : evalCfg fuelCallee g.blocks g.entry calleeSt0 = .returned rv c') :
    ∃ (remFuel : Nat) (iCont : MachineState),
      fuelCont ≤ remFuel ∧
      (∀ obj, (iCont.rc obj : Int) = (stPre.rc obj : Int) + netRet obj) ∧
      evalCfg (fuelCallee + fuelCont + 1) inlinedBlocks site.cb st0 =
        evalCfg remFuel inlinedBlocks site.contBlk iCont := by
  have hSound := inline_multi_m1_sound g site vmap bmap callerLive inlinedBlocks
    hCb hClosed hCloned hInj hDisj hContBpDisj st0 stPre calleeSt0 hPre hEntryRel
    fuelCallee fuelCont
  rw [hRet] at hSound
  rcases hSound with ⟨remFuel, iCont, hLe, _, hRc, _, hEval⟩
  refine ⟨remFuel, iCont, hLe, ?_, hEval⟩
  intro obj
  rw [hRc, hBal.onReturn fuelCallee calleeSt0 rv c' hRet obj, ← hEntryRel.rcEq]

/-- **Theorem 4b (`inline_multi_preserves_rc_balance_trap`)**:
    Multi-block inlining preserves the callee's exact Perceus RC balance on
    every trapping path (both mid-block `mayTrap`/`rcDec` underflow and `trap`). -/
theorem inline_multi_preserves_rc_balance_trap
    (g : CalleeCfg) (site : CallSiteSpec)
    (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (callerLive : VReg → Prop) (inlinedBlocks : BlockId → Option Block)
    (netRet netExc : HeapId → Int)
    (hBal : CalleeRcBalanced g netRet netExc)
    (hCb : inlinedBlocks site.cb = some { insts := site.preInsts, term := .jmp (bmap g.entry) [] })
    (hClosed : CalleeClosed g)
    (hCloned : ContainsClonedCallee g vmap bmap site.contBlk site.contBp site.callHandler inlinedBlocks)
    (hInj : VMapInjectiveOnWrites g vmap)
    (hDisj : CalleeWritesDisjointFrom g vmap callerLive site.contBp)
    (hContBpDisj : ¬ callerLive site.contBp)
    (st0 stPre calleeSt0 : MachineState)
    (hPre : stepInsts st0 site.preInsts = .ok stPre)
    (hEntryRel : StateRel vmap callerLive stPre.regs calleeSt0 stPre)
    (fuelCallee fuelCont : Nat) (tag : ExcTag) (rc' : HeapId → Nat)
    (hTrap : evalCfg fuelCallee g.blocks g.entry calleeSt0 = .trapped tag rc') :
    evalCfg (fuelCallee + fuelCont + 1) inlinedBlocks site.cb st0 = .trapped tag rc' ∧
    (∀ obj, (rc' obj : Int) = (stPre.rc obj : Int) + netExc obj) := by
  have hSound := inline_multi_m1_sound g site vmap bmap callerLive inlinedBlocks
    hCb hClosed hCloned hInj hDisj hContBpDisj st0 stPre calleeSt0 hPre hEntryRel
    fuelCallee fuelCont
  rw [hTrap] at hSound
  refine ⟨hSound, fun obj => ?_⟩
  rw [hBal.onTrap fuelCallee calleeSt0 tag rc' hTrap obj, ← hEntryRel.rcEq]

/-- **Theorem 4c (`inline_multi_preserves_rc_balance_throw`)**:
    Multi-block inlining preserves the callee's exact Perceus RC balance on
    every escaping exception path, whether propagated out (`callHandler = none`)
    or caught by a caller unwind handler (`callHandler = some hBlk`). -/
theorem inline_multi_preserves_rc_balance_throw
    (g : CalleeCfg) (site : CallSiteSpec)
    (vmap : VReg → VReg) (bmap : BlockId → BlockId)
    (callerLive : VReg → Prop) (inlinedBlocks : BlockId → Option Block)
    (netRet netExc : HeapId → Int)
    (hBal : CalleeRcBalanced g netRet netExc)
    (hCb : inlinedBlocks site.cb = some { insts := site.preInsts, term := .jmp (bmap g.entry) [] })
    (hClosed : CalleeClosed g)
    (hCloned : ContainsClonedCallee g vmap bmap site.contBlk site.contBp site.callHandler inlinedBlocks)
    (hInj : VMapInjectiveOnWrites g vmap)
    (hDisj : CalleeWritesDisjointFrom g vmap callerLive site.contBp)
    (hContBpDisj : ¬ callerLive site.contBp)
    (st0 stPre calleeSt0 : MachineState)
    (hPre : stepInsts st0 site.preInsts = .ok stPre)
    (hEntryRel : StateRel vmap callerLive stPre.regs calleeSt0 stPre)
    (fuelCallee fuelCont : Nat) (tag : ExcTag) (rc' : HeapId → Nat)
    (hThrow : evalCfg fuelCallee g.blocks g.entry calleeSt0 = .threw tag rc') :
    match site.callHandler with
    | none =>
        evalCfg (fuelCallee + fuelCont + 1) inlinedBlocks site.cb st0 = .threw tag rc' ∧
        (∀ obj, (rc' obj : Int) = (stPre.rc obj : Int) + netExc obj)
    | some hBlk =>
        ∃ (remFuel : Nat) (iH : MachineState),
          fuelCont ≤ remFuel ∧
          (∀ obj, (iH.rc obj : Int) = (stPre.rc obj : Int) + netExc obj) ∧
          evalCfg (fuelCallee + fuelCont + 1) inlinedBlocks site.cb st0 =
            evalCfg remFuel inlinedBlocks hBlk iH := by
  have hSound := inline_multi_m1_sound g site vmap bmap callerLive inlinedBlocks
    hCb hClosed hCloned hInj hDisj hContBpDisj st0 stPre calleeSt0 hPre hEntryRel
    fuelCallee fuelCont
  rw [hThrow] at hSound
  simp only [SimOutcome] at hSound
  cases hCh : site.callHandler with
  | none =>
    rw [hCh] at hSound
    refine ⟨hSound, fun obj => ?_⟩
    rw [hBal.onThrow fuelCallee calleeSt0 tag rc' hThrow obj, ← hEntryRel.rcEq]
  | some hBlk =>
    rw [hCh] at hSound
    rcases hSound with ⟨remFuel, iH, hLe, hRc, _, hEval⟩
    refine ⟨remFuel, iH, hLe, ?_, hEval⟩
    intro obj
    rw [hRc, hBal.onThrow fuelCallee calleeSt0 tag rc' hThrow obj, ← hEntryRel.rcEq]

/-- **Theorem 4d (`rc_inc_dec_cancel_sound`)**:
    Post-inline adjacent RC cancellation (`[rcInc obj, rcDec obj] ≡ []`, matching
    `ir_opt_inline.zed`'s post-inline `optimize_ir_func` RC cancellation pass):
    incrementing then immediately decrementing `obj` never traps and leaves
    `MachineState` identically unchanged. -/
theorem rc_inc_dec_cancel_sound (st : MachineState) (obj : HeapId) :
    stepInsts st [.rcInc obj, .rcDec obj] = .ok st := by
  have hNeZero : incRc st.rc obj obj ≠ 0 := by
    simp [incRc]
  have hDecInc : decRc (incRc st.rc obj) obj = st.rc := by
    funext h
    simp only [decRc, incRc]
    by_cases heq : h = obj
    · subst heq; simp
    · simp [heq]
  simp [stepInsts, stepInst, hNeZero, hDecInc]

/-! ============================================================================
    Part 5: Exact `ir_opt_inline.zed` Indexing, Block-Layout & Guard Verification
    ============================================================================ -/

/-- Exact callee SSA value remapping `gv` from `inline_multi_block_call`
    (`zed/selfhost/stage1_driver/ir_opt_inline.zed`, lines 298–302). -/
def gvMap (argAt : Nat → VReg) (p ci m k : Nat) : VReg :=
  if k < p then argAt k else ci + m + (k - p)

/-- Exact caller SSA value remapping `fv` from `inline_multi_block_call`
    (`zed/selfhost/stage1_driver/ir_opt_inline.zed`, lines 303–307). -/
def fvMap (ci gEmit m v : Nat) : VReg :=
  if v < ci then v
  else if v = ci then ci + m + gEmit
  else v + (gEmit + m)

/-- Exact caller block remapping `map_blk` from `ir_opt_inline.zed` (line 155). -/
def mapBlk (b splitB shift : Nat) : BlockId :=
  if b ≤ splitB then b else b + shift

/-- **Theorem 5a (`gvMap_injective_locals`)**:
    Callee non-parameter SSA indices (`k ≥ p`) map injectively under `gvMap`. -/
theorem gvMap_injective_locals (argAt : Nat → VReg) (p ci m k1 k2 : Nat)
    (hk1 : p ≤ k1) (hk2 : p ≤ k2)
    (heq : gvMap argAt p ci m k1 = gvMap argAt p ci m k2) :
    k1 = k2 := by
  dsimp only [gvMap, VReg] at heq
  split at heq <;> split at heq <;> omega

/-- **Theorem 5b (`fvMap_injective`)**:
    Caller SSA indices map injectively under `fvMap` (with `ci` mapped uniquely to `contBp`). -/
theorem fvMap_injective (ci gEmit m v1 v2 : Nat)
    (heq : fvMap ci gEmit m v1 = fvMap ci gEmit m v2) :
    v1 = v2 := by
  dsimp only [fvMap, VReg] at heq
  split at heq
  · split at heq
    · exact heq
    · split at heq <;> omega
  · split at heq
    · split at heq
      · omega
      · split at heq <;> omega
    · split at heq
      · omega
      · split at heq <;> omega

/-- **Theorem 5c (`gvMap_disjoint_fvMap_and_contBp`)**:
    Every cloned callee local SSA index `gvMap k` (`p ≤ k < p + gEmit`) is strictly
    disjoint from:
    1. Every caller pre-call SSA index `fvMap v` (`v < ci`),
    2. The continuation PHI block parameter `contBp = ci + m + gEmit`, and
    3. Every caller post-call SSA index `fvMap v` (`v > ci`). -/
theorem gvMap_disjoint_fvMap_and_contBp (argAt : Nat → VReg) (p ci gEmit m k v : Nat)
    (hkLo : p ≤ k) (hkHi : k < p + gEmit) :
    gvMap argAt p ci m k ≠ fvMap ci gEmit m v := by
  intro heq
  dsimp only [gvMap, fvMap, VReg] at heq
  split at heq
  · omega
  · split at heq
    · omega
    · split at heq <;> omega

/-- **Theorem 5d (`mapBlk_injective`)**:
    Caller block remapping `mapBlk` is injective for any `shift ≥ 0`. -/
theorem mapBlk_injective (splitB shift b1 b2 : Nat)
    (heq : mapBlk b1 splitB shift = mapBlk b2 splitB shift) :
    b1 = b2 := by
  dsimp only [mapBlk, BlockId] at heq
  split at heq <;> split at heq <;> omega

/-- **Theorem 5e (`block_layout_disjoint_m1`)**:
    With `m = 1` (`callee_targets_blk0 = true`), `shift = kBlks + 1`, and
    `contBlk = cb + kBlks + 1`:
    1. Every cloned callee block `cb + 1 + gb` (`gb < kBlks`) is disjoint from every
       remapped caller block `mapBlk b cb shift`.
    2. Every cloned callee block is disjoint from `contBlk`.
    3. `contBlk` is disjoint from every remapped caller block `mapBlk b cb shift`. -/
theorem block_layout_disjoint_m1 (cb kBlks gb b : Nat) (hgb : gb < kBlks) :
    let shift   := kBlks + 1
    let contBlk := cb + kBlks + 1
    (cb + 1 + gb ≠ mapBlk b cb shift) ∧
    (cb + 1 + gb ≠ contBlk) ∧
    (contBlk ≠ mapBlk b cb shift) := by
  dsimp only [mapBlk]
  refine ⟨?_, ?_, ?_⟩
  · split <;> omega
  · omega
  · split <;> omega

/-- **Theorem 5f (`block_layout_disjoint_m0`)**:
    With `m = 0` (`callee_targets_blk0 = false`), `shift = kBlks`, and
    `contBlk = cb + kBlks` (with `kBlks ≥ 1`):
    1. Every non-entry cloned callee block `cb + gb` (`1 ≤ gb < kBlks`) is disjoint
       from every remapped caller block `mapBlk b cb shift` and from `contBlk`.
    2. `contBlk` is disjoint from every remapped caller block `mapBlk b cb shift`. -/
theorem block_layout_disjoint_m0 (cb kBlks gb b : Nat)
    (hK : 1 ≤ kBlks) (hgbLo : 1 ≤ gb) (hgbHi : gb < kBlks) :
    let shift   := kBlks
    let contBlk := cb + kBlks
    (cb + gb ≠ mapBlk b cb shift) ∧
    (cb + gb ≠ contBlk) ∧
    (contBlk ≠ mapBlk b cb shift) := by
  dsimp only [mapBlk]
  refine ⟨?_, ?_, ?_⟩
  · split <;> omega
  · omega
  · split <;> omega

/-- Structural call-site safety guards mirroring `call_site_ok` in `ir_opt_inline.zed`. -/
structure CallSiteGuards where
  callerCrypto      : Bool
  calleeCrypto      : Bool
  callerIdx         : Nat
  calleeIdx         : Nat
  callerFeatures    : Nat
  calleeFeatures    : Nat
  callerOps         : Nat
  calleeOps         : Nat
  maxCallerOps      : Nat
  calleeCallsCaller : Bool
  hNotCryptoF       : callerCrypto = false
  hNotCryptoG       : calleeCrypto = false
  hNotSelfRec       : calleeIdx ≠ callerIdx
  hFeaturesEq       : callerFeatures = calleeFeatures
  hBudgetOk         : callerOps + calleeOps ≤ maxCallerOps
  hNotMutualRec     : calleeCallsCaller = false

/-- Inlining under `CallSiteGuards` preserves non-`@cryptosafe`, `host_features`,
    and the caller op-count budget. -/
theorem callSiteGuards_sound (g : CallSiteGuards) :
    (g.callerCrypto || g.calleeCrypto) = false ∧
    g.callerFeatures = g.calleeFeatures ∧
    g.callerOps + g.calleeOps ≤ g.maxCallerOps := by
  refine ⟨?_, g.hFeaturesEq, g.hBudgetOk⟩
  simp [g.hNotCryptoF, g.hNotCryptoG]

/-! ============================================================================
    Part 6: Fail-Closed Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- Helper to inspect a `returned` outcome's value and sampled register/RC count as `Bool`. -/
private def checkRet (out : Outcome) (expectedVal : Val) (r : VReg) (expectedReg : Val)
    (obj : HeapId) (expectedRc : Nat) : Bool :=
  match out with
  | .returned rv st =>
      decide (rv = expectedVal) && decide (st.regs r = expectedReg) && decide (st.rc obj = expectedRc)
  | _ => false

/-- Helper to inspect a `trapped` outcome's tag and sampled RC count as `Bool`. -/
private def checkTrap (out : Outcome) (expectedTag : ExcTag)
    (obj : HeapId) (expectedRc : Nat) : Bool :=
  match out with
  | .trapped tag rc => decide (tag = expectedTag) && decide (rc obj = expectedRc)
  | _ => false

/-- **Negative Control 1 (`neg_vreg_collision_clobbers_caller_live`)**:
    Without fresh vreg renaming (if callee writes to vreg `0` which is live in
    the caller with value `42`), the inlined execution clobbers the caller's live
    register `0` from `42` to `99`, violating caller state preservation. -/
theorem neg_vreg_collision_clobbers_caller_live :
    ¬ (∀ (vmap : VReg → VReg),
        let stPre : MachineState := { regs := fun r => if r = 0 then 42 else 0, rc := fun _ => 1 }
        let calleeInst : Inst := .const 0 99
        match stepInst stPre (renameInst vmap calleeInst) with
        | .ok st' => st'.regs 0 = 42
        | .error _ => False) := by
  intro hAll
  have hBad := hAll id
  simp [renameInst, stepInst, setReg] at hBad

/-- **Negative Control 2 (`neg_missing_blk0_trampoline_reexecutes_prefix`)**:
    When a callee jumps back to its own entry block `0` (`callee_targets_blk0 = true`),
    omitting the `m = 1` trampoline and fusing `preInsts` into block `0` causes the
    callee's back-edge to re-execute `preInsts` (incrementing `rc 0` to `3` instead of `2`),
    diverging from the uninlined semantics! -/
theorem neg_missing_blk0_trampoline_reexecutes_prefix :
    let preInsts : List Inst := [.rcInc 0]
    let gBlocks : BlockId → Option Block := fun b =>
      match b with
      | 0 => some { insts := [.const 2 1, .cmpLt 3 1 2], term := .brIf 3 1 2 }
      | 1 => some { insts := [.add 1 1 2], term := .jmp 0 [] }
      | 2 => some { insts := [], term := .ret 1 }
      | _ => none
    let brokenM0 : BlockId → Option Block := fun b =>
      match b with
      | 0 => some { insts := preInsts ++ [.const 2 1, .cmpLt 3 1 2], term := .brIf 3 1 2 }
      | 1 => some { insts := [.add 1 1 2], term := .jmp 0 [] }
      | 2 => some { insts := [], term := .ret 1 }
      | _ => none
    let st0 : MachineState := { regs := fun _ => 0, rc := fun _ => 1 }
    let stAfterPre : MachineState := { regs := fun _ => 0, rc := incRc (fun _ => 1) 0 }
    (checkRet (evalCfg 10 gBlocks 0 stAfterPre) 1 1 1 0 2 &&
     checkRet (evalCfg 10 brokenM0 0 st0) 1 1 1 0 3) = true := by
  decide

/-- **Negative Control 3 (`neg_missing_phi_merge_multi_return_unsound`)**:
    When a callee has two return blocks returning distinct vregs (`ret 1` vs `ret 2`),
    jumping to `contBlk` without emitting the PHI edge `[(contBp, vmap rv)]` on the
    second return block leaves `contBp` stale (`0` instead of `77`), yielding the wrong result. -/
theorem neg_missing_phi_merge_multi_return_unsound :
    let gBlocks : BlockId → Option Block := fun b =>
      match b with
      | 0 => some { insts := [], term := .brIf 0 1 2 }
      | 1 => some { insts := [.const 1 55], term := .ret 1 }
      | 2 => some { insts := [.const 2 77], term := .ret 2 }
      | _ => none
    let brokenBlocks : BlockId → Option Block := fun b =>
      match b with
      | 0 => some { insts := [], term := .brIf 0 1 2 }
      | 1 => some { insts := [.const 1 55], term := .jmp 3 [(10, 1)] }
      | 2 => some { insts := [.const 2 77], term := .jmp 3 [] }
      | 3 => some { insts := [], term := .ret 10 }
      | _ => none
    let st0 : MachineState := { regs := fun _ => 0, rc := fun _ => 1 }
    (checkRet (evalCfg 10 gBlocks 0 st0) 77 2 77 0 1 &&
     checkRet (evalCfg 10 brokenBlocks 0 st0) 0 10 0 0 1) = true := by
  decide

/-- **Negative Control 4 (`neg_dropped_trap_edge_unsound`)**:
    Dropping a callee's `trap` edge (replacing `trap 404` with a jump to `contBlk`)
    turns a trapping execution into a normal return, violating semantic preservation. -/
theorem neg_dropped_trap_edge_unsound :
    let gBlocks : BlockId → Option Block := fun b =>
      match b with
      | 0 => some { insts := [], term := .trap 404 }
      | _ => none
    let brokenBlocks : BlockId → Option Block := fun b =>
      match b with
      | 0 => some { insts := [], term := .jmp 1 [] }
      | 1 => some { insts := [], term := .ret 0 }
      | _ => none
    let st0 : MachineState := { regs := fun _ => 0, rc := fun _ => 1 }
    (checkTrap (evalCfg 5 gBlocks 0 st0) 404 0 1 &&
     checkRet (evalCfg 5 brokenBlocks 0 st0) 0 0 0 0 1) = true := by
  decide

/-- **Negative Control 5 (`neg_rc_dec_inc_reorder_unsound`)**:
    Unlike `[rcInc h, rcDec h] ≡ []`, the reverse sequence `[rcDec h, rcInc h]` is NOT
    equivalent to `[]`: when `rc h = 0`, `[rcDec h, rcInc h]` traps with `RC_UNDERFLOW_TAG`
    whereas `[]` succeeds. -/
theorem neg_rc_dec_inc_reorder_unsound :
    ¬ (∀ (st : MachineState) (obj : HeapId),
        stepInsts st [.rcDec obj, .rcInc obj] = .ok st) := by
  intro hAll
  have hBad := hAll { regs := fun _ => 0, rc := fun _ => 0 } 0
  simp [stepInsts, stepInst] at hBad

/-- **Negative Control 6 (`neg_unbalanced_rc_on_return_branch_leaks`)**:
    Omitting `rcDec 0` on one of two cloned return branches causes an RC leak
    (`rc 0 = 2 ≠ 1`) on that branch while the other branch remains balanced (`rc 0 = 1`). -/
theorem neg_unbalanced_rc_on_return_branch_leaks :
    let brokenBlocks : BlockId → Option Block := fun b =>
      match b with
      | 0 => some { insts := [.rcInc 0], term := .brIf 0 1 2 }
      | 1 => some { insts := [.rcDec 0], term := .ret 0 }
      | 2 => some { insts := [],         term := .ret 0 }
      | _ => none
    let stTrue  : MachineState := { regs := fun _ => 1, rc := fun _ => 1 }
    let stFalse : MachineState := { regs := fun _ => 0, rc := fun _ => 1 }
    (checkRet (evalCfg 5 brokenBlocks 0 stTrue) 1 0 1 0 1 &&
     checkRet (evalCfg 5 brokenBlocks 0 stFalse) 0 0 0 0 2) = true := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`by decide`)
    ============================================================================ -/

/-- Witness 1: Diamond multi-block callee with 2 return blocks and balanced RC ops.
    Caller has live vreg `0` (`x`) and live vreg `1` (`y = 100`).
    Callee takes param `0` (mapped to caller vreg `0`), increments `rc 0`, branches on
    `param < 10`: then-branch returns `param + 10` after `rcDec 0`; else-branch returns
    `param - 10` after `rcDec 0`. Continuation adds caller live `y` (`vreg 1`) to `contBp` (`vreg 50`). -/
private def diamondCallee : BlockId → Option Block
  | 0 => some { insts := [.rcInc 0, .const 1 10, .cmpLt 2 0 1], term := .brIf 2 1 2 }
  | 1 => some { insts := [.add 3 0 1, .rcDec 0], term := .ret 3 }
  | 2 => some { insts := [.sub 4 0 1, .rcDec 0], term := .ret 4 }
  | _ => none

private def diamondVMap : VReg → VReg
  | 0 => 0
  | k => 10 + k

private def diamondBMap (gb : BlockId) : BlockId := 1 + gb

private def diamondInlined : BlockId → Option Block
  | 0 => some { insts := [.const 1 100], term := .jmp (diamondBMap 0) [] }
  | 4 => some { insts := [.add 51 50 1], term := .ret 51 }
  | b =>
      if 1 ≤ b ∧ b ≤ 3 then
        (diamondCallee (b - 1)).map (cloneCalleeBlock diamondVMap diamondBMap 4 50 none)
      else
        none

/-- Witness 1a (then-branch, `x = 5 < 10`): returns `(5 + 10) + 100 = 115`,
    caller live vreg `1` stays `100`, and `rc 0` stays balanced at `2`. -/
theorem witness_diamond_then_branch :
    let st0 : MachineState := { regs := fun r => if r = 0 then 5 else 0, rc := fun _ => 2 }
    checkRet (evalCfg 20 diamondInlined 0 st0) 115 1 100 0 2 = true := by
  decide

/-- Witness 1b (else-branch, `x = 25 ≥ 10`): returns `(25 - 10) + 100 = 115`,
    caller live vreg `1` stays `100`, and `rc 0` stays balanced at `2`. -/
theorem witness_diamond_else_branch :
    let st0 : MachineState := { regs := fun r => if r = 0 then 25 else 0, rc := fun _ => 2 }
    checkRet (evalCfg 20 diamondInlined 0 st0) 115 1 100 0 2 = true := by
  decide

/-- Witness 2: Loop callee targeting its own entry block `0` (`m = 1` trampoline).
    Caller prefix increments `rc 0` once; callee loops 3 times back to its entry block `0`
    and returns `3`. With `m = 1`, `rc 0` is incremented exactly once (`1 → 2`). -/
private def loopCallee : BlockId → Option Block
  | 0 => some { insts := [.const 2 3, .cmpLt 3 1 2], term := .brIf 3 1 2 }
  | 1 => some { insts := [.const 4 1, .add 1 1 4], term := .jmp 0 [] }
  | 2 => some { insts := [], term := .ret 1 }
  | _ => none

private def loopInlinedM1 : BlockId → Option Block
  | 0 => some { insts := [.rcInc 0], term := .jmp 1 [(11, 0)] }
  | 4 => some { insts := [], term := .ret 50 }
  | b =>
      if 1 ≤ b ∧ b ≤ 3 then
        (loopCallee (b - 1)).map (cloneCalleeBlock (fun k => 10 + k) (fun gb => 1 + gb) 4 50 none)
      else
        none

theorem witness_loop_m1_trampoline_sound :
    let st0 : MachineState := { regs := fun _ => 0, rc := fun _ => 1 }
    checkRet (evalCfg 30 loopInlinedM1 0 st0) 3 50 3 0 2 = true := by
  decide

/-- Witness 3a: Mid-block `mayTrap` after `rcInc 0` preserves exact trap tag `505`
    and exact RC count `2` at the trap point. -/
private def trapCallee : BlockId → Option Block
  | 0 => some { insts := [.rcInc 0, .mayTrap 0 505, .rcDec 0], term := .ret 0 }
  | _ => none

private def trapInlined : BlockId → Option Block
  | 0 => some { insts := [], term := .jmp 1 [] }
  | 1 => (trapCallee 0).map (cloneCalleeBlock (fun k => if k = 0 then 0 else 10 + k) (fun gb => 1 + gb) 2 50 none)
  | 2 => some { insts := [], term := .ret 50 }
  | _ => none

theorem witness_midblock_trap_preserves_tag_and_rc :
    let st0 : MachineState := { regs := fun _ => 0, rc := fun _ => 1 }
    checkTrap (evalCfg 10 trapInlined 0 st0) 505 0 2 = true := by
  decide

/-- Witness 3b: Exception/unwind edge preservation across multi-block inlining.
    Callee increments `rc 0`, then throws escaping exception `777` (`throwTo 777 none`).
    Caller has unwind handler at block `9` which cleans up `rcDec 0` and returns `-777`. -/
private def throwCallee : BlockId → Option Block
  | 0 => some { insts := [.rcInc 0], term := .throwTo 777 none }
  | _ => none

private def throwInlinedWithHandler : BlockId → Option Block
  | 0 => some { insts := [], term := .jmp 1 [] }
  | 1 => (throwCallee 0).map (cloneCalleeBlock (fun k => 10 + k) (fun gb => 1 + gb) 2 50 (some 9))
  | 2 => some { insts := [], term := .ret 50 }
  | 9 => some { insts := [.rcDec 0, .const 60 (-777)], term := .ret 60 }
  | _ => none

theorem witness_escaping_throw_routed_to_caller_handler :
    let st0 : MachineState := { regs := fun _ => 0, rc := fun _ => 1 }
    checkRet (evalCfg 10 throwInlinedWithHandler 0 st0) (-777) 60 (-777) 0 1 = true := by
  decide

end ZedVerify.MultiBlockInlineSound
