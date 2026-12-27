/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  CFG-Level Perceus RC `dup`/`drop` Coalescing, Adjacent & Multi-Block
  Dominated Drop-Frontier Cancellation, Earliest-Drop Hoisting, and
  Loop-Invariant RC Hoisting
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RcCoalesceHoistCancelSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_rc_coalesce.zed`
        (`rc_has_uncounted_alias`, `rc_build_dep`, `find_hoist`,
         `hoist_early_drops_fn`, `run_pairs_and_trivial`,
         `optimize_rc_coalesce_fn`, `optimize_rc_coalesce_workspace`)
    - `zed/selfhost/stage1_driver/ir_opt_rc_coalesce_cfg.zed`
        (`RC_RO_SYMS`, `rc_cfg_safe_cross`, `scan_slice_drop`,
         `rc_cfg_find_drop_frontier`, `rc_cfg_scan_pairs`,
         `rc_cfg_rebuild_edits`)
    - `zed/selfhost/stage1_driver/ir_opt_rc_coalesce.zed` (`collect_dom_facts`)
    - `zed/selfhost/stage1_driver/ir_opt_rc_coalesce_hoist.zed`
        (`rc_compute_non_bi`, `loop_hoist_safe`, `rc_hoist_one_loop_pair`;
         former helpers rc_hoist_mark_trivial, loop_single_exit were removed/refactored)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Low-ZIR CFG Syntax, Perceus Heap Model & Operational Semantics
      - `VReg`, `Addr`, `BlockId`, `ArithOp`, `RcKind`, `Val`, `Cell`, `Fault`
      - `Instr`, `Term`, `BasicBlock`, `CfgProg`, `ExecState`, `CfgOutcome`
      - `stepInstr`, `execBody`, `execTerm`, `execCfg` (fuel-indexed CFG semantics)
      - Algebraic laws (`execBody_append`, `execBody_fault_sticky`), preservation
        and progress (`stepInstr_preserves_domain`, `execBody_preserves_domain`,
        `execCfg_progress_step`), and RC accounting invariants (`HeapBalance`,
        `ZeroLeaks`, `ZeroPrematureFrees`)

    Part 2 — Bumped-RC Simulation, `rc_cfg_safe_cross`, Adjacent & Intra-Block
             Cancellation, and Trivial RC Elision
      - `RcBumped a k sHi sLo` simulation relation and exactness at `k = 0`
      - `safeCross` predicate mirroring `rc_cfg_safe_cross` (including `off < -8`
        header-load barrier, `storeI64` CoW barrier, `select` alias barrier,
        `rcDrop` aliasing barrier, `wipe`/`secretOp` barriers, and `RC_RO_SYMS`)
      - `step_safeCross_preserves_rcBumped` and `execBody_safeCross_preserves_rcBumped`
      - `adjacent_rcDup_rcDrop_cancel_sound`, `adjacent_intDup_intDrop_cancel_sound`,
        `intrablock_borrow_window_cancel_sound`
      - Executable intra-block pass `coalesceBlockPass` with `@cryptosafe` guard:
        `coalesceBlockPass_cryptosafe_id`, `coalesceBlockPass_reduces_rc_ops`
      - Trivial null/immortal and unboxed small-int RC elision soundness
        (`trivial_null_rc_elide_sound`, `trivial_immortal_rc_elide_sound`,
         `trivial_smallInt_intRc_elide_sound`, `trivial_dom_branch_eq_null_sound`)

    Part 3 — Earliest-Drop Hoisting Soundness (`hoist_early_drops_fn`, `rc_build_dep`)
      - `indepForEarlyDrop` dependency barrier predicate
      - `rcDrop_commutes_before_indep_instr` and `hoist_early_drop_body_sound`
      - Exact state preservation, exact RC balance, and zero premature frees

    Part 4 — Multi-Block CFG Dominated Drop-Frontier Cancellation
             (`rc_cfg_find_drop_frontier`)
      - `DropFrontierSpec` capturing dominance, closed borrow region,
        post-dominating drop frontier (no `ret` escape), and non-reentrancy
      - `cancelFrontierCfg` CFG transformation
      - Two-mode bisimulation over arbitrary CFG fuel (`cfg_drop_frontier_simulation`)
      - Master theorem `cfg_drop_frontier_cancel_sound` (exact return value,
        exact final heap / RC balance, zero leaks, zero premature frees)

    Part 5 — CFG Loop-Invariant `dup`/`drop` Hoisting (`rc_hoist_one_loop_pair`)
      - `LoopHoistSpec` capturing natural loop, single entry via preheader,
        dedicated single exit (`loop_single_exit`), `loop_hoist_safe`,
        and intra-loop dup/drop path-pairing
      - `hoistLoopCfg` CFG transformation (delete in-loop pair, insert `dup`
        in preheader, insert `drop` in dedicated exit)
      - Multi-mode bisimulation over arbitrary fuel & arbitrary trip counts
        (`cfg_loop_hoist_simulation`, covering 0, 1, and `N` iterations)
      - Master theorem `cfg_loop_hoist_sound`

    Part 6 — End-to-End Combined CFG Pipeline & Negative-Control Counterexamples
      - `optimizeRcCoalesceCfg` and master theorem `rc_coalesce_hoist_cancel_pipeline_sound`
      - 11 explicit negative-control counterexample theorems (`¬ ...`) proving
        strict necessity of every guard and side-condition

    Part 7 — Kernel-Checked Executable Positive Witnesses & Zero-Trust Kernel Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RcCoalesceHoistCancelSound.lean
-/

namespace ZedVerify.RcCoalesceHoistCancelSound

/-! ============================================================================
    Part 1: Low-ZIR CFG Syntax, Perceus Heap Model & Operational Semantics
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- CFG basic block identifier. -/
abbrev BlockId := Nat

/-- Pure scalar binary arithmetic and comparison operators. -/
inductive ArithOp where
  | add : ArithOp
  | sub : ArithOp
  | mul : ArithOp
  | eq  : ArithOp
  | lt  : ArithOp
  deriving DecidableEq, Repr

/-- Perceus RC family: general heap object RC (`s1_rc_*`) vs BigInt RC (`s1_int_*`). -/
inductive RcKind where
  | rc     : RcKind
  | bigInt : RcKind
  deriving DecidableEq, Repr

/-- Runtime register values in Low-ZIR. -/
inductive Val where
  | smallInt  (n : Int)   : Val
  | nullPtr               : Val
  | immortal  (tag : Nat) : Val
  | rcPtr     (a : Addr)  : Val
  | bigIntPtr (a : Addr)  : Val
  deriving DecidableEq, Repr

/-- Heap-allocated Perceus cell: `rc = 0` denotes freed memory, `rc ≥ 1` denotes live memory. -/
structure Cell where
  rc      : Nat
  payload : Int
  deriving DecidableEq, Repr

/-- Execution fault classification. -/
inductive Fault where
  | none         : Fault
  | uaf          (a : Addr)    : Fault
  | invalidBlock (b : BlockId) : Fault
  | outOfFuel    : Fault
  | typeErr      : Fault
  deriving DecidableEq, Repr

/-- Total heap map from allocation address to optional cell. -/
abbrev Heap := Addr → Option Cell

/-- Total register file map from SSA vreg to runtime value. -/
abbrev Regs := VReg → Val

/-- Functional update on `Heap`. -/
def heapSet (h : Heap) (a : Addr) (v : Option Cell) : Heap :=
  fun b => if b == a then v else h b

/-- Functional update on `Regs`. -/
def regSet (r : Regs) (x : VReg) (v : Val) : Regs :=
  fun y => if y == x then v else r y

@[simp] theorem heapSet_same (h : Heap) (a : Addr) (v : Option Cell) :
    heapSet h a v a = v := by
  simp [heapSet]

@[simp] theorem heapSet_other (h : Heap) (a b : Addr) (v : Option Cell) (hne : b ≠ a) :
    heapSet h a v b = h b := by
  simp [heapSet, hne]

@[simp] theorem regSet_same (r : Regs) (x : VReg) (v : Val) :
    regSet r x v x = v := by
  simp [regSet]

@[simp] theorem regSet_other (r : Regs) (x y : VReg) (v : Val) (hne : y ≠ x) :
    regSet r x v y = r y := by
  simp [regSet, hne]

/-- Low-ZIR instruction set mirroring `ir_opt_rc_coalesce*.zed`. -/
inductive Instr where
  | constSmallInt (dst : VReg) (imm : Int)             : Instr
  | constNull     (dst : VReg)                         : Instr
  | rodataAddr    (dst : VReg) (tag : Nat)             : Instr
  | pureArith     (dst r1 r2 : VReg) (op : ArithOp)    : Instr
  | loadI64       (dst base : VReg) (off : Int)        : Instr
  | storeI64      (base val : VReg)                    : Instr
  | select        (dst cond tVal fVal : VReg)          : Instr
  | roCall        (dst arg : VReg)                     : Instr
  | effectCall    (dst arg : VReg)                     : Instr
  | rcDup         (x : VReg)                           : Instr
  | rcDrop        (x : VReg)                           : Instr
  | intDup        (x : VReg)                           : Instr
  | intDrop       (x : VReg)                           : Instr
  | wipe          (x : VReg)                           : Instr
  | secretOp      (dst x : VReg)                       : Instr
  deriving DecidableEq, Repr

/-- Helper constructors for `dup` and `drop` parameterized by `RcKind`. -/
def dupInstr (dk : RcKind) (x : VReg) : Instr :=
  match dk with
  | .rc     => .rcDup x
  | .bigInt => .intDup x

def dropInstr (dk : RcKind) (x : VReg) : Instr :=
  match dk with
  | .rc     => .rcDrop x
  | .bigInt => .intDrop x

/-- Expected pointer value constructor for `RcKind`. -/
def ptrVal (dk : RcKind) (a : Addr) : Val :=
  match dk with
  | .rc     => .rcPtr a
  | .bigInt => .bigIntPtr a

/-- CFG basic-block terminator mirroring `IR[#jmp]`, `IR[#br_if]`, and `IR[#ret]`. -/
inductive Term where
  | jmp  (target : BlockId) (phis : List (VReg × VReg)) : Term
  | brIf (cond : VReg) (thenBlk elseBlk : BlockId)      : Term
  | ret  (val : VReg)                                   : Term
  deriving DecidableEq, Repr

/-- Successor basic block IDs of a terminator. -/
def termSuccs : Term → List BlockId
  | .jmp target _        => [target]
  | .brIf _ tBlk eBlk    => [tBlk, eBlk]
  | .ret _               => []

/-- A CFG basic block consisting of straight-line instructions and a terminator. -/
structure BasicBlock where
  body : List Instr
  term : Term
  deriving DecidableEq, Repr

/-- A CFG function program with entry block, `@cryptosafe` policy flag, and secret mask. -/
structure CfgProg where
  blocks     : BlockId → Option BasicBlock
  entry      : BlockId
  cryptosafe : Bool
  secretReg  : VReg → Bool

/-- Runtime execution state (heap, registers, sticky fault). -/
structure ExecState where
  heap  : Heap
  regs  : Regs
  fault : Fault

/-- Outcome of executing a CFG function to completion or trap. -/
inductive CfgOutcome where
  | returned (retVal : Val) (finalState : ExecState) : CfgOutcome
  | trapped  (f : Fault)                             : CfgOutcome

/-- Pure arithmetic evaluation on `Int`. -/
def evalArith (op : ArithOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .eq  => if a == b then 1 else 0
  | .lt  => if a < b then 1 else 0

/-- Extract integer value for pure arithmetic / branch conditions. -/
def valAsInt (v : Val) : Int :=
  match v with
  | .smallInt n  => n
  | .nullPtr     => 0
  | .immortal t  => Int.ofNat t
  | .rcPtr a     => Int.ofNat a
  | .bigIntPtr a => Int.ofNat a

/-- Check if a `Val` is truthy for `brIf` and `select`. -/
def valIsTruthy (v : Val) : Bool :=
  match v with
  | .smallInt n  => n != 0
  | .nullPtr     => false
  | .immortal _  => true
  | .rcPtr _     => true
  | .bigIntPtr _ => true

/-- Single-instruction small-step operational semantics. -/
def stepInstr (ins : Instr) (s : ExecState) : ExecState :=
  match s.fault with
  | .none =>
    match ins with
    | .constSmallInt dst imm =>
      { s with regs := regSet s.regs dst (.smallInt imm) }
    | .constNull dst =>
      { s with regs := regSet s.regs dst .nullPtr }
    | .rodataAddr dst tag =>
      { s with regs := regSet s.regs dst (.immortal tag) }
    | .pureArith dst r1 r2 op =>
      let v1 := valAsInt (s.regs r1)
      let v2 := valAsInt (s.regs r2)
      { s with regs := regSet s.regs dst (.smallInt (evalArith op v1 v2)) }
    | .loadI64 dst base off =>
      match s.regs base with
      | .rcPtr a | .bigIntPtr a =>
        match s.heap a with
        | some c =>
          if c.rc == 0 then { s with fault := .uaf a }
          else if off < -8 then
            { s with regs := regSet s.regs dst (.smallInt (Int.ofNat c.rc)) }
          else
            { s with regs := regSet s.regs dst (.smallInt (c.payload + off)) }
        | none => { s with fault := .uaf a }
      | .immortal t =>
        { s with regs := regSet s.regs dst (.smallInt (Int.ofNat t + off)) }
      | _ => { s with fault := .typeErr }
    | .storeI64 base val =>
      match s.regs base with
      | .rcPtr a | .bigIntPtr a =>
        match s.heap a with
        | some c =>
          if c.rc == 0 then { s with fault := .uaf a }
          else
            let newPayload := if c.rc == 1 then valAsInt (s.regs val) else valAsInt (s.regs val) + 1
            { s with heap := heapSet s.heap a (some { c with payload := newPayload }) }
        | none => { s with fault := .uaf a }
      | _ => { s with fault := .typeErr }
    | .select dst cond tVal fVal =>
      let chosen := if valIsTruthy (s.regs cond) then s.regs tVal else s.regs fVal
      { s with regs := regSet s.regs dst chosen }
    | .roCall dst arg =>
      match s.regs arg with
      | .rcPtr a | .bigIntPtr a =>
        match s.heap a with
        | some c =>
          if c.rc == 0 then { s with fault := .uaf a }
          else { s with regs := regSet s.regs dst (.smallInt (c.payload + 1)) }
        | none => { s with fault := .uaf a }
      | .smallInt n =>
        { s with regs := regSet s.regs dst (.smallInt (n + 1)) }
      | .immortal t =>
        { s with regs := regSet s.regs dst (.smallInt (Int.ofNat t + 1)) }
      | .nullPtr =>
        { s with regs := regSet s.regs dst (.smallInt 0) }
    | .effectCall dst arg =>
      match s.regs arg with
      | .rcPtr a | .bigIntPtr a =>
        match s.heap a with
        | some c =>
          if c.rc == 0 then { s with fault := .uaf a }
          else
            let uniqFlag : Int := if c.rc == 1 then 1 else 0
            { s with regs := regSet s.regs dst (.smallInt uniqFlag) }
        | none => { s with fault := .uaf a }
      | other =>
        { s with regs := regSet s.regs dst (.smallInt (valAsInt other)) }
    | .rcDup x =>
      match s.regs x with
      | .nullPtr | .immortal _ => s
      | .rcPtr a =>
        match s.heap a with
        | some c =>
          if c.rc == 0 then { s with fault := .uaf a }
          else { s with heap := heapSet s.heap a (some { c with rc := c.rc + 1 }) }
        | none => { s with fault := .uaf a }
      | _ => { s with fault := .typeErr }
    | .rcDrop x =>
      match s.regs x with
      | .nullPtr | .immortal _ => s
      | .rcPtr a =>
        match s.heap a with
        | some c =>
          if c.rc == 0 then { s with fault := .uaf a }
          else { s with heap := heapSet s.heap a (some { c with rc := c.rc - 1 }) }
        | none => { s with fault := .uaf a }
      | _ => { s with fault := .typeErr }
    | .intDup x =>
      match s.regs x with
      | .smallInt _ => s
      | .bigIntPtr a =>
        match s.heap a with
        | some c =>
          if c.rc == 0 then { s with fault := .uaf a }
          else { s with heap := heapSet s.heap a (some { c with rc := c.rc + 1 }) }
        | none => { s with fault := .uaf a }
      | _ => { s with fault := .typeErr }
    | .intDrop x =>
      match s.regs x with
      | .smallInt _ => s
      | .bigIntPtr a =>
        match s.heap a with
        | some c =>
          if c.rc == 0 then { s with fault := .uaf a }
          else { s with heap := heapSet s.heap a (some { c with rc := c.rc - 1 }) }
        | none => { s with fault := .uaf a }
      | _ => { s with fault := .typeErr }
    | .wipe x =>
      match s.regs x with
      | .rcPtr a | .bigIntPtr a =>
        match s.heap a with
        | some c =>
          if c.rc == 0 then { s with fault := .uaf a }
          else { s with heap := heapSet s.heap a (some { c with payload := 0 }) }
        | none => { s with fault := .uaf a }
      | _ => s
    | .secretOp dst x =>
      { s with regs := regSet s.regs dst (s.regs x) }
  | _ => s

/-- Execute a straight-line sequence of instructions. -/
def execBody : List Instr → ExecState → ExecState
  | [], s => s
  | ins :: rest, s => execBody rest (stepInstr ins s)

/-- Apply simultaneous phi assignments `(dst, src)` from `oldRegs`. -/
def applyPhis (oldRegs : Regs) : List (VReg × VReg) → Regs → Regs
  | [], cur => cur
  | (dst, src) :: rest, cur => applyPhis oldRegs rest (regSet cur dst (oldRegs src))

/-- Step a CFG terminator, returning either a return value or next `(BlockId, ExecState)`. -/
inductive TermStep where
  | jump   (nextBlk : BlockId) (nextState : ExecState)  : TermStep
  | finish (retVal : Val)      (finalState : ExecState) : TermStep
  | fault  (f : Fault)                                  : TermStep

def execTerm (t : Term) (s : ExecState) : TermStep :=
  match s.fault with
  | .none =>
    match t with
    | .jmp target phis =>
      .jump target { s with regs := applyPhis s.regs phis s.regs }
    | .brIf cond thenBlk elseBlk =>
      if valIsTruthy (s.regs cond) then .jump thenBlk s else .jump elseBlk s
    | .ret val =>
      .finish (s.regs val) s
  | f => .fault f

/-- Fuel-indexed multi-block CFG operational semantics. -/
def execCfg : Nat → CfgProg → BlockId → ExecState → CfgOutcome
  | 0, _, _, s =>
    match s.fault with
    | .none => .trapped .outOfFuel
    | f     => .trapped f
  | fuel + 1, cfg, b, s =>
    match s.fault with
    | .none =>
      match cfg.blocks b with
      | none => .trapped (.invalidBlock b)
      | some blk =>
        let s1 := execBody blk.body s
        match execTerm blk.term s1 with
        | .jump nxt s2      => execCfg fuel cfg nxt s2
        | .finish rv sFinal => .returned rv sFinal
        | .fault f          => .trapped f
    | f => .trapped f

/-! ### Basic Algebraic & Structural Lemmas for `execBody`, `applyPhis`, and `execCfg` -/

@[simp] theorem execBody_nil (s : ExecState) : execBody [] s = s := rfl

@[simp] theorem execBody_cons (ins : Instr) (rest : List Instr) (s : ExecState) :
    execBody (ins :: rest) s = execBody rest (stepInstr ins s) := rfl

theorem execBody_append (l1 l2 : List Instr) (s : ExecState) :
    execBody (l1 ++ l2) s = execBody l2 (execBody l1 s) := by
  induction l1 generalizing s with
  | nil => rfl
  | cons ins rest ih => simp [ih]

theorem stepInstr_fault_sticky (ins : Instr) (s : ExecState) (hf : s.fault ≠ .none) :
    stepInstr ins s = s := by
  cases h : s.fault with
  | none => exact absurd h hf
  | uaf _ => simp [stepInstr, h]
  | invalidBlock _ => simp [stepInstr, h]
  | outOfFuel => simp [stepInstr, h]
  | typeErr => simp [stepInstr, h]

theorem execBody_fault_sticky (body : List Instr) (s : ExecState) (hf : s.fault ≠ .none) :
    execBody body s = s := by
  induction body generalizing s with
  | nil => rfl
  | cons ins rest ih =>
    simp only [execBody_cons, stepInstr_fault_sticky ins s hf]
    exact ih s hf

theorem execCfg_fault_sticky (fuel : Nat) (cfg : CfgProg) (b : BlockId) (s : ExecState)
    (hf : s.fault ≠ .none) :
    execCfg fuel cfg b s = .trapped s.fault := by
  cases fuel with
  | zero =>
    cases h : s.fault with
    | none => exact absurd h hf
    | uaf _ | invalidBlock _ | outOfFuel | typeErr => simp [execCfg, h]
  | succ n =>
    cases h : s.fault with
    | none => exact absurd h hf
    | uaf _ | invalidBlock _ | outOfFuel | typeErr => simp [execCfg, h]

/-- Exact state equality (extensional on heap and registers, exact on fault). -/
def StateEq (s1 s2 : ExecState) : Prop :=
  s1.fault = s2.fault ∧ (∀ a, s1.heap a = s2.heap a) ∧ (∀ r, s1.regs r = s2.regs r)

/-- Observational equivalence: identical faults, and exact `StateEq` when non-faulting. -/
def ObsEq (s1 s2 : ExecState) : Prop :=
  s1.fault = s2.fault ∧ (s1.fault = .none → StateEq s1 s2)

/-- Exact outcome equality: identical faults, or identical return values and exact final state. -/
def OutcomeEq (o1 o2 : CfgOutcome) : Prop :=
  match o1, o2 with
  | .trapped f1, .trapped f2 => f1 = f2
  | .returned v1 s1, .returned v2 s2 => v1 = v2 ∧ StateEq s1 s2
  | _, _ => False

/-- Exact reference-count balance between two states: every heap address has identical cell/RC. -/
def HeapBalance (s1 s2 : ExecState) : Prop :=
  ∀ a, s1.heap a = s2.heap a

/-- Zero leaks: no address has strictly higher refcount in `sOpt` than in `sOrig`. -/
def ZeroLeaks (sOrig sOpt : ExecState) : Prop :=
  ∀ a cOrig cOpt, sOrig.heap a = some cOrig → sOpt.heap a = some cOpt → cOpt.rc ≤ cOrig.rc

/-- Zero premature frees: no address live in `sOrig` is freed (`rc = 0` or `none`) in `sOpt`. -/
def ZeroPrematureFrees (sOrig sOpt : ExecState) : Prop :=
  ∀ a cOrig, sOrig.heap a = some cOrig → cOrig.rc ≥ 1 →
    ∃ cOpt, sOpt.heap a = some cOpt ∧ cOpt.rc ≥ 1

theorem stateEq_refl (s : ExecState) : StateEq s s :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem stateEq_symm {s1 s2 : ExecState} (h : StateEq s1 s2) : StateEq s2 s1 :=
  ⟨h.1.symm, fun a => (h.2.1 a).symm, fun r => (h.2.2 r).symm⟩

theorem stateEq_trans {s1 s2 s3 : ExecState} (h12 : StateEq s1 s2) (h23 : StateEq s2 s3) :
    StateEq s1 s3 :=
  ⟨h12.1.trans h23.1, fun a => (h12.2.1 a).trans (h23.2.1 a), fun r => (h12.2.2 r).trans (h23.2.2 r)⟩

theorem stateEq_to_eq {s1 s2 : ExecState} (h : StateEq s1 s2) : s1 = s2 := by
  cases s1; cases s2
  simp only [StateEq] at h
  obtain ⟨hf, hh, hr⟩ := h
  have hh' : _ = _ := funext hh
  have hr' : _ = _ := funext hr
  subst hf; subst hh'; subst hr'; rfl

theorem obsEq_refl (s : ExecState) : ObsEq s s :=
  ⟨rfl, fun _ => stateEq_refl s⟩

theorem obsEq_symm {s1 s2 : ExecState} (h : ObsEq s1 s2) : ObsEq s2 s1 :=
  ⟨h.1.symm, fun hf => stateEq_symm (h.2 (h.1.trans hf))⟩

theorem obsEq_trans {s1 s2 s3 : ExecState} (h12 : ObsEq s1 s2) (h23 : ObsEq s2 s3) :
    ObsEq s1 s3 :=
  ⟨h12.1.trans h23.1, fun hf => stateEq_trans (h12.2 hf) (h23.2 (h12.1.symm.trans hf))⟩

theorem stateEq_implies_obsEq {s1 s2 : ExecState} (h : StateEq s1 s2) : ObsEq s1 s2 :=
  ⟨h.1, fun _ => h⟩

theorem stepInstr_congr_obsEq (ins : Instr) {s1 s2 : ExecState} (h : ObsEq s1 s2) :
    ObsEq (stepInstr ins s1) (stepInstr ins s2) := by
  cases hf : s1.fault with
  | none =>
    have heq : s1 = s2 := stateEq_to_eq (h.2 hf)
    subst heq; exact obsEq_refl _
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    have hf2 : s2.fault ≠ .none := by rw [← h.1, hf]; intro h0; cases h0
    rw [stepInstr_fault_sticky ins s1 (by simp [hf]), stepInstr_fault_sticky ins s2 hf2]
    exact ⟨h.1, fun h0 => by rw [hf] at h0; cases h0⟩

theorem execBody_congr_obsEq (body : List Instr) {s1 s2 : ExecState} (h : ObsEq s1 s2) :
    ObsEq (execBody body s1) (execBody body s2) := by
  induction body generalizing s1 s2 with
  | nil => exact h
  | cons ins rest ih => exact ih (stepInstr_congr_obsEq ins h)

theorem outcomeEq_refl (o : CfgOutcome) : OutcomeEq o o := by
  cases o with
  | trapped _ => rfl
  | returned _ s => exact ⟨rfl, stateEq_refl s⟩

theorem outcomeEq_symm {o1 o2 : CfgOutcome} (h : OutcomeEq o1 o2) : OutcomeEq o2 o1 := by
  cases o1 <;> cases o2 <;> simp only [OutcomeEq] at *
  · exact ⟨h.1.symm, stateEq_symm h.2⟩
  · exact h.symm

theorem outcomeEq_trans {o1 o2 o3 : CfgOutcome} (h12 : OutcomeEq o1 o2) (h23 : OutcomeEq o2 o3) :
    OutcomeEq o1 o3 := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp only [OutcomeEq] at *
  · exact ⟨h12.1.trans h23.1, stateEq_trans h12.2 h23.2⟩
  · exact h12.trans h23

theorem outcomeEq_to_eq {o1 o2 : CfgOutcome} (h : OutcomeEq o1 o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp only [OutcomeEq] at h
  · rw [h.1, stateEq_to_eq h.2]
  · rw [h]

theorem stateEq_implies_heapBalance {s1 s2 : ExecState} (h : StateEq s1 s2) :
    HeapBalance s1 s2 := h.2.1

theorem heapBalance_implies_zeroLeaks {sOrig sOpt : ExecState} (h : HeapBalance sOrig sOpt) :
    ZeroLeaks sOrig sOpt := by
  intro a cOrig cOpt hOrig hOpt
  rw [h a] at hOrig
  have hc : cOpt = cOrig := Option.some.inj (hOpt.symm.trans hOrig)
  subst hc; exact Nat.le_refl _

theorem heapBalance_implies_zeroPrematureFrees {sOrig sOpt : ExecState} (h : HeapBalance sOrig sOpt) :
    ZeroPrematureFrees sOrig sOpt := by
  intro a cOrig hOrig hLive
  exact ⟨cOrig, by rw [← h a]; exact hOrig, hLive⟩

/-- Well-formedness of a live heap address `a` in state `s`. -/
def LiveAddr (s : ExecState) (a : Addr) : Prop :=
  ∃ c, s.heap a = some c ∧ c.rc ≥ 1

/-- Well-formedness of a register holding a pointer of kind `dk` to live address `a`. -/
def LivePtrReg (s : ExecState) (dk : RcKind) (x : VReg) (a : Addr) : Prop :=
  s.regs x = ptrVal dk a ∧ LiveAddr s a

/-- Preservation of heap domain (every allocated address remains allocated as `some _`). -/
def HeapDomainClosed (s : ExecState) (a : Addr) : Prop :=
  ∃ c, s.heap a = some c

theorem stepInstr_preserves_domain (ins : Instr) (s : ExecState) (a : Addr)
    (hDom : HeapDomainClosed s a) : HeapDomainClosed (stepInstr ins s) a := by
  obtain ⟨c, hc⟩ := hDom
  cases hf : s.fault with
  | none =>
    cases ins with
    | constSmallInt _ _ | constNull _ | rodataAddr _ _ | pureArith _ _ _ _
    | select _ _ _ _ | secretOp _ _ =>
      exact ⟨c, by simp [stepInstr, hf, hc]⟩
    | loadI64 _ base off =>
      simp only [stepInstr, hf]
      cases hrb : s.regs base with
      | rcPtr p | bigIntPtr p =>
        simp only
        cases hp : s.heap p with
        | none => exact ⟨c, hc⟩
        | some cp =>
          simp only
          by_cases hz : cp.rc == 0
          · simp only [hz, ↓reduceIte]; exact ⟨c, hc⟩
          · by_cases hoff : off < -8 <;> simp only [hz, hoff, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨c, hc⟩
      | immortal _ | smallInt _ | nullPtr => exact ⟨c, hc⟩
    | storeI64 base _ =>
      simp only [stepInstr, hf]
      cases hrb : s.regs base with
      | rcPtr p | bigIntPtr p =>
        simp only
        cases hp : s.heap p with
        | none => exact ⟨c, hc⟩
        | some cp =>
          simp only
          by_cases hz : cp.rc == 0
          · simp only [hz, ↓reduceIte]; exact ⟨c, hc⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            by_cases ha : a = p
            · subst ha; exact ⟨_, heapSet_same _ _ _⟩
            · exact ⟨c, by simp [heapSet, ha, hc]⟩
      | immortal _ | smallInt _ | nullPtr => exact ⟨c, hc⟩
    | roCall _ arg =>
      simp only [stepInstr, hf]
      cases hra : s.regs arg with
      | rcPtr p | bigIntPtr p =>
        simp only
        cases hp : s.heap p with
        | none => exact ⟨c, hc⟩
        | some cp =>
          simp only
          by_cases hz : cp.rc == 0 <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨c, hc⟩
      | smallInt _ | immortal _ | nullPtr => exact ⟨c, hc⟩
    | effectCall _ arg =>
      simp only [stepInstr, hf]
      cases hra : s.regs arg with
      | rcPtr p | bigIntPtr p =>
        simp only
        cases hp : s.heap p with
        | none => exact ⟨c, hc⟩
        | some cp =>
          simp only
          by_cases hz : cp.rc == 0 <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨c, hc⟩
      | smallInt _ | immortal _ | nullPtr => exact ⟨c, hc⟩
    | rcDup x | rcDrop x =>
      simp only [stepInstr, hf]
      cases hrx : s.regs x with
      | rcPtr p =>
        simp only
        cases hp : s.heap p with
        | none => exact ⟨c, hc⟩
        | some cp =>
          simp only
          by_cases hz : cp.rc == 0
          · simp only [hz, ↓reduceIte]; exact ⟨c, hc⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            by_cases ha : a = p
            · subst ha; exact ⟨_, heapSet_same _ _ _⟩
            · exact ⟨c, by simp [heapSet, ha, hc]⟩
      | smallInt _ | nullPtr | immortal _ | bigIntPtr _ => exact ⟨c, hc⟩
    | intDup x | intDrop x =>
      simp only [stepInstr, hf]
      cases hrx : s.regs x with
      | bigIntPtr p =>
        simp only
        cases hp : s.heap p with
        | none => exact ⟨c, hc⟩
        | some cp =>
          simp only
          by_cases hz : cp.rc == 0
          · simp only [hz, ↓reduceIte]; exact ⟨c, hc⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            by_cases ha : a = p
            · subst ha; exact ⟨_, heapSet_same _ _ _⟩
            · exact ⟨c, by simp [heapSet, ha, hc]⟩
      | smallInt _ | nullPtr | immortal _ | rcPtr _ => exact ⟨c, hc⟩
    | wipe x =>
      simp only [stepInstr, hf]
      cases hrx : s.regs x with
      | rcPtr p | bigIntPtr p =>
        simp only
        cases hp : s.heap p with
        | none => exact ⟨c, hc⟩
        | some cp =>
          simp only
          by_cases hz : cp.rc == 0
          · simp only [hz, ↓reduceIte]; exact ⟨c, hc⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            by_cases ha : a = p
            · subst ha; exact ⟨_, heapSet_same _ _ _⟩
            · exact ⟨c, by simp [heapSet, ha, hc]⟩
      | smallInt _ | nullPtr | immortal _ => exact ⟨c, hc⟩
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    exact ⟨c, by simp [stepInstr, hf, hc]⟩

theorem execBody_preserves_domain (body : List Instr) (s : ExecState) (a : Addr)
    (hDom : HeapDomainClosed s a) : HeapDomainClosed (execBody body s) a := by
  induction body generalizing s with
  | nil => exact hDom
  | cons ins rest ih => exact ih (stepInstr ins s) (stepInstr_preserves_domain ins s a hDom)

/-- Progress theorem for a well-formed non-faulting CFG step. -/
theorem execCfg_progress_step (fuel : Nat) (cfg : CfgProg) (b : BlockId) (blk : BasicBlock)
    (s : ExecState) (hf : s.fault = .none) (hblk : cfg.blocks b = some blk) :
    (∃ rv sFin, execCfg (fuel + 1) cfg b s = .returned rv sFin) ∨
    (∃ nxt s2, execTerm blk.term (execBody blk.body s) = .jump nxt s2 ∧
               execCfg (fuel + 1) cfg b s = execCfg fuel cfg nxt s2) ∨
    (∃ f, execCfg (fuel + 1) cfg b s = .trapped f) := by
  simp only [execCfg, hf, hblk]
  cases ht : execTerm blk.term (execBody blk.body s) with
  | finish rv sFin => exact Or.inl ⟨rv, sFin, rfl⟩
  | jump nxt s2 => exact Or.inr (Or.inl ⟨nxt, s2, rfl, rfl⟩)
  | fault f => exact Or.inr (Or.inr ⟨f, rfl⟩)

/-! ============================================================================
    Part 2: Bumped-RC Simulation, `rc_cfg_safe_cross`, Adjacent & Intra-Block
            Cancellation, and Trivial RC Elision
    ============================================================================ -/

/-- Register-write predicate: `true` iff `ins` defines/overwrites register `x`. -/
def writesReg (x : VReg) (ins : Instr) : Bool :=
  match ins with
  | .constSmallInt dst _ => dst == x
  | .constNull dst       => dst == x
  | .rodataAddr dst _    => dst == x
  | .pureArith dst _ _ _ => dst == x
  | .loadI64 dst _ _     => dst == x
  | .storeI64 _ _        => false
  | .select dst _ _ _    => dst == x
  | .roCall dst _        => dst == x
  | .effectCall dst _    => dst == x
  | .rcDup _             => false
  | .rcDrop _            => false
  | .intDup _            => false
  | .intDrop _           => false
  | .wipe _              => false
  | .secretOp dst _      => dst == x

/-- Terminator-write/alias predicate: `true` iff a `jmp` phi writes or reads `x`. -/
def termTouchesReg (x : VReg) : Term → Bool
  | .jmp _ phis => phis.any (fun p => p.1 == x || p.2 == x)
  | .brIf _ _ _ => false
  | .ret _      => false

theorem applyPhis_preserves_unwritten (old cur : Regs) (phis : List (VReg × VReg)) (x : VReg)
    (hnw : phis.any (fun p => p.1 == x || p.2 == x) = false) :
    applyPhis old phis cur x = cur x := by
  induction phis generalizing cur with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnw
    obtain ⟨⟨hne1, _⟩, hrest⟩ := hnw
    simp only [applyPhis]
    rw [ih (regSet cur p.1 (old p.2)) hrest, regSet_other cur p.1 x _ (Ne.symm hne1)]

theorem applyPhis_congr (old1 old2 cur1 cur2 : Regs) (phis : List (VReg × VReg))
    (hold : ∀ r, old1 r = old2 r) (hcur : ∀ r, cur1 r = cur2 r) :
    ∀ r, applyPhis old1 phis cur1 r = applyPhis old2 phis cur2 r := by
  induction phis generalizing cur1 cur2 with
  | nil => exact hcur
  | cons p rest ih =>
    intro r
    simp only [applyPhis]
    refine ih (regSet cur1 p.1 (old1 p.2)) (regSet cur2 p.1 (old2 p.2)) (fun y => ?_) r
    by_cases hy : y = p.1
    · subst hy; simp [regSet, hold p.2]
    · simp [regSet, hy, hcur y]

theorem stepInstr_preserves_unwritten_reg (ins : Instr) (s : ExecState) (x : VReg)
    (hnw : writesReg x ins = false) :
    (stepInstr ins s).regs x = s.regs x := by
  cases hf : s.fault with
  | none =>
    cases ins with
    | constSmallInt dst _ | constNull dst | rodataAddr dst _
    | pureArith dst _ _ _ | select dst _ _ _ | secretOp dst _ =>
      have hne : x ≠ dst := by
        simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
      simp [stepInstr, hf, regSet, hne]
    | loadI64 dst base off =>
      have hne : x ≠ dst := by
        simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
      simp only [stepInstr, hf]
      cases s.regs base with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => rfl
        | some c =>
          dsimp only
          by_cases hz : c.rc == 0
          · simp [hz]
          · by_cases hoff : off < -8 <;> simp [hz, hoff, regSet, hne]
      | immortal _ => simp [regSet, hne]
      | smallInt _ | nullPtr => rfl
    | storeI64 base _ =>
      simp only [stepInstr, hf]
      cases s.regs base with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => rfl
        | some c => dsimp only; by_cases hz : c.rc == 0 <;> simp [hz]
      | smallInt _ | nullPtr | immortal _ => rfl
    | roCall dst arg =>
      have hne : x ≠ dst := by
        simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
      simp only [stepInstr, hf]
      cases s.regs arg with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => rfl
        | some c => dsimp only; by_cases hz : c.rc == 0 <;> simp [hz, regSet, hne]
      | smallInt _ | immortal _ | nullPtr => simp [regSet, hne]
    | effectCall dst arg =>
      have hne : x ≠ dst := by
        simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
      simp only [stepInstr, hf]
      cases s.regs arg with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => rfl
        | some c => dsimp only; by_cases hz : c.rc == 0 <;> simp [hz, regSet, hne]
      | smallInt _ | immortal _ | nullPtr => simp [regSet, hne]
    | rcDup y | rcDrop y =>
      simp only [stepInstr, hf]
      cases s.regs y with
      | rcPtr p =>
        dsimp only
        cases s.heap p with
        | none => rfl
        | some c => dsimp only; by_cases hz : c.rc == 0 <;> simp [hz]
      | smallInt _ | nullPtr | immortal _ | bigIntPtr _ => rfl
    | intDup y | intDrop y =>
      simp only [stepInstr, hf]
      cases s.regs y with
      | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => rfl
        | some c => dsimp only; by_cases hz : c.rc == 0 <;> simp [hz]
      | smallInt _ | nullPtr | immortal _ | rcPtr _ => rfl
    | wipe y =>
      simp only [stepInstr, hf]
      cases s.regs y with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => rfl
        | some c => dsimp only; by_cases hz : c.rc == 0 <;> simp [hz]
      | smallInt _ | nullPtr | immortal _ => rfl
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    simp [stepInstr, hf]

/-- Bumped-RC simulation relation `RcBumped a k sHi sLo`. -/
def RcBumped (a : Addr) (k : Nat) (sHi sLo : ExecState) : Prop :=
  sHi.fault = sLo.fault ∧
  (sHi.fault = .none →
    (∀ r, sHi.regs r = sLo.regs r) ∧
    (∀ b, b ≠ a → sHi.heap b = sLo.heap b) ∧
    (∃ c, sLo.heap a = some c ∧ c.rc ≥ 1 ∧ sHi.heap a = some { c with rc := c.rc + k }))

theorem rcBumped_zero_stateEq {a : Addr} {sHi sLo : ExecState}
    (h : RcBumped a 0 sHi sLo) (hf : sHi.fault = .none) : StateEq sHi sLo := by
  obtain ⟨hfeq, hnf⟩ := h
  obtain ⟨hregs, hoth, c, hlo, _, hhi⟩ := hnf hf
  refine ⟨hfeq, fun b => ?_, hregs⟩
  by_cases hba : b = a
  · subst hba; rw [hhi, hlo]; simp
  · exact hoth b hba

theorem rcBumped_zero_obsEq {a : Addr} {sHi sLo : ExecState}
    (h : RcBumped a 0 sHi sLo) : ObsEq sHi sLo :=
  ⟨h.1, fun hf => rcBumped_zero_stateEq h hf⟩

theorem rcBumped_live_lo {a : Addr} {k : Nat} {sHi sLo : ExecState}
    (h : RcBumped a k sHi sLo) (hf : sHi.fault = .none) : LiveAddr sLo a := by
  obtain ⟨_, hnf⟩ := h
  obtain ⟨_, _, c, hlo, hlive, _⟩ := hnf hf
  exact ⟨c, hlo, hlive⟩

theorem rcBumped_live_hi {a : Addr} {k : Nat} {sHi sLo : ExecState}
    (h : RcBumped a k sHi sLo) (hf : sHi.fault = .none) : LiveAddr sHi a := by
  obtain ⟨_, hnf⟩ := h
  obtain ⟨_, _, c, _, hlive, hhi⟩ := hnf hf
  exact ⟨{ c with rc := c.rc + k }, hhi, by dsimp only; omega⟩

theorem rcBumped_refl_of_live {a : Addr} {s : ExecState} (hLive : LiveAddr s a) :
    RcBumped a 0 s s := by
  obtain ⟨c, hc, hrc⟩ := hLive
  refine ⟨rfl, fun _ => ⟨fun _ => rfl, fun _ _ => rfl, c, hc, hrc, by simp [hc]⟩⟩

/-- Stepping `dupInstr dk x` on `sHi` alone increments the bump count from `k` to `k + 1`. -/
theorem step_dupInstr_bumps {dk : RcKind} {x : VReg} {a : Addr} {k : Nat} {sHi sLo : ExecState}
    (h : RcBumped a k sHi sLo)
    (hreg : sHi.fault = .none → sHi.regs x = ptrVal dk a) :
    RcBumped a (k + 1) (stepInstr (dupInstr dk x) sHi) sLo := by
  obtain ⟨hfeq, hnf⟩ := h
  cases hf : sHi.fault with
  | none =>
    obtain ⟨hregs, hoth, c, hlo, hrc, hhi⟩ := hnf hf
    have hrx := hreg hf
    have hnz : (c.rc + k == 0) = false := beq_false_of_ne (by omega)
    cases dk with
    | rc =>
      simp only [dupInstr, ptrVal] at hrx ⊢
      have hstep : stepInstr (.rcDup x) sHi =
          { sHi with heap := heapSet sHi.heap a (some { c with rc := c.rc + k + 1 }) } := by
        simp [stepInstr, hf, hrx, hhi, hnz]
      rw [hstep]
      refine ⟨by simpa [hf] using hfeq, fun _ => ⟨hregs, fun b hba => ?_, c, hlo, hrc, ?_⟩⟩
      · simp [heapSet, hba, hoth b hba]
      · simp [heapSet, Nat.add_assoc]
    | bigInt =>
      simp only [dupInstr, ptrVal] at hrx ⊢
      have hstep : stepInstr (.intDup x) sHi =
          { sHi with heap := heapSet sHi.heap a (some { c with rc := c.rc + k + 1 }) } := by
        simp [stepInstr, hf, hrx, hhi, hnz]
      rw [hstep]
      refine ⟨by simpa [hf] using hfeq, fun _ => ⟨hregs, fun b hba => ?_, c, hlo, hrc, ?_⟩⟩
      · simp [heapSet, hba, hoth b hba]
      · simp [heapSet, Nat.add_assoc]
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    rw [stepInstr_fault_sticky _ sHi (by simp [hf])]
    exact ⟨hfeq, fun h0 => by rw [hf] at h0; cases h0⟩

/-- Stepping `dropInstr dk x` on `sHi` alone decrements the bump count from `k + 1` to `k`. -/
theorem step_dropInstr_unbumps {dk : RcKind} {x : VReg} {a : Addr} {k : Nat} {sHi sLo : ExecState}
    (h : RcBumped a (k + 1) sHi sLo)
    (hreg : sHi.fault = .none → sHi.regs x = ptrVal dk a) :
    RcBumped a k (stepInstr (dropInstr dk x) sHi) sLo := by
  obtain ⟨hfeq, hnf⟩ := h
  cases hf : sHi.fault with
  | none =>
    obtain ⟨hregs, hoth, c, hlo, hrc, hhi⟩ := hnf hf
    have hrx := hreg hf
    have hnz : (c.rc + (k + 1) == 0) = false := beq_false_of_ne (by omega)
    cases dk with
    | rc =>
      simp only [dropInstr, ptrVal] at hrx ⊢
      have hstep : stepInstr (.rcDrop x) sHi =
          { sHi with heap := heapSet sHi.heap a (some { c with rc := c.rc + (k + 1) - 1 }) } := by
        simp [stepInstr, hf, hrx, hhi, hnz]
      rw [hstep]
      refine ⟨by simpa [hf] using hfeq, fun _ => ⟨hregs, fun b hba => ?_, c, hlo, hrc, ?_⟩⟩
      · simp [heapSet, hba, hoth b hba]
      · simp [heapSet]
    | bigInt =>
      simp only [dropInstr, ptrVal] at hrx ⊢
      have hstep : stepInstr (.intDrop x) sHi =
          { sHi with heap := heapSet sHi.heap a (some { c with rc := c.rc + (k + 1) - 1 }) } := by
        simp [stepInstr, hf, hrx, hhi, hnz]
      rw [hstep]
      refine ⟨by simpa [hf] using hfeq, fun _ => ⟨hregs, fun b hba => ?_, c, hlo, hrc, ?_⟩⟩
      · simp [heapSet, hba, hoth b hba]
      · simp [heapSet]
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    rw [stepInstr_fault_sticky _ sHi (by simp [hf])]
    exact ⟨hfeq, fun h0 => by rw [hf] at h0; cases h0⟩

/-- Stepping `dupInstr dk x` on `sLo` when `RcBumped a 1 sHi sLo` brings `sLo` up to `sHi` (`ObsEq` + `rc ≥ 2`). -/
theorem step_dupInstr_lo_catches_up {dk : RcKind} {x : VReg} {a : Addr} {sHi sLo : ExecState}
    (h : RcBumped a 1 sHi sLo)
    (hreg : sHi.fault = .none → sHi.regs x = ptrVal dk a) :
    ObsEq sHi (stepInstr (dupInstr dk x) sLo) ∧
    (sHi.fault = .none → ∃ c, (stepInstr (dupInstr dk x) sLo).heap a = some c ∧ c.rc ≥ 2) := by
  obtain ⟨hfeq, hnf⟩ := h
  cases hf : sHi.fault with
  | none =>
    have hfLo : sLo.fault = .none := hfeq.symm.trans hf
    obtain ⟨hregs, hoth, c, hlo, hrc, hhi⟩ := hnf hf
    have hrx : sLo.regs x = ptrVal dk a := (hregs x).symm.trans (hreg hf)
    have hnz : (c.rc == 0) = false := beq_false_of_ne (by omega)
    cases dk with
    | rc =>
      simp only [dupInstr, ptrVal] at hrx ⊢
      have hstep : stepInstr (.rcDup x) sLo =
          { sLo with heap := heapSet sLo.heap a (some { c with rc := c.rc + 1 }) } := by
        simp [stepInstr, hfLo, hrx, hlo, hnz]
      rw [hstep]
      refine ⟨⟨by rw [hf, hfLo], fun _ => ⟨by rw [hf, hfLo], fun b => ?_, hregs⟩⟩,
              fun _ => ⟨{ c with rc := c.rc + 1 }, by simp [heapSet], by dsimp only; omega⟩⟩
      by_cases hba : b = a
      · subst hba; simp [heapSet, hhi]
      · simp [heapSet, hba, hoth b hba]
    | bigInt =>
      simp only [dupInstr, ptrVal] at hrx ⊢
      have hstep : stepInstr (.intDup x) sLo =
          { sLo with heap := heapSet sLo.heap a (some { c with rc := c.rc + 1 }) } := by
        simp [stepInstr, hfLo, hrx, hlo, hnz]
      rw [hstep]
      refine ⟨⟨by rw [hf, hfLo], fun _ => ⟨by rw [hf, hfLo], fun b => ?_, hregs⟩⟩,
              fun _ => ⟨{ c with rc := c.rc + 1 }, by simp [heapSet], by dsimp only; omega⟩⟩
      by_cases hba : b = a
      · subst hba; simp [heapSet, hhi]
      · simp [heapSet, hba, hoth b hba]
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    have hfLo : sLo.fault ≠ .none := by rw [← hfeq, hf]; intro h0; cases h0
    rw [stepInstr_fault_sticky _ sLo hfLo]
    exact ⟨⟨hfeq, fun h0 => by rw [hf] at h0; cases h0⟩, fun h0 => by cases h0⟩

/-- Stepping `dropInstr dk x` on `sLo` when `ObsEq sHi sLo` and `c.rc ≥ 2` restores `RcBumped a 1 sHi (stepInstr drop sLo)`. -/
theorem step_dropInstr_lo_restores_bump {dk : RcKind} {x : VReg} {a : Addr} {sHi sLo : ExecState}
    (hobs : ObsEq sHi sLo)
    (hreg : sHi.fault = .none → sHi.regs x = ptrVal dk a)
    (hrc2 : sHi.fault = .none → ∃ c, sLo.heap a = some c ∧ c.rc ≥ 2) :
    RcBumped a 1 sHi (stepInstr (dropInstr dk x) sLo) := by
  cases hf : sHi.fault with
  | none =>
    have hst := hobs.2 hf
    have hfLo : sLo.fault = .none := hst.1.symm.trans hf
    obtain ⟨c, hlo, hrc⟩ := hrc2 hf
    have hhi : sHi.heap a = some c := (hst.2.1 a).trans hlo
    have hrx : sLo.regs x = ptrVal dk a := (hst.2.2 x).symm.trans (hreg hf)
    have hnz : (c.rc == 0) = false := beq_false_of_ne (by omega)
    cases dk with
    | rc =>
      simp only [dropInstr, ptrVal] at hrx ⊢
      have hstep : stepInstr (.rcDrop x) sLo =
          { sLo with heap := heapSet sLo.heap a (some { c with rc := c.rc - 1 }) } := by
        simp [stepInstr, hfLo, hrx, hlo, hnz]
      rw [hstep]
      refine ⟨by rw [hf, hfLo], fun _ => ⟨hst.2.2, fun b hba => ?_, { c with rc := c.rc - 1 }, by simp [heapSet], by dsimp only; omega, ?_⟩⟩
      · simp [heapSet, hba, hst.2.1 b]
      · rw [hhi]; cases c; dsimp only at hrc ⊢; simp only [Option.some.injEq, Cell.mk.injEq, and_true]; omega
    | bigInt =>
      simp only [dropInstr, ptrVal] at hrx ⊢
      have hstep : stepInstr (.intDrop x) sLo =
          { sLo with heap := heapSet sLo.heap a (some { c with rc := c.rc - 1 }) } := by
        simp [stepInstr, hfLo, hrx, hlo, hnz]
      rw [hstep]
      refine ⟨by rw [hf, hfLo], fun _ => ⟨hst.2.2, fun b hba => ?_, { c with rc := c.rc - 1 }, by simp [heapSet], by dsimp only; omega, ?_⟩⟩
      · simp [heapSet, hba, hst.2.1 b]
      · rw [hhi]; cases c; dsimp only at hrc ⊢; simp only [Option.some.injEq, Cell.mk.injEq, and_true]; omega
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    have hfLo : sLo.fault ≠ .none := by rw [← hobs.1, hf]; intro h0; cases h0
    rw [stepInstr_fault_sticky _ sLo hfLo]
    exact ⟨hobs.1, fun h0 => by rw [hf] at h0; cases h0⟩

/-- Safe-cross predicate mirroring `rc_cfg_safe_cross` in `ir_opt_rc_coalesce_cfg.zed`. -/
def safeCross (dk : RcKind) (x : VReg) (ins : Instr) : Bool :=
  if writesReg x ins then false
  else
    match ins with
    | .constSmallInt _ _     => true
    | .constNull _           => true
    | .rodataAddr _ _        => true
    | .pureArith _ _ _ _     => true
    | .loadI64 _ _ off       => decide (off ≥ -8)
    | .storeI64 _ _          => false
    | .select _ _ tVal fVal  => (tVal != x) && (fVal != x)
    | .roCall _ _            => true
    | .effectCall _ _        => false
    | .rcDup y               => y != x
    | .rcDrop _              => false
    | .intDup y              => y != x
    | .intDrop y             => (dk == .rc) && (y != x)
    | .wipe _                => false
    | .secretOp _ _          => false

theorem safeCross_not_writesReg {dk : RcKind} {x : VReg} {ins : Instr}
    (h : safeCross dk x ins = true) : writesReg x ins = false := by
  unfold safeCross at h
  cases hw : writesReg x ins with
  | false => rfl
  | true => simp [hw] at h

private theorem heapSet_preserves_rcBumped_other {a p : Addr} {k : Nat}
    {sHi sLo : ExecState} {cNew : Option Cell}
    (hfeq : sHi.fault = .none) (hfeqLo : sLo.fault = .none)
    (hregs : ∀ r, sHi.regs r = sLo.regs r)
    (hoth : ∀ b, b ≠ a → sHi.heap b = sLo.heap b)
    (c : Cell) (hlo : sLo.heap a = some c) (hrc : c.rc ≥ 1)
    (hhi : sHi.heap a = some { c with rc := c.rc + k })
    (hp : p ≠ a) :
    RcBumped a k { sHi with heap := heapSet sHi.heap p cNew }
                 { sLo with heap := heapSet sLo.heap p cNew } := by
  refine ⟨by rw [hfeq, hfeqLo], fun _ => ⟨hregs, fun b hba => ?_, c, ?_, hrc, ?_⟩⟩
  · by_cases hbp : b = p
    · subst hbp; simp [heapSet]
    · simp [heapSet, hbp, hoth b hba]
  · simp [heapSet, hp.symm, hlo]
  · simp [heapSet, hp.symm, hhi]

/-- Low-ZIR type-partition invariant: an `rcPtr a` address is never also held as a `bigIntPtr a`. -/
def NoCrossKindAlias (dk : RcKind) (a : Addr) (s : ExecState) : Prop :=
  dk = .rc → ∀ y, s.regs y ≠ .bigIntPtr a

theorem applyPhis_preserves_noCrossKindAlias {dk : RcKind} {a : Addr}
    (old cur : Regs) (phis : List (VReg × VReg))
    (hold : dk = .rc → ∀ y, old y ≠ .bigIntPtr a)
    (hcur : dk = .rc → ∀ y, cur y ≠ .bigIntPtr a) :
    dk = .rc → ∀ y, applyPhis old phis cur y ≠ .bigIntPtr a := by
  induction phis generalizing cur with
  | nil => exact hcur
  | cons p rest ih =>
    refine ih (regSet cur p.1 (old p.2)) (fun hdk y => ?_)
    by_cases hy : y = p.1
    · subst hy; simp [regSet]; exact hold hdk p.2
    · simp [regSet, hy]; exact hcur hdk y

/-- Key Simulation Lemma: every `safeCross dk x` instruction preserves `RcBumped a k`. -/
theorem step_safeCross_preserves_rcBumped {dk : RcKind} {x : VReg} {a : Addr} {k : Nat}
    {ins : Instr} {sHi sLo : ExecState}
    (hsafe : safeCross dk x ins = true)
    (h : RcBumped a k sHi sLo)
    (hdisj : sHi.fault = .none → NoCrossKindAlias dk a sHi) :
    RcBumped a k (stepInstr ins sHi) (stepInstr ins sLo) := by
  obtain ⟨hfeq, hnf⟩ := h
  cases hf : sHi.fault with
  | none =>
    have hfLo : sLo.fault = .none := hfeq.symm.trans hf
    obtain ⟨hregs, hoth, c, hlo, hrc, hhi⟩ := hnf hf
    have hdisj0 := hdisj hf
    cases ins with
    | constSmallInt dst imm =>
      simp only [stepInstr, hf, hfLo]
      refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
      by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
    | constNull dst =>
      simp only [stepInstr, hf, hfLo]
      refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
      by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
    | rodataAddr dst tag =>
      simp only [stepInstr, hf, hfLo]
      refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
      by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
    | pureArith dst r1 r2 op =>
      simp only [stepInstr, hf, hfLo, hregs r1, hregs r2]
      refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
      by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
    | loadI64 dst base off =>
      have hoff : ¬ (off < -8) := by
        unfold safeCross at hsafe
        cases hw : writesReg x (.loadI64 dst base off) with
        | true => simp [hw] at hsafe
        | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsafe
          omega
      simp only [stepInstr, hf, hfLo, hregs base]
      cases sLo.regs base with
      | rcPtr p | bigIntPtr p =>
        by_cases hpa : p = a
        · subst hpa
          have hnzHi : (c.rc + k == 0) = false := beq_false_of_ne (by omega)
          have hnzLo : (c.rc == 0) = false := beq_false_of_ne (by omega)
          simp only [hhi, hlo, hnzHi, hnzLo, hoff, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
          by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
        · dsimp only; rw [hoth p hpa]
          cases sLo.heap p with
          | none => exact ⟨rfl, fun h0 => by simp at h0⟩
          | some cp =>
            by_cases hz : cp.rc == 0
            · simp only [hz, ↓reduceIte]; exact ⟨rfl, fun h0 => by simp at h0⟩
            · simp only [hz, hoff, Bool.false_eq_true, ↓reduceIte]
              refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
              by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
      | immortal _ =>
        refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
        by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
      | smallInt _ | nullPtr => exact ⟨rfl, fun h0 => by simp at h0⟩
    | storeI64 _ _ =>
      unfold safeCross at hsafe; simp [writesReg] at hsafe
    | select dst cond tVal fVal =>
      simp only [stepInstr, hf, hfLo, hregs cond, hregs tVal, hregs fVal]
      refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
      by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
    | roCall dst arg =>
      simp only [stepInstr, hf, hfLo, hregs arg]
      cases sLo.regs arg with
      | rcPtr p | bigIntPtr p =>
        by_cases hpa : p = a
        · subst hpa
          have hnzHi : (c.rc + k == 0) = false := beq_false_of_ne (by omega)
          have hnzLo : (c.rc == 0) = false := beq_false_of_ne (by omega)
          simp only [hhi, hlo, hnzHi, hnzLo, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
          by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
        · dsimp only; rw [hoth p hpa]
          cases sLo.heap p with
          | none => exact ⟨rfl, fun h0 => by simp at h0⟩
          | some cp =>
            by_cases hz : cp.rc == 0
            · simp only [hz, ↓reduceIte]; exact ⟨rfl, fun h0 => by simp at h0⟩
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
              by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
      | smallInt _ | immortal _ | nullPtr =>
        refine ⟨rfl, fun _ => ⟨fun r => ?_, hoth, c, hlo, hrc, hhi⟩⟩
        by_cases hrd : r = dst <;> simp [regSet, hrd, hregs]
    | effectCall dst arg =>
      unfold safeCross at hsafe
      cases hw : writesReg x (.effectCall dst arg) <;> simp [hw] at hsafe
    | rcDup y =>
      simp only [stepInstr, hf, hfLo, hregs y]
      cases sLo.regs y with
      | nullPtr | immortal _ =>
        exact ⟨by rw [hf, hfLo], fun _ => ⟨hregs, hoth, c, hlo, hrc, hhi⟩⟩
      | rcPtr p =>
        by_cases hpa : p = a
        · subst hpa
          have hnzHi : (c.rc + k == 0) = false := beq_false_of_ne (by omega)
          have hnzLo : (c.rc == 0) = false := beq_false_of_ne (by omega)
          simp only [hhi, hlo, hnzHi, hnzLo, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, fun _ => ⟨hregs, fun b hba => ?_, { c with rc := c.rc + 1 }, heapSet_same _ _ _, by dsimp only; omega, ?_⟩⟩
          · simp [heapSet, hba, hoth b hba]
          · simp only [heapSet, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Cell.mk.injEq, and_true]
            omega
        · dsimp only; rw [hoth p hpa]
          cases sLo.heap p with
          | none => exact ⟨rfl, fun h0 => by simp at h0⟩
          | some cp =>
            by_cases hz : cp.rc == 0
            · simp only [hz, ↓reduceIte]; exact ⟨rfl, fun h0 => by simp at h0⟩
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              simpa [hf, hfLo] using (heapSet_preserves_rcBumped_other (cNew := _) hf hfLo hregs hoth c hlo hrc hhi hpa)
      | smallInt _ | bigIntPtr _ => exact ⟨rfl, fun h0 => by simp at h0⟩
    | rcDrop _ =>
      unfold safeCross at hsafe; simp [writesReg] at hsafe
    | intDup y =>
      simp only [stepInstr, hf, hfLo, hregs y]
      cases sLo.regs y with
      | smallInt _ =>
        exact ⟨by rw [hf, hfLo], fun _ => ⟨hregs, hoth, c, hlo, hrc, hhi⟩⟩
      | bigIntPtr p =>
        by_cases hpa : p = a
        · subst hpa
          have hnzHi : (c.rc + k == 0) = false := beq_false_of_ne (by omega)
          have hnzLo : (c.rc == 0) = false := beq_false_of_ne (by omega)
          simp only [hhi, hlo, hnzHi, hnzLo, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, fun _ => ⟨hregs, fun b hba => ?_, { c with rc := c.rc + 1 }, heapSet_same _ _ _, by dsimp only; omega, ?_⟩⟩
          · simp [heapSet, hba, hoth b hba]
          · simp only [heapSet, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Cell.mk.injEq, and_true]
            omega
        · dsimp only; rw [hoth p hpa]
          cases sLo.heap p with
          | none => exact ⟨rfl, fun h0 => by simp at h0⟩
          | some cp =>
            by_cases hz : cp.rc == 0
            · simp only [hz, ↓reduceIte]; exact ⟨rfl, fun h0 => by simp at h0⟩
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              simpa [hf, hfLo] using (heapSet_preserves_rcBumped_other (cNew := _) hf hfLo hregs hoth c hlo hrc hhi hpa)
      | nullPtr | immortal _ | rcPtr _ => exact ⟨rfl, fun h0 => by simp at h0⟩
    | intDrop y =>
      have hdk : dk = .rc := by
        unfold safeCross at hsafe
        simp only [writesReg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsafe
        exact hsafe.1
      simp only [stepInstr, hf, hfLo, hregs y]
      cases hry : sLo.regs y with
      | smallInt _ =>
        exact ⟨by rw [hf, hfLo], fun _ => ⟨hregs, hoth, c, hlo, hrc, hhi⟩⟩
      | bigIntPtr p =>
        have hpa : p ≠ a := by
          intro heq; subst heq
          have hne := hdisj0 hdk y
          rw [hregs y, hry] at hne
          exact hne rfl
        dsimp only; rw [hoth p hpa]
        cases sLo.heap p with
        | none => exact ⟨rfl, fun h0 => by simp at h0⟩
        | some cp =>
          dsimp only
          by_cases hz : cp.rc == 0
          · simp only [hz, ↓reduceIte]; exact ⟨rfl, fun h0 => by simp at h0⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            simpa [hf, hfLo] using (heapSet_preserves_rcBumped_other (cNew := _) hf hfLo hregs hoth c hlo hrc hhi hpa)
      | nullPtr | immortal _ | rcPtr _ => exact ⟨rfl, fun h0 => by simp at h0⟩
    | wipe _ =>
      unfold safeCross at hsafe; simp [writesReg] at hsafe
    | secretOp dst z =>
      unfold safeCross at hsafe
      cases hw : writesReg x (.secretOp dst z) <;> simp [hw] at hsafe
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    have hfLo : sLo.fault ≠ .none := by rw [← hfeq, hf]; intro h0; cases h0
    rw [stepInstr_fault_sticky ins sHi (by simp [hf]), stepInstr_fault_sticky ins sLo hfLo]
    exact ⟨hfeq, fun h0 => by rw [hf] at h0; cases h0⟩

theorem step_preserves_noCrossKindAlias {dk : RcKind} {a : Addr}
    {ins : Instr} {s : ExecState}
    (hdisj : NoCrossKindAlias dk a s) :
    NoCrossKindAlias dk a (stepInstr ins s) := by
  intro hdk y
  cases hf : s.fault with
  | none =>
    cases ins with
    | constSmallInt dst _ =>
      simp only [stepInstr, hf]
      by_cases hyd : y = dst
      · subst hyd; simp [regSet]
      · simp [regSet, hyd]; exact hdisj hdk y
    | constNull dst =>
      simp only [stepInstr, hf]
      by_cases hyd : y = dst
      · subst hyd; simp [regSet]
      · simp [regSet, hyd]; exact hdisj hdk y
    | rodataAddr dst _ =>
      simp only [stepInstr, hf]
      by_cases hyd : y = dst
      · subst hyd; simp [regSet]
      · simp [regSet, hyd]; exact hdisj hdk y
    | pureArith dst _ _ _ =>
      simp only [stepInstr, hf]
      by_cases hyd : y = dst
      · subst hyd; simp [regSet]
      · simp [regSet, hyd]; exact hdisj hdk y
    | loadI64 dst base off =>
      simp only [stepInstr, hf]
      cases s.regs base with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => dsimp only; exact hdisj hdk y
        | some cp =>
          dsimp only
          by_cases hz : cp.rc == 0
          · simp [hz]; exact hdisj hdk y
          · by_cases hoff : off < -8 <;> by_cases hyd : y = dst <;>
              simp [hz, hoff, regSet, hyd] <;> exact hdisj hdk y
      | immortal _ =>
        by_cases hyd : y = dst <;> simp [regSet, hyd] <;> exact hdisj hdk y
      | smallInt _ | nullPtr => exact hdisj hdk y
    | storeI64 base _ =>
      simp only [stepInstr, hf]
      cases s.regs base with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => dsimp only; exact hdisj hdk y
        | some cp => dsimp only; by_cases hz : cp.rc == 0 <;> simp [hz] <;> exact hdisj hdk y
      | smallInt _ | nullPtr | immortal _ => exact hdisj hdk y
    | select dst cond tVal fVal =>
      simp only [stepInstr, hf]
      by_cases hyd : y = dst
      · subst hyd; simp only [regSet, beq_self_eq_true, ↓reduceIte]
        split
        · exact hdisj hdk tVal
        · exact hdisj hdk fVal
      · simp [regSet, hyd]; exact hdisj hdk y
    | roCall dst arg =>
      simp only [stepInstr, hf]
      cases s.regs arg with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => dsimp only; exact hdisj hdk y
        | some cp =>
          dsimp only
          by_cases hz : cp.rc == 0
          · simp [hz]; exact hdisj hdk y
          · by_cases hyd : y = dst <;> simp [hz, regSet, hyd] <;> exact hdisj hdk y
      | smallInt _ | immortal _ | nullPtr =>
        by_cases hyd : y = dst <;> simp [regSet, hyd] <;> exact hdisj hdk y
    | effectCall dst arg =>
      simp only [stepInstr, hf]
      cases s.regs arg with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => dsimp only; exact hdisj hdk y
        | some cp =>
          dsimp only
          by_cases hz : cp.rc == 0
          · simp [hz]; exact hdisj hdk y
          · by_cases hyd : y = dst <;> simp [hz, regSet, hyd] <;> exact hdisj hdk y
      | smallInt _ | immortal _ | nullPtr =>
        by_cases hyd : y = dst <;> simp [regSet, hyd] <;> exact hdisj hdk y
    | rcDup z | rcDrop z =>
      simp only [stepInstr, hf]
      cases s.regs z with
      | rcPtr p =>
        dsimp only
        cases s.heap p with
        | none => dsimp only; exact hdisj hdk y
        | some cp => dsimp only; by_cases hz : cp.rc == 0 <;> simp [hz] <;> exact hdisj hdk y
      | smallInt _ | nullPtr | immortal _ | bigIntPtr _ => exact hdisj hdk y
    | intDup z | intDrop z =>
      simp only [stepInstr, hf]
      cases s.regs z with
      | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => dsimp only; exact hdisj hdk y
        | some cp => dsimp only; by_cases hz : cp.rc == 0 <;> simp [hz] <;> exact hdisj hdk y
      | smallInt _ | nullPtr | immortal _ | rcPtr _ => exact hdisj hdk y
    | wipe z =>
      simp only [stepInstr, hf]
      cases s.regs z with
      | rcPtr p | bigIntPtr p =>
        dsimp only
        cases s.heap p with
        | none => dsimp only; exact hdisj hdk y
        | some cp => dsimp only; by_cases hz : cp.rc == 0 <;> simp [hz] <;> exact hdisj hdk y
      | smallInt _ | nullPtr | immortal _ => exact hdisj hdk y
    | secretOp dst z =>
      simp only [stepInstr, hf]
      by_cases hyd : y = dst
      · subst hyd; simp [regSet]; exact hdisj hdk z
      · simp [regSet, hyd]; exact hdisj hdk y
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    rw [stepInstr_fault_sticky ins s (by simp [hf])]
    exact hdisj hdk y

theorem execBody_preserves_noCrossKindAlias {dk : RcKind} {a : Addr}
    (body : List Instr) {s : ExecState} (hdisj : NoCrossKindAlias dk a s) :
    NoCrossKindAlias dk a (execBody body s) := by
  induction body generalizing s with
  | nil => exact hdisj
  | cons ins rest ih => exact ih (step_preserves_noCrossKindAlias hdisj)

theorem execBody_safeCross_preserves_rcBumped {dk : RcKind} {x : VReg} {a : Addr} {k : Nat}
    (mid : List Instr) {sHi sLo : ExecState}
    (hsafe : ∀ ins ∈ mid, safeCross dk x ins = true)
    (h : RcBumped a k sHi sLo)
    (hdisj : sHi.fault = .none → NoCrossKindAlias dk a sHi) :
    RcBumped a k (execBody mid sHi) (execBody mid sLo) := by
  induction mid generalizing sHi sLo with
  | nil => exact h
  | cons ins rest ih =>
    have h1 : safeCross dk x ins = true := hsafe ins (List.mem_cons_self ..)
    have hrest : ∀ i ∈ rest, safeCross dk x i = true :=
      fun i hi => hsafe i (List.mem_cons_of_mem ins hi)
    have hstep := step_safeCross_preserves_rcBumped h1 h hdisj
    refine ih hrest hstep (fun hf' => ?_)
    have hf0 : sHi.fault = .none := by
      cases h0 : sHi.fault with
      | none => rfl
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        rw [stepInstr_fault_sticky ins sHi (by simp [h0])] at hf'
        simp [h0] at hf'
    exact step_preserves_noCrossKindAlias (hdisj hf0)

theorem execBody_preserves_unwritten_reg (mid : List Instr) (s : ExecState) (x : VReg)
    (hnw : ∀ ins ∈ mid, writesReg x ins = false) :
    (execBody mid s).regs x = s.regs x := by
  induction mid generalizing s with
  | nil => rfl
  | cons ins rest ih =>
    have h1 : writesReg x ins = false := hnw ins (List.mem_cons_self ..)
    have hrest : ∀ i ∈ rest, writesReg x i = false :=
      fun i hi => hnw i (List.mem_cons_of_mem ins hi)
    rw [execBody_cons, ih (stepInstr ins s) hrest, stepInstr_preserves_unwritten_reg ins s x h1]

/-- Any `safeCross dk x` instruction never decrements `rc` of address `a` (so `rc ≥ 2` is preserved!). -/
theorem step_safeCross_preserves_rc_ge_two {dk : RcKind} {x : VReg} {a : Addr}
    {ins : Instr} {s : ExecState}
    (hsafe : safeCross dk x ins = true)
    (hdisj : NoCrossKindAlias dk a s)
    (hrc2 : ∃ c, s.heap a = some c ∧ c.rc ≥ 2) :
    (stepInstr ins s).fault = .none → ∃ c', (stepInstr ins s).heap a = some c' ∧ c'.rc ≥ 2 := by
  intro hf'
  have hf : s.fault = .none := by
    cases h0 : s.fault with
    | none => rfl
    | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
      rw [stepInstr_fault_sticky ins s (by simp [h0])] at hf'; simp [h0] at hf'
  obtain ⟨c, hca, hrc⟩ := hrc2
  cases ins with
  | constSmallInt _ _ | constNull _ | rodataAddr _ _ | pureArith _ _ _ _ | select _ _ _ _ =>
    exact ⟨c, by simpa [stepInstr, hf] using hca, hrc⟩
  | loadI64 _ base off =>
    simp only [stepInstr, hf] at hf' ⊢
    cases hrb : s.regs base with
    | rcPtr p | bigIntPtr p =>
      simp only [hrb] at hf' ⊢
      cases hp : s.heap p with
      | none => simp [hp] at hf'
      | some cp =>
        simp only [hp] at hf' ⊢
        by_cases hz : cp.rc == 0
        · simp [hz] at hf'
        · by_cases hoff : off < -8 <;> exact ⟨c, by simpa [hz, hoff] using hca, hrc⟩
    | immortal _ => exact ⟨c, hca, hrc⟩
    | smallInt _ | nullPtr => simp [hrb] at hf'
  | storeI64 _ _ => unfold safeCross at hsafe; simp [writesReg] at hsafe
  | roCall _ arg =>
    simp only [stepInstr, hf] at hf' ⊢
    cases hra : s.regs arg with
    | rcPtr p | bigIntPtr p =>
      simp only [hra] at hf' ⊢
      cases hp : s.heap p with
      | none => simp [hp] at hf'
      | some cp =>
        simp only [hp] at hf' ⊢
        by_cases hz : cp.rc == 0
        · simp [hz] at hf'
        · exact ⟨c, by simpa [hz] using hca, hrc⟩
    | smallInt _ | immortal _ | nullPtr => exact ⟨c, hca, hrc⟩
  | effectCall dst arg =>
    unfold safeCross at hsafe
    cases hw : writesReg x (.effectCall dst arg) <;> simp [hw] at hsafe
  | rcDup y =>
    simp only [stepInstr, hf] at hf' ⊢
    cases hry : s.regs y with
    | nullPtr | immortal _ => exact ⟨c, hca, hrc⟩
    | rcPtr p =>
      simp only [hry] at hf' ⊢
      cases hp : s.heap p with
      | none => simp [hp] at hf'
      | some cp =>
        simp only [hp] at hf' ⊢
        by_cases hz : cp.rc == 0
        · simp [hz] at hf'
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          by_cases hpa : a = p
          · subst hpa
            have hcp : cp = c := Option.some.inj (hp.symm.trans hca)
            subst hcp
            exact ⟨{ cp with rc := cp.rc + 1 }, heapSet_same _ _ _, by dsimp only; omega⟩
          · exact ⟨c, by simp [heapSet, hpa, hca], hrc⟩
    | smallInt _ | bigIntPtr _ => simp [hry] at hf'
  | rcDrop _ => unfold safeCross at hsafe; simp [writesReg] at hsafe
  | intDup y =>
    simp only [stepInstr, hf] at hf' ⊢
    cases hry : s.regs y with
    | smallInt _ => exact ⟨c, hca, hrc⟩
    | bigIntPtr p =>
      simp only [hry] at hf' ⊢
      cases hp : s.heap p with
      | none => simp [hp] at hf'
      | some cp =>
        simp only [hp] at hf' ⊢
        by_cases hz : cp.rc == 0
        · simp [hz] at hf'
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          by_cases hpa : a = p
          · subst hpa
            have hcp : cp = c := Option.some.inj (hp.symm.trans hca)
            subst hcp
            exact ⟨{ cp with rc := cp.rc + 1 }, heapSet_same _ _ _, by dsimp only; omega⟩
          · exact ⟨c, by simp [heapSet, hpa, hca], hrc⟩
    | nullPtr | immortal _ | rcPtr _ => simp [hry] at hf'
  | intDrop y =>
    have hdk : dk = .rc := by
      unfold safeCross at hsafe
      simp only [writesReg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsafe
      exact hsafe.1
    simp only [stepInstr, hf] at hf' ⊢
    cases hry : s.regs y with
    | smallInt _ => exact ⟨c, hca, hrc⟩
    | bigIntPtr p =>
      simp only [hry] at hf' ⊢
      have hpa : a ≠ p := fun heq => by
        subst heq; exact hdisj hdk y hry
      cases hp : s.heap p with
      | none => simp [hp] at hf'
      | some cp =>
        simp only [hp] at hf' ⊢
        by_cases hz : cp.rc == 0
        · simp [hz] at hf'
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          exact ⟨c, by simp [heapSet, hpa, hca], hrc⟩
    | nullPtr | immortal _ | rcPtr _ => simp [hry] at hf'
  | wipe _ => unfold safeCross at hsafe; simp [writesReg] at hsafe
  | secretOp dst z =>
    unfold safeCross at hsafe
    cases hw : writesReg x (.secretOp dst z) <;> simp [hw] at hsafe

theorem execBody_safeCross_preserves_rc_ge_two {dk : RcKind} {x : VReg} {a : Addr}
    (body : List Instr) {s : ExecState}
    (hsafe : ∀ ins ∈ body, safeCross dk x ins = true)
    (hdisj : NoCrossKindAlias dk a s)
    (hrc2 : ∃ c, s.heap a = some c ∧ c.rc ≥ 2) :
    (execBody body s).fault = .none → ∃ c', (execBody body s).heap a = some c' ∧ c'.rc ≥ 2 := by
  induction body generalizing s with
  | nil => intro _; exact hrc2
  | cons ins rest ih =>
    intro hf'
    have h1 : safeCross dk x ins = true := hsafe ins (List.mem_cons_self ..)
    have hrest : ∀ i ∈ rest, safeCross dk x i = true :=
      fun i hi => hsafe i (List.mem_cons_of_mem ins hi)
    have hf1 : (stepInstr ins s).fault = .none := by
      cases h0 : (stepInstr ins s).fault with
      | none => rfl
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        rw [execBody_cons, execBody_fault_sticky rest _ (by simp [h0])] at hf'
        simp [h0] at hf'
    have hrc2' := step_safeCross_preserves_rc_ge_two h1 hdisj hrc2 hf1
    exact ih hrest (step_preserves_noCrossKindAlias hdisj) hrc2' hf'

/-! ### Theorem 1 & 2: Adjacent and Intra-Block Borrow-Window Cancellation Soundness -/

theorem intrablock_borrow_window_cancel_sound {dk : RcKind} {x : VReg} {a : Addr}
    (mid : List Instr) (s : ExecState)
    (hlive : LivePtrReg s dk x a)
    (hdisj : NoCrossKindAlias dk a s)
    (hsafe : ∀ ins ∈ mid, safeCross dk x ins = true) :
    ObsEq (execBody ([dupInstr dk x] ++ mid ++ [dropInstr dk x]) s) (execBody mid s) := by
  have h0 : RcBumped a 0 s s := rcBumped_refl_of_live hlive.2
  have h1 : RcBumped a 1 (stepInstr (dupInstr dk x) s) s :=
    step_dupInstr_bumps h0 (fun _ => hlive.1)
  have hdisj1 : (stepInstr (dupInstr dk x) s).fault = .none →
      NoCrossKindAlias dk a (stepInstr (dupInstr dk x) s) :=
    fun _ => step_preserves_noCrossKindAlias hdisj
  have h2 : RcBumped a 1 (execBody mid (stepInstr (dupInstr dk x) s)) (execBody mid s) :=
    execBody_safeCross_preserves_rcBumped mid hsafe h1 hdisj1
  have hregMid : (execBody mid (stepInstr (dupInstr dk x) s)).regs x = ptrVal dk a := by
    rw [execBody_preserves_unwritten_reg mid _ x (fun i hi => safeCross_not_writesReg (hsafe i hi))]
    have hnwDup : writesReg x (dupInstr dk x) = false := by cases dk <;> rfl
    rw [stepInstr_preserves_unwritten_reg _ s x hnwDup]
    exact hlive.1
  have h3 : RcBumped a 0
      (stepInstr (dropInstr dk x) (execBody mid (stepInstr (dupInstr dk x) s)))
      (execBody mid s) :=
    step_dropInstr_unbumps h2 (fun _ => hregMid)
  have hrew : execBody ([dupInstr dk x] ++ mid ++ [dropInstr dk x]) s =
      stepInstr (dropInstr dk x) (execBody mid (stepInstr (dupInstr dk x) s)) := by
    simp [execBody_append]
  rw [hrew]
  exact rcBumped_zero_obsEq h3

theorem intrablock_borrow_window_cancel_exact {dk : RcKind} {x : VReg} {a : Addr}
    (mid : List Instr) (s : ExecState)
    (hlive : LivePtrReg s dk x a)
    (hdisj : NoCrossKindAlias dk a s)
    (hsafe : ∀ ins ∈ mid, safeCross dk x ins = true)
    (hnf : (execBody mid s).fault = .none) :
    let sOrig := execBody ([dupInstr dk x] ++ mid ++ [dropInstr dk x]) s
    let sOpt  := execBody mid s
    StateEq sOrig sOpt ∧ HeapBalance sOrig sOpt ∧
    ZeroLeaks sOrig sOpt ∧ ZeroPrematureFrees sOrig sOpt := by
  have hobs := intrablock_borrow_window_cancel_sound mid s hlive hdisj hsafe
  have hfOrig : (execBody ([dupInstr dk x] ++ mid ++ [dropInstr dk x]) s).fault = .none :=
    hobs.1.trans hnf
  have hst := hobs.2 hfOrig
  have hb := stateEq_implies_heapBalance hst
  exact ⟨hst, hb, heapBalance_implies_zeroLeaks hb, heapBalance_implies_zeroPrematureFrees hb⟩

theorem adjacent_rcDup_rcDrop_cancel_sound (x : VReg) (a : Addr) (s : ExecState)
    (hf : s.fault = .none)
    (hlive : LivePtrReg s .rc x a)
    (hdisj : NoCrossKindAlias .rc a s) :
    StateEq (execBody [.rcDup x, .rcDrop x] s) s ∧
    HeapBalance (execBody [.rcDup x, .rcDrop x] s) s := by
  have h := intrablock_borrow_window_cancel_exact (dk := .rc) [] s hlive hdisj (by simp) (by simpa using hf)
  exact ⟨h.1, h.2.1⟩

theorem adjacent_intDup_intDrop_cancel_sound (x : VReg) (a : Addr) (s : ExecState)
    (hf : s.fault = .none)
    (hlive : LivePtrReg s .bigInt x a) :
    StateEq (execBody [.intDup x, .intDrop x] s) s ∧
    HeapBalance (execBody [.intDup x, .intDrop x] s) s := by
  have hdisj : NoCrossKindAlias .bigInt a s := fun h => by cases h
  have h := intrablock_borrow_window_cancel_exact (dk := .bigInt) [] s hlive hdisj (by simp) (by simpa using hf)
  exact ⟨h.1, h.2.1⟩

/-! ### Executable Intra-Block Coalescing Pass with `@cryptosafe` Guard -/

/-- Count all RC operations (`rcDup`, `rcDrop`, `intDup`, `intDrop`) in a block body. -/
def countRcOps : List Instr → Nat
  | [] => 0
  | ins :: rest =>
    let k := match ins with
      | .rcDup _ | .rcDrop _ | .intDup _ | .intDrop _ => 1
      | _ => 0
    k + countRcOps rest

theorem countRcOps_append (l1 l2 : List Instr) :
    countRcOps (l1 ++ l2) = countRcOps l1 + countRcOps l2 := by
  induction l1 with
  | nil => simp [countRcOps]
  | cons ins rest ih =>
    simp only [List.cons_append, countRcOps, ih]
    omega

/-- Scan forward for a matching `dropInstr dk x` across `safeCross dk x` instructions. -/
def findMatchingDrop (dk : RcKind) (x : VReg) : List Instr → Option (List Instr × List Instr)
  | [] => none
  | ins :: rest =>
    if ins == dropInstr dk x then some ([], rest)
    else if safeCross dk x ins then
      match findMatchingDrop dk x rest with
      | some (mid, tail) => some (ins :: mid, tail)
      | none => none
    else none

theorem findMatchingDrop_spec (dk : RcKind) (x : VReg) (l mid tail : List Instr)
    (h : findMatchingDrop dk x l = some (mid, tail)) :
    l = mid ++ [dropInstr dk x] ++ tail ∧
    (∀ ins ∈ mid, safeCross dk x ins = true) ∧
    mid.length + tail.length < l.length := by
  induction l generalizing mid tail with
  | nil => simp [findMatchingDrop] at h
  | cons ins rest ih =>
    unfold findMatchingDrop at h
    by_cases heq : ins == dropInstr dk x
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hins : ins = dropInstr dk x := beq_iff_eq.mp heq
      subst hins
      refine ⟨by simp, by simp, by simp⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hsafe : safeCross dk x ins = true
      · simp only [hsafe, ↓reduceIte] at h
        cases hrec : findMatchingDrop dk x rest with
        | none => simp [hrec] at h
        | some p =>
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hsplit, hmsafe, hlen⟩ := ih p.1 p.2 hrec
          refine ⟨by simp [hsplit], ?_, by simp; omega⟩
          intro i hi
          cases hi with
          | head => exact hsafe
          | tail _ hmem => exact hmsafe i hmem
      · simp [hsafe] at h

/-- Fuel-bounded intra-block `dup`/`drop` coalescing pass (mirroring `scan_slice_drop`). -/
def coalesceBlockFuel : Nat → List Instr → List Instr
  | 0, l => l
  | _ + 1, [] => []
  | fuel + 1, ins :: rest =>
    match ins with
    | .rcDup x =>
      match findMatchingDrop .rc x rest with
      | some (mid, tail) => coalesceBlockFuel fuel (mid ++ tail)
      | none => ins :: coalesceBlockFuel fuel rest
    | .intDup x =>
      match findMatchingDrop .bigInt x rest with
      | some (mid, tail) => coalesceBlockFuel fuel (mid ++ tail)
      | none => ins :: coalesceBlockFuel fuel rest
    | _ => ins :: coalesceBlockFuel fuel rest

/-- Top-level executable intra-block coalescing pass with `@cryptosafe` policy guard. -/
def coalesceBlockPass (cryptosafe : Bool) (body : List Instr) : List Instr :=
  if cryptosafe then body else coalesceBlockFuel body.length body

theorem coalesceBlockPass_cryptosafe_id (body : List Instr) :
    coalesceBlockPass true body = body := rfl

theorem coalesceBlockFuel_reduces_rc_ops (fuel : Nat) (body : List Instr) :
    countRcOps (coalesceBlockFuel fuel body) ≤ countRcOps body := by
  induction fuel generalizing body with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    cases body with
    | nil => exact Nat.le_refl _
    | cons ins rest =>
      cases ins with
      | rcDup x =>
        simp only [coalesceBlockFuel]
        cases hfind : findMatchingDrop .rc x rest with
        | none =>
          simp only [countRcOps]
          have h := ih rest; omega
        | some p =>
          obtain ⟨hsplit, _, _⟩ := findMatchingDrop_spec .rc x rest p.1 p.2 hfind
          have h := ih (p.1 ++ p.2)
          rw [hsplit]
          simp only [countRcOps, countRcOps_append, dropInstr] at h ⊢
          omega
      | intDup x =>
        simp only [coalesceBlockFuel]
        cases hfind : findMatchingDrop .bigInt x rest with
        | none =>
          simp only [countRcOps]
          have h := ih rest; omega
        | some p =>
          obtain ⟨hsplit, _, _⟩ := findMatchingDrop_spec .bigInt x rest p.1 p.2 hfind
          have h := ih (p.1 ++ p.2)
          rw [hsplit]
          simp only [countRcOps, countRcOps_append, dropInstr] at h ⊢
          omega
      | constSmallInt _ _ | constNull _ | rodataAddr _ _ | pureArith _ _ _ _
      | loadI64 _ _ _ | storeI64 _ _ | select _ _ _ _ | roCall _ _ | effectCall _ _
      | rcDrop _ | intDrop _ | wipe _ | secretOp _ _ =>
        simp only [coalesceBlockFuel, countRcOps]
        have h := ih rest; omega

theorem coalesceBlockPass_reduces_rc_ops (cryptosafe : Bool) (body : List Instr) :
    countRcOps (coalesceBlockPass cryptosafe body) ≤ countRcOps body := by
  unfold coalesceBlockPass
  cases cryptosafe with
  | true => exact Nat.le_refl _
  | false => exact coalesceBlockFuel_reduces_rc_ops body.length body

/-! ### Theorem 3: Trivial Null, Immortal & Unboxed Small-Int RC Elision (`rc_hoist_mark_trivial`) -/

theorem trivial_null_rc_elide_sound (x : VReg) (s : ExecState)
    (hnull : s.regs x = .nullPtr) :
    stepInstr (.rcDup x) s = s ∧ stepInstr (.rcDrop x) s = s := by
  cases hf : s.fault with
  | none => simp [stepInstr, hf, hnull]
  | uaf _ | invalidBlock _ | outOfFuel | typeErr => simp [stepInstr, hf]

theorem trivial_immortal_rc_elide_sound (x : VReg) (tag : Nat) (s : ExecState)
    (himm : s.regs x = .immortal tag) :
    stepInstr (.rcDup x) s = s ∧ stepInstr (.rcDrop x) s = s := by
  cases hf : s.fault with
  | none => simp [stepInstr, hf, himm]
  | uaf _ | invalidBlock _ | outOfFuel | typeErr => simp [stepInstr, hf]

theorem trivial_smallInt_intRc_elide_sound (x : VReg) (n : Int) (s : ExecState)
    (hsm : s.regs x = .smallInt n) :
    stepInstr (.intDup x) s = s ∧ stepInstr (.intDrop x) s = s := by
  cases hf : s.fault with
  | none => simp [stepInstr, hf, hsm]
  | uaf _ | invalidBlock _ | outOfFuel | typeErr => simp [stepInstr, hf]

theorem trivial_dom_branch_eq_null_sound (x : VReg) (s : ExecState)
    (hdom : s.regs x = .nullPtr ∨ ∃ a, s.regs x = .rcPtr a)
    (hfalse : valIsTruthy (s.regs x) = false) :
    stepInstr (.rcDup x) s = s ∧ stepInstr (.rcDrop x) s = s := by
  cases hdom with
  | inl hnull => exact trivial_null_rc_elide_sound x s hnull
  | inr hptr =>
    obtain ⟨a, ha⟩ := hptr
    rw [ha] at hfalse
    simp [valIsTruthy] at hfalse

/-! ============================================================================
    Part 3: Earliest-Drop Hoisting Soundness (`hoist_early_drops_fn`, `rc_build_dep`)
    ============================================================================ -/

/-- Instruction `ins` is independent of address `a` for earliest-drop hoisting
    (mirroring `find_hoist` + `rc_build_dep` in `ir_opt_rc_coalesce.zed`). -/
def indepForEarlyDrop (x : VReg) (a : Addr) (s : ExecState) (ins : Instr) : Prop :=
  writesReg x ins = false ∧
  match ins with
  | .constSmallInt _ _  => True
  | .constNull _        => True
  | .rodataAddr _ _     => True
  | .pureArith _ _ _ _  => True
  | .select _ _ _ _     => True
  | .loadI64 _ base _   => s.regs base ≠ .rcPtr a ∧ s.regs base ≠ .bigIntPtr a
  | .roCall _ arg       => s.regs arg ≠ .rcPtr a ∧ s.regs arg ≠ .bigIntPtr a
  | _                   => False

/-- Single-step commutation: hoisting `rcDrop x` before an independent instruction `ins`
    preserves exact observational equivalence (`ObsEq`), and exact `StateEq` + `HeapBalance`
    whenever `ins` does not fault (even when `rc` drops from `1` to `0`!). -/
theorem rcDrop_commutes_before_indep_instr (x : VReg) (a : Addr) (ins : Instr) (s : ExecState)
    (hf : s.fault = .none)
    (hlive : LivePtrReg s .rc x a)
    (hind : indepForEarlyDrop x a s ins) :
    ObsEq (execBody [ins, .rcDrop x] s) (execBody [.rcDrop x, ins] s) := by
  obtain ⟨hnw, hkind⟩ := hind
  obtain ⟨hrx, c, hca, hrc⟩ := hlive
  simp only [ptrVal] at hrx
  have hnz : (c.rc == 0) = false := beq_false_of_ne (by omega)
  have hdrop : stepInstr (.rcDrop x) s =
      { s with heap := heapSet s.heap a (some { c with rc := c.rc - 1 }) } := by
    simp [stepInstr, hf, hrx, hca, hnz]
  simp only [execBody_cons, execBody_nil, hdrop]
  cases ins with
  | constSmallInt dst imm =>
    have hrx' : regSet s.regs dst (.smallInt imm) x = .rcPtr a := by
      have hne : x ≠ dst := by simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
      simp [regSet, hne, hrx]
    simp [stepInstr, hf, hrx', hca, hnz]
    exact obsEq_refl _
  | constNull dst =>
    have hrx' : regSet s.regs dst .nullPtr x = .rcPtr a := by
      have hne : x ≠ dst := by simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
      simp [regSet, hne, hrx]
    simp [stepInstr, hf, hrx', hca, hnz]
    exact obsEq_refl _
  | rodataAddr dst tag =>
    have hrx' : regSet s.regs dst (.immortal tag) x = .rcPtr a := by
      have hne : x ≠ dst := by simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
      simp [regSet, hne, hrx]
    simp [stepInstr, hf, hrx', hca, hnz]
    exact obsEq_refl _
  | pureArith dst r1 r2 op =>
    have hrx' : regSet s.regs dst (.smallInt (evalArith op (valAsInt (s.regs r1)) (valAsInt (s.regs r2)))) x = .rcPtr a := by
      have hne : x ≠ dst := by simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
      simp [regSet, hne, hrx]
    simp [stepInstr, hf, hrx', hca, hnz]
    exact obsEq_refl _
  | select dst cond tVal fVal =>
    have hrx' : regSet s.regs dst (if valIsTruthy (s.regs cond) then s.regs tVal else s.regs fVal) x = .rcPtr a := by
      have hne : x ≠ dst := by simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
      simp [regSet, hne, hrx]
    simp [stepInstr, hf, hrx', hca, hnz]
    exact obsEq_refl _
  | loadI64 dst base off =>
    have hne : x ≠ dst := by simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
    obtain ⟨hneRc, hneBi⟩ := hkind
    simp only [stepInstr, hf]
    cases hrb : s.regs base with
    | rcPtr p =>
      have hpa : p ≠ a := fun heq => hneRc (by rw [hrb, heq])
      simp only [heapSet_other s.heap a p _ hpa]
      cases s.heap p with
      | none => exact ⟨rfl, fun h0 => by simp at h0⟩
      | some cp =>
        by_cases hz : cp.rc == 0
        · simp only [hz, ↓reduceIte]; exact ⟨rfl, fun h0 => by simp at h0⟩
        · by_cases hoff : off < -8 <;>
            simp [hz, hoff, regSet, hne, hrx, hca, hnz] <;> exact obsEq_refl _
    | bigIntPtr p =>
      have hpa : p ≠ a := fun heq => hneBi (by rw [hrb, heq])
      simp only [heapSet_other s.heap a p _ hpa]
      cases s.heap p with
      | none => exact ⟨rfl, fun h0 => by simp at h0⟩
      | some cp =>
        by_cases hz : cp.rc == 0
        · simp only [hz, ↓reduceIte]; exact ⟨rfl, fun h0 => by simp at h0⟩
        · by_cases hoff : off < -8 <;>
            simp [hz, hoff, regSet, hne, hrx, hca, hnz] <;> exact obsEq_refl _
    | immortal _ =>
      simp [regSet, hne, hrx, hca, hnz]; exact obsEq_refl _
    | smallInt _ | nullPtr => exact ⟨rfl, fun h0 => by simp at h0⟩
  | roCall dst arg =>
    have hne : x ≠ dst := by simp only [writesReg, beq_eq_false_iff_ne] at hnw; exact hnw.symm
    obtain ⟨hneRc, hneBi⟩ := hkind
    simp only [stepInstr, hf]
    cases hra : s.regs arg with
    | rcPtr p =>
      have hpa : p ≠ a := fun heq => hneRc (by rw [hra, heq])
      simp only [heapSet_other s.heap a p _ hpa]
      cases s.heap p with
      | none => exact ⟨rfl, fun h0 => by simp at h0⟩
      | some cp =>
        by_cases hz : cp.rc == 0
        · simp only [hz, ↓reduceIte]; exact ⟨rfl, fun h0 => by simp at h0⟩
        · simp [hz, regSet, hne, hrx, hca, hnz]; exact obsEq_refl _
    | bigIntPtr p =>
      have hpa : p ≠ a := fun heq => hneBi (by rw [hra, heq])
      simp only [heapSet_other s.heap a p _ hpa]
      cases s.heap p with
      | none => exact ⟨rfl, fun h0 => by simp at h0⟩
      | some cp =>
        by_cases hz : cp.rc == 0
        · simp only [hz, ↓reduceIte]; exact ⟨rfl, fun h0 => by simp at h0⟩
        · simp [hz, regSet, hne, hrx, hca, hnz]; exact obsEq_refl _
    | smallInt _ | immortal _ | nullPtr =>
      simp [regSet, hne, hrx, hca, hnz]; exact obsEq_refl _
  | storeI64 _ _ | effectCall _ _ | rcDup _ | rcDrop _ | intDup _ | intDrop _
  | wipe _ | secretOp _ _ => exact False.elim hkind

/-- Multi-instruction earliest-drop hoisting soundness: hoisting `rcDrop x` before a
    whole sequence `mid` of `a`-independent instructions preserves `ObsEq`. -/
theorem hoist_early_drop_body_sound (x : VReg) (a : Addr) (mid : List Instr) (s : ExecState)
    (hf : s.fault = .none)
    (hlive : LivePtrReg s .rc x a)
    (hind : ∀ ins ∈ mid, ∀ s', s'.fault = .none → indepForEarlyDrop x a s' ins) :
    ObsEq (execBody (mid ++ [.rcDrop x]) s) (execBody ([.rcDrop x] ++ mid) s) := by
  induction mid generalizing s with
  | nil => exact obsEq_refl _
  | cons ins rest ih =>
    have h1 : indepForEarlyDrop x a s ins := hind ins (List.mem_cons_self ..) s hf
    have hrest : ∀ i ∈ rest, ∀ s', s'.fault = .none → indepForEarlyDrop x a s' i :=
      fun i hi => hind i (List.mem_cons_of_mem ins hi)
    have hcomm : ObsEq (execBody [ins, .rcDrop x] s) (execBody [.rcDrop x, ins] s) :=
      rcDrop_commutes_before_indep_instr x a ins s hf hlive h1
    cases hf1 : (stepInstr ins s).fault with
    | none =>
      have hlive1 : LivePtrReg (stepInstr ins s) .rc x a := by
        refine ⟨?_, ?_⟩
        · rw [stepInstr_preserves_unwritten_reg ins s x h1.1]; exact hlive.1
        · obtain ⟨_, c, hca, hrc⟩ := hlive
          obtain ⟨_, hkind⟩ := h1
          cases ins with
          | constSmallInt _ _ | constNull _ | rodataAddr _ _ | pureArith _ _ _ _ | select _ _ _ _ =>
            exact ⟨c, by simpa [stepInstr, hf] using hca, hrc⟩
          | loadI64 _ base off =>
            simp only [stepInstr, hf] at hf1 ⊢
            cases hrb : s.regs base with
            | rcPtr p | bigIntPtr p =>
              simp only [hrb] at hf1 ⊢
              cases hp : s.heap p with
              | none => simp [hp] at hf1
              | some cp =>
                simp only [hp] at hf1 ⊢
                by_cases hz : cp.rc == 0
                · simp [hz] at hf1
                · by_cases hoff : off < -8 <;> exact ⟨c, by simpa [hz, hoff] using hca, hrc⟩
            | immortal _ => exact ⟨c, hca, hrc⟩
            | smallInt _ | nullPtr => simp [hrb] at hf1
          | roCall _ arg =>
            simp only [stepInstr, hf] at hf1 ⊢
            cases hra : s.regs arg with
            | rcPtr p | bigIntPtr p =>
              simp only [hra] at hf1 ⊢
              cases hp : s.heap p with
              | none => simp [hp] at hf1
              | some cp =>
                simp only [hp] at hf1 ⊢
                by_cases hz : cp.rc == 0
                · simp [hz] at hf1
                · exact ⟨c, by simpa [hz] using hca, hrc⟩
            | smallInt _ | immortal _ | nullPtr => exact ⟨c, hca, hrc⟩
          | storeI64 _ _ | effectCall _ _ | rcDup _ | rcDrop _ | intDup _ | intDrop _
          | wipe _ | secretOp _ _ => exact False.elim hkind
      have hstep1 := ih (stepInstr ins s) hf1 hlive1 hrest
      have hstep2 := execBody_congr_obsEq rest hcomm
      have hrew1 : execBody ((ins :: rest) ++ [.rcDrop x]) s = execBody (rest ++ [.rcDrop x]) (stepInstr ins s) := by
        simp [execBody_append]
      have hrew2 : execBody ([.rcDrop x] ++ (ins :: rest)) s = execBody rest (execBody [.rcDrop x, ins] s) := by
        simp
      rw [hrew1, hrew2]
      exact obsEq_trans hstep1 (by simpa [execBody_append] using hstep2)
    | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
      have hf1ne : (stepInstr ins s).fault ≠ .none := by simp [hf1]
      have hcommFault : (stepInstr ins (stepInstr (.rcDrop x) s)).fault = (stepInstr ins s).fault := by
        have h1f := hcomm.1
        simp only [execBody_cons, execBody_nil] at h1f
        rw [stepInstr_fault_sticky (.rcDrop x) (stepInstr ins s) hf1ne] at h1f
        exact h1f.symm
      have hf2ne : (stepInstr ins (stepInstr (.rcDrop x) s)).fault ≠ .none := by
        rw [hcommFault]; exact hf1ne
      have hL := execBody_fault_sticky (rest ++ [.rcDrop x]) (stepInstr ins s) hf1ne
      have hR := execBody_fault_sticky rest (stepInstr ins (stepInstr (.rcDrop x) s)) hf2ne
      simp only [List.cons_append, List.nil_append, execBody_cons]
      rw [hL, hR]
      exact ⟨hcommFault.symm, fun h0 => by rw [hf1] at h0; cases h0⟩

/-! ============================================================================
    Part 4: Multi-Block CFG Dominated Drop-Frontier Cancellation
            (`rc_cfg_find_drop_frontier`, `rc_cfg_scan_pairs`)
    ============================================================================ -/

/-- Specification of a verified multi-block dominated, post-dominating, non-reentrant
    drop frontier in `cfg`, directly mirroring `rc_cfg_find_drop_frontier`. -/
structure DropFrontierSpec (cfg : CfgProg) where
  dk           : RcKind
  x            : VReg
  dupBlk       : BlockId
  preDup       : List Instr
  postDup      : List Instr
  dupTerm      : Term
  interior     : BlockId → Bool
  frontier     : BlockId → Bool
  preDrop      : BlockId → List Instr
  postDrop     : BlockId → List Instr
  frontierTerm : BlockId → Term
  notCryptosafe : cfg.cryptosafe = false
  dupBlk_spec :
    cfg.blocks dupBlk = some { body := preDup ++ [dupInstr dk x] ++ postDup, term := dupTerm }
  dupBlk_outside : interior dupBlk = false ∧ frontier dupBlk = false
  disjoint_region : ∀ b, ¬ (interior b = true ∧ frontier b = true)
  entry_outside : interior cfg.entry = false ∧ frontier cfg.entry = false
  frontier_spec : ∀ b, frontier b = true →
    cfg.blocks b = some { body := preDrop b ++ [dropInstr dk x] ++ postDrop b, term := frontierTerm b }
  safe_postDup : ∀ ins ∈ postDup, safeCross dk x ins = true
  safe_interior : ∀ b blk, interior b = true → cfg.blocks b = some blk →
    ∀ ins ∈ blk.body, safeCross dk x ins = true
  safe_preDrop : ∀ b, frontier b = true → ∀ ins ∈ preDrop b, safeCross dk x ins = true
  dupTerm_no_ret : ∀ v, dupTerm ≠ .ret v
  dupTerm_no_touch_x : termTouchesReg x dupTerm = false
  dupTerm_succs_in_region : ∀ nxt ∈ termSuccs dupTerm, interior nxt = true ∨ frontier nxt = true
  interior_term_no_ret : ∀ b blk, interior b = true → cfg.blocks b = some blk → ∀ v, blk.term ≠ .ret v
  interior_term_no_touch_x : ∀ b blk, interior b = true → cfg.blocks b = some blk →
    termTouchesReg x blk.term = false
  interior_succs_in_region : ∀ b blk, interior b = true → cfg.blocks b = some blk →
    ∀ nxt ∈ termSuccs blk.term, interior nxt = true ∨ frontier nxt = true
  /-- Dominance + Non-reentrancy (`clean` check): no block outside `{dupBlk} ∪ interior`
      (including frontier blocks and arbitrary outside blocks) may jump into `interior ∪ frontier`. -/
  outside_cannot_enter_region : ∀ b blk, b ≠ dupBlk → interior b = false → cfg.blocks b = some blk →
    ∀ nxt ∈ termSuccs blk.term, interior nxt = false ∧ frontier nxt = false

/-- CFG transformation deleting `dupInstr` in `dupBlk` and all frontier `dropInstr`s. -/
def cancelFrontierCfg (cfg : CfgProg) (spec : DropFrontierSpec cfg) : CfgProg :=
  { cfg with
    blocks := fun b =>
      if b == spec.dupBlk then
        some { body := spec.preDup ++ spec.postDup, term := spec.dupTerm }
      else if spec.frontier b then
        some { body := spec.preDrop b ++ spec.postDrop b, term := spec.frontierTerm b }
      else
        cfg.blocks b }

/-- Semantic liveness precondition at `dupBlk`: whenever execution reaches `dupBlk` and
    completes `preDup` without faulting, `x` holds a live pointer of kind `dk` with no cross-kind alias. -/
def DupEntryLive (cfg : CfgProg) (spec : DropFrontierSpec cfg) : Prop :=
  ∀ s, s.fault = .none → (execBody spec.preDup s).fault = .none →
    ∃ a, LivePtrReg (execBody spec.preDup s) spec.dk spec.x a ∧
         NoCrossKindAlias spec.dk a (execBody spec.preDup s)

/-- Helper: stepping a non-`ret` terminator preserves `RcBumped a k` and lands in `termSuccs`. -/
private theorem execTerm_preserves_rcBumped {dk : RcKind} {x : VReg} {a : Addr} {k : Nat}
    {t : Term} {sHi sLo : ExecState}
    (hNoRet : ∀ v, t ≠ .ret v)
    (hNoTouch : termTouchesReg x t = false)
    (h : RcBumped a k sHi sLo)
    (hreg : sHi.fault = .none → sHi.regs x = ptrVal dk a)
    (hdisj : sHi.fault = .none → NoCrossKindAlias dk a sHi) :
    (∃ f, execTerm t sHi = .fault f ∧ execTerm t sLo = .fault f) ∨
    (∃ nxt sHi' sLo',
      nxt ∈ termSuccs t ∧
      execTerm t sHi = .jump nxt sHi' ∧
      execTerm t sLo = .jump nxt sLo' ∧
      RcBumped a k sHi' sLo' ∧
      (sHi'.fault = .none → sHi'.regs x = ptrVal dk a) ∧
      (sHi'.fault = .none → NoCrossKindAlias dk a sHi')) := by
  obtain ⟨hfeq, hnf⟩ := h
  cases hf : sHi.fault with
  | none =>
    have hfLo : sLo.fault = .none := hfeq.symm.trans hf
    obtain ⟨hregs, hoth, c, hlo, hrc, hhi⟩ := hnf hf
    cases t with
    | ret v => exact False.elim (hNoRet v rfl)
    | jmp target phis =>
      right
      refine ⟨target, { sHi with regs := applyPhis sHi.regs phis sHi.regs },
              { sLo with regs := applyPhis sLo.regs phis sLo.regs },
              List.mem_cons_self .., by simp [execTerm, hf], by simp [execTerm, hfLo], ?_, ?_, ?_⟩
      · refine ⟨by rw [hf, hfLo], fun _ => ⟨applyPhis_congr sHi.regs sLo.regs sHi.regs sLo.regs phis hregs hregs,
                hoth, c, hlo, hrc, hhi⟩⟩
      · intro _
        dsimp only
        simp only [termTouchesReg] at hNoTouch
        rw [applyPhis_preserves_unwritten sHi.regs sHi.regs phis x hNoTouch]
        exact hreg hf
      · intro _
        exact applyPhis_preserves_noCrossKindAlias sHi.regs sHi.regs phis (hdisj hf) (hdisj hf)
    | brIf cond tBlk eBlk =>
      right
      simp only [execTerm, hf, hfLo, hregs cond]
      by_cases hc : valIsTruthy (sLo.regs cond) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨tBlk, sHi, sLo, List.mem_cons_self .., rfl, rfl, ⟨hfeq, hnf⟩, hreg, hdisj⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨eBlk, sHi, sLo, List.mem_cons_of_mem tBlk (List.mem_cons_self ..), rfl, rfl, ⟨hfeq, hnf⟩, hreg, hdisj⟩
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    left
    refine ⟨sHi.fault, ?_, ?_⟩
    · simp [execTerm, hf]
    · simp [execTerm, ← hfeq, hf]

/-- Two-Mode Bisimulation Theorem for Multi-Block CFG Dominated Drop-Frontier Cancellation:
    simultaneously proves Mode 0 (outside `interior ∪ frontier`, `sOrig = sOpt`) and
    Mode 1 (inside `interior ∪ frontier`, `RcBumped a 1 sOrig sOpt`) for ALL `fuel : Nat`. -/
theorem cfg_drop_frontier_simulation (cfg : CfgProg) (spec : DropFrontierSpec cfg)
    (hEntryLive : DupEntryLive cfg spec) (fuel : Nat) :
    (∀ b s, spec.interior b = false → spec.frontier b = false →
      OutcomeEq (execCfg fuel cfg b s) (execCfg fuel (cancelFrontierCfg cfg spec) b s)) ∧
    (∀ b a sOrig sOpt, (spec.interior b = true ∨ spec.frontier b = true) →
      RcBumped a 1 sOrig sOpt →
      (sOrig.fault = .none → sOrig.regs spec.x = ptrVal spec.dk a) →
      (sOrig.fault = .none → NoCrossKindAlias spec.dk a sOrig) →
      OutcomeEq (execCfg fuel cfg b sOrig) (execCfg fuel (cancelFrontierCfg cfg spec) b sOpt)) := by
  induction fuel with
  | zero =>
    constructor
    · intro b s _ _
      cases hf : s.fault <;> simp [execCfg, hf, outcomeEq_refl]
    · intro b a sOrig sOpt _ hbump _ _
      have hfeq := hbump.1
      cases hf : sOrig.fault with
      | none =>
        have hfLo : sOpt.fault = .none := hfeq.symm.trans hf
        simp [execCfg, hf, hfLo, OutcomeEq]
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        have hfLo : sOpt.fault = sOrig.fault := hfeq.symm
        simp [execCfg, hf, hfLo, OutcomeEq]
  | succ f ih =>
    obtain ⟨ihOut, ihIn⟩ := ih
    constructor
    -- ==================== MODE 0: Outside interior ∪ frontier ====================
    · intro b s hnotInt hnotFr
      cases hf : s.fault with
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        simp [execCfg, hf, OutcomeEq]
      | none =>
        by_cases hdup : b = spec.dupBlk
        · subst hdup
          have hblkOrig := spec.dupBlk_spec
          have hblkOpt : (cancelFrontierCfg cfg spec).blocks spec.dupBlk =
              some { body := spec.preDup ++ spec.postDup, term := spec.dupTerm } := by
            simp [cancelFrontierCfg]
          simp only [execCfg, hf, hblkOrig, hblkOpt, execBody_append]
          let s1 := execBody spec.preDup s
          cases hf1 : s1.fault with
          | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
            have hf1ne : s1.fault ≠ .none := by rw [hf1]; intro h0; cases h0
            have hst1 : execBody spec.postDup (execBody [dupInstr spec.dk spec.x] s1) = s1 := by
              rw [execBody_fault_sticky [dupInstr spec.dk spec.x] s1 hf1ne,
                  execBody_fault_sticky spec.postDup s1 hf1ne]
            have hst2 : execBody spec.postDup s1 = s1 := execBody_fault_sticky spec.postDup s1 hf1ne
            rw [hst1, hst2]
            simp [execTerm, hf1, OutcomeEq]
          | none =>
            obtain ⟨a, hlive1, hdisj1⟩ := hEntryLive s hf hf1
            have hb0 : RcBumped a 0 s1 s1 := rcBumped_refl_of_live hlive1.2
            have hb1 : RcBumped a 1 (stepInstr (dupInstr spec.dk spec.x) s1) s1 :=
              step_dupInstr_bumps hb0 (fun _ => hlive1.1)
            have hdisjDup : (stepInstr (dupInstr spec.dk spec.x) s1).fault = .none →
                NoCrossKindAlias spec.dk a (stepInstr (dupInstr spec.dk spec.x) s1) :=
              fun _ => step_preserves_noCrossKindAlias hdisj1
            have hb2 : RcBumped a 1
                (execBody spec.postDup (stepInstr (dupInstr spec.dk spec.x) s1))
                (execBody spec.postDup s1) :=
              execBody_safeCross_preserves_rcBumped spec.postDup spec.safe_postDup hb1 hdisjDup
            have hreg2 : (execBody spec.postDup (stepInstr (dupInstr spec.dk spec.x) s1)).fault = .none →
                (execBody spec.postDup (stepInstr (dupInstr spec.dk spec.x) s1)).regs spec.x = ptrVal spec.dk a := by
              intro _
              rw [execBody_preserves_unwritten_reg spec.postDup _ spec.x
                  (fun i hi => safeCross_not_writesReg (spec.safe_postDup i hi))]
              have hnwDup : writesReg spec.x (dupInstr spec.dk spec.x) = false := by cases spec.dk <;> rfl
              rw [stepInstr_preserves_unwritten_reg _ s1 spec.x hnwDup]
              exact hlive1.1
            have hdisj2 : (execBody spec.postDup (stepInstr (dupInstr spec.dk spec.x) s1)).fault = .none →
                NoCrossKindAlias spec.dk a (execBody spec.postDup (stepInstr (dupInstr spec.dk spec.x) s1)) :=
              fun _ => execBody_preserves_noCrossKindAlias spec.postDup (step_preserves_noCrossKindAlias hdisj1)
            have hterm := execTerm_preserves_rcBumped spec.dupTerm_no_ret spec.dupTerm_no_touch_x hb2 hreg2 hdisj2
            simp only [execBody_cons, execBody_nil]
            cases hterm with
            | inl hfault =>
              obtain ⟨flt, hflt1, hflt2⟩ := hfault
              rw [hflt1, hflt2]; rfl
            | inr hjump =>
              obtain ⟨nxt, sHi', sLo', hmem, hj1, hj2, hb', hreg', hdisj'⟩ := hjump
              rw [hj1, hj2]
              exact ihIn nxt a sHi' sLo' (spec.dupTerm_succs_in_region nxt hmem) hb' hreg' hdisj'
        · -- b ≠ dupBlk, b ∉ interior, b ∉ frontier
          have hblkEq : (cancelFrontierCfg cfg spec).blocks b = cfg.blocks b := by
            simp [cancelFrontierCfg, hdup, hnotFr]
          simp only [execCfg, hf, hblkEq]
          cases hblk : cfg.blocks b with
          | none => rfl
          | some blk =>
            simp only
            cases ht : execTerm blk.term (execBody blk.body s) with
            | finish rv sFin => exact outcomeEq_refl _
            | fault flt => rfl
            | jump nxt s2 =>
              have hmem : nxt ∈ termSuccs blk.term := by
                cases htm : blk.term with
                | ret _ =>
                  cases hfb : (execBody blk.body s).fault <;> simp [execTerm, htm, hfb] at ht
                | jmp tgt _ =>
                  cases hfb : (execBody blk.body s).fault with
                  | none =>
                    simp only [execTerm, htm, hfb, TermStep.jump.injEq] at ht
                    rw [← ht.1]; exact List.mem_cons_self ..
                  | uaf _ | invalidBlock _ | outOfFuel | typeErr => simp [execTerm, hfb] at ht
                | brIf cond tB eB =>
                  cases hfb : (execBody blk.body s).fault with
                  | none =>
                    simp only [execTerm, htm, hfb] at ht
                    by_cases hc : valIsTruthy ((execBody blk.body s).regs cond) = true
                    · simp only [hc, ↓reduceIte, TermStep.jump.injEq] at ht
                      rw [← ht.1]; exact List.mem_cons_self ..
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte, TermStep.jump.injEq] at ht
                      rw [← ht.1]; exact List.mem_cons_of_mem tB (List.mem_cons_self ..)
                  | uaf _ | invalidBlock _ | outOfFuel | typeErr => simp [execTerm, hfb] at ht
              obtain ⟨hni, hnf⟩ := spec.outside_cannot_enter_region b blk hdup hnotInt hblk nxt hmem
              exact ihOut nxt s2 hni hnf
    -- ==================== MODE 1: Inside interior ∪ frontier ====================
    · intro b a sOrig sOpt hin hbump hreg hdisj
      have hfeq := hbump.1
      cases hf : sOrig.fault with
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        have hfLo : sOpt.fault = sOrig.fault := hfeq.symm
        simp [execCfg, hf, hfLo, OutcomeEq]
      | none =>
        have hfLo : sOpt.fault = .none := hfeq.symm.trans hf
        cases hin with
        | inl hint =>
          have hneDup : b ≠ spec.dupBlk := fun heq => by
            subst heq; rw [spec.dupBlk_outside.1] at hint; cases hint
          have hnotFr : spec.frontier b = false := by
            cases hfr : spec.frontier b with
            | false => rfl
            | true => exact False.elim (spec.disjoint_region b ⟨hint, hfr⟩)
          have hblkEq : (cancelFrontierCfg cfg spec).blocks b = cfg.blocks b := by
            simp [cancelFrontierCfg, hneDup, hnotFr]
          simp only [execCfg, hf, hfLo, hblkEq]
          cases hblk : cfg.blocks b with
          | none => rfl
          | some blk =>
            simp only
            have hsafe := spec.safe_interior b blk hint hblk
            have hb2 := execBody_safeCross_preserves_rcBumped blk.body hsafe hbump hdisj
            have hreg2 : (execBody blk.body sOrig).fault = .none →
                (execBody blk.body sOrig).regs spec.x = ptrVal spec.dk a := by
              intro _
              rw [execBody_preserves_unwritten_reg blk.body sOrig spec.x
                  (fun i hi => safeCross_not_writesReg (hsafe i hi))]
              exact hreg hf
            have hdisj2 : (execBody blk.body sOrig).fault = .none →
                NoCrossKindAlias spec.dk a (execBody blk.body sOrig) :=
              fun _ => execBody_preserves_noCrossKindAlias blk.body (hdisj hf)
            have hterm := execTerm_preserves_rcBumped
              (spec.interior_term_no_ret b blk hint hblk)
              (spec.interior_term_no_touch_x b blk hint hblk)
              hb2 hreg2 hdisj2
            cases hterm with
            | inl hfault =>
              obtain ⟨flt, hflt1, hflt2⟩ := hfault
              rw [hflt1, hflt2]; rfl
            | inr hjump =>
              obtain ⟨nxt, sHi', sLo', hmem, hj1, hj2, hb', hreg', hdisj'⟩ := hjump
              rw [hj1, hj2]
              exact ihIn nxt a sHi' sLo' (spec.interior_succs_in_region b blk hint hblk nxt hmem) hb' hreg' hdisj'
        | inr hfr =>
          have hneDup : b ≠ spec.dupBlk := fun heq => by
            subst heq; rw [spec.dupBlk_outside.2] at hfr; cases hfr
          have hnotInt : spec.interior b = false := by
            cases hint : spec.interior b with
            | false => rfl
            | true => exact False.elim (spec.disjoint_region b ⟨hint, hfr⟩)
          have hblkOrig := spec.frontier_spec b hfr
          have hblkOpt : (cancelFrontierCfg cfg spec).blocks b =
              some { body := spec.preDrop b ++ spec.postDrop b, term := spec.frontierTerm b } := by
            simp [cancelFrontierCfg, hneDup, hfr]
          simp only [execCfg, hf, hfLo, hblkOrig, hblkOpt, execBody_append]
          have hsafePre := spec.safe_preDrop b hfr
          have hbPre := execBody_safeCross_preserves_rcBumped (spec.preDrop b) hsafePre hbump hdisj
          have hregPre : (execBody (spec.preDrop b) sOrig).fault = .none →
              (execBody (spec.preDrop b) sOrig).regs spec.x = ptrVal spec.dk a := by
            intro _
            rw [execBody_preserves_unwritten_reg (spec.preDrop b) sOrig spec.x
                (fun i hi => safeCross_not_writesReg (hsafePre i hi))]
            exact hreg hf
          have hbAfterDrop : RcBumped a 0
              (stepInstr (dropInstr spec.dk spec.x) (execBody (spec.preDrop b) sOrig))
              (execBody (spec.preDrop b) sOpt) :=
            step_dropInstr_unbumps hbPre hregPre
          have hobsAfterDrop : ObsEq
              (execBody [dropInstr spec.dk spec.x] (execBody (spec.preDrop b) sOrig))
              (execBody (spec.preDrop b) sOpt) :=
            rcBumped_zero_obsEq hbAfterDrop
          have hobsEnd : ObsEq
              (execBody (spec.postDrop b) (execBody [dropInstr spec.dk spec.x] (execBody (spec.preDrop b) sOrig)))
              (execBody (spec.postDrop b) (execBody (spec.preDrop b) sOpt)) :=
            execBody_congr_obsEq (spec.postDrop b) hobsAfterDrop
          generalize hsEndOrig : execBody (spec.postDrop b) (execBody [dropInstr spec.dk spec.x] (execBody (spec.preDrop b) sOrig)) = sEndOrig at hobsEnd ⊢
          generalize hsEndOpt  : execBody (spec.postDrop b) (execBody (spec.preDrop b) sOpt) = sEndOpt at hobsEnd ⊢
          cases hfEnd : sEndOrig.fault with
          | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
            have hfEndOpt : sEndOpt.fault = sEndOrig.fault := hobsEnd.1.symm
            rw [hfEnd] at hfEndOpt
            simp [execTerm, hfEnd, hfEndOpt, OutcomeEq]
          | none =>
            have heqEnd : sEndOrig = sEndOpt := stateEq_to_eq (hobsEnd.2 hfEnd)
            rw [heqEnd]
            cases ht : execTerm (spec.frontierTerm b) sEndOpt with
            | finish rv sFin => exact outcomeEq_refl _
            | fault flt => rfl
            | jump nxt s2 =>
              have hmem : nxt ∈ termSuccs (spec.frontierTerm b) := by
                have hfEndOpt : sEndOpt.fault = .none := heqEnd ▸ hfEnd
                cases htm : spec.frontierTerm b with
                | ret _ => simp [execTerm, htm, hfEndOpt] at ht
                | jmp tgt _ =>
                  simp only [execTerm, htm, hfEndOpt, TermStep.jump.injEq] at ht
                  rw [← ht.1]; exact List.mem_cons_self ..
                | brIf cond tB eB =>
                  simp only [execTerm, htm, hfEndOpt] at ht
                  by_cases hc : valIsTruthy (sEndOpt.regs cond) = true
                  · simp only [hc, ↓reduceIte, TermStep.jump.injEq] at ht
                    rw [← ht.1]; exact List.mem_cons_self ..
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte, TermStep.jump.injEq] at ht
                    rw [← ht.1]; exact List.mem_cons_of_mem tB (List.mem_cons_self ..)
              obtain ⟨hni, hnf⟩ := spec.outside_cannot_enter_region b _ hneDup hnotInt hblkOrig nxt hmem
              exact ihOut nxt s2 hni hnf

/-- Master Theorem for Multi-Block CFG Dominated Drop-Frontier Cancellation:
    For ANY fuel `fuel` and ANY initial state `s0`, cancelling a verified drop frontier
    produces the EXACT same CFG outcome (identical return value, identical final heap /
    reference-count balance, zero leaks, and zero premature frees on ALL CFG paths). -/
theorem cfg_drop_frontier_cancel_sound (cfg : CfgProg) (spec : DropFrontierSpec cfg)
    (hEntryLive : DupEntryLive cfg spec) (fuel : Nat) (s0 : ExecState) :
    OutcomeEq (execCfg fuel cfg cfg.entry s0)
              (execCfg fuel (cancelFrontierCfg cfg spec) cfg.entry s0) :=
  (cfg_drop_frontier_simulation cfg spec hEntryLive fuel).1
    cfg.entry s0 spec.entry_outside.1 spec.entry_outside.2

/-- Exact RC-balance, zero-leaks, and zero-premature-frees corollary at CFG function return. -/
theorem cfg_drop_frontier_cancel_rc_balance (cfg : CfgProg) (spec : DropFrontierSpec cfg)
    (hEntryLive : DupEntryLive cfg spec) (fuel : Nat) (s0 : ExecState)
    (rv : Val) (sFinOrig : ExecState)
    (hret : execCfg fuel cfg cfg.entry s0 = .returned rv sFinOrig) :
    ∃ sFinOpt,
      execCfg fuel (cancelFrontierCfg cfg spec) cfg.entry s0 = .returned rv sFinOpt ∧
      HeapBalance sFinOrig sFinOpt ∧
      ZeroLeaks sFinOrig sFinOpt ∧
      ZeroPrematureFrees sFinOrig sFinOpt := by
  have heq := cfg_drop_frontier_cancel_sound cfg spec hEntryLive fuel s0
  rw [hret] at heq
  cases hopt : execCfg fuel (cancelFrontierCfg cfg spec) cfg.entry s0 with
  | trapped _ => rw [hopt] at heq; exact False.elim heq
  | returned rvOpt sFinOpt =>
    rw [hopt] at heq
    obtain ⟨hrv, hst⟩ := heq
    subst hrv
    have hb := stateEq_implies_heapBalance hst
    exact ⟨sFinOpt, rfl, hb, heapBalance_implies_zeroLeaks hb, heapBalance_implies_zeroPrematureFrees hb⟩


/-! ============================================================================
    Part 5: CFG Loop-Invariant `dup`/`drop` Hoisting (`rc_hoist_one_loop_pair`)
    ============================================================================ -/

/-- Specification of a natural loop with a single dedicated exit (`loop_single_exit`),
    a loop-invariant pointer `x`, and a matched in-loop `dup`/`drop` pair satisfying
    `loop_hoist_safe` and path-pairing (`ad(exitBlk) = 0 ∧ ad(dupBlk) = 0 ∧ ap(dropBlk) = 0`).
    Supports both same-block (`dupBlk = dropBlk`) and cross-block (`dupBlk ≠ dropBlk`) pairs. -/
structure LoopHoistSpec (cfg : CfgProg) where
  dk            : RcKind
  x             : VReg
  preheader     : BlockId
  header        : BlockId
  exitBlk       : BlockId
  inLoop        : BlockId → Bool
  preheaderBody : List Instr
  preheaderPhis : List (VReg × VReg)
  exitBody      : List Instr
  exitTerm      : Term
  /-- Same-block pair when `dupBlk = dropBlk`: `body = p1 ++ [dup] ++ p2 ++ [drop] ++ p3`.
      Cross-block pair when `dupBlk ≠ dropBlk`: `dupBlk` has `p1 ++ [dup] ++ p2`,
      `dropBlk` has `dPre ++ [drop] ++ dPost`, and `inDupZone` marks blocks strictly between them. -/
  dupBlk        : BlockId
  dropBlk       : BlockId
  inDupZone     : BlockId → Bool
  dupPre        : List Instr
  dupMid        : List Instr
  dupPost       : List Instr
  dupTerm       : Term
  dropPre       : List Instr
  dropPost      : List Instr
  dropTerm      : Term
  notCryptosafe : cfg.cryptosafe = false
  entry_outside : inLoop cfg.entry = false ∧ cfg.entry ≠ exitBlk
  preheader_outside : inLoop preheader = false ∧ preheader ≠ exitBlk
  exit_outside : inLoop exitBlk = false
  header_in_loop : inLoop header = true ∧ inDupZone header = false ∧ (dupBlk ≠ dropBlk → header ≠ dropBlk)
  dup_in_loop : inLoop dupBlk = true ∧ inDupZone dupBlk = false
  drop_in_loop : inLoop dropBlk = true ∧ inDupZone dropBlk = false
  zone_in_loop : ∀ b, inDupZone b = true → inLoop b = true
  preheader_spec :
    cfg.blocks preheader = some { body := preheaderBody, term := .jmp header preheaderPhis }
  preheader_term_no_touch : termTouchesReg x (.jmp header preheaderPhis) = false
  exit_spec :
    cfg.blocks exitBlk = some { body := exitBody, term := exitTerm }
  dupBlk_same_spec : dupBlk = dropBlk →
    cfg.blocks dupBlk = some { body := dupPre ++ [dupInstr dk x] ++ dupMid ++ [dropInstr dk x] ++ dupPost, term := dupTerm }
  dupBlk_diff_spec : dupBlk ≠ dropBlk →
    cfg.blocks dupBlk = some { body := dupPre ++ [dupInstr dk x] ++ dupPost, term := dupTerm } ∧
    cfg.blocks dropBlk = some { body := dropPre ++ [dropInstr dk x] ++ dropPost, term := dropTerm }
  /-- Every instruction inside the loop (other than the hoisted `dup` and `drop`) is `safeCross`. -/
  safe_dupPre : ∀ ins ∈ dupPre, safeCross dk x ins = true
  safe_dupMid : ∀ ins ∈ dupMid, safeCross dk x ins = true
  safe_dupPost : ∀ ins ∈ dupPost, safeCross dk x ins = true
  safe_dropPre : ∀ ins ∈ dropPre, safeCross dk x ins = true
  safe_dropPost : ∀ ins ∈ dropPost, safeCross dk x ins = true
  safe_other_loop : ∀ b blk, inLoop b = true → b ≠ dupBlk → b ≠ dropBlk →
    cfg.blocks b = some blk → ∀ ins ∈ blk.body, safeCross dk x ins = true
  /-- No `ret` and no phi-touching of `x` anywhere inside the loop. -/
  loop_no_ret : ∀ b blk, inLoop b = true → cfg.blocks b = some blk → ∀ v, blk.term ≠ .ret v
  loop_no_touch_x : ∀ b blk, inLoop b = true → cfg.blocks b = some blk → termTouchesReg x blk.term = false
  /-- Single entry (`preheader → header`) and dedicated single exit (`inLoop → exitBlk`). -/
  outside_no_enter_loop_or_exit : ∀ b blk, inLoop b = false → b ≠ preheader → cfg.blocks b = some blk →
    ∀ nxt ∈ termSuccs blk.term, inLoop nxt = false ∧ nxt ≠ exitBlk
  /-- Every edge leaving `inLoop` goes strictly to `exitBlk`. -/
  loop_exit_only_exitBlk : ∀ b blk, inLoop b = true → cfg.blocks b = some blk →
    ∀ nxt ∈ termSuccs blk.term, inLoop nxt = true ∨ nxt = exitBlk
  /-- Intra-loop pairing (`ad(exitBlk) = 0 ∧ ad(dupBlk) = 0 ∧ ap(dropBlk) = 0`):
      - Outside `inDupZone` (not `dupBlk` when `dupBlk ≠ dropBlk`): cannot enter `inDupZone` or `dropBlk`
      - From `dupBlk` (when `dupBlk ≠ dropBlk`): every successor enters `inDupZone` or `dropBlk`
      - Inside `inDupZone`: every successor stays in `inDupZone` or reaches `dropBlk` (never `exitBlk` or `dupBlk`!) -/
  nonZone_stays_nonZone : ∀ b blk, inLoop b = true → inDupZone b = false →
    (dupBlk ≠ dropBlk → b ≠ dupBlk) → cfg.blocks b = some blk →
    ∀ nxt ∈ termSuccs blk.term,
      nxt = exitBlk ∨ (inLoop nxt = true ∧ inDupZone nxt = false ∧ (dupBlk ≠ dropBlk → nxt ≠ dropBlk))
  dupDiff_enters_zone : dupBlk ≠ dropBlk →
    ∀ nxt ∈ termSuccs dupTerm, inLoop nxt = true ∧ (inDupZone nxt = true ∨ nxt = dropBlk)
  zone_stays_in_zone : dupBlk ≠ dropBlk → ∀ b blk, inDupZone b = true → cfg.blocks b = some blk →
    ∀ nxt ∈ termSuccs blk.term, inLoop nxt = true ∧ (inDupZone nxt = true ∨ nxt = dropBlk)

/-- CFG transformation hoisting the loop-invariant `dup`/`drop` pair out of the loop
    into `preheader` (before its terminator) and `exitBlk` (at block start). -/
def hoistLoopCfg (cfg : CfgProg) (lspec : LoopHoistSpec cfg) : CfgProg :=
  { cfg with
    blocks := fun b =>
      if b == lspec.preheader then
        some { body := lspec.preheaderBody ++ [dupInstr lspec.dk lspec.x],
               term := .jmp lspec.header lspec.preheaderPhis }
      else if b == lspec.exitBlk then
        some { body := [dropInstr lspec.dk lspec.x] ++ lspec.exitBody,
               term := lspec.exitTerm }
      else if b == lspec.dupBlk then
        if lspec.dupBlk == lspec.dropBlk then
          some { body := lspec.dupPre ++ lspec.dupMid ++ lspec.dupPost, term := lspec.dupTerm }
        else
          some { body := lspec.dupPre ++ lspec.dupPost, term := lspec.dupTerm }
      else if b == lspec.dropBlk then
        some { body := lspec.dropPre ++ lspec.dropPost, term := lspec.dropTerm }
      else
        cfg.blocks b }

/-- Semantic liveness precondition at `preheader`: whenever execution completes
    `preheaderBody` without faulting, `x` holds a live pointer of kind `dk` with no cross-kind alias. -/
def PreheaderEntryLive (cfg : CfgProg) (lspec : LoopHoistSpec cfg) : Prop :=
  ∀ s, s.fault = .none → (execBody lspec.preheaderBody s).fault = .none →
    ∃ a, LivePtrReg (execBody lspec.preheaderBody s) lspec.dk lspec.x a ∧
         NoCrossKindAlias lspec.dk a (execBody lspec.preheaderBody s)

/-- Helper: stepping a non-`ret` terminator preserves `ObsEq`, `regs x`, `NoCrossKindAlias`, and `rc ≥ 2`. -/
private theorem execTerm_preserves_obsEq_rc2 {dk : RcKind} {x : VReg} {a : Addr}
    {t : Term} {sOpt sOrig : ExecState}
    (hNoRet : ∀ v, t ≠ .ret v)
    (hNoTouch : termTouchesReg x t = false)
    (hobs : ObsEq sOpt sOrig)
    (hreg : sOpt.fault = .none → sOpt.regs x = ptrVal dk a)
    (hdisj : sOpt.fault = .none → NoCrossKindAlias dk a sOpt)
    (hrc2 : sOpt.fault = .none → ∃ c, sOrig.heap a = some c ∧ c.rc ≥ 2) :
    (∃ f, execTerm t sOrig = .fault f ∧ execTerm t sOpt = .fault f) ∨
    (∃ nxt sOpt' sOrig',
      nxt ∈ termSuccs t ∧
      execTerm t sOrig = .jump nxt sOrig' ∧
      execTerm t sOpt = .jump nxt sOpt' ∧
      ObsEq sOpt' sOrig' ∧
      (sOpt'.fault = .none → sOpt'.regs x = ptrVal dk a) ∧
      (sOpt'.fault = .none → NoCrossKindAlias dk a sOpt') ∧
      (sOpt'.fault = .none → ∃ c, sOrig'.heap a = some c ∧ c.rc ≥ 2)) := by
  cases hf : sOpt.fault with
  | none =>
    have heq : sOpt = sOrig := stateEq_to_eq (hobs.2 hf)
    subst heq
    cases t with
    | ret v => exact False.elim (hNoRet v rfl)
    | jmp target phis =>
      right
      refine ⟨target, { sOpt with regs := applyPhis sOpt.regs phis sOpt.regs },
              { sOpt with regs := applyPhis sOpt.regs phis sOpt.regs },
              List.mem_cons_self .., by simp [execTerm, hf], by simp [execTerm, hf],
              obsEq_refl _, ?_, ?_, fun _ => hrc2 hf⟩
      · intro _
        dsimp only
        simp only [termTouchesReg] at hNoTouch
        rw [applyPhis_preserves_unwritten sOpt.regs sOpt.regs phis x hNoTouch]
        exact hreg hf
      · intro _
        exact applyPhis_preserves_noCrossKindAlias sOpt.regs sOpt.regs phis (hdisj hf) (hdisj hf)
    | brIf cond tBlk eBlk =>
      right
      simp only [execTerm, hf]
      by_cases hc : valIsTruthy (sOpt.regs cond) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨tBlk, sOpt, sOpt, List.mem_cons_self .., rfl, rfl, obsEq_refl _, hreg, hdisj, hrc2⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨eBlk, sOpt, sOpt, List.mem_cons_of_mem tBlk (List.mem_cons_self ..), rfl, rfl, obsEq_refl _, hreg, hdisj, hrc2⟩
  | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
    left
    refine ⟨sOpt.fault, ?_, ?_⟩
    · simp [execTerm, ← hobs.1, hf]
    · simp [execTerm, hf]

/-- 4-Mode Bisimulation Theorem for CFG Loop-Invariant `dup`/`drop` Hoisting:
    Simultaneously proves for ALL `fuel : Nat` (and hence arbitrary loop trip counts
    `0, 1, 2, ..., N`):
      1. Mode Out (`inLoop b = false ∧ b ≠ exitBlk`): `sOrig = sOpt`
      2. Mode Exit (`b = exitBlk`): `RcBumped a 1 sOpt sOrig` (unbumped by hoisted `drop`)
      3. Mode LoopNoDup (`inLoop b = true ∧ inDupZone b = false ∧ (dup≠drop → b≠drop)`):
         `RcBumped a 1 sOpt sOrig`
      4. Mode LoopInDup (`dup ≠ drop ∧ (inDupZone b = true ∨ b = drop)`):
         `ObsEq sOpt sOrig` with `rc ≥ 2`. -/
theorem cfg_loop_hoist_simulation (cfg : CfgProg) (lspec : LoopHoistSpec cfg)
    (hPreLive : PreheaderEntryLive cfg lspec) (fuel : Nat) :
    (∀ b s, lspec.inLoop b = false → b ≠ lspec.exitBlk →
      OutcomeEq (execCfg fuel cfg b s) (execCfg fuel (hoistLoopCfg cfg lspec) b s)) ∧
    (∀ a sOpt sOrig,
      RcBumped a 1 sOpt sOrig →
      (sOpt.fault = .none → sOpt.regs lspec.x = ptrVal lspec.dk a) →
      (sOpt.fault = .none → NoCrossKindAlias lspec.dk a sOpt) →
      OutcomeEq (execCfg fuel cfg lspec.exitBlk sOrig) (execCfg fuel (hoistLoopCfg cfg lspec) lspec.exitBlk sOpt)) ∧
    (∀ b a sOpt sOrig,
      lspec.inLoop b = true → lspec.inDupZone b = false → (lspec.dupBlk ≠ lspec.dropBlk → b ≠ lspec.dropBlk) →
      RcBumped a 1 sOpt sOrig →
      (sOpt.fault = .none → sOpt.regs lspec.x = ptrVal lspec.dk a) →
      (sOpt.fault = .none → NoCrossKindAlias lspec.dk a sOpt) →
      OutcomeEq (execCfg fuel cfg b sOrig) (execCfg fuel (hoistLoopCfg cfg lspec) b sOpt)) ∧
    (∀ b a sOpt sOrig,
      lspec.dupBlk ≠ lspec.dropBlk → (lspec.inDupZone b = true ∨ b = lspec.dropBlk) →
      ObsEq sOpt sOrig →
      (sOpt.fault = .none → sOpt.regs lspec.x = ptrVal lspec.dk a) →
      (sOpt.fault = .none → NoCrossKindAlias lspec.dk a sOpt) →
      (sOpt.fault = .none → ∃ c, sOrig.heap a = some c ∧ c.rc ≥ 2) →
      OutcomeEq (execCfg fuel cfg b sOrig) (execCfg fuel (hoistLoopCfg cfg lspec) b sOpt)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b s _ _; cases hf : s.fault <;> simp [execCfg, hf, outcomeEq_refl]
    · intro a sOpt sOrig hb _ _
      cases hf : sOpt.fault with
      | none =>
        have hfLo : sOrig.fault = .none := hb.1.symm.trans hf
        simp [execCfg, hf, hfLo, OutcomeEq]
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        have hfLo : sOrig.fault = sOpt.fault := hb.1.symm
        simp [execCfg, hf, hfLo, OutcomeEq]
    · intro b a sOpt sOrig _ _ _ hb _ _
      cases hf : sOpt.fault with
      | none =>
        have hfLo : sOrig.fault = .none := hb.1.symm.trans hf
        simp [execCfg, hf, hfLo, OutcomeEq]
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        have hfLo : sOrig.fault = sOpt.fault := hb.1.symm
        simp [execCfg, hf, hfLo, OutcomeEq]
    · intro b a sOpt sOrig _ _ hobs _ _ _
      cases hf : sOpt.fault with
      | none =>
        have hfLo : sOrig.fault = .none := hobs.1.symm.trans hf
        simp [execCfg, hf, hfLo, OutcomeEq]
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        have hfLo : sOrig.fault = sOpt.fault := hobs.1.symm
        simp [execCfg, hf, hfLo, OutcomeEq]
  | succ f ih =>
    obtain ⟨ihOut, ihExit, ihNoDup, ihInDup⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    -- ==================== MODE 1: Outside loop & not exitBlk ====================
    · intro b s hnotLoop hneExit
      cases hf : s.fault with
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        simp [execCfg, hf, OutcomeEq]
      | none =>
        by_cases hpre : b = lspec.preheader
        · subst hpre
          have hblkOrig := lspec.preheader_spec
          have hblkOpt : (hoistLoopCfg cfg lspec).blocks lspec.preheader =
              some { body := lspec.preheaderBody ++ [dupInstr lspec.dk lspec.x],
                     term := .jmp lspec.header lspec.preheaderPhis } := by
            simp [hoistLoopCfg]
          simp only [execCfg, hf, hblkOrig, hblkOpt, execBody_append, execBody_cons, execBody_nil]
          generalize hs1 : execBody lspec.preheaderBody s = s1
          cases hf1 : s1.fault with
          | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
            have hf1ne : s1.fault ≠ .none := by rw [hf1]; intro h0; cases h0
            rw [stepInstr_fault_sticky _ s1 hf1ne]
            simp [execTerm, hf1, OutcomeEq]
          | none =>
            have hf1' : (execBody lspec.preheaderBody s).fault = .none := by rw [hs1, hf1]
            obtain ⟨a, hlive1, hdisj1⟩ := hPreLive s hf hf1'
            rw [hs1] at hlive1 hdisj1
            have hb0 : RcBumped a 0 s1 s1 := rcBumped_refl_of_live hlive1.2
            have hb1 : RcBumped a 1 (stepInstr (dupInstr lspec.dk lspec.x) s1) s1 :=
              step_dupInstr_bumps hb0 (fun _ => hlive1.1)
            have hreg1 : (stepInstr (dupInstr lspec.dk lspec.x) s1).fault = .none →
                (stepInstr (dupInstr lspec.dk lspec.x) s1).regs lspec.x = ptrVal lspec.dk a := by
              intro _
              have hnw : writesReg lspec.x (dupInstr lspec.dk lspec.x) = false := by cases lspec.dk <;> rfl
              rw [stepInstr_preserves_unwritten_reg _ s1 lspec.x hnw]; exact hlive1.1
            have hdisj1' : (stepInstr (dupInstr lspec.dk lspec.x) s1).fault = .none →
                NoCrossKindAlias lspec.dk a (stepInstr (dupInstr lspec.dk lspec.x) s1) :=
              fun _ => step_preserves_noCrossKindAlias hdisj1
            have hterm := execTerm_preserves_rcBumped
              (fun v h0 => by cases h0) lspec.preheader_term_no_touch hb1 hreg1 hdisj1'
            cases hterm with
            | inl hflt =>
              obtain ⟨flt, hflt1, hflt2⟩ := hflt
              rw [hflt1, hflt2]; rfl
            | inr hj =>
              obtain ⟨nxt, sOpt', sOrig', hmem, hjOpt, hjOrig, hb', hreg', hdisj'⟩ := hj
              have hnxt : nxt = lspec.header := by simpa [termSuccs] using hmem
              subst hnxt
              rw [hjOpt, hjOrig]
              exact ihNoDup lspec.header a sOpt' sOrig'
                lspec.header_in_loop.1 lspec.header_in_loop.2.1 lspec.header_in_loop.2.2
                hb' hreg' hdisj'
        · -- b ≠ preheader, b ≠ exitBlk, inLoop b = false
          have hneDup : b ≠ lspec.dupBlk := fun h => by subst h; rw [lspec.dup_in_loop.1] at hnotLoop; cases hnotLoop
          have hneDrop : b ≠ lspec.dropBlk := fun h => by subst h; rw [lspec.drop_in_loop.1] at hnotLoop; cases hnotLoop
          have hblkEq : (hoistLoopCfg cfg lspec).blocks b = cfg.blocks b := by
            simp [hoistLoopCfg, hpre, hneExit, hneDup, hneDrop]
          simp only [execCfg, hf, hblkEq]
          cases hblk : cfg.blocks b with
          | none => rfl
          | some blk =>
            simp only
            cases ht : execTerm blk.term (execBody blk.body s) with
            | finish rv sFin => exact outcomeEq_refl _
            | fault flt => rfl
            | jump nxt s2 =>
              have hmem : nxt ∈ termSuccs blk.term := by
                cases htm : blk.term with
                | ret _ => cases hfb : (execBody blk.body s).fault <;> simp [execTerm, htm, hfb] at ht
                | jmp tgt _ =>
                  cases hfb : (execBody blk.body s).fault with
                  | none => simp only [execTerm, htm, hfb, TermStep.jump.injEq] at ht; rw [← ht.1]; exact List.mem_cons_self ..
                  | uaf _ | invalidBlock _ | outOfFuel | typeErr => simp [execTerm, hfb] at ht
                | brIf cond tB eB =>
                  cases hfb : (execBody blk.body s).fault with
                  | none =>
                    simp only [execTerm, htm, hfb] at ht
                    by_cases hc : valIsTruthy ((execBody blk.body s).regs cond) = true
                    · simp only [hc, ↓reduceIte, TermStep.jump.injEq] at ht; rw [← ht.1]; exact List.mem_cons_self ..
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte, TermStep.jump.injEq] at ht
                      rw [← ht.1]; exact List.mem_cons_of_mem tB (List.mem_cons_self ..)
                  | uaf _ | invalidBlock _ | outOfFuel | typeErr => simp [execTerm, hfb] at ht
              obtain ⟨hnl, hne⟩ := lspec.outside_no_enter_loop_or_exit b blk hnotLoop hpre hblk nxt hmem
              exact ihOut nxt s2 hnl hne
    -- ==================== MODE 2: Dedicated exitBlk ====================
    · intro a sOpt sOrig hb hreg _
      cases hf : sOpt.fault with
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        have hfLo : sOrig.fault = sOpt.fault := hb.1.symm
        simp [execCfg, hf, hfLo, OutcomeEq]
      | none =>
        have hfLo : sOrig.fault = .none := hb.1.symm.trans hf
        have hnePre : lspec.exitBlk ≠ lspec.preheader := lspec.preheader_outside.2.symm
        have hblkOrig := lspec.exit_spec
        have hblkOpt : (hoistLoopCfg cfg lspec).blocks lspec.exitBlk =
            some { body := [dropInstr lspec.dk lspec.x] ++ lspec.exitBody, term := lspec.exitTerm } := by
          simp [hoistLoopCfg, hnePre]
        simp only [execCfg, hf, hfLo, hblkOrig, hblkOpt, execBody_append, execBody_cons, execBody_nil]
        have hb0 : RcBumped a 0 (stepInstr (dropInstr lspec.dk lspec.x) sOpt) sOrig :=
          step_dropInstr_unbumps hb hreg
        have hobs0 : ObsEq (stepInstr (dropInstr lspec.dk lspec.x) sOpt) sOrig :=
          rcBumped_zero_obsEq hb0
        have hobsEnd : ObsEq (execBody lspec.exitBody (stepInstr (dropInstr lspec.dk lspec.x) sOpt))
                             (execBody lspec.exitBody sOrig) :=
          execBody_congr_obsEq lspec.exitBody hobs0
        generalize hsEndOpt  : execBody lspec.exitBody (stepInstr (dropInstr lspec.dk lspec.x) sOpt) = sEndOpt at hobsEnd ⊢
        generalize hsEndOrig : execBody lspec.exitBody sOrig = sEndOrig at hobsEnd ⊢
        cases hfEnd : sEndOpt.fault with
        | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
          have hfEndOrig : sEndOrig.fault = sEndOpt.fault := hobsEnd.1.symm
          rw [hfEnd] at hfEndOrig
          simp [execTerm, hfEnd, hfEndOrig, OutcomeEq]
        | none =>
          have heqEnd : sEndOpt = sEndOrig := stateEq_to_eq (hobsEnd.2 hfEnd)
          rw [heqEnd]
          cases ht : execTerm lspec.exitTerm sEndOrig with
          | finish rv sFin => exact outcomeEq_refl _
          | fault flt => rfl
          | jump nxt s2 =>
            have hmem : nxt ∈ termSuccs lspec.exitTerm := by
              have hfEndOrig : sEndOrig.fault = .none := heqEnd ▸ hfEnd
              cases htm : lspec.exitTerm with
              | ret _ => simp [execTerm, htm, hfEndOrig] at ht
              | jmp tgt _ => simp only [execTerm, htm, hfEndOrig, TermStep.jump.injEq] at ht; rw [← ht.1]; exact List.mem_cons_self ..
              | brIf cond tB eB =>
                simp only [execTerm, htm, hfEndOrig] at ht
                by_cases hc : valIsTruthy (sEndOrig.regs cond) = true
                · simp only [hc, ↓reduceIte, TermStep.jump.injEq] at ht; rw [← ht.1]; exact List.mem_cons_self ..
                · simp only [hc, Bool.false_eq_true, ↓reduceIte, TermStep.jump.injEq] at ht
                  rw [← ht.1]; exact List.mem_cons_of_mem tB (List.mem_cons_self ..)
            obtain ⟨hnl, hne⟩ := lspec.outside_no_enter_loop_or_exit lspec.exitBlk _ lspec.exit_outside hnePre hblkOrig nxt hmem
            exact ihOut nxt s2 hnl hne
    -- ==================== MODE 3: Inside loop, outside dup-zone ====================
    · intro b a sOpt sOrig hin hnotZone hneDropIfDiff hb hreg hdisj
      cases hf : sOpt.fault with
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        have hfLo : sOrig.fault = sOpt.fault := hb.1.symm
        simp [execCfg, hf, hfLo, OutcomeEq]
      | none =>
        have hfLo : sOrig.fault = .none := hb.1.symm.trans hf
        have hnePre : b ≠ lspec.preheader := fun h => by subst h; rw [lspec.preheader_outside.1] at hin; cases hin
        have hneExit : b ≠ lspec.exitBlk := fun h => by subst h; rw [lspec.exit_outside] at hin; cases hin
        by_cases hdup : b = lspec.dupBlk
        · subst hdup
          by_cases hsame : lspec.dupBlk = lspec.dropBlk
          · -- Same-block pair: `dupPre ++ [dup] ++ dupMid ++ [drop] ++ dupPost`
            have hblkOrig := lspec.dupBlk_same_spec hsame
            have hblkOpt : (hoistLoopCfg cfg lspec).blocks lspec.dupBlk =
                some { body := lspec.dupPre ++ lspec.dupMid ++ lspec.dupPost, term := lspec.dupTerm } := by
              have hbeq : (lspec.dupBlk == lspec.dropBlk) = true := beq_iff_eq.mpr hsame
              simp [hoistLoopCfg, hnePre, hneExit, hbeq]
            simp only [execCfg, hf, hfLo, hblkOrig, hblkOpt, execBody_append, execBody_cons, execBody_nil]
            have hbPre := execBody_safeCross_preserves_rcBumped lspec.dupPre lspec.safe_dupPre hb hdisj
            have hregPre : (execBody lspec.dupPre sOpt).fault = .none →
                (execBody lspec.dupPre sOpt).regs lspec.x = ptrVal lspec.dk a := by
              intro _
              rw [execBody_preserves_unwritten_reg lspec.dupPre sOpt lspec.x
                  (fun i hi => safeCross_not_writesReg (lspec.safe_dupPre i hi))]
              exact hreg hf
            have hdisjPre : (execBody lspec.dupPre sOpt).fault = .none →
                NoCrossKindAlias lspec.dk a (execBody lspec.dupPre sOpt) :=
              fun _ => execBody_preserves_noCrossKindAlias lspec.dupPre (hdisj hf)
            obtain ⟨hobsMid0, hrc2Mid0⟩ := step_dupInstr_lo_catches_up hbPre hregPre
            have hobsMid := execBody_congr_obsEq lspec.dupMid hobsMid0
            have hregMid : (execBody lspec.dupMid (execBody lspec.dupPre sOpt)).fault = .none →
                (execBody lspec.dupMid (execBody lspec.dupPre sOpt)).regs lspec.x = ptrVal lspec.dk a := by
              intro hfMid
              rw [execBody_preserves_unwritten_reg lspec.dupMid _ lspec.x
                  (fun i hi => safeCross_not_writesReg (lspec.safe_dupMid i hi))]
              have hfPre : (execBody lspec.dupPre sOpt).fault = .none := by
                cases h0 : (execBody lspec.dupPre sOpt).fault with
                | none => rfl
                | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
                  rw [execBody_fault_sticky lspec.dupMid _ (by rw [h0]; intro h; cases h)] at hfMid
                  rw [h0] at hfMid; cases hfMid
              exact hregPre hfPre
            have hrc2Mid : (execBody lspec.dupMid (execBody lspec.dupPre sOpt)).fault = .none →
                ∃ c, (execBody lspec.dupMid (stepInstr (dupInstr lspec.dk lspec.x) (execBody lspec.dupPre sOrig))).heap a = some c ∧ c.rc ≥ 2 := by
              intro hfMid
              have hfPre : (execBody lspec.dupPre sOpt).fault = .none := by
                cases h0 : (execBody lspec.dupPre sOpt).fault with
                | none => rfl
                | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
                  rw [execBody_fault_sticky lspec.dupMid _ (by rw [h0]; intro h; cases h)] at hfMid
                  rw [h0] at hfMid; cases hfMid
              have hdisjMid0 : NoCrossKindAlias lspec.dk a (stepInstr (dupInstr lspec.dk lspec.x) (execBody lspec.dupPre sOrig)) := by
                have heq0 := stateEq_to_eq (hobsMid0.2 hfPre)
                rw [← heq0]; exact hdisjPre hfPre
              have hfMidLo : (execBody lspec.dupMid (stepInstr (dupInstr lspec.dk lspec.x) (execBody lspec.dupPre sOrig))).fault = .none :=
                hobsMid.1.symm.trans hfMid
              exact execBody_safeCross_preserves_rc_ge_two lspec.dupMid lspec.safe_dupMid hdisjMid0 (hrc2Mid0 hfPre) hfMidLo
            have hbAfterDrop : RcBumped a 1
                (execBody lspec.dupMid (execBody lspec.dupPre sOpt))
                (stepInstr (dropInstr lspec.dk lspec.x) (execBody lspec.dupMid (stepInstr (dupInstr lspec.dk lspec.x) (execBody lspec.dupPre sOrig)))) :=
              step_dropInstr_lo_restores_bump hobsMid hregMid hrc2Mid
            have hdisjMid : (execBody lspec.dupMid (execBody lspec.dupPre sOpt)).fault = .none →
                NoCrossKindAlias lspec.dk a (execBody lspec.dupMid (execBody lspec.dupPre sOpt)) :=
              fun _ => execBody_preserves_noCrossKindAlias lspec.dupMid (execBody_preserves_noCrossKindAlias lspec.dupPre (hdisj hf))
            have hbPost := execBody_safeCross_preserves_rcBumped lspec.dupPost lspec.safe_dupPost hbAfterDrop hdisjMid
            have hregPost : (execBody lspec.dupPost (execBody lspec.dupMid (execBody lspec.dupPre sOpt))).fault = .none →
                (execBody lspec.dupPost (execBody lspec.dupMid (execBody lspec.dupPre sOpt))).regs lspec.x = ptrVal lspec.dk a := by
              intro hfPost
              rw [execBody_preserves_unwritten_reg lspec.dupPost _ lspec.x
                  (fun i hi => safeCross_not_writesReg (lspec.safe_dupPost i hi))]
              rw [execBody_preserves_unwritten_reg lspec.dupMid _ lspec.x
                  (fun i hi => safeCross_not_writesReg (lspec.safe_dupMid i hi))]
              rw [execBody_preserves_unwritten_reg lspec.dupPre _ lspec.x
                  (fun i hi => safeCross_not_writesReg (lspec.safe_dupPre i hi))]
              exact hreg hf
            have hdisjPost : (execBody lspec.dupPost (execBody lspec.dupMid (execBody lspec.dupPre sOpt))).fault = .none →
                NoCrossKindAlias lspec.dk a (execBody lspec.dupPost (execBody lspec.dupMid (execBody lspec.dupPre sOpt))) :=
              fun _ => execBody_preserves_noCrossKindAlias lspec.dupPost (execBody_preserves_noCrossKindAlias lspec.dupMid (execBody_preserves_noCrossKindAlias lspec.dupPre (hdisj hf)))
            have hterm := execTerm_preserves_rcBumped
              (lspec.loop_no_ret lspec.dupBlk _ hin hblkOrig)
              (lspec.loop_no_touch_x lspec.dupBlk _ hin hblkOrig)
              hbPost hregPost hdisjPost
            cases hterm with
            | inl hflt => obtain ⟨flt, hflt1, hflt2⟩ := hflt; rw [hflt1, hflt2]; rfl
            | inr hj =>
              obtain ⟨nxt, sOpt', sOrig', hmem, hjOpt, hjOrig, hb', hreg', hdisj'⟩ := hj
              rw [hjOpt, hjOrig]
              have hdest := lspec.nonZone_stays_nonZone lspec.dupBlk _ hin hnotZone (fun hne => absurd hsame hne) hblkOrig nxt hmem
              cases hdest with
              | inl hex => subst hex; exact ihExit a sOpt' sOrig' hb' hreg' hdisj'
              | inr hloop =>
                obtain ⟨hin', hnz', hnd'⟩ := hloop
                exact ihNoDup nxt a sOpt' sOrig' hin' hnz' hnd' hb' hreg' hdisj'
          · -- Cross-block pair (`dupBlk ≠ dropBlk`), executing `dupBlk`
            obtain ⟨hblkOrig, _⟩ := lspec.dupBlk_diff_spec hsame
            have hbeq : (lspec.dupBlk == lspec.dropBlk) = false := beq_false_of_ne hsame
            have hblkOpt : (hoistLoopCfg cfg lspec).blocks lspec.dupBlk =
                some { body := lspec.dupPre ++ lspec.dupPost, term := lspec.dupTerm } := by
              simp [hoistLoopCfg, hnePre, hneExit, hbeq]
            simp only [execCfg, hf, hfLo, hblkOrig, hblkOpt, execBody_append, execBody_cons, execBody_nil]
            have hbPre := execBody_safeCross_preserves_rcBumped lspec.dupPre lspec.safe_dupPre hb hdisj
            have hregPre : (execBody lspec.dupPre sOpt).fault = .none →
                (execBody lspec.dupPre sOpt).regs lspec.x = ptrVal lspec.dk a := by
              intro _
              rw [execBody_preserves_unwritten_reg lspec.dupPre sOpt lspec.x
                  (fun i hi => safeCross_not_writesReg (lspec.safe_dupPre i hi))]
              exact hreg hf
            obtain ⟨hobs0, hrc20⟩ := step_dupInstr_lo_catches_up hbPre hregPre
            have hobsPost := execBody_congr_obsEq lspec.dupPost hobs0
            have hregPost : (execBody lspec.dupPost (execBody lspec.dupPre sOpt)).fault = .none →
                (execBody lspec.dupPost (execBody lspec.dupPre sOpt)).regs lspec.x = ptrVal lspec.dk a := by
              intro _
              rw [execBody_preserves_unwritten_reg lspec.dupPost _ lspec.x
                  (fun i hi => safeCross_not_writesReg (lspec.safe_dupPost i hi))]
              rw [execBody_preserves_unwritten_reg lspec.dupPre _ lspec.x
                  (fun i hi => safeCross_not_writesReg (lspec.safe_dupPre i hi))]
              exact hreg hf
            have hdisjPost : (execBody lspec.dupPost (execBody lspec.dupPre sOpt)).fault = .none →
                NoCrossKindAlias lspec.dk a (execBody lspec.dupPost (execBody lspec.dupPre sOpt)) :=
              fun _ => execBody_preserves_noCrossKindAlias lspec.dupPost (execBody_preserves_noCrossKindAlias lspec.dupPre (hdisj hf))
            have hrc2Post : (execBody lspec.dupPost (execBody lspec.dupPre sOpt)).fault = .none →
                ∃ c, (execBody lspec.dupPost (stepInstr (dupInstr lspec.dk lspec.x) (execBody lspec.dupPre sOrig))).heap a = some c ∧ c.rc ≥ 2 := by
              intro hfPost
              have hfPre : (execBody lspec.dupPre sOpt).fault = .none := by
                cases h0 : (execBody lspec.dupPre sOpt).fault with
                | none => rfl
                | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
                  rw [execBody_fault_sticky lspec.dupPost _ (by rw [h0]; intro h; cases h)] at hfPost
                  rw [h0] at hfPost; cases hfPost
              have hdisj0 : NoCrossKindAlias lspec.dk a (stepInstr (dupInstr lspec.dk lspec.x) (execBody lspec.dupPre sOrig)) := by
                have heq0 := stateEq_to_eq (hobs0.2 hfPre)
                rw [← heq0]; exact execBody_preserves_noCrossKindAlias lspec.dupPre (hdisj hf)
              have hfPostLo : (execBody lspec.dupPost (stepInstr (dupInstr lspec.dk lspec.x) (execBody lspec.dupPre sOrig))).fault = .none :=
                hobsPost.1.symm.trans hfPost
              exact execBody_safeCross_preserves_rc_ge_two lspec.dupPost lspec.safe_dupPost hdisj0 (hrc20 hfPre) hfPostLo
            have hterm := execTerm_preserves_obsEq_rc2
              (lspec.loop_no_ret lspec.dupBlk _ hin hblkOrig)
              (lspec.loop_no_touch_x lspec.dupBlk _ hin hblkOrig)
              hobsPost hregPost hdisjPost hrc2Post
            cases hterm with
            | inl hflt => obtain ⟨flt, hflt1, hflt2⟩ := hflt; rw [hflt1, hflt2]; rfl
            | inr hj =>
              obtain ⟨nxt, sOpt', sOrig', hmem, hjOrig, hjOpt, hobs', hreg', hdisj', hrc2'⟩ := hj
              rw [hjOpt, hjOrig]
              obtain ⟨_, hzone⟩ := lspec.dupDiff_enters_zone hsame nxt hmem
              exact ihInDup nxt a sOpt' sOrig' hsame hzone hobs' hreg' hdisj' hrc2'
        · -- Other loop block outside `inDupZone` (neither `dupBlk` nor `dropBlk`)
          have hneDrop : b ≠ lspec.dropBlk := by
            by_cases hsame : lspec.dupBlk = lspec.dropBlk
            · rw [← hsame]; exact hdup
            · exact hneDropIfDiff hsame
          have hblkEq : (hoistLoopCfg cfg lspec).blocks b = cfg.blocks b := by
            simp [hoistLoopCfg, hnePre, hneExit, hdup, hneDrop]
          simp only [execCfg, hf, hfLo, hblkEq]
          cases hblk : cfg.blocks b with
          | none => rfl
          | some blk =>
            simp only
            have hsafe := lspec.safe_other_loop b blk hin hdup hneDrop hblk
            have hb2 := execBody_safeCross_preserves_rcBumped blk.body hsafe hb hdisj
            have hreg2 : (execBody blk.body sOpt).fault = .none →
                (execBody blk.body sOpt).regs lspec.x = ptrVal lspec.dk a := by
              intro _
              rw [execBody_preserves_unwritten_reg blk.body sOpt lspec.x
                  (fun i hi => safeCross_not_writesReg (hsafe i hi))]
              exact hreg hf
            have hdisj2 : (execBody blk.body sOpt).fault = .none →
                NoCrossKindAlias lspec.dk a (execBody blk.body sOpt) :=
              fun _ => execBody_preserves_noCrossKindAlias blk.body (hdisj hf)
            have hterm := execTerm_preserves_rcBumped
              (lspec.loop_no_ret b blk hin hblk)
              (lspec.loop_no_touch_x b blk hin hblk)
              hb2 hreg2 hdisj2
            cases hterm with
            | inl hflt => obtain ⟨flt, hflt1, hflt2⟩ := hflt; rw [hflt1, hflt2]; rfl
            | inr hj =>
              obtain ⟨nxt, sOpt', sOrig', hmem, hjOpt, hjOrig, hb', hreg', hdisj'⟩ := hj
              rw [hjOpt, hjOrig]
              have hdest := lspec.nonZone_stays_nonZone b blk hin hnotZone (fun _ => hdup) hblk nxt hmem
              cases hdest with
              | inl hex => subst hex; exact ihExit a sOpt' sOrig' hb' hreg' hdisj'
              | inr hloop =>
                obtain ⟨hin', hnz', hnd'⟩ := hloop
                exact ihNoDup nxt a sOpt' sOrig' hin' hnz' hnd' hb' hreg' hdisj'
    -- ==================== MODE 4: Cross-block dup-zone / dropBlk ====================
    · intro b a sOpt sOrig hdiff hzone hobs hreg hdisj hrc2
      cases hf : sOpt.fault with
      | uaf _ | invalidBlock _ | outOfFuel | typeErr =>
        have hfLo : sOrig.fault = sOpt.fault := hobs.1.symm
        simp [execCfg, hf, hfLo, OutcomeEq]
      | none =>
        have hfLo : sOrig.fault = .none := hobs.1.symm.trans hf
        cases hzone with
        | inl hinZ =>
          have hin : lspec.inLoop b = true := lspec.zone_in_loop b hinZ
          have hnePre : b ≠ lspec.preheader := fun h => by subst h; rw [lspec.preheader_outside.1] at hin; cases hin
          have hneExit : b ≠ lspec.exitBlk := fun h => by subst h; rw [lspec.exit_outside] at hin; cases hin
          have hneDup : b ≠ lspec.dupBlk := fun h => by subst h; rw [lspec.dup_in_loop.2] at hinZ; cases hinZ
          have hneDrop : b ≠ lspec.dropBlk := fun h => by subst h; rw [lspec.drop_in_loop.2] at hinZ; cases hinZ
          have hblkEq : (hoistLoopCfg cfg lspec).blocks b = cfg.blocks b := by
            simp [hoistLoopCfg, hnePre, hneExit, hneDup, hneDrop]
          simp only [execCfg, hf, hfLo, hblkEq]
          cases hblk : cfg.blocks b with
          | none => rfl
          | some blk =>
            simp only
            have hsafe := lspec.safe_other_loop b blk hin hneDup hneDrop hblk
            have hobs2 := execBody_congr_obsEq blk.body hobs
            have hreg2 : (execBody blk.body sOpt).fault = .none →
                (execBody blk.body sOpt).regs lspec.x = ptrVal lspec.dk a := by
              intro _
              rw [execBody_preserves_unwritten_reg blk.body sOpt lspec.x
                  (fun i hi => safeCross_not_writesReg (hsafe i hi))]
              exact hreg hf
            have hdisj2 : (execBody blk.body sOpt).fault = .none →
                NoCrossKindAlias lspec.dk a (execBody blk.body sOpt) :=
              fun _ => execBody_preserves_noCrossKindAlias blk.body (hdisj hf)
            have hrc2' : (execBody blk.body sOpt).fault = .none →
                ∃ c, (execBody blk.body sOrig).heap a = some c ∧ c.rc ≥ 2 := by
              intro hf2
              have heq0 := stateEq_to_eq (hobs.2 hf)
              have hdisjOrig : NoCrossKindAlias lspec.dk a sOrig := heq0 ▸ hdisj hf
              exact execBody_safeCross_preserves_rc_ge_two blk.body hsafe hdisjOrig (hrc2 hf) (hobs2.1.symm.trans hf2)
            have hterm := execTerm_preserves_obsEq_rc2
              (lspec.loop_no_ret b blk hin hblk)
              (lspec.loop_no_touch_x b blk hin hblk)
              hobs2 hreg2 hdisj2 hrc2'
            cases hterm with
            | inl hflt => obtain ⟨flt, hflt1, hflt2⟩ := hflt; rw [hflt1, hflt2]; rfl
            | inr hj =>
              obtain ⟨nxt, sOpt', sOrig', hmem, hjOrig, hjOpt, hobs', hreg', hdisj', hrc2''⟩ := hj
              rw [hjOpt, hjOrig]
              obtain ⟨_, hz'⟩ := lspec.zone_stays_in_zone hdiff b blk hinZ hblk nxt hmem
              exact ihInDup nxt a sOpt' sOrig' hdiff hz' hobs' hreg' hdisj' hrc2''
        | inr hdrop =>
          subst hdrop
          have hin : lspec.inLoop lspec.dropBlk = true := lspec.drop_in_loop.1
          have hnePre : lspec.dropBlk ≠ lspec.preheader := fun h => by rw [h, lspec.preheader_outside.1] at hin; cases hin
          have hneExit : lspec.dropBlk ≠ lspec.exitBlk := fun h => by rw [h, lspec.exit_outside] at hin; cases hin
          have hneDup : lspec.dropBlk ≠ lspec.dupBlk := hdiff.symm
          obtain ⟨_, hblkOrig⟩ := lspec.dupBlk_diff_spec hdiff
          have hblkOpt : (hoistLoopCfg cfg lspec).blocks lspec.dropBlk =
              some { body := lspec.dropPre ++ lspec.dropPost, term := lspec.dropTerm } := by
            simp [hoistLoopCfg, hnePre, hneExit, hneDup]
          simp only [execCfg, hf, hfLo, hblkOrig, hblkOpt, execBody_append, execBody_cons, execBody_nil]
          have hobsPre := execBody_congr_obsEq lspec.dropPre hobs
          have hregPre : (execBody lspec.dropPre sOpt).fault = .none →
              (execBody lspec.dropPre sOpt).regs lspec.x = ptrVal lspec.dk a := by
            intro _
            rw [execBody_preserves_unwritten_reg lspec.dropPre sOpt lspec.x
                (fun i hi => safeCross_not_writesReg (lspec.safe_dropPre i hi))]
            exact hreg hf
          have hrc2Pre : (execBody lspec.dropPre sOpt).fault = .none →
              ∃ c, (execBody lspec.dropPre sOrig).heap a = some c ∧ c.rc ≥ 2 := by
            intro hfPre
            have heq0 := stateEq_to_eq (hobs.2 hf)
            have hdisjOrig : NoCrossKindAlias lspec.dk a sOrig := heq0 ▸ hdisj hf
            exact execBody_safeCross_preserves_rc_ge_two lspec.dropPre lspec.safe_dropPre hdisjOrig (hrc2 hf) (hobsPre.1.symm.trans hfPre)
          have hbAfterDrop : RcBumped a 1
              (execBody lspec.dropPre sOpt)
              (stepInstr (dropInstr lspec.dk lspec.x) (execBody lspec.dropPre sOrig)) :=
            step_dropInstr_lo_restores_bump hobsPre hregPre hrc2Pre
          have hdisjPre : (execBody lspec.dropPre sOpt).fault = .none →
              NoCrossKindAlias lspec.dk a (execBody lspec.dropPre sOpt) :=
            fun _ => execBody_preserves_noCrossKindAlias lspec.dropPre (hdisj hf)
          have hbPost := execBody_safeCross_preserves_rcBumped lspec.dropPost lspec.safe_dropPost hbAfterDrop hdisjPre
          have hregPost : (execBody lspec.dropPost (execBody lspec.dropPre sOpt)).fault = .none →
              (execBody lspec.dropPost (execBody lspec.dropPre sOpt)).regs lspec.x = ptrVal lspec.dk a := by
            intro _
            rw [execBody_preserves_unwritten_reg lspec.dropPost _ lspec.x
                (fun i hi => safeCross_not_writesReg (lspec.safe_dropPost i hi))]
            rw [execBody_preserves_unwritten_reg lspec.dropPre _ lspec.x
                (fun i hi => safeCross_not_writesReg (lspec.safe_dropPre i hi))]
            exact hreg hf
          have hdisjPost : (execBody lspec.dropPost (execBody lspec.dropPre sOpt)).fault = .none →
              NoCrossKindAlias lspec.dk a (execBody lspec.dropPost (execBody lspec.dropPre sOpt)) :=
            fun _ => execBody_preserves_noCrossKindAlias lspec.dropPost (execBody_preserves_noCrossKindAlias lspec.dropPre (hdisj hf))
          have hterm := execTerm_preserves_rcBumped
            (lspec.loop_no_ret lspec.dropBlk _ hin hblkOrig)
            (lspec.loop_no_touch_x lspec.dropBlk _ hin hblkOrig)
            hbPost hregPost hdisjPost
          cases hterm with
          | inl hflt => obtain ⟨flt, hflt1, hflt2⟩ := hflt; rw [hflt1, hflt2]; rfl
          | inr hj =>
            obtain ⟨nxt, sOpt', sOrig', hmem, hjOpt, hjOrig, hb', hreg', hdisj'⟩ := hj
            rw [hjOpt, hjOrig]
            have hdest := lspec.nonZone_stays_nonZone lspec.dropBlk _ hin lspec.drop_in_loop.2 (fun _ => hneDup) hblkOrig nxt hmem
            cases hdest with
            | inl hex => subst hex; exact ihExit a sOpt' sOrig' hb' hreg' hdisj'
            | inr hloop =>
              obtain ⟨hin', hnz', hnd'⟩ := hloop
              exact ihNoDup nxt a sOpt' sOrig' hin' hnz' hnd' hb' hreg' hdisj'

/-- Master Theorem for CFG Loop-Invariant `dup`/`drop` Hoisting:
    For ANY fuel `fuel` (covering 0, 1, and arbitrary `N` loop iterations) and ANY
    initial state `s0`, hoisting a verified loop-invariant `dup`/`drop` pair to
    `preheader` and dedicated `exitBlk` produces the EXACT same CFG outcome. -/
theorem cfg_loop_hoist_sound (cfg : CfgProg) (lspec : LoopHoistSpec cfg)
    (hPreLive : PreheaderEntryLive cfg lspec) (fuel : Nat) (s0 : ExecState) :
    OutcomeEq (execCfg fuel cfg cfg.entry s0)
              (execCfg fuel (hoistLoopCfg cfg lspec) cfg.entry s0) :=
  (cfg_loop_hoist_simulation cfg lspec hPreLive fuel).1
    cfg.entry s0 lspec.entry_outside.1 lspec.entry_outside.2

/-- Exact RC-balance, zero-leaks, and zero-premature-frees corollary at CFG function return. -/
theorem cfg_loop_hoist_rc_balance (cfg : CfgProg) (lspec : LoopHoistSpec cfg)
    (hPreLive : PreheaderEntryLive cfg lspec) (fuel : Nat) (s0 : ExecState)
    (rv : Val) (sFinOrig : ExecState)
    (hret : execCfg fuel cfg cfg.entry s0 = .returned rv sFinOrig) :
    ∃ sFinOpt,
      execCfg fuel (hoistLoopCfg cfg lspec) cfg.entry s0 = .returned rv sFinOpt ∧
      HeapBalance sFinOrig sFinOpt ∧
      ZeroLeaks sFinOrig sFinOpt ∧
      ZeroPrematureFrees sFinOrig sFinOpt := by
  have heq := cfg_loop_hoist_sound cfg lspec hPreLive fuel s0
  rw [hret] at heq
  cases hopt : execCfg fuel (hoistLoopCfg cfg lspec) cfg.entry s0 with
  | trapped _ => rw [hopt] at heq; exact False.elim heq
  | returned rvOpt sFinOpt =>
    rw [hopt] at heq
    obtain ⟨hrv, hst⟩ := heq
    subst hrv
    have hb := stateEq_implies_heapBalance hst
    exact ⟨sFinOpt, rfl, hb, heapBalance_implies_zeroLeaks hb, heapBalance_implies_zeroPrematureFrees hb⟩


/-! ============================================================================
    Part 6: End-to-End Combined CFG Pipeline & Negative-Control Counterexamples
    ============================================================================ -/

/-- Verified CFG optimization step (either a multi-block drop-frontier cancellation
    or a loop-invariant `dup`/`drop` hoist). -/
inductive VerifiedCfgStep : CfgProg → CfgProg → Prop where
  | noop (cfg : CfgProg) : VerifiedCfgStep cfg cfg
  | cancelFrontier (cfg : CfgProg) (spec : DropFrontierSpec cfg)
      (hLive : DupEntryLive cfg spec) :
      VerifiedCfgStep cfg (cancelFrontierCfg cfg spec)
  | hoistLoop (cfg : CfgProg) (lspec : LoopHoistSpec cfg)
      (hLive : PreheaderEntryLive cfg lspec) :
      VerifiedCfgStep cfg (hoistLoopCfg cfg lspec)

/-- Multi-pass CFG optimization pipeline (reflexive-transitive closure of verified steps,
    mirroring `optimize_rc_coalesce_fn` iterating `run_pairs_and_trivial` and `rc_hoist_one_loop_pair`). -/
inductive VerifiedCfgPipeline : CfgProg → CfgProg → Prop where
  | refl (cfg : CfgProg) : VerifiedCfgPipeline cfg cfg
  | step {c1 c2 c3 : CfgProg} :
      VerifiedCfgStep c1 c2 → VerifiedCfgPipeline c2 c3 → VerifiedCfgPipeline c1 c3

/-- Single-step soundness of `VerifiedCfgStep`. -/
theorem verifiedCfgStep_sound {c1 c2 : CfgProg} (h : VerifiedCfgStep c1 c2)
    (fuel : Nat) (s0 : ExecState) :
    OutcomeEq (execCfg fuel c1 c1.entry s0) (execCfg fuel c2 c2.entry s0) := by
  cases h with
  | noop => exact outcomeEq_refl _
  | cancelFrontier spec hLive =>
    exact cfg_drop_frontier_cancel_sound c1 spec hLive fuel s0
  | hoistLoop lspec hLive =>
    exact cfg_loop_hoist_sound c1 lspec hLive fuel s0

/-- Any `@cryptosafe` CFG is strictly preserved by `VerifiedCfgStep`. -/
theorem verifiedCfgStep_cryptosafe_id {c1 c2 : CfgProg} (h : VerifiedCfgStep c1 c2)
    (hcs : c1.cryptosafe = true) : c2 = c1 := by
  cases h with
  | noop => rfl
  | cancelFrontier spec _ =>
    rw [spec.notCryptosafe] at hcs; cases hcs
  | hoistLoop lspec _ =>
    rw [lspec.notCryptosafe] at hcs; cases hcs

/-- Master End-to-End Pipeline Soundness Theorem (`optimize_rc_coalesce_fn`):
    Any composition of verified multi-block drop-frontier cancellations and
    loop-invariant RC hoists preserves:
      1. Exact CFG outcome (`OutcomeEq` — identical return value or identical fault)
      2. Exact reference-count balance (`HeapBalance`), zero leaks (`ZeroLeaks`),
         and zero premature frees (`ZeroPrematureFrees`) on all returning CFG paths
      3. Strict identity on `@cryptosafe` functions. -/
theorem rc_coalesce_hoist_cancel_pipeline_sound {cOrig cOpt : CfgProg}
    (hpipe : VerifiedCfgPipeline cOrig cOpt) :
    (∀ fuel s0, OutcomeEq (execCfg fuel cOrig cOrig.entry s0) (execCfg fuel cOpt cOpt.entry s0)) ∧
    (∀ fuel s0 rv sFinOrig,
      execCfg fuel cOrig cOrig.entry s0 = .returned rv sFinOrig →
      ∃ sFinOpt,
        execCfg fuel cOpt cOpt.entry s0 = .returned rv sFinOpt ∧
        HeapBalance sFinOrig sFinOpt ∧
        ZeroLeaks sFinOrig sFinOpt ∧
        ZeroPrematureFrees sFinOrig sFinOpt) ∧
    (cOrig.cryptosafe = true → cOpt = cOrig) := by
  induction hpipe with
  | refl cfg =>
    refine ⟨fun _ _ => outcomeEq_refl _, ?_, fun _ => rfl⟩
    intro fuel s0 rv sFinOrig hret
    exact ⟨sFinOrig, hret, fun _ => rfl,
      heapBalance_implies_zeroLeaks (fun _ => rfl),
      heapBalance_implies_zeroPrematureFrees (fun _ => rfl)⟩
  | @step c1 c2 c3 hstep _ ih =>
    obtain ⟨ihOut, _, ihCs⟩ := ih
    have hOut : ∀ fuel s0, OutcomeEq (execCfg fuel c1 c1.entry s0) (execCfg fuel c3 c3.entry s0) :=
      fun fuel s0 => outcomeEq_trans (verifiedCfgStep_sound hstep fuel s0) (ihOut fuel s0)
    refine ⟨hOut, ?_, ?_⟩
    · intro fuel s0 rv sFinOrig hret
      have heq := hOut fuel s0
      rw [hret] at heq
      cases hopt : execCfg fuel c3 c3.entry s0 with
      | trapped _ => rw [hopt] at heq; exact False.elim heq
      | returned rvOpt sFinOpt =>
        rw [hopt] at heq
        obtain ⟨hrv, hst⟩ := heq
        subst hrv
        have hb := stateEq_implies_heapBalance hst
        exact ⟨sFinOpt, rfl, hb, heapBalance_implies_zeroLeaks hb, heapBalance_implies_zeroPrematureFrees hb⟩
    · intro hcs
      have hc2 : c2 = c1 := verifiedCfgStep_cryptosafe_id hstep hcs
      subst hc2
      exact ihCs hcs

/-! ### Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Each theorem constructively proves that relaxing a single guard or side-condition
    in `ir_opt_rc_coalesce*.zed` breaks soundness (causing UAF, RC leaks, RC imbalance,
    corrupted uniqueness/CoW semantics, or `@cryptosafe` policy violations). -/

/-- Helper: single-cell heap at address `0` with given `rc` and `payload`. -/
def mkHeap1 (rc : Nat) (payload : Int) : Heap :=
  fun a => if a == 0 then some { rc := rc, payload := payload } else none

/-- Helper: register file setting registers `0`, `1`, `2` and defaulting others to `smallInt 0`. -/
def mkRegs3 (v0 v1 v2 : Val) : Regs :=
  fun r => if r == 0 then v0 else if r == 1 then v1 else if r == 2 then v2 else .smallInt 0

/-- Negative Control 1: Dropping the `off ≥ -8` RC-header load guard in `rc_cfg_safe_cross`
    corrupts the loaded refcount (`2` in original vs `1` after cancellation). -/
theorem neg_ctrl_cross_header_load_corrupts_rc_read :
    ¬ (∀ s : ExecState,
        ObsEq (execBody [.rcDup 0, .loadI64 1 0 (-16), .rcDrop 0] s)
              (execBody [.loadI64 1 0 (-16)] s)) := by
  intro hall
  let s0 : ExecState := { heap := mkHeap1 1 42, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
  have h := hall s0
  have hst := h.2 (by simp [s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet, regSet])
  have hreg1 := hst.2.2 1
  simp [s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet, regSet] at hreg1

/-- Negative Control 2: Crossing `rcDrop 1` when register `1` aliases register `0`
    causes a premature free (`Fault.uaf 0`) in the cancelled code whereas the original succeeds! -/
theorem neg_ctrl_cross_aliased_rcDrop_causes_uaf :
    ¬ (∀ s : ExecState,
        ObsEq (execBody [.rcDup 0, .rcDrop 1, .roCall 2 0, .rcDrop 0] s)
              (execBody [.rcDrop 1, .roCall 2 0] s)) := by
  intro hall
  let s0 : ExecState := { heap := mkHeap1 1 10, regs := mkRegs3 (.rcPtr 0) (.rcPtr 0) (.smallInt 0), fault := .none }
  have h := (hall s0).1
  simp [s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet, regSet] at h

/-- Negative Control 3: Crossing `storeI64` corrupts CoW/uniqueness-sensitive mutation
    (shared write `rc = 2` writes `v + 1`, unique write `rc = 1` writes `v`). -/
theorem neg_ctrl_cross_store_corrupts_cow_uniqueness :
    ¬ (∀ s : ExecState,
        ObsEq (execBody [.rcDup 0, .storeI64 0 1, .rcDrop 0] s)
              (execBody [.storeI64 0 1] s)) := by
  intro hall
  let s0 : ExecState := { heap := mkHeap1 1 0, regs := mkRegs3 (.rcPtr 0) (.smallInt 7) (.smallInt 0), fault := .none }
  have h := hall s0
  have hst := h.2 (by simp [s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet])
  have hh0 := hst.2.1 0
  simp [s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet, valAsInt] at hh0

/-- Negative Control 4: Crossing non-RO `effectCall` corrupts observed uniqueness (`rc == 1`). -/
theorem neg_ctrl_cross_effectCall_corrupts_uniqueness :
    ¬ (∀ s : ExecState,
        ObsEq (execBody [.rcDup 0, .effectCall 1 0, .rcDrop 0] s)
              (execBody [.effectCall 1 0] s)) := by
  intro hall
  let s0 : ExecState := { heap := mkHeap1 1 5, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
  have h := hall s0
  have hst := h.2 (by simp [s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet, regSet])
  have hreg1 := hst.2.2 1
  simp [s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet, regSet] at hreg1

/-- Negative Control 5: Ignoring `select` uncounted alias creation in earliest-drop hoisting
    causes a premature free (`Fault.uaf 0`) when the alias is dereferenced. -/
theorem neg_ctrl_cross_select_alias_causes_uaf :
    ¬ (∀ s : ExecState,
        ObsEq (execBody [.select 2 1 0 0, .roCall 1 2, .rcDrop 0] s)
              (execBody [.select 2 1 0 0, .rcDrop 0, .roCall 1 2] s)) := by
  intro hall
  let s0 : ExecState := { heap := mkHeap1 1 9, regs := mkRegs3 (.rcPtr 0) (.smallInt 1) (.smallInt 0), fault := .none }
  have h := (hall s0).1
  simp [s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet, regSet, valIsTruthy] at h

/-- Negative Control 6: Missing CFG dominance guard (`ir_dom_dominates bd b`) in multi-block
    drop-frontier cancellation leaks a reference count on the non-dominated bypass path!
    CFG: block 0 branches on `r1` to block 1 (`rcDup 0; jmp 2`) or directly to block 2 (`rcDrop 0; ret 0`).
    On `r1 = 0` (bypassing block 1), original finishes with `rc = 0`, cancelled finishes with `rc = 1` (LEAK!). -/
theorem neg_ctrl_missing_dominance_leaks_rc :
    let cfgOrig : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [], term := .brIf 1 1 2 }
        else if b == 1 then some { body := [.rcDup 0], term := .jmp 2 [] }
        else if b == 2 then some { body := [.rcDrop 0], term := .ret 0 }
        else none
    }
    let cfgUnsound : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [], term := .brIf 1 1 2 }
        else if b == 1 then some { body := [], term := .jmp 2 [] }
        else if b == 2 then some { body := [], term := .ret 0 }
        else none
    }
    ¬ (∀ s : ExecState, OutcomeEq (execCfg 4 cfgOrig 0 s) (execCfg 4 cfgUnsound 0 s)) := by
  intro cfgOrig cfgUnsound hall
  let s0 : ExecState := { heap := mkHeap1 1 10, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
  have h := hall s0
  simp [cfgOrig, cfgUnsound, s0, execCfg, execBody, stepInstr, execTerm,
        mkHeap1, mkRegs3, valIsTruthy, OutcomeEq, StateEq, heapSet] at h

/-- Negative Control 7: Missing post-dominance / escape guard (incomplete drop frontier)
    breaks RC balance on the escaping branch!
    CFG: block 0 runs `rcDup 0; brIf 1 1 2`; block 1 runs `rcDrop 0; ret 0`; block 2 runs `ret 0`.
    On `r1 = 0` (escaping through block 2), original returns with `rc = 2`, cancelled returns with `rc = 1`! -/
theorem neg_ctrl_missing_postdom_escape_breaks_rc_balance :
    let cfgOrig : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [.rcDup 0], term := .brIf 1 1 2 }
        else if b == 1 then some { body := [.rcDrop 0], term := .ret 0 }
        else if b == 2 then some { body := [], term := .ret 0 }
        else none
    }
    let cfgUnsound : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [], term := .brIf 1 1 2 }
        else if b == 1 then some { body := [], term := .ret 0 }
        else if b == 2 then some { body := [], term := .ret 0 }
        else none
    }
    ¬ (∀ s : ExecState, OutcomeEq (execCfg 4 cfgOrig 0 s) (execCfg 4 cfgUnsound 0 s)) := by
  intro cfgOrig cfgUnsound hall
  let s0 : ExecState := { heap := mkHeap1 1 10, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
  have h := hall s0
  simp [cfgOrig, cfgUnsound, s0, execCfg, execBody, stepInstr, execTerm,
        mkHeap1, mkRegs3, valIsTruthy, OutcomeEq, StateEq, heapSet] at h

/-- Negative Control 8: Missing non-reentrancy (`clean`) guard in `rc_cfg_find_drop_frontier`
    leaks a refcount when a frontier block loops back to itself without re-executing `dupBlk`!
    CFG: block 0 runs `rcDup 0; jmp 1`; block 1 runs `rcDrop 0; r1 := r1 - 1; brIf 1 1 2`; block 2 `ret 0`.
    With `r1 = 2`, block 1 executes `rcDrop 0` TWICE (net delta `-1`, `rc = 1`); unsound cancellation
    removes both `rcDup` and `rcDrop`, leaving `rc = 2` (LEAK!). -/
theorem neg_ctrl_missing_non_reentrancy_leaks_rc :
    let cfgOrig : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [.rcDup 0], term := .jmp 1 [] }
        else if b == 1 then some { body := [.rcDrop 0, .pureArith 1 1 2 .sub], term := .brIf 1 1 2 }
        else if b == 2 then some { body := [], term := .ret 0 }
        else none
    }
    let cfgUnsound : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [], term := .jmp 1 [] }
        else if b == 1 then some { body := [.pureArith 1 1 2 .sub], term := .brIf 1 1 2 }
        else if b == 2 then some { body := [], term := .ret 0 }
        else none
    }
    ¬ (∀ s : ExecState, OutcomeEq (execCfg 6 cfgOrig 0 s) (execCfg 6 cfgUnsound 0 s)) := by
  intro cfgOrig cfgUnsound hall
  let s0 : ExecState := { heap := mkHeap1 2 10, regs := mkRegs3 (.rcPtr 0) (.smallInt 2) (.smallInt 1), fault := .none }
  have h := hall s0
  simp [cfgOrig, cfgUnsound, s0, execCfg, execBody, stepInstr, execTerm, applyPhis, evalArith, valAsInt,
        mkHeap1, mkRegs3, valIsTruthy, OutcomeEq, StateEq, heapSet, regSet] at h
  have hh0 := h 0
  simp at hh0

/-- Negative Control 9: Missing dedicated `loop_single_exit` guard (non-loop predecessor to
    exit block) causes a premature free (`Fault.uaf 0`) on the non-loop path!
    CFG: block 0 branches on `r1` to preheader 1 or directly to shared exit 3 (`roCall 2 0; ret 2`).
    Hoisting `rcDrop 0` to start of block 3 drops `rc` from `1` to `0` on the `0 → 3` path,
    causing `roCall 2 0` to trap with `Fault.uaf 0`! -/
theorem neg_ctrl_missing_dedicated_loop_exit_causes_uaf :
    let cfgOrig : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [], term := .brIf 1 1 3 }
        else if b == 1 then some { body := [], term := .jmp 2 [] }
        else if b == 2 then some { body := [.rcDup 0, .rcDrop 0], term := .jmp 3 [] }
        else if b == 3 then some { body := [.roCall 2 0], term := .ret 2 }
        else none
    }
    let cfgUnsound : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [], term := .brIf 1 1 3 }
        else if b == 1 then some { body := [.rcDup 0], term := .jmp 2 [] }
        else if b == 2 then some { body := [], term := .jmp 3 [] }
        else if b == 3 then some { body := [.rcDrop 0, .roCall 2 0], term := .ret 2 }
        else none
    }
    ¬ (∀ s : ExecState, OutcomeEq (execCfg 4 cfgOrig 0 s) (execCfg 4 cfgUnsound 0 s)) := by
  intro cfgOrig cfgUnsound hall
  let s0 : ExecState := { heap := mkHeap1 1 10, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
  have h := hall s0
  simp [cfgOrig, cfgUnsound, s0, execCfg, execBody, stepInstr, execTerm,
        mkHeap1, mkRegs3, valIsTruthy, OutcomeEq, heapSet, regSet] at h

/-- Negative Control 10: Missing loop path-pairing guard (`ad(exitBlk) = 0`) breaks RC balance
    when the loop can exit directly between `dupBlk` and `dropBlk`!
    CFG: preheader 0 → header 1 (`rcDup 0; brIf 1 2 3`) → body 2 (`rcDrop 0; jmp 1`) / exit 3 (`ret 0`).
    When `r1 = 0`, header exits directly to 3 (skipping block 2's `rcDrop 0`): original returns `rc = 2`,
    unsoundly hoisted returns `rc = 1`! -/
theorem neg_ctrl_missing_loop_pairing_breaks_rc_balance :
    let cfgOrig : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [], term := .jmp 1 [] }
        else if b == 1 then some { body := [.rcDup 0], term := .brIf 1 2 3 }
        else if b == 2 then some { body := [.rcDrop 0], term := .jmp 1 [] }
        else if b == 3 then some { body := [], term := .ret 0 }
        else none
    }
    let cfgUnsound : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [.rcDup 0], term := .jmp 1 [] }
        else if b == 1 then some { body := [], term := .brIf 1 2 3 }
        else if b == 2 then some { body := [], term := .jmp 1 [] }
        else if b == 3 then some { body := [.rcDrop 0], term := .ret 0 }
        else none
    }
    ¬ (∀ s : ExecState, OutcomeEq (execCfg 5 cfgOrig 0 s) (execCfg 5 cfgUnsound 0 s)) := by
  intro cfgOrig cfgUnsound hall
  let s0 : ExecState := { heap := mkHeap1 1 10, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
  have h := hall s0
  simp [cfgOrig, cfgUnsound, s0, execCfg, execBody, stepInstr, execTerm, applyPhis,
        mkHeap1, mkRegs3, valIsTruthy, OutcomeEq, StateEq, heapSet] at h

/-- Negative Control 11: Missing `rc_build_dep` dependency barrier in earliest-drop hoisting
    causes a premature free (`Fault.uaf 0`) when `rcDrop 0` is hoisted before `loadI64 1 0 0`! -/
theorem neg_ctrl_missing_dep_barrier_early_drop_causes_uaf :
    ¬ (∀ s : ExecState,
        ObsEq (execBody [.loadI64 1 0 0, .rcDrop 0] s)
              (execBody [.rcDrop 0, .loadI64 1 0 0] s)) := by
  intro hall
  let s0 : ExecState := { heap := mkHeap1 1 77, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
  have h := (hall s0).1
  simp [s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet, regSet] at h

/-- Negative Control 12: Dropping the `@cryptosafe` guard alters a secret-protected block. -/
theorem neg_ctrl_missing_cryptosafe_guard_violates_policy :
    ¬ (coalesceBlockPass false [.rcDup 0, .rcDrop 0] =
       coalesceBlockPass true  [.rcDup 0, .rcDrop 0]) := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses & Zero-Trust Audits
    ============================================================================ -/

/-- Positive Witness 1: Adjacent & intra-block borrow-window cancellation eliminates
    `[rcDup 0, roCall 1 0, loadI64 2 0 8, rcDrop 0]` to `[roCall 1 0, loadI64 2 0 8]`,
    preserving exact registers (`r1 = 43`, `r2 = 50`), exact heap (`rc = 1`), and zero faults. -/
theorem witness_intrablock_borrow_window_cancel :
    let s0 : ExecState := { heap := mkHeap1 1 42, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
    let orig : List Instr := [.rcDup 0, .roCall 1 0, .loadI64 2 0 8, .rcDrop 0]
    let opt  : List Instr := coalesceBlockPass false orig
    opt = [.roCall 1 0, .loadI64 2 0 8] ∧
    countRcOps orig = 2 ∧
    countRcOps opt = 0 ∧
    (execBody orig s0).fault = .none ∧
    (execBody opt s0).fault = .none ∧
    (execBody orig s0).regs 1 = .smallInt 43 ∧
    (execBody opt s0).regs 1 = .smallInt 43 ∧
    (execBody orig s0).regs 2 = .smallInt 50 ∧
    (execBody opt s0).regs 2 = .smallInt 50 ∧
    (execBody orig s0).heap 0 = some { rc := 1, payload := 42 } ∧
    (execBody opt s0).heap 0 = some { rc := 1, payload := 42 } := by
  intro s0 orig opt
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [opt, orig, coalesceBlockPass, coalesceBlockFuel, findMatchingDrop, safeCross, writesReg,
          dropInstr, s0, execBody, stepInstr, mkHeap1, mkRegs3, heapSet, regSet]

/-- Positive Witness 2: Multi-block Diamond CFG dominated drop-frontier cancellation
    (`0 → {1, 2} → 3`): both branches (`r1 = 1` and `r1 = 0`) return identical values
    and exact RC balance (`rc = 1`, zero leaks, zero premature frees). -/
theorem witness_diamond_cfg_drop_frontier_cancel :
    let cfgOrig : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [.rcDup 0], term := .brIf 1 1 2 }
        else if b == 1 then some { body := [.roCall 2 0, .rcDrop 0], term := .ret 2 }
        else if b == 2 then some { body := [.loadI64 2 0 10, .rcDrop 0], term := .ret 2 }
        else none
    }
    let cfgOpt : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [], term := .brIf 1 1 2 }
        else if b == 1 then some { body := [.roCall 2 0], term := .ret 2 }
        else if b == 2 then some { body := [.loadI64 2 0 10], term := .ret 2 }
        else none
    }
    let sThen : ExecState := { heap := mkHeap1 1 20, regs := mkRegs3 (.rcPtr 0) (.smallInt 1) (.smallInt 0), fault := .none }
    let sElse : ExecState := { heap := mkHeap1 1 20, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
    OutcomeEq (execCfg 4 cfgOrig 0 sThen) (execCfg 4 cfgOpt 0 sThen) ∧
    OutcomeEq (execCfg 4 cfgOrig 0 sElse) (execCfg 4 cfgOpt 0 sElse) := by
  intro cfgOrig cfgOpt sThen sElse
  constructor
  · simp [cfgOrig, cfgOpt, sThen, execCfg, execBody, stepInstr, execTerm,
          mkHeap1, mkRegs3, valIsTruthy, OutcomeEq, StateEq, heapSet, regSet]
    intro a; by_cases ha : a = 0 <;> simp [ha]
  · simp [cfgOrig, cfgOpt, sElse, execCfg, execBody, stepInstr, execTerm,
          mkHeap1, mkRegs3, valIsTruthy, OutcomeEq, StateEq, heapSet, regSet]
    intro a; by_cases ha : a = 0 <;> simp [ha]

/-- Positive Witness 3: Natural Loop CFG loop-invariant `dup`/`drop` hoisting
    (`preheader 0 → header 1 → body 2 → header 1 / exit 3`) verified for BOTH
    0-iteration (`r1 = 0`) and 3-iteration (`r1 = 3`) executions with exact RC balance (`rc = 1`). -/
theorem witness_loop_cfg_rc_hoist_0_and_3_iters :
    let cfgOrig : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [.constSmallInt 3 1], term := .jmp 1 [] }
        else if b == 1 then some { body := [], term := .brIf 1 2 3 }
        else if b == 2 then some {
          body := [.rcDup 0, .loadI64 4 0 0, .pureArith 2 2 4 .add, .pureArith 1 1 3 .sub, .rcDrop 0],
          term := .jmp 1 []
        }
        else if b == 3 then some { body := [], term := .ret 2 }
        else none
    }
    let cfgHoisted : CfgProg := {
      entry := 0, cryptosafe := false, secretReg := fun _ => false,
      blocks := fun b =>
        if b == 0 then some { body := [.constSmallInt 3 1, .rcDup 0], term := .jmp 1 [] }
        else if b == 1 then some { body := [], term := .brIf 1 2 3 }
        else if b == 2 then some {
          body := [.loadI64 4 0 0, .pureArith 2 2 4 .add, .pureArith 1 1 3 .sub],
          term := .jmp 1 []
        }
        else if b == 3 then some { body := [.rcDrop 0], term := .ret 2 }
        else none
    }
    let s0Trip : ExecState := { heap := mkHeap1 1 10, regs := mkRegs3 (.rcPtr 0) (.smallInt 0) (.smallInt 0), fault := .none }
    let s3Trip : ExecState := { heap := mkHeap1 1 10, regs := mkRegs3 (.rcPtr 0) (.smallInt 3) (.smallInt 0), fault := .none }
    OutcomeEq (execCfg 4 cfgOrig 0 s0Trip) (execCfg 4 cfgHoisted 0 s0Trip) ∧
    OutcomeEq (execCfg 10 cfgOrig 0 s3Trip) (execCfg 10 cfgHoisted 0 s3Trip) := by
  intro cfgOrig cfgHoisted s0Trip s3Trip
  constructor
  · simp [cfgOrig, cfgHoisted, s0Trip, execCfg, execBody, stepInstr, execTerm, applyPhis,
          mkHeap1, mkRegs3, valIsTruthy, OutcomeEq, StateEq, heapSet, regSet]
    intro a; by_cases ha : a = 0 <;> simp [ha]
  · simp [cfgOrig, cfgHoisted, s3Trip, execCfg, execBody, stepInstr, execTerm, applyPhis,
          evalArith, valAsInt, mkHeap1, mkRegs3, valIsTruthy, OutcomeEq, StateEq, heapSet, regSet]
    intro a; by_cases ha : a = 0 <;> simp [ha]

/-- Positive Witness 4: `@cryptosafe` block is preserved verbatim without cancelling RC ops. -/
theorem witness_cryptosafe_preserved :
    coalesceBlockPass true [.rcDup 0, .roCall 1 0, .rcDrop 0] =
      [.rcDup 0, .roCall 1 0, .rcDrop 0] := rfl

end ZedVerify.RcCoalesceHoistCancelSound

/-! ============================================================================
    Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.RcCoalesceHoistCancelSound.intrablock_borrow_window_cancel_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RcCoalesceHoistCancelSound.intrablock_borrow_window_cancel_sound

/--
info: 'ZedVerify.RcCoalesceHoistCancelSound.hoist_early_drop_body_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RcCoalesceHoistCancelSound.hoist_early_drop_body_sound

/--
info: 'ZedVerify.RcCoalesceHoistCancelSound.cfg_drop_frontier_cancel_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RcCoalesceHoistCancelSound.cfg_drop_frontier_cancel_sound

/-- info: 'ZedVerify.RcCoalesceHoistCancelSound.cfg_loop_hoist_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.RcCoalesceHoistCancelSound.cfg_loop_hoist_sound

/--
info: 'ZedVerify.RcCoalesceHoistCancelSound.rc_coalesce_hoist_cancel_pipeline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RcCoalesceHoistCancelSound.rc_coalesce_hoist_cancel_pipeline_sound

/--
info: 'ZedVerify.RcCoalesceHoistCancelSound.neg_ctrl_missing_dominance_leaks_rc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RcCoalesceHoistCancelSound.neg_ctrl_missing_dominance_leaks_rc

/--
info: 'ZedVerify.RcCoalesceHoistCancelSound.neg_ctrl_missing_dedicated_loop_exit_causes_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RcCoalesceHoistCancelSound.neg_ctrl_missing_dedicated_loop_exit_causes_uaf

/--
info: 'ZedVerify.RcCoalesceHoistCancelSound.witness_loop_cfg_rc_hoist_0_and_3_iters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RcCoalesceHoistCancelSound.witness_loop_cfg_rc_hoist_0_and_3_iters
