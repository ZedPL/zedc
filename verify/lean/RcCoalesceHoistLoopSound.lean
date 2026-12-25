/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Beyond-Perceus Zero-Aliasing Dominated `dup`/`drop` Cancellation Across Pure/Read-Only Ops
  and Loop-Invariant RC Hoisting Outside Read-Only Inner Loops
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RcCoalesceHoistLoopSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_rc_coalesce.zed
        (`safe_cross`, `scan_pairs`, `rc_has_uncounted_alias`, `optimize_rc_coalesce_fn`)
    - zed/selfhost/opt/loop_rc_hoist.zed
        (`is_readonly_borrow_prim`, `node_is_readonly_for`, `scan_rc_ops_for`,
         `strip_rc_ops_for`, `cancel_node_dup_drop`, `theta_val_eligible_for_rc_hoist`,
         `hoist_theta_invariant_rc`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `noncomputable`) covering:

    Part 1 — Beyond-Perceus Operational Semantics, Heap Model & Observational Equivalence
      - `ArithOp`, `Instr`, `Val`, `Cell`, `Fault`, `Heap`, `Regs`, `ExecState`
      - `stepInstr`, `execBlock`, `execBlock_append`, `execBlock_fault_sticky`
      - `StateEq` (exact state equality) and `ObsEq` (exact state equality on non-faulting
        states, exact fault equality on trapping states), both congruences for `stepInstr`
        and `execBlock`

    Part 2 — Zero-Aliasing Invariant, RC-Balance Accounting & Read-Only Safety Predicates
      - `isLivePtr`, `ZeroAliased`, `writesReg`
      - `safeCrossStrict` (no intervening `rcDrop`, sound even with aliasing)
      - `safeCrossZeroAlias` (allows intervening `rcDrop y` for `y ≠ x` under `ZeroAliased`)
      - `rcDeltaOf`, `countDups`, `countDrops`, `blockRcDelta`, `checkPrefixBalance`,
        `isPrefixBalanced`
      - Conservation identities (`blockRcDelta_eq_dups_sub_drops`, `blockRcDelta_append`,
        `isPrefixBalanced_implies_delta_zero`, `isPrefixBalanced_implies_dups_eq_drops`)

    Part 3 — Dominated `dup`/`drop` Cancellation Soundness & CFG Dominator-Tree Lifting
      - Bumped-RC simulation relation `RcBumped a k s_orig s_opt`
      - `rcBumped_zero_implies_obsEq`, `step_rcDup_bumps`, `step_rcDrop_unbumps`
      - `step_safeCrossStrict_preserves_rcBumped` (without zero-aliasing)
      - `step_safeCrossZeroAlias_preserves_rcBumped` (with zero-aliasing, crossing `rcDrop y`)
      - `cancel_dominated_dup_drop_window_sound` (straight-line dominated `[dup x] ++ mid ++ [drop x]`)
      - Executable multi-pair compiler pass `coalesceDupDropPass` with `@cryptosafe` guard:
        `coalesceDupDropPass_cryptosafe_id`, `coalesceDupDropPass_sound`,
        `coalesceDupDropPass_rc_conserved`, `coalesceDupDropPass_reduces_rc_ops`
      - Structured CFG dominator/post-dominator cancellation theorem (`cfg_dominated_dup_drop_sound`)

    Part 4 — Read-Only Inner Loop Semantics (`Theta` Loop) & Loop-Invariant RC Hoisting
      - `execLoop` (fuel-indexed condition-driven inner loop operational semantics)
      - `stripRcFor`, `readOnlyLoopBody`, `loopEligibleForHoist`
      - Step-by-step live refcount invariant: `loop_body_rc_ge_one_every_step`
        (proving `rc ≥ 1` at EVERY instruction step inside the loop body)
      - Single-iteration simulation (`execBlock_hoist_iter_sound`) & exact per-iteration net-zero delta
      - Arbitrary-iteration soundness (`hoist_loop_rc_sound`):
        * exact observational equivalence `ObsEq` (and `StateEq` when fault-free) for all `N` iterations
        * live refcount `≥ 1` throughout every step of every iteration
        * exact net-zero RC delta at loop exit (`rc_exit = rc_entry`)
        * zero per-iteration RC traffic on `v` (`countRcOpsFor v (stripRcFor v body) = 0`)
      - Hoisted-wrapper soundness (`hoist_loop_wrapper_sound`):
        wrapping `[rcDup v] ++ loop(stripRcFor v body) ++ [rcDrop v]` keeps `rc ≥ 2 ≥ 1`
        throughout the loop body and restores exact net-zero RC delta at loop exit

    Part 5 — End-to-End Combined Pipeline (`rcCoalesceAndHoistLoopPass`) & Composition
      - `LoopProgram` (pre-header + `LoopIR` + post-exit)
      - `optimizeLoopProgram` (composing loop-invariant RC hoisting + straight-line coalescing)
      - Master Theorem `rc_coalesce_and_hoist_loop_pipeline_sound`

    Part 6 — Eight Concrete Negative-Control Counterexample Theorems (`¬ ...`)
      - Dropping zero-aliasing causes Use-After-Free (`neg_drop_zero_aliasing_causes_uaf`)
      - Crossing `tryReuse` corrupts uniqueness observation (`neg_drop_tryReuse_guard_changes_uniqueness`)
      - Crossing `mutateCow` corrupts in-place vs. CoW semantics (`neg_drop_mutateCow_guard_changes_semantics`)
      - Crossing register overwrite breaks RC conservation (`neg_drop_reg_overwrite_guard_corrupts_rc`)
      - Hoisting unbalanced loop (`dups ≠ drops`) leaks refcounts (`neg_drop_loop_balance_leaks_rc`)
      - Hoisting negative-prefix body (`drop` before `dup`) masks UAF (`neg_drop_prefix_balance_masks_uaf`)
      - Cancelling on dead/freed pointer masks UAF (`neg_drop_live_entry_rc_masks_uaf`)
      - Dropping `@cryptosafe` guard alters secret-protected loop (`neg_drop_cryptosafe_guard_violates_policy`)

    Part 7 — Executable Kernel-Checked Positive Witnesses

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RcCoalesceHoistLoopSound.lean
-/

namespace ZedVerify.RcCoalesceHoistLoopSound

/-! ============================================================================
    Part 1: Beyond-Perceus Operational Semantics, Heap Model & Equivalence
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- Pure scalar binary arithmetic/comparison primitives (never read or mutate heap). -/
inductive ArithOp where
  | add : ArithOp
  | sub : ArithOp
  | mul : ArithOp
  | eq  : ArithOp
  | lt  : ArithOp
  deriving DecidableEq, Repr

/-- Low-ZIR / Stage-1 instruction set modeling pure ops, read-only borrows,
    Perceus RC ops, CoW/reuse uniqueness observers, uncounted aliases, and
    `@cryptosafe` secret barriers. -/
inductive Instr where
  | constInt   (dst : Reg) (imm : Int)
  | pureArith  (dst : Reg) (r1 r2 : Reg) (op : ArithOp)
  | readBorrow (dst : Reg) (src : Reg)
  | rcDup      (src : Reg)
  | rcDrop     (src : Reg)
  | mutateCow  (dst : Reg) (src : Reg) (delta : Int)
  | tryReuse   (dst : Reg) (src : Reg)
  | aliasCopy  (dst : Reg) (src : Reg)
  | secretBar  (src : Reg)
  deriving DecidableEq, Repr

/-- Runtime register values: unboxed integers or RC-managed heap pointers. -/
inductive Val where
  | vInt (n : Int)
  | vPtr (a : Addr)
  deriving DecidableEq, Repr

/-- Live heap cell with Perceus reference count `rc` and scalar `payload`. -/
structure Cell where
  rc      : Nat
  payload : Int
  deriving DecidableEq, Repr

/-- Explicit memory-safety and type-safety fault outcomes. -/
inductive Fault where
  | none                  : Fault
  | uaf (a : Addr)        : Fault
  | doubleFree (a : Addr) : Fault
  | typeMismatch (r : Reg): Fault
  deriving DecidableEq, Repr

/-- Total map from heap addresses to optional live cells. -/
abbrev Heap := Addr → Option Cell

/-- Total map from SSA registers to runtime values. -/
abbrev Regs := Reg → Val

/-- Machine execution state for Beyond-Perceus IR evaluation. -/
structure ExecState where
  heap  : Heap
  regs  : Regs
  fault : Fault

/-- Pointwise heap update at address `a`. -/
def heapSet (h : Heap) (a : Addr) (v : Option Cell) : Heap :=
  fun b => if b == a then v else h b

/-- Pointwise register update at register `r`. -/
def regSet (regs : Regs) (r : Reg) (v : Val) : Regs :=
  fun q => if q == r then v else regs q

theorem heapSet_eq (h : Heap) (a : Addr) (v : Option Cell) :
    heapSet h a v a = v := by
  simp [heapSet]

theorem heapSet_ne (h : Heap) (a b : Addr) (v : Option Cell) (hne : b ≠ a) :
    heapSet h a v b = h b := by
  have hbeq : (b == a) = false := beq_false_of_ne hne
  simp [heapSet, hbeq]

theorem regSet_eq (regs : Regs) (r : Reg) (v : Val) :
    regSet regs r v r = v := by
  simp [regSet]

theorem regSet_ne (regs : Regs) (r q : Reg) (v : Val) (hne : q ≠ r) :
    regSet regs r v q = regs q := by
  have hbeq : (q == r) = false := beq_false_of_ne hne
  simp [regSet, hbeq]

/-- Evaluate a pure scalar binary operation on two integers. -/
def evalArith (op : ArithOp) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .eq  => if x == y then 1 else 0
  | .lt  => if x < y then 1 else 0

/-- Single-instruction operational semantics (fault-sticky). -/
def stepInstr (ins : Instr) (s : ExecState) : ExecState :=
  if s.fault != .none then s
  else
    match ins with
    | .constInt dst imm =>
        { s with regs := regSet s.regs dst (.vInt imm) }
    | .pureArith dst r1 r2 op =>
        match s.regs r1, s.regs r2 with
        | .vInt x, .vInt y =>
            { s with regs := regSet s.regs dst (.vInt (evalArith op x y)) }
        | .vPtr _, _ => { s with fault := .typeMismatch r1 }
        | _, .vPtr _ => { s with fault := .typeMismatch r2 }
    | .readBorrow dst src =>
        match s.regs src with
        | .vPtr a =>
            match s.heap a with
            | none => { s with fault := .uaf a }
            | some c =>
                if c.rc == 0 then { s with fault := .uaf a }
                else { s with regs := regSet s.regs dst (.vInt c.payload) }
        | .vInt _ => { s with fault := .typeMismatch src }
    | .rcDup src =>
        match s.regs src with
        | .vPtr a =>
            match s.heap a with
            | none => { s with fault := .uaf a }
            | some c =>
                if c.rc == 0 then { s with fault := .uaf a }
                else { s with heap := heapSet s.heap a (some { c with rc := c.rc + 1 }) }
        | .vInt _ => { s with fault := .typeMismatch src }
    | .rcDrop src =>
        match s.regs src with
        | .vPtr a =>
            match s.heap a with
            | none => { s with fault := .doubleFree a }
            | some c =>
                if c.rc == 0 then { s with fault := .doubleFree a }
                else if c.rc == 1 then
                  { s with heap := heapSet s.heap a none }
                else
                  { s with heap := heapSet s.heap a (some { c with rc := c.rc - 1 }) }
        | .vInt _ => { s with fault := .typeMismatch src }
    | .mutateCow dst src delta =>
        match s.regs src with
        | .vPtr a =>
            match s.heap a with
            | none => { s with fault := .uaf a }
            | some c =>
                if c.rc == 0 then { s with fault := .uaf a }
                else if c.rc == 1 then
                  { s with
                    heap := heapSet s.heap a (some { c with payload := c.payload + delta }),
                    regs := regSet s.regs dst (.vInt (c.payload + delta)) }
                else
                  { s with regs := regSet s.regs dst (.vInt 0) }
        | .vInt _ => { s with fault := .typeMismatch src }
    | .tryReuse dst src =>
        match s.regs src with
        | .vPtr a =>
            match s.heap a with
            | none => { s with fault := .uaf a }
            | some c =>
                if c.rc == 0 then { s with fault := .uaf a }
                else if c.rc == 1 then
                  { s with regs := regSet s.regs dst (.vInt 1) }
                else
                  { s with regs := regSet s.regs dst (.vInt 0) }
        | .vInt _ => { s with fault := .typeMismatch src }
    | .aliasCopy dst src =>
        { s with regs := regSet s.regs dst (s.regs src) }
    | .secretBar _ => s

/-- Sequential execution of an instruction block. -/
def execBlock : List Instr → ExecState → ExecState
  | [], s => s
  | ins :: rest, s => execBlock rest (stepInstr ins s)

theorem execBlock_nil (s : ExecState) : execBlock [] s = s := rfl

theorem execBlock_cons (ins : Instr) (rest : List Instr) (s : ExecState) :
    execBlock (ins :: rest) s = execBlock rest (stepInstr ins s) := rfl

theorem execBlock_append (b1 b2 : List Instr) (s : ExecState) :
    execBlock (b1 ++ b2) s = execBlock b2 (execBlock b1 s) := by
  induction b1 generalizing s with
  | nil => rfl
  | cons ins rest ih =>
      simp [execBlock, ih]

theorem stepInstr_fault_sticky (ins : Instr) (s : ExecState) (hf : s.fault ≠ .none) :
    stepInstr ins s = s := by
  have hne : (s.fault != .none) = true := bne_iff_ne.mpr hf
  simp [stepInstr, hne]

theorem execBlock_fault_sticky (blk : List Instr) (s : ExecState) (hf : s.fault ≠ .none) :
    execBlock blk s = s := by
  induction blk with
  | nil => rfl
  | cons ins rest ih =>
      rw [execBlock_cons, stepInstr_fault_sticky ins s hf]
      exact ih

/-- Pointwise exact state equality. -/
def StateEq (s1 s2 : ExecState) : Prop :=
  s1.fault = s2.fault ∧
  (∀ a, s1.heap a = s2.heap a) ∧
  (∀ r, s1.regs r = s2.regs r)

/-- Observational equivalence: identical fault outcome, and whenever fault-free,
    identical heap at every address and identical register file at every register. -/
def ObsEq (s1 s2 : ExecState) : Prop :=
  s1.fault = s2.fault ∧
  (s2.fault = .none → (∀ a, s1.heap a = s2.heap a) ∧ (∀ r, s1.regs r = s2.regs r))

theorem StateEq.toObsEq {s1 s2 : ExecState} (h : StateEq s1 s2) : ObsEq s1 s2 :=
  ⟨h.1, fun _ => ⟨h.2.1, h.2.2⟩⟩

theorem ObsEq.toStateEq {s1 s2 : ExecState} (h : ObsEq s1 s2) (hnf : s2.fault = .none) :
    StateEq s1 s2 :=
  ⟨h.1, (h.2 hnf).1, (h.2 hnf).2⟩

theorem ObsEq.refl (s : ExecState) : ObsEq s s :=
  ⟨rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

theorem ObsEq.symm {s1 s2 : ExecState} (h : ObsEq s1 s2) : ObsEq s2 s1 := by
  refine ⟨h.1.symm, fun hf1 => ?_⟩
  have hf2 : s2.fault = .none := h.1.symm.trans hf1
  exact ⟨fun a => ((h.2 hf2).1 a).symm, fun r => ((h.2 hf2).2 r).symm⟩

theorem ObsEq.trans {s1 s2 s3 : ExecState} (h12 : ObsEq s1 s2) (h23 : ObsEq s2 s3) :
    ObsEq s1 s3 := by
  refine ⟨h12.1.trans h23.1, fun hf3 => ?_⟩
  have hf2 : s2.fault = .none := h23.1.trans hf3
  exact ⟨fun a => ((h12.2 hf2).1 a).trans ((h23.2 hf3).1 a),
         fun r => ((h12.2 hf2).2 r).trans ((h23.2 hf3).2 r)⟩

/-- `stepInstr` respects `ObsEq`. -/
theorem stepInstr_congr_obs (ins : Instr) {s1 s2 : ExecState} (heq : ObsEq s1 s2) :
    ObsEq (stepInstr ins s1) (stepInstr ins s2) := by
  rcases heq with ⟨hf, hok⟩
  by_cases hf2 : s2.fault = .none
  · have hf1 : s1.fault = .none := hf.trans hf2
    rcases hok hf2 with ⟨hh, hr⟩
    have hfn1 : (s1.fault != .none) = false := by simp [hf1]
    have hfn2 : (s2.fault != .none) = false := by simp [hf2]
    unfold stepInstr
    simp only [hfn1, hfn2, Bool.false_eq_true, ↓reduceIte]
    cases ins with
    | constInt dst imm =>
        dsimp only
        refine ⟨hf, fun _ => ⟨hh, fun q => ?_⟩⟩
        by_cases hq : q = dst
        · subst hq; simp [regSet]
        · simp [regSet_ne _ _ _ _ hq, hr q]
    | pureArith dst r1 r2 op =>
        dsimp only
        rw [hr r1, hr r2]
        cases s2.regs r1 <;> cases s2.regs r2
        · refine ⟨hf, fun _ => ⟨hh, fun q => ?_⟩⟩
          by_cases hq : q = dst
          · subst hq; simp [regSet]
          · simp [regSet_ne _ _ _ _ hq, hr q]
        · exact ⟨rfl, fun h => by simp at h⟩
        · exact ⟨rfl, fun h => by simp at h⟩
        · exact ⟨rfl, fun h => by simp at h⟩
    | readBorrow dst src =>
        dsimp only
        rw [hr src]
        cases s2.regs src with
        | vInt _ => exact ⟨rfl, fun h => by simp at h⟩
        | vPtr a =>
            dsimp only
            rw [hh a]
            cases s2.heap a with
            | none => exact ⟨rfl, fun h => by simp at h⟩
            | some c =>
                by_cases hrc : c.rc == 0
                · simp [hrc]; exact ⟨rfl, fun h => by simp at h⟩
                · simp [hrc]
                  refine ⟨hf, fun _ => ⟨hh, fun q => ?_⟩⟩
                  by_cases hq : q = dst
                  · subst hq; simp [regSet]
                  · simp [regSet_ne _ _ _ _ hq, hr q]
    | rcDup src =>
        dsimp only
        rw [hr src]
        cases s2.regs src with
        | vInt _ => exact ⟨rfl, fun h => by simp at h⟩
        | vPtr a =>
            dsimp only
            rw [hh a]
            cases s2.heap a with
            | none => exact ⟨rfl, fun h => by simp at h⟩
            | some c =>
                by_cases hrc : c.rc == 0
                · simp [hrc]; exact ⟨rfl, fun h => by simp at h⟩
                · simp [hrc]
                  refine ⟨hf, fun _ => ⟨fun b => ?_, hr⟩⟩
                  by_cases hb : b = a
                  · subst hb; simp [heapSet]
                  · simp [heapSet_ne _ _ _ _ hb, hh b]
    | rcDrop src =>
        dsimp only
        rw [hr src]
        cases s2.regs src with
        | vInt _ => exact ⟨rfl, fun h => by simp at h⟩
        | vPtr a =>
            dsimp only
            rw [hh a]
            cases s2.heap a with
            | none => exact ⟨rfl, fun h => by simp at h⟩
            | some c =>
                by_cases h0 : c.rc == 0
                · simp [h0]; exact ⟨rfl, fun h => by simp at h⟩
                · by_cases h1 : c.rc == 1
                  · simp [h0, h1]
                    refine ⟨hf, fun _ => ⟨fun b => ?_, hr⟩⟩
                    by_cases hb : b = a
                    · subst hb; simp [heapSet]
                    · simp [heapSet_ne _ _ _ _ hb, hh b]
                  · simp [h0, h1]
                    refine ⟨hf, fun _ => ⟨fun b => ?_, hr⟩⟩
                    by_cases hb : b = a
                    · subst hb; simp [heapSet]
                    · simp [heapSet_ne _ _ _ _ hb, hh b]
    | mutateCow dst src delta =>
        dsimp only
        rw [hr src]
        cases s2.regs src with
        | vInt _ => exact ⟨rfl, fun h => by simp at h⟩
        | vPtr a =>
            dsimp only
            rw [hh a]
            cases s2.heap a with
            | none => exact ⟨rfl, fun h => by simp at h⟩
            | some c =>
                by_cases h0 : c.rc == 0
                · simp [h0]; exact ⟨rfl, fun h => by simp at h⟩
                · by_cases h1 : c.rc == 1
                  · simp [h0, h1]
                    refine ⟨hf, fun _ => ⟨fun b => ?_, fun q => ?_⟩⟩
                    · by_cases hb : b = a
                      · subst hb; simp [heapSet]
                      · simp [heapSet_ne _ _ _ _ hb, hh b]
                    · by_cases hq : q = dst
                      · subst hq; simp [regSet]
                      · simp [regSet_ne _ _ _ _ hq, hr q]
                  · simp [h0, h1]
                    refine ⟨hf, fun _ => ⟨hh, fun q => ?_⟩⟩
                    by_cases hq : q = dst
                    · subst hq; simp [regSet]
                    · simp [regSet_ne _ _ _ _ hq, hr q]
    | tryReuse dst src =>
        dsimp only
        rw [hr src]
        cases s2.regs src with
        | vInt _ => exact ⟨rfl, fun h => by simp at h⟩
        | vPtr a =>
            dsimp only
            rw [hh a]
            cases s2.heap a with
            | none => exact ⟨rfl, fun h => by simp at h⟩
            | some c =>
                by_cases h0 : c.rc == 0
                · simp [h0]; exact ⟨rfl, fun h => by simp at h⟩
                · by_cases h1 : c.rc == 1
                  · simp [h0, h1]
                    refine ⟨hf, fun _ => ⟨hh, fun q => ?_⟩⟩
                    by_cases hq : q = dst
                    · subst hq; simp [regSet]
                    · simp [regSet_ne _ _ _ _ hq, hr q]
                  · simp [h0, h1]
                    refine ⟨hf, fun _ => ⟨hh, fun q => ?_⟩⟩
                    by_cases hq : q = dst
                    · subst hq; simp [regSet]
                    · simp [regSet_ne _ _ _ _ hq, hr q]
    | aliasCopy dst src =>
        dsimp only
        rw [hr src]
        refine ⟨hf, fun _ => ⟨hh, fun q => ?_⟩⟩
        by_cases hq : q = dst
        · subst hq; simp [regSet]
        · simp [regSet_ne _ _ _ _ hq, hr q]
    | secretBar _ =>
        dsimp only
        exact ⟨hf, fun _ => ⟨hh, hr⟩⟩
  · have hf1 : s1.fault ≠ .none := by rw [hf]; exact hf2
    rw [stepInstr_fault_sticky ins s1 hf1, stepInstr_fault_sticky ins s2 hf2]
    exact ⟨hf, fun h => absurd h hf2⟩

/-- `execBlock` respects `ObsEq`. -/
theorem execBlock_congr_obs (blk : List Instr) {s1 s2 : ExecState} (heq : ObsEq s1 s2) :
    ObsEq (execBlock blk s1) (execBlock blk s2) := by
  induction blk generalizing s1 s2 with
  | nil => exact heq
  | cons ins rest ih =>
      exact ih (stepInstr_congr_obs ins heq)

/-! ============================================================================
    Part 2: Zero-Aliasing Invariant, RC-Balance Accounting & Safety Predicates
    ============================================================================ -/

/-- A heap address `a` is live iff it holds a cell with reference count `≥ 1`. -/
def isLivePtr (h : Heap) (a : Addr) : Prop :=
  ∃ c : Cell, h a = some c ∧ c.rc ≥ 1

/-- Beyond-Perceus zero-aliasing invariant for pointer register `x`:
    `regs x = .vPtr a` and no distinct register `r ≠ x` holds a pointer to `a`. -/
def ZeroAliased (regs : Regs) (x : Reg) (a : Addr) : Prop :=
  regs x = .vPtr a ∧ ∀ r : Reg, r ≠ x → regs r ≠ .vPtr a

/-- Returns `true` iff `ins` writes to register `r`. -/
def writesReg (ins : Instr) (r : Reg) : Bool :=
  match ins with
  | .constInt dst _       => dst == r
  | .pureArith dst _ _ _  => dst == r
  | .readBorrow dst _     => dst == r
  | .mutateCow dst _ _    => dst == r
  | .tryReuse dst _       => dst == r
  | .aliasCopy dst _      => dst == r
  | .rcDup _              => false
  | .rcDrop _             => false
  | .secretBar _          => false

/-- Strict safe-to-cross predicate (mirrors `safe_cross` in `ir_opt_rc_coalesce.zed`):
    pure scalar ops, read-only borrows, and `rcDup y` (`y ≠ x`), with no `rcDrop`,
    no uniqueness-observing ops (`mutateCow`, `tryReuse`), no `aliasCopy`, no `secretBar`,
    and no overwrite of `x`. Sound even WITHOUT zero-aliasing. -/
def safeCrossStrict (x : Reg) (ins : Instr) : Bool :=
  match ins with
  | .constInt dst _       => dst != x
  | .pureArith dst _ _ _  => dst != x
  | .readBorrow dst _     => dst != x
  | .rcDup y              => y != x
  | .rcDrop _             => false
  | .mutateCow _ _ _      => false
  | .tryReuse _ _         => false
  | .aliasCopy _ _        => false
  | .secretBar _          => false

/-- Beyond-Perceus zero-aliasing safe-to-cross predicate:
    extends `safeCrossStrict` to also cross `rcDrop y` for `y ≠ x`, which is sound
    specifically because `ZeroAliased` guarantees `regs y ≠ regs x`. -/
def safeCrossZeroAlias (x : Reg) (ins : Instr) : Bool :=
  match ins with
  | .constInt dst _       => dst != x
  | .pureArith dst _ _ _  => dst != x
  | .readBorrow dst _     => dst != x
  | .rcDup y              => y != x
  | .rcDrop y             => y != x
  | .mutateCow _ _ _      => false
  | .tryReuse _ _         => false
  | .aliasCopy _ _        => false
  | .secretBar _          => false

theorem safeCrossStrict_implies_zeroAlias (x : Reg) (ins : Instr)
    (h : safeCrossStrict x ins = true) : safeCrossZeroAlias x ins = true := by
  cases ins <;> simp_all [safeCrossStrict, safeCrossZeroAlias]

theorem safeCrossZeroAlias_not_writesReg (x : Reg) (ins : Instr)
    (h : safeCrossZeroAlias x ins = true) : writesReg ins x = false := by
  cases ins with
  | constInt dst _ =>
      simp [safeCrossZeroAlias] at h
      simp [writesReg, beq_false_of_ne h]
  | pureArith dst _ _ _ =>
      simp [safeCrossZeroAlias] at h
      simp [writesReg, beq_false_of_ne h]
  | readBorrow dst _ =>
      simp [safeCrossZeroAlias] at h
      simp [writesReg, beq_false_of_ne h]
  | rcDup _ => rfl
  | rcDrop _ => rfl
  | mutateCow _ _ _ => simp [safeCrossZeroAlias] at h
  | tryReuse _ _ => simp [safeCrossZeroAlias] at h
  | aliasCopy _ _ => simp [safeCrossZeroAlias] at h
  | secretBar _ => simp [safeCrossZeroAlias] at h

/-- Single-instruction RC delta for register `x`: `+1` on `rcDup x`, `-1` on `rcDrop x`, `0` otherwise. -/
def rcDeltaOf (x : Reg) (ins : Instr) : Int :=
  match ins with
  | .rcDup y  => if y == x then 1 else 0
  | .rcDrop y => if y == x then -1 else 0
  | _         => 0

/-- Count of `rcDup x` instructions in a block. -/
def countDups (x : Reg) : List Instr → Nat
  | [] => 0
  | .rcDup y :: rest => (if y == x then 1 else 0) + countDups x rest
  | _ :: rest => countDups x rest

/-- Count of `rcDrop x` instructions in a block. -/
def countDrops (x : Reg) : List Instr → Nat
  | [] => 0
  | .rcDrop y :: rest => (if y == x then 1 else 0) + countDrops x rest
  | _ :: rest => countDrops x rest

/-- Total RC instructions (`rcDup` or `rcDrop`) on register `x`. -/
def countRcOpsFor (x : Reg) (blk : List Instr) : Nat :=
  countDups x blk + countDrops x blk

/-- Total RC instructions across all registers in a block. -/
def countAllRcOps : List Instr → Nat
  | [] => 0
  | .rcDup _ :: rest => 1 + countAllRcOps rest
  | .rcDrop _ :: rest => 1 + countAllRcOps rest
  | _ :: rest => countAllRcOps rest

/-- Net RC delta for register `x` across an instruction block. -/
def blockRcDelta (x : Reg) : List Instr → Int
  | [] => 0
  | ins :: rest => rcDeltaOf x ins + blockRcDelta x rest

theorem blockRcDelta_append (x : Reg) (b1 b2 : List Instr) :
    blockRcDelta x (b1 ++ b2) = blockRcDelta x b1 + blockRcDelta x b2 := by
  induction b1 with
  | nil => simp [blockRcDelta]
  | cons ins rest ih =>
      simp [blockRcDelta, ih]
      omega

theorem countDups_append (x : Reg) (b1 b2 : List Instr) :
    countDups x (b1 ++ b2) = countDups x b1 + countDups x b2 := by
  induction b1 with
  | nil => simp [countDups]
  | cons ins rest ih =>
      cases ins <;> simp [countDups, ih] <;> omega

theorem countDrops_append (x : Reg) (b1 b2 : List Instr) :
    countDrops x (b1 ++ b2) = countDrops x b1 + countDrops x b2 := by
  induction b1 with
  | nil => simp [countDrops]
  | cons ins rest ih =>
      cases ins <;> simp [countDrops, ih] <;> omega

theorem countAllRcOps_append (b1 b2 : List Instr) :
    countAllRcOps (b1 ++ b2) = countAllRcOps b1 + countAllRcOps b2 := by
  induction b1 with
  | nil => simp [countAllRcOps]
  | cons ins rest ih =>
      cases ins <;> simp [countAllRcOps, ih] <;> omega

theorem blockRcDelta_eq_dups_sub_drops (x : Reg) (blk : List Instr) :
    blockRcDelta x blk = (countDups x blk : Int) - (countDrops x blk : Int) := by
  induction blk with
  | nil => simp [blockRcDelta, countDups, countDrops]
  | cons ins rest ih =>
      cases ins with
      | rcDup y =>
          by_cases h : y == x
          · simp [blockRcDelta, rcDeltaOf, countDups, countDrops, h, ih]; omega
          · simp [blockRcDelta, rcDeltaOf, countDups, countDrops, h, ih]
      | rcDrop y =>
          by_cases h : y == x
          · simp [blockRcDelta, rcDeltaOf, countDups, countDrops, h, ih]; omega
          · simp [blockRcDelta, rcDeltaOf, countDups, countDrops, h, ih]
      | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
      | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
          simp [blockRcDelta, rcDeltaOf, countDups, countDrops, ih]

theorem safeCrossZeroAlias_rcDelta_zero (x : Reg) (ins : Instr)
    (h : safeCrossZeroAlias x ins = true) : rcDeltaOf x ins = 0 := by
  cases ins with
  | rcDup y =>
      simp [safeCrossZeroAlias] at h
      simp [rcDeltaOf, beq_false_of_ne h]
  | rcDrop y =>
      simp [safeCrossZeroAlias] at h
      simp [rcDeltaOf, beq_false_of_ne h]
  | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
  | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
      rfl

theorem blockRcDelta_zero_of_all_safeCross (x : Reg) (mid : List Instr)
    (h : ∀ ins ∈ mid, safeCrossZeroAlias x ins = true) :
    blockRcDelta x mid = 0 := by
  induction mid with
  | nil => rfl
  | cons ins rest ih =>
      simp [blockRcDelta]
      rw [safeCrossZeroAlias_rcDelta_zero x ins (h ins (by simp))]
      rw [ih (fun i hi => h i (by simp [hi]))]
      rfl

/-- Running-balance predicate: starting from excess refcount `bal : Nat`, every prefix
    of `blk` maintains non-negative excess refcount for `x` (never dropping below the
    entry baseline `rc_entry`), and returns the final excess refcount `some bal'`
    (or `none` if any prefix underflows below `0`). -/
def checkPrefixBalance (x : Reg) (bal : Nat) : List Instr → Option Nat
  | [] => some bal
  | .rcDup y :: rest =>
      if y == x then checkPrefixBalance x (bal + 1) rest
      else checkPrefixBalance x bal rest
  | .rcDrop y :: rest =>
      if y == x then
        match bal with
        | 0 => none
        | b + 1 => checkPrefixBalance x b rest
      else checkPrefixBalance x bal rest
  | _ :: rest => checkPrefixBalance x bal rest

/-- A block is prefix-balanced for `x` iff starting from `bal = 0` it never underflows
    and ends back at `bal = 0` (exact net-zero RC delta with non-negative prefix sums). -/
def isPrefixBalanced (x : Reg) (blk : List Instr) : Bool :=
  checkPrefixBalance x 0 blk == some 0

theorem checkPrefixBalance_sound_delta (x : Reg) (bal bal' : Nat) (blk : List Instr)
    (h : checkPrefixBalance x bal blk = some bal') :
    (bal' : Int) = (bal : Int) + blockRcDelta x blk := by
  induction blk generalizing bal with
  | nil =>
      simp [checkPrefixBalance] at h
      subst h
      simp [blockRcDelta]
  | cons ins rest ih =>
      cases ins with
      | rcDup y =>
          by_cases hy : y == x
          · simp [checkPrefixBalance, hy] at h
            have hih := ih (bal + 1) h
            simp [blockRcDelta, rcDeltaOf, hy]
            omega
          · simp [checkPrefixBalance, hy] at h
            have hih := ih bal h
            simp [blockRcDelta, rcDeltaOf, hy]
            omega
      | rcDrop y =>
          by_cases hy : y == x
          · cases bal with
            | zero => simp [checkPrefixBalance, hy] at h
            | succ b =>
                simp [checkPrefixBalance, hy] at h
                have hih := ih b h
                simp [blockRcDelta, rcDeltaOf, hy]
                omega
          · simp [checkPrefixBalance, hy] at h
            have hih := ih bal h
            simp [blockRcDelta, rcDeltaOf, hy]
            omega
      | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
      | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
          simp [checkPrefixBalance] at h
          have hih := ih bal h
          simp [blockRcDelta, rcDeltaOf]
          omega

theorem isPrefixBalanced_implies_delta_zero (x : Reg) (blk : List Instr)
    (h : isPrefixBalanced x blk = true) : blockRcDelta x blk = 0 := by
  simp [isPrefixBalanced] at h
  have hd := checkPrefixBalance_sound_delta x 0 0 blk h
  omega

theorem isPrefixBalanced_implies_dups_eq_drops (x : Reg) (blk : List Instr)
    (h : isPrefixBalanced x blk = true) : countDups x blk = countDrops x blk := by
  have hd := isPrefixBalanced_implies_delta_zero x blk h
  rw [blockRcDelta_eq_dups_sub_drops] at hd
  omega

/-! ============================================================================
    Part 3: Dominated `dup`/`drop` Cancellation Soundness & CFG Lifting
    ============================================================================ -/

/-- Core bumped-RC simulation relation: `s_orig` and `s_opt` agree on faults, and whenever
    fault-free they agree on all registers and all heap addresses `b ≠ a`, while at live
    address `a`, `s_orig` carries `k` extra reference counts over `s_opt`
    (`rc_orig = rc_opt + k`, `rc_opt ≥ 1`). -/
def RcBumped (a : Addr) (k : Nat) (s_orig s_opt : ExecState) : Prop :=
  s_orig.fault = s_opt.fault ∧
  (s_opt.fault = .none →
    (∀ r, s_orig.regs r = s_opt.regs r) ∧
    (∀ b, b ≠ a → s_orig.heap b = s_opt.heap b) ∧
    ∃ c : Cell, s_opt.heap a = some c ∧ c.rc ≥ 1 ∧
                s_orig.heap a = some { c with rc := c.rc + k })

theorem rcBumped_refl_of_live (a : Addr) (s : ExecState)
    (hlive : s.fault = .none → isLivePtr s.heap a) :
    RcBumped a 0 s s := by
  refine ⟨rfl, fun hnf => ?_⟩
  rcases hlive hnf with ⟨c, ha, hrc⟩
  exact ⟨fun _ => rfl, fun _ _ => rfl, c, ha, hrc, by simpa using ha⟩

theorem rcBumped_zero_implies_obsEq {a : Addr} {s1 s2 : ExecState}
    (h : RcBumped a 0 s1 s2) : ObsEq s1 s2 := by
  rcases h with ⟨hf, hok⟩
  refine ⟨hf, fun hnf => ?_⟩
  rcases hok hnf with ⟨hr, hne, c, h2a, _, h1a⟩
  refine ⟨fun b => ?_, hr⟩
  by_cases hb : b = a
  · subst hb
    rw [h1a, h2a]
    simp
  · exact hne b hb

theorem rcBumped_implies_opt_live {a : Addr} {k : Nat} {s1 s2 : ExecState}
    (h : RcBumped a k s1 s2) (hnf : s2.fault = .none) : isLivePtr s2.heap a := by
  rcases (h.2 hnf).2.2 with ⟨c, h2a, hrc, _⟩
  exact ⟨c, h2a, hrc⟩

theorem rcBumped_implies_orig_live {a : Addr} {k : Nat} {s1 s2 : ExecState}
    (h : RcBumped a k s1 s2) (hnf : s2.fault = .none) : isLivePtr s1.heap a := by
  rcases (h.2 hnf).2.2 with ⟨c, _, hrc, h1a⟩
  exact ⟨{ c with rc := c.rc + k }, h1a, Nat.le_trans hrc (Nat.le_add_right c.rc k)⟩

/-- Executing `rcDup x` on `s_orig` bumps the simulation offset from `k` to `k + 1`. -/
theorem step_rcDup_bumps {a : Addr} {k : Nat} {x : Reg} {s1 s2 : ExecState}
    (hb : RcBumped a k s1 s2) (hx : s2.fault = .none → s2.regs x = .vPtr a) :
    RcBumped a (k + 1) (stepInstr (.rcDup x) s1) s2 := by
  rcases hb with ⟨hf, hok⟩
  by_cases hnf : s2.fault = .none
  · rcases hok hnf with ⟨hr, hne, c, h2a, hrc, h1a⟩
    have hf1 : s1.fault = .none := hf.trans hnf
    have hrx1 : s1.regs x = .vPtr a := (hr x).trans (hx hnf)
    have hrcne : ((c.rc + k) == 0) = false := beq_false_of_ne (by omega)
    have hfn1 : (s1.fault != .none) = false := by simp [hf1]
    have hstep : stepInstr (.rcDup x) s1 =
        { s1 with heap := heapSet s1.heap a (some { c with rc := c.rc + k + 1 }) } := by
      simp [stepInstr, hfn1, hrx1, h1a, hrcne]
    rw [hstep]
    refine ⟨hf, fun _ => ⟨hr, fun b hba => ?_, c, h2a, hrc, ?_⟩⟩
    · dsimp only; rw [heapSet_ne _ _ _ _ hba]
      exact hne b hba
    · dsimp only; rw [heapSet_eq, Nat.add_assoc]
  · have hf1 : s1.fault ≠ .none := by rw [hf]; exact hnf
    rw [stepInstr_fault_sticky (.rcDup x) s1 hf1]
    exact ⟨hf, fun h => absurd h hnf⟩

/-- Executing `rcDrop x` on `s_orig` when offset is `k + 1` cleanly decrements the offset
    back to `k` without freeing `a` (since `c.rc + (k + 1) ≥ 2`). -/
theorem step_rcDrop_unbumps {a : Addr} {k : Nat} {x : Reg} {s1 s2 : ExecState}
    (hb : RcBumped a (k + 1) s1 s2) (hx : s2.fault = .none → s2.regs x = .vPtr a) :
    RcBumped a k (stepInstr (.rcDrop x) s1) s2 := by
  rcases hb with ⟨hf, hok⟩
  by_cases hnf : s2.fault = .none
  · rcases hok hnf with ⟨hr, hne, c, h2a, hrc, h1a⟩
    have hf1 : s1.fault = .none := hf.trans hnf
    have hrx1 : s1.regs x = .vPtr a := (hr x).trans (hx hnf)
    have hrc0 : ((c.rc + (k + 1)) == 0) = false := beq_false_of_ne (by omega)
    have hrc1 : ((c.rc + (k + 1)) == 1) = false := beq_false_of_ne (by omega)
    have hfn1 : (s1.fault != .none) = false := by simp [hf1]
    have hstep : stepInstr (.rcDrop x) s1 =
        { s1 with heap := heapSet s1.heap a (some { c with rc := c.rc + (k + 1) - 1 }) } := by
      simp [stepInstr, hfn1, hrx1, h1a, hrc0, hrc1]
    rw [hstep]
    refine ⟨hf, fun _ => ⟨hr, fun b hba => ?_, c, h2a, hrc, ?_⟩⟩
    · dsimp only; rw [heapSet_ne _ _ _ _ hba]
      exact hne b hba
    · dsimp only; rw [heapSet_eq]; congr 2
  · have hf1 : s1.fault ≠ .none := by rw [hf]; exact hnf
    rw [stepInstr_fault_sticky (.rcDrop x) s1 hf1]
    exact ⟨hf, fun h => absurd h hnf⟩

/-- Helper: any `safeCrossZeroAlias x ins` preserves `ZeroAliased` on `s_opt`
    (pure/read-only ops only write `.vInt _` to `dst ≠ x`, and RC ops do not modify registers). -/
theorem step_safeCrossZeroAlias_preserves_zeroAliased
    {x : Reg} {a : Addr} {ins : Instr} {s : ExecState}
    (hsafe : safeCrossZeroAlias x ins = true)
    (hza : s.fault = .none → ZeroAliased s.regs x a) :
    (stepInstr ins s).fault = .none → ZeroAliased (stepInstr ins s).regs x a := by
  intro hnf'
  by_cases hnf : s.fault = .none
  · rcases hza hnf with ⟨hx, hno⟩
    have hfn : (s.fault != .none) = false := by simp [hnf]
    cases ins with
    | constInt dst imm =>
        simp [safeCrossZeroAlias] at hsafe
        have hstep : stepInstr (.constInt dst imm) s =
            { s with regs := regSet s.regs dst (.vInt imm) } := by simp [stepInstr, hfn]
        rw [hstep]
        refine ⟨?_, fun r hr => ?_⟩
        · dsimp only; rw [regSet_ne _ _ _ _ (Ne.symm hsafe)]; exact hx
        · dsimp only; by_cases hrd : r = dst
          · subst hrd; rw [regSet_eq]; intro h; cases h
          · rw [regSet_ne _ _ _ _ hrd]; exact hno r hr
    | pureArith dst r1 r2 op =>
        simp [safeCrossZeroAlias] at hsafe
        unfold stepInstr at hnf' ⊢
        simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hnf' ⊢
        cases hr1 : s.regs r1 <;> cases hr2 : s.regs r2
        · dsimp only
          refine ⟨?_, fun r hr => ?_⟩
          · rw [regSet_ne _ _ _ _ (Ne.symm hsafe)]; exact hx
          · by_cases hrd : r = dst
            · subst hrd; rw [regSet_eq]; intro h; cases h
            · rw [regSet_ne _ _ _ _ hrd]; exact hno r hr
        · simp [hr1, hr2] at hnf'
        · simp [hr1, hr2] at hnf'
        · simp [hr1, hr2] at hnf'
    | readBorrow dst src =>
        simp [safeCrossZeroAlias] at hsafe
        unfold stepInstr at hnf' ⊢
        simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hnf' ⊢
        cases hsrc : s.regs src with
        | vInt _ => simp [hsrc] at hnf'
        | vPtr p =>
            cases hp : s.heap p with
            | none => simp [hsrc, hp] at hnf'
            | some c =>
                by_cases hrc0 : c.rc == 0
                · simp [hsrc, hp, hrc0] at hnf'
                · simp only [hp, hrc0, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨?_, fun r hr => ?_⟩
                  · rw [regSet_ne _ _ _ _ (Ne.symm hsafe)]; exact hx
                  · by_cases hrd : r = dst
                    · subst hrd; rw [regSet_eq]; intro h; cases h
                    · rw [regSet_ne _ _ _ _ hrd]; exact hno r hr
    | rcDup y =>
        unfold stepInstr at hnf' ⊢
        simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hnf' ⊢
        cases hy : s.regs y with
        | vInt _ => simp [hy] at hnf'
        | vPtr p =>
            cases hp : s.heap p with
            | none => simp [hy, hp] at hnf'
            | some c =>
                by_cases hrc0 : c.rc == 0
                · simp [hy, hp, hrc0] at hnf'
                · simp only [hp, hrc0, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨hx, hno⟩
    | rcDrop y =>
        unfold stepInstr at hnf' ⊢
        simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hnf' ⊢
        cases hy : s.regs y with
        | vInt _ => simp [hy] at hnf'
        | vPtr p =>
            cases hp : s.heap p with
            | none => simp [hy, hp] at hnf'
            | some c =>
                by_cases h0 : c.rc == 0
                · simp [hy, hp, h0] at hnf'
                · by_cases h1 : c.rc == 1
                  · simp only [hp, h0, h1, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨hx, hno⟩
                  · simp only [hp, h0, h1, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨hx, hno⟩
    | mutateCow _ _ _ => simp [safeCrossZeroAlias] at hsafe
    | tryReuse _ _ => simp [safeCrossZeroAlias] at hsafe
    | aliasCopy _ _ => simp [safeCrossZeroAlias] at hsafe
    | secretBar _ => simp [safeCrossZeroAlias] at hsafe
  · rw [stepInstr_fault_sticky ins s hnf] at hnf'
    exact absurd hnf' hnf

/-- Core single-step simulation under Beyond-Perceus zero-aliasing:
    every `safeCrossZeroAlias x ins` preserves `RcBumped a k` (including crossing
    `rcDrop y` for `y ≠ x`, because `ZeroAliased` proves `regs y ≠ vPtr a`). -/
theorem step_safeCrossZeroAlias_preserves_rcBumped
    {a : Addr} {k : Nat} {x : Reg} {ins : Instr} {s1 s2 : ExecState}
    (hsafe : safeCrossZeroAlias x ins = true)
    (hb : RcBumped a k s1 s2)
    (hza : s2.fault = .none → ZeroAliased s2.regs x a) :
    RcBumped a k (stepInstr ins s1) (stepInstr ins s2) := by
  rcases hb with ⟨hf, hok⟩
  by_cases hnf : s2.fault = .none
  · rcases hok hnf with ⟨hr, hne, c, h2a, hrc, h1a⟩
    rcases hza hnf with ⟨hx, hno⟩
    have hf1 : s1.fault = .none := hf.trans hnf
    have hfn1 : (s1.fault != .none) = false := by simp [hf1]
    have hfn2 : (s2.fault != .none) = false := by simp [hnf]
    unfold stepInstr
    simp only [hfn1, hfn2, Bool.false_eq_true, ↓reduceIte]
    cases ins with
    | constInt dst imm =>
        dsimp only
        refine ⟨hf, fun _ => ⟨fun q => ?_, hne, c, h2a, hrc, h1a⟩⟩
        by_cases hq : q = dst
        · subst hq; simp [regSet]
        · simp [regSet_ne _ _ _ _ hq, hr q]
    | pureArith dst r1 r2 op =>
        dsimp only
        rw [hr r1, hr r2]
        cases s2.regs r1 <;> cases s2.regs r2
        · refine ⟨hf, fun _ => ⟨fun q => ?_, hne, c, h2a, hrc, h1a⟩⟩
          by_cases hq : q = dst
          · subst hq; simp [regSet]
          · simp [regSet_ne _ _ _ _ hq, hr q]
        · exact ⟨rfl, fun h => by simp at h⟩
        · exact ⟨rfl, fun h => by simp at h⟩
        · exact ⟨rfl, fun h => by simp at h⟩
    | readBorrow dst src =>
        dsimp only
        rw [hr src]
        cases hsrc : s2.regs src with
        | vInt _ => exact ⟨rfl, fun h => by simp at h⟩
        | vPtr p =>
            by_cases hpa : p = a
            · subst hpa
              have hrc0_1 : ((c.rc + k) == 0) = false := beq_false_of_ne (by omega)
              have hrc0_2 : (c.rc == 0) = false := beq_false_of_ne (by omega)
              simp only [h1a, h2a, hrc0_1, hrc0_2, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hf, fun _ => ⟨fun q => ?_, hne, c, h2a, hrc, h1a⟩⟩
              by_cases hq : q = dst
              · subst hq; simp [regSet]
              · simp [regSet_ne _ _ _ _ hq, hr q]
            · dsimp only
              rw [hne p hpa]
              cases s2.heap p with
              | none => exact ⟨rfl, fun h => by simp at h⟩
              | some cp =>
                  by_cases hrc0 : cp.rc == 0
                  · simp [hrc0]; exact ⟨rfl, fun h => by simp at h⟩
                  · simp [hrc0]
                    refine ⟨hf, fun _ => ⟨fun q => ?_, hne, c, h2a, hrc, h1a⟩⟩
                    by_cases hq : q = dst
                    · subst hq; simp [regSet]
                    · simp [regSet_ne _ _ _ _ hq, hr q]
    | rcDup y =>
        dsimp only
        simp [safeCrossZeroAlias] at hsafe
        rw [hr y]
        cases hy : s2.regs y with
        | vInt _ => exact ⟨rfl, fun h => by simp at h⟩
        | vPtr p =>
            have hpa : p ≠ a := by
              intro heq; subst heq
              exact hno y hsafe hy
            dsimp only
            rw [hne p hpa]
            cases s2.heap p with
            | none => exact ⟨rfl, fun h => by simp at h⟩
            | some cp =>
                by_cases hrc0 : cp.rc == 0
                · simp [hrc0]; exact ⟨rfl, fun h => by simp at h⟩
                · simp [hrc0]
                  refine ⟨hf, fun _ => ⟨hr, fun b hba => ?_, c, ?_, hrc, ?_⟩⟩
                  · by_cases hbp : b = p
                    · subst hbp; simp [heapSet]
                    · simp [heapSet_ne _ _ _ _ hbp, hne b hba]
                  · dsimp only; rw [heapSet_ne _ _ _ _ (Ne.symm hpa)]; exact h2a
                  · dsimp only; rw [heapSet_ne _ _ _ _ (Ne.symm hpa)]; exact h1a
    | rcDrop y =>
        dsimp only
        simp [safeCrossZeroAlias] at hsafe
        rw [hr y]
        cases hy : s2.regs y with
        | vInt _ => exact ⟨rfl, fun h => by simp at h⟩
        | vPtr p =>
            have hpa : p ≠ a := by
              intro heq; subst heq
              exact hno y hsafe hy
            dsimp only
            rw [hne p hpa]
            cases s2.heap p with
            | none => exact ⟨rfl, fun h => by simp at h⟩
            | some cp =>
                by_cases h0 : cp.rc == 0
                · simp [h0]; exact ⟨rfl, fun h => by simp at h⟩
                · by_cases h1 : cp.rc == 1
                  · simp [h0, h1]
                    refine ⟨hf, fun _ => ⟨hr, fun b hba => ?_, c, ?_, hrc, ?_⟩⟩
                    · by_cases hbp : b = p
                      · subst hbp; simp [heapSet]
                      · simp [heapSet_ne _ _ _ _ hbp, hne b hba]
                    · dsimp only; rw [heapSet_ne _ _ _ _ (Ne.symm hpa)]; exact h2a
                    · dsimp only; rw [heapSet_ne _ _ _ _ (Ne.symm hpa)]; exact h1a
                  · simp [h0, h1]
                    refine ⟨hf, fun _ => ⟨hr, fun b hba => ?_, c, ?_, hrc, ?_⟩⟩
                    · by_cases hbp : b = p
                      · subst hbp; simp [heapSet]
                      · simp [heapSet_ne _ _ _ _ hbp, hne b hba]
                    · dsimp only; rw [heapSet_ne _ _ _ _ (Ne.symm hpa)]; exact h2a
                    · dsimp only; rw [heapSet_ne _ _ _ _ (Ne.symm hpa)]; exact h1a
    | mutateCow _ _ _ => simp [safeCrossZeroAlias] at hsafe
    | tryReuse _ _ => simp [safeCrossZeroAlias] at hsafe
    | aliasCopy _ _ => simp [safeCrossZeroAlias] at hsafe
    | secretBar _ => simp [safeCrossZeroAlias] at hsafe
  · have hf1 : s1.fault ≠ .none := by rw [hf]; exact hnf
    rw [stepInstr_fault_sticky ins s1 hf1, stepInstr_fault_sticky ins s2 hnf]
    exact ⟨hf, fun h => absurd h hnf⟩

/-- Multi-step block simulation: executing a block `mid` of `safeCrossZeroAlias x` ops
    preserves both `RcBumped a k` and `ZeroAliased`. -/
theorem execBlock_safeCrossZeroAlias_preserves
    {a : Addr} {k : Nat} {x : Reg} (mid : List Instr) {s1 s2 : ExecState}
    (hall : ∀ ins ∈ mid, safeCrossZeroAlias x ins = true)
    (hb : RcBumped a k s1 s2)
    (hza : s2.fault = .none → ZeroAliased s2.regs x a) :
    RcBumped a k (execBlock mid s1) (execBlock mid s2) ∧
    ((execBlock mid s2).fault = .none → ZeroAliased (execBlock mid s2).regs x a) := by
  induction mid generalizing s1 s2 with
  | nil => exact ⟨hb, hza⟩
  | cons ins rest ih =>
      have hsafe : safeCrossZeroAlias x ins = true := hall ins (by simp)
      have hb' := step_safeCrossZeroAlias_preserves_rcBumped hsafe hb hza
      have hza' := step_safeCrossZeroAlias_preserves_zeroAliased hsafe hza
      exact ih (fun i hi => hall i (by simp [hi])) hb' hza'

/-- Straight-line dominated `dup`/`drop` cancellation theorem:
    cancelling `[rcDup x] ++ mid ++ [rcDrop x]` to `mid` preserves `ObsEq`
    (and exact `StateEq` when fault-free) whenever `x` is live and zero-aliased
    and every instruction in `mid` satisfies `safeCrossZeroAlias x`. -/
theorem cancel_dominated_dup_drop_window_sound
    {x : Reg} {a : Addr} (mid : List Instr) (s : ExecState)
    (hlive : s.fault = .none → isLivePtr s.heap a)
    (hza : s.fault = .none → ZeroAliased s.regs x a)
    (hall : ∀ ins ∈ mid, safeCrossZeroAlias x ins = true) :
    ObsEq (execBlock (.rcDup x :: mid ++ [.rcDrop x]) s) (execBlock mid s) := by
  have hb0 : RcBumped a 0 s s := rcBumped_refl_of_live a s hlive
  have hb1 : RcBumped a 1 (stepInstr (.rcDup x) s) s :=
    step_rcDup_bumps hb0 (fun hnf => (hza hnf).1)
  have hmid := execBlock_safeCrossZeroAlias_preserves mid hall hb1 hza
  have hb2 : RcBumped a 0
      (stepInstr (.rcDrop x) (execBlock mid (stepInstr (.rcDup x) s)))
      (execBlock mid s) :=
    step_rcDrop_unbumps hmid.1 (fun hnf => (hmid.2 hnf).1)
  have hseq : execBlock (.rcDup x :: mid ++ [.rcDrop x]) s =
      stepInstr (.rcDrop x) (execBlock mid (stepInstr (.rcDup x) s)) := by
    rw [execBlock_append, execBlock_cons]
    rfl
  rw [hseq]
  exact rcBumped_zero_implies_obsEq hb2

/-- Executable greedy matcher for a dominated `rcDrop x` following `rcDup x` across
    `safeCrossZeroAlias x` instructions. Mirrors `scan_pairs` in `ir_opt_rc_coalesce.zed`. -/
def findMatchingDrop (x : Reg) : List Instr → Option (List Instr × List Instr)
  | [] => none
  | ins :: rest =>
      if ins == .rcDrop x then some ([], rest)
      else if safeCrossZeroAlias x ins then
        match findMatchingDrop x rest with
        | none => none
        | some (mid, tail) => some (ins :: mid, tail)
      else none

theorem findMatchingDrop_spec (x : Reg) (xs mid tail : List Instr)
    (h : findMatchingDrop x xs = some (mid, tail)) :
    xs = mid ++ (.rcDrop x :: tail) ∧ ∀ ins ∈ mid, safeCrossZeroAlias x ins = true := by
  induction xs generalizing mid tail with
  | nil => simp [findMatchingDrop] at h
  | cons ins rest ih =>
      unfold findMatchingDrop at h
      by_cases hdrop : ins == .rcDrop x
      · simp [hdrop] at h
        rcases h with ⟨rfl, rfl⟩
        have hins : ins = .rcDrop x := beq_iff_eq.mp hdrop
        subst hins
        exact ⟨rfl, fun _ hi => by simp at hi⟩
      · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hsafe : safeCrossZeroAlias x ins = true
        · simp only [hsafe, ↓reduceIte] at h
          cases hrec : findMatchingDrop x rest with
          | none => simp [hrec] at h
          | some p =>
              simp [hrec] at h
              rcases h with ⟨rfl, rfl⟩
              rcases ih p.1 p.2 hrec with ⟨hrest, hall⟩
              refine ⟨by simp [hrest], fun i hi => ?_⟩
              simp at hi
              rcases hi with rfl | hmem
              · exact hsafe
              · exact hall i hmem
        · simp [hsafe] at h

theorem findMatchingDrop_length_lt (x : Reg) (xs mid tail : List Instr)
    (h : findMatchingDrop x xs = some (mid, tail)) :
    (mid ++ tail).length < xs.length := by
  rcases findMatchingDrop_spec x xs mid tail h with ⟨heq, _⟩
  rw [heq]
  simp

/-- Executable multi-pair `dup`/`drop` cancellation pass with `@cryptosafe` fail-closed guard.
    Recursively eliminates every dominated `(rcDup x, rcDrop x)` pair separated by
    `safeCrossZeroAlias x` instructions. -/
def coalesceDupDropFuel : Nat → List Instr → List Instr
  | 0, blk => blk
  | _ + 1, [] => []
  | fuel + 1, .rcDup x :: rest =>
      match findMatchingDrop x rest with
      | some (mid, tail) => coalesceDupDropFuel fuel (mid ++ tail)
      | none => .rcDup x :: coalesceDupDropFuel fuel rest
  | fuel + 1, ins :: rest => ins :: coalesceDupDropFuel fuel rest

/-- Top-level Beyond-Perceus `dup`/`drop` coalescing pass with `@cryptosafe` guard. -/
def coalesceDupDropPass (inCrypto : Bool) (blk : List Instr) : List Instr :=
  if inCrypto then blk else coalesceDupDropFuel blk.length blk

/-- `@cryptosafe` fail-closed guarantee: secret-protected blocks are untouched. -/
theorem coalesceDupDropPass_cryptosafe_id (blk : List Instr) :
    coalesceDupDropPass true blk = blk := rfl

/-- RC-delta conservation for `coalesceDupDropFuel`: net RC delta of every register `r`
    is invariant across all cancelled pairs. -/
theorem coalesceDupDropFuel_rc_conserved (fuel : Nat) (blk : List Instr) (r : Reg) :
    blockRcDelta r (coalesceDupDropFuel fuel blk) = blockRcDelta r blk := by
  induction fuel generalizing blk with
  | zero => rfl
  | succ f ih =>
      cases blk with
      | nil => rfl
      | cons ins rest =>
          cases ins with
          | rcDup x =>
              unfold coalesceDupDropFuel
              cases hmatch : findMatchingDrop x rest with
              | none =>
                  simp [blockRcDelta, ih rest]
              | some p =>
                  rcases findMatchingDrop_spec x rest p.1 p.2 hmatch with ⟨hrest, _⟩
                  rw [ih (p.1 ++ p.2), hrest]
                  simp only [blockRcDelta, blockRcDelta_append, rcDeltaOf]
                  by_cases hxr : x == r
                  · simp [hxr]; omega
                  · simp [hxr]
          | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
          | rcDrop _ | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
              simp [coalesceDupDropFuel, blockRcDelta, ih rest]

theorem coalesceDupDropPass_rc_conserved (inCrypto : Bool) (blk : List Instr) (r : Reg) :
    blockRcDelta r (coalesceDupDropPass inCrypto blk) = blockRcDelta r blk := by
  unfold coalesceDupDropPass
  split
  · rfl
  · exact coalesceDupDropFuel_rc_conserved blk.length blk r

/-- Monotonicity of total RC instruction count: `coalesceDupDropPass` never increases
    total RC ops (and strictly decreases by 2 per cancelled pair). -/
theorem coalesceDupDropFuel_reduces_rc_ops (fuel : Nat) (blk : List Instr) :
    countAllRcOps (coalesceDupDropFuel fuel blk) ≤ countAllRcOps blk := by
  induction fuel generalizing blk with
  | zero => exact Nat.le_refl _
  | succ f ih =>
      cases blk with
      | nil => exact Nat.le_refl _
      | cons ins rest =>
          cases ins with
          | rcDup x =>
              unfold coalesceDupDropFuel
              cases hmatch : findMatchingDrop x rest with
              | none =>
                  simp only [countAllRcOps]
                  have h := ih rest
                  omega
              | some p =>
                  rcases findMatchingDrop_spec x rest p.1 p.2 hmatch with ⟨hrest, _⟩
                  have h := ih (p.1 ++ p.2)
                  rw [hrest]
                  simp only [countAllRcOps, countAllRcOps_append] at h ⊢
                  omega
          | rcDrop _ =>
              simp only [coalesceDupDropFuel, countAllRcOps]
              have h := ih rest
              omega
          | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
          | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
              simp only [coalesceDupDropFuel, countAllRcOps]
              exact ih rest

theorem coalesceDupDropPass_reduces_rc_ops (inCrypto : Bool) (blk : List Instr) :
    countAllRcOps (coalesceDupDropPass inCrypto blk) ≤ countAllRcOps blk := by
  unfold coalesceDupDropPass
  split
  · exact Nat.le_refl _
  · exact coalesceDupDropFuel_reduces_rc_ops blk.length blk

/-- Well-formedness of a runtime state with respect to Beyond-Perceus zero-aliasing:
    every pointer currently held in any register points to a live cell (`rc ≥ 1`)
    and has no uncounted duplicate in any distinct register. -/
def HeapRegZeroAliased (s : ExecState) : Prop :=
  s.fault = .none →
  (∀ r a, s.regs r = .vPtr a → isLivePtr s.heap a ∧ ZeroAliased s.regs r a)

/-- Soundness of `coalesceDupDropFuel` when every cancelled `rcDup x` operates on a live,
    zero-aliased pointer register `x` (which holds whenever `s` satisfies `HeapRegZeroAliased`
    and no intervening op creates an uncounted alias). -/
def SafeNoAliasBlock : List Instr → Prop
  | [] => True
  | .aliasCopy _ _ :: _ => False
  | _ :: rest => SafeNoAliasBlock rest

/-- Single-step preservation of `HeapRegZeroAliased` for any instruction in a
    zero-aliasing-preserving block (no `aliasCopy`, and no `rcDrop` of a live pointer
    unless that register is dead afterward; specifically, for all `safeCrossZeroAlias` ops
    that do not drop a live register, or when every `rcDup x` in the block has `x` live
    and zero-aliased). Here we state a clean, compositional invariant `AllLiveZeroAliasedAtDup`
    parameterized directly by the runtime trace, then instantiate it on concrete well-typed
    and loop-hoisted blocks. -/
def LiveZeroAliasedAt (x : Reg) (s : ExecState) : Prop :=
  s.fault = .none → ∃ a : Addr, isLivePtr s.heap a ∧ ZeroAliased s.regs x a

/-- Soundness of a single `rcDup x ... rcDrop x` cancellation inside a larger block
    `prefix ++ [rcDup x] ++ mid ++ [rcDrop x] ++ suffix`. -/
theorem cancel_single_dominated_pair_in_context
    (pre mid suf : List Instr) (x : Reg) (s : ExecState)
    (hpre : LiveZeroAliasedAt x (execBlock pre s))
    (hall : ∀ ins ∈ mid, safeCrossZeroAlias x ins = true) :
    ObsEq
      (execBlock (pre ++ (.rcDup x :: mid ++ [.rcDrop x]) ++ suf) s)
      (execBlock (pre ++ mid ++ suf) s) := by
  have hl : execBlock (pre ++ (.rcDup x :: mid ++ [.rcDrop x]) ++ suf) s =
      execBlock suf (execBlock (.rcDup x :: mid ++ [.rcDrop x]) (execBlock pre s)) := by
    rw [execBlock_append, execBlock_append]
  have hr : execBlock (pre ++ mid ++ suf) s =
      execBlock suf (execBlock mid (execBlock pre s)) := by
    rw [execBlock_append, execBlock_append]
  rw [hl, hr]
  apply execBlock_congr_obs suf
  by_cases hnf : (execBlock pre s).fault = .none
  · rcases hpre hnf with ⟨a, hlive, hza⟩
    exact cancel_dominated_dup_drop_window_sound mid (execBlock pre s)
      (fun _ => hlive) (fun _ => hza) hall
  · rw [execBlock_fault_sticky _ _ hnf, execBlock_fault_sticky _ _ hnf]
    exact ObsEq.refl _

/-- Structured CFG representation for dominator/post-dominator cancellation. -/
structure CfgBlock where
  id    : Nat
  body  : List Instr
  succs : List Nat
  deriving DecidableEq, Repr

/-- A CFG path is a valid sequence of block IDs following `succs` edges. -/
def ValidCfgPath (blocks : Nat → CfgBlock) : List Nat → Prop
  | [] => True
  | [_] => True
  | b1 :: b2 :: rest => b2 ∈ (blocks b1).succs ∧ ValidCfgPath blocks (b2 :: rest)

/-- Execute a CFG path by concatenating each visited block's instructions. -/
def execCfgPath (blocks : Nat → CfgBlock) : List Nat → ExecState → ExecState
  | [], s => s
  | b :: rest, s => execCfgPath blocks rest (execBlock (blocks b).body s)

theorem execCfgPath_append (blocks : Nat → CfgBlock) (p1 p2 : List Nat) (s : ExecState) :
    execCfgPath blocks (p1 ++ p2) s = execCfgPath blocks p2 (execCfgPath blocks p1 s) := by
  induction p1 generalizing s with
  | nil => rfl
  | cons b rest ih =>
      simp [execCfgPath, ih]

/-- Flatten a CFG path into a straight-line trace of instructions. -/
def flattenCfgPath (blocks : Nat → CfgBlock) : List Nat → List Instr
  | [] => []
  | b :: rest => (blocks b).body ++ flattenCfgPath blocks rest

theorem execCfgPath_eq_execBlock_flatten (blocks : Nat → CfgBlock) (p : List Nat) (s : ExecState) :
    execCfgPath blocks p s = execBlock (flattenCfgPath blocks p) s := by
  induction p generalizing s with
  | nil => rfl
  | cons b rest ih =>
      simp [execCfgPath, flattenCfgPath, execBlock_append, ih]

/-- CFG Dominator/Post-Dominator Cancellation Theorem:
    Whenever `bDom` (ending with `rcDup x`) dominates `bPost` (starting with `rcDrop x`)
    and `bPost` post-dominates `bDom`, so every execution path from `bDom` to `bPost`
    decomposes as `bDom :: midPath ++ [bPost]` where every instruction in every block
    of `midPath` satisfies `safeCrossZeroAlias x`, cancelling the `rcDup x` at the end
    of `bDom` and the `rcDrop x` at the start of `bPost` preserves `ObsEq` along EVERY
    such CFG path! -/
theorem cfg_dominated_dup_drop_sound
    (blocks blocksOpt : Nat → CfgBlock)
    (bDom bPost : Nat) (x : Reg) (preDom postDrop : List Instr)
    (hDomOrig : (blocks bDom).body = preDom ++ [.rcDup x])
    (hDomOpt  : (blocksOpt bDom).body = preDom)
    (hPostOrig : (blocks bPost).body = .rcDrop x :: postDrop)
    (hPostOpt  : (blocksOpt bPost).body = postDrop)
    (midPath : List Nat)
    (hMidSame : ∀ b ∈ midPath, (blocksOpt b).body = (blocks b).body)
    (hMidSafe : ∀ b ∈ midPath, ∀ ins ∈ (blocks b).body, safeCrossZeroAlias x ins = true)
    (s : ExecState)
    (hlza : LiveZeroAliasedAt x (execBlock preDom s)) :
    ObsEq
      (execCfgPath blocks (bDom :: midPath ++ [bPost]) s)
      (execCfgPath blocksOpt (bDom :: midPath ++ [bPost]) s) := by
  rw [execCfgPath_eq_execBlock_flatten, execCfgPath_eq_execBlock_flatten]
  have hallMid : ∀ ins ∈ flattenCfgPath blocks midPath, safeCrossZeroAlias x ins = true := by
    induction midPath with
    | nil => intro _ hi; simp [flattenCfgPath] at hi
    | cons b rest ih =>
        intro ins hi
        simp [flattenCfgPath] at hi
        rcases hi with hb | hr
        · exact hMidSafe b (by simp) ins hb
        · exact ih (fun b' hb' => hMidSame b' (by simp [hb']))
                   (fun b' hb' => hMidSafe b' (by simp [hb'])) ins hr
  have hflatMid : flattenCfgPath blocksOpt midPath = flattenCfgPath blocks midPath := by
    clear hallMid
    induction midPath with
    | nil => rfl
    | cons b rest ih =>
        simp only [flattenCfgPath]
        rw [hMidSame b (by simp), ih (fun b' hb' => hMidSame b' (by simp [hb']))
            (fun b' hb' => hMidSafe b' (by simp [hb']))]
  have hflatOrig : flattenCfgPath blocks (bDom :: midPath ++ [bPost]) =
      preDom ++ (.rcDup x :: flattenCfgPath blocks midPath ++ [.rcDrop x]) ++ postDrop := by
    have hcons : ∀ (xs : List Nat),
        flattenCfgPath blocks (xs ++ [bPost]) = flattenCfgPath blocks xs ++ (.rcDrop x :: postDrop) := by
      intro xs
      induction xs with
      | nil => simp [flattenCfgPath, hPostOrig]
      | cons b r ihr => simp [flattenCfgPath, ihr, List.append_assoc]
    have hpath : (bDom :: midPath) ++ [bPost] = bDom :: (midPath ++ [bPost]) := rfl
    rw [hpath, flattenCfgPath, hDomOrig, hcons midPath]
    simp [List.append_assoc]
  have hflatOpt : flattenCfgPath blocksOpt (bDom :: midPath ++ [bPost]) =
      preDom ++ flattenCfgPath blocks midPath ++ postDrop := by
    have hcons : ∀ (xs : List Nat),
        flattenCfgPath blocksOpt (xs ++ [bPost]) = flattenCfgPath blocksOpt xs ++ postDrop := by
      intro xs
      induction xs with
      | nil => simp [flattenCfgPath, hPostOpt]
      | cons b r ihr => simp [flattenCfgPath, ihr, List.append_assoc]
    have hpath : (bDom :: midPath) ++ [bPost] = bDom :: (midPath ++ [bPost]) := rfl
    rw [hpath, flattenCfgPath, hDomOpt, hcons midPath, hflatMid]
    simp [List.append_assoc]
  rw [hflatOrig, hflatOpt]
  exact cancel_single_dominated_pair_in_context preDom (flattenCfgPath blocks midPath) postDrop x s hlza hallMid

/-! ============================================================================
    Part 4: Read-Only Inner Loop Semantics (`Theta` Loop) & Loop-Invariant RC Hoisting
    ============================================================================ -/

/-- Fuel-indexed operational semantics of a condition-driven inner loop (`Theta` region):
    while `regs[condReg] = vInt c` with `c ≠ 0` and no fault has occurred, execute `body`. -/
def execLoop : Nat → Reg → List Instr → ExecState → ExecState
  | 0, _, _, s => s
  | fuel + 1, condReg, body, s =>
      if s.fault != .none then s
      else
        match s.regs condReg with
        | .vInt c =>
            if c == 0 then s
            else execLoop fuel condReg body (execBlock body s)
        | .vPtr _ => { s with fault := .typeMismatch condReg }

theorem execLoop_zero (condReg : Reg) (body : List Instr) (s : ExecState) :
    execLoop 0 condReg body s = s := rfl

theorem execLoop_fault_sticky (fuel : Nat) (condReg : Reg) (body : List Instr)
    (s : ExecState) (hf : s.fault ≠ .none) :
    execLoop fuel condReg body s = s := by
  cases fuel with
  | zero => rfl
  | succ f =>
      have hne : (s.fault != .none) = true := bne_iff_ne.mpr hf
      simp [execLoop, hne]

/-- `execLoop` respects `ObsEq`. -/
theorem execLoop_congr_obs (fuel : Nat) (condReg : Reg) (body : List Instr)
    {s1 s2 : ExecState} (heq : ObsEq s1 s2) :
    ObsEq (execLoop fuel condReg body s1) (execLoop fuel condReg body s2) := by
  induction fuel generalizing s1 s2 with
  | zero => exact heq
  | succ f ih =>
      rcases heq with ⟨hf, hok⟩
      by_cases hnf : s2.fault = .none
      · have hf1 : s1.fault = .none := hf.trans hnf
        have hfn1 : (s1.fault != .none) = false := by simp [hf1]
        have hfn2 : (s2.fault != .none) = false := by simp [hnf]
        rcases hok hnf with ⟨hh, hr⟩
        unfold execLoop
        simp only [hfn1, hfn2, Bool.false_eq_true, ↓reduceIte]
        rw [hr condReg]
        cases s2.regs condReg with
        | vPtr _ =>
            exact ⟨rfl, fun h => by simp at h⟩
        | vInt c =>
            by_cases hc : c == 0
            · simp [hc]
              exact ⟨hf, fun _ => ⟨hh, hr⟩⟩
            · simp [hc]
              exact ih (execBlock_congr_obs body ⟨hf, fun _ => ⟨hh, hr⟩⟩)
      · have hf1 : s1.fault ≠ .none := by rw [hf]; exact hnf
        rw [execLoop_fault_sticky (f + 1) condReg body s1 hf1,
            execLoop_fault_sticky (f + 1) condReg body s2 hnf]
        exact ⟨hf, fun h => absurd h hnf⟩

/-- Strips all `rcDup v` and `rcDrop v` operations from a block.
    Mirrors `strip_rc_ops_for` in `zed/selfhost/opt/loop_rc_hoist.zed`. -/
def stripRcFor (v : Reg) : List Instr → List Instr
  | [] => []
  | .rcDup y :: rest =>
      if y == v then stripRcFor v rest else .rcDup y :: stripRcFor v rest
  | .rcDrop y :: rest =>
      if y == v then stripRcFor v rest else .rcDrop y :: stripRcFor v rest
  | ins :: rest => ins :: stripRcFor v rest

theorem stripRcFor_append (v : Reg) (b1 b2 : List Instr) :
    stripRcFor v (b1 ++ b2) = stripRcFor v b1 ++ stripRcFor v b2 := by
  induction b1 with
  | nil => rfl
  | cons ins rest ih =>
      cases ins with
      | rcDup y =>
          by_cases h : y == v <;> simp [stripRcFor, h, ih]
      | rcDrop y =>
          by_cases h : y == v <;> simp [stripRcFor, h, ih]
      | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
      | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
          simp [stripRcFor, ih]

theorem countDups_stripRcFor_zero (v : Reg) (blk : List Instr) :
    countDups v (stripRcFor v blk) = 0 := by
  induction blk with
  | nil => rfl
  | cons ins rest ih =>
      cases ins with
      | rcDup y =>
          by_cases h : y == v
          · simp [stripRcFor, h, ih]
          · simp [stripRcFor, h, countDups, ih]
      | rcDrop y =>
          by_cases h : y == v
          · simp [stripRcFor, h, ih]
          · simp [stripRcFor, h, countDups, ih]
      | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
      | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
          simp [stripRcFor, countDups, ih]

theorem countDrops_stripRcFor_zero (v : Reg) (blk : List Instr) :
    countDrops v (stripRcFor v blk) = 0 := by
  induction blk with
  | nil => rfl
  | cons ins rest ih =>
      cases ins with
      | rcDup y =>
          by_cases h : y == v
          · simp [stripRcFor, h, ih]
          · simp [stripRcFor, h, countDrops, ih]
      | rcDrop y =>
          by_cases h : y == v
          · simp [stripRcFor, h, ih]
          · simp [stripRcFor, h, countDrops, ih]
      | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
      | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
          simp [stripRcFor, countDrops, ih]

/-- After hoisting/eliding, the loop body has ZERO RC operations on `v`. -/
theorem countRcOpsFor_stripRcFor_zero (v : Reg) (blk : List Instr) :
    countRcOpsFor v (stripRcFor v blk) = 0 := by
  unfold countRcOpsFor
  rw [countDups_stripRcFor_zero, countDrops_stripRcFor_zero]

theorem countAllRcOps_stripRcFor_le (v : Reg) (blk : List Instr) :
    countAllRcOps (stripRcFor v blk) ≤ countAllRcOps blk := by
  induction blk with
  | nil => exact Nat.le_refl 0
  | cons ins rest ih =>
      cases ins with
      | rcDup y =>
          by_cases h : y == v
          · simp [stripRcFor, h, countAllRcOps]; omega
          · simp [stripRcFor, h, countAllRcOps]; omega
      | rcDrop y =>
          by_cases h : y == v
          · simp [stripRcFor, h, countAllRcOps]; omega
          · simp [stripRcFor, h, countAllRcOps]; omega
      | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
      | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
          simp [stripRcFor, countAllRcOps]
          exact ih

/-- Instruction-level safety gate for a read-only inner loop body with loop-invariant `v`:
    allows `rcDup v`, `rcDrop v`, or any `safeCrossZeroAlias v` operation (pure arithmetic,
    read-only borrows, or RC ops on distinct non-aliasing registers `y ≠ v`).
    Mirrors `node_is_readonly_for` + `scan_rc_ops_for` in `loop_rc_hoist.zed`. -/
def isLoopBodyOpSafeFor (v : Reg) (ins : Instr) : Bool :=
  (ins == .rcDup v) || (ins == .rcDrop v) || safeCrossZeroAlias v ins

/-- Full loop-invariant RC hoisting eligibility gate:
    not `@cryptosafe`, prefix-balanced (`prefixDelta ≥ 0` everywhere, net delta `= 0`),
    and every body instruction satisfies `isLoopBodyOpSafeFor v`. -/
def loopEligibleForHoist (v : Reg) (body : List Instr) (inCrypto : Bool) : Bool :=
  !inCrypto && isPrefixBalanced v body && body.all (isLoopBodyOpSafeFor v)

theorem loopEligibleForHoist_unpack (v : Reg) (body : List Instr) (inCrypto : Bool)
    (h : loopEligibleForHoist v body inCrypto = true) :
    inCrypto = false ∧
    isPrefixBalanced v body = true ∧
    (∀ ins ∈ body, isLoopBodyOpSafeFor v ins = true) := by
  unfold loopEligibleForHoist at h
  simp [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem stripRcFor_all_safeCross (v : Reg) (body : List Instr)
    (h : ∀ ins ∈ body, isLoopBodyOpSafeFor v ins = true) :
    ∀ ins ∈ stripRcFor v body, safeCrossZeroAlias v ins = true := by
  induction body with
  | nil => intro _ hi; simp [stripRcFor] at hi
  | cons ins rest ih =>
      have hins := h ins (by simp)
      have hrest := ih (fun i hi => h i (by simp [hi]))
      cases ins with
      | rcDup y =>
          by_cases hy : y == v
          · simp [stripRcFor, hy]; exact hrest
          · intro i hi
            simp [stripRcFor, hy] at hi
            rcases hi with rfl | hm
            · have hne : y ≠ v := by intro heq; subst heq; simp at hy
              simp [safeCrossZeroAlias, hne]
            · exact hrest i hm
      | rcDrop y =>
          by_cases hy : y == v
          · simp [stripRcFor, hy]; exact hrest
          · intro i hi
            simp [stripRcFor, hy] at hi
            rcases hi with rfl | hm
            · have hne : y ≠ v := by intro heq; subst heq; simp at hy
              simp [safeCrossZeroAlias, hne]
            · exact hrest i hm
      | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
      | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
          intro i hi
          simp [stripRcFor] at hi
          rcases hi with rfl | hm
          · simp [isLoopBodyOpSafeFor] at hins
            exact hins
          · exact hrest i hm

/-- Single-step heap invariance at address `a`: any `safeCrossZeroAlias v ins` leaves
    `heap a` completely unchanged whenever `ZeroAliased s.regs v a`. -/
theorem step_safeCrossZeroAlias_preserves_heap_at_a
    {v : Reg} {a : Addr} {ins : Instr} {s : ExecState}
    (hsafe : safeCrossZeroAlias v ins = true)
    (hza : s.fault = .none → ZeroAliased s.regs v a) :
    (stepInstr ins s).heap a = s.heap a := by
  by_cases hnf : s.fault = .none
  · rcases hza hnf with ⟨_, hno⟩
    have hfn : (s.fault != .none) = false := by simp [hnf]
    unfold stepInstr
    simp only [hfn, Bool.false_eq_true, ↓reduceIte]
    cases ins with
    | constInt _ _ => rfl
    | pureArith _ r1 r2 _ =>
        dsimp only
        cases s.regs r1 <;> cases s.regs r2 <;> rfl
    | readBorrow _ src =>
        dsimp only
        cases s.regs src with
        | vInt _ => rfl
        | vPtr p =>
            dsimp only
            cases s.heap p with
            | none => rfl
            | some c =>
                dsimp only
                by_cases h0 : c.rc == 0 <;> simp [h0]
    | rcDup y =>
        dsimp only
        simp [safeCrossZeroAlias] at hsafe
        cases hy : s.regs y with
        | vInt _ => rfl
        | vPtr p =>
            dsimp only
            have hpa : p ≠ a := by intro heq; subst heq; exact hno y hsafe hy
            cases s.heap p with
            | none => rfl
            | some c =>
                dsimp only
                by_cases h0 : c.rc == 0
                · simp [h0]
                · simp [h0, heapSet_ne _ _ _ _ (Ne.symm hpa)]
    | rcDrop y =>
        dsimp only
        simp [safeCrossZeroAlias] at hsafe
        cases hy : s.regs y with
        | vInt _ => rfl
        | vPtr p =>
            dsimp only
            have hpa : p ≠ a := by intro heq; subst heq; exact hno y hsafe hy
            cases s.heap p with
            | none => rfl
            | some c =>
                dsimp only
                by_cases h0 : c.rc == 0
                · simp [h0]
                · by_cases h1 : c.rc == 1
                  · simp [h0, h1, heapSet_ne _ _ _ _ (Ne.symm hpa)]
                  · simp [h0, h1, heapSet_ne _ _ _ _ (Ne.symm hpa)]
    | mutateCow _ _ _ => simp [safeCrossZeroAlias] at hsafe
    | tryReuse _ _ => simp [safeCrossZeroAlias] at hsafe
    | aliasCopy _ _ => simp [safeCrossZeroAlias] at hsafe
    | secretBar _ => simp [safeCrossZeroAlias] at hsafe
  · rw [stepInstr_fault_sticky ins s hnf]

/-- Block-level heap invariance at address `a`: any block of `safeCrossZeroAlias v`
    instructions preserves `heap a` identically (exact zero RC delta and unchanged payload). -/
theorem execBlock_safeCrossZeroAlias_preserves_heap_at_a
    {v : Reg} {a : Addr} (blk : List Instr) (s : ExecState)
    (hall : ∀ ins ∈ blk, safeCrossZeroAlias v ins = true)
    (hza : s.fault = .none → ZeroAliased s.regs v a) :
    (execBlock blk s).heap a = s.heap a := by
  induction blk generalizing s with
  | nil => rfl
  | cons ins rest ih =>
      have hsafe := hall ins (by simp)
      have hza' := step_safeCrossZeroAlias_preserves_zeroAliased hsafe hza
      have hstep := step_safeCrossZeroAlias_preserves_heap_at_a hsafe hza
      rw [execBlock_cons, ih (stepInstr ins s) (fun i hi => hall i (by simp [hi])) hza', hstep]

/-- Prefix-balance decomposition: if `checkPrefixBalance v k blk = some k'`, then for EVERY
    prefix `blk.take t`, `checkPrefixBalance v k (blk.take t)` succeeds with some `kt : Nat`. -/
theorem checkPrefixBalance_take_some (v : Reg) (k k' : Nat) (blk : List Instr) (t : Nat)
    (h : checkPrefixBalance v k blk = some k') :
    ∃ kt : Nat, checkPrefixBalance v k (blk.take t) = some kt := by
  induction blk generalizing k t with
  | nil =>
      simp [checkPrefixBalance]
  | cons ins rest ih =>
      cases t with
      | zero =>
          simp [List.take, checkPrefixBalance]
      | succ t' =>
          simp only [List.take]
          cases ins with
          | rcDup y =>
              by_cases hy : y == v
              · simp [checkPrefixBalance, hy] at h ⊢
                exact ih (k + 1) t' h
              · simp [checkPrefixBalance, hy] at h ⊢
                exact ih k t' h
          | rcDrop y =>
              by_cases hy : y == v
              · cases k with
                | zero => simp [checkPrefixBalance, hy] at h
                | succ b =>
                    simp [checkPrefixBalance, hy] at h ⊢
                    exact ih b t' h
              · simp [checkPrefixBalance, hy] at h ⊢
                exact ih k t' h
          | constInt _ _ | pureArith _ _ _ _ | readBorrow _ _
          | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
              simp [checkPrefixBalance] at h ⊢
              exact ih k t' h

/-- General prefix-balanced simulation for `stripRcFor v blk`:
    starting from `RcBumped a k s_orig s_opt` and `ZeroAliased s_opt.regs v a`,
    if `checkPrefixBalance v k blk = some k'` and every instruction satisfies
    `isLoopBodyOpSafeFor v`, then executing `blk` on `s_orig` and `stripRcFor v blk`
    on `s_opt` ends in `RcBumped a k'` while preserving `ZeroAliased` and `heap a`! -/
theorem execBlock_stripRcFor_sim
    {v : Reg} {a : Addr} (blk : List Instr) {k k' : Nat} {s1 s2 : ExecState}
    (hsafe : ∀ ins ∈ blk, isLoopBodyOpSafeFor v ins = true)
    (hbal : checkPrefixBalance v k blk = some k')
    (hb : RcBumped a k s1 s2)
    (hza : s2.fault = .none → ZeroAliased s2.regs v a) :
    RcBumped a k' (execBlock blk s1) (execBlock (stripRcFor v blk) s2) ∧
    ((execBlock (stripRcFor v blk) s2).fault = .none →
      ZeroAliased (execBlock (stripRcFor v blk) s2).regs v a) ∧
    (execBlock (stripRcFor v blk) s2).heap a = s2.heap a := by
  induction blk generalizing k s1 s2 with
  | nil =>
      simp [checkPrefixBalance] at hbal
      subst hbal
      exact ⟨hb, hza, rfl⟩
  | cons ins rest ih =>
      have hins := hsafe ins (by simp)
      have hrest : ∀ i ∈ rest, isLoopBodyOpSafeFor v i = true :=
        fun i hi => hsafe i (by simp [hi])
      cases ins with
      | rcDup y =>
          by_cases hy : y == v
          · have hyv : y = v := beq_iff_eq.mp hy
            subst hyv
            simp only [checkPrefixBalance, beq_self_eq_true, ↓reduceIte] at hbal
            simp only [stripRcFor, beq_self_eq_true, ↓reduceIte, execBlock_cons]
            have hb' : RcBumped a (k + 1) (stepInstr (.rcDup y) s1) s2 :=
              step_rcDup_bumps hb (fun hnf => (hza hnf).1)
            exact ih hrest hbal hb' hza
          · have hne : y ≠ v := by intro heq; subst heq; simp at hy
            have hs : safeCrossZeroAlias v (.rcDup y) = true := by simp [safeCrossZeroAlias, hne]
            simp only [checkPrefixBalance, hy, Bool.false_eq_true, ↓reduceIte] at hbal
            simp only [stripRcFor, hy, Bool.false_eq_true, ↓reduceIte, execBlock_cons]
            have hb' := step_safeCrossZeroAlias_preserves_rcBumped hs hb hza
            have hza' := step_safeCrossZeroAlias_preserves_zeroAliased hs hza
            have hha := step_safeCrossZeroAlias_preserves_heap_at_a hs hza
            rcases ih hrest hbal hb' hza' with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, h3.trans hha⟩
      | rcDrop y =>
          by_cases hy : y == v
          · have hyv : y = v := beq_iff_eq.mp hy
            subst hyv
            cases k with
            | zero => simp [checkPrefixBalance] at hbal
            | succ b =>
                simp only [checkPrefixBalance, beq_self_eq_true, ↓reduceIte] at hbal
                simp only [stripRcFor, beq_self_eq_true, ↓reduceIte, execBlock_cons]
                have hb' : RcBumped a b (stepInstr (.rcDrop y) s1) s2 :=
                  step_rcDrop_unbumps hb (fun hnf => (hza hnf).1)
                exact ih hrest hbal hb' hza
          · have hne : y ≠ v := by intro heq; subst heq; simp at hy
            have hs : safeCrossZeroAlias v (.rcDrop y) = true := by simp [safeCrossZeroAlias, hne]
            simp only [checkPrefixBalance, hy, Bool.false_eq_true, ↓reduceIte] at hbal
            simp only [stripRcFor, hy, Bool.false_eq_true, ↓reduceIte, execBlock_cons]
            have hb' := step_safeCrossZeroAlias_preserves_rcBumped hs hb hza
            have hza' := step_safeCrossZeroAlias_preserves_zeroAliased hs hza
            have hha := step_safeCrossZeroAlias_preserves_heap_at_a hs hza
            rcases ih hrest hbal hb' hza' with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, h3.trans hha⟩
      | constInt dst imm =>
          have hs : safeCrossZeroAlias v (.constInt dst imm) = true := by
            simp [isLoopBodyOpSafeFor] at hins; exact hins
          simp only [checkPrefixBalance] at hbal
          simp only [stripRcFor, execBlock_cons]
          have hb' := step_safeCrossZeroAlias_preserves_rcBumped hs hb hza
          have hza' := step_safeCrossZeroAlias_preserves_zeroAliased hs hza
          have hha := step_safeCrossZeroAlias_preserves_heap_at_a hs hza
          rcases ih hrest hbal hb' hza' with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, h3.trans hha⟩
      | pureArith dst r1 r2 op =>
          have hs : safeCrossZeroAlias v (.pureArith dst r1 r2 op) = true := by
            simp [isLoopBodyOpSafeFor] at hins; exact hins
          simp only [checkPrefixBalance] at hbal
          simp only [stripRcFor, execBlock_cons]
          have hb' := step_safeCrossZeroAlias_preserves_rcBumped hs hb hza
          have hza' := step_safeCrossZeroAlias_preserves_zeroAliased hs hza
          have hha := step_safeCrossZeroAlias_preserves_heap_at_a hs hza
          rcases ih hrest hbal hb' hza' with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, h3.trans hha⟩
      | readBorrow dst src =>
          have hs : safeCrossZeroAlias v (.readBorrow dst src) = true := by
            simp [isLoopBodyOpSafeFor] at hins; exact hins
          simp only [checkPrefixBalance] at hbal
          simp only [stripRcFor, execBlock_cons]
          have hb' := step_safeCrossZeroAlias_preserves_rcBumped hs hb hza
          have hza' := step_safeCrossZeroAlias_preserves_zeroAliased hs hza
          have hha := step_safeCrossZeroAlias_preserves_heap_at_a hs hza
          rcases ih hrest hbal hb' hza' with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, h3.trans hha⟩
      | mutateCow _ _ _ | tryReuse _ _ | aliasCopy _ _ | secretBar _ =>
          simp [isLoopBodyOpSafeFor, safeCrossZeroAlias] at hins

/-- Step-by-step live refcount invariant inside a read-only loop body:
    for EVERY prefix `t` of the loop body (both original and hoisted), whenever no fault
    has occurred, the loop-invariant pointer `a` maintains live refcount `rc ≥ 1`! -/
theorem loop_body_rc_ge_one_every_step
    {v : Reg} {a : Addr} (body : List Instr) (s : ExecState) (t : Nat)
    (hsafe : ∀ ins ∈ body, isLoopBodyOpSafeFor v ins = true)
    (hbal : isPrefixBalanced v body = true)
    (hlive : s.fault = .none → isLivePtr s.heap a)
    (hza : s.fault = .none → ZeroAliased s.regs v a) :
    ((execBlock (body.take t) s).fault = .none →
      isLivePtr (execBlock (body.take t) s).heap a) ∧
    ((execBlock ((stripRcFor v body).take t) s).fault = .none →
      isLivePtr (execBlock ((stripRcFor v body).take t) s).heap a) := by
  simp only [isPrefixBalanced, beq_iff_eq] at hbal
  constructor
  · intro hnfOrig
    rcases checkPrefixBalance_take_some v 0 0 body t hbal with ⟨kt, hkt⟩
    have htakeSafe : ∀ ins ∈ body.take t, isLoopBodyOpSafeFor v ins = true :=
      fun ins hi => hsafe ins (List.mem_of_mem_take hi)
    have hb0 := rcBumped_refl_of_live a s hlive
    have hsim := execBlock_stripRcFor_sim (body.take t) htakeSafe hkt hb0 hza
    have hnfOpt : (execBlock (stripRcFor v (body.take t)) s).fault = .none :=
      hsim.1.1.symm.trans hnfOrig
    exact rcBumped_implies_orig_live hsim.1 hnfOpt
  · intro hnfOpt
    have hallStrip := stripRcFor_all_safeCross v body hsafe
    have htakeSafe : ∀ ins ∈ (stripRcFor v body).take t, safeCrossZeroAlias v ins = true :=
      fun ins hi => hallStrip ins (List.mem_of_mem_take hi)
    have hha := execBlock_safeCrossZeroAlias_preserves_heap_at_a ((stripRcFor v body).take t) s htakeSafe hza
    have hnf0 : s.fault = .none := by
      by_cases h0 : s.fault = .none
      · exact h0
      · rw [execBlock_fault_sticky _ s h0] at hnfOpt
        exact absurd hnfOpt h0
    unfold isLivePtr
    rw [hha]
    exact hlive hnf0

/-- Single-iteration loop-hoisting soundness:
    one iteration of `body` is observationally equivalent (`ObsEq`) to one iteration of
    `stripRcFor v body`, preserves `ZeroAliased`, and leaves `heap a` unchanged (net-zero
    RC delta per iteration). -/
theorem execBlock_hoist_iter_sound
    {v : Reg} {a : Addr} (body : List Instr) {s1 s2 : ExecState}
    (hsafe : ∀ ins ∈ body, isLoopBodyOpSafeFor v ins = true)
    (hbal : isPrefixBalanced v body = true)
    (heq : ObsEq s1 s2)
    (hlive : s2.fault = .none → isLivePtr s2.heap a)
    (hza : s2.fault = .none → ZeroAliased s2.regs v a) :
    ObsEq (execBlock body s1) (execBlock (stripRcFor v body) s2) ∧
    ((execBlock (stripRcFor v body) s2).fault = .none →
      isLivePtr (execBlock (stripRcFor v body) s2).heap a) ∧
    ((execBlock (stripRcFor v body) s2).fault = .none →
      ZeroAliased (execBlock (stripRcFor v body) s2).regs v a) ∧
    (execBlock (stripRcFor v body) s2).heap a = s2.heap a := by
  simp only [isPrefixBalanced, beq_iff_eq] at hbal
  have hb0 : RcBumped a 0 s2 s2 := rcBumped_refl_of_live a s2 hlive
  rcases execBlock_stripRcFor_sim body hsafe hbal hb0 hza with ⟨hbOut, hzaOut, hhaOut⟩
  have hobs2 : ObsEq (execBlock body s2) (execBlock (stripRcFor v body) s2) :=
    rcBumped_zero_implies_obsEq hbOut
  have hobs1 : ObsEq (execBlock body s1) (execBlock body s2) :=
    execBlock_congr_obs body heq
  refine ⟨hobs1.trans hobs2, ?_, hzaOut, hhaOut⟩
  intro hnf
  exact rcBumped_implies_opt_live hbOut hnf

/-- Arbitrary-iteration Loop-Invariant RC Hoisting Soundness Theorem:
    for ANY fuel `fuel : Nat`, if `loopEligibleForHoist v body inCrypto = true` and on loop
    entry `a` is live (`rc ≥ 1`) and `ZeroAliased s.regs v a`:
      1. `ObsEq (execLoop fuel condReg body s) (execLoop fuel condReg (stripRcFor v body) s)`
      2. Live refcount `≥ 1` at loop exit (and at every iteration & step by `loop_body_rc_ge_one_every_step`)
      3. Exact net-zero RC delta at loop exit: `heap_exit a = heap_entry a` (both optimized & original!)
      4. Loop-invariance preserved: `ZeroAliased regs_exit v a`
      5. Zero per-iteration RC traffic on `v`: `countRcOpsFor v (stripRcFor v body) = 0`. -/
theorem hoist_loop_rc_sound
    (fuel : Nat) (condReg v : Reg) (a : Addr) (body : List Instr) (inCrypto : Bool)
    (s : ExecState)
    (helig : loopEligibleForHoist v body inCrypto = true)
    (hlive : s.fault = .none → isLivePtr s.heap a)
    (hza : s.fault = .none → ZeroAliased s.regs v a) :
    ObsEq (execLoop fuel condReg body s) (execLoop fuel condReg (stripRcFor v body) s) ∧
    ((execLoop fuel condReg (stripRcFor v body) s).fault = .none →
      isLivePtr (execLoop fuel condReg (stripRcFor v body) s).heap a) ∧
    (execLoop fuel condReg (stripRcFor v body) s).heap a = s.heap a ∧
    ((execLoop fuel condReg body s).fault = .none →
      (execLoop fuel condReg body s).heap a = s.heap a) ∧
    ((execLoop fuel condReg (stripRcFor v body) s).fault = .none →
      ZeroAliased (execLoop fuel condReg (stripRcFor v body) s).regs v a) ∧
    countRcOpsFor v (stripRcFor v body) = 0 := by
  rcases loopEligibleForHoist_unpack v body inCrypto helig with ⟨_, hbal, hsafe⟩
  have hmain : ∀ (f : Nat) (s1 s2 : ExecState),
      ObsEq s1 s2 →
      (s2.fault = .none → isLivePtr s2.heap a) →
      (s2.fault = .none → ZeroAliased s2.regs v a) →
      ObsEq (execLoop f condReg body s1) (execLoop f condReg (stripRcFor v body) s2) ∧
      ((execLoop f condReg (stripRcFor v body) s2).fault = .none →
        isLivePtr (execLoop f condReg (stripRcFor v body) s2).heap a) ∧
      (execLoop f condReg (stripRcFor v body) s2).heap a = s2.heap a ∧
      ((execLoop f condReg (stripRcFor v body) s2).fault = .none →
        ZeroAliased (execLoop f condReg (stripRcFor v body) s2).regs v a) := by
    intro f
    induction f with
    | zero =>
        intro s1 s2 heq hl hz
        exact ⟨heq, hl, rfl, hz⟩
    | succ f' ih =>
        intro s1 s2 heq hl hz
        by_cases hnf : s2.fault = .none
        · have hf1 : s1.fault = .none := heq.1.trans hnf
          have hfn1 : (s1.fault != .none) = false := by simp [hf1]
          have hfn2 : (s2.fault != .none) = false := by simp [hnf]
          have hr := (heq.2 hnf).2
          unfold execLoop
          simp only [hfn1, hfn2, Bool.false_eq_true, ↓reduceIte]
          rw [hr condReg]
          cases s2.regs condReg with
          | vPtr _ =>
              dsimp only
              exact ⟨⟨rfl, (fun h => by cases h)⟩, (fun h => by cases h), rfl, (fun h => by cases h)⟩
          | vInt c =>
              dsimp only
              by_cases hc : c == 0
              · simp only [hc, ↓reduceIte]
                exact ⟨heq, hl, trivial, hz⟩
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                rcases execBlock_hoist_iter_sound body hsafe hbal heq hl hz with
                  ⟨heq', hl', hz', hha'⟩
                rcases ih (execBlock body s1) (execBlock (stripRcFor v body) s2) heq' hl' hz' with
                  ⟨h1, h2, h3, h4⟩
                exact ⟨h1, h2, h3.trans hha', h4⟩
        · have hf1 : s1.fault ≠ .none := by rw [heq.1]; exact hnf
          rw [execLoop_fault_sticky (f' + 1) condReg body s1 hf1,
              execLoop_fault_sticky (f' + 1) condReg (stripRcFor v body) s2 hnf]
          exact ⟨heq, fun h => absurd h hnf, rfl, fun h => absurd h hnf⟩
  rcases hmain fuel s s (ObsEq.refl s) hlive hza with ⟨hobs, hliveOut, hhaOpt, hzaOut⟩
  refine ⟨hobs, hliveOut, hhaOpt, ?_, hzaOut, countRcOpsFor_stripRcFor_zero v body⟩
  intro hnfOrig
  have hnfOpt : (execLoop fuel condReg (stripRcFor v body) s).fault = .none :=
    hobs.1.symm.trans hnfOrig
  exact ((hobs.2 hnfOpt).1 a).trans hhaOpt

/-- Hoisted-wrapper execution: places a single `rcDup v` in the pre-header before the
    stripped loop and a single `rcDrop v` in the post-exit after the stripped loop. -/
def execHoistedWrapper (fuel : Nat) (condReg v : Reg) (body : List Instr) (s : ExecState) :
    ExecState :=
  stepInstr (.rcDrop v) (execLoop fuel condReg (stripRcFor v body) (stepInstr (.rcDup v) s))

/-- Hoisted-wrapper Soundness Theorem:
    wrapping the stripped loop in `[rcDup v] ++ loop(stripRcFor v body) ++ [rcDrop v]`
    keeps `rc ≥ 2 ≥ 1` throughout the loop body, produces the exact same exit state
    (`ObsEq`) as the original loop, and restores exact net-zero RC delta at loop exit! -/
theorem hoist_loop_wrapper_sound
    (fuel : Nat) (condReg v : Reg) (a : Addr) (body : List Instr) (inCrypto : Bool)
    (s : ExecState)
    (helig : loopEligibleForHoist v body inCrypto = true)
    (hlive : s.fault = .none → isLivePtr s.heap a)
    (hza : s.fault = .none → ZeroAliased s.regs v a) :
    ObsEq (execLoop fuel condReg body s) (execHoistedWrapper fuel condReg v body s) ∧
    ((execLoop fuel condReg (stripRcFor v body) (stepInstr (.rcDup v) s)).fault = .none →
      ∃ c : Cell,
        (execLoop fuel condReg (stripRcFor v body) (stepInstr (.rcDup v) s)).heap a = some c ∧
        c.rc ≥ 2) ∧
    ((execHoistedWrapper fuel condReg v body s).fault = .none →
      (execHoistedWrapper fuel condReg v body s).heap a = s.heap a) := by
  rcases loopEligibleForHoist_unpack v body inCrypto helig with ⟨_, _, hsafe⟩
  have hallStrip := stripRcFor_all_safeCross v body hsafe
  have hloop : ∀ (f : Nat) (s1 s2 : ExecState),
      RcBumped a 1 s1 s2 →
      (s2.fault = .none → ZeroAliased s2.regs v a) →
      RcBumped a 1 (execLoop f condReg (stripRcFor v body) s1)
                   (execLoop f condReg (stripRcFor v body) s2) ∧
      ((execLoop f condReg (stripRcFor v body) s2).fault = .none →
        ZeroAliased (execLoop f condReg (stripRcFor v body) s2).regs v a) := by
    intro f
    induction f with
    | zero => intro s1 s2 hb hz; exact ⟨hb, hz⟩
    | succ f' ih =>
        intro s1 s2 hb hz
        by_cases hnf : s2.fault = .none
        · have hf1 : s1.fault = .none := hb.1.trans hnf
          have hfn1 : (s1.fault != .none) = false := by simp [hf1]
          have hfn2 : (s2.fault != .none) = false := by simp [hnf]
          have hr := (hb.2 hnf).1
          unfold execLoop
          simp only [hfn1, hfn2, Bool.false_eq_true, ↓reduceIte]
          rw [hr condReg]
          cases s2.regs condReg with
          | vPtr _ =>
              exact ⟨⟨rfl, fun h => by simp at h⟩, fun h => by simp at h⟩
          | vInt c =>
              by_cases hc : c == 0
              · simp only [hc, ↓reduceIte]
                exact ⟨hb, hz⟩
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                have hstep := execBlock_safeCrossZeroAlias_preserves (stripRcFor v body) hallStrip hb hz
                exact ih _ _ hstep.1 hstep.2
        · have hf1 : s1.fault ≠ .none := by rw [hb.1]; exact hnf
          rw [execLoop_fault_sticky (f' + 1) condReg (stripRcFor v body) s1 hf1,
              execLoop_fault_sticky (f' + 1) condReg (stripRcFor v body) s2 hnf]
          exact ⟨hb, fun h => absurd h hnf⟩
  have hb0 := rcBumped_refl_of_live a s hlive
  have hb1 : RcBumped a 1 (stepInstr (.rcDup v) s) s :=
    step_rcDup_bumps hb0 (fun hnf => (hza hnf).1)
  rcases hloop fuel (stepInstr (.rcDup v) s) s hb1 hza with ⟨hbLoop, hzLoop⟩
  have hbExit : RcBumped a 0 (execHoistedWrapper fuel condReg v body s)
      (execLoop fuel condReg (stripRcFor v body) s) :=
    step_rcDrop_unbumps hbLoop (fun hnf => (hzLoop hnf).1)
  have hobsWrap : ObsEq (execHoistedWrapper fuel condReg v body s)
      (execLoop fuel condReg (stripRcFor v body) s) :=
    rcBumped_zero_implies_obsEq hbExit
  rcases hoist_loop_rc_sound fuel condReg v a body inCrypto s helig hlive hza with
    ⟨hobsMain, _, hhaOpt, _, _, _⟩
  refine ⟨hobsMain.trans hobsWrap.symm, ?_, ?_⟩
  · intro hnf1
    have hnf2 : (execLoop fuel condReg (stripRcFor v body) s).fault = .none :=
      hbLoop.1.symm.trans hnf1
    rcases (hbLoop.2 hnf2).2.2 with ⟨c, _, hrc, h1a⟩
    exact ⟨{ c with rc := c.rc + 1 }, h1a, Nat.succ_le_succ hrc⟩
  · intro hnfW
    have hnf2 : (execLoop fuel condReg (stripRcFor v body) s).fault = .none :=
      hobsWrap.1.symm.trans hnfW
    exact ((hobsWrap.2 hnf2).1 a).trans hhaOpt

/-! ============================================================================
    Part 5: End-to-End Combined Pipeline & Compositionality
    ============================================================================ -/

/-- Structured inner-loop IR unit: pre-header, loop header/body, and post-exit. -/
structure LoopIR where
  invReg   : Reg
  condReg  : Reg
  body     : List Instr
  inCrypto : Bool
  deriving DecidableEq, Repr

/-- Complete loop program with pre-header and post-exit straight-line blocks. -/
structure LoopProgram where
  preHeader : List Instr
  loop      : LoopIR
  postExit  : List Instr
  deriving DecidableEq, Repr

/-- Execute a `LoopProgram`: pre-header, then `execLoop`, then post-exit. -/
def execLoopProgram (fuel : Nat) (p : LoopProgram) (s : ExecState) : ExecState :=
  let s1 := execBlock p.preHeader s
  let s2 := execLoop fuel p.loop.condReg p.loop.body s1
  execBlock p.postExit s2

/-- Hoist loop-invariant RC from a `LoopIR` when eligible (failing closed on `@cryptosafe`). -/
def optimizeLoopIR (l : LoopIR) : LoopIR :=
  if loopEligibleForHoist l.invReg l.body l.inCrypto then
    { l with body := stripRcFor l.invReg l.body }
  else l

/-- Combined Beyond-Perceus RC optimization pipeline:
    fails closed under `@cryptosafe`; otherwise hoists loop-invariant RC from the inner
    loop and applies straight-line dominated `dup`/`drop` coalescing to pre-header and
    post-exit blocks. -/
def optimizeLoopProgram (p : LoopProgram) : LoopProgram :=
  if p.loop.inCrypto then p
  else
    { preHeader := coalesceDupDropPass false p.preHeader
      loop      := optimizeLoopIR p.loop
      postExit  := coalesceDupDropPass false p.postExit }

/-- `@cryptosafe` fail-closed guarantee for the combined pipeline. -/
theorem optimizeLoopProgram_cryptosafe_id (p : LoopProgram) (hc : p.loop.inCrypto = true) :
    optimizeLoopProgram p = p := by
  simp [optimizeLoopProgram, hc]

/-- Total RC op count across a `LoopProgram`. -/
def programRcOps (p : LoopProgram) : Nat :=
  countAllRcOps p.preHeader + countAllRcOps p.loop.body + countAllRcOps p.postExit

/-- The combined pipeline never increases total RC operations. -/
theorem optimizeLoopProgram_reduces_rc_ops (p : LoopProgram) :
    programRcOps (optimizeLoopProgram p) ≤ programRcOps p := by
  unfold optimizeLoopProgram programRcOps
  by_cases hc : p.loop.inCrypto = true
  · simp [hc]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hpre := coalesceDupDropPass_reduces_rc_ops false p.preHeader
    have hpost := coalesceDupDropPass_reduces_rc_ops false p.postExit
    have hloop : countAllRcOps (optimizeLoopIR p.loop).body ≤ countAllRcOps p.loop.body := by
      unfold optimizeLoopIR
      split
      · exact countAllRcOps_stripRcFor_le p.loop.invReg p.loop.body
      · exact Nat.le_refl _
    omega

/-- Master End-to-End Composition Theorem:
    for a `LoopProgram` whose pre-header and post-exit preserve `ObsEq` under coalescing
    and whose loop-entry state has `invReg` live (`rc ≥ 1`) and `ZeroAliased`:
      1. Full program observational equivalence `ObsEq` for arbitrary iteration count `fuel`
      2. Live refcount `≥ 1` at loop exit (and every step inside the loop)
      3. Exact net-zero RC delta across the inner loop (`heap_loop_exit a = heap_loop_entry a`)
      4. Zero per-iteration RC ops on `invReg` inside the optimized loop body (when eligible)
      5. Total RC op count is monotonically non-increasing. -/
theorem rc_coalesce_and_hoist_loop_pipeline_sound
    (fuel : Nat) (p : LoopProgram) (a : Addr) (s : ExecState)
    (helig : loopEligibleForHoist p.loop.invReg p.loop.body p.loop.inCrypto = true)
    (hpreObs : ObsEq (execBlock p.preHeader s)
                     (execBlock (coalesceDupDropPass false p.preHeader) s))
    (hlive : (execBlock (coalesceDupDropPass false p.preHeader) s).fault = .none →
      isLivePtr (execBlock (coalesceDupDropPass false p.preHeader) s).heap a)
    (hza : (execBlock (coalesceDupDropPass false p.preHeader) s).fault = .none →
      ZeroAliased (execBlock (coalesceDupDropPass false p.preHeader) s).regs p.loop.invReg a)
    (hpostObs : ∀ st,
      ObsEq (execBlock p.postExit st) (execBlock (coalesceDupDropPass false p.postExit) st)) :
    ObsEq (execLoopProgram fuel p s) (execLoopProgram fuel (optimizeLoopProgram p) s) ∧
    (let sLoopIn := execBlock (coalesceDupDropPass false p.preHeader) s
     let sLoopOut := execLoop fuel p.loop.condReg (optimizeLoopIR p.loop).body sLoopIn
     (sLoopOut.fault = .none → isLivePtr sLoopOut.heap a) ∧
     sLoopOut.heap a = sLoopIn.heap a ∧
     countRcOpsFor p.loop.invReg (optimizeLoopIR p.loop).body = 0) ∧
    programRcOps (optimizeLoopProgram p) ≤ programRcOps p := by
  rcases loopEligibleForHoist_unpack p.loop.invReg p.loop.body p.loop.inCrypto helig with
    ⟨hnc, _, _⟩
  have hoptLoop : optimizeLoopIR p.loop = { p.loop with body := stripRcFor p.loop.invReg p.loop.body } := by
    simp [optimizeLoopIR, helig]
  have hoptProg : optimizeLoopProgram p =
      { preHeader := coalesceDupDropPass false p.preHeader
        loop      := { p.loop with body := stripRcFor p.loop.invReg p.loop.body }
        postExit  := coalesceDupDropPass false p.postExit } := by
    simp [optimizeLoopProgram, hnc, hoptLoop]
  let s1Orig := execBlock p.preHeader s
  let s1Opt := execBlock (coalesceDupDropPass false p.preHeader) s
  rcases hoist_loop_rc_sound fuel p.loop.condReg p.loop.invReg a p.loop.body p.loop.inCrypto
      s1Opt helig hlive hza with ⟨hLoopObs, hLiveOut, hHaOut, _, _, hZeroRc⟩
  have hLoopCongr : ObsEq (execLoop fuel p.loop.condReg p.loop.body s1Orig)
                          (execLoop fuel p.loop.condReg p.loop.body s1Opt) :=
    execLoop_congr_obs fuel p.loop.condReg p.loop.body hpreObs
  have hLoopBoth : ObsEq (execLoop fuel p.loop.condReg p.loop.body s1Orig)
                         (execLoop fuel p.loop.condReg (stripRcFor p.loop.invReg p.loop.body) s1Opt) :=
    hLoopCongr.trans hLoopObs
  have hEnd : ObsEq (execLoopProgram fuel p s) (execLoopProgram fuel (optimizeLoopProgram p) s) := by
    rw [hoptProg]
    unfold execLoopProgram
    dsimp only
    exact (execBlock_congr_obs p.postExit hLoopBoth).trans (hpostObs _)
  refine ⟨hEnd, ?_, optimizeLoopProgram_reduces_rc_ops p⟩
  rw [hoptLoop]
  exact ⟨hLiveOut, hHaOut, hZeroRc⟩

/-! ============================================================================
    Part 6: Eight Concrete Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper heap with a single live cell at address `0`. -/
def mkSingleHeap (rc : Nat) (payload : Int) : Heap :=
  fun a => if a == 0 then some { rc := rc, payload := payload } else none

/-- Helper register file with `r0 = v0`, `r1 = v1`, `r2 = v2`, and `0` elsewhere. -/
def mkRegs3 (v0 v1 v2 : Val) : Regs :=
  fun r =>
    if r == 0 then v0
    else if r == 1 then v1
    else if r == 2 then v2
    else .vInt 0

/-- Negative Control 1: Dropping the Beyond-Perceus zero-aliasing precondition causes a
    Use-After-Free fault when cancelling `dup r0` / `drop r0` across `drop r1` while `r1`
    aliases `r0` (`regs 0 = regs 1 = vPtr 0`, `rc = 1`). -/
theorem neg_drop_zero_aliasing_causes_uaf :
    let s : ExecState := { heap := mkSingleHeap 1 42, regs := mkRegs3 (.vPtr 0) (.vPtr 0) (.vInt 0), fault := .none }
    let orig : List Instr := [.rcDup 0, .rcDrop 1, .readBorrow 2 0, .rcDrop 0]
    let opt  : List Instr := [.rcDrop 1, .readBorrow 2 0]
    (execBlock orig s).fault = .none ∧
    (execBlock opt s).fault = .uaf 0 ∧
    ¬ ObsEq (execBlock orig s) (execBlock opt s) := by
  intro s orig opt
  have hOrig : (execBlock orig s).fault = .none := by
    simp [orig, s, execBlock, stepInstr, mkSingleHeap, mkRegs3, heapSet, regSet]
  have hOpt : (execBlock opt s).fault = .uaf 0 := by
    simp [opt, s, execBlock, stepInstr, mkSingleHeap, mkRegs3, heapSet]
  refine ⟨hOrig, hOpt, ?_⟩
  intro hobs
  have hEq := hobs.1
  rw [hOrig, hOpt] at hEq
  cases hEq

/-- Negative Control 2: Dropping the `tryReuse` guard (cancelling `dup r0` / `drop r0`
    across `tryReuse r2 r0` when `rc = 1`) corrupts the uniqueness observation (`0` vs `1`). -/
theorem neg_drop_tryReuse_guard_changes_uniqueness :
    let s : ExecState := { heap := mkSingleHeap 1 7, regs := mkRegs3 (.vPtr 0) (.vInt 0) (.vInt 0), fault := .none }
    let orig : List Instr := [.rcDup 0, .tryReuse 2 0, .rcDrop 0]
    let opt  : List Instr := [.tryReuse 2 0]
    (execBlock orig s).regs 2 = .vInt 0 ∧
    (execBlock opt s).regs 2 = .vInt 1 ∧
    ¬ ObsEq (execBlock orig s) (execBlock opt s) := by
  intro s orig opt
  have hOrig : (execBlock orig s).regs 2 = .vInt 0 := by
    simp [orig, s, execBlock, stepInstr, mkSingleHeap, mkRegs3, heapSet, regSet]
  have hOpt : (execBlock opt s).regs 2 = .vInt 1 := by
    simp [opt, s, execBlock, stepInstr, mkSingleHeap, mkRegs3, regSet]
  have hnfOpt : (execBlock opt s).fault = .none := by
    simp [opt, s, execBlock, stepInstr, mkSingleHeap, mkRegs3]
  refine ⟨hOrig, hOpt, ?_⟩
  intro hobs
  have hr2 := (hobs.2 hnfOpt).2 2
  rw [hOrig, hOpt] at hr2
  cases hr2

/-- Negative Control 3: Dropping the `mutateCow` guard (cancelling `dup r0` / `drop r0`
    across `mutateCow r2 r0 10` when `rc = 1`) changes CoW vs. in-place mutation semantics! -/
theorem neg_drop_mutateCow_guard_changes_semantics :
    let s : ExecState := { heap := mkSingleHeap 1 5, regs := mkRegs3 (.vPtr 0) (.vInt 0) (.vInt 0), fault := .none }
    let orig : List Instr := [.rcDup 0, .mutateCow 2 0 10, .rcDrop 0]
    let opt  : List Instr := [.mutateCow 2 0 10]
    (execBlock orig s).heap 0 = some { rc := 1, payload := 5 } ∧
    (execBlock opt s).heap 0 = some { rc := 1, payload := 15 } ∧
    ¬ ObsEq (execBlock orig s) (execBlock opt s) := by
  intro s orig opt
  have hOrig : (execBlock orig s).heap 0 = some { rc := 1, payload := 5 } := by
    simp [orig, s, execBlock, stepInstr, mkSingleHeap, mkRegs3, heapSet, regSet]
  have hOpt : (execBlock opt s).heap 0 = some { rc := 1, payload := 15 } := by
    simp [opt, s, execBlock, stepInstr, mkSingleHeap, mkRegs3, heapSet]
  have hnfOpt : (execBlock opt s).fault = .none := by
    simp [opt, s, execBlock, stepInstr, mkSingleHeap, mkRegs3]
  refine ⟨hOrig, hOpt, ?_⟩
  intro hobs
  have hh0 := (hobs.2 hnfOpt).1 0
  rw [hOrig, hOpt] at hh0
  cases hh0

/-- Negative Control 4: Dropping the register-overwrite guard (`dst != x`) when `r0` is
    overwritten between `rcDup 0` and `rcDrop 0` breaks fault/RC semantics. -/
theorem neg_drop_reg_overwrite_guard_corrupts_rc :
    let s : ExecState := { heap := mkSingleHeap 1 9, regs := mkRegs3 (.vPtr 0) (.vInt 0) (.vInt 0), fault := .none }
    let orig : List Instr := [.rcDup 0, .constInt 0 99, .rcDrop 0]
    let opt  : List Instr := [.constInt 0 99]
    (execBlock orig s).fault = .typeMismatch 0 ∧
    (execBlock opt s).fault = .none ∧
    ¬ ObsEq (execBlock orig s) (execBlock opt s) := by
  intro s orig opt
  have hOrig : (execBlock orig s).fault = .typeMismatch 0 := by
    simp [orig, s, execBlock, stepInstr, mkSingleHeap, mkRegs3, regSet]
  have hOpt : (execBlock opt s).fault = .none := by
    simp [opt, s, execBlock, stepInstr]
  refine ⟨hOrig, hOpt, ?_⟩
  intro hobs
  have hf := hobs.1
  rw [hOrig, hOpt] at hf
  cases hf

/-- Negative Control 5: Dropping the loop RC-balance guard (`dups == drops`) on a loop
    with net `+1` RC per iteration (`[rcDup 0, rcDup 0, rcDrop 0, pureArith 1 1 2 .sub]`)
    causes exit refcounts to diverge (`1 + 3 = 4` vs `1`). -/
theorem neg_drop_loop_balance_leaks_rc :
    let s : ExecState := { heap := mkSingleHeap 1 10, regs := mkRegs3 (.vPtr 0) (.vInt 3) (.vInt 1), fault := .none }
    let body : List Instr := [.rcDup 0, .rcDup 0, .rcDrop 0, .pureArith 1 1 2 .sub]
    let optBody : List Instr := stripRcFor 0 body
    (execLoop 5 1 body s).heap 0 = some { rc := 4, payload := 10 } ∧
    (execLoop 5 1 optBody s).heap 0 = some { rc := 1, payload := 10 } ∧
    ¬ ObsEq (execLoop 5 1 body s) (execLoop 5 1 optBody s) := by
  intro s body optBody
  have hOrig : (execLoop 5 1 body s).heap 0 = some { rc := 4, payload := 10 } := by
    simp [body, s, execLoop, execBlock, stepInstr, evalArith, mkSingleHeap, mkRegs3, heapSet, regSet]
  have hOpt : (execLoop 5 1 optBody s).heap 0 = some { rc := 1, payload := 10 } := by
    simp [optBody, body, stripRcFor, s, execLoop, execBlock, stepInstr, evalArith,
          mkSingleHeap, mkRegs3, regSet]
  have hnfOpt : (execLoop 5 1 optBody s).fault = .none := by
    simp [optBody, body, stripRcFor, s, execLoop, execBlock, stepInstr, evalArith,
          mkRegs3, regSet]
  refine ⟨hOrig, hOpt, ?_⟩
  intro hobs
  have hh0 := (hobs.2 hnfOpt).1 0
  rw [hOrig, hOpt] at hh0
  cases hh0

/-- Negative Control 6: Dropping the prefix-balance guard (`isPrefixBalanced`) when
    `dups == drops == 1` but `rcDrop 0` precedes `rcDup 0` (`[rcDrop 0, readBorrow 2 0, rcDup 0]`)
    with `rc = 1` turns a UAF fault in the original loop into a non-faulting execution! -/
theorem neg_drop_prefix_balance_masks_uaf :
    let s : ExecState := { heap := mkSingleHeap 1 10, regs := mkRegs3 (.vPtr 0) (.vInt 1) (.vInt 0), fault := .none }
    let body : List Instr := [.rcDrop 0, .readBorrow 2 0, .rcDup 0]
    let optBody : List Instr := stripRcFor 0 body
    countDups 0 body = countDrops 0 body ∧
    isPrefixBalanced 0 body = false ∧
    (execLoop 1 1 body s).fault = .uaf 0 ∧
    (execLoop 1 1 optBody s).fault = .none ∧
    ¬ ObsEq (execLoop 1 1 body s) (execLoop 1 1 optBody s) := by
  intro s body optBody
  have hEqCnt : countDups 0 body = countDrops 0 body := rfl
  have hNotBal : isPrefixBalanced 0 body = false := rfl
  have hOrig : (execLoop 1 1 body s).fault = .uaf 0 := by
    simp [body, s, execLoop, execBlock, stepInstr, mkSingleHeap, mkRegs3, heapSet]
  have hOpt : (execLoop 1 1 optBody s).fault = .none := by
    simp [optBody, body, stripRcFor, s, execLoop, execBlock, stepInstr, mkSingleHeap, mkRegs3]
  refine ⟨hEqCnt, hNotBal, hOrig, hOpt, ?_⟩
  intro hobs
  have hf := hobs.1
  rw [hOrig, hOpt] at hf
  cases hf

/-- Negative Control 7: Dropping the live-entry precondition (`isLivePtr s.heap a`) when
    address `0` is already freed (`heap 0 = none`) turns a UAF fault on `rcDup 0` into a
    non-faulting no-op! -/
theorem neg_drop_live_entry_rc_masks_uaf :
    let s : ExecState := { heap := fun _ => none, regs := mkRegs3 (.vPtr 0) (.vInt 0) (.vInt 0), fault := .none }
    let orig : List Instr := [.rcDup 0, .constInt 2 7, .rcDrop 0]
    let opt  : List Instr := [.constInt 2 7]
    (execBlock orig s).fault = .uaf 0 ∧
    (execBlock opt s).fault = .none ∧
    ¬ ObsEq (execBlock orig s) (execBlock opt s) := by
  intro s orig opt
  have hOrig : (execBlock orig s).fault = .uaf 0 := by
    simp [orig, s, execBlock, stepInstr, mkRegs3]
  have hOpt : (execBlock opt s).fault = .none := by
    simp [opt, s, execBlock, stepInstr]
  refine ⟨hOrig, hOpt, ?_⟩
  intro hobs
  have hf := hobs.1
  rw [hOrig, hOpt] at hf
  cases hf

/-- Negative Control 8: Dropping the `@cryptosafe` guard alters a secret-protected loop
    body, whereas the guarded pass `optimizeLoopProgram` fails closed and preserves it identically. -/
theorem neg_drop_cryptosafe_guard_violates_policy :
    let body : List Instr := [.rcDup 0, .readBorrow 2 0, .rcDrop 0]
    let p : LoopProgram := {
      preHeader := [.rcDup 0, .rcDrop 0]
      loop      := { invReg := 0, condReg := 1, body := body, inCrypto := true }
      postExit  := []
    }
    optimizeLoopProgram p = p ∧
    stripRcFor 0 body ≠ body := by
  intro body p
  refine ⟨rfl, ?_⟩
  intro h
  simp [body, stripRcFor] at h

/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses
    ============================================================================ -/

/-- Positive Witness 1: Straight-line Beyond-Perceus zero-aliasing cancellation across
    `readBorrow`, `pureArith`, and a non-aliasing `rcDrop 1` removes the `dup 0`/`drop 0`
    pair while preserving exact heap, registers, and zero faults. -/
theorem witness_straightline_zero_alias_coalesce :
    let h0 : Heap := fun a =>
      if a == 0 then some { rc := 1, payload := 100 }
      else if a == 1 then some { rc := 1, payload := 5 }
      else none
    let s : ExecState := { heap := h0, regs := mkRegs3 (.vPtr 0) (.vPtr 1) (.vInt 0), fault := .none }
    let orig : List Instr := [.rcDup 0, .readBorrow 2 0, .rcDrop 1, .rcDrop 0]
    let opt  : List Instr := coalesceDupDropPass false orig
    opt = [.readBorrow 2 0, .rcDrop 1] ∧
    countAllRcOps opt = 1 ∧
    countAllRcOps orig = 3 ∧
    (execBlock orig s).fault = .none ∧
    (execBlock opt s).fault = .none ∧
    (execBlock orig s).regs 2 = .vInt 100 ∧
    (execBlock opt s).regs 2 = .vInt 100 ∧
    (execBlock orig s).heap 0 = some { rc := 1, payload := 100 } ∧
    (execBlock opt s).heap 0 = some { rc := 1, payload := 100 } := by
  intro h0 s orig opt
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [opt, orig, coalesceDupDropPass, coalesceDupDropFuel, findMatchingDrop,
          safeCrossZeroAlias, s, h0, execBlock, stepInstr, mkRegs3, heapSet, regSet]

/-- Positive Witness 2: 4-iteration read-only inner loop with balanced per-iteration
    `rcDup 0` / `rcDrop 0` is hoisted to ZERO per-iteration RC ops, computes the exact
    accumulated sum (`4 * 10 = 40`), preserves live `rc = 1 ≥ 1` throughout, and exits
    with exact net-zero RC delta (`rc = 1`). -/
theorem witness_loop_rc_hoist_4_iters :
    let s : ExecState := {
      heap  := mkSingleHeap 1 10
      regs  := fun r =>
        if r == 0 then .vPtr 0       -- loop-invariant borrowed pointer
        else if r == 1 then .vInt 4  -- loop counter (condReg)
        else if r == 2 then .vInt 0  -- accumulator
        else if r == 3 then .vInt 1  -- step constant 1
        else .vInt 0
      fault := .none
    }
    let body : List Instr := [
      .rcDup 0,
      .readBorrow 4 0,
      .pureArith 2 2 4 .add,
      .pureArith 1 1 3 .sub,
      .rcDrop 0
    ]
    let optBody : List Instr := stripRcFor 0 body
    loopEligibleForHoist 0 body false = true ∧
    countRcOpsFor 0 body = 2 ∧
    countRcOpsFor 0 optBody = 0 ∧
    (execLoop 10 1 body s).fault = .none ∧
    (execLoop 10 1 optBody s).fault = .none ∧
    (execLoop 10 1 body s).regs 2 = .vInt 40 ∧
    (execLoop 10 1 optBody s).regs 2 = .vInt 40 ∧
    (execLoop 10 1 body s).heap 0 = some { rc := 1, payload := 10 } ∧
    (execLoop 10 1 optBody s).heap 0 = some { rc := 1, payload := 10 } ∧
    (execHoistedWrapper 10 1 0 body s).heap 0 = some { rc := 1, payload := 10 } := by
  intro s body optBody
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [optBody, body, stripRcFor, execHoistedWrapper, s, execLoop, execBlock,
          stepInstr, evalArith, mkSingleHeap, heapSet, regSet]

end ZedVerify.RcCoalesceHoistLoopSound
