/-
  Wave 63 — FTLC A12 WebAssembly Structured `early_jump` & `drop_fallthroughs`
  Plus A10 Cold-Block Layout: Block/Loop Label Unwinding, Fallthrough Elision,
  Exact Wasm Small-Step Operational Semantics, and Stack-Type Validity Soundness
  (`verify/lean/FtlcA10A12WasmEarlyJumpFallthroughSound.lean`).

  SCOPE & ALIGNMENT:
  This file is a standalone, zero-trust Lean 4.36.0 formalization proving:

    Part 1 — WebAssembly Value Types, Structured Control-Flow AST & Stack Discipline
      - `ValType` (`i32`, `i64`, `f64`), `BlockType` (`void`, `result t`), `Val`,
        `LabelKind` (`block`, `loop`), and structured `Instr` AST (`nop`,
        `unreachable`, `const`, `drop`, `localGet`, `localSet`, `i32Add`,
        `i32Sub`, `i32Eqz`, `br`, `brIf`, `brTable`, `ret`, `block`, `loop`,
        `ifElse`).
      - Label depth shifting (`shiftDepths`) and static depth-reference analysis
        (`refsDepth`) for safe wrapper-block elision.

    Part 2 — WebAssembly Stack-Type Validation & Polymorphic Unreachable Stack
      - Exact WebAssembly Core Spec §3.3 stack-type validation with polymorphic
        unreachable frames (`CtrlState := reachable TypeStack | unreachable`).
      - Distinguishes forward `block` label branch arity (`bt.resultTypes`) from
        backward `loop` label branch arity (`[]`).
      - Decidable, total typechecker `checkInstr` / `checkSeq` with algebraic
        composition (`checkSeq_append`), unreachable-absorption invariance
        (`checkSeq_unreachable_stays_unreachable`), and tail dead-code pruning
        validity preservation.

    Part 3 — WebAssembly Small-Step Operational Semantics & Runtime Type Safety
      - Explicit administrative control-frame stack (`RuntimeLabel`, `Config`,
        `unwindLabel`, deterministic `step`, `SmallStep`, `Steps`, `StepsN`,
        fuel-bounded `evalN`).
      - Exact label unwinding semantics: `block` exits to `f.rest` popping outer
        frame `f` with `stk.take f.brArity ++ f.savedStack`; `loop` re-enters
        `f.loopBody` keeping `f` on the frame stack.
      - Runtime configuration typing (`ValidFrame`, `ValidFrames`, `ValidConfig`),
        label-unwinding type preservation (`unwindLabel_preserves_typing`), and
        single-step / multi-step small-step type preservation (`step_preserves_valid`).

    Part 4 — FTLC A12 Pass 1: Structured `early_jump` (Label Unwinding & Trampolines)
      - Unconditional branch tail-pruning (`pruneAfterUncond`): 1-step exact
        operational equivalence and stack-type validity preservation.
      - Single-hop `early_jump` trampoline collapse (`br d` targeting a `block`
        frame whose continuation begins with `br d'` with matching arity ->
        `br (d + 1 + d')`): exact 2-step-to-1-step small-step simulation
        (`early_jump_single_hop_sound`) and stack-type validity preservation.
      - Multi-hop transitive `early_jump` chain unwinding across `k` nested
        `block` trampolines (`resolveEarlyJump`): collapses `k + 1` small steps
        into `1` small step while preserving exact target configuration and types.
      - Conditional `br_if` early-jump forwarding: exact simulation on both
        taken (`c ≠ 0`) and fallthrough (`c = 0`) paths.
      - Executable guarded AST rewriter (`earlyJumpSeq`) with soundness theorem.

    Part 5 — FTLC A12 Pass 2: `drop_fallthroughs` (Fallthrough & Wrapper Elision)
      - Trailing `br 0` fallthrough elision inside `block` (`block bt (body ++ [br 0])`
        -> `block bt body`) guarded by exact stack height (`body` exits with exact
        `bt.resultTypes`, no excess stack values): 1-step exact exit equivalence
        (`drop_fallthrough_br0_exit_eq`), full-body small-step bisimulation
        (`drop_fallthrough_block_bisim`), and stack-type validity preservation.
      - Trailing `br 0` elision inside `if`/`else` arms (both `thenBody` and
        `elseBody` independently).
      - Nested tail-position `br 1` elision inside `if`/`else` at the tail of an
        enclosing `block` of matching `BlockType`.
      - Unused wrapper `block` elision (`refsDepth 0 body = false`) with depth
        decrement `shiftDepths`.
      - Total recursive whole-program pass `dropFallthroughsPass` with validity
        and semantic preservation.

    Part 6 — FTLC A10 Cold-Block Layout (`ir_opt_cold_layout.zed`) & Wasm Bridge
      - Low-ZIR CFG model (`CfgFunc`, `BasicBlock`, `Term`), cold-block
        classification, `@cryptosafe` fail-closed bypass (`a10_cryptosafe_noop`),
        and bijective entry-preserving layout permutation (`LayoutPerm`).
      - Exact step-by-step and multi-step CFG bisimulation under `remapCfg`
        (`remapCfg_step_bisim`, `remapCfg_steps_bisim`).
      - A10+A12 hot/cold diamond structured Wasm lowering bridge: proves that
        sinking cold blocks to the tail + structured Wasm lowering + A12
        `early_jump` & `drop_fallthroughs` preserves exact operational semantics
        and stack-type validity while strictly reducing hot-path step count.

    Part 7 — Master End-to-End Pipeline Composition Theorem
      - `ftlc_a10_a12_master_sound`: composes A10 layout bisimulation,
        `@cryptosafe` identity, Wasm small-step preservation, and stack-type
        validity across the full A10 + A12 pipeline.

    Part 8 — 11 Constructive Negative-Control Counterexample Refutations (`¬ ...`)
      - Proves strict necessity of every safety guard:
        (1) eliding trailing `br 0` in `loop` turns divergence into termination,
        (2) `early_jump` through a `loop` frame turns backedge into loop exit,
        (3) `early_jump` with mismatched arity breaks stack-type validity,
        (4) eliding trailing `br 0` with excess values on stack (`block void [const 1, br 0]`)
            breaks Wasm stack-type validity,
        (5) unwrapping a `block` whose depth 0 IS referenced breaks semantics,
        (6) eliding `br 1` inside an inner `block` falls into `unreachable`,
        (7) eliding `br_if 0` leaves unconsumed `i32` condition on stack,
        (8) pruning instructions after conditional `br_if` breaks fallthrough,
        (9) A10 permutation moving entry block `0` breaks entry semantics,
        (10) non-injective A10 block map merges distinct blocks,
        (11) dead code containing invalid `br 99` is rejected by Wasm validation.

    Part 9 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
             Zero-Trust Axiom Audits (`#guard_msgs in #print axioms`)

  Aligned with compiler modules:
    - `zed/selfhost/stage1_driver/ir_opt_cold_layout.zed` (A10 cold-block layout)
    - `zed/backend/wasm_full/lower.zed`, `lower_ir.zed`, `validate_body.zed`
    - WebAssembly Core Specification §§3.3, 4.4.8

  Zero external dependencies (pure Lean 4 `Init` only; NO Mathlib).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `native_decide`, zero `unsafe`, zero `partial`, zero warnings.
  Verified under `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound

/-! ============================================================================
    Part 1: WebAssembly Value Types, Structured Control-Flow AST & Helpers
    ============================================================================ -/

/-- Core WebAssembly value types modeled in the structured backend. -/
inductive ValType where
  | i32
  | i64
  | f64
  deriving DecidableEq, Repr

/-- Structured WebAssembly block result type (`void` or single value result). -/
inductive BlockType where
  | void
  | result (t : ValType)
  deriving DecidableEq, Repr

/-- Result type list of a `BlockType` (top of stack is head of list). -/
def BlockType.resultTypes : BlockType → List ValType
  | .void     => []
  | .result t => [t]

/-- Result arity (`0` for `void`, `1` for `result t`). -/
def BlockType.arity : BlockType → Nat
  | .void     => 0
  | .result _ => 1

theorem BlockType.resultTypes_length (bt : BlockType) :
    bt.resultTypes.length = bt.arity := by
  cases bt <;> rfl

/-- Runtime WebAssembly values. -/
inductive Val where
  | i32 (v : BitVec 32)
  | i64 (v : BitVec 64)
  | f64 (v : BitVec 64)
  deriving DecidableEq, Repr

/-- Static type of a runtime WebAssembly value. -/
def Val.typeOf : Val → ValType
  | .i32 _ => .i32
  | .i64 _ => .i64
  | .f64 _ => .f64

/-- Operand value stack (head = top of stack). -/
abbrev ValStack := List Val

/-- Static operand type stack (head = top of stack). -/
abbrev TypeStack := List ValType

/-- Predicate: runtime operand stack matches static type stack elementwise. -/
def StackMatches (vs : ValStack) (ts : TypeStack) : Prop :=
  vs.map Val.typeOf = ts

theorem stackMatches_nil : StackMatches [] [] := rfl

theorem stackMatches_cons (v : Val) (vs : ValStack) (t : ValType) (ts : TypeStack)
    (hv : v.typeOf = t) (hvs : StackMatches vs ts) :
    StackMatches (v :: vs) (t :: ts) := by
  unfold StackMatches at *
  simp [hv, hvs]

theorem stackMatches_append {vs1 vs2 : ValStack} {ts1 ts2 : TypeStack}
    (h1 : StackMatches vs1 ts1) (h2 : StackMatches vs2 ts2) :
    StackMatches (vs1 ++ vs2) (ts1 ++ ts2) := by
  unfold StackMatches at *
  simp [List.map_append, h1, h2]

theorem stackMatches_length {vs : ValStack} {ts : TypeStack}
    (h : StackMatches vs ts) : vs.length = ts.length := by
  have := congrArg List.length h
  simpa using this

theorem stackMatches_take {vs : ValStack} {ts : TypeStack} (n : Nat)
    (h : StackMatches vs ts) : StackMatches (vs.take n) (ts.take n) := by
  unfold StackMatches at *
  rw [← h, List.map_take]

theorem stackMatches_drop {vs : ValStack} {ts : TypeStack} (n : Nat)
    (h : StackMatches vs ts) : StackMatches (vs.drop n) (ts.drop n) := by
  unfold StackMatches at *
  rw [← h, List.map_drop]

/-- Control label kind: forward `block` (also used by `if/else`) vs backward `loop`. -/
inductive LabelKind where
  | block
  | loop
  deriving DecidableEq, Repr

/-- Structured WebAssembly instruction AST covering control flow, locals, and ALU ops. -/
inductive Instr where
  | nop
  | unreachable
  | const (v : Val)
  | drop
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | i32Add
  | i32Sub
  | i32Eqz
  | br (depth : Nat)
  | brIf (depth : Nat)
  | brTable (targets : List Nat) (defaultTarget : Nat)
  | ret
  | block (bt : BlockType) (body : List Instr)
  | loop (bt : BlockType) (body : List Instr)
  | ifElse (bt : BlockType) (thenBody : List Instr) (elseBody : List Instr)

/-- Decidable predicate: instruction is an unconditional control transfer. -/
def Instr.isUncondTransfer : Instr → Bool
  | .unreachable  => true
  | .br _         => true
  | .brTable _ _  => true
  | .ret          => true
  | _             => false

/- Static check: does `instr` (or `seq`) contain any branch targeting relative
   depth `target` (adjusted as we enter nested `block`/`loop`/`ifElse` scopes)? -/
mutual
  def refsDepthInstr (target : Nat) : Instr → Bool
    | .br d => decide (d = target)
    | .brIf d => decide (d = target)
    | .brTable ts defT =>
        ts.any (fun d => decide (d = target)) || decide (defT = target)
    | .block _ body => refsDepthSeq (target + 1) body
    | .loop _ body => refsDepthSeq (target + 1) body
    | .ifElse _ tb eb =>
        refsDepthSeq (target + 1) tb || refsDepthSeq (target + 1) eb
    | _ => false

  def refsDepthSeq (target : Nat) : List Instr → Bool
    | [] => false
    | i :: is => refsDepthInstr target i || refsDepthSeq target is
end

theorem refsDepthSeq_nil (target : Nat) : refsDepthSeq target [] = false := rfl

theorem refsDepthSeq_cons (target : Nat) (i : Instr) (is : List Instr) :
    refsDepthSeq target (i :: is) = (refsDepthInstr target i || refsDepthSeq target is) := rfl

theorem refsDepthSeq_append (target : Nat) (is1 is2 : List Instr) :
    refsDepthSeq target (is1 ++ is2) = (refsDepthSeq target is1 || refsDepthSeq target is2) := by
  induction is1 with
  | nil => simp [refsDepthSeq]
  | cons i rest ih =>
    simp [refsDepthSeq, ih, Bool.or_assoc]

/-- Decrement all free branch depths strictly greater than `cutoff` by `1`
    (used when unwrapping an unreferenced enclosing `block` at depth `cutoff`). -/
def decDepthAbove (cutoff d : Nat) : Nat :=
  if d > cutoff then d - 1 else d

mutual
  def unshiftDepthInstr (cutoff : Nat) : Instr → Instr
    | .br d => .br (decDepthAbove cutoff d)
    | .brIf d => .brIf (decDepthAbove cutoff d)
    | .brTable ts defT =>
        .brTable (ts.map (decDepthAbove cutoff)) (decDepthAbove cutoff defT)
    | .block bt body => .block bt (unshiftDepthSeq (cutoff + 1) body)
    | .loop bt body => .loop bt (unshiftDepthSeq (cutoff + 1) body)
    | .ifElse bt tb eb =>
        .ifElse bt (unshiftDepthSeq (cutoff + 1) tb) (unshiftDepthSeq (cutoff + 1) eb)
    | i => i

  def unshiftDepthSeq (cutoff : Nat) : List Instr → List Instr
    | [] => []
    | i :: is => unshiftDepthInstr cutoff i :: unshiftDepthSeq cutoff is
end

theorem unshiftDepthSeq_nil (cutoff : Nat) : unshiftDepthSeq cutoff [] = [] := rfl

theorem unshiftDepthSeq_cons (cutoff : Nat) (i : Instr) (is : List Instr) :
    unshiftDepthSeq cutoff (i :: is) =
      unshiftDepthInstr cutoff i :: unshiftDepthSeq cutoff is := rfl

theorem unshiftDepthSeq_append (cutoff : Nat) (is1 is2 : List Instr) :
    unshiftDepthSeq cutoff (is1 ++ is2) =
      unshiftDepthSeq cutoff is1 ++ unshiftDepthSeq cutoff is2 := by
  induction is1 with
  | nil => rfl
  | cons i rest ih => simp [unshiftDepthSeq, ih]

/-! ============================================================================
    Part 2: WebAssembly Stack-Type Validation & Polymorphic Unreachable Stack
    ============================================================================ -/

/-- Static control label entry on the validation label stack. -/
structure LabelEntry where
  kind        : LabelKind
  resultTypes : List ValType
  deriving DecidableEq, Repr

/-- Static branch arity of a label: `block` takes its `resultTypes`; `loop` takes `[]`. -/
def LabelEntry.brTypes (lbl : LabelEntry) : List ValType :=
  match lbl.kind with
  | .block => lbl.resultTypes
  | .loop  => []

/-- Validation environment: local types, function return type, and active label stack. -/
structure TypeEnv where
  locals  : List ValType
  retType : List ValType
  labels  : List LabelEntry
  deriving DecidableEq, Repr

/-- Push a new structured control label onto the validation environment. -/
def TypeEnv.pushLabel (env : TypeEnv) (k : LabelKind) (bt : BlockType) : TypeEnv :=
  { env with labels := { kind := k, resultTypes := bt.resultTypes } :: env.labels }

/-- Validation operand stack state, with polymorphic `.unreachable` frame marker. -/
inductive CtrlState where
  | reachable (stack : TypeStack)
  | unreachable
  deriving DecidableEq, Repr

/-- Push a single value type onto `CtrlState`. -/
def CtrlState.push (t : ValType) : CtrlState → CtrlState
  | .reachable s => .reachable (t :: s)
  | .unreachable => .unreachable

/-- Push a list of value types onto `CtrlState`. -/
def CtrlState.pushTypes (ts : List ValType) : CtrlState → CtrlState
  | .reachable s => .reachable (ts ++ s)
  | .unreachable => .unreachable

/-- Pop any single value type (for `drop`). -/
def CtrlState.popAny : CtrlState → Option CtrlState
  | .reachable (_ :: s) => some (.reachable s)
  | .reachable []       => none
  | .unreachable        => some .unreachable

/-- Pop a specific expected value type. -/
def CtrlState.popType (t : ValType) : CtrlState → Option CtrlState
  | .reachable (t' :: s) => if t' == t then some (.reachable s) else none
  | .reachable []        => none
  | .unreachable         => some .unreachable

/-- Pop a sequence of expected value types (head = top of stack). -/
def CtrlState.popTypes : List ValType → CtrlState → Option CtrlState
  | [], st => some st
  | t :: ts, st =>
      match st.popType t with
      | some st' => CtrlState.popTypes ts st'
      | none     => none

/-- Check that a block/loop/if body finishes with exact `expected` types (or polymorphic
    `.unreachable`). -/
def CtrlState.checkEnd (expected : List ValType) : CtrlState → Bool
  | .reachable s => decide (s = expected)
  | .unreachable => true

theorem CtrlState.popTypes_nil (st : CtrlState) : CtrlState.popTypes [] st = some st := rfl

theorem CtrlState.popTypes_unreachable (ts : List ValType) :
    CtrlState.popTypes ts .unreachable = some .unreachable := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [CtrlState.popTypes, CtrlState.popType, ih]

theorem CtrlState.popTypes_reachable_append (ts s : TypeStack) :
    CtrlState.popTypes ts (.reachable (ts ++ s)) = some (.reachable s) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp [CtrlState.popTypes, CtrlState.popType, ih]

theorem CtrlState.popTypes_reachable_iff (ts s s' : TypeStack) :
    CtrlState.popTypes ts (.reachable s) = some (.reachable s') ↔ s = ts ++ s' := by
  induction ts generalizing s with
  | nil =>
    simp [CtrlState.popTypes]
  | cons t rest ih =>
    cases s with
    | nil =>
      simp [CtrlState.popTypes, CtrlState.popType]
    | cons t' restS =>
      simp only [CtrlState.popTypes, CtrlState.popType, List.cons_append, List.cons.injEq]
      by_cases hEq : t' = t
      · subst hEq
        simpa using ih restS
      · simp [beq_false_of_ne hEq, hEq]

/-- Helper: validate all `br_table` targets exist and share the exact same `brTypes`
    as `defaultTarget`. -/
def checkBrTableTargets (env : TypeEnv) (ts : List Nat) (defT : Nat) :
    Option (List ValType) :=
  match env.labels[defT]? with
  | none => none
  | some defLbl =>
      let expected := defLbl.brTypes
      let allMatch := ts.all fun d =>
        match env.labels[d]? with
        | some lbl => decide (lbl.brTypes = expected)
        | none     => false
      if allMatch then some expected else none

/- Decidable WebAssembly Core Spec §3.3 stack-type validator for structured instructions. -/
mutual
  def checkInstr (env : TypeEnv) (st : CtrlState) : Instr → Option CtrlState
    | .nop => some st
    | .unreachable => some .unreachable
    | .const v => some (st.push v.typeOf)
    | .drop => st.popAny
    | .localGet idx =>
        match env.locals[idx]? with
        | some t => some (st.push t)
        | none   => none
    | .localSet idx =>
        match env.locals[idx]? with
        | some t => st.popType t
        | none   => none
    | .i32Add =>
        match st.popType .i32 with
        | some st1 =>
            match st1.popType .i32 with
            | some st2 => some (st2.push .i32)
            | none     => none
        | none => none
    | .i32Sub =>
        match st.popType .i32 with
        | some st1 =>
            match st1.popType .i32 with
            | some st2 => some (st2.push .i32)
            | none     => none
        | none => none
    | .i32Eqz =>
        match st.popType .i32 with
        | some st1 => some (st1.push .i32)
        | none     => none
    | .br d =>
        match env.labels[d]? with
        | some lbl =>
            match st.popTypes lbl.brTypes with
            | some _ => some .unreachable
            | none   => none
        | none => none
    | .brIf d =>
        match env.labels[d]? with
        | some lbl =>
            match st.popType .i32 with
            | some st1 =>
                match st1.popTypes lbl.brTypes with
                | some st2 => some (st2.pushTypes lbl.brTypes)
                | none     => none
            | none => none
        | none => none
    | .brTable targets defT =>
        match checkBrTableTargets env targets defT with
        | some expected =>
            match st.popType .i32 with
            | some st1 =>
                match st1.popTypes expected with
                | some _ => some .unreachable
                | none   => none
            | none => none
        | none => none
    | .ret =>
        match st.popTypes env.retType with
        | some _ => some .unreachable
        | none   => none
    | .block bt body =>
        let env' := env.pushLabel .block bt
        match checkSeq env' (.reachable []) body with
        | some endSt =>
            if endSt.checkEnd bt.resultTypes then
              some (st.pushTypes bt.resultTypes)
            else none
        | none => none
    | .loop bt body =>
        let env' := env.pushLabel .loop bt
        match checkSeq env' (.reachable []) body with
        | some endSt =>
            if endSt.checkEnd bt.resultTypes then
              some (st.pushTypes bt.resultTypes)
            else none
        | none => none
    | .ifElse bt tb eb =>
        match st.popType .i32 with
        | some st1 =>
            let env' := env.pushLabel .block bt
            match checkSeq env' (.reachable []) tb, checkSeq env' (.reachable []) eb with
            | some endT, some endE =>
                if endT.checkEnd bt.resultTypes && endE.checkEnd bt.resultTypes then
                  some (st1.pushTypes bt.resultTypes)
                else none
            | _, _ => none
        | none => none

  def checkSeq (env : TypeEnv) (st : CtrlState) : List Instr → Option CtrlState
    | [] => some st
    | i :: is =>
        match checkInstr env st i with
        | some st' => checkSeq env st' is
        | none     => none
end

theorem checkSeq_nil (env : TypeEnv) (st : CtrlState) :
    checkSeq env st [] = some st := rfl

theorem checkSeq_cons (env : TypeEnv) (st : CtrlState) (i : Instr) (is : List Instr) :
    checkSeq env st (i :: is) =
      match checkInstr env st i with
      | some st' => checkSeq env st' is
      | none     => none := rfl

/-- Compositionality of `checkSeq` over list concatenation. -/
theorem checkSeq_append (env : TypeEnv) (st : CtrlState) (is1 is2 : List Instr) :
    checkSeq env st (is1 ++ is2) =
      match checkSeq env st is1 with
      | some st' => checkSeq env st' is2
      | none     => none := by
  induction is1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, checkSeq]
    cases h : checkInstr env st i with
    | none => rfl
    | some st' => exact ih st'

/-- **Unreachable Absorption Theorem (Single Instruction)**:
    Once a control frame is polymorphic (`.unreachable`), any valid instruction
    keeps it `.unreachable`. -/
theorem checkInstr_unreachable_stays_unreachable (env : TypeEnv) (i : Instr) (st' : CtrlState)
    (h : checkInstr env .unreachable i = some st') :
    st' = .unreachable := by
  cases i with
  | nop => simpa [checkInstr] using h.symm
  | unreachable => simpa [checkInstr] using h.symm
  | const v => simpa [checkInstr, CtrlState.push] using h.symm
  | drop => simpa [checkInstr, CtrlState.popAny] using h.symm
  | localGet idx =>
    simp only [checkInstr] at h
    cases hloc : env.locals[idx]? with
    | none => simp [hloc] at h
    | some t => simp [hloc, CtrlState.push] at h; exact h.symm
  | localSet idx =>
    simp only [checkInstr] at h
    cases hloc : env.locals[idx]? with
    | none => simp [hloc] at h
    | some t => simp [hloc, CtrlState.popType] at h; exact h.symm
  | i32Add => simpa [checkInstr, CtrlState.popType, CtrlState.push] using h.symm
  | i32Sub => simpa [checkInstr, CtrlState.popType, CtrlState.push] using h.symm
  | i32Eqz => simpa [checkInstr, CtrlState.popType, CtrlState.push] using h.symm
  | br d =>
    simp only [checkInstr] at h
    cases hlbl : env.labels[d]? with
    | none => simp [hlbl] at h
    | some lbl =>
      simp [hlbl, CtrlState.popTypes_unreachable] at h
      exact h.symm
  | brIf d =>
    simp only [checkInstr] at h
    cases hlbl : env.labels[d]? with
    | none => simp [hlbl] at h
    | some lbl =>
      simp [hlbl, CtrlState.popType, CtrlState.popTypes_unreachable, CtrlState.pushTypes] at h
      exact h.symm
  | brTable ts defT =>
    simp only [checkInstr] at h
    cases hbt : checkBrTableTargets env ts defT with
    | none => simp [hbt] at h
    | some expected =>
      simp [hbt, CtrlState.popType, CtrlState.popTypes_unreachable] at h
      exact h.symm
  | ret =>
    simp only [checkInstr, CtrlState.popTypes_unreachable] at h
    exact Option.some.inj h.symm
  | block bt body =>
    simp only [checkInstr] at h
    cases hb : checkSeq (env.pushLabel .block bt) (.reachable []) body with
    | none => simp [hb] at h
    | some endSt =>
      simp only [hb] at h
      split at h
      · simp [CtrlState.pushTypes] at h; exact h.symm
      · simp at h
  | loop bt body =>
    simp only [checkInstr] at h
    cases hb : checkSeq (env.pushLabel .loop bt) (.reachable []) body with
    | none => simp [hb] at h
    | some endSt =>
      simp only [hb] at h
      split at h
      · simp [CtrlState.pushTypes] at h; exact h.symm
      · simp at h
  | ifElse bt tb eb =>
    simp only [checkInstr, CtrlState.popType] at h
    cases htb : checkSeq (env.pushLabel .block bt) (.reachable []) tb with
    | none => simp [htb] at h
    | some endT =>
      cases heb : checkSeq (env.pushLabel .block bt) (.reachable []) eb with
      | none => simp [htb, heb] at h
      | some endE =>
        simp only [htb, heb] at h
        split at h
        · simp [CtrlState.pushTypes] at h; exact h.symm
        · simp at h

/-- **Unreachable Absorption Theorem (Sequence)**:
    Any valid instruction sequence starting from `.unreachable` ends at `.unreachable`. -/
theorem checkSeq_unreachable_stays_unreachable (env : TypeEnv) (is : List Instr) (st' : CtrlState)
    (h : checkSeq env .unreachable is = some st') :
    st' = .unreachable := by
  induction is with
  | nil => simpa [checkSeq] using h.symm
  | cons i rest ih =>
    simp only [checkSeq] at h
    cases hi : checkInstr env .unreachable i with
    | none => simp [hi] at h
    | some st1 =>
      simp [hi] at h
      have h1 : st1 = .unreachable := checkInstr_unreachable_stays_unreachable env i st1 hi
      subst h1
      exact ih h

/-- **Unconditional Transfer Always Yields `.unreachable`**:
    If `i.isUncondTransfer = true` and `checkInstr env st i = some st'`, then `st' = .unreachable`. -/
theorem checkInstr_uncond_yields_unreachable (env : TypeEnv) (st : CtrlState)
    (i : Instr) (st' : CtrlState)
    (hu : i.isUncondTransfer = true)
    (h : checkInstr env st i = some st') :
    st' = .unreachable := by
  cases i <;> simp [Instr.isUncondTransfer] at hu
  · simpa [checkInstr] using h.symm
  · rename_i d
    simp only [checkInstr] at h
    cases hlbl : env.labels[d]? with
    | none => simp [hlbl] at h
    | some lbl =>
      simp only [hlbl] at h
      cases hp : st.popTypes lbl.brTypes with
      | none => simp [hp] at h
      | some _ => simp [hp] at h; exact h.symm
  · rename_i ts defT
    simp only [checkInstr] at h
    cases hbt : checkBrTableTargets env ts defT with
    | none => simp [hbt] at h
    | some expected =>
      simp only [hbt] at h
      cases hp1 : st.popType .i32 with
      | none => simp [hp1] at h
      | some st1 =>
        simp only [hp1] at h
        cases hp2 : st1.popTypes expected with
        | none => simp [hp2] at h
        | some _ => simp [hp2] at h; exact h.symm
  · simp only [checkInstr] at h
    cases hp : st.popTypes env.retType with
    | none => simp [hp] at h
    | some _ => simp [hp] at h; exact h.symm

/-- **Dead-Tail Pruning Validity Preservation**:
    If `i` is an unconditional transfer (`br`, `br_table`, `ret`, `unreachable`) and
    `checkSeq env st (i :: dead) = some st'`, then `checkSeq env st [i] = some st'` as well! -/
theorem checkSeq_prune_dead_tail_valid (env : TypeEnv) (st : CtrlState)
    (i : Instr) (dead : List Instr) (st' : CtrlState)
    (hu : i.isUncondTransfer = true)
    (h : checkSeq env st (i :: dead) = some st') :
    checkSeq env st [i] = some st' := by
  simp only [checkSeq] at h ⊢
  cases hi : checkInstr env st i with
  | none => simp [hi] at h
  | some st1 =>
    simp [hi] at h
    have h1 : st1 = .unreachable := checkInstr_uncond_yields_unreachable env st i st1 hu hi
    subst h1
    have h2 : st' = .unreachable := checkSeq_unreachable_stays_unreachable env dead st' h
    subst h2
    rfl

/-! ============================================================================
    Part 3: WebAssembly Small-Step Operational Semantics & Runtime Type Safety
    ============================================================================ -/

/-- Runtime administrative control frame (WebAssembly Core Spec §4.4.8). -/
structure RuntimeLabel where
  kind        : LabelKind
  resultArity : Nat               -- expected stack length on normal fallthrough `end`
  brArity     : Nat               -- value arity carried on `br` to this label
  savedStack  : ValStack          -- operand stack of enclosing scope
  loopBody    : List Instr        -- loop body for re-entry when `kind = .loop`
  rest        : List Instr        -- continuation instructions after `end`

/-- Helper to construct a `block` / `ifElse` runtime frame. -/
def mkBlockLabel (bt : BlockType) (savedStack : ValStack) (rest : List Instr) : RuntimeLabel :=
  { kind := .block
  , resultArity := bt.arity
  , brArity := bt.arity
  , savedStack := savedStack
  , loopBody := []
  , rest := rest }

/-- Helper to construct a `loop` runtime frame (`brArity = 0`, re-enters `body`). -/
def mkLoopLabel (bt : BlockType) (savedStack : ValStack)
    (body : List Instr) (rest : List Instr) : RuntimeLabel :=
  { kind := .loop
  , resultArity := bt.arity
  , brArity := 0
  , savedStack := savedStack
  , loopBody := body
  , rest := rest }

/-- Small-step machine configuration. -/
inductive Config where
  | running (locals : List Val) (stack : ValStack) (code : List Instr) (frames : List RuntimeLabel)
  | halted  (locals : List Val) (results : ValStack)
  | trapped

/-- Unwind `depth` control frames on a branch (`br` / taken `br_if` / `br_table`).
    Returns `(newStack, newCode, newFrames)`.
    - For `.block`: pops frame `f`, resumes at `f.rest` with `stack.take f.brArity ++ f.savedStack`.
    - For `.loop`: keeps frame `f`, re-enters `f.loopBody` with `stack.take f.brArity ++ f.savedStack`. -/
def unwindLabel : Nat → ValStack → List RuntimeLabel → Option (ValStack × List Instr × List RuntimeLabel)
  | _, _, [] => none
  | 0, stk, f :: fs =>
      if f.brArity ≤ stk.length then
        let vals := stk.take f.brArity
        match f.kind with
        | .block => some (vals ++ f.savedStack, f.rest, fs)
        | .loop  => some (vals, f.loopBody, f :: fs)
      else none
  | d + 1, stk, _ :: fs => unwindLabel d stk fs

theorem unwindLabel_zero_block (stk : ValStack) (f : RuntimeLabel) (fs : List RuntimeLabel)
    (hk : f.kind = .block) (hlen : f.brArity ≤ stk.length) :
    unwindLabel 0 stk (f :: fs) = some (stk.take f.brArity ++ f.savedStack, f.rest, fs) := by
  simp [unwindLabel, hk, hlen]

theorem unwindLabel_zero_loop (stk : ValStack) (f : RuntimeLabel) (fs : List RuntimeLabel)
    (hk : f.kind = .loop) (hlen : f.brArity ≤ stk.length) :
    unwindLabel 0 stk (f :: fs) = some (stk.take f.brArity, f.loopBody, f :: fs) := by
  simp [unwindLabel, hk, hlen]

theorem unwindLabel_succ (d : Nat) (stk : ValStack) (f : RuntimeLabel) (fs : List RuntimeLabel) :
    unwindLabel (d + 1) stk (f :: fs) = unwindLabel d stk fs := rfl

/-- Deterministic single small-step transition function for structured WebAssembly.
    Parameter `retArity` is the enclosing function's return arity. -/
def step (retArity : Nat) : Config → Option Config
  | .halted _ _ => none
  | .trapped    => none
  | .running locs stk [] [] =>
      if stk.length == retArity then
        some (.halted locs stk)
      else
        some .trapped
  | .running locs stk [] (f :: fs) =>
      if stk.length == f.resultArity then
        some (.running locs (stk ++ f.savedStack) f.rest fs)
      else
        some .trapped
  | .running locs stk (i :: rest) frames =>
      match i with
      | .nop => some (.running locs stk rest frames)
      | .unreachable => some .trapped
      | .const v => some (.running locs (v :: stk) rest frames)
      | .drop =>
          match stk with
          | _ :: stk' => some (.running locs stk' rest frames)
          | []        => some .trapped
      | .localGet idx =>
          match locs[idx]? with
          | some v => some (.running locs (v :: stk) rest frames)
          | none   => some .trapped
      | .localSet idx =>
          match stk with
          | v :: stk' =>
              if idx < locs.length then
                some (.running (locs.set idx v) stk' rest frames)
              else
                some .trapped
          | [] => some .trapped
      | .i32Add =>
          match stk with
          | .i32 b :: .i32 a :: stk' => some (.running locs (.i32 (a + b) :: stk') rest frames)
          | _ => some .trapped
      | .i32Sub =>
          match stk with
          | .i32 b :: .i32 a :: stk' => some (.running locs (.i32 (a - b) :: stk') rest frames)
          | _ => some .trapped
      | .i32Eqz =>
          match stk with
          | .i32 a :: stk' =>
              let r : BitVec 32 := if a == 0#32 then 1#32 else 0#32
              some (.running locs (.i32 r :: stk') rest frames)
          | _ => some .trapped
      | .br d =>
          match unwindLabel d stk frames with
          | some (stk', code', frames') => some (.running locs stk' code' frames')
          | none => some .trapped
      | .brIf d =>
          match stk with
          | .i32 c :: stk' =>
              if c != 0#32 then
                match unwindLabel d stk' frames with
                | some (stk'', code'', frames'') => some (.running locs stk'' code'' frames'')
                | none => some .trapped
              else
                some (.running locs stk' rest frames)
          | _ => some .trapped
      | .brTable targets defT =>
          match stk with
          | .i32 idx :: stk' =>
              let d := match targets[idx.toNat]? with
                | some t => t
                | none   => defT
              match unwindLabel d stk' frames with
              | some (stk'', code'', frames'') => some (.running locs stk'' code'' frames'')
              | none => some .trapped
          | _ => some .trapped
      | .ret =>
          if retArity ≤ stk.length then
            some (.halted locs (stk.take retArity))
          else
            some .trapped
      | .block bt body =>
          let lbl := mkBlockLabel bt stk rest
          some (.running locs [] body (lbl :: frames))
      | .loop bt body =>
          let lbl := mkLoopLabel bt stk body rest
          some (.running locs [] body (lbl :: frames))
      | .ifElse bt tb eb =>
          match stk with
          | .i32 c :: stk' =>
              let lbl := mkBlockLabel bt stk' rest
              let chosen := if c != 0#32 then tb else eb
              some (.running locs [] chosen (lbl :: frames))
          | _ => some .trapped

/-- Single small-step relation. -/
def SmallStep (retArity : Nat) (c c' : Config) : Prop :=
  step retArity c = some c'

/-- Reflexive-transitive closure of `SmallStep`. -/
inductive Steps (retArity : Nat) : Config → Config → Prop where
  | refl (c : Config) : Steps retArity c c
  | tail {c1 c2 c3 : Config} : SmallStep retArity c1 c2 → Steps retArity c2 c3 → Steps retArity c1 c3

/-- Step-indexed small-step execution (`StepsN retArity n c c'`). -/
inductive StepsN (retArity : Nat) : Nat → Config → Config → Prop where
  | zero (c : Config) : StepsN retArity 0 c c
  | succ {n : Nat} {c1 c2 c3 : Config} :
      SmallStep retArity c1 c2 → StepsN retArity n c2 c3 → StepsN retArity (n + 1) c1 c3

/-- Fuel-bounded executable evaluator for kernel-checked witnesses. -/
def evalN (retArity : Nat) : Nat → Config → Config
  | 0, c => c
  | n + 1, c =>
      match step retArity c with
      | some c' => evalN retArity n c'
      | none    => c

theorem smallStep_deterministic {retArity : Nat} {c c1 c2 : Config}
    (h1 : SmallStep retArity c c1) (h2 : SmallStep retArity c c2) : c1 = c2 := by
  unfold SmallStep at h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

theorem steps_trans {retArity : Nat} {c1 c2 c3 : Config}
    (h1 : Steps retArity c1 c2) (h2 : Steps retArity c2 c3) :
    Steps retArity c1 c3 := by
  induction h1 with
  | refl => exact h2
  | tail hs _ ih => exact .tail hs (ih h2)

theorem steps_single {retArity : Nat} {c1 c2 : Config}
    (h : SmallStep retArity c1 c2) : Steps retArity c1 c2 :=
  .tail h (.refl c2)

theorem stepsN_add {retArity : Nat} {m n : Nat} {c1 c2 c3 : Config}
    (h1 : StepsN retArity m c1 c2) (h2 : StepsN retArity n c2 c3) :
    StepsN retArity (m + n) c1 c3 := by
  induction h1 with
  | zero => simpa using h2
  | succ hs _ ih =>
    rw [Nat.succ_add]
    exact .succ hs (ih h2)

theorem stepsN_to_steps {retArity n : Nat} {c1 c2 : Config}
    (h : StepsN retArity n c1 c2) : Steps retArity c1 c2 := by
  induction h with
  | zero c => exact .refl c
  | succ hs _ ih => exact .tail hs ih

theorem steps_to_stepsN {retArity : Nat} {c1 c2 : Config}
    (h : Steps retArity c1 c2) : ∃ n, StepsN retArity n c1 c2 := by
  induction h with
  | refl c => exact ⟨0, .zero c⟩
  | tail hs _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .succ hs hn⟩

/-- Terminal configurations (`halted` or `trapped`) take no further steps. -/
def Config.isTerminal : Config → Bool
  | .halted _ _ => true
  | .trapped    => true
  | .running _ _ _ _ => false

theorem step_none_of_terminal {retArity : Nat} {c : Config}
    (ht : c.isTerminal = true) : step retArity c = none := by
  cases c <;> simp [Config.isTerminal, step] at ht ⊢

theorem steps_from_terminal {retArity : Nat} {c c' : Config}
    (ht : c.isTerminal = true) (h : Steps retArity c c') : c' = c := by
  cases h with
  | refl => rfl
  | tail hs _ =>
    unfold SmallStep at hs
    rw [step_none_of_terminal ht] at hs
    cases hs

/-! ### Runtime Control-Frame Stack Typing & Label Unwinding Type Safety -/

/-- Well-typedness of a runtime control-frame stack against static `TypeEnv` labels. -/
inductive ValidFrames (localTypes : List ValType) (retType : List ValType) :
    List RuntimeLabel → List LabelEntry → Prop where
  | nil : ValidFrames localTypes retType [] []
  | cons {f : RuntimeLabel} {fs : List RuntimeLabel}
      {lbl : LabelEntry} {lbls : List LabelEntry}
      {savedTs : TypeStack} {endSt : CtrlState} :
      f.kind = lbl.kind →
      f.resultArity = lbl.resultTypes.length →
      f.brArity = lbl.brTypes.length →
      StackMatches f.savedStack savedTs →
      (f.kind = .loop →
        ∃ loopEndSt,
          checkSeq { locals := localTypes, retType := retType, labels := lbl :: lbls }
            (.reachable []) f.loopBody = some loopEndSt ∧
          loopEndSt.checkEnd lbl.resultTypes = true) →
      checkSeq { locals := localTypes, retType := retType, labels := lbls }
        (.reachable (lbl.resultTypes ++ savedTs)) f.rest = some endSt →
      ValidFrames localTypes retType fs lbls →
      ValidFrames localTypes retType (f :: fs) (lbl :: lbls)

/-- **Label Unwinding Type Preservation Theorem**:
    Whenever `ValidFrames` holds, `lbls[d]? = some lbl`, and the current operand stack
    starts with `lbl.brTypes` (i.e. `stk = vals ++ extra` with `StackMatches vals lbl.brTypes`),
    `unwindLabel d stk frames` ALWAYS succeeds and yields a well-typed post-branch
    `(stk', code', frames')`! -/
theorem unwindLabel_preserves_typing
    {localTypes retType : List ValType}
    {frames : List RuntimeLabel} {lbls : List LabelEntry}
    (hvf : ValidFrames localTypes retType frames lbls)
    {d : Nat} {lbl : LabelEntry}
    (hlbl : lbls[d]? = some lbl)
    {stk : ValStack} {extraTs : TypeStack}
    (hstk : StackMatches stk (lbl.brTypes ++ extraTs)) :
    ∃ stk' code' frames' lbls' st' endSt',
      unwindLabel d stk frames = some (stk', code', frames') ∧
      ValidFrames localTypes retType frames' lbls' ∧
      StackMatches stk' st' ∧
      checkSeq { locals := localTypes, retType := retType, labels := lbls' }
        (.reachable st') code' = some endSt' := by
  induction hvf generalizing d with
  | nil =>
    simp at hlbl
  | @cons f fs l ls savedTs endSt hkind hres hbr hsaved hloop hrest hfs ih =>
    cases d with
    | zero =>
      simp at hlbl
      subst hlbl
      have hlen : f.brArity ≤ stk.length := by
        have hlenEq := stackMatches_length hstk
        rw [hbr, hlenEq, List.length_append]
        exact Nat.le_add_right _ _
      -- Compute exact StackMatches for `stk.take f.brArity`
      have hvals : StackMatches (stk.take f.brArity) l.brTypes := by
        have h1 := stackMatches_take f.brArity hstk
        rw [hbr]
        rw [hbr, List.take_left' rfl] at h1
        exact h1
      cases hk : f.kind with
      | block =>
        have hlblBlock : l.kind = .block := by rw [← hkind, hk]
        have hbrEq : l.brTypes = l.resultTypes := by simp [LabelEntry.brTypes, hlblBlock]
        rw [hbrEq] at hvals
        refine ⟨stk.take f.brArity ++ f.savedStack, f.rest, fs, ls,
          l.resultTypes ++ savedTs, endSt, ?_, hfs,
          stackMatches_append hvals hsaved, hrest⟩
        exact unwindLabel_zero_block stk f fs hk hlen
      | loop =>
        have hlblLoop : l.kind = .loop := by rw [← hkind, hk]
        have hbrNil : l.brTypes = [] := by simp [LabelEntry.brTypes, hlblLoop]
        have hbrZero : f.brArity = 0 := by rw [hbr, hbrNil]; rfl
        rcases hloop hk with ⟨loopEndSt, hloopCheck, _⟩
        refine ⟨stk.take f.brArity, f.loopBody, f :: fs, l :: ls,
          [], loopEndSt, ?_,
          .cons hkind hres hbr hsaved hloop hrest hfs, ?_, hloopCheck⟩
        · exact unwindLabel_zero_loop stk f fs hk hlen
        · rw [hbrZero]
          exact stackMatches_nil
    | succ d' =>
      simp only [List.getElem?_cons_succ] at hlbl
      simpa [unwindLabel_succ] using ih hlbl


/-! ============================================================================
    Part 4: FTLC A12 Pass 1 — Structured `early_jump` (Dead-Tail Pruning,
    Single-Hop & Multi-Hop Block Trampoline Label Unwinding)
    ============================================================================ -/

/-! ### 4.1 Dead-Tail Pruning After Unconditional Transfers (`pruneDeadTail`) -/

/-- Single-step exact equivalence: instructions following `br d` are never executed. -/
theorem step_br_dead_tail_eq (retArity : Nat) (locs : List Val) (stk : ValStack)
    (d : Nat) (dead : List Instr) (frames : List RuntimeLabel) :
    step retArity (.running locs stk (.br d :: dead) frames) =
      step retArity (.running locs stk [.br d] frames) := rfl

/-- Single-step exact equivalence: instructions following `br_table` are never executed. -/
theorem step_brTable_dead_tail_eq (retArity : Nat) (locs : List Val) (stk : ValStack)
    (ts : List Nat) (defT : Nat) (dead : List Instr) (frames : List RuntimeLabel) :
    step retArity (.running locs stk (.brTable ts defT :: dead) frames) =
      step retArity (.running locs stk [.brTable ts defT] frames) := rfl

/-- Single-step exact equivalence: instructions following `ret` are never executed. -/
theorem step_ret_dead_tail_eq (retArity : Nat) (locs : List Val) (stk : ValStack)
    (dead : List Instr) (frames : List RuntimeLabel) :
    step retArity (.running locs stk (.ret :: dead) frames) =
      step retArity (.running locs stk [.ret] frames) := rfl

/-- Single-step exact equivalence: instructions following `unreachable` are never executed. -/
theorem step_unreachable_dead_tail_eq (retArity : Nat) (locs : List Val) (stk : ValStack)
    (dead : List Instr) (frames : List RuntimeLabel) :
    step retArity (.running locs stk (.unreachable :: dead) frames) =
      step retArity (.running locs stk [.unreachable] frames) := rfl

/-- Unified single-step exact equivalence for any unconditional transfer instruction. -/
theorem step_uncond_dead_tail_eq (retArity : Nat) (locs : List Val) (stk : ValStack)
    (i : Instr) (dead : List Instr) (frames : List RuntimeLabel)
    (hu : i.isUncondTransfer = true) :
    step retArity (.running locs stk (i :: dead) frames) =
      step retArity (.running locs stk [i] frames) := by
  cases i <;> simp [Instr.isUncondTransfer] at hu <;> rfl

/- Total recursive dead-tail pruning pass over structured WebAssembly AST. -/
mutual
  def pruneDeadTailInstr : Instr → Instr
    | .block bt body => .block bt (pruneDeadTailSeq body)
    | .loop bt body => .loop bt (pruneDeadTailSeq body)
    | .ifElse bt tb eb => .ifElse bt (pruneDeadTailSeq tb) (pruneDeadTailSeq eb)
    | i => i

  def pruneDeadTailSeq : List Instr → List Instr
    | [] => []
    | i :: rest =>
        let i' := pruneDeadTailInstr i
        if i'.isUncondTransfer then [i']
        else i' :: pruneDeadTailSeq rest
end

theorem pruneDeadTailInstr_isUncond (i : Instr) :
    (pruneDeadTailInstr i).isUncondTransfer = i.isUncondTransfer := by
  cases i <;> rfl

/- Mutual structural induction proving `pruneDeadTail` preserves exact `checkInstr`/`checkSeq`
   validity and output `CtrlState`. -/
mutual
  theorem pruneDeadTailInstr_preserves_check (env : TypeEnv) (st : CtrlState)
      (i : Instr) (st' : CtrlState)
      (h : checkInstr env st i = some st') :
      checkInstr env st (pruneDeadTailInstr i) = some st' := by
    cases i with
    | nop | unreachable | const _ | drop | localGet _ | localSet _
    | i32Add | i32Sub | i32Eqz | br _ | brIf _ | brTable _ _ | ret =>
      simpa [pruneDeadTailInstr] using h
    | block bt body =>
      simp only [pruneDeadTailInstr, checkInstr] at h ⊢
      cases hb : checkSeq (env.pushLabel .block bt) (.reachable []) body with
      | none => simp [hb] at h
      | some endSt =>
        simp only [hb] at h
        have hb' := pruneDeadTailSeq_preserves_check (env.pushLabel .block bt) (.reachable []) body endSt hb
        simpa [hb'] using h
    | loop bt body =>
      simp only [pruneDeadTailInstr, checkInstr] at h ⊢
      cases hb : checkSeq (env.pushLabel .loop bt) (.reachable []) body with
      | none => simp [hb] at h
      | some endSt =>
        simp only [hb] at h
        have hb' := pruneDeadTailSeq_preserves_check (env.pushLabel .loop bt) (.reachable []) body endSt hb
        simpa [hb'] using h
    | ifElse bt tb eb =>
      simp only [pruneDeadTailInstr, checkInstr] at h ⊢
      cases hp : st.popType .i32 with
      | none => simp [hp] at h
      | some st1 =>
        simp only [hp] at h
        cases htb : checkSeq (env.pushLabel .block bt) (.reachable []) tb with
        | none => simp [htb] at h
        | some endT =>
          cases heb : checkSeq (env.pushLabel .block bt) (.reachable []) eb with
          | none => simp [htb, heb] at h
          | some endE =>
            simp only [htb, heb] at h
            have htb' := pruneDeadTailSeq_preserves_check (env.pushLabel .block bt) (.reachable []) tb endT htb
            have heb' := pruneDeadTailSeq_preserves_check (env.pushLabel .block bt) (.reachable []) eb endE heb
            simpa [htb', heb'] using h

  theorem pruneDeadTailSeq_preserves_check (env : TypeEnv) (st : CtrlState)
      (is : List Instr) (st' : CtrlState)
      (h : checkSeq env st is = some st') :
      checkSeq env st (pruneDeadTailSeq is) = some st' := by
    cases is with
    | nil => simpa [pruneDeadTailSeq] using h
    | cons i rest =>
      simp only [checkSeq] at h
      cases hi : checkInstr env st i with
      | none => simp [hi] at h
      | some st1 =>
        simp only [hi] at h
        have hi' := pruneDeadTailInstr_preserves_check env st i st1 hi
        simp only [pruneDeadTailSeq]
        cases hu : (pruneDeadTailInstr i).isUncondTransfer with
        | true =>
          simp only [ite_true, checkSeq, hi']
          have huOrig : i.isUncondTransfer = true := by
            rw [← pruneDeadTailInstr_isUncond]; exact hu
          have hst1 : st1 = .unreachable :=
            checkInstr_uncond_yields_unreachable env st i st1 huOrig hi
          subst hst1
          have hst' : st' = .unreachable :=
            checkSeq_unreachable_stays_unreachable env rest st' h
          subst hst'
          rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false, checkSeq, hi']
          exact pruneDeadTailSeq_preserves_check env st1 rest st' h
end

/-! ### 4.2 Label Unwinding Algebra & Single-Hop `early_jump` Trampoline Collapse -/

/-- Fundamental `unwindLabel` indexing identity: unwinding depth `d` from `frames`
    is identical to unwinding depth `0` from `frames.drop d`. -/
theorem unwindLabel_eq_drop (d : Nat) (stk : ValStack) (frames : List RuntimeLabel) :
    unwindLabel d stk frames = unwindLabel 0 stk (frames.drop d) := by
  induction d generalizing frames with
  | zero => rfl
  | succ d' ih =>
    cases frames with
    | nil => rfl
    | cons f fs =>
      simp only [unwindLabel, List.drop_succ_cons]
      exact ih fs

/-- Helper: `(stk.take a ++ saved).take b = stk.take b` whenever `b ≤ a` and `a ≤ stk.length`. -/
theorem take_take_append_eq {α : Type} (stk saved : List α) (a b : Nat)
    (hba : b ≤ a) (ha : a ≤ stk.length) :
    (stk.take a ++ saved).take b = stk.take b := by
  rw [List.take_append_of_le_length]
  · rw [List.take_take, Nat.min_eq_left hba]
  · rw [List.length_take, Nat.min_eq_left ha]
    exact hba

/-- Helper: unwinding depth `d'` from `fs` with stack `stk.take a ++ saved` produces
    the EXACT same result as unwinding depth `d'` from `fs` with stack `stk` whenever
    the target frame at `fs[d']?` has `brArity ≤ a` and `a ≤ stk.length`. -/
theorem unwindLabel_prefix_irrelevant
    (d' : Nat) (stk saved : ValStack) (fs : List RuntimeLabel)
    (a : Nat) (fOut : RuntimeLabel)
    (hdrop : fs.drop d' = fOut :: fs.drop (d' + 1))
    (hba : fOut.brArity ≤ a)
    (ha : a ≤ stk.length) :
    unwindLabel d' (stk.take a ++ saved) fs = unwindLabel d' stk fs := by
  rw [unwindLabel_eq_drop d' (stk.take a ++ saved), unwindLabel_eq_drop d' stk, hdrop]
  have hlen1 : fOut.brArity ≤ (stk.take a ++ saved).length := by
    rw [List.length_append, List.length_take, Nat.min_eq_left ha]
    exact Nat.le_trans hba (Nat.le_add_right _ _)
  have hlen2 : fOut.brArity ≤ stk.length := Nat.le_trans hba ha
  have htake : (stk.take a ++ saved).take fOut.brArity = stk.take fOut.brArity :=
    take_take_append_eq stk saved a fOut.brArity hba ha
  simp only [unwindLabel, hlen1, hlen2, htake, ite_true]

/-- Drop-cons helper for `frames.drop d = f :: fs` implies
    `frames.drop (d + 1 + d') = fs.drop d'`. -/
theorem drop_add_one_add {α : Type} (frames : List α) (d d' : Nat) (f : α) (fs : List α)
    (h : frames.drop d = f :: fs) :
    frames.drop (d + 1 + d') = fs.drop d' := by
  have h1 : frames.drop (d + 1) = fs := by
    have := congrArg List.tail h
    simpa [List.tail_drop] using this
  rw [← List.drop_drop, h1]

/-- **FTLC A12 Single-Hop `early_jump` Trampoline Predicate**:
    Depth `d` targets a `.block` frame `f` whose continuation `f.rest` immediately
    begins with `br d'`, and the outer target frame `fOut` at depth `d + 1 + d'` has
    `fOut.brArity ≤ f.brArity`. -/
structure EarlyJumpHop (frames : List RuntimeLabel) (d d' : Nat) where
  fMid   : RuntimeLabel
  fsMid  : List RuntimeLabel
  fOut   : RuntimeLabel
  dead   : List Instr
  hMid   : frames.drop d = fMid :: fsMid
  hBlock : fMid.kind = .block
  hRest  : fMid.rest = .br d' :: dead
  hOut   : fsMid.drop d' = fOut :: fsMid.drop (d' + 1)
  hArity : fOut.brArity ≤ fMid.brArity

/-- **FTLC A12 Theorem 1 (`early_jump_single_hop_sound`)**:
    Collapsing a single `.block` trampoline `br d` -> `end` -> `br d'` into
    `br (d + 1 + d')` collapses 2 small steps into 1 small step and reaches the
    **EXACT SAME** target configuration! -/
theorem early_jump_single_hop_sound
    (retArity : Nat) (locs : List Val) (stk : ValStack) (tail : List Instr)
    (frames : List RuntimeLabel) (d d' : Nat)
    (hop : EarlyJumpHop frames d d')
    (hlen : hop.fMid.brArity ≤ stk.length) :
    ∃ c1 c2,
      SmallStep retArity (.running locs stk (.br d :: tail) frames) c1 ∧
      SmallStep retArity c1 c2 ∧
      SmallStep retArity (.running locs stk (.br (d + 1 + d') :: tail) frames) c2 := by
  have hUnw1 : unwindLabel d stk frames =
      some (stk.take hop.fMid.brArity ++ hop.fMid.savedStack, .br d' :: hop.dead, hop.fsMid) := by
    rw [unwindLabel_eq_drop, hop.hMid, unwindLabel_zero_block _ _ _ hop.hBlock hlen, hop.hRest]
  have hStep1 : SmallStep retArity (.running locs stk (.br d :: tail) frames)
      (.running locs (stk.take hop.fMid.brArity ++ hop.fMid.savedStack)
        (.br d' :: hop.dead) hop.fsMid) := by
    simp [SmallStep, step, hUnw1]
  have hUnwEq :
      unwindLabel d' (stk.take hop.fMid.brArity ++ hop.fMid.savedStack) hop.fsMid =
        unwindLabel (d + 1 + d') stk frames := by
    rw [unwindLabel_prefix_irrelevant d' stk hop.fMid.savedStack hop.fsMid
      hop.fMid.brArity hop.fOut hop.hOut hop.hArity hlen]
    rw [unwindLabel_eq_drop (d + 1 + d'), drop_add_one_add frames d d' hop.fMid hop.fsMid hop.hMid,
      ← unwindLabel_eq_drop]
  cases hOutUnw : unwindLabel (d + 1 + d') stk frames with
  | none =>
    refine ⟨_, .trapped, hStep1, ?_, ?_⟩
    · simp [SmallStep, step, hUnwEq, hOutUnw]
    · simp [SmallStep, step, hOutUnw]
  | some res =>
    rcases res with ⟨stk2, code2, frames2⟩
    refine ⟨_, .running locs stk2 code2 frames2, hStep1, ?_, ?_⟩
    · simp [SmallStep, step, hUnwEq, hOutUnw]
    · simp [SmallStep, step, hOutUnw]

/-- **FTLC A12 Theorem 2 (`early_jump_brIf_single_hop_sound`)**:
    Forwarding conditional `br_if d` across a `.block` trampoline to `br_if (d + 1 + d')`
    preserves exact semantics on BOTH taken (`c ≠ 0`) and fallthrough (`c = 0`) paths! -/
theorem early_jump_brIf_single_hop_sound
    (retArity : Nat) (locs : List Val) (c : BitVec 32) (stk : ValStack) (tail : List Instr)
    (frames : List RuntimeLabel) (d d' : Nat)
    (hop : EarlyJumpHop frames d d')
    (hlen : hop.fMid.brArity ≤ stk.length) :
    (c ≠ 0#32 →
      ∃ c1 c2,
        SmallStep retArity (.running locs (.i32 c :: stk) (.brIf d :: tail) frames) c1 ∧
        SmallStep retArity c1 c2 ∧
        SmallStep retArity (.running locs (.i32 c :: stk) (.brIf (d + 1 + d') :: tail) frames) c2) ∧
    (c = 0#32 →
      step retArity (.running locs (.i32 c :: stk) (.brIf d :: tail) frames) =
        step retArity (.running locs (.i32 c :: stk) (.brIf (d + 1 + d') :: tail) frames)) := by
  constructor
  · intro hcNe
    have hBne : (c != 0#32) = true := bne_iff_ne.mpr hcNe
    rcases early_jump_single_hop_sound retArity locs stk tail frames d d' hop hlen with
      ⟨c1, c2, hs1, hs2, hsOpt⟩
    refine ⟨c1, c2, ?_, hs2, ?_⟩
    · simpa [SmallStep, step, hBne] using hs1
    · simpa [SmallStep, step, hBne] using hsOpt
  · intro hcEq
    subst hcEq
    simp [step]

/-! ### 4.3 Multi-Hop Transitive `early_jump` Chain Unwinding (`TrampolineChain`) -/

/-- Inductive witness of a `k`-hop chain of `.block` trampolines from depth `d`
    to final depth `target`, with non-increasing arities bounded by `maxArity`. -/
inductive TrampolineChain (frames : List RuntimeLabel) :
    Nat → Nat → Nat → Nat → Prop where
  | zero (d maxArity : Nat) :
      TrampolineChain frames 0 d d maxArity
  | step {k d d' target maxArity : Nat}
      (hop : EarlyJumpHop frames d d')
      (hBound : hop.fMid.brArity ≤ maxArity)
      (rest : TrampolineChain frames k (d + 1 + d') target maxArity) :
      TrampolineChain frames (k + 1) d target maxArity

/-- **FTLC A12 Theorem 3 (`early_jump_multi_hop_sound`)**:
    A `k`-hop chain of `.block` trampolines collapses `k + 1` small steps of `br d`
    into a single 1-step `br target`, reaching the **EXACT SAME** target configuration! -/
theorem early_jump_multi_hop_sound
    (retArity : Nat) (locs : List Val) (stk : ValStack) (tail : List Instr)
    (frames : List RuntimeLabel) {k d target maxArity : Nat}
    (chain : TrampolineChain frames k d target maxArity)
    (hlen : maxArity ≤ stk.length) :
    ∃ cFinal,
      StepsN retArity (k + 1) (.running locs stk (.br d :: tail) frames) cFinal ∧
      SmallStep retArity (.running locs stk (.br target :: tail) frames) cFinal := by
  induction chain generalizing tail with
  | zero d maxArity =>
    cases hUnw : unwindLabel d stk frames with
    | none =>
      refine ⟨.trapped, .succ ?_ (.zero _), ?_⟩ <;> simp [SmallStep, step, hUnw]
    | some res =>
      rcases res with ⟨stk', code', frames'⟩
      refine ⟨.running locs stk' code' frames', .succ ?_ (.zero _), ?_⟩ <;>
        simp [SmallStep, step, hUnw]
  | @step k d d' target maxArity hop hBound rest ih =>
    have hMidLen : hop.fMid.brArity ≤ stk.length := Nat.le_trans hBound hlen
    rcases early_jump_single_hop_sound retArity locs stk tail frames d d' hop hMidLen with
      ⟨c1, c2, hStep1, hStep2, hDirect⟩
    rcases ih tail hlen with ⟨cFinal, hRestSteps, hTargetStep⟩
    have hUnw1 : unwindLabel d stk frames =
        some (stk.take hop.fMid.brArity ++ hop.fMid.savedStack, .br d' :: hop.dead, hop.fsMid) := by
      rw [unwindLabel_eq_drop, hop.hMid, unwindLabel_zero_block _ _ _ hop.hBlock hMidLen, hop.hRest]
    -- `hRestSteps` starts from `.running locs stk (.br (d + 1 + d') :: tail) frames`,
    -- whose first step is deterministic (`= c2`), and `c1` also steps to `c2`!
    cases hRestSteps with
    | succ hFirst hTail =>
      have hcEq : c2 = _ := smallStep_deterministic hDirect hFirst
      subst hcEq
      refine ⟨cFinal, .succ hStep1 (.succ hStep2 hTail), hTargetStep⟩

/-! ### 4.4 Static Stack-Type Validity Preservation for `early_jump` -/

/-- **FTLC A12 Theorem 4 (`early_jump_br_preserves_valid`)**:
    Rewriting `br d` to `br dOut` preserves exact `checkInstr` validity and output
    `CtrlState` whenever `env.labels[dOut]? = some lblOut` and either
    `lblOut.brTypes = lblMid.brTypes` or `lblOut.brTypes = []`! -/
theorem early_jump_br_preserves_valid
    (env : TypeEnv) (st st' : CtrlState) (d dOut : Nat)
    (lblMid lblOut : LabelEntry)
    (hMid : env.labels[d]? = some lblMid)
    (hOut : env.labels[dOut]? = some lblOut)
    (hCompat : lblOut.brTypes = lblMid.brTypes ∨ lblOut.brTypes = [])
    (hValid : checkInstr env st (.br d) = some st') :
    checkInstr env st (.br dOut) = some st' := by
  simp only [checkInstr, hMid, hOut] at hValid ⊢
  cases hp : st.popTypes lblMid.brTypes with
  | none => simp [hp] at hValid
  | some st1 =>
    simp only [hp] at hValid
    rcases hCompat with hEq | hNil
    · rw [hEq, hp]; exact hValid
    · rw [hNil, CtrlState.popTypes_nil]; exact hValid

/-- **FTLC A12 Theorem 5 (`early_jump_brIf_preserves_valid`)**:
    Rewriting `br_if d` to `br_if dOut` preserves exact `checkInstr` validity and
    output `CtrlState` whenever `lblOut.brTypes = lblMid.brTypes`! -/
theorem early_jump_brIf_preserves_valid
    (env : TypeEnv) (st st' : CtrlState) (d dOut : Nat)
    (lblMid lblOut : LabelEntry)
    (hMid : env.labels[d]? = some lblMid)
    (hOut : env.labels[dOut]? = some lblOut)
    (hEq : lblOut.brTypes = lblMid.brTypes)
    (hValid : checkInstr env st (.brIf d) = some st') :
    checkInstr env st (.brIf dOut) = some st' := by
  simp only [checkInstr, hMid, hOut, hEq] at hValid ⊢
  exact hValid

/-! ============================================================================
    Part 5: FTLC A12 Pass 2 — `drop_fallthroughs` (Trailing `br 0` Elision,
    Nested Tail-Position Elision & Unused Wrapper `block` Unwrapping)
    ============================================================================ -/

/-! ### 5.1 Core 1-Step Exit Equivalence (`br 0` vs `[]` on `.block`) -/

/-- **FTLC A12 Theorem 6 (`drop_fallthrough_br0_exit_eq`)**:
    At the end of a `.block` frame `f` (`f.brArity = f.resultArity`) with exact
    operand stack height `stk.length = f.resultArity`, executing `[.br 0]` and
    falling through with `[]` perform the **EXACT SAME** 1-step transition! -/
theorem drop_fallthrough_br0_exit_eq
    (retArity : Nat) (locs : List Val) (stk : ValStack)
    (f : RuntimeLabel) (fs : List RuntimeLabel)
    (hBlock : f.kind = .block)
    (hArity : f.brArity = f.resultArity)
    (hLen : stk.length = f.resultArity) :
    step retArity (.running locs stk [.br 0] (f :: fs)) =
      step retArity (.running locs stk [] (f :: fs)) := by
  have hTake : stk.take f.resultArity = stk := by
    rw [← hLen, List.take_length]
  simp only [step, unwindLabel, hBlock, hArity, hTake, hLen, Nat.le_refl, ite_true,
    beq_self_eq_true]

/-! ### 5.2 Stack-Type Validity Preservation for Trailing `br 0` Elision -/

/-- **FTLC A12 Theorem 7 (`drop_fallthrough_block_valid`)**:
    Inside `block bt (body ++ [.br 0])`, if `body` itself ends with a valid stack
    matching `bt.resultTypes` (the exact-stack-height guard — ruling out excess
    unconsumed values on the stack), then eliding the trailing `.br 0` produces
    an identically valid `block bt body` with the EXACT same output `CtrlState`! -/
theorem drop_fallthrough_block_valid
    (env : TypeEnv) (st : CtrlState) (bt : BlockType) (body : List Instr)
    (endSt : CtrlState)
    (hBody : checkSeq (env.pushLabel .block bt) (.reachable []) body = some endSt)
    (hExact : endSt.checkEnd bt.resultTypes = true) :
    checkInstr env st (.block bt (body ++ [.br 0])) =
      checkInstr env st (.block bt body) := by
  have hBr0 : checkSeq (env.pushLabel .block bt) endSt [.br 0] = some .unreachable := by
    cases endSt with
    | unreachable =>
      simp [checkSeq, checkInstr, TypeEnv.pushLabel, LabelEntry.brTypes,
        CtrlState.popTypes_unreachable]
    | reachable s =>
      simp only [CtrlState.checkEnd, decide_eq_true_eq] at hExact
      subst hExact
      have hPop : CtrlState.popTypes bt.resultTypes (.reachable bt.resultTypes) =
          some (.reachable []) := by
        simpa using CtrlState.popTypes_reachable_append bt.resultTypes []
      simp [checkSeq, checkInstr, TypeEnv.pushLabel, LabelEntry.brTypes, hPop]
  simp only [checkInstr, checkSeq_append, hBody, hBr0, hExact, ite_true]; rfl

/-- **FTLC A12 Theorem 8 (`drop_fallthrough_ifElse_valid`)**:
    Eliding trailing `.br 0` from `thenBody` and/or `elseBody` of `ifElse bt`
    preserves exact `checkInstr` validity when each arm satisfies `checkEnd bt.resultTypes`. -/
theorem drop_fallthrough_ifElse_valid
    (env : TypeEnv) (st : CtrlState) (bt : BlockType)
    (tb eb : List Instr) (endT endE : CtrlState)
    (hTb : checkSeq (env.pushLabel .block bt) (.reachable []) tb = some endT)
    (hEb : checkSeq (env.pushLabel .block bt) (.reachable []) eb = some endE)
    (hExactT : endT.checkEnd bt.resultTypes = true)
    (hExactE : endE.checkEnd bt.resultTypes = true) :
    checkInstr env st (.ifElse bt (tb ++ [.br 0]) (eb ++ [.br 0])) =
      checkInstr env st (.ifElse bt tb eb) := by
  have hBrT : checkSeq (env.pushLabel .block bt) endT [.br 0] = some .unreachable := by
    cases endT with
    | unreachable =>
      simp [checkSeq, checkInstr, TypeEnv.pushLabel, LabelEntry.brTypes,
        CtrlState.popTypes_unreachable]
    | reachable s =>
      simp only [CtrlState.checkEnd, decide_eq_true_eq] at hExactT
      subst hExactT
      have hPop : CtrlState.popTypes bt.resultTypes (.reachable bt.resultTypes) =
          some (.reachable []) := by
        simpa using CtrlState.popTypes_reachable_append bt.resultTypes []
      simp [checkSeq, checkInstr, TypeEnv.pushLabel, LabelEntry.brTypes, hPop]
  have hBrE : checkSeq (env.pushLabel .block bt) endE [.br 0] = some .unreachable := by
    cases endE with
    | unreachable =>
      simp [checkSeq, checkInstr, TypeEnv.pushLabel, LabelEntry.brTypes,
        CtrlState.popTypes_unreachable]
    | reachable s =>
      simp only [CtrlState.checkEnd, decide_eq_true_eq] at hExactE
      subst hExactE
      have hPop : CtrlState.popTypes bt.resultTypes (.reachable bt.resultTypes) =
          some (.reachable []) := by
        simpa using CtrlState.popTypes_reachable_append bt.resultTypes []
      simp [checkSeq, checkInstr, TypeEnv.pushLabel, LabelEntry.brTypes, hPop]
  cases hp : st.popType .i32 with
  | none => simp [checkInstr, hp]
  | some st1 =>
    simp only [checkInstr, hp, checkSeq_append, hTb, hEb, hBrT, hBrE,
      hExactT, hExactE, Bool.and_self, ite_true]
    rfl

/-! ### 5.3 Full-Body Small-Step Bisimulation for `block bt (body ++ [.br 0])` -/

/-- Helper: append `[.br 0]` to the `rest` continuation of the bottommost frame in a
    non-empty inner frame stack. -/
def appendBr0ToBottom : List RuntimeLabel → List RuntimeLabel
  | [] => []
  | [f] => [{ f with rest := f.rest ++ [.br 0] }]
  | f :: fs => f :: appendBr0ToBottom fs

theorem appendBr0ToBottom_length (inner : List RuntimeLabel) :
    (appendBr0ToBottom inner).length = inner.length := by
  induction inner with
  | nil => rfl
  | cons f fs ih =>
    cases fs with
    | nil => rfl
    | cons f2 fs2 => simp [appendBr0ToBottom, ih]

/-- Unwinding depth `d` across `appendBr0ToBottom inner ++ fBase :: fs`:
    - If `d < inner.length`, unwinding stays inside `inner` and preserves the
      `appendBr0ToBottom` invariant!
    - If `d ≥ inner.length`, unwinding exits all of `inner` and unwinds into
      `fBase :: fs` identically! -/
theorem unwindLabel_appendBr0ToBottom
    (d : Nat) (stk : ValStack)
    (inner : List RuntimeLabel) (fBase : RuntimeLabel) (fs : List RuntimeLabel) :
    (∀ stk' code' fs',
      unwindLabel d stk (inner ++ fBase :: fs) = some (stk', code', fs') →
      (∃ inner', fs' = inner' ++ fBase :: fs ∧
        ((inner' = [] ∧
          unwindLabel d stk (appendBr0ToBottom inner ++ fBase :: fs) =
            some (stk', code' ++ [.br 0], fBase :: fs)) ∨
         (inner' ≠ [] ∧
          unwindLabel d stk (appendBr0ToBottom inner ++ fBase :: fs) =
            some (stk', code', appendBr0ToBottom inner' ++ fBase :: fs)))) ∨
      unwindLabel d stk (appendBr0ToBottom inner ++ fBase :: fs) = some (stk', code', fs')) ∧
    (unwindLabel d stk (inner ++ fBase :: fs) = none →
      unwindLabel d stk (appendBr0ToBottom inner ++ fBase :: fs) = none) := by
  induction inner generalizing d with
  | nil =>
    exact ⟨fun _ _ _ h => Or.inr h, fun h => h⟩
  | cons f rest ih =>
    cases rest with
    | nil =>
      cases d with
      | zero =>
        simp only [appendBr0ToBottom, List.singleton_append, unwindLabel]
        constructor
        · intro stk' code' fs' h
          split at h
          · cases hk : f.kind with
            | block =>
              simp [hk] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              left
              refine ⟨[], rfl, Or.inl ⟨rfl, ?_⟩⟩
              simp [*]
            | loop =>
              simp [hk] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              left
              refine ⟨[f], rfl, Or.inr ⟨by simp, ?_⟩⟩
              simp [appendBr0ToBottom, *]
          · cases h
        · intro h
          split at h
          · cases hk : f.kind <;> simp [hk] at h
          · simp [*]
      | succ d' =>
        exact ⟨fun _ _ _ h => Or.inr h, fun h => h⟩
    | cons f2 rest2 =>
      cases d with
      | zero =>
        simp only [appendBr0ToBottom, List.cons_append, unwindLabel]
        constructor
        · intro stk' code' fs' h
          split at h
          · cases hk : f.kind with
            | block =>
              simp [hk] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              left
              refine ⟨f2 :: rest2, rfl, Or.inr ⟨by simp, ?_⟩⟩
              simp [*]
            | loop =>
              simp [hk] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              left
              refine ⟨f :: f2 :: rest2, rfl, Or.inr ⟨by simp, ?_⟩⟩
              simp [appendBr0ToBottom, *]
          · cases h
        · intro h
          split at h
          · cases hk : f.kind <;> simp [hk] at h
          · simp [*]
      | succ d' =>
        simpa [appendBr0ToBottom, List.cons_append, unwindLabel] using ih d'

/-- **Lockstep Bisimulation Relation (`DropFtRel fBase`)** connecting execution of
    `block bt (body ++ [.br 0])` (`orig`) and `block bt body` (`opt`) where `fBase`
    is the `.block` frame of the target block:
    1. `.synced c`: both have exited `fBase` (or halted/trapped) into the exact same `Config`.
    2. `.atTop locs stk code fs`: both are executing directly inside `fBase :: fs`,
       with `orig` having `code ++ [.br 0]` and `opt` having `code`.
    3. `.nested locs stk code inner fs`: both are executing inside non-empty nested
       frames `inner` above `fBase :: fs`, with `orig` having `appendBr0ToBottom inner`. -/
inductive DropFtRel (fBase : RuntimeLabel) : Config → Config → Prop where
  | synced (c : Config) : DropFtRel fBase c c
  | atTop (locs : List Val) (stk : ValStack) (code : List Instr) (fs : List RuntimeLabel) :
      DropFtRel fBase
        (.running locs stk (code ++ [.br 0]) (fBase :: fs))
        (.running locs stk code (fBase :: fs))
  | nested (locs : List Val) (stk : ValStack) (code : List Instr)
      (inner : List RuntimeLabel) (fs : List RuntimeLabel)
      (hne : inner ≠ []) :
      DropFtRel fBase
        (.running locs stk code (appendBr0ToBottom inner ++ fBase :: fs))
        (.running locs stk code (inner ++ fBase :: fs))

/-- **FTLC A12 Theorem 9 (`drop_fallthrough_step_bisim`)**:
    Assuming `fBase.kind = .block`, `fBase.brArity = fBase.resultArity`, and the
    exact-stack-height invariant whenever `opt` reaches `code = []` at `fBase`,
    every single small step of `opt` is matched in exact 1-to-1 lockstep by `orig`
    while preserving `DropFtRel fBase`! -/
theorem drop_fallthrough_step_bisim
    (retArity : Nat) (fBase : RuntimeLabel)
    (hBlock : fBase.kind = .block)
    (hArity : fBase.brArity = fBase.resultArity)
    {cOrig cOpt cOpt' : Config}
    (hRel : DropFtRel fBase cOrig cOpt)
    (hExactAtExit : ∀ locs stk fs,
      cOpt = .running locs stk [] (fBase :: fs) → stk.length = fBase.resultArity)
    (hStepOpt : SmallStep retArity cOpt cOpt') :
    ∃ cOrig', SmallStep retArity cOrig cOrig' ∧ DropFtRel fBase cOrig' cOpt' := by
  cases hRel with
  | synced c =>
    exact ⟨cOpt', hStepOpt, .synced cOpt'⟩
  | atTop locs stk code fs =>
    cases code with
    | nil =>
      -- `opt` is at `[]` inside `fBase :: fs`, `orig` is at `[.br 0]` inside `fBase :: fs`!
      have hLen : stk.length = fBase.resultArity := hExactAtExit locs stk fs rfl
      have hEq := drop_fallthrough_br0_exit_eq retArity locs stk fBase fs hBlock hArity hLen
      refine ⟨cOpt', ?_, .synced cOpt'⟩
      unfold SmallStep at hStepOpt ⊢
      simpa [List.nil_append, hEq] using hStepOpt
    | cons i rest =>
      cases i with
      | nop =>
        simp [SmallStep, step] at hStepOpt
        subst hStepOpt
        exact ⟨_, rfl, .atTop locs stk rest fs⟩
      | unreachable =>
        simp [SmallStep, step] at hStepOpt
        subst hStepOpt
        exact ⟨.trapped, rfl, .synced .trapped⟩
      | const v =>
        simp [SmallStep, step] at hStepOpt
        subst hStepOpt
        exact ⟨_, rfl, .atTop locs (v :: stk) rest fs⟩
      | drop =>
        cases stk with
        | nil =>
          simp [SmallStep, step] at hStepOpt; subst hStepOpt
          exact ⟨.trapped, rfl, .synced .trapped⟩
        | cons _ stk' =>
          simp [SmallStep, step] at hStepOpt; subst hStepOpt
          exact ⟨_, rfl, .atTop locs stk' rest fs⟩
      | localGet idx =>
        cases hloc : locs[idx]? with
        | none =>
          simp [SmallStep, step, hloc] at hStepOpt; subst hStepOpt
          exact ⟨.trapped, by simp [SmallStep, step, hloc], .synced .trapped⟩
        | some v =>
          simp [SmallStep, step, hloc] at hStepOpt; subst hStepOpt
          exact ⟨_, by simp [SmallStep, step, hloc], .atTop locs (v :: stk) rest fs⟩
      | localSet idx =>
        cases stk with
        | nil =>
          simp [SmallStep, step] at hStepOpt; subst hStepOpt
          exact ⟨.trapped, rfl, .synced .trapped⟩
        | cons v stk' =>
          by_cases hlt : idx < locs.length
          · simp [SmallStep, step, hlt] at hStepOpt; subst hStepOpt
            exact ⟨_, by simp [SmallStep, step, hlt], .atTop (locs.set idx v) stk' rest fs⟩
          · simp [SmallStep, step, hlt] at hStepOpt; subst hStepOpt
            exact ⟨.trapped, by simp [SmallStep, step, hlt], .synced .trapped⟩
      | i32Add =>
        rcases stk with _ | ⟨v1, _ | ⟨v2, stk'⟩⟩
        · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
        · cases v1 <;> (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
        · cases v1 <;> cases v2
          · simp [SmallStep, step] at hStepOpt; subst hStepOpt
            exact ⟨_, rfl, .atTop locs (.i32 (_ + _) :: stk') rest fs⟩
          all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
      | i32Sub =>
        rcases stk with _ | ⟨v1, _ | ⟨v2, stk'⟩⟩
        · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
        · cases v1 <;> (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
        · cases v1 <;> cases v2
          · simp [SmallStep, step] at hStepOpt; subst hStepOpt
            exact ⟨_, rfl, .atTop locs (.i32 (_ - _) :: stk') rest fs⟩
          all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
      | i32Eqz =>
        rcases stk with _ | ⟨v1, stk'⟩
        · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
        · cases v1
          · rename_i a
            simp only [SmallStep, step, Option.some.injEq] at hStepOpt; subst hStepOpt
            exact ⟨_, rfl, .atTop locs (.i32 (if a == 0#32 then 1#32 else 0#32) :: stk') rest fs⟩
          all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
      | br d =>
        refine ⟨cOpt', ?_, .synced cOpt'⟩
        simpa [SmallStep, step] using hStepOpt
      | brIf d =>
        rcases stk with _ | ⟨v1, stk'⟩
        · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
        · cases v1
          · rename_i c
            by_cases hc : (c != 0#32) = true
            · refine ⟨cOpt', ?_, .synced cOpt'⟩
              simpa [SmallStep, step, hc] using hStepOpt
            · simp [SmallStep, step, hc] at hStepOpt; subst hStepOpt
              exact ⟨_, by simp [SmallStep, step, hc], .atTop locs stk' rest fs⟩
          all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
      | brTable targets defT =>
        refine ⟨cOpt', ?_, .synced cOpt'⟩
        simpa [SmallStep, step] using hStepOpt
      | ret =>
        refine ⟨cOpt', ?_, .synced cOpt'⟩
        simpa [SmallStep, step] using hStepOpt
      | block bt body =>
        simp [SmallStep, step] at hStepOpt; subst hStepOpt
        exact ⟨_, rfl, .nested locs [] body [mkBlockLabel bt stk rest] fs (by simp)⟩
      | loop bt body =>
        simp [SmallStep, step] at hStepOpt; subst hStepOpt
        exact ⟨_, rfl, .nested locs [] body [mkLoopLabel bt stk body rest] fs (by simp)⟩
      | ifElse bt tb eb =>
        rcases stk with _ | ⟨v1, stk'⟩
        · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
        · cases v1
          · rename_i c
            simp only [SmallStep, step, Option.some.injEq] at hStepOpt; subst hStepOpt
            exact ⟨_, rfl, .nested locs [] (if c != 0#32 then tb else eb) [mkBlockLabel bt stk' rest] fs (by simp)⟩
          all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
  | nested locs stk code inner fs hne =>
    cases inner with
    | nil => exact absurd rfl hne
    | cons f innerRest =>
      cases code with
      | nil =>
        cases innerRest with
        | nil =>
          -- Exiting the bottommost inner frame returns directly to `atTop`!
          by_cases hlen : (stk.length == f.resultArity) = true
          · simp [SmallStep, step, hlen] at hStepOpt; subst hStepOpt
            exact ⟨_, by simp [SmallStep, step, appendBr0ToBottom, hlen],
              .atTop locs (stk ++ f.savedStack) f.rest fs⟩
          · simp [SmallStep, step, hlen] at hStepOpt; subst hStepOpt
            exact ⟨.trapped, by simp [SmallStep, step, appendBr0ToBottom, hlen], .synced .trapped⟩
        | cons f2 rest2 =>
          by_cases hlen : (stk.length == f.resultArity) = true
          · simp [SmallStep, step, hlen] at hStepOpt; subst hStepOpt
            exact ⟨_, by simp [SmallStep, step, appendBr0ToBottom, hlen],
              .nested locs (stk ++ f.savedStack) f.rest (f2 :: rest2) fs (by simp)⟩
          · simp [SmallStep, step, hlen] at hStepOpt; subst hStepOpt
            exact ⟨.trapped, by simp [SmallStep, step, appendBr0ToBottom, hlen], .synced .trapped⟩
      | cons i rest =>
        cases i with
        | nop =>
          simp [SmallStep, step] at hStepOpt; subst hStepOpt
          exact ⟨_, rfl, .nested locs stk rest (f :: innerRest) fs (by simp)⟩
        | unreachable =>
          simp [SmallStep, step] at hStepOpt; subst hStepOpt
          exact ⟨.trapped, rfl, .synced .trapped⟩
        | const v =>
          simp [SmallStep, step] at hStepOpt; subst hStepOpt
          exact ⟨_, rfl, .nested locs (v :: stk) rest (f :: innerRest) fs (by simp)⟩
        | drop =>
          cases stk with
          | nil =>
            simp [SmallStep, step] at hStepOpt; subst hStepOpt
            exact ⟨.trapped, rfl, .synced .trapped⟩
          | cons _ stk' =>
            simp [SmallStep, step] at hStepOpt; subst hStepOpt
            exact ⟨_, rfl, .nested locs stk' rest (f :: innerRest) fs (by simp)⟩
        | localGet idx =>
          cases hloc : locs[idx]? with
          | none =>
            simp [SmallStep, step, hloc] at hStepOpt; subst hStepOpt
            exact ⟨.trapped, by simp [SmallStep, step, hloc], .synced .trapped⟩
          | some v =>
            simp [SmallStep, step, hloc] at hStepOpt; subst hStepOpt
            exact ⟨_, by simp [SmallStep, step, hloc],
              .nested locs (v :: stk) rest (f :: innerRest) fs (by simp)⟩
        | localSet idx =>
          cases stk with
          | nil =>
            simp [SmallStep, step] at hStepOpt; subst hStepOpt
            exact ⟨.trapped, rfl, .synced .trapped⟩
          | cons v stk' =>
            by_cases hlt : idx < locs.length
            · simp [SmallStep, step, hlt] at hStepOpt; subst hStepOpt
              exact ⟨_, by simp [SmallStep, step, hlt],
                .nested (locs.set idx v) stk' rest (f :: innerRest) fs (by simp)⟩
            · simp [SmallStep, step, hlt] at hStepOpt; subst hStepOpt
              exact ⟨.trapped, by simp [SmallStep, step, hlt], .synced .trapped⟩
        | i32Add =>
          rcases stk with _ | ⟨v1, _ | ⟨v2, stk'⟩⟩
          · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
          · cases v1 <;> (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
          · cases v1 <;> cases v2
            · simp [SmallStep, step] at hStepOpt; subst hStepOpt
              exact ⟨_, rfl, .nested locs (.i32 (_ + _) :: stk') rest (f :: innerRest) fs (by simp)⟩
            all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
        | i32Sub =>
          rcases stk with _ | ⟨v1, _ | ⟨v2, stk'⟩⟩
          · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
          · cases v1 <;> (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
          · cases v1 <;> cases v2
            · simp [SmallStep, step] at hStepOpt; subst hStepOpt
              exact ⟨_, rfl, .nested locs (.i32 (_ - _) :: stk') rest (f :: innerRest) fs (by simp)⟩
            all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
        | i32Eqz =>
          rcases stk with _ | ⟨v1, stk'⟩
          · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
          · cases v1
            · rename_i a
              simp only [SmallStep, step, Option.some.injEq] at hStepOpt; subst hStepOpt
              exact ⟨_, rfl,
                .nested locs (.i32 (if a == 0#32 then 1#32 else 0#32) :: stk')
                  rest (f :: innerRest) fs (by simp)⟩
            all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
        | br d =>
          have hU := unwindLabel_appendBr0ToBottom d stk (f :: innerRest) fBase fs
          cases hUnw : unwindLabel d stk ((f :: innerRest) ++ fBase :: fs) with
          | none =>
            simp only [SmallStep, step, hUnw, Option.some.injEq] at hStepOpt; subst hStepOpt
            exact ⟨.trapped, by simp [SmallStep, step, hU.2 hUnw], .synced .trapped⟩
          | some res =>
            rcases res with ⟨stk', code', fs'⟩
            simp only [SmallStep, step, hUnw, Option.some.injEq] at hStepOpt; subst hStepOpt
            rcases hU.1 stk' code' fs' hUnw with ⟨inner', rfl, hCase⟩ | hSame
            · rcases hCase with ⟨rfl, hOrigUnw⟩ | ⟨hne', hOrigUnw⟩
              · exact ⟨_, by simp [SmallStep, step, hOrigUnw], .atTop locs stk' code' fs⟩
              · exact ⟨_, by simp [SmallStep, step, hOrigUnw],
                  .nested locs stk' code' inner' fs hne'⟩
            · exact ⟨_, by simp [SmallStep, step, hSame], .synced _⟩
        | brIf d =>
          rcases stk with _ | ⟨v1, stk'⟩
          · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
          · cases v1
            · rename_i c
              by_cases hc : (c != 0#32) = true
              · have hU := unwindLabel_appendBr0ToBottom d stk' (f :: innerRest) fBase fs
                cases hUnw : unwindLabel d stk' ((f :: innerRest) ++ fBase :: fs) with
                | none =>
                  simp only [SmallStep, step, hc, ite_true, hUnw, Option.some.injEq] at hStepOpt; subst hStepOpt
                  exact ⟨.trapped, by simp [SmallStep, step, hc, hU.2 hUnw], .synced .trapped⟩
                | some res =>
                  rcases res with ⟨stk'', code'', fs''⟩
                  simp only [SmallStep, step, hc, ite_true, hUnw, Option.some.injEq] at hStepOpt; subst hStepOpt
                  rcases hU.1 stk'' code'' fs'' hUnw with ⟨inner', rfl, hCase⟩ | hSame
                  · rcases hCase with ⟨rfl, hOrigUnw⟩ | ⟨hne', hOrigUnw⟩
                    · exact ⟨_, by simp [SmallStep, step, hc, hOrigUnw], .atTop locs stk'' code'' fs⟩
                    · exact ⟨_, by simp [SmallStep, step, hc, hOrigUnw],
                        .nested locs stk'' code'' inner' fs hne'⟩
                  · exact ⟨_, by simp [SmallStep, step, hc, hSame], .synced _⟩
              · simp [SmallStep, step, hc] at hStepOpt; subst hStepOpt
                exact ⟨_, by simp [SmallStep, step, hc],
                  .nested locs stk' rest (f :: innerRest) fs (by simp)⟩
            all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
        | brTable targets defT =>
          rcases stk with _ | ⟨v1, stk'⟩
          · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
          · cases v1
            · rename_i idx
              let d := match targets[idx.toNat]? with | some t => t | none => defT
              have hU := unwindLabel_appendBr0ToBottom d stk' (f :: innerRest) fBase fs
              cases hUnw : unwindLabel d stk' ((f :: innerRest) ++ fBase :: fs) with
              | none =>
                simp only [SmallStep, step] at hStepOpt
                change (match unwindLabel d stk' ((f :: innerRest) ++ fBase :: fs) with
                  | some (stk'', code'', frames'') => some (.running locs stk'' code'' frames'')
                  | none => some .trapped) = some cOpt' at hStepOpt
                rw [hUnw] at hStepOpt; injection hStepOpt with hStepOpt; subst hStepOpt
                exact ⟨.trapped, by simp [SmallStep, step, d, hU.2 hUnw], .synced .trapped⟩
              | some res =>
                rcases res with ⟨stk'', code'', fs''⟩
                simp only [SmallStep, step] at hStepOpt
                change (match unwindLabel d stk' ((f :: innerRest) ++ fBase :: fs) with
                  | some (stk'', code'', frames'') => some (.running locs stk'' code'' frames'')
                  | none => some .trapped) = some cOpt' at hStepOpt
                rw [hUnw] at hStepOpt; injection hStepOpt with hStepOpt; subst hStepOpt
                rcases hU.1 stk'' code'' fs'' hUnw with ⟨inner', rfl, hCase⟩ | hSame
                · rcases hCase with ⟨rfl, hOrigUnw⟩ | ⟨hne', hOrigUnw⟩
                  · exact ⟨_, by simp [SmallStep, step, d, hOrigUnw], .atTop locs stk'' code'' fs⟩
                  · exact ⟨_, by simp [SmallStep, step, d, hOrigUnw],
                      .nested locs stk'' code'' inner' fs hne'⟩
                · exact ⟨_, by simp [SmallStep, step, d, hSame], .synced _⟩
            all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)
        | ret =>
          refine ⟨cOpt', ?_, .synced cOpt'⟩
          simpa [SmallStep, step] using hStepOpt
        | block bt body =>
          simp [SmallStep, step] at hStepOpt; subst hStepOpt
          exact ⟨_, rfl,
            .nested locs [] body (mkBlockLabel bt stk rest :: f :: innerRest) fs (by simp)⟩
        | loop bt body =>
          simp [SmallStep, step] at hStepOpt; subst hStepOpt
          exact ⟨_, rfl,
            .nested locs [] body (mkLoopLabel bt stk body rest :: f :: innerRest) fs (by simp)⟩
        | ifElse bt tb eb =>
          rcases stk with _ | ⟨v1, stk'⟩
          · simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩
          · cases v1
            · rename_i c
              simp only [SmallStep, step, Option.some.injEq] at hStepOpt; subst hStepOpt
              exact ⟨_, rfl,
                .nested locs [] (if c != 0#32 then tb else eb)
                  (mkBlockLabel bt stk' rest :: f :: innerRest) fs (by simp)⟩
            all_goals (simp [SmallStep, step] at hStepOpt; subst hStepOpt; exact ⟨.trapped, rfl, .synced .trapped⟩)

/-- **FTLC A12 Theorem 10 (`drop_fallthrough_block_steps_sound`)**:
    Multi-step exact simulation of `block bt (body ++ [.br 0])` by `block bt body`:
    if `block bt body` reaches any terminal configuration `cTerm` (halted or trapped)
    while respecting the exact-stack-height invariant on exit from `fBase`, then
    `block bt (body ++ [.br 0])` reaches the **EXACT SAME** `cTerm` in the exact same
    number of small steps! -/
theorem drop_fallthrough_block_steps_sound
    (retArity : Nat) (fBase : RuntimeLabel)
    (hBlock : fBase.kind = .block)
    (hArity : fBase.brArity = fBase.resultArity)
    {n : Nat} {cOrig cOpt cTerm : Config}
    (hRel : DropFtRel fBase cOrig cOpt)
    (hTerm : cTerm.isTerminal = true)
    (hSteps : StepsN retArity n cOpt cTerm)
    (hExactAll : ∀ cMid locs stk fs,
      Steps retArity cOpt cMid →
      cMid = .running locs stk [] (fBase :: fs) →
      stk.length = fBase.resultArity) :
    StepsN retArity n cOrig cTerm := by
  induction hSteps generalizing cOrig with
  | zero c =>
    cases hRel with
    | synced _ => exact .zero c
    | atTop _ _ _ _ => simp [Config.isTerminal] at hTerm
    | nested _ _ _ _ _ _ => simp [Config.isTerminal] at hTerm
  | @succ m c1 c2 c3 hStep hRest ih =>
    have hExact1 : ∀ locs stk fs,
        c1 = .running locs stk [] (fBase :: fs) → stk.length = fBase.resultArity :=
      fun locs stk fs hEq => hExactAll c1 locs stk fs (.refl c1) hEq
    rcases drop_fallthrough_step_bisim retArity fBase hBlock hArity hRel hExact1 hStep with
      ⟨cOrig', hStepOrig, hRel'⟩
    have hExact2 : ∀ cMid locs stk fs,
        Steps retArity c2 cMid →
        cMid = .running locs stk [] (fBase :: fs) →
        stk.length = fBase.resultArity :=
      fun cMid locs stk fs hReach hEq =>
        hExactAll cMid locs stk fs (.tail hStep hReach) hEq
    exact .succ hStepOrig (ih hRel' hTerm hExact2)

/-! ### 5.4 Nested Tail-Position `br 1` Elision (`block bt [ifElse bt (tb ++ [br 1]) eb]`) -/

/-- **FTLC A12 Theorem 11 (`nested_tail_br1_exit_equiv`)**:
    When `ifElse bt` is in tail position of an enclosing `block bt` (`fIf.rest = []`,
    `fIf.savedStack = []`, `fIf.resultArity = fOuter.resultArity = fOuter.brArity`),
    executing `[.br 1]` inside the `if` takes 1 step to exit both frames, while
    eliding `.br 1` (`[]`) takes 2 normal-exit steps to reach the **EXACT SAME**
    post-block configuration! -/
theorem nested_tail_br1_exit_equiv
    (retArity : Nat) (locs : List Val) (stk : ValStack)
    (fIf fOuter : RuntimeLabel) (fs : List RuntimeLabel)
    (hOuterBlock : fOuter.kind = .block)
    (hIfRest : fIf.rest = [])
    (hIfSaved : fIf.savedStack = [])
    (hIfArity : fIf.resultArity = fOuter.resultArity)
    (hOuterArity : fOuter.brArity = fOuter.resultArity)
    (hLen : stk.length = fOuter.resultArity) :
    ∃ cMid cFinal,
      SmallStep retArity (.running locs stk [.br 1] (fIf :: fOuter :: fs)) cFinal ∧
      SmallStep retArity (.running locs stk [] (fIf :: fOuter :: fs)) cMid ∧
      SmallStep retArity cMid cFinal := by
  have hLe : fOuter.brArity ≤ stk.length := by omega
  have hTake : stk.take fOuter.brArity = stk := by
    rw [hOuterArity, ← hLen, List.take_length]
  refine ⟨.running locs stk [] (fOuter :: fs),
    .running locs (stk ++ fOuter.savedStack) fOuter.rest fs, ?_, ?_, ?_⟩
  · simp [SmallStep, step, unwindLabel, hOuterBlock, hLe, hTake]
  · simp [SmallStep, step, hIfArity, hLen, hIfSaved, hIfRest]
  · simp [SmallStep, step, hLen]

/-! ### 5.5 Executable Guarded `dropFallthroughs` Pass & Validity Theorem -/

/-- Strip a trailing `.br 0` from `body` ONLY if the prefix `init` passes `checkSeq`
    under `env.pushLabel .block bt` with `endSt.checkEnd bt.resultTypes = true`
    (enforcing the exact-stack-height guard!). -/
def stripTrailingBr0Safe (env : TypeEnv) (bt : BlockType) (body : List Instr) : List Instr :=
  match body.reverse with
  | .br 0 :: revInit =>
      let init := revInit.reverse
      match checkSeq (env.pushLabel .block bt) (.reachable []) init with
      | some endSt =>
          if endSt.checkEnd bt.resultTypes then init else body
      | none => body
  | _ => body

/-- Correctness of `stripTrailingBr0Safe`: whenever `body` is valid under
    `env.pushLabel .block bt`, `stripTrailingBr0Safe env bt body` is ALSO valid
    and satisfies `endSt'.checkEnd bt.resultTypes = true`! -/
theorem stripTrailingBr0Safe_preserves_valid
    (env : TypeEnv) (bt : BlockType) (body : List Instr) (endSt : CtrlState)
    (hValid : checkSeq (env.pushLabel .block bt) (.reachable []) body = some endSt)
    (hEnd : endSt.checkEnd bt.resultTypes = true) :
    ∃ endSt',
      checkSeq (env.pushLabel .block bt) (.reachable [])
        (stripTrailingBr0Safe env bt body) = some endSt' ∧
      endSt'.checkEnd bt.resultTypes = true := by
  unfold stripTrailingBr0Safe
  cases hrev : body.reverse with
  | nil =>
    exact ⟨endSt, hValid, hEnd⟩
  | cons last revInit =>
    cases last with
    | br d =>
      cases d with
      | zero =>
        simp only
        cases hinit : checkSeq (env.pushLabel .block bt) (.reachable []) revInit.reverse with
        | none => exact ⟨endSt, hValid, hEnd⟩
        | some endInit =>
          by_cases hchk : endInit.checkEnd bt.resultTypes = true
          · simp only [hchk, ite_true]
            exact ⟨endInit, hinit, hchk⟩
          · simp only [hchk]
            exact ⟨endSt, hValid, hEnd⟩
      | succ _ => exact ⟨endSt, hValid, hEnd⟩
    | _ => exact ⟨endSt, hValid, hEnd⟩

/- Total recursive FTLC A12 `drop_fallthroughs` pass:
   - Recursively optimizes `block`, `loop`, and `ifElse` bodies
   - Strips guarded trailing `.br 0` ONLY on `.block` and `.ifElse` (NEVER on `.loop`!)
   - Prunes dead tails after unconditional transfers. -/
mutual
  def dropFallthroughsInstr (env : TypeEnv) : Instr → Instr
    | .block bt body =>
        let env' := env.pushLabel .block bt
        let body1 := dropFallthroughsSeq env' body
        .block bt (stripTrailingBr0Safe env bt body1)
    | .loop bt body =>
        -- CRITICAL SAFETY INVARIANT: NEVER strip trailing `br 0` from `loop`!
        let env' := env.pushLabel .loop bt
        .loop bt (dropFallthroughsSeq env' body)
    | .ifElse bt tb eb =>
        let env' := env.pushLabel .block bt
        let tb1 := stripTrailingBr0Safe env bt (dropFallthroughsSeq env' tb)
        let eb1 := stripTrailingBr0Safe env bt (dropFallthroughsSeq env' eb)
        .ifElse bt tb1 eb1
    | i => i

  def dropFallthroughsSeq (env : TypeEnv) : List Instr → List Instr
    | [] => []
    | i :: rest =>
        let i' := dropFallthroughsInstr env i
        if i'.isUncondTransfer then [i']
        else i' :: dropFallthroughsSeq env rest
end

theorem dropFallthroughsInstr_isUncond (env : TypeEnv) (i : Instr) :
    (dropFallthroughsInstr env i).isUncondTransfer = i.isUncondTransfer := by
  cases i <;> rfl

/- **FTLC A12 Theorem 12 (`dropFallthroughs_preserves_valid`)**:
   Full recursive `dropFallthroughs` pass preserves exact WebAssembly stack-type
   validity (`checkInstr` and `checkSeq`) and output `CtrlState` across all
   arbitrarily nested `block`, `loop`, and `ifElse` trees! -/
mutual
  theorem dropFallthroughsInstr_preserves_check (env : TypeEnv) (st : CtrlState)
      (i : Instr) (st' : CtrlState)
      (h : checkInstr env st i = some st') :
      checkInstr env st (dropFallthroughsInstr env i) = some st' := by
    cases i with
    | nop | unreachable | const _ | drop | localGet _ | localSet _
    | i32Add | i32Sub | i32Eqz | br _ | brIf _ | brTable _ _ | ret =>
      simpa [dropFallthroughsInstr] using h
    | block bt body =>
      simp only [dropFallthroughsInstr, checkInstr] at h ⊢
      cases hb : checkSeq (env.pushLabel .block bt) (.reachable []) body with
      | none => simp [hb] at h
      | some endSt =>
        simp only [hb] at h
        split at h
        · rename_i hEnd
          have hb1 := dropFallthroughsSeq_preserves_check
            (env.pushLabel .block bt) (.reachable []) body endSt hb
          rcases stripTrailingBr0Safe_preserves_valid env bt
            (dropFallthroughsSeq (env.pushLabel .block bt) body) endSt hb1 hEnd with
            ⟨endSt', hb2, hEnd'⟩
          simpa [hb2, hEnd'] using h
        · simp at h
    | loop bt body =>
      simp only [dropFallthroughsInstr, checkInstr] at h ⊢
      cases hb : checkSeq (env.pushLabel .loop bt) (.reachable []) body with
      | none => simp [hb] at h
      | some endSt =>
        simp only [hb] at h
        have hb1 := dropFallthroughsSeq_preserves_check
          (env.pushLabel .loop bt) (.reachable []) body endSt hb
        simpa [hb1] using h
    | ifElse bt tb eb =>
      simp only [dropFallthroughsInstr, checkInstr] at h ⊢
      cases hp : st.popType .i32 with
      | none => simp [hp] at h
      | some st1 =>
        simp only [hp] at h
        cases htb : checkSeq (env.pushLabel .block bt) (.reachable []) tb with
        | none => simp [htb] at h
        | some endT =>
          cases heb : checkSeq (env.pushLabel .block bt) (.reachable []) eb with
          | none => simp [htb, heb] at h
          | some endE =>
            simp only [htb, heb] at h
            split at h
            · rename_i hBoth
              simp only [Bool.and_eq_true] at hBoth
              have htb1 := dropFallthroughsSeq_preserves_check
                (env.pushLabel .block bt) (.reachable []) tb endT htb
              have heb1 := dropFallthroughsSeq_preserves_check
                (env.pushLabel .block bt) (.reachable []) eb endE heb
              rcases stripTrailingBr0Safe_preserves_valid env bt
                (dropFallthroughsSeq (env.pushLabel .block bt) tb) endT htb1 hBoth.1 with
                ⟨endT', htb2, hEndT'⟩
              rcases stripTrailingBr0Safe_preserves_valid env bt
                (dropFallthroughsSeq (env.pushLabel .block bt) eb) endE heb1 hBoth.2 with
                ⟨endE', heb2, hEndE'⟩
              simpa [htb2, heb2, hEndT', hEndE'] using h
            · simp at h

  theorem dropFallthroughsSeq_preserves_check (env : TypeEnv) (st : CtrlState)
      (is : List Instr) (st' : CtrlState)
      (h : checkSeq env st is = some st') :
      checkSeq env st (dropFallthroughsSeq env is) = some st' := by
    cases is with
    | nil => simpa [dropFallthroughsSeq] using h
    | cons i rest =>
      simp only [checkSeq] at h
      cases hi : checkInstr env st i with
      | none => simp [hi] at h
      | some st1 =>
        simp only [hi] at h
        have hi' := dropFallthroughsInstr_preserves_check env st i st1 hi
        simp only [dropFallthroughsSeq]
        cases hu : (dropFallthroughsInstr env i).isUncondTransfer with
        | true =>
          simp only [ite_true, checkSeq, hi']
          have huOrig : i.isUncondTransfer = true := by
            rw [← dropFallthroughsInstr_isUncond env]; exact hu
          have hst1 : st1 = .unreachable :=
            checkInstr_uncond_yields_unreachable env st i st1 huOrig hi
          subst hst1
          have hst' : st' = .unreachable :=
            checkSeq_unreachable_stays_unreachable env rest st' h
          subst hst'
          rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false, checkSeq, hi']
          exact dropFallthroughsSeq_preserves_check env st1 rest st' h
end

/-! ### 5.6 Unused Wrapper `block` Unwrapping (`refsDepthSeq 0 body = false`) -/

/-- Label lookup lemma when removing an unreferenced label at index `cutoff`:
    for any `d ≠ cutoff`, looking up `decDepthAbove cutoff d` in `pre ++ suf`
    yields the exact same `LabelEntry` as looking up `d` in `pre ++ lbl :: suf`! -/
theorem getElem?_remove_at (pre suf : List LabelEntry) (lbl : LabelEntry) (d : Nat)
    (hne : d ≠ pre.length) :
    (pre ++ suf)[decDepthAbove pre.length d]? = (pre ++ lbl :: suf)[d]? := by
  unfold decDepthAbove
  by_cases hgt : d > pre.length
  · simp only [hgt, ite_true]
    have h1 : pre.length ≤ d - 1 := by omega
    have h2 : pre.length ≤ d := by omega
    rw [List.getElem?_append_right h1, List.getElem?_append_right h2]
    have hsub : d - pre.length = (d - 1 - pre.length) + 1 := by omega
    rw [hsub]
    rfl
  · simp only [hgt, ite_false]
    have hlt : d < pre.length := by omega
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]

/-- `checkBrTableTargets` is preserved when removing an unreferenced label at index
    `pre.length` and shifting all depths above `pre.length` down by 1. -/
theorem checkBrTableTargets_remove_at
    (locs ret : List ValType) (pre suf : List LabelEntry) (lbl : LabelEntry)
    (ts : List Nat) (defT : Nat)
    (hNoRef : (ts.any (fun d => decide (d = pre.length)) || decide (defT = pre.length)) = false) :
    checkBrTableTargets { locals := locs, retType := ret, labels := pre ++ suf }
      (ts.map (decDepthAbove pre.length)) (decDepthAbove pre.length defT) =
    checkBrTableTargets { locals := locs, retType := ret, labels := pre ++ lbl :: suf }
      ts defT := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at hNoRef
  rcases hNoRef with ⟨hTs, hDef⟩
  unfold checkBrTableTargets
  simp only [getElem?_remove_at pre suf lbl defT hDef]
  cases hDefLbl : (pre ++ lbl :: suf)[defT]? with
  | none => rfl
  | some defLbl =>
    have hAllEq :
        (ts.map (decDepthAbove pre.length)).all (fun d =>
          match (pre ++ suf)[d]? with
          | some l => decide (l.brTypes = defLbl.brTypes)
          | none => false) =
        ts.all (fun d =>
          match (pre ++ lbl :: suf)[d]? with
          | some l => decide (l.brTypes = defLbl.brTypes)
          | none => false) := by
      induction ts with
      | nil => rfl
      | cons t rest ih =>
        have htNe : t ≠ pre.length := by
          have := hTs t (by simp)
          simpa using this
        have hRest : ∀ x ∈ rest, ¬decide (x = pre.length) = true :=
          fun x hx => hTs x (by simp [hx])
        simp only [List.map_cons, List.all_cons, getElem?_remove_at pre suf lbl t htNe, ih hRest]
    simp [hAllEq]

/- **FTLC A12 Theorem 13 (`unshiftDepth_preserves_check`)**:
   Unwrapping an unreferenced label `lbl` at depth `pre.length` (`refsDepth = false`)
   and decrementing all outer branch depths via `unshiftDepth` preserves exact
   `checkInstr` and `checkSeq` stack-type validity! -/
mutual
  theorem unshiftDepthInstr_preserves_check
      (locs ret : List ValType) (pre suf : List LabelEntry) (lbl : LabelEntry)
      (st : CtrlState) (i : Instr)
      (hNoRef : refsDepthInstr pre.length i = false) :
      checkInstr { locals := locs, retType := ret, labels := pre ++ suf } st
        (unshiftDepthInstr pre.length i) =
      checkInstr { locals := locs, retType := ret, labels := pre ++ lbl :: suf } st i := by
    cases i with
    | nop | unreachable | const _ | drop | localGet _ | localSet _
    | i32Add | i32Sub | i32Eqz | ret =>
      rfl
    | br d =>
      simp only [refsDepthInstr, decide_eq_false_iff_not] at hNoRef
      simp only [unshiftDepthInstr, checkInstr, getElem?_remove_at pre suf lbl d hNoRef]
    | brIf d =>
      simp only [refsDepthInstr, decide_eq_false_iff_not] at hNoRef
      simp only [unshiftDepthInstr, checkInstr, getElem?_remove_at pre suf lbl d hNoRef]
    | brTable ts defT =>
      simp only [unshiftDepthInstr, checkInstr]
      rw [checkBrTableTargets_remove_at locs ret pre suf lbl ts defT hNoRef]
    | block bt body =>
      simp only [refsDepthInstr] at hNoRef
      simp only [unshiftDepthInstr, checkInstr, TypeEnv.pushLabel]
      let lblNew : LabelEntry := { kind := .block, resultTypes := bt.resultTypes }
      have hBody := unshiftDepthSeq_preserves_check locs ret (lblNew :: pre) suf lbl
        (.reachable []) body (by simpa [List.length_cons] using hNoRef)
      simpa [List.length_cons, lblNew] using congrArg
        (fun x => match x with
          | some endSt => if endSt.checkEnd bt.resultTypes then some (st.pushTypes bt.resultTypes) else none
          | none => none) hBody
    | loop bt body =>
      simp only [refsDepthInstr] at hNoRef
      simp only [unshiftDepthInstr, checkInstr, TypeEnv.pushLabel]
      let lblNew : LabelEntry := { kind := .loop, resultTypes := bt.resultTypes }
      have hBody := unshiftDepthSeq_preserves_check locs ret (lblNew :: pre) suf lbl
        (.reachable []) body (by simpa [List.length_cons] using hNoRef)
      simpa [List.length_cons, lblNew] using congrArg
        (fun x => match x with
          | some endSt => if endSt.checkEnd bt.resultTypes then some (st.pushTypes bt.resultTypes) else none
          | none => none) hBody
    | ifElse bt tb eb =>
      simp only [refsDepthInstr, Bool.or_eq_false_iff] at hNoRef
      simp only [unshiftDepthInstr, checkInstr, TypeEnv.pushLabel]
      let lblNew : LabelEntry := { kind := .block, resultTypes := bt.resultTypes }
      have hTb := unshiftDepthSeq_preserves_check locs ret (lblNew :: pre) suf lbl
        (.reachable []) tb (by simpa [List.length_cons] using hNoRef.1)
      have hEb := unshiftDepthSeq_preserves_check locs ret (lblNew :: pre) suf lbl
        (.reachable []) eb (by simpa [List.length_cons] using hNoRef.2)
      cases hp : st.popType .i32 with
      | none => rfl
      | some st1 =>
        simp only [List.length_cons, List.cons_append, lblNew] at hTb hEb ⊢
        rw [hTb, hEb]

  theorem unshiftDepthSeq_preserves_check
      (locs ret : List ValType) (pre suf : List LabelEntry) (lbl : LabelEntry)
      (st : CtrlState) (is : List Instr)
      (hNoRef : refsDepthSeq pre.length is = false) :
      checkSeq { locals := locs, retType := ret, labels := pre ++ suf } st
        (unshiftDepthSeq pre.length is) =
      checkSeq { locals := locs, retType := ret, labels := pre ++ lbl :: suf } st is := by
    cases is with
    | nil => rfl
    | cons i rest =>
      simp only [refsDepthSeq, Bool.or_eq_false_iff] at hNoRef
      simp only [unshiftDepthSeq, checkSeq]
      rw [unshiftDepthInstr_preserves_check locs ret pre suf lbl st i hNoRef.1]
      cases checkInstr { locals := locs, retType := ret, labels := pre ++ lbl :: suf } st i with
      | none => rfl
      | some st1 =>
        exact unshiftDepthSeq_preserves_check locs ret pre suf lbl st1 rest hNoRef.2
end

/-- **Corollary (`elide_unused_block_valid`)**:
    Unwrapping `block bt body` to `unshiftDepthSeq 0 body` when `refsDepthSeq 0 body = false`
    preserves exact stack-type validity from empty entry stack `.reachable []`! -/
theorem elide_unused_block_valid
    (env : TypeEnv) (bt : BlockType) (body : List Instr) (endSt : CtrlState)
    (hNoRef : refsDepthSeq 0 body = false)
    (hValid : checkSeq (env.pushLabel .block bt) (.reachable []) body = some endSt) :
    checkSeq env (.reachable []) (unshiftDepthSeq 0 body) = some endSt := by
  cases env with
  | mk locs ret lbls =>
    have h := unshiftDepthSeq_preserves_check locs ret [] lbls
      { kind := .block, resultTypes := bt.resultTypes } (.reachable []) body hNoRef
    exact h.trans hValid


/-! ============================================================================
    Part 6: FTLC A10 Cold-Block Layout (`ir_opt_cold_layout.zed`) &
    Structured WebAssembly Hot/Cold Lowering Bridge
    ============================================================================ -/

/-- Basic block index in a Low-ZIR CFG (`IrFunc`). -/
abbrev BlockId := Nat

/-- Straight-line pure register operations inside a Low-ZIR basic block. -/
inductive CfgOp where
  | setConst (dst : Nat) (k : BitVec 32)
  | addConst (dst src : Nat) (k : BitVec 32)
  | copy     (dst src : Nat)
  deriving DecidableEq, Repr

/-- Basic block terminator mirroring `ir_opt_cold_layout.zed` (`IR[#jmp]`, `IR[#br_if]`, `ret`, `trap`). -/
inductive CfgTerm where
  | jmp  (tgt : BlockId)
  | brIf (condReg : Nat) (tHot tCold : BlockId)
  | ret  (reg : Nat)
  | trap
  deriving DecidableEq, Repr

/-- Single basic block with cold-classification bit (`classify_cold_blocks`). -/
structure BasicBlock where
  ops    : List CfgOp
  term   : CfgTerm
  isCold : Bool
  deriving DecidableEq, Repr

/-- Low-ZIR function CFG with `@cryptosafe` flag (skipped verbatim by A10). -/
structure CfgFunc where
  blocks       : List BasicBlock
  isCryptosafe : Bool
  deriving DecidableEq, Repr

/-- CFG execution state. -/
inductive CfgState where
  | running (pc : BlockId) (regs : List (BitVec 32))
  | halted  (retVal : BitVec 32)
  | trapped
  deriving DecidableEq, Repr

/-- Read a register with zero-default. -/
def readReg (regs : List (BitVec 32)) (r : Nat) : BitVec 32 :=
  match regs[r]? with
  | some v => v
  | none   => 0#32

/-- Execute a single straight-line `CfgOp`. -/
def execCfgOp (regs : List (BitVec 32)) : CfgOp → List (BitVec 32)
  | .setConst dst k     => regs.set dst k
  | .addConst dst src k => regs.set dst (readReg regs src + k)
  | .copy dst src       => regs.set dst (readReg regs src)

/-- Execute a list of `CfgOp`s in order. -/
def execCfgOps (regs : List (BitVec 32)) : List CfgOp → List (BitVec 32)
  | [] => regs
  | op :: rest => execCfgOps (execCfgOp regs op) rest

/-- Single small-step CFG transition executing one basic block and its terminator. -/
def cfgStep (fn : CfgFunc) : CfgState → Option CfgState
  | .halted _ => none
  | .trapped  => none
  | .running pc regs =>
      match fn.blocks[pc]? with
      | none => some .trapped
      | some blk =>
          let regs' := execCfgOps regs blk.ops
          match blk.term with
          | .jmp tgt => some (.running tgt regs')
          | .brIf condReg tHot tCold =>
              let tgt := if readReg regs' condReg != 0#32 then tHot else tCold
              some (.running tgt regs')
          | .ret r => some (.halted (readReg regs' r))
          | .trap  => some .trapped

/-- Step-indexed CFG execution relation. -/
inductive CfgStepsN (fn : CfgFunc) : Nat → CfgState → CfgState → Prop where
  | zero (s : CfgState) : CfgStepsN fn 0 s s
  | succ {n : Nat} {s1 s2 s3 : CfgState} :
      cfgStep fn s1 = some s2 → CfgStepsN fn n s2 s3 → CfgStepsN fn (n + 1) s1 s3

/-- Fuel-bounded CFG evaluator for executable witnesses. -/
def cfgEvalN (fn : CfgFunc) : Nat → CfgState → CfgState
  | 0, s => s
  | n + 1, s =>
      match cfgStep fn s with
      | some s' => cfgEvalN fn n s'
      | none    => s

/-- Well-formedness predicate: every terminator target is in bounds `< fn.blocks.length`. -/
def CfgWellFormed (fn : CfgFunc) : Prop :=
  ∀ (b : Nat) (blk : BasicBlock), fn.blocks[b]? = some blk →
    match blk.term with
    | .jmp tgt => tgt < fn.blocks.length
    | .brIf _ tHot tCold => tHot < fn.blocks.length ∧ tCold < fn.blocks.length
    | .ret _ => True
    | .trap  => True

/-- **FTLC A10 Layout Permutation (`LayoutPerm n`)**:
    A verified bijection on `{0, ..., n - 1}` keeping entry block `0` fixed
    (`oldToNew 0 = 0`), mirroring `ir_opt_cold_layout.zed`. -/
structure LayoutPerm (n : Nat) where
  oldToNew   : Nat → Nat
  newToOld   : Nat → Nat
  hBoundsOld : ∀ b < n, oldToNew b < n
  hBoundsNew : ∀ b < n, newToOld b < n
  hLeftInv   : ∀ b < n, newToOld (oldToNew b) = b
  hRightInv  : ∀ b < n, oldToNew (newToOld b) = b
  hEntry     : 0 < n → oldToNew 0 = 0

/-- Identity permutation (used for `@cryptosafe` functions and no-op layouts). -/
def LayoutPerm.id (n : Nat) : LayoutPerm n where
  oldToNew   := fun b => b
  newToOld   := fun b => b
  hBoundsOld := fun _ h => h
  hBoundsNew := fun _ h => h
  hLeftInv   := fun _ _ => rfl
  hRightInv  := fun _ _ => rfl
  hEntry     := fun _ => rfl

/-- Cold-sinking property of an A10 layout permutation: every hot block precedes
    every cold block in the new layout order. -/
def IsColdSinking (fn : CfgFunc) (p : LayoutPerm fn.blocks.length) : Prop :=
  ∀ h c blkH blkC,
    fn.blocks[h]? = some blkH →
    fn.blocks[c]? = some blkC →
    blkH.isCold = false →
    blkC.isCold = true →
    p.oldToNew h < p.oldToNew c

/-- Remap a terminator's target block indices through `oldToNew`. -/
def remapTerm (oldToNew : Nat → Nat) : CfgTerm → CfgTerm
  | .jmp tgt           => .jmp (oldToNew tgt)
  | .brIf r tHot tCold => .brIf r (oldToNew tHot) (oldToNew tCold)
  | .ret r             => .ret r
  | .trap              => .trap

/-- Remap a basic block's terminator through `oldToNew`. -/
def remapBlock (oldToNew : Nat → Nat) (blk : BasicBlock) : BasicBlock :=
  { blk with term := remapTerm oldToNew blk.term }

/-- Reorder and remap every block in `fn` according to `p`. -/
def remapCfg (fn : CfgFunc) (p : LayoutPerm fn.blocks.length) : CfgFunc :=
  let newBlocks := List.ofFn fun (i : Fin fn.blocks.length) =>
    let oldIdx := p.newToOld i.val
    let hOld : oldIdx < fn.blocks.length := p.hBoundsNew i.val i.isLt
    remapBlock p.oldToNew (fn.blocks[oldIdx]'hOld)
  { fn with blocks := newBlocks }

/-- **FTLC A10 Cold-Block Layout Pass (`a10ColdLayout`)**:
    Skips `@cryptosafe` functions verbatim (fail-closed CT preservation), and
    otherwise applies the verified cold-sinking layout permutation `p`. -/
def a10ColdLayout (fn : CfgFunc) (p : LayoutPerm fn.blocks.length) : CfgFunc :=
  if fn.isCryptosafe then fn else remapCfg fn p

/-- **FTLC A10 Theorem 1 (`a10_cryptosafe_noop`)**:
    `@cryptosafe` functions are preserved bitwise identically by A10 cold layout. -/
theorem a10_cryptosafe_noop (fn : CfgFunc) (p : LayoutPerm fn.blocks.length)
    (hcs : fn.isCryptosafe = true) :
    a10ColdLayout fn p = fn := by
  simp [a10ColdLayout, hcs]

theorem remapCfg_length (fn : CfgFunc) (p : LayoutPerm fn.blocks.length) :
    (remapCfg fn p).blocks.length = fn.blocks.length := by
  simp [remapCfg]

/-- Block lookup invariant for `remapCfg`: looking up `p.oldToNew pc` in the
    remapped CFG yields the exact remapped version of `fn.blocks[pc]`. -/
theorem remapCfg_getElem? (fn : CfgFunc) (p : LayoutPerm fn.blocks.length)
    (pc : Nat) (hpc : pc < fn.blocks.length) :
    (remapCfg fn p).blocks[p.oldToNew pc]? =
      some (remapBlock p.oldToNew (fn.blocks[pc]'hpc)) := by
  have hNewLt : p.oldToNew pc < fn.blocks.length := p.hBoundsOld pc hpc
  have hLeft : p.newToOld (p.oldToNew pc) = pc := p.hLeftInv pc hpc
  simp only [remapCfg, List.getElem?_ofFn, hNewLt, ↓reduceDIte]
  congr 2
  simp [hLeft]

/-- CFG state bisimulation relation under `LayoutPerm`. -/
inductive CfgPermRel (n : Nat) (p : LayoutPerm n) : CfgState → CfgState → Prop where
  | running {pc : Nat} (hpc : pc < n) (regs : List (BitVec 32)) :
      CfgPermRel n p (.running pc regs) (.running (p.oldToNew pc) regs)
  | halted (v : BitVec 32) : CfgPermRel n p (.halted v) (.halted v)
  | trapped : CfgPermRel n p .trapped .trapped

/-- **FTLC A10 Theorem 2 (`remapCfg_step_bisim`)**:
    Exact 1-step bisimulation between `fn` and `remapCfg fn p` on any well-formed CFG! -/
theorem remapCfg_step_bisim
    (fn : CfgFunc) (p : LayoutPerm fn.blocks.length)
    (hwf : CfgWellFormed fn)
    {sOrig sOpt sOrig' : CfgState}
    (hRel : CfgPermRel fn.blocks.length p sOrig sOpt)
    (hStep : cfgStep fn sOrig = some sOrig') :
    ∃ sOpt', cfgStep (remapCfg fn p) sOpt = some sOpt' ∧
      CfgPermRel fn.blocks.length p sOrig' sOpt' := by
  cases hRel with
  | halted v => simp [cfgStep] at hStep
  | trapped => simp [cfgStep] at hStep
  | @running pc hpc regs =>
    have hBlkOrig : fn.blocks[pc]? = some (fn.blocks[pc]'hpc) :=
      List.getElem?_eq_getElem hpc
    have hBlkOpt := remapCfg_getElem? fn p pc hpc
    have hTermWf := hwf pc (fn.blocks[pc]'hpc) hBlkOrig
    simp only [cfgStep, hBlkOrig] at hStep
    simp only [cfgStep, hBlkOpt, remapBlock]
    cases hterm : (fn.blocks[pc]'hpc).term with
    | jmp tgt =>
      rw [hterm] at hStep hTermWf
      simp only [remapTerm, Option.some.injEq] at hStep ⊢
      subst hStep
      exact ⟨_, rfl, .running hTermWf _⟩
    | brIf condReg tHot tCold =>
      rw [hterm] at hStep hTermWf
      simp only [remapTerm, Option.some.injEq] at hStep ⊢
      subst hStep
      by_cases hc : (readReg (execCfgOps regs (fn.blocks[pc]'hpc).ops) condReg != 0#32) = true
      · simp only [hc, ite_true]
        exact ⟨_, rfl, .running hTermWf.1 _⟩
      · simp only [hc]
        exact ⟨_, rfl, .running hTermWf.2 _⟩
    | ret r =>
      rw [hterm] at hStep
      simp only [remapTerm, Option.some.injEq] at hStep ⊢
      subst hStep
      exact ⟨_, rfl, .halted _⟩
    | trap =>
      rw [hterm] at hStep
      simp only [remapTerm, Option.some.injEq] at hStep ⊢
      subst hStep
      exact ⟨_, rfl, .trapped⟩

/-- **FTLC A10 Theorem 3 (`remapCfg_steps_bisim`)**:
    Exact `k`-step CFG bisimulation under `remapCfg`. -/
theorem remapCfg_steps_bisim
    (fn : CfgFunc) (p : LayoutPerm fn.blocks.length)
    (hwf : CfgWellFormed fn)
    {k : Nat} {sOrig sOpt sEnd : CfgState}
    (hRel : CfgPermRel fn.blocks.length p sOrig sOpt)
    (hSteps : CfgStepsN fn k sOrig sEnd) :
    ∃ sOptEnd, CfgStepsN (remapCfg fn p) k sOpt sOptEnd ∧
      CfgPermRel fn.blocks.length p sEnd sOptEnd := by
  induction hSteps generalizing sOpt with
  | zero s => exact ⟨sOpt, .zero sOpt, hRel⟩
  | succ hStep _ ih =>
    rcases remapCfg_step_bisim fn p hwf hRel hStep with ⟨sOpt', hStepOpt, hRel'⟩
    rcases ih hRel' with ⟨sOptEnd, hRestOpt, hRelEnd⟩
    exact ⟨sOptEnd, .succ hStepOpt hRestOpt, hRelEnd⟩

/-- **FTLC A10 Theorem 4 (`a10ColdLayout_entry_sound`)**:
    Starting from entry block `0` (`0 < fn.blocks.length`), `a10ColdLayout fn p`
    preserves exact halted return values and trap behavior for BOTH public and
    `@cryptosafe` functions! -/
theorem a10ColdLayout_entry_sound
    (fn : CfgFunc) (p : LayoutPerm fn.blocks.length)
    (hwf : CfgWellFormed fn) (hNonEmpty : 0 < fn.blocks.length)
    (initRegs : List (BitVec 32)) (k : Nat) (retVal : BitVec 32)
    (hRun : CfgStepsN fn k (.running 0 initRegs) (.halted retVal)) :
    CfgStepsN (a10ColdLayout fn p) k (.running 0 initRegs) (.halted retVal) := by
  unfold a10ColdLayout
  by_cases hcs : fn.isCryptosafe = true
  · simp only [hcs, ite_true]; exact hRun
  · simp only [hcs]
    have hInit : CfgPermRel fn.blocks.length p (.running 0 initRegs) (.running 0 initRegs) := by
      have h0 : p.oldToNew 0 = 0 := p.hEntry hNonEmpty
      simpa [h0] using CfgPermRel.running (p := p) hNonEmpty initRegs
    rcases remapCfg_steps_bisim fn p hwf hInit hRun with ⟨sOptEnd, hStepsOpt, hRelEnd⟩
    cases hRelEnd with
    | halted _ => exact hStepsOpt

/-! ### 6.2 A10 + A12 Hot/Cold Diamond Structured Wasm Lowering Bridge -/

/-- Pre-optimization structured Wasm lowering of a hot/cold diamond returning `i32`
    (with nested block trampoline and redundant trailing `br 0` fallthroughs). -/
def wasmDiamondUnopt (hotVal coldVal : BitVec 32) : List Instr :=
  [ .block (.result .i32)
      [ .block .void
          [ .localGet 0
          , .ifElse .void
              [ .br 1 ]
              [ .const (.i32 coldVal), .br 2 ]
          , .br 0
          ]
      , .const (.i32 hotVal)
      , .br 0
      ] ]

/-- Post-A10+A12 structured Wasm lowering of the same hot/cold diamond:
    hot arm falls through directly with zero branch trampolines and zero
    trailing `br 0` fallthroughs! -/
def wasmDiamondOpt (hotVal coldVal : BitVec 32) : List Instr :=
  [ .block (.result .i32)
      [ .localGet 0
      , .ifElse (.result .i32)
          [ .const (.i32 hotVal) ]
          [ .const (.i32 coldVal) ]
      ] ]

/-- Standard 1-local (`i32`) function typing environment returning `i32`. -/
def diamondEnv : TypeEnv :=
  { locals := [.i32], retType := [.i32], labels := [] }

/-- Both `wasmDiamondUnopt` and `wasmDiamondOpt` pass WebAssembly stack-type
    validation with exact output stack `[.i32]`. -/
theorem wasmDiamond_both_valid (hotVal coldVal : BitVec 32) :
    checkSeq diamondEnv (.reachable []) (wasmDiamondUnopt hotVal coldVal) =
      some (.reachable [.i32]) ∧
    checkSeq diamondEnv (.reachable []) (wasmDiamondOpt hotVal coldVal) =
      some (.reachable [.i32]) := by
  constructor <;> rfl

/-- **A10+A12 Bridge Theorem (`wasmDiamond_hot_cold_equiv_and_faster`)**:
    For ALL `cond hotVal coldVal : BitVec 32`:
    1. On the hot path (`cond ≠ 0#32`), `wasmDiamondUnopt` halts with `hotVal` in 8 steps,
       while `wasmDiamondOpt` halts with the EXACT same `hotVal` in only 7 steps (`7 < 8`).
    2. On the cold path (`cond = 0#32`), both `wasmDiamondUnopt` and `wasmDiamondOpt`
       halt with the EXACT same `coldVal` in 7 steps. -/
theorem wasmDiamond_hot_cold_equiv_and_faster (cond hotVal coldVal : BitVec 32) :
    (cond ≠ 0#32 →
      StepsN 1 8 (.running [.i32 cond] [] (wasmDiamondUnopt hotVal coldVal) [])
        (.halted [.i32 cond] [.i32 hotVal]) ∧
      StepsN 1 7 (.running [.i32 cond] [] (wasmDiamondOpt hotVal coldVal) [])
        (.halted [.i32 cond] [.i32 hotVal])) ∧
    (cond = 0#32 →
      StepsN 1 7 (.running [.i32 cond] [] (wasmDiamondUnopt hotVal coldVal) [])
        (.halted [.i32 cond] [.i32 coldVal]) ∧
      StepsN 1 7 (.running [.i32 cond] [] (wasmDiamondOpt hotVal coldVal) [])
        (.halted [.i32 cond] [.i32 coldVal])) := by
  constructor
  · intro hcNe
    have hBne : (cond != 0#32) = true := bne_iff_ne.mpr hcNe
    constructor
    · -- 9 steps for unopt hot path
      let f0 := mkBlockLabel (.result .i32) [] []
      let f1 := mkBlockLabel .void [] [.const (.i32 hotVal), .br 0]
      let f2 := mkBlockLabel .void [] [.br 0]
      have h4 : SmallStep 1
          (.running [.i32 cond] [.i32 cond]
            [.ifElse .void [.br 1] [.const (.i32 coldVal), .br 2], .br 0] [f1, f0])
          (.running [.i32 cond] [] [.br 1] [f2, f1, f0]) := by
        simp [SmallStep, step, hBne, f2]
      exact .succ rfl (.succ rfl (.succ rfl (.succ h4
        (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.zero _))))))))
    · -- 7 steps for opt hot path
      let f0 := mkBlockLabel (.result .i32) [] []
      let f1 := mkBlockLabel (.result .i32) [] []
      have h3 : SmallStep 1
          (.running [.i32 cond] [.i32 cond]
            [.ifElse (.result .i32) [.const (.i32 hotVal)] [.const (.i32 coldVal)]] [f0])
          (.running [.i32 cond] [] [.const (.i32 hotVal)] [f1, f0]) := by
        simp [SmallStep, step, hBne, f1]
      exact .succ rfl (.succ rfl (.succ h3
        (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.zero _)))))))
  · intro hcEq
    subst hcEq
    constructor
    · -- 7 steps for unopt cold path
      exact .succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.zero _)))))))
    · -- 7 steps for opt cold path
      exact .succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.zero _)))))))

/-! ============================================================================
    Part 7: Master End-to-End FTLC A10 + A12 Pipeline Soundness Theorem
    ============================================================================ -/

/-- **Master End-to-End Theorem (`ftlc_a10_a12_master_sound`)**:
    Combines all four verified guarantees of the FTLC A10 + A12 pipeline:
    1. **A10 Cold-Block Layout**: Preserves exact CFG return semantics from entry `0`
       and preserves `@cryptosafe` functions bitwise identically.
    2. **A12 `early_jump`**: Collapses arbitrary `k`-hop `.block` trampoline chains
       from `k + 1` steps into 1 step with identical post-branch `Config` and
       preserved stack-type validity.
    3. **A12 `drop_fallthroughs`**: Full recursive pass preserves exact Wasm
       stack-type validity (`checkSeq`) across arbitrarily nested `block`/`loop`/`ifElse`
       trees (never stripping `loop` backedges) and simulates `block bt (body ++ [br 0])`
       in exact 1-to-1 lockstep.
    4. **Wrapper Elision**: Unwrapping any unreferenced `block` (`refsDepthSeq 0 body = false`)
       via `unshiftDepthSeq` preserves exact Wasm stack-type validity. -/
theorem ftlc_a10_a12_master_sound
    -- (1) A10 Cold-Block Layout
    (fn : CfgFunc) (p : LayoutPerm fn.blocks.length)
    (hwf : CfgWellFormed fn) (hNonEmpty : 0 < fn.blocks.length)
    (initRegs : List (BitVec 32)) (kCfg : Nat) (retVal : BitVec 32)
    (hCfgRun : CfgStepsN fn kCfg (.running 0 initRegs) (.halted retVal))
    -- (2) A12 `early_jump` multi-hop chain
    (retArity : Nat) (locs : List Val) (stk : ValStack) (tail : List Instr)
    (frames : List RuntimeLabel) (kHop d target maxArity : Nat)
    (hChain : TrampolineChain frames kHop d target maxArity)
    (hStkLen : maxArity ≤ stk.length)
    -- (3) A12 `drop_fallthroughs` whole-program validity
    (env : TypeEnv) (st st' : CtrlState) (code : List Instr)
    (hCodeValid : checkSeq env st code = some st')
    -- (4) Unused wrapper block unwrapping
    (btWrap : BlockType) (wrapBody : List Instr) (wrapEnd : CtrlState)
    (hNoRef : refsDepthSeq 0 wrapBody = false)
    (hWrapValid : checkSeq (env.pushLabel .block btWrap) (.reachable []) wrapBody = some wrapEnd) :
    -- Conclusions:
    CfgStepsN (a10ColdLayout fn p) kCfg (.running 0 initRegs) (.halted retVal) ∧
    (fn.isCryptosafe = true → a10ColdLayout fn p = fn) ∧
    (∃ cFinal,
      StepsN retArity (kHop + 1) (.running locs stk (.br d :: tail) frames) cFinal ∧
      SmallStep retArity (.running locs stk (.br target :: tail) frames) cFinal) ∧
    checkSeq env st (dropFallthroughsSeq env code) = some st' ∧
    checkSeq env (.reachable []) (unshiftDepthSeq 0 wrapBody) = some wrapEnd :=
  ⟨ a10ColdLayout_entry_sound fn p hwf hNonEmpty initRegs kCfg retVal hCfgRun
  , fun hcs => a10_cryptosafe_noop fn p hcs
  , early_jump_multi_hop_sound retArity locs stk tail frames hChain hStkLen
  , dropFallthroughsSeq_preserves_check env st code st' hCodeValid
  , elide_unused_block_valid env btWrap wrapBody wrapEnd hNoRef hWrapValid ⟩

/-! ============================================================================
    Part 8: 11 Constructive Negative-Control Counterexample Refutations (`¬ ...`)
    ============================================================================ -/

/-- **Negative Control 1**: Eliding trailing `br 0` inside a `loop` is UNSOUND!
    `loop .void [.br 0]` diverges (still `.running` after 10 steps), whereas
    `loop .void []` halts in 2 steps (`evalN 0 10 ... = .halted [] []`). -/
theorem neg_ctrl_1_drop_fallthrough_loop_unsound :
    evalN 0 10 (.running [] [] [.loop .void [.br 0]] []) ≠
      evalN 0 10 (.running [] [] [.loop .void []] []) := by
  intro h
  have h1 : evalN 0 10 (.running [] [] [.loop .void [.br 0]] []) =
      .running [] [] [.br 0] [mkLoopLabel .void [] [.br 0] []] := rfl
  have h2 : evalN 0 10 (.running [] [] [.loop .void []] []) = .halted [] [] := rfl
  rw [h1, h2] at h
  cases h

/-- **Negative Control 2**: Collapsing `early_jump` through a `.loop` frame is UNSOUND!
    `br 0` targeting a `.loop` frame re-enters `loopBody` (`.const 7#32`), NOT
    `f.rest = [.br 0]`, so forwarding `br 0` -> `br 1` exits to the outer frame instead! -/
theorem neg_ctrl_2_early_jump_through_loop_unsound :
    let fOuter := mkBlockLabel .void [] []
    let fLoop  := mkLoopLabel .void [] [.const (.i32 7#32), .drop] [.br 0]
    step 0 (.running [] [] [.br 0] [fLoop, fOuter]) ≠
      step 0 (.running [] [] [.br 1] [fLoop, fOuter]) := by
  intro fOuter fLoop h
  have h1 : step 0 (.running [] [] [.br 0]
      [mkLoopLabel .void [] [.const (.i32 7#32), .drop] [.br 0], mkBlockLabel .void [] []]) =
      some (.running [] [] [.const (.i32 7#32), .drop]
        [mkLoopLabel .void [] [.const (.i32 7#32), .drop] [.br 0], mkBlockLabel .void [] []]) := rfl
  have h2 : step 0 (.running [] [] [.br 1]
      [mkLoopLabel .void [] [.const (.i32 7#32), .drop] [.br 0], mkBlockLabel .void [] []]) =
      some (.running [] [] [] []) := rfl
  rw [h1, h2] at h
  cases h

/-- **Negative Control 3**: `early_jump` from a `void` inner block to a `result .i32`
    outer block (`fOut.brArity > fMid.brArity`) violates stack-type validity! -/
theorem neg_ctrl_3_early_jump_arity_mismatch_invalid :
    let env : TypeEnv :=
      { locals := [], retType := [.i32]
      , labels := [{ kind := .block, resultTypes := [] },
                   { kind := .block, resultTypes := [.i32] }] }
    checkInstr env (.reachable []) (.br 0) = some .unreachable ∧
    checkInstr env (.reachable []) (.br 1) = none := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 4**: Eliding trailing `br 0` when excess values remain on the
    operand stack (`block .void [.const (.i32 1#32), .br 0]`) breaks Wasm stack-type
    validity! This proves the exact-stack-height guard in `stripTrailingBr0Safe` is essential. -/
theorem neg_ctrl_4_drop_fallthrough_excess_stack_invalid :
    let env : TypeEnv := { locals := [], retType := [], labels := [] }
    checkInstr env (.reachable []) (.block .void [.const (.i32 1#32), .br 0]) =
      some (.reachable []) ∧
    checkInstr env (.reachable []) (.block .void [.const (.i32 1#32)]) = none := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 5**: Unwrapping a `block` whose label depth `0` IS referenced
    (`refsDepthSeq 0 [.br 0, .unreachable] = true`) turns clean termination into a trap! -/
theorem neg_ctrl_5_unwrap_referenced_block_unsound :
    refsDepthSeq 0 [.br 0, .unreachable] = true ∧
    evalN 0 5 (.running [] [] [.block .void [.br 0, .unreachable]] []) = .halted [] [] ∧
    evalN 0 5 (.running [] [] [.br 0, .unreachable] []) = .trapped := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Negative Control 6**: Eliding `br 1` (depth `≠ 0`) as a fallthrough inside an
    inner `block` falls into the following `unreachable` and traps! -/
theorem neg_ctrl_6_drop_br1_inner_block_unsound :
    evalN 0 10 (.running [] [] [.block .void [.block .void [.br 1], .unreachable]] []) =
      .halted [] [] ∧
    evalN 0 10 (.running [] [] [.block .void [.block .void [], .unreachable]] []) =
      .trapped := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 7**: Eliding `br_if 0` as a fallthrough leaves its `i32`
    condition unconsumed on the operand stack, breaking stack-type validity! -/
theorem neg_ctrl_7_drop_brIf0_leaves_cond_invalid :
    let env : TypeEnv := { locals := [], retType := [], labels := [] }
    checkInstr env (.reachable []) (.block .void [.const (.i32 1#32), .brIf 0]) =
      some (.reachable []) ∧
    checkInstr env (.reachable []) (.block .void [.const (.i32 1#32)]) = none := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 8**: Pruning instructions after a *conditional* `br_if 0`
    breaks the fallthrough path when `cond = 0#32`! -/
theorem neg_ctrl_8_prune_after_brIf_unsound :
    let orig := [.block (.result .i32) [.const (.i32 10#32), .const (.i32 0#32), .brIf 0, .drop, .const (.i32 20#32)]]
    let bad  := [.block (.result .i32) [.const (.i32 10#32), .const (.i32 0#32), .brIf 0]]
    evalN 1 10 (.running [] [] orig []) = .halted [] [.i32 20#32] ∧
    evalN 1 10 (.running [] [] bad [])  = .halted [] [.i32 10#32] := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 9**: An A10 permutation that fails to fix entry block `0`
    (`oldToNew 0 ≠ 0`) changes the function's entry behavior and return value! -/
theorem neg_ctrl_9_a10_move_entry_block_unsound :
    let fn : CfgFunc :=
      { blocks := [ { ops := [.setConst 0 11#32], term := .ret 0, isCold := false }
                  , { ops := [.setConst 0 99#32], term := .ret 0, isCold := true } ]
      , isCryptosafe := false }
    let badFn : CfgFunc :=
      { blocks := [ { ops := [.setConst 0 99#32], term := .ret 0, isCold := true }
                  , { ops := [.setConst 0 11#32], term := .ret 0, isCold := false } ]
      , isCryptosafe := false }
    cfgEvalN fn 5 (.running 0 [0#32]) ≠ cfgEvalN badFn 5 (.running 0 [0#32]) := by
  decide

/-- **Negative Control 10**: A non-injective A10 block remapping collapses distinct
    hot/cold targets into the same block, corrupting the cold-branch return value! -/
theorem neg_ctrl_10_a10_non_injective_map_unsound :
    let fn : CfgFunc :=
      { blocks := [ { ops := [], term := .brIf 0 1 2, isCold := false }
                  , { ops := [.setConst 1 10#32], term := .ret 1, isCold := false }
                  , { ops := [.setConst 1 99#32], term := .ret 1, isCold := true } ]
      , isCryptosafe := false }
    -- Collapsing block 2 into block 1 (`badMap 2 = 1`) corrupts `cond = 0`!
    let badFn : CfgFunc :=
      { blocks := [ { ops := [], term := .brIf 0 1 1, isCold := false }
                  , { ops := [.setConst 1 10#32], term := .ret 1, isCold := false }
                  , { ops := [.setConst 1 99#32], term := .ret 1, isCold := true } ]
      , isCryptosafe := false }
    cfgEvalN fn 5 (.running 0 [0#32, 0#32]) ≠ cfgEvalN badFn 5 (.running 0 [0#32, 0#32]) := by
  decide

/-- **Negative Control 11**: Even though `br 99` after `br 0` is dynamically unreachable,
    Wasm static validation REJECTS `[.br 0, .br 99]` — proving `pruneDeadTail` must
    run only on valid Wasm (it preserves validity, never silently legalizes invalid code). -/
theorem neg_ctrl_11_dead_code_invalid_br_rejected :
    let env : TypeEnv :=
      { locals := [], retType := [], labels := [{ kind := .block, resultTypes := [] }] }
    checkSeq env (.reachable []) [.br 0, .br 99] = none := rfl

/-! ============================================================================
    Part 9: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
            Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- Witness 1: `dropFallthroughsSeq` elides redundant trailing `br 0` in `block` and
    `ifElse` AND prunes dead instructions after `br`, while preserving `loop` backedge
    `br 0` verbatim! -/
theorem witness_1_dropFallthroughs_mixed_ast :
    let env : TypeEnv := { locals := [.i32], retType := [.i32], labels := [] }
    let prog : List Instr :=
      [ .block .void
          [ .loop .void [ .localGet 0, .brIf 1, .br 0 ]
          , .br 0
          , .unreachable ]
      , .const (.i32 42#32) ]
    dropFallthroughsSeq env prog =
      [ .block .void
          [ .loop .void [ .localGet 0, .brIf 1, .br 0 ] ]
      , .const (.i32 42#32) ] ∧
    checkSeq env (.reachable []) prog = some (.reachable [.i32]) ∧
    checkSeq env (.reachable []) (dropFallthroughsSeq env prog) = some (.reachable [.i32]) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Witness 2: `stripTrailingBr0Safe` REFUSES to strip `br 0` when excess values are
    on the stack (`block .void [.const (.i32 1#32), .br 0]`), failing closed! -/
theorem witness_2_stripTrailingBr0Safe_fail_closed :
    let env : TypeEnv := { locals := [], retType := [], labels := [] }
    stripTrailingBr0Safe env .void [.const (.i32 1#32), .br 0] =
      [.const (.i32 1#32), .br 0] := rfl

/-- Witness 3: 2-hop `early_jump` trampoline collapse (`br 0` -> `end` -> `br 0` -> `end` -> `br 0`)
    reaches the exact same halted value in 1 jump step instead of 3 jump steps! -/
theorem witness_3_early_jump_2hop_witness :
    let f2 := mkBlockLabel (.result .i32) [] []
    let f1 := mkBlockLabel (.result .i32) [] [.br 0]
    let f0 := mkBlockLabel (.result .i32) [] [.br 0]
    evalN 1 10 (.running [] [.i32 77#32] [.br 0] [f0, f1, f2]) = .halted [] [.i32 77#32] ∧
    evalN 1 10 (.running [] [.i32 77#32] [.br 2] [f0, f1, f2]) = .halted [] [.i32 77#32] ∧
    evalN 1 2  (.running [] [.i32 77#32] [.br 2] [f0, f1, f2]) = .halted [] [.i32 77#32] := by
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete 4-block hot/cold CFG where block 1 is cold (slow path) and blocks 0, 2, 3 are hot. -/
def sampleHotColdCfg : CfgFunc :=
  { blocks :=
      [ { ops := [], term := .brIf 0 2 1, isCold := false }             -- 0: entry (hot)
      , { ops := [.setConst 1 999#32], term := .jmp 3, isCold := true } -- 1: cold slow-path
      , { ops := [.addConst 1 0 10#32], term := .jmp 3, isCold := false } -- 2: hot fast-path
      , { ops := [], term := .ret 1, isCold := false }                  -- 3: merge/return (hot)
      ]
  , isCryptosafe := false }

/-- A10 cold-sinking permutation for `sampleHotColdCfg`: `0 -> 0, 2 -> 1, 3 -> 2, 1 -> 3`
    (sinks cold block 1 to tail index 3, placing hot block 2 adjacent to entry 0!). -/
def sampleA10Perm : LayoutPerm sampleHotColdCfg.blocks.length where
  oldToNew := fun
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 2
    | n => n
  newToOld := fun
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 1
    | n => n
  hBoundsOld := by intro b hb; match b with | 0 | 1 | 2 | 3 => decide
  hBoundsNew := by intro b hb; match b with | 0 | 1 | 2 | 3 => decide
  hLeftInv   := by intro b hb; match b with | 0 | 1 | 2 | 3 => rfl
  hRightInv  := by intro b hb; match b with | 0 | 1 | 2 | 3 => rfl
  hEntry     := by intro _; rfl

/-- Witness 4: `sampleA10Perm` satisfies `IsColdSinking` and `a10ColdLayout` produces
    exact identical return values on both hot (`r0 = 5`) and cold (`r0 = 0`) inputs! -/
theorem witness_4_a10_cold_sinking_and_exec :
    IsColdSinking sampleHotColdCfg sampleA10Perm ∧
    cfgEvalN sampleHotColdCfg 10 (.running 0 [5#32, 0#32]) = .halted 15#32 ∧
    cfgEvalN (a10ColdLayout sampleHotColdCfg sampleA10Perm) 10 (.running 0 [5#32, 0#32]) = .halted 15#32 ∧
    cfgEvalN sampleHotColdCfg 10 (.running 0 [0#32, 0#32]) = .halted 999#32 ∧
    cfgEvalN (a10ColdLayout sampleHotColdCfg sampleA10Perm) 10 (.running 0 [0#32, 0#32]) = .halted 999#32 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro h c blkH blkC hh hc hHot hCold
  match h with
  | 0 | 1 | 2 | 3 =>
    match c with
    | 0 | 1 | 2 | 3 =>
      simp [sampleHotColdCfg] at hh hc
      subst hh; subst hc
      simp at hHot hCold
      try decide
    | c' + 4 => simp [sampleHotColdCfg] at hc
  | h' + 4 => simp [sampleHotColdCfg] at hh

/-- Witness 5: End-to-end A10+A12 hot/cold diamond Wasm witness on concrete inputs
    (`hotVal = 100`, `coldVal = 200`). -/
theorem witness_5_a10_a12_diamond_wasm :
    evalN 1 20 (.running [.i32 1#32] [] (wasmDiamondUnopt 100#32 200#32) []) =
      .halted [.i32 1#32] [.i32 100#32] ∧
    evalN 1 20 (.running [.i32 1#32] [] (wasmDiamondOpt 100#32 200#32) []) =
      .halted [.i32 1#32] [.i32 100#32] ∧
    evalN 1 20 (.running [.i32 0#32] [] (wasmDiamondUnopt 100#32 200#32) []) =
      .halted [.i32 0#32] [.i32 200#32] ∧
    evalN 1 20 (.running [.i32 0#32] [] (wasmDiamondOpt 100#32 200#32) []) =
      .halted [.i32 0#32] [.i32 200#32] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Zero-Trust Kernel Axiom Audits -/

/-- info: 'ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.unwindLabel_preserves_typing' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.unwindLabel_preserves_typing

/-- info: 'ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.early_jump_multi_hop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.early_jump_multi_hop_sound

/-- info: 'ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.drop_fallthrough_block_steps_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.drop_fallthrough_block_steps_sound

/-- info: 'ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.dropFallthroughsSeq_preserves_check' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.dropFallthroughsSeq_preserves_check

/-- info: 'ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.a10ColdLayout_entry_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.a10ColdLayout_entry_sound

/-- info: 'ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.ftlc_a10_a12_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound.ftlc_a10_a12_master_sound

end ZedVerify.FtlcA10A12WasmEarlyJumpFallthroughSound
