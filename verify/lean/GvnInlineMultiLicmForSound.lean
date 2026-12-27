/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Dominator-Tree GVN/CSE, Multi-Block Function Inlining with SSA VReg/Block
  Remapping, and `for`-Loop Invariant Read-Only Memory Hoisting

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GvnInlineMultiLicmForSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_gvn.zed`
        (dominator-tree DFS preorder scoped value-number table, commutative
         canonicalization, unchecked integer algebraic identities, `@cryptosafe`
         and `#secret`-taint guards)
    - `zed/selfhost/stage1_driver/ir_opt_gvn_cse.zed`
        (dominator-tree pure CSE, cross-block memory-clean redundant load
         elimination, store-to-load invalidation)
    - `zed/selfhost/stage1_driver/ir_opt_inline_multi.zed`
        (multi-block CFG block-split inlining, fresh SSA vreg & block ID
         remapping, parameter binding, `ret` splicing to continuation block,
         callee `tail_call` detargeting, entry-block-0 target guard)
    - `zed/selfhost/stage1_driver/ir_opt_mem_licm_helpers.zed` &
      `zed/selfhost/stage1_driver/ir_opt_licm_arr.zed`,
      `zed/selfhost/codegen/ssa_flat_licm.zed`, and
      `zed/selfhost/codegen/ssa_flat_header_licm_ext.zed` (`flat_licm`
        for-loop invariant read-only memory hoisting into preheader,
        aliasing-write rejection, 0-trip speculation safety & header guard verification)

  Zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches):

    Part 1 — Low-ZIR Multi-Block SSA IR, Partial Memory Model, Dominance,
             and Fuel-Indexed Operational Semantics
    Part 2 — Dominator-Tree GVN/CSE, Commutative Canonicalization, Algebraic
             Identities, Scoped Dominance Table & Cross-Block RLE Soundness
    Part 3 — Multi-Block Function Inlining with Fresh SSA VReg/Block Remapping,
             Return Splicing, and Tail-Call Detargeting Soundness
    Part 4 — `for`-Loop Invariant Read-Only Memory Hoisting (LICM) &
             Flat-Header Speculation Guard Soundness
    Part 5 — `@cryptosafe` Constant-Time Non-Interference & End-to-End
             Composed Pipeline Soundness
    Part 6 — 10 Constructive Negative Counterexample Witnesses
    Part 7 — Kernel-Checked Executable Positive & Negative Witnesses

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/GvnInlineMultiLicmForSound.lean
-/

namespace ZedVerify.GvnInlineMultiLicmForSound

/-! ============================================================================
    Part 1: Low-ZIR Multi-Block SSA IR, Partial Memory Model, Dominance,
            and Fuel-Indexed Operational Semantics
    ============================================================================ -/

abbrev VReg := Nat
abbrev BlockId := Nat
abbrev FuncId := Nat
abbrev Addr := Nat

/-- Security classification for `@cryptosafe` taint tracking. -/
inductive SecLevel where
  | pub
  | secret
  deriving DecidableEq, Repr

/-- Pure binary operators in Low-ZIR. -/
inductive BinOp where
  | add
  | sub
  | mul
  | cmpEq
  | cmpNe
  | cmpLt
  | cmpLe
  deriving DecidableEq, Repr

/-- Pure unary operators in Low-ZIR. -/
inductive UnOp where
  | idCopy
  | neg
  deriving DecidableEq, Repr

/-- Low-ZIR SSA instructions. -/
inductive Instr where
  | param (dst : VReg) (idx : Nat)
  | constVal (dst : VReg) (v : Int)
  | unOp (dst : VReg) (op : UnOp) (src : VReg)
  | binOp (dst : VReg) (op : BinOp) (lhs rhs : VReg)
  | load (dst : VReg) (base : VReg) (off : Nat)
  | store (base : VReg) (off : Nat) (val : VReg)
  | callDirect (dst : VReg) (callee : FuncId) (args : List VReg)
  | nop
  deriving DecidableEq, Repr

/-- Block terminators in Low-ZIR. -/
inductive Term where
  | jmp (target : BlockId)
  | brIf (cond : VReg) (thenBlk elseBlk : BlockId)
  | ret (val : VReg)
  | tailCall (callee : FuncId) (args : List VReg)
  deriving DecidableEq, Repr

/-- SSA phi node mapping predecessor block IDs to incoming vregs. -/
structure PhiNode where
  dst : VReg
  incoming : List (BlockId × VReg)
  deriving DecidableEq, Repr

/-- A single Low-ZIR basic block. -/
structure BasicBlock where
  id : BlockId
  phis : List PhiNode
  instrs : List Instr
  term : Term
  deriving DecidableEq, Repr

/-- A Low-ZIR SSA function. -/
structure IrFunc where
  fid : FuncId
  arity : Nat
  entry : BlockId
  blocks : List BasicBlock
  cryptoSafe : Bool
  secretRegs : List VReg
  deriving DecidableEq, Repr

/-- A Low-ZIR program is a list of functions. -/
abbrev Program := List IrFunc

/-- Register file mapping virtual registers to integer values. -/
abbrev RegEnv := VReg → Int

/-- Partial memory mapping addresses to `Option Int` (`none` = unmapped/fault). -/
abbrev Mem := Addr → Option Int

/-- Empty register file (all zero). -/
def RegEnv.empty : RegEnv := fun _ => 0

/-- Update a single virtual register in `RegEnv`. -/
def RegEnv.set (env : RegEnv) (r : VReg) (v : Int) : RegEnv :=
  fun x => if x = r then v else env x

/-- Update a single memory address in `Mem`. -/
def Mem.write (mem : Mem) (a : Addr) (v : Int) : Mem :=
  fun x => if x = a then some v else mem x

/-- Compute effective memory address from base register value and constant offset.
    Negative base pointers map to `none` (invalid address / fault). -/
def computeAddr (baseVal : Int) (off : Nat) : Option Addr :=
  if baseVal < 0 then none
  else some (baseVal.toNat + off)

/-- Read memory at `(baseVal, off)`. -/
def memLoad (mem : Mem) (baseVal : Int) (off : Nat) : Option Int :=
  match computeAddr baseVal off with
  | none => none
  | some a => mem a

/-- Write memory at `(baseVal, off)`. -/
def memStore (mem : Mem) (baseVal : Int) (off : Nat) (v : Int) : Option Mem :=
  match computeAddr baseVal off with
  | none => none
  | some a =>
    match mem a with
    | none => none
    | some _ => some (Mem.write mem a v)

/-- Evaluate a unary operator. -/
def evalUnOp (op : UnOp) (x : Int) : Int :=
  match op with
  | .idCopy => x
  | .neg => -x

/-- Evaluate a binary operator. -/
def evalBinOp (op : BinOp) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .cmpEq => if x == y then 1 else 0
  | .cmpNe => if x != y then 1 else 0
  | .cmpLt => if x < y then 1 else 0
  | .cmpLe => if x ≤ y then 1 else 0

/-- Observable side-channel leakage events for `@cryptosafe` constant-time analysis. -/
inductive TraceEvent where
  | trLoad (addr : Option Addr)
  | trStore (addr : Option Addr)
  | trBranch (taken : Bool)
  | trCall (callee : FuncId)
  deriving DecidableEq, Repr

/-- Execution outcome of a function call. -/
inductive ExecOutcome where
  | ok (retVal : Int) (mem : Mem)
  | fault
  | outOfFuel

/-- Execution outcome paired with a constant-time leakage trace. -/
structure TracedOutcome where
  outcome : ExecOutcome
  trace : List TraceEvent

/-- Look up a function by `FuncId` in a `Program`. -/
def lookupFunc (prog : Program) (fid : FuncId) : Option IrFunc :=
  prog.find? (fun f => f.fid == fid)

/-- Look up a basic block by `BlockId` in an `IrFunc`. -/
def lookupBlock (f : IrFunc) (bid : BlockId) : Option BasicBlock :=
  f.blocks.find? (fun b => b.id == bid)

/-- Look up a phi node's incoming register for predecessor `pred`. -/
def lookupPhiIncoming (inc : List (BlockId × VReg)) (pred : BlockId) : Option VReg :=
  match inc.find? (fun p => p.1 == pred) with
  | some (_, r) => some r
  | none => none

/-- Evaluate a list of phi nodes simultaneously using the pre-phi `env`. -/
def evalPhis (phis : List PhiNode) (pred : BlockId) (baseEnv curEnv : RegEnv) : Option RegEnv :=
  match phis with
  | [] => some curEnv
  | phi :: rest =>
    match lookupPhiIncoming phi.incoming pred with
    | none => none
    | some src => evalPhis rest pred baseEnv (RegEnv.set curEnv phi.dst (baseEnv src))

/-- Bind actual argument values to parameter registers `0 .. args.length - 1`. -/
def bindArgs (vals : List Int) : RegEnv :=
  let rec go (idx : Nat) (vs : List Int) (env : RegEnv) : RegEnv :=
    match vs with
    | [] => env
    | v :: rest => go (idx + 1) rest (RegEnv.set env idx v)
  go 0 vals RegEnv.empty

/-- Single-instruction evaluation for pure and memory instructions (excluding `callDirect`). -/
def evalSimpleInstr (i : Instr) (env : RegEnv) (mem : Mem) : Option (RegEnv × Mem) :=
  match i with
  | .param dst idx => some (RegEnv.set env dst (env idx), mem)
  | .constVal dst v => some (RegEnv.set env dst v, mem)
  | .unOp dst op src => some (RegEnv.set env dst (evalUnOp op (env src)), mem)
  | .binOp dst op lhs rhs =>
      some (RegEnv.set env dst (evalBinOp op (env lhs) (env rhs)), mem)
  | .load dst base off =>
      match memLoad mem (env base) off with
      | none => none
      | some v => some (RegEnv.set env dst v, mem)
  | .store base off val =>
      match memStore mem (env base) off (env val) with
      | none => none
      | some mem' => some (env, mem')
  | .callDirect _ _ _ => none
  | .nop => some (env, mem)

/-- Sequential evaluation of a list of simple (non-call) instructions. -/
def evalSimpleInstrs (instrs : List Instr) (env : RegEnv) (mem : Mem) :
    Option (RegEnv × Mem) :=
  match instrs with
  | [] => some (env, mem)
  | i :: rest =>
    match evalSimpleInstr i env mem with
    | none => none
    | some (env', mem') => evalSimpleInstrs rest env' mem'

/-- Trace emitted by a single simple instruction. -/
def simpleInstrTrace (i : Instr) (env : RegEnv) : List TraceEvent :=
  match i with
  | .load _ base off => [.trLoad (computeAddr (env base) off)]
  | .store base off _ => [.trStore (computeAddr (env base) off)]
  | .callDirect _ callee _ => [.trCall callee]
  | _ => []

/-- Fuel-indexed interprocedural operational semantics for Low-ZIR. -/
def evalProgram (prog : Program) (fuel : Nat) (f : IrFunc) (curBlk : BlockId)
    (predBlk : Option BlockId) (env : RegEnv) (mem : Mem) : ExecOutcome :=
  match fuel with
  | 0 => .outOfFuel
  | fuel' + 1 =>
    match lookupBlock f curBlk with
    | none => .fault
    | some blk =>
      let envAfterPhi? : Option RegEnv :=
        match predBlk with
        | none => some env
        | some p => evalPhis blk.phis p env env
      match envAfterPhi? with
      | none => .fault
      | some env0 =>
        evalInstrsAndTerm prog fuel' f curBlk blk.instrs blk.term env0 mem
where
  evalInstrsAndTerm (prog : Program) (fuel : Nat) (f : IrFunc) (curBlk : BlockId)
      (instrs : List Instr) (term : Term) (env : RegEnv) (mem : Mem) : ExecOutcome :=
    match instrs with
    | [] =>
      match term with
      | .jmp target => evalProgram prog fuel f target (some curBlk) env mem
      | .brIf cond tBlk eBlk =>
          let nextBlk := if env cond != 0 then tBlk else eBlk
          evalProgram prog fuel f nextBlk (some curBlk) env mem
      | .ret v => .ok (env v) mem
      | .tailCall callee args =>
          match lookupFunc prog callee with
          | none => .fault
          | some g =>
              let argVals := args.map env
              if argVals.length != g.arity then .fault
              else evalProgram prog fuel g g.entry none (bindArgs argVals) mem
    | i :: rest =>
      match i with
      | .callDirect dst callee args =>
          match lookupFunc prog callee with
          | none => .fault
          | some g =>
              let argVals := args.map env
              if argVals.length != g.arity then .fault
              else
                match evalProgram prog fuel g g.entry none (bindArgs argVals) mem with
                | .ok rv mem' =>
                    evalInstrsAndTerm prog fuel f curBlk rest term
                      (RegEnv.set env dst rv) mem'
                | .fault => .fault
                | .outOfFuel => .outOfFuel
      | _ =>
          match evalSimpleInstr i env mem with
          | none => .fault
          | some (env', mem') =>
              evalInstrsAndTerm prog fuel f curBlk rest term env' mem'

/-- Entry-point evaluation of a function `f` in `prog` on argument list `args`. -/
def evalFuncEntry (prog : Program) (fuel : Nat) (f : IrFunc)
    (args : List Int) (mem : Mem) : ExecOutcome :=
  if args.length != f.arity then .fault
  else evalProgram prog fuel f f.entry none (bindArgs args) mem

/-- Traced fuel-indexed operational semantics recording observable side-channel events. -/
def evalProgramTrace (prog : Program) (fuel : Nat) (f : IrFunc) (curBlk : BlockId)
    (predBlk : Option BlockId) (env : RegEnv) (mem : Mem) : TracedOutcome :=
  match fuel with
  | 0 => { outcome := .outOfFuel, trace := [] }
  | fuel' + 1 =>
    match lookupBlock f curBlk with
    | none => { outcome := .fault, trace := [] }
    | some blk =>
      let envAfterPhi? : Option RegEnv :=
        match predBlk with
        | none => some env
        | some p => evalPhis blk.phis p env env
      match envAfterPhi? with
      | none => { outcome := .fault, trace := [] }
      | some env0 =>
        evalInstrsTrace prog fuel' f curBlk blk.instrs blk.term env0 mem
where
  evalInstrsTrace (prog : Program) (fuel : Nat) (f : IrFunc) (curBlk : BlockId)
      (instrs : List Instr) (term : Term) (env : RegEnv) (mem : Mem) : TracedOutcome :=
    match instrs with
    | [] =>
      match term with
      | .jmp target => evalProgramTrace prog fuel f target (some curBlk) env mem
      | .brIf cond tBlk eBlk =>
          let taken := env cond != 0
          let nextBlk := if taken then tBlk else eBlk
          let res := evalProgramTrace prog fuel f nextBlk (some curBlk) env mem
          { outcome := res.outcome, trace := .trBranch taken :: res.trace }
      | .ret v => { outcome := .ok (env v) mem, trace := [] }
      | .tailCall callee args =>
          match lookupFunc prog callee with
          | none => { outcome := .fault, trace := [.trCall callee] }
          | some g =>
              let argVals := args.map env
              if argVals.length != g.arity then
                { outcome := .fault, trace := [.trCall callee] }
              else
                let res := evalProgramTrace prog fuel g g.entry none (bindArgs argVals) mem
                { outcome := res.outcome, trace := .trCall callee :: res.trace }
    | i :: rest =>
      match i with
      | .callDirect dst callee args =>
          match lookupFunc prog callee with
          | none => { outcome := .fault, trace := [.trCall callee] }
          | some g =>
              let argVals := args.map env
              if argVals.length != g.arity then
                { outcome := .fault, trace := [.trCall callee] }
              else
                let sub := evalProgramTrace prog fuel g g.entry none (bindArgs argVals) mem
                match sub.outcome with
                | .ok rv mem' =>
                    let tail := evalInstrsTrace prog fuel f curBlk rest term
                      (RegEnv.set env dst rv) mem'
                    { outcome := tail.outcome,
                      trace := .trCall callee :: (sub.trace ++ tail.trace) }
                | .fault => { outcome := .fault, trace := .trCall callee :: sub.trace }
                | .outOfFuel => { outcome := .outOfFuel, trace := .trCall callee :: sub.trace }
      | _ =>
          let ev := simpleInstrTrace i env
          match evalSimpleInstr i env mem with
          | none => { outcome := .fault, trace := ev }
          | some (env', mem') =>
              let tail := evalInstrsTrace prog fuel f curBlk rest term env' mem'
              { outcome := tail.outcome, trace := ev ++ tail.trace }

/-! ### Core Register, Memory, and Instruction Algebra Lemmas -/

/-- Theorem 1: Reading the register just written by `RegEnv.set` returns the written value. -/
theorem regEnv_set_same (env : RegEnv) (r : VReg) (v : Int) :
    RegEnv.set env r v r = v := by
  simp [RegEnv.set]

/-- Theorem 2: Reading a distinct register after `RegEnv.set` returns the original value. -/
theorem regEnv_set_other (env : RegEnv) (r x : VReg) (v : Int) (hne : x ≠ r) :
    RegEnv.set env r v x = env x := by
  simp [RegEnv.set, hne]

/-- Theorem 3: Writing the same register twice keeps the second write. -/
theorem regEnv_set_shadow (env : RegEnv) (r : VReg) (v₁ v₂ : Int) :
    RegEnv.set (RegEnv.set env r v₁) r v₂ = RegEnv.set env r v₂ := by
  funext x
  by_cases h : x = r
  · simp [RegEnv.set, h]
  · simp [RegEnv.set, h]

/-- Theorem 4: Writes to distinct registers commute. -/
theorem regEnv_set_comm (env : RegEnv) (r₁ r₂ : VReg) (v₁ v₂ : Int) (hne : r₁ ≠ r₂) :
    RegEnv.set (RegEnv.set env r₁ v₁) r₂ v₂ = RegEnv.set (RegEnv.set env r₂ v₂) r₁ v₁ := by
  funext x
  by_cases h1 : x = r₁
  · subst h1
    simp [RegEnv.set, hne]
  · by_cases h2 : x = r₂
    · subst h2
      simp [RegEnv.set, h1]
    · simp [RegEnv.set, h1, h2]

/-- Theorem 5: Reading the address just written by `Mem.write` returns `some v`. -/
theorem mem_write_same (mem : Mem) (a : Addr) (v : Int) :
    Mem.write mem a v a = some v := by
  simp [Mem.write]

/-- Theorem 6: Reading a distinct address after `Mem.write` returns the original value. -/
theorem mem_write_other (mem : Mem) (a x : Addr) (v : Int) (hne : x ≠ a) :
    Mem.write mem a v x = mem x := by
  simp [Mem.write, hne]

/-- Theorem 7: `evalSimpleInstrs` distributes over list append (`xs ++ ys`). -/
theorem evalSimpleInstrs_append (xs ys : List Instr) (env : RegEnv) (mem : Mem) :
    evalSimpleInstrs (xs ++ ys) env mem =
      match evalSimpleInstrs xs env mem with
      | none => none
      | some (env', mem') => evalSimpleInstrs ys env' mem' := by
  induction xs generalizing env mem with
  | nil => simp [evalSimpleInstrs]
  | cons i rest ih =>
    simp only [List.cons_append, evalSimpleInstrs]
    cases h : evalSimpleInstr i env mem with
    | none => rfl
    | some p => exact ih p.1 p.2

/-- Theorem 8: `nop` is a left/right identity for `evalSimpleInstr`. -/
theorem evalSimpleInstr_nop (env : RegEnv) (mem : Mem) :
    evalSimpleInstr .nop env mem = some (env, mem) := rfl

/-- Theorem 9: `evalSimpleInstr` on `idCopy` copies `env src` into `dst` without touching `mem`. -/
theorem evalSimpleInstr_idCopy (dst src : VReg) (env : RegEnv) (mem : Mem) :
    evalSimpleInstr (.unOp dst .idCopy src) env mem =
      some (RegEnv.set env dst (env src), mem) := rfl

/-- Destination register written by an instruction (if any). -/
def instrDef (i : Instr) : Option VReg :=
  match i with
  | .param dst _ => some dst
  | .constVal dst _ => some dst
  | .unOp dst _ _ => some dst
  | .binOp dst _ _ _ => some dst
  | .load dst _ _ => some dst
  | .store _ _ _ => none
  | .callDirect dst _ _ => some dst
  | .nop => none

/-- Registers read by an instruction. -/
def instrUses (i : Instr) : List VReg :=
  match i with
  | .param _ idx => [idx]
  | .constVal _ _ => []
  | .unOp _ _ src => [src]
  | .binOp _ _ lhs rhs => [lhs, rhs]
  | .load _ base _ => [base]
  | .store base _ val => [base, val]
  | .callDirect _ _ args => args
  | .nop => []

/-- Predicate: instruction `i` does not write register `r`. -/
def instrPreservesReg (i : Instr) (r : VReg) : Prop :=
  instrDef i ≠ some r

/-- Theorem 10: A simple instruction that does not define `r` preserves `env r`. -/
theorem evalSimpleInstr_preserves_reg (i : Instr) (env env' : RegEnv) (mem mem' : Mem)
    (r : VReg) (hpres : instrPreservesReg i r)
    (heval : evalSimpleInstr i env mem = some (env', mem')) :
    env' r = env r := by
  cases i with
  | param dst idx =>
    simp [evalSimpleInstr] at heval
    rcases heval with ⟨rfl, _⟩
    have hne : r ≠ dst := by
      intro h; exact hpres (by simp [instrDef, h])
    exact regEnv_set_other env dst r (env idx) hne
  | constVal dst v =>
    simp [evalSimpleInstr] at heval
    rcases heval with ⟨rfl, _⟩
    have hne : r ≠ dst := by
      intro h; exact hpres (by simp [instrDef, h])
    exact regEnv_set_other env dst r v hne
  | unOp dst op src =>
    simp [evalSimpleInstr] at heval
    rcases heval with ⟨rfl, _⟩
    have hne : r ≠ dst := by
      intro h; exact hpres (by simp [instrDef, h])
    exact regEnv_set_other env dst r (evalUnOp op (env src)) hne
  | binOp dst op lhs rhs =>
    simp [evalSimpleInstr] at heval
    rcases heval with ⟨rfl, _⟩
    have hne : r ≠ dst := by
      intro h; exact hpres (by simp [instrDef, h])
    exact regEnv_set_other env dst r (evalBinOp op (env lhs) (env rhs)) hne
  | load dst base off =>
    simp [evalSimpleInstr] at heval
    cases hl : memLoad mem (env base) off with
    | none => simp [hl] at heval
    | some v =>
      simp [hl] at heval
      rcases heval with ⟨rfl, _⟩
      have hne : r ≠ dst := by
        intro h; exact hpres (by simp [instrDef, h])
      exact regEnv_set_other env dst r v hne
  | store base off val =>
    simp [evalSimpleInstr] at heval
    cases hs : memStore mem (env base) off (env val) with
    | none => simp [hs] at heval
    | some m' =>
      simp [hs] at heval
      rcases heval with ⟨rfl, _⟩
      rfl
  | callDirect _ _ _ =>
    simp [evalSimpleInstr] at heval
  | nop =>
    simp [evalSimpleInstr] at heval
    rcases heval with ⟨rfl, _⟩
    rfl

/-- Theorem 11: A sequence of simple instructions preserving `r` leaves `env r` unchanged. -/
theorem evalSimpleInstrs_preserves_reg (instrs : List Instr) (env env' : RegEnv)
    (mem mem' : Mem) (r : VReg)
    (hall : ∀ i ∈ instrs, instrPreservesReg i r)
    (heval : evalSimpleInstrs instrs env mem = some (env', mem')) :
    env' r = env r := by
  induction instrs generalizing env mem with
  | nil =>
    simp [evalSimpleInstrs] at heval
    rcases heval with ⟨rfl, _⟩
    rfl
  | cons i rest ih =>
    simp only [evalSimpleInstrs] at heval
    cases h1 : evalSimpleInstr i env mem with
    | none => simp [h1] at heval
    | some p =>
      simp [h1] at heval
      have hpres_i : instrPreservesReg i r := hall i (List.mem_cons_self ..)
      have hpres_rest : ∀ j ∈ rest, instrPreservesReg j r :=
        fun j hj => hall j (List.mem_cons_of_mem i hj)
      have hstep1 : p.1 r = env r := evalSimpleInstr_preserves_reg i env p.1 mem p.2 r hpres_i h1
      have hstep2 : env' r = p.1 r := ih p.1 p.2 hpres_rest heval
      exact hstep2.trans hstep1

/-- Theorem 12: Traced semantics always agrees with untraced outcome. -/
theorem evalProgramTrace_outcome_eq (prog : Program) (fuel : Nat) (f : IrFunc)
    (curBlk : BlockId) (predBlk : Option BlockId) (env : RegEnv) (mem : Mem) :
    (evalProgramTrace prog fuel f curBlk predBlk env mem).outcome =
      evalProgram prog fuel f curBlk predBlk env mem := by
  induction fuel generalizing f curBlk predBlk env mem with
  | zero => simp [evalProgramTrace, evalProgram]
  | succ fuel' ih =>
    have aux : ∀ (instrs : List Instr) (term : Term) (env0 : RegEnv) (mem0 : Mem),
        (evalProgramTrace.evalInstrsTrace prog fuel' f curBlk instrs term env0 mem0).outcome =
          evalProgram.evalInstrsAndTerm prog fuel' f curBlk instrs term env0 mem0 := by
      intro instrs term env0 mem0
      induction instrs generalizing env0 mem0 with
      | nil =>
        cases term with
        | jmp target =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
          exact ih f target (some curBlk) env0 mem0
        | brIf cond tBlk eBlk =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
          exact ih f _ (some curBlk) env0 mem0
        | ret v =>
          simp [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
        | tailCall callee args =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
          cases lookupFunc prog callee with
          | none => rfl
          | some g =>
            by_cases hlen : args.length = g.arity
            · simp only [List.length_map, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              exact ih g g.entry none (bindArgs (args.map env0)) mem0
            · simp [hlen]
      | cons i rest ihRest =>
        cases i with
        | callDirect dst callee args =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
          cases lookupFunc prog callee with
          | none => rfl
          | some g =>
            by_cases hlen : args.length = g.arity
            · simp only [List.length_map, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              have hsub := ih g g.entry none (bindArgs (args.map env0)) mem0
              rw [← hsub]
              cases (evalProgramTrace prog fuel' g g.entry none (bindArgs (args.map env0)) mem0).outcome with
              | ok rv mem' => exact ihRest (RegEnv.set env0 dst rv) mem'
              | fault => rfl
              | outOfFuel => rfl
            · simp [hlen]
        | param dst idx =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
          exact ihRest (RegEnv.set env0 dst (env0 idx)) mem0
        | constVal dst v =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
          exact ihRest (RegEnv.set env0 dst v) mem0
        | unOp dst op src =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
          exact ihRest (RegEnv.set env0 dst (evalUnOp op (env0 src))) mem0
        | binOp dst op lhs rhs =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
          exact ihRest (RegEnv.set env0 dst (evalBinOp op (env0 lhs) (env0 rhs))) mem0
        | load dst base off =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm, evalSimpleInstr]
          cases memLoad mem0 (env0 base) off with
          | none => rfl
          | some v => exact ihRest (RegEnv.set env0 dst v) mem0
        | store base off val =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm, evalSimpleInstr]
          cases memStore mem0 (env0 base) off (env0 val) with
          | none => rfl
          | some mem' => exact ihRest env0 mem'
        | nop =>
          simp only [evalProgramTrace.evalInstrsTrace, evalProgram.evalInstrsAndTerm]
          exact ihRest env0 mem0
    simp only [evalProgramTrace, evalProgram]
    cases hblk : lookupBlock f curBlk with
    | none => rfl
    | some blk =>
      cases predBlk with
      | none => exact aux blk.instrs blk.term env mem
      | some p =>
        cases hphi : evalPhis blk.phis p env env with
        | none => simp [hphi]
        | some env0 => simp only [hphi]; exact aux blk.instrs blk.term env0 mem

/-! ============================================================================
    Part 2: Dominator-Tree GVN/CSE, Commutative Canonicalization, Algebraic
            Identities, Scoped Dominance Table & Cross-Block RLE Soundness
    ============================================================================ -/

/-- Whether a binary operator is commutative (`ir_opt_gvn.zed`). -/
def isCommutative : BinOp → Bool
  | .add => true
  | .mul => true
  | .cmpEq => true
  | .cmpNe => true
  | _ => false

/-- Theorem 13: Every operator flagged by `isCommutative` is genuinely commutative. -/
theorem evalBinOp_comm (op : BinOp) (hcomm : isCommutative op = true) (x y : Int) :
    evalBinOp op x y = evalBinOp op y x := by
  cases op <;> simp [isCommutative] at hcomm
  · exact Int.add_comm x y
  · exact Int.mul_comm x y
  · by_cases h : x = y
    · subst h; rfl
    · have h' : y ≠ x := Ne.symm h
      simp [evalBinOp, h, h']
  · by_cases h : x = y
    · subst h; rfl
    · have h' : y ≠ x := Ne.symm h
      simp [evalBinOp, h, h']

/-- Canonicalize operands of commutative binary ops by ordering `(min a b, max a b)`. -/
def canonBinOperands (op : BinOp) (a b : VReg) : VReg × VReg :=
  if isCommutative op && b < a then (b, a) else (a, b)

/-- Canonicalize a `binOp` instruction (leaving non-commutative ops untouched). -/
def canonInstr (i : Instr) : Instr :=
  match i with
  | .binOp dst op lhs rhs =>
      let (a, b) := canonBinOperands op lhs rhs
      .binOp dst op a b
  | other => other

/-- Theorem 14: Commutative operand canonicalization preserves exact operational semantics. -/
theorem canonInstr_sound (i : Instr) (env : RegEnv) (mem : Mem) :
    evalSimpleInstr (canonInstr i) env mem = evalSimpleInstr i env mem := by
  cases i with
  | binOp dst op lhs rhs =>
    simp only [canonInstr, canonBinOperands]
    by_cases hc : isCommutative op = true
    · by_cases hlt : rhs < lhs
      · simp only [hc, hlt, decide_true, Bool.and_self, ↓reduceIte, evalSimpleInstr]
        rw [evalBinOp_comm op hc (env rhs) (env lhs)]
      · simp [hc, hlt]
    · simp [hc]
  | _ => rfl

/-- Constant-knowledge map used by GVN algebraic identity simplification. -/
abbrev ConstMap := VReg → Option Int

/-- Pure integer algebraic identity simplification (`ir_opt_gvn.zed`):
    `x + 0 = x`, `0 + x = x`, `x - 0 = x`, `x * 1 = x`, `1 * x = x`,
    `x * 0 = 0`, `0 * x = 0`, `x == x = 1`, `x != x = 0`, `x - x = 0`. -/
def simplifyBinOp (cm : ConstMap) (dst : VReg) (op : BinOp) (lhs rhs : VReg) : Instr :=
  match op with
  | .add =>
      if cm rhs == some 0 then .unOp dst .idCopy lhs
      else if cm lhs == some 0 then .unOp dst .idCopy rhs
      else .binOp dst .add lhs rhs
  | .sub =>
      if cm rhs == some 0 then .unOp dst .idCopy lhs
      else if lhs == rhs then .constVal dst 0
      else .binOp dst .sub lhs rhs
  | .mul =>
      if cm rhs == some 1 then .unOp dst .idCopy lhs
      else if cm lhs == some 1 then .unOp dst .idCopy rhs
      else if cm rhs == some 0 || cm lhs == some 0 then .constVal dst 0
      else .binOp dst .mul lhs rhs
  | .cmpEq =>
      if lhs == rhs then .constVal dst 1
      else .binOp dst .cmpEq lhs rhs
  | .cmpNe =>
      if lhs == rhs then .constVal dst 0
      else .binOp dst .cmpNe lhs rhs
  | _ => .binOp dst op lhs rhs

/-- Validity of `ConstMap` with respect to `RegEnv`. -/
def ConstMapValid (cm : ConstMap) (env : RegEnv) : Prop :=
  ∀ r v, cm r = some v → env r = v

/-- Theorem 15: Algebraic identity simplification preserves exact semantics whenever
    `ConstMapValid cm env` holds. -/
theorem simplifyBinOp_sound (cm : ConstMap) (env : RegEnv) (mem : Mem)
    (hcm : ConstMapValid cm env) (dst : VReg) (op : BinOp) (lhs rhs : VReg) :
    evalSimpleInstr (simplifyBinOp cm dst op lhs rhs) env mem =
      evalSimpleInstr (.binOp dst op lhs rhs) env mem := by
  cases op with
  | add =>
    simp only [simplifyBinOp]
    by_cases hr0 : cm rhs = some 0
    · have hev : env rhs = 0 := hcm rhs 0 hr0
      simp [hr0, evalSimpleInstr, evalUnOp, evalBinOp, hev]
    · have hr0' : (cm rhs == some 0) = false := by simp [hr0]
      rw [hr0']
      by_cases hl0 : cm lhs = some 0
      · have hev : env lhs = 0 := hcm lhs 0 hl0
        simp [hl0, evalSimpleInstr, evalUnOp, evalBinOp, hev]
      · have hl0' : (cm lhs == some 0) = false := by simp [hl0]
        simp [hl0']
  | sub =>
    simp only [simplifyBinOp]
    by_cases hr0 : cm rhs = some 0
    · have hev : env rhs = 0 := hcm rhs 0 hr0
      simp [hr0, evalSimpleInstr, evalUnOp, evalBinOp, hev]
    · have hr0' : (cm rhs == some 0) = false := by simp [hr0]
      rw [hr0']
      by_cases heq : lhs = rhs
      · subst heq; simp [evalSimpleInstr, evalBinOp]
      · simp [heq]
  | mul =>
    simp only [simplifyBinOp]
    by_cases hr1 : cm rhs = some 1
    · have hev : env rhs = 1 := hcm rhs 1 hr1
      simp [hr1, evalSimpleInstr, evalUnOp, evalBinOp, hev]
    · have hr1' : (cm rhs == some 1) = false := by simp [hr1]
      rw [hr1']
      by_cases hl1 : cm lhs = some 1
      · have hev : env lhs = 1 := hcm lhs 1 hl1
        simp [hl1, evalSimpleInstr, evalUnOp, evalBinOp, hev]
      · have hl1' : (cm lhs == some 1) = false := by simp [hl1]
        rw [hl1']
        by_cases hr0 : cm rhs = some 0
        · have hev : env rhs = 0 := hcm rhs 0 hr0
          simp [hr0, evalSimpleInstr, evalBinOp, hev]
        · have hr0' : (cm rhs == some 0) = false := by simp [hr0]
          rw [hr0']
          by_cases hl0 : cm lhs = some 0
          · have hev : env lhs = 0 := hcm lhs 0 hl0
            simp [hl0, evalSimpleInstr, evalBinOp, hev]
          · have hl0' : (cm lhs == some 0) = false := by simp [hl0]
            simp [hl0']
  | cmpEq =>
    simp only [simplifyBinOp]
    by_cases heq : lhs = rhs
    · subst heq; simp [evalSimpleInstr, evalBinOp]
    · simp [heq]
  | cmpNe =>
    simp only [simplifyBinOp]
    by_cases heq : lhs = rhs
    · subst heq; simp [evalSimpleInstr, evalBinOp]
    · simp [heq]
  | cmpLt => rfl
  | cmpLe => rfl

/-- Canonical GVN expression key for pure expressions and memory loads. -/
inductive ExprKey where
  | kConst (v : Int)
  | kUn (op : UnOp) (src : VReg)
  | kBin (op : BinOp) (lhs rhs : VReg)
  | kLoad (base : VReg) (off : Nat)
  deriving DecidableEq, Repr

/-- Whether an `ExprKey` depends on memory (i.e. a load key). -/
def ExprKey.isMemKey : ExprKey → Bool
  | .kLoad _ _ => true
  | _ => false

/-- Registers referenced by an `ExprKey`. -/
def ExprKey.uses : ExprKey → List VReg
  | .kConst _ => []
  | .kUn _ src => [src]
  | .kBin _ lhs rhs => [lhs, rhs]
  | .kLoad base _ => [base]

/-- Evaluate an `ExprKey` in `(env, mem)`. -/
def evalExprKey (env : RegEnv) (mem : Mem) : ExprKey → Option Int
  | .kConst v => some v
  | .kUn op src => some (evalUnOp op (env src))
  | .kBin op lhs rhs => some (evalBinOp op (env lhs) (env rhs))
  | .kLoad base off => memLoad mem (env base) off

/-- Extract canonical `ExprKey` from a GVN-eligible instruction. -/
def instrExprKey (i : Instr) : Option (VReg × ExprKey) :=
  match i with
  | .constVal dst v => some (dst, .kConst v)
  | .unOp dst op src => some (dst, .kUn op src)
  | .binOp dst op lhs rhs =>
      let (a, b) := canonBinOperands op lhs rhs
      some (dst, .kBin op a b)
  | .load dst base off => some (dst, .kLoad base off)
  | _ => none

/-- Scoped value-number table mapping canonical `ExprKey`s to dominating `VReg`s. -/
abbrev VnTable := List (ExprKey × VReg)

/-- Lookup a key in `VnTable`. -/
def vnLookup (tbl : VnTable) (k : ExprKey) : Option VReg :=
  match tbl.find? (fun p => p.1 == k) with
  | some (_, v) => some v
  | none => none

/-- Invalidate all memory-dependent (`kLoad`) entries in `VnTable` on store/call. -/
def vnKillMem (tbl : VnTable) : VnTable :=
  tbl.filter (fun p => !p.1.isMemKey)

/-- Invalidate any entry in `VnTable` whose key or value register mentions `r`
    (protects non-SSA updates; trivial no-op under strict SSA). -/
def vnKillReg (tbl : VnTable) (r : VReg) : VnTable :=
  tbl.filter (fun p => p.2 != r && !(r ∈ p.1.uses))

/-- Semantic validity invariant of a `VnTable`: every `(k, v)` in `tbl` evaluates
    to `some (env v)` in `(env, mem)`. -/
def VnTableValid (env : RegEnv) (mem : Mem) (tbl : VnTable) : Prop :=
  ∀ k v, (k, v) ∈ tbl → evalExprKey env mem k = some (env v)

/-- Theorem 16: `vnLookup` on a valid `VnTable` returns a register holding the
    exact value of `k`. -/
theorem vnLookup_sound (env : RegEnv) (mem : Mem) (tbl : VnTable) (k : ExprKey) (v : VReg)
    (hvalid : VnTableValid env mem tbl) (hlook : vnLookup tbl k = some v) :
    evalExprKey env mem k = some (env v) := by
  unfold vnLookup at hlook
  cases hf : tbl.find? (fun p => p.1 == k) with
  | none => simp [hf] at hlook
  | some p =>
    simp [hf] at hlook
    subst hlook
    have hmem : p ∈ tbl := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    have hk : p.1 = k := eq_of_beq heq
    rw [← hk]
    exact hvalid p.1 p.2 hmem

/-- Theorem 17: Evaluating `ExprKey` is unchanged when updating a register `r`
    not in `k.uses`. -/
theorem evalExprKey_set_unused (env : RegEnv) (mem : Mem) (k : ExprKey) (r : VReg) (val : Int)
    (hnot : r ∉ k.uses) :
    evalExprKey (RegEnv.set env r val) mem k = evalExprKey env mem k := by
  cases k with
  | kConst v => rfl
  | kUn op src =>
    have hne : src ≠ r := by
      intro h; exact hnot (by simp [ExprKey.uses, h])
    simp [evalExprKey, regEnv_set_other env r src val hne]
  | kBin op lhs rhs =>
    have hne1 : lhs ≠ r := by
      intro h; exact hnot (by simp [ExprKey.uses, h])
    have hne2 : rhs ≠ r := by
      intro h; exact hnot (by simp [ExprKey.uses, h])
    simp [evalExprKey, regEnv_set_other env r lhs val hne1,
          regEnv_set_other env r rhs val hne2]
  | kLoad base off =>
    have hne : base ≠ r := by
      intro h; exact hnot (by simp [ExprKey.uses, h])
    simp [evalExprKey, regEnv_set_other env r base val hne]

/-- Theorem 18: Pure (`!isMemKey`) expression keys are invariant under arbitrary memory changes. -/
theorem evalExprKey_pure_mem_indep (env : RegEnv) (mem₁ mem₂ : Mem) (k : ExprKey)
    (hpure : k.isMemKey = false) :
    evalExprKey env mem₁ k = evalExprKey env mem₂ k := by
  cases k with
  | kConst _ => rfl
  | kUn _ _ => rfl
  | kBin _ _ _ => rfl
  | kLoad _ _ => simp [ExprKey.isMemKey] at hpure

/-- Theorem 19: `vnKillMem` preserves `VnTableValid` across any memory transition `mem → mem'`. -/
theorem vnKillMem_valid (env : RegEnv) (mem mem' : Mem) (tbl : VnTable)
    (hvalid : VnTableValid env mem tbl) :
    VnTableValid env mem' (vnKillMem tbl) := by
  intro k v hmem
  simp only [vnKillMem, List.mem_filter, Bool.not_eq_true'] at hmem
  rcases hmem with ⟨hin, hpure⟩
  rw [evalExprKey_pure_mem_indep env mem' mem k hpure]
  exact hvalid k v hin

/-- Theorem 20: `vnKillReg` preserves `VnTableValid` across `RegEnv.set env r val`. -/
theorem vnKillReg_valid (env : RegEnv) (mem : Mem) (tbl : VnTable) (r : VReg) (val : Int)
    (hvalid : VnTableValid env mem tbl) :
    VnTableValid (RegEnv.set env r val) mem (vnKillReg tbl r) := by
  intro k v hmem
  simp only [vnKillReg, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
             Bool.not_eq_true', decide_eq_false_iff_not] at hmem
  rcases hmem with ⟨hin, hne, hnot⟩
  rw [evalExprKey_set_unused env mem k r val hnot]
  rw [regEnv_set_other env r v val hne]
  exact hvalid k v hin

/-- Single-instruction GVN/CSE step:
    - Skips `#secret`-tainted instructions (`secretRegs`).
    - Canonicalizes commutative ops, checks `VnTable`, replaces hits with `idCopy`,
      updates `VnTable` (killing `kLoad` on stores, killing shadowed regs). -/
def gvnStepInstr (secretRegs : List VReg) (tbl : VnTable) (i : Instr) : Instr × VnTable :=
  match instrExprKey i with
  | some (dst, k) =>
    if (dst ∈ secretRegs) || k.uses.any (fun r => r ∈ secretRegs) then
      (i, vnKillReg tbl dst)
    else
      match vnLookup tbl k with
      | some prevV =>
          let i' := Instr.unOp dst .idCopy prevV
          let tbl' := vnKillReg tbl dst
          let tbl'' := if dst ∈ k.uses then tbl' else (k, dst) :: tbl'
          (i', tbl'')
      | none =>
          let i' := canonInstr i
          let tbl' := vnKillReg tbl dst
          let tbl'' := if dst ∈ k.uses then tbl' else (k, dst) :: tbl'
          (i', tbl'')
  | none =>
    match i with
    | .store _ _ _ => (i, vnKillMem tbl)
    | .callDirect dst _ _ => (i, vnKillReg (vnKillMem tbl) dst)
    | .param dst _ => (i, vnKillReg tbl dst)
    | _ => (i, tbl)

/-- Helper: `instrExprKey` matches `evalSimpleInstr` value semantics. -/
theorem instrExprKey_eval_eq (i : Instr) (dst : VReg) (k : ExprKey)
    (env : RegEnv) (mem : Mem)
    (hk : instrExprKey i = some (dst, k)) :
    evalSimpleInstr i env mem =
      match evalExprKey env mem k with
      | none => none
      | some v => some (RegEnv.set env dst v, mem) := by
  cases i with
  | constVal d v =>
    simp [instrExprKey] at hk
    rcases hk with ⟨rfl, rfl⟩
    rfl
  | unOp d op src =>
    simp [instrExprKey] at hk
    rcases hk with ⟨rfl, rfl⟩
    rfl
  | binOp d op lhs rhs =>
    simp [instrExprKey] at hk
    rcases hk with ⟨rfl, rfl⟩
    simp only [evalSimpleInstr, evalExprKey, canonBinOperands]
    by_cases hc : isCommutative op = true
    · by_cases hlt : rhs < lhs
      · simp only [hc, hlt, decide_true, Bool.and_self, ↓reduceIte]
        rw [evalBinOp_comm op hc (env rhs) (env lhs)]
      · simp [hc, hlt]
    · simp [hc]
  | load d base off =>
    simp [instrExprKey] at hk
    rcases hk with ⟨rfl, rfl⟩
    simp [evalSimpleInstr, evalExprKey]
  | param _ _ => simp [instrExprKey] at hk
  | store _ _ _ => simp [instrExprKey] at hk
  | callDirect _ _ _ => simp [instrExprKey] at hk
  | nop => simp [instrExprKey] at hk

/-- Theorem 21: Single-instruction GVN/CSE (`gvnStepInstr`) preserves exact `(env', mem')`
    AND maintains `VnTableValid`! -/
theorem gvnStepInstr_sound (secretRegs : List VReg) (tbl : VnTable) (i : Instr)
    (env : RegEnv) (mem : Mem) (hvalid : VnTableValid env mem tbl) :
    evalSimpleInstr (gvnStepInstr secretRegs tbl i).1 env mem = evalSimpleInstr i env mem ∧
    ∀ env' mem', evalSimpleInstr i env mem = some (env', mem') →
      VnTableValid env' mem' (gvnStepInstr secretRegs tbl i).2 := by
  cases hk : instrExprKey i with
  | some p =>
    rcases p with ⟨dst, k⟩
    by_cases hsec : ((dst ∈ secretRegs) || k.uses.any (fun r => r ∈ secretRegs)) = true
    · have hgvn : gvnStepInstr secretRegs tbl i = (i, vnKillReg tbl dst) := by
        simp [gvnStepInstr, hk, hsec]
      rw [hgvn]
      refine ⟨rfl, ?_⟩
      intro env' mem' hev
      rw [instrExprKey_eval_eq i dst k env mem hk] at hev
      cases hek : evalExprKey env mem k with
      | none => simp [hek] at hev
      | some v =>
        simp [hek] at hev
        rcases hev with ⟨rfl, rfl⟩
        exact vnKillReg_valid env mem tbl dst v hvalid
    · cases hl : vnLookup tbl k with
      | some prevV =>
        have hgvn : gvnStepInstr secretRegs tbl i =
            (Instr.unOp dst .idCopy prevV,
             if dst ∈ k.uses then vnKillReg tbl dst else (k, dst) :: vnKillReg tbl dst) := by
          simp [gvnStepInstr, hk, hsec, hl]
        rw [hgvn]
        have hval_k : evalExprKey env mem k = some (env prevV) :=
          vnLookup_sound env mem tbl k prevV hvalid hl
        have heq_orig : evalSimpleInstr i env mem =
            some (RegEnv.set env dst (env prevV), mem) := by
          rw [instrExprKey_eval_eq i dst k env mem hk, hval_k]
        refine ⟨?_, ?_⟩
        · rw [heq_orig]; rfl
        · intro env' mem' hev
          rw [heq_orig] at hev
          injection hev with hpair
          injection hpair with h1 h2
          subst h1; subst h2
          have hkill := vnKillReg_valid env mem tbl dst (env prevV) hvalid
          by_cases hself : dst ∈ k.uses
          · simp [hself]; exact hkill
          · simp only [hself, ↓reduceIte]
            intro k' v' hmem'
            simp only [List.mem_cons] at hmem'
            rcases hmem' with heqp | hrest
            · injection heqp with hk' hv'
              rw [hk', hv']
              rw [evalExprKey_set_unused env mem k dst (env prevV) hself]
              rw [regEnv_set_same, hval_k]
            · exact hkill k' v' hrest
      | none =>
        have hgvn : gvnStepInstr secretRegs tbl i =
            (canonInstr i,
             if dst ∈ k.uses then vnKillReg tbl dst else (k, dst) :: vnKillReg tbl dst) := by
          simp [gvnStepInstr, hk, hsec, hl]
        rw [hgvn]
        refine ⟨canonInstr_sound i env mem, ?_⟩
        intro env' mem' hev
        rw [instrExprKey_eval_eq i dst k env mem hk] at hev
        cases hek : evalExprKey env mem k with
        | none => simp [hek] at hev
        | some v =>
          simp [hek] at hev
          rcases hev with ⟨rfl, rfl⟩
          have hkill := vnKillReg_valid env mem tbl dst v hvalid
          by_cases hself : dst ∈ k.uses
          · simp [hself]; exact hkill
          · simp only [hself, ↓reduceIte]
            intro k' v' hmem'
            simp only [List.mem_cons] at hmem'
            rcases hmem' with heqp | hrest
            · injection heqp with hk' hv'
              rw [hk', hv']
              rw [evalExprKey_set_unused env mem k dst v hself]
              rw [regEnv_set_same, hek]
            · exact hkill k' v' hrest
  | none =>
    cases i with
    | store base off val =>
      have hgvn : gvnStepInstr secretRegs tbl (.store base off val) =
          (.store base off val, vnKillMem tbl) := by simp [gvnStepInstr, instrExprKey]
      rw [hgvn]
      refine ⟨rfl, ?_⟩
      intro env' mem' hev
      simp [evalSimpleInstr] at hev
      cases hs : memStore mem (env base) off (env val) with
      | none => simp [hs] at hev
      | some m' =>
        simp [hs] at hev
        rcases hev with ⟨rfl, rfl⟩
        exact vnKillMem_valid env mem m' tbl hvalid
    | callDirect dst callee args =>
      have hgvn : gvnStepInstr secretRegs tbl (.callDirect dst callee args) =
          (.callDirect dst callee args, vnKillReg (vnKillMem tbl) dst) := by
        simp [gvnStepInstr, instrExprKey]
      rw [hgvn]
      refine ⟨rfl, ?_⟩
      intro env' mem' hev
      simp [evalSimpleInstr] at hev
    | param dst idx =>
      have hgvn : gvnStepInstr secretRegs tbl (.param dst idx) =
          (.param dst idx, vnKillReg tbl dst) := by simp [gvnStepInstr, instrExprKey]
      rw [hgvn]
      refine ⟨rfl, ?_⟩
      intro env' mem' hev
      simp [evalSimpleInstr] at hev
      rcases hev with ⟨rfl, rfl⟩
      exact vnKillReg_valid env mem tbl dst (env idx) hvalid
    | nop =>
      have hgvn : gvnStepInstr secretRegs tbl .nop = (.nop, tbl) := by
        simp [gvnStepInstr, instrExprKey]
      rw [hgvn]
      refine ⟨rfl, ?_⟩
      intro env' mem' hev
      simp [evalSimpleInstr] at hev
      rcases hev with ⟨rfl, rfl⟩
      exact hvalid
    | constVal _ _ => simp [instrExprKey] at hk
    | unOp _ _ _ => simp [instrExprKey] at hk
    | binOp _ _ _ _ => simp [instrExprKey] at hk
    | load _ _ _ => simp [instrExprKey] at hk

/-- Run GVN/CSE over a list of instructions, returning `(rewrittenInstrs, outTable)`. -/
def gvnBlockInstrs (secretRegs : List VReg) (tbl : VnTable) (instrs : List Instr) :
    List Instr × VnTable :=
  match instrs with
  | [] => ([], tbl)
  | i :: rest =>
      let (i', tbl1) := gvnStepInstr secretRegs tbl i
      let (rest', tbl2) := gvnBlockInstrs secretRegs tbl1 rest
      (i' :: rest', tbl2)

/-- Theorem 22: Full basic-block GVN/CSE (`gvnBlockInstrs`) preserves exact
    block operational semantics AND outputs a valid post-block `VnTable`. -/
theorem gvnBlockInstrs_sound (secretRegs : List VReg) (tbl : VnTable) (instrs : List Instr)
    (env : RegEnv) (mem : Mem) (hvalid : VnTableValid env mem tbl) :
    evalSimpleInstrs (gvnBlockInstrs secretRegs tbl instrs).1 env mem =
      evalSimpleInstrs instrs env mem ∧
    ∀ env' mem', evalSimpleInstrs instrs env mem = some (env', mem') →
      VnTableValid env' mem' (gvnBlockInstrs secretRegs tbl instrs).2 := by
  induction instrs generalizing tbl env mem with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro env' mem' hev
    simp [evalSimpleInstrs] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact hvalid
  | cons i rest ih =>
    simp only [gvnBlockInstrs, evalSimpleInstrs]
    have hstep := gvnStepInstr_sound secretRegs tbl i env mem hvalid
    rcases hstep with ⟨heq1, hval1⟩
    rw [heq1]
    cases h1 : evalSimpleInstr i env mem with
    | none =>
      refine ⟨rfl, ?_⟩
      intro _ _ hcontra; simp at hcontra
    | some p =>
      have hvalid1 : VnTableValid p.1 p.2 (gvnStepInstr secretRegs tbl i).2 :=
        hval1 p.1 p.2 h1
      exact ih (gvnStepInstr secretRegs tbl i).2 p.1 p.2 hvalid1

/-- Dominator-tree representation: maps each block to its immediate dominator (`none` for entry). -/
structure DomTree where
  entry : BlockId
  idom : BlockId → Option BlockId

/-- Bounded ancestor check `dominatesFuel fuel dt d b`: true iff `d` dominates `b`
    within `fuel` steps up the immediate-dominator chain. -/
def dominatesFuel (fuel : Nat) (dt : DomTree) (d b : BlockId) : Bool :=
  if d == b then true
  else
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match dt.idom b with
      | none => false
      | some p => dominatesFuel fuel' dt d p

/-- Theorem 23: Dominance is reflexive (`dominatesFuel fuel dt b b = true`). -/
theorem dominatesFuel_refl (fuel : Nat) (dt : DomTree) (b : BlockId) :
    dominatesFuel fuel dt b b = true := by
  unfold dominatesFuel
  simp

/-- Theorem 24: Immediate dominator dominates its child (`dt.idom b = some d → dominates d b`). -/
theorem dominatesFuel_idom (fuel : Nat) (dt : DomTree) (d b : BlockId)
    (hid : dt.idom b = some d) :
    dominatesFuel (fuel + 1) dt d b = true := by
  unfold dominatesFuel
  by_cases h : d = b
  · simp [h]
  · simp [h, hid, dominatesFuel_refl]

/-- Theorem 25: Dominance is transitive (adding fuel bounds). -/
theorem dominatesFuel_trans (f1 f2 : Nat) (dt : DomTree) (a b c : BlockId)
    (h1 : dominatesFuel f1 dt a b = true) (h2 : dominatesFuel f2 dt b c = true) :
    dominatesFuel (f1 + f2) dt a c = true := by
  induction f2 generalizing c with
  | zero =>
    unfold dominatesFuel at h2
    by_cases hbc : b = c
    · subst hbc
      simp only [Nat.add_zero]
      exact h1
    · simp [hbc] at h2
  | succ f2' ih =>
    unfold dominatesFuel at h2
    by_cases hbc : b = c
    · subst hbc
      have hmono : ∀ n m x y, dominatesFuel n dt x y = true →
          dominatesFuel (n + m) dt x y = true := by
        intro n m x y hxy
        induction n generalizing y with
        | zero =>
          unfold dominatesFuel at hxy
          by_cases heq : x = y
          · subst heq; exact dominatesFuel_refl _ _ _
          · simp [heq] at hxy
        | succ n' ihn =>
          unfold dominatesFuel at hxy
          by_cases heq : x = y
          · subst heq; exact dominatesFuel_refl _ _ _
          · simp [heq] at hxy
            cases hp : dt.idom y with
            | none => simp [hp] at hxy
            | some p =>
              simp [hp] at hxy
              have hstep : dominatesFuel (n' + m + 1) dt x y = true := by
                unfold dominatesFuel
                simp [heq, hp]
                exact ihn p hxy
              have hidx : n' + 1 + m = n' + m + 1 := by omega
              rw [hidx]
              exact hstep
      exact hmono f1 (f2' + 1) a b h1
    · simp [hbc] at h2
      cases hp : dt.idom c with
      | none => simp [hp] at h2
      | some p =>
        simp [hp] at h2
        have hrec := ih p h2
        have hidx : f1 + (f2' + 1) = (f1 + f2') + 1 := by omega
        rw [hidx]
        unfold dominatesFuel
        by_cases hac : a = c
        · simp [hac]
        · simp [hac, hp, hrec]

/-- Cross-block memory-clean RLE predicate: a block path is memory-clean if every
    instruction executed between dominator `d` and dominated block `b` is neither
    `store` nor `callDirect`. -/
def isMemCleanInstr : Instr → Bool
  | .store _ _ _ => false
  | .callDirect _ _ _ => false
  | _ => true

/-- Theorem 26: A memory-clean simple instruction leaves memory identically unchanged. -/
theorem evalSimpleInstr_memClean (i : Instr) (env env' : RegEnv) (mem mem' : Mem)
    (hclean : isMemCleanInstr i = true)
    (heval : evalSimpleInstr i env mem = some (env', mem')) :
    mem' = mem := by
  cases i with
  | store _ _ _ => simp [isMemCleanInstr] at hclean
  | callDirect _ _ _ => simp [isMemCleanInstr] at hclean
  | param _ _ => simp [evalSimpleInstr] at heval; exact heval.2.symm
  | constVal _ _ => simp [evalSimpleInstr] at heval; exact heval.2.symm
  | unOp _ _ _ => simp [evalSimpleInstr] at heval; exact heval.2.symm
  | binOp _ _ _ _ => simp [evalSimpleInstr] at heval; exact heval.2.symm
  | load _ base off =>
    simp [evalSimpleInstr] at heval
    cases hl : memLoad mem (env base) off with
    | none => simp [hl] at heval
    | some v => simp [hl] at heval; exact heval.2.symm
  | nop => simp [evalSimpleInstr] at heval; exact heval.2.symm

/-- Theorem 27: Cross-block memory-clean path preserves `VnTableValid` (including
    `kLoad` entries!) when SSA definitions along the path do not overwrite table regs. -/
theorem gvn_dom_path_rle_valid (pathInstrs : List Instr) (tbl : VnTable)
    (env env' : RegEnv) (mem mem' : Mem)
    (hvalid : VnTableValid env mem tbl)
    (hclean : ∀ i ∈ pathInstrs, isMemCleanInstr i = true)
    (hssa : ∀ i ∈ pathInstrs, ∀ k v, (k, v) ∈ tbl →
        instrPreservesReg i v ∧ ∀ r ∈ k.uses, instrPreservesReg i r)
    (heval : evalSimpleInstrs pathInstrs env mem = some (env', mem')) :
    VnTableValid env' mem' tbl := by
  induction pathInstrs generalizing env mem with
  | nil =>
    simp [evalSimpleInstrs] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact hvalid
  | cons i rest ih =>
    simp only [evalSimpleInstrs] at heval
    cases h1 : evalSimpleInstr i env mem with
    | none => simp [h1] at heval
    | some p =>
      simp [h1] at heval
      have hmem_eq : p.2 = mem :=
        evalSimpleInstr_memClean i env p.1 mem p.2 (hclean i (List.mem_cons_self ..)) h1
      have hval1 : VnTableValid p.1 p.2 tbl := by
        intro k v hmem_tbl
        have hpres := hssa i (List.mem_cons_self ..) k v hmem_tbl
        have hv_eq : p.1 v = env v :=
          evalSimpleInstr_preserves_reg i env p.1 mem p.2 v hpres.1 h1
        rw [hmem_eq, hv_eq]
        have hkey_eq : evalExprKey p.1 mem k = evalExprKey env mem k := by
          cases k with
          | kConst _ => rfl
          | kUn op src =>
            have hs := evalSimpleInstr_preserves_reg i env p.1 mem p.2 src
              (hpres.2 src (by simp [ExprKey.uses])) h1
            simp [evalExprKey, hs]
          | kBin op lhs rhs =>
            have hl := evalSimpleInstr_preserves_reg i env p.1 mem p.2 lhs
              (hpres.2 lhs (by simp [ExprKey.uses])) h1
            have hr := evalSimpleInstr_preserves_reg i env p.1 mem p.2 rhs
              (hpres.2 rhs (by simp [ExprKey.uses])) h1
            simp [evalExprKey, hl, hr]
          | kLoad base off =>
            have hb := evalSimpleInstr_preserves_reg i env p.1 mem p.2 base
              (hpres.2 base (by simp [ExprKey.uses])) h1
            simp [evalExprKey, hb]
        rw [hkey_eq]
        exact hvalid k v hmem_tbl
      exact ih p.1 p.2 hval1
        (fun j hj => hclean j (List.mem_cons_of_mem i hj))
        (fun j hj => hssa j (List.mem_cons_of_mem i hj))
        heval

/-- Function-level GVN/CSE pass: skips `@cryptosafe` functions verbatim (`ir_opt_gvn.zed`). -/
def gvnFunc (f : IrFunc) : IrFunc :=
  if f.cryptoSafe then f
  else
    { f with
      blocks := f.blocks.map (fun b =>
        let (instrs', _) := gvnBlockInstrs f.secretRegs [] b.instrs
        { b with instrs := instrs' }) }

/-- Theorem 28: `@cryptosafe` functions are skipped verbatim by `gvnFunc`. -/
theorem gvnFunc_cryptosafe_identity (f : IrFunc) (hcs : f.cryptoSafe = true) :
    gvnFunc f = f := by
  simp [gvnFunc, hcs]


/-! ============================================================================
    Part 3: Multi-Block Function Inlining with Fresh SSA VReg/Block Remapping,
            Return Splicing, and Tail-Call Detargeting Soundness
    ============================================================================ -/

/-- Virtual register remapping function for inlining a callee into a caller.
    Callee parameters `0 .. paramArgs.length - 1` map directly to the caller's
    actual argument registers; all other callee vregs `v` map to `vOff + v`. -/
def remapCalleeVReg (paramArgs : List VReg) (vOff : Nat) (v : VReg) : VReg :=
  if v < paramArgs.length then paramArgs.getD v 0 else vOff + v

/-- Block ID remapping function for inlining a callee's CFG into a caller. -/
def remapCalleeBlk (bOff : Nat) (b : BlockId) : BlockId :=
  bOff + b

/-- Remap all vregs inside a single instruction using `vm`. -/
def remapInstr (vm : VReg → VReg) : Instr → Instr
  | .param dst idx => .param (vm dst) (vm idx)
  | .constVal dst v => .constVal (vm dst) v
  | .unOp dst op src => .unOp (vm dst) op (vm src)
  | .binOp dst op lhs rhs => .binOp (vm dst) op (vm lhs) (vm rhs)
  | .load dst base off => .load (vm dst) (vm base) off
  | .store base off val => .store (vm base) off (vm val)
  | .callDirect dst callee args => .callDirect (vm dst) callee (args.map vm)
  | .nop => .nop

/-- Remap a phi node's destination register and incoming `(predBlk, srcReg)` pairs. -/
def remapPhi (vm : VReg → VReg) (bm : BlockId → BlockId) (phi : PhiNode) : PhiNode :=
  { dst := vm phi.dst,
    incoming := phi.incoming.map (fun p => (bm p.1, vm p.2)) }

/-- Remap a callee block terminator when splicing into a caller call site:
    - `jmp t` becomes `jmp (bm t)`
    - `brIf c t e` becomes `brIf (vm c) (bm t) (bm e)`
    - `ret v` becomes `[unOp retDst .idCopy (vm v)]` followed by `jmp contBlk`
    - `tailCall g args` is detargeted into `[callDirect retDst g (args.map vm)]`
      followed by `jmp contBlk` (`ir_opt_inline_multi.zed`). -/
def remapTerm (vm : VReg → VReg) (bm : BlockId → BlockId)
    (contBlk : BlockId) (retDst : VReg) : Term → List Instr × Term
  | .jmp t => ([], .jmp (bm t))
  | .brIf c t e => ([], .brIf (vm c) (bm t) (bm e))
  | .ret v => ([.unOp retDst .idCopy (vm v)], .jmp contBlk)
  | .tailCall g args => ([.callDirect retDst g (args.map vm)], .jmp contBlk)

/-- Remap an entire callee basic block for multi-block splicing into a caller. -/
def remapBlock (vm : VReg → VReg) (bm : BlockId → BlockId)
    (contBlk : BlockId) (retDst : VReg) (b : BasicBlock) : BasicBlock :=
  let (extraInstrs, term') := remapTerm vm bm contBlk retDst b.term
  { id := bm b.id,
    phis := b.phis.map (remapPhi vm bm),
    instrs := b.instrs.map (remapInstr vm) ++ extraInstrs,
    term := term' }

/-- Returns `true` iff any jump or branch inside `g` targets entry block `g.entry`
    (`inline_callee_targets_blk0` in `ir_opt_inline_multi.zed`). -/
def calleeTargetsEntry (g : IrFunc) : Bool :=
  g.blocks.any (fun b =>
    match b.term with
    | .jmp t => t == g.entry
    | .brIf _ t e => t == g.entry || e == g.entry
    | _ => false)

/-- Precondition guard for multi-block function inlining (`ir_opt_inline_multi.zed`). -/
def inlineEligible (caller callee : IrFunc) (args : List VReg) : Bool :=
  (!caller.cryptoSafe) &&
  (caller.fid != callee.fid) &&
  (args.length == callee.arity) &&
  (!calleeTargetsEntry callee)

/-- Theorem 29: Callee block remapping `b ↦ bOff + b` is injective. -/
theorem remapCalleeBlk_inj (bOff b₁ b₂ : BlockId)
    (h : remapCalleeBlk bOff b₁ = remapCalleeBlk bOff b₂) : b₁ = b₂ := by
  exact Nat.add_left_cancel h

/-- Theorem 30: Remapped callee block IDs are strictly disjoint from all caller block IDs `< bOff`. -/
theorem remapCalleeBlk_disjoint (bOff b₁ b₂ : BlockId) (hlt : b₁ < bOff) :
    remapCalleeBlk bOff b₂ ≠ b₁ := by
  unfold remapCalleeBlk
  dsimp only [BlockId] at *
  omega

/-- Theorem 31: Non-parameter callee vreg remapping is injective. -/
theorem remapCalleeVReg_inj_nonparam (paramArgs : List VReg) (vOff v₁ v₂ : VReg)
    (h1 : paramArgs.length ≤ v₁) (h2 : paramArgs.length ≤ v₂)
    (heq : remapCalleeVReg paramArgs vOff v₁ = remapCalleeVReg paramArgs vOff v₂) :
    v₁ = v₂ := by
  unfold remapCalleeVReg at heq
  have h1' : ¬ (v₁ < paramArgs.length) := Nat.not_lt.mpr h1
  have h2' : ¬ (v₂ < paramArgs.length) := Nat.not_lt.mpr h2
  simp [h1', h2'] at heq
  omega

/-- Theorem 32: Remapped non-parameter callee vregs never collide with any caller vreg `< vOff`. -/
theorem remapCalleeVReg_disjoint_caller (paramArgs : List VReg) (vOff r v : VReg)
    (hr : r < vOff) (hv : paramArgs.length ≤ v) :
    remapCalleeVReg paramArgs vOff v ≠ r := by
  unfold remapCalleeVReg
  have hv' : ¬ (v < paramArgs.length) := Nat.not_lt.mpr hv
  simp only [hv', ↓reduceIte]
  dsimp only [VReg] at *
  omega

/-- Simulation relation between caller's register file and callee's register file
    during execution of spliced callee blocks. -/
def InlineEnvRel (callerEnv calleeEnv : RegEnv) (paramArgs : List VReg) (vOff : Nat) : Prop :=
  ∀ v, calleeEnv v = callerEnv (remapCalleeVReg paramArgs vOff v)

/-- Helper: `bindArgs.go` sets indices `idx .. idx + vs.length - 1` and preserves others. -/
theorem bindArgs_go_get (idx : Nat) (vs : List Int) (env : RegEnv) (v : VReg) :
    bindArgs.go idx vs env v =
      if idx ≤ v ∧ v < idx + vs.length then vs.getD (v - idx) 0 else env v := by
  induction vs generalizing idx env with
  | nil =>
    simp only [bindArgs.go, List.length_nil, Nat.add_zero]
    have hnot : ¬ (idx ≤ v ∧ v < idx) := by dsimp only [VReg] at *; omega
    simp [hnot]
  | cons hd tl ih =>
    simp only [bindArgs.go, List.length_cons]
    rw [ih (idx + 1) (RegEnv.set env idx hd)]
    by_cases heq : v = idx
    · subst heq
      have h1 : ¬ (v + 1 ≤ v ∧ v < v + 1 + tl.length) := by dsimp only [VReg] at *; omega
      have h2 : v ≤ v ∧ v < v + (tl.length + 1) := by dsimp only [VReg] at *; omega
      simp [h1, h2, RegEnv.set]
    · by_cases hlt : idx ≤ v ∧ v < idx + (tl.length + 1)
      · have hgt : idx + 1 ≤ v ∧ v < idx + 1 + tl.length := by dsimp only [VReg] at *; omega
        simp only [hgt, hlt, and_self, ↓reduceIte]
        have hsub : v - idx = (v - (idx + 1)) + 1 := by dsimp only [VReg] at *; omega
        rw [hsub]
        rfl
      · have hnot : ¬ (idx + 1 ≤ v ∧ v < idx + 1 + tl.length) := by dsimp only [VReg] at *; omega
        simp [hnot, hlt, RegEnv.set, heq]

/-- Theorem 33: Initial `InlineEnvRel` holds at callee entry when caller's fresh
    vregs `≥ vOff` are zero-initialized and argument values match `paramArgs`. -/
theorem inlineEnvRel_init (callerEnv : RegEnv) (paramArgs : List VReg) (vOff : Nat)
    (hfreshZero : ∀ v, paramArgs.length ≤ v → callerEnv (vOff + v) = 0) :
    InlineEnvRel callerEnv (bindArgs (paramArgs.map callerEnv)) paramArgs vOff := by
  intro v
  unfold bindArgs remapCalleeVReg
  rw [bindArgs_go_get 0 (paramArgs.map callerEnv) RegEnv.empty v]
  simp only [Nat.zero_le, Nat.zero_add, List.length_map, true_and, Nat.sub_zero]
  by_cases hlt : v < paramArgs.length
  · simp only [hlt, ↓reduceIte]
    have hget : (paramArgs.map callerEnv).getD v 0 = callerEnv (paramArgs.getD v 0) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      have hsome : paramArgs[v]? = some (paramArgs[v]'hlt) := List.getElem?_eq_getElem hlt
      simp [hsome]
    exact hget
  · simp only [hlt, ↓reduceIte, RegEnv.empty]
    have hge : paramArgs.length ≤ v := Nat.not_lt.mp hlt
    exact (hfreshZero v hge).symm

/-- Theorem 34: Updating a non-parameter callee register `dst ≥ paramArgs.length`
    preserves `InlineEnvRel` AND leaves every caller register `< vOff` untouched! -/
theorem inlineEnvRel_set_nonparam (callerEnv calleeEnv : RegEnv)
    (paramArgs : List VReg) (vOff : Nat) (dst : VReg) (val : Int)
    (hrel : InlineEnvRel callerEnv calleeEnv paramArgs vOff)
    (hargsLow : ∀ a ∈ paramArgs, a < vOff)
    (hnonparam : paramArgs.length ≤ dst) :
    InlineEnvRel (RegEnv.set callerEnv (remapCalleeVReg paramArgs vOff dst) val)
                 (RegEnv.set calleeEnv dst val) paramArgs vOff ∧
    (∀ r, r < vOff → RegEnv.set callerEnv (remapCalleeVReg paramArgs vOff dst) val r = callerEnv r) := by
  have hdst_eq : remapCalleeVReg paramArgs vOff dst = vOff + dst := by
    unfold remapCalleeVReg
    have h : ¬ (dst < paramArgs.length) := Nat.not_lt.mpr hnonparam
    simp [h]
  constructor
  · intro v
    by_cases hv : v = dst
    · subst hv
      simp [RegEnv.set]
    · rw [regEnv_set_other calleeEnv dst v val hv]
      have hne_map : remapCalleeVReg paramArgs vOff v ≠ remapCalleeVReg paramArgs vOff dst := by
        rw [hdst_eq]
        by_cases hlt : v < paramArgs.length
        · unfold remapCalleeVReg
          simp only [hlt, ↓reduceIte]
          have hmem : paramArgs.getD v 0 ∈ paramArgs := by
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem hlt]
            exact List.getElem_mem hlt
          have hlow : paramArgs.getD v 0 < vOff := hargsLow _ hmem
          dsimp only [VReg] at *; omega
        · unfold remapCalleeVReg
          simp only [hlt, ↓reduceIte]
          dsimp only [VReg] at *; omega
      rw [regEnv_set_other callerEnv _ _ val hne_map]
      exact hrel v
  · intro r hr
    have hne : r ≠ remapCalleeVReg paramArgs vOff dst := by
      rw [hdst_eq]; omega
    exact regEnv_set_other callerEnv _ r val hne

/-- Predicate: instruction `i` never writes a callee parameter register `< arity`. -/
def instrNonParamDst (arity : Nat) (i : Instr) : Prop :=
  match instrDef i with
  | none => True
  | some dst => arity ≤ dst

/-- Theorem 35: Single-instruction simulation for remapped callee instructions:
    executing `remapInstr vm i` in `callerEnv` simulates `evalSimpleInstr i calleeEnv mem`,
    preserving `InlineEnvRel`, exact memory, and all caller registers `< vOff`. -/
theorem remapInstr_sim (paramArgs : List VReg) (vOff : Nat) (i : Instr)
    (callerEnv calleeEnv : RegEnv) (mem : Mem)
    (hrel : InlineEnvRel callerEnv calleeEnv paramArgs vOff)
    (hargsLow : ∀ a ∈ paramArgs, a < vOff)
    (hnp : instrNonParamDst paramArgs.length i) :
    match evalSimpleInstr i calleeEnv mem with
    | none => evalSimpleInstr (remapInstr (remapCalleeVReg paramArgs vOff) i) callerEnv mem = none
    | some (calleeEnv', mem') =>
        ∃ callerEnv',
          evalSimpleInstr (remapInstr (remapCalleeVReg paramArgs vOff) i) callerEnv mem =
            some (callerEnv', mem') ∧
          InlineEnvRel callerEnv' calleeEnv' paramArgs vOff ∧
          (∀ r, r < vOff → callerEnv' r = callerEnv r) := by
  let vm := remapCalleeVReg paramArgs vOff
  cases i with
  | param dst idx =>
    simp only [evalSimpleInstr, remapInstr]
    have hdst : paramArgs.length ≤ dst := hnp
    have hstep := inlineEnvRel_set_nonparam callerEnv calleeEnv paramArgs vOff dst
      (calleeEnv idx) hrel hargsLow hdst
    refine ⟨RegEnv.set callerEnv (vm dst) (callerEnv (vm idx)), ?_, ?_, ?_⟩
    · rfl
    · rw [← hrel idx]; exact hstep.1
    · intro r hr; rw [← hrel idx]; exact hstep.2 r hr
  | constVal dst v =>
    simp only [evalSimpleInstr, remapInstr]
    have hdst : paramArgs.length ≤ dst := hnp
    have hstep := inlineEnvRel_set_nonparam callerEnv calleeEnv paramArgs vOff dst v hrel hargsLow hdst
    exact ⟨RegEnv.set callerEnv (vm dst) v, rfl, hstep.1, hstep.2⟩
  | unOp dst op src =>
    simp only [evalSimpleInstr, remapInstr]
    have hdst : paramArgs.length ≤ dst := hnp
    have hstep := inlineEnvRel_set_nonparam callerEnv calleeEnv paramArgs vOff dst
      (evalUnOp op (calleeEnv src)) hrel hargsLow hdst
    refine ⟨RegEnv.set callerEnv (vm dst) (evalUnOp op (callerEnv (vm src))), rfl, ?_, ?_⟩
    · rw [← hrel src]; exact hstep.1
    · intro r hr; rw [← hrel src]; exact hstep.2 r hr
  | binOp dst op lhs rhs =>
    simp only [evalSimpleInstr, remapInstr]
    have hdst : paramArgs.length ≤ dst := hnp
    have hstep := inlineEnvRel_set_nonparam callerEnv calleeEnv paramArgs vOff dst
      (evalBinOp op (calleeEnv lhs) (calleeEnv rhs)) hrel hargsLow hdst
    refine ⟨RegEnv.set callerEnv (vm dst) (evalBinOp op (callerEnv (vm lhs)) (callerEnv (vm rhs))),
            rfl, ?_, ?_⟩
    · rw [← hrel lhs, ← hrel rhs]; exact hstep.1
    · intro r hr; rw [← hrel lhs, ← hrel rhs]; exact hstep.2 r hr
  | load dst base off =>
    simp only [evalSimpleInstr, remapInstr]
    rw [← hrel base]
    cases hl : memLoad mem (calleeEnv base) off with
    | none => rfl
    | some v =>
      dsimp only
      have hdst : paramArgs.length ≤ dst := hnp
      have hstep := inlineEnvRel_set_nonparam callerEnv calleeEnv paramArgs vOff dst v hrel hargsLow hdst
      exact ⟨RegEnv.set callerEnv (vm dst) v, rfl, hstep.1, hstep.2⟩
  | store base off val =>
    simp only [evalSimpleInstr, remapInstr]
    rw [← hrel base, ← hrel val]
    cases hs : memStore mem (calleeEnv base) off (calleeEnv val) with
    | none => rfl
    | some mem' =>
      dsimp only
      exact ⟨callerEnv, rfl, hrel, fun _ _ => rfl⟩
  | callDirect _ _ _ =>
    simp [evalSimpleInstr, remapInstr]
  | nop =>
    simp only [evalSimpleInstr, remapInstr]
    exact ⟨callerEnv, rfl, hrel, fun _ _ => rfl⟩

/-- Theorem 36: Multi-instruction block-body simulation for remapped callee instructions. -/
theorem remapInstrs_sim (paramArgs : List VReg) (vOff : Nat) (instrs : List Instr)
    (callerEnv calleeEnv : RegEnv) (mem : Mem)
    (hrel : InlineEnvRel callerEnv calleeEnv paramArgs vOff)
    (hargsLow : ∀ a ∈ paramArgs, a < vOff)
    (hnp : ∀ i ∈ instrs, instrNonParamDst paramArgs.length i) :
    match evalSimpleInstrs instrs calleeEnv mem with
    | none =>
        evalSimpleInstrs (instrs.map (remapInstr (remapCalleeVReg paramArgs vOff))) callerEnv mem = none
    | some (calleeEnv', mem') =>
        ∃ callerEnv',
          evalSimpleInstrs (instrs.map (remapInstr (remapCalleeVReg paramArgs vOff))) callerEnv mem =
            some (callerEnv', mem') ∧
          InlineEnvRel callerEnv' calleeEnv' paramArgs vOff ∧
          (∀ r, r < vOff → callerEnv' r = callerEnv r) := by
  induction instrs generalizing callerEnv calleeEnv mem with
  | nil =>
    simp only [List.map_nil, evalSimpleInstrs]
    exact ⟨callerEnv, rfl, hrel, fun _ _ => rfl⟩
  | cons i rest ih =>
    simp only [List.map_cons, evalSimpleInstrs]
    have hstep := remapInstr_sim paramArgs vOff i callerEnv calleeEnv mem hrel hargsLow
      (hnp i (List.mem_cons_self ..))
    cases h1 : evalSimpleInstr i calleeEnv mem with
    | none =>
      rw [h1] at hstep
      simp [hstep]
    | some p =>
      rcases p with ⟨e1, m1⟩
      rw [h1] at hstep
      rcases hstep with ⟨cEnv1, hc1, hrel1, hframe1⟩
      rw [hc1]
      dsimp only
      have hrest := ih cEnv1 e1 m1 hrel1 (fun j hj => hnp j (List.mem_cons_of_mem i hj))
      cases h2 : evalSimpleInstrs rest e1 m1 with
      | none =>
        rw [h2] at hrest
        exact hrest
      | some p2 =>
        rcases p2 with ⟨e2, m2⟩
        rw [h2] at hrest
        rcases hrest with ⟨cEnv2, hc2, hrel2, hframe2⟩
        exact ⟨cEnv2, hc2, hrel2, fun r hr => (hframe2 r hr).trans (hframe1 r hr)⟩

/-- Theorem 37: Phi incoming lookup commutes with injective block remapping `bOff + _`. -/
theorem lookupPhiIncoming_remap (vm : VReg → VReg) (bOff : Nat)
    (inc : List (BlockId × VReg)) (pred : BlockId) :
    lookupPhiIncoming (inc.map (fun p => (remapCalleeBlk bOff p.1, vm p.2)))
      (remapCalleeBlk bOff pred) =
      (lookupPhiIncoming inc pred).map vm := by
  induction inc with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, lookupPhiIncoming, List.find?]
    by_cases h : hd.1 = pred
    · subst h
      simp [remapCalleeBlk]
    · have h1 : (hd.1 == pred) = false := by simp [h]
      have h2 : (remapCalleeBlk bOff hd.1 == remapCalleeBlk bOff pred) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact h (remapCalleeBlk_inj bOff hd.1 pred heq)
      simp only [h1, h2]
      exact ih

/-- Theorem 38: Simultaneous phi evaluation in remapped multi-block callee simulates
    original callee phi evaluation, preserving `InlineEnvRel` and caller frame `< vOff`. -/
theorem remapPhis_sim (paramArgs : List VReg) (vOff bOff : Nat)
    (phis : List PhiNode) (pred : BlockId)
    (callerBase callerCur calleeBase calleeCur : RegEnv)
    (hrelBase : InlineEnvRel callerBase calleeBase paramArgs vOff)
    (hrelCur : InlineEnvRel callerCur calleeCur paramArgs vOff)
    (hargsLow : ∀ a ∈ paramArgs, a < vOff)
    (hnp : ∀ phi ∈ phis, paramArgs.length ≤ phi.dst) :
    match evalPhis phis pred calleeBase calleeCur with
    | none =>
        evalPhis (phis.map (remapPhi (remapCalleeVReg paramArgs vOff) (remapCalleeBlk bOff)))
          (remapCalleeBlk bOff pred) callerBase callerCur = none
    | some calleeOut =>
        ∃ callerOut,
          evalPhis (phis.map (remapPhi (remapCalleeVReg paramArgs vOff) (remapCalleeBlk bOff)))
            (remapCalleeBlk bOff pred) callerBase callerCur = some callerOut ∧
          InlineEnvRel callerOut calleeOut paramArgs vOff ∧
          (∀ r, r < vOff → callerOut r = callerCur r) := by
  induction phis generalizing callerCur calleeCur with
  | nil =>
    simp only [List.map_nil, evalPhis]
    exact ⟨callerCur, rfl, hrelCur, fun _ _ => rfl⟩
  | cons phi rest ih =>
    simp only [List.map_cons, evalPhis, remapPhi]
    rw [lookupPhiIncoming_remap (remapCalleeVReg paramArgs vOff) bOff phi.incoming pred]
    cases hlu : lookupPhiIncoming phi.incoming pred with
    | none => simp
    | some src =>
      simp only [Option.map_some]
      have hdst : paramArgs.length ≤ phi.dst := hnp phi (List.mem_cons_self ..)
      have hset := inlineEnvRel_set_nonparam callerCur calleeCur paramArgs vOff phi.dst
        (calleeBase src) hrelCur hargsLow hdst
      rw [← hrelBase src]
      have hrec := ih
        (RegEnv.set callerCur (remapCalleeVReg paramArgs vOff phi.dst) (calleeBase src))
        (RegEnv.set calleeCur phi.dst (calleeBase src))
        hset.1
        (fun q hq => hnp q (List.mem_cons_of_mem phi hq))
      cases hev : evalPhis rest pred calleeBase (RegEnv.set calleeCur phi.dst (calleeBase src)) with
      | none =>
        rw [hev] at hrec
        exact hrec
      | some calleeOut =>
        rw [hev] at hrec
        rcases hrec with ⟨callerOut, hcOut, hrelOut, hframeOut⟩
        exact ⟨callerOut, hcOut, hrelOut, fun r hr => (hframeOut r hr).trans (hset.2 r hr)⟩

/-- Theorem 39: Return splicing (`ret v` rewritten to `[unOp retDst .idCopy (vm v)] + jmp contBlk`)
    copies the exact callee return value into `retDst` and preserves all other caller registers. -/
theorem inline_ret_splice_sound (paramArgs : List VReg) (vOff : Nat)
    (retDst v : VReg) (callerEnv calleeEnv : RegEnv) (mem : Mem)
    (hrel : InlineEnvRel callerEnv calleeEnv paramArgs vOff) :
    evalSimpleInstrs [.unOp retDst .idCopy (remapCalleeVReg paramArgs vOff v)] callerEnv mem =
      some (RegEnv.set callerEnv retDst (calleeEnv v), mem) := by
  simp only [evalSimpleInstrs, evalSimpleInstr, evalUnOp, hrel v]

/-- Theorem 40: Callee `tailCall g args` detargeting passes the exact same argument
    values to `g` in the spliced caller as in the original callee. -/
theorem inline_tailcall_detarget_sound (paramArgs : List VReg) (vOff : Nat)
    (args : List VReg) (callerEnv calleeEnv : RegEnv)
    (hrel : InlineEnvRel callerEnv calleeEnv paramArgs vOff) :
    (args.map (remapCalleeVReg paramArgs vOff)).map callerEnv = args.map calleeEnv := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, ih]
    rw [hrel a]

/-- Theorem 41: Block lookup in `callerBlks ++ calleeBlks.map (remapBlock ...)` hits
    the exact remapped callee block when all `callerBlks` have `id < bOff`. -/
theorem lookupBlock_splice_callee (callerBlks calleeBlks : List BasicBlock)
    (vm : VReg → VReg) (bOff contBlk : BlockId) (retDst : VReg) (bid : BlockId)
    (hcallerLow : ∀ b ∈ callerBlks, b.id < bOff) :
    (callerBlks ++ calleeBlks.map (remapBlock vm (remapCalleeBlk bOff) contBlk retDst)).find?
      (fun b => b.id == remapCalleeBlk bOff bid) =
      (calleeBlks.find? (fun b => b.id == bid)).map
        (remapBlock vm (remapCalleeBlk bOff) contBlk retDst) := by
  induction callerBlks with
  | nil =>
    simp only [List.nil_append]
    induction calleeBlks with
    | nil => rfl
    | cons cb rest ihc =>
      simp only [List.map_cons, List.find?]
      by_cases h : cb.id = bid
      · subst h
        simp [remapBlock, remapCalleeBlk]
      · have h1 : (cb.id == bid) = false := by simp [h]
        have h2 : ((remapBlock vm (remapCalleeBlk bOff) contBlk retDst cb).id ==
                    remapCalleeBlk bOff bid) = false := by
          simp only [remapBlock, beq_eq_false_iff_ne]
          intro heq
          exact h (remapCalleeBlk_inj bOff cb.id bid heq)
        simp only [h1, h2]
        exact ihc
  | cons cb rest ih =>
    simp only [List.cons_append, List.find?]
    have hlow : cb.id < bOff := hcallerLow cb (List.mem_cons_self ..)
    have hne : (cb.id == remapCalleeBlk bOff bid) = false := by
      simp only [beq_eq_false_iff_ne]
      exact (remapCalleeBlk_disjoint bOff cb.id bid hlow).symm
    simp only [hne]
    exact ih (fun b hb => hcallerLow b (List.mem_cons_of_mem cb hb))

/-- Predicate: instruction is not `callDirect`. -/
def isNotCall : Instr → Prop
  | .callDirect _ _ _ => False
  | _ => True

def LeafMultiBlockCallee (g : IrFunc) : Prop :=
  ∀ b ∈ g.blocks,
    (∀ phi ∈ b.phis, g.arity ≤ phi.dst) ∧
    (∀ i ∈ b.instrs, instrNonParamDst g.arity i ∧ isNotCall i) ∧
    (match b.term with | .tailCall _ _ => False | _ => True)

/-- Helper: simple-only instruction list executes identically in `evalProgram.evalInstrsAndTerm`
    and `evalSimpleInstrs`. -/
theorem evalInstrsAndTerm_simple_split (prog : Program) (fuel : Nat) (f : IrFunc)
    (curBlk : BlockId) (xs ys : List Instr) (term : Term) (env : RegEnv) (mem : Mem)
    (hnoCall : ∀ i ∈ xs, isNotCall i) :
    evalProgram.evalInstrsAndTerm prog fuel f curBlk (xs ++ ys) term env mem =
      match evalSimpleInstrs xs env mem with
      | none => .fault
      | some (env', mem') =>
          evalProgram.evalInstrsAndTerm prog fuel f curBlk ys term env' mem' := by
  induction xs generalizing env mem with
  | nil => simp [evalSimpleInstrs]
  | cons i rest ih =>
    have hnc : isNotCall i := hnoCall i (List.mem_cons_self ..)
    have hncRest : ∀ j ∈ rest, isNotCall j :=
      fun j hj => hnoCall j (List.mem_cons_of_mem i hj)
    cases i with
    | callDirect _ _ _ => exact False.elim hnc
    | param dst idx =>
      simp only [List.cons_append, evalProgram.evalInstrsAndTerm, evalSimpleInstrs, evalSimpleInstr]
      exact ih (RegEnv.set env dst (env idx)) mem hncRest
    | constVal dst v =>
      simp only [List.cons_append, evalProgram.evalInstrsAndTerm, evalSimpleInstrs, evalSimpleInstr]
      exact ih (RegEnv.set env dst v) mem hncRest
    | unOp dst op src =>
      simp only [List.cons_append, evalProgram.evalInstrsAndTerm, evalSimpleInstrs, evalSimpleInstr]
      exact ih (RegEnv.set env dst (evalUnOp op (env src))) mem hncRest
    | binOp dst op lhs rhs =>
      simp only [List.cons_append, evalProgram.evalInstrsAndTerm, evalSimpleInstrs, evalSimpleInstr]
      exact ih (RegEnv.set env dst (evalBinOp op (env lhs) (env rhs))) mem hncRest
    | load dst base off =>
      simp only [List.cons_append, evalProgram.evalInstrsAndTerm, evalSimpleInstrs, evalSimpleInstr]
      cases memLoad mem (env base) off with
      | none => rfl
      | some v => exact ih (RegEnv.set env dst v) mem hncRest
    | store base off val =>
      simp only [List.cons_append, evalProgram.evalInstrsAndTerm, evalSimpleInstrs, evalSimpleInstr]
      cases memStore mem (env base) off (env val) with
      | none => rfl
      | some mem' => exact ih env mem' hncRest
    | nop =>
      simp only [List.cons_append, evalProgram.evalInstrsAndTerm, evalSimpleInstrs, evalSimpleInstr]
      exact ih env mem hncRest

/-- Theorem 42 (Main Multi-Block Inlining Simulation):
    When a leaf multi-block callee `g` is spliced into caller `f'` at offset `(vOff, bOff)`
    with continuation block `contBlk` and return register `retDst`, any multi-block execution
    of `g` returning `.ok rv mem'` is simulated step-for-step by `f'`, arriving at `contBlk`
    with `callerEnv' retDst = rv`, exact memory `mem'`, and every other caller register
    `r < vOff` (`r ≠ retDst`) preserved! -/
theorem inline_multiblock_exec_sim (prog : Program) (fuel : Nat)
    (f' g : IrFunc) (paramArgs : List VReg) (vOff bOff contBlk retDst : Nat)
    (curBlk : BlockId) (predBlk : Option BlockId)
    (callerEnv calleeEnv : RegEnv) (mem : Mem)
    (hleaf : LeafMultiBlockCallee g)
    (harity : paramArgs.length = g.arity)
    (hargsLow : ∀ a ∈ paramArgs, a < vOff)
    (hrel : InlineEnvRel callerEnv calleeEnv paramArgs vOff)
    (hblkMap : ∀ bid, lookupBlock f' (remapCalleeBlk bOff bid) =
      (lookupBlock g bid).map
        (remapBlock (remapCalleeVReg paramArgs vOff) (remapCalleeBlk bOff) contBlk retDst)) :
    match evalProgram prog fuel g curBlk predBlk calleeEnv mem with
    | .ok rv mem' =>
        ∃ remFuel cEnv' pBlk,
          evalProgram prog fuel f' (remapCalleeBlk bOff curBlk)
            (predBlk.map (remapCalleeBlk bOff)) callerEnv mem =
          evalProgram prog remFuel f' contBlk (some pBlk) cEnv' mem' ∧
          cEnv' retDst = rv ∧
          (∀ r, r < vOff → r ≠ retDst → cEnv' r = callerEnv r)
    | .fault =>
        evalProgram prog fuel f' (remapCalleeBlk bOff curBlk)
          (predBlk.map (remapCalleeBlk bOff)) callerEnv mem = .fault
    | .outOfFuel =>
        evalProgram prog fuel f' (remapCalleeBlk bOff curBlk)
          (predBlk.map (remapCalleeBlk bOff)) callerEnv mem = .outOfFuel := by
  induction fuel generalizing curBlk predBlk callerEnv calleeEnv mem with
  | zero => simp [evalProgram]
  | succ fuel' ih =>
    simp only [evalProgram]
    rw [hblkMap curBlk]
    cases hlu : lookupBlock g curBlk with
    | none => simp
    | some blk =>
      simp only [Option.map_some, remapBlock]
      have hblkMem : blk ∈ g.blocks := List.mem_of_find?_eq_some hlu
      have hwf := hleaf blk hblkMem
      rcases hwf with ⟨hphiNp, hinstrWf, htermWf⟩
      have hphiStep :
          match (match predBlk with
                 | none => some calleeEnv
                 | some p => evalPhis blk.phis p calleeEnv calleeEnv) with
          | none =>
              (match predBlk.map (remapCalleeBlk bOff) with
               | none => some callerEnv
               | some p => evalPhis (blk.phis.map (remapPhi (remapCalleeVReg paramArgs vOff)
                             (remapCalleeBlk bOff))) p callerEnv callerEnv) = none
          | some ce0 =>
              ∃ ke0,
                (match predBlk.map (remapCalleeBlk bOff) with
                 | none => some callerEnv
                 | some p => evalPhis (blk.phis.map (remapPhi (remapCalleeVReg paramArgs vOff)
                               (remapCalleeBlk bOff))) p callerEnv callerEnv) = some ke0 ∧
                InlineEnvRel ke0 ce0 paramArgs vOff ∧
                (∀ r, r < vOff → ke0 r = callerEnv r) := by
        cases predBlk with
        | none => exact ⟨callerEnv, rfl, hrel, fun _ _ => rfl⟩
        | some p =>
          simp only [Option.map_some]
          have hnp' : ∀ phi ∈ blk.phis, paramArgs.length ≤ phi.dst := by
            intro phi hpm; rw [harity]; exact hphiNp phi hpm
          exact remapPhis_sim paramArgs vOff bOff blk.phis p
            callerEnv callerEnv calleeEnv calleeEnv hrel hrel hargsLow hnp'
      cases hphiG : (match predBlk with
                     | none => some calleeEnv
                     | some p => evalPhis blk.phis p calleeEnv calleeEnv) with
      | none =>
        rw [hphiG] at hphiStep
        simp [hphiStep]
      | some ce0 =>
        rw [hphiG] at hphiStep
        rcases hphiStep with ⟨ke0, hke0, hrel0, hframe0⟩
        simp only [hke0]
        have hncOrig : ∀ i ∈ blk.instrs, isNotCall i :=
          fun i hi => (hinstrWf i hi).2
        have hncRemap : ∀ i ∈ blk.instrs.map (remapInstr (remapCalleeVReg paramArgs vOff)),
            isNotCall i := by
          intro i hi
          rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
          have hncj := hncOrig j hj
          cases j <;> simp [remapInstr, isNotCall] at hncj ⊢
        have hsplitG := evalInstrsAndTerm_simple_split prog fuel' g curBlk
          blk.instrs [] blk.term ce0 mem hncOrig
        rw [List.append_nil] at hsplitG
        rw [hsplitG]
        have hsplitF := evalInstrsAndTerm_simple_split prog fuel' f'
          (remapCalleeBlk bOff curBlk)
          (blk.instrs.map (remapInstr (remapCalleeVReg paramArgs vOff)))
          (remapTerm (remapCalleeVReg paramArgs vOff) (remapCalleeBlk bOff) contBlk retDst blk.term).1
          (remapTerm (remapCalleeVReg paramArgs vOff) (remapCalleeBlk bOff) contBlk retDst blk.term).2
          ke0 mem hncRemap
        rw [hsplitF]
        have hnpInstrs : ∀ i ∈ blk.instrs, instrNonParamDst paramArgs.length i := by
          intro i hi; rw [harity]; exact (hinstrWf i hi).1
        have hbodySim := remapInstrs_sim paramArgs vOff blk.instrs ke0 ce0 mem hrel0 hargsLow hnpInstrs
        cases hbodyG : evalSimpleInstrs blk.instrs ce0 mem with
        | none =>
          rw [hbodyG] at hbodySim
          simp [hbodySim]
        | some p1 =>
          rw [hbodyG] at hbodySim
          rcases hbodySim with ⟨ke1, hke1, hrel1, hframe1⟩
          rw [hke1]
          have hframe01 : ∀ r, r < vOff → ke1 r = callerEnv r :=
            fun r hr => (hframe1 r hr).trans (hframe0 r hr)
          cases hterm : blk.term with
          | jmp t =>
            simp only [remapTerm, evalProgram.evalInstrsAndTerm]
            have hrec := ih t (some curBlk) ke1 p1.1 p1.2 hrel1
            cases hres : evalProgram prog fuel' g t (some curBlk) p1.1 p1.2 with
            | ok rv mem' =>
              rw [hres] at hrec
              rcases hrec with ⟨rf, cEnv', pBlk, heq, hret, hfr⟩
              exact ⟨rf, cEnv', pBlk, heq, hret, fun r hr hne => (hfr r hr hne).trans (hframe01 r hr)⟩
            | fault => rw [hres] at hrec; exact hrec
            | outOfFuel => rw [hres] at hrec; exact hrec
          | brIf c t e =>
            simp only [remapTerm, evalProgram.evalInstrsAndTerm]
            rw [← hrel1 c]
            let nextB := if p1.1 c != 0 then t else e
            have hite : (if p1.1 c != 0 then remapCalleeBlk bOff t else remapCalleeBlk bOff e) =
                remapCalleeBlk bOff nextB := by
              by_cases hc : (p1.1 c != 0) = true <;> simp [hc, nextB]
            rw [hite]
            have hrec := ih nextB (some curBlk) ke1 p1.1 p1.2 hrel1
            cases hres : evalProgram prog fuel' g nextB (some curBlk) p1.1 p1.2 with
            | ok rv mem' =>
              rw [hres] at hrec
              rcases hrec with ⟨rf, cEnv', pBlk, heq, hret, hfr⟩
              exact ⟨rf, cEnv', pBlk, heq, hret, fun r hr hne => (hfr r hr hne).trans (hframe01 r hr)⟩
            | fault => rw [hres] at hrec; exact hrec
            | outOfFuel => rw [hres] at hrec; exact hrec
          | ret v =>
            simp only [remapTerm, evalProgram.evalInstrsAndTerm, evalSimpleInstr, evalUnOp]
            refine ⟨fuel', RegEnv.set ke1 retDst (ke1 (remapCalleeVReg paramArgs vOff v)),
                    remapCalleeBlk bOff curBlk, rfl, ?_, ?_⟩
            · rw [regEnv_set_same, ← hrel1 v]
            · intro r hr hne
              rw [regEnv_set_other ke1 retDst r _ hne]
              exact hframe01 r hr
          | tailCall _ _ =>
            rw [hterm] at htermWf
            exact False.elim htermWf

/-! ============================================================================
    Part 4: `for`-Loop Invariant Read-Only Memory Hoisting (LICM) &
            Flat-Header Speculation Guard Soundness
    ============================================================================ -/

/-- Structured `for`-loop representation (`preheader` + counted `body`). -/
structure ForLoop where
  iv : VReg
  startReg : VReg
  limitReg : VReg
  step : Int
  preheader : List Instr
  body : List Instr
  deriving DecidableEq, Repr

/-- Fuel-bounded execution of a `for`-loop body while `env iv < env limitReg`. -/
def evalForBodyLoop (fuel : Nat) (iv limitReg : VReg) (step : Int)
    (body : List Instr) (env : RegEnv) (mem : Mem) : Option (RegEnv × Mem) :=
  match fuel with
  | 0 => some (env, mem)
  | fuel' + 1 =>
    if env iv < env limitReg then
      match evalSimpleInstrs body env mem with
      | none => none
      | some (env1, mem1) =>
          evalForBodyLoop fuel' iv limitReg step body
            (RegEnv.set env1 iv (env1 iv + step)) mem1
    else
      some (env, mem)

/-- Full execution of a structured `for`-loop: preheader, IV init, then body loop. -/
def evalForLoop (fuel : Nat) (lp : ForLoop) (env : RegEnv) (mem : Mem) :
    Option (RegEnv × Mem) :=
  match evalSimpleInstrs lp.preheader env mem with
  | none => none
  | some (env0, mem0) =>
      evalForBodyLoop fuel lp.iv lp.limitReg lp.step lp.body
        (RegEnv.set env0 lp.iv (env0 lp.startReg)) mem0

/-- Read-only body check: no `store` and no `callDirect` anywhere in `body`. -/
def isReadOnlyBody (body : List Instr) : Bool :=
  body.all isMemCleanInstr

/-- Register `r` is loop-invariant in `lp`: distinct from `iv` and never written by `body`. -/
def LoopInvariantReg (lp : ForLoop) (r : VReg) : Prop :=
  r ≠ lp.iv ∧ ∀ i ∈ lp.body, instrPreservesReg i r

/-- Replace occurrences of `Instr.load dst base off` in `body` with `Instr.nop`. -/
def hoistLoadInBody (dst base : VReg) (off : Nat) (body : List Instr) : List Instr :=
  body.map (fun i => if i == .load dst base off then .nop else i)

/-- Hoist a loop-invariant read-only load `(dst, base, off)` into the `for`-loop preheader. -/
def hoistForReadOnlyLoad (lp : ForLoop) (dst base : VReg) (off : Nat) : ForLoop :=
  { lp with
    preheader := lp.preheader ++ [.load dst base off],
    body := hoistLoadInBody dst base off lp.body }

/-- Theorem 43: Executing a read-only instruction sequence leaves memory identically unchanged. -/
theorem evalSimpleInstrs_readOnly_mem (instrs : List Instr) (env env' : RegEnv)
    (mem mem' : Mem) (hro : isReadOnlyBody instrs = true)
    (heval : evalSimpleInstrs instrs env mem = some (env', mem')) :
    mem' = mem := by
  induction instrs generalizing env mem with
  | nil =>
    simp [evalSimpleInstrs] at heval
    exact heval.2.symm
  | cons i rest ih =>
    simp only [isReadOnlyBody, List.all_cons, Bool.and_eq_true] at hro
    simp only [evalSimpleInstrs] at heval
    cases h1 : evalSimpleInstr i env mem with
    | none => simp [h1] at heval
    | some p =>
      simp [h1] at heval
      have hm1 : p.2 = mem := evalSimpleInstr_memClean i env p.1 mem p.2 hro.1 h1
      have hm2 : mem' = p.2 := ih p.1 p.2 hro.2 heval
      exact hm2.trans hm1

/-- Theorem 44: Executing a read-only `for`-loop preserves memory across all iterations. -/
theorem evalForBodyLoop_readOnly_mem (fuel : Nat) (iv limitReg : VReg) (step : Int)
    (body : List Instr) (env env' : RegEnv) (mem mem' : Mem)
    (hro : isReadOnlyBody body = true)
    (heval : evalForBodyLoop fuel iv limitReg step body env mem = some (env', mem')) :
    mem' = mem := by
  induction fuel generalizing env mem with
  | zero =>
    simp [evalForBodyLoop] at heval
    exact heval.2.symm
  | succ fuel' ih =>
    simp only [evalForBodyLoop] at heval
    by_cases hlt : env iv < env limitReg
    · simp only [hlt, ↓reduceIte] at heval
      cases hb : evalSimpleInstrs body env mem with
      | none => simp [hb] at heval
      | some p =>
        simp only [hb] at heval
        have hm1 : p.2 = mem := evalSimpleInstrs_readOnly_mem body env p.1 mem p.2 hro hb
        have hm2 : mem' = p.2 := ih (RegEnv.set p.1 iv (p.1 iv + step)) p.2 heval
        exact hm2.trans hm1
    · simp only [hlt, ↓reduceIte] at heval
      injection heval with hp
      exact (congrArg Prod.snd hp).symm

/-- Predicate: `dst` is only defined in `body` by `.load dst base off` (never overwritten
    by any other instruction in `body`). -/
def OnlyDefByHoistedLoad (dst base : VReg) (off : Nat) (body : List Instr) : Prop :=
  ∀ i ∈ body, i ≠ .load dst base off → instrPreservesReg i dst

/-- Theorem 45: Single-iteration body equivalence when `dst` already holds `v = memLoad mem (env base) off`. -/
theorem hoistLoadInBody_step_eq (dst base : VReg) (off : Nat) (body : List Instr)
    (env : RegEnv) (mem : Mem) (v : Int)
    (hro : isReadOnlyBody body = true)
    (hbasePres : ∀ i ∈ body, instrPreservesReg i base)
    (honlyDst : OnlyDefByHoistedLoad dst base off body)
    (hdstVal : env dst = v)
    (hmemVal : memLoad mem (env base) off = some v) :
    evalSimpleInstrs (hoistLoadInBody dst base off body) env mem =
      evalSimpleInstrs body env mem ∧
    ∀ env' mem', evalSimpleInstrs body env mem = some (env', mem') →
      env' dst = v ∧ env' base = env base ∧ mem' = mem := by
  induction body generalizing env with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro env' mem' hev
    simp [evalSimpleInstrs] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact ⟨hdstVal, rfl, rfl⟩
  | cons i rest ih =>
    simp only [isReadOnlyBody, List.all_cons, Bool.and_eq_true] at hro
    have hbaseI : instrPreservesReg i base := hbasePres i (List.mem_cons_self ..)
    have hbaseRest : ∀ j ∈ rest, instrPreservesReg j base :=
      fun j hj => hbasePres j (List.mem_cons_of_mem i hj)
    have honlyRest : OnlyDefByHoistedLoad dst base off rest :=
      fun j hj hne => honlyDst j (List.mem_cons_of_mem i hj) hne
    simp only [hoistLoadInBody, List.map_cons, evalSimpleInstrs]
    by_cases hi : i = .load dst base off
    · subst hi
      simp only [beq_self_eq_true, ↓reduceIte, evalSimpleInstr, hmemVal]
      have hset_eq : RegEnv.set env dst v = env := by
        funext x
        by_cases hx : x = dst
        · subst hx; simp [RegEnv.set, hdstVal]
        · simp [RegEnv.set, hx]
      rw [hset_eq]
      exact ih env hro.2 hbaseRest honlyRest hdstVal hmemVal
    · have hbeq : (i == .load dst base off) = false := by simp [hi]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases h1 : evalSimpleInstr i env mem with
      | none =>
        refine ⟨rfl, ?_⟩
        intro _ _ hc; simp at hc
      | some p =>
        rcases p with ⟨e1, m1⟩
        dsimp only
        have hm1 : m1 = mem := evalSimpleInstr_memClean i env e1 mem m1 hro.1 h1
        have hdst1 : e1 dst = v :=
          (evalSimpleInstr_preserves_reg i env e1 mem m1 dst
            (honlyDst i (List.mem_cons_self ..) hi) h1).trans hdstVal
        have hbase1 : e1 base = env base :=
          evalSimpleInstr_preserves_reg i env e1 mem m1 base hbaseI h1
        rw [hm1]
        have hmem1 : memLoad mem (e1 base) off = some v := by rw [hbase1]; exact hmemVal
        have hrec := ih e1 hro.2 hbaseRest honlyRest hdst1 hmem1
        refine ⟨hrec.1, ?_⟩
        intro env' mem' hev
        have hfin := hrec.2 env' mem' hev
        exact ⟨hfin.1, hfin.2.1.trans hbase1, hfin.2.2⟩

/-- Theorem 46: Multi-iteration `for`-loop body equivalence when `dst` is pre-loaded with `v`. -/
theorem evalForBodyLoop_hoist_eq (fuel : Nat) (iv limitReg dst base : VReg)
    (off : Nat) (step : Int) (body : List Instr) (env : RegEnv) (mem : Mem) (v : Int)
    (hro : isReadOnlyBody body = true)
    (hbaseNeIv : base ≠ iv)
    (hdstNeIv : dst ≠ iv)
    (hbasePres : ∀ i ∈ body, instrPreservesReg i base)
    (honlyDst : OnlyDefByHoistedLoad dst base off body)
    (hdstVal : env dst = v)
    (hmemVal : memLoad mem (env base) off = some v) :
    evalForBodyLoop fuel iv limitReg step (hoistLoadInBody dst base off body) env mem =
      evalForBodyLoop fuel iv limitReg step body env mem := by
  induction fuel generalizing env with
  | zero => rfl
  | succ fuel' ih =>
    simp only [evalForBodyLoop]
    by_cases hlt : env iv < env limitReg
    · simp only [hlt, ↓reduceIte]
      have hstep := hoistLoadInBody_step_eq dst base off body env mem v
        hro hbasePres honlyDst hdstVal hmemVal
      rw [hstep.1]
      cases hb : evalSimpleInstrs body env mem with
      | none => rfl
      | some p =>
        rcases p with ⟨e1, m1⟩
        dsimp only
        have hinv := hstep.2 e1 m1 hb
        rcases hinv with ⟨hdst1, hbase1, hmem1⟩
        rw [hmem1]
        have hdst2 : RegEnv.set e1 iv (e1 iv + step) dst = v := by
          rw [regEnv_set_other e1 iv dst _ hdstNeIv]; exact hdst1
        have hbase2 : memLoad mem (RegEnv.set e1 iv (e1 iv + step) base) off = some v := by
          rw [regEnv_set_other e1 iv base _ hbaseNeIv, hbase1]; exact hmemVal
        exact ih (RegEnv.set e1 iv (e1 iv + step)) hdst2 hbase2
    · simp [hlt]

/-- Theorem 47 (Main `for`-Loop Invariant Read-Only Memory Hoisting Soundness —
    Safe-to-Speculate Guard):
    When `load dst base off` is safe to speculate at preheader exit (`memLoad mem0 (env0 base) off = some v`)
    and `dst` is fresh with respect to `startReg`, `iv`, `base` (and only defined in `body`
    by `load dst base off`), hoisting `load dst base off` into `lp.preheader` reduces the hoisted loop
    to the original body loop with `dst` pre-populated to `v` for ALL trip counts (including 0-trip!). -/
theorem for_licm_hoist_sound_safe_addr (fuel : Nat) (lp : ForLoop)
    (dst base : VReg) (off : Nat) (env : RegEnv) (mem : Mem)
    (hro : isReadOnlyBody lp.body = true)
    (hbaseInv : LoopInvariantReg lp base)
    (hdstNeIv : dst ≠ lp.iv)
    (hdstNeBase : dst ≠ base)
    (hdstNeStart : dst ≠ lp.startReg)
    (honlyDst : OnlyDefByHoistedLoad dst base off lp.body)
    (hsafe : ∀ env0 mem0,
      evalSimpleInstrs lp.preheader env mem = some (env0, mem0) →
      ∃ v, memLoad mem0 (env0 base) off = some v) :
    match evalSimpleInstrs lp.preheader env mem with
    | none =>
        evalForLoop fuel (hoistForReadOnlyLoad lp dst base off) env mem = none ∧
        evalForLoop fuel lp env mem = none
    | some (env0, mem0) =>
        ∃ v, memLoad mem0 (env0 base) off = some v ∧
          evalForLoop fuel (hoistForReadOnlyLoad lp dst base off) env mem =
            evalForBodyLoop fuel lp.iv lp.limitReg lp.step lp.body
              (RegEnv.set (RegEnv.set env0 dst v) lp.iv (env0 lp.startReg)) mem0 := by
  cases hpre : evalSimpleInstrs lp.preheader env mem with
  | none =>
    simp [evalForLoop, hoistForReadOnlyLoad, evalSimpleInstrs_append, hpre]
  | some p0 =>
    rcases p0 with ⟨env0, mem0⟩
    rcases hsafe env0 mem0 hpre with ⟨v, hv⟩
    refine ⟨v, hv, ?_⟩
    unfold evalForLoop hoistForReadOnlyLoad
    simp only [evalSimpleInstrs_append, hpre, evalSimpleInstrs, evalSimpleInstr, hv]
    rw [regEnv_set_other env0 dst lp.startReg v hdstNeStart.symm]
    have hdstVal : RegEnv.set (RegEnv.set env0 dst v) lp.iv (env0 lp.startReg) dst = v := by
      rw [regEnv_set_other _ lp.iv dst _ hdstNeIv, regEnv_set_same]
    have hmemVal : memLoad mem0
        (RegEnv.set (RegEnv.set env0 dst v) lp.iv (env0 lp.startReg) base) off = some v := by
      rw [regEnv_set_other _ lp.iv base _ hbaseInv.1,
          regEnv_set_other env0 dst base v hdstNeBase.symm]
      exact hv
    exact evalForBodyLoop_hoist_eq fuel lp.iv lp.limitReg dst base off lp.step lp.body
      (RegEnv.set (RegEnv.set env0 dst v) lp.iv (env0 lp.startReg)) mem0 v
      hro hbaseInv.1 hdstNeIv hbaseInv.2 honlyDst hdstVal hmemVal

/-- Theorem 48 (Main `for`-Loop Invariant Read-Only Memory Hoisting — Non-Empty Trip Exact Parity):
    When a `for`-loop is guaranteed to execute at least once (`fuel ≥ 1` and `env0 startReg < env0 limitReg`)
    and `lp.body` begins with `.load dst base off`, hoisting `.load dst base off` into `lp.preheader`
    preserves EXACT `(env', mem')` AND exact `none` (fault) parity! -/
theorem for_licm_hoist_sound_nonempty_head (fuel : Nat) (lp : ForLoop)
    (dst base : VReg) (off : Nat) (restBody : List Instr) (env : RegEnv) (mem : Mem)
    (hbody : lp.body = .load dst base off :: restBody)
    (hro : isReadOnlyBody lp.body = true)
    (hbaseInv : LoopInvariantReg lp base)
    (hdstNeIv : dst ≠ lp.iv)
    (hdstNeBase : dst ≠ base)
    (hdstNeStart : dst ≠ lp.startReg)
    (hdstNeLimit : dst ≠ lp.limitReg)
    (hlimNeIv : lp.limitReg ≠ lp.iv)
    (honlyDst : OnlyDefByHoistedLoad dst base off lp.body)
    (hnonEmpty : ∀ env0 mem0,
      evalSimpleInstrs lp.preheader env mem = some (env0, mem0) →
      env0 lp.startReg < env0 lp.limitReg) :
    evalForLoop (fuel + 1) (hoistForReadOnlyLoad lp dst base off) env mem =
      evalForLoop (fuel + 1) lp env mem := by
  unfold evalForLoop hoistForReadOnlyLoad
  simp only [evalSimpleInstrs_append]
  cases hpre : evalSimpleInstrs lp.preheader env mem with
  | none => rfl
  | some p0 =>
    rcases p0 with ⟨env0, mem0⟩
    have hlt0 : env0 lp.startReg < env0 lp.limitReg := hnonEmpty env0 mem0 hpre
    simp only [evalSimpleInstrs, evalSimpleInstr]
    cases hl : memLoad mem0 (env0 base) off with
    | none =>
      simp only [evalForBodyLoop]
      have hiv : RegEnv.set env0 lp.iv (env0 lp.startReg) lp.iv = env0 lp.startReg :=
        regEnv_set_same env0 lp.iv (env0 lp.startReg)
      rw [hiv, regEnv_set_other env0 lp.iv lp.limitReg _ hlimNeIv]
      simp only [hlt0, ↓reduceIte, hbody, evalSimpleInstrs, evalSimpleInstr]
      rw [regEnv_set_other env0 lp.iv base _ hbaseInv.1, hl]
    | some v =>
      dsimp only
      rw [regEnv_set_other env0 dst lp.startReg v hdstNeStart.symm]
      have hdstVal : RegEnv.set (RegEnv.set env0 dst v) lp.iv (env0 lp.startReg) dst = v := by
        rw [regEnv_set_other _ lp.iv dst _ hdstNeIv, regEnv_set_same]
      have hmemVal : memLoad mem0
          (RegEnv.set (RegEnv.set env0 dst v) lp.iv (env0 lp.startReg) base) off = some v := by
        rw [regEnv_set_other _ lp.iv base _ hbaseInv.1,
            regEnv_set_other env0 dst base v hdstNeBase.symm]
        exact hl
      rw [evalForBodyLoop_hoist_eq (fuel + 1) lp.iv lp.limitReg dst base off lp.step lp.body
            (RegEnv.set (RegEnv.set env0 dst v) lp.iv (env0 lp.startReg)) mem0 v
            hro hbaseInv.1 hdstNeIv hbaseInv.2 honlyDst hdstVal hmemVal]
      simp only [evalForBodyLoop]
      have hcomm : RegEnv.set (RegEnv.set env0 dst v) lp.iv (env0 lp.startReg) =
                   RegEnv.set (RegEnv.set env0 lp.iv (env0 lp.startReg)) dst v :=
        regEnv_set_comm env0 dst lp.iv v (env0 lp.startReg) hdstNeIv
      rw [hcomm]
      have hiv1 : RegEnv.set (RegEnv.set env0 lp.iv (env0 lp.startReg)) dst v lp.iv = env0 lp.startReg := by
        rw [regEnv_set_other _ dst lp.iv v hdstNeIv.symm, regEnv_set_same]
      have hlim1 : RegEnv.set (RegEnv.set env0 lp.iv (env0 lp.startReg)) dst v lp.limitReg = env0 lp.limitReg := by
        rw [regEnv_set_other _ dst lp.limitReg v hdstNeLimit.symm,
            regEnv_set_other env0 lp.iv lp.limitReg _ hlimNeIv]
      have hiv2 : RegEnv.set env0 lp.iv (env0 lp.startReg) lp.iv = env0 lp.startReg :=
        regEnv_set_same env0 lp.iv (env0 lp.startReg)
      have hlim2 : RegEnv.set env0 lp.iv (env0 lp.startReg) lp.limitReg = env0 lp.limitReg :=
        regEnv_set_other env0 lp.iv lp.limitReg _ hlimNeIv
      rw [hiv1, hlim1, hiv2, hlim2]
      simp only [hlt0, ↓reduceIte, hbody, evalSimpleInstrs, evalSimpleInstr]
      rw [regEnv_set_other _ dst base v hdstNeBase.symm,
          regEnv_set_other env0 lp.iv base _ hbaseInv.1, hl]
      dsimp only
      rw [regEnv_set_shadow]

/-! ### Flat-Array Header LICM Guard Verification (`ssa_flat_licm.zed`) -/

/-- Guard modes for hoisted flat-array loads (`FlatLicmLoadGuard` in `ssa_flat_licm.zed`). -/
inductive FlatLicmLoadGuard where
  | directUnchecked
  | guardEffLenNonZero
  | guardIdxLtEffLen
  deriving DecidableEq, Repr

/-- Computes effective flat-array length (`flat_licm_eff_len_of` in `ssa_flat_licm.zed`):
    returns `rawLen` only if `isHeap` and `actualTag == wantTag`, else `0`. -/
def flatLicmEffLen (isHeap : Bool) (actualTag wantTag rawLen : Int) : Int :=
  if isHeap && actualTag == wantTag then rawLen else 0

/-- Selects the mandatory guard mode (`flat_licm_load_guard_mode` in `ssa_flat_licm.zed`):
    `elideBounds` alone NEVER bypasses tag verification when `provenFlatTag = false`! -/
def flatLicmGuardMode (elideBounds provenFlatTag : Bool) : FlatLicmLoadGuard :=
  if elideBounds && provenFlatTag then .directUnchecked
  else if elideBounds then .guardEffLenNonZero
  else .guardIdxLtEffLen

/-- Evaluates whether the selected guard allows a fast-path load at `idx` given `effLen`. -/
def flatLicmGuardPasses (effLen idx : Int) (elideBounds provenFlatTag : Bool) : Bool :=
  match flatLicmGuardMode elideBounds provenFlatTag with
  | .directUnchecked => true
  | .guardEffLenNonZero => effLen > 0
  | .guardIdxLtEffLen => decide (0 ≤ idx) && decide (idx < effLen)

/-- Theorem 49: `elideBounds = true` alone NEVER yields `directUnchecked` when `provenFlatTag = false`. -/
theorem flat_licm_elide_bounds_never_bypasses_tag :
    flatLicmGuardMode true false = .guardEffLenNonZero := rfl

/-- Theorem 50: A mismatched heap tag forces `flatLicmEffLen = 0`. -/
theorem flat_licm_wrong_tag_eff_len_zero (isHeap : Bool) (actualTag wantTag rawLen : Int)
    (hne : actualTag ≠ wantTag) :
    flatLicmEffLen isHeap actualTag wantTag rawLen = 0 := by
  unfold flatLicmEffLen
  have hb : (actualTag == wantTag) = false := by simp [hne]
  simp [hb]

/-- Theorem 51: When `actualTag ≠ wantTag` and `provenFlatTag = false`, the fast-path
    guard ALWAYS rejects (regardless of `elideBounds` or `idx`). -/
theorem flat_licm_wrong_tag_rejects_fast_path (isHeap elideBounds : Bool)
    (actualTag wantTag rawLen idx : Int) (hne : actualTag ≠ wantTag) :
    flatLicmGuardPasses (flatLicmEffLen isHeap actualTag wantTag rawLen) idx elideBounds false = false := by
  rw [flat_licm_wrong_tag_eff_len_zero isHeap actualTag wantTag rawLen hne]
  cases elideBounds
  · simp only [flatLicmGuardPasses, flatLicmGuardMode, Bool.false_and]
    by_cases h0 : 0 ≤ idx
    · have hnot : ¬ (idx < 0) := by omega
      simp [h0, hnot]
    · simp [h0]
  · simp [flatLicmGuardPasses, flatLicmGuardMode]

/-- Theorem 52: When `isHeap = false` and `provenFlatTag = false`, the fast-path
    guard ALWAYS rejects (protecting tagged integers / non-heap values from dereference). -/
theorem flat_licm_non_heap_rejects_fast_path (elideBounds : Bool)
    (actualTag wantTag rawLen idx : Int) :
    flatLicmGuardPasses (flatLicmEffLen false actualTag wantTag rawLen) idx elideBounds false = false := by
  simp only [flatLicmEffLen, Bool.false_and]
  cases elideBounds
  · simp only [flatLicmGuardPasses, flatLicmGuardMode, Bool.false_and]
    by_cases h0 : 0 ≤ idx
    · have hnot : ¬ (idx < 0) := by omega
      simp [h0, hnot]
    · simp [h0]
  · simp [flatLicmGuardPasses, flatLicmGuardMode]


/-! ============================================================================
    Part 5: `@cryptosafe` Constant-Time Non-Interference & End-to-End
            Composed Pipeline Soundness
    ============================================================================ -/

/-- Public-equivalence of two register environments modulo `secretRegs`. -/
def PubEq (secretRegs : List VReg) (e₁ e₂ : RegEnv) : Prop :=
  ∀ r, r ∉ secretRegs → e₁ r = e₂ r

/-- Constant-time non-interference predicate for a function `f` in `prog`:
    any two `PubEq` inputs produce identical observable side-channel traces. -/
def IsConstantTime (prog : Program) (fuel : Nat) (f : IrFunc) (mem : Mem) : Prop :=
  ∀ e₁ e₂, PubEq f.secretRegs e₁ e₂ →
    (evalProgramTrace prog fuel f f.entry none e₁ mem).trace =
    (evalProgramTrace prog fuel f f.entry none e₂ mem).trace

/-- Theorem 53: `PubEq` is reflexive. -/
theorem pubEq_refl (sec : List VReg) (e : RegEnv) : PubEq sec e e :=
  fun _ _ => rfl

/-- Theorem 54: `PubEq` is symmetric. -/
theorem pubEq_symm (sec : List VReg) (e₁ e₂ : RegEnv) (h : PubEq sec e₁ e₂) :
    PubEq sec e₂ e₁ :=
  fun r hr => (h r hr).symm

/-- Theorem 55: `PubEq` is transitive. -/
theorem pubEq_trans (sec : List VReg) (e₁ e₂ e₃ : RegEnv)
    (h12 : PubEq sec e₁ e₂) (h23 : PubEq sec e₂ e₃) : PubEq sec e₁ e₃ :=
  fun r hr => (h12 r hr).trans (h23 r hr)

/-- Theorem 56: `gvnFunc` preserves exact `evalProgramTrace` (both outcome and
    observable trace) on every `@cryptosafe` function. -/
theorem gvnFunc_cryptosafe_trace_eq (prog : Program) (fuel : Nat) (f : IrFunc)
    (curBlk : BlockId) (predBlk : Option BlockId) (env : RegEnv) (mem : Mem)
    (hcs : f.cryptoSafe = true) :
    evalProgramTrace prog fuel (gvnFunc f) curBlk predBlk env mem =
      evalProgramTrace prog fuel f curBlk predBlk env mem := by
  rw [gvnFunc_cryptosafe_identity f hcs]

/-- Theorem 57: `gvnFunc` preserves `IsConstantTime` on every `@cryptosafe` function. -/
theorem gvnFunc_preserves_ct (prog : Program) (fuel : Nat) (f : IrFunc) (mem : Mem)
    (hcs : f.cryptoSafe = true) (hct : IsConstantTime prog fuel f mem) :
    IsConstantTime prog fuel (gvnFunc f) mem := by
  intro e₁ e₂ hpub
  rw [gvnFunc_cryptosafe_identity f hcs] at hpub ⊢
  exact hct e₁ e₂ hpub

/-- Theorem 58: `inlineEligible` rejects `@cryptosafe` callers verbatim. -/
theorem inlineEligible_rejects_cryptosafe (caller callee : IrFunc) (args : List VReg)
    (hcs : caller.cryptoSafe = true) :
    inlineEligible caller callee args = false := by
  simp [inlineEligible, hcs]

/-- Theorem 59: `inlineEligible` rejects direct self-recursion (`caller.fid = callee.fid`). -/
theorem inlineEligible_rejects_self_rec (caller callee : IrFunc) (args : List VReg)
    (hrec : caller.fid = callee.fid) :
    inlineEligible caller callee args = false := by
  simp [inlineEligible, hrec]

/-- Theorem 60: `inlineEligible` rejects argument-arity mismatches. -/
theorem inlineEligible_rejects_arity_mismatch (caller callee : IrFunc) (args : List VReg)
    (hne : args.length ≠ callee.arity) :
    inlineEligible caller callee args = false := by
  have hb : (args.length == callee.arity) = false := by simp [hne]
  simp [inlineEligible, hb]

/-- Theorem 61: `inlineEligible` rejects callees with jumps/branches targeting entry block. -/
theorem inlineEligible_rejects_entry_target (caller callee : IrFunc) (args : List VReg)
    (htgt : calleeTargetsEntry callee = true) :
    inlineEligible caller callee args = false := by
  simp [inlineEligible, htgt]

/-- Composed loop optimization: run GVN/CSE on a `for`-loop's preheader and body,
    then hoist a loop-invariant read-only load into the preheader. -/
def gvnThenHoistForLoop (secretRegs : List VReg) (lp : ForLoop)
    (dst base : VReg) (off : Nat) : ForLoop :=
  let lpGvn : ForLoop :=
    { lp with
      preheader := (gvnBlockInstrs secretRegs [] lp.preheader).1,
      body := (gvnBlockInstrs secretRegs [] lp.body).1 }
  hoistForReadOnlyLoad lpGvn dst base off

/-- Helper: GVN on a `for`-loop's preheader and body preserves exact `evalForLoop` semantics. -/
theorem evalForLoop_gvn_sound (secretRegs : List VReg) (fuel : Nat) (lp : ForLoop)
    (env : RegEnv) (mem : Mem) :
    evalForLoop fuel
      { lp with
        preheader := (gvnBlockInstrs secretRegs [] lp.preheader).1,
        body := (gvnBlockInstrs secretRegs [] lp.body).1 } env mem =
      evalForLoop fuel lp env mem := by
  unfold evalForLoop
  have hpre := (gvnBlockInstrs_sound secretRegs [] lp.preheader env mem (fun _ _ h => by cases h)).1
  rw [hpre]
  cases h0 : evalSimpleInstrs lp.preheader env mem with
  | none => rfl
  | some p0 =>
    rcases p0 with ⟨env0, mem0⟩
    dsimp only
    suffices ∀ (k : Nat) (e : RegEnv) (m : Mem),
        evalForBodyLoop k lp.iv lp.limitReg lp.step (gvnBlockInstrs secretRegs [] lp.body).1 e m =
          evalForBodyLoop k lp.iv lp.limitReg lp.step lp.body e m by
      exact this fuel (RegEnv.set env0 lp.iv (env0 lp.startReg)) mem0
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k' ih =>
      intro e m
      simp only [evalForBodyLoop]
      by_cases hlt : e lp.iv < e lp.limitReg
      · simp only [hlt, ↓reduceIte]
        have hb := (gvnBlockInstrs_sound secretRegs [] lp.body e m (fun _ _ h => by cases h)).1
        rw [hb]
        cases evalSimpleInstrs lp.body e m with
        | none => rfl
        | some p1 => exact ih (RegEnv.set p1.1 lp.iv (p1.1 lp.iv + lp.step)) p1.2
      · simp [hlt]

/-- Theorem 62 (Composed GVN/CSE + `for`-Loop Read-Only Memory Hoisting Soundness):
    Running GVN/CSE on a `for`-loop followed by non-empty read-only load hoisting
    preserves exact `evalForLoop` semantics end-to-end! -/
theorem composed_gvn_forlicm_sound (secretRegs : List VReg) (fuel : Nat) (lp : ForLoop)
    (dst base : VReg) (off : Nat) (restBody : List Instr) (env : RegEnv) (mem : Mem)
    (hbodyGvn : (gvnBlockInstrs secretRegs [] lp.body).1 = .load dst base off :: restBody)
    (hroGvn : isReadOnlyBody (gvnBlockInstrs secretRegs [] lp.body).1 = true)
    (hbaseInvGvn : LoopInvariantReg
      { lp with preheader := (gvnBlockInstrs secretRegs [] lp.preheader).1,
                body := (gvnBlockInstrs secretRegs [] lp.body).1 } base)
    (hdstNeIv : dst ≠ lp.iv)
    (hdstNeBase : dst ≠ base)
    (hdstNeStart : dst ≠ lp.startReg)
    (hdstNeLimit : dst ≠ lp.limitReg)
    (hlimNeIv : lp.limitReg ≠ lp.iv)
    (honlyDst : OnlyDefByHoistedLoad dst base off (gvnBlockInstrs secretRegs [] lp.body).1)
    (hnonEmpty : ∀ env0 mem0,
      evalSimpleInstrs lp.preheader env mem = some (env0, mem0) →
      env0 lp.startReg < env0 lp.limitReg) :
    evalForLoop (fuel + 1) (gvnThenHoistForLoop secretRegs lp dst base off) env mem =
      evalForLoop (fuel + 1) lp env mem := by
  let lpGvn : ForLoop :=
    { lp with
      preheader := (gvnBlockInstrs secretRegs [] lp.preheader).1,
      body := (gvnBlockInstrs secretRegs [] lp.body).1 }
  have hneGvn : ∀ env0 mem0,
      evalSimpleInstrs lpGvn.preheader env mem = some (env0, mem0) →
      env0 lpGvn.startReg < env0 lpGvn.limitReg := by
    intro env0 mem0 hpreGvn
    have heq := (gvnBlockInstrs_sound secretRegs [] lp.preheader env mem (fun _ _ h => by cases h)).1
    rw [heq] at hpreGvn
    exact hnonEmpty env0 mem0 hpreGvn
  have hhoist := for_licm_hoist_sound_nonempty_head fuel lpGvn dst base off restBody env mem
    hbodyGvn hroGvn hbaseInvGvn hdstNeIv hdstNeBase hdstNeStart hdstNeLimit hlimNeIv honlyDst hneGvn
  have hgvn := evalForLoop_gvn_sound secretRegs (fuel + 1) lp env mem
  exact hhoist.trans hgvn

/-! ============================================================================
    Part 6: 10 Constructive Negative Counterexample Witnesses
            (Proving Why Every Guard Is Strictly Mandatory for Soundness!)
    ============================================================================ -/

/-- Helper concrete memory initialized with `a ↦ v` on a single address. -/
def memSingle (a : Addr) (v : Int) : Mem :=
  fun x => if x = a then some v else none

/-- Helper concrete memory with two mapped addresses. -/
def memPair (a₁ : Addr) (v₁ : Int) (a₂ : Addr) (v₂ : Int) : Mem :=
  fun x => if x = a₁ then some v₁ else if x = a₂ then some v₂ else none

/-- Theorem 63 (CE1 — GVN across non-dominating sibling blocks is UNSOUND):
    Reusing `vreg 2` (defined only in `then`-branch) inside the `else`-branch
    reads `0` instead of `42`, violating semantic equivalence. -/
theorem ce1_gvn_nondom_sibling_unsound :
    let origElse : List Instr := [.constVal 3 42]
    let bogusGvnElse : List Instr := [.unOp 3 .idCopy 2]
    let envElse : RegEnv := RegEnv.empty
    let mem0 : Mem := fun _ => none
    (evalSimpleInstrs origElse envElse mem0).map (fun p => p.1 3) ≠
    (evalSimpleInstrs bogusGvnElse envElse mem0).map (fun p => p.1 3) := by
  decide

/-- Theorem 64 (CE2 — GVN RLE across an intervening aliasing store is UNSOUND):
    Eliminating a second `load 3 0 0` after `store 0 0 1` (writing `99`)
    returns stale `10` instead of `99`. -/
theorem ce2_gvn_rle_across_store_unsound :
    let orig : List Instr := [.load 2 0 0, .store 0 0 1, .load 3 0 0]
    let bogusRle : List Instr := [.load 2 0 0, .store 0 0 1, .unOp 3 .idCopy 2]
    let env0 : RegEnv := RegEnv.set (RegEnv.set RegEnv.empty 0 100) 1 99
    let mem0 : Mem := memSingle 100 10
    (evalSimpleInstrs orig env0 mem0).map (fun p => p.1 3) ≠
    (evalSimpleInstrs bogusRle env0 mem0).map (fun p => p.1 3) := by
  decide

/-- Theorem 65 (CE3 — GVN commutative swap on non-commutative `sub` is UNSOUND):
    Swapping operands of `sub` changes `10 - 3 = 7` to `3 - 10 = -7`. -/
theorem ce3_gvn_noncomm_sub_swap_unsound :
    evalBinOp .sub 10 3 ≠ evalBinOp .sub 3 10 := by
  decide

/-- Theorem 66 (CE4 — Inlining without fresh vreg offset clobbers caller's live vreg):
    Splicing a callee that writes `vreg 1 := 999` without remapping overwrites
    caller's live `vreg 1 = 42`. -/
theorem ce4_inline_no_vreg_remap_clobbers_caller :
    let callerEnv : RegEnv := RegEnv.set RegEnv.empty 1 42
    let mem0 : Mem := fun _ => none
    let unremappedCallee : List Instr := [.constVal 1 999]
    let remappedCallee : List Instr := [.constVal 11 999]
    (evalSimpleInstrs unremappedCallee callerEnv mem0).map (fun p => p.1 1) ≠
    (evalSimpleInstrs remappedCallee callerEnv mem0).map (fun p => p.1 1) := by
  decide

/-- Theorem 67 (CE5 — Inlining without fresh block offset causes block ID collision):
    Without `bOff > maxCallerBlk`, caller block `1` and callee block `1` collide (`1 = 1`),
    whereas with `bOff = 10` they remain strictly disjoint (`1 ≠ 11`). -/
theorem ce5_inline_no_blk_remap_collides :
    remapCalleeBlk 0 1 = 1 ∧ remapCalleeBlk 10 1 ≠ 1 := by
  decide

/-- Theorem 68 (CE6 — Callee with backedge to entry block 0 must be rejected):
    A callee whose block 1 jumps back to entry block 0 has `calleeTargetsEntry = true`,
    so `inlineEligible` returns `false` (preventing re-execution of caller pre-call code). -/
theorem ce6_inline_entry_backedge_rejected :
    let caller : IrFunc :=
      { fid := 0, arity := 1, entry := 0, blocks := [], cryptoSafe := false, secretRegs := [] }
    let badCallee : IrFunc :=
      { fid := 1, arity := 1, entry := 0,
        blocks := [
          { id := 0, phis := [], instrs := [], term := .jmp 1 },
          { id := 1, phis := [], instrs := [], term := .jmp 0 }
        ],
        cryptoSafe := false, secretRegs := [] }
    calleeTargetsEntry badCallee = true ∧ inlineEligible caller badCallee [0] = false := by
  decide

/-- Theorem 69 (CE7 — `for`-loop LICM with an aliasing store in the body is UNSOUND):
    Hoisting `load 4 2 0` out of a 2-iteration loop that stores `99` to `(2, 0)`
    makes iteration 2 read stale `10` (`sum = 20`) instead of `99` (`sum = 109`)! -/
theorem ce7_for_licm_aliasing_store_unsound :
    let lp : ForLoop := {
      iv := 0, startReg := 1, limitReg := 5, step := 1,
      preheader := [.constVal 1 0, .constVal 5 2, .constVal 2 100, .constVal 3 0, .constVal 6 99],
      body := [.load 4 2 0, .binOp 3 .add 3 4, .store 2 0 6]
    }
    let mem0 : Mem := memSingle 100 10
    isReadOnlyBody lp.body = false ∧
    (evalForLoop 5 lp RegEnv.empty mem0).map (fun p => p.1 3) ≠
    (evalForLoop 5 (hoistForReadOnlyLoad lp 4 2 0) RegEnv.empty mem0).map (fun p => p.1 3) := by
  decide

/-- Theorem 70 (CE8 — `for`-loop LICM on a 0-trip loop with faulting address is UNSOUND):
    When `start = 5, limit = 5` (0 trips) and `mem[100] = none`, the original loop
    succeeds (`some 0`), while speculative hoisting faults (`none`)! -/
theorem ce8_for_licm_zero_trip_fault_unsound :
    let lp : ForLoop := {
      iv := 0, startReg := 1, limitReg := 5, step := 1,
      preheader := [.constVal 1 5, .constVal 5 5, .constVal 2 100, .constVal 3 0],
      body := [.load 4 2 0, .binOp 3 .add 3 4]
    }
    let memEmpty : Mem := fun _ => none
    (evalForLoop 5 lp RegEnv.empty memEmpty).isSome = true ∧
    (evalForLoop 5 (hoistForReadOnlyLoad lp 4 2 0) RegEnv.empty memEmpty).isNone = true := by
  decide

/-- Theorem 71 (CE9 — `for`-loop LICM on a loop-variant base pointer is UNSOUND):
    When `base` (vreg 2) increments by 1 each iteration, original sums `mem[100] + mem[101] = 30`,
    while hoisted sums `mem[100] + mem[100] = 20`! -/
theorem ce9_for_licm_loop_variant_base_unsound :
    let lp : ForLoop := {
      iv := 0, startReg := 1, limitReg := 5, step := 1,
      preheader := [.constVal 1 0, .constVal 5 2, .constVal 2 100, .constVal 3 0, .constVal 6 1],
      body := [.load 4 2 0, .binOp 3 .add 3 4, .binOp 2 .add 2 6]
    }
    let mem0 : Mem := memPair 100 10 101 20
    (evalForLoop 5 lp RegEnv.empty mem0).map (fun p => p.1 3) ≠
    (evalForLoop 5 (hoistForReadOnlyLoad lp 4 2 0) RegEnv.empty mem0).map (fun p => p.1 3) := by
  decide

/-- Theorem 72 (CE10 — `@cryptosafe` secret-dependent load leaks secret via address trace):
    Two `PubEq [1]` environments differing only on secret vreg `1` (`100` vs `101`)
    emit distinct `.trLoad` trace events, proving why `@cryptosafe` prohibits secret-dependent
    speculative load hoisting. -/
theorem ce10_cryptosafe_secret_load_trace_leak :
    let e₁ : RegEnv := RegEnv.set RegEnv.empty 1 100
    let e₂ : RegEnv := RegEnv.set RegEnv.empty 1 101
    PubEq [1] e₁ e₂ ∧
    simpleInstrTrace (.load 2 1 0) e₁ ≠ simpleInstrTrace (.load 2 1 0) e₂ := by
  constructor
  · intro r hr
    have hne : r ≠ 1 := by intro h; exact hr (by simp [h])
    simp [RegEnv.set, hne]
  · decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive & Negative Witnesses
            (Verified Directly by Lean 4.36.0 Kernel via `rfl` / `decide`)
    ============================================================================ -/

/-- Witness 1 (Theorem 73): Dominator-tree GVN/CSE canonicalizes commutative `add r1 r0`
    to hit `add r0 r1` (`idCopy`), eliminates redundant `load` before `store`, and
    preserves exact `load` after `store` (invalidated by `vnKillMem`). -/
theorem witness_gvn_cse_and_store_invalidation :
    let blk : List Instr := [
      .binOp 2 .add 0 1,
      .binOp 3 .add 1 0,
      .load 4 5 0,
      .load 6 5 0,
      .store 5 0 2,
      .load 7 5 0
    ]
    let opt := (gvnBlockInstrs [] [] blk).1
    opt = [
      .binOp 2 .add 0 1,
      .unOp 3 .idCopy 2,
      .load 4 5 0,
      .unOp 6 .idCopy 4,
      .store 5 0 2,
      .load 7 5 0
    ] := by
  rfl

/-- Witness 2 (Theorem 74): GVN/CSE skips `#secret`-tainted instructions verbatim. -/
theorem witness_gvn_skips_secret_tainted :
    let blk : List Instr := [.binOp 2 .add 0 1, .binOp 3 .add 1 0]
    (gvnBlockInstrs [1] [] blk).1 = [.binOp 2 .add 0 1, .binOp 3 .add 1 0] := by
  rfl

/-- Concrete 3-block callee (`abs`-like branch): if `p0 != 0` returns `p0 + 10`, else `p0 + 99`. -/
def sampleCallee : IrFunc :=
  { fid := 1, arity := 1, entry := 0,
    blocks := [
      { id := 0, phis := [], instrs := [], term := .brIf 0 1 2 },
      { id := 1, phis := [], instrs := [.constVal 2 10, .binOp 3 .add 0 2], term := .ret 3 },
      { id := 2, phis := [], instrs := [.constVal 4 99, .binOp 5 .add 0 4], term := .ret 5 }
    ],
    cryptoSafe := false, secretRegs := [] }

/-- Concrete caller calling `sampleCallee` with argument `vreg 0`, then adding `1`. -/
def sampleCallerOrig : IrFunc :=
  { fid := 0, arity := 1, entry := 0,
    blocks := [
      { id := 0, phis := [],
        instrs := [.callDirect 1 1 [0], .constVal 2 1, .binOp 3 .add 1 2],
        term := .ret 3 }
    ],
    cryptoSafe := false, secretRegs := [] }

/-- Multi-block inlined caller: block 0 splits into pre-call (`jmp 10`) + spliced callee
    at `(vOff = 10, bOff = 10)` + continuation block `5`. -/
def sampleCallerInlined : IrFunc :=
  { fid := 0, arity := 1, entry := 0,
    blocks := [
      { id := 0, phis := [], instrs := [], term := .jmp (remapCalleeBlk 10 sampleCallee.entry) },
      { id := 5, phis := [], instrs := [.constVal 2 1, .binOp 3 .add 1 2], term := .ret 3 }
    ] ++ sampleCallee.blocks.map (remapBlock (remapCalleeVReg [0] 10) (remapCalleeBlk 10) 5 1),
    cryptoSafe := false, secretRegs := [] }

/-- Extract return value from `ExecOutcome` for decidable kernel witness checks. -/
def outcomeRetVal : ExecOutcome → Option Int
  | .ok rv _ => some rv
  | _ => none

/-- Witness 3 (Theorem 75): Multi-block inlining on `sampleCallee` matches original
    `callDirect` on the `then` branch (`arg = 5 → 5 + 10 + 1 = 16`). -/
theorem witness_multiblock_inline_then_branch :
    let progOrig : Program := [sampleCallerOrig, sampleCallee]
    let progInl : Program := [sampleCallerInlined]
    let mem0 : Mem := fun _ => none
    outcomeRetVal (evalFuncEntry progOrig 10 sampleCallerOrig [5] mem0) = some 16 ∧
    outcomeRetVal (evalFuncEntry progInl 10 sampleCallerInlined [5] mem0) = some 16 := by
  constructor <;>
    simp [evalFuncEntry, evalProgram, evalProgram.evalInstrsAndTerm, lookupBlock, lookupFunc,
          sampleCallerOrig, sampleCallerInlined, sampleCallee, remapBlock, remapTerm, remapInstr,
          remapCalleeVReg, remapCalleeBlk, bindArgs, bindArgs.go, evalSimpleInstr, evalUnOp,
          evalBinOp, RegEnv.set, evalPhis, outcomeRetVal]

/-- Witness 4 (Theorem 76): Multi-block inlining on `sampleCallee` matches original
    `callDirect` on the `else` branch (`arg = 0 → 0 + 99 + 1 = 100`). -/
theorem witness_multiblock_inline_else_branch :
    let progOrig : Program := [sampleCallerOrig, sampleCallee]
    let progInl : Program := [sampleCallerInlined]
    let mem0 : Mem := fun _ => none
    outcomeRetVal (evalFuncEntry progOrig 10 sampleCallerOrig [0] mem0) = some 100 ∧
    outcomeRetVal (evalFuncEntry progInl 10 sampleCallerInlined [0] mem0) = some 100 := by
  constructor <;>
    simp [evalFuncEntry, evalProgram, evalProgram.evalInstrsAndTerm, lookupBlock, lookupFunc,
          sampleCallerOrig, sampleCallerInlined, sampleCallee, remapBlock, remapTerm, remapInstr,
          remapCalleeVReg, remapCalleeBlk, bindArgs, bindArgs.go, evalSimpleInstr, evalUnOp,
          evalBinOp, RegEnv.set, evalPhis, outcomeRetVal]

/-- Witness 5 (Theorem 77): `sampleCallee` passes `inlineEligible` for non-cryptosafe caller. -/
theorem witness_inline_eligible_positive :
    inlineEligible sampleCallerOrig sampleCallee [0] = true := by
  decide

/-- Witness 6 (Theorem 78): `for`-loop invariant read-only memory hoisting over 4 iterations
    (`sum = ∑_{i=0}^{3} (mem[100] + i) = 4*7 + 6 = 34`) is bit-identical before and after hoisting! -/
theorem witness_for_licm_hoist_4_iters :
    let lp : ForLoop := {
      iv := 0, startReg := 1, limitReg := 5, step := 1,
      preheader := [.constVal 1 0, .constVal 5 4, .constVal 2 100, .constVal 3 0],
      body := [.load 4 2 0, .binOp 6 .add 4 0, .binOp 3 .add 3 6]
    }
    let mem0 : Mem := memSingle 100 7
    (evalForLoop 10 lp RegEnv.empty mem0).map (fun p => p.1 3) = some 34 ∧
    (evalForLoop 10 (hoistForReadOnlyLoad lp 4 2 0) RegEnv.empty mem0).map (fun p => p.1 3) = some 34 := by
  decide

/-- Witness 7 (Theorem 79): Flat-array header LICM guard accepts valid heap flat-array
    and rejects wrong-tag / out-of-bounds / non-heap inputs. -/
theorem witness_flat_licm_guards :
    flatLicmGuardPasses (flatLicmEffLen true 7 7 10) 3 false false = true ∧
    flatLicmGuardPasses (flatLicmEffLen true 7 7 10) 10 false false = false ∧
    flatLicmGuardPasses (flatLicmEffLen true 5 7 10) 3 true false = false ∧
    flatLicmGuardPasses (flatLicmEffLen false 7 7 10) 3 true false = false := by
  decide

/-- Witness 8 (Theorem 80): Dominator-tree transitivity on a 4-block diamond CFG
    (`0 → 1, 0 → 2, 1 → 3, 2 → 3` with `idom(1)=0, idom(2)=0, idom(3)=0`). -/
theorem witness_dom_tree_diamond :
    let dt : DomTree := {
      entry := 0,
      idom := fun b => if b == 1 || b == 2 || b == 3 then some 0 else none
    }
    dominatesFuel 4 dt 0 3 = true ∧
    dominatesFuel 4 dt 1 2 = false ∧
    dominatesFuel 4 dt 1 3 = false := by
  decide

/-- Witness 9 (Theorem 81): `@cryptosafe` function is preserved identically by `gvnFunc`
    and rejected by `inlineEligible`. -/
theorem witness_cryptosafe_guards :
    let csFn : IrFunc := { sampleCallerOrig with cryptoSafe := true }
    gvnFunc csFn = csFn ∧ inlineEligible csFn sampleCallee [0] = false := by
  decide

/-- Witness 10 (Theorem 82): Composed GVN/CSE + `for`-loop read-only hoisting produces
    identical result (`34`) on a loop with redundant arithmetic + invariant read-only load. -/
theorem witness_composed_gvn_forlicm :
    let lp : ForLoop := {
      iv := 0, startReg := 1, limitReg := 5, step := 1,
      preheader := [.constVal 1 0, .constVal 5 4, .constVal 2 100, .constVal 3 0],
      body := [.load 4 2 0, .binOp 6 .add 4 0, .binOp 7 .add 0 4, .binOp 3 .add 3 7]
    }
    let mem0 : Mem := memSingle 100 7
    (evalForLoop 10 lp RegEnv.empty mem0).map (fun p => p.1 3) = some 34 ∧
    (evalForLoop 10 (gvnThenHoistForLoop [] lp 4 2 0) RegEnv.empty mem0).map (fun p => p.1 3) = some 34 := by
  decide

end ZedVerify.GvnInlineMultiLicmForSound
