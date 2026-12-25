/-
  Zero-Trust Lean 4 Proofs: `@cryptosafe` IR Validation with Secret Memory-Address
  and Cross-Function Direct-Call Taint Soundness (Audit S18)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CryptoSafeSecretMemAddrSound.lean

  Mirrors Audit S18 (`zed/backend/x64_full/ir_validate.zed` — `ir_secret_edges`,
  `ir_propagate_secret`, `call_has_bad_secret_arg`, and `ir_check_cryptosafe`):

    Part 1 — IR Call Graph Syntax, Signatures & Observable Leakage Traces
      - Multi-function SSA-style IR call graph with basic blocks, parallel phi edges,
        constant-time ALU ops, shift ops, branchless `select`, memory `load`/`store`,
        `.rodata` `lutLoad`, cross-function `callDirect` and `tailCall`, `jmp`, `brIf`, `ret`
      - Per-function `@cryptosafe` summary `FnCryptoSig`:
        `(paramSecret, memInSecret, retSecret, memOutSecret)`
      - Full observable trace `List TraceEvent` with explicit projections:
        * `memAddrTrace`: sequence of effective memory addresses (loads, stores, LUT indices)
        * `cfTrace`: sequence of control-flow events (branches, jumps, direct calls, tail calls, rets)

    Part 2 — Concrete Fuel-Indexed Operational Semantics
      - Exact 64-bit (`UInt64`) execution over registers, addressable memory, and public `.rodata`
      - Clean separation of instruction-list execution (`evalInst`, `evalInsts`) from
        fuel-bounded interprocedural call/block evaluation (`evalCall`, `evalBlock`)

    Part 3 — Abstract Secret Taint State & `irCheckCryptoSafe` Validator
      - `TaintState = (secRegs, secMem)` tracking both SSA register taint and memory-state taint
      - `checkAndStepInst`: rejects secret load/store addresses, secret LUT indices, secret shift
        amounts, secret branch conditions, and unverified/mismatched cross-function direct calls
      - Propagates secret taint through memory (`store` of secret taints `secMem`; `load` inherits
        `secMem`) and across direct calls/tail-calls (`paramSecret`, `memInSecret`, `retSecret`,
        `memOutSecret`)
      - `irCheckCryptoSafe`: validates every function and basic block in the call graph against
        its per-block taint invariant certificate `blockInv`

    Part 4 — Interprocedural Non-Interference & Trace-Equality Soundness
      - `LowEquiv` preservation across `TaintState.le`, `bindParams`, `applyPhis`, `evalInst`,
        and `evalInsts`
      - `irCheckCryptoSafe_sound`: by induction on fuel, any two executions of an accepted
        call graph differing only in secret inputs produce bit-identical full traces,
        bit-identical memory-address traces (`memAddrTrace`), bit-identical call/branch
        control-flow traces (`cfTrace`), and low-equivalent return/memory outcomes
      - `irCheckCryptoSafe_memAddrTrace_eq` and `irCheckCryptoSafe_cfTrace_eq` corollaries

    Part 5 — Concrete Positive Witness & Fail-Closed Audit S18 Negative Controls
      - Positive 2-function call graph with secret store/load through public address,
        branchless `select`, and cross-function `callDirect` with secret parameter propagation
      - 7 fail-closed S18 negative controls (secret load address, secret store address,
        secret-through-memory address leak, secret LUT index, unpropagated direct-call secret
        arg, unpropagated direct-call secret memory, unpropagated tail-call secret arg) —
        each proved rejected by `irCheckCryptoSafe` AND exhibiting concrete trace divergence

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CryptoSafeSecretMemAddrSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/CryptoSafeSecretMemAddrSound.lean
-/

namespace ZedVerify.CryptoSafeSecretMemAddrSound

/-! ============================================================================
    Part 1: IR Call Graph Syntax, Signatures & Observable Leakage Traces
    ============================================================================ -/

abbrev FuncId  := Nat
abbrev BlockId := Nat
abbrev VReg    := Nat
abbrev Word    := UInt64
abbrev Addr    := UInt64

/-- Constant-time binary ALU operations permitted on secret operands in `@cryptosafe`. -/
inductive AluOp where
  | add
  | sub
  | mul
  | xor
  | band
  | bor
  | cmpEq
  | cmpLt
  deriving DecidableEq, Repr

/-- Straight-line IR instructions inside a basic block. -/
inductive IrInst where
  | const      (dst : VReg) (imm : Word)
  | alu        (dst : VReg) (op : AluOp) (lhs rhs : VReg)
  | shift      (dst : VReg) (isLeft : Bool) (val amt : VReg)
  | select     (dst : VReg) (cond tVal fVal : VReg)
  | load       (dst : VReg) (addr : VReg) (disp : Word)
  | store      (addr val : VReg) (disp : Word)
  | lutLoad    (dst : VReg) (idx : VReg) (tableId : Nat)
  | callDirect (dst : VReg) (callee : FuncId) (args : List VReg)
  deriving DecidableEq, Repr

/-- Basic-block terminators (jumps with parallel phi edges, conditional branches, returns, tail calls). -/
inductive IrTerm where
  | jmp      (target : BlockId) (phis : List (VReg × VReg))
  | brIf     (cond : VReg) (thenBlk elseBlk : BlockId)
  | ret      (val : VReg)
  | tailCall (callee : FuncId) (args : List VReg)
  deriving DecidableEq, Repr

/-- A basic block consisting of straight-line instructions and a terminator. -/
structure IrBlock where
  insts : List IrInst
  term  : IrTerm
  deriving DecidableEq, Repr

/-- Per-function `@cryptosafe` interprocedural taint signature. -/
structure FnCryptoSig where
  paramSecret  : List Bool
  memInSecret  : Bool
  retSecret    : Bool
  memOutSecret : Bool
  deriving DecidableEq, Repr

/-- Abstract secret-taint state: finite set of secret-tainted registers plus memory-state taint bit. -/
structure TaintState where
  secRegs : List VReg
  secMem  : Bool
  deriving DecidableEq, Repr

/-- A single IR function with its `@cryptosafe` signature and per-block taint invariant map. -/
structure IrFunc where
  params   : List VReg
  sig      : FnCryptoSig
  entry    : BlockId
  blocks   : List (BlockId × IrBlock)
  blockInv : BlockId → TaintState

/-- Look up a basic block by ID in an `IrFunc`. -/
def IrFunc.getBlock (fn : IrFunc) (bid : BlockId) : Option IrBlock :=
  (fn.blocks.find? (fun p => p.1 == bid)).map Prod.snd

/-- A closed IR call graph mapping function IDs to `IrFunc` definitions. -/
structure CallGraph where
  funcs : List (FuncId × IrFunc)

/-- Look up a function by ID in a `CallGraph`. -/
def CallGraph.getFunc (cg : CallGraph) (fid : FuncId) : Option IrFunc :=
  (cg.funcs.find? (fun p => p.1 == fid)).map Prod.snd

/-- Observable side-channel trace events: memory addresses, LUT indices, and control-flow transfers. -/
inductive TraceEvent where
  | memLoad   (addr : Addr)
  | memStore  (addr : Addr)
  | lutAccess (tableId : Nat) (idx : Word)
  | branch    (blk : BlockId) (taken : Bool) (nextBlk : BlockId)
  | jump      (blk : BlockId) (nextBlk : BlockId)
  | call      (caller : FuncId) (callee : FuncId)
  | tailCall  (caller : FuncId) (callee : FuncId)
  | ret       (fn : FuncId)
  deriving DecidableEq, Repr

/-- Memory-address trace projection (extracts effective addresses of loads, stores, and LUT accesses). -/
def memAddrTrace : List TraceEvent → List Addr
  | [] => []
  | .memLoad a :: rest => a :: memAddrTrace rest
  | .memStore a :: rest => a :: memAddrTrace rest
  | .lutAccess _ i :: rest => i :: memAddrTrace rest
  | _ :: rest => memAddrTrace rest

/-- Control-flow trace projection (extracts all branch, jump, call, tail-call, and return events). -/
def cfTrace : List TraceEvent → List TraceEvent
  | [] => []
  | ev@(.branch _ _ _) :: rest => ev :: cfTrace rest
  | ev@(.jump _ _) :: rest => ev :: cfTrace rest
  | ev@(.call _ _) :: rest => ev :: cfTrace rest
  | ev@(.tailCall _ _) :: rest => ev :: cfTrace rest
  | ev@(.ret _) :: rest => ev :: cfTrace rest
  | _ :: rest => cfTrace rest

/-! ============================================================================
    Part 2: Concrete Operational Semantics
    ============================================================================ -/

abbrev Env    := VReg → Word
abbrev Mem    := Addr → Word
abbrev Rodata := Nat → Word → Word

def updateEnv (env : Env) (r : VReg) (v : Word) : Env :=
  fun x => if x == r then v else env x

def updateMem (mem : Mem) (a : Addr) (v : Word) : Mem :=
  fun x => if x == a then v else mem x

def evalAlu (op : AluOp) (a b : Word) : Word :=
  match op with
  | .add   => a + b
  | .sub   => a - b
  | .mul   => a * b
  | .xor   => a ^^^ b
  | .band  => a &&& b
  | .bor   => a ||| b
  | .cmpEq => if a == b then 1 else 0
  | .cmpLt => if a < b then 1 else 0

/-- Bind formal parameter registers to actual argument words (first binding wins on duplicate params). -/
def bindParams : List VReg → List Word → Env
  | [], _ => fun _ => 0
  | _, [] => fun _ => 0
  | p :: ps, a :: as => updateEnv (bindParams ps as) p a

/-- Apply parallel phi assignments `(dst, src)` simultaneously using pre-jump register values. -/
def applyPhis (env : Env) (phis : List (VReg × VReg)) : Env :=
  fun r =>
    match phis.find? (fun p => p.1 == r) with
    | some (_, src) => env src
    | none => env r

/-- Outcome status of a function call or block execution. -/
inductive ExecStatus where
  | returned (val : Word) (mem : Mem)
  | outOfFuel
  | fault

/-- Full execution result: termination status plus observable side-channel trace. -/
structure ExecOutcome where
  status : ExecStatus
  trace  : List TraceEvent

/-- Result of executing a straight-line instruction sequence inside a basic block. -/
inductive EvalBodyRes where
  | cont (env : Env) (mem : Mem) (trace : List TraceEvent)
  | halt (status : ExecStatus) (trace : List TraceEvent)

/-- Execute a single straight-line instruction given a callback `evalCallee` for direct calls. -/
def evalInst
    (evalCallee : FuncId → List Word → Mem → ExecOutcome)
    (curFid : FuncId) (inst : IrInst)
    (env : Env) (mem : Mem) (ro : Rodata) : EvalBodyRes :=
  match inst with
  | .const dst imm =>
    .cont (updateEnv env dst imm) mem []
  | .alu dst op lhs rhs =>
    .cont (updateEnv env dst (evalAlu op (env lhs) (env rhs))) mem []
  | .shift dst isLeft val amt =>
    let res := if isLeft then env val <<< env amt else env val >>> env amt
    .cont (updateEnv env dst res) mem []
  | .select dst cond tVal fVal =>
    let res := if env cond != 0 then env tVal else env fVal
    .cont (updateEnv env dst res) mem []
  | .load dst addr disp =>
    let eff := env addr + disp
    .cont (updateEnv env dst (mem eff)) mem [.memLoad eff]
  | .store addr val disp =>
    let eff := env addr + disp
    .cont env (updateMem mem eff (env val)) [.memStore eff]
  | .lutLoad dst idx tableId =>
    let i := env idx
    .cont (updateEnv env dst (ro tableId i)) mem [.lutAccess tableId i]
  | .callDirect dst callee argRegs =>
    let argVals := argRegs.map env
    let res := evalCallee callee argVals mem
    match res.status with
    | .returned v mem' =>
      .cont (updateEnv env dst v) mem' (.call curFid callee :: res.trace)
    | .outOfFuel =>
      .halt .outOfFuel (.call curFid callee :: res.trace)
    | .fault =>
      .halt .fault (.call curFid callee :: res.trace)

/-- Execute a list of straight-line instructions sequentially, accumulating observable trace events. -/
def evalInsts
    (evalCallee : FuncId → List Word → Mem → ExecOutcome)
    (curFid : FuncId) : List IrInst → Env → Mem → Rodata → EvalBodyRes
  | [], env, mem, _ => .cont env mem []
  | inst :: rest, env, mem, ro =>
    match evalInst evalCallee curFid inst env mem ro with
    | .halt st tr => .halt st tr
    | .cont env1 mem1 tr1 =>
      match evalInsts evalCallee curFid rest env1 mem1 ro with
      | .halt st tr2 => .halt st (tr1 ++ tr2)
      | .cont env2 mem2 tr2 => .cont env2 mem2 (tr1 ++ tr2)

mutual
/-- Fuel-indexed interprocedural call evaluation on a closed `CallGraph`. -/
def evalCall (cg : CallGraph) : Nat → FuncId → List Word → Mem → Rodata → ExecOutcome
  | 0, _, _, _, _ => ⟨.outOfFuel, []⟩
  | fuel + 1, fid, args, mem, ro =>
    match cg.getFunc fid with
    | none => ⟨.fault, []⟩
    | some fn =>
      if args.length != fn.params.length then ⟨.fault, []⟩
      else
        let env := bindParams fn.params args
        evalBlock cg fuel fid fn fn.entry env mem ro

/-- Fuel-indexed basic-block evaluation inside function `fn`. -/
def evalBlock (cg : CallGraph) :
    Nat → FuncId → IrFunc → BlockId → Env → Mem → Rodata → ExecOutcome
  | 0, _, _, _, _, _, _ => ⟨.outOfFuel, []⟩
  | fuel + 1, fid, fn, bid, env, mem, ro =>
    match fn.getBlock bid with
    | none => ⟨.fault, []⟩
    | some blk =>
      match evalInsts (fun cid a m => evalCall cg fuel cid a m ro) fid blk.insts env mem ro with
      | .halt st tr => ⟨st, tr⟩
      | .cont env' mem' tr1 =>
        match blk.term with
        | .ret v =>
          ⟨.returned (env' v) mem', tr1 ++ [.ret fid]⟩
        | .jmp tgt phis =>
          let env'' := applyPhis env' phis
          let res := evalBlock cg fuel fid fn tgt env'' mem' ro
          ⟨res.status, tr1 ++ (.jump bid tgt :: res.trace)⟩
        | .brIf cond tBlk eBlk =>
          let taken := env' cond != 0
          let nextBlk := if taken then tBlk else eBlk
          let res := evalBlock cg fuel fid fn nextBlk env' mem' ro
          ⟨res.status, tr1 ++ (.branch bid taken nextBlk :: res.trace)⟩
        | .tailCall callee argRegs =>
          let argVals := argRegs.map env'
          let res := evalCall cg fuel callee argVals mem' ro
          ⟨res.status, tr1 ++ (.tailCall fid callee :: res.trace)⟩
end

/-! ============================================================================
    Part 3: Abstract Secret Taint State & `irCheckCryptoSafe` Validator
    ============================================================================ -/

/-- Query whether register `r` is marked secret-tainted in `ts`. -/
def TaintState.regTainted (ts : TaintState) (r : VReg) : Bool :=
  ts.secRegs.contains r

/-- Update the secret-taint bit for register `r`. -/
def TaintState.setReg (ts : TaintState) (r : VReg) (t : Bool) : TaintState :=
  if t then
    { ts with secRegs := if ts.secRegs.contains r then ts.secRegs else r :: ts.secRegs }
  else
    { ts with secRegs := ts.secRegs.filter (· != r) }

/-- Update the memory-state secret-taint bit. -/
def TaintState.withMem (ts : TaintState) (m : Bool) : TaintState :=
  { ts with secMem := m }

/-- Pointwise lattice order `a ≤ b` on `TaintState` (every secret in `a` is secret in `b`). -/
def TaintState.le (a b : TaintState) : Bool :=
  a.secRegs.all (fun r => b.secRegs.contains r) && (!a.secMem || b.secMem)

/-- Compute the initial tainted register list for formal parameters matching `paramSecret`. -/
def entrySecRegs : List VReg → List Bool → List VReg
  | [], _ => []
  | _, [] => []
  | p :: ps, s :: ss =>
    let rest := entrySecRegs ps ss
    if s then (if rest.contains p then rest else p :: rest)
    else rest.filter (· != p)

/-- Entry `TaintState` of a function from its `FnCryptoSig`. -/
def entryTaint (fn : IrFunc) : TaintState :=
  ⟨entrySecRegs fn.params fn.sig.paramSecret, fn.sig.memInSecret⟩

/-- Parallel phi-edge abstract taint transfer (right-to-left fold so first duplicate `dst` wins). -/
def stepPhisAux (orig : TaintState) : List (VReg × VReg) → TaintState → TaintState
  | [], acc => acc
  | (dst, src) :: rest, acc =>
    (stepPhisAux orig rest acc).setReg dst (orig.regTainted src)

def stepPhis (ts : TaintState) (phis : List (VReg × VReg)) : TaintState :=
  stepPhisAux ts phis ts

/-- Check that every secret-tainted actual argument in `argRegs` is declared secret in `paramMask`. -/
def checkCallArgTaint (ts : TaintState) : List VReg → List Bool → Bool
  | [], [] => true
  | a :: as, s :: ss => (!ts.regTainted a || s) && checkCallArgTaint ts as ss
  | _, _ => false

/-- Audit S18 instruction-level `@cryptosafe` check & abstract taint transfer.
    Rejects secret shift amounts, secret memory load/store addresses, secret LUT indices,
    and direct calls that pass secret arguments or secret memory to an unverified/mismatched callee. -/
def checkAndStepInst (cg : CallGraph) (ts : TaintState) (inst : IrInst) : Option TaintState :=
  match inst with
  | .const dst _ =>
    some (ts.setReg dst false)
  | .alu dst _ lhs rhs =>
    some (ts.setReg dst (ts.regTainted lhs || ts.regTainted rhs))
  | .shift dst _ val amt =>
    if ts.regTainted amt then none
    else some (ts.setReg dst (ts.regTainted val))
  | .select dst cond tVal fVal =>
    some (ts.setReg dst (ts.regTainted cond || ts.regTainted tVal || ts.regTainted fVal))
  | .load dst addr _ =>
    if ts.regTainted addr then none
    else some (ts.setReg dst ts.secMem)
  | .store addr val _ =>
    if ts.regTainted addr then none
    else some (ts.withMem (ts.secMem || ts.regTainted val))
  | .lutLoad dst idx _ =>
    if ts.regTainted idx then none
    else some (ts.setReg dst false)
  | .callDirect dst callee argRegs =>
    match cg.getFunc callee with
    | none => none
    | some calleeFn =>
      if argRegs.length != calleeFn.params.length then none
      else if !checkCallArgTaint ts argRegs calleeFn.sig.paramSecret then none
      else if ts.secMem && !calleeFn.sig.memInSecret then none
      else
        some ((ts.setReg dst calleeFn.sig.retSecret).withMem (ts.secMem || calleeFn.sig.memOutSecret))

/-- Check and abstractly step an instruction list. -/
def checkAndStepInsts (cg : CallGraph) : TaintState → List IrInst → Option TaintState
  | ts, [] => some ts
  | ts, inst :: rest =>
    match checkAndStepInst cg ts inst with
    | none => none
    | some ts' => checkAndStepInsts cg ts' rest

/-- Validate a single basic block against `fn`'s signature and per-block taint invariant `fn.blockInv`. -/
def irCheckBlock (cg : CallGraph) (fn : IrFunc) (bid : BlockId) (blk : IrBlock) : Bool :=
  match checkAndStepInsts cg (fn.blockInv bid) blk.insts with
  | none => false
  | some ts1 =>
    match blk.term with
    | .ret v =>
      (!ts1.regTainted v || fn.sig.retSecret) &&
      (!ts1.secMem || fn.sig.memOutSecret)
    | .jmp tgt phis =>
      TaintState.le (stepPhis ts1 phis) (fn.blockInv tgt)
    | .brIf cond tBlk eBlk =>
      !ts1.regTainted cond &&
      TaintState.le ts1 (fn.blockInv tBlk) &&
      TaintState.le ts1 (fn.blockInv eBlk)
    | .tailCall callee argRegs =>
      match cg.getFunc callee with
      | none => false
      | some calleeFn =>
        argRegs.length == calleeFn.params.length &&
        checkCallArgTaint ts1 argRegs calleeFn.sig.paramSecret &&
        (!ts1.secMem || calleeFn.sig.memInSecret) &&
        (!calleeFn.sig.retSecret || fn.sig.retSecret) &&
        (!calleeFn.sig.memOutSecret || fn.sig.memOutSecret)

/-- Validate a single function `fn` within call graph `cg`. -/
def irCheckFunc (cg : CallGraph) (fn : IrFunc) : Bool :=
  fn.params.length == fn.sig.paramSecret.length &&
  TaintState.le (entryTaint fn) (fn.blockInv fn.entry) &&
  fn.blocks.all (fun p => irCheckBlock cg fn p.1 p.2)

/-- Top-level `@cryptosafe` call-graph IR validator (Audit S18). -/
def irCheckCryptoSafe (cg : CallGraph) : Bool :=
  cg.funcs.all (fun p => irCheckFunc cg p.2)

/-! ============================================================================
    Part 4: Interprocedural Non-Interference & Trace-Equality Soundness
    ============================================================================ -/

/-- Two concrete register/memory states are low-equivalent under `ts` iff they agree
    on all non-secret registers, and on all of memory whenever `ts.secMem = false`. -/
def LowEquiv (ts : TaintState) (env1 env2 : Env) (mem1 mem2 : Mem) : Prop :=
  (∀ r : VReg, ts.regTainted r = false → env1 r = env2 r) ∧
  (ts.secMem = false → mem1 = mem2)

/-- Two actual argument lists are low-equivalent under a callee's `paramSecret` mask
    iff they have equal length and agree at every public (`false`) parameter position. -/
inductive ArgsLowEquiv : List Bool → List Word → List Word → Prop where
  | nil : ArgsLowEquiv [] [] []
  | cons {s : Bool} {a1 a2 : Word} {ss : List Bool} {as1 as2 : List Word} :
      (s = false → a1 = a2) →
      ArgsLowEquiv ss as1 as2 →
      ArgsLowEquiv (s :: ss) (a1 :: as1) (a2 :: as2)

/-- Two execution statuses are low-equivalent under `(retSec, memOutSec)`. -/
inductive StatusLowEquiv (retSec memOutSec : Bool) : ExecStatus → ExecStatus → Prop where
  | returned {v1 v2 : Word} {m1 m2 : Mem} :
      (retSec = false → v1 = v2) →
      (memOutSec = false → m1 = m2) →
      StatusLowEquiv retSec memOutSec (.returned v1 m1) (.returned v2 m2)
  | outOfFuel : StatusLowEquiv retSec memOutSec .outOfFuel .outOfFuel
  | fault     : StatusLowEquiv retSec memOutSec .fault .fault

/-! --- Helper Lemmas for TaintState, List.contains, and LowEquiv --- -/

private theorem argsLowEquiv_lengths {mask : List Bool} {a1 a2 : List Word}
    (h : ArgsLowEquiv mask a1 a2) :
    a1.length = mask.length ∧ a2.length = mask.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih =>
    simp only [List.length_cons, ih.1, ih.2, and_self]

private theorem statusLowEquiv_mono {r1 r2 m1 m2 : Bool} {s1 s2 : ExecStatus}
    (hr : (!r1 || r2) = true) (hm : (!m1 || m2) = true)
    (h : StatusLowEquiv r1 m1 s1 s2) :
    StatusLowEquiv r2 m2 s1 s2 := by
  cases h with
  | @returned v1 v2 fm1 fm2 hv hmem =>
    refine .returned ?_ ?_
    · intro hr2; apply hv; rw [hr2, Bool.or_false, Bool.not_eq_true'] at hr; exact hr
    · intro hm2; apply hmem; rw [hm2, Bool.or_false, Bool.not_eq_true'] at hm; exact hm
  | outOfFuel => exact .outOfFuel
  | fault => exact .fault

private theorem regTainted_setReg_eq (ts : TaintState) (r : VReg) (t : Bool) :
    (ts.setReg r t).regTainted r = t := by
  unfold TaintState.regTainted TaintState.setReg
  cases t
  · simp
  · by_cases h : r ∈ ts.secRegs <;> simp [h]

private theorem regTainted_setReg_ne (ts : TaintState) (r x : VReg) (t : Bool) (hne : x ≠ r) :
    (ts.setReg r t).regTainted x = ts.regTainted x := by
  unfold TaintState.regTainted TaintState.setReg
  cases t
  · simp [hne]
  · by_cases h : r ∈ ts.secRegs <;> simp [h, hne]

private theorem secMem_setReg (ts : TaintState) (r : VReg) (t : Bool) :
    (ts.setReg r t).secMem = ts.secMem := by
  unfold TaintState.setReg
  cases t <;> rfl

private theorem lowEquiv_mono {a b : TaintState} {env1 env2 : Env} {mem1 mem2 : Mem}
    (hle : TaintState.le a b = true)
    (heq : LowEquiv a env1 env2 mem1 mem2) :
    LowEquiv b env1 env2 mem1 mem2 := by
  unfold TaintState.le at hle
  rw [Bool.and_eq_true, List.all_eq_true] at hle
  rcases hle with ⟨hregs, hmem⟩
  constructor
  · intro r hbr
    apply heq.1 r
    cases har : a.regTainted r with
    | false => rfl
    | true =>
      unfold TaintState.regTainted at har hbr
      rw [List.contains_iff_exists_mem_beq] at har
      rcases har with ⟨x, hx, hrx⟩
      have hxeq : r = x := eq_of_beq hrx
      subst hxeq
      have hbx := hregs r hx
      rw [hbx] at hbr
      cases hbr
  · intro hbm
    apply heq.2
    rw [hbm, Bool.or_false, Bool.not_eq_true'] at hmem
    exact hmem

private theorem lowEquiv_setReg {ts : TaintState} {env1 env2 : Env} {mem1 mem2 : Mem}
    (heq : LowEquiv ts env1 env2 mem1 mem2)
    (dst : VReg) (t : Bool) (v1 v2 : Word)
    (hv : t = false → v1 = v2) :
    LowEquiv (ts.setReg dst t) (updateEnv env1 dst v1) (updateEnv env2 dst v2) mem1 mem2 := by
  constructor
  · intro r hr
    unfold updateEnv
    by_cases h : r = dst
    · subst h
      rw [regTainted_setReg_eq] at hr
      simp [hv hr]
    · have hbeq : (r == dst) = false := beq_false_of_ne h
      rw [regTainted_setReg_ne ts dst r t h] at hr
      simp [hbeq, heq.1 r hr]
  · intro hm
    rw [secMem_setReg] at hm
    exact heq.2 hm

private theorem lowEquiv_withMem {ts : TaintState} {env1 env2 : Env} {mem1 mem2 : Mem}
    (heq : LowEquiv ts env1 env2 mem1 mem2)
    (m : Bool) (mem1' mem2' : Mem)
    (hm : m = false → mem1' = mem2') :
    LowEquiv (ts.withMem m) env1 env2 mem1' mem2' := by
  exact ⟨heq.1, hm⟩

private theorem bindParams_lowEquiv
    (params : List VReg) (secMask : List Bool) (args1 args2 : List Word)
    (hlen : params.length = secMask.length)
    (hargs : ArgsLowEquiv secMask args1 args2)
    (memInSec : Bool) (mem1 mem2 : Mem)
    (hmem : memInSec = false → mem1 = mem2) :
    LowEquiv ⟨entrySecRegs params secMask, memInSec⟩
      (bindParams params args1) (bindParams params args2) mem1 mem2 := by
  induction hargs generalizing params with
  | nil =>
    cases params with
    | nil =>
      exact ⟨fun _ _ => rfl, hmem⟩
    | cons _ _ =>
      simp at hlen
  | @cons s a1 a2 ss as1 as2 ha hrest ih =>
    cases params with
    | nil =>
      simp at hlen
    | cons p ps =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hsub := ih ps hlen
      have hupd := lowEquiv_setReg hsub p s a1 a2 ha
      cases s <;> simpa [entrySecRegs, bindParams, TaintState.setReg] using hupd

private theorem regTainted_stepPhisAux (orig acc : TaintState) (phis : List (VReg × VReg)) (r : VReg) :
    (stepPhisAux orig phis acc).regTainted r =
      match phis.find? (fun p => p.1 == r) with
      | some (_, src) => orig.regTainted src
      | none => acc.regTainted r := by
  induction phis with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨dst, src⟩
    simp only [stepPhisAux, List.find?_cons]
    by_cases h : dst = r
    · subst h
      simp [regTainted_setReg_eq]
    · have hbeq : (dst == r) = false := beq_false_of_ne h
      rw [hbeq]
      simpa [regTainted_setReg_ne _ dst r _ (Ne.symm h)] using ih

private theorem secMem_stepPhisAux (orig acc : TaintState) (phis : List (VReg × VReg)) :
    (stepPhisAux orig phis acc).secMem = acc.secMem := by
  induction phis with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨dst, src⟩
    simp only [stepPhisAux, secMem_setReg, ih]

private theorem applyPhis_lowEquiv {ts : TaintState} {env1 env2 : Env} {mem1 mem2 : Mem}
    (heq : LowEquiv ts env1 env2 mem1 mem2) (phis : List (VReg × VReg)) :
    LowEquiv (stepPhis ts phis) (applyPhis env1 phis) (applyPhis env2 phis) mem1 mem2 := by
  constructor
  · intro r hr
    unfold stepPhis at hr
    rw [regTainted_stepPhisAux] at hr
    unfold applyPhis
    cases hf : phis.find? (fun p => p.1 == r) with
    | none =>
      rw [hf] at hr
      exact heq.1 r hr
    | some pair =>
      rcases pair with ⟨dst, src⟩
      rw [hf] at hr
      exact heq.1 src hr
  · intro hm
    unfold stepPhis at hm
    rw [secMem_stepPhisAux] at hm
    exact heq.2 hm

private theorem checkCallArgTaint_sound
    {ts : TaintState} {env1 env2 : Env} {mem1 mem2 : Mem}
    (heq : LowEquiv ts env1 env2 mem1 mem2)
    (argRegs : List VReg) (paramMask : List Bool)
    (hchk : checkCallArgTaint ts argRegs paramMask = true) :
    ArgsLowEquiv paramMask (argRegs.map env1) (argRegs.map env2) := by
  induction argRegs generalizing paramMask with
  | nil =>
    cases paramMask with
    | nil => exact .nil
    | cons _ _ => simp [checkCallArgTaint] at hchk
  | cons a as ih =>
    cases paramMask with
    | nil => simp [checkCallArgTaint] at hchk
    | cons s ss =>
      simp only [checkCallArgTaint, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with ⟨hs, hrest⟩
      refine .cons ?_ (ih ss hrest)
      intro hsFalse
      rcases hs with haPub | hsTrue
      · exact heq.1 a haPub
      · rw [hsFalse] at hsTrue
        cases hsTrue

private theorem getFunc_checked {cg : CallGraph} {fid : FuncId} {fn : IrFunc}
    (hCheck : irCheckCryptoSafe cg = true)
    (hFn : cg.getFunc fid = some fn) :
    irCheckFunc cg fn = true := by
  unfold irCheckCryptoSafe at hCheck
  rw [List.all_eq_true] at hCheck
  unfold CallGraph.getFunc at hFn
  cases hfind : cg.funcs.find? (fun p => p.1 == fid) with
  | none => simp [hfind] at hFn
  | some pair =>
    rw [hfind] at hFn
    simp only [Option.map_some, Option.some.injEq] at hFn
    subst hFn
    exact hCheck pair (List.mem_of_find?_eq_some hfind)

private theorem getBlock_checked {cg : CallGraph} {fn : IrFunc} {bid : BlockId} {blk : IrBlock}
    (hFn : irCheckFunc cg fn = true)
    (hBlk : fn.getBlock bid = some blk) :
    irCheckBlock cg fn bid blk = true := by
  unfold irCheckFunc at hFn
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hFn
  rcases hFn with ⟨_, hblks⟩
  unfold IrFunc.getBlock at hBlk
  cases hfind : fn.blocks.find? (fun p => p.1 == bid) with
  | none => simp [hfind] at hBlk
  | some pair =>
    rw [hfind] at hBlk
    simp only [Option.map_some, Option.some.injEq] at hBlk
    subst hBlk
    have hbidBeq : (pair.1 == bid) = true := List.find?_some (p := fun p : BlockId × IrBlock => p.1 == bid) hfind
    have hbid : pair.1 = bid := eq_of_beq hbidBeq
    have hok := hblks pair (List.mem_of_find?_eq_some hfind)
    simpa [hbid] using hok

private theorem evalInsts_halt_ne_returned
    {evalCallee : FuncId → List Word → Mem → ExecOutcome}
    {curFid : FuncId} (insts : List IrInst)
    {env : Env} {mem : Mem} {ro : Rodata} {v : Word} {m : Mem} {tr : List TraceEvent}
    (h : evalInsts evalCallee curFid insts env mem ro = .halt (.returned v m) tr) :
    False := by
  induction insts generalizing env mem tr with
  | nil => simp [evalInsts] at h
  | cons inst rest ih =>
    simp only [evalInsts] at h
    cases h1 : evalInst evalCallee curFid inst env mem ro with
    | halt st t =>
      rw [h1] at h
      injection h with hst _
      subst hst
      cases inst <;> simp only [evalInst] at h1
      all_goals try cases h1
      rename_i dst callee argRegs
      cases hst : (evalCallee callee (argRegs.map env) mem).status <;>
        simp [hst] at h1
    | cont e1 m1 t1 =>
      rw [h1] at h
      dsimp only at h
      cases h2 : evalInsts evalCallee curFid rest e1 m1 ro with
      | cont _ _ _ => rw [h2] at h; cases h
      | halt st2 t2 =>
        rw [h2] at h
        injection h with hst _
        subst hst
        exact ih h2

/-! --- Instruction & Block-Body Non-Interference Lemmas --- -/

/-- Inductive hypothesis contract for direct callees at a lower fuel level. -/
def CalleeSound (cg : CallGraph) (evalCallee : FuncId → List Word → Mem → ExecOutcome) : Prop :=
  ∀ (cid : FuncId) (cfn : IrFunc),
    cg.getFunc cid = some cfn →
    ∀ (args1 args2 : List Word),
      ArgsLowEquiv cfn.sig.paramSecret args1 args2 →
      ∀ (mem1 mem2 : Mem),
        (cfn.sig.memInSecret = false → mem1 = mem2) →
        let r1 := evalCallee cid args1 mem1
        let r2 := evalCallee cid args2 mem2
        r1.trace = r2.trace ∧
        StatusLowEquiv cfn.sig.retSecret cfn.sig.memOutSecret r1.status r2.status

private theorem evalInst_sound
    {cg : CallGraph}
    {evalCallee : FuncId → List Word → Mem → ExecOutcome}
    (hCallee : CalleeSound cg evalCallee)
    {curFid : FuncId} {inst : IrInst} {ts ts' : TaintState}
    (hStep : checkAndStepInst cg ts inst = some ts')
    {env1 env2 : Env} {mem1 mem2 : Mem} {ro : Rodata}
    (heq : LowEquiv ts env1 env2 mem1 mem2) :
    match evalInst evalCallee curFid inst env1 mem1 ro,
          evalInst evalCallee curFid inst env2 mem2 ro with
    | .cont e1 m1 tr1, .cont e2 m2 tr2 =>
      tr1 = tr2 ∧ LowEquiv ts' e1 e2 m1 m2
    | .halt st1 tr1, .halt st2 tr2 =>
      tr1 = tr2 ∧ st1 = st2
    | _, _ => False := by
  cases inst with
  | const dst imm =>
    simp only [checkAndStepInst, Option.some.injEq] at hStep
    subst hStep
    dsimp only [evalInst]
    exact ⟨rfl, lowEquiv_setReg heq dst false imm imm (fun _ => rfl)⟩
  | alu dst op lhs rhs =>
    simp only [checkAndStepInst, Option.some.injEq] at hStep
    subst hStep
    dsimp only [evalInst]
    refine ⟨rfl, lowEquiv_setReg heq dst (ts.regTainted lhs || ts.regTainted rhs) _ _ ?_⟩
    intro hpub
    rw [Bool.or_eq_false_iff] at hpub
    rw [heq.1 lhs hpub.1, heq.1 rhs hpub.2]
  | shift dst isLeft val amt =>
    simp only [checkAndStepInst] at hStep
    cases hamt : ts.regTainted amt with
    | true => simp [hamt] at hStep
    | false =>
      simp only [hamt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      dsimp only [evalInst]
      refine ⟨rfl, lowEquiv_setReg heq dst (ts.regTainted val) _ _ ?_⟩
      intro hval
      rw [heq.1 val hval, heq.1 amt hamt]
  | select dst cond tVal fVal =>
    simp only [checkAndStepInst, Option.some.injEq] at hStep
    subst hStep
    dsimp only [evalInst]
    refine ⟨rfl, lowEquiv_setReg heq dst
      (ts.regTainted cond || ts.regTainted tVal || ts.regTainted fVal) _ _ ?_⟩
    intro hpub
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hpub
    rw [heq.1 cond hpub.1.1, heq.1 tVal hpub.1.2, heq.1 fVal hpub.2]
  | load dst addr disp =>
    simp only [checkAndStepInst] at hStep
    cases haddr : ts.regTainted addr with
    | true => simp [haddr] at hStep
    | false =>
      simp only [haddr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      have heff : env1 addr + disp = env2 addr + disp := by rw [heq.1 addr haddr]
      dsimp only [evalInst]
      refine ⟨by rw [heff], lowEquiv_setReg heq dst ts.secMem _ _ ?_⟩
      intro hmem
      rw [heff, heq.2 hmem]
  | store addr val disp =>
    simp only [checkAndStepInst] at hStep
    cases haddr : ts.regTainted addr with
    | true => simp [haddr] at hStep
    | false =>
      simp only [haddr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      have heff : env1 addr + disp = env2 addr + disp := by rw [heq.1 addr haddr]
      dsimp only [evalInst]
      refine ⟨by rw [heff], lowEquiv_withMem heq (ts.secMem || ts.regTainted val) _ _ ?_⟩
      intro hpub
      rw [Bool.or_eq_false_iff] at hpub
      rw [heq.2 hpub.1, heff, heq.1 val hpub.2]
  | lutLoad dst idx tableId =>
    simp only [checkAndStepInst] at hStep
    cases hidx : ts.regTainted idx with
    | true => simp [hidx] at hStep
    | false =>
      simp only [hidx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      have hidxEq : env1 idx = env2 idx := heq.1 idx hidx
      dsimp only [evalInst]
      refine ⟨by rw [hidxEq], lowEquiv_setReg heq dst false _ _ ?_⟩
      intro _
      rw [hidxEq]
  | callDirect dst callee argRegs =>
    simp only [checkAndStepInst] at hStep
    cases hget : cg.getFunc callee with
    | none => simp [hget] at hStep
    | some cfn =>
      rw [hget] at hStep
      dsimp only at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · split at hStep
          · cases hStep
          · rename_i hlen hargTaint hmemIn
            simp only [Option.some.injEq] at hStep
            subst hStep
            have hargTaint' : checkCallArgTaint ts argRegs cfn.sig.paramSecret = true := by
              cases h : checkCallArgTaint ts argRegs cfn.sig.paramSecret with
              | true => rfl
              | false => rw [h] at hargTaint; exact False.elim (hargTaint rfl)
            have hargsEq : ArgsLowEquiv cfn.sig.paramSecret (argRegs.map env1) (argRegs.map env2) :=
              checkCallArgTaint_sound heq argRegs cfn.sig.paramSecret hargTaint'
            have hmemIn' : cfn.sig.memInSecret = false → mem1 = mem2 := by
              intro hcm
              apply heq.2
              cases hm : ts.secMem with
              | false => rfl
              | true =>
                rw [hm, hcm] at hmemIn
                exact False.elim (hmemIn rfl)
            have hc := hCallee callee cfn hget (argRegs.map env1) (argRegs.map env2) hargsEq mem1 mem2 hmemIn'
            rcases hc with ⟨htr, hst⟩
            dsimp only [evalInst]
            generalize evalCallee callee (argRegs.map env1) mem1 = res1 at htr hst ⊢
            generalize evalCallee callee (argRegs.map env2) mem2 = res2 at htr hst ⊢
            cases res1 with | mk s1 t1 =>
            cases res2 with | mk s2 t2 =>
            dsimp only at htr hst ⊢
            cases hst with
            | @returned v1 v2 m1 m2 hv hm =>
              refine ⟨by rw [htr], ?_⟩
              have hreg := lowEquiv_setReg heq dst cfn.sig.retSecret v1 v2 hv
              refine lowEquiv_withMem hreg (ts.secMem || cfn.sig.memOutSecret) m1 m2 ?_
              intro hmo
              rw [Bool.or_eq_false_iff] at hmo
              exact hm hmo.2
            | outOfFuel =>
              exact ⟨by rw [htr], rfl⟩
            | fault =>
              exact ⟨by rw [htr], rfl⟩

private theorem evalInsts_sound
    {cg : CallGraph}
    {evalCallee : FuncId → List Word → Mem → ExecOutcome}
    (hCallee : CalleeSound cg evalCallee)
    {curFid : FuncId} (insts : List IrInst) {ts ts' : TaintState}
    (hSteps : checkAndStepInsts cg ts insts = some ts')
    {env1 env2 : Env} {mem1 mem2 : Mem} {ro : Rodata}
    (heq : LowEquiv ts env1 env2 mem1 mem2) :
    match evalInsts evalCallee curFid insts env1 mem1 ro,
          evalInsts evalCallee curFid insts env2 mem2 ro with
    | .cont e1 m1 tr1, .cont e2 m2 tr2 =>
      tr1 = tr2 ∧ LowEquiv ts' e1 e2 m1 m2
    | .halt st1 tr1, .halt st2 tr2 =>
      tr1 = tr2 ∧ st1 = st2
    | _, _ => False := by
  induction insts generalizing ts env1 env2 mem1 mem2 with
  | nil =>
    simp only [checkAndStepInsts, Option.some.injEq] at hSteps
    subst hSteps
    exact ⟨rfl, heq⟩
  | cons inst rest ih =>
    simp only [checkAndStepInsts] at hSteps
    cases h1 : checkAndStepInst cg ts inst with
    | none => simp [h1] at hSteps
    | some ts1 =>
      rw [h1] at hSteps
      have hInst := evalInst_sound hCallee h1 heq (curFid := curFid) (ro := ro)
      dsimp only [evalInsts]
      cases he1 : evalInst evalCallee curFid inst env1 mem1 ro <;>
      cases he2 : evalInst evalCallee curFid inst env2 mem2 ro <;>
      rw [he1, he2] at hInst <;>
      dsimp only
      · rcases hInst with ⟨htr1, heq1⟩
        have hRest := ih hSteps heq1
        cases hr1 : evalInsts evalCallee curFid rest _ _ ro <;>
        cases hr2 : evalInsts evalCallee curFid rest _ _ ro <;>
        rw [hr1, hr2] at hRest <;>
        dsimp only
        · rcases hRest with ⟨htr2, heq2⟩
          exact ⟨by rw [htr1, htr2], heq2⟩
        · exact False.elim hRest
        · exact False.elim hRest
        · rcases hRest with ⟨htr2, hst2⟩
          exact ⟨by rw [htr1, htr2], hst2⟩
      · exact False.elim hInst
      · exact False.elim hInst
      · exact hInst

/-! --- Main Interprocedural Soundness Proof (Induction on Fuel) --- -/

private theorem evalCall_and_evalBlock_sound
    (cg : CallGraph) (hCheck : irCheckCryptoSafe cg = true) (ro : Rodata) :
    ∀ fuel : Nat,
      (∀ (fid : FuncId) (fn : IrFunc),
        cg.getFunc fid = some fn →
        ∀ (args1 args2 : List Word),
          ArgsLowEquiv fn.sig.paramSecret args1 args2 →
          ∀ (mem1 mem2 : Mem),
            (fn.sig.memInSecret = false → mem1 = mem2) →
            let r1 := evalCall cg fuel fid args1 mem1 ro
            let r2 := evalCall cg fuel fid args2 mem2 ro
            r1.trace = r2.trace ∧
            StatusLowEquiv fn.sig.retSecret fn.sig.memOutSecret r1.status r2.status) ∧
      (∀ (fid : FuncId) (fn : IrFunc) (bid : BlockId),
        irCheckFunc cg fn = true →
        ∀ (env1 env2 : Env) (mem1 mem2 : Mem),
          LowEquiv (fn.blockInv bid) env1 env2 mem1 mem2 →
          let r1 := evalBlock cg fuel fid fn bid env1 mem1 ro
          let r2 := evalBlock cg fuel fid fn bid env2 mem2 ro
          r1.trace = r2.trace ∧
          StatusLowEquiv fn.sig.retSecret fn.sig.memOutSecret r1.status r2.status) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro fid fn _ args1 args2 _ mem1 mem2 _
      exact ⟨rfl, .outOfFuel⟩
    · intro fid fn bid _ env1 env2 mem1 mem2 _
      exact ⟨rfl, .outOfFuel⟩
  | succ fuel ih =>
    rcases ih with ⟨ihCall, ihBlock⟩
    constructor
    · -- evalCall (fuel + 1)
      intro fid fn hFn args1 args2 hArgs mem1 mem2 hMem
      have hFnOk := getFunc_checked hCheck hFn
      have hFnParts := hFnOk
      unfold irCheckFunc at hFnParts
      rw [Bool.and_eq_true, Bool.and_eq_true] at hFnParts
      rcases hFnParts with ⟨⟨hParamLen, hEntryLe⟩, _⟩
      have hParamLenEq : fn.params.length = fn.sig.paramSecret.length := eq_of_beq hParamLen
      have hArgsLen := argsLowEquiv_lengths hArgs
      have hLen1 : (args1.length != fn.params.length) = false := by
        simp [hArgsLen.1, hParamLenEq]
      have hLen2 : (args2.length != fn.params.length) = false := by
        simp [hArgsLen.2, hParamLenEq]
      have hEntryLow : LowEquiv (entryTaint fn)
          (bindParams fn.params args1) (bindParams fn.params args2) mem1 mem2 :=
        bindParams_lowEquiv fn.params fn.sig.paramSecret args1 args2
          hParamLenEq hArgs fn.sig.memInSecret mem1 mem2 hMem
      have hInvLow : LowEquiv (fn.blockInv fn.entry)
          (bindParams fn.params args1) (bindParams fn.params args2) mem1 mem2 :=
        lowEquiv_mono hEntryLe hEntryLow
      simpa [evalCall, hFn, hLen1, hLen2] using
        ihBlock fid fn fn.entry hFnOk
          (bindParams fn.params args1) (bindParams fn.params args2) mem1 mem2 hInvLow
    · -- evalBlock (fuel + 1)
      intro fid fn bid hFnOk env1 env2 mem1 mem2 hLow
      dsimp only [evalBlock]
      cases hBlk : fn.getBlock bid with
      | none =>
        exact ⟨rfl, .fault⟩
      | some blk =>
        dsimp only
        have hBlkOk := getBlock_checked hFnOk hBlk
        unfold irCheckBlock at hBlkOk
        cases hSteps : checkAndStepInsts cg (fn.blockInv bid) blk.insts with
        | none => simp [hSteps] at hBlkOk
        | some ts1 =>
          rw [hSteps] at hBlkOk
          dsimp only at hBlkOk
          have hCallee : CalleeSound cg (fun cid a m => evalCall cg fuel cid a m ro) := ihCall
          have hBody := evalInsts_sound hCallee blk.insts hSteps hLow (curFid := fid) (ro := ro)
          cases hb1 : evalInsts (fun cid a m => evalCall cg fuel cid a m ro) fid blk.insts env1 mem1 ro <;>
          cases hb2 : evalInsts (fun cid a m => evalCall cg fuel cid a m ro) fid blk.insts env2 mem2 ro <;>
          (try rw [hb1] at hBody) <;>
          (try rw [hb2] at hBody) <;>
          dsimp only at hBody ⊢
          · -- Both continued to terminator
            rename_i e1 m1 tr1 e2 m2 tr2
            rcases hBody with ⟨htr1, heq1⟩
            cases hterm : blk.term with
            | ret v =>
              rw [hterm] at hBlkOk
              dsimp only
              dsimp only at hBlkOk
              rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
                  Bool.not_eq_true', Bool.not_eq_true'] at hBlkOk
              rcases hBlkOk with ⟨hvOk, hmOk⟩
              refine ⟨by rw [htr1], .returned ?_ ?_⟩
              · intro hretFalse
                rcases hvOk with hvPub | hretTrue
                · exact heq1.1 v hvPub
                · rw [hretFalse] at hretTrue; cases hretTrue
              · intro hmFalse
                rcases hmOk with hmPub | hmTrue
                · exact heq1.2 hmPub
                · rw [hmFalse] at hmTrue; cases hmTrue
            | jmp tgt phis =>
              rw [hterm] at hBlkOk
              dsimp only
              dsimp only at hBlkOk
              have hPhiLow := applyPhis_lowEquiv heq1 phis
              have hTgtLow := lowEquiv_mono hBlkOk hPhiLow
              have hNext := ihBlock fid fn tgt hFnOk
                (applyPhis e1 phis) (applyPhis e2 phis) m1 m2 hTgtLow
              exact ⟨by rw [htr1, hNext.1], hNext.2⟩
            | brIf cond tBlk eBlk =>
              rw [hterm] at hBlkOk
              dsimp only
              dsimp only at hBlkOk
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hBlkOk
              rcases hBlkOk with ⟨⟨hCondPub, hThenLe⟩, hElseLe⟩
              have hCondEq : e1 cond = e2 cond := heq1.1 cond hCondPub
              cases hTaken : (e1 cond != 0) with
              | true =>
                have hTaken2 : (e2 cond != 0) = true := by rw [← hCondEq, hTaken]
                have hNext := ihBlock fid fn tBlk hFnOk e1 e2 m1 m2 (lowEquiv_mono hThenLe heq1)
                simp only [hTaken2, ↓reduceIte]
                exact ⟨by rw [htr1, hNext.1], hNext.2⟩
              | false =>
                have hTaken2 : (e2 cond != 0) = false := by rw [← hCondEq, hTaken]
                have hNext := ihBlock fid fn eBlk hFnOk e1 e2 m1 m2 (lowEquiv_mono hElseLe heq1)
                simp only [hTaken2, Bool.false_eq_true, ↓reduceIte]
                exact ⟨by rw [htr1, hNext.1], hNext.2⟩
            | tailCall callee argRegs =>
              rw [hterm] at hBlkOk
              dsimp only
              dsimp only at hBlkOk
              cases hget : cg.getFunc callee with
              | none => simp [hget] at hBlkOk
              | some cfn =>
                rw [hget] at hBlkOk
                dsimp only at hBlkOk
                simp only [Bool.and_eq_true] at hBlkOk
                rcases hBlkOk with ⟨⟨⟨⟨_, hArgChk⟩, hMemIn⟩, hRetSub⟩, hMemOutSub⟩
                have hArgsEq := checkCallArgTaint_sound heq1 argRegs cfn.sig.paramSecret hArgChk
                have hMemIn' : cfn.sig.memInSecret = false → m1 = m2 := by
                  intro hcm
                  apply heq1.2
                  rw [hcm, Bool.or_false, Bool.not_eq_true'] at hMemIn
                  exact hMemIn
                rcases ihCall callee cfn hget (argRegs.map e1) (argRegs.map e2) hArgsEq m1 m2 hMemIn' with ⟨hTrN, hStN⟩
                exact ⟨by rw [htr1, hTrN], statusLowEquiv_mono hRetSub hMemOutSub hStN⟩
          · -- Both halted inside body (callDirect hit outOfFuel or fault)
            rename_i st1 tr1 st2 tr2
            rcases hBody with ⟨htr, hst⟩
            subst hst
            cases st1 with
            | returned v m =>
              exact False.elim (evalInsts_halt_ne_returned blk.insts hb1)
            | outOfFuel => exact ⟨htr, .outOfFuel⟩
            | fault => exact ⟨htr, .fault⟩

/-- **Main Theorem 1 (Interprocedural `@cryptosafe` Non-Interference — Audit S18)**:
    If `irCheckCryptoSafe cg = true`, then any two executions of any function `fid` in `cg`
    starting from secret-only differing arguments (`ArgsLowEquiv`) and low-equivalent memory
    produce bit-identical full traces, bit-identical memory-address traces (`memAddrTrace`),
    bit-identical call/branch control-flow traces (`cfTrace`), and low-equivalent return/memory states. -/
theorem irCheckCryptoSafe_sound
    (cg : CallGraph)
    (hCheck : irCheckCryptoSafe cg = true)
    (fuel : Nat)
    (fid : FuncId) (fn : IrFunc)
    (hFn : cg.getFunc fid = some fn)
    (args1 args2 : List Word)
    (hArgs : ArgsLowEquiv fn.sig.paramSecret args1 args2)
    (mem1 mem2 : Mem)
    (hMem : fn.sig.memInSecret = false → mem1 = mem2)
    (ro : Rodata) :
    let r1 := evalCall cg fuel fid args1 mem1 ro
    let r2 := evalCall cg fuel fid args2 mem2 ro
    r1.trace = r2.trace ∧
    memAddrTrace r1.trace = memAddrTrace r2.trace ∧
    cfTrace r1.trace = cfTrace r2.trace ∧
    StatusLowEquiv fn.sig.retSecret fn.sig.memOutSecret r1.status r2.status := by
  have h := (evalCall_and_evalBlock_sound cg hCheck ro fuel).1 fid fn hFn args1 args2 hArgs mem1 mem2 hMem
  exact ⟨h.1, congrArg memAddrTrace h.1, congrArg cfTrace h.1, h.2⟩

/-- **Corollary 1 (Bit-Identical Memory-Address Trace)**:
    Every `@cryptosafe`-accepted call graph produces bit-identical memory load/store/LUT
    address sequences regardless of secret input values. -/
theorem irCheckCryptoSafe_memAddrTrace_eq
    (cg : CallGraph) (hCheck : irCheckCryptoSafe cg = true)
    (fuel : Nat) (fid : FuncId) (fn : IrFunc) (hFn : cg.getFunc fid = some fn)
    (args1 args2 : List Word) (hArgs : ArgsLowEquiv fn.sig.paramSecret args1 args2)
    (mem : Mem) (ro : Rodata) :
    memAddrTrace (evalCall cg fuel fid args1 mem ro).trace =
    memAddrTrace (evalCall cg fuel fid args2 mem ro).trace :=
  (irCheckCryptoSafe_sound cg hCheck fuel fid fn hFn args1 args2 hArgs mem mem (fun _ => rfl) ro).2.1

/-- **Corollary 2 (Bit-Identical Call/Branch Control-Flow Trace)**:
    Every `@cryptosafe`-accepted call graph produces bit-identical branch, jump, direct-call,
    tail-call, and return control-flow traces regardless of secret input values. -/
theorem irCheckCryptoSafe_cfTrace_eq
    (cg : CallGraph) (hCheck : irCheckCryptoSafe cg = true)
    (fuel : Nat) (fid : FuncId) (fn : IrFunc) (hFn : cg.getFunc fid = some fn)
    (args1 args2 : List Word) (hArgs : ArgsLowEquiv fn.sig.paramSecret args1 args2)
    (mem : Mem) (ro : Rodata) :
    cfTrace (evalCall cg fuel fid args1 mem ro).trace =
    cfTrace (evalCall cg fuel fid args2 mem ro).trace :=
  (irCheckCryptoSafe_sound cg hCheck fuel fid fn hFn args1 args2 hArgs mem mem (fun _ => rfl) ro).2.2.1

/-! ============================================================================
    Part 5: Concrete Positive Witness & Fail-Closed Audit S18 Negative Controls
    ============================================================================ -/

section ConcreteWitnesses

/-- Helper: constant `TaintState` invariant for single-block functions. -/
private def singleBlkInv (ts : TaintState) : BlockId → TaintState := fun _ => ts

/-- **Positive Witness (2-function `@cryptosafe` call graph)**:
    - Function 0 (`entry`, params `[0 (pub base), 1 (sec key)]`):
      1. Stores secret `r1` at public address `r0 + 0` (tainting memory!)
      2. Loads back from `r0 + 0` into `r2` (`r2` becomes secret via `secMem`)
      3. Computes public constant `r3 = 1` and branchless `select r4 = (r2 ? r1 : r3)`
      4. Calls Function 1 (`mix_secret`) directly with `(r0, r4)` — callee declares
         `paramSecret = [false, true]` and `memInSecret = true`!
      5. Returns result `r5`.
    - Function 1 (`mix_secret`, params `[0 (pub flag), 1 (sec x)]`):
      1. Branches on PUBLIC `r0` to block 1 (add) or block 2 (xor), each loading a public
         offset `0` from memory and combining with secret `r1` using constant-time ALU.
-/
def posHelperFn : IrFunc := {
  params := [0, 1]
  sig := { paramSecret := [false, true], memInSecret := true, retSecret := true, memOutSecret := true }
  entry := 0
  blocks := [
    (0, {
      insts := [.const 2 0]
      term  := .brIf 0 1 2
    }),
    (1, {
      insts := [.load 3 2 0, .alu 4 .add 1 3]
      term  := .ret 4
    }),
    (2, {
      insts := [.load 3 2 0, .alu 4 .xor 1 3]
      term  := .ret 4
    })
  ]
  blockInv := fun b =>
    if b == 0 then ⟨[1], true⟩ else ⟨[1], true⟩
}

def posEntryFn : IrFunc := {
  params := [0, 1]
  sig := { paramSecret := [false, true], memInSecret := false, retSecret := true, memOutSecret := true }
  entry := 0
  blocks := [
    (0, {
      insts := [
        .store 0 1 0,
        .load 2 0 0,
        .const 3 1,
        .select 4 2 1 3,
        .callDirect 5 1 [0, 4]
      ]
      term := .ret 5
    })
  ]
  blockInv := singleBlkInv ⟨[1], false⟩
}

def posCallGraph : CallGraph := {
  funcs := [(0, posEntryFn), (1, posHelperFn)]
}

/-- Positive witness is accepted by `irCheckCryptoSafe`. -/
theorem pos_witness_accepted : irCheckCryptoSafe posCallGraph = true := by
  decide

/-- Positive witness produces bit-identical memory-address and call/branch traces for any two secrets. -/
theorem pos_witness_traces_identical (fuel : Nat) (pubBase sec1 sec2 : Word) (mem : Mem) (ro : Rodata) :
    let r1 := evalCall posCallGraph fuel 0 [pubBase, sec1] mem ro
    let r2 := evalCall posCallGraph fuel 0 [pubBase, sec2] mem ro
    r1.trace = r2.trace ∧
    memAddrTrace r1.trace = memAddrTrace r2.trace ∧
    cfTrace r1.trace = cfTrace r2.trace := by
  have hArgs : ArgsLowEquiv posEntryFn.sig.paramSecret [pubBase, sec1] [pubBase, sec2] :=
    .cons (fun _ => rfl) (.cons (fun h => by cases h) .nil)
  have h := irCheckCryptoSafe_sound posCallGraph pos_witness_accepted fuel 0 posEntryFn rfl
    [pubBase, sec1] [pubBase, sec2] hArgs mem mem (fun _ => rfl) ro
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! --- Negative Control 1 (S18a): Secret-Indexed Memory Load --- -/

def negSecLoadAddrFn : IrFunc := {
  params := [0, 1]
  sig := { paramSecret := [false, true], memInSecret := false, retSecret := true, memOutSecret := false }
  entry := 0
  blocks := [
    (0, {
      insts := [.const 2 3, .shift 3 true 1 2, .alu 4 .add 0 3, .load 5 4 0]
      term  := .ret 5
    })
  ]
  blockInv := singleBlkInv ⟨[1], false⟩
}

def negSecLoadAddrCg : CallGraph := { funcs := [(0, negSecLoadAddrFn)] }

theorem neg_s18a_1_secret_load_addr_rejected : irCheckCryptoSafe negSecLoadAddrCg = false := by
  decide

theorem neg_s18a_1_secret_load_addr_diverges :
    memAddrTrace (evalCall negSecLoadAddrCg 4 0 [100, 1] (fun _ => 0) (fun _ _ => 0)).trace ≠
    memAddrTrace (evalCall negSecLoadAddrCg 4 0 [100, 2] (fun _ => 0) (fun _ _ => 0)).trace := by
  decide

/-! --- Negative Control 2 (S18a): Secret-Indexed Memory Store --- -/

def negSecStoreAddrFn : IrFunc := {
  params := [0, 1]
  sig := { paramSecret := [false, true], memInSecret := false, retSecret := false, memOutSecret := true }
  entry := 0
  blocks := [
    (0, {
      insts := [.alu 2 .add 0 1, .store 2 0 0]
      term  := .ret 0
    })
  ]
  blockInv := singleBlkInv ⟨[1], false⟩
}

def negSecStoreAddrCg : CallGraph := { funcs := [(0, negSecStoreAddrFn)] }

theorem neg_s18a_2_secret_store_addr_rejected : irCheckCryptoSafe negSecStoreAddrCg = false := by
  decide

theorem neg_s18a_2_secret_store_addr_diverges :
    memAddrTrace (evalCall negSecStoreAddrCg 4 0 [100, 1] (fun _ => 0) (fun _ _ => 0)).trace ≠
    memAddrTrace (evalCall negSecStoreAddrCg 4 0 [100, 2] (fun _ => 0) (fun _ _ => 0)).trace := by
  decide

/-! --- Negative Control 3 (S18a): Secret Stored to Public Addr, Loaded Back, Used as Addr --- -/

def negSecThroughMemFn : IrFunc := {
  params := [0, 1]
  sig := { paramSecret := [false, true], memInSecret := false, retSecret := true, memOutSecret := true }
  entry := 0
  blocks := [
    (0, {
      insts := [.store 0 1 0, .load 2 0 0, .load 3 2 0]
      term  := .ret 3
    })
  ]
  blockInv := singleBlkInv ⟨[1], false⟩
}

def negSecThroughMemCg : CallGraph := { funcs := [(0, negSecThroughMemFn)] }

theorem neg_s18a_3_secret_through_mem_rejected : irCheckCryptoSafe negSecThroughMemCg = false := by
  decide

theorem neg_s18a_3_secret_through_mem_diverges :
    memAddrTrace (evalCall negSecThroughMemCg 4 0 [100, 10] (fun _ => 0) (fun _ _ => 0)).trace ≠
    memAddrTrace (evalCall negSecThroughMemCg 4 0 [100, 20] (fun _ => 0) (fun _ _ => 0)).trace := by
  decide

/-! --- Negative Control 4 (S18a): Secret-Indexed Rodata LUT Load --- -/

def negSecLutFn : IrFunc := {
  params := [0]
  sig := { paramSecret := [true], memInSecret := false, retSecret := true, memOutSecret := false }
  entry := 0
  blocks := [
    (0, {
      insts := [.lutLoad 1 0 0]
      term  := .ret 1
    })
  ]
  blockInv := singleBlkInv ⟨[0], false⟩
}

def negSecLutCg : CallGraph := { funcs := [(0, negSecLutFn)] }

theorem neg_s18a_4_secret_lut_rejected : irCheckCryptoSafe negSecLutCg = false := by
  decide

theorem neg_s18a_4_secret_lut_diverges :
    memAddrTrace (evalCall negSecLutCg 4 0 [3] (fun _ => 0) (fun _ _ => 0)).trace ≠
    memAddrTrace (evalCall negSecLutCg 4 0 [7] (fun _ => 0) (fun _ _ => 0)).trace := by
  decide

/-! --- Negative Control 5 (S18b): Cross-Function Direct Call Dropping Secret Param Taint --- -/

def negCalleePubParamFn : IrFunc := {
  params := [0]
  sig := { paramSecret := [false], memInSecret := false, retSecret := false, memOutSecret := false }
  entry := 0
  blocks := [
    (0, { insts := [], term := .brIf 0 1 2 }),
    (1, { insts := [.const 1 11], term := .ret 1 }),
    (2, { insts := [.const 1 22], term := .ret 1 })
  ]
  blockInv := singleBlkInv ⟨[], false⟩
}

def negCallerDirectUnpropFn : IrFunc := {
  params := [0]
  sig := { paramSecret := [true], memInSecret := false, retSecret := true, memOutSecret := false }
  entry := 0
  blocks := [
    (0, { insts := [.callDirect 1 1 [0]], term := .ret 1 })
  ]
  blockInv := singleBlkInv ⟨[0], false⟩
}

def negDirectCallCg : CallGraph := {
  funcs := [(0, negCallerDirectUnpropFn), (1, negCalleePubParamFn)]
}

theorem neg_s18b_1_direct_call_secret_arg_rejected : irCheckCryptoSafe negDirectCallCg = false := by
  decide

theorem neg_s18b_1_direct_call_secret_arg_cf_diverges :
    cfTrace (evalCall negDirectCallCg 8 0 [0] (fun _ => 0) (fun _ _ => 0)).trace ≠
    cfTrace (evalCall negDirectCallCg 8 0 [1] (fun _ => 0) (fun _ _ => 0)).trace := by
  decide

/-! --- Negative Control 6 (S18b): Cross-Function Direct Call Dropping Memory Secret Taint --- -/

def negCalleePubMemFn : IrFunc := {
  params := [0]
  sig := { paramSecret := [false], memInSecret := false, retSecret := false, memOutSecret := false }
  entry := 0
  blocks := [
    (0, { insts := [.load 1 0 0, .load 2 1 0], term := .ret 2 })
  ]
  blockInv := singleBlkInv ⟨[], false⟩
}

def negCallerMemLeakFn : IrFunc := {
  params := [0, 1]
  sig := { paramSecret := [false, true], memInSecret := false, retSecret := true, memOutSecret := true }
  entry := 0
  blocks := [
    (0, { insts := [.store 0 1 0, .callDirect 2 1 [0]], term := .ret 2 })
  ]
  blockInv := singleBlkInv ⟨[1], false⟩
}

def negDirectCallMemCg : CallGraph := {
  funcs := [(0, negCallerMemLeakFn), (1, negCalleePubMemFn)]
}

theorem neg_s18b_2_direct_call_secret_mem_rejected : irCheckCryptoSafe negDirectCallMemCg = false := by
  decide

theorem neg_s18b_2_direct_call_secret_mem_addr_diverges :
    memAddrTrace (evalCall negDirectCallMemCg 8 0 [100, 10] (fun _ => 0) (fun _ _ => 0)).trace ≠
    memAddrTrace (evalCall negDirectCallMemCg 8 0 [100, 20] (fun _ => 0) (fun _ _ => 0)).trace := by
  decide

/-! --- Negative Control 7 (S18b): Cross-Function Tail Call Dropping Secret Param Taint --- -/

def negCallerTailUnpropFn : IrFunc := {
  params := [0]
  sig := { paramSecret := [true], memInSecret := false, retSecret := true, memOutSecret := false }
  entry := 0
  blocks := [
    (0, { insts := [], term := .tailCall 1 [0] })
  ]
  blockInv := singleBlkInv ⟨[0], false⟩
}

def negTailCallCg : CallGraph := {
  funcs := [(0, negCallerTailUnpropFn), (1, negCalleePubParamFn)]
}

theorem neg_s18b_3_tail_call_secret_arg_rejected : irCheckCryptoSafe negTailCallCg = false := by
  decide

theorem neg_s18b_3_tail_call_secret_arg_cf_diverges :
    cfTrace (evalCall negTailCallCg 8 0 [0] (fun _ => 0) (fun _ _ => 0)).trace ≠
    cfTrace (evalCall negTailCallCg 8 0 [1] (fun _ => 0) (fun _ _ => 0)).trace := by
  decide

end ConcreteWitnesses

/-! ============================================================================
    Axiom Audits (`#print axioms` on every main theorem)
    ============================================================================ -/

#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.irCheckCryptoSafe_sound
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.irCheckCryptoSafe_memAddrTrace_eq
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.irCheckCryptoSafe_cfTrace_eq
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.pos_witness_accepted
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.pos_witness_traces_identical
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18a_1_secret_load_addr_rejected
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18a_1_secret_load_addr_diverges
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18a_2_secret_store_addr_rejected
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18a_2_secret_store_addr_diverges
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18a_3_secret_through_mem_rejected
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18a_3_secret_through_mem_diverges
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18a_4_secret_lut_rejected
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18a_4_secret_lut_diverges
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18b_1_direct_call_secret_arg_rejected
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18b_1_direct_call_secret_arg_cf_diverges
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18b_2_direct_call_secret_mem_rejected
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18b_2_direct_call_secret_mem_addr_diverges
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18b_3_tail_call_secret_arg_rejected
#print axioms ZedVerify.CryptoSafeSecretMemAddrSound.neg_s18b_3_tail_call_secret_arg_cf_diverges

end ZedVerify.CryptoSafeSecretMemAddrSound
