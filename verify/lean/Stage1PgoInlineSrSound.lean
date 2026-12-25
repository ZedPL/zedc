/-
  Wave 39 — Stage 1 Bounded Hot-Leaf Inlining & Constant-Stride Running-Pointer
  Strength Reduction Soundness (`w39_lean_pgo_inline_sr_sound`).

  Models:
  1. `zed/selfhost/stage1_driver/ir_opt_pgo_inline.zed` &
     `zed/selfhost/stage1_driver/ir_opt_v11_hot_leaf_inline.zed`:
     - Acyclic bounded hot-leaf function inlining with fail-closed PGO/leaf eligibility
       (`@cryptosafe` caller/callee isolation, strict topological acyclicity, leaf-op
       filtering excluding calls and `IR[#wipe]`, per-callee op cap `MAX_LEAF_OPS = 28`,
       and per-caller growth cap `MAX_CALLER_GROWTH = 128`).
     - Proves `@cryptosafe` isolation, termination & caller size bound, SSA dominance
       preservation under fresh vreg renaming, and exact functional + heap-memory
       equivalence for single-site and iterated loop inlining.
  2. `zed/selfhost/stage1_driver/ir_opt_iv_sr.zed` &
     `zed/selfhost/stage1_driver/ir_opt_v3_ivsr_slp_ext.zed`:
     - Constant-stride affine induction variable strength reduction
       `ptr_k = base + (k * stride + off) * 8`.
     - Proves the running-pointer induction invariant
       `ptr_k = ptr_0 + k * (stride * 8)` and exact equivalence with the affine formula
       over both unbounded `Int` (including generalized `initIV`, `ivStep`, shifts, and
       negative/descending strides) and 64-bit modular `BitVec 64` machine addresses.
     - Proves exact loop-level memory and scalar-accumulator equivalence across all `N`
       iterations under loop-invariance of `(base, stride, off)`, plus `@cryptosafe` skip.
  3. Combined Pipeline Master Theorem:
     - Composes bounded hot-leaf inlining followed by constant-stride running-pointer
       strength reduction, proving end-to-end exact memory & return-value equivalence.
  4. Constructive Negative-Control Counterexamples:
     - Proves concretely what breaks when each guard is omitted: `@cryptosafe` boundary
       violation, unbounded recursive growth, SSA vreg collision & wrong return value,
       loop-variant stride memory corruption, and missing `* 8` word-scale step corruption.

  Standalone zero-trust Lean 4.36 proof (zero imports, zero custom axioms, completely mechanized).
-/

namespace ZedVerify.Stage1PgoInlineSrSound

/-! ============================================================================
    PART 1: ACYCLIC BOUNDED HOT-LEAF / PGO FUNCTION INLINING
    ============================================================================ -/

/-- Function identifier in a Low-ZIR workspace. -/
abbrev FnId := Nat

/-- SSA virtual register identifier (indexed sequentially by instruction slot). -/
abbrev VReg := Nat

/-- Flat byte-addressed 64-bit word heap memory. -/
abbrev HeapMem := Int → Int

/-- SSA register file mapping virtual registers to 64-bit integer values. -/
abbrev VEnv := Nat → Int

/-- Word size in bytes (`8` bytes per `i64` element). -/
def WORD_BYTES : Int := 8

/-- Maximum leaf callee body length (`ir_opt_v11_hot_leaf_inline.zed`: `<= 28` ops). -/
def MAX_LEAF_OPS : Nat := 28

/-- Maximum caller instruction growth budget (`HLI_CFG[#max_caller_growth] = 128`). -/
def MAX_CALLER_GROWTH : Nat := 128

/-- Low-ZIR instruction opcodes modeled for hot-leaf inlining and pointer arithmetic. -/
inductive InstOp where
  | constI64 (imm : Int)
  | mov (src : Nat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | shl3 (a : Nat)
  | load64 (addr : Nat)
  | store64 (addr val : Nat)
  | call (callee : Nat) (args : List Nat)
  | wipe (addr : Nat)
  deriving DecidableEq, Repr

/-- A single SSA Low-ZIR instruction binding result register `dst`. -/
structure IrInst where
  dst : Nat
  op : InstOp
  deriving DecidableEq, Repr

/-- A single-block Low-ZIR function with `arity` parameters (`0 .. arity - 1`). -/
structure IrFunc where
  id : Nat
  isCryptoSafe : Bool
  arity : Nat
  body : List IrInst
  retReg : Nat
  deriving DecidableEq, Repr

/-- Workspace mapping function IDs to Low-ZIR function definitions. -/
abbrev Workspace := Nat → Option IrFunc

/-- Operands read by an instruction opcode. -/
def InstOp.uses : InstOp → List Nat
  | .constI64 _ => []
  | .mov s => [s]
  | .add a b => [a, b]
  | .sub a b => [a, b]
  | .mul a b => [a, b]
  | .shl3 a => [a]
  | .load64 a => [a]
  | .store64 a v => [a, v]
  | .call _ args => args
  | .wipe a => [a]

/-- Whether an instruction opcode is eligible inside a hot-leaf inlinee (no calls, no `IR[#wipe]`). -/
def InstOp.isLeafSafe : InstOp → Bool
  | .call _ _ => false
  | .wipe _ => false
  | _ => true

/-- Whether a function body is a pure/memory leaf (no nested calls and no `IR[#wipe]`). -/
def IrFunc.isLeaf (g : IrFunc) : Bool :=
  g.body.all (fun inst => inst.op.isLeafSafe)

/-- Strict SSA dominance in sequential Low-ZIR numbering: `defPos` strictly precedes `usePos`. -/
abbrev Dominates (defPos usePos : Nat) : Prop :=
  defPos < usePos

/-- Sequential SSA well-formedness for an instruction list starting at register slot `nextReg`:
    each instruction defines `dst = nextReg` and every operand strictly precedes `nextReg`. -/
def SsaBodyWF : Nat → List IrInst → Prop
  | _, [] => True
  | nextReg, inst :: rest =>
      inst.dst = nextReg ∧
      (∀ r ∈ inst.op.uses, Dominates r nextReg) ∧
      SsaBodyWF (nextReg + 1) rest

/-- Full SSA well-formedness for a Low-ZIR function. -/
def IrFunc.ssaWF (f : IrFunc) : Prop :=
  SsaBodyWF f.arity f.body ∧ Dominates f.retReg (f.arity + f.body.length)

/-- PGO callsite execution-heat tier (`ir_opt_pgo_inline.zed`: `CallsiteTier`). -/
inductive CallsiteTier where
  | hot
  | warm
  | cold
  deriving DecidableEq, Repr

/-- Fail-closed PGO/leaf inline decision (`ir_opt_pgo_inline.zed`: `InlineDecision`). -/
inductive InlineDecision where
  | inline
  | denyCryptoSafe
  | denyRecursive
  | denyColdCallsite
  | denyBudget
  | denyCalleeUnsupported
  deriving DecidableEq, Repr

/-- Acyclicity predicate on a workspace call graph witnessed by a strict topological ranking. -/
def AcyclicCallGraph (ws : Workspace) (topoLevel : Nat → Nat) : Prop :=
  ∀ fid f inst cid args,
    ws fid = some f →
    inst ∈ f.body →
    inst.op = .call cid args →
    topoLevel cid < topoLevel fid

/-- Fail-closed eligibility check combining `@cryptosafe` isolation, topological acyclicity,
    PGO cold-callsite rejection, leaf-op safety, arity match, and bounded size budgets. -/
def decideInline
    (caller callee : IrFunc)
    (topoLevel : Nat → Nat)
    (tier : CallsiteTier)
    (usedGrowth : Nat)
    (argCount : Nat) : InlineDecision :=
  if caller.isCryptoSafe || callee.isCryptoSafe then
    .denyCryptoSafe
  else if caller.id == callee.id || !(topoLevel callee.id < topoLevel caller.id) then
    .denyRecursive
  else if tier == .cold then
    .denyColdCallsite
  else if !callee.isLeaf || argCount != callee.arity then
    .denyCalleeUnsupported
  else if callee.body.length > MAX_LEAF_OPS || usedGrowth + callee.body.length > MAX_CALLER_GROWTH then
    .denyBudget
  else
    .inline

/-- Map a single callee register into the caller's SSA namespace at callsite `callDst`:
    parameters `r < calleeArity` map to the callsite's actual arguments `callArgs`, while
    callee-defined registers `r ≥ calleeArity` shift freshly to `callDst + (r - calleeArity)`. -/
def mapCalleeReg (calleeArity callDst : Nat) (callArgs : List Nat) (r : Nat) : Nat :=
  if r < calleeArity then
    callArgs.getD r 0
  else
    callDst + (r - calleeArity)

/-- Map a caller suffix register after inserting `delta` instructions at `callDst`. -/
def shiftSuffixReg (callDst delta : Nat) (r : Nat) : Nat :=
  if r < callDst then r else r + delta

/-- Apply a register remapping to all operands of an instruction opcode. -/
def InstOp.mapRegs (fn : Nat → Nat) : InstOp → InstOp
  | .constI64 imm => .constI64 imm
  | .mov s => .mov (fn s)
  | .add a b => .add (fn a) (fn b)
  | .sub a b => .sub (fn a) (fn b)
  | .mul a b => .mul (fn a) (fn b)
  | .shl3 a => .shl3 (fn a)
  | .load64 a => .load64 (fn a)
  | .store64 a v => .store64 (fn a) (fn v)
  | .call cid args => .call cid (args.map fn)
  | .wipe a => .wipe (fn a)

/-- Rename every instruction in a callee body into fresh caller slots starting at `callDst`. -/
def renameCalleeBody (calleeArity callDst : Nat) (callArgs : List Nat) : List IrInst → List IrInst
  | [] => []
  | inst :: rest =>
      let fn := mapCalleeReg calleeArity callDst callArgs
      { dst := callDst + (inst.dst - calleeArity), op := inst.op.mapRegs fn } ::
        renameCalleeBody calleeArity callDst callArgs rest

/-- Shift every instruction in the caller's post-callsite suffix by `+ delta`. -/
def shiftSuffixBody (callDst delta : Nat) : List IrInst → List IrInst
  | [] => []
  | inst :: rest =>
      let fn := shiftSuffixReg callDst delta
      { dst := inst.dst + delta, op := inst.op.mapRegs fn } ::
        shiftSuffixBody callDst delta rest

/-- Splice a leaf `callee` into `caller` at callsite `pre ++ [⟨callDst, .call callee.id callArgs⟩] ++ suf`,
    inserting `callee.body.length` renamed callee instructions plus a result-binding `mov` at `callDst + L`. -/
def spliceInlineBody
    (pre suf : List IrInst)
    (callDst : Nat)
    (callArgs : List Nat)
    (callee : IrFunc) : List IrInst :=
  let L := callee.body.length
  let renamed := renameCalleeBody callee.arity callDst callArgs callee.body
  let retBind : IrInst := { dst := callDst + L, op := .mov (mapCalleeReg callee.arity callDst callArgs callee.retReg) }
  let shiftedSuf := shiftSuffixBody callDst L suf
  pre ++ renamed ++ [retBind] ++ shiftedSuf

/-- Full function-level inline splice at `pre ++ [callInst] ++ suf`. -/
def spliceInlineFunc
    (caller : IrFunc)
    (pre suf : List IrInst)
    (callDst : Nat)
    (callArgs : List Nat)
    (callee : IrFunc) : IrFunc :=
  let L := callee.body.length
  { id := caller.id
    isCryptoSafe := caller.isCryptoSafe
    arity := caller.arity
    body := spliceInlineBody pre suf callDst callArgs callee
    retReg := shiftSuffixReg callDst L caller.retReg }

/-- Guarded inline transformation: returns `caller` unchanged whenever `decideInline ≠ .inline`. -/
def guardedInlineAt
    (caller callee : IrFunc)
    (pre suf : List IrInst)
    (callDst : Nat)
    (callArgs : List Nat)
    (topoLevel : Nat → Nat)
    (tier : CallsiteTier)
    (usedGrowth : Nat) : IrFunc × Nat :=
  match decideInline caller callee topoLevel tier usedGrowth callArgs.length with
  | .inline =>
      (spliceInlineFunc caller pre suf callDst callArgs callee, usedGrowth + callee.body.length)
  | _ =>
      (caller, usedGrowth)

/-! --- Dynamic Semantics of Low-ZIR Functions --- -/

/-- Update a single register in `env`. -/
def envSet (env : VEnv) (r : Nat) (v : Int) : VEnv :=
  fun x => if x == r then v else env x

/-- Update a single 64-bit word slot in `mem`. -/
def memSet (mem : HeapMem) (addr val : Int) : HeapMem :=
  fun a => if a == addr then val else mem a

/-- Evaluate a single non-call instruction opcode against `(env, mem)`. -/
def evalSimpleOp (op : InstOp) (env : VEnv) (mem : HeapMem) : Int × HeapMem :=
  match op with
  | .constI64 imm => (imm, mem)
  | .mov s => (env s, mem)
  | .add a b => (env a + env b, mem)
  | .sub a b => (env a - env b, mem)
  | .mul a b => (env a * env b, mem)
  | .shl3 a => (env a * WORD_BYTES, mem)
  | .load64 a => (mem (env a), mem)
  | .store64 a v => (env v, memSet mem (env a) (env v))
  | .call _ _ => (0, mem)
  | .wipe a => (0, memSet mem (env a) 0)

/-- Construct an initial parameter environment from a list of concrete argument values. -/
def initArgEnv (args : List Int) : VEnv :=
  fun r => args.getD r 0

/-- Fuel-bounded big-step operational semantics for an instruction list in workspace `ws`. -/
def evalInsts (ws : Workspace) : Nat → List IrInst → VEnv → HeapMem → VEnv × HeapMem
  | _, [], env, mem => (env, mem)
  | fuel, inst :: rest, env, mem =>
      match inst.op with
      | .call cid args =>
          match fuel with
          | 0 => evalInsts ws 0 rest (envSet env inst.dst 0) mem
          | f + 1 =>
              match ws cid with
              | none => evalInsts ws (f + 1) rest (envSet env inst.dst 0) mem
              | some callee =>
                  let argVals := args.map env
                  let (cEnv, cMem) := evalInsts ws f callee.body (initArgEnv argVals) mem
                  let retVal := cEnv callee.retReg
                  evalInsts ws (f + 1) rest (envSet env inst.dst retVal) cMem
      | op =>
          let (v, mem') := evalSimpleOp op env mem
          evalInsts ws fuel rest (envSet env inst.dst v) mem'

/-- Evaluate a Low-ZIR function on concrete arguments and initial heap memory. -/
def evalFunc (ws : Workspace) (fuel : Nat) (f : IrFunc) (args : List Int) (mem : HeapMem) :
    Int × HeapMem :=
  let (env', mem') := evalInsts ws fuel f.body (initArgEnv args) mem
  (env' f.retReg, mem')

/-! --- Part 1 Helper Lemmas --- -/

theorem envSet_same (env : VEnv) (r : Nat) (v : Int) :
    envSet env r v r = v := by
  simp [envSet]

theorem envSet_ne (env : VEnv) (r x : Nat) (v : Int) (h : x ≠ r) :
    envSet env r v x = env x := by
  have hbeq : (x == r) = false := beq_false_of_ne h
  simp [envSet, hbeq]

theorem memSet_same (mem : HeapMem) (a v : Int) :
    memSet mem a v a = v := by
  simp [memSet]

theorem memSet_ne (mem : HeapMem) (a b v : Int) (h : b ≠ a) :
    memSet mem a v b = mem b := by
  have hbeq : (b == a) = false := beq_false_of_ne h
  simp [memSet, hbeq]

theorem uses_mapRegs (fn : Nat → Nat) (op : InstOp) :
    (op.mapRegs fn).uses = op.uses.map fn := by
  cases op <;> simp [InstOp.mapRegs, InstOp.uses]

theorem renameCalleeBody_length (calleeArity callDst : Nat) (callArgs : List Nat) (xs : List IrInst) :
    (renameCalleeBody calleeArity callDst callArgs xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [renameCalleeBody, ih]

theorem shiftSuffixBody_length (callDst delta : Nat) (xs : List IrInst) :
    (shiftSuffixBody callDst delta xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [shiftSuffixBody, ih]

theorem spliceInlineBody_length (pre suf : List IrInst) (callDst : Nat) (callArgs : List Nat)
    (callee : IrFunc) :
    (spliceInlineBody pre suf callDst callArgs callee).length =
      pre.length + callee.body.length + 1 + suf.length := by
  simp only [spliceInlineBody, List.length_append, List.length_singleton,
    renameCalleeBody_length, shiftSuffixBody_length]

theorem ssaBodyWF_append (n : Nat) (xs ys : List IrInst) :
    SsaBodyWF n (xs ++ ys) ↔ SsaBodyWF n xs ∧ SsaBodyWF (n + xs.length) ys := by
  induction xs generalizing n with
  | nil =>
      simp [SsaBodyWF]
  | cons x xs ih =>
      simp only [List.cons_append, SsaBodyWF, List.length_cons, ih]
      have hEq : n + 1 + xs.length = n + (xs.length + 1) := by omega
      rw [hEq]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩,
             fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem ssaBodyWF_renameCallee
    (calleeArity callDst : Nat) (callArgs : List Nat)
    (hArgs : ∀ a ∈ callArgs, Dominates a callDst)
    (hArgsLen : callArgs.length = calleeArity)
    (offset : Nat) (xs : List IrInst)
    (hWF : SsaBodyWF (calleeArity + offset) xs) :
    SsaBodyWF (callDst + offset) (renameCalleeBody calleeArity callDst callArgs xs) := by
  induction xs generalizing offset with
  | nil =>
      simp [renameCalleeBody, SsaBodyWF]
  | cons inst rest ih =>
      simp only [SsaBodyWF] at hWF
      rcases hWF with ⟨hDst, hUses, hRest⟩
      simp only [renameCalleeBody, SsaBodyWF]
      refine ⟨?_, ?_, ?_⟩
      · rw [hDst, Nat.add_sub_cancel_left]
      · intro r hr
        rw [uses_mapRegs, List.mem_map] at hr
        rcases hr with ⟨orig, hOrigMem, rfl⟩
        have hOrigDom : orig < calleeArity + offset := hUses orig hOrigMem
        unfold mapCalleeReg
        by_cases hlt : orig < calleeArity
        · simp only [hlt, ↓reduceIte]
          have hIdx : orig < callArgs.length := by omega
          have hMem : callArgs.getD orig 0 ∈ callArgs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]
            simp [List.getElem_mem]
          have hDom : callArgs.getD orig 0 < callDst := hArgs _ hMem
          omega
        · simp only [hlt, ↓reduceIte]
          omega
      · have hRest' : SsaBodyWF (calleeArity + (offset + 1)) rest := by
          have hEq : calleeArity + offset + 1 = calleeArity + (offset + 1) := by omega
          rwa [← hEq]
        have hGoal := ih (offset + 1) hRest'
        have hEq2 : callDst + offset + 1 = callDst + (offset + 1) := by omega
        rwa [hEq2]

theorem ssaBodyWF_shiftSuffix
    (callDst delta : Nat) (pos : Nat) (hPos : callDst ≤ pos) (xs : List IrInst)
    (hWF : SsaBodyWF pos xs) :
    SsaBodyWF (pos + delta) (shiftSuffixBody callDst delta xs) := by
  induction xs generalizing pos with
  | nil =>
      simp [shiftSuffixBody, SsaBodyWF]
  | cons inst rest ih =>
      simp only [SsaBodyWF] at hWF
      rcases hWF with ⟨hDst, hUses, hRest⟩
      simp only [shiftSuffixBody, SsaBodyWF]
      refine ⟨?_, ?_, ?_⟩
      · rw [hDst]
      · intro r hr
        rw [uses_mapRegs, List.mem_map] at hr
        rcases hr with ⟨orig, hOrigMem, rfl⟩
        have hOrigDom : orig < pos := hUses orig hOrigMem
        unfold shiftSuffixReg
        split <;> omega
      · have hGoal := ih (pos + 1) (by omega) hRest
        have hEq : pos + delta + 1 = pos + 1 + delta := by omega
        rwa [hEq]

/-! --- Part 1 Master Theorems --- -/

/-- **Master Theorem 1a (`cryptosafe_isolation_preserved`)**:
    Whenever either `caller` or `callee` carries `@cryptosafe`, `decideInline` strictly returns
    `.denyCryptoSafe` and `guardedInlineAt` leaves both the caller IR and growth budget unchanged. -/
theorem cryptosafe_isolation_preserved
    (caller callee : IrFunc) (pre suf : List IrInst) (callDst : Nat) (callArgs : List Nat)
    (topoLevel : Nat → Nat) (tier : CallsiteTier) (usedGrowth : Nat)
    (hCrypto : caller.isCryptoSafe = true ∨ callee.isCryptoSafe = true) :
    decideInline caller callee topoLevel tier usedGrowth callArgs.length = .denyCryptoSafe ∧
    guardedInlineAt caller callee pre suf callDst callArgs topoLevel tier usedGrowth =
      (caller, usedGrowth) := by
  have hOr : (caller.isCryptoSafe || callee.isCryptoSafe) = true := by
    cases hCrypto with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [decideInline, guardedInlineAt, hOr]

/-- **Master Theorem 1b (`inline_growth_bounded`)**:
    Every approved inline step strictly obeys the per-callee leaf cap `MAX_LEAF_OPS = 28` and
    the cumulative per-caller growth cap `MAX_CALLER_GROWTH = 128`, with exact body size
    `caller.body.length + callee.body.length`. -/
theorem inline_growth_bounded
    (caller callee : IrFunc) (pre suf : List IrInst) (callDst : Nat) (callArgs : List Nat)
    (topoLevel : Nat → Nat) (tier : CallsiteTier) (usedGrowth : Nat)
    (hBody : caller.body = pre ++ [{ dst := callDst, op := .call callee.id callArgs }] ++ suf)
    (hOk : decideInline caller callee topoLevel tier usedGrowth callArgs.length = .inline) :
    let (caller', used') :=
      guardedInlineAt caller callee pre suf callDst callArgs topoLevel tier usedGrowth
    callee.body.length ≤ MAX_LEAF_OPS ∧
    used' ≤ MAX_CALLER_GROWTH ∧
    caller'.body.length = caller.body.length + callee.body.length ∧
    topoLevel callee.id < topoLevel caller.id ∧
    caller.isCryptoSafe = false ∧
    callee.isCryptoSafe = false := by
  have hOkOrig := hOk
  unfold decideInline at hOk
  by_cases hC : (caller.isCryptoSafe || callee.isCryptoSafe) = true
  · simp [hC] at hOk
  · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hR : (caller.id == callee.id || !(topoLevel callee.id < topoLevel caller.id)) = true
    · simp [hR] at hOk
    · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hT : (tier == .cold) = true
      · simp [hT] at hOk
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hU : (!callee.isLeaf || callArgs.length != callee.arity) = true
        · simp [hU] at hOk
        · simp only [hU, Bool.false_eq_true, ↓reduceIte] at hOk
          by_cases hB : (callee.body.length > MAX_LEAF_OPS ||
              usedGrowth + callee.body.length > MAX_CALLER_GROWTH) = true
          · simp [hB] at hOk
          · simp only [Bool.or_eq_true, not_or] at hC hR hB
            simp only [guardedInlineAt, hOkOrig, spliceInlineFunc, spliceInlineBody_length]
            have hOrigLen : caller.body.length = pre.length + 1 + suf.length := by
              rw [hBody]
              simp only [List.length_append, List.length_singleton]
            have hTopo : topoLevel callee.id < topoLevel caller.id := by
              have h2 := hR.2
              simp at h2
              exact h2
            have hLeafCap : callee.body.length ≤ MAX_LEAF_OPS := by
              have h1 := hB.1
              simp at h1
              exact h1
            have hGrowCap : usedGrowth + callee.body.length ≤ MAX_CALLER_GROWTH := by
              have h2 := hB.2
              simp at h2
              exact h2
            refine ⟨hLeafCap, hGrowCap, ?_, hTopo,
              Bool.eq_false_iff.mpr hC.1, Bool.eq_false_iff.mpr hC.2⟩
            omega

/-- **Master Theorem 1c (`inline_preserves_ssa_dominance`)**:
    If both `caller` and `callee` satisfy SSA dominance (`ssaWF`) and the callsite passes
    `callArgs.length = callee.arity` arguments, then `spliceInlineFunc` preserves full SSA
    well-formedness and strict dominance of every operand and the return register. -/
theorem inline_preserves_ssa_dominance
    (caller callee : IrFunc) (pre suf : List IrInst) (callDst : Nat) (callArgs : List Nat)
    (hBody : caller.body = pre ++ [{ dst := callDst, op := .call callee.id callArgs }] ++ suf)
    (hCallerWF : caller.ssaWF)
    (hCalleeWF : callee.ssaWF)
    (hArity : callArgs.length = callee.arity) :
    (spliceInlineFunc caller pre suf callDst callArgs callee).ssaWF := by
  rcases hCallerWF with ⟨hCallerBodyWF, hCallerRetDom⟩
  rcases hCalleeWF with ⟨hCalleeBodyWF, hCalleeRetDom⟩
  rw [hBody] at hCallerBodyWF hCallerRetDom
  rw [ssaBodyWF_append] at hCallerBodyWF
  rcases hCallerBodyWF with ⟨hPreCallWF, hSufWF⟩
  rw [ssaBodyWF_append] at hPreCallWF
  rcases hPreCallWF with ⟨hPreWF, hCallInstWF⟩
  simp only [SsaBodyWF, InstOp.uses, List.length_append, List.length_singleton] at hCallInstWF hSufWF hCallerRetDom
  rcases hCallInstWF with ⟨hCallDstEq, hArgsDom, _⟩
  have hArgsDom' : ∀ a ∈ callArgs, Dominates a callDst := by
    intro a ha
    rw [hCallDstEq]
    exact hArgsDom a ha
  unfold IrFunc.ssaWF spliceInlineFunc spliceInlineBody
  refine ⟨?_, ?_⟩
  · -- Body SSA well-formedness
    rw [ssaBodyWF_append]
    refine ⟨?_, ?_⟩
    · rw [ssaBodyWF_append]
      refine ⟨?_, ?_⟩
      · rw [ssaBodyWF_append]
        refine ⟨hPreWF, ?_⟩
        have hCalleeWF0 : SsaBodyWF (callee.arity + 0) callee.body := by simpa using hCalleeBodyWF
        have hRen := ssaBodyWF_renameCallee callee.arity callDst callArgs hArgsDom' hArity 0 callee.body hCalleeWF0
        have hEq : caller.arity + pre.length = callDst + 0 := by rw [← hCallDstEq]; omega
        rwa [hEq]
      · simp only [List.length_append, renameCalleeBody_length, SsaBodyWF, InstOp.uses, List.mem_singleton]
        refine ⟨by rw [hCallDstEq]; omega, ?_, trivial⟩
        intro r hr
        subst hr
        unfold mapCalleeReg
        by_cases hlt : callee.retReg < callee.arity
        · simp only [hlt, ↓reduceIte]
          have hIdx : callee.retReg < callArgs.length := by omega
          have hMem : callArgs.getD callee.retReg 0 ∈ callArgs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]
            simp [List.getElem_mem]
          have hDom : callArgs.getD callee.retReg 0 < callDst := hArgsDom' _ hMem
          rw [hCallDstEq] at hDom
          omega
        · simp only [hlt, ↓reduceIte]
          rw [hCallDstEq]
          omega
    · simp only [List.length_append, renameCalleeBody_length, List.length_singleton]
      have hSufWF' : SsaBodyWF (callDst + 1) suf := by
        have hEq : caller.arity + (pre.length + 1) = callDst + 1 := by rw [hCallDstEq]; omega
        rwa [hEq] at hSufWF
      have hSh := ssaBodyWF_shiftSuffix callDst callee.body.length (callDst + 1) (by omega) suf hSufWF'
      have hEq2 : caller.arity + (pre.length + callee.body.length + 1) =
          callDst + 1 + callee.body.length := by rw [hCallDstEq]; omega
      rwa [hEq2]
  · -- Return register dominance
    simp only [List.length_append, renameCalleeBody_length, List.length_singleton, shiftSuffixBody_length]
    unfold shiftSuffixReg
    split <;> omega

/-! --- Part 1 Semantic Equivalence Lemmas & Master Theorem --- -/

theorem evalInsts_simple_cons
    (ws : Workspace) (fuel : Nat) (inst : IrInst) (rest : List IrInst) (env : VEnv) (mem : HeapMem)
    (hNotCall : ∀ cid args, inst.op ≠ .call cid args) :
    evalInsts ws fuel (inst :: rest) env mem =
      let (v, mem') := evalSimpleOp inst.op env mem
      evalInsts ws fuel rest (envSet env inst.dst v) mem' := by
  cases hOp : inst.op with
  | call cid args => exact absurd hOp (hNotCall cid args)
  | _ => simp [evalInsts, hOp]

theorem evalInsts_append (ws : Workspace) (fuel : Nat) (xs ys : List IrInst) (env : VEnv) (mem : HeapMem) :
    evalInsts ws fuel (xs ++ ys) env mem =
      let (env1, mem1) := evalInsts ws fuel xs env mem
      evalInsts ws fuel ys env1 mem1 := by
  induction xs generalizing env mem with
  | nil => simp [evalInsts]
  | cons inst rest ih =>
      cases hOp : inst.op with
      | call cid args =>
          cases fuel with
          | zero =>
              simp only [List.cons_append, evalInsts, hOp]
              exact ih _ _
          | succ f =>
              cases hWs : ws cid with
              | none =>
                  simp only [List.cons_append, evalInsts, hOp, hWs]
                  exact ih _ _
              | some callee =>
                  simp only [List.cons_append, evalInsts, hOp, hWs]
                  exact ih _ _
      | _ =>
          simp only [List.cons_append, evalInsts, hOp]
          exact ih _ _

theorem evalSimpleOp_congr (op : InstOp) (fn : Nat → Nat) (env1 env2 : VEnv) (mem : HeapMem)
    (hEq : ∀ r ∈ op.uses, env2 (fn r) = env1 r) :
    evalSimpleOp (op.mapRegs fn) env2 mem = evalSimpleOp op env1 mem := by
  cases op with
  | constI64 imm => rfl
  | mov s =>
      simp [InstOp.mapRegs, evalSimpleOp, hEq s (by simp [InstOp.uses])]
  | add a b =>
      simp [InstOp.mapRegs, evalSimpleOp,
        hEq a (by simp [InstOp.uses]), hEq b (by simp [InstOp.uses])]
  | sub a b =>
      simp [InstOp.mapRegs, evalSimpleOp,
        hEq a (by simp [InstOp.uses]), hEq b (by simp [InstOp.uses])]
  | mul a b =>
      simp [InstOp.mapRegs, evalSimpleOp,
        hEq a (by simp [InstOp.uses]), hEq b (by simp [InstOp.uses])]
  | shl3 a =>
      simp [InstOp.mapRegs, evalSimpleOp, hEq a (by simp [InstOp.uses])]
  | load64 a =>
      simp [InstOp.mapRegs, evalSimpleOp, hEq a (by simp [InstOp.uses])]
  | store64 a v =>
      simp [InstOp.mapRegs, evalSimpleOp,
        hEq a (by simp [InstOp.uses]), hEq v (by simp [InstOp.uses])]
  | call cid args => rfl
  | wipe a =>
      simp [InstOp.mapRegs, evalSimpleOp, hEq a (by simp [InstOp.uses])]

theorem mapRegs_ne_call (fn : Nat → Nat) (op : InstOp)
    (hNotCall : ∀ cid args, op ≠ .call cid args) :
    ∀ cid args, op.mapRegs fn ≠ .call cid args := by
  cases op with
  | call cid args => exact absurd rfl (hNotCall cid args)
  | _ => intro cid args h; cases h

theorem evalInsts_renameCallee_equiv
    (ws : Workspace) (fuel1 fuel2 : Nat)
    (calleeArity callDst : Nat) (callArgs : List Nat)
    (offset : Nat) (xs : List IrInst)
    (hLeaf : xs.all (fun inst => inst.op.isLeafSafe) = true)
    (hWF : SsaBodyWF (calleeArity + offset) xs)
    (envOrig envInl envCal : VEnv) (mem : HeapMem)
    (hPre : ∀ r, r < callDst → envInl r = envOrig r)
    (hCal : ∀ r, r < calleeArity + offset →
      envInl (mapCalleeReg calleeArity callDst callArgs r) = envCal r)
    (hArgsDom : ∀ a ∈ callArgs, a < callDst)
    (hArity : callArgs.length = calleeArity) :
    let (envInl', memInl') :=
      evalInsts ws fuel1 (renameCalleeBody calleeArity callDst callArgs xs) envInl mem
    let (envCal', memCal') := evalInsts ws fuel2 xs envCal mem
    memInl' = memCal' ∧
    (∀ r, r < callDst → envInl' r = envOrig r) ∧
    (∀ r, r < calleeArity + offset + xs.length →
      envInl' (mapCalleeReg calleeArity callDst callArgs r) = envCal' r) := by
  induction xs generalizing offset envInl envCal mem with
  | nil =>
      simp [renameCalleeBody, evalInsts]
      exact ⟨hPre, hCal⟩
  | cons inst rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hLeaf
      rcases hLeaf with ⟨hInstLeaf, hRestLeaf⟩
      simp only [SsaBodyWF] at hWF
      rcases hWF with ⟨hDst, hUses, hRestWF⟩
      have hNotCall : ∀ cid args, inst.op ≠ .call cid args := by
        intro cid args hEq
        rw [hEq] at hInstLeaf
        simp [InstOp.isLeafSafe] at hInstLeaf
      have hOpEq : evalSimpleOp (inst.op.mapRegs (mapCalleeReg calleeArity callDst callArgs)) envInl mem =
          evalSimpleOp inst.op envCal mem := by
        apply evalSimpleOp_congr
        intro r hr
        exact hCal r (hUses r hr)
      have hStepInl :
          evalInsts ws fuel1 (renameCalleeBody calleeArity callDst callArgs (inst :: rest)) envInl mem =
          evalInsts ws fuel1 (renameCalleeBody calleeArity callDst callArgs rest)
            (envSet envInl (callDst + (inst.dst - calleeArity))
              (evalSimpleOp inst.op envCal mem).1)
            (evalSimpleOp inst.op envCal mem).2 := by
        simp only [renameCalleeBody]
        rw [evalInsts_simple_cons ws fuel1 _ _ envInl mem
          (mapRegs_ne_call (mapCalleeReg calleeArity callDst callArgs) inst.op hNotCall)]
        rw [hOpEq]
      have hStepCal :
          evalInsts ws fuel2 (inst :: rest) envCal mem =
          evalInsts ws fuel2 rest
            (envSet envCal inst.dst (evalSimpleOp inst.op envCal mem).1)
            (evalSimpleOp inst.op envCal mem).2 :=
        evalInsts_simple_cons ws fuel2 inst rest envCal mem hNotCall
      rw [hStepInl, hStepCal]
      have hRestWF' : SsaBodyWF (calleeArity + (offset + 1)) rest := by
        have hEq : calleeArity + offset + 1 = calleeArity + (offset + 1) := by omega
        rwa [← hEq]
      have hPre' : ∀ r, r < callDst →
          envSet envInl (callDst + (inst.dst - calleeArity)) (evalSimpleOp inst.op envCal mem).1 r =
            envOrig r := by
        intro r hr
        have hNe : r ≠ callDst + (inst.dst - calleeArity) := by omega
        rw [envSet_ne _ _ _ _ hNe]
        exact hPre r hr
      have hCal' : ∀ r, r < calleeArity + (offset + 1) →
          envSet envInl (callDst + (inst.dst - calleeArity)) (evalSimpleOp inst.op envCal mem).1
            (mapCalleeReg calleeArity callDst callArgs r) =
          envSet envCal inst.dst (evalSimpleOp inst.op envCal mem).1 r := by
        intro r hr
        by_cases hEqR : r = inst.dst
        · subst hEqR
          have hNotLt : ¬(inst.dst < calleeArity) := by rw [hDst]; omega
          simp only [mapCalleeReg, hNotLt, ↓reduceIte, envSet_same]
        · rw [envSet_ne _ _ _ _ hEqR]
          have hMapNe : mapCalleeReg calleeArity callDst callArgs r ≠ callDst + (inst.dst - calleeArity) := by
            unfold mapCalleeReg
            by_cases hlt : r < calleeArity
            · simp only [hlt, ↓reduceIte]
              have hIdx : r < callArgs.length := by omega
              have hMem : callArgs.getD r 0 ∈ callArgs := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]
                simp [List.getElem_mem]
              have hDom := hArgsDom _ hMem
              omega
            · simp only [hlt, ↓reduceIte]
              rw [hDst] at hEqR ⊢
              omega
          rw [envSet_ne _ _ _ _ hMapNe]
          exact hCal r (by rw [hDst] at hEqR; omega)
      have hRes := ih (offset + 1) hRestLeaf hRestWF' _ _ (evalSimpleOp inst.op envCal mem).2 hPre' hCal'
      have hLenEq : calleeArity + (offset + 1) + rest.length =
          calleeArity + offset + (inst :: rest).length := by
        simp [List.length_cons]; omega
      rw [hLenEq] at hRes
      exact hRes

theorem evalInsts_shiftSuffix_equiv
    (ws : Workspace) (fuel : Nat) (callDst delta : Nat) (pos : Nat)
    (hPos : callDst < pos) (xs : List IrInst)
    (hWF : SsaBodyWF pos xs)
    (envOrig envInl : VEnv) (mem : HeapMem)
    (hEnv : ∀ r, r < pos → envInl (shiftSuffixReg callDst delta r) = envOrig r) :
    let (envInl', memInl') := evalInsts ws fuel (shiftSuffixBody callDst delta xs) envInl mem
    let (envOrig', memOrig') := evalInsts ws fuel xs envOrig mem
    memInl' = memOrig' ∧
    (∀ r, r < pos + xs.length → envInl' (shiftSuffixReg callDst delta r) = envOrig' r) := by
  induction xs generalizing pos envOrig envInl mem with
  | nil =>
      simp [shiftSuffixBody, evalInsts]
      exact hEnv
  | cons inst rest ih =>
      simp only [SsaBodyWF] at hWF
      rcases hWF with ⟨hDst, hUses, hRestWF⟩
      have hEnvNext : ∀ v, ∀ r, r < pos + 1 →
          envSet envInl (inst.dst + delta) v (shiftSuffixReg callDst delta r) =
            envSet envOrig inst.dst v r := by
        intro v r hr
        by_cases hEq : r = inst.dst
        · subst hEq
          have hNotLt : ¬(inst.dst < callDst) := by rw [hDst]; omega
          simp only [shiftSuffixReg, hNotLt, ↓reduceIte, envSet_same]
        · rw [envSet_ne _ _ _ _ hEq]
          have hShNe : shiftSuffixReg callDst delta r ≠ inst.dst + delta := by
            unfold shiftSuffixReg
            rw [hDst] at hEq ⊢
            split <;> omega
          rw [envSet_ne _ _ _ _ hShNe]
          exact hEnv r (by rw [hDst] at hEq; omega)
      by_cases hIsCall : ∃ cid args, inst.op = .call cid args
      · rcases hIsCall with ⟨cid, args, hOp⟩
        simp only [shiftSuffixBody, evalInsts, InstOp.mapRegs, hOp]
        have hArgsEq : (args.map (shiftSuffixReg callDst delta)).map envInl = args.map envOrig := by
          rw [List.map_map]
          apply List.map_congr_left
          intro a ha
          exact hEnv a (hUses a (by simp [hOp, InstOp.uses, ha]))
        cases fuel with
        | zero =>
            have hRes := ih (pos + 1) (by omega) hRestWF _ _ mem (hEnvNext 0)
            have hLenEq : pos + 1 + rest.length = pos + (inst :: rest).length := by
              simp [List.length_cons]; omega
            rwa [hLenEq] at hRes
        | succ f =>
            cases hWs : ws cid with
            | none =>
                have hRes := ih (pos + 1) (by omega) hRestWF _ _ mem (hEnvNext 0)
                have hLenEq : pos + 1 + rest.length = pos + (inst :: rest).length := by
                  simp [List.length_cons]; omega
                rwa [hLenEq] at hRes
            | some callee =>
                simp only [hArgsEq]
                let cRes := evalInsts ws f callee.body (initArgEnv (args.map envOrig)) mem
                have hRes := ih (pos + 1) (by omega) hRestWF
                  (envSet envOrig inst.dst (cRes.1 callee.retReg))
                  (envSet envInl (inst.dst + delta) (cRes.1 callee.retReg))
                  cRes.2 (hEnvNext (cRes.1 callee.retReg))
                have hLenEq : pos + 1 + rest.length = pos + (inst :: rest).length := by
                  simp [List.length_cons]; omega
                rwa [hLenEq] at hRes
      · have hNotCall : ∀ cid args, inst.op ≠ .call cid args := by
          intro cid args hEq
          exact hIsCall ⟨cid, args, hEq⟩
        have hOpEq : evalSimpleOp (inst.op.mapRegs (shiftSuffixReg callDst delta)) envInl mem =
            evalSimpleOp inst.op envOrig mem := by
          apply evalSimpleOp_congr
          intro r hr
          exact hEnv r (hUses r hr)
        simp only [shiftSuffixBody]
        rw [evalInsts_simple_cons ws fuel _ _ envInl mem
          (mapRegs_ne_call (shiftSuffixReg callDst delta) inst.op hNotCall)]
        rw [evalInsts_simple_cons ws fuel inst rest envOrig mem hNotCall]
        rw [hOpEq]
        have hRes := ih (pos + 1) (by omega) hRestWF
          (envSet envOrig inst.dst (evalSimpleOp inst.op envOrig mem).1)
          (envSet envInl (inst.dst + delta) (evalSimpleOp inst.op envOrig mem).1)
          (evalSimpleOp inst.op envOrig mem).2
          (hEnvNext (evalSimpleOp inst.op envOrig mem).1)
        have hLenEq : pos + 1 + rest.length = pos + (inst :: rest).length := by
          simp [List.length_cons]; omega
        rwa [hLenEq] at hRes

/-- **Master Theorem 1d (`inline_semantic_equivalence`)**:
    Inlining an eligible leaf `callee` into `caller` at `callDst` produces the **exact same
    return value and exact same final heap memory** as executing the original `caller` with a
    direct call to `callee`, for all arguments `args` and initial heap memory `mem0`. -/
theorem inline_semantic_equivalence
    (ws : Workspace) (fuel : Nat)
    (caller callee : IrFunc) (pre suf : List IrInst) (callDst : Nat) (callArgs : List Nat)
    (hWs : ws callee.id = some callee)
    (hBody : caller.body = pre ++ [{ dst := callDst, op := .call callee.id callArgs }] ++ suf)
    (hCallerWF : caller.ssaWF)
    (hCalleeWF : callee.ssaWF)
    (hLeaf : callee.isLeaf = true)
    (hArity : callArgs.length = callee.arity)
    (args : List Int) (mem0 : HeapMem) :
    evalFunc ws (fuel + 1) (spliceInlineFunc caller pre suf callDst callArgs callee) args mem0 =
      evalFunc ws (fuel + 1) caller args mem0 := by
  rcases hCallerWF with ⟨hCallerBodyWF, hCallerRetDom⟩
  rcases hCalleeWF with ⟨hCalleeBodyWF, hCalleeRetDom⟩
  rw [hBody] at hCallerBodyWF hCallerRetDom
  rw [ssaBodyWF_append] at hCallerBodyWF
  rcases hCallerBodyWF with ⟨hPreCallWF, hSufWF⟩
  rw [ssaBodyWF_append] at hPreCallWF
  rcases hPreCallWF with ⟨hPreWF, hCallInstWF⟩
  simp only [SsaBodyWF, InstOp.uses, List.length_append, List.length_singleton] at hCallInstWF hSufWF hCallerRetDom
  rcases hCallInstWF with ⟨hCallDstEq, hArgsDom, _⟩
  have hArgsDom' : ∀ a ∈ callArgs, a < callDst := by
    intro a ha
    have hD : a < caller.arity + pre.length := hArgsDom a ha
    rw [hCallDstEq]
    exact hD
  unfold evalFunc spliceInlineFunc spliceInlineBody
  rw [hBody]
  simp only [evalInsts_append]
  cases hPre : evalInsts ws (fuel + 1) pre (initArgEnv args) mem0 with
  | mk env1 mem1 =>
    simp only
    -- Evaluate renamed callee vs direct call to callee
    have hCalInit : ∀ r, r < callee.arity + 0 →
        env1 (mapCalleeReg callee.arity callDst callArgs r) =
          initArgEnv (callArgs.map env1) r := by
      intro r hr
      have hlt : r < callee.arity := by omega
      have hIdx : r < callArgs.length := by omega
      simp only [mapCalleeReg, hlt, ↓reduceIte, initArgEnv]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      rw [List.getElem?_map, List.getElem?_eq_getElem hIdx]
      rfl
    have hCalWF0 : SsaBodyWF (callee.arity + 0) callee.body := by simpa using hCalleeBodyWF
    have hCalEq := evalInsts_renameCallee_equiv ws (fuel + 1) fuel callee.arity callDst callArgs 0
      callee.body hLeaf hCalWF0 env1 env1 (initArgEnv (callArgs.map env1)) mem1
      (fun _ _ => rfl) hCalInit hArgsDom' hArity
    cases hRen : evalInsts ws (fuel + 1)
        (renameCalleeBody callee.arity callDst callArgs callee.body) env1 mem1 with
    | mk envRen memRen =>
      cases hCal : evalInsts ws fuel callee.body (initArgEnv (callArgs.map env1)) mem1 with
      | mk envCal memCal =>
        rw [hRen, hCal] at hCalEq
        simp only at hCalEq
        rcases hCalEq with ⟨hMemCalEq, hPreKeep, hCalMapEq⟩
        subst hMemCalEq
        -- Evaluate result-binding mov vs original call result
        let envBind := envSet envRen (callDst + callee.body.length)
          (envRen (mapCalleeReg callee.arity callDst callArgs callee.retReg))
        let envAfterOrig := envSet env1 callDst (envCal callee.retReg)
        have hBindMatch : ∀ r, r < callDst + 1 →
            envBind (shiftSuffixReg callDst callee.body.length r) = envAfterOrig r := by
          intro r hr
          by_cases hEq : r = callDst
          · rw [hEq]
            have hNotLt : ¬(callDst < callDst) := by omega
            simp only [shiftSuffixReg, hNotLt, ↓reduceIte, envBind, envAfterOrig, envSet_same]
            exact hCalMapEq callee.retReg (by omega)
          · have hLt : r < callDst := by omega
            simp only [shiftSuffixReg, hLt, ↓reduceIte, envBind, envAfterOrig]
            rw [envSet_ne _ _ _ _ (by omega), envSet_ne _ _ _ _ hEq]
            exact hPreKeep r hLt
        have hSufWF' : SsaBodyWF (callDst + 1) suf := by
          have hEq : caller.arity + (pre.length + 1) = callDst + 1 := by rw [hCallDstEq]; omega
          rwa [hEq] at hSufWF
        have hSufEq := evalInsts_shiftSuffix_equiv ws (fuel + 1) callDst callee.body.length
          (callDst + 1) (by omega) suf hSufWF' envAfterOrig envBind memRen hBindMatch
        simp only [evalInsts, hWs, hCal, evalSimpleOp]
        cases hSufInl : evalInsts ws (fuel + 1)
            (shiftSuffixBody callDst callee.body.length suf) envBind memRen with
        | mk envFinInl memFinInl =>
          cases hSufOrig : evalInsts ws (fuel + 1) suf envAfterOrig memRen with
          | mk envFinOrig memFinOrig =>
            rw [hSufInl, hSufOrig] at hSufEq
            simp only at hSufEq
            rcases hSufEq with ⟨hFinMemEq, hFinEnvEq⟩
            have hRetBound : caller.retReg < callDst + 1 + suf.length := by
              rw [hCallDstEq]; omega
            exact Prod.ext (hFinEnvEq caller.retReg hRetBound) hFinMemEq

/-! ============================================================================
    PART 2: CONSTANT-STRIDE RUNNING-POINTER STRENGTH REDUCTION (`ir_opt_iv_sr.zed`)
    ============================================================================ -/

/-- Original affine element pointer at loop iteration `k`:
    `ptr_k = base + (k * stride + off) * 8`. -/
def affinePtr (base stride off : Int) (k : Nat) : Int :=
  base + (Int.ofNat k * stride + off) * WORD_BYTES

/-- Strength-reduced preheader initial running pointer: `ptr_0 = base + off * 8`. -/
def ptrInit (base off : Int) : Int :=
  base + off * WORD_BYTES

/-- Strength-reduced constant byte step per iteration: `step = stride * 8`. -/
def ptrStep (stride : Int) : Int :=
  stride * WORD_BYTES

/-- Strength-reduced running pointer recurrence:
    `runningPtr 0 = ptr_0`, `runningPtr (k + 1) = runningPtr k + stride * 8`. -/
def runningPtr (base stride off : Int) : Nat → Int
  | 0 => ptrInit base off
  | k + 1 => runningPtr base stride off k + ptrStep stride

theorem ofNat_succ_eq (k : Nat) : Int.ofNat (k + 1) = Int.ofNat k + 1 :=
  Int.natCast_add k 1

/-- **Master Theorem 2a (`runningPtr_induction_invariant`)**:
    Proves the exact loop induction invariant `ptr_k = ptr_0 + k * (stride * 8)` for all
    `base, stride, off : Int` (positive, zero, or negative/descending strides) and all `k : Nat`. -/
theorem runningPtr_induction_invariant (base stride off : Int) (k : Nat) :
    runningPtr base stride off k = ptrInit base off + Int.ofNat k * (stride * WORD_BYTES) := by
  induction k with
  | zero =>
      simp [runningPtr]
  | succ k ih =>
      simp only [runningPtr, ptrStep, ih]
      rw [ofNat_succ_eq, Int.add_mul, Int.one_mul, Int.add_assoc]

/-- **Master Theorem 2b (`runningPtr_eq_affinePtr`)**:
    Proves that the strength-reduced running pointer `runningPtr base stride off k` equals the
    original affine address `base + (k * stride + off) * 8` at every iteration `k : Nat`. -/
theorem runningPtr_eq_affinePtr (base stride off : Int) (k : Nat) :
    runningPtr base stride off k = affinePtr base stride off k := by
  rw [runningPtr_induction_invariant]
  unfold ptrInit affinePtr
  rw [Int.add_mul, Int.mul_assoc, Int.add_assoc, Int.add_comm (off * WORD_BYTES)]

/-! --- Generalized IV-SR (`initIV`, `ivStep`, shift `scale = 2^sh`, descending strides) --- -/

/-- Generalized affine pointer: `base + ((initIV + k * ivStep) * stride + off) * scale`. -/
def genAffinePtr (base initIV ivStep stride off scale : Int) (k : Nat) : Int :=
  base + ((initIV + Int.ofNat k * ivStep) * stride + off) * scale

/-- Generalized preheader running pointer: `base + (initIV * stride + off) * scale`. -/
def genPtrInit (base initIV stride off scale : Int) : Int :=
  base + (initIV * stride + off) * scale

/-- Generalized running pointer recurrence with step `ivStep * stride * scale`. -/
def genRunningPtr (base initIV ivStep stride off scale : Int) : Nat → Int
  | 0 => genPtrInit base initIV stride off scale
  | k + 1 => genRunningPtr base initIV ivStep stride off scale k + ivStep * stride * scale

/-- **Theorem 2c (`genRunningPtr_eq_genAffinePtr`)**:
    Proves generalized IV-SR soundness for arbitrary initial IV, signed step (including
    descending loops `ivStep < 0`), stride, offset, and element byte scale `scale` (e.g., `2^sh`). -/
theorem genRunningPtr_eq_genAffinePtr (base initIV ivStep stride off scale : Int) (k : Nat) :
    genRunningPtr base initIV ivStep stride off scale k =
      genAffinePtr base initIV ivStep stride off scale k := by
  induction k with
  | zero =>
      simp [genRunningPtr, genPtrInit, genAffinePtr]
  | succ k ih =>
      simp only [genRunningPtr, ih, genAffinePtr]
      rw [ofNat_succ_eq]
      have hStep1 : (Int.ofNat k + 1) * ivStep = Int.ofNat k * ivStep + ivStep := by
        rw [Int.add_mul, Int.one_mul]
      rw [hStep1, ← Int.add_assoc]
      simp only [Int.add_mul, Int.add_assoc]
      rw [Int.add_comm (off * scale) (ivStep * stride * scale)]

/-! --- 64-bit Modular Two's-Complement (`BitVec 64`) Address Equivalence --- -/

/-- 64-bit machine word width (`8#64`). -/
def WORD_BYTES64 : BitVec 64 := 8#64

/-- 64-bit modular affine pointer `base + (k * stride + off) * 8` (mod `2^64`). -/
def affinePtr64 (base stride off : BitVec 64) (k : Nat) : BitVec 64 :=
  base + (BitVec.ofNat 64 k * stride + off) * WORD_BYTES64

/-- 64-bit modular preheader running pointer `ptr_0 = base + off * 8` (mod `2^64`). -/
def ptrInit64 (base off : BitVec 64) : BitVec 64 :=
  base + off * WORD_BYTES64

/-- 64-bit modular running pointer recurrence. -/
def runningPtr64 (base stride off : BitVec 64) : Nat → BitVec 64
  | 0 => ptrInit64 base off
  | k + 1 => runningPtr64 base stride off k + stride * WORD_BYTES64

/-- **Theorem 2d (`runningPtr64_induction_invariant`)**:
    Proves `ptr_k = ptr_0 + k * (stride * 8)` in exact 64-bit wraparound machine arithmetic. -/
theorem runningPtr64_induction_invariant (base stride off : BitVec 64) (k : Nat) :
    runningPtr64 base stride off k =
      ptrInit64 base off + BitVec.ofNat 64 k * (stride * WORD_BYTES64) := by
  induction k with
  | zero =>
      simp [runningPtr64]
  | succ k ih =>
      simp only [runningPtr64, ih]
      have hSucc : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
        rw [BitVec.ofNat_add]
      rw [hSucc, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]

/-- **Theorem 2e (`runningPtr64_eq_affinePtr64`)**:
    Proves that 64-bit modular running-pointer SR is bit-exact with `base + (k * stride + off) * 8`
    even across 64-bit wraparound boundaries. -/
theorem runningPtr64_eq_affinePtr64 (base stride off : BitVec 64) (k : Nat) :
    runningPtr64 base stride off k = affinePtr64 base stride off k := by
  rw [runningPtr64_induction_invariant]
  unfold ptrInit64 affinePtr64
  rw [BitVec.add_mul, BitVec.mul_assoc, BitVec.add_assoc, BitVec.add_comm (off * WORD_BYTES64)]

/-! --- Loop-Level Exact Memory Equivalence --- -/

/-- Parameterized loop body taking the computed element byte address `ptr`, scalar accumulator
    `acc`, and heap memory `mem`, and returning updated `(acc', mem')`. -/
abbrev LoopBody := Int → Int → HeapMem → Int × HeapMem

/-- Execute `n` iterations starting at index `k` using original affine pointer arithmetic. -/
def execAffineLoopFrom (body : LoopBody) (base stride off : Int) :
    Nat → Nat → Int → HeapMem → Int × HeapMem
  | _, 0, acc, mem => (acc, mem)
  | k, n + 1, acc, mem =>
      let ptr := affinePtr base stride off k
      let (acc', mem') := body ptr acc mem
      execAffineLoopFrom body base stride off (k + 1) n acc' mem'

/-- Execute `n` iterations (`k = 0 .. n - 1`) of the original affine-addressing loop. -/
def execAffineLoop (body : LoopBody) (base stride off : Int) (n : Nat) (acc0 : Int) (mem0 : HeapMem) :
    Int × HeapMem :=
  execAffineLoopFrom body base stride off 0 n acc0 mem0

/-- Execute `n` iterations starting from running pointer `ptr` with constant step `step`. -/
def execRunningPtrLoopFrom (body : LoopBody) (step : Int) :
    Nat → Int → Int → HeapMem → Int × HeapMem
  | 0, _, acc, mem => (acc, mem)
  | n + 1, ptr, acc, mem =>
      let (acc', mem') := body ptr acc mem
      execRunningPtrLoopFrom body step n (ptr + step) acc' mem'

/-- Execute `n` iterations of the strength-reduced running-pointer loop. -/
def execRunningPtrLoop (body : LoopBody) (base stride off : Int) (n : Nat) (acc0 : Int) (mem0 : HeapMem) :
    Int × HeapMem :=
  execRunningPtrLoopFrom body (ptrStep stride) n (ptrInit base off) acc0 mem0

/-- Loop-invariant induction helper matching `execRunningPtrLoopFrom` to `execAffineLoopFrom`. -/
theorem execRunningPtrLoopFrom_equiv
    (body : LoopBody) (base stride off : Int) (n k : Nat) (acc : Int) (mem : HeapMem) :
    execRunningPtrLoopFrom body (ptrStep stride) n (runningPtr base stride off k) acc mem =
      execAffineLoopFrom body base stride off k n acc mem := by
  induction n generalizing k acc mem with
  | zero =>
      rfl
  | succ n ih =>
      simp only [execRunningPtrLoopFrom, execAffineLoopFrom]
      have hStep : runningPtr base stride off k + ptrStep stride =
          runningPtr base stride off (k + 1) := rfl
      rw [hStep, runningPtr_eq_affinePtr base stride off k]
      exact ih (k + 1) _ _

/-- **Master Theorem 2f (`sr_loop_exact_memory_equiv`)**:
    For any loop body `body`, loop-invariant `(base, stride, off)`, trip count `n`, initial
    accumulator `acc0`, and initial heap memory `mem0`, the strength-reduced running-pointer
    loop produces the **exact same final scalar accumulator and exact same final heap memory
    at every address `a : Int`** as the original affine-addressing loop. -/
theorem sr_loop_exact_memory_equiv
    (body : LoopBody) (base stride off : Int) (n : Nat) (acc0 : Int) (mem0 : HeapMem) :
    execRunningPtrLoop body base stride off n acc0 mem0 =
      execAffineLoop body base stride off n acc0 mem0 ∧
    ∀ a : Int,
      (execRunningPtrLoop body base stride off n acc0 mem0).2 a =
        (execAffineLoop body base stride off n acc0 mem0).2 a := by
  have hMain : execRunningPtrLoop body base stride off n acc0 mem0 =
      execAffineLoop body base stride off n acc0 mem0 := by
    unfold execRunningPtrLoop execAffineLoop
    exact execRunningPtrLoopFrom_equiv body base stride off n 0 acc0 mem0
  exact ⟨hMain, fun a => by rw [hMain]⟩

/-- IV-SR pass configuration with `@cryptosafe` skip guard (`ir_opt_iv_sr.zed`). -/
inductive LoopMode where
  | affine
  | runningPtr
  deriving DecidableEq, Repr

/-- Apply IV-SR to a loop only when the enclosing function is not `@cryptosafe`. -/
def applyIvSrGuard (isCryptoSafe : Bool) : LoopMode :=
  if isCryptoSafe then .affine else .runningPtr

/-- **Theorem 2g (`ivsr_skips_cryptosafe`)**:
    IV-SR strictly skips `@cryptosafe` functions verbatim (never rewriting them to running-pointer form). -/
theorem ivsr_skips_cryptosafe :
    applyIvSrGuard true = .affine := rfl

/-! ============================================================================
    PART 3: COMBINED PGO HOT-LEAF INLINING + IV-SR PIPELINE MASTER THEOREM
    ============================================================================ -/

/-- Canonical hot-leaf helper computing `mem[base + (k * stride + off) * 8]` and adding `acc`:
    params: `0 = base, 1 = k, 2 = stride, 3 = off, 4 = acc`. -/
def affineLoadAccLeaf (fid : Nat) (isCrypto : Bool) : IrFunc :=
  { id := fid
    isCryptoSafe := isCrypto
    arity := 5
    body := [
      { dst := 5, op := .mul 1 2 },      -- k * stride
      { dst := 6, op := .add 5 3 },      -- k * stride + off
      { dst := 7, op := .shl3 6 },       -- (k * stride + off) * 8
      { dst := 8, op := .add 0 7 },      -- base + (k * stride + off) * 8
      { dst := 9, op := .load64 8 },     -- mem[ptr_k]
      { dst := 10, op := .add 4 9 }      -- acc + mem[ptr_k]
    ]
    retReg := 10 }

/-- Caller step function invoking `affineLoadAccLeaf` at callsite `dst = 5`. -/
def loopStepCaller (callerId calleeId : Nat) (isCrypto : Bool) : IrFunc :=
  { id := callerId
    isCryptoSafe := isCrypto
    arity := 5
    body := [
      { dst := 5, op := .call calleeId [0, 1, 2, 3, 4] }
    ]
    retReg := 5 }

/-- Execute `n` iterations of a workspace function `stepFn` over `(base, k, stride, off, acc)`. -/
def execIrStepLoop (ws : Workspace) (fuel : Nat) (stepFn : IrFunc)
    (base stride off : Int) : Nat → Nat → Int → HeapMem → Int × HeapMem
  | _, 0, acc, mem => (acc, mem)
  | k, n + 1, acc, mem =>
      let (acc', mem') := evalFunc ws fuel stepFn [base, Int.ofNat k, stride, off, acc] mem
      execIrStepLoop ws fuel stepFn base stride off (k + 1) n acc' mem'

/-- Abstract loop body corresponding to `affineLoadAccLeaf` after strength reduction. -/
def loadAccBody : LoopBody :=
  fun ptr acc mem => (acc + mem ptr, mem)

theorem eval_affineLoadAccLeaf (ws : Workspace) (fuel : Nat) (fid : Nat) (isCrypto : Bool)
    (base k stride off acc : Int) (mem : HeapMem) :
    evalFunc ws fuel (affineLoadAccLeaf fid isCrypto) [base, k, stride, off, acc] mem =
      (acc + mem (base + (k * stride + off) * WORD_BYTES), mem) := by
  simp [evalFunc, affineLoadAccLeaf, evalInsts, evalSimpleOp, initArgEnv, envSet]

theorem execIrStepLoop_caller_eq_affine
    (ws : Workspace) (fuel : Nat) (callerId calleeId : Nat)
    (hWs : ws calleeId = some (affineLoadAccLeaf calleeId false))
    (base stride off : Int) (n k : Nat) (acc : Int) (mem : HeapMem) :
    execIrStepLoop ws (fuel + 1) (loopStepCaller callerId calleeId false) base stride off k n acc mem =
      execAffineLoopFrom loadAccBody base stride off k n acc mem := by
  induction n generalizing k acc mem with
  | zero => rfl
  | succ n ih =>
      simp only [execIrStepLoop, execAffineLoopFrom, loadAccBody, affinePtr]
      have hStep :
          evalFunc ws (fuel + 1) (loopStepCaller callerId calleeId false)
            [base, Int.ofNat k, stride, off, acc] mem =
          (acc + mem (base + (Int.ofNat k * stride + off) * WORD_BYTES), mem) := by
        simp [evalFunc, loopStepCaller, evalInsts, hWs, affineLoadAccLeaf,
              evalSimpleOp, initArgEnv, envSet]
      rw [hStep]
      exact ih (k + 1) _ _

/-- **Master Theorem 3 (`w39_pgo_inline_sr_pipeline_sound`)**:
    End-to-end soundness of Stage 1 bounded hot-leaf inlining followed by constant-stride
    running-pointer strength reduction:
    1. Both `loopStepCaller` and `affineLoadAccLeaf` are SSA well-formed and pass `decideInline`.
    2. Inlining preserves SSA dominance and obeys `MAX_CALLER_GROWTH`.
    3. Running `n` iterations of the strength-reduced running-pointer loop produces the
       **exact same final accumulator and exact same final heap memory** as running `n`
       iterations of both the inlined IR loop and the original unoptimized caller loop. -/
theorem w39_pgo_inline_sr_pipeline_sound
    (ws : Workspace) (fuel : Nat) (callerId calleeId : Nat)
    (topoLevel : Nat → Nat)
    (hNe : callerId ≠ calleeId)
    (hTopo : topoLevel calleeId < topoLevel callerId)
    (hWs : ws calleeId = some (affineLoadAccLeaf calleeId false))
    (base stride off : Int) (n : Nat) (acc0 : Int) (mem0 : HeapMem) :
    let caller := loopStepCaller callerId calleeId false
    let callee := affineLoadAccLeaf calleeId false
    let (inlined, used') :=
      guardedInlineAt caller callee [] [] 5 [0, 1, 2, 3, 4] topoLevel .hot 0
    decideInline caller callee topoLevel .hot 0 5 = .inline ∧
    used' ≤ MAX_CALLER_GROWTH ∧
    inlined.ssaWF ∧
    execRunningPtrLoop loadAccBody base stride off n acc0 mem0 =
      execIrStepLoop ws (fuel + 1) caller base stride off 0 n acc0 mem0 ∧
    execIrStepLoop ws (fuel + 1) inlined base stride off 0 n acc0 mem0 =
      execIrStepLoop ws (fuel + 1) caller base stride off 0 n acc0 mem0 := by
  dsimp only
  have hDec : decideInline (loopStepCaller callerId calleeId false)
      (affineLoadAccLeaf calleeId false) topoLevel .hot 0 5 = .inline := by
    have hBeq : (callerId == calleeId) = false := beq_false_of_ne hNe
    simp [decideInline, loopStepCaller, affineLoadAccLeaf,
          IrFunc.isLeaf, InstOp.isLeafSafe, MAX_LEAF_OPS, MAX_CALLER_GROWTH, hBeq, hTopo]
  have hCallerWF : (loopStepCaller callerId calleeId false).ssaWF := by
    simp [loopStepCaller, IrFunc.ssaWF, SsaBodyWF, InstOp.uses, Dominates]
  have hCalleeWF : (affineLoadAccLeaf calleeId false).ssaWF := by
    simp [affineLoadAccLeaf, IrFunc.ssaWF, SsaBodyWF, InstOp.uses, Dominates]
  have hLeaf : (affineLoadAccLeaf calleeId false).isLeaf = true := by
    simp [affineLoadAccLeaf, IrFunc.isLeaf, InstOp.isLeafSafe]
  have hGuardEq :
      guardedInlineAt (loopStepCaller callerId calleeId false)
        (affineLoadAccLeaf calleeId false) [] [] 5 [0, 1, 2, 3, 4] topoLevel .hot 0 =
        (spliceInlineFunc (loopStepCaller callerId calleeId false) [] [] 5 [0, 1, 2, 3, 4]
          (affineLoadAccLeaf calleeId false), 6) := by
    unfold guardedInlineAt
    have hLen5 : ([0, 1, 2, 3, 4] : List Nat).length = 5 := rfl
    rw [hLen5, hDec]
    rfl
  have hInlWF :
      (spliceInlineFunc (loopStepCaller callerId calleeId false) [] [] 5 [0, 1, 2, 3, 4]
        (affineLoadAccLeaf calleeId false)).ssaWF := by
    exact inline_preserves_ssa_dominance (loopStepCaller callerId calleeId false)
      (affineLoadAccLeaf calleeId false) [] [] 5 [0, 1, 2, 3, 4] rfl hCallerWF hCalleeWF rfl
  have hLoopInlEq : ∀ k m acc mem,
      execIrStepLoop ws (fuel + 1)
        (spliceInlineFunc (loopStepCaller callerId calleeId false) [] [] 5 [0, 1, 2, 3, 4]
          (affineLoadAccLeaf calleeId false))
        base stride off k m acc mem =
      execIrStepLoop ws (fuel + 1) (loopStepCaller callerId calleeId false)
        base stride off k m acc mem := by
    intro k m
    induction m generalizing k with
    | zero => intro _ _; rfl
    | succ m ih =>
        intro acc mem
        simp only [execIrStepLoop]
        have hStep := inline_semantic_equivalence ws fuel
          (loopStepCaller callerId calleeId false) (affineLoadAccLeaf calleeId false)
          [] [] 5 [0, 1, 2, 3, 4] hWs rfl hCallerWF hCalleeWF hLeaf rfl
          [base, Int.ofNat k, stride, off, acc] mem
        rw [hStep]
        exact ih (k + 1) _ _
  have hSrEq : execRunningPtrLoop loadAccBody base stride off n acc0 mem0 =
      execIrStepLoop ws (fuel + 1) (loopStepCaller callerId calleeId false)
        base stride off 0 n acc0 mem0 := by
    rw [(sr_loop_exact_memory_equiv loadAccBody base stride off n acc0 mem0).1]
    rw [execIrStepLoop_caller_eq_affine ws fuel callerId calleeId hWs base stride off n 0 acc0 mem0]
    rfl
  rw [hGuardEq]
  dsimp only
  refine ⟨hDec, by decide, hInlWF, hSrEq, hLoopInlEq 0 n acc0 mem0⟩

/-! ============================================================================
    PART 4: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Buggy unguarded inline decision omitting the `@cryptosafe` isolation check. -/
def buggyDecideInlineNoCryptoGuard
    (caller callee : IrFunc) (topoLevel : Nat → Nat)
    (tier : CallsiteTier) (usedGrowth argCount : Nat) : InlineDecision :=
  if caller.id == callee.id || !(topoLevel callee.id < topoLevel caller.id) then
    .denyRecursive
  else if tier == .cold then
    .denyColdCallsite
  else if !callee.isLeaf || argCount != callee.arity then
    .denyCalleeUnsupported
  else if callee.body.length > MAX_LEAF_OPS || usedGrowth + callee.body.length > MAX_CALLER_GROWTH then
    .denyBudget
  else
    .inline

/-- **Negative Control 1 (`neg_omit_cryptosafe_guard_breaks_isolation`)**:
    When the `@cryptosafe` guard is omitted, a `@cryptosafe` callee is wrongly approved for
    inlining into a non-`@cryptosafe` caller (breaking constant-time isolation), whereas the
    guarded `decideInline` strictly rejects it with `.denyCryptoSafe`. -/
theorem neg_omit_cryptosafe_guard_breaks_isolation :
    let caller := loopStepCaller 2 1 false
    let secretCallee := affineLoadAccLeaf 1 true
    let topo : Nat → Nat := fun id => id
    decideInline caller secretCallee topo .hot 0 5 = .denyCryptoSafe ∧
    buggyDecideInlineNoCryptoGuard caller secretCallee topo .hot 0 5 = .inline := by
  decide

/-- Buggy recursive self-inline step omitting the acyclicity (`caller ≠ callee`) guard:
    each unguarded self-inline replaces one call with a `k`-op recursive body (`k ≥ 2`). -/
def buggyRecursiveInlineSize (bodyOps : Nat) : Nat → Nat
  | 0 => bodyOps
  | steps + 1 => buggyRecursiveInlineSize bodyOps steps + (bodyOps - 1)

/-- **Negative Control 2 (`neg_omit_acyclicity_guard_unbounded_growth`)**:
    When the acyclicity guard is omitted on a self-recursive 4-op function, `decideInline`
    would reject it with `.denyRecursive`, whereas unguarded self-inlining strictly grows code
    size at every step and exceeds `MAX_CALLER_GROWTH = 128` within 50 steps. -/
theorem neg_omit_acyclicity_guard_unbounded_growth :
    let selfRec : IrFunc := {
      id := 1, isCryptoSafe := false, arity := 1,
      body := [{ dst := 1, op := .constI64 1 }, { dst := 2, op := .sub 0 1 },
               { dst := 3, op := .call 1 [2] }, { dst := 4, op := .add 0 3 }],
      retReg := 4 }
    let topo : Nat → Nat := fun id => id
    decideInline selfRec selfRec topo .hot 0 1 = .denyRecursive ∧
    buggyRecursiveInlineSize 4 50 > MAX_CALLER_GROWTH ∧
    (∀ n, buggyRecursiveInlineSize 4 (n + 1) > buggyRecursiveInlineSize 4 n) := by
  refine ⟨by decide, by decide, ?_⟩
  intro n
  simp [buggyRecursiveInlineSize]

/-- Buggy inline splice that omits fresh SSA vreg renaming (splices callee instructions with
    their raw vreg numbers directly into the caller, colliding with live caller vregs!). -/
def buggySpliceNoRename (caller : IrFunc) (pre suf : List IrInst) (callee : IrFunc) : IrFunc :=
  { id := caller.id
    isCryptoSafe := caller.isCryptoSafe
    arity := caller.arity
    body := pre ++ callee.body ++ suf
    retReg := caller.retReg }

/-- **Negative Control 3 (`neg_omit_ssa_rename_breaks_dominance_and_semantics`)**:
    Caller computes `v1 = 100` (live across the call!), calls `callee(v0)` which internally
    defines `v1 = 7`, then returns `v1 + v2`.
    - Without fresh SSA renaming (`buggySpliceNoRename`), callee's `dst = 1` clobbers caller's
      live `v1 = 100`, breaking SSA unique-definition/dominance AND returning `7 + 0 = 7`
      instead of the true value `100 + 7 = 107`!
    - With proper fresh renaming (`spliceInlineFunc`), SSA dominance holds and `evalFunc`
      returns the exact value `107`. -/
theorem neg_omit_ssa_rename_breaks_dominance_and_semantics :
    let callee : IrFunc := {
      id := 1, isCryptoSafe := false, arity := 1,
      body := [{ dst := 1, op := .constI64 7 }],
      retReg := 1 }
    let pre : List IrInst := [{ dst := 1, op := .constI64 100 }]
    let callInst : IrInst := { dst := 2, op := .call 1 [0] }
    let suf : List IrInst := [{ dst := 3, op := .add 1 2 }]
    let caller : IrFunc := {
      id := 2, isCryptoSafe := false, arity := 1,
      body := pre ++ [callInst] ++ suf,
      retReg := 3 }
    let ws : Workspace := fun id => if id == 1 then some callee else none
    let mem0 : HeapMem := fun _ => 0
    let origVal := (evalFunc ws 2 caller [42] mem0).1
    let goodInl := spliceInlineFunc caller pre suf 2 [0] callee
    let buggyInl := buggySpliceNoRename caller pre suf callee
    origVal = 107 ∧
    (evalFunc ws 2 goodInl [42] mem0).1 = 107 ∧
    (evalFunc ws 2 buggyInl [42] mem0).1 = 7 ∧
    (evalFunc ws 2 buggyInl [42] mem0).1 ≠ origVal ∧
    ¬buggyInl.ssaWF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [evalFunc, evalInsts, evalSimpleOp, initArgEnv, envSet]
  · simp [evalFunc, evalInsts, evalSimpleOp, envSet, spliceInlineFunc,
          spliceInlineBody, renameCalleeBody, shiftSuffixBody, mapCalleeReg,
          shiftSuffixReg, InstOp.mapRegs]
  · simp [evalFunc, evalInsts, evalSimpleOp, initArgEnv, envSet, buggySpliceNoRename]
  · simp [evalFunc, evalInsts, evalSimpleOp, initArgEnv, envSet, buggySpliceNoRename]
  · intro hWF
    simp [buggySpliceNoRename, IrFunc.ssaWF, SsaBodyWF] at hWF

/-- Loop body that stores `acc + 1` at `mem[ptr]` and increments `acc`. -/
def storeIncBody : LoopBody :=
  fun ptr acc mem => (acc + 1, memSet mem ptr (acc + 1))

/-- Non-constant (loop-variant) stride loop where `stride_k = stride0 + k`:
    violates the IV-SR loop-invariance precondition! -/
def execVariantStrideLoop (body : LoopBody) (base stride0 off : Int) :
    Nat → Nat → Int → HeapMem → Int × HeapMem
  | _, 0, acc, mem => (acc, mem)
  | k, n + 1, acc, mem =>
      let strideK := stride0 + Int.ofNat k
      let ptr := affinePtr base strideK off k
      let (acc', mem') := body ptr acc mem
      execVariantStrideLoop body base stride0 off (k + 1) n acc' mem'

/-- **Negative Control 4 (`neg_omit_stride_invariance_corrupts_memory`)**:
    When `stride` is loop-variant (`stride_k = 1 + k`) and the loop-invariance guard is omitted,
    applying constant-stride running-pointer SR (`ptr_{k+1} = ptr_k + stride_0 * 8`) writes to
    address `1008` instead of `1016` on iteration `k = 1`, corrupting heap memory
    (`mem_sr 1016 = 0 ≠ 2 = mem_orig 1016` and `mem_sr 1008 = 2 ≠ 0 = mem_orig 1008`). -/
theorem neg_omit_stride_invariance_corrupts_memory :
    let mem0 : HeapMem := fun _ => 0
    let (_, memOrig) := execVariantStrideLoop storeIncBody 1000 1 0 0 2 0 mem0
    let (_, memSr) := execRunningPtrLoop storeIncBody 1000 1 0 2 0 mem0
    memOrig 1016 = 2 ∧
    memSr 1016 = 0 ∧
    memSr 1008 = 2 ∧
    memOrig 1008 = 0 ∧
    memSr 1016 ≠ memOrig 1016 := by
  decide

/-- Buggy running-pointer loop that omits the `* WORD_BYTES` (`* 8`) scale in the pointer step
    (`ptr_{k+1} = ptr_k + stride` instead of `ptr_k + stride * 8`). -/
def buggyRunningPtrLoopNoScale (body : LoopBody) (base stride off : Int)
    (n : Nat) (acc0 : Int) (mem0 : HeapMem) : Int × HeapMem :=
  execRunningPtrLoopFrom body stride n (ptrInit base off) acc0 mem0

/-- **Negative Control 5 (`neg_omit_word_scale_in_step_corrupts_memory`)**:
    When the `* 8` element-width scale is omitted from the running-pointer step (`stride = 2`),
    iteration `k = 1` writes to unaligned byte address `1002` instead of `1016`, leaving
    `mem[1016]` unwritten (`0 ≠ 2`) while clobbering `mem[1002]`, whereas the verified
    `execRunningPtrLoop` matches `execAffineLoop` identically. -/
theorem neg_omit_word_scale_in_step_corrupts_memory :
    let mem0 : HeapMem := fun _ => 0
    let (_, memOrig) := execAffineLoop storeIncBody 1000 2 0 2 0 mem0
    let (_, memGood) := execRunningPtrLoop storeIncBody 1000 2 0 2 0 mem0
    let (_, memBuggy) := buggyRunningPtrLoopNoScale storeIncBody 1000 2 0 2 0 mem0
    memOrig 1016 = 2 ∧
    memGood 1016 = 2 ∧
    memBuggy 1016 = 0 ∧
    memBuggy 1002 = 2 ∧
    memBuggy 1016 ≠ memOrig 1016 := by
  decide

end ZedVerify.Stage1PgoInlineSrSound

/-! ============================================================================
    ZERO-TRUST AXIOM AUDIT (`#print axioms`)
    ============================================================================ -/

#print axioms ZedVerify.Stage1PgoInlineSrSound.cryptosafe_isolation_preserved
#print axioms ZedVerify.Stage1PgoInlineSrSound.inline_growth_bounded
#print axioms ZedVerify.Stage1PgoInlineSrSound.inline_preserves_ssa_dominance
#print axioms ZedVerify.Stage1PgoInlineSrSound.inline_semantic_equivalence
#print axioms ZedVerify.Stage1PgoInlineSrSound.runningPtr_induction_invariant
#print axioms ZedVerify.Stage1PgoInlineSrSound.runningPtr_eq_affinePtr
#print axioms ZedVerify.Stage1PgoInlineSrSound.genRunningPtr_eq_genAffinePtr
#print axioms ZedVerify.Stage1PgoInlineSrSound.runningPtr64_induction_invariant
#print axioms ZedVerify.Stage1PgoInlineSrSound.runningPtr64_eq_affinePtr64
#print axioms ZedVerify.Stage1PgoInlineSrSound.sr_loop_exact_memory_equiv
#print axioms ZedVerify.Stage1PgoInlineSrSound.ivsr_skips_cryptosafe
#print axioms ZedVerify.Stage1PgoInlineSrSound.w39_pgo_inline_sr_pipeline_sound
#print axioms ZedVerify.Stage1PgoInlineSrSound.neg_omit_cryptosafe_guard_breaks_isolation
#print axioms ZedVerify.Stage1PgoInlineSrSound.neg_omit_acyclicity_guard_unbounded_growth
#print axioms ZedVerify.Stage1PgoInlineSrSound.neg_omit_ssa_rename_breaks_dominance_and_semantics
#print axioms ZedVerify.Stage1PgoInlineSrSound.neg_omit_stride_invariance_corrupts_memory
#print axioms ZedVerify.Stage1PgoInlineSrSound.neg_omit_word_scale_in_step_corrupts_memory
