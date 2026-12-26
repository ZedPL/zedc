/-!
  ==============================================================================
  Module: verify/lean/LoopStepFieldZeroIterOobSound.lean
  Campaign: ZedPL Formal Verification — S79 Loop Step-Field Zero-Iter OOB & Break
  Topic: Loop body step-field `.k` typing as `T | #outOfBounds | #skippedByBreak`
         on zero-iteration and break paths (S79)
  ==============================================================================

  Formalizes and proves the complete zero-trust soundness of ZedPL's S79 loop
  exposed step-binding analysis, IR lowering, and runtime tagging protocol:
    - Compiler sources mirrored:
        * `zed/selfhost/stage1_driver/lower_loop_exposed.zed`
        * `zed/selfhost/stage1_driver/lower_loop_break.zed`
        * `design/03-core-calculus-and-semantics/04-generations-and-recursion.md`
    - Standalone zero-trust Lean 4.36.0 core (`Init` only — no Mathlib, no
      external imports, purely constructive/classical kernel proofs only).

  Verified command:
    lean --trust=0 -DwarningAsError=true verify/lean/LoopStepFieldZeroIterOobSound.lean
-/

namespace ZedVerify.LoopStepFieldZeroIterOobSound

/-! ============================================================================
    SECTION 1: CORE TYPES, FAILURE ATOMS, UNION WIDENING & HANDLER EXHAUSTIVENESS
    ============================================================================ -/

/-- Base value types supported by dot-exposed loop body step bindings `.k = <expr>`
    (including heap-allocated pointer shapes `str`, `arr`, `record`, and `rational`
    where reading an uninitialized `0`/NULL placeholder is undefined behavior). -/
inductive BaseTy where
  | int
  | rational
  | str
  | arr
  | tuple
  | record
  deriving DecidableEq, Repr

/-- Failure atoms introduced by S79 loop step-field union widening. -/
inductive FailAtom where
  | outOfBounds
  | skippedByBreak
  deriving DecidableEq, Repr

/-- Distinct deterministic runtime atom tag IDs (mirrors `atom_tag_id`). -/
def atomTagId : FailAtom → Nat
  | .outOfBounds    => 1001
  | .skippedByBreak => 1002

theorem atomTagId_injective {a b : FailAtom} (h : atomTagId a = atomTagId b) : a = b := by
  cases a <;> cases b <;> simp [atomTagId] at h ⊢

/-- Static type of a dot-exposed loop step binding `r.k`:
    `T | (if mayZero then #outOfBounds) | (if mayBrk then #skippedByBreak)`. -/
structure StepFieldType where
  base    : BaseTy
  mayZero : Bool
  mayBrk  : Bool
  deriving DecidableEq, Repr

/-- Mirrors `wrap_exposed_step_val` (`s1_union_merge` with `#outOfBounds` and `#skippedByBreak`). -/
def widenStepFieldType (base : BaseTy) (mayZero mayBrk : Bool) : StepFieldType :=
  { base := base, mayZero := mayZero, mayBrk := mayBrk }

/-- Runtime tagged readout when evaluating `r.k` after loop exit. -/
inductive TaggedResult where
  | val (ty : BaseTy) (payload : Nat)
  | atom (a : FailAtom)
  | nullDerefUB
  deriving DecidableEq, Repr

/-- Semantic inhabitation of `StepFieldType` by a `TaggedResult`.
    `nullDerefUB` NEVER inhabits any `StepFieldType`. -/
def Inhabits (ty : StepFieldType) : TaggedResult → Prop
  | .val bt _              => bt = ty.base
  | .atom .outOfBounds     => ty.mayZero = true
  | .atom .skippedByBreak  => ty.mayBrk = true
  | .nullDerefUB           => False

theorem inhabits_no_ub {ty : StepFieldType} {r : TaggedResult}
    (h : Inhabits ty r) : r ≠ .nullDerefUB := by
  intro hEq
  rw [hEq] at h
  exact h

/-- Set of failure atoms explicitly handled at a `r.k` consumption site
    (`else #outOfBounds -> ...` / `match r.k { ... }`). -/
structure HandlerSet where
  handlesOob : Bool
  handlesBrk : Bool
  deriving DecidableEq, Repr

/-- Fail-closed exhaustiveness check (mirrors `E_UNHANDLED_FAILURE` rejection). -/
def checkExhaustive (ty : StepFieldType) (h : HandlerSet) : Bool :=
  (!ty.mayZero || h.handlesOob) && (!ty.mayBrk || h.handlesBrk)

/-- Runtime outcome of applying a handler set `h` to a `TaggedResult`. -/
def handleResult (h : HandlerSet) : TaggedResult → Bool
  | .val _ _              => true
  | .atom .outOfBounds    => h.handlesOob
  | .atom .skippedByBreak => h.handlesBrk
  | .nullDerefUB          => false

theorem checkExhaustive_sound {ty : StepFieldType} {h : HandlerSet} {r : TaggedResult}
    (hexh : checkExhaustive ty h = true)
    (hinh : Inhabits ty r) :
    handleResult h r = true := by
  cases r with
  | val bt p => rfl
  | atom a =>
    cases a with
    | outOfBounds =>
      simp only [Inhabits] at hinh
      simp only [checkExhaustive, hinh, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hexh
      exact hexh.1
    | skippedByBreak =>
      simp only [Inhabits] at hinh
      simp only [checkExhaustive, hinh, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hexh
      exact hexh.2
  | nullDerefUB => exact False.elim hinh

theorem full_handler_always_exhaustive (ty : StepFieldType) :
    checkExhaustive ty { handlesOob := true, handlesBrk := true } = true := by
  simp [checkExhaustive]

/-! ============================================================================
    SECTION 2: HIDDEN STATUS-FLAG NAMING, 3-STATE PROTOCOL & IR WRAPPER
    ============================================================================ -/

/-- Reserved prefix kinds from `lower_loop_exposed.zed` (`__s79_z:`, `__s79_b:`, `__s79_zb:`). -/
inductive FlagPrefix where
  | pfxZ   -- "__s79_z:"
  | pfxB   -- "__s79_b:"
  | pfxZB  -- "__s79_zb:"
  deriving DecidableEq, Repr

def FlagPrefix.toString : FlagPrefix → String
  | .pfxZ  => "__s79_z:"
  | .pfxB  => "__s79_b:"
  | .pfxZB => "__s79_zb:"

/-- Loop-header slot identifier: either a user identifier (contains no `:`) or a
    reserved hidden S79 status flag (contains `:`). -/
inductive LoopSlotId where
  | userVar (name : String)
  | hiddenFlag (pfx : FlagPrefix) (target : String)
  deriving DecidableEq, Repr

/-- Mirrors `mk_exposed_flag_name(nm, may_zero, may_brk)`. -/
def mkExposedFlagSlot (nm : String) (mayZero mayBrk : Bool) : Option LoopSlotId :=
  if mayZero && mayBrk then some (.hiddenFlag .pfxZB nm)
  else if mayZero then some (.hiddenFlag .pfxZ nm)
  else if mayBrk then some (.hiddenFlag .pfxB nm)
  else none

/-- Mirrors `parse_exposed_flag_name(fnm)`. -/
def parseExposedFlagSlot : LoopSlotId → Option (String × Bool × Bool)
  | .userVar _ => none
  | .hiddenFlag .pfxZB nm => some (nm, true, true)
  | .hiddenFlag .pfxZ  nm => some (nm, true, false)
  | .hiddenFlag .pfxB  nm => some (nm, false, true)

theorem mk_parse_exposed_flag_roundtrip (nm : String) (mz mb : Bool)
    (hguard : mz = true ∨ mb = true) :
    ∃ slot, mkExposedFlagSlot nm mz mb = some slot ∧
            parseExposedFlagSlot slot = some (nm, mz, mb) := by
  cases mz <;> cases mb <;> simp_all [mkExposedFlagSlot, parseExposedFlagSlot]

theorem hidden_flag_disjoint_from_user_var (pfx : FlagPrefix) (t u : String) :
    LoopSlotId.hiddenFlag pfx t ≠ LoopSlotId.userVar u := by
  intro h
  cases h

/-- 3-state hidden execution-status flag stored in IR vreg `flag_v`:
    `0` = uninitialized / 0 iterations (`#outOfBounds`),
    `1` = bound in final iteration (valid value),
    `2` = skipped by a preceding `break` (`#skippedByBreak`). -/
inductive ExecFlag where
  | uninitZero     -- 0
  | boundValid     -- 1
  | skippedByBreak -- 2
  deriving DecidableEq, Repr

def ExecFlag.toI64 : ExecFlag → Nat
  | .uninitZero     => 0
  | .boundValid     => 1
  | .skippedByBreak => 2

def ExecFlag.ofI64 : Nat → Option ExecFlag
  | 0 => some .uninitZero
  | 1 => some .boundValid
  | 2 => some .skippedByBreak
  | _ => none

theorem execFlag_roundtrip (f : ExecFlag) : ExecFlag.ofI64 f.toI64 = some f := by
  cases f <;> rfl

theorem execFlag_toI64_injective {f1 f2 : ExecFlag}
    (h : f1.toI64 = f2.toI64) : f1 = f2 := by
  cases f1 <;> cases f2 <;> simp [ExecFlag.toI64] at h ⊢

/-- Value stored in the lowered loop-carried slot for `.k`.
    Before `.k` is bound, `mk_body_local_placeholder` initializes pointer/heap slots
    to `0`/NULL (`uninitNullPtr`). -/
inductive SlotVal where
  | uninitNullPtr
  | validVal (ty : BaseTy) (payload : Nat)
  deriving DecidableEq, Repr

/-- Lowering helper `promote_to_tagged_box_for`: dereferencing/boxing `uninitNullPtr`
    triggers `nullDerefUB`, whereas boxing `validVal ty p` produces `.val ty p`. -/
def promoteToTaggedBox : SlotVal → TaggedResult
  | .uninitNullPtr  => .nullDerefUB
  | .validVal ty p  => .val ty p

/-- Exact operational model of `wrap_exposed_step_val` in `lower_loop_exposed.zed`
    (lines 419–464):
      1. `IR_CMP flag_v == 1` (`CC_E`)
      2. If `flag_v == 1`: branch to `ok` block, call `promoteToTaggedBox slot`.
      3. Else: branch to `err` block (NEVER reading `slot`):
         - If `mayZero && mayBrk`: `IR_SELECT (flag_v == 2) #skippedByBreak #outOfBounds`
         - Else if `mayZero`: `#outOfBounds`
         - Else: `#skippedByBreak`. -/
def wrapExposedStepIR (mayZero mayBrk : Bool) (flag : ExecFlag) (slot : SlotVal) : TaggedResult :=
  if flag.toI64 == 1 then
    promoteToTaggedBox slot
  else if mayZero && mayBrk then
    if flag.toI64 == 2 then .atom .skippedByBreak else .atom .outOfBounds
  else if mayZero then
    .atom .outOfBounds
  else
    .atom .skippedByBreak

theorem wrapExposedStepIR_bound (mz mb : Bool) (ty : BaseTy) (p : Nat) :
    wrapExposedStepIR mz mb .boundValid (.validVal ty p) = .val ty p := rfl

theorem wrapExposedStepIR_uninit_never_reads_null (mz mb : Bool) (slot : SlotVal) :
    wrapExposedStepIR mz mb .uninitZero slot ≠ .nullDerefUB := by
  cases mz <;> cases mb <;> simp [wrapExposedStepIR, ExecFlag.toI64]

theorem wrapExposedStepIR_skipped_never_reads_null (mz mb : Bool) (slot : SlotVal) :
    wrapExposedStepIR mz mb .skippedByBreak slot ≠ .nullDerefUB := by
  cases mz <;> cases mb <;> simp [wrapExposedStepIR, ExecFlag.toI64]

theorem wrapExposedStepIR_uninit_exact (mb : Bool) (slot : SlotVal) :
    wrapExposedStepIR true mb .uninitZero slot = .atom .outOfBounds := by
  cases mb <;> rfl

theorem wrapExposedStepIR_skipped_exact (mz : Bool) (slot : SlotVal) :
    wrapExposedStepIR mz true .skippedByBreak slot = .atom .skippedByBreak := by
  cases mz <;> rfl

/-! ============================================================================
    SECTION 3: STATIC `while` ITER-0 CONSTANT EVALUATOR (FAIL-CLOSED SOUNDNESS)
    ============================================================================ -/

/-- Integer sub-expressions recognized by `eval_const_int_iter0` (`lower_loop_exposed.zed`). -/
inductive IntExpr where
  | lit (n : Int)
  | var (name : String)
  | arrLen (name : String)
  | neg (e : IntExpr)
  | add (l r : IntExpr)
  | sub (l r : IntExpr)
  | mul (l r : IntExpr)
  deriving DecidableEq, Repr

/-- Comparison operators recognized by `eval_while_proved_true`. -/
inductive CmpOp where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

def evalCmpOp : CmpOp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)

/-- Boolean `while` condition AST recognized by `eval_while_proved_true`. -/
inductive WhileExpr where
  | boolLit (b : Bool)
  | notBool (b : Bool)
  | and (l r : WhileExpr)
  | or  (l r : WhileExpr)
  | cmp (op : CmpOp) (l r : IntExpr)
  | opaqueCond (runtimeVal : Bool)
  deriving DecidableEq, Repr

/-- Concrete runtime environment at loop iteration `0` (`stepVar = 0`). -/
structure ConcreteIter0Env where
  varVal : String → Int
  arrLen : String → Nat

/-- Static compile-time knowledge at loop iteration `0` (`ic0`, `env`, `lv_set`). -/
structure StaticIter0Env where
  knownVar    : String → Option Int
  knownArrLen : String → Option Nat

/-- Consistency invariant between static iter-0 facts and concrete runtime values. -/
structure StaticEnvConsistent (senv : StaticIter0Env) (cenv : ConcreteIter0Env) : Prop where
  var_eq : ∀ x n, senv.knownVar x = some n → cenv.varVal x = n
  len_eq : ∀ x n, senv.knownArrLen x = some n → cenv.arrLen x = n

/-- Concrete evaluation of `IntExpr` at iteration `0`. -/
def evalIntConcrete (cenv : ConcreteIter0Env) : IntExpr → Int
  | .lit n      => n
  | .var x      => cenv.varVal x
  | .arrLen x   => Int.ofNat (cenv.arrLen x)
  | .neg e      => -(evalIntConcrete cenv e)
  | .add l r    => evalIntConcrete cenv l + evalIntConcrete cenv r
  | .sub l r    => evalIntConcrete cenv l - evalIntConcrete cenv r
  | .mul l r    => evalIntConcrete cenv l * evalIntConcrete cenv r

/-- Concrete evaluation of `WhileExpr` at iteration `0`. -/
def evalWhileConcrete (cenv : ConcreteIter0Env) : WhileExpr → Bool
  | .boolLit b      => b
  | .notBool b      => !b
  | .and l r        => evalWhileConcrete cenv l && evalWhileConcrete cenv r
  | .or  l r        => evalWhileConcrete cenv l || evalWhileConcrete cenv r
  | .cmp op l r     => evalCmpOp op (evalIntConcrete cenv l) (evalIntConcrete cenv r)
  | .opaqueCond b   => b

/-- Safe i30 bound check mirroring `const_fits_safe_i30` in `lower_loop_exposed.zed`. -/
def fitsSafeI30 (n : Int) : Bool :=
  decide (-536870912 ≤ n ∧ n ≤ 536870911)

/-- Static bounded-depth constant evaluator mirroring `eval_const_int_iter0`. -/
def evalConstIntIter0 (senv : StaticIter0Env) : Nat → IntExpr → Option Int
  | 0, _ => none
  | _ + 1, .lit n => some n
  | _ + 1, .var x => senv.knownVar x
  | _ + 1, .arrLen x => (senv.knownArrLen x).map Int.ofNat
  | d + 1, .neg e =>
    match evalConstIntIter0 senv d e with
    | some v => if fitsSafeI30 v then some (-v) else none
    | none   => none
  | d + 1, .add l r =>
    match evalConstIntIter0 senv d l, evalConstIntIter0 senv d r with
    | some cl, some cr => if fitsSafeI30 cl && fitsSafeI30 cr then some (cl + cr) else none
    | _, _ => none
  | d + 1, .sub l r =>
    match evalConstIntIter0 senv d l, evalConstIntIter0 senv d r with
    | some cl, some cr => if fitsSafeI30 cl && fitsSafeI30 cr then some (cl - cr) else none
    | _, _ => none
  | d + 1, .mul l r =>
    match evalConstIntIter0 senv d l, evalConstIntIter0 senv d r with
    | some cl, some cr => if fitsSafeI30 cl && fitsSafeI30 cr then some (cl * cr) else none
    | _, _ => none

/-- Static fail-closed prover mirroring `eval_while_proved_true` (`ITER0_MAX_DEPTH = 8`). -/
def evalWhileProvedTrue (senv : StaticIter0Env) : Nat → WhileExpr → Bool
  | 0, _ => false
  | _ + 1, .boolLit b => b
  | _ + 1, .notBool b => !b
  | d + 1, .and l r => evalWhileProvedTrue senv d l && evalWhileProvedTrue senv d r
  | d + 1, .or  l r => evalWhileProvedTrue senv d l || evalWhileProvedTrue senv d r
  | d + 1, .cmp op l r =>
    match evalConstIntIter0 senv d l, evalConstIntIter0 senv d r with
    | some cl, some cr => evalCmpOp op cl cr
    | _, _ => false
  | _ + 1, .opaqueCond _ => false

/-- Optional `while` condition prover mirroring `while_first_iter_proved_true`:
    absent `while` (`none`) always enters iteration `0`. -/
def whileFirstIterProvedTrue (senv : StaticIter0Env) (wc : Option WhileExpr) : Bool :=
  match wc with
  | none   => true
  | some e => evalWhileProvedTrue senv 8 e

theorem evalConstIntIter0_sound {senv : StaticIter0Env} {cenv : ConcreteIter0Env}
    (hcons : StaticEnvConsistent senv cenv) :
    ∀ (d : Nat) (e : IntExpr) (v : Int),
      evalConstIntIter0 senv d e = some v → evalIntConcrete cenv e = v := by
  intro d
  induction d with
  | zero =>
    intro e v h
    simp [evalConstIntIter0] at h
  | succ d ih =>
    intro e v h
    cases e with
    | lit n =>
      simp [evalConstIntIter0] at h
      simp [evalIntConcrete, h]
    | var x =>
      simp [evalConstIntIter0] at h
      exact hcons.var_eq x v h
    | arrLen x =>
      simp [evalConstIntIter0] at h
      cases hlen : senv.knownArrLen x with
      | none => simp [hlen] at h
      | some n =>
        simp [hlen] at h
        have hc := hcons.len_eq x n hlen
        simp [evalIntConcrete, hc, h]
    | neg e1 =>
      simp only [evalConstIntIter0] at h
      cases h1 : evalConstIntIter0 senv d e1 with
      | none => simp [h1] at h
      | some v1 =>
        simp only [h1] at h
        cases hf : fitsSafeI30 v1 with
        | false => simp [hf] at h
        | true =>
          simp [hf] at h
          have ih1 := ih e1 v1 h1
          simp [evalIntConcrete, ih1, h]
    | add l r =>
      simp only [evalConstIntIter0] at h
      cases hl : evalConstIntIter0 senv d l with
      | none => simp [hl] at h
      | some cl =>
        cases hr : evalConstIntIter0 senv d r with
        | none => simp [hl, hr] at h
        | some cr =>
          simp only [hl, hr] at h
          cases hf : (fitsSafeI30 cl && fitsSafeI30 cr) with
          | false => simp [hf] at h
          | true =>
            simp [hf] at h
            have ihl := ih l cl hl
            have ihr := ih r cr hr
            simp [evalIntConcrete, ihl, ihr, h]
    | sub l r =>
      simp only [evalConstIntIter0] at h
      cases hl : evalConstIntIter0 senv d l with
      | none => simp [hl] at h
      | some cl =>
        cases hr : evalConstIntIter0 senv d r with
        | none => simp [hl, hr] at h
        | some cr =>
          simp only [hl, hr] at h
          cases hf : (fitsSafeI30 cl && fitsSafeI30 cr) with
          | false => simp [hf] at h
          | true =>
            simp [hf] at h
            have ihl := ih l cl hl
            have ihr := ih r cr hr
            simp [evalIntConcrete, ihl, ihr, h]
    | mul l r =>
      simp only [evalConstIntIter0] at h
      cases hl : evalConstIntIter0 senv d l with
      | none => simp [hl] at h
      | some cl =>
        cases hr : evalConstIntIter0 senv d r with
        | none => simp [hl, hr] at h
        | some cr =>
          simp only [hl, hr] at h
          cases hf : (fitsSafeI30 cl && fitsSafeI30 cr) with
          | false => simp [hf] at h
          | true =>
            simp [hf] at h
            have ihl := ih l cl hl
            have ihr := ih r cr hr
            simp [evalIntConcrete, ihl, ihr, h]

/-- **Fail-Closed Iter-0 Prover Soundness**: Whenever `evalWhileProvedTrue` returns `true`,
    the concrete `while` condition is guaranteed to evaluate to `true` on iteration `0`. -/
theorem evalWhileProvedTrue_sound {senv : StaticIter0Env} {cenv : ConcreteIter0Env}
    (hcons : StaticEnvConsistent senv cenv) :
    ∀ (d : Nat) (e : WhileExpr),
      evalWhileProvedTrue senv d e = true → evalWhileConcrete cenv e = true := by
  intro d
  induction d with
  | zero =>
    intro e h
    simp [evalWhileProvedTrue] at h
  | succ d ih =>
    intro e h
    cases e with
    | boolLit b =>
      simp [evalWhileProvedTrue] at h
      simp [evalWhileConcrete, h]
    | notBool b =>
      simp [evalWhileProvedTrue] at h
      simp [evalWhileConcrete, h]
    | and l r =>
      simp only [evalWhileProvedTrue, Bool.and_eq_true] at h
      simp only [evalWhileConcrete, Bool.and_eq_true]
      exact ⟨ih l h.1, ih r h.2⟩
    | or l r =>
      simp only [evalWhileProvedTrue, Bool.or_eq_true] at h
      simp only [evalWhileConcrete, Bool.or_eq_true]
      cases h with
      | inl hl => exact Or.inl (ih l hl)
      | inr hr => exact Or.inr (ih r hr)
    | cmp op l r =>
      simp only [evalWhileProvedTrue] at h
      cases hl : evalConstIntIter0 senv d l with
      | none => simp [hl] at h
      | some cl =>
        cases hr : evalConstIntIter0 senv d r with
        | none => simp [hl, hr] at h
        | some cr =>
          simp only [hl, hr] at h
          have ihl := evalConstIntIter0_sound hcons d l cl hl
          have ihr := evalConstIntIter0_sound hcons d r cr hr
          simp [evalWhileConcrete, ihl, ihr, h]
    | opaqueCond b =>
      simp [evalWhileProvedTrue] at h

/-- Corollary: `mayZero = !whileFirstIterProvedTrue` is sound — if `mayZero = false`,
    then either there is no `while` clause or it is concretely `true` at iteration `0`. -/
theorem mayZero_false_guarantees_iter0_entry
    {senv : StaticIter0Env} {cenv : ConcreteIter0Env}
    (hcons : StaticEnvConsistent senv cenv)
    (wc : Option WhileExpr)
    (hnoZero : (!whileFirstIterProvedTrue senv wc) = false) :
    match wc with
    | none   => True
    | some e => evalWhileConcrete cenv e = true := by
  cases wc with
  | none => trivial
  | some e =>
    simp only [whileFirstIterProvedTrue, Bool.not_eq_false'] at hnoZero
    exact evalWhileProvedTrue_sound hcons 8 e hnoZero

/-! ============================================================================
    SECTION 4: LOOP-DEPTH-0 `break` REACHABILITY & NESTED LOOP ISOLATION
    ============================================================================ -/

/-- Simplified loop-body statement AST for loop-depth-0 `break` detection
    (mirrors `loop_body_has_break` and `analyze_loop_break_deps`). -/
inductive BodyStmt where
  | bindExposed (name : String) (ty : BaseTy) (payload : Nat)
  | breakHere (cond : Bool)
  | nestedLoop (innerBody : List BodyStmt)
  | otherStmt
  deriving Repr

/-- Strictly loop-depth-0 check: returns `true` iff a `breakHere` appears at
    depth `0` BEFORE the first `bindExposed target` (never descending into `nestedLoop`). -/
def hasPrecedingDepth0Break (target : String) : List BodyStmt → Bool
  | [] => false
  | .bindExposed nm _ _ :: rest =>
    if nm == target then false else hasPrecedingDepth0Break target rest
  | .breakHere _ :: _ => true
  | .nestedLoop _ :: rest => hasPrecedingDepth0Break target rest
  | .otherStmt :: rest => hasPrecedingDepth0Break target rest

/-- **Nested Loop Break Isolation Theorem**: A `nestedLoop` containing arbitrary
    inner `breakHere` statements NEVER affects `hasPrecedingDepth0Break` for the
    enclosing loop. -/
theorem nested_loop_break_isolated (target : String)
    (inner : List BodyStmt) (rest : List BodyStmt) :
    hasPrecedingDepth0Break target (.nestedLoop inner :: rest) =
    hasPrecedingDepth0Break target rest := rfl

/-- Executing a single iteration's body for target binding `target`
    (with nested loops transparent to the enclosing loop's control flow).
    Returns:
      - `some (ty, payload)` if `target` was bound before any firing depth-0 `break`
      - `none` if a depth-0 `breakHere true` fired before `target` was bound. -/
inductive SingleIterOutcome where
  | boundContinue (ty : BaseTy) (payload : Nat)
  | boundThenBreak (ty : BaseTy) (payload : Nat)
  | breakBeforeBind
  deriving DecidableEq, Repr

/-- Checks if a depth-0 `breakHere true` fires in the remainder of the body. -/
def restFiresBreak : List BodyStmt → Bool
  | [] => false
  | .breakHere true :: _ => true
  | .breakHere false :: rest => restFiresBreak rest
  | .bindExposed _ _ _ :: rest => restFiresBreak rest
  | .nestedLoop _ :: rest => restFiresBreak rest
  | .otherStmt :: rest => restFiresBreak rest

/-- Concrete single-iteration execution for target binding `target` assuming `target`
    is defined in the body with base type `baseTy`. -/
def execBodyForTarget (target : String) : List BodyStmt → Option SingleIterOutcome
  | [] => none
  | .bindExposed nm ty p :: rest =>
    if nm == target then
      if restFiresBreak rest then some (.boundThenBreak ty p)
      else some (.boundContinue ty p)
    else
      execBodyForTarget target rest
  | .breakHere true :: _ => some .breakBeforeBind
  | .breakHere false :: rest => execBodyForTarget target rest
  | .nestedLoop _ :: rest => execBodyForTarget target rest
  | .otherStmt :: rest => execBodyForTarget target rest

/-- **Static Break-Skip Soundness**: If `execBodyForTarget` exits via `.breakBeforeBind`,
    then `hasPrecedingDepth0Break` MUST have returned `true` (so `mayBrk = true`). -/
theorem breakBeforeBind_implies_hasPrecedingDepth0Break (target : String) :
    ∀ (body : List BodyStmt),
      execBodyForTarget target body = some .breakBeforeBind →
      hasPrecedingDepth0Break target body = true := by
  intro body
  induction body with
  | nil =>
    intro h
    simp [execBodyForTarget] at h
  | cons s rest ih =>
    intro h
    cases s with
    | bindExposed nm ty p =>
      simp only [execBodyForTarget] at h
      cases hnm : (nm == target) with
      | true =>
        simp only [hnm, ↓reduceIte] at h
        cases hrb : restFiresBreak rest <;> simp [hrb] at h
      | false =>
        simp only [hnm, Bool.false_eq_true, ↓reduceIte] at h
        simp only [hasPrecedingDepth0Break, hnm, Bool.false_eq_true, ↓reduceIte]
        exact ih h
    | breakHere c =>
      simp [hasPrecedingDepth0Break]
    | nestedLoop inner =>
      simp only [execBodyForTarget] at h
      simp only [hasPrecedingDepth0Break]
      exact ih h
    | otherStmt =>
      simp only [execBodyForTarget] at h
      simp only [hasPrecedingDepth0Break]
      exact ih h

/-! ============================================================================
    SECTION 5: MULTI-ITERATION OPERATIONAL SEMANTICS & INVARIANT PRESERVATION
    ============================================================================ -/

/-- Runtime state of the loop-carried slot and hidden S79 status flag for `.k`,
    paired with ghost execution-history fields for proving exactness. -/
structure LoopRuntimeState where
  slot             : SlotVal
  flag             : ExecFlag
  itersEntered     : Nat
  lastBoundPayload : Option Nat
  exitedByPreBreak : Bool
  deriving DecidableEq, Repr

/-- Initial state before iteration `0` (`mk_body_local_placeholder` + `irb_const_i64 0`). -/
def initLoopRuntimeState : LoopRuntimeState :=
  { slot             := .uninitNullPtr
  , flag             := .uninitZero
  , itersEntered     := 0
  , lastBoundPayload := none
  , exitedByPreBreak := false }

/-- Break trampoline transition (`open_break_flag_trampoline` / `replace_break_flag_vregs`):
    routes every preceding `break` through `two_v = 2` (`ExecFlag.skippedByBreak`),
    overwriting any stale `boundValid (1)` flag from prior iterations. -/
def applyBreakTrampoline (st : LoopRuntimeState) : LoopRuntimeState :=
  { st with
      flag             := .skippedByBreak
      itersEntered     := st.itersEntered + 1
      exitedByPreBreak := true }

/-- Transition for one executed iteration of the loop body. -/
def stepLoopRuntime (st : LoopRuntimeState) (out : SingleIterOutcome) :
    LoopRuntimeState × Bool :=
  match out with
  | .boundContinue ty p =>
    ({ slot             := .validVal ty p
     , flag             := .boundValid
     , itersEntered     := st.itersEntered + 1
     , lastBoundPayload := some p
     , exitedByPreBreak := false }, true) -- continue to next iter
  | .boundThenBreak ty p =>
    ({ slot             := .validVal ty p
     , flag             := .boundValid
     , itersEntered     := st.itersEntered + 1
     , lastBoundPayload := some p
     , exitedByPreBreak := false }, false) -- exit loop with bound value
  | .breakBeforeBind =>
    (applyBreakTrampoline st, false) -- exit loop via break trampoline (`flag := 2`)

/-- Multi-iteration execution over a finite trace of iterations (where the `while`
    condition held for each element of `trace`, and became `false` after `trace`,
    or a `break` exited early). -/
def runLoopTrace (st : LoopRuntimeState) : List SingleIterOutcome → LoopRuntimeState
  | [] => st
  | o :: rest =>
    let (st', cont) := stepLoopRuntime st o
    if cont then runLoopTrace st' rest else st'

/-- Well-typedness of every bound value in a trace with respect to `baseTy`. -/
def TraceTyped (baseTy : BaseTy) : List SingleIterOutcome → Prop
  | [] => True
  | .boundContinue ty _ :: rest  => ty = baseTy ∧ TraceTyped baseTy rest
  | .boundThenBreak ty _ :: rest => ty = baseTy ∧ TraceTyped baseTy rest
  | .breakBeforeBind :: rest     => TraceTyped baseTy rest

/-- Whether a trace can ever execute a `breakBeforeBind` before stopping. -/
def TraceHasPreBreak : List SingleIterOutcome → Bool
  | [] => false
  | .boundContinue _ _ :: rest => TraceHasPreBreak rest
  | .boundThenBreak _ _ :: _   => false
  | .breakBeforeBind :: _      => true

/-- Core S79 Loop State Invariant connecting `flag`, `slot`, `itersEntered`, and
    `exitedByPreBreak`. -/
structure LoopStateInv (baseTy : BaseTy) (st : LoopRuntimeState) : Prop where
  bound_implies_valid :
    st.flag = .boundValid →
    ∃ p, st.slot = .validVal baseTy p ∧ st.lastBoundPayload = some p ∧ st.itersEntered ≥ 1
  uninit_iff_zero_iters :
    st.flag = .uninitZero ↔ st.itersEntered = 0
  skipped_iff_preBreak :
    st.flag = .skippedByBreak ↔ st.exitedByPreBreak = true
  preBreak_implies_entered :
    st.exitedByPreBreak = true → st.itersEntered ≥ 1

theorem initLoopRuntimeState_inv (baseTy : BaseTy) :
    LoopStateInv baseTy initLoopRuntimeState where
  bound_implies_valid := by intro h; cases h
  uninit_iff_zero_iters := by simp [initLoopRuntimeState]
  skipped_iff_preBreak := by simp [initLoopRuntimeState]
  preBreak_implies_entered := by intro h; cases h

theorem stepLoopRuntime_preserves_inv {baseTy : BaseTy} {st : LoopRuntimeState}
    (hinv : LoopStateInv baseTy st) (o : SingleIterOutcome)
    (ht : match o with
          | .boundContinue ty _  => ty = baseTy
          | .boundThenBreak ty _ => ty = baseTy
          | .breakBeforeBind     => True) :
    LoopStateInv baseTy (stepLoopRuntime st o).1 := by
  cases o with
  | boundContinue ty p =>
    simp only at ht
    subst ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨p, rfl, rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    · simp [stepLoopRuntime]
    · simp [stepLoopRuntime]
    · intro h; simp [stepLoopRuntime] at h
  | boundThenBreak ty p =>
    simp only at ht
    subst ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨p, rfl, rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
    · simp [stepLoopRuntime]
    · simp [stepLoopRuntime]
    · intro h; simp [stepLoopRuntime] at h
  | breakBeforeBind =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; simp [stepLoopRuntime, applyBreakTrampoline] at h
    · simp [stepLoopRuntime, applyBreakTrampoline]
    · simp [stepLoopRuntime, applyBreakTrampoline]
    · intro _; simp [stepLoopRuntime, applyBreakTrampoline]

theorem runLoopTrace_preserves_inv {baseTy : BaseTy} :
    ∀ (trace : List SingleIterOutcome) (st : LoopRuntimeState),
      LoopStateInv baseTy st →
      TraceTyped baseTy trace →
      LoopStateInv baseTy (runLoopTrace st trace) := by
  intro trace
  induction trace with
  | nil =>
    intro st hinv _
    exact hinv
  | cons o rest ih =>
    intro st hinv hty
    cases o with
    | boundContinue ty p =>
      simp only [TraceTyped] at hty
      have hst' := stepLoopRuntime_preserves_inv hinv (.boundContinue ty p) hty.1
      simpa [runLoopTrace, stepLoopRuntime] using ih _ hst' hty.2
    | boundThenBreak ty p =>
      simp only [TraceTyped] at hty
      have hst' := stepLoopRuntime_preserves_inv hinv (.boundThenBreak ty p) hty.1
      simpa [runLoopTrace, stepLoopRuntime] using hst'
    | breakBeforeBind =>
      simp only [TraceTyped] at hty
      have hst' := stepLoopRuntime_preserves_inv hinv .breakBeforeBind trivial
      simpa [runLoopTrace, stepLoopRuntime] using hst'

/-- Exact characterization of `exitedByPreBreak` after running a trace from `initLoopRuntimeState`. -/
theorem runLoopTrace_preBreak_iff :
    ∀ (trace : List SingleIterOutcome) (st : LoopRuntimeState),
      st.exitedByPreBreak = false →
      (runLoopTrace st trace).exitedByPreBreak = TraceHasPreBreak trace := by
  intro trace
  induction trace with
  | nil =>
    intro st h
    simpa [runLoopTrace, TraceHasPreBreak] using h
  | cons o rest ih =>
    intro st _
    cases o with
    | boundContinue ty p =>
      simpa [runLoopTrace, stepLoopRuntime, TraceHasPreBreak] using ih _ rfl
    | boundThenBreak ty p =>
      simp [runLoopTrace, stepLoopRuntime, TraceHasPreBreak]
    | breakBeforeBind =>
      simp [runLoopTrace, stepLoopRuntime, applyBreakTrampoline, TraceHasPreBreak]

/-- Exact characterization of zero iterations: `itersEntered = 0` iff `trace = []`. -/
theorem runLoopTrace_zero_iters_iff (trace : List SingleIterOutcome) :
    (runLoopTrace initLoopRuntimeState trace).itersEntered = 0 ↔ trace = [] := by
  cases trace with
  | nil => simp [runLoopTrace, initLoopRuntimeState]
  | cons o rest =>
    constructor
    · intro h
      have hpos : (runLoopTrace initLoopRuntimeState (o :: rest)).itersEntered ≥ 1 := by
        cases o with
        | boundContinue ty p =>
          have hge : ∀ (r : List SingleIterOutcome) (s : LoopRuntimeState),
              s.itersEntered ≥ 1 → (runLoopTrace s r).itersEntered ≥ 1 := by
            intro r
            induction r with
            | nil => intro s hs; exact hs
            | cons o2 r2 ih2 =>
              intro s hs
              cases o2 with
              | boundContinue _ _ =>
                simpa [runLoopTrace, stepLoopRuntime] using ih2 _ (by simp)
              | boundThenBreak _ _ =>
                simp [runLoopTrace, stepLoopRuntime]
              | breakBeforeBind =>
                simp [runLoopTrace, stepLoopRuntime, applyBreakTrampoline]
          simpa [runLoopTrace, stepLoopRuntime] using hge rest _ (by simp [initLoopRuntimeState])
        | boundThenBreak ty p =>
          simp [runLoopTrace, stepLoopRuntime, initLoopRuntimeState]
        | breakBeforeBind =>
          simp [runLoopTrace, stepLoopRuntime, applyBreakTrampoline, initLoopRuntimeState]
      omega
    · intro h; cases h

/-! ============================================================================
    SECTION 6: MASTER SOUNDNESS THEOREM (S79 ZERO-ITER OOB & BREAK TYPING)
    ============================================================================ -/

/-- Static analysis soundness contract linking the compiler's `(mayZero, mayBrk)`
    decisions to the concrete execution `trace`. -/
structure StaticS79Sound (mayZero mayBrk : Bool) (trace : List SingleIterOutcome) : Prop where
  zero_covered : trace = [] → mayZero = true
  brk_covered  : TraceHasPreBreak trace = true → mayBrk = true

/-- **Master Soundness Theorem (`loop_step_field_zero_iter_oob_and_break_sound`)**:
    For ANY base type `baseTy`, static flags `(mayZero, mayBrk)` satisfying
    `StaticS79Sound`, well-typed execution trace `trace`, and exhaustive handler `h`:
      1. **Type Soundness**: `wrapExposedStepIR` produces a result inhabiting
         `T | (if mayZero then #outOfBounds) | (if mayBrk then #skippedByBreak)`.
      2. **Memory Safety**: Zero NULL-pointer dereference UB (`res ≠ .nullDerefUB`).
      3. **Zero-Iteration Exactness**: If `trace = []`, then `res = .atom .outOfBounds`.
      4. **Preceding-Break Exactness**: If `TraceHasPreBreak trace = true`, then
         `res = .atom .skippedByBreak` (even after prior iterations bound `.k`).
      5. **Bound-Value Exactness**: If `trace ≠ []` and `TraceHasPreBreak trace = false`,
         then `res = .val baseTy p` for the exact final bound payload `p`.
      6. **Exhaustive Handler Safety**: `handleResult h res = true`. -/
theorem loop_step_field_zero_iter_oob_and_break_sound
    (baseTy : BaseTy) (mayZero mayBrk : Bool)
    (trace : List SingleIterOutcome) (h : HandlerSet)
    (hstat : StaticS79Sound mayZero mayBrk trace)
    (htyped : TraceTyped baseTy trace)
    (hexh : checkExhaustive (widenStepFieldType baseTy mayZero mayBrk) h = true) :
    let finalSt := runLoopTrace initLoopRuntimeState trace
    let res := wrapExposedStepIR mayZero mayBrk finalSt.flag finalSt.slot
    let ty  := widenStepFieldType baseTy mayZero mayBrk
    Inhabits ty res ∧
    res ≠ .nullDerefUB ∧
    (trace = [] → res = .atom .outOfBounds) ∧
    (TraceHasPreBreak trace = true → res = .atom .skippedByBreak) ∧
    (trace ≠ [] → TraceHasPreBreak trace = false →
      ∃ p, finalSt.lastBoundPayload = some p ∧ res = .val baseTy p) ∧
    handleResult h res = true := by
  intro finalSt res ty
  have hinv : LoopStateInv baseTy finalSt :=
    runLoopTrace_preserves_inv trace initLoopRuntimeState (initLoopRuntimeState_inv baseTy) htyped
  have hpre : finalSt.exitedByPreBreak = TraceHasPreBreak trace :=
    runLoopTrace_preBreak_iff trace initLoopRuntimeState rfl
  have hzero : finalSt.itersEntered = 0 ↔ trace = [] :=
    runLoopTrace_zero_iters_iff trace
  have hinh : Inhabits ty res := by
    cases hfl : finalSt.flag with
    | boundValid =>
      obtain ⟨p, hslot, _, _⟩ := hinv.bound_implies_valid hfl
      simp [res, ty, widenStepFieldType, wrapExposedStepIR, hfl, hslot,
            ExecFlag.toI64, promoteToTaggedBox, Inhabits]
    | uninitZero =>
      have hz0 : finalSt.itersEntered = 0 := hinv.uninit_iff_zero_iters.mp hfl
      have htr : trace = [] := hzero.mp hz0
      have hmz : mayZero = true := hstat.zero_covered htr
      have hres : res = .atom .outOfBounds := by
        simp only [res, hfl, hmz]
        exact wrapExposedStepIR_uninit_exact mayBrk finalSt.slot
      simp [hres, ty, widenStepFieldType, Inhabits, hmz]
    | skippedByBreak =>
      have hpb : finalSt.exitedByPreBreak = true := hinv.skipped_iff_preBreak.mp hfl
      have htb : TraceHasPreBreak trace = true := by rw [← hpre]; exact hpb
      have hmb : mayBrk = true := hstat.brk_covered htb
      have hres : res = .atom .skippedByBreak := by
        simp only [res, hfl, hmb]
        exact wrapExposedStepIR_skipped_exact mayZero finalSt.slot
      simp [hres, ty, widenStepFieldType, Inhabits, hmb]
  have hnoUb : res ≠ .nullDerefUB := inhabits_no_ub hinh
  have hZeroExact : trace = [] → res = .atom .outOfBounds := by
    intro htr
    have hmz : mayZero = true := hstat.zero_covered htr
    have hz0 : finalSt.itersEntered = 0 := hzero.mpr htr
    have hfl : finalSt.flag = .uninitZero := hinv.uninit_iff_zero_iters.mpr hz0
    simp only [res, hfl, hmz]
    exact wrapExposedStepIR_uninit_exact mayBrk finalSt.slot
  have hBrkExact : TraceHasPreBreak trace = true → res = .atom .skippedByBreak := by
    intro htb
    have hmb : mayBrk = true := hstat.brk_covered htb
    have hpb : finalSt.exitedByPreBreak = true := by rw [hpre]; exact htb
    have hfl : finalSt.flag = .skippedByBreak := hinv.skipped_iff_preBreak.mpr hpb
    simp only [res, hfl, hmb]
    exact wrapExposedStepIR_skipped_exact mayZero finalSt.slot
  have hBoundExact : trace ≠ [] → TraceHasPreBreak trace = false →
      ∃ p, finalSt.lastBoundPayload = some p ∧ res = .val baseTy p := by
    intro hne hnb
    have hfl : finalSt.flag = .boundValid := by
      cases hfl' : finalSt.flag with
      | boundValid => rfl
      | uninitZero =>
        have hz0 : finalSt.itersEntered = 0 := hinv.uninit_iff_zero_iters.mp hfl'
        exact absurd (hzero.mp hz0) hne
      | skippedByBreak =>
        have hpb : finalSt.exitedByPreBreak = true := hinv.skipped_iff_preBreak.mp hfl'
        rw [hpre, hnb] at hpb
        cases hpb
    obtain ⟨p, hslot, hlast, _⟩ := hinv.bound_implies_valid hfl
    exact ⟨p, hlast, by simp [res, wrapExposedStepIR, hfl, hslot, ExecFlag.toI64, promoteToTaggedBox]⟩
  have hHandled : handleResult h res = true := checkExhaustive_sound hexh hinh
  exact ⟨hinh, hnoUb, hZeroExact, hBrkExact, hBoundExact, hHandled⟩

/-- **Unguarded Fast-Path Soundness**: When `mayZero = false` and `mayBrk = false`,
    `flag = boundValid` holds unconditionally and direct `promoteToTaggedBox` returns
    `.val baseTy p` with zero union overhead and zero NULL-deref UB. -/
theorem unguarded_fast_path_sound
    (baseTy : BaseTy) (trace : List SingleIterOutcome)
    (hstat : StaticS79Sound false false trace)
    (htyped : TraceTyped baseTy trace) :
    let finalSt := runLoopTrace initLoopRuntimeState trace
    finalSt.flag = .boundValid ∧
    ∃ p, promoteToTaggedBox finalSt.slot = .val baseTy p ∧
         finalSt.lastBoundPayload = some p := by
  intro finalSt
  have hinv := runLoopTrace_preserves_inv trace initLoopRuntimeState (initLoopRuntimeState_inv baseTy) htyped
  have hpre := runLoopTrace_preBreak_iff trace initLoopRuntimeState rfl
  have hzero := runLoopTrace_zero_iters_iff trace
  have hfl : finalSt.flag = .boundValid := by
    cases hfl' : finalSt.flag with
    | boundValid => rfl
    | uninitZero =>
      have hmz := hstat.zero_covered (hzero.mp (hinv.uninit_iff_zero_iters.mp hfl'))
      cases hmz
    | skippedByBreak =>
      have htb : TraceHasPreBreak trace = true := by
        rw [← hpre]; exact hinv.skipped_iff_preBreak.mp hfl'
      have hmb := hstat.brk_covered htb
      cases hmb
  obtain ⟨p, hslot, hlast, _⟩ := hinv.bound_implies_valid hfl
  exact ⟨hfl, p, by change promoteToTaggedBox (runLoopTrace initLoopRuntimeState trace).slot = _; rw [hslot]; rfl, hlast⟩

/-! ============================================================================
    SECTION 7: POSITIVE WITNESSES & NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Positive Witness 1: Zero-iteration `while t < 0` loop produces `#outOfBounds`
    and never dereferences the uninitialized `str` NULL pointer placeholder. -/
theorem witness_zero_iter_while_false_returns_oob :
    let finalSt := runLoopTrace initLoopRuntimeState []
    wrapExposedStepIR true false finalSt.flag finalSt.slot = .atom .outOfBounds ∧
    finalSt.slot = .uninitNullPtr := by
  exact ⟨rfl, rfl⟩

/-- Positive Witness 2: Iteration-0 `break` before `.k` produces `#skippedByBreak`
    (not `#outOfBounds` and not NULL deref). -/
theorem witness_iter0_break_returns_skipped :
    let finalSt := runLoopTrace initLoopRuntimeState [.breakBeforeBind]
    wrapExposedStepIR true true finalSt.flag finalSt.slot = .atom .skippedByBreak := by
  rfl

/-- Positive Witness 3: Iteration-1 `break` before `.k` overrides the stale value `42`
    bound on iteration `0` via the break trampoline, returning `#skippedByBreak`. -/
theorem witness_iter1_break_overrides_stale_val :
    let finalSt := runLoopTrace initLoopRuntimeState [.boundContinue .int 42, .breakBeforeBind]
    finalSt.flag = .skippedByBreak ∧
    wrapExposedStepIR true true finalSt.flag finalSt.slot = .atom .skippedByBreak := by
  exact ⟨rfl, rfl⟩

/-- Positive Witness 4: Iteration-0 `while t < 3` proved true by `evalWhileProvedTrue`. -/
theorem witness_while_iter0_proved_true :
    let senv : StaticIter0Env :=
      { knownVar := fun x => if x == "t" then some 0 else none
      , knownArrLen := fun _ => none }
    evalWhileProvedTrue senv 8 (.cmp .lt (.var "t") (.lit 3)) = true := by
  rfl

/-- **Negative Control 1 (Unguarded Zero-Iteration NULL Dereference)**:
    Removing the `flag == 1` guard and directly calling `promoteToTaggedBox` on a
    0-iteration loop triggers `.nullDerefUB` (reproducing the pre-S79 segfault on
    `r.k.byte_len` / `r.k.len` / `1r / 3r` when `n == 0`). -/
theorem neg_ctrl_1_unguarded_zero_iter_null_deref :
    let finalSt := runLoopTrace initLoopRuntimeState []
    promoteToTaggedBox finalSt.slot = .nullDerefUB := by
  rfl

/-- **Negative Control 2 (Missing `mayZero` Misreports `#skippedByBreak` on 0-Iter)**:
    If a buggy compiler omits `mayZero` (`mayZero = false, mayBrk = true`) on a loop
    that executes `0` iterations, `wrapExposedStepIR` misreports `.atom .skippedByBreak`
    instead of `.atom .outOfBounds`! -/
theorem neg_ctrl_2_missing_mayZero_misreports_skipped :
    let finalSt := runLoopTrace initLoopRuntimeState []
    wrapExposedStepIR false true finalSt.flag finalSt.slot = .atom .skippedByBreak ∧
    wrapExposedStepIR false true finalSt.flag finalSt.slot ≠ .atom .outOfBounds := by
  decide

/-- **Negative Control 3 (Missing `mayBrk` Misreports `#outOfBounds` on Preceding Break)**:
    If a buggy compiler omits `mayBrk` (`mayZero = true, mayBrk = false`) on a loop
    whose `break` precedes `.k`, `wrapExposedStepIR` misreports `.atom .outOfBounds`
    instead of `.atom .skippedByBreak`! -/
theorem neg_ctrl_3_missing_mayBrk_misreports_oob :
    let finalSt := runLoopTrace initLoopRuntimeState [.breakBeforeBind]
    wrapExposedStepIR true false finalSt.flag finalSt.slot = .atom .outOfBounds ∧
    wrapExposedStepIR true false finalSt.flag finalSt.slot ≠ .atom .skippedByBreak := by
  decide

/-- **Negative Control 4 (Missing Break Trampoline Leaks Stale Value)**:
    A buggy break transition that exits WITHOUT setting `flag := .skippedByBreak`
    after iteration `0` bound `.k = 42` silently leaks stale `.val .int 42` instead
    of `.atom .skippedByBreak`! -/
def buggyRunWithoutTrampoline (st : LoopRuntimeState) : List SingleIterOutcome → LoopRuntimeState
  | [] => st
  | .boundContinue ty p :: rest =>
    buggyRunWithoutTrampoline (stepLoopRuntime st (.boundContinue ty p)).1 rest
  | .boundThenBreak ty p :: _ =>
    (stepLoopRuntime st (.boundThenBreak ty p)).1
  | .breakBeforeBind :: _ =>
    st -- BUG: forgets to set `flag := .skippedByBreak`!

theorem neg_ctrl_4_missing_trampoline_leaks_stale_value :
    let buggySt := buggyRunWithoutTrampoline initLoopRuntimeState
      [.boundContinue .int 42, .breakBeforeBind]
    wrapExposedStepIR true true buggySt.flag buggySt.slot = .val .int 42 ∧
    wrapExposedStepIR true true buggySt.flag buggySt.slot ≠ .atom .skippedByBreak := by
  decide

/-- **Negative Control 5 (Partial Handler Rejected by Exhaustiveness Check)**:
    When `r.k : int | #outOfBounds | #skippedByBreak`, handling ONLY `#outOfBounds`
    or ONLY `#skippedByBreak` is rejected (`checkExhaustive = false`, modeling
    `E_UNHANDLED_FAILURE`). -/
theorem neg_ctrl_5_partial_handlers_rejected :
    let ty := widenStepFieldType .int true true
    checkExhaustive ty { handlesOob := true,  handlesBrk := false } = false ∧
    checkExhaustive ty { handlesOob := false, handlesBrk := true  } = false ∧
    checkExhaustive ty { handlesOob := false, handlesBrk := false } = false := by
  decide

/-- **Negative Control 6 (Unsound Iter-0 Prover Violates Zero-Iteration Safety)**:
    A buggy static `while` prover that defaults unknown variables to `1` falsely
    proves `while t < n` true at iter 0, violating `evalWhileConcrete` when `n = 0`. -/
def buggyEvalConstInt (senv : StaticIter0Env) : IntExpr → Int
  | .lit n    => n
  | .var x    => (senv.knownVar x).getD 1 -- BUG: defaults unknown `n` to `1`!
  | .arrLen x => Int.ofNat ((senv.knownArrLen x).getD 1)
  | .neg e    => -(buggyEvalConstInt senv e)
  | .add l r  => buggyEvalConstInt senv l + buggyEvalConstInt senv r
  | .sub l r  => buggyEvalConstInt senv l - buggyEvalConstInt senv r
  | .mul l r  => buggyEvalConstInt senv l * buggyEvalConstInt senv r

theorem neg_ctrl_6_unsound_iter0_prover_refuted :
    let senv : StaticIter0Env :=
      { knownVar := fun x => if x == "t" then some 0 else none
      , knownArrLen := fun _ => none }
    let cenv : ConcreteIter0Env :=
      { varVal := fun _ => 0 -- `t = 0`, `n = 0`!
      , arrLen := fun _ => 0 }
    let cond : WhileExpr := .cmp .lt (.var "t") (.var "n")
    StaticEnvConsistent senv cenv ∧
    evalCmpOp .lt (buggyEvalConstInt senv (.var "t")) (buggyEvalConstInt senv (.var "n")) = true ∧
    evalWhileConcrete cenv cond = false ∧
    evalWhileProvedTrue senv 8 cond = false := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl, rfl⟩
  · intro x n hx
    cases hxt : (x == "t") with
    | true =>
      simp [hxt] at hx
      exact hx
    | false =>
      simp [hxt] at hx
  · intro x n hx
    cases hx

/-! ============================================================================
    SECTION 8: ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.loop_step_field_zero_iter_oob_and_break_sound
#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.evalWhileProvedTrue_sound
#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.breakBeforeBind_implies_hasPrecedingDepth0Break
#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.unguarded_fast_path_sound
#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.neg_ctrl_1_unguarded_zero_iter_null_deref
#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.neg_ctrl_2_missing_mayZero_misreports_skipped
#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.neg_ctrl_3_missing_mayBrk_misreports_oob
#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.neg_ctrl_4_missing_trampoline_leaks_stale_value
#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.neg_ctrl_5_partial_handlers_rejected
#print axioms ZedVerify.LoopStepFieldZeroIterOobSound.neg_ctrl_6_unsound_iter0_prover_refuted

end ZedVerify.LoopStepFieldZeroIterOobSound
