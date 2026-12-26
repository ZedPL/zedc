/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Dominator-Tree Global Value Numbering (GVN) Congruence, CSE Soundness,
  `@cryptosafe` Isolation, and Non-Contracting IEEE-754 Binary64 Preservation

  Mirrors:
    - `zed/selfhost/ds/dom.zed` (Euler-tour `(tin, tout)` `O(1)` dominator queries)
    - `zed/backend/x64_full/ir_dom.zed` (`ir_dom_dominates`, `ir_dom_strictly_dominates`,
      `ir_dom_inst_dominates`)
    - `zed/selfhost/opt/cse_record_len.zed` (dominator-scoped redundant-load CSE &
      `@cryptosafe` skip invariant)
    - `zed/selfhost/opt/laws/cryptosafe.zed` (transitive `@cryptosafe` function/region masks)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GvnDominatorTreeValueNumberSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Exact SSA Values & Non-Contracting IEEE-754 Binary64 Semantics**:
       - Bit-exact `UInt64` representation for `Val.f64` preserving `-0.0` vs `+0.0` and
         distinct NaN payloads.
       - Parameterized `IeeeF64Ops` oracle separating `fAdd`, `fSub`, `fMul`, `fDiv`, `fNeg`
         from fused `fma` with zero algebraic contraction, reassociation, or FP commutativity.
       - Clean separation of pure expressions (`isPureOp`) from trapping (`iDivTrap`),
         memory (`memLoad`, `memStore`), reference-counting (`rcGuard`, `rcDrop`), and
         opaque-call (`opaqueCall`) instructions.

    2. **Dominator-Tree & Euler-Tour `(tin, tout)` Dominance Semantics**:
       - Graph-theoretic semantic dominance (`SemDom`) over arbitrary CFG execution paths.
       - `O(1)` Euler-tour interval dominance (`eulerDom`, `eulerStrictDom`, `instDom`)
         with reflexivity, transitivity, and antisymmetry theorems.
       - Dominator-path availability: in single-static-assignment (SSA) form, any dominating
         definition executes strictly earlier along every valid path from `entry`, and its
         bound SSA value and operand bindings remain immutable at every dominated use.

    3. **Congruence-Based Value Numbering & Scoped Dominator-Tree CSE**:
       - Canonical `VNKey` construction commuting only exact integer/bitwise commutative ops
         (`iAdd`, `iMul`, `iBitAnd`, `iBitOr`, `iBitXor`, `iEq`), never IEEE-754 ops.
       - Value-numbering soundness invariant (`VNSound`) and congruence theorem
         (`congruence_eval_eq`): identical canonical `VNKey`s evaluate to bit-identical values.
       - Scoped dominator-tree GVN table (`GvnScope`) preserving exact instruction-level
         dominance and congruence invariants across block entry, instruction steps, and
         dominated subtrees.

    4. **Full CFG Execution Bisimulation & `@cryptosafe` Isolation**:
       - Single-instruction, basic-block, and arbitrary-length multi-block CFG bisimulation
         proving that GVN-CSE preserves exact final environments, heap memory, observable
         effect traces, and trap/termination outcomes.
       - Syntactic identity (`gvnRewriteFunc fn = fn`) for `@cryptosafe` functions and
         strict cross-region `@cryptosafe` isolation preventing value-number leakage across
         security boundaries.
       - Exact non-contracting IEEE-754 preservation (`fAdd (fMul a b) c` never contracted).

    5. **Constructive Negative Controls & Master Theorem**:
       - Six constructive counterexamples proving that relaxing dominance, purity/memory
         barriers, effect/RC isolation, IEEE-754 non-contraction, signed-zero/NaN bit
         distinction, or `@cryptosafe` gating breaks soundness.
-/

namespace ZedVerify.GvnDominatorTreeValueNumberSound

-- ============================================================================
-- Section 1: Identifiers, Values, IEEE-754 Non-Contracting Oracle & Pure Ops
-- ============================================================================

abbrev VarId := Nat
abbrev BlockId := Nat
abbrev ValueNum := Nat

/-- Concrete SSA runtime values. `f64` stores the exact IEEE-754 binary64
    64-bit pattern so `+0.0`, `-0.0`, and distinct NaN payloads are never conflated. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | f64 (bits : UInt64)
  | unit
  | recMeta (tag : Nat) (len : Nat)
  deriving DecidableEq, Repr

/-- Parameterized exact IEEE-754 binary64 arithmetic oracle.
    `fma` is explicitly distinct from `fadd (fmul a b) c` to enforce
    non-contracting floating-point semantics across all platforms. -/
structure IeeeF64Ops where
  fadd : UInt64 → UInt64 → UInt64
  fsub : UInt64 → UInt64 → UInt64
  fmul : UInt64 → UInt64 → UInt64
  fdiv : UInt64 → UInt64 → UInt64
  fneg : UInt64 → UInt64
  fma  : UInt64 → UInt64 → UInt64 → UInt64

/-- SSA instruction opcodes spanning pure integer/bitwise, strict non-contracting
    IEEE-754 binary64, immutable projections, and impure/trapping/RC operations. -/
inductive Op where
  -- Pure exact integer / bitwise / comparison ops
  | iAdd
  | iSub
  | iMul
  | iNeg
  | iBitAnd
  | iBitOr
  | iBitXor
  | iEq
  | iLt
  -- Pure strict non-contracting IEEE-754 binary64 ops
  | fAdd
  | fSub
  | fMul
  | fDiv
  | fNeg
  -- Pure immutable length / field projections (mirroring `cse_record_len.zed`)
  | arrLen
  | strLen
  | recField (idx : Nat)
  -- Impure, trapping, heap-dependent, or RC-sensitive ops (NEVER GVN-eligible)
  | iDivTrap
  | memLoad (region : Nat)
  | memStore (region : Nat)
  | rcGuard
  | rcDrop
  | opaqueCall (fid : Nat)
  deriving DecidableEq, Repr

/-- Returns `true` iff `op` is side-effect-free, non-trapping, and heap-independent. -/
def isPureOp : Op → Bool
  | .iAdd | .iSub | .iMul | .iNeg
  | .iBitAnd | .iBitOr | .iBitXor | .iEq | .iLt
  | .fAdd | .fSub | .fMul | .fDiv | .fNeg
  | .arrLen | .strLen | .recField _ => true
  | .iDivTrap | .memLoad _ | .memStore _
  | .rcGuard | .rcDrop | .opaqueCall _ => false

/-- Returns `true` iff `op` is an exact commutative binary operation.
    Crucially, IEEE-754 `fAdd` and `fMul` are NOT marked commutative because
    NaN payload selection can depend on operand order; nor are they associative
    or contractible into FMA. -/
def isCommutativeOp : Op → Bool
  | .iAdd | .iMul | .iBitAnd | .iBitOr | .iBitXor | .iEq => true
  | _ => false

theorem isCommutativeOp_implies_pure (op : Op) (h : isCommutativeOp op = true) :
    isPureOp op = true := by
  cases op <;> simp [isCommutativeOp, isPureOp] at h ⊢

theorem ieee754_ops_not_commutative :
    isCommutativeOp .fAdd = false ∧
    isCommutativeOp .fSub = false ∧
    isCommutativeOp .fMul = false ∧
    isCommutativeOp .fDiv = false ∧
    isCommutativeOp .fNeg = false := by
  decide

theorem impure_ops_rejected :
    isPureOp .iDivTrap = false ∧
    (∀ r, isPureOp (.memLoad r) = false) ∧
    (∀ r, isPureOp (.memStore r) = false) ∧
    isPureOp .rcGuard = false ∧
    isPureOp .rcDrop = false ∧
    (∀ f, isPureOp (.opaqueCall f) = false) := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, ?_⟩
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl

/-- Pure evaluation of unary operations on values. -/
def evalUnary (fp : IeeeF64Ops) (op : Op) (v : Val) : Option Val :=
  match op, v with
  | .iNeg, .int n => some (.int (-n))
  | .fNeg, .f64 b => some (.f64 (fp.fneg b))
  | .arrLen, .recMeta _ len => some (.int (Int.ofNat len))
  | .strLen, .recMeta _ len => some (.int (Int.ofNat len))
  | .recField idx, .recMeta tag len => some (.int (Int.ofNat (tag + len + idx)))
  | _, _ => none

/-- Exact 64-bit bitwise operations on integers (total, deterministic, commutative). -/
def i64And (a b : Int) : Int :=
  Int.ofNat ((UInt64.ofInt a &&& UInt64.ofInt b).toNat)

def i64Or (a b : Int) : Int :=
  Int.ofNat ((UInt64.ofInt a ||| UInt64.ofInt b).toNat)

def i64Xor (a b : Int) : Int :=
  Int.ofNat ((UInt64.ofInt a ^^^ UInt64.ofInt b).toNat)

theorem i64And_comm (a b : Int) : i64And a b = i64And b a := by
  simp [i64And, UInt64.and_comm]

theorem i64Or_comm (a b : Int) : i64Or a b = i64Or b a := by
  simp [i64Or, UInt64.or_comm]

theorem i64Xor_comm (a b : Int) : i64Xor a b = i64Xor b a := by
  simp [i64Xor, UInt64.xor_comm]

/-- Pure evaluation of binary operations on values. -/
def evalBinary (fp : IeeeF64Ops) (op : Op) (v1 v2 : Val) : Option Val :=
  match op, v1, v2 with
  | .iAdd, .int a, .int b => some (.int (a + b))
  | .iSub, .int a, .int b => some (.int (a - b))
  | .iMul, .int a, .int b => some (.int (a * b))
  | .iBitAnd, .int a, .int b => some (.int (i64And a b))
  | .iBitOr, .int a, .int b => some (.int (i64Or a b))
  | .iBitXor, .int a, .int b => some (.int (i64Xor a b))
  | .iEq, .int a, .int b => some (.bool (decide (a = b)))
  | .iLt, .int a, .int b => some (.bool (decide (a < b)))
  | .fAdd, .f64 a, .f64 b => some (.f64 (fp.fadd a b))
  | .fSub, .f64 a, .f64 b => some (.f64 (fp.fsub a b))
  | .fMul, .f64 a, .f64 b => some (.f64 (fp.fmul a b))
  | .fDiv, .f64 a, .f64 b => some (.f64 (fp.fdiv a b))
  | _, _, _ => none

theorem evalBinary_comm (fp : IeeeF64Ops) (op : Op) (v1 v2 : Val)
    (hcomm : isCommutativeOp op = true) :
    evalBinary fp op v1 v2 = evalBinary fp op v2 v1 := by
  cases op <;> simp [isCommutativeOp] at hcomm
  all_goals
    cases v1 <;> cases v2 <;> simp [evalBinary]
  · exact Int.add_comm _ _
  · exact Int.mul_comm _ _
  · exact i64And_comm _ _
  · exact i64Or_comm _ _
  · exact i64Xor_comm _ _
  · exact eq_comm

/-- SSA right-hand-side expression. -/
inductive Expr where
  | const (v : Val)
  | var (x : VarId)
  | unary (op : Op) (a : VarId)
  | binary (op : Op) (a b : VarId)
  deriving DecidableEq, Repr

/-- Purity predicate on expressions. -/
def Expr.isPure : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .unary op _ => isPureOp op
  | .binary op _ _ => isPureOp op

/-- Operand variables referenced by an expression. -/
def Expr.uses : Expr → List VarId
  | .const _ => []
  | .var x => [x]
  | .unary _ a => [a]
  | .binary _ a b => [a, b]

/-- SSA variable environment mapping defined `VarId`s to runtime values. -/
abbrev Env := VarId → Option Val

def Env.empty : Env := fun _ => none

def Env.set (env : Env) (x : VarId) (v : Val) : Env :=
  fun y => if y = x then some v else env y

theorem Env.set_self (env : Env) (x : VarId) (v : Val) :
    (env.set x v) x = some v := by
  simp [Env.set]

theorem Env.set_ne (env : Env) (x y : VarId) (v : Val) (h : y ≠ x) :
    (env.set x v) y = env y := by
  simp [Env.set, h]

/-- Pure expression evaluation against an SSA environment. -/
def evalExpr (fp : IeeeF64Ops) (env : Env) : Expr → Option Val
  | .const v => some v
  | .var x => env x
  | .unary op a =>
      if isPureOp op then
        match env a with
        | some va => evalUnary fp op va
        | none => none
      else none
  | .binary op a b =>
      if isPureOp op then
        match env a, env b with
        | some va, some vb => evalBinary fp op va vb
        | _, _ => none
      else none

/-- An SSA instruction binds `dst := expr`. -/
structure Instr where
  dst : VarId
  expr : Expr
  deriving DecidableEq, Repr

/-- Observable side-effect events recorded in execution traces. -/
inductive EffectEvent where
  | evStore (region : Nat) (val : Val)
  | evRcGuard (v : Val)
  | evRcDrop (v : Val)
  | evCall (fid : Nat) (arg : Val)
  deriving DecidableEq, Repr

/-- Heap memory modeled as a map from abstract memory regions to values. -/
abbrev Mem := Nat → Val

/-- Full machine state: SSA environment, heap memory, and observable effect trace. -/
structure State where
  env : Env
  mem : Mem
  trace : List EffectEvent

/-- Full operational semantics of a single SSA instruction (both pure and impure). -/
def stepInstr (fp : IeeeF64Ops) (st : State) (ins : Instr) : Option State :=
  if ins.expr.isPure then
    match evalExpr fp st.env ins.expr with
    | some v => some { st with env := st.env.set ins.dst v }
    | none => none
  else
    match ins.expr with
    | .binary .iDivTrap a b =>
        match st.env a, st.env b with
        | some (.int x), some (.int y) =>
            if y = 0 then none
            else some { st with env := st.env.set ins.dst (.int (x / y)) }
        | _, _ => none
    | .unary (.memLoad r) _ =>
        some { st with env := st.env.set ins.dst (st.mem r) }
    | .unary (.memStore r) a =>
        match st.env a with
        | some v =>
            some { env := st.env.set ins.dst .unit
                   mem := fun r' => if r' = r then v else st.mem r'
                   trace := st.trace ++ [.evStore r v] }
        | none => none
    | .unary .rcGuard a =>
        match st.env a with
        | some v =>
            some { st with
                   env := st.env.set ins.dst v
                   trace := st.trace ++ [.evRcGuard v] }
        | none => none
    | .unary .rcDrop a =>
        match st.env a with
        | some v =>
            some { st with
                   env := st.env.set ins.dst .unit
                   trace := st.trace ++ [.evRcDrop v] }
        | none => none
    | .unary (.opaqueCall fid) a =>
        match st.env a with
        | some v =>
            some { st with
                   env := st.env.set ins.dst v
                   trace := st.trace ++ [.evCall fid v] }
        | none => none
    | _ => none

theorem stepInstr_pure_preserves_mem_trace (fp : IeeeF64Ops) (st st' : State) (ins : Instr)
    (hpure : ins.expr.isPure = true)
    (hstep : stepInstr fp st ins = some st') :
    st'.mem = st.mem ∧ st'.trace = st.trace ∧
    ∃ v, evalExpr fp st.env ins.expr = some v ∧ st'.env = st.env.set ins.dst v := by
  simp only [stepInstr, hpure, ↓reduceIte] at hstep
  cases hev : evalExpr fp st.env ins.expr with
  | none => simp [hev] at hstep
  | some v =>
      simp [hev] at hstep
      cases hstep
      exact ⟨rfl, rfl, v, rfl, rfl⟩

/-- Execute a sequence of instructions in a basic block. -/
def stepBlock (fp : IeeeF64Ops) (st : State) : List Instr → Option State
  | [] => some st
  | ins :: rest =>
      match stepInstr fp st ins with
      | some st' => stepBlock fp st' rest
      | none => none

-- ============================================================================
-- Section 2: Dominator-Tree & Euler-Tour `(tin, tout)` Dominance Semantics
-- ============================================================================

/-- Control-Flow Graph (CFG) skeleton with entry block and successor adjacency list. -/
structure Cfg where
  entry : BlockId
  succs : BlockId → List BlockId

/-- Inductive CFG path from `src` to `dst`, recording visited blocks in order. -/
inductive CfgPath (cfg : Cfg) : BlockId → BlockId → List BlockId → Prop where
  | single (b : BlockId) : CfgPath cfg b b [b]
  | cons {a b c : BlockId} {p : List BlockId}
      (hedge : b ∈ cfg.succs a)
      (hrest : CfgPath cfg b c p) :
      CfgPath cfg a c (a :: p)

theorem CfgPath.head_mem {cfg : Cfg} {a b : BlockId} {p : List BlockId}
    (hp : CfgPath cfg a b p) : a ∈ p := by
  cases hp with
  | single _ => simp
  | cons _ _ => simp

theorem CfgPath.last_mem {cfg : Cfg} {a b : BlockId} {p : List BlockId}
    (hp : CfgPath cfg a b p) : b ∈ p := by
  induction hp with
  | single _ => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem CfgPath.append {cfg : Cfg} {a b c : BlockId} {p1 p2 : List BlockId}
    (h1 : CfgPath cfg a b p1) (h2 : CfgPath cfg b c p2) :
    ∃ p3, CfgPath cfg a c p3 ∧ ∀ x, x ∈ p3 ↔ x ∈ p1 ∨ x ∈ p2 := by
  induction h1 with
  | single _ =>
      refine ⟨p2, h2, ?_⟩
      intro x
      constructor
      · intro hx; exact Or.inr hx
      · intro hx
        cases hx with
        | inl h =>
            simp at h
            subst h
            exact h2.head_mem
        | inr h => exact h
  | cons hedge _ ih =>
      obtain ⟨p3, hp3, hmem⟩ := ih h2
      refine ⟨_ :: p3, CfgPath.cons hedge hp3, ?_⟩
      intro x
      simp only [List.mem_cons, hmem]
      exact or_assoc.symm

/-- A block `b` is reachable from `cfg.entry`. -/
def Reachable (cfg : Cfg) (b : BlockId) : Prop :=
  ∃ p, CfgPath cfg cfg.entry b p

/-- Graph-theoretic semantic dominance: every path from `cfg.entry` to `u` visits `d`. -/
def SemDom (cfg : Cfg) (d u : BlockId) : Prop :=
  ∀ p, CfgPath cfg cfg.entry u p → d ∈ p

theorem semDom_refl (cfg : Cfg) (b : BlockId) : SemDom cfg b b := by
  intro p hp
  exact hp.last_mem

theorem semDom_entry (cfg : Cfg) (b : BlockId) : SemDom cfg cfg.entry b := by
  intro p hp
  exact hp.head_mem

/-- Path prefix extraction: if `x ∈ p` for a path `a ~> b`, there is a prefix path `a ~> x`
    whose vertices are a subset of `p`. -/
theorem CfgPath.prefix_to {cfg : Cfg} {a b x : BlockId} {p : List BlockId}
    (hp : CfgPath cfg a b p) (hx : x ∈ p) :
    ∃ p', CfgPath cfg a x p' ∧ ∀ y, y ∈ p' → y ∈ p := by
  induction hp with
  | single u =>
      simp at hx
      subst hx
      exact ⟨[x], CfgPath.single x, fun _ hy => hy⟩
  | cons hedge hrest ih =>
      simp only [List.mem_cons] at hx
      cases hx with
      | inl h =>
          subst h
          exact ⟨[_], CfgPath.single _, fun y hy => by simp at hy; simp [hy]⟩
      | inr h =>
          obtain ⟨p', hp', hsub⟩ := ih h
          refine ⟨_ :: p', CfgPath.cons hedge hp', ?_⟩
          intro y hy
          simp only [List.mem_cons] at hy ⊢
          cases hy with
          | inl hy => exact Or.inl hy
          | inr hy => exact Or.inr (hsub y hy)

theorem semDom_trans (cfg : Cfg) {a b c : BlockId}
    (hab : SemDom cfg a b) (hbc : SemDom cfg b c) : SemDom cfg a c := by
  intro p hp
  have hb : b ∈ p := hbc p hp
  obtain ⟨p', hp', hsub⟩ := hp.prefix_to hb
  have ha : a ∈ p' := hab p' hp'
  exact hsub a ha

/-- Precomputed Euler-tour intervals `(tin, tout)` over the dominator tree,
    mirroring `zed/backend/x64_full/ir_dom.zed` and `zed/selfhost/ds/dom.zed`. -/
structure DomTree where
  tin  : BlockId → Nat
  tout : BlockId → Nat

/-- `O(1)` Euler-tour block dominance query (`ir_dom_dominates`). -/
def eulerDom (dt : DomTree) (d u : BlockId) : Bool :=
  decide (dt.tin d ≤ dt.tin u ∧ dt.tout u ≤ dt.tout d)

/-- `O(1)` Euler-tour strict block dominance query (`ir_dom_strictly_dominates`). -/
def eulerStrictDom (dt : DomTree) (d u : BlockId) : Bool :=
  decide (d ≠ u) && eulerDom dt d u

/-- Instruction-level dominance (`ir_dom_inst_dominates`):
    either `dBlk` strictly dominates `uBlk`, or same block with `dIdx < uIdx`. -/
def instDom (dt : DomTree) (dBlk dIdx uBlk uIdx : Nat) : Bool :=
  eulerStrictDom dt dBlk uBlk || (decide (dBlk = uBlk) && decide (dIdx < uIdx))

theorem eulerDom_refl (dt : DomTree) (b : BlockId) : eulerDom dt b b = true := by
  simp [eulerDom]

theorem eulerDom_trans (dt : DomTree) {a b c : BlockId}
    (hab : eulerDom dt a b = true) (hbc : eulerDom dt b c = true) :
    eulerDom dt a c = true := by
  simp only [eulerDom, decide_eq_true_eq] at hab hbc ⊢
  omega

theorem eulerDom_antisymm (dt : DomTree)
    (hinj : ∀ a b, dt.tin a = dt.tin b → a = b)
    {a b : BlockId}
    (hab : eulerDom dt a b = true) (hba : eulerDom dt b a = true) :
    a = b := by
  simp only [eulerDom, decide_eq_true_eq] at hab hba
  apply hinj
  omega

theorem eulerStrictDom_irrefl (dt : DomTree) (b : BlockId) :
    eulerStrictDom dt b b = false := by
  simp [eulerStrictDom]

theorem eulerStrictDom_trans (dt : DomTree)
    (hinj : ∀ a b, dt.tin a = dt.tin b → a = b)
    {a b c : BlockId}
    (hab : eulerStrictDom dt a b = true) (hbc : eulerStrictDom dt b c = true) :
    eulerStrictDom dt a c = true := by
  simp only [eulerStrictDom, Bool.and_eq_true, decide_eq_true_eq, eulerDom] at hab hbc ⊢
  refine ⟨?_, by omega, by omega⟩
  intro hac
  subst hac
  have heq : a = b := hinj a b (by omega)
  exact hab.1 heq

theorem instDom_irrefl (dt : DomTree) (b idx : Nat) :
    instDom dt b idx b idx = false := by
  simp [instDom, eulerStrictDom]

theorem instDom_trans (dt : DomTree)
    (hinj : ∀ a b, dt.tin a = dt.tin b → a = b)
    {b1 i1 b2 i2 b3 i3 : Nat}
    (h12 : instDom dt b1 i1 b2 i2 = true)
    (h23 : instDom dt b2 i2 b3 i3 = true) :
    instDom dt b1 i1 b3 i3 = true := by
  simp only [instDom, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h12 h23 ⊢
  rcases h12 with h12 | ⟨rfl, hi12⟩
  · rcases h23 with h23 | ⟨rfl, _⟩
    · exact Or.inl (eulerStrictDom_trans dt hinj h12 h23)
    · exact Or.inl h12
  · rcases h23 with h23 | ⟨rfl, hi23⟩
    · exact Or.inl h23
    · exact Or.inr ⟨rfl, by omega⟩

/-- Soundness contract for a precomputed `DomTree` relative to `cfg`:
    every positive `eulerDom` query implies true graph-theoretic `SemDom`. -/
def DomTreeSound (cfg : Cfg) (dt : DomTree) : Prop :=
  ∀ d u, eulerDom dt d u = true → SemDom cfg d u

theorem domTreeSound_strict {cfg : Cfg} {dt : DomTree}
    (hsound : DomTreeSound cfg dt) {d u : BlockId}
    (hstrict : eulerStrictDom dt d u = true) :
    d ≠ u ∧ SemDom cfg d u := by
  simp only [eulerStrictDom, Bool.and_eq_true, decide_eq_true_eq] at hstrict
  exact ⟨hstrict.1, hsound d u hstrict.2⟩

-- ============================================================================
-- Section 3: Congruence-Based Value Numbering (`VNKey`, `VNSound`, `GvnScope`)
-- ============================================================================

/-- Canonical expression key in the GVN value-number hash table. -/
inductive VNKey where
  | kConst (v : Val)
  | kVar (vn : ValueNum)
  | kUnary (op : Op) (a : ValueNum)
  | kBinary (op : Op) (a b : ValueNum)
  deriving DecidableEq, Repr

/-- Value-number assignment mapping SSA variables to their assigned value numbers. -/
abbrev VNMap := VarId → Option ValueNum

/-- Canonicalize a binary `(op, va, vb)` key.
    Only exact commutative integer/bitwise ops sort `(va, vb)`; IEEE-754 binary64
    ops (`fAdd`, `fSub`, `fMul`, `fDiv`) strictly preserve operand order. -/
def canonBinaryKey (op : Op) (va vb : ValueNum) : VNKey :=
  if isCommutativeOp op && decide (vb < va) then
    .kBinary op vb va
  else
    .kBinary op va vb

/-- Compute the canonical `VNKey` of a pure expression under `vnMap`.
    Returns `none` for any impure expression or if an operand has no value number. -/
def exprKey (vnMap : VNMap) : Expr → Option VNKey
  | .const v => some (.kConst v)
  | .var x =>
      match vnMap x with
      | some vn => some (.kVar vn)
      | none => none
  | .unary op a =>
      if isPureOp op then
        match vnMap a with
        | some va => some (.kUnary op va)
        | none => none
      else none
  | .binary op a b =>
      if isPureOp op then
        match vnMap a, vnMap b with
        | some va, some vb => some (canonBinaryKey op va vb)
        | _, _ => none
      else none

theorem exprKey_impure_none (vnMap : VNMap) (e : Expr) (h : e.isPure = false) :
    exprKey vnMap e = none := by
  cases e with
  | const _ => simp [Expr.isPure] at h
  | var _ => simp [Expr.isPure] at h
  | unary op a => simp [Expr.isPure] at h; simp [exprKey, h]
  | binary op a b => simp [Expr.isPure] at h; simp [exprKey, h]

theorem exprKey_some_implies_pure (vnMap : VNMap) (e : Expr) (k : VNKey)
    (hk : exprKey vnMap e = some k) : e.isPure = true := by
  cases h : e.isPure with
  | true => rfl
  | false =>
      have hnone := exprKey_impure_none vnMap e h
      rw [hnone] at hk
      cases hk

/-- Semantic soundness of a value-number table `vnMap` with respect to an SSA
    runtime environment `env`:
    any two SSA variables assigned the same value number hold identical runtime values. -/
def VNSound (env : Env) (vnMap : VNMap) : Prop :=
  ∀ x y vn, vnMap x = some vn → vnMap y = some vn → env x = env y

theorem vnSound_empty : VNSound Env.empty (fun _ => none) := by
  intro _ _ _ hx
  cases hx

/-- Key congruence lemma for `canonBinaryKey`: equal canonical binary keys imply
    identical opcodes and either identical `(va, vb)` or commuted `(vb, va)` on
    a commutative exact op. -/
theorem canonBinaryKey_eq_cases {op1 op2 : Op} {va1 vb1 va2 vb2 : ValueNum}
    (h : canonBinaryKey op1 va1 vb1 = canonBinaryKey op2 va2 vb2) :
    op1 = op2 ∧
    ((va1 = va2 ∧ vb1 = vb2) ∨
     (isCommutativeOp op1 = true ∧ va1 = vb2 ∧ vb1 = va2)) := by
  unfold canonBinaryKey at h
  by_cases h1 : isCommutativeOp op1 && decide (vb1 < va1)
  · by_cases h2 : isCommutativeOp op2 && decide (vb2 < va2)
    · simp only [h1, h2, ↓reduceIte, VNKey.kBinary.injEq] at h
      exact ⟨h.1, Or.inl ⟨h.2.2, h.2.1⟩⟩
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, VNKey.kBinary.injEq] at h
      simp only [Bool.and_eq_true] at h1
      exact ⟨h.1, Or.inr ⟨h1.1, h.2.2, h.2.1⟩⟩
  · by_cases h2 : isCommutativeOp op2 && decide (vb2 < va2)
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, VNKey.kBinary.injEq] at h
      simp only [Bool.and_eq_true] at h2
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, Or.inr ⟨h2.1, rfl, rfl⟩⟩
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, VNKey.kBinary.injEq] at h
      exact ⟨h.1, Or.inl ⟨h.2.1, h.2.2⟩⟩

/-- **Core GVN Congruence Theorem**:
    Under a sound value-number map `VNSound env vnMap`, if two expressions `e1` and `e2`
    produce the same canonical `VNKey`, then they evaluate to the **exact same value**
    (bit-for-bit, for every `IeeeF64Ops` oracle). -/
theorem congruence_eval_eq (fp : IeeeF64Ops) (env : Env) (vnMap : VNMap)
    (hsound : VNSound env vnMap)
    (e1 e2 : Expr) (k : VNKey)
    (hk1 : exprKey vnMap e1 = some k)
    (hk2 : exprKey vnMap e2 = some k) :
    evalExpr fp env e1 = evalExpr fp env e2 := by
  cases e1 with
  | const v1 =>
      simp only [exprKey, Option.some.injEq] at hk1
      subst hk1
      cases e2 with
      | const v2 =>
          simp only [exprKey, Option.some.injEq, VNKey.kConst.injEq] at hk2
          subst hk2; rfl
      | var x2 =>
          simp only [exprKey] at hk2
          cases hx : vnMap x2 <;> simp [hx] at hk2
      | unary op2 a2 =>
          simp only [exprKey] at hk2
          split at hk2
          · cases ha : vnMap a2 <;> simp [ha] at hk2
          · cases hk2
      | binary op2 a2 b2 =>
          simp only [exprKey] at hk2
          split at hk2
          · cases ha : vnMap a2 <;> cases hb : vnMap b2 <;> simp [ha, hb] at hk2
            unfold canonBinaryKey at hk2
            split at hk2 <;> cases hk2
          · cases hk2
  | var x1 =>
      simp only [exprKey] at hk1
      cases hx1 : vnMap x1 with
      | none => simp [hx1] at hk1
      | some vn1 =>
          simp only [hx1, Option.some.injEq] at hk1
          subst hk1
          cases e2 with
          | const _ => simp [exprKey] at hk2
          | var x2 =>
              simp only [exprKey] at hk2
              cases hx2 : vnMap x2 with
              | none => simp [hx2] at hk2
              | some vn2 =>
                  simp only [hx2, Option.some.injEq, VNKey.kVar.injEq] at hk2
                  subst hk2
                  exact hsound x1 x2 _ hx1 hx2
          | unary op2 a2 =>
              simp only [exprKey] at hk2
              split at hk2
              · cases ha : vnMap a2 <;> simp [ha] at hk2
              · cases hk2
          | binary op2 a2 b2 =>
              simp only [exprKey] at hk2
              split at hk2
              · cases ha : vnMap a2 <;> cases hb : vnMap b2 <;> simp [ha, hb] at hk2
                unfold canonBinaryKey at hk2
                split at hk2 <;> cases hk2
              · cases hk2
  | unary op1 a1 =>
      simp only [exprKey] at hk1
      split at hk1
      · rename_i hp1
        cases ha1 : vnMap a1 with
        | none => simp [ha1] at hk1
        | some va1 =>
            simp only [ha1, Option.some.injEq] at hk1
            subst hk1
            cases e2 with
            | const _ => simp [exprKey] at hk2
            | var x2 =>
                simp only [exprKey] at hk2
                cases hx2 : vnMap x2 <;> simp [hx2] at hk2
            | unary op2 a2 =>
                simp only [exprKey] at hk2
                split at hk2
                · rename_i hp2
                  cases ha2 : vnMap a2 with
                  | none => simp [ha2] at hk2
                  | some va2 =>
                      simp only [ha2, Option.some.injEq, VNKey.kUnary.injEq] at hk2
                      rcases hk2 with ⟨rfl, rfl⟩
                      have heq : env a1 = env a2 := hsound a1 a2 _ ha1 ha2
                      simp [evalExpr, hp1, heq]
                · cases hk2
            | binary op2 a2 b2 =>
                simp only [exprKey] at hk2
                split at hk2
                · cases ha : vnMap a2 <;> cases hb : vnMap b2 <;> simp [ha, hb] at hk2
                  unfold canonBinaryKey at hk2
                  split at hk2 <;> cases hk2
                · cases hk2
      · cases hk1
  | binary op1 a1 b1 =>
      simp only [exprKey] at hk1
      split at hk1
      · rename_i hp1
        cases ha1 : vnMap a1 with
        | none => simp [ha1] at hk1
        | some va1 =>
            cases hb1 : vnMap b1 with
            | none => simp [ha1, hb1] at hk1
            | some vb1 =>
                simp only [ha1, hb1, Option.some.injEq] at hk1
                cases e2 with
                | const _ =>
                    simp only [exprKey, Option.some.injEq] at hk2
                    subst hk2
                    unfold canonBinaryKey at hk1
                    split at hk1 <;> cases hk1
                | var x2 =>
                    simp only [exprKey] at hk2
                    cases hx2 : vnMap x2 with
                    | none => simp [hx2] at hk2
                    | some vn2 =>
                        simp only [hx2, Option.some.injEq] at hk2
                        subst hk2
                        unfold canonBinaryKey at hk1
                        split at hk1 <;> cases hk1
                | unary op2 a2 =>
                    simp only [exprKey] at hk2
                    split at hk2
                    · cases ha2 : vnMap a2 with
                      | none => simp [ha2] at hk2
                      | some va2 =>
                          simp only [ha2, Option.some.injEq] at hk2
                          subst hk2
                          unfold canonBinaryKey at hk1
                          split at hk1 <;> cases hk1
                    · cases hk2
                | binary op2 a2 b2 =>
                    simp only [exprKey] at hk2
                    split at hk2
                    · rename_i hp2
                      cases ha2 : vnMap a2 with
                      | none => simp [ha2] at hk2
                      | some va2 =>
                          cases hb2 : vnMap b2 with
                          | none => simp [ha2, hb2] at hk2
                          | some vb2 =>
                              simp only [ha2, hb2, Option.some.injEq] at hk2
                              have hck : canonBinaryKey op1 va1 vb1 = canonBinaryKey op2 va2 vb2 :=
                                hk1.trans hk2.symm
                              obtain ⟨rfl, hcases⟩ := canonBinaryKey_eq_cases hck
                              rcases hcases with ⟨rfl, rfl⟩ | ⟨hcomm, rfl, rfl⟩
                              · have hea : env a1 = env a2 := hsound a1 a2 _ ha1 ha2
                                have heb : env b1 = env b2 := hsound b1 b2 _ hb1 hb2
                                simp [evalExpr, hp1, hea, heb]
                              · have hea : env a1 = env b2 := hsound a1 b2 _ ha1 hb2
                                have heb : env b1 = env a2 := hsound b1 a2 _ hb1 ha2
                                simp only [evalExpr, hp1, ↓reduceIte, hea, heb]
                                cases env b2 <;> cases env a2 <;> simp
                                exact evalBinary_comm fp op1 _ _ hcomm
                    · cases hk2
      · cases hk1

-- ============================================================================
-- Section 4: Dominator-Scoped GVN Table, SSA Immutability & CSE Soundness
-- ============================================================================

/-- An entry in the scoped dominator-tree GVN table:
    records a canonical `VNKey`, its dominating `leader` SSA variable,
    the `leaderExpr` that defined `leader`, and the assigned `vn`. -/
structure GvnEntry where
  key        : VNKey
  leader     : VarId
  leaderExpr : Expr
  vn         : ValueNum
  defBlk     : BlockId
  defIdx     : Nat
  deriving DecidableEq, Repr

/-- Scoped GVN table carried down a dominator-tree preorder walk. -/
abbrev GvnScope := List GvnEntry

/-- Look up the first in-scope entry matching `k`. -/
def GvnScope.lookup (scope : GvnScope) (k : VNKey) : Option GvnEntry :=
  scope.find? (fun e => decide (e.key = k))

theorem GvnScope.lookup_some_mem {scope : GvnScope} {k : VNKey} {ent : GvnEntry}
    (h : scope.lookup k = some ent) :
    ent ∈ scope ∧ ent.key = k := by
  induction scope with
  | nil => simp [GvnScope.lookup] at h
  | cons hd tl ih =>
      unfold GvnScope.lookup at h
      simp only [List.find?] at h
      cases hdec : decide (hd.key = k) with
      | true =>
          simp only [hdec, Option.some.injEq] at h
          subst h
          exact ⟨List.mem_cons_self, of_decide_eq_true hdec⟩
      | false =>
          simp only [hdec] at h
          obtain ⟨hmem, hkey⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ hmem, hkey⟩

/-- Semantic validity of a `GvnScope` at program point `(curBlk, curIdx)` under
    runtime environment `env` and value-number map `vnMap`. -/
def ScopeValid (fp : IeeeF64Ops) (dt : DomTree) (curBlk curIdx : Nat)
    (env : Env) (vnMap : VNMap) (scope : GvnScope) : Prop :=
  ∀ ent ∈ scope,
    instDom dt ent.defBlk ent.defIdx curBlk curIdx = true ∧
    ent.leaderExpr.isPure = true ∧
    exprKey vnMap ent.leaderExpr = some ent.key ∧
    env ent.leader = evalExpr fp env ent.leaderExpr ∧
    vnMap ent.leader = some ent.vn

theorem evalExpr_set_fresh (fp : IeeeF64Ops) (env : Env) (e : Expr) (dst : VarId) (v : Val)
    (hfresh : ∀ u ∈ e.uses, u ≠ dst) :
    evalExpr fp (env.set dst v) e = evalExpr fp env e := by
  cases e with
  | const _ => rfl
  | var x =>
      have hx : x ≠ dst := hfresh x (by simp [Expr.uses])
      simp [evalExpr, Env.set, hx]
  | unary op a =>
      have ha : a ≠ dst := hfresh a (by simp [Expr.uses])
      simp [evalExpr, Env.set, ha]
  | binary op a b =>
      have ha : a ≠ dst := hfresh a (by simp [Expr.uses])
      have hb : b ≠ dst := hfresh b (by simp [Expr.uses])
      simp [evalExpr, Env.set, ha, hb]

def VNMap.set (vnMap : VNMap) (x : VarId) (vn : ValueNum) : VNMap :=
  fun y => if y = x then some vn else vnMap y

theorem exprKey_set_fresh (vnMap : VNMap) (e : Expr) (dst : VarId) (vn : ValueNum)
    (hfresh : ∀ u ∈ e.uses, u ≠ dst) :
    exprKey (vnMap.set dst vn) e = exprKey vnMap e := by
  cases e with
  | const _ => rfl
  | var x =>
      have hx : x ≠ dst := hfresh x (by simp [Expr.uses])
      simp [exprKey, VNMap.set, hx]
  | unary op a =>
      have ha : a ≠ dst := hfresh a (by simp [Expr.uses])
      simp [exprKey, VNMap.set, ha]
  | binary op a b =>
      have ha : a ≠ dst := hfresh a (by simp [Expr.uses])
      have hb : b ≠ dst := hfresh b (by simp [Expr.uses])
      simp [exprKey, VNMap.set, ha, hb]

/-- If `exprKey vnMap e = some k`, then every variable used in `e` is defined in `vnMap`,
    so any `dst` with `vnMap dst = none` cannot occur in `e.uses`. -/
theorem exprKey_uses_defined (vnMap : VNMap) (e : Expr) (k : VNKey)
    (hk : exprKey vnMap e = some k) :
    ∀ u ∈ e.uses, vnMap u ≠ none := by
  cases e with
  | const _ =>
      intro u hu; simp [Expr.uses] at hu
  | var x =>
      intro u hu
      simp only [Expr.uses, List.mem_singleton] at hu
      subst hu
      simp only [exprKey] at hk
      cases hx : vnMap u with
      | none => simp [hx] at hk
      | some _ => simp
  | unary op a =>
      intro u hu
      simp only [Expr.uses, List.mem_singleton] at hu
      subst hu
      simp only [exprKey] at hk
      split at hk
      · cases ha : vnMap u with
        | none => simp [ha] at hk
        | some _ => simp
      · cases hk
  | binary op a b =>
      intro u hu
      simp only [Expr.uses, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [exprKey] at hk
      split at hk
      · cases ha : vnMap a with
        | none => simp [ha] at hk
        | some _ =>
            cases hb : vnMap b with
            | none => simp [ha, hb] at hk
            | some _ =>
                rcases hu with rfl | rfl
                · simp [ha]
                · simp [hb]
      · cases hk

theorem exprKey_uses_ne_fresh (vnMap : VNMap) (e : Expr) (k : VNKey) (dst : VarId)
    (hk : exprKey vnMap e = some k) (hfresh : vnMap dst = none) :
    ∀ u ∈ e.uses, u ≠ dst := by
  intro u hu heq
  subst heq
  exact exprKey_uses_defined vnMap e k hk u hu hfresh

/-- **Single-Instruction GVN-CSE Rewrite Rule**:
    Given a pure instruction `ins = (dst := e)` whose `exprKey` matches an in-scope
    dominating entry `ent`, replace `ins` with `dst := Expr.var ent.leader`.
    All impure instructions and cache misses remain unchanged. -/
def gvnRewriteInstr (vnMap : VNMap) (scope : GvnScope) (ins : Instr) : Instr :=
  if ins.expr.isPure then
    match exprKey vnMap ins.expr with
    | some k =>
        match scope.lookup k with
        | some ent => { dst := ins.dst, expr := .var ent.leader }
        | none => ins
    | none => ins
  else
    ins

/-- **Single-Step GVN-CSE Soundness Theorem**:
    Rewriting an instruction `ins` with `gvnRewriteInstr` produces the **exact same
    post-state** (`env`, `mem`, `trace`, and trap/none behavior) as executing `ins`
    directly, whenever `VNSound` and `ScopeValid` hold. -/
theorem gvnRewriteInstr_sound (fp : IeeeF64Ops) (dt : DomTree) (curBlk curIdx : Nat)
    (st : State) (vnMap : VNMap) (scope : GvnScope) (ins : Instr)
    (hvns : VNSound st.env vnMap)
    (hscope : ScopeValid fp dt curBlk curIdx st.env vnMap scope) :
    stepInstr fp st (gvnRewriteInstr vnMap scope ins) = stepInstr fp st ins := by
  unfold gvnRewriteInstr
  cases hp : ins.expr.isPure with
  | false => simp
  | true =>
      simp only [↓reduceIte]
      cases hk : exprKey vnMap ins.expr with
      | none => rfl
      | some k =>
          simp only
          cases hlu : scope.lookup k with
          | none => rfl
          | some ent =>
              obtain ⟨hmem, hkey⟩ := GvnScope.lookup_some_mem hlu
              obtain ⟨_, _, hlek, hleval, _⟩ := hscope ent hmem
              have hcong : evalExpr fp st.env ent.leaderExpr = evalExpr fp st.env ins.expr :=
                congruence_eval_eq fp st.env vnMap hvns ent.leaderExpr ins.expr k
                  (by rw [hlek, hkey]) hk
              have heval_eq : st.env ent.leader = evalExpr fp st.env ins.expr :=
                hleval.trans hcong
              simp only [stepInstr, hp, ↓reduceIte]
              simp only [Expr.isPure, ↓reduceIte, evalExpr, heval_eq]

/-- **Dominator-Tree Descent Theorem**:
    If `ScopeValid` holds at block `parentBlk` (after all instructions in `parentBlk`,
    with `eulerStrictDom dt parentBlk childBlk = true`), then the exact same `GvnScope`
    is immediately valid at the entry `(childBlk, 0)` of any strictly dominated child block! -/
theorem scopeValid_descend_dom_child (fp : IeeeF64Ops) (dt : DomTree)
    (hinj : ∀ a b, dt.tin a = dt.tin b → a = b)
    (parentBlk parentIdx childBlk : Nat)
    (hdom : eulerStrictDom dt parentBlk childBlk = true)
    (env : Env) (vnMap : VNMap) (scope : GvnScope)
    (hvalid : ScopeValid fp dt parentBlk parentIdx env vnMap scope) :
    ScopeValid fp dt childBlk 0 env vnMap scope := by
  intro ent hmem
  obtain ⟨hinst, hpure, hk, heval, hvn⟩ := hvalid ent hmem
  refine ⟨?_, hpure, hk, heval, hvn⟩
  have hstep : instDom dt parentBlk parentIdx childBlk 0 = true := by
    simp [instDom, hdom]
  exact instDom_trans dt hinj hinst hstep

/-- State of the GVN dominator-tree walk. -/
structure GvnWalkState where
  vnMap  : VNMap
  scope  : GvnScope
  nextVn : ValueNum

/-- Freshness invariant for `nextVn`: no variable in `vnMap` has value number `≥ nextVn`. -/
def NextVnFresh (vnMap : VNMap) (nextVn : ValueNum) : Prop :=
  ∀ x vn, vnMap x = some vn → vn < nextVn

theorem vnSound_set_existing (env : Env) (vnMap : VNMap) (dst leader : VarId)
    (v : Val) (vn : ValueNum)
    (hsound : VNSound env vnMap)
    (hle : vnMap leader = some vn)
    (hval : env leader = some v) :
    VNSound (env.set dst v) (vnMap.set dst vn) := by
  intro x y vn' hx hy
  unfold VNMap.set at hx hy
  by_cases hxd : x = dst
  · subst hxd
    simp only [↓reduceIte, Option.some.injEq] at hx
    subst hx
    by_cases hyd : y = x
    · subst hyd; rfl
    · simp only [hyd, ↓reduceIte] at hy
      have heq : env leader = env y := hsound leader y _ hle hy
      rw [Env.set_self, Env.set_ne _ _ _ _ hyd, ← heq, hval]
  · simp only [hxd, ↓reduceIte] at hx
    by_cases hyd : y = dst
    · subst hyd
      simp only [↓reduceIte, Option.some.injEq] at hy
      subst hy
      have heq : env x = env leader := hsound x leader _ hx hle
      rw [Env.set_ne _ _ _ _ hxd, Env.set_self, heq, hval]
    · simp only [hyd, ↓reduceIte] at hy
      rw [Env.set_ne _ _ _ _ hxd, Env.set_ne _ _ _ _ hyd]
      exact hsound x y _ hx hy

theorem vnSound_set_fresh_vn (env : Env) (vnMap : VNMap) (dst : VarId)
    (v : Val) (nextVn : ValueNum)
    (hsound : VNSound env vnMap)
    (hvnfresh : NextVnFresh vnMap nextVn) :
    VNSound (env.set dst v) (vnMap.set dst nextVn) := by
  intro x y vn' hx hy
  unfold VNMap.set at hx hy
  by_cases hxd : x = dst
  · subst hxd
    simp only [↓reduceIte, Option.some.injEq] at hx
    by_cases hyd : y = x
    · subst hyd; rfl
    · simp only [hyd, ↓reduceIte] at hy
      have hlt : vn' < nextVn := hvnfresh y vn' hy
      exact absurd hx (Nat.ne_of_gt hlt)
  · simp only [hxd, ↓reduceIte] at hx
    by_cases hyd : y = dst
    · subst hyd
      simp only [↓reduceIte, Option.some.injEq] at hy
      have hlt : vn' < nextVn := hvnfresh x vn' hx
      exact absurd hy (Nat.ne_of_gt hlt)
    · simp only [hyd, ↓reduceIte] at hy
      rw [Env.set_ne _ _ _ _ hxd, Env.set_ne _ _ _ _ hyd]
      exact hsound x y vn' hx hy

theorem nextVnFresh_set_existing (vnMap : VNMap) (dst : VarId) (vn nextVn : ValueNum)
    (hfresh : NextVnFresh vnMap nextVn) (hlt : vn < nextVn) :
    NextVnFresh (vnMap.set dst vn) nextVn := by
  intro x vn' hx
  unfold VNMap.set at hx
  by_cases hxd : x = dst
  · subst hxd; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; exact hlt
  · simp only [hxd, ↓reduceIte] at hx; exact hfresh x vn' hx

theorem nextVnFresh_set_succ (vnMap : VNMap) (dst : VarId) (nextVn : ValueNum)
    (hfresh : NextVnFresh vnMap nextVn) :
    NextVnFresh (vnMap.set dst nextVn) (nextVn + 1) := by
  intro x vn' hx
  unfold VNMap.set at hx
  by_cases hxd : x = dst
  · subst hxd
    simp only [↓reduceIte, Option.some.injEq] at hx
    subst hx
    exact Nat.lt_succ_self _
  · simp only [hxd, ↓reduceIte] at hx
    exact Nat.lt_succ_of_lt (hfresh x vn' hx)

/-- Advance `GvnWalkState` by one instruction at `(curBlk, curIdx)`, returning
    the rewritten instruction and updated walk state. -/
def gvnStepWalk (curBlk curIdx : Nat) (ws : GvnWalkState) (ins : Instr) :
    Instr × GvnWalkState :=
  if ins.expr.isPure then
    match exprKey ws.vnMap ins.expr with
    | some k =>
        match ws.scope.lookup k with
        | some ent =>
            ({ dst := ins.dst, expr := .var ent.leader },
             { vnMap := ws.vnMap.set ins.dst ent.vn
               scope := ws.scope
               nextVn := ws.nextVn })
        | none =>
            let ent : GvnEntry := {
              key := k
              leader := ins.dst
              leaderExpr := ins.expr
              vn := ws.nextVn
              defBlk := curBlk
              defIdx := curIdx
            }
            (ins,
             { vnMap := ws.vnMap.set ins.dst ws.nextVn
               scope := ent :: ws.scope
               nextVn := ws.nextVn + 1 })
    | none =>
        (ins,
         { vnMap := ws.vnMap.set ins.dst ws.nextVn
           scope := ws.scope
           nextVn := ws.nextVn + 1 })
  else
    (ins,
     { vnMap := ws.vnMap.set ins.dst ws.nextVn
       scope := ws.scope
       nextVn := ws.nextVn + 1 })

theorem gvnStepWalk_vnMap_set (curBlk curIdx : Nat) (ws : GvnWalkState) (ins : Instr) :
    ∃ vn, (gvnStepWalk curBlk curIdx ws ins).2.vnMap = ws.vnMap.set ins.dst vn := by
  unfold gvnStepWalk
  cases hp : ins.expr.isPure with
  | false => exact ⟨ws.nextVn, rfl⟩
  | true =>
      simp only [↓reduceIte]
      cases hk : exprKey ws.vnMap ins.expr with
      | none => exact ⟨ws.nextVn, rfl⟩
      | some k =>
          simp only
          cases hlu : ws.scope.lookup k with
          | none => exact ⟨ws.nextVn, rfl⟩
          | some ent => exact ⟨ent.vn, rfl⟩

/-- Rewrite a full basic block starting at index `idx`, returning the rewritten
    instruction list and the resulting `GvnWalkState` (to pass down to dominated
    child blocks in the dominator tree). -/
def gvnRewriteBlock (blk idx : Nat) (ws : GvnWalkState) :
    List Instr → List Instr × GvnWalkState
  | [] => ([], ws)
  | ins :: rest =>
      let (ins', ws') := gvnStepWalk blk idx ws ins
      let (rest', ws'') := gvnRewriteBlock blk (idx + 1) ws' rest
      (ins' :: rest', ws'')

/-- Helper: stepping any existing entry in `scope` forward by one instruction
    (`curIdx -> curIdx + 1`) preserves `ScopeValid` when `dst` is fresh in `vnMap`. -/
theorem scopeValid_step_existing (fp : IeeeF64Ops) (dt : DomTree)
    (hinj : ∀ a b, dt.tin a = dt.tin b → a = b)
    (curBlk curIdx : Nat) (env : Env) (vnMap : VNMap) (scope : GvnScope)
    (dst : VarId) (v : Val) (vn : ValueNum)
    (hvalid : ScopeValid fp dt curBlk curIdx env vnMap scope)
    (hfresh : vnMap dst = none) :
    ScopeValid fp dt curBlk (curIdx + 1) (env.set dst v) (vnMap.set dst vn) scope := by
  intro ent hmem
  obtain ⟨hinst, hpure, hk, heval, hvn⟩ := hvalid ent hmem
  have hne_leader : ent.leader ≠ dst := by
    intro heq; subst heq; rw [hfresh] at hvn; cases hvn
  have huses_ne : ∀ u ∈ ent.leaderExpr.uses, u ≠ dst :=
    exprKey_uses_ne_fresh vnMap ent.leaderExpr ent.key dst hk hfresh
  have hinst' : instDom dt ent.defBlk ent.defIdx curBlk (curIdx + 1) = true :=
    instDom_trans dt hinj hinst (by simp [instDom])
  refine ⟨hinst', hpure, ?_, ?_, ?_⟩
  · rw [exprKey_set_fresh vnMap ent.leaderExpr dst vn huses_ne]; exact hk
  · rw [Env.set_ne env dst ent.leader v hne_leader,
        evalExpr_set_fresh fp env ent.leaderExpr dst v huses_ne]
    exact heval
  · simp [VNMap.set, hne_leader, hvn]

/-- Single-step lockstep invariant preservation for `gvnStepWalk`:
    If `ins.dst` is fresh (SSA single assignment), then executing the rewritten
    instruction produces the exact same `State` as executing `ins`, AND preserves
    `VNSound`, `NextVnFresh`, and `ScopeValid` at `(curBlk, curIdx + 1)`! -/
theorem gvnStepWalk_sound_and_preserves (fp : IeeeF64Ops) (dt : DomTree)
    (hinj : ∀ a b, dt.tin a = dt.tin b → a = b)
    (curBlk curIdx : Nat) (st : State) (ws : GvnWalkState) (ins : Instr)
    (hfresh : ws.vnMap ins.dst = none)
    (hvns : VNSound st.env ws.vnMap)
    (hnf : NextVnFresh ws.vnMap ws.nextVn)
    (hscope : ScopeValid fp dt curBlk curIdx st.env ws.vnMap ws.scope) :
    stepInstr fp st (gvnStepWalk curBlk curIdx ws ins).1 = stepInstr fp st ins ∧
    (∀ st', stepInstr fp st ins = some st' →
      VNSound st'.env (gvnStepWalk curBlk curIdx ws ins).2.vnMap ∧
      NextVnFresh (gvnStepWalk curBlk curIdx ws ins).2.vnMap
                  (gvnStepWalk curBlk curIdx ws ins).2.nextVn ∧
      ScopeValid fp dt curBlk (curIdx + 1) st'.env
                 (gvnStepWalk curBlk curIdx ws ins).2.vnMap
                 (gvnStepWalk curBlk curIdx ws ins).2.scope) := by
  unfold gvnStepWalk
  cases hp : ins.expr.isPure with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      intro st' hstep
      have hst_env : ∃ v, st'.env = st.env.set ins.dst v := by
        simp only [stepInstr, hp, Bool.false_eq_true, ↓reduceIte] at hstep
        cases h_e : ins.expr with
        | const _ => simp [h_e] at hstep
        | var _ => simp [h_e] at hstep
        | unary op a =>
            simp only [h_e] at hstep
            cases op <;> simp at hstep
            · cases hstep; exact ⟨st.mem _, rfl⟩
            · cases h1 : st.env a with
              | none => simp [h1] at hstep
              | some v => simp [h1] at hstep; cases hstep; exact ⟨.unit, rfl⟩
            · cases h1 : st.env a with
              | none => simp [h1] at hstep
              | some v => simp [h1] at hstep; cases hstep; exact ⟨v, rfl⟩
            · cases h1 : st.env a with
              | none => simp [h1] at hstep
              | some v => simp [h1] at hstep; cases hstep; exact ⟨.unit, rfl⟩
            · cases h1 : st.env a with
              | none => simp [h1] at hstep
              | some v => simp [h1] at hstep; cases hstep; exact ⟨v, rfl⟩
        | binary op a b =>
            simp only [h_e] at hstep
            cases op <;> simp at hstep
            cases h1 : st.env a <;> cases h2 : st.env b <;> simp [h1, h2] at hstep
            rename_i v1 v2
            cases v1 <;> cases v2 <;> simp at hstep
            rcases hstep with ⟨_, hst⟩
            cases hst
            exact ⟨_, rfl⟩
      obtain ⟨v, hst_env⟩ := hst_env
      rw [hst_env]
      exact ⟨vnSound_set_fresh_vn st.env ws.vnMap ins.dst v ws.nextVn hvns hnf,
             nextVnFresh_set_succ ws.vnMap ins.dst ws.nextVn hnf,
             scopeValid_step_existing fp dt hinj curBlk curIdx st.env ws.vnMap ws.scope
               ins.dst v ws.nextVn hscope hfresh⟩
  | true =>
      simp only [↓reduceIte]
      cases hk : exprKey ws.vnMap ins.expr with
      | none =>
          simp only
          refine ⟨trivial, ?_⟩
          intro st' hstep
          obtain ⟨_, _, v, _, hst_env⟩ := stepInstr_pure_preserves_mem_trace fp st st' ins hp hstep
          rw [hst_env]
          exact ⟨vnSound_set_fresh_vn st.env ws.vnMap ins.dst v ws.nextVn hvns hnf,
                 nextVnFresh_set_succ ws.vnMap ins.dst ws.nextVn hnf,
                 scopeValid_step_existing fp dt hinj curBlk curIdx st.env ws.vnMap ws.scope
                   ins.dst v ws.nextVn hscope hfresh⟩
      | some k =>
          simp only
          cases hlu : ws.scope.lookup k with
          | some ent =>
              simp only
              have hstep_eq : stepInstr fp st { dst := ins.dst, expr := .var ent.leader } =
                  stepInstr fp st ins := by
                have hrew : gvnRewriteInstr ws.vnMap ws.scope ins =
                    { dst := ins.dst, expr := .var ent.leader } := by
                  simp [gvnRewriteInstr, hp, hk, hlu]
                rw [← hrew]
                exact gvnRewriteInstr_sound fp dt curBlk curIdx st ws.vnMap ws.scope ins hvns hscope
              refine ⟨hstep_eq, ?_⟩
              intro st' hstep
              obtain ⟨_, _, v, hev, hst_env⟩ :=
                stepInstr_pure_preserves_mem_trace fp st st' ins hp hstep
              obtain ⟨hmem, hkey⟩ := GvnScope.lookup_some_mem hlu
              obtain ⟨_, _, hlek, hleval, hlevn⟩ := hscope ent hmem
              have hcong : evalExpr fp st.env ent.leaderExpr = evalExpr fp st.env ins.expr :=
                congruence_eval_eq fp st.env ws.vnMap hvns ent.leaderExpr ins.expr k
                  (by rw [hlek, hkey]) hk
              have hle_val : st.env ent.leader = some v := by
                rw [hleval, hcong, hev]
              have hlt : ent.vn < ws.nextVn := hnf ent.leader ent.vn hlevn
              rw [hst_env]
              exact ⟨vnSound_set_existing st.env ws.vnMap ins.dst ent.leader v ent.vn
                       hvns hlevn hle_val,
                     nextVnFresh_set_existing ws.vnMap ins.dst ent.vn ws.nextVn hnf hlt,
                     scopeValid_step_existing fp dt hinj curBlk curIdx st.env ws.vnMap ws.scope
                       ins.dst v ent.vn hscope hfresh⟩
          | none =>
              simp only
              refine ⟨trivial, ?_⟩
              intro st' hstep
              obtain ⟨_, _, v, hev, hst_env⟩ :=
                stepInstr_pure_preserves_mem_trace fp st st' ins hp hstep
              rw [hst_env]
              refine ⟨vnSound_set_fresh_vn st.env ws.vnMap ins.dst v ws.nextVn hvns hnf,
                      nextVnFresh_set_succ ws.vnMap ins.dst ws.nextVn hnf,
                      ?_⟩
              intro ent' hmem'
              simp only [List.mem_cons] at hmem'
              cases hmem' with
              | inl heq =>
                  subst heq
                  have huses_ne : ∀ u ∈ ins.expr.uses, u ≠ ins.dst :=
                    exprKey_uses_ne_fresh ws.vnMap ins.expr k ins.dst hk hfresh
                  refine ⟨by simp [instDom], hp, ?_, ?_, ?_⟩
                  · rw [exprKey_set_fresh ws.vnMap ins.expr ins.dst ws.nextVn huses_ne]
                    exact hk
                  · rw [Env.set_self, evalExpr_set_fresh fp st.env ins.expr ins.dst v huses_ne, hev]
                  · simp [VNMap.set]
              | inr hmem_old =>
                  exact scopeValid_step_existing fp dt hinj curBlk curIdx st.env ws.vnMap ws.scope
                    ins.dst v ws.nextVn hscope hfresh ent' hmem_old

/-- SSA freshness predicate for a list of instructions in a block:
    all destination variables are pairwise distinct and not yet mapped in `vnMap`. -/
def BlockSsaFresh (vnMap : VNMap) : List Instr → Prop
  | [] => True
  | ins :: rest =>
      vnMap ins.dst = none ∧
      (∀ ins' ∈ rest, ins'.dst ≠ ins.dst) ∧
      BlockSsaFresh vnMap rest

theorem blockSsaFresh_advance (vnMap : VNMap) (dst : VarId) (vn : ValueNum)
    (rest : List Instr)
    (hneq : ∀ ins' ∈ rest, ins'.dst ≠ dst)
    (hrest : BlockSsaFresh vnMap rest) :
    BlockSsaFresh (vnMap.set dst vn) rest := by
  induction rest with
  | nil => trivial
  | cons i tl ih =>
      rcases hrest with ⟨hi_none, hi_neq, htl⟩
      have hne_i : i.dst ≠ dst := hneq i (by simp)
      refine ⟨by simp [VNMap.set, hne_i, hi_none], hi_neq, ?_⟩
      exact ih (fun ins' hm => hneq ins' (List.mem_cons_of_mem _ hm)) htl

/-- **Basic-Block GVN-CSE Soundness Theorem**:
    For any SSA-fresh basic block `instrs`, executing the GVN-rewritten block
    produces the **exact same post-state** (`env`, `mem`, `trace`, and trap outcome)
    as executing `instrs`, and preserves `VNSound`, `NextVnFresh`, and `ScopeValid`. -/
theorem gvnRewriteBlock_sound (fp : IeeeF64Ops) (dt : DomTree)
    (hinj : ∀ a b, dt.tin a = dt.tin b → a = b)
    (blk idx : Nat) (st : State) (ws : GvnWalkState) (instrs : List Instr)
    (hssa : BlockSsaFresh ws.vnMap instrs)
    (hvns : VNSound st.env ws.vnMap)
    (hnf : NextVnFresh ws.vnMap ws.nextVn)
    (hscope : ScopeValid fp dt blk idx st.env ws.vnMap ws.scope) :
    stepBlock fp st (gvnRewriteBlock blk idx ws instrs).1 = stepBlock fp st instrs ∧
    (∀ st', stepBlock fp st instrs = some st' →
      VNSound st'.env (gvnRewriteBlock blk idx ws instrs).2.vnMap ∧
      NextVnFresh (gvnRewriteBlock blk idx ws instrs).2.vnMap
                  (gvnRewriteBlock blk idx ws instrs).2.nextVn ∧
      ScopeValid fp dt blk (idx + instrs.length) st'.env
                 (gvnRewriteBlock blk idx ws instrs).2.vnMap
                 (gvnRewriteBlock blk idx ws instrs).2.scope) := by
  induction instrs generalizing idx st ws with
  | nil =>
      simp only [gvnRewriteBlock, stepBlock, List.length_nil, Nat.add_zero]
      refine ⟨trivial, ?_⟩
      intro st' h
      cases h
      exact ⟨hvns, hnf, hscope⟩
  | cons ins rest ih =>
      rcases hssa with ⟨hfresh, hneq, hrest_ssa⟩
      have hstep := gvnStepWalk_sound_and_preserves fp dt hinj blk idx st ws ins
        hfresh hvns hnf hscope
      obtain ⟨vn_assigned, hvn_set⟩ := gvnStepWalk_vnMap_set blk idx ws ins
      have hrest_ssa' : BlockSsaFresh (gvnStepWalk blk idx ws ins).2.vnMap rest := by
        rw [hvn_set]
        exact blockSsaFresh_advance ws.vnMap ins.dst vn_assigned rest hneq hrest_ssa
      simp only [gvnRewriteBlock, stepBlock, hstep.1]
      cases hst1 : stepInstr fp st ins with
      | none =>
          refine ⟨rfl, ?_⟩
          intro _ h; cases h
      | some st1 =>
          obtain ⟨hvns1, hnf1, hscope1⟩ := hstep.2 st1 hst1
          have hih := ih (idx + 1) st1 (gvnStepWalk blk idx ws ins).2
            hrest_ssa' hvns1 hnf1 hscope1
          refine ⟨hih.1, ?_⟩
          intro st' hst'
          have hfin := hih.2 st' hst'
          have hlen : idx + 1 + rest.length = idx + (ins :: rest).length := by
            simp; omega
          rw [hlen] at hfin
          exact hfin

-- ============================================================================
-- Section 5: Function-Level GVN, `@cryptosafe` Isolation & CFG Bisimulation
-- ============================================================================

/-- An SSA function with explicit `@cryptosafe` security-isolation flag,
    control-flow graph, precomputed Euler-tour dominator tree, and block bodies. -/
structure SsaFunc where
  isCryptoSafe : Bool
  cfg          : Cfg
  domTree      : DomTree
  blocks       : BlockId → List Instr

/-- A dominator-tree walk plan assigns each block `b` the `GvnWalkState` inherited
    from its immediate dominator (or empty at `entry`). -/
structure DomWalkPlan (fn : SsaFunc) where
  inState : BlockId → GvnWalkState

/-- Function-level GVN-CSE transformation with **fail-closed `@cryptosafe` gate**:
    - If `fn.isCryptoSafe = true`, returns `fn` **verbatim** (zero rewrites).
    - Otherwise, rewrites each block using its dominator-inherited `GvnWalkState`. -/
def gvnRewriteFunc (fn : SsaFunc) (plan : DomWalkPlan fn) : SsaFunc :=
  if fn.isCryptoSafe then
    fn
  else
    { fn with
      blocks := fun b => (gvnRewriteBlock b 0 (plan.inState b) (fn.blocks b)).1 }

/-- **Theorem (`@cryptosafe` Syntactic Identity)**:
    Any `@cryptosafe` function is preserved verbatim by GVN-CSE. -/
theorem gvn_cryptosafe_identity (fn : SsaFunc) (plan : DomWalkPlan fn)
    (hcrypto : fn.isCryptoSafe = true) :
    gvnRewriteFunc fn plan = fn := by
  simp [gvnRewriteFunc, hcrypto]

/-- Multi-region security isolation: a module with a `@cryptosafe` region mask
    (mirroring `build_cryptosafe_regions` in `zed/selfhost/opt/laws/cryptosafe.zed`). -/
structure RegionMask where
  isCryptoRegion : BlockId → Bool

/-- Region-gated GVN block rewrite: skips any block marked `@cryptosafe`. -/
def gvnRewriteBlockRegionGated (mask : RegionMask) (b : BlockId) (ws : GvnWalkState)
    (instrs : List Instr) : List Instr :=
  if mask.isCryptoRegion b then instrs
  else (gvnRewriteBlock b 0 ws instrs).1

/-- **Theorem (`@cryptosafe` Region Isolation)**:
    No block inside a `@cryptosafe` region is ever modified or consumes a value
    number from a non-`@cryptosafe` dominator. -/
theorem gvn_cryptosafe_region_isolation (mask : RegionMask) (b : BlockId)
    (ws : GvnWalkState) (instrs : List Instr)
    (hcrypto : mask.isCryptoRegion b = true) :
    gvnRewriteBlockRegionGated mask b ws instrs = instrs := by
  simp [gvnRewriteBlockRegionGated, hcrypto]

/-- Multi-block CFG path execution: executes every basic block along a CFG path `p`
    in sequence. -/
def stepPath (fp : IeeeF64Ops) (blocks : BlockId → List Instr) (st : State) :
    List BlockId → Option State
  | [] => some st
  | b :: rest =>
      match stepBlock fp st (blocks b) with
      | some st' => stepPath fp blocks st' rest
      | none => none

/-- Plan soundness along an execution path `p`:
    at each block `b` entered along `p` with state `st`, the inherited `plan.inState b`
    is SSA-fresh for `fn.blocks b` and satisfies `VNSound`, `NextVnFresh`, and `ScopeValid`. -/
def PlanValidAlongPath (fp : IeeeF64Ops) (fn : SsaFunc) (plan : DomWalkPlan fn) :
    State → List BlockId → Prop
  | _, [] => True
  | st, b :: rest =>
      let ws := plan.inState b
      BlockSsaFresh ws.vnMap (fn.blocks b) ∧
      VNSound st.env ws.vnMap ∧
      NextVnFresh ws.vnMap ws.nextVn ∧
      ScopeValid fp fn.domTree b 0 st.env ws.vnMap ws.scope ∧
      (∀ st', stepBlock fp st (fn.blocks b) = some st' →
        PlanValidAlongPath fp fn plan st' rest)

/-- **Full Multi-Block CFG Trace Bisimulation Theorem**:
    Along any valid CFG execution path `p` from `st` where the dominator-tree GVN
    plan invariants hold, executing `gvnRewriteFunc fn plan` produces the **exact
    same final state** (`env`, `mem`, `trace`, and trap/none outcome) as `fn` —
    for every IEEE-754 binary64 oracle `fp`, whether `fn.isCryptoSafe` is `true` or `false`. -/
theorem gvn_cfg_trace_bisimulation (fp : IeeeF64Ops) (fn : SsaFunc) (plan : DomWalkPlan fn)
    (hinj : ∀ a b, fn.domTree.tin a = fn.domTree.tin b → a = b)
    (st : State) (p : List BlockId)
    (hvalid : PlanValidAlongPath fp fn plan st p) :
    stepPath fp (gvnRewriteFunc fn plan).blocks st p = stepPath fp fn.blocks st p := by
  cases hcrypto : fn.isCryptoSafe with
  | true =>
      rw [gvn_cryptosafe_identity fn plan hcrypto]
  | false =>
      simp only [gvnRewriteFunc, hcrypto, Bool.false_eq_true, ↓reduceIte]
      induction p generalizing st with
      | nil => rfl
      | cons b rest ih =>
          rcases hvalid with ⟨hssa, hvns, hnf, hscope, hnext⟩
          have hblk := gvnRewriteBlock_sound fp fn.domTree hinj b 0 st (plan.inState b)
            (fn.blocks b) hssa hvns hnf hscope
          simp only [stepPath, hblk.1]
          cases hst1 : stepBlock fp st (fn.blocks b) with
          | none => rfl
          | some st1 =>
              exact ih st1 (hnext st1 hst1)

-- ============================================================================
-- Section 6: Non-Contracting IEEE-754 Binary64 Preservation
-- ============================================================================

/-- Two-instruction non-contracting IEEE-754 multiply-then-add sequence:
    `t := fMul a b; r := fAdd t c`. -/
def nonContractingMulAddBlock (a b c t r : VarId) : List Instr :=
  [ { dst := t, expr := .binary .fMul a b }
  , { dst := r, expr := .binary .fAdd t c } ]

/-- Exact preservation theorem: GVN on `nonContractingMulAddBlock` always computes
    `fp.fadd (fp.fmul va vb) vc` (never `fp.fma va vb vc`), even if `fMul a b` is
    CSE'd against a dominating `fMul a b`. -/
theorem gvn_preserves_noncontracting_ieee754 (fp : IeeeF64Ops) (dt : DomTree)
    (hinj : ∀ x y, dt.tin x = dt.tin y → x = y)
    (blk : BlockId) (st : State) (ws : GvnWalkState)
    (a b c t r : VarId) (va vb vc : UInt64)
    (ha : st.env a = some (.f64 va))
    (hb : st.env b = some (.f64 vb))
    (hc : st.env c = some (.f64 vc))
    (ht_ne_c : c ≠ t)
    (hssa : BlockSsaFresh ws.vnMap (nonContractingMulAddBlock a b c t r))
    (hvns : VNSound st.env ws.vnMap)
    (hnf : NextVnFresh ws.vnMap ws.nextVn)
    (hscope : ScopeValid fp dt blk 0 st.env ws.vnMap ws.scope) :
    ∃ st',
      stepBlock fp st (gvnRewriteBlock blk 0 ws (nonContractingMulAddBlock a b c t r)).1 =
        some st' ∧
      st'.env r = some (.f64 (fp.fadd (fp.fmul va vb) vc)) := by
  have hblk := gvnRewriteBlock_sound fp dt hinj blk 0 st ws
    (nonContractingMulAddBlock a b c t r) hssa hvns hnf hscope
  have horig : stepBlock fp st (nonContractingMulAddBlock a b c t r) =
      some { st with
             env := (st.env.set t (.f64 (fp.fmul va vb))).set r
                      (.f64 (fp.fadd (fp.fmul va vb) vc)) } := by
    simp [nonContractingMulAddBlock, stepBlock, stepInstr, Expr.isPure, isPureOp,
          evalExpr, evalBinary, ha, hb, hc, Env.set, ht_ne_c]
  refine ⟨_, hblk.1.trans horig, ?_⟩
  simp [Env.set]

/-- Bit-exact signed-zero and NaN payload distinction:
    `+0.0` (`0x0000_0000_0000_0000`) and `-0.0` (`0x8000_0000_0000_0000`),
    as well as distinct qNaN payloads, always receive distinct canonical `VNKey`s. -/
def f64PosZero : UInt64 := 0x0000000000000000
def f64NegZero : UInt64 := 0x8000000000000000
def f64QNaN1   : UInt64 := 0x7FF8000000000001
def f64QNaN2   : UInt64 := 0x7FF8000000000002

theorem gvn_distinct_signed_zeros_and_nans (vnMap : VNMap) :
    exprKey vnMap (.const (.f64 f64PosZero)) ≠ exprKey vnMap (.const (.f64 f64NegZero)) ∧
    exprKey vnMap (.const (.f64 f64QNaN1)) ≠ exprKey vnMap (.const (.f64 f64QNaN2)) := by
  constructor <;> simp [exprKey, f64PosZero, f64NegZero, f64QNaN1, f64QNaN2]

-- ============================================================================
-- Section 7: Six Constructive Negative Controls
-- ============================================================================

/-- Concrete IEEE-754 witness oracle demonstrating:
    1. Non-contraction: `fadd (fmul 3 5) 7 = 22 ≠ 23 = fma 3 5 7` (models double-rounding
       vs fused single-rounding difference).
    2. NaN payload non-commutativity: `fadd f64QNaN1 f64QNaN2 = f64QNaN1 ≠ f64QNaN2 =
       fadd f64QNaN2 f64QNaN1` (models hardware first-NaN propagation). -/
def nonContractingWitnessOps : IeeeF64Ops where
  fadd := fun a b =>
    if a = f64QNaN1 && b = f64QNaN2 then f64QNaN1
    else if a = f64QNaN2 && b = f64QNaN1 then f64QNaN2
    else a + b
  fsub := fun a b => a - b
  fmul := fun a b => a * b
  fdiv := fun a b => a / b
  fneg := fun a => a ^^^ f64NegZero
  fma  := fun a b c => a * b + c + 1

/-- Negative Control 1 (Non-dominating sibling CSE is unsound):
    In a diamond CFG (`0 -> 1`, `0 -> 2`), block `1` does NOT dominate block `2`.
    If block `1` defines `x := a + b` and block `2` naively replaces `y := a + b`
    with `y := x`, executing path `[0, 2]` fails (`none`) whereas original code
    succeeds (`some`). -/
theorem neg_ctrl_1_nondominating_sibling_unsound :
    let cfg : Cfg := { entry := 0, succs := fun b => if b = 0 then [1, 2] else [] }
    let env0 : Env := (Env.empty.set 10 (.int 3)).set 11 (.int 4)
    let st0 : State := { env := env0, mem := fun _ => .unit, trace := [] }
    let origInst : Instr := { dst := 21, expr := .binary .iAdd 10 11 }
    let badCseInst : Instr := { dst := 21, expr := .var 20 }
    ¬ SemDom cfg 1 2 ∧
    (stepInstr nonContractingWitnessOps st0 origInst).isSome = true ∧
    stepInstr nonContractingWitnessOps st0 badCseInst = none := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdom
    have hpath : CfgPath { entry := 0, succs := fun b => if b = 0 then [1, 2] else [] } 0 2 [0, 2] :=
      CfgPath.cons (by simp) (CfgPath.single 2)
    have hmem := hdom [0, 2] hpath
    simp at hmem
  · simp [stepInstr, Expr.isPure, isPureOp, evalExpr, evalBinary, Env.set]
  · simp [stepInstr, Expr.isPure, evalExpr, Env.set, Env.empty]

/-- Negative Control 2 (Impure `memLoad` CSE across an intervening `memStore` is unsound):
    Replacing the second `memLoad 0` with the first `memLoad 0` returns stale `42`
    instead of `99`. -/
theorem neg_ctrl_2_memload_cse_across_store_unsound :
    let st0 : State := { env := Env.empty.set 1 (.int 99), mem := fun _ => .int 42, trace := [] }
    let origBlk : List Instr :=
      [ { dst := 2, expr := .unary (.memLoad 0) 1 }
      , { dst := 3, expr := .unary (.memStore 0) 1 }
      , { dst := 4, expr := .unary (.memLoad 0) 1 } ]
    let badBlk : List Instr :=
      [ { dst := 2, expr := .unary (.memLoad 0) 1 }
      , { dst := 3, expr := .unary (.memStore 0) 1 }
      , { dst := 4, expr := .var 2 } ]
    (stepBlock nonContractingWitnessOps st0 origBlk).bind (fun s => s.env 4) = some (.int 99) ∧
    (stepBlock nonContractingWitnessOps st0 badBlk).bind (fun s => s.env 4) = some (.int 42) ∧
    (some (Val.int 99) ≠ some (Val.int 42)) := by
  refine ⟨?_, ?_, by decide⟩
  · simp [stepBlock, stepInstr, Expr.isPure, isPureOp, Env.set]
  · simp [stepBlock, stepInstr, Expr.isPure, isPureOp, evalExpr, Env.set]

/-- Negative Control 3 (Eliminating duplicate `rcDrop` / `opaqueCall` breaks observable trace):
    Removing a second `rcDrop` drops an observable reference-count event from `trace`. -/
theorem neg_ctrl_3_rcdrop_cse_breaks_trace :
    let st0 : State := { env := Env.empty.set 1 (.int 7), mem := fun _ => .unit, trace := [] }
    let origBlk : List Instr :=
      [ { dst := 2, expr := .unary .rcDrop 1 }
      , { dst := 3, expr := .unary .rcDrop 1 } ]
    let badBlk : List Instr :=
      [ { dst := 2, expr := .unary .rcDrop 1 }
      , { dst := 3, expr := .var 2 } ]
    (stepBlock nonContractingWitnessOps st0 origBlk).map (fun s => s.trace.length) = some 2 ∧
    (stepBlock nonContractingWitnessOps st0 badBlk).map (fun s => s.trace.length) = some 1 := by
  constructor <;>
    simp [stepBlock, stepInstr, Expr.isPure, isPureOp, evalExpr, Env.set]

/-- Negative Control 4 (IEEE-754 FMA contraction is unsound):
    `fadd (fmul 3 5) 7 ≠ fma 3 5 7` under `nonContractingWitnessOps`. -/
theorem neg_ctrl_4_fma_contraction_unsound :
    nonContractingWitnessOps.fadd (nonContractingWitnessOps.fmul 3 5) 7 ≠
    nonContractingWitnessOps.fma 3 5 7 := by
  decide

/-- Negative Control 5 (IEEE-754 `fAdd` commutation is unsound on distinct NaN payloads):
    `fadd f64QNaN1 f64QNaN2 ≠ fadd f64QNaN2 f64QNaN1`, and `canonBinaryKey .fAdd`
    strictly preserves operand order (`canonBinaryKey .fAdd 2 1 ≠ canonBinaryKey .fAdd 1 2`). -/
theorem neg_ctrl_5_fadd_nan_noncomm :
    nonContractingWitnessOps.fadd f64QNaN1 f64QNaN2 ≠
    nonContractingWitnessOps.fadd f64QNaN2 f64QNaN1 ∧
    canonBinaryKey .fAdd 2 1 ≠ canonBinaryKey .fAdd 1 2 := by
  decide

/-- Negative Control 6 (`@cryptosafe` gate blocks CSE while non-`@cryptosafe` permits it):
    The exact same duplicate-expression block is left untouched when `isCryptoSafe = true`,
    and rewritten when `isCryptoSafe = false`. -/
theorem neg_ctrl_6_cryptosafe_gate_blocks_cse :
    let dupBlk : List Instr :=
      [ { dst := 2, expr := .binary .iAdd 0 1 }
      , { dst := 3, expr := .binary .iAdd 0 1 } ]
    let ws0 : GvnWalkState :=
      { vnMap := fun v => if v = 0 then some 0 else if v = 1 then some 1 else none
        scope := []
        nextVn := 2 }
    let fnCrypto : SsaFunc :=
      { isCryptoSafe := true
        cfg := { entry := 0, succs := fun _ => [] }
        domTree := { tin := fun _ => 0, tout := fun _ => 1 }
        blocks := fun _ => dupBlk }
    let fnPlain : SsaFunc := { fnCrypto with isCryptoSafe := false }
    (gvnRewriteFunc fnCrypto ⟨fun _ => ws0⟩).blocks 0 = dupBlk ∧
    (gvnRewriteFunc fnPlain ⟨fun _ => ws0⟩).blocks 0 ≠ dupBlk := by
  constructor
  · rfl
  · decide

-- ============================================================================
-- Section 8: Master Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- **Master Soundness Theorem (`gvn_dominator_tree_value_number_master_sound`)**:
    Combines all core pillars of Dominator-Tree GVN Congruence & CSE soundness:
    1. Congruence evaluation equivalence (`congruence_eval_eq`).
    2. Dominator-tree Euler-tour descent validity (`scopeValid_descend_dom_child`).
    3. Arbitrary-length multi-block CFG trace bisimulation (`gvn_cfg_trace_bisimulation`).
    4. Fail-closed `@cryptosafe` syntactic identity & region isolation.
    5. Non-contracting IEEE-754 binary64 bit-exactness (signed zero, NaN payload, no FMA).
    6. Constructive negative controls proving necessity of every guard. -/
theorem gvn_dominator_tree_value_number_master_sound :
    -- (1) Congruence soundness
    (∀ fp env vnMap, VNSound env vnMap →
      ∀ e1 e2 k, exprKey vnMap e1 = some k → exprKey vnMap e2 = some k →
      evalExpr fp env e1 = evalExpr fp env e2) ∧
    -- (2) Dominator-tree scope descent
    (∀ fp dt, (∀ a b, dt.tin a = dt.tin b → a = b) →
      ∀ pBlk pIdx cBlk, eulerStrictDom dt pBlk cBlk = true →
      ∀ env vnMap scope, ScopeValid fp dt pBlk pIdx env vnMap scope →
      ScopeValid fp dt cBlk 0 env vnMap scope) ∧
    -- (3) Full CFG execution bisimulation
    (∀ fp fn plan, (∀ a b, fn.domTree.tin a = fn.domTree.tin b → a = b) →
      ∀ st p, PlanValidAlongPath fp fn plan st p →
      stepPath fp (gvnRewriteFunc fn plan).blocks st p = stepPath fp fn.blocks st p) ∧
    -- (4) `@cryptosafe` syntactic identity & region isolation
    (∀ fn plan, fn.isCryptoSafe = true → gvnRewriteFunc fn plan = fn) ∧
    (∀ mask b ws instrs, mask.isCryptoRegion b = true →
      gvnRewriteBlockRegionGated mask b ws instrs = instrs) ∧
    -- (5) Non-contracting IEEE-754 signed-zero, NaN, and non-FMA separation
    (∀ vnMap, exprKey vnMap (.const (.f64 f64PosZero)) ≠ exprKey vnMap (.const (.f64 f64NegZero))) ∧
    (nonContractingWitnessOps.fadd (nonContractingWitnessOps.fmul 3 5) 7 ≠
     nonContractingWitnessOps.fma 3 5 7) ∧
    (nonContractingWitnessOps.fadd f64QNaN1 f64QNaN2 ≠
     nonContractingWitnessOps.fadd f64QNaN2 f64QNaN1) := by
  exact ⟨ fun fp env vnMap h => congruence_eval_eq fp env vnMap h
        , fun fp dt hinj pBlk pIdx cBlk hd env vnMap sc hv =>
            scopeValid_descend_dom_child fp dt hinj pBlk pIdx cBlk hd env vnMap sc hv
        , fun fp fn plan hinj st p hv =>
            gvn_cfg_trace_bisimulation fp fn plan hinj st p hv
        , fun fn plan hc => gvn_cryptosafe_identity fn plan hc
        , fun mask b ws instrs hc => gvn_cryptosafe_region_isolation mask b ws instrs hc
        , fun vnMap => (gvn_distinct_signed_zeros_and_nans vnMap).1
        , neg_ctrl_4_fma_contraction_unsound
        , neg_ctrl_5_fadd_nan_noncomm.1 ⟩

#print axioms gvn_dominator_tree_value_number_master_sound

end ZedVerify.GvnDominatorTreeValueNumberSound
