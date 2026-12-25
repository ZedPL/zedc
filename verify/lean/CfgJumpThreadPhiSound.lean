/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Correlated-Branch Jump-Threading, Empty Trampoline Block Collapse &
  Exact PHI Predecessor Edge Remapping (`w21_lean_cfgjumpthreadphisound`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CfgJumpThreadPhiSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_cfg_simplify.zed
        (`thread_phi_branches`, `thread_empty_trampolines`,
         `prune_unreachable_blocks`, `merge_single_pred_blocks`,
         `optimize_cfg_simplify_fn`, `@cryptosafe` & `#secret` gates)
    - zed/selfhost/stage1_driver/ir_opt_corr_branch.zed
        (`invert_cc`, `swap_cc`, `cc_implies`, `add_branch_fact`,
         `collect_facts`, `match_cmp_fact`, `intrinsic_bounds`,
         `eval_var_const_facts`, `eval_cmp_facts`, `eval_cond_in_block`,
         `run_corr_branch_round`, `optimize_corr_branch_fn`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Low-ZIR SSA CFG Model, 10-Code Condition Algebra & Parallel PHI Assignments
      - 64-bit architectural words (`BitVec 64`), 10 integer condition codes (`CC`),
        exact `invert`, `swap`, and `implies` algebra with completeness and soundness
      - SSA instructions (`Instr`), block terminators (`Term`), parallel edge PHI
        arguments (`PhiArg`), predecessor-indexed PHI tables (`PhiTable`), and
        `BasicBlock` / `CfgFunc` with `@cryptosafe` and `#secret` metadata

    Part 2 — Operational Semantics, Well-Formedness, Progress & Preservation
      - Parallel PHI argument evaluation (`applyPhiArgs`) with algebraic lookup and
        composition lemmas
      - Small-step (`stepBlock`), multi-step (`StepStar`), and fuel-indexed big-step
        (`evalCfg`) operational semantics with observable side-effect traces
      - `CfgWellFormed` (entry validity, unique block IDs, target validity, `PhiEdgeWF`)
      - Progress (`wf_step_progress`) and target preservation (`wf_step_preserves_valid`)

    Part 3 — Path-Based Dominator Theory & Preservation Under Edge Rewrites
      - Graph edges (`CfgEdge`), paths (`Path`), reachability (`Reachable`), and
        dominance (`Dominates`)
      - Reflexivity, transitivity, entry dominance, and single-predecessor dominance
        (`dominates_single_pred`)
      - Edge-fact dominance transfer and dominator preservation under edge pruning
        (`dominates_preserved_under_edge_prune`) and trampoline bypass
        (`dominates_preserved_under_trampoline_bypass`)

    Part 4 — Empty Trampoline Block Collapse & Exact PHI Predecessor Edge Remapping
      - Direct Low-ZIR empty trampoline collapse (`threadEmptyTrampolines`) and
        bounded chain resolution (`resolveTrampolineChain`) with cycle safety
      - Generalized PHI-forwarding trampoline collapse (`collapsePhiTrampoline`)
        via exact parallel argument composition (`composePhiArgs`)
      - Predecessor-indexed PHI table remapping (`remapPhiPreds`) with conflict-free
        guard, lookup soundness, and PHI well-formedness preservation

    Part 5 — Short-Circuit PHI-Branch Jump-Threading (`thread_phi_branches`)
      - Single-use join block `B_j: bp; br_if bp, tb, fb` threading for both
        constant and dynamic incoming sources
      - Environment-agreement simulation (`EnvAgreeExcept`), step bisimulation,
        whole-CFG semantic equivalence, and `CfgWellFormed` preservation

    Part 6 — Dominator Correlated-Branch & Constant-Bound Range Folding (`ir_opt_corr_branch`)
      - Exact-pair comparison fact matching (`matchCmpFact_sound`)
      - Signed/unsigned constant-bound interval narrowing (`VarInterval`,
        `narrowByFact_sound`, `intrinsicBounds_sound`, `evalRangeCmp_sound`)
      - Dominator-guarded `br_if` and `select` folding soundness, well-formedness,
        and dominator preservation

    Part 7 — `@cryptosafe` / `#secret` Non-Interference & End-to-End Pipeline Composition
      - Control-flow branch trace model (`BranchTrace`)
      - `@cryptosafe` verbatim identity and `#secret` taint preservation theorems
      - Master end-to-end composition theorem uniting all passes

    Part 8 — Negative-Control Counterexample Theorems (`¬ ...`)
      - 10 concrete kernel-checked counterexamples proving strict necessity of
        every safety guard and side-condition

    Part 9 — Kernel-Checked Positive Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CfgJumpThreadPhiSound.lean
-/

namespace ZedVerify.CfgJumpThreadPhiSound

/-! ============================================================================
    Part 1: Low-ZIR SSA CFG Model, Condition Code Algebra & Parallel PHI Args
    ============================================================================ -/

/-- Basic block identifier. -/
abbrev BlockId := Nat

/-- Virtual SSA register identifier. -/
abbrev VReg := Nat

/-- 64-bit Low-ZIR integer word. -/
abbrev Word64 := BitVec 64

/-- The 10 integer condition codes used by `ir_opt_cfg_simplify.zed` and `ir_opt_corr_branch.zed`. -/
inductive CC where
  | eq
  | ne
  | slt
  | sle
  | sgt
  | sge
  | ult
  | ule
  | ugt
  | uge
  deriving DecidableEq, Repr

/-- Exact negation of a condition code (mirrors `invert_cc(cc) = bitXor(cc, 1)`). -/
def CC.invert : CC → CC
  | .eq  => .ne
  | .ne  => .eq
  | .slt => .sge
  | .sge => .slt
  | .sle => .sgt
  | .sgt => .sle
  | .ult => .uge
  | .uge => .ult
  | .ule => .ugt
  | .ugt => .ule

/-- Operand-swapped condition code (mirrors `swap_cc` in `ir_opt_corr_branch.zed`). -/
def CC.swap : CC → CC
  | .eq  => .eq
  | .ne  => .ne
  | .slt => .sgt
  | .sgt => .slt
  | .sle => .sge
  | .sge => .sle
  | .ult => .ugt
  | .ugt => .ult
  | .ule => .uge
  | .uge => .ule

/-- Exact 64-bit evaluation of a condition code on two `Word64` operands. -/
def CC.eval (c : CC) (x y : Word64) : Bool :=
  match c with
  | .eq  => x == y
  | .ne  => x != y
  | .slt => x.slt y
  | .sle => x.sle y
  | .sgt => y.slt x
  | .sge => y.sle x
  | .ult => x.ult y
  | .ule => x.ule y
  | .ugt => y.ult x
  | .uge => y.ule x

/-- Exact condition-code implication relation (mirrors `cc_implies` in `ir_opt_corr_branch.zed`). -/
def CC.implies (factCc queryCc : CC) : Bool :=
  if factCc == queryCc then true
  else match factCc with
  | .slt => queryCc == .sle || queryCc == .ne
  | .sgt => queryCc == .sge || queryCc == .ne
  | .eq  => queryCc == .sle || queryCc == .sge || queryCc == .ule || queryCc == .uge
  | .ult => queryCc == .ule || queryCc == .ne
  | .ugt => queryCc == .uge || queryCc == .ne
  | _    => false

theorem CC.invert_involutive (c : CC) : c.invert.invert = c := by
  cases c <;> rfl

theorem CC.swap_involutive (c : CC) : c.swap.swap = c := by
  cases c <;> rfl

theorem CC.swap_invert (c : CC) : c.invert.swap = c.swap.invert := by
  cases c <;> rfl

theorem CC.eval_invert (c : CC) (x y : Word64) :
    c.invert.eval x y = !(c.eval x y) := by
  cases c <;> simp only [CC.invert, CC.eval]
  · -- eq -> ne
    simp [bne]
  · -- ne -> eq
    simp [bne]
  · -- slt -> sge: y.sle x = !(x.slt y)
    simp only [BitVec.sle, BitVec.slt]
    by_cases h : x.toInt < y.toInt
    · have h2 : ¬ (y.toInt ≤ x.toInt) := by omega
      simp [h, h2]
    · have h2 : y.toInt ≤ x.toInt := by omega
      simp [h, h2]
  · -- sle -> sgt: y.slt x = !(x.sle y)
    simp only [BitVec.sle, BitVec.slt]
    by_cases h : x.toInt ≤ y.toInt
    · have h2 : ¬ (y.toInt < x.toInt) := by omega
      simp [h, h2]
    · have h2 : y.toInt < x.toInt := by omega
      simp [h, h2]
  · -- sgt -> sle: x.sle y = !(y.slt x)
    simp only [BitVec.sle, BitVec.slt]
    by_cases h : y.toInt < x.toInt
    · have h2 : ¬ (x.toInt ≤ y.toInt) := by omega
      simp [h, h2]
    · have h2 : x.toInt ≤ y.toInt := by omega
      simp [h, h2]
  · -- sge -> slt: x.slt y = !(y.sle x)
    simp only [BitVec.sle, BitVec.slt]
    by_cases h : y.toInt ≤ x.toInt
    · have h2 : ¬ (x.toInt < y.toInt) := by omega
      simp [h, h2]
    · have h2 : x.toInt < y.toInt := by omega
      simp [h, h2]
  · -- ult -> uge
    simp only [BitVec.ule, BitVec.ult]
    by_cases h : x.toNat < y.toNat
    · have h2 : ¬ (y.toNat ≤ x.toNat) := by omega
      simp [h, h2]
    · have h2 : y.toNat ≤ x.toNat := by omega
      simp [h, h2]
  · -- ule -> ugt
    simp only [BitVec.ule, BitVec.ult]
    by_cases h : x.toNat ≤ y.toNat
    · have h2 : ¬ (y.toNat < x.toNat) := by omega
      simp [h, h2]
    · have h2 : y.toNat < x.toNat := by omega
      simp [h, h2]
  · -- ugt -> ule
    simp only [BitVec.ule, BitVec.ult]
    by_cases h : y.toNat < x.toNat
    · have h2 : ¬ (x.toNat ≤ y.toNat) := by omega
      simp [h, h2]
    · have h2 : x.toNat ≤ y.toNat := by omega
      simp [h, h2]
  · -- uge -> ult
    simp only [BitVec.ule, BitVec.ult]
    by_cases h : y.toNat ≤ x.toNat
    · have h2 : ¬ (x.toNat < y.toNat) := by omega
      simp [h, h2]
    · have h2 : x.toNat < y.toNat := by omega
      simp [h, h2]

theorem CC.eval_swap (c : CC) (x y : Word64) :
    c.swap.eval x y = c.eval y x := by
  cases c <;> simp only [CC.swap, CC.eval]
  · -- eq
    by_cases h : x = y
    · subst h; simp
    · have h1 : (x == y) = false := beq_false_of_ne h
      have h2 : (y == x) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2]
  · -- ne
    by_cases h : x = y
    · subst h; simp
    · have h1 : (x == y) = false := beq_false_of_ne h
      have h2 : (y == x) = false := beq_false_of_ne (Ne.symm h)
      simp [bne, h1, h2]
  all_goals rfl

theorem CC.implies_refl (c : CC) : CC.implies c c = true := by
  cases c <;> decide

theorem CC.implies_swap (f q : CC) :
    CC.implies f q = true → CC.implies f.swap q.swap = true := by
  cases f <;> cases q <;> decide

theorem CC.implies_sound (f q : CC) (x y : Word64)
    (hImp : CC.implies f q = true) (hFact : f.eval x y = true) :
    q.eval x y = true := by
  cases f <;> cases q <;> simp [CC.implies] at hImp
  all_goals simp only [CC.eval, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule] at hFact ⊢
  all_goals
    first
    | exact hFact
    | (have hx : x = y := by simpa using hFact
       subst hx; simp; done)
    | (have hlt : x.toInt < y.toInt := by simpa using hFact
       simp [Int.le_of_lt hlt]; done)
    | (have hlt : x.toInt < y.toInt := by simpa using hFact
       have hne : x ≠ y := by intro heq; subst heq; omega
       simp [bne, beq_false_of_ne hne]; done)
    | (have hlt : y.toInt < x.toInt := by simpa using hFact
       simp [Int.le_of_lt hlt]; done)
    | (have hlt : y.toInt < x.toInt := by simpa using hFact
       have hne : x ≠ y := by intro heq; subst heq; omega
       simp [bne, beq_false_of_ne hne]; done)
    | (have hlt : x.toNat < y.toNat := by simpa using hFact
       simp [Nat.le_of_lt hlt]; done)
    | (have hlt : x.toNat < y.toNat := by simpa using hFact
       have hne : x ≠ y := by intro heq; subst heq; omega
       simp [bne, beq_false_of_ne hne]; done)
    | (have hlt : y.toNat < x.toNat := by simpa using hFact
       simp [Nat.le_of_lt hlt]; done)
    | (have hlt : y.toNat < x.toNat := by simpa using hFact
       have hne : x ≠ y := by intro heq; subst heq; omega
       simp [bne, beq_false_of_ne hne]; done)

theorem CC.implies_invert_sound (f q : CC) (x y : Word64)
    (hImp : CC.implies f q.invert = true) (hFact : f.eval x y = true) :
    q.eval x y = false := by
  have h1 := CC.implies_sound f q.invert x y hImp hFact
  rw [CC.eval_invert] at h1
  cases hq : q.eval x y <;> simp_all

/-- Encodes a Boolean as a Low-ZIR 64-bit integer (`1` for `true`, `0` for `false`). -/
def boolToWord64 (b : Bool) : Word64 :=
  if b then 1#64 else 0#64

/-- Tests truthiness of a Low-ZIR 64-bit integer (`w ≠ 0`). -/
def word64ToBool (w : Word64) : Bool :=
  w != 0#64

theorem word64ToBool_boolToWord64 (b : Bool) :
    word64ToBool (boolToWord64 b) = b := by
  cases b <;> decide

/-- Edge-carried parallel PHI assignment `(dst, src)` matching Low-ZIR `phi_dsts`/`phi_srcs`. -/
structure PhiArg where
  dst : VReg
  src : VReg
  deriving DecidableEq, Repr

/-- Low-ZIR SSA body instructions. -/
inductive Instr where
  | constI64 (dst : VReg) (imm : Word64)
  | cmp (dst : VReg) (a b : VReg) (cc : CC)
  | binAnd (dst : VReg) (a b : VReg)
  | binAdd (dst : VReg) (a b : VReg)
  | select (dst : VReg) (cond tVal fVal : VReg)
  | copy (dst : VReg) (src : VReg)
  | effect (dst : VReg) (tag : Nat) (arg : VReg)
  deriving DecidableEq, Repr

/-- Destination virtual register defined by a body instruction. -/
def Instr.dstReg : Instr → VReg
  | .constI64 d _ => d
  | .cmp d _ _ _ => d
  | .binAnd d _ _ => d
  | .binAdd d _ _ => d
  | .select d _ _ _ => d
  | .copy d _ => d
  | .effect d _ _ => d

/-- Virtual registers read by a body instruction. -/
def Instr.usedRegs : Instr → List VReg
  | .constI64 _ _ => []
  | .cmp _ a b _ => [a, b]
  | .binAnd _ a b => [a, b]
  | .binAdd _ a b => [a, b]
  | .select _ c t f => [c, t, f]
  | .copy _ s => [s]
  | .effect _ _ a => [a]

/-- Low-ZIR basic block terminators. -/
inductive Term where
  | jmp (target : BlockId) (phiArgs : List PhiArg)
  | brIf (cond : VReg) (tTarget : BlockId) (fTarget : BlockId)
  | ret (val : VReg)
  deriving DecidableEq, Repr

/-- Successor block IDs of a terminator. -/
def Term.succs : Term → List BlockId
  | .jmp t _ => [t]
  | .brIf _ t f => [t, f]
  | .ret _ => []

/-- Virtual registers read by a terminator (including outgoing edge `phiArgs` sources). -/
def Term.usedRegs : Term → List VReg
  | .jmp _ args => args.map PhiArg.src
  | .brIf c _ _ => [c]
  | .ret v => [v]

/-- A Low-ZIR SSA basic block with explicit `IR_BLOCK_PARAM` list, body, and terminator. -/
structure BasicBlock where
  id : BlockId
  params : List VReg
  body : List Instr
  term : Term
  deriving DecidableEq, Repr

/-- A Low-ZIR SSA CFG function with `@cryptosafe` and per-vreg `#secret` taint metadata. -/
structure CfgFunc where
  entry : BlockId
  blocks : List BasicBlock
  cryptosafe : Bool := false
  secretVRegs : List VReg := []
  deriving DecidableEq, Repr

/-- Looks up a basic block by its `BlockId`. -/
def CfgFunc.getBlock (cfg : CfgFunc) (bid : BlockId) : Option BasicBlock :=
  cfg.blocks.find? (fun blk => blk.id == bid)

/-- Returns `true` iff virtual register `v` is secret-tainted. -/
def CfgFunc.isSecret (cfg : CfgFunc) (v : VReg) : Bool :=
  cfg.secretVRegs.contains v

/-- Predecessor-indexed PHI node (classic SSA PHI representation for explicit edge remapping). -/
structure PhiNode where
  dst : VReg
  incoming : List (BlockId × VReg)
  deriving DecidableEq, Repr

/-- Looks up the incoming source vreg for predecessor `pred` in a `PhiNode`. -/
def PhiNode.lookup (phi : PhiNode) (pred : BlockId) : Option VReg :=
  (phi.incoming.find? (fun p => p.1 == pred)).map Prod.snd

/-- Predecessor-indexed PHI table for a single basic block. -/
abbrev PhiTable := List PhiNode

/-! ============================================================================
    Part 2: Operational Semantics, Well-Formedness, Progress & Preservation
    ============================================================================ -/

/-- Virtual register environment mapping each `VReg` to its current 64-bit value. -/
abbrev Env := VReg → Word64

/-- Observable side-effect trace (sequence of `(tag, argument)` events). -/
abbrev Trace := List (Nat × Word64)

/-- Updates a single register in an environment. -/
def Env.set (env : Env) (r : VReg) (w : Word64) : Env :=
  fun x => if x == r then w else env x

theorem Env.set_same (env : Env) (r : VReg) (w : Word64) :
    Env.set env r w r = w := by
  simp [Env.set]

theorem Env.set_other (env : Env) (r x : VReg) (w : Word64) (hne : x ≠ r) :
    Env.set env r w x = env x := by
  simp [Env.set, hne]

/-- Looks up the source vreg assigned to `dst` in a list of parallel `PhiArg`s. -/
def lookupPhiArg (args : List PhiArg) (r : VReg) : Option VReg :=
  (args.find? (fun a => a.dst == r)).map PhiArg.src

/-- Parallel PHI assignment semantics: all `src` registers are read in the *pre-transition*
    environment `env` simultaneously, and only registers listed in `args` are updated. -/
def applyPhiArgs (env : Env) (args : List PhiArg) : Env :=
  fun r =>
    match lookupPhiArg args r with
    | some s => env s
    | none   => env r

theorem applyPhiArgs_nil (env : Env) :
    applyPhiArgs env [] = env := by
  funext r
  simp [applyPhiArgs, lookupPhiArg]

theorem applyPhiArgs_lookup_some (env : Env) (args : List PhiArg) (r s : VReg)
    (h : lookupPhiArg args r = some s) :
    applyPhiArgs env args r = env s := by
  simp [applyPhiArgs, h]

theorem applyPhiArgs_lookup_none (env : Env) (args : List PhiArg) (r : VReg)
    (h : lookupPhiArg args r = none) :
    applyPhiArgs env args r = env r := by
  simp [applyPhiArgs, h]

theorem lookupPhiArg_none_of_not_mem (args : List PhiArg) (r : VReg)
    (hNotMem : r ∉ args.map PhiArg.dst) :
    lookupPhiArg args r = none := by
  induction args with
  | nil => simp [lookupPhiArg]
  | cons a tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
    have hne : (a.dst == r) = false := by
      cases h : (a.dst == r)
      · rfl
      · exfalso
        have heq : a.dst = r := by simpa using h
        exact hNotMem.1 heq.symm
    simp only [lookupPhiArg, List.find?_cons, hne]
    exact ih hNotMem.2

theorem lookupPhiArg_mem_of_nodup (args : List PhiArg) (a : PhiArg)
    (hNodup : (args.map PhiArg.dst).Nodup) (hMem : a ∈ args) :
    lookupPhiArg args a.dst = some a.src := by
  induction args with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    simp only [List.mem_cons] at hMem
    rcases hMem with rfl | hTl
    · simp [lookupPhiArg]
    · have hne : (hd.dst == a.dst) = false := by
        cases h : (hd.dst == a.dst)
        · rfl
        · exfalso
          have heq : hd.dst = a.dst := by simpa using h
          have hIn : a.dst ∈ tl.map PhiArg.dst := List.mem_map.mpr ⟨a, hTl, rfl⟩
          rw [← heq] at hIn
          exact hNodup.1 hIn
      simp only [lookupPhiArg, List.find?_cons, hne]
      exact ih hNodup.2 hTl

theorem applyPhiArgs_single (env : Env) (d s : VReg) :
    applyPhiArgs env [⟨d, s⟩] = Env.set env d (env s) := by
  funext r
  by_cases h : r = d
  · subst h
    simp [applyPhiArgs, lookupPhiArg, Env.set]
  · have hne : (d == r) = false := by
      cases hc : (d == r)
      · rfl
      · exfalso; exact h (by simpa using hc : d = r).symm
    simp [applyPhiArgs, lookupPhiArg, hne, Env.set, h]

/-- Executes a single SSA body instruction. -/
def execInstr (env : Env) (tr : Trace) : Instr → Env × Trace
  | .constI64 d imm => (Env.set env d imm, tr)
  | .cmp d a b cc => (Env.set env d (boolToWord64 (cc.eval (env a) (env b))), tr)
  | .binAnd d a b => (Env.set env d (env a &&& env b), tr)
  | .binAdd d a b => (Env.set env d (env a + env b), tr)
  | .select d c t f =>
    (Env.set env d (if word64ToBool (env c) then env t else env f), tr)
  | .copy d s => (Env.set env d (env s), tr)
  | .effect d tag arg => (Env.set env d (env arg), tr ++ [(tag, env arg)])

/-- Executes a sequence of SSA body instructions left-to-right. -/
def execBody (env : Env) (tr : Trace) : List Instr → Env × Trace
  | [] => (env, tr)
  | i :: is =>
    let (env', tr') := execInstr env tr i
    execBody env' tr' is

theorem execBody_nil (env : Env) (tr : Trace) :
    execBody env tr [] = (env, tr) := rfl

theorem execBody_append (env : Env) (tr : Trace) (xs ys : List Instr) :
    execBody env tr (xs ++ ys) =
      let (env1, tr1) := execBody env tr xs
      execBody env1 tr1 ys := by
  induction xs generalizing env tr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, execBody]
    exact ih _ _

/-- Dynamic execution state at block entry. -/
structure ExecState where
  cur : BlockId
  env : Env
  trace : Trace

/-- Control-flow branch trace for `@cryptosafe` constant-time analysis. -/
abbrev BranchTrace := List BlockId

/-- Execution outcome of fuel-indexed evaluation. -/
inductive Outcome where
  | returned (val : Word64) (trace : Trace)
  | stuck
  | outOfFuel
  deriving DecidableEq, Repr

/-- Single basic-block transition step.
    Returns `some (Sum.inl nextState)` on control transfer,
    `some (Sum.inr (retVal, trace))` on `ret`, or `none` if stuck (missing block). -/
def stepBlock (cfg : CfgFunc) (st : ExecState) :
    Option (ExecState ⊕ (Word64 × Trace)) :=
  match cfg.getBlock st.cur with
  | none => none
  | some blk =>
    let (env', tr') := execBody st.env st.trace blk.body
    match blk.term with
    | .jmp tgt args =>
      match cfg.getBlock tgt with
      | some _ => some (Sum.inl ⟨tgt, applyPhiArgs env' args, tr'⟩)
      | none => none
    | .brIf cond tT fT =>
      let nextBlk := if word64ToBool (env' cond) then tT else fT
      match cfg.getBlock nextBlk with
      | some _ => some (Sum.inl ⟨nextBlk, env', tr'⟩)
      | none => none
    | .ret v => some (Sum.inr (env' v, tr'))

/-- Fuel-indexed big-step evaluator for a `CfgFunc`. -/
def evalCfg (fuel : Nat) (cfg : CfgFunc) (st : ExecState) : Outcome :=
  match fuel with
  | 0 => .outOfFuel
  | fuel' + 1 =>
    match stepBlock cfg st with
    | none => .stuck
    | some (Sum.inr (v, tr)) => .returned v tr
    | some (Sum.inl st') => evalCfg fuel' cfg st'

/-- Fuel-indexed evaluator starting from `cfg.entry` with empty trace. -/
def runCfg (fuel : Nat) (cfg : CfgFunc) (initEnv : Env) : Outcome :=
  evalCfg fuel cfg ⟨cfg.entry, initEnv, []⟩

/-- Fuel-indexed branch-trace collector for `@cryptosafe` constant-time checks. -/
def evalBranchTrace (fuel : Nat) (cfg : CfgFunc) (st : ExecState) : BranchTrace :=
  match fuel with
  | 0 => [st.cur]
  | fuel' + 1 =>
    match stepBlock cfg st with
    | none => [st.cur]
    | some (Sum.inr _) => [st.cur]
    | some (Sum.inl st') => st.cur :: evalBranchTrace fuel' cfg st'

/-- Inductive small-step relation between block-entry states. -/
inductive Step (cfg : CfgFunc) : ExecState → ExecState → Prop where
  | mk {s1 s2 : ExecState} (h : stepBlock cfg s1 = some (Sum.inl s2)) : Step cfg s1 s2

/-- Reflexive-transitive closure of `Step`. -/
inductive StepStar (cfg : CfgFunc) : ExecState → ExecState → Prop where
  | refl (s : ExecState) : StepStar cfg s s
  | tail {s1 s2 s3 : ExecState} (h1 : Step cfg s1 s2) (h2 : StepStar cfg s2 s3) :
      StepStar cfg s1 s3

/-- Terminating evaluation relation: `s` steps to a state that returns `(val, tr)`. -/
inductive EvalTo (cfg : CfgFunc) : ExecState → Word64 → Trace → Prop where
  | ret {s : ExecState} {v : Word64} {tr : Trace}
      (h : stepBlock cfg s = some (Sum.inr (v, tr))) : EvalTo cfg s v tr
  | step {s1 s2 : ExecState} {v : Word64} {tr : Trace}
      (hStep : stepBlock cfg s1 = some (Sum.inl s2))
      (hRest : EvalTo cfg s2 v tr) : EvalTo cfg s1 v tr

theorem StepStar.trans {cfg : CfgFunc} {s1 s2 s3 : ExecState}
    (h1 : StepStar cfg s1 s2) (h2 : StepStar cfg s2 s3) : StepStar cfg s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | tail hs _ ih => exact .tail hs (ih h2)

theorem evalCfg_of_evalTo {cfg : CfgFunc} {s : ExecState} {v : Word64} {tr : Trace}
    (h : EvalTo cfg s v tr) : ∃ fuel, evalCfg fuel cfg s = .returned v tr := by
  induction h with
  | @ret s v tr hRet =>
    exact ⟨1, by simp [evalCfg, hRet]⟩
  | @step s1 s2 v tr hStep _ ih =>
    rcases ih with ⟨f, hf⟩
    exact ⟨f + 1, by simp [evalCfg, hStep, hf]⟩

theorem evalTo_of_evalCfg {fuel : Nat} {cfg : CfgFunc} {s : ExecState}
    {v : Word64} {tr : Trace}
    (h : evalCfg fuel cfg s = .returned v tr) : EvalTo cfg s v tr := by
  induction fuel generalizing s with
  | zero => simp [evalCfg] at h
  | succ f ih =>
    simp only [evalCfg] at h
    cases hs : stepBlock cfg s with
    | none => simp [hs] at h
    | some res =>
      cases res with
      | inl s' =>
        simp [hs] at h
        exact .step hs (ih h)
      | inr p =>
        simp [hs] at h
        rcases h with ⟨rfl, rfl⟩
        exact .ret hs

theorem evalCfg_mono_returned {fuel1 fuel2 : Nat} {cfg : CfgFunc} {s : ExecState}
    {v : Word64} {tr : Trace}
    (hLe : fuel1 ≤ fuel2) (hRet : evalCfg fuel1 cfg s = .returned v tr) :
    evalCfg fuel2 cfg s = .returned v tr := by
  induction fuel1 generalizing fuel2 s with
  | zero => simp [evalCfg] at hRet
  | succ f1 ih =>
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      simp only [evalCfg] at hRet ⊢
      cases hs : stepBlock cfg s with
      | none => simp [hs] at hRet
      | some res =>
        cases res with
        | inl s' =>
          simp [hs] at hRet ⊢
          exact ih (by omega) hRet
        | inr p =>
          simp [hs] at hRet ⊢
          exact hRet

/-- Structural and PHI-edge well-formedness of a Low-ZIR `CfgFunc`. -/
structure CfgWellFormed (cfg : CfgFunc) : Prop where
  /-- All block IDs in `cfg.blocks` are distinct. -/
  uniqueIds : (cfg.blocks.map BasicBlock.id).Nodup
  /-- Entry block exists and has no block parameters. -/
  entryExists : ∃ blk, cfg.getBlock cfg.entry = some blk ∧ blk.params = []
  /-- Every block has duplicate-free `params`. -/
  paramsNodup : ∀ blk ∈ cfg.blocks, blk.params.Nodup
  /-- Every terminator successor exists in `cfg`. -/
  succsExist : ∀ blk ∈ cfg.blocks, ∀ s ∈ blk.term.succs, (cfg.getBlock s).isSome = true
  /-- PHI Edge Well-Formedness:
      - `jmp tgt args` supplies exactly `tgt.params` (matching destinations in order).
      - `brIf cond tT fT` only targets blocks with empty `params` (Low-ZIR invariant). -/
  phiEdgeWF : ∀ blk ∈ cfg.blocks,
    match blk.term with
    | .jmp tgt args =>
      ∀ tblk, cfg.getBlock tgt = some tblk → args.map PhiArg.dst = tblk.params
    | .brIf _ tT fT =>
      (∀ tblk, cfg.getBlock tT = some tblk → tblk.params = []) ∧
      (∀ fblk, cfg.getBlock fT = some fblk → fblk.params = [])
    | .ret _ => True

theorem getBlock_some_mem {cfg : CfgFunc} {bid : BlockId} {blk : BasicBlock}
    (h : cfg.getBlock bid = some blk) : blk ∈ cfg.blocks ∧ blk.id = bid := by
  unfold CfgFunc.getBlock at h
  have hMem := List.mem_of_find?_eq_some h
  have hPred := List.find?_some h
  exact ⟨hMem, by simpa using hPred⟩

theorem getBlock_of_mem_nodup {cfg : CfgFunc} {blk : BasicBlock}
    (hNodup : (cfg.blocks.map BasicBlock.id).Nodup) (hMem : blk ∈ cfg.blocks) :
    cfg.getBlock blk.id = some blk := by
  rcases cfg with ⟨entry, blks, cs, sv⟩
  simp only [CfgFunc.getBlock] at *
  induction blks with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    simp only [List.mem_cons] at hMem
    rcases hMem with rfl | hTl
    · simp
    · have hne : (hd.id == blk.id) = false := by
        cases h : (hd.id == blk.id)
        · rfl
        · exfalso
          have heq : hd.id = blk.id := by simpa using h
          have hIn : blk.id ∈ tl.map BasicBlock.id := List.mem_map.mpr ⟨blk, hTl, rfl⟩
          rw [← heq] at hIn
          exact hNodup.1 hIn
      simp only [List.find?_cons, hne]
      exact ih hNodup.2 hTl

/-- Progress Theorem: a well-formed CFG at any valid block never gets stuck. -/
theorem wf_step_progress {cfg : CfgFunc} (hWF : CfgWellFormed cfg) (st : ExecState)
    (hValid : (cfg.getBlock st.cur).isSome = true) :
    (stepBlock cfg st).isSome = true := by
  cases hb : cfg.getBlock st.cur with
  | none => simp [hb] at hValid
  | some blk =>
    have hMem := (getBlock_some_mem hb).1
    simp only [stepBlock, hb]
    cases ht : blk.term with
    | jmp tgt args =>
      simp only
      have hSucc := hWF.succsExist blk hMem tgt (by simp [ht, Term.succs])
      cases htg : cfg.getBlock tgt with
      | none => simp [htg] at hSucc
      | some _ => rfl
    | brIf cond tT fT =>
      simp only
      cases hc : word64ToBool ((execBody st.env st.trace blk.body).1 cond)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hSucc := hWF.succsExist blk hMem fT (by simp [ht, Term.succs])
        cases htg : cfg.getBlock fT with
        | none => simp [htg] at hSucc
        | some _ => rfl
      · simp only [↓reduceIte]
        have hSucc := hWF.succsExist blk hMem tT (by simp [ht, Term.succs])
        cases htg : cfg.getBlock tT with
        | none => simp [htg] at hSucc
        | some _ => rfl
    | ret v => rfl

/-- Preservation Theorem: stepping a well-formed CFG preserves block validity. -/
theorem wf_step_preserves_valid {cfg : CfgFunc} (_hWF : CfgWellFormed cfg)
    {s1 s2 : ExecState} (hStep : stepBlock cfg s1 = some (Sum.inl s2)) :
    (cfg.getBlock s2.cur).isSome = true := by
  simp only [stepBlock] at hStep
  cases hb : cfg.getBlock s1.cur with
  | none => simp [hb] at hStep
  | some blk =>
    simp only [hb] at hStep
    cases ht : blk.term with
    | jmp tgt args =>
      simp only [ht] at hStep
      cases htg : cfg.getBlock tgt with
      | none => simp [htg] at hStep
      | some tblk =>
        simp only [htg, Option.some.injEq, Sum.inl.injEq] at hStep
        rw [← hStep]
        simp [htg]
    | brIf cond tT fT =>
      simp only [ht] at hStep
      cases hc : word64ToBool ((execBody s1.env s1.trace blk.body).1 cond) <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hStep
      · cases htg : cfg.getBlock fT with
        | none => simp [htg] at hStep
        | some _ =>
          simp only [htg, Option.some.injEq, Sum.inl.injEq] at hStep
          rw [← hStep]; simp [htg]
      · cases htg : cfg.getBlock tT with
        | none => simp [htg] at hStep
        | some _ =>
          simp only [htg, Option.some.injEq, Sum.inl.injEq] at hStep
          rw [← hStep]; simp [htg]
    | ret v =>
      simp [ht] at hStep

/-- Corollary: a well-formed CFG never evaluates to `.stuck` from its entry block. -/
theorem wf_runCfg_never_stuck {cfg : CfgFunc} (hWF : CfgWellFormed cfg)
    (fuel : Nat) (initEnv : Env) :
    runCfg fuel cfg initEnv ≠ .stuck := by
  rcases hWF.entryExists with ⟨eblk, hEntry, _⟩
  have hStart : (cfg.getBlock cfg.entry).isSome = true := by simp [hEntry]
  suffices ∀ (f : Nat) (st : ExecState),
      (cfg.getBlock st.cur).isSome = true → evalCfg f cfg st ≠ .stuck from
    this fuel ⟨cfg.entry, initEnv, []⟩ hStart
  intro f
  induction f with
  | zero => intro st _; simp [evalCfg]
  | succ f' ih =>
    intro st hVal
    have hProg := wf_step_progress hWF st hVal
    simp only [evalCfg]
    cases hs : stepBlock cfg st with
    | none => simp [hs] at hProg
    | some res =>
      cases res with
      | inr p => simp
      | inl st' =>
        exact ih st' (wf_step_preserves_valid hWF hs)

/-! ============================================================================
    Part 3: Path-Based Dominator Theory & Preservation Under Edge Rewrites
    ============================================================================ -/

/-- Direct control-flow edge `u → v` in `cfg`. -/
def CfgEdge (cfg : CfgFunc) (u v : BlockId) : Prop :=
  ∃ blk, cfg.getBlock u = some blk ∧ v ∈ blk.term.succs

/-- Valid control-flow path in `cfg` from `u` to `v`, recording visited block IDs. -/
inductive CfgPath (cfg : CfgFunc) : BlockId → BlockId → List BlockId → Prop where
  | single (u : BlockId) : CfgPath cfg u u [u]
  | cons {u w v : BlockId} {p : List BlockId}
      (hEdge : CfgEdge cfg u w) (hRest : CfgPath cfg w v p) :
      CfgPath cfg u v (u :: p)

theorem CfgPath.head_mem {cfg : CfgFunc} {u v : BlockId} {p : List BlockId}
    (hp : CfgPath cfg u v p) : u ∈ p := by
  cases hp with
  | single _ => simp
  | cons _ _ => simp

theorem CfgPath.last_mem {cfg : CfgFunc} {u v : BlockId} {p : List BlockId}
    (hp : CfgPath cfg u v p) : v ∈ p := by
  induction hp with
  | single _ => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem CfgPath.append {cfg : CfgFunc} {u w v : BlockId} {p1 p2 : List BlockId}
    (h1 : CfgPath cfg u w p1) (h2 : CfgPath cfg w v p2) :
    ∃ p3, CfgPath cfg u v p3 ∧ ∀ x, x ∈ p3 ↔ x ∈ p1 ∨ x ∈ p2 := by
  induction h1 with
  | single _ =>
    refine ⟨p2, h2, ?_⟩
    intro x
    constructor
    · intro hx; exact Or.inr hx
    · intro h
      rcases h with hx | hx
      · simp at hx; subst hx; exact CfgPath.head_mem h2
      · exact hx
  | @cons a b c rest hEdge _ ih =>
    rcases ih h2 with ⟨p3, hp3, hMem⟩
    refine ⟨a :: p3, .cons hEdge hp3, ?_⟩
    intro x
    simp only [List.mem_cons, hMem]
    exact or_assoc.symm

/-- `b` is reachable from `cfg.entry`. -/
def Reachable (cfg : CfgFunc) (b : BlockId) : Prop :=
  ∃ p, CfgPath cfg cfg.entry b p

/-- `d` dominates `b` in `cfg`: every path from `cfg.entry` to `b` passes through `d`. -/
def Dominates (cfg : CfgFunc) (d b : BlockId) : Prop :=
  ∀ p, CfgPath cfg cfg.entry b p → d ∈ p

theorem dominates_refl (cfg : CfgFunc) (b : BlockId) :
    Dominates cfg b b := by
  intro p hp
  exact CfgPath.last_mem hp

theorem dominates_entry (cfg : CfgFunc) (b : BlockId) :
    Dominates cfg cfg.entry b := by
  intro p hp
  exact CfgPath.head_mem hp

/-- Splits a path `u ~> v` at any intermediate vertex `w ∈ p`. -/
theorem CfgPath.split_at {cfg : CfgFunc} {u v w : BlockId} {p : List BlockId}
    (hp : CfgPath cfg u v p) (hw : w ∈ p) :
    ∃ p1 p2, CfgPath cfg u w p1 ∧ CfgPath cfg w v p2 ∧
      (∀ x, x ∈ p1 → x ∈ p) ∧ (∀ x, x ∈ p2 → x ∈ p) := by
  induction hp with
  | single x =>
    simp at hw
    subst hw
    exact ⟨[w], [w], .single w, .single w, fun _ h => h, fun _ h => h⟩
  | @cons a b c rest hEdge hRest ih =>
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hInRest
    · exact ⟨[w], w :: rest, .single w, .cons hEdge hRest,
        fun x hx => by simp at hx; subst hx; simp,
        fun _ hx => hx⟩
    · rcases ih hInRest with ⟨p1, p2, hp1, hp2, hSub1, hSub2⟩
      exact ⟨a :: p1, p2, .cons hEdge hp1, hp2,
        fun x hx => by
          simp only [List.mem_cons] at hx ⊢
          rcases hx with rfl | h1
          · exact Or.inl rfl
          · exact Or.inr (hSub1 x h1),
        fun x hx => List.mem_cons_of_mem a (hSub2 x hx)⟩

theorem dominates_trans {cfg : CfgFunc} {a b c : BlockId}
    (hab : Dominates cfg a b) (hbc : Dominates cfg b c) :
    Dominates cfg a c := by
  intro p hp
  have hbIn : b ∈ p := hbc p hp
  rcases CfgPath.split_at hp hbIn with ⟨p1, _, hp1, _, hSub1, _⟩
  exact hSub1 a (hab p1 hp1)

/-- Splits a non-trivial path `u ~> v` (`u ≠ v`) at its final incoming edge `pred → v`. -/
theorem CfgPath.last_edge {cfg : CfgFunc} {u v : BlockId} {p : List BlockId}
    (hp : CfgPath cfg u v p) (hne : u ≠ v) :
    ∃ pred pPrefix, CfgPath cfg u pred pPrefix ∧ CfgEdge cfg pred v ∧
      (∀ x, x ∈ pPrefix → x ∈ p) := by
  induction hp with
  | single x => exact absurd rfl hne
  | @cons a b c rest hEdge hRest ih =>
    by_cases hbc : b = c
    · subst hbc
      exact ⟨a, [a], .single a, hEdge, fun x hx => by simp at hx; subst hx; simp⟩
    · rcases ih hbc with ⟨pred, pPre, hPre, hLastEdge, hSub⟩
      exact ⟨pred, a :: pPre, .cons hEdge hPre, hLastEdge,
        fun x hx => by
          simp only [List.mem_cons] at hx ⊢
          rcases hx with rfl | h1
          · exact Or.inl rfl
          · exact Or.inr (hSub x h1)⟩

/-- Single-Predecessor Dominance Theorem:
    If `b ≠ cfg.entry` and `p` is the unique predecessor of `b` in `cfg`,
    then `p` dominates `b`. (Core soundness foundation for `ir_opt_corr_branch.zed`.) -/
theorem dominates_single_pred {cfg : CfgFunc} {p b : BlockId}
    (hNotEntry : b ≠ cfg.entry)
    (hUniquePred : ∀ u, CfgEdge cfg u b → u = p) :
    Dominates cfg p b := by
  intro path hPath
  rcases CfgPath.last_edge hPath (Ne.symm hNotEntry) with ⟨pred, pPre, hPre, hLastEdge, hSub⟩
  have hEq : pred = p := hUniquePred pred hLastEdge
  subst hEq
  exact hSub pred (CfgPath.last_mem hPre)

/-- Dominator Preservation Under Edge Pruning:
    If every edge in `cfg'` is also an edge in `cfg` (and `cfg'.entry = cfg.entry`),
    then every dominance relation in `cfg` is preserved in `cfg'`. -/
theorem dominates_preserved_under_edge_prune {cfg cfg' : CfgFunc}
    (hEntry : cfg'.entry = cfg.entry)
    (hSubEdge : ∀ u v, CfgEdge cfg' u v → CfgEdge cfg u v)
    {d b : BlockId} (hDom : Dominates cfg d b) :
    Dominates cfg' d b := by
  intro p hp
  have liftPath : ∀ {u v : BlockId} {q : List BlockId},
      CfgPath cfg' u v q → CfgPath cfg u v q := by
    intro u v q hq
    induction hq with
    | single x => exact .single x
    | cons he _ ih => exact .cons (hSubEdge _ _ he) ih
  rw [hEntry] at hp
  exact hDom p (liftPath hp)

/-- Dominator Preservation Under Trampoline Bypass:
    If every edge `u → v` in `cfg'` is either already an edge in `cfg` OR a bypassed
    2-hop path `u → T → v` through a trampoline block `T`, then for every `d ≠ T`,
    `Dominates cfg d b → Dominates cfg' d b`. -/
theorem dominates_preserved_under_trampoline_bypass {cfg cfg' : CfgFunc}
    {T : BlockId}
    (hEntry : cfg'.entry = cfg.entry)
    (hEdgeOrBypass : ∀ u v, CfgEdge cfg' u v →
      CfgEdge cfg u v ∨ (CfgEdge cfg u T ∧ CfgEdge cfg T v))
    {d b : BlockId} (hdNeT : d ≠ T) (hDom : Dominates cfg d b) :
    Dominates cfg' d b := by
  intro p hp
  have expandPath : ∀ {u v : BlockId} {q : List BlockId},
      CfgPath cfg' u v q →
      ∃ q', CfgPath cfg u v q' ∧ ∀ x, x ∈ q' → x = T ∨ x ∈ q := by
    intro u v q hq
    induction hq with
    | single x =>
      exact ⟨[x], .single x, fun y hy => Or.inr hy⟩
    | @cons a w c rest he _ ih =>
      rcases ih with ⟨q', hq', hSub⟩
      rcases hEdgeOrBypass a w he with hDirect | ⟨hToT, hFromT⟩
      · refine ⟨a :: q', .cons hDirect hq', ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · rcases hSub x h1 with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h2)
      · refine ⟨a :: T :: q', .cons hToT (.cons hFromT hq'), ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | rfl | h1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · rcases hSub x h1 with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h2)
  rw [hEntry] at hp
  rcases expandPath hp with ⟨p', hp', hSub⟩
  have hdIn : d ∈ p' := hDom p' hp'
  rcases hSub d hdIn with hEq | hInP
  · exact absurd hEq hdNeT
  · exact hInP

/-- Traces a concrete execution `StepStar cfg s1 s2` into a `CfgPath cfg s1.cur s2.cur`. -/
theorem stepStar_to_cfgPath {cfg : CfgFunc} {s1 s2 : ExecState}
    (hStar : StepStar cfg s1 s2) :
    ∃ p, CfgPath cfg s1.cur s2.cur p := by
  induction hStar with
  | refl s => exact ⟨[s.cur], .single s.cur⟩
  | @tail a b c hStep _ ih =>
    rcases hStep with ⟨hStepEq⟩
    have hEdge : CfgEdge cfg a.cur b.cur := by
      simp only [stepBlock] at hStepEq
      cases hb : cfg.getBlock a.cur with
      | none => simp [hb] at hStepEq
      | some blk =>
        simp only [hb] at hStepEq
        cases ht : blk.term with
        | jmp tgt args =>
          simp only [ht] at hStepEq
          cases htg : cfg.getBlock tgt with
          | none => simp [htg] at hStepEq
          | some _ =>
            simp only [htg, Option.some.injEq, Sum.inl.injEq] at hStepEq
            refine ⟨blk, hb, ?_⟩
            rw [← hStepEq]; simp [ht, Term.succs]
        | brIf cond tT fT =>
          simp only [ht] at hStepEq
          cases hc : word64ToBool ((execBody a.env a.trace blk.body).1 cond) <;>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at hStepEq
          · cases htg : cfg.getBlock fT with
            | none => simp [htg] at hStepEq
            | some _ =>
              simp only [htg, Option.some.injEq, Sum.inl.injEq] at hStepEq
              refine ⟨blk, hb, ?_⟩
              rw [← hStepEq]; simp [ht, Term.succs]
          · cases htg : cfg.getBlock tT with
            | none => simp [htg] at hStepEq
            | some _ =>
              simp only [htg, Option.some.injEq, Sum.inl.injEq] at hStepEq
              refine ⟨blk, hb, ?_⟩
              rw [← hStepEq]; simp [ht, Term.succs]
        | ret v => simp [ht] at hStepEq
    rcases ih with ⟨p, hp⟩
    exact ⟨a.cur :: p, .cons hEdge hp⟩


/-! ============================================================================
    Part 4: Empty Trampoline Block Collapse & Exact PHI Predecessor Edge Remapping
    ============================================================================ -/

/-- Specification of a Low-ZIR empty trampoline block `T → D`
    (exact mirror of `thread_empty_trampolines` in `ir_opt_cfg_simplify.zed` lines 302–310). -/
structure IsEmptyTrampoline (cfg : CfgFunc) (T D : BlockId) : Prop where
  notEntry : T ≠ cfg.entry
  notSelf : D ≠ T
  trampBlk : ∃ blkT, cfg.getBlock T = some blkT ∧
    blkT.params = [] ∧ blkT.body = [] ∧ blkT.term = .jmp D []
  destBlk : ∃ blkD, cfg.getBlock D = some blkD ∧ blkD.params = []

/-- Rewrites direct parameterless terminator edges targeting `T` to target `D`. -/
def rewriteTermTarget (T D : BlockId) : Term → Term
  | .jmp tgt [] => .jmp (if tgt == T then D else tgt) []
  | .jmp tgt args => .jmp tgt args
  | .brIf c tT fT =>
    .brIf c (if tT == T then D else tT) (if fT == T then D else fT)
  | .ret v => .ret v

/-- Single-trampoline bypass pass (skips `@cryptosafe` functions verbatim). -/
def bypassTrampoline (cfg : CfgFunc) (T D : BlockId) : CfgFunc :=
  if cfg.cryptosafe then cfg
  else
    { cfg with
      blocks := cfg.blocks.map (fun blk => { blk with term := rewriteTermTarget T D blk.term }) }

theorem bypassTrampoline_cryptosafe (cfg : CfgFunc) (T D : BlockId)
    (hCs : cfg.cryptosafe = true) :
    bypassTrampoline cfg T D = cfg := by
  simp [bypassTrampoline, hCs]

theorem find?_map_block_term (f : Term → Term) (blks : List BasicBlock) (bid : BlockId) :
    (blks.map (fun b => { b with term := f b.term })).find? (fun b => b.id == bid) =
      (blks.find? (fun b => b.id == bid)).map (fun b => { b with term := f b.term }) := by
  induction blks with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    cases h : (hd.id == bid)
    · simp [ih]
    · simp

theorem bypassTrampoline_getBlock (cfg : CfgFunc) (T D : BlockId)
    (hNotCs : cfg.cryptosafe = false) (bid : BlockId) :
    (bypassTrampoline cfg T D).getBlock bid =
      (cfg.getBlock bid).map (fun blk => { blk with term := rewriteTermTarget T D blk.term }) := by
  simp only [bypassTrampoline, hNotCs, Bool.false_eq_true, ↓reduceIte, CfgFunc.getBlock]
  exact find?_map_block_term (rewriteTermTarget T D) cfg.blocks bid

theorem rewriteTermTarget_succs_mem (T D : BlockId) (term : Term) (s : BlockId)
    (hMem : s ∈ (rewriteTermTarget T D term).succs) :
    s ∈ term.succs ∨ (T ∈ term.succs ∧ s = D) := by
  cases term with
  | jmp tgt args =>
    cases args with
    | nil =>
      simp only [rewriteTermTarget, Term.succs, List.mem_singleton] at hMem ⊢
      by_cases h : tgt = T
      · subst h; simp at hMem; exact Or.inr ⟨rfl, hMem⟩
      · have hb : (tgt == T) = false := beq_false_of_ne h
        simp [hb] at hMem; exact Or.inl hMem
    | cons a tl =>
      simp only [rewriteTermTarget, Term.succs] at hMem ⊢
      exact Or.inl hMem
  | brIf c tT fT =>
    simp only [rewriteTermTarget, Term.succs, List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
    rcases hMem with h1 | h2
    · by_cases h : tT = T
      · subst h; simp at h1; exact Or.inr ⟨Or.inl rfl, h1⟩
      · have hb : (tT == T) = false := beq_false_of_ne h
        simp [hb] at h1; exact Or.inl (Or.inl h1)
    · by_cases h : fT = T
      · subst h; simp at h2; exact Or.inr ⟨Or.inr rfl, h2⟩
      · have hb : (fT == T) = false := beq_false_of_ne h
        simp [hb] at h2; exact Or.inl (Or.inr h2)
  | ret v =>
    simp [rewriteTermTarget, Term.succs] at hMem

/-- `bypassTrampoline` preserves `CfgWellFormed` (including `PhiEdgeWF`). -/
theorem bypassTrampoline_preserves_wf {cfg : CfgFunc} {T D : BlockId}
    (hWF : CfgWellFormed cfg) (hTramp : IsEmptyTrampoline cfg T D) :
    CfgWellFormed (bypassTrampoline cfg T D) := by
  by_cases hCs : cfg.cryptosafe = true
  · rw [bypassTrampoline_cryptosafe cfg T D hCs]; exact hWF
  · have hNotCs : cfg.cryptosafe = false := by cases h : cfg.cryptosafe <;> simp_all
    rcases hTramp.destBlk with ⟨blkD, hGetD, hParamsD⟩
    have hGetD' : (bypassTrampoline cfg T D).getBlock D =
        some { blkD with term := rewriteTermTarget T D blkD.term } := by
      rw [bypassTrampoline_getBlock cfg T D hNotCs, hGetD]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- uniqueIds
      simp only [bypassTrampoline, hNotCs, Bool.false_eq_true, ↓reduceIte, List.map_map]
      exact hWF.uniqueIds
    · -- entryExists
      rcases hWF.entryExists with ⟨eblk, hEntry, hEParams⟩
      refine ⟨{ eblk with term := rewriteTermTarget T D eblk.term }, ?_, hEParams⟩
      have hEn : (bypassTrampoline cfg T D).entry = cfg.entry := by simp [bypassTrampoline, hNotCs]
      rw [hEn, bypassTrampoline_getBlock cfg T D hNotCs, hEntry]
      rfl
    · -- paramsNodup
      intro blk hMem
      simp only [bypassTrampoline, hNotCs, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hMem
      rcases hMem with ⟨b0, hb0, rfl⟩
      exact hWF.paramsNodup b0 hb0
    · -- succsExist
      intro blk hMem s hs
      simp only [bypassTrampoline, hNotCs, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hMem
      rcases hMem with ⟨b0, hb0, rfl⟩
      rcases rewriteTermTarget_succs_mem T D b0.term s hs with hOrig | ⟨_, rfl⟩
      · have hEx := hWF.succsExist b0 hb0 s hOrig
        rw [bypassTrampoline_getBlock cfg T D hNotCs]
        cases hg : cfg.getBlock s with
        | none => simp [hg] at hEx
        | some _ => rfl
      · simp [hGetD']
    · -- phiEdgeWF
      intro blk hMem
      simp only [bypassTrampoline, hNotCs, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hMem
      rcases hMem with ⟨b0, hb0, rfl⟩
      have hOrigPhi := hWF.phiEdgeWF b0 hb0
      cases ht : b0.term with
      | jmp tgt args =>
        simp only [ht] at hOrigPhi
        cases args with
        | nil =>
          simp only [rewriteTermTarget]
          intro tblk hGetT
          rw [bypassTrampoline_getBlock cfg T D hNotCs] at hGetT
          by_cases hEq : tgt = T
          · subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, hGetD, Option.map_some, Option.some.injEq] at hGetT
            rw [← hGetT]; exact hParamsD.symm
          · have hb : (tgt == T) = false := beq_false_of_ne hEq
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hGetT
            cases hG : cfg.getBlock tgt with
            | none => simp [hG] at hGetT
            | some tb0 =>
              simp only [hG, Option.map_some, Option.some.injEq] at hGetT
              rw [← hGetT]
              exact hOrigPhi tb0 hG
        | cons a tl =>
          simp only [rewriteTermTarget]
          intro tblk hGetT
          rw [bypassTrampoline_getBlock cfg T D hNotCs] at hGetT
          cases hG : cfg.getBlock tgt with
          | none => simp [hG] at hGetT
          | some tb0 =>
            simp only [hG, Option.map_some, Option.some.injEq] at hGetT
            rw [← hGetT]
            exact hOrigPhi tb0 hG
      | brIf c tT fT =>
        simp only [ht] at hOrigPhi
        simp only [rewriteTermTarget]
        constructor
        · intro tblk hGetT
          rw [bypassTrampoline_getBlock cfg T D hNotCs] at hGetT
          by_cases hEq : tT = T
          · subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, hGetD, Option.map_some, Option.some.injEq] at hGetT
            rw [← hGetT]; exact hParamsD
          · have hb : (tT == T) = false := beq_false_of_ne hEq
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hGetT
            cases hG : cfg.getBlock tT with
            | none => simp [hG] at hGetT
            | some tb0 =>
              simp only [hG, Option.map_some, Option.some.injEq] at hGetT
              rw [← hGetT]
              exact hOrigPhi.1 tb0 hG
        · intro fblk hGetF
          rw [bypassTrampoline_getBlock cfg T D hNotCs] at hGetF
          by_cases hEq : fT = T
          · subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, hGetD, Option.map_some, Option.some.injEq] at hGetF
            rw [← hGetF]; exact hParamsD
          · have hb : (fT == T) = false := beq_false_of_ne hEq
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hGetF
            cases hG : cfg.getBlock fT with
            | none => simp [hG] at hGetF
            | some fb0 =>
              simp only [hG, Option.map_some, Option.some.injEq] at hGetF
              rw [← hGetF]
              exact hOrigPhi.2 fb0 hG
      | ret v =>
        simp [rewriteTermTarget]

/-- `bypassTrampoline` preserves all dominator relations on non-trampoline dominators `d ≠ T`. -/
theorem bypassTrampoline_preserves_dom {cfg : CfgFunc} {T D : BlockId}
    (hTramp : IsEmptyTrampoline cfg T D) {d b : BlockId} (hdNeT : d ≠ T)
    (hDom : Dominates cfg d b) :
    Dominates (bypassTrampoline cfg T D) d b := by
  by_cases hCs : cfg.cryptosafe = true
  · rw [bypassTrampoline_cryptosafe cfg T D hCs]; exact hDom
  · have hNotCs : cfg.cryptosafe = false := by cases h : cfg.cryptosafe <;> simp_all
    rcases hTramp.trampBlk with ⟨blkT, hGetT, _, _, hTermT⟩
    have hEdgeTD : CfgEdge cfg T D := ⟨blkT, hGetT, by simp [hTermT, Term.succs]⟩
    apply dominates_preserved_under_trampoline_bypass (T := T) _ _ hdNeT hDom
    · simp [bypassTrampoline, hNotCs]
    · intro u v hEdge'
      rcases hEdge' with ⟨blk', hGet', hvSucc⟩
      rw [bypassTrampoline_getBlock cfg T D hNotCs] at hGet'
      cases hG : cfg.getBlock u with
      | none => simp [hG] at hGet'
      | some b0 =>
        simp only [hG, Option.map_some, Option.some.injEq] at hGet'
        rw [← hGet'] at hvSucc
        rcases rewriteTermTarget_succs_mem T D b0.term v hvSucc with hOrig | ⟨hToT, rfl⟩
        · exact Or.inl ⟨b0, hG, hOrig⟩
        · exact Or.inr ⟨⟨b0, hG, hToT⟩, hEdgeTD⟩

/-- Helper: stepping out of an empty trampoline block `T` always lands in `D` with
    unchanged environment and trace. -/
theorem stepBlock_empty_trampoline {cfg : CfgFunc} {T D : BlockId}
    (hTramp : IsEmptyTrampoline cfg T D) (env : Env) (tr : Trace) :
    stepBlock cfg ⟨T, env, tr⟩ = some (Sum.inl ⟨D, env, tr⟩) := by
  rcases hTramp.trampBlk with ⟨blkT, hGetT, _, hBodyT, hTermT⟩
  rcases hTramp.destBlk with ⟨blkD, hGetD, _⟩
  simp [stepBlock, hGetT, hBodyT, execBody, hTermT, hGetD, applyPhiArgs_nil]

/-- Stutter-step bisimulation for `bypassTrampoline`:
    - If `cfg` returns from `s1`, `cfg'` returns the exact same value and trace.
    - If `cfg` steps `s1 → s2` with `s2.cur ≠ T`, `cfg'` takes the exact same step `s1 → s2`.
    - If `cfg` steps `s1 → s2` with `s2.cur = T`, then `cfg` steps `s2 → s3` (`s3.cur = D`)
      and `cfg'` jumps directly `s1 → s3` in one step! -/
theorem bypassTrampoline_step_sim {cfg : CfgFunc} {T D : BlockId}
    (hWF : CfgWellFormed cfg) (hTramp : IsEmptyTrampoline cfg T D)
    (hNotCs : cfg.cryptosafe = false) (s1 : ExecState) :
    (∀ v tr, stepBlock cfg s1 = some (Sum.inr (v, tr)) →
      stepBlock (bypassTrampoline cfg T D) s1 = some (Sum.inr (v, tr))) ∧
    (∀ s2, stepBlock cfg s1 = some (Sum.inl s2) →
      (s2.cur ≠ T → stepBlock (bypassTrampoline cfg T D) s1 = some (Sum.inl s2)) ∧
      (s2.cur = T →
        stepBlock cfg s2 = some (Sum.inl ⟨D, s2.env, s2.trace⟩) ∧
        stepBlock (bypassTrampoline cfg T D) s1 = some (Sum.inl ⟨D, s2.env, s2.trace⟩))) := by
  rcases hTramp.trampBlk with ⟨blkT, hGetT, hParamsT, _, _⟩
  rcases hTramp.destBlk with ⟨blkD, hGetD, _⟩
  have hGetD' : (bypassTrampoline cfg T D).getBlock D =
      some { blkD with term := rewriteTermTarget T D blkD.term } := by
    rw [bypassTrampoline_getBlock cfg T D hNotCs, hGetD]; rfl
  constructor
  · intro v tr hRet
    simp only [stepBlock] at hRet ⊢
    rw [bypassTrampoline_getBlock cfg T D hNotCs]
    cases hb : cfg.getBlock s1.cur with
    | none => simp [hb] at hRet
    | some blk =>
      simp only [hb, Option.map_some] at hRet ⊢
      cases ht : blk.term with
      | jmp tgt args =>
        simp only [ht] at hRet
        cases htg : cfg.getBlock tgt <;> simp [htg] at hRet
      | brIf c tT fT =>
        simp only [ht] at hRet
        cases hc : word64ToBool ((execBody s1.env s1.trace blk.body).1 c) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hRet
        · cases htg : cfg.getBlock fT <;> simp [htg] at hRet
        · cases htg : cfg.getBlock tT <;> simp [htg] at hRet
      | ret rv =>
        simp only [ht, rewriteTermTarget] at hRet ⊢
        exact hRet
  · intro s2 hStep
    simp only [stepBlock] at hStep
    cases hb : cfg.getBlock s1.cur with
    | none => simp [hb] at hStep
    | some blk =>
      have hMem := (getBlock_some_mem hb).1
      have hPhiWF := hWF.phiEdgeWF blk hMem
      simp only [hb] at hStep
      cases ht : blk.term with
      | jmp tgt args =>
        simp only [ht] at hStep hPhiWF
        cases htg : cfg.getBlock tgt with
        | none => simp [htg] at hStep
        | some tblk =>
          simp only [htg, Option.some.injEq, Sum.inl.injEq] at hStep
          constructor
          · intro hNeT
            have hTgtNeT : tgt ≠ T := by rw [← hStep] at hNeT; exact hNeT
            simp only [stepBlock, bypassTrampoline_getBlock cfg T D hNotCs, hb, Option.map_some, ht]
            cases args with
            | nil =>
              have hbeq : (tgt == T) = false := beq_false_of_ne hTgtNeT
              simp only [rewriteTermTarget, hbeq, Bool.false_eq_true, ↓reduceIte, htg, Option.map_some]
              rw [hStep]
            | cons a tl =>
              simp only [rewriteTermTarget, htg, Option.map_some]
              rw [hStep]
          · intro hEqT
            have hTgtEqT : tgt = T := by rw [← hStep] at hEqT; exact hEqT
            subst hTgtEqT
            have hArgsNil : args = [] := by
              have hMap := hPhiWF blkT hGetT
              rw [hParamsT] at hMap
              exact List.map_eq_nil_iff.mp hMap
            subst hArgsNil
            constructor
            · rw [← hStep]
              exact stepBlock_empty_trampoline hTramp _ _
            · simp only [stepBlock, bypassTrampoline_getBlock cfg tgt D hNotCs, hb, Option.map_some,
                ht, rewriteTermTarget, beq_self_eq_true, ↓reduceIte, hGetD]
              rw [← hStep]
      | brIf c tT fT =>
        simp only [ht] at hStep
        cases hc : word64ToBool ((execBody s1.env s1.trace blk.body).1 c) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hStep
        · -- false branch -> fT
          cases htg : cfg.getBlock fT with
          | none => simp [htg] at hStep
          | some fblk =>
            simp only [htg, Option.some.injEq, Sum.inl.injEq] at hStep
            constructor
            · intro hNeT
              have hFNeT : fT ≠ T := by rw [← hStep] at hNeT; exact hNeT
              have hbeq : (fT == T) = false := beq_false_of_ne hFNeT
              simp only [stepBlock, bypassTrampoline_getBlock cfg T D hNotCs, hb, Option.map_some,
                ht, rewriteTermTarget, hc, Bool.false_eq_true, ↓reduceIte, hbeq, htg, Option.map_some]
              rw [hStep]
            · intro hEqT
              have hFEqT : fT = T := by rw [← hStep] at hEqT; exact hEqT
              subst hFEqT
              constructor
              · rw [← hStep]
                exact stepBlock_empty_trampoline hTramp _ _
              · simp only [stepBlock, bypassTrampoline_getBlock cfg fT D hNotCs, hb, Option.map_some,
                  ht, rewriteTermTarget, hc, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                  hGetD]
                rw [← hStep]
        · -- true branch -> tT
          cases htg : cfg.getBlock tT with
          | none => simp [htg] at hStep
          | some tblk =>
            simp only [htg, Option.some.injEq, Sum.inl.injEq] at hStep
            constructor
            · intro hNeT
              have hTNeT : tT ≠ T := by rw [← hStep] at hNeT; exact hNeT
              have hbeq : (tT == T) = false := beq_false_of_ne hTNeT
              simp only [stepBlock, bypassTrampoline_getBlock cfg T D hNotCs, hb, Option.map_some,
                ht, rewriteTermTarget, hc, ↓reduceIte, hbeq, Bool.false_eq_true, htg, Option.map_some]
              rw [hStep]
            · intro hEqT
              have hTEqT : tT = T := by rw [← hStep] at hEqT; exact hEqT
              subst hTEqT
              constructor
              · rw [← hStep]
                exact stepBlock_empty_trampoline hTramp _ _
              · simp only [stepBlock, bypassTrampoline_getBlock cfg tT D hNotCs, hb, Option.map_some,
                  ht, rewriteTermTarget, hc, ↓reduceIte, beq_self_eq_true, hGetD]
                rw [← hStep]
      | ret rv =>
        simp [ht] at hStep

/-- Forward Semantic Preservation of `bypassTrampoline`:
    Any terminating execution of `cfg` from `s` (with `s.cur ≠ T`) terminates with the
    exact same return value and observable trace in `bypassTrampoline cfg T D`. -/
theorem bypassTrampoline_evalTo_forward {cfg : CfgFunc} {T D : BlockId}
    (hWF : CfgWellFormed cfg) (hTramp : IsEmptyTrampoline cfg T D)
    {s : ExecState} {v : Word64} {tr : Trace}
    (hEval : EvalTo cfg s v tr) :
    EvalTo (bypassTrampoline cfg T D) s v tr := by
  by_cases hCs : cfg.cryptosafe = true
  · rw [bypassTrampoline_cryptosafe cfg T D hCs]; exact hEval
  · have hNotCs : cfg.cryptosafe = false := by cases h : cfg.cryptosafe <;> simp_all
    induction hEval with
    | @ret s0 v0 tr0 hRet =>
      have hSim := (bypassTrampoline_step_sim hWF hTramp hNotCs s0).1 v0 tr0 hRet
      exact .ret hSim
    | @step s1 s2 v0 tr0 hStep hRest ih =>
      have hSim := (bypassTrampoline_step_sim hWF hTramp hNotCs s1).2 s2 hStep
      by_cases hT : s2.cur = T
      · rcases hSim.2 hT with ⟨hStepT, hStepDirect⟩
        cases hRest with
        | ret hRet2 =>
          rw [hStepT] at hRet2; cases hRet2
        | step hStep2 hRest2 =>
          rw [hStepT] at hStep2
          simp only [Option.some.injEq, Sum.inl.injEq] at hStep2
          subst hStep2
          -- Now we need EvalTo cfg' ⟨D, s2.env, s2.trace⟩ v0 tr0; wait: we know ih gives EvalTo cfg' s2 v0 tr0!
          -- Better: inspect ih directly since stepBlock cfg' s2 also steps to ⟨D, s2.env, s2.trace⟩!
          have hStepT' : stepBlock (bypassTrampoline cfg T D) s2 =
              some (Sum.inl ⟨D, s2.env, s2.trace⟩) := by
            rcases hTramp.trampBlk with ⟨blkT, hGetT, _, hBodyT, hTermT⟩
            rcases hTramp.destBlk with ⟨blkD, hGetD, _⟩
            have hDNeT : (D == T) = false := beq_false_of_ne hTramp.notSelf
            cases s2 with
            | mk cur2 env2 tr2 =>
              simp only at hT
              subst hT
              simp [stepBlock, bypassTrampoline_getBlock cfg cur2 D hNotCs, hGetT, hBodyT, execBody,
                hTermT, rewriteTermTarget, hGetD, applyPhiArgs_nil]
          cases ih with
          | ret hRet' => rw [hStepT'] at hRet'; cases hRet'
          | step hStep' hRest' =>
            rw [hStepT'] at hStep'
            simp only [Option.some.injEq, Sum.inl.injEq] at hStep'
            rw [← hStep'] at hRest'
            exact .step hStepDirect hRest'
      · exact .step (hSim.1 hT) ih

/-- Backward Semantic Preservation (Reflection) of `bypassTrampoline`:
    Any terminating execution of `bypassTrampoline cfg T D` also terminates with the
    exact same return value and observable trace in `cfg`. -/
theorem bypassTrampoline_evalTo_backward {cfg : CfgFunc} {T D : BlockId}
    (hWF : CfgWellFormed cfg) (hTramp : IsEmptyTrampoline cfg T D)
    {s : ExecState} {v : Word64} {tr : Trace}
    (hEval' : EvalTo (bypassTrampoline cfg T D) s v tr) :
    EvalTo cfg s v tr := by
  by_cases hCs : cfg.cryptosafe = true
  · rw [bypassTrampoline_cryptosafe cfg T D hCs] at hEval'; exact hEval'
  · have hNotCs : cfg.cryptosafe = false := by cases h : cfg.cryptosafe <;> simp_all
    induction hEval' with
    | @ret s0 v0 tr0 hRet' =>
      have hRet : stepBlock cfg s0 = some (Sum.inr (v0, tr0)) := by
        simp only [stepBlock, bypassTrampoline_getBlock cfg T D hNotCs] at hRet'
        simp only [stepBlock]
        cases hb : cfg.getBlock s0.cur with
        | none => simp [hb] at hRet'
        | some blk =>
          simp only [hb, Option.map_some] at hRet' ⊢
          cases ht : blk.term with
          | jmp tgt args =>
            cases args with
            | nil =>
              simp only [ht, rewriteTermTarget] at hRet'
              split at hRet' <;> cases hRet'
            | cons a tl =>
              simp only [ht, rewriteTermTarget] at hRet'
              split at hRet' <;> cases hRet'
          | brIf c tT fT =>
            simp only [ht, rewriteTermTarget] at hRet'
            split at hRet' <;> cases hRet'
          | ret rv =>
            simp only [ht, rewriteTermTarget] at hRet' ⊢
            exact hRet'
      exact .ret hRet
    | @step s1 s2 v0 tr0 hStep' _ ih =>
      -- Check what cfg does from s1
      cases hStep : stepBlock cfg s1 with
      | none =>
        -- Impossible because s1.cur exists in cfg' hence in cfg, and hWF gives progress
        have hValid : (cfg.getBlock s1.cur).isSome = true := by
          simp only [stepBlock, bypassTrampoline_getBlock cfg T D hNotCs] at hStep'
          cases hb : cfg.getBlock s1.cur with
          | none => simp [hb] at hStep'
          | some _ => rfl
        have hProg := wf_step_progress hWF s1 hValid
        simp [hStep] at hProg
      | some res =>
        cases res with
        | inr p =>
          have hSim := (bypassTrampoline_step_sim hWF hTramp hNotCs s1).1 p.1 p.2 hStep
          rw [hSim] at hStep'; cases hStep'
        | inl sMid =>
          have hSim := (bypassTrampoline_step_sim hWF hTramp hNotCs s1).2 sMid hStep
          by_cases hT : sMid.cur = T
          · rcases hSim.2 hT with ⟨hStepT, hStepDirect⟩
            rw [hStepDirect] at hStep'
            simp only [Option.some.injEq, Sum.inl.injEq] at hStep'
            rw [← hStep'] at ih
            exact .step hStep (.step hStepT ih)
          · have hSame := hSim.1 hT
            rw [hSame] at hStep'
            simp only [Option.some.injEq, Sum.inl.injEq] at hStep'
            rw [← hStep'] at ih
            exact .step hStep ih

/-- Master Semantic Equivalence Theorem for Empty Trampoline Block Collapse. -/
theorem bypassTrampoline_semantic_equiv {cfg : CfgFunc} {T D : BlockId}
    (hWF : CfgWellFormed cfg) (hTramp : IsEmptyTrampoline cfg T D)
    (initEnv : Env) (v : Word64) (tr : Trace) :
    EvalTo cfg ⟨cfg.entry, initEnv, []⟩ v tr ↔
    EvalTo (bypassTrampoline cfg T D) ⟨(bypassTrampoline cfg T D).entry, initEnv, []⟩ v tr := by
  have hEntry : (bypassTrampoline cfg T D).entry = cfg.entry := by
    unfold bypassTrampoline; split <;> rfl
  rw [hEntry]
  exact ⟨bypassTrampoline_evalTo_forward hWF hTramp, bypassTrampoline_evalTo_backward hWF hTramp⟩

/-- Bounded multi-hop trampoline chain resolver (mirrors `ir_resolve_chain(tramp, dst, nb)`). -/
def resolveTrampolineChain (next : BlockId → Option BlockId) : Nat → BlockId → BlockId
  | 0, cur => cur
  | fuel + 1, cur =>
    match next cur with
    | none => cur
    | some nxt => resolveTrampolineChain next fuel nxt

/-- Multi-hop trampoline chain soundness: if every edge in `next` is a valid empty
    trampoline, then `cfg` steps from `start` to `resolveTrampolineChain next fuel start`
    preserving `env` and `trace` identically. -/
theorem resolveTrampolineChain_sound {cfg : CfgFunc}
    (next : BlockId → Option BlockId)
    (hSound : ∀ u v, next u = some v → IsEmptyTrampoline cfg u v)
    (fuel : Nat) (start : BlockId) (env : Env) (tr : Trace) :
    StepStar cfg ⟨start, env, tr⟩ ⟨resolveTrampolineChain next fuel start, env, tr⟩ := by
  induction fuel generalizing start with
  | zero => exact .refl _
  | succ f ih =>
    simp only [resolveTrampolineChain]
    cases hn : next start with
    | none => exact .refl _
    | some nxt =>
      have hStep := stepBlock_empty_trampoline (hSound start nxt hn) env tr
      exact .tail (.mk hStep) (ih nxt)

/-! ### Generalized PHI-Forwarding Trampoline Collapse (`composePhiArgs`) -/

/-- Exact parallel PHI argument composition for collapsing `P --(argsPT)--> T --(argsTD)--> D`:
    substitutes each source register of `argsTD` through `argsPT`. -/
def composePhiArgs (argsPT argsTD : List PhiArg) : List PhiArg :=
  argsTD.map (fun a => ⟨a.dst, (lookupPhiArg argsPT a.src).getD a.src⟩)

theorem composePhiArgs_dsts (argsPT argsTD : List PhiArg) :
    (composePhiArgs argsPT argsTD).map PhiArg.dst = argsTD.map PhiArg.dst := by
  induction argsTD with
  | nil => rfl
  | cons hd tl ih =>
    simp only [composePhiArgs, List.map_cons] at ih ⊢
    exact congrArg (hd.dst :: ·) ih

theorem lookupPhiArg_compose (argsPT argsTD : List PhiArg) (r : VReg) :
    lookupPhiArg (composePhiArgs argsPT argsTD) r =
      (lookupPhiArg argsTD r).map (fun s => (lookupPhiArg argsPT s).getD s) := by
  induction argsTD with
  | nil => rfl
  | cons hd tl ih =>
    simp only [composePhiArgs, lookupPhiArg, List.map_cons, List.find?_cons]
    cases h : (hd.dst == r)
    · exact ih
    · rfl

/-- Exact Parallel PHI Composition Theorem:
    For every destination `r` of `argsTD` (i.e. every block parameter of `D`),
    evaluating `composePhiArgs argsPT argsTD` in a single parallel step yields the
    EXACT same value as executing `argsPT` followed by `argsTD`! -/
theorem applyPhiArgs_compose_on_dests (env : Env) (argsPT argsTD : List PhiArg)
    (r : VReg) (hMem : r ∈ argsTD.map PhiArg.dst) :
    applyPhiArgs env (composePhiArgs argsPT argsTD) r =
      applyPhiArgs (applyPhiArgs env argsPT) argsTD r := by
  simp only [applyPhiArgs, lookupPhiArg_compose]
  cases hLook : lookupPhiArg argsTD r with
  | none =>
    -- Impossible since r ∈ argsTD.map dst
    exfalso
    induction argsTD with
    | nil => cases hMem
    | cons hd tl ih =>
      simp only [List.map_cons, List.mem_cons] at hMem
      simp only [lookupPhiArg, List.find?_cons] at hLook
      cases hc : (hd.dst == r)
      · rw [hc] at hLook
        rcases hMem with rfl | hTl
        · simp at hc
        · exact ih hTl hLook
      · rw [hc] at hLook; simp at hLook
  | some s =>
    simp only [Option.map_some]
    cases hPT : lookupPhiArg argsPT s with
    | none => simp
    | some s0 => simp

/-- Exact Parallel PHI Composition Theorem on unaffected registers:
    For every register `r` not written by `argsPT` or `argsTD`, both composed and
    two-step parallel PHI execution leave `r` equal to `env r`. -/
theorem applyPhiArgs_compose_on_unaffected (env : Env) (argsPT argsTD : List PhiArg)
    (r : VReg) (hNotPT : r ∉ argsPT.map PhiArg.dst) (hNotTD : r ∉ argsTD.map PhiArg.dst) :
    applyPhiArgs env (composePhiArgs argsPT argsTD) r =
      applyPhiArgs (applyPhiArgs env argsPT) argsTD r := by
  have h1 : lookupPhiArg argsTD r = none := lookupPhiArg_none_of_not_mem argsTD r hNotTD
  have h2 : lookupPhiArg argsPT r = none := lookupPhiArg_none_of_not_mem argsPT r hNotPT
  simp [applyPhiArgs, lookupPhiArg_compose, h1, h2]

/-! ### Predecessor-Indexed PHI Table Remapping (`PhiNode.remapPred`) -/

/-- Guard: predecessor `P` does not already carry a conflicting PHI value for `phi`
    compared to trampoline `T`. -/
def PhiNode.conflictFree (phi : PhiNode) (P T : BlockId) : Prop :=
  ∀ vP vT, phi.lookup P = some vP → phi.lookup T = some vT → vP = vT

/-- Exact predecessor edge remapping for a classic predecessor-indexed `PhiNode`
    when edge `P → T → D` is threaded directly to `P → D`.
    If `keepT = false` (`T` has no remaining predecessors into `D`), `(T, _)` is removed. -/
def PhiNode.remapPred (phi : PhiNode) (P T : BlockId) (keepT : Bool) : PhiNode :=
  let base := if keepT then phi.incoming else phi.incoming.filter (fun p => p.1 != T)
  match phi.lookup T with
  | none => { phi with incoming := base }
  | some vT =>
    match phi.lookup P with
    | some _ => { phi with incoming := base }
    | none   => { phi with incoming := (P, vT) :: base }

/-- Remaps an entire block's predecessor-indexed `PhiTable`. -/
def PhiTable.remapPred (tbl : PhiTable) (P T : BlockId) (keepT : Bool) : PhiTable :=
  tbl.map (fun phi => phi.remapPred P T keepT)

theorem find?_filter_ne (xs : List (BlockId × VReg)) (T Q : BlockId) (hNe : Q ≠ T) :
    (xs.filter (fun p => p.1 != T)).find? (fun p => p.1 == Q) =
      xs.find? (fun p => p.1 == Q) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons]
    by_cases h1 : hd.1 = T
    · have hf : (hd.1 != T) = false := by simp [h1]
      have hq : (hd.1 == Q) = false := by rw [h1]; exact beq_false_of_ne (Ne.symm hNe)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hq]
      exact ih
    · have ht : (hd.1 != T) = true := by simp [bne, beq_false_of_ne h1]
      simp only [ht, ↓reduceIte, List.find?_cons]
      cases hq : (hd.1 == Q)
      · exact ih
      · rfl

theorem find?_filter_eq_none (xs : List (BlockId × VReg)) (T : BlockId) :
    (xs.filter (fun p => p.1 != T)).find? (fun p => p.1 == T) = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons]
    by_cases h1 : hd.1 = T
    · have hf : (hd.1 != T) = false := by simp [h1]
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have ht : (hd.1 != T) = true := by simp [bne, beq_false_of_ne h1]
      have hq : (hd.1 == T) = false := beq_false_of_ne h1
      simp only [ht, ↓reduceIte, List.find?_cons, hq]
      exact ih

/-- PHI Predecessor Remapping Soundness for Threaded Predecessor `P`:
    Under the conflict-free guard, looking up `P` in the remapped PHI node returns
    the exact incoming value `vT` that `T` previously supplied! -/
theorem PhiNode.remapPred_lookup_P (phi : PhiNode) (P T : BlockId) (keepT : Bool) (vT : VReg)
    (hNe : P ≠ T) (hLookT : phi.lookup T = some vT) (hCF : phi.conflictFree P T) :
    (phi.remapPred P T keepT).lookup P = some vT := by
  unfold PhiNode.remapPred
  rw [hLookT]
  cases hP : phi.lookup P with
  | none =>
    simp [PhiNode.lookup]
  | some vP =>
    have hEq : vP = vT := hCF vP vT hP hLookT
    subst hEq
    cases keepT
    · simp only [Bool.false_eq_true, ↓reduceIte, PhiNode.lookup]
      rw [find?_filter_ne phi.incoming T P hNe]
      exact hP
    · simp only [↓reduceIte]
      exact hP

/-- PHI Predecessor Remapping Soundness for Unrelated Predecessors `Q ∉ {P, T}`:
    Every other predecessor's incoming PHI value is preserved verbatim. -/
theorem PhiNode.remapPred_lookup_other (phi : PhiNode) (P T Q : BlockId) (keepT : Bool)
    (hQNeP : Q ≠ P) (hQNeT : Q ≠ T) :
    (phi.remapPred P T keepT).lookup Q = phi.lookup Q := by
  unfold PhiNode.remapPred
  have hPNeQ : (P == Q) = false := beq_false_of_ne (Ne.symm hQNeP)
  cases phi.lookup T with
  | none =>
    cases keepT
    · simp only [Bool.false_eq_true, ↓reduceIte, PhiNode.lookup]
      rw [find?_filter_ne phi.incoming T Q hQNeT]
    · rfl
  | some vT =>
    cases phi.lookup P with
    | some _ =>
      cases keepT
      · simp only [Bool.false_eq_true, ↓reduceIte, PhiNode.lookup]
        rw [find?_filter_ne phi.incoming T Q hQNeT]
      · rfl
    | none =>
      cases keepT
      · simp only [Bool.false_eq_true, ↓reduceIte, PhiNode.lookup, List.find?_cons, hPNeQ]
        rw [find?_filter_ne phi.incoming T Q hQNeT]
      · simp only [↓reduceIte, PhiNode.lookup, List.find?_cons, hPNeQ]

/-- PHI Predecessor Remapping Soundness for `T` when `T` is still reachable (`keepT = true`). -/
theorem PhiNode.remapPred_lookup_T_kept (phi : PhiNode) (P T : BlockId) (hNe : P ≠ T) :
    (phi.remapPred P T true).lookup T = phi.lookup T := by
  unfold PhiNode.remapPred
  have hPNeT : (P == T) = false := beq_false_of_ne hNe
  cases hT : phi.lookup T with
  | none => simp [PhiNode.lookup] at hT ⊢; exact hT
  | some vT =>
    cases phi.lookup P with
    | some _ => simp [PhiNode.lookup] at hT ⊢; exact hT
    | none => simp [PhiNode.lookup, hPNeT] at hT ⊢; exact hT

/-- PHI Predecessor Remapping Cleanup for `T` when `T` is dead (`keepT = false`). -/
theorem PhiNode.remapPred_lookup_T_removed (phi : PhiNode) (P T : BlockId) (hNe : P ≠ T) :
    (phi.remapPred P T false).lookup T = none := by
  unfold PhiNode.remapPred
  have hPNeT : (P == T) = false := beq_false_of_ne hNe
  cases phi.lookup T with
  | none =>
    simp [PhiNode.lookup]
  | some vT =>
    cases phi.lookup P with
    | some _ =>
      simp [PhiNode.lookup]
    | none =>
      simp [PhiNode.lookup, hPNeT]

/-- Predecessor-indexed PHI well-formedness: every predecessor `pred` of `D` has a defined
    incoming entry in every `PhiNode` of `D`'s table. -/
def PhiTableWF (preds : BlockId → Prop) (tbl : PhiTable) : Prop :=
  ∀ phi ∈ tbl, ∀ pred, preds pred → (phi.lookup pred).isSome = true

/-- Remapping preserves `PhiTableWF` when predecessor set changes from `preds` to `preds'`:
    `preds' q → (q = P ∧ preds T) ∨ (q ≠ T ∧ preds q) ∨ (keepT = true ∧ q = T ∧ preds T)`. -/
theorem PhiTable.remapPred_preserves_wf (tbl : PhiTable) (P T : BlockId) (keepT : Bool)
    (preds preds' : BlockId → Prop)
    (hNe : P ≠ T)
    (hPredsT : preds T)
    (hCF : ∀ phi ∈ tbl, phi.conflictFree P T)
    (hPredRel : ∀ q, preds' q →
      q = P ∨ (q ≠ T ∧ preds q) ∨ (keepT = true ∧ q = T))
    (hWF : PhiTableWF preds tbl) :
    PhiTableWF preds' (tbl.remapPred P T keepT) := by
  intro phi' hMem' q hq'
  simp only [PhiTable.remapPred, List.mem_map] at hMem'
  rcases hMem' with ⟨phi, hPhiMem, rfl⟩
  have hLookT : (phi.lookup T).isSome = true := hWF phi hPhiMem T hPredsT
  rcases hPredRel q hq' with hqP | ⟨hqNeT, hqOrig⟩ | ⟨hKeep, hqT⟩
  · subst hqP
    cases hT : phi.lookup T with
    | none => simp [hT] at hLookT
    | some vT =>
      rw [PhiNode.remapPred_lookup_P phi q T keepT vT hNe hT (hCF phi hPhiMem)]
      rfl
  · by_cases hqp : q = P
    · subst hqp
      cases hT : phi.lookup T with
      | none => simp [hT] at hLookT
      | some vT =>
        rw [PhiNode.remapPred_lookup_P phi q T keepT vT hNe hT (hCF phi hPhiMem)]
        rfl
    · rw [PhiNode.remapPred_lookup_other phi P T q keepT hqp hqNeT]
      exact hWF phi hPhiMem q hqOrig
  · subst hKeep; subst hqT
    rw [PhiNode.remapPred_lookup_T_kept phi P q hNe]
    exact hLookT

/-! ============================================================================
    Part 5: Short-Circuit PHI-Branch Jump-Threading (`thread_phi_branches`)
    ============================================================================ -/

/-- Specification of a short-circuit join block `J: bp; br_if bp, tb, fb`
    (exact mirror of `thread_phi_branches` in `ir_opt_cfg_simplify.zed` lines 256–268). -/
structure IsPhiBranchJoin (cfg : CfgFunc) (J : BlockId) (bp : VReg) (tb fb : BlockId) : Prop where
  notEntry : J ≠ cfg.entry
  tbNeJ : tb ≠ J
  fbNeJ : fb ≠ J
  notSecret : cfg.isSecret bp = false
  joinBlk : cfg.getBlock J = some ⟨J, [bp], [], .brIf bp tb fb⟩
  tbExists : ∃ blkT, cfg.getBlock tb = some blkT ∧ blkT.params = []
  fbExists : ∃ blkF, cfg.getBlock fb = some blkF ∧ blkF.params = []

/-- Two environments agree on all registers except a single dead block parameter `dead`. -/
def EnvAgreeExcept (dead : VReg) (e1 e2 : Env) : Prop :=
  ∀ r, r ≠ dead → e1 r = e2 r

theorem EnvAgreeExcept.refl (dead : VReg) (e : Env) : EnvAgreeExcept dead e e :=
  fun _ _ => rfl

theorem EnvAgreeExcept.symm {dead : VReg} {e1 e2 : Env} (h : EnvAgreeExcept dead e1 e2) :
    EnvAgreeExcept dead e2 e1 :=
  fun r hr => (h r hr).symm

theorem EnvAgreeExcept.trans {dead : VReg} {e1 e2 e3 : Env}
    (h1 : EnvAgreeExcept dead e1 e2) (h2 : EnvAgreeExcept dead e2 e3) :
    EnvAgreeExcept dead e1 e3 :=
  fun r hr => (h1 r hr).trans (h2 r hr)

theorem EnvAgreeExcept.set_same {dead : VReg} {e1 e2 : Env}
    (h : EnvAgreeExcept dead e1 e2) (r : VReg) (w : Word64) :
    EnvAgreeExcept dead (Env.set e1 r w) (Env.set e2 r w) := by
  intro x hx
  by_cases hxr : x = r
  · subst hxr; simp [Env.set]
  · simp [Env.set, hxr, h x hx]

theorem EnvAgreeExcept.set_dead_left (dead : VReg) (e : Env) (w : Word64) :
    EnvAgreeExcept dead (Env.set e dead w) e := by
  intro x hx
  simp [Env.set, hx]

/-- Predicate asserting that `dead` is not read by an instruction. -/
def InstrUnused (dead : VReg) (i : Instr) : Prop :=
  dead ∉ i.usedRegs

/-- Predicate asserting that `dead` is not read by a terminator. -/
def TermUnused (dead : VReg) (t : Term) : Prop :=
  dead ∉ t.usedRegs

/-- Predicate asserting that `dead` is never read in any block other than `J`
    (formalizes `gi(uses, bs, 2) == 1` in `ir_opt_cfg_simplify.zed` line 264). -/
def SingleUseInJoin (cfg : CfgFunc) (J : BlockId) (bp : VReg) : Prop :=
  ∀ blk ∈ cfg.blocks, blk.id ≠ J →
    (∀ i ∈ blk.body, InstrUnused bp i) ∧ TermUnused bp blk.term

theorem execInstr_agree_except {dead : VReg} {e1 e2 : Env} {tr : Trace} {i : Instr}
    (hAg : EnvAgreeExcept dead e1 e2) (hUn : InstrUnused dead i) :
    EnvAgreeExcept dead (execInstr e1 tr i).1 (execInstr e2 tr i).1 ∧
    (execInstr e1 tr i).2 = (execInstr e2 tr i).2 := by
  cases i with
  | constI64 d imm =>
    exact ⟨hAg.set_same d imm, rfl⟩
  | cmp d a b cc =>
    simp only [InstrUnused, Instr.usedRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hUn
    have ha : e1 a = e2 a := hAg a (Ne.symm hUn.1)
    have hb : e1 b = e2 b := hAg b (Ne.symm hUn.2)
    simp only [execInstr, ha, hb]
    exact ⟨hAg.set_same d _, trivial⟩
  | binAnd d a b =>
    simp only [InstrUnused, Instr.usedRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hUn
    have ha : e1 a = e2 a := hAg a (Ne.symm hUn.1)
    have hb : e1 b = e2 b := hAg b (Ne.symm hUn.2)
    simp only [execInstr, ha, hb]
    exact ⟨hAg.set_same d _, trivial⟩
  | binAdd d a b =>
    simp only [InstrUnused, Instr.usedRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hUn
    have ha : e1 a = e2 a := hAg a (Ne.symm hUn.1)
    have hb : e1 b = e2 b := hAg b (Ne.symm hUn.2)
    simp only [execInstr, ha, hb]
    exact ⟨hAg.set_same d _, trivial⟩
  | select d c t f =>
    simp only [InstrUnused, Instr.usedRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hUn
    have hc : e1 c = e2 c := hAg c (Ne.symm hUn.1)
    have ht : e1 t = e2 t := hAg t (Ne.symm hUn.2.1)
    have hf : e1 f = e2 f := hAg f (Ne.symm hUn.2.2)
    simp only [execInstr, hc, ht, hf]
    exact ⟨hAg.set_same d _, trivial⟩
  | copy d s =>
    simp only [InstrUnused, Instr.usedRegs, List.mem_singleton] at hUn
    have hs : e1 s = e2 s := hAg s (Ne.symm hUn)
    simp only [execInstr, hs]
    exact ⟨hAg.set_same d _, trivial⟩
  | effect d tag a =>
    simp only [InstrUnused, Instr.usedRegs, List.mem_singleton] at hUn
    have ha : e1 a = e2 a := hAg a (Ne.symm hUn)
    simp only [execInstr, ha]
    exact ⟨hAg.set_same d _, trivial⟩

theorem execBody_agree_except {dead : VReg} {e1 e2 : Env} {tr : Trace} {body : List Instr}
    (hAg : EnvAgreeExcept dead e1 e2) (hUn : ∀ i ∈ body, InstrUnused dead i) :
    EnvAgreeExcept dead (execBody e1 tr body).1 (execBody e2 tr body).1 ∧
    (execBody e1 tr body).2 = (execBody e2 tr body).2 := by
  induction body generalizing e1 e2 tr with
  | nil => exact ⟨hAg, rfl⟩
  | cons i is ih =>
    have h1 := execInstr_agree_except (tr := tr) hAg (hUn i (List.mem_cons_self ..))
    simp only [execBody]
    rw [h1.2]
    exact ih h1.1 (fun x hx => hUn x (List.mem_cons_of_mem i hx))

theorem applyPhiArgs_agree_except {dead : VReg} {e1 e2 : Env} {args : List PhiArg}
    (hAg : EnvAgreeExcept dead e1 e2) (hUn : dead ∉ args.map PhiArg.src) :
    EnvAgreeExcept dead (applyPhiArgs e1 args) (applyPhiArgs e2 args) := by
  intro r hr
  simp only [applyPhiArgs]
  cases hLook : lookupPhiArg args r with
  | none => exact hAg r hr
  | some s =>
    have hsMem : s ∈ args.map PhiArg.src := by
      unfold lookupPhiArg at hLook
      cases hf : args.find? (fun a => a.dst == r) with
      | none => simp [hf] at hLook
      | some a =>
        simp only [hf, Option.map_some, Option.some.injEq] at hLook
        rw [← hLook]
        exact List.mem_map.mpr ⟨a, List.mem_of_find?_eq_some hf, rfl⟩
    have hsNe : s ≠ dead := fun heq => hUn (heq ▸ hsMem)
    exact hAg s hsNe

/-- Rewrites a predecessor terminator `jmp J [⟨bp, src⟩]` into either a direct constant
    jump `jmp (tb | fb) []` or a direct conditional branch `brIf src tb fb`. -/
def threadPhiBranchTerm (cfg : CfgFunc) (J : BlockId) (bp : VReg) (tb fb : BlockId)
    (constOf? : VReg → Option Word64) (blkId : BlockId) : Term → Term
  | .jmp tgt [⟨d, src⟩] =>
    if blkId != J && tgt == J && d == bp && !cfg.isSecret src then
      match constOf? src with
      | some k => .jmp (if word64ToBool k then tb else fb) []
      | none   => .brIf src tb fb
    else .jmp tgt [⟨d, src⟩]
  | t => t

/-- Short-circuit PHI-branch jump-threading pass (mirrors `thread_phi_branches`). -/
def threadPhiBranches (cfg : CfgFunc) (J : BlockId) (bp : VReg) (tb fb : BlockId)
    (constOf? : VReg → Option Word64) : CfgFunc :=
  if cfg.cryptosafe then cfg
  else
    { cfg with
      blocks := cfg.blocks.map (fun blk =>
        { blk with term := threadPhiBranchTerm cfg J bp tb fb constOf? blk.id blk.term }) }

theorem threadPhiBranches_cryptosafe (cfg : CfgFunc) (J : BlockId) (bp : VReg)
    (tb fb : BlockId) (constOf? : VReg → Option Word64) (hCs : cfg.cryptosafe = true) :
    threadPhiBranches cfg J bp tb fb constOf? = cfg := by
  simp [threadPhiBranches, hCs]

theorem find?_map_block_id_term (f : BlockId → Term → Term) (blks : List BasicBlock) (bid : BlockId) :
    (blks.map (fun b => { b with term := f b.id b.term })).find? (fun b => b.id == bid) =
      (blks.find? (fun b => b.id == bid)).map (fun b => { b with term := f b.id b.term }) := by
  induction blks with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    cases h : (hd.id == bid)
    · simp [ih]
    · simp

theorem threadPhiBranches_getBlock (cfg : CfgFunc) (J : BlockId) (bp : VReg)
    (tb fb : BlockId) (constOf? : VReg → Option Word64)
    (hNotCs : cfg.cryptosafe = false) (bid : BlockId) :
    (threadPhiBranches cfg J bp tb fb constOf?).getBlock bid =
      (cfg.getBlock bid).map (fun blk =>
        { blk with term := threadPhiBranchTerm cfg J bp tb fb constOf? blk.id blk.term }) := by
  simp only [threadPhiBranches, hNotCs, Bool.false_eq_true, ↓reduceIte, CfgFunc.getBlock]
  exact find?_map_block_id_term (threadPhiBranchTerm cfg J bp tb fb constOf?) cfg.blocks bid

/-- `threadPhiBranches` preserves `CfgWellFormed` (including `PhiEdgeWF`). -/
theorem threadPhiBranches_preserves_wf {cfg : CfgFunc} {J : BlockId} {bp : VReg}
    {tb fb : BlockId} {constOf? : VReg → Option Word64}
    (hWF : CfgWellFormed cfg) (hJoin : IsPhiBranchJoin cfg J bp tb fb) :
    CfgWellFormed (threadPhiBranches cfg J bp tb fb constOf?) := by
  by_cases hCs : cfg.cryptosafe = true
  · rw [threadPhiBranches_cryptosafe _ _ _ _ _ _ hCs]; exact hWF
  · have hNotCs : cfg.cryptosafe = false := by cases h : cfg.cryptosafe <;> simp_all
    rcases hJoin.tbExists with ⟨blkT, hGetT, hParamsT⟩
    rcases hJoin.fbExists with ⟨blkF, hGetF, hParamsF⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [threadPhiBranches, hNotCs, Bool.false_eq_true, ↓reduceIte, List.map_map]
      exact hWF.uniqueIds
    · rcases hWF.entryExists with ⟨eblk, hEntry, hEParams⟩
      refine ⟨{ eblk with term := threadPhiBranchTerm cfg J bp tb fb constOf? eblk.id eblk.term },
        ?_, hEParams⟩
      have hEn : (threadPhiBranches cfg J bp tb fb constOf?).entry = cfg.entry := by
        simp [threadPhiBranches, hNotCs]
      rw [hEn, threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs, hEntry]
      rfl
    · intro blk hMem
      simp only [threadPhiBranches, hNotCs, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hMem
      rcases hMem with ⟨b0, hb0, rfl⟩
      exact hWF.paramsNodup b0 hb0
    · intro blk hMem s hs
      simp only [threadPhiBranches, hNotCs, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hMem
      rcases hMem with ⟨b0, hb0, rfl⟩
      rw [threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs]
      cases ht : b0.term with
      | jmp tgt args =>
        cases args with
        | nil =>
          simp only [ht, threadPhiBranchTerm] at hs
          have hEx := hWF.succsExist b0 hb0 s (by simp [ht, Term.succs] at hs ⊢; exact hs)
          cases hg : cfg.getBlock s with
          | none => simp [hg] at hEx
          | some _ => rfl
        | cons a tl =>
          cases tl with
          | nil =>
            rcases a with ⟨d, src⟩
            simp only [ht, threadPhiBranchTerm] at hs
            split at hs
            · cases hc : constOf? src with
              | none =>
                simp only [hc, Term.succs, List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl
                · simp [hGetT]
                · simp [hGetF]
              | some k =>
                simp only [hc, Term.succs, List.mem_singleton] at hs
                subst hs
                cases word64ToBool k <;> simp [hGetT, hGetF]
            · have hEx := hWF.succsExist b0 hb0 s (by simp [ht, Term.succs] at hs ⊢; exact hs)
              cases hg : cfg.getBlock s with
              | none => simp [hg] at hEx
              | some _ => rfl
          | cons b tl2 =>
            simp only [ht, threadPhiBranchTerm] at hs
            have hEx := hWF.succsExist b0 hb0 s (by simp [ht, Term.succs] at hs ⊢; exact hs)
            cases hg : cfg.getBlock s with
            | none => simp [hg] at hEx
            | some _ => rfl
      | brIf c tT fT =>
        simp only [ht, threadPhiBranchTerm] at hs
        have hEx := hWF.succsExist b0 hb0 s (by simp [ht, Term.succs] at hs ⊢; exact hs)
        cases hg : cfg.getBlock s with
        | none => simp [hg] at hEx
        | some _ => rfl
      | ret v =>
        simp [ht, threadPhiBranchTerm, Term.succs] at hs
    · intro blk hMem
      simp only [threadPhiBranches, hNotCs, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hMem
      rcases hMem with ⟨b0, hb0, rfl⟩
      have hOrigPhi := hWF.phiEdgeWF b0 hb0
      cases ht : b0.term with
      | jmp tgt args =>
        simp only [ht] at hOrigPhi
        cases args with
        | nil =>
          simp only [threadPhiBranchTerm]
          intro tblk hGet
          rw [threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs] at hGet
          cases hG : cfg.getBlock tgt with
          | none => simp [hG] at hGet
          | some tb0 =>
            simp only [hG, Option.map_some, Option.some.injEq] at hGet
            rw [← hGet]; exact hOrigPhi tb0 hG
        | cons a tl =>
          cases tl with
          | nil =>
            rcases a with ⟨d, src⟩
            simp only [threadPhiBranchTerm]
            cases hCond : (b0.id != J && tgt == J && d == bp && !cfg.isSecret src)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              intro tblk hGet
              rw [threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs] at hGet
              cases hG : cfg.getBlock tgt with
              | none => simp [hG] at hGet
              | some tb0 =>
                simp only [hG, Option.map_some, Option.some.injEq] at hGet
                rw [← hGet]; exact hOrigPhi tb0 hG
            · simp only [↓reduceIte]
              cases hc : constOf? src with
              | none =>
                constructor
                · intro tblk hGet
                  rw [threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs, hGetT] at hGet
                  simp only [Option.map_some, Option.some.injEq] at hGet
                  rw [← hGet]; exact hParamsT
                · intro fblk hGet
                  rw [threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs, hGetF] at hGet
                  simp only [Option.map_some, Option.some.injEq] at hGet
                  rw [← hGet]; exact hParamsF
              | some k =>
                intro tblk hGet
                rw [threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs] at hGet
                cases hw : word64ToBool k <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hGet
                · rw [hGetF] at hGet
                  simp only [Option.map_some, Option.some.injEq] at hGet
                  rw [← hGet]; exact hParamsF.symm
                · rw [hGetT] at hGet
                  simp only [Option.map_some, Option.some.injEq] at hGet
                  rw [← hGet]; exact hParamsT.symm
          | cons b tl2 =>
            simp only [threadPhiBranchTerm]
            intro tblk hGet
            rw [threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs] at hGet
            cases hG : cfg.getBlock tgt with
            | none => simp [hG] at hGet
            | some tb0 =>
              simp only [hG, Option.map_some, Option.some.injEq] at hGet
              rw [← hGet]; exact hOrigPhi tb0 hG
      | brIf c tT fT =>
        simp only [ht] at hOrigPhi
        simp only [threadPhiBranchTerm]
        constructor
        · intro tblk hGet
          rw [threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs] at hGet
          cases hG : cfg.getBlock tT with
          | none => simp [hG] at hGet
          | some tb0 =>
            simp only [hG, Option.map_some, Option.some.injEq] at hGet
            rw [← hGet]; exact hOrigPhi.1 tb0 hG
        · intro fblk hGet
          rw [threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs] at hGet
          cases hG : cfg.getBlock fT with
          | none => simp [hG] at hGet
          | some fb0 =>
            simp only [hG, Option.map_some, Option.some.injEq] at hGet
            rw [← hGet]; exact hOrigPhi.2 fb0 hG
      | ret v =>
        simp [threadPhiBranchTerm]

/-- Local step simulation for `threadPhiBranches`:
    Executing a threaded predecessor `P` directly in `cfg'` reaches the exact same target
    block (`tb` or `fb`) and trace as executing `P → J → (tb | fb)` in `cfg`, with environments
    agreeing on every register except the single-use dead parameter `bp`. -/
theorem threadPhiBranch_local_step_sim {cfg : CfgFunc} {J : BlockId} {bp : VReg}
    {tb fb : BlockId} {constOf? : VReg → Option Word64}
    (hJoin : IsPhiBranchJoin cfg J bp tb fb)
    (hNotCs : cfg.cryptosafe = false)
    (hConstSound : ∀ (env : Env) (v : VReg) (k : Word64), constOf? v = some k → env v = k)
    {P : BlockId} {blkP : BasicBlock} {src : VReg}
    (hGetP : cfg.getBlock P = some blkP)
    (hPNeJ : P ≠ J)
    (hTermP : blkP.term = .jmp J [⟨bp, src⟩])
    (hNotSecSrc : cfg.isSecret src = false)
    (env : Env) (tr : Trace) :
    let (env', tr') := execBody env tr blkP.body
    let target := if word64ToBool (env' src) then tb else fb
    stepBlock cfg ⟨P, env, tr⟩ = some (Sum.inl ⟨J, Env.set env' bp (env' src), tr'⟩) ∧
    stepBlock cfg ⟨J, Env.set env' bp (env' src), tr'⟩ =
      some (Sum.inl ⟨target, Env.set env' bp (env' src), tr'⟩) ∧
    stepBlock (threadPhiBranches cfg J bp tb fb constOf?) ⟨P, env, tr⟩ =
      some (Sum.inl ⟨target, env', tr'⟩) ∧
    EnvAgreeExcept bp (Env.set env' bp (env' src)) env' := by
  have hIdP : blkP.id = P := (getBlock_some_mem hGetP).2
  rcases hJoin.tbExists with ⟨blkT, hGetT, _⟩
  rcases hJoin.fbExists with ⟨blkF, hGetF, _⟩
  have hPNeJb : (P != J) = true := by simp [bne, beq_false_of_ne hPNeJ]
  have hJoinBlk := hJoin.joinBlk
  dsimp only
  refine ⟨?_, ?_, ?_, EnvAgreeExcept.set_dead_left bp _ _⟩
  · -- Step 1 in cfg: P -> J
    simp [stepBlock, hGetP, hTermP, hJoinBlk, applyPhiArgs_single]
  · -- Step 2 in cfg: J -> (tb | fb)
    simp only [stepBlock, hJoinBlk, execBody, Env.set_same]
    cases word64ToBool ((execBody env tr blkP.body).1 src) <;> simp [hGetT, hGetF]
  · -- Single threaded step in cfg': P -> (tb | fb)
    simp only [stepBlock, threadPhiBranches_getBlock cfg J bp tb fb constOf? hNotCs,
      hGetP, Option.map_some, hTermP, threadPhiBranchTerm, hIdP, hPNeJb, beq_self_eq_true,
      hNotSecSrc, Bool.not_false, Bool.and_self, ↓reduceIte]
    cases hc : constOf? src with
    | none =>
      simp only
      cases word64ToBool ((execBody env tr blkP.body).1 src) <;> simp [hGetT, hGetF]
    | some k =>
      have hk := hConstSound (execBody env tr blkP.body).1 src k hc
      rw [hk]
      cases hw : word64ToBool k
      · simp [hw, hGetF, applyPhiArgs_nil]
      · simp [hw, hGetT, applyPhiArgs_nil]

/-! ============================================================================
    Part 6: Dominator Correlated-Branch & Constant-Bound Range Folding
            (`ir_opt_corr_branch.zed`)
    ============================================================================ -/

/-- Exact-pair comparison fact matching (mirrors `match_cmp_fact` in `ir_opt_corr_branch.zed`
    lines 199–210). -/
def matchCmpFact (fa fb : VReg) (fcc : CC) (qa qb : VReg) (qcc : CC) : Option Bool :=
  if qa == fa && qb == fb then
    if CC.implies fcc qcc then some true
    else if CC.implies fcc qcc.invert then some false
    else none
  else if qa == fb && qb == fa then
    let scc := qcc.swap
    if CC.implies fcc scc then some true
    else if CC.implies fcc scc.invert then some false
    else none
  else none

/-- Soundness of `matchCmpFact`: whenever a dominating exact-pair comparison fact
    `fcc.eval (env fa) (env fb) = true` holds and `matchCmpFact` returns `some b`,
    then `qcc.eval (env qa) (env qb) = b`. -/
theorem matchCmpFact_sound (env : Env) (fa fb : VReg) (fcc : CC)
    (qa qb : VReg) (qcc : CC) (b : Bool)
    (hFact : fcc.eval (env fa) (env fb) = true)
    (hMatch : matchCmpFact fa fb fcc qa qb qcc = some b) :
    qcc.eval (env qa) (env qb) = b := by
  unfold matchCmpFact at hMatch
  cases h1 : (qa == fa && qb == fb)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hMatch
    cases h2 : (qa == fb && qb == fa)
    · simp [h2] at hMatch
    · simp only [h2, ↓reduceIte] at hMatch
      have hqa : qa = fb := by
        have := (Bool.and_eq_true _ _).mp h2
        simpa using this.1
      have hqb : qb = fa := by
        have := (Bool.and_eq_true _ _).mp h2
        simpa using this.2
      subst hqa; subst hqb
      cases hi1 : CC.implies fcc qcc.swap
      · simp only [hi1, Bool.false_eq_true, ↓reduceIte] at hMatch
        cases hi2 : CC.implies fcc qcc.swap.invert
        · simp [hi2] at hMatch
        · simp only [hi2, ↓reduceIte, Option.some.injEq] at hMatch
          rw [← hMatch]
          have hSw := CC.implies_invert_sound fcc qcc.swap (env qb) (env qa) hi2 hFact
          rwa [CC.eval_swap] at hSw
      · simp only [hi1, ↓reduceIte, Option.some.injEq] at hMatch
        rw [← hMatch]
        have hSw := CC.implies_sound fcc qcc.swap (env qb) (env qa) hi1 hFact
        rwa [CC.eval_swap] at hSw
  · simp only [h1, ↓reduceIte] at hMatch
    have hqa : qa = fa := by
      have := (Bool.and_eq_true _ _).mp h1
      simpa using this.1
    have hqb : qb = fb := by
      have := (Bool.and_eq_true _ _).mp h1
      simpa using this.2
    subst hqa; subst hqb
    cases hi1 : CC.implies fcc qcc
    · simp only [hi1, Bool.false_eq_true, ↓reduceIte] at hMatch
      cases hi2 : CC.implies fcc qcc.invert
      · simp [hi2] at hMatch
      · simp only [hi2, ↓reduceIte, Option.some.injEq] at hMatch
        rw [← hMatch]
        exact CC.implies_invert_sound fcc qcc (env qa) (env qb) hi2 hFact
    · simp only [hi1, ↓reduceIte, Option.some.injEq] at hMatch
      rw [← hMatch]
      exact CC.implies_sound fcc qcc (env qa) (env qb) hi1 hFact

/-- Signed 64-bit interval bounds `[lo, hi]` matching `eval_var_const_facts` in
    `ir_opt_corr_branch.zed`. -/
def INT64_MAX : Int := (2 : Int) ^ 63 - 1
def INT64_MIN : Int := -((2 : Int) ^ 63)

structure SignedInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Full signed 64-bit range `[INT64_MIN, INT64_MAX]`. -/
def SignedInterval.full : SignedInterval := ⟨INT64_MIN, INT64_MAX⟩

/-- Semantic containment of a 64-bit word `w` in a signed interval `iv`. -/
def SignedInterval.contains (iv : SignedInterval) (w : Word64) : Prop :=
  iv.lo ≤ w.toInt ∧ w.toInt ≤ iv.hi

theorem SignedInterval.full_contains (w : Word64) :
    SignedInterval.full.contains w := by
  have hLo : -(2 ^ (64 - 1) : Int) ≤ w.toInt := BitVec.le_toInt w
  have hHi : w.toInt < (2 ^ (64 - 1) : Int) := BitVec.toInt_lt
  simp only [SignedInterval.full, SignedInterval.contains, INT64_MIN, INT64_MAX]
  omega

/-- Helper: when `fk.toInt ≥ 0`, `fk.toNat = fk.toInt` and `fk.toNat < 2^63`. -/
theorem word64_toNat_eq_toInt_of_nonneg (w : Word64) (hnn : 0 ≤ w.toInt) :
    (w.toNat : Int) = w.toInt ∧ w.toNat < 2 ^ 63 := by
  have hDef := BitVec.toInt_eq_toNat_cond w
  have hLt := w.isLt
  split at hDef
  · rename_i h
    have h63 : w.toNat < 2 ^ 63 := by omega
    exact ⟨hDef.symm, h63⟩
  · rename_i h
    omega

/-- Helper: when `w.toNat < 2^63`, `w.toInt = w.toNat` and `0 ≤ w.toInt`. -/
theorem word64_toInt_eq_toNat_of_lt_half (w : Word64) (hlt : w.toNat < 2 ^ 63) :
    w.toInt = (w.toNat : Int) ∧ 0 ≤ w.toInt := by
  have hDef := BitVec.toInt_eq_toNat_cond w
  have hCond : 2 * w.toNat < 2 ^ 64 := by omega
  simp only [hCond, ↓reduceIte] at hDef
  exact ⟨hDef, by omega⟩

/-- Signed/unsigned interval narrowing from a dominating comparison fact `fcc.eval x fk = true`
    (exact mirror of `ir_opt_corr_branch.zed` lines 258–274). -/
def narrowInterval (iv : SignedInterval) (fcc : CC) (fk : Word64) : SignedInterval :=
  let k := fk.toInt
  match fcc with
  | .eq  => ⟨max iv.lo k, min iv.hi k⟩
  | .slt => if k > INT64_MIN then ⟨iv.lo, min iv.hi (k - 1)⟩ else iv
  | .sle => ⟨iv.lo, min iv.hi k⟩
  | .sgt => if k < INT64_MAX then ⟨max iv.lo (k + 1), iv.hi⟩ else iv
  | .sge => ⟨max iv.lo k, iv.hi⟩
  | .ult => if k > 0 then ⟨max iv.lo 0, min iv.hi (k - 1)⟩ else iv
  | .ule => if k ≥ 0 then ⟨max iv.lo 0, min iv.hi k⟩ else iv
  | _    => iv

/-- Soundness of `narrowInterval`: if `x ∈ iv` and `fcc.eval x fk = true`, then
    `x ∈ narrowInterval iv fcc fk`. -/
theorem narrowInterval_sound (iv : SignedInterval) (fcc : CC) (x fk : Word64)
    (hIn : iv.contains x) (hFact : fcc.eval x fk = true) :
    (narrowInterval iv fcc fk).contains x := by
  rcases hIn with ⟨hLo, hHi⟩
  cases fcc <;> simp only [narrowInterval, SignedInterval.contains]
  · -- eq
    simp only [CC.eval] at hFact
    have heq : x = fk := by simpa using hFact
    subst heq; omega
  · -- ne
    exact ⟨hLo, hHi⟩
  · -- slt
    simp only [CC.eval, BitVec.slt] at hFact
    have hlt : x.toInt < fk.toInt := by simpa using hFact
    split
    · dsimp only; omega
    · omega
  · -- sle
    simp only [CC.eval, BitVec.sle] at hFact
    have hle : x.toInt ≤ fk.toInt := by simpa using hFact
    omega
  · -- sgt
    simp only [CC.eval, BitVec.slt] at hFact
    have hgt : fk.toInt < x.toInt := by simpa using hFact
    split
    · dsimp only; omega
    · omega
  · -- sge
    simp only [CC.eval, BitVec.sle] at hFact
    have hge : fk.toInt ≤ x.toInt := by simpa using hFact
    omega
  · -- ult
    simp only [CC.eval, BitVec.ult] at hFact
    have hult : x.toNat < fk.toNat := by simpa using hFact
    split
    · rename_i hPos
      have ⟨hFkEq, hFkLt⟩ := word64_toNat_eq_toInt_of_nonneg fk (by omega)
      have ⟨hXEq, hXnn⟩ := word64_toInt_eq_toNat_of_lt_half x (by omega)
      dsimp only
      omega
    · exact ⟨hLo, hHi⟩
  · -- ule
    simp only [CC.eval, BitVec.ule] at hFact
    have hule : x.toNat ≤ fk.toNat := by simpa using hFact
    split
    · rename_i hNN
      have ⟨hFkEq, hFkLt⟩ := word64_toNat_eq_toInt_of_nonneg fk (by omega)
      have ⟨hXEq, hXnn⟩ := word64_toInt_eq_toNat_of_lt_half x (by omega)
      dsimp only
      omega
    · exact ⟨hLo, hHi⟩
  · -- ugt
    exact ⟨hLo, hHi⟩
  · -- uge
    exact ⟨hLo, hHi⟩

/-- Evaluates a query comparison `qcc.eval x qk` using a sound signed interval `iv` for `x`
    (mirrors `sccp_eval_cmp_range` called from `eval_var_const_facts`). -/
def evalIntervalCmp (iv : SignedInterval) (qcc : CC) (qk : Word64) : Option Bool :=
  let k := qk.toInt
  match qcc with
  | .eq  =>
    if iv.lo == k && iv.hi == k then some true
    else if iv.hi < k || k < iv.lo then some false
    else none
  | .ne  =>
    if iv.hi < k || k < iv.lo then some true
    else if iv.lo == k && iv.hi == k then some false
    else none
  | .slt =>
    if iv.hi < k then some true
    else if k ≤ iv.lo then some false
    else none
  | .sle =>
    if iv.hi ≤ k then some true
    else if k < iv.lo then some false
    else none
  | .sgt =>
    if k < iv.lo then some true
    else if iv.hi ≤ k then some false
    else none
  | .sge =>
    if k ≤ iv.lo then some true
    else if iv.hi < k then some false
    else none
  | .ult =>
    if 0 ≤ iv.lo && 0 ≤ k then
      if iv.hi < k then some true
      else if k ≤ iv.lo then some false
      else none
    else none
  | .ule =>
    if 0 ≤ iv.lo && 0 ≤ k then
      if iv.hi ≤ k then some true
      else if k < iv.lo then some false
      else none
    else none
  | .ugt =>
    if 0 ≤ iv.lo && 0 ≤ k then
      if k < iv.lo then some true
      else if iv.hi ≤ k then some false
      else none
    else none
  | .uge =>
    if 0 ≤ iv.lo && 0 ≤ k then
      if k ≤ iv.lo then some true
      else if iv.hi < k then some false
      else none
    else none

/-- Soundness of `evalIntervalCmp`: if `x ∈ iv` and `evalIntervalCmp iv qcc qk = some b`,
    then `qcc.eval x qk = b`. -/
theorem evalIntervalCmp_sound (iv : SignedInterval) (qcc : CC) (x qk : Word64) (b : Bool)
    (hIn : iv.contains x) (hEval : evalIntervalCmp iv qcc qk = some b) :
    qcc.eval x qk = b := by
  rcases hIn with ⟨hLo, hHi⟩
  cases qcc <;> simp only [evalIntervalCmp, CC.eval, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule] at hEval ⊢
  · -- eq
    split at hEval
    · rename_i h1
      simp only [Option.some.injEq] at hEval; rw [← hEval]
      have ⟨hl, hh⟩ := (Bool.and_eq_true _ _).mp h1
      have hxl : x.toInt = qk.toInt := by
        have h1' : iv.lo = qk.toInt := by simpa using hl
        have h2' : iv.hi = qk.toInt := by simpa using hh
        omega
      have heq : x = qk := BitVec.eq_of_toInt_eq hxl
      simp [heq]
    · split at hEval
      · rename_i h2
        simp only [Option.some.injEq] at hEval; rw [← hEval]
        have hne : x ≠ qk := by
          intro heq; subst heq
          rcases (Bool.or_eq_true _ _).mp h2 with hlt | hgt
          · have : iv.hi < x.toInt := by simpa using hlt
            omega
          · have : x.toInt < iv.lo := by simpa using hgt
            omega
        exact beq_false_of_ne hne
      · cases hEval
  · -- ne
    split at hEval
    · rename_i h1
      simp only [Option.some.injEq] at hEval; rw [← hEval]
      have hne : x ≠ qk := by
        intro heq; subst heq
        rcases (Bool.or_eq_true _ _).mp h1 with hlt | hgt
        · have : iv.hi < x.toInt := by simpa using hlt
          omega
        · have : x.toInt < iv.lo := by simpa using hgt
          omega
      simp [bne, beq_false_of_ne hne]
    · split at hEval
      · rename_i h2
        simp only [Option.some.injEq] at hEval; rw [← hEval]
        have ⟨hl, hh⟩ := (Bool.and_eq_true _ _).mp h2
        have hxl : x.toInt = qk.toInt := by
          have h1' : iv.lo = qk.toInt := by simpa using hl
          have h2' : iv.hi = qk.toInt := by simpa using hh
          omega
        have heq : x = qk := BitVec.eq_of_toInt_eq hxl
        simp [heq]
      · cases hEval
  · -- slt
    split at hEval
    · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
    · split at hEval
      · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
      · cases hEval
  · -- sle
    split at hEval
    · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
    · split at hEval
      · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
      · cases hEval
  · -- sgt
    split at hEval
    · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
    · split at hEval
      · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
      · cases hEval
  · -- sge
    split at hEval
    · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
    · split at hEval
      · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
      · cases hEval
  · -- ult
    split at hEval
    · rename_i hNN
      have ⟨hLnn, hKnn⟩ := (Bool.and_eq_true _ _).mp hNN
      have hLnn' : 0 ≤ iv.lo := by simpa using hLnn
      have hKnn' : 0 ≤ qk.toInt := by simpa using hKnn
      have ⟨hXEq, _⟩ := word64_toNat_eq_toInt_of_nonneg x (by omega)
      have ⟨hKEq, _⟩ := word64_toNat_eq_toInt_of_nonneg qk hKnn'
      split at hEval
      · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
      · split at hEval
        · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
        · cases hEval
    · cases hEval
  · -- ule
    split at hEval
    · rename_i hNN
      have ⟨hLnn, hKnn⟩ := (Bool.and_eq_true _ _).mp hNN
      have hLnn' : 0 ≤ iv.lo := by simpa using hLnn
      have hKnn' : 0 ≤ qk.toInt := by simpa using hKnn
      have ⟨hXEq, _⟩ := word64_toNat_eq_toInt_of_nonneg x (by omega)
      have ⟨hKEq, _⟩ := word64_toNat_eq_toInt_of_nonneg qk hKnn'
      split at hEval
      · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
      · split at hEval
        · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
        · cases hEval
    · cases hEval
  · -- ugt
    split at hEval
    · rename_i hNN
      have ⟨hLnn, hKnn⟩ := (Bool.and_eq_true _ _).mp hNN
      have hLnn' : 0 ≤ iv.lo := by simpa using hLnn
      have hKnn' : 0 ≤ qk.toInt := by simpa using hKnn
      have ⟨hXEq, _⟩ := word64_toNat_eq_toInt_of_nonneg x (by omega)
      have ⟨hKEq, _⟩ := word64_toNat_eq_toInt_of_nonneg qk hKnn'
      split at hEval
      · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
      · split at hEval
        · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
        · cases hEval
    · cases hEval
  · -- uge
    split at hEval
    · rename_i hNN
      have ⟨hLnn, hKnn⟩ := (Bool.and_eq_true _ _).mp hNN
      have hLnn' : 0 ≤ iv.lo := by simpa using hLnn
      have hKnn' : 0 ≤ qk.toInt := by simpa using hKnn
      have ⟨hXEq, _⟩ := word64_toNat_eq_toInt_of_nonneg x (by omega)
      have ⟨hKEq, _⟩ := word64_toNat_eq_toInt_of_nonneg qk hKnn'
      split at hEval
      · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
      · split at hEval
        · simp only [Option.some.injEq] at hEval; rw [← hEval]; simp; omega
        · cases hEval
    · cases hEval

/-- Intrinsic bounds for SSA instructions (`constI64` -> `[k, k]`, `cmp` -> `[0, 1]`),
    mirroring `intrinsic_bounds` in `ir_opt_corr_branch.zed` lines 212–224. -/
def intrinsicBounds : Instr → SignedInterval
  | .constI64 _ imm => ⟨imm.toInt, imm.toInt⟩
  | .cmp _ _ _ _    => ⟨0, 1⟩
  | _               => SignedInterval.full

theorem intrinsicBounds_sound (env : Env) (tr : Trace) (i : Instr) :
    (intrinsicBounds i).contains ((execInstr env tr i).1 i.dstReg) := by
  cases i with
  | constI64 d imm =>
    simp [intrinsicBounds, execInstr, Instr.dstReg, Env.set_same, SignedInterval.contains]
  | cmp d a b cc =>
    simp only [intrinsicBounds, execInstr, Instr.dstReg, Env.set_same, SignedInterval.contains]
    cases cc.eval (env a) (env b) <;> decide
  | binAnd d a b => exact SignedInterval.full_contains _
  | binAdd d a b => exact SignedInterval.full_contains _
  | select d c t f => exact SignedInterval.full_contains _
  | copy d s => exact SignedInterval.full_contains _
  | effect d tag a => exact SignedInterval.full_contains _

/-- Correlated branch folding transformation at a single block `targetBlk`:
    rewrites `brIf cond tT fT` to `jmp (if truth then tT else fT) []`
    (mirrors `run_corr_branch_round` in `ir_opt_corr_branch.zed` lines 438–445). -/
def foldCorrBranchTerm (targetBlk : BlockId) (cond : VReg) (truth : Bool)
    (blkId : BlockId) : Term → Term
  | .brIf c tT fT =>
    if blkId == targetBlk && c == cond then
      .jmp (if truth then tT else fT) []
    else .brIf c tT fT
  | t => t

def foldCorrBranchAt (cfg : CfgFunc) (targetBlk : BlockId) (cond : VReg) (truth : Bool) : CfgFunc :=
  if cfg.cryptosafe || cfg.isSecret cond then cfg
  else
    { cfg with
      blocks := cfg.blocks.map (fun blk =>
        { blk with term := foldCorrBranchTerm targetBlk cond truth blk.id blk.term }) }

theorem foldCorrBranchAt_cryptosafe (cfg : CfgFunc) (targetBlk : BlockId)
    (cond : VReg) (truth : Bool) (hCs : cfg.cryptosafe = true) :
    foldCorrBranchAt cfg targetBlk cond truth = cfg := by
  simp [foldCorrBranchAt, hCs]

theorem foldCorrBranchAt_secret (cfg : CfgFunc) (targetBlk : BlockId)
    (cond : VReg) (truth : Bool) (hSec : cfg.isSecret cond = true) :
    foldCorrBranchAt cfg targetBlk cond truth = cfg := by
  simp [foldCorrBranchAt, hSec]

theorem foldCorrBranchAt_getBlock (cfg : CfgFunc) (targetBlk : BlockId)
    (cond : VReg) (truth : Bool)
    (hNotCs : cfg.cryptosafe = false) (hNotSec : cfg.isSecret cond = false) (bid : BlockId) :
    (foldCorrBranchAt cfg targetBlk cond truth).getBlock bid =
      (cfg.getBlock bid).map (fun blk =>
        { blk with term := foldCorrBranchTerm targetBlk cond truth blk.id blk.term }) := by
  simp only [foldCorrBranchAt, hNotCs, hNotSec, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    CfgFunc.getBlock]
  exact find?_map_block_id_term (foldCorrBranchTerm targetBlk cond truth) cfg.blocks bid

theorem foldCorrBranchTerm_succs_sub (targetBlk : BlockId) (cond : VReg) (truth : Bool)
    (blkId : BlockId) (t : Term) (s : BlockId)
    (hMem : s ∈ (foldCorrBranchTerm targetBlk cond truth blkId t).succs) :
    s ∈ t.succs := by
  cases t with
  | jmp _ _ => exact hMem
  | ret _ => exact hMem
  | brIf c tT fT =>
    simp only [foldCorrBranchTerm] at hMem
    split at hMem
    · cases truth <;> simp [Term.succs] at hMem ⊢ <;> simp [hMem]
    · exact hMem

/-- `foldCorrBranchAt` preserves `CfgWellFormed` (including `PhiEdgeWF`). -/
theorem foldCorrBranchAt_preserves_wf {cfg : CfgFunc} {targetBlk : BlockId}
    {cond : VReg} {truth : Bool} (hWF : CfgWellFormed cfg) :
    CfgWellFormed (foldCorrBranchAt cfg targetBlk cond truth) := by
  by_cases hSkip : (cfg.cryptosafe || cfg.isSecret cond) = true
  · simp [foldCorrBranchAt, hSkip]; exact hWF
  · have hNotCs : cfg.cryptosafe = false := by
      cases hc : cfg.cryptosafe <;> simp_all
    have hNotSec : cfg.isSecret cond = false := by
      cases hs : cfg.isSecret cond <;> simp_all
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [foldCorrBranchAt, hNotCs, hNotSec, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        List.map_map]
      exact hWF.uniqueIds
    · rcases hWF.entryExists with ⟨eblk, hEntry, hEParams⟩
      refine ⟨{ eblk with term := foldCorrBranchTerm targetBlk cond truth eblk.id eblk.term },
        ?_, hEParams⟩
      have hEn : (foldCorrBranchAt cfg targetBlk cond truth).entry = cfg.entry := by
        simp [foldCorrBranchAt, hNotCs, hNotSec]
      rw [hEn, foldCorrBranchAt_getBlock cfg targetBlk cond truth hNotCs hNotSec, hEntry]
      rfl
    · intro blk hMem
      simp only [foldCorrBranchAt, hNotCs, hNotSec, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        List.mem_map] at hMem
      rcases hMem with ⟨b0, hb0, rfl⟩
      exact hWF.paramsNodup b0 hb0
    · intro blk hMem s hs
      simp only [foldCorrBranchAt, hNotCs, hNotSec, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        List.mem_map] at hMem
      rcases hMem with ⟨b0, hb0, rfl⟩
      have hSub := foldCorrBranchTerm_succs_sub targetBlk cond truth b0.id b0.term s hs
      have hEx := hWF.succsExist b0 hb0 s hSub
      rw [foldCorrBranchAt_getBlock cfg targetBlk cond truth hNotCs hNotSec]
      cases hg : cfg.getBlock s with
      | none => simp [hg] at hEx
      | some _ => rfl
    · intro blk hMem
      simp only [foldCorrBranchAt, hNotCs, hNotSec, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        List.mem_map] at hMem
      rcases hMem with ⟨b0, hb0, rfl⟩
      have hOrigPhi := hWF.phiEdgeWF b0 hb0
      cases ht : b0.term with
      | jmp tgt args =>
        simp only [ht] at hOrigPhi
        simp only [foldCorrBranchTerm]
        intro tblk hGet
        rw [foldCorrBranchAt_getBlock cfg targetBlk cond truth hNotCs hNotSec] at hGet
        cases hG : cfg.getBlock tgt with
        | none => simp [hG] at hGet
        | some tb0 =>
          simp only [hG, Option.map_some, Option.some.injEq] at hGet
          rw [← hGet]; exact hOrigPhi tb0 hG
      | brIf c tT fT =>
        simp only [ht] at hOrigPhi
        simp only [foldCorrBranchTerm]
        cases hCond : (b0.id == targetBlk && c == cond)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro tblk hGet
            rw [foldCorrBranchAt_getBlock cfg targetBlk cond truth hNotCs hNotSec] at hGet
            cases hG : cfg.getBlock tT with
            | none => simp [hG] at hGet
            | some tb0 =>
              simp only [hG, Option.map_some, Option.some.injEq] at hGet
              rw [← hGet]; exact hOrigPhi.1 tb0 hG
          · intro fblk hGet
            rw [foldCorrBranchAt_getBlock cfg targetBlk cond truth hNotCs hNotSec] at hGet
            cases hG : cfg.getBlock fT with
            | none => simp [hG] at hGet
            | some fb0 =>
              simp only [hG, Option.map_some, Option.some.injEq] at hGet
              rw [← hGet]; exact hOrigPhi.2 fb0 hG
        · simp only [↓reduceIte]
          intro tblk hGet
          rw [foldCorrBranchAt_getBlock cfg targetBlk cond truth hNotCs hNotSec] at hGet
          cases truth
          · simp only [Bool.false_eq_true, ↓reduceIte] at hGet
            cases hG : cfg.getBlock fT with
            | none => simp [hG] at hGet
            | some fb0 =>
              simp only [hG, Option.map_some, Option.some.injEq] at hGet
              rw [← hGet]; exact (hOrigPhi.2 fb0 hG).symm
          · simp only [↓reduceIte] at hGet
            cases hG : cfg.getBlock tT with
            | none => simp [hG] at hGet
            | some tb0 =>
              simp only [hG, Option.map_some, Option.some.injEq] at hGet
              rw [← hGet]; exact (hOrigPhi.1 tb0 hG).symm
      | ret v =>
        simp [foldCorrBranchTerm]

/-- `foldCorrBranchAt` preserves all dominator relations in `cfg` (since it only prunes
    an infeasible branch edge). -/
theorem foldCorrBranchAt_preserves_dom {cfg : CfgFunc} {targetBlk : BlockId}
    {cond : VReg} {truth : Bool} {d b : BlockId} (hDom : Dominates cfg d b) :
    Dominates (foldCorrBranchAt cfg targetBlk cond truth) d b := by
  by_cases hSkip : (cfg.cryptosafe || cfg.isSecret cond) = true
  · simp [foldCorrBranchAt, hSkip]; exact hDom
  · have hNotCs : cfg.cryptosafe = false := by cases hc : cfg.cryptosafe <;> simp_all
    have hNotSec : cfg.isSecret cond = false := by cases hs : cfg.isSecret cond <;> simp_all
    apply dominates_preserved_under_edge_prune _ _ hDom
    · simp [foldCorrBranchAt, hNotCs, hNotSec]
    · intro u v hEdge'
      rcases hEdge' with ⟨blk', hGet', hvSucc⟩
      rw [foldCorrBranchAt_getBlock cfg targetBlk cond truth hNotCs hNotSec] at hGet'
      cases hG : cfg.getBlock u with
      | none => simp [hG] at hGet'
      | some b0 =>
        simp only [hG, Option.map_some, Option.some.injEq] at hGet'
        rw [← hGet'] at hvSucc
        exact ⟨b0, hG, foldCorrBranchTerm_succs_sub targetBlk cond truth b0.id b0.term v hvSucc⟩

/-- Step Equivalence for Correlated Branch Folding:
    At any state `st` where either `st.cur ≠ targetBlk` or the branch fact guarantees
    `word64ToBool ((execBody st.env st.trace blk.body).1 cond) = truth`, `stepBlock`
    produces the exact same result in `cfg` and `foldCorrBranchAt cfg targetBlk cond truth`! -/
theorem foldCorrBranchAt_step_eq {cfg : CfgFunc} {targetBlk : BlockId}
    {cond : VReg} {truth : Bool} (st : ExecState)
    (hFactAtTarget : ∀ blk, st.cur = targetBlk → cfg.getBlock targetBlk = some blk →
      word64ToBool ((execBody st.env st.trace blk.body).1 cond) = truth) :
    stepBlock (foldCorrBranchAt cfg targetBlk cond truth) st = stepBlock cfg st := by
  by_cases hSkip : (cfg.cryptosafe || cfg.isSecret cond) = true
  · simp [foldCorrBranchAt, hSkip]
  · have hNotCs : cfg.cryptosafe = false := by cases hc : cfg.cryptosafe <;> simp_all
    have hNotSec : cfg.isSecret cond = false := by cases hs : cfg.isSecret cond <;> simp_all
    simp only [stepBlock, foldCorrBranchAt_getBlock cfg targetBlk cond truth hNotCs hNotSec]
    cases hb : cfg.getBlock st.cur with
    | none => rfl
    | some blk =>
      have hId : blk.id = st.cur := (getBlock_some_mem hb).2
      simp only [Option.map_some]
      cases ht : blk.term with
      | jmp tgt args =>
        simp only [foldCorrBranchTerm]
        cases htg : cfg.getBlock tgt <;> simp
      | ret v =>
        simp [foldCorrBranchTerm]
      | brIf c tT fT =>
        simp only [foldCorrBranchTerm]
        cases hMatch : (blk.id == targetBlk && c == cond)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases word64ToBool ((execBody st.env st.trace blk.body).1 c) <;>
            simp only [Bool.false_eq_true, ↓reduceIte]
          · cases htg : cfg.getBlock fT <;> simp
          · cases htg : cfg.getBlock tT <;> simp
        · simp only [↓reduceIte]
          have hCur : st.cur = targetBlk := by
            have := (Bool.and_eq_true _ _).mp hMatch
            rw [← hId]; simpa using this.1
          have hC : c = cond := by
            have := (Bool.and_eq_true _ _).mp hMatch
            simpa using this.2
          subst hC
          have hTruth := hFactAtTarget blk hCur (hCur ▸ hb)
          rw [hTruth]
          cases truth
          · simp only [Bool.false_eq_true, ↓reduceIte, applyPhiArgs_nil]
            cases htg : cfg.getBlock fT <;> simp
          · simp only [↓reduceIte, applyPhiArgs_nil]
            cases htg : cfg.getBlock tT <;> simp

/-- Correlated `select` folding soundness:
    when `word64ToBool (env cond) = truth`, `select dst cond tV fV` has identical
    operational semantics to `copy dst (if truth then tV else fV)`. -/
theorem corr_select_fold_sound (env : Env) (tr : Trace)
    (dst cond tV fV : VReg) (truth : Bool)
    (hFact : word64ToBool (env cond) = truth) :
    execInstr env tr (.select dst cond tV fV) =
      execInstr env tr (.copy dst (if truth then tV else fV)) := by
  simp only [execInstr, hFact]
  cases truth <;> rfl


/-! ============================================================================
    Part 7: Whole-CFG Correlated-Branch Soundness, `@cryptosafe` Non-Interference
            & End-to-End Compositional Pipeline Theorems
    ============================================================================ -/

/-- A state-level correlated-branch invariant: along every execution reachable from
    `initState` in `cfg`, whenever execution arrives at `targetBlk`, the condition `cond`
    evaluates to `truth` after executing `targetBlk.body`. -/
def CorrFactValid (cfg : CfgFunc) (initState : ExecState)
    (targetBlk : BlockId) (cond : VReg) (truth : Bool) : Prop :=
  ∀ s blk, StepStar cfg initState s →
    s.cur = targetBlk → cfg.getBlock targetBlk = some blk →
    word64ToBool ((execBody s.env s.trace blk.body).1 cond) = truth

/-- Forward Semantic Preservation of `foldCorrBranchAt`:
    under `CorrFactValid`, any terminating execution of `cfg` terminates identically
    in `foldCorrBranchAt cfg targetBlk cond truth`. -/
theorem foldCorrBranchAt_evalTo_forward {cfg : CfgFunc} {targetBlk : BlockId}
    {cond : VReg} {truth : Bool} {s0 : ExecState} {v : Word64} {tr : Trace}
    (hValid : CorrFactValid cfg s0 targetBlk cond truth)
    (hEval : EvalTo cfg s0 v tr) :
    EvalTo (foldCorrBranchAt cfg targetBlk cond truth) s0 v tr := by
  induction hEval with
  | @ret s v0 tr0 hRet =>
    have hEq := foldCorrBranchAt_step_eq (cfg := cfg) (targetBlk := targetBlk)
      (cond := cond) (truth := truth) s
      (fun blk hCur hGet => hValid s blk (.refl s) hCur hGet)
    exact .ret (hEq.trans hRet)
  | @step s1 s2 v0 tr0 hStep _ ih =>
    have hEq := foldCorrBranchAt_step_eq (cfg := cfg) (targetBlk := targetBlk)
      (cond := cond) (truth := truth) s1
      (fun blk hCur hGet => hValid s1 blk (.refl s1) hCur hGet)
    have hValid2 : CorrFactValid cfg s2 targetBlk cond truth :=
      fun s blk hStar => hValid s blk (.tail (.mk hStep) hStar)
    exact .step (hEq.trans hStep) (ih hValid2)

/-- Backward Semantic Preservation (Reflection) of `foldCorrBranchAt`:
    under `CorrFactValid`, any terminating execution of `foldCorrBranchAt cfg targetBlk cond truth`
    also terminates identically in `cfg`. -/
theorem foldCorrBranchAt_evalTo_backward {cfg : CfgFunc} {targetBlk : BlockId}
    {cond : VReg} {truth : Bool} {s0 : ExecState} {v : Word64} {tr : Trace}
    (hValid : CorrFactValid cfg s0 targetBlk cond truth)
    (hEval' : EvalTo (foldCorrBranchAt cfg targetBlk cond truth) s0 v tr) :
    EvalTo cfg s0 v tr := by
  induction hEval' with
  | @ret s v0 tr0 hRet' =>
    have hEq := foldCorrBranchAt_step_eq (cfg := cfg) (targetBlk := targetBlk)
      (cond := cond) (truth := truth) s
      (fun blk hCur hGet => hValid s blk (.refl s) hCur hGet)
    exact .ret (hEq.symm.trans hRet')
  | @step s1 s2 v0 tr0 hStep' _ ih =>
    have hEq := foldCorrBranchAt_step_eq (cfg := cfg) (targetBlk := targetBlk)
      (cond := cond) (truth := truth) s1
      (fun blk hCur hGet => hValid s1 blk (.refl s1) hCur hGet)
    have hStep : stepBlock cfg s1 = some (Sum.inl s2) := hEq.symm.trans hStep'
    have hValid2 : CorrFactValid cfg s2 targetBlk cond truth :=
      fun s blk hStar => hValid s blk (.tail (.mk hStep) hStar)
    exact .step hStep (ih hValid2)

/-- Master Semantic Equivalence Theorem for Correlated-Branch Folding. -/
theorem foldCorrBranchAt_semantic_equiv {cfg : CfgFunc} {targetBlk : BlockId}
    {cond : VReg} {truth : Bool} (initEnv : Env) (v : Word64) (tr : Trace)
    (hValid : CorrFactValid cfg ⟨cfg.entry, initEnv, []⟩ targetBlk cond truth) :
    EvalTo cfg ⟨cfg.entry, initEnv, []⟩ v tr ↔
    EvalTo (foldCorrBranchAt cfg targetBlk cond truth)
      ⟨(foldCorrBranchAt cfg targetBlk cond truth).entry, initEnv, []⟩ v tr := by
  have hEntry : (foldCorrBranchAt cfg targetBlk cond truth).entry = cfg.entry := by
    unfold foldCorrBranchAt; split <;> rfl
  rw [hEntry]
  exact ⟨foldCorrBranchAt_evalTo_forward hValid, foldCorrBranchAt_evalTo_backward hValid⟩

/-- `@cryptosafe` Branch-Trace Preservation: every pass leaves `@cryptosafe` functions
    bit-identical, preserving the full dynamic `BranchTrace` for every fuel and input. -/
theorem cryptosafe_preserves_branchTrace_all_passes (cfg : CfgFunc)
    (hCs : cfg.cryptosafe = true)
    (T D J tb fb targetBlk : BlockId) (bp cond : VReg) (truth : Bool)
    (constOf? : VReg → Option Word64) (fuel : Nat) (st : ExecState) :
    evalBranchTrace fuel (bypassTrampoline cfg T D) st = evalBranchTrace fuel cfg st ∧
    evalBranchTrace fuel (threadPhiBranches cfg J bp tb fb constOf?) st = evalBranchTrace fuel cfg st ∧
    evalBranchTrace fuel (foldCorrBranchAt cfg targetBlk cond truth) st = evalBranchTrace fuel cfg st := by
  rw [bypassTrampoline_cryptosafe cfg T D hCs,
      threadPhiBranches_cryptosafe cfg J bp tb fb constOf? hCs,
      foldCorrBranchAt_cryptosafe cfg targetBlk cond truth hCs]
  exact ⟨rfl, rfl, rfl⟩

/-- Unified optimization step representing one verified pass from
    `ir_opt_cfg_simplify.zed` or `ir_opt_corr_branch.zed`. -/
inductive OptStep where
  | bypassTramp (T D : BlockId)
  | foldCorrBr (targetBlk : BlockId) (cond : VReg) (truth : Bool)
  deriving DecidableEq, Repr

/-- Applies one optimization step to a `CfgFunc`. -/
def applyOptStep (cfg : CfgFunc) : OptStep → CfgFunc
  | .bypassTramp T D => bypassTrampoline cfg T D
  | .foldCorrBr targetBlk cond truth => foldCorrBranchAt cfg targetBlk cond truth

/-- Applies a finite sequence (pipeline) of optimization steps left-to-right. -/
def applyOptPipeline (cfg : CfgFunc) : List OptStep → CfgFunc
  | [] => cfg
  | step :: rest => applyOptPipeline (applyOptStep cfg step) rest

/-- Soundness side-condition for a single `OptStep` on `cfg` relative to `initEnv`. -/
def OptStepValid (cfg : CfgFunc) (initEnv : Env) : OptStep → Prop
  | .bypassTramp T D => IsEmptyTrampoline cfg T D
  | .foldCorrBr targetBlk cond truth =>
    CorrFactValid cfg ⟨cfg.entry, initEnv, []⟩ targetBlk cond truth

/-- Inductive validity of a multi-pass optimization pipeline. -/
inductive PipelineValid (initEnv : Env) : CfgFunc → List OptStep → Prop where
  | nil (cfg : CfgFunc) : PipelineValid initEnv cfg []
  | cons {cfg : CfgFunc} {step : OptStep} {rest : List OptStep}
      (hStep : OptStepValid cfg initEnv step)
      (hRest : PipelineValid initEnv (applyOptStep cfg step) rest) :
      PipelineValid initEnv cfg (step :: rest)

/-- Master End-to-End Pipeline Theorem:
    Any valid composition of empty-trampoline collapse and correlated-branch folding passes
    preserves `CfgWellFormed`, preserves `@cryptosafe` verbatim, and establishes exact
    end-to-end operational semantic equivalence (`EvalTo cfg ↔ EvalTo cfg'`). -/
theorem applyOptPipeline_end_to_end_sound {cfg : CfgFunc} {steps : List OptStep}
    {initEnv : Env}
    (hWF : CfgWellFormed cfg)
    (hPipe : PipelineValid initEnv cfg steps) :
    CfgWellFormed (applyOptPipeline cfg steps) ∧
    (cfg.cryptosafe = true → applyOptPipeline cfg steps = cfg) ∧
    (∀ v tr,
      EvalTo cfg ⟨cfg.entry, initEnv, []⟩ v tr ↔
      EvalTo (applyOptPipeline cfg steps) ⟨(applyOptPipeline cfg steps).entry, initEnv, []⟩ v tr) := by
  induction hPipe with
  | nil c =>
    exact ⟨hWF, fun _ => rfl, fun _ _ => Iff.rfl⟩
  | @cons c step rest hStep hRest ih =>
    have hWF1 : CfgWellFormed (applyOptStep c step) := by
      cases step with
      | bypassTramp T D => exact bypassTrampoline_preserves_wf hWF hStep
      | foldCorrBr tb cd trth => exact foldCorrBranchAt_preserves_wf hWF
    have hCs1 : c.cryptosafe = true → applyOptStep c step = c := by
      intro hCs
      cases step with
      | bypassTramp T D => exact bypassTrampoline_cryptosafe c T D hCs
      | foldCorrBr tb cd trth => exact foldCorrBranchAt_cryptosafe c tb cd trth hCs
    have hEq1 : ∀ v tr,
        EvalTo c ⟨c.entry, initEnv, []⟩ v tr ↔
        EvalTo (applyOptStep c step) ⟨(applyOptStep c step).entry, initEnv, []⟩ v tr := by
      intro v tr
      cases step with
      | bypassTramp T D => exact bypassTrampoline_semantic_equiv hWF hStep initEnv v tr
      | foldCorrBr tb cd trth => exact foldCorrBranchAt_semantic_equiv initEnv v tr hStep
    rcases ih hWF1 with ⟨hWFEnd, hCsEnd, hEqEnd⟩
    refine ⟨hWFEnd, ?_, ?_⟩
    · intro hCs
      simp only [applyOptPipeline]
      rw [hCs1 hCs]
      have hCs' : (applyOptStep c step).cryptosafe = true := by rw [hCs1 hCs]; exact hCs
      rw [← hCs1 hCs]
      exact hCsEnd hCs'
    · intro v tr
      exact (hEq1 v tr).trans (hEqEnd v tr)

/-! ============================================================================
    Part 8: Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1: Bypassing a trampoline `T` whose body is NON-EMPTY (contains an
    observable `effect` instruction) silently drops the side effect and breaks semantic
    equivalence! Proves `blkT.body = []` is strictly necessary. -/
theorem neg_ctrl_trampoline_nonempty_body_breaks_soundness :
    let cfg : CfgFunc := {
      entry := 0
      blocks := [
        ⟨0, [], [.constI64 1 42#64], .jmp 1 []⟩,
        ⟨1, [], [.effect 2 7 1], .jmp 2 []⟩,
        ⟨2, [], [], .ret 1⟩
      ]
    }
    let cfgBad := bypassTrampoline cfg 1 2
    runCfg 10 cfg (fun _ => 0#64) ≠ runCfg 10 cfgBad (fun _ => 0#64) := by
  decide

/-- Negative Control 2: Bypassing `P → T → D` directly to `P → D` when destination `D`
    has a PHI parameter (`D.params ≠ []`) without PHI remapping violates `PhiEdgeWF`!
    Proves `blkD.params = []` (or explicit PHI remapping) is strictly necessary. -/
theorem neg_ctrl_trampoline_dest_has_phi_without_remap_breaks_wf :
    let cfg : CfgFunc := {
      entry := 0
      blocks := [
        ⟨0, [], [.constI64 1 10#64], .jmp 1 []⟩,
        ⟨1, [], [], .jmp 2 [⟨3, 1⟩]⟩,
        ⟨2, [3], [], .ret 3⟩
      ]
    }
    -- If we naively rewrite `0`'s `jmp 1 []` to `jmp 2 []` without remapping `D`'s PHI:
    let cfgBad : CfgFunc := {
      entry := 0
      blocks := [
        ⟨0, [], [.constI64 1 10#64], .jmp 2 []⟩,
        ⟨1, [], [], .jmp 2 [⟨3, 1⟩]⟩,
        ⟨2, [3], [], .ret 3⟩
      ]
    }
    ¬ CfgWellFormed cfgBad ∧
    runCfg 10 cfg (fun _ => 0#64) ≠ runCfg 10 cfgBad (fun _ => 0#64) := by
  constructor
  · intro hWF
    have hPhi := hWF.phiEdgeWF ⟨0, [], [.constI64 1 10#64], .jmp 2 []⟩ (by simp)
    have hEq := hPhi ⟨2, [3], [], .ret 3⟩ (by decide)
    simp at hEq
  · decide

/-- Negative Control 3: Remapping `P → T → D` into a predecessor-indexed `PhiNode` when
    `P` ALREADY has a direct edge `P → D` with a *different* incoming value (`vP ≠ vT`,
    violating `conflictFree P T`) loses `vT` and returns the wrong incoming vreg!
    Proves `PhiNode.conflictFree P T` is strictly necessary. -/
theorem neg_ctrl_phi_remap_conflicting_direct_edge_breaks_soundness :
    let phi : PhiNode := ⟨10, [(0, 1), (1, 2)]⟩
    -- Predecessor P = 0 already has incoming vreg 1, while trampoline T = 1 supplies vreg 2:
    ¬ phi.conflictFree 0 1 ∧
    (phi.remapPred 0 1 false).lookup 0 ≠ phi.lookup 1 := by
  constructor
  · intro hCF
    have hEq : (1 : VReg) = 2 := hCF 1 2 (by decide) (by decide)
    cases hEq
  · decide

/-- Negative Control 4: Threading a short-circuit join block `J: bp; br_if bp, tb, fb`
    when `bp` is STILL LIVE (used inside `tb`, violating `SingleUseInJoin` / `uses(bp) == 1`)
    leaves `bp` uninitialized (`0`) in `tb` instead of `1` and returns the wrong result!
    Proves `SingleUseInJoin` is strictly necessary. -/
theorem neg_ctrl_phi_branch_live_bp_breaks_soundness :
    let cfg : CfgFunc := {
      entry := 0
      blocks := [
        ⟨0, [], [.constI64 1 1#64], .jmp 1 [⟨2, 1⟩]⟩,
        ⟨1, [2], [], .brIf 2 2 3⟩,
        ⟨2, [], [], .ret 2⟩,  -- BUG: `tb = 2` still reads `bp = 2`!
        ⟨3, [], [.constI64 3 99#64], .ret 3⟩
      ]
    }
    let cfgBad := threadPhiBranches cfg 1 2 2 3 (fun _ => none)
    runCfg 10 cfg (fun _ => 0#64) ≠ runCfg 10 cfgBad (fun _ => 0#64) := by
  decide

/-- Negative Control 5: Allowing a self-loop trampoline `T → T` (`D = T`, violating
    `D ≠ T`) means `resolveTrampolineChain` never escapes `T` and a naive collapse
    fails to eliminate the loop. Proves `D ≠ T` is strictly necessary. -/
theorem neg_ctrl_trampoline_self_loop_breaks_progress :
    let selfNext : BlockId → Option BlockId := fun b => if b == 1 then some 1 else none
    ∀ fuel : Nat, resolveTrampolineChain selfNext fuel 1 = 1 := by
  intro selfNext fuel
  induction fuel with
  | zero => rfl
  | succ f ih => simpa [resolveTrampolineChain, selfNext] using ih

/-- Negative Control 6: Collecting a correlated branch fact on a MULTI-PREDECESSOR join
    block (`preds(tb) > 1`, violating `gi(preds, tb, 0) == 1` in `ir_opt_corr_branch.zed`
    line 172) unsoundly folds a branch in `tb` when `tb` is entered from another predecessor
    where `cond` is false! -/
theorem neg_ctrl_corr_branch_multi_pred_fact_breaks_soundness :
    -- Block 0 branches on `r0`: if r0 != 0 -> block 1, else -> block 2.
    -- Block 1 sets `r1 = 1` and jumps to join block 3 (which has 2 preds: 1 and 2!).
    -- Block 2 sets `r1 = 0` and jumps to join block 3.
    -- Unsoundly folding `brIf r1 4 5` in block 3 to `jmp 4 []` breaks when `r0 = 0`!
    let cfg : CfgFunc := {
      entry := 0
      blocks := [
        ⟨0, [], [], .brIf 0 1 2⟩,
        ⟨1, [], [.constI64 1 1#64], .jmp 3 []⟩,
        ⟨2, [], [.constI64 1 0#64], .jmp 3 []⟩,
        ⟨3, [], [], .brIf 1 4 5⟩,
        ⟨4, [], [.constI64 2 100#64], .ret 2⟩,
        ⟨5, [], [.constI64 2 200#64], .ret 2⟩
      ]
    }
    let cfgBad := foldCorrBranchAt cfg 3 1 true
    runCfg 10 cfg (fun _ => 0#64) ≠ runCfg 10 cfgBad (fun _ => 0#64) := by
  decide

/-- Negative Control 7: Applying a branch fact from `domBlk` to a block `curBlk` that is
    NOT dominated by `domBlk` (violating `ir_dom_dominates(dom, db, cur_b)`) folds a live
    branch on a bypassing path and returns the wrong value! -/
theorem neg_ctrl_corr_branch_non_dominating_fact_breaks_soundness :
    -- Block 0 branches on `r0`: true -> block 1 (`r0 != 0`), false -> block 2 (bypasses 1).
    -- Block 1 jumps to block 2. So block 1 does NOT dominate block 2!
    let cfg : CfgFunc := {
      entry := 0
      blocks := [
        ⟨0, [], [], .brIf 0 1 2⟩,
        ⟨1, [], [], .jmp 2 []⟩,
        ⟨2, [], [], .brIf 0 3 4⟩,
        ⟨3, [], [.constI64 1 11#64], .ret 1⟩,
        ⟨4, [], [.constI64 1 22#64], .ret 1⟩
      ]
    }
    let cfgBad := foldCorrBranchAt cfg 2 0 true
    (¬ Dominates cfg 1 2) ∧
    runCfg 10 cfg (fun _ => 0#64) ≠ runCfg 10 cfgBad (fun _ => 0#64) := by
  intro cfg cfgBad
  constructor
  · intro hDom
    have hPath : CfgPath cfg 0 2 [0, 2] := by
      refine .cons ?_ (.single 2)
      exact ⟨⟨0, [], [], .brIf 0 1 2⟩, by decide, by simp [Term.succs]⟩
    have hIn := hDom [0, 2] hPath
    simp at hIn
  · decide

/-- Negative Control 8: Matching a swapped operand pair `(qa = fb, qb = fa)` WITHOUT
    applying `CC.swap` (testing `CC.implies fcc qcc` instead of `CC.implies fcc qcc.swap`)
    wrongly concludes `b < a` from `a < b`! Proves `swap_cc` is strictly necessary. -/
theorem neg_ctrl_corr_branch_missing_swap_cc_breaks_soundness :
    let x : Word64 := 3#64
    let y : Word64 := 7#64
    CC.slt.eval x y = true ∧
    CC.implies CC.slt CC.slt = true ∧
    CC.slt.eval y x = false ∧
    matchCmpFact 0 1 CC.slt 1 0 CC.slt = some false := by
  decide

/-- Negative Control 9: Narrowing a signed interval for unsigned `ult` (`CC[#b]`) WITHOUT
    checking `fk.toInt > 0` (when `fk = -1 = 0xFFFFFFFFFFFFFFFF`, unsigned `2^64 - 1`)
    would narrow `[INT64_MIN, INT64_MAX]` to `[0, -2]`, which is empty and fails to contain
    valid witness `x = 5` even though `5 <_u (2^64 - 1)` is `true`!
    Proves `fk > 0` in `ir_opt_corr_branch.zed` line 270 is strictly necessary. -/
theorem neg_ctrl_corr_branch_unsigned_neg_bound_breaks_soundness :
    let x : Word64 := 5#64
    let fk : Word64 := BitVec.ofInt 64 (-1)
    let badNarrow : SignedInterval := ⟨max SignedInterval.full.lo 0, min SignedInterval.full.hi (fk.toInt - 1)⟩
    CC.ult.eval x fk = true ∧
    ¬ badNarrow.contains x ∧
    (narrowInterval SignedInterval.full CC.ult fk).contains x := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hIn
    rcases hIn with ⟨hLo, hHi⟩
    have h1 : (5#64 : Word64).toInt = 5 := by decide
    have h2 : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
    simp only [SignedInterval.full, INT64_MIN, INT64_MAX, h1, h2] at hLo hHi
    omega
  · exact narrowInterval_sound SignedInterval.full CC.ult 5#64 (BitVec.ofInt 64 (-1))
      (SignedInterval.full_contains 5#64) (by decide)

/-- Negative Control 10: Ignoring the `@cryptosafe` guard and collapsing an empty
    trampoline block alters the dynamic `BranchTrace` (control-flow timing profile),
    violating constant-time preservation! Proves `if cfg.cryptosafe then cfg` is strictly
    necessary. -/
theorem neg_ctrl_cryptosafe_unskipped_alters_branch_trace :
    let cfgNormal : CfgFunc := {
      entry := 0
      cryptosafe := false
      blocks := [
        ⟨0, [], [.constI64 1 9#64], .jmp 1 []⟩,
        ⟨1, [], [], .jmp 2 []⟩,
        ⟨2, [], [], .ret 1⟩
      ]
    }
    let cfgCrypto : CfgFunc := { cfgNormal with cryptosafe := true }
    evalBranchTrace 10 cfgNormal ⟨0, fun _ => 0#64, []⟩ ≠
      evalBranchTrace 10 (bypassTrampoline cfgNormal 1 2) ⟨0, fun _ => 0#64, []⟩ ∧
    evalBranchTrace 10 cfgCrypto ⟨0, fun _ => 0#64, []⟩ =
      evalBranchTrace 10 (bypassTrampoline cfgCrypto 1 2) ⟨0, fun _ => 0#64, []⟩ := by
  decide

/-! ============================================================================
    Part 9: Kernel-Checked Positive Witnesses (`decide`)
    ============================================================================ -/

/-- Witness 9.1: Exhaustive check of `CC.invert`, `CC.swap`, and `CC.implies` algebraic laws
    across all 10 condition codes. -/
theorem witness_cc_algebra_exhaustive :
    let allCC : List CC := [.eq, .ne, .slt, .sle, .sgt, .sge, .ult, .ule, .ugt, .uge]
    allCC.all (fun c =>
      decide (c.invert.invert = c) &&
      decide (c.swap.swap = c) &&
      decide (c.invert.swap = c.swap.invert) &&
      CC.implies c c) = true := by
  decide

/-- Witness 9.2: Two-hop empty trampoline chain `0 → 1 → 2 → 3` collapses cleanly via
    `resolveTrampolineChain` and `applyOptPipeline`, preserving return value and trace. -/
theorem witness_trampoline_chain_collapse :
    let cfg : CfgFunc := {
      entry := 0
      blocks := [
        ⟨0, [], [.constI64 1 77#64, .effect 2 1 1], .jmp 1 []⟩,
        ⟨1, [], [], .jmp 2 []⟩,
        ⟨2, [], [], .jmp 3 []⟩,
        ⟨3, [], [], .ret 1⟩
      ]
    }
    let trampNext : BlockId → Option BlockId :=
      fun b => if b == 1 then some 2 else if b == 2 then some 3 else none
    let cfgOpt := applyOptPipeline cfg [.bypassTramp 2 3, .bypassTramp 1 3]
    resolveTrampolineChain trampNext 4 1 = 3 ∧
    runCfg 10 cfg (fun _ => 0#64) = .returned 77#64 [(1, 77#64)] ∧
    runCfg 10 cfgOpt (fun _ => 0#64) = .returned 77#64 [(1, 77#64)] := by
  decide

/-- Witness 9.3: Parallel PHI composition (`composePhiArgs`) and predecessor-indexed
    `PhiTable.remapPred` preserve exact parallel swap semantics and predecessor lookup. -/
theorem witness_phi_compose_and_remap :
    let argsPT : List PhiArg := [⟨10, 1⟩, ⟨11, 2⟩]
    let argsTD : List PhiArg := [⟨20, 11⟩, ⟨21, 10⟩]  -- parallel swap through T!
    let composed := composePhiArgs argsPT argsTD
    let initEnv : Env := fun r => if r == 1 then 111#64 else if r == 2 then 222#64 else 0#64
    let phiTbl : PhiTable := [⟨20, [(1, 11), (9, 5)]⟩]
    composed = [⟨20, 2⟩, ⟨21, 1⟩] ∧
    applyPhiArgs initEnv composed 20 = 222#64 ∧
    applyPhiArgs initEnv composed 21 = 111#64 ∧
    ((phiTbl.remapPred 0 1 false).head?.bind (fun p => p.lookup 0)) = some 11 ∧
    ((phiTbl.remapPred 0 1 false).head?.bind (fun p => p.lookup 1)) = none ∧
    ((phiTbl.remapPred 0 1 false).head?.bind (fun p => p.lookup 9)) = some 5 := by
  decide

/-- Witness 9.4: Short-circuit `threadPhiBranches` threads both a constant-`0` predecessor
    (`jmp 3 []`) and a dynamic predecessor (`brIf 5 2 3`) directly around join block `1`. -/
theorem witness_thread_phi_branches_short_circuit :
    let cfg : CfgFunc := {
      entry := 0
      blocks := [
        ⟨0, [], [.constI64 10 0#64], .brIf 4 20 21⟩,
        ⟨20, [], [], .jmp 1 [⟨2, 10⟩]⟩,   -- constant 0 -> folds to jmp 3 []
        ⟨21, [], [], .jmp 1 [⟨2, 5⟩]⟩,    -- dynamic vreg 5 -> threads to brIf 5 2 3
        ⟨1, [2], [], .brIf 2 2 3⟩,
        ⟨2, [], [.constI64 3 100#64], .ret 3⟩,
        ⟨3, [], [.constI64 3 200#64], .ret 3⟩
      ]
    }
    let constOf? : VReg → Option Word64 := fun v => if v == 10 then some 0#64 else none
    let cfgOpt := threadPhiBranches cfg 1 2 2 3 constOf?
    let envA : Env := fun r => if r == 4 then 1#64 else if r == 5 then 1#64 else 0#64
    let envB : Env := fun r => if r == 4 then 0#64 else if r == 5 then 1#64 else 0#64
    let envC : Env := fun r => if r == 4 then 0#64 else if r == 5 then 0#64 else 0#64
    runCfg 10 cfg envA = runCfg 10 cfgOpt envA ∧
    runCfg 10 cfg envB = runCfg 10 cfgOpt envB ∧
    runCfg 10 cfg envC = runCfg 10 cfgOpt envC := by
  decide

/-- Witness 9.5: Correlated-branch exact-pair implication (`a < b` => `b > a`, `a <= b`,
    `¬(a == b)`) and interval narrowing (`x >= 0 ∧ x < 10` => `x < 20` and `¬(x == 15)`). -/
theorem witness_corr_branch_exact_and_range_fold :
    let iv0 := SignedInterval.full
    let iv1 := narrowInterval iv0 .sge 0#64
    let iv2 := narrowInterval iv1 .slt 10#64
    matchCmpFact 0 1 .slt 1 0 .sgt = some true ∧
    matchCmpFact 0 1 .slt 0 1 .sle = some true ∧
    matchCmpFact 0 1 .slt 0 1 .eq = some false ∧
    evalIntervalCmp iv2 .slt 20#64 = some true ∧
    evalIntervalCmp iv2 .eq 15#64 = some false ∧
    evalIntervalCmp iv2 .ult 10#64 = some true := by
  decide

/-- Witness 9.6: `@cryptosafe` and `#secret` guards skip rewriting verbatim. -/
theorem witness_cryptosafe_and_secret_guards :
    let cfgSec : CfgFunc := {
      entry := 0
      cryptosafe := false
      secretVRegs := [7]
      blocks := [
        ⟨0, [], [], .brIf 7 1 2⟩,
        ⟨1, [], [.constI64 1 1#64], .ret 1⟩,
        ⟨2, [], [.constI64 1 0#64], .ret 1⟩
      ]
    }
    foldCorrBranchAt cfgSec 0 7 true = cfgSec := by
  decide

end ZedVerify.CfgJumpThreadPhiSound
