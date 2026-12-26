/-
  Wave w92 — Zero-Trust Lean 4 Formal Soundness Proof (`w92_lean_10_licm_dom_pure`)
  Repository: ZedPL/zedc
  Module: verify/lean/w92/LowZirLoopInvariantLicmSound.lean

  Soundness of Low-ZIR Loop-Invariant Code Motion (LICM):
  Formalizes hoisting pure, non-trapping, loop-invariant, SSA-dominant expressions
  from a natural loop body into its unique `IR_JMP` preheader in Low-ZIR SSA CFG form,
  matching `zed/selfhost/stage1_driver/ir_opt_v13_loop_licm_pure.zed` and
  `zed/selfhost/stage1_driver/ir_opt_licm_scalar.zed`.

  Contents:
    1. Low-ZIR SSA CFG syntax: registers, blocks, heap addresses, pure vs. trapping/impure
       operations (`Op`), taint-annotated instructions (`Inst`), terminators (`Term`),
       basic blocks (`Block`), and functions (`LowZirFunc`).
    2. Deterministic fuel-bounded operational semantics (`execInst`, `execInstList`,
       `execBlocks`, `execFunc`) with explicit heap state, observable I/O event traces,
       and trap outcomes (`.divByZero`, `.rcGuardFault`).
    3. CFG reachability (`CfgPath`), avoiding-reachability (`ReachableAvoiding`), and
       dominance (`Dominates`), with reflexivity, transitivity, entry dominance, and
       strict-dominance avoiding-path lemmas.
    4. LICM hoisting transformation (`hoistFunc`), fail-closed `@cryptosafe` / `#secret`
       taint gating (`licmGateOk`), and full structural/semantic preconditions
       (`ValidLicmHoist`).
    5. Core preservation theorems:
       - CFG edge & dominance invariance under hoisting (`hoistFunc_dominates_iff`,
         `hoistFunc_pre_dominates_uses`).
       - Three-mode lockstep simulation (`SimRel`, `hoistFunc_sim`) proving exact
         preservation of observable execution (`hoistFunc_preserves_observable`),
         return values, heap contents, trap behavior, and I/O traces across 0-trip loops,
         multi-trip loops, conditional loop branches, and outer-loop re-entries.
       - Multi-instruction cascading fixpoint LICM composition (`hoistChain_preserves_observable`).
       - Dynamic evaluation count reduction (`countInstExecs`) proving hoisted expressions
         execute once in the preheader rather than once per loop iteration.
    6. Non-vacuity instantiation (`w1_valid_licm_hoist`, `w1_preserves_observable_all_inputs`)
       plus concrete executable positive witnesses (`rfl`/`decide`) covering 0-trip, 1-trip,
       5-trip, and cascading fixpoint loops.
    7. Eight negative-control counterexample theorems (`rfl`/`decide`) proving that every
       precondition (loop-invariance, purity of I/O, purity of heap stores, non-trapping
       arithmetic, alias/clobber-free loads, SSA dominance of uses, branch dominance for
       trapping ops, and `@cryptosafe`/`#secret` gating) is strictly necessary.

  Pure core Lean 4 (zero external imports, zero `sorry`, zero `axiom`, zero `admit`,
  zero `unsafe`, zero `partial`, zero `native_decide`).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/LowZirLoopInvariantLicmSound.lean
-/

namespace ZedVerify.W92.LowZirLoopInvariantLicmSound

/-! ============================================================================
    Section 1: Low-ZIR SSA CFG Syntax, Purity Classification, and Taint Gating
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev RegId := Nat

/-- Basic block identifier in a Low-ZIR CFG. -/
abbrev BlockId := Nat

/-- Heap memory cell address. -/
abbrev Addr := Nat

/-- Scalar integer value domain. -/
abbrev Val := Int

/-- Register environment mapping SSA registers to values. -/
abbrev Env := RegId → Val

/-- Heap memory mapping addresses to values. -/
abbrev Heap := Addr → Val

/-- Observable I/O event log of `(channel, value)` pairs in chronological order. -/
abbrev Trace := List (Nat × Val)

/-- Functional register update. -/
def Env.set (env : Env) (r : RegId) (v : Val) : Env :=
  fun x => if x = r then v else env x

/-- Functional heap update. -/
def Heap.set (h : Heap) (a : Addr) (v : Val) : Heap :=
  fun x => if x = a then v else h x

theorem Env.set_eq (env : Env) (r : RegId) (v : Val) :
    Env.set env r v r = v := by
  simp [Env.set]

theorem Env.set_ne (env : Env) (r x : RegId) (v : Val) (h : x ≠ r) :
    Env.set env r v x = env x := by
  simp [Env.set, h]

theorem Env.set_self (env : Env) (r : RegId) :
    Env.set env r (env r) = env := by
  funext x
  unfold Env.set
  by_cases h : x = r
  · subst h; simp
  · simp [h]

/-- Low-ZIR operations covering pure ALU/select, trapping division, memory, I/O, and RC guards. -/
inductive Op where
  | const (v : Val) : Op
  | copy (src : RegId) : Op
  | add (a b : RegId) : Op
  | sub (a b : RegId) : Op
  | mul (a b : RegId) : Op
  | select (c t f : RegId) : Op
  | sdiv (a b : RegId) : Op
  | load (addr : Addr) : Op
  | store (addr : Addr) (v : RegId) : Op
  | ioEmit (ch : Nat) (v : RegId) : Op
  | rcGuard (r : RegId) : Op
  deriving DecidableEq, Repr

/-- Source registers read by an operation. -/
def opUses : Op → List RegId
  | .const _ => []
  | .copy s => [s]
  | .add a b => [a, b]
  | .sub a b => [a, b]
  | .mul a b => [a, b]
  | .select c t f => [c, t, f]
  | .sdiv a b => [a, b]
  | .load _ => []
  | .store _ v => [v]
  | .ioEmit _ v => [v]
  | .rcGuard r => [r]

/-- Decidable purity and non-trapping classification matching Low-ZIR LICM (`is_pure_int_op`). -/
def isPureNonTrapping : Op → Bool
  | .const _ => true
  | .copy _ => true
  | .add _ _ => true
  | .sub _ _ => true
  | .mul _ _ => true
  | .select _ _ _ => true
  | .sdiv _ _ => false
  | .load _ => false
  | .store _ _ => false
  | .ioEmit _ _ => false
  | .rcGuard _ => false

/-- Low-ZIR instruction with destination register, operation, and `#secret` taint bit. -/
structure Inst where
  dst : RegId
  op : Op
  secret : Bool := false
  deriving DecidableEq, Repr

/-- Basic block terminator. -/
inductive Term where
  | jmp (target : BlockId) : Term
  | br (cond : RegId) (tTarget fTarget : BlockId) : Term
  | ret (val : RegId) : Term
  deriving DecidableEq, Repr

/-- Registers read by a terminator. -/
def termUses : Term → List RegId
  | .jmp _ => []
  | .br c _ _ => [c]
  | .ret r => [r]

/-- Successor block IDs of a terminator. -/
def termSuccs : Term → List BlockId
  | .jmp t => [t]
  | .br _ t f => [t, f]
  | .ret _ => []

/-- Low-ZIR basic block. -/
structure Block where
  insts : List Inst
  term : Term
  deriving DecidableEq, Repr

/-- Low-ZIR function in CFG form with `@cryptosafe` attribute flag. -/
structure LowZirFunc where
  entry : BlockId
  blocks : BlockId → Block
  cryptoSafe : Bool := false

/-- Fail-closed security & purity gate for Low-ZIR LICM hoisting. -/
def licmGateOk (fn : LowZirFunc) (inst : Inst) : Bool :=
  (!fn.cryptoSafe) && (!inst.secret) && isPureNonTrapping inst.op

/-- Predicate asserting that some instruction in `insts` reads register `r`. -/
def instsUseReg (insts : List Inst) (r : RegId) : Prop :=
  ∃ i ∈ insts, r ∈ opUses i.op

/-- Predicate asserting that a basic block reads register `r` in any instruction or terminator. -/
def blockUsesReg (blk : Block) (r : RegId) : Prop :=
  instsUseReg blk.insts r ∨ r ∈ termUses blk.term

/-- Predicate asserting that no instruction in `insts` defines register `r`. -/
def instsNotDef (insts : List Inst) (r : RegId) : Prop :=
  ∀ i ∈ insts, i.dst ≠ r

/-- Predicate asserting that no instruction in `insts` defines any register in `rs`. -/
def instsPreserveRegs (insts : List Inst) (rs : List RegId) : Prop :=
  ∀ i ∈ insts, ∀ r ∈ rs, i.dst ≠ r

/-! ============================================================================
    Section 2: Deterministic Operational Semantics and Observable Outcomes
    ============================================================================ -/

/-- Dynamic machine state: SSA register map, heap, and chronological I/O trace. -/
structure State where
  env : Env
  heap : Heap
  trace : Trace

/-- Hardware/runtime trap classifications. -/
inductive TrapKind where
  | divByZero
  | rcGuardFault
  deriving DecidableEq, Repr

/-- Single-instruction or instruction-list execution outcome. -/
inductive StepOutcome where
  | cont (st : State)
  | trap (k : TrapKind) (trace : Trace)

/-- Full function execution outcome under bounded fuel. -/
inductive ExecResult where
  | halted (retVal : Val) (heap : Heap) (trace : Trace)
  | trapped (k : TrapKind) (trace : Trace)
  | outOfFuel (pc : BlockId) (st : State)

/-- Externally observable projection of an execution result (decidable equality). -/
inductive Observable where
  | halted (retVal : Val) (trace : Trace)
  | trapped (k : TrapKind) (trace : Trace)
  | diverged (trace : Trace)
  deriving DecidableEq, Repr

/-- Project an `ExecResult` to its externally observable behavior. -/
def observeResult : ExecResult → Observable
  | .halted v _ tr => .halted v tr
  | .trapped k tr => .trapped k tr
  | .outOfFuel _ st => .diverged st.trace

/-- Total evaluation of pure non-trapping operations. -/
def evalPureOp (op : Op) (env : Env) : Val :=
  match op with
  | .const v => v
  | .copy s => env s
  | .add a b => env a + env b
  | .sub a b => env a - env b
  | .mul a b => env a * env b
  | .select c t f => if env c != 0 then env t else env f
  | _ => 0

/-- Execute a single Low-ZIR instruction. -/
def execInst (inst : Inst) (st : State) : StepOutcome :=
  match inst.op with
  | .const v => .cont { st with env := Env.set st.env inst.dst v }
  | .copy s => .cont { st with env := Env.set st.env inst.dst (st.env s) }
  | .add a b => .cont { st with env := Env.set st.env inst.dst (st.env a + st.env b) }
  | .sub a b => .cont { st with env := Env.set st.env inst.dst (st.env a - st.env b) }
  | .mul a b => .cont { st with env := Env.set st.env inst.dst (st.env a * st.env b) }
  | .select c t f =>
      let v := if st.env c != 0 then st.env t else st.env f
      .cont { st with env := Env.set st.env inst.dst v }
  | .sdiv a b =>
      if st.env b == 0 then
        .trap .divByZero st.trace
      else
        .cont { st with env := Env.set st.env inst.dst (Int.tdiv (st.env a) (st.env b)) }
  | .load addr =>
      .cont { st with env := Env.set st.env inst.dst (st.heap addr) }
  | .store addr v =>
      .cont { st with heap := Heap.set st.heap addr (st.env v) }
  | .ioEmit ch v =>
      .cont { st with trace := st.trace ++ [(ch, st.env v)] }
  | .rcGuard r =>
      if st.env r < 0 then
        .trap .rcGuardFault st.trace
      else
        .cont st

/-- Execute a list of instructions sequentially. -/
def execInstList : List Inst → State → StepOutcome
  | [], st => .cont st
  | i :: is, st =>
      match execInst i st with
      | .trap k tr => .trap k tr
      | .cont st' => execInstList is st'

/-- Execute blocks of `fn` starting at `pc` for at most `fuel` block transitions. -/
def execBlocks (fn : LowZirFunc) : Nat → BlockId → State → ExecResult
  | 0, pc, st => .outOfFuel pc st
  | fuel + 1, pc, st =>
      let blk := fn.blocks pc
      match execInstList blk.insts st with
      | .trap k tr => .trapped k tr
      | .cont st' =>
          match blk.term with
          | .jmp target => execBlocks fn fuel target st'
          | .br cond tTarget fTarget =>
              let nxt := if st'.env cond != 0 then tTarget else fTarget
              execBlocks fn fuel nxt st'
          | .ret r => .halted (st'.env r) st'.heap st'.trace

/-- Execute a Low-ZIR function from its entry block. -/
def execFunc (fn : LowZirFunc) (fuel : Nat) (init : State) : ExecResult :=
  execBlocks fn fuel fn.entry init

/-! ============================================================================
    Section 3: Fundamental Lemmas on Instruction Execution and Pure Operations
    ============================================================================ -/

theorem evalPureOp_congr {op : Op} {env1 env2 : Env}
    (h : ∀ r ∈ opUses op, env1 r = env2 r) :
    evalPureOp op env1 = evalPureOp op env2 := by
  cases op with
  | const v => rfl
  | copy s =>
      simp only [evalPureOp]
      exact h s (by simp [opUses])
  | add a b =>
      simp only [evalPureOp]
      rw [h a (by simp [opUses]), h b (by simp [opUses])]
  | sub a b =>
      simp only [evalPureOp]
      rw [h a (by simp [opUses]), h b (by simp [opUses])]
  | mul a b =>
      simp only [evalPureOp]
      rw [h a (by simp [opUses]), h b (by simp [opUses])]
  | select c t f =>
      simp only [evalPureOp]
      rw [h c (by simp [opUses]), h t (by simp [opUses]), h f (by simp [opUses])]
  | sdiv _ _ => rfl
  | load _ => rfl
  | store _ _ => rfl
  | ioEmit _ _ => rfl
  | rcGuard _ => rfl

theorem execInst_pure (inst : Inst) (st : State)
    (hpure : isPureNonTrapping inst.op = true) :
    execInst inst st = .cont { st with env := Env.set st.env inst.dst (evalPureOp inst.op st.env) } := by
  cases h : inst.op <;> simp [h, isPureNonTrapping] at hpure
  all_goals simp [execInst, evalPureOp, h]

theorem execInstList_append (xs ys : List Inst) (st : State) :
    execInstList (xs ++ ys) st =
      match execInstList xs st with
      | .trap k tr => .trap k tr
      | .cont st' => execInstList ys st' := by
  induction xs generalizing st with
  | nil => simp [execInstList]
  | cons x xs ih =>
      simp only [List.cons_append, execInstList]
      cases execInst x st with
      | trap k tr => rfl
      | cont st' => exact ih st'

theorem execInst_preserves_non_dst (i : Inst) (st st' : State) (r : RegId)
    (hstep : execInst i st = .cont st') (hne : r ≠ i.dst) :
    st'.env r = st.env r := by
  cases h : i.op <;> simp [execInst, h] at hstep
  · subst hstep; exact Env.set_ne st.env i.dst r _ hne
  · subst hstep; exact Env.set_ne st.env i.dst r _ hne
  · subst hstep; exact Env.set_ne st.env i.dst r _ hne
  · subst hstep; exact Env.set_ne st.env i.dst r _ hne
  · subst hstep; exact Env.set_ne st.env i.dst r _ hne
  · subst hstep; exact Env.set_ne st.env i.dst r _ hne
  · split at hstep
    · cases hstep
    · cases hstep; exact Env.set_ne st.env i.dst r _ hne
  · subst hstep; exact Env.set_ne st.env i.dst r _ hne
  · subst hstep; rfl
  · subst hstep; rfl
  · split at hstep
    · cases hstep
    · cases hstep; rfl

theorem execInstList_preserves_reg (xs : List Inst) (st st' : State) (r : RegId)
    (hstep : execInstList xs st = .cont st') (hnotdef : instsNotDef xs r) :
    st'.env r = st.env r := by
  induction xs generalizing st with
  | nil =>
      simp [execInstList] at hstep
      subst hstep; rfl
  | cons x xs ih =>
      simp only [execInstList] at hstep
      cases hx : execInst x st with
      | trap k tr => simp [hx] at hstep
      | cont stMid =>
          simp [hx] at hstep
          have hne : r ≠ x.dst := fun heq => hnotdef x (by simp) heq.symm
          have h1 : stMid.env r = st.env r := execInst_preserves_non_dst x st stMid r hx hne
          have h2 : st'.env r = stMid.env r :=
            ih stMid hstep (fun i hi => hnotdef i (by simp [hi]))
          exact h2.trans h1

theorem execInstList_preserves_evalPure (xs : List Inst) (op : Op) (st st' : State)
    (hstep : execInstList xs st = .cont st')
    (hpres : instsPreserveRegs xs (opUses op)) :
    evalPureOp op st'.env = evalPureOp op st.env := by
  apply evalPureOp_congr
  intro r hr
  exact execInstList_preserves_reg xs st st' r hstep (fun i hi => hpres i hi r hr)

/-- Agreement on all registers except `skip`, plus exact heap and trace equality. -/
def StateAgreeExcept (skip : RegId) (st1 st2 : State) : Prop :=
  st1.heap = st2.heap ∧ st1.trace = st2.trace ∧ ∀ r, r ≠ skip → st1.env r = st2.env r

theorem execInst_agree_except (i : Inst) (skip : RegId) (st1 st2 : State)
    (hagree : StateAgreeExcept skip st1 st2)
    (hnoUse : skip ∉ opUses i.op) :
    match execInst i st1, execInst i st2 with
    | .trap k1 tr1, .trap k2 tr2 => k1 = k2 ∧ tr1 = tr2
    | .cont st1', .cont st2' => StateAgreeExcept skip st1' st2'
    | _, _ => False := by
  rcases hagree with ⟨hheap, htrace, henv⟩
  have hreg : ∀ r ∈ opUses i.op, st1.env r = st2.env r := by
    intro r hr
    apply henv r
    intro heq
    subst heq
    exact hnoUse hr
  cases hop : i.op with
  | const v =>
      simp only [execInst, hop]
      refine ⟨hheap, htrace, ?_⟩
      intro r hr
      by_cases hd : r = i.dst
      · subst hd; simp [Env.set]
      · simp [Env.set, hd, henv r hr]
  | copy s =>
      have hs : st1.env s = st2.env s := hreg s (by simp [opUses, hop])
      simp only [execInst, hop, hs]
      refine ⟨hheap, htrace, ?_⟩
      intro r hr
      by_cases hd : r = i.dst
      · subst hd; simp [Env.set]
      · simp [Env.set, hd, henv r hr]
  | add a b =>
      have ha : st1.env a = st2.env a := hreg a (by simp [opUses, hop])
      have hb : st1.env b = st2.env b := hreg b (by simp [opUses, hop])
      simp only [execInst, hop, ha, hb]
      refine ⟨hheap, htrace, ?_⟩
      intro r hr
      by_cases hd : r = i.dst
      · subst hd; simp [Env.set]
      · simp [Env.set, hd, henv r hr]
  | sub a b =>
      have ha : st1.env a = st2.env a := hreg a (by simp [opUses, hop])
      have hb : st1.env b = st2.env b := hreg b (by simp [opUses, hop])
      simp only [execInst, hop, ha, hb]
      refine ⟨hheap, htrace, ?_⟩
      intro r hr
      by_cases hd : r = i.dst
      · subst hd; simp [Env.set]
      · simp [Env.set, hd, henv r hr]
  | mul a b =>
      have ha : st1.env a = st2.env a := hreg a (by simp [opUses, hop])
      have hb : st1.env b = st2.env b := hreg b (by simp [opUses, hop])
      simp only [execInst, hop, ha, hb]
      refine ⟨hheap, htrace, ?_⟩
      intro r hr
      by_cases hd : r = i.dst
      · subst hd; simp [Env.set]
      · simp [Env.set, hd, henv r hr]
  | select c t f =>
      have hc : st1.env c = st2.env c := hreg c (by simp [opUses, hop])
      have ht : st1.env t = st2.env t := hreg t (by simp [opUses, hop])
      have hf : st1.env f = st2.env f := hreg f (by simp [opUses, hop])
      simp only [execInst, hop, hc, ht, hf]
      refine ⟨hheap, htrace, ?_⟩
      intro r hr
      by_cases hd : r = i.dst
      · subst hd; simp [Env.set]
      · simp [Env.set, hd, henv r hr]
  | sdiv a b =>
      have ha : st1.env a = st2.env a := hreg a (by simp [opUses, hop])
      have hb : st1.env b = st2.env b := hreg b (by simp [opUses, hop])
      simp only [execInst, hop, ha, hb, htrace]
      by_cases hdiv : (st2.env b == 0) = true
      · simp [hdiv]
      · simp only [hdiv]
        refine ⟨hheap, rfl, ?_⟩
        intro r hr
        by_cases hd : r = i.dst
        · subst hd; simp [Env.set]
        · simp [Env.set, hd, henv r hr]
  | load addr =>
      simp only [execInst, hop, hheap]
      refine ⟨rfl, htrace, ?_⟩
      intro r hr
      by_cases hd : r = i.dst
      · subst hd; simp [Env.set]
      · simp [Env.set, hd, henv r hr]
  | store addr v =>
      have hv : st1.env v = st2.env v := hreg v (by simp [opUses, hop])
      simp only [execInst, hop, hv, hheap]
      exact ⟨rfl, htrace, henv⟩
  | ioEmit ch v =>
      have hv : st1.env v = st2.env v := hreg v (by simp [opUses, hop])
      simp only [execInst, hop, hv, htrace]
      exact ⟨hheap, rfl, henv⟩
  | rcGuard r =>
      have hr0 : st1.env r = st2.env r := hreg r (by simp [opUses, hop])
      simp only [execInst, hop, hr0, htrace]
      by_cases hneg : st2.env r < 0
      · simp [hneg]
      · simp only [hneg, ite_false]
        exact ⟨hheap, htrace, henv⟩

theorem execInstList_agree_except (xs : List Inst) (skip : RegId) (st1 st2 : State)
    (hagree : StateAgreeExcept skip st1 st2)
    (hnoUse : ¬ instsUseReg xs skip) :
    match execInstList xs st1, execInstList xs st2 with
    | .trap k1 tr1, .trap k2 tr2 => k1 = k2 ∧ tr1 = tr2
    | .cont st1', .cont st2' => StateAgreeExcept skip st1' st2'
    | _, _ => False := by
  induction xs generalizing st1 st2 with
  | nil =>
      simp only [execInstList]
      exact hagree
  | cons x xs ih =>
      simp only [execInstList]
      have hxNoUse : skip ∉ opUses x.op := fun h => hnoUse ⟨x, by simp, h⟩
      have hxsNoUse : ¬ instsUseReg xs skip := fun ⟨i, hi, h⟩ => hnoUse ⟨i, by simp [hi], h⟩
      have hstep := execInst_agree_except x skip st1 st2 hagree hxNoUse
      cases h1 : execInst x st1 <;> cases h2 : execInst x st2 <;> simp [h1, h2] at hstep
      · exact ih _ _ hstep hxsNoUse
      · exact hstep

/-! ============================================================================
    Section 4: CFG Edges, Paths, Reachability Avoiding a Block, and Dominance
    ============================================================================ -/

/-- Directed CFG edge from `u` to `v`. -/
def Edge (fn : LowZirFunc) (u v : BlockId) : Prop :=
  v ∈ termSuccs (fn.blocks u).term

/-- Inductive CFG path from `u` to `v` recording visited blocks (inclusive of endpoints). -/
inductive CfgPath (fn : LowZirFunc) : BlockId → BlockId → List BlockId → Prop where
  | single (u : BlockId) : CfgPath fn u u [u]
  | step {u v w : BlockId} {p : List BlockId} :
      Edge fn u v → CfgPath fn v w p → CfgPath fn u w (u :: p)

/-- Reachability from `src` to `dst`. -/
def Reachable (fn : LowZirFunc) (src dst : BlockId) : Prop :=
  ∃ p, CfgPath fn src dst p

/-- Reachability from `src` to `dst` along a path that never visits `avoid`. -/
def ReachableAvoiding (fn : LowZirFunc) (src dst avoid : BlockId) : Prop :=
  ∃ p, CfgPath fn src dst p ∧ avoid ∉ p

/-- Standard CFG dominance: every path from `fn.entry` to `u` contains `d`. -/
def Dominates (fn : LowZirFunc) (d u : BlockId) : Prop :=
  ∀ p, CfgPath fn fn.entry u p → d ∈ p

theorem cfgPath_mem_start {fn : LowZirFunc} {u v : BlockId} {p : List BlockId}
    (hp : CfgPath fn u v p) : u ∈ p := by
  cases hp <;> simp

theorem cfgPath_mem_end {fn : LowZirFunc} {u v : BlockId} {p : List BlockId}
    (hp : CfgPath fn u v p) : v ∈ p := by
  induction hp with
  | single u => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem cfgPath_snoc {fn : LowZirFunc} {u v w : BlockId} {p : List BlockId}
    (hp : CfgPath fn u v p) (he : Edge fn v w) :
    CfgPath fn u w (p ++ [w]) := by
  induction hp with
  | single u => exact CfgPath.step he (CfgPath.single w)
  | step he' _ ih => exact CfgPath.step he' (ih he)

theorem cfgPath_split {fn : LowZirFunc} {u v mid : BlockId} {p : List BlockId}
    (hp : CfgPath fn u v p) (hmem : mid ∈ p) :
    ∃ p1, CfgPath fn u mid p1 ∧ ∀ x ∈ p1, x ∈ p := by
  induction hp with
  | single w =>
      simp at hmem
      cases hmem
      exact ⟨[mid], CfgPath.single mid, fun x hx => hx⟩
  | @step a b c p' he hp' ih =>
      by_cases hEq : mid = a
      · subst hEq
        exact ⟨[mid], CfgPath.single mid, fun x hx => by simp at hx; subst hx; simp⟩
      · simp [hEq] at hmem
        rcases ih hmem with ⟨p1, hp1, hsub⟩
        exact ⟨a :: p1, CfgPath.step he hp1, fun x hx => by
          simp at hx
          rcases hx with rfl | hx
          · simp
          · exact List.mem_cons_of_mem _ (hsub x hx)⟩

theorem dominates_refl (fn : LowZirFunc) (b : BlockId) : Dominates fn b b := by
  intro p hp
  exact cfgPath_mem_end hp

theorem dominates_entry (fn : LowZirFunc) (b : BlockId) : Dominates fn fn.entry b := by
  intro p hp
  exact cfgPath_mem_start hp

theorem dominates_trans (fn : LowZirFunc) {a b c : BlockId}
    (hab : Dominates fn a b) (hbc : Dominates fn b c) : Dominates fn a c := by
  intro p hp
  have hb : b ∈ p := hbc p hp
  rcases cfgPath_split hp hb with ⟨p1, hp1, hsub⟩
  exact hsub a (hab p1 hp1)

theorem reachableAvoiding_step {fn : LowZirFunc} {src u v avoid : BlockId}
    (hreach : ReachableAvoiding fn src u avoid)
    (he : Edge fn u v) (hne : v ≠ avoid) :
    ReachableAvoiding fn src v avoid := by
  rcases hreach with ⟨p, hp, hnotmem⟩
  refine ⟨p ++ [v], cfgPath_snoc hp he, ?_⟩
  intro hmem
  simp at hmem
  rcases hmem with h1 | h2
  · exact hnotmem h1
  · exact hne h2.symm

theorem reachableAvoiding_not_dom {fn : LowZirFunc} {u avoid : BlockId}
    (hreach : ReachableAvoiding fn fn.entry u avoid) :
    ¬ Dominates fn avoid u := by
  intro hdom
  rcases hreach with ⟨p, hp, hnotmem⟩
  exact hnotmem (hdom p hp)

/-- Helper: if `CfgPath fn u v p` and `mid ∈ p` with `mid ≠ v`, we can split strictly shorter. -/
theorem cfgPath_split_strict {fn : LowZirFunc} {u v mid : BlockId} {p : List BlockId}
    (hp : CfgPath fn u v p) (hmem : mid ∈ p) (hne : mid ≠ v) :
    ∃ p1, CfgPath fn u mid p1 ∧ p1.length < p.length ∧ ∀ x ∈ p1, x ∈ p := by
  induction hp with
  | single w =>
      simp at hmem
      exact absurd hmem hne
  | @step a b c p' he hp' ih =>
      by_cases hEq : mid = a
      · subst hEq
        refine ⟨[mid], CfgPath.single mid, ?_, fun x hx => by simp at hx; subst hx; simp⟩
        have hpos : 0 < p'.length := by
          cases hp' <;> simp
        simp [hpos]
      · simp [hEq] at hmem
        rcases ih hmem hne with ⟨p1, hp1, hlen, hsub⟩
        refine ⟨a :: p1, CfgPath.step he hp1, ?_, fun x hx => by
          simp at hx
          rcases hx with rfl | hx
          · simp
          · exact List.mem_cons_of_mem _ (hsub x hx)⟩
        simp [hlen]

/-- Strict dominance + reachability implies the dominator is reachable while avoiding the dominated block. -/
theorem strict_dom_reachableAvoiding {fn : LowZirFunc} {d u : BlockId}
    (hreach : Reachable fn fn.entry d)
    (hdom : Dominates fn d u)
    (hne : d ≠ u) :
    ReachableAvoiding fn fn.entry d u := by
  suffices ∀ n, ∀ p, CfgPath fn fn.entry d p → p.length ≤ n → ReachableAvoiding fn fn.entry d u by
    rcases hreach with ⟨p, hp⟩
    exact this p.length p hp (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro p hp hlen
      cases hp <;> simp at hlen
  | succ k ih =>
      intro p hp hlen
      by_cases hu : u ∈ p
      · rcases cfgPath_split_strict hp hu hne.symm with ⟨p1, hp1, hlt1, _⟩
        have hd1 : d ∈ p1 := hdom p1 hp1
        rcases cfgPath_split_strict hp1 hd1 hne with ⟨p2, hp2, hlt2, _⟩
        have hlt : p2.length < p.length := Nat.lt_trans hlt2 hlt1
        have hle : p2.length ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)
        exact ih p2 hp2 hle
      · exact ⟨p, hp, hu⟩

/-! ============================================================================
    Section 5: Low-ZIR LICM Hoisting Transformation and Preconditions
    ============================================================================ -/

/-- Hoist instruction `cand` from `srcBlk` (split as `before ++ [cand] ++ after`)
    to the end of the preheader `pre`. All block terminators are unchanged. -/
def hoistFunc (fn : LowZirFunc) (pre srcBlk : BlockId)
    (before : List Inst) (cand : Inst) (after : List Inst) : LowZirFunc :=
  { entry := fn.entry
    cryptoSafe := fn.cryptoSafe
    blocks := fun b =>
      if b = pre then
        { insts := (fn.blocks pre).insts ++ [cand], term := (fn.blocks pre).term }
      else if b = srcBlk then
        { insts := before ++ after, term := (fn.blocks srcBlk).term }
      else
        fn.blocks b }

theorem hoistFunc_blocks_pre (fn : LowZirFunc) (pre srcBlk : BlockId)
    (before : List Inst) (cand : Inst) (after : List Inst) :
    (hoistFunc fn pre srcBlk before cand after).blocks pre =
      { insts := (fn.blocks pre).insts ++ [cand], term := (fn.blocks pre).term } := by
  simp [hoistFunc]

theorem hoistFunc_blocks_src (fn : LowZirFunc) (pre srcBlk : BlockId)
    (before : List Inst) (cand : Inst) (after : List Inst) (hne : srcBlk ≠ pre) :
    (hoistFunc fn pre srcBlk before cand after).blocks srcBlk =
      { insts := before ++ after, term := (fn.blocks srcBlk).term } := by
  simp [hoistFunc, hne]

theorem hoistFunc_blocks_other (fn : LowZirFunc) (pre srcBlk : BlockId)
    (before : List Inst) (cand : Inst) (after : List Inst) {b : BlockId}
    (h1 : b ≠ pre) (h2 : b ≠ srcBlk) :
    (hoistFunc fn pre srcBlk before cand after).blocks b = fn.blocks b := by
  simp [hoistFunc, h1, h2]

/-- Complete soundness precondition bundle for hoisting `cand` from `srcBlk ∈ L` to `pre`. -/
structure ValidLicmHoist (fn : LowZirFunc) (L : BlockId → Bool)
    (pre hdr srcBlk : BlockId) (before : List Inst) (cand : Inst) (after : List Inst) : Prop where
  /-- Fail-closed `@cryptosafe`, `#secret`, and purity/non-trapping gate. -/
  gateOk : licmGateOk fn cand = true
  /-- Entry block is outside the natural loop. -/
  entryOutside : L fn.entry = false
  /-- Preheader is outside the natural loop. -/
  preOutside : L pre = false
  /-- Header is inside the natural loop. -/
  hdrInside : L hdr = true
  /-- Source block is inside the natural loop. -/
  srcInside : L srcBlk = true
  /-- Preheader unconditionally jumps to the loop header (`IR_JMP`). -/
  preTerm : (fn.blocks pre).term = .jmp hdr
  /-- Natural loop single-entry condition: every edge entering `L` from outside is `pre → hdr`. -/
  singleEntry : ∀ u v, Edge fn u v → L u = false → L v = true → u = pre ∧ v = hdr
  /-- Preheader is reachable from entry without first visiting `srcBlk`. -/
  preReachAvoiding : ReachableAvoiding fn fn.entry pre srcBlk
  /-- Exact instruction list decomposition of `srcBlk`. -/
  srcInsts : (fn.blocks srcBlk).insts = before ++ [cand] ++ after
  /-- Loop-invariance: no instruction in any block of `L` writes any operand of `cand`. -/
  operandsInvariant : ∀ b, L b = true → instsPreserveRegs (fn.blocks b).insts (opUses cand.op)
  /-- SSA uniqueness: `cand.dst` is not defined by any other instruction in `L`. -/
  dstUniqueOther : ∀ b, L b = true → b ≠ srcBlk → instsNotDef (fn.blocks b).insts cand.dst
  /-- SSA uniqueness inside `srcBlk`: `before` does not define `cand.dst`. -/
  dstUniqueBefore : instsNotDef before cand.dst
  /-- SSA uniqueness inside `srcBlk`: `after` does not define `cand.dst`. -/
  dstUniqueAfter : instsNotDef after cand.dst
  /-- SSA dominance: `srcBlk` dominates every block that reads `cand.dst`. -/
  srcDomUses : ∀ b, blockUsesReg (fn.blocks b) cand.dst → Dominates fn srcBlk b
  /-- Intra-block SSA order: `before` in `srcBlk` does not read `cand.dst`. -/
  beforeNoUseDst : ¬ instsUseReg before cand.dst

theorem validLicmHoist_pure {fn L pre hdr srcBlk before cand after}
    (hv : ValidLicmHoist fn L pre hdr srcBlk before cand after) :
    isPureNonTrapping cand.op = true := by
  have h := hv.gateOk
  unfold licmGateOk at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem validLicmHoist_pre_ne_src {fn L pre hdr srcBlk before cand after}
    (hv : ValidLicmHoist fn L pre hdr srcBlk before cand after) :
    pre ≠ srcBlk := by
  intro heq
  have h1 : L pre = false := hv.preOutside
  have h2 : L srcBlk = true := hv.srcInside
  rw [heq] at h1
  rw [h1] at h2
  cases h2

theorem validLicmHoist_dst_not_in_uses {fn L pre hdr srcBlk before cand after}
    (hv : ValidLicmHoist fn L pre hdr srcBlk before cand after) :
    cand.dst ∉ opUses cand.op := by
  intro hmem
  have hinv := hv.operandsInvariant srcBlk hv.srcInside
  have hcandMem : cand ∈ (fn.blocks srcBlk).insts := by
    rw [hv.srcInsts]
    simp
  exact hinv cand hcandMem cand.dst hmem rfl

/-! ============================================================================
    Section 6: CFG & Dominance Preservation Under Hoisting
    ============================================================================ -/

theorem hoistFunc_term (fn : LowZirFunc) (pre srcBlk : BlockId)
    (before : List Inst) (cand : Inst) (after : List Inst) (b : BlockId) :
    ((hoistFunc fn pre srcBlk before cand after).blocks b).term = (fn.blocks b).term := by
  unfold hoistFunc
  by_cases h1 : b = pre
  · subst h1; simp
  · by_cases h2 : b = srcBlk
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem hoistFunc_edge_iff (fn : LowZirFunc) (pre srcBlk : BlockId)
    (before : List Inst) (cand : Inst) (after : List Inst) (u v : BlockId) :
    Edge (hoistFunc fn pre srcBlk before cand after) u v ↔ Edge fn u v := by
  simp [Edge, hoistFunc_term]

theorem hoistFunc_cfgPath_iff (fn : LowZirFunc) (pre srcBlk : BlockId)
    (before : List Inst) (cand : Inst) (after : List Inst)
    (u v : BlockId) (p : List BlockId) :
    CfgPath (hoistFunc fn pre srcBlk before cand after) u v p ↔ CfgPath fn u v p := by
  constructor
  · intro hp
    induction hp with
    | single w => exact CfgPath.single w
    | step he _ ih =>
        exact CfgPath.step ((hoistFunc_edge_iff fn pre srcBlk before cand after _ _).mp he) ih
  · intro hp
    induction hp with
    | single w => exact CfgPath.single w
    | step he _ ih =>
        exact CfgPath.step ((hoistFunc_edge_iff fn pre srcBlk before cand after _ _).mpr he) ih

/-- LICM hoisting preserves the entire CFG dominance relation identically. -/
theorem hoistFunc_dominates_iff (fn : LowZirFunc) (pre srcBlk : BlockId)
    (before : List Inst) (cand : Inst) (after : List Inst) (d u : BlockId) :
    Dominates (hoistFunc fn pre srcBlk before cand after) d u ↔ Dominates fn d u := by
  unfold Dominates
  have hentry : (hoistFunc fn pre srcBlk before cand after).entry = fn.entry := rfl
  rw [hentry]
  constructor
  · intro h p hp
    exact h p ((hoistFunc_cfgPath_iff fn pre srcBlk before cand after fn.entry u p).mpr hp)
  · intro h p hp
    exact h p ((hoistFunc_cfgPath_iff fn pre srcBlk before cand after fn.entry u p).mp hp)

/-- In any natural loop with single entry `pre → hdr`, `pre` dominates every block inside `L`. -/
theorem singleEntry_pre_dominates_loop {fn : LowZirFunc} {L : BlockId → Bool}
    {pre hdr : BlockId}
    (hEntryOut : L fn.entry = false)
    (hSingle : ∀ u v, Edge fn u v → L u = false → L v = true → u = pre ∧ v = hdr)
    {b : BlockId} (hb : L b = true) :
    Dominates fn pre b := by
  intro p hp
  suffices ∀ {u v : BlockId} {q : List BlockId},
      CfgPath fn u v q → L u = false → L v = true → pre ∈ q by
    exact this hp hEntryOut hb
  intro u v q hq
  induction hq with
  | single w =>
      intro h0 h1
      rw [h0] at h1
      cases h1
  | @step x y z q' he hq' ih =>
      intro hx hz
      cases hy : L y with
      | true =>
          have hEq := (hSingle x y he hx hy).1
          subst hEq
          simp
      | false =>
          exact List.mem_cons_of_mem x (ih hy hz)

/-- Hoisting preserves SSA dominance: `pre` dominates every block that uses `cand.dst`
    in the hoisted CFG. -/
theorem hoistFunc_pre_dominates_uses {fn L pre hdr srcBlk before cand after}
    (hv : ValidLicmHoist fn L pre hdr srcBlk before cand after)
    (u : BlockId) (huse : blockUsesReg (fn.blocks u) cand.dst) :
    Dominates (hoistFunc fn pre srcBlk before cand after) pre u := by
  rw [hoistFunc_dominates_iff]
  have hPreDomSrc : Dominates fn pre srcBlk :=
    singleEntry_pre_dominates_loop hv.entryOutside hv.singleEntry hv.srcInside
  have hSrcDomU : Dominates fn srcBlk u := hv.srcDomUses u huse
  exact dominates_trans fn hPreDomSrc hSrcDomU

/-! ============================================================================
    Section 7: Three-Mode Lockstep Simulation and Observable Execution Soundness
    ============================================================================ -/

/-- Three-mode lockstep simulation relation between original `fn` and hoisted `fn'`. -/
inductive SimRel (fn : LowZirFunc) (L : BlockId → Bool)
    (srcBlk : BlockId) (cand : Inst) : BlockId → State → State → Prop where
  /-- Exact state equality; if inside `L`, `cand.dst` holds the invariant expression value. -/
  | synced {pc : BlockId} {st : State}
      (hCache : L pc = true → st.env cand.dst = evalPureOp cand.op st.env) :
      SimRel fn L srcBlk cand pc st st
  /-- Inside `L` after executing `pre` in `fn'` (so `cand.dst` is cached in `st2`),
      before executing `srcBlk` in `fn`. -/
  | hoistedInLoop {pc : BlockId} {st1 st2 : State}
      (hIn : L pc = true)
      (hAgree : StateAgreeExcept cand.dst st1 st2)
      (hCache : st2.env cand.dst = evalPureOp cand.op st1.env)
      (hAvoid : pc ≠ srcBlk → ReachableAvoiding fn fn.entry pc srcBlk) :
      SimRel fn L srcBlk cand pc st1 st2
  /-- Exited `L` without passing through `srcBlk`; `cand.dst` is unreachable/dead
      because `srcBlk` dominates all uses of `cand.dst`. -/
  | hoistedOutside {pc : BlockId} {st1 st2 : State}
      (hOut : L pc = false)
      (hAgree : StateAgreeExcept cand.dst st1 st2)
      (hAvoid : ReachableAvoiding fn fn.entry pc srcBlk) :
      SimRel fn L srcBlk cand pc st1 st2

/-- Result equivalence relation: exact agreement on return value, heap, trap, and I/O trace. -/
def ResultEquiv (r1 r2 : ExecResult) : Prop :=
  match r1, r2 with
  | .halted v1 h1 tr1, .halted v2 h2 tr2 => v1 = v2 ∧ h1 = h2 ∧ tr1 = tr2
  | .trapped k1 tr1, .trapped k2 tr2 => k1 = k2 ∧ tr1 = tr2
  | .outOfFuel pc1 st1, .outOfFuel pc2 st2 =>
      pc1 = pc2 ∧ st1.heap = st2.heap ∧ st1.trace = st2.trace
  | _, _ => False

theorem resultEquiv_observe {r1 r2 : ExecResult} (h : ResultEquiv r1 r2) :
    observeResult r1 = observeResult r2 := by
  cases r1 <;> cases r2 <;> simp [ResultEquiv, observeResult] at h ⊢
  · exact ⟨h.1, h.2.2⟩
  · exact h
  · exact h.2.2

/-- Helper: executing `before` preserves `opUses cand.op` and does not define `cand.dst`. -/
theorem before_preserves_ops {fn L pre hdr srcBlk before cand after}
    (hv : ValidLicmHoist fn L pre hdr srcBlk before cand after) :
    instsPreserveRegs before (opUses cand.op) := by
  intro i hi r hr
  have hmem : i ∈ (fn.blocks srcBlk).insts := by
    rw [hv.srcInsts]; simp [hi]
  exact hv.operandsInvariant srcBlk hv.srcInside i hmem r hr

/-- Helper: executing `after` preserves `opUses cand.op` and does not define `cand.dst`. -/
theorem after_preserves_ops {fn L pre hdr srcBlk before cand after}
    (hv : ValidLicmHoist fn L pre hdr srcBlk before cand after) :
    instsPreserveRegs after (opUses cand.op) := by
  intro i hi r hr
  have hmem : i ∈ (fn.blocks srcBlk).insts := by
    rw [hv.srcInsts]; simp [hi]
  exact hv.operandsInvariant srcBlk hv.srcInside i hmem r hr

/-- Main lockstep simulation theorem by induction on `fuel`. -/
theorem hoistFunc_sim {fn L pre hdr srcBlk before cand after}
    (hv : ValidLicmHoist fn L pre hdr srcBlk before cand after) :
    ∀ fuel pc st1 st2,
      SimRel fn L srcBlk cand pc st1 st2 →
      ResultEquiv
        (execBlocks fn fuel pc st1)
        (execBlocks (hoistFunc fn pre srcBlk before cand after) fuel pc st2) := by
  have hpure := validLicmHoist_pure hv
  have hDstNotUse := validLicmHoist_dst_not_in_uses hv
  intro fuel
  induction fuel with
  | zero =>
      intro pc st1 st2 hsim
      cases hsim with
      | synced _ => exact ⟨rfl, rfl, rfl⟩
      | hoistedInLoop _ hAgree _ _ =>
          exact ⟨rfl, hAgree.1, hAgree.2.1⟩
      | hoistedOutside _ hAgree _ =>
          exact ⟨rfl, hAgree.1, hAgree.2.1⟩
  | succ n ih =>
      intro pc st1 st2 hsim
      cases hsim with
      | synced hCache =>
          by_cases hpcPre : pc = pre
          · -- Executing `pre` from `synced`
            subst hpcPre
            simp only [execBlocks, hoistFunc_blocks_pre, hv.preTerm]
            rw [execInstList_append]
            cases hpreExec : execInstList (fn.blocks pc).insts st1 with
            | trap k tr => exact ⟨rfl, rfl⟩
            | cont stMid =>
                simp only [execInstList, execInst_pure cand stMid hpure]
                apply ih hdr stMid { stMid with env := Env.set stMid.env cand.dst (evalPureOp cand.op stMid.env) }
                refine SimRel.hoistedInLoop hv.hdrInside ?_ ?_ ?_
                · refine ⟨rfl, rfl, fun r hr => ?_⟩
                  exact (Env.set_ne stMid.env cand.dst r _ hr).symm
                · exact Env.set_eq stMid.env cand.dst _
                · intro hHdrNeSrc
                  have hEdge : Edge fn pc hdr := by simp [Edge, termSuccs, hv.preTerm]
                  exact reachableAvoiding_step hv.preReachAvoiding hEdge hHdrNeSrc
          · by_cases hpcSrc : pc = srcBlk
            · -- Executing `srcBlk` from `synced` (inside `L`, `cand.dst` already cached!)
              subst hpcSrc
              have hCacheSrc : st1.env cand.dst = evalPureOp cand.op st1.env := hCache hv.srcInside
              simp only [execBlocks, hoistFunc_blocks_src fn pre pc before cand after hpcPre]
              rw [hv.srcInsts, execInstList_append, execInstList_append, execInstList_append]
              cases hBef : execInstList before st1 with
              | trap k tr => exact ⟨rfl, rfl⟩
              | cont stB =>
                  have hBefDst : stB.env cand.dst = st1.env cand.dst :=
                    execInstList_preserves_reg before st1 stB cand.dst hBef hv.dstUniqueBefore
                  have hBefEval : evalPureOp cand.op stB.env = evalPureOp cand.op st1.env :=
                    execInstList_preserves_evalPure before cand.op st1 stB hBef (before_preserves_ops hv)
                  have hCandNoop : Env.set stB.env cand.dst (evalPureOp cand.op stB.env) = stB.env := by
                    rw [hBefEval, ← hCacheSrc, ← hBefDst]
                    exact Env.set_self stB.env cand.dst
                  simp only [execInstList, execInst_pure cand stB hpure, hCandNoop]
                  cases hAft : execInstList after stB with
                  | trap k tr => exact ⟨rfl, rfl⟩
                  | cont stA =>
                      have hAftCache : stA.env cand.dst = evalPureOp cand.op stA.env := by
                        have h1 : stA.env cand.dst = stB.env cand.dst :=
                          execInstList_preserves_reg after stB stA cand.dst hAft hv.dstUniqueAfter
                        have h2 : evalPureOp cand.op stA.env = evalPureOp cand.op stB.env :=
                          execInstList_preserves_evalPure after cand.op stB stA hAft (after_preserves_ops hv)
                        rw [h1, h2, hBefDst, hBefEval, hCacheSrc]
                      cases hterm : (fn.blocks pc).term with
                      | jmp target =>
                          exact ih target stA stA (SimRel.synced (fun _ => hAftCache))
                      | br cond tTarget fTarget =>
                          exact ih _ stA stA (SimRel.synced (fun _ => hAftCache))
                      | ret r =>
                          exact ⟨rfl, rfl, rfl⟩
            · -- Executing any block `pc ≠ pre`, `pc ≠ srcBlk` from `synced`
              simp only [execBlocks, hoistFunc_blocks_other fn pre srcBlk before cand after hpcPre hpcSrc]
              cases hexec : execInstList (fn.blocks pc).insts st1 with
              | trap k tr => exact ⟨rfl, rfl⟩
              | cont st' =>
                  have hNextSynced : ∀ nxt, Edge fn pc nxt → SimRel fn L srcBlk cand nxt st' st' := by
                    intro nxt hEdge
                    apply SimRel.synced
                    intro hNxtIn
                    cases hPcIn : L pc with
                    | false =>
                        have hPreEq := (hv.singleEntry pc nxt hEdge hPcIn hNxtIn).1
                        exact absurd hPreEq hpcPre
                    | true =>
                        have hDstPres : st'.env cand.dst = st1.env cand.dst :=
                          execInstList_preserves_reg (fn.blocks pc).insts st1 st' cand.dst hexec
                            (hv.dstUniqueOther pc hPcIn hpcSrc)
                        have hEvalPres : evalPureOp cand.op st'.env = evalPureOp cand.op st1.env :=
                          execInstList_preserves_evalPure (fn.blocks pc).insts cand.op st1 st' hexec
                            (hv.operandsInvariant pc hPcIn)
                        rw [hDstPres, hEvalPres]
                        exact hCache hPcIn
                  cases hterm : (fn.blocks pc).term with
                  | jmp target =>
                      apply ih target st' st'
                      exact hNextSynced target (by simp [Edge, termSuccs, hterm])
                  | br cond tTarget fTarget =>
                      by_cases hcond : (st'.env cond != 0) = true
                      · simp only [hcond, ite_true]
                        apply ih tTarget st' st'
                        exact hNextSynced tTarget (by simp [Edge, termSuccs, hterm])
                      · simp only [hcond]
                        apply ih fTarget st' st'
                        exact hNextSynced fTarget (by simp [Edge, termSuccs, hterm])
                  | ret r =>
                      exact ⟨rfl, rfl, rfl⟩
      | hoistedInLoop hIn hAgree hCache hAvoid =>
          have hpcPre : pc ≠ pre := by
            intro heq; subst heq; rw [hv.preOutside] at hIn; cases hIn
          by_cases hpcSrc : pc = srcBlk
          · -- Executing `srcBlk` from `hoistedInLoop`: `fn` executes `cand`, resyncing `st1` and `st2`!
            subst hpcSrc
            simp only [execBlocks, hoistFunc_blocks_src fn pre pc before cand after hpcPre]
            rw [hv.srcInsts, execInstList_append, execInstList_append, execInstList_append]
            have hBefAgree := execInstList_agree_except before cand.dst st1 st2 hAgree hv.beforeNoUseDst
            cases h1 : execInstList before st1 <;> cases h2 : execInstList before st2 <;>
              simp [h1, h2] at hBefAgree
            · rename_i st1B st2B
              have hDst2Pres : st2B.env cand.dst = st2.env cand.dst :=
                execInstList_preserves_reg before st2 st2B cand.dst h2 hv.dstUniqueBefore
              have hEval1Pres : evalPureOp cand.op st1B.env = evalPureOp cand.op st1.env :=
                execInstList_preserves_evalPure before cand.op st1 st1B h1 (before_preserves_ops hv)
              have hSync : ({ st1B with env := Env.set st1B.env cand.dst (evalPureOp cand.op st1B.env) } : State) = st2B := by
                rcases hBefAgree with ⟨hh, ht, he⟩
                cases st1B with | mk e1 hp1 tr1 =>
                cases st2B with | mk e2 hp2 tr2 =>
                simp only at hh ht he hDst2Pres hEval1Pres
                subst hh; subst ht
                congr 1
                funext r
                by_cases hr : r = cand.dst
                · subst hr
                  rw [Env.set_eq, hEval1Pres, ← hCache, ← hDst2Pres]
                · rw [Env.set_ne _ _ _ _ hr]
                  exact he r hr
              simp only [execInstList, execInst_pure cand st1B hpure, hSync]
              cases hAft : execInstList after st2B with
              | trap k tr => exact ⟨rfl, rfl⟩
              | cont stA =>
                  have hAftCache : stA.env cand.dst = evalPureOp cand.op stA.env := by
                    have hAftDst : stA.env cand.dst = st2B.env cand.dst :=
                      execInstList_preserves_reg after st2B stA cand.dst hAft hv.dstUniqueAfter
                    have hAftEval : evalPureOp cand.op stA.env = evalPureOp cand.op st2B.env :=
                      execInstList_preserves_evalPure after cand.op st2B stA hAft (after_preserves_ops hv)
                    have hEval12 : evalPureOp cand.op st2B.env = evalPureOp cand.op st1B.env := by
                      apply evalPureOp_congr
                      intro r hr
                      have hne : r ≠ cand.dst := fun heq => hDstNotUse (heq ▸ hr)
                      exact (hBefAgree.2.2 r hne).symm
                    rw [hAftDst, hAftEval, hEval12, hDst2Pres, hEval1Pres, hCache]
                  cases hterm : (fn.blocks pc).term with
                  | jmp target =>
                      exact ih target stA stA (SimRel.synced (fun _ => hAftCache))
                  | br cond tTarget fTarget =>
                      exact ih _ stA stA (SimRel.synced (fun _ => hAftCache))
                  | ret r =>
                      exact ⟨rfl, rfl, rfl⟩
            · exact hBefAgree
          · -- Executing `pc ∈ L` with `pc ≠ srcBlk` from `hoistedInLoop`
            have hAvoidPc : ReachableAvoiding fn fn.entry pc srcBlk := hAvoid hpcSrc
            have hNotDom : ¬ Dominates fn srcBlk pc := reachableAvoiding_not_dom hAvoidPc
            have hNoBlockUse : ¬ blockUsesReg (fn.blocks pc) cand.dst :=
              fun huse => hNotDom (hv.srcDomUses pc huse)
            have hNoInstUse : ¬ instsUseReg (fn.blocks pc).insts cand.dst :=
              fun huse => hNoBlockUse (Or.inl huse)
            have hNoTermUse : cand.dst ∉ termUses (fn.blocks pc).term :=
              fun huse => hNoBlockUse (Or.inr huse)
            simp only [execBlocks, hoistFunc_blocks_other fn pre srcBlk before cand after hpcPre hpcSrc]
            have hExecAgree := execInstList_agree_except (fn.blocks pc).insts cand.dst st1 st2 hAgree hNoInstUse
            cases h1 : execInstList (fn.blocks pc).insts st1 <;>
              cases h2 : execInstList (fn.blocks pc).insts st2 <;>
              simp [h1, h2] at hExecAgree
            · rename_i st1' st2'
              have hDst2Pres : st2'.env cand.dst = st2.env cand.dst :=
                execInstList_preserves_reg (fn.blocks pc).insts st2 st2' cand.dst h2
                  (hv.dstUniqueOther pc hIn hpcSrc)
              have hEval1Pres : evalPureOp cand.op st1'.env = evalPureOp cand.op st1.env :=
                execInstList_preserves_evalPure (fn.blocks pc).insts cand.op st1 st1' h1
                  (hv.operandsInvariant pc hIn)
              have hCache' : st2'.env cand.dst = evalPureOp cand.op st1'.env := by
                rw [hDst2Pres, hEval1Pres, hCache]
              have hStepNext : ∀ nxt, Edge fn pc nxt → SimRel fn L srcBlk cand nxt st1' st2' := by
                intro nxt hEdge
                cases hNxtIn : L nxt with
                | true =>
                    exact SimRel.hoistedInLoop hNxtIn hExecAgree hCache'
                      (fun hne => reachableAvoiding_step hAvoidPc hEdge hne)
                | false =>
                    have hNxtNeSrc : nxt ≠ srcBlk := by
                      intro heq; subst heq; rw [hv.srcInside] at hNxtIn; cases hNxtIn
                    exact SimRel.hoistedOutside hNxtIn hExecAgree
                      (reachableAvoiding_step hAvoidPc hEdge hNxtNeSrc)
              cases hterm : (fn.blocks pc).term with
              | jmp target =>
                  apply ih target st1' st2'
                  exact hStepNext target (by simp [Edge, termSuccs, hterm])
              | br cond tTarget fTarget =>
                  have hCondNe : cond ≠ cand.dst := by
                    intro heq; subst heq; exact hNoTermUse (by simp [termUses, hterm])
                  have hCondEq : st1'.env cond = st2'.env cond := hExecAgree.2.2 cond hCondNe
                  simp only [hCondEq]
                  by_cases hc : (st2'.env cond != 0) = true
                  · simp only [hc, ite_true]
                    apply ih tTarget st1' st2'
                    exact hStepNext tTarget (by simp [Edge, termSuccs, hterm])
                  · simp only [hc]
                    apply ih fTarget st1' st2'
                    exact hStepNext fTarget (by simp [Edge, termSuccs, hterm])
              | ret r =>
                  have hRNe : r ≠ cand.dst := by
                    intro heq; subst heq; exact hNoTermUse (by simp [termUses, hterm])
                  exact ⟨hExecAgree.2.2 r hRNe, hExecAgree.1, hExecAgree.2.1⟩
            · exact hExecAgree
      | hoistedOutside hOut hAgree hAvoidPc =>
          have hpcSrc : pc ≠ srcBlk := by
            intro heq; subst heq; rw [hv.srcInside] at hOut; cases hOut
          have hNotDom : ¬ Dominates fn srcBlk pc := reachableAvoiding_not_dom hAvoidPc
          have hNoBlockUse : ¬ blockUsesReg (fn.blocks pc) cand.dst :=
            fun huse => hNotDom (hv.srcDomUses pc huse)
          have hNoInstUse : ¬ instsUseReg (fn.blocks pc).insts cand.dst :=
            fun huse => hNoBlockUse (Or.inl huse)
          have hNoTermUse : cand.dst ∉ termUses (fn.blocks pc).term :=
            fun huse => hNoBlockUse (Or.inr huse)
          by_cases hpcPre : pc = pre
          · -- Re-entering `pre` from `hoistedOutside` (e.g., outer loop iteration)
            subst hpcPre
            simp only [execBlocks, hoistFunc_blocks_pre, hv.preTerm]
            rw [execInstList_append]
            have hPreAgree := execInstList_agree_except (fn.blocks pc).insts cand.dst st1 st2 hAgree hNoInstUse
            cases h1 : execInstList (fn.blocks pc).insts st1 <;>
              cases h2 : execInstList (fn.blocks pc).insts st2 <;>
              simp [h1, h2] at hPreAgree
            · rename_i st1Mid st2Mid
              simp only [execInstList, execInst_pure cand st2Mid hpure]
              have hEvalEq : evalPureOp cand.op st2Mid.env = evalPureOp cand.op st1Mid.env := by
                apply evalPureOp_congr
                intro r hr
                have hne : r ≠ cand.dst := fun heq => hDstNotUse (heq ▸ hr)
                exact (hPreAgree.2.2 r hne).symm
              apply ih hdr st1Mid { st2Mid with env := Env.set st2Mid.env cand.dst (evalPureOp cand.op st2Mid.env) }
              refine SimRel.hoistedInLoop hv.hdrInside ?_ ?_ ?_
              · refine ⟨hPreAgree.1, hPreAgree.2.1, fun r hr => ?_⟩
                dsimp only
                rw [Env.set_ne st2Mid.env cand.dst r _ hr]
                exact hPreAgree.2.2 r hr
              · dsimp only
                rw [Env.set_eq, hEvalEq]
              · intro hHdrNeSrc
                have hEdge : Edge fn pc hdr := by simp [Edge, termSuccs, hv.preTerm]
                exact reachableAvoiding_step hv.preReachAvoiding hEdge hHdrNeSrc
            · exact hPreAgree
          · -- Executing `pc ∉ L`, `pc ≠ pre` from `hoistedOutside`
            simp only [execBlocks, hoistFunc_blocks_other fn pre srcBlk before cand after hpcPre hpcSrc]
            have hExecAgree := execInstList_agree_except (fn.blocks pc).insts cand.dst st1 st2 hAgree hNoInstUse
            cases h1 : execInstList (fn.blocks pc).insts st1 <;>
              cases h2 : execInstList (fn.blocks pc).insts st2 <;>
              simp [h1, h2] at hExecAgree
            · rename_i st1' st2'
              have hStepNext : ∀ nxt, Edge fn pc nxt → SimRel fn L srcBlk cand nxt st1' st2' := by
                intro nxt hEdge
                have hNxtOut : L nxt = false := by
                  cases hN : L nxt with
                  | false => rfl
                  | true =>
                      have hPreEq := (hv.singleEntry pc nxt hEdge hOut hN).1
                      exact absurd hPreEq hpcPre
                have hNxtNeSrc : nxt ≠ srcBlk := by
                  intro heq; subst heq; rw [hv.srcInside] at hNxtOut; cases hNxtOut
                exact SimRel.hoistedOutside hNxtOut hExecAgree
                  (reachableAvoiding_step hAvoidPc hEdge hNxtNeSrc)
              cases hterm : (fn.blocks pc).term with
              | jmp target =>
                  apply ih target st1' st2'
                  exact hStepNext target (by simp [Edge, termSuccs, hterm])
              | br cond tTarget fTarget =>
                  have hCondNe : cond ≠ cand.dst := by
                    intro heq; subst heq; exact hNoTermUse (by simp [termUses, hterm])
                  have hCondEq : st1'.env cond = st2'.env cond := hExecAgree.2.2 cond hCondNe
                  simp only [hCondEq]
                  by_cases hc : (st2'.env cond != 0) = true
                  · simp only [hc, ite_true]
                    apply ih tTarget st1' st2'
                    exact hStepNext tTarget (by simp [Edge, termSuccs, hterm])
                  · simp only [hc]
                    apply ih fTarget st1' st2'
                    exact hStepNext fTarget (by simp [Edge, termSuccs, hterm])
              | ret r =>
                  have hRNe : r ≠ cand.dst := by
                    intro heq; subst heq; exact hNoTermUse (by simp [termUses, hterm])
                  exact ⟨hExecAgree.2.2 r hRNe, hExecAgree.1, hExecAgree.2.1⟩
            · exact hExecAgree

/-- Main Soundness Theorem: Hoisting a pure, non-trapping, loop-invariant, SSA-dominant
    instruction into the unique `IR_JMP` preheader preserves full execution results
    (return value, heap, trap behavior, and I/O trace) for every fuel bound and initial state. -/
theorem hoistFunc_preserves_result {fn L pre hdr srcBlk before cand after}
    (hv : ValidLicmHoist fn L pre hdr srcBlk before cand after)
    (fuel : Nat) (init : State) :
    ResultEquiv
      (execFunc fn fuel init)
      (execFunc (hoistFunc fn pre srcBlk before cand after) fuel init) := by
  unfold execFunc
  have hInit : SimRel fn L srcBlk cand fn.entry init init :=
    SimRel.synced (fun h => by rw [hv.entryOutside] at h; cases h)
  exact hoistFunc_sim hv fuel fn.entry init init hInit

/-- Corollary: Hoisting preserves exact externally observable behavior (`Observable`). -/
theorem hoistFunc_preserves_observable {fn L pre hdr srcBlk before cand after}
    (hv : ValidLicmHoist fn L pre hdr srcBlk before cand after)
    (fuel : Nat) (init : State) :
    observeResult (execFunc fn fuel init) =
      observeResult (execFunc (hoistFunc fn pre srcBlk before cand after) fuel init) :=
  resultEquiv_observe (hoistFunc_preserves_result hv fuel init)

/-! ============================================================================
    Section 8: Multi-Instruction Cascading Fixpoint LICM Composition
    ============================================================================ -/

/-- A single LICM hoist step descriptor. -/
structure HoistStep where
  L : BlockId → Bool
  pre : BlockId
  hdr : BlockId
  srcBlk : BlockId
  before : List Inst
  cand : Inst
  after : List Inst

/-- Inductive proof that a sequence of cascading LICM hoist steps are each valid
    on the intermediate CFG produced by prior hoists. -/
inductive ValidHoistChain : LowZirFunc → List HoistStep → LowZirFunc → Prop where
  | nil (fn : LowZirFunc) : ValidHoistChain fn [] fn
  | cons {fn fnMid fnEnd : LowZirFunc} {s : HoistStep} {rest : List HoistStep}
      (hv : ValidLicmHoist fn s.L s.pre s.hdr s.srcBlk s.before s.cand s.after)
      (hMid : fnMid = hoistFunc fn s.pre s.srcBlk s.before s.cand s.after)
      (hRest : ValidHoistChain fnMid rest fnEnd) :
      ValidHoistChain fn (s :: rest) fnEnd

/-- Fixpoint Composition Theorem: Any finite cascade of valid pure dominant LICM hoists
    preserves observable execution end-to-end. -/
theorem hoistChain_preserves_observable {fn fnEnd : LowZirFunc} {steps : List HoistStep}
    (hchain : ValidHoistChain fn steps fnEnd) (fuel : Nat) (init : State) :
    observeResult (execFunc fn fuel init) = observeResult (execFunc fnEnd fuel init) := by
  induction hchain with
  | nil _ => rfl
  | cons hv hMid _ ih =>
      subst hMid
      exact (hoistFunc_preserves_observable hv fuel init).trans ih

/-! ============================================================================
    Section 9: Dynamic Evaluation Count Instrumentation (Optimization Benefit)
    ============================================================================ -/

/-- Count how many times an instruction matching `target` is dynamically executed. -/
def countInstInList (target : Inst) : List Inst → State → Nat × StepOutcome
  | [], st => (0, .cont st)
  | i :: is, st =>
      let inc := if i == target then 1 else 0
      match execInst i st with
      | .trap k tr => (inc, .trap k tr)
      | .cont st' =>
          let (restCnt, out) := countInstInList target is st'
          (inc + restCnt, out)

/-- Count dynamic executions of `target` across a bounded CFG run. -/
def countInstExecs (fn : LowZirFunc) (target : Inst) : Nat → BlockId → State → Nat
  | 0, _, _ => 0
  | fuel + 1, pc, st =>
      let blk := fn.blocks pc
      let (cnt, out) := countInstInList target blk.insts st
      match out with
      | .trap _ _ => cnt
      | .cont st' =>
          match blk.term with
          | .jmp nxt => cnt + countInstExecs fn target fuel nxt st'
          | .br c t f =>
              let nxt := if st'.env c != 0 then t else f
              cnt + countInstExecs fn target fuel nxt st'
          | .ret _ => cnt

/-! ============================================================================
    Section 10: Concrete Executable Positive Witnesses (`rfl` / `decide`)
    ============================================================================ -/

/-- Helper initial state with specified register bindings and zeroed heap/trace. -/
def mkInitState (bindings : List (RegId × Val)) (heapBindings : List (Addr × Val) := []) : State :=
  { env := fun r =>
      match bindings.find? (fun p => p.1 == r) with
      | some (_, v) => v
      | none => 0
    heap := fun a =>
      match heapBindings.find? (fun p => p.1 == a) with
      | some (_, v) => v
      | none => 0
    trace := [] }

/-- Default empty block returning register 0. -/
def emptyRetBlock : Block := { insts := [], term := .ret 0 }

/-
  Positive Witness 1: Counted loop with pure invariant `r4 := r1 * r2`
  Registers:
    r0 = loop counter `n` (counts down to 0)
    r1 = invariant `a`
    r2 = invariant `b`
    r3 = accumulator `acc`
    r4 = hoisted pure invariant `a * b`
    r5 = constant `1`
  Blocks:
    0 (entry/preheader): r3 := 0; r5 := 1; jmp 1
    1 (header): br r0 ? 2 : 3
    2 (body / srcBlk): r4 := r1 * r2; r3 := r3 + r4; r0 := r0 - r5; ioEmit 1 r3; jmp 1
    3 (exit): ret r3
-/
def w1Cand : Inst := { dst := 4, op := .mul 1 2 }
def w1After : List Inst :=
  [ { dst := 3, op := .add 3 4 }
  , { dst := 0, op := .sub 0 5 }
  , { dst := 99, op := .ioEmit 1 3 } ]

def w1Orig : LowZirFunc :=
  { entry := 0
    cryptoSafe := false
    blocks := fun b =>
      match b with
      | 0 => { insts := [{ dst := 3, op := .const 0 }, { dst := 5, op := .const 1 }], term := .jmp 1 }
      | 1 => { insts := [], term := .br 0 2 3 }
      | 2 => { insts := [w1Cand] ++ w1After, term := .jmp 1 }
      | 3 => { insts := [], term := .ret 3 }
      | _ => emptyRetBlock }

def w1Hoisted : LowZirFunc :=
  hoistFunc w1Orig 0 2 [] w1Cand w1After

/-- Natural loop membership predicate for `w1Orig`: blocks `{1, 2}`. -/
def w1Loop : BlockId → Bool
  | 1 => true
  | 2 => true
  | _ => false

/-- Non-vacuity witness: `w1Orig` satisfies every precondition of `ValidLicmHoist`. -/
theorem w1_valid_licm_hoist :
    ValidLicmHoist w1Orig w1Loop 0 1 2 [] w1Cand w1After where
  gateOk := by decide
  entryOutside := rfl
  preOutside := rfl
  hdrInside := rfl
  srcInside := rfl
  preTerm := rfl
  singleEntry := by
    intro u v hEdge hOut hIn
    match u with
    | 0 =>
        simp [Edge, w1Orig, termSuccs] at hEdge
        exact ⟨rfl, hEdge⟩
    | 1 => simp [w1Loop] at hOut
    | 2 => simp [w1Loop] at hOut
    | 3 => simp [Edge, w1Orig, termSuccs] at hEdge
    | n + 4 => simp [Edge, w1Orig, emptyRetBlock, termSuccs] at hEdge
  preReachAvoiding := ⟨[0], CfgPath.single 0, by decide⟩
  srcInsts := rfl
  operandsInvariant := by
    intro b hb i hi r hr
    match b with
    | 1 => simp [w1Orig] at hi
    | 2 =>
        simp [w1Orig, w1Cand, w1After, opUses] at hi hr
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> decide
    | 0 => simp [w1Loop] at hb
    | 3 => simp [w1Loop] at hb
    | n + 4 => simp [w1Loop] at hb
  dstUniqueOther := by
    intro b hb hne i hi
    match b with
    | 1 => simp [w1Orig] at hi
    | 2 => exact absurd rfl hne
    | 0 => simp [w1Loop] at hb
    | 3 => simp [w1Loop] at hb
    | n + 4 => simp [w1Loop] at hb
  dstUniqueBefore := by intro i hi; cases hi
  dstUniqueAfter := by
    intro i hi
    simp [w1After] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  srcDomUses := by
    intro b huse
    match b with
    | 2 => exact dominates_refl w1Orig 2
    | 0 =>
        rcases huse with ⟨i, hi, hr⟩ | hr
        · simp [w1Orig] at hi
          rcases hi with rfl | rfl <;> simp [opUses] at hr
        · simp [w1Orig, termUses] at hr
    | 1 =>
        rcases huse with ⟨i, hi, hr⟩ | hr
        · simp [w1Orig] at hi
        · simp [w1Orig, termUses, w1Cand] at hr
    | 3 =>
        rcases huse with ⟨i, hi, hr⟩ | hr
        · simp [w1Orig] at hi
        · simp [w1Orig, termUses, w1Cand] at hr
    | n + 4 =>
        rcases huse with ⟨i, hi, hr⟩ | hr
        · simp [w1Orig, emptyRetBlock] at hi
        · simp [w1Orig, emptyRetBlock, termUses, w1Cand] at hr
  beforeNoUseDst := by intro ⟨i, hi, _⟩; cases hi

/-- Universal observable equivalence for `w1Orig` vs `w1Hoisted` across ALL fuels and ALL initial states. -/
theorem w1_preserves_observable_all_inputs (fuel : Nat) (init : State) :
    observeResult (execFunc w1Orig fuel init) =
      observeResult (execFunc w1Hoisted fuel init) :=
  hoistFunc_preserves_observable w1_valid_licm_hoist fuel init

/-- Positive witness 1a (0-trip loop, n = 0): identical observable output and 0 traps. -/
theorem witness_counted_loop_0_trip :
    observeResult (execFunc w1Orig 20 (mkInitState [(0, 0), (1, 6), (2, 7)])) =
      .halted 0 [] ∧
    observeResult (execFunc w1Hoisted 20 (mkInitState [(0, 0), (1, 6), (2, 7)])) =
      .halted 0 [] := by
  decide

/-- Positive witness 1b (1-trip loop, n = 1): identical observable output and trace. -/
theorem witness_counted_loop_1_trip :
    observeResult (execFunc w1Orig 20 (mkInitState [(0, 1), (1, 6), (2, 7)])) =
      .halted 42 [(1, 42)] ∧
    observeResult (execFunc w1Hoisted 20 (mkInitState [(0, 1), (1, 6), (2, 7)])) =
      .halted 42 [(1, 42)] := by
  decide

/-- Positive witness 1c (5-trip loop, n = 5): identical observable output & I/O trace,
    while dynamic evaluations of `w1Cand` drop strictly from 5 to 1. -/
theorem witness_counted_loop_5_trip_and_speedup :
    observeResult (execFunc w1Orig 40 (mkInitState [(0, 5), (1, 6), (2, 7)])) =
      .halted 210 [(1, 42), (1, 84), (1, 126), (1, 168), (1, 210)] ∧
    observeResult (execFunc w1Hoisted 40 (mkInitState [(0, 5), (1, 6), (2, 7)])) =
      .halted 210 [(1, 42), (1, 84), (1, 126), (1, 168), (1, 210)] ∧
    countInstExecs w1Orig w1Cand 40 0 (mkInitState [(0, 5), (1, 6), (2, 7)]) = 5 ∧
    countInstExecs w1Hoisted w1Cand 40 0 (mkInitState [(0, 5), (1, 6), (2, 7)]) = 1 := by
  decide

/-
  Positive Witness 2: Cascading two-instruction fixpoint LICM
  Body computes `r4 := r1 + r2` then `r6 := r4 * r2`; hoisting `r4` unlocks hoisting `r6`.
-/
def w2Cand1 : Inst := { dst := 4, op := .add 1 2 }
def w2Cand2 : Inst := { dst := 6, op := .mul 4 2 }
def w2Rest : List Inst :=
  [ { dst := 3, op := .add 3 6 }
  , { dst := 0, op := .sub 0 5 } ]

def w2Orig : LowZirFunc :=
  { entry := 0
    cryptoSafe := false
    blocks := fun b =>
      match b with
      | 0 => { insts := [{ dst := 3, op := .const 0 }, { dst := 5, op := .const 1 }], term := .jmp 1 }
      | 1 => { insts := [], term := .br 0 2 3 }
      | 2 => { insts := [w2Cand1, w2Cand2] ++ w2Rest, term := .jmp 1 }
      | 3 => { insts := [], term := .ret 3 }
      | _ => emptyRetBlock }

def w2Step1 : LowZirFunc := hoistFunc w2Orig 0 2 [] w2Cand1 (w2Cand2 :: w2Rest)
def w2Step2 : LowZirFunc := hoistFunc w2Step1 0 2 [] w2Cand2 w2Rest

/-- Positive witness 2: cascading fixpoint hoist preserves exact output and reduces both ops from 4 to 1. -/
theorem witness_cascading_fixpoint_licm :
    observeResult (execFunc w2Orig 30 (mkInitState [(0, 4), (1, 3), (2, 5)])) =
      .halted 160 [] ∧
    observeResult (execFunc w2Step2 30 (mkInitState [(0, 4), (1, 3), (2, 5)])) =
      .halted 160 [] ∧
    countInstExecs w2Orig w2Cand1 30 0 (mkInitState [(0, 4), (1, 3), (2, 5)]) = 4 ∧
    countInstExecs w2Step2 w2Cand1 30 0 (mkInitState [(0, 4), (1, 3), (2, 5)]) = 1 ∧
    countInstExecs w2Orig w2Cand2 30 0 (mkInitState [(0, 4), (1, 3), (2, 5)]) = 4 ∧
    countInstExecs w2Step2 w2Cand2 30 0 (mkInitState [(0, 4), (1, 3), (2, 5)]) = 1 := by
  decide

/-! ============================================================================
    Section 11: Eight Negative-Control Counterexample Theorems (`rfl` / `decide`)
    ============================================================================ -/

/-
  Counterexample 1: Loop-Variant Operand
  Hoisting `r4 := r0 + r1` when `r0` is decremented in the loop violates `operandsInvariant`
  and produces the wrong final sum (`14` vs `20`).
-/
def ce1Cand : Inst := { dst := 4, op := .add 0 1 }
def ce1After : List Inst :=
  [ { dst := 3, op := .add 3 4 }
  , { dst := 0, op := .sub 0 5 } ]

def ce1Orig : LowZirFunc :=
  { entry := 0
    blocks := fun b =>
      match b with
      | 0 => { insts := [{ dst := 3, op := .const 0 }, { dst := 5, op := .const 1 }], term := .jmp 1 }
      | 1 => { insts := [], term := .br 0 2 3 }
      | 2 => { insts := [ce1Cand] ++ ce1After, term := .jmp 1 }
      | 3 => { insts := [], term := .ret 3 }
      | _ => emptyRetBlock }

def ce1BadHoist : LowZirFunc := hoistFunc ce1Orig 0 2 [] ce1Cand ce1After

theorem counterexample_loop_variant_operand :
    observeResult (execFunc ce1Orig 30 (mkInitState [(0, 4), (1, 1)])) = .halted 14 [] ∧
    observeResult (execFunc ce1BadHoist 30 (mkInitState [(0, 4), (1, 1)])) = .halted 20 [] ∧
    observeResult (execFunc ce1Orig 30 (mkInitState [(0, 4), (1, 1)])) ≠
      observeResult (execFunc ce1BadHoist 30 (mkInitState [(0, 4), (1, 1)])) := by
  decide

/-
  Counterexample 2: Impure Observable I/O (`ioEmit`)
  Hoisting `ioEmit 1 r1` out of a 3-trip loop violates `isPureNonTrapping` and drops 2 I/O events.
-/
def ce2Cand : Inst := { dst := 99, op := .ioEmit 1 1 }
def ce2After : List Inst := [{ dst := 0, op := .sub 0 5 }]

def ce2Orig : LowZirFunc :=
  { entry := 0
    blocks := fun b =>
      match b with
      | 0 => { insts := [{ dst := 5, op := .const 1 }], term := .jmp 1 }
      | 1 => { insts := [], term := .br 0 2 3 }
      | 2 => { insts := [ce2Cand] ++ ce2After, term := .jmp 1 }
      | 3 => { insts := [], term := .ret 0 }
      | _ => emptyRetBlock }

def ce2BadHoist : LowZirFunc := hoistFunc ce2Orig 0 2 [] ce2Cand ce2After

theorem counterexample_impure_io_emit :
    observeResult (execFunc ce2Orig 20 (mkInitState [(0, 3), (1, 7)])) =
      .halted 0 [(1, 7), (1, 7), (1, 7)] ∧
    observeResult (execFunc ce2BadHoist 20 (mkInitState [(0, 3), (1, 7)])) =
      .halted 0 [(1, 7)] ∧
    observeResult (execFunc ce2Orig 20 (mkInitState [(0, 3), (1, 7)])) ≠
      observeResult (execFunc ce2BadHoist 20 (mkInitState [(0, 3), (1, 7)])) := by
  decide

/-
  Counterexample 3: Impure Heap Store (`store`) in a 0-Trip Loop
  Hoisting `store 0 r1` out of a 0-trip loop overwrites heap[0] even though the loop never runs.
-/
def ce3Cand : Inst := { dst := 99, op := .store 0 1 }
def ce3After : List Inst := [{ dst := 0, op := .sub 0 5 }]

def ce3Orig : LowZirFunc :=
  { entry := 0
    blocks := fun b =>
      match b with
      | 0 => { insts := [{ dst := 5, op := .const 1 }], term := .jmp 1 }
      | 1 => { insts := [], term := .br 0 2 3 }
      | 2 => { insts := [ce3Cand] ++ ce3After, term := .jmp 1 }
      | 3 => { insts := [{ dst := 6, op := .load 0 }], term := .ret 6 }
      | _ => emptyRetBlock }

def ce3BadHoist : LowZirFunc := hoistFunc ce3Orig 0 2 [] ce3Cand ce3After

theorem counterexample_impure_heap_store_zero_trip :
    observeResult (execFunc ce3Orig 20 (mkInitState [(0, 0), (1, 99)] [(0, 11)])) =
      .halted 11 [] ∧
    observeResult (execFunc ce3BadHoist 20 (mkInitState [(0, 0), (1, 99)] [(0, 11)])) =
      .halted 99 [] ∧
    observeResult (execFunc ce3Orig 20 (mkInitState [(0, 0), (1, 99)] [(0, 11)])) ≠
      observeResult (execFunc ce3BadHoist 20 (mkInitState [(0, 0), (1, 99)] [(0, 11)])) := by
  decide

/-
  Counterexample 4: Potentially Trapping Division (`sdiv`) in a 0-Trip Loop
  Hoisting `r4 := r1 / r2` when `r2 = 0` and `n = 0` introduces a spurious `.divByZero` trap.
-/
def ce4Cand : Inst := { dst := 4, op := .sdiv 1 2 }
def ce4After : List Inst :=
  [ { dst := 3, op := .add 3 4 }
  , { dst := 0, op := .sub 0 5 } ]

def ce4Orig : LowZirFunc :=
  { entry := 0
    blocks := fun b =>
      match b with
      | 0 => { insts := [{ dst := 3, op := .const 42 }, { dst := 5, op := .const 1 }], term := .jmp 1 }
      | 1 => { insts := [], term := .br 0 2 3 }
      | 2 => { insts := [ce4Cand] ++ ce4After, term := .jmp 1 }
      | 3 => { insts := [], term := .ret 3 }
      | _ => emptyRetBlock }

def ce4BadHoist : LowZirFunc := hoistFunc ce4Orig 0 2 [] ce4Cand ce4After

theorem counterexample_trapping_sdiv_zero_trip :
    observeResult (execFunc ce4Orig 20 (mkInitState [(0, 0), (1, 10), (2, 0)])) =
      .halted 42 [] ∧
    observeResult (execFunc ce4BadHoist 20 (mkInitState [(0, 0), (1, 10), (2, 0)])) =
      .trapped .divByZero [] ∧
    observeResult (execFunc ce4Orig 20 (mkInitState [(0, 0), (1, 10), (2, 0)])) ≠
      observeResult (execFunc ce4BadHoist 20 (mkInitState [(0, 0), (1, 10), (2, 0)])) := by
  decide

/-
  Counterexample 5: Clobbered Memory Load (`load` in a non-read-only loop)
  Loop body stores `r0` to `heap[0]` after loading `heap[0]`; hoisting `load 0` reads stale value `10`.
-/
def ce5Cand : Inst := { dst := 4, op := .load 0 }
def ce5After : List Inst :=
  [ { dst := 3, op := .add 3 4 }
  , { dst := 99, op := .store 0 0 }
  , { dst := 0, op := .sub 0 5 } ]

def ce5Orig : LowZirFunc :=
  { entry := 0
    blocks := fun b =>
      match b with
      | 0 => { insts := [{ dst := 3, op := .const 0 }, { dst := 5, op := .const 1 }], term := .jmp 1 }
      | 1 => { insts := [], term := .br 0 2 3 }
      | 2 => { insts := [ce5Cand] ++ ce5After, term := .jmp 1 }
      | 3 => { insts := [], term := .ret 3 }
      | _ => emptyRetBlock }

def ce5BadHoist : LowZirFunc := hoistFunc ce5Orig 0 2 [] ce5Cand ce5After

theorem counterexample_clobbered_load_aliasing :
    observeResult (execFunc ce5Orig 20 (mkInitState [(0, 2)] [(0, 10)])) =
      .halted 12 [] ∧
    observeResult (execFunc ce5BadHoist 20 (mkInitState [(0, 2)] [(0, 10)])) =
      .halted 20 [] ∧
    observeResult (execFunc ce5Orig 20 (mkInitState [(0, 2)] [(0, 10)])) ≠
      observeResult (execFunc ce5BadHoist 20 (mkInitState [(0, 2)] [(0, 10)])) := by
  decide

/-
  Counterexample 6: Non-Dominant Use / Live Register Clobber
  `r4` is initialized to `100` in preheader and read in exit block 3 (which is NOT dominated by
  loop body block 2 when `n = 0`). Hoisting `r4 := r1 + r2` into preheader clobbers `r4 = 100`.
-/
def ce6Cand : Inst := { dst := 4, op := .add 1 2 }
def ce6After : List Inst := [{ dst := 0, op := .sub 0 5 }]

def ce6Orig : LowZirFunc :=
  { entry := 0
    blocks := fun b =>
      match b with
      | 0 => { insts := [{ dst := 4, op := .const 100 }, { dst := 5, op := .const 1 }], term := .jmp 1 }
      | 1 => { insts := [], term := .br 0 2 3 }
      | 2 => { insts := [ce6Cand] ++ ce6After, term := .jmp 1 }
      | 3 => { insts := [], term := .ret 4 }
      | _ => emptyRetBlock }

def ce6BadHoist : LowZirFunc := hoistFunc ce6Orig 0 2 [] ce6Cand ce6After

theorem counterexample_non_dominant_use_clobber :
    observeResult (execFunc ce6Orig 20 (mkInitState [(0, 0), (1, 3), (2, 4)])) =
      .halted 100 [] ∧
    observeResult (execFunc ce6BadHoist 20 (mkInitState [(0, 0), (1, 3), (2, 4)])) =
      .halted 7 [] ∧
    observeResult (execFunc ce6Orig 20 (mkInitState [(0, 0), (1, 3), (2, 4)])) ≠
      observeResult (execFunc ce6BadHoist 20 (mkInitState [(0, 0), (1, 3), (2, 4)])) := by
  decide

/-
  Counterexample 7: Trapping Operation Inside Untaken Conditional Branch of a 3-Trip Loop
  Even though the loop executes 3 times, `srcBlk = 4` (guarded by `r2 != 0`) does NOT dominate
  the loop latch/exit. Hoisting `r4 := r1 / r2` when `r2 = 0` introduces a spurious trap.
-/
def ce7Cand : Inst := { dst := 4, op := .sdiv 1 2 }
def ce7After : List Inst := [{ dst := 3, op := .add 3 4 }]

def ce7Orig : LowZirFunc :=
  { entry := 0
    blocks := fun b =>
      match b with
      | 0 => { insts := [{ dst := 3, op := .const 5 }, { dst := 5, op := .const 1 }], term := .jmp 1 }
      | 1 => { insts := [], term := .br 0 2 5 }
      | 2 => { insts := [], term := .br 2 4 3 }
      | 4 => { insts := [ce7Cand] ++ ce7After, term := .jmp 3 }
      | 3 => { insts := [{ dst := 0, op := .sub 0 5 }], term := .jmp 1 }
      | 5 => { insts := [], term := .ret 3 }
      | _ => emptyRetBlock }

def ce7BadHoist : LowZirFunc := hoistFunc ce7Orig 0 4 [] ce7Cand ce7After

theorem counterexample_trapping_untaken_branch :
    observeResult (execFunc ce7Orig 30 (mkInitState [(0, 3), (1, 10), (2, 0)])) =
      .halted 5 [] ∧
    observeResult (execFunc ce7BadHoist 30 (mkInitState [(0, 3), (1, 10), (2, 0)])) =
      .trapped .divByZero [] ∧
    observeResult (execFunc ce7Orig 30 (mkInitState [(0, 3), (1, 10), (2, 0)])) ≠
      observeResult (execFunc ce7BadHoist 30 (mkInitState [(0, 3), (1, 10), (2, 0)])) := by
  decide

/-
  Counterexample 8: `@cryptosafe` Function and `#secret`-Tainted Instruction Gating
  Even when an instruction is pure and loop-invariant, `licmGateOk` rejects both
  `@cryptosafe` functions and `#secret`-tainted instructions, and rejects `rcGuard`.
-/
def ce8CryptoFn : LowZirFunc := { w1Orig with cryptoSafe := true }
def ce8SecretInst : Inst := { dst := 4, op := .mul 1 2, secret := true }
def ce8RcGuardInst : Inst := { dst := 99, op := .rcGuard 1, secret := false }

theorem counterexample_cryptosafe_and_secret_taint_gate :
    licmGateOk w1Orig w1Cand = true ∧
    licmGateOk ce8CryptoFn w1Cand = false ∧
    licmGateOk w1Orig ce8SecretInst = false ∧
    licmGateOk w1Orig ce8RcGuardInst = false := by
  decide

end ZedVerify.W92.LowZirLoopInvariantLicmSound
