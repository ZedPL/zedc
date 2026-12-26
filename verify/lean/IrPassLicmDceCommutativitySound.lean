/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  IR Optimization Pass Composition (GVN + LICM + DCE + Peephole)
  Semantic Preservation, LICM/DCE Commutativity, & Fixed-Point Termination
  Repository: ZedPL/zedc
  Task: w86_lean_31_ir_licm_dce_comm
  Module: verify/lean/IrPassLicmDceCommutativitySound.lean

  Formalizes and proves:
    1. Unified structured IR (`Expr`, `Instr`, `FunctionIR`) with explicit division-by-zero
       traps, observable `emit` event traces, counted loops, and `@cryptosafe` flag.
    2. Pass 1 — Peephole Algebraic Simplification (`peepholePass`):
       bottom-up algebraic identities and constant folding with totality guards on `mul 0`,
       exact semantic preservation (`peepholePass_sound`), and AST-potential monotonicity.
    3. Pass 2 — Global Value Numbering (`gvnPass`):
       forward value-table redundancy elimination with sound overwrite/loop invalidation,
       exact semantic preservation (`gvnPass_sound`), and AST-potential monotonicity.
    4. Pass 3 — Loop-Invariant Code Motion (`licmPass`):
       guarded preheader hoisting (`trips > 0`) for total, IV-independent, write-unique,
       non-read-before-write loop-invariant assignments, exact semantic preservation
       (`licmPass_sound`), and strict potential decrease on any hoist.
    5. Pass 4 — Dead Code Elimination (`dcePass`):
       backward liveness-guided elimination of dead total assignments and zero-trip loops
       (including inside loop bodies), exact semantic preservation (`dcePass_sound`), and
       strict potential decrease on any elimination.
    6. Pass Composition, Commutativity, Phase-Ordering, & Termination:
       - Any composition of Peephole, GVN, LICM, and DCE preserves exact semantics.
       - Semantic commutativity of LICM and DCE (`licm_dce_sem_commute`) contrasted with
         a concrete syntactic phase-ordering non-commutativity witness
         (`phase_ordering_licm_dce_syntactic_non_commute`).
       - Provable termination of the iterated LICM+DCE fixed-point loop in at most
         `fn.potential` steps at a simultaneous fixed point of both passes
         (`licmDceFixpoint_converges`).
       - Master theorem (`ir_pass_composition_master_sound`) combining `@cryptosafe`
         verbatim preservation, full 4-pass pipeline soundness, potential monotonicity,
         LICM/DCE semantic commutativity, and fixed-point convergence.
    7. Six Sharp Negative-Control Counterexample / Refutation Theorems proving each
       key soundness guard (`isTotal` in Peephole & DCE & LICM, `trips > 0` in LICM,
       IV-invariance in LICM, and dependency invalidation in GVN) is strictly necessary.

  Zero external imports (pure Lean 4 core + Init), zero `sorry`/`admit`/`axiom`/`native_decide`.
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/IrPassLicmDceCommutativitySound.lean
-/

namespace ZedVerify.IrPassLicmDceCommutativitySound

/-! ============================================================================
    Part 1: Machine State, Expressions, & Big-Step Expression Semantics
    ============================================================================ -/

abbrev Reg := Nat
abbrev Env := Reg → Int
abbrev Trace := List Int

def Env.zero : Env := fun _ => 0

def Env.update (env : Env) (r : Reg) (v : Int) : Env :=
  fun x => if x == r then v else env x

@[simp] theorem Env.update_same (env : Env) (r : Reg) (v : Int) :
    (env.update r v) r = v := by
  simp [Env.update]

@[simp] theorem Env.update_other (env : Env) (r x : Reg) (v : Int) (h : x ≠ r) :
    (env.update r v) x = env x := by
  simp [Env.update, h]

theorem Env.update_comm (env : Env) (r1 r2 : Reg) (v1 v2 : Int) (h : r1 ≠ r2) :
    (env.update r1 v1).update r2 v2 = (env.update r2 v2).update r1 v1 := by
  funext x
  by_cases hx1 : x = r1
  · subst hx1
    simp [Env.update, h]
  · by_cases hx2 : x = r2
    · subst hx2; simp [Env.update, hx1]
    · simp [Env.update, hx1, hx2]

theorem Env.update_id (env : Env) (r : Reg) :
    env.update r (env r) = env := by
  funext x
  by_cases h : x = r
  · subst h; simp [Env.update]
  · simp [Env.update, h]

def EnvEqOn (regs : List Reg) (e1 e2 : Env) : Prop :=
  ∀ r, r ∈ regs → e1 r = e2 r

theorem EnvEqOn.refl (regs : List Reg) (e : Env) : EnvEqOn regs e e :=
  fun _ _ => rfl

theorem EnvEqOn.mono {s1 s2 : List Reg} {e1 e2 : Env}
    (hsub : ∀ r, r ∈ s1 → r ∈ s2) (h : EnvEqOn s2 e1 e2) : EnvEqOn s1 e1 e2 :=
  fun r hr => h r (hsub r hr)

theorem EnvEqOn.of_append_left {s1 s2 : List Reg} {e1 e2 : Env}
    (h : EnvEqOn (s1 ++ s2) e1 e2) : EnvEqOn s1 e1 e2 :=
  h.mono (fun _ hr => List.mem_append_left s2 hr)

theorem EnvEqOn.of_append_right {s1 s2 : List Reg} {e1 e2 : Env}
    (h : EnvEqOn (s1 ++ s2) e1 e2) : EnvEqOn s2 e1 e2 :=
  h.mono (fun _ hr => List.mem_append_right s1 hr)

theorem EnvEqOn.update_self {regs : List Reg} {e1 e2 : Env} (r : Reg) (v : Int)
    (h : EnvEqOn (regs.filter (· != r)) e1 e2) :
    EnvEqOn regs (e1.update r v) (e2.update r v) := by
  intro x hx
  by_cases hxr : x = r
  · subst hxr; simp [Env.update]
  · simp [Env.update, hxr]
    apply h x
    simp [List.mem_filter, hx, hxr]

inductive Expr where
  | const (k : Int)
  | reg (r : Reg)
  | add (e1 e2 : Expr)
  | sub (e1 e2 : Expr)
  | mul (e1 e2 : Expr)
  | div (e1 e2 : Expr)
  deriving DecidableEq, Repr

def Expr.eval : Expr → Env → Option Int
  | .const k, _ => some k
  | .reg r, env => some (env r)
  | .add e1 e2, env =>
    match e1.eval env, e2.eval env with
    | some v1, some v2 => some (v1 + v2)
    | _, _ => none
  | .sub e1 e2, env =>
    match e1.eval env, e2.eval env with
    | some v1, some v2 => some (v1 - v2)
    | _, _ => none
  | .mul e1 e2, env =>
    match e1.eval env, e2.eval env with
    | some v1, some v2 => some (v1 * v2)
    | _, _ => none
  | .div e1 e2, env =>
    match e1.eval env, e2.eval env with
    | some v1, some v2 => if v2 == 0 then none else some (v1 / v2)
    | _, _ => none

def Expr.reads : Expr → List Reg
  | .const _ => []
  | .reg r => [r]
  | .add e1 e2 => e1.reads ++ e2.reads
  | .sub e1 e2 => e1.reads ++ e2.reads
  | .mul e1 e2 => e1.reads ++ e2.reads
  | .div e1 e2 => e1.reads ++ e2.reads

def Expr.isTotal : Expr → Bool
  | .const _ => true
  | .reg _ => true
  | .add e1 e2 => e1.isTotal && e2.isTotal
  | .sub e1 e2 => e1.isTotal && e2.isTotal
  | .mul e1 e2 => e1.isTotal && e2.isTotal
  | .div _ _ => false

def Expr.size : Expr → Nat
  | .const _ => 1
  | .reg _ => 1
  | .add e1 e2 => 1 + e1.size + e2.size
  | .sub e1 e2 => 1 + e1.size + e2.size
  | .mul e1 e2 => 1 + e1.size + e2.size
  | .div e1 e2 => 1 + e1.size + e2.size

theorem Expr.size_pos (e : Expr) : 1 ≤ e.size := by
  cases e <;> simp [Expr.size] <;> omega

theorem Expr.eval_eq_of_envEqOn (e : Expr) {e1 e2 : Env}
    (h : EnvEqOn e.reads e1 e2) : e.eval e1 = e.eval e2 := by
  induction e with
  | const _ => rfl
  | reg r =>
    simp only [Expr.eval]
    exact congrArg some (h r (by simp [Expr.reads]))
  | add a b iha ihb =>
    simp only [Expr.eval, Expr.reads] at h ⊢
    rw [iha h.of_append_left, ihb h.of_append_right]
  | sub a b iha ihb =>
    simp only [Expr.eval, Expr.reads] at h ⊢
    rw [iha h.of_append_left, ihb h.of_append_right]
  | mul a b iha ihb =>
    simp only [Expr.eval, Expr.reads] at h ⊢
    rw [iha h.of_append_left, ihb h.of_append_right]
  | div a b iha ihb =>
    simp only [Expr.eval, Expr.reads] at h ⊢
    rw [iha h.of_append_left, ihb h.of_append_right]

theorem Expr.eval_total_isSome (e : Expr) (ht : e.isTotal = true) (env : Env) :
    ∃ v, e.eval env = some v := by
  induction e with
  | const k => exact ⟨k, rfl⟩
  | reg r => exact ⟨env r, rfl⟩
  | add a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    rcases iha ht.1 with ⟨va, hva⟩
    rcases ihb ht.2 with ⟨vb, hvb⟩
    exact ⟨va + vb, by simp [Expr.eval, hva, hvb]⟩
  | sub a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    rcases iha ht.1 with ⟨va, hva⟩
    rcases ihb ht.2 with ⟨vb, hvb⟩
    exact ⟨va - vb, by simp [Expr.eval, hva, hvb]⟩
  | mul a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    rcases iha ht.1 with ⟨va, hva⟩
    rcases ihb ht.2 with ⟨vb, hvb⟩
    exact ⟨va * vb, by simp [Expr.eval, hva, hvb]⟩
  | div _ _ =>
    simp [Expr.isTotal] at ht

/-! ============================================================================
    Part 2: Structured IR, Observable Big-Step Semantics, & Framing Lemmas
    ============================================================================ -/

inductive Instr where
  | assign (dst : Reg) (rhs : Expr)
  | emit (e : Expr)
  | loop (iv : Reg) (trips : Nat) (body : List Instr)

mutual
  def instrDecEq : (a b : Instr) → Decidable (a = b)
    | .assign d1 r1, .assign d2 r2 =>
      match decEq d1 d2, decEq r1 r2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro h; injection h; exact h1 ‹_›)
      | _, isFalse h2 => isFalse (by intro h; injection h; exact h2 ‹_›)
    | .emit e1, .emit e2 =>
      match decEq e1 e2 with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro h; injection h; exact h ‹_›)
    | .loop iv1 t1 b1, .loop iv2 t2 b2 =>
      match decEq iv1 iv2, decEq t1 t2, blockDecEq b1 b2 with
      | isTrue h1, isTrue h2, isTrue h3 => isTrue (by rw [h1, h2, h3])
      | isFalse h1, _, _ => isFalse (by intro h; injection h; exact h1 ‹_›)
      | _, isFalse h2, _ => isFalse (by intro h; injection h; exact h2 ‹_›)
      | _, _, isFalse h3 => isFalse (by intro h; injection h; exact h3 ‹_›)
    | .assign _ _, .emit _ => isFalse (by intro h; cases h)
    | .assign _ _, .loop _ _ _ => isFalse (by intro h; cases h)
    | .emit _, .assign _ _ => isFalse (by intro h; cases h)
    | .emit _, .loop _ _ _ => isFalse (by intro h; cases h)
    | .loop _ _ _, .assign _ _ => isFalse (by intro h; cases h)
    | .loop _ _ _, .emit _ => isFalse (by intro h; cases h)

  def blockDecEq : (a b : List Instr) → Decidable (a = b)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match instrDecEq x y, blockDecEq xs ys with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro h; injection h; exact h1 ‹_›)
      | _, isFalse h2 => isFalse (by intro h; injection h; exact h2 ‹_›)
end

instance : DecidableEq Instr := instrDecEq

inductive Outcome where
  | ok (env : Env) (trace : Trace)
  | trap (trace : Trace)

inductive FunOutcome where
  | ok (retVal : Int) (trace : Trace)
  | trap (trace : Trace)
  deriving DecidableEq, Repr

structure FunctionIR where
  body : List Instr
  ret : Expr
  cryptosafe : Bool := false
  deriving DecidableEq

def runLoopSteps (step : Env → Trace → Outcome) (iv : Reg) :
    Nat → Nat → Env → Trace → Outcome
  | 0, _, env, tr => .ok env tr
  | n + 1, k, env, tr =>
    match step (env.update iv (Int.ofNat k)) tr with
    | .trap tr' => .trap tr'
    | .ok env' tr' => runLoopSteps step iv n (k + 1) env' tr'

mutual
  def execInstr : Instr → Env → Trace → Outcome
    | .assign dst rhs, env, tr =>
      match rhs.eval env with
      | some v => .ok (env.update dst v) tr
      | none => .trap tr
    | .emit e, env, tr =>
      match e.eval env with
      | some v => .ok env (tr ++ [v])
      | none => .trap tr
    | .loop iv trips body, env, tr =>
      runLoopSteps (execBlock body) iv trips 0 env tr

  def execBlock : List Instr → Env → Trace → Outcome
    | [], env, tr => .ok env tr
    | i :: rest, env, tr =>
      match execInstr i env tr with
      | .trap tr' => .trap tr'
      | .ok env' tr' => execBlock rest env' tr'
end

theorem execBlock_singleton (i : Instr) (env : Env) (tr : Trace) :
    execBlock [i] env tr = execInstr i env tr := by
  simp only [execBlock]
  cases execInstr i env tr <;> rfl

def FunctionIR.eval (fn : FunctionIR) (env : Env) : FunOutcome :=
  match execBlock fn.body env [] with
  | .trap tr => .trap tr
  | .ok env' tr =>
    match fn.ret.eval env' with
    | some v => .ok v tr
    | none => .trap tr

def SemEquiv (f1 f2 : FunctionIR) : Prop :=
  ∀ env, f1.eval env = f2.eval env

theorem SemEquiv.refl (f : FunctionIR) : SemEquiv f f :=
  fun _ => rfl

theorem SemEquiv.symm {f1 f2 : FunctionIR} (h : SemEquiv f1 f2) : SemEquiv f2 f1 :=
  fun env => (h env).symm

theorem SemEquiv.trans {f1 f2 f3 : FunctionIR}
    (h12 : SemEquiv f1 f2) (h23 : SemEquiv f2 f3) : SemEquiv f1 f3 :=
  fun env => (h12 env).trans (h23 env)

theorem execBlock_append (b1 b2 : List Instr) (env : Env) (tr : Trace) :
    execBlock (b1 ++ b2) env tr =
      match execBlock b1 env tr with
      | .trap tr' => .trap tr'
      | .ok env' tr' => execBlock b2 env' tr' := by
  induction b1 generalizing env tr with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, execBlock]
    cases execInstr i env tr with
    | trap tr' => rfl
    | ok env' tr' => exact ih env' tr'

mutual
  def instrWrites : Instr → List Reg
    | .assign dst _ => [dst]
    | .emit _ => []
    | .loop iv _ body => iv :: blockWrites body

  def blockWrites : List Instr → List Reg
    | [] => []
    | i :: rest => instrWrites i ++ blockWrites rest
end

mutual
  def instrReads : Instr → List Reg
    | .assign _ rhs => rhs.reads
    | .emit e => e.reads
    | .loop _ _ body => blockReads body

  def blockReads : List Instr → List Reg
    | [] => []
    | i :: rest => instrReads i ++ blockReads rest
end

theorem blockWrites_append (b1 b2 : List Instr) :
    blockWrites (b1 ++ b2) = blockWrites b1 ++ blockWrites b2 := by
  induction b1 with
  | nil => rfl
  | cons i rest ih => simp [blockWrites, ih, List.append_assoc]

theorem blockReads_append (b1 b2 : List Instr) :
    blockReads (b1 ++ b2) = blockReads b1 ++ blockReads b2 := by
  induction b1 with
  | nil => rfl
  | cons i rest ih => simp [blockReads, ih, List.append_assoc]

theorem runLoopSteps_congr {s1 s2 : Env → Trace → Outcome} (iv : Reg)
    (h : ∀ env tr, s1 env tr = s2 env tr) :
    ∀ n k env tr, runLoopSteps s1 iv n k env tr = runLoopSteps s2 iv n k env tr := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro k env tr
    simp only [runLoopSteps, h]
    cases s2 (env.update iv (Int.ofNat k)) tr with
    | trap tr' => rfl
    | ok env' tr' => exact ih (k + 1) env' tr'

theorem runLoopSteps_preserves_unwritten (step : Env → Trace → Outcome) (iv : Reg) :
    ∀ n k env tr env' tr' r, r ≠ iv →
      (∀ e t e' t', step e t = .ok e' t' → e' r = e r) →
      runLoopSteps step iv n k env tr = .ok env' tr' → env' r = env r := by
  intro n
  induction n with
  | zero =>
    intro k env tr env' tr' r _ _ hrun
    simp [runLoopSteps] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    rfl
  | succ n ih =>
    intro k env tr env' tr' r hriv hpres hrun
    simp only [runLoopSteps] at hrun
    split at hrun
    · cases hrun
    · rename_i env1 tr1 hst
      have h1 : env1 r = (env.update iv (Int.ofNat k)) r := hpres _ _ _ _ hst
      have h2 : env' r = env1 r := ih (k + 1) env1 tr1 env' tr' r hriv hpres hrun
      rw [h2, h1, Env.update_other _ _ _ _ hriv]

mutual
  theorem execInstr_preserves_unwritten :
      ∀ (i : Instr) (env env' : Env) (tr tr' : Trace) (r : Reg),
        r ∉ instrWrites i → execInstr i env tr = .ok env' tr' → env' r = env r
    | .assign dst rhs, env, env', tr, tr', r, hr, h => by
      simp only [instrWrites, List.mem_singleton] at hr
      simp only [execInstr] at h
      cases he : rhs.eval env with
      | none => simp [he] at h
      | some v =>
        simp [he] at h
        rcases h with ⟨rfl, rfl⟩
        exact Env.update_other env dst r v hr
    | .emit e, env, env', tr, tr', r, _, h => by
      simp only [execInstr] at h
      cases he : e.eval env with
      | none => simp [he] at h
      | some v =>
        simp [he] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
    | .loop iv trips body, env, env', tr, tr', r, hr, h => by
      simp only [instrWrites, List.mem_cons, not_or] at hr
      simp only [execInstr] at h
      refine runLoopSteps_preserves_unwritten (execBlock body) iv trips 0 env tr env' tr' r hr.1 ?_ h
      intro e t e' t' hst
      exact execBlock_preserves_unwritten body e e' t t' r hr.2 hst

  theorem execBlock_preserves_unwritten :
      ∀ (b : List Instr) (env env' : Env) (tr tr' : Trace) (r : Reg),
        r ∉ blockWrites b → execBlock b env tr = .ok env' tr' → env' r = env r
    | [], env, env', tr, tr', r, _, h => by
      simp [execBlock] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | i :: rest, env, env', tr, tr', r, hr, h => by
      simp only [blockWrites, List.mem_append, not_or] at hr
      simp only [execBlock] at h
      cases hi : execInstr i env tr with
      | trap tr1 => simp [hi] at h
      | ok env1 tr1 =>
        simp [hi] at h
        rw [execBlock_preserves_unwritten rest env1 env' tr1 tr' r hr.2 h,
            execInstr_preserves_unwritten i env env1 tr tr1 r hr.1 hi]
end

theorem runLoopSteps_commute_update (step : Env → Trace → Outcome) (iv r : Reg) (v : Int)
    (hriv : r ≠ iv)
    (hstep : ∀ env tr,
      step (env.update r v) tr =
        match step env tr with
        | .trap tr' => .trap tr'
        | .ok env' tr' => .ok (env'.update r v) tr') :
    ∀ n k env tr,
      runLoopSteps step iv n k (env.update r v) tr =
        match runLoopSteps step iv n k env tr with
        | .trap tr' => .trap tr'
        | .ok env' tr' => .ok (env'.update r v) tr' := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro k env tr
    simp only [runLoopSteps]
    rw [Env.update_comm env r iv v (Int.ofNat k) hriv, hstep]
    cases hst : step (env.update iv (Int.ofNat k)) tr with
    | trap tr1 => rfl
    | ok env1 tr1 => exact ih (k + 1) env1 tr1

mutual
  theorem execInstr_commute_update (r : Reg) (v : Int) :
      ∀ (i : Instr) (env : Env) (tr : Trace),
        r ∉ instrReads i → r ∉ instrWrites i →
        execInstr i (env.update r v) tr =
          match execInstr i env tr with
          | .trap tr' => .trap tr'
          | .ok env' tr' => .ok (env'.update r v) tr'
    | .assign dst rhs, env, tr, hnr, hnw => by
      simp only [instrReads] at hnr
      simp only [instrWrites, List.mem_singleton] at hnw
      have hev : rhs.eval (env.update r v) = rhs.eval env := by
        apply Expr.eval_eq_of_envEqOn
        intro x hx
        have hxr : x ≠ r := fun heq => hnr (heq ▸ hx)
        exact Env.update_other env r x v hxr
      simp only [execInstr, hev]
      cases rhs.eval env with
      | none => rfl
      | some val =>
        simp only []
        rw [Env.update_comm env r dst v val hnw]
    | .emit e, env, tr, hnr, _ => by
      simp only [instrReads] at hnr
      have hev : e.eval (env.update r v) = e.eval env := by
        apply Expr.eval_eq_of_envEqOn
        intro x hx
        have hxr : x ≠ r := fun heq => hnr (heq ▸ hx)
        exact Env.update_other env r x v hxr
      simp only [execInstr, hev]
      cases e.eval env <;> rfl
    | .loop iv trips body, env, tr, hnr, hnw => by
      simp only [instrReads] at hnr
      simp only [instrWrites, List.mem_cons, not_or] at hnw
      simp only [execInstr]
      exact runLoopSteps_commute_update (execBlock body) iv r v hnw.1
        (fun e t => execBlock_commute_update r v body e t hnr hnw.2) trips 0 env tr

  theorem execBlock_commute_update (r : Reg) (v : Int) :
      ∀ (b : List Instr) (env : Env) (tr : Trace),
        r ∉ blockReads b → r ∉ blockWrites b →
        execBlock b (env.update r v) tr =
          match execBlock b env tr with
          | .trap tr' => .trap tr'
          | .ok env' tr' => .ok (env'.update r v) tr'
    | [], _, _, _, _ => rfl
    | i :: rest, env, tr, hnr, hnw => by
      simp only [blockReads, List.mem_append, not_or] at hnr
      simp only [blockWrites, List.mem_append, not_or] at hnw
      simp only [execBlock]
      rw [execInstr_commute_update r v i env tr hnr.1 hnw.1]
      cases execInstr i env tr with
      | trap tr1 => rfl
      | ok env1 tr1 => exact execBlock_commute_update r v rest env1 tr1 hnr.2 hnw.2
end

/-! ============================================================================
    Part 3: AST Potential Function (for Termination & Monotonicity)
    ============================================================================ -/

mutual
  def instrWeight (depth : Nat) : Instr → Nat
    | .assign _ rhs => (depth + 1) + rhs.size
    | .emit e => (depth + 1) + e.size
    | .loop _ _ body => (depth + 1) + blockWeight (depth + 1) body

  def blockWeight (depth : Nat) : List Instr → Nat
    | [] => 0
    | i :: rest => instrWeight depth i + blockWeight depth rest
end

def FunctionIR.potential (fn : FunctionIR) : Nat :=
  blockWeight 0 fn.body + fn.ret.size

theorem instrWeight_pos (d : Nat) (i : Instr) : 1 ≤ instrWeight d i := by
  cases i <;> simp [instrWeight] <;> omega

theorem blockWeight_append (d : Nat) (b1 b2 : List Instr) :
    blockWeight d (b1 ++ b2) = blockWeight d b1 + blockWeight d b2 := by
  induction b1 with
  | nil => simp [blockWeight]
  | cons i rest ih => simp [blockWeight, ih, Nat.add_assoc]

/-! ============================================================================
    Part 4: Pass 1 — Peephole Algebraic Simplification (`peepholePass`)
    ============================================================================ -/

def peepholeAdd (a b : Expr) : Expr :=
  match a, b with
  | .const x, .const y => .const (x + y)
  | .const 0, x => x
  | x, .const 0 => x
  | a, b => .add a b

def peepholeSub (a b : Expr) : Expr :=
  match a, b with
  | .const x, .const y => .const (x - y)
  | x, .const 0 => x
  | .reg r1, .reg r2 => if r1 == r2 then .const 0 else .sub (.reg r1) (.reg r2)
  | a, b => .sub a b

def peepholeMul (a b : Expr) : Expr :=
  match a, b with
  | .const x, .const y => .const (x * y)
  | .const 1, x => x
  | x, .const 1 => x
  | .const 0, x => if x.isTotal then .const 0 else .mul (.const 0) x
  | x, .const 0 => if x.isTotal then .const 0 else .mul x (.const 0)
  | a, b => .mul a b

def peepholeDiv (a b : Expr) : Expr :=
  match a, b with
  | .const x, .const y => if y == 0 then .div (.const x) (.const y) else .const (x / y)
  | x, .const 1 => x
  | a, b => .div a b

def peepholeExpr : Expr → Expr
  | .const k => .const k
  | .reg r => .reg r
  | .add e1 e2 => peepholeAdd (peepholeExpr e1) (peepholeExpr e2)
  | .sub e1 e2 => peepholeSub (peepholeExpr e1) (peepholeExpr e2)
  | .mul e1 e2 => peepholeMul (peepholeExpr e1) (peepholeExpr e2)
  | .div e1 e2 => peepholeDiv (peepholeExpr e1) (peepholeExpr e2)

theorem peepholeAdd_eval (a b : Expr) (env : Env) :
    (peepholeAdd a b).eval env = (Expr.add a b).eval env := by
  unfold peepholeAdd
  split
  · rfl
  · simp [Expr.eval]; cases b.eval env <;> simp
  · simp [Expr.eval]; cases a.eval env <;> simp
  · rfl

theorem peepholeSub_eval (a b : Expr) (env : Env) :
    (peepholeSub a b).eval env = (Expr.sub a b).eval env := by
  unfold peepholeSub
  split
  · rfl
  · simp [Expr.eval]; cases a.eval env <;> simp
  · rename_i r1 r2
    by_cases h : r1 = r2
    · subst h; simp [Expr.eval]
    · simp [Expr.eval, h]
  · rfl

theorem peepholeMul_eval (a b : Expr) (env : Env) :
    (peepholeMul a b).eval env = (Expr.mul a b).eval env := by
  unfold peepholeMul
  split
  · rfl
  · simp [Expr.eval]; cases b.eval env <;> simp
  · simp [Expr.eval]; cases a.eval env <;> simp
  · by_cases ht : b.isTotal = true
    · rcases Expr.eval_total_isSome b ht env with ⟨vb, hvb⟩
      simp [Expr.eval, ht, hvb]
    · simp [ht]
  · by_cases ht : a.isTotal = true
    · rcases Expr.eval_total_isSome a ht env with ⟨va, hva⟩
      simp [Expr.eval, ht, hva]
    · simp [ht]
  · rfl

theorem peepholeDiv_eval (a b : Expr) (env : Env) :
    (peepholeDiv a b).eval env = (Expr.div a b).eval env := by
  unfold peepholeDiv
  split
  · rename_i x y
    by_cases hy : y = 0
    · subst hy; simp [Expr.eval]
    · simp [Expr.eval, hy]
  · simp [Expr.eval]; cases a.eval env <;> simp
  · rfl

theorem peepholeExpr_eval (e : Expr) (env : Env) :
    (peepholeExpr e).eval env = e.eval env := by
  induction e with
  | const _ => rfl
  | reg _ => rfl
  | add e1 e2 ih1 ih2 =>
    simp only [peepholeExpr, peepholeAdd_eval, Expr.eval, ih1, ih2]
  | sub e1 e2 ih1 ih2 =>
    simp only [peepholeExpr, peepholeSub_eval, Expr.eval, ih1, ih2]
  | mul e1 e2 ih1 ih2 =>
    simp only [peepholeExpr, peepholeMul_eval, Expr.eval, ih1, ih2]
  | div e1 e2 ih1 ih2 =>
    simp only [peepholeExpr, peepholeDiv_eval, Expr.eval, ih1, ih2]

theorem peepholeAdd_size_le (a b : Expr) : (peepholeAdd a b).size ≤ 1 + a.size + b.size := by
  unfold peepholeAdd
  split <;> simp [Expr.size] <;> omega

theorem peepholeSub_size_le (a b : Expr) : (peepholeSub a b).size ≤ 1 + a.size + b.size := by
  unfold peepholeSub
  split
  · simp [Expr.size]
  · simp [Expr.size]; omega
  · split <;> simp [Expr.size]
  · simp [Expr.size]

theorem peepholeMul_size_le (a b : Expr) : (peepholeMul a b).size ≤ 1 + a.size + b.size := by
  unfold peepholeMul
  split
  · simp [Expr.size]
  · simp [Expr.size]
  · simp [Expr.size]; omega
  · split <;> (simp [Expr.size]; try omega)
  · split <;> (simp [Expr.size]; try omega)
  · simp [Expr.size]

theorem peepholeDiv_size_le (a b : Expr) : (peepholeDiv a b).size ≤ 1 + a.size + b.size := by
  unfold peepholeDiv
  split
  · split <;> simp [Expr.size]
  · simp [Expr.size]; omega
  · simp [Expr.size]

theorem peepholeExpr_size_le (e : Expr) : (peepholeExpr e).size ≤ e.size := by
  induction e with
  | const _ => exact Nat.le_refl _
  | reg _ => exact Nat.le_refl _
  | add e1 e2 ih1 ih2 =>
    have h := peepholeAdd_size_le (peepholeExpr e1) (peepholeExpr e2)
    simp only [peepholeExpr, Expr.size] at h ⊢; omega
  | sub e1 e2 ih1 ih2 =>
    have h := peepholeSub_size_le (peepholeExpr e1) (peepholeExpr e2)
    simp only [peepholeExpr, Expr.size] at h ⊢; omega
  | mul e1 e2 ih1 ih2 =>
    have h := peepholeMul_size_le (peepholeExpr e1) (peepholeExpr e2)
    simp only [peepholeExpr, Expr.size] at h ⊢; omega
  | div e1 e2 ih1 ih2 =>
    have h := peepholeDiv_size_le (peepholeExpr e1) (peepholeExpr e2)
    simp only [peepholeExpr, Expr.size] at h ⊢; omega

mutual
  def peepholeInstr : Instr → Instr
    | .assign dst rhs => .assign dst (peepholeExpr rhs)
    | .emit e => .emit (peepholeExpr e)
    | .loop iv trips body => .loop iv trips (peepholeBlock body)

  def peepholeBlock : List Instr → List Instr
    | [] => []
    | i :: rest => peepholeInstr i :: peepholeBlock rest
end

def peepholePass (fn : FunctionIR) : FunctionIR :=
  { fn with body := peepholeBlock fn.body, ret := peepholeExpr fn.ret }

mutual
  theorem peepholeInstr_sound :
      ∀ (i : Instr) (env : Env) (tr : Trace),
        execInstr (peepholeInstr i) env tr = execInstr i env tr
    | .assign dst rhs, env, tr => by
      simp [peepholeInstr, execInstr, peepholeExpr_eval]
    | .emit e, env, tr => by
      simp [peepholeInstr, execInstr, peepholeExpr_eval]
    | .loop iv trips body, env, tr => by
      simp only [peepholeInstr, execInstr]
      exact runLoopSteps_congr iv (peepholeBlock_sound body) trips 0 env tr

  theorem peepholeBlock_sound :
      ∀ (b : List Instr) (env : Env) (tr : Trace),
        execBlock (peepholeBlock b) env tr = execBlock b env tr
    | [], _, _ => rfl
    | i :: rest, env, tr => by
      simp only [peepholeBlock, execBlock, peepholeInstr_sound i]
      cases execInstr i env tr with
      | trap tr' => rfl
      | ok env' tr' => exact peepholeBlock_sound rest env' tr'
end

theorem peepholePass_sound (fn : FunctionIR) : SemEquiv (peepholePass fn) fn := by
  intro env
  simp only [peepholePass, FunctionIR.eval, peepholeBlock_sound]
  cases execBlock fn.body env [] with
  | trap tr => rfl
  | ok env' tr => simp [peepholeExpr_eval]

mutual
  theorem peepholeInstr_weight_le :
      ∀ (i : Instr) (d : Nat), instrWeight d (peepholeInstr i) ≤ instrWeight d i
    | .assign _ rhs, d =>
      Nat.add_le_add_left (peepholeExpr_size_le rhs) (d + 1)
    | .emit e, d =>
      Nat.add_le_add_left (peepholeExpr_size_le e) (d + 1)
    | .loop _ _ body, d =>
      Nat.add_le_add_left (peepholeBlock_weight_le body (d + 1)) (d + 1)

  theorem peepholeBlock_weight_le :
      ∀ (b : List Instr) (d : Nat), blockWeight d (peepholeBlock b) ≤ blockWeight d b
    | [], _ => Nat.le_refl 0
    | i :: rest, d =>
      Nat.add_le_add (peepholeInstr_weight_le i d) (peepholeBlock_weight_le rest d)
end

theorem peepholePass_potential_le (fn : FunctionIR) :
    (peepholePass fn).potential ≤ fn.potential :=
  Nat.add_le_add (peepholeBlock_weight_le fn.body 0) (peepholeExpr_size_le fn.ret)

/-! ============================================================================
    Part 5: Pass 2 — Global Value Numbering (`gvnPass`)
    ============================================================================ -/

abbrev ValTable := List (Reg × Expr)

def ValTable.Valid (tbl : ValTable) (env : Env) : Prop :=
  ∀ r e, (r, e) ∈ tbl → e.eval env = some (env r)

def ValTable.lookup (tbl : ValTable) (target : Expr) : Option Reg :=
  match tbl with
  | [] => none
  | (r, e) :: rest => if e == target then some r else ValTable.lookup rest target

def ValTable.kill (tbl : ValTable) (killed : List Reg) : ValTable :=
  tbl.filter (fun p => !(p.1 ∈ killed) && !p.2.reads.any (fun r => r ∈ killed))

def gvnRewriteExpr (tbl : ValTable) (e : Expr) : Expr :=
  match tbl.lookup e with
  | some r => .reg r
  | none => e

theorem ValTable.lookup_mem {tbl : ValTable} {target : Expr} {r : Reg}
    (h : tbl.lookup target = some r) : (r, target) ∈ tbl := by
  induction tbl with
  | nil => simp [ValTable.lookup] at h
  | cons p rest ih =>
    rcases p with ⟨r0, e0⟩
    simp only [ValTable.lookup] at h
    by_cases he : e0 == target
    · simp [he] at h
      have heq : e0 = target := eq_of_beq he
      subst heq; subst h
      exact List.mem_cons_self
    · simp [he] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem gvnRewriteExpr_eval {tbl : ValTable} {env : Env} (hv : tbl.Valid env) (e : Expr) :
    (gvnRewriteExpr tbl e).eval env = e.eval env := by
  simp only [gvnRewriteExpr]
  cases hl : tbl.lookup e with
  | none => rfl
  | some r =>
    have hmem := ValTable.lookup_mem hl
    have hev := hv r e hmem
    simp [Expr.eval, hev]

theorem gvnRewriteExpr_size_le (tbl : ValTable) (e : Expr) :
    (gvnRewriteExpr tbl e).size ≤ e.size := by
  simp only [gvnRewriteExpr]
  cases tbl.lookup e with
  | none => exact Nat.le_refl _
  | some _ => exact e.size_pos

theorem ValTable.kill_valid_of_agree {tbl : ValTable} {killed : List Reg} {env env' : Env}
    (hv : tbl.Valid env) (hagree : ∀ x, x ∉ killed → env' x = env x) :
    (tbl.kill killed).Valid env' := by
  intro r e hmem
  simp only [ValTable.kill, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hmem
  rcases hmem with ⟨hin, hnotr, hnotreads⟩
  have hr : r ∉ killed := by
    intro hc
    have htrue : decide (r ∈ killed) = true := decide_eq_true hc
    simp [htrue] at hnotr
  have heq : e.eval env' = e.eval env := by
    apply Expr.eval_eq_of_envEqOn
    intro x hx
    apply hagree x
    intro hc
    have hany : e.reads.any (fun y => decide (y ∈ killed)) = true :=
      List.any_eq_true.mpr ⟨x, hx, decide_eq_true hc⟩
    simp [hany] at hnotreads
  rw [heq, hv r e hin, hagree r hr]

theorem ValTable.kill_singleton_valid_update {tbl : ValTable} {env : Env}
    (hv : tbl.Valid env) (dst : Reg) (v : Int) :
    (tbl.kill [dst]).Valid (env.update dst v) := by
  apply ValTable.kill_valid_of_agree hv
  intro x hx
  have hxd : x ≠ dst := fun heq => hx (by simp [heq])
  exact Env.update_other env dst x v hxd

mutual
  def gvnInstr (tbl : ValTable) : Instr → Instr × ValTable
    | .assign dst rhs =>
      let rhs' := gvnRewriteExpr tbl rhs
      let tbl1 := tbl.kill [dst]
      let tbl2 := if !(dst ∈ rhs'.reads) then (dst, rhs') :: tbl1 else tbl1
      (.assign dst rhs', tbl2)
    | .emit e =>
      (.emit (gvnRewriteExpr tbl e), tbl)
    | .loop iv trips body =>
      let (body', _) := gvnBlock [] body
      (.loop iv trips body', tbl.kill (iv :: blockWrites body))

  def gvnBlock (tbl : ValTable) : List Instr → List Instr × ValTable
    | [] => ([], tbl)
    | i :: rest =>
      let (i', tbl1) := gvnInstr tbl i
      let (rest', tbl2) := gvnBlock tbl1 rest
      (i' :: rest', tbl2)
end

def gvnPass (fn : FunctionIR) : FunctionIR :=
  let (body', tblEnd) := gvnBlock [] fn.body
  { fn with body := body', ret := gvnRewriteExpr tblEnd fn.ret }

mutual
  theorem gvnInstr_sound :
      ∀ (i : Instr) (tbl : ValTable) (env : Env) (tr : Trace),
        tbl.Valid env →
        execInstr (gvnInstr tbl i).1 env tr = execInstr i env tr ∧
        ∀ env' tr', execInstr i env tr = .ok env' tr' → (gvnInstr tbl i).2.Valid env'
    | .assign dst rhs, tbl, env, tr, hv => by
      simp only [gvnInstr]
      have hev : (gvnRewriteExpr tbl rhs).eval env = rhs.eval env := gvnRewriteExpr_eval hv rhs
      constructor
      · simp [execInstr, hev]
      · intro env' tr' hok
        simp only [execInstr] at hok
        cases hrhs : rhs.eval env with
        | none => simp [hrhs] at hok
        | some v =>
          simp [hrhs] at hok
          rcases hok with ⟨rfl, rfl⟩
          have hv1 : (tbl.kill [dst]).Valid (env.update dst v) :=
            ValTable.kill_singleton_valid_update hv dst v
          split
          · rename_i hnotmem
            intro r e hmem
            rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
            · have hnot : dst ∉ (gvnRewriteExpr tbl rhs).reads := by
                intro hc; simp [hc] at hnotmem
              have heq : (gvnRewriteExpr tbl rhs).eval (env.update dst v) =
                         (gvnRewriteExpr tbl rhs).eval env := by
                apply Expr.eval_eq_of_envEqOn
                intro x hx
                have hxd : x ≠ dst := fun heq => hnot (heq ▸ hx)
                exact Env.update_other env dst x v hxd
              rw [heq, hev, hrhs, Env.update_same]
            · exact hv1 r e htail
          · exact hv1
    | .emit e, tbl, env, tr, hv => by
      simp only [gvnInstr]
      have hev : (gvnRewriteExpr tbl e).eval env = e.eval env := gvnRewriteExpr_eval hv e
      constructor
      · simp [execInstr, hev]
      · intro env' tr' hok
        simp only [execInstr] at hok
        cases he : e.eval env with
        | none => simp [he] at hok
        | some v =>
          simp [he] at hok
          rcases hok with ⟨rfl, rfl⟩
          exact hv
    | .loop iv trips body, tbl, env, tr, hv => by
      simp only [gvnInstr]
      have hbody : ∀ e t, execBlock (gvnBlock [] body).1 e t = execBlock body e t := by
        intro e t
        exact (gvnBlock_sound body [] e t (fun _ _ h => by simp at h)).1
      constructor
      · simp only [execInstr]
        exact runLoopSteps_congr iv hbody trips 0 env tr
      · intro env' tr' hok
        apply ValTable.kill_valid_of_agree hv
        intro x hx
        exact execInstr_preserves_unwritten (.loop iv trips body) env env' tr tr' x hx hok

  theorem gvnBlock_sound :
      ∀ (b : List Instr) (tbl : ValTable) (env : Env) (tr : Trace),
        tbl.Valid env →
        execBlock (gvnBlock tbl b).1 env tr = execBlock b env tr ∧
        ∀ env' tr', execBlock b env tr = .ok env' tr' → (gvnBlock tbl b).2.Valid env'
    | [], tbl, env, tr, hv =>
      ⟨rfl, fun _ _ hok => by cases hok; exact hv⟩
    | i :: rest, tbl, env, tr, hv => by
      simp only [gvnBlock, execBlock]
      have h1 := gvnInstr_sound i tbl env tr hv
      constructor
      · rw [h1.1]
        cases hi : execInstr i env tr with
        | trap tr1 => rfl
        | ok env1 tr1 => exact (gvnBlock_sound rest (gvnInstr tbl i).2 env1 tr1 (h1.2 env1 tr1 hi)).1
      · intro env' tr' hok
        cases hi : execInstr i env tr with
        | trap tr1 => simp [hi] at hok
        | ok env1 tr1 =>
          simp [hi] at hok
          exact (gvnBlock_sound rest (gvnInstr tbl i).2 env1 tr1 (h1.2 env1 tr1 hi)).2 env' tr' hok
end

theorem gvnPass_sound (fn : FunctionIR) : SemEquiv (gvnPass fn) fn := by
  intro env
  simp only [gvnPass, FunctionIR.eval]
  have h := gvnBlock_sound fn.body [] env [] (fun _ _ hmem => by simp at hmem)
  rw [h.1]
  cases hrun : execBlock fn.body env [] with
  | trap tr => rfl
  | ok env' tr =>
    have hvend := h.2 env' tr hrun
    simp [gvnRewriteExpr_eval hvend]

mutual
  theorem gvnInstr_weight_le :
      ∀ (i : Instr) (tbl : ValTable) (d : Nat),
        instrWeight d (gvnInstr tbl i).1 ≤ instrWeight d i
    | .assign _ rhs, tbl, d =>
      Nat.add_le_add_left (gvnRewriteExpr_size_le tbl rhs) (d + 1)
    | .emit e, tbl, d =>
      Nat.add_le_add_left (gvnRewriteExpr_size_le tbl e) (d + 1)
    | .loop _ _ body, _, d =>
      Nat.add_le_add_left (gvnBlock_weight_le body [] (d + 1)) (d + 1)

  theorem gvnBlock_weight_le :
      ∀ (b : List Instr) (tbl : ValTable) (d : Nat),
        blockWeight d (gvnBlock tbl b).1 ≤ blockWeight d b
    | [], _, _ => Nat.le_refl 0
    | i :: rest, tbl, d =>
      Nat.add_le_add (gvnInstr_weight_le i tbl d) (gvnBlock_weight_le rest (gvnInstr tbl i).2 d)
end

theorem gvnPass_potential_le (fn : FunctionIR) :
    (gvnPass fn).potential ≤ fn.potential :=
  Nat.add_le_add (gvnBlock_weight_le fn.body [] 0)
    (gvnRewriteExpr_size_le (gvnBlock [] fn.body).2 fn.ret)

/-! ============================================================================
    Part 6: Pass 3 — Loop-Invariant Code Motion (`licmPass`)
    ============================================================================ -/

def canHoistAssign (iv : Reg) (allWrites : List Reg) (priorReads : List Reg)
    (otherWrites : List Reg) (dst : Reg) (rhs : Expr) : Bool :=
  rhs.isTotal &&
  (dst != iv) &&
  !(iv ∈ rhs.reads) &&
  !(dst ∈ rhs.reads) &&
  rhs.reads.all (fun r => !(r ∈ allWrites)) &&
  !(dst ∈ priorReads) &&
  !(dst ∈ otherWrites)

theorem licm_loop_tail_eq (iv dst : Reg) (rhs : Expr) (v : Int)
    (pre post : List Instr)
    (hdst_iv : dst ≠ iv)
    (hiv_rhs : iv ∉ rhs.reads)
    (hrhs_pre : ∀ r, r ∈ rhs.reads → r ∉ blockWrites pre)
    (hrhs_post : ∀ r, r ∈ rhs.reads → r ∉ blockWrites post)
    (hdst_pre_w : dst ∉ blockWrites pre)
    (hdst_post_w : dst ∉ blockWrites post) :
    ∀ n k env tr,
      rhs.eval env = some v →
      env dst = v →
      runLoopSteps (execBlock (pre ++ post)) iv n k env tr =
      runLoopSteps (execBlock (pre ++ (.assign dst rhs :: post))) iv n k env tr := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro k env tr hval hdst
    simp only [runLoopSteps, execBlock_append]
    have hval0 : rhs.eval (env.update iv (Int.ofNat k)) = some v := by
      rw [← hval]
      apply Expr.eval_eq_of_envEqOn
      intro x hx
      have hxiv : x ≠ iv := fun heq => hiv_rhs (heq ▸ hx)
      exact Env.update_other env iv x (Int.ofNat k) hxiv
    have hdst0 : (env.update iv (Int.ofNat k)) dst = v := by
      rw [Env.update_other env iv dst (Int.ofNat k) hdst_iv, hdst]
    cases hpre : execBlock pre (env.update iv (Int.ofNat k)) tr with
    | trap tr1 => rfl
    | ok env1 tr1 =>
      have hval1 : rhs.eval env1 = some v := by
        rw [← hval0]
        apply Expr.eval_eq_of_envEqOn
        intro x hx
        exact execBlock_preserves_unwritten pre (env.update iv (Int.ofNat k)) env1 tr tr1 x
          (hrhs_pre x hx) hpre
      have hdst1 : env1 dst = v := by
        rw [execBlock_preserves_unwritten pre (env.update iv (Int.ofNat k)) env1 tr tr1 dst
          hdst_pre_w hpre, hdst0]
      have hnoop : env1.update dst v = env1 := by
        rw [← hdst1, Env.update_id]
      simp only [execBlock, execInstr, hval1, hnoop]
      cases hpost : execBlock post env1 tr1 with
      | trap tr2 => rfl
      | ok env2 tr2 =>
        have hval2 : rhs.eval env2 = some v := by
          rw [← hval1]
          apply Expr.eval_eq_of_envEqOn
          intro x hx
          exact execBlock_preserves_unwritten post env1 env2 tr1 tr2 x (hrhs_post x hx) hpost
        have hdst2 : env2 dst = v := by
          rw [execBlock_preserves_unwritten post env1 env2 tr1 tr2 dst hdst_post_w hpost, hdst1]
        exact ih (k + 1) env2 tr2 hval2 hdst2

theorem licm_hoist_one_sound (iv dst : Reg) (rhs : Expr) (n : Nat)
    (pre post : List Instr) (env : Env) (tr : Trace)
    (htot : rhs.isTotal = true)
    (hdst_iv : dst ≠ iv)
    (hiv_rhs : iv ∉ rhs.reads)
    (hdst_rhs : dst ∉ rhs.reads)
    (hrhs_pre : ∀ r, r ∈ rhs.reads → r ∉ blockWrites pre)
    (hrhs_post : ∀ r, r ∈ rhs.reads → r ∉ blockWrites post)
    (hdst_pre_r : dst ∉ blockReads pre)
    (hdst_pre_w : dst ∉ blockWrites pre)
    (hdst_post_w : dst ∉ blockWrites post) :
    execBlock [.assign dst rhs, .loop iv (n + 1) (pre ++ post)] env tr =
    execBlock [.loop iv (n + 1) (pre ++ (.assign dst rhs :: post))] env tr := by
  rcases Expr.eval_total_isSome rhs htot env with ⟨v, hv⟩
  have h_lhs : execBlock [.assign dst rhs, .loop iv (n + 1) (pre ++ post)] env tr =
      execInstr (.loop iv (n + 1) (pre ++ post)) (env.update dst v) tr := by
    simp only [execBlock, execInstr, hv]
    cases runLoopSteps (execBlock (pre ++ post)) iv (n + 1) 0 (env.update dst v) tr <;> rfl
  rw [h_lhs, execBlock_singleton]
  simp only [execInstr, runLoopSteps, execBlock_append]
  rw [Env.update_comm env dst iv v (Int.ofNat 0) hdst_iv]
  rw [execBlock_commute_update dst v pre (env.update iv (Int.ofNat 0)) tr hdst_pre_r hdst_pre_w]
  have hval0 : rhs.eval (env.update iv (Int.ofNat 0)) = some v := by
    rw [← hv]
    apply Expr.eval_eq_of_envEqOn
    intro x hx
    have hxiv : x ≠ iv := fun heq => hiv_rhs (heq ▸ hx)
    exact Env.update_other env iv x (Int.ofNat 0) hxiv
  cases hpre : execBlock pre (env.update iv (Int.ofNat 0)) tr with
  | trap tr1 => rfl
  | ok env1 tr1 =>
    have hval1 : rhs.eval env1 = some v := by
      rw [← hval0]
      apply Expr.eval_eq_of_envEqOn
      intro x hx
      exact execBlock_preserves_unwritten pre (env.update iv (Int.ofNat 0)) env1 tr tr1 x
        (hrhs_pre x hx) hpre
    simp only [execBlock, execInstr, hval1]
    cases hpost : execBlock post (env1.update dst v) tr1 with
    | trap tr2 => rfl
    | ok env2 tr2 =>
      have hval1u : rhs.eval (env1.update dst v) = some v := by
        rw [← hval1]
        apply Expr.eval_eq_of_envEqOn
        intro x hx
        have hxd : x ≠ dst := fun heq => hdst_rhs (heq ▸ hx)
        exact Env.update_other env1 dst x v hxd
      have hval2 : rhs.eval env2 = some v := by
        rw [← hval1u]
        apply Expr.eval_eq_of_envEqOn
        intro x hx
        exact execBlock_preserves_unwritten post (env1.update dst v) env2 tr1 tr2 x
          (hrhs_post x hx) hpost
      have hdst2 : env2 dst = v := by
        rw [execBlock_preserves_unwritten post (env1.update dst v) env2 tr1 tr2 dst
          hdst_post_w hpost, Env.update_same]
      exact licm_loop_tail_eq iv dst rhs v pre post hdst_iv hiv_rhs hrhs_pre hrhs_post
        hdst_pre_w hdst_post_w n 1 env2 tr2 hval2 hdst2

def licmHoistScan (iv : Reg) (allWrites : List Reg)
    (pre : List Instr) (priorReads : List Reg) : List Instr → List Instr × List Instr
  | [] => ([], pre)
  | i :: rest =>
    match i with
    | .assign dst rhs =>
      if canHoistAssign iv allWrites priorReads (blockWrites pre ++ blockWrites rest) dst rhs then
        let (hoisted, rem) := licmHoistScan iv allWrites pre priorReads rest
        (.assign dst rhs :: hoisted, rem)
      else
        licmHoistScan iv allWrites (pre ++ [i]) (priorReads ++ instrReads i) rest
    | _ =>
      licmHoistScan iv allWrites (pre ++ [i]) (priorReads ++ instrReads i) rest

theorem licmHoistScan_sound (iv : Reg) (n : Nat) (allWrites : List Reg) :
    ∀ (rest pre : List Instr) (env : Env) (tr : Trace),
      (∀ r, r ∈ blockWrites (pre ++ rest) → r ∈ allWrites) →
      let (hoisted, rem) := licmHoistScan iv allWrites pre (blockReads pre) rest
      execBlock (hoisted ++ [.loop iv (n + 1) rem]) env tr =
      execBlock [.loop iv (n + 1) (pre ++ rest)] env tr := by
  intro rest
  induction rest with
  | nil =>
    intro pre env tr _
    simp [licmHoistScan]
  | cons i tail ih =>
    intro pre env tr hsub
    cases i with
    | emit e =>
      simp only [licmHoistScan]
      have hr : blockReads pre ++ instrReads (.emit e) = blockReads (pre ++ [.emit e]) := by
        rw [blockReads_append]; simp [blockReads]
      rw [hr]
      have hsub' : ∀ r, r ∈ blockWrites ((pre ++ [.emit e]) ++ tail) → r ∈ allWrites := by
        simpa [List.append_assoc, List.singleton_append] using hsub
      have h := ih (pre ++ [.emit e]) env tr hsub'
      simp only [List.append_assoc, List.singleton_append] at h
      exact h
    | loop iv2 t2 b2 =>
      simp only [licmHoistScan]
      have hr : blockReads pre ++ instrReads (.loop iv2 t2 b2) =
                blockReads (pre ++ [.loop iv2 t2 b2]) := by
        rw [blockReads_append]; simp [blockReads]
      rw [hr]
      have hsub' : ∀ r, r ∈ blockWrites ((pre ++ [.loop iv2 t2 b2]) ++ tail) → r ∈ allWrites := by
        simpa [List.append_assoc, List.singleton_append] using hsub
      have h := ih (pre ++ [.loop iv2 t2 b2]) env tr hsub'
      simp only [List.append_assoc, List.singleton_append] at h
      exact h
    | assign dst rhs =>
      simp only [licmHoistScan]
      by_cases hc : canHoistAssign iv allWrites (blockReads pre)
                      (blockWrites pre ++ blockWrites tail) dst rhs = true
      · simp only [hc, ↓reduceIte]
        have hcan := hc
        simp only [canHoistAssign, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
          List.all_eq_true, decide_eq_false_iff_not, List.mem_append, not_or] at hcan
        rcases hcan with ⟨⟨⟨⟨⟨⟨htot, hdst_iv⟩, hiv_rhs⟩, hdst_rhs⟩, hrhs_all⟩,
          hdst_pre_r⟩, ⟨hdst_pre_w, hdst_post_w⟩⟩
        have hrhs_pre : ∀ r, r ∈ rhs.reads → r ∉ blockWrites pre := by
          intro r hr hmem
          exact hrhs_all r hr (hsub r (by
            rw [blockWrites_append]; exact List.mem_append_left _ hmem))
        have hrhs_post : ∀ r, r ∈ rhs.reads → r ∉ blockWrites tail := by
          intro r hr hmem
          exact hrhs_all r hr (hsub r (by
            rw [blockWrites_append]
            exact List.mem_append_right _ (by simp [blockWrites, hmem])))
        have hsub_tail : ∀ r, r ∈ blockWrites (pre ++ tail) → r ∈ allWrites := by
          intro r hmem
          apply hsub r
          rw [blockWrites_append] at hmem ⊢
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (by simp [blockWrites, h2])
        rcases Expr.eval_total_isSome rhs htot env with ⟨v, hv⟩
        simp only [List.cons_append, execBlock, execInstr, hv]
        have hih := ih pre (env.update dst v) tr hsub_tail
        rw [hih]
        have h1 := licm_hoist_one_sound iv dst rhs n pre tail env tr
          htot hdst_iv hiv_rhs hdst_rhs hrhs_pre hrhs_post hdst_pre_r hdst_pre_w hdst_post_w
        simpa [execBlock, execInstr, hv] using h1
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hr : blockReads pre ++ instrReads (.assign dst rhs) =
                  blockReads (pre ++ [.assign dst rhs]) := by
          rw [blockReads_append]; simp [blockReads]
        rw [hr]
        have hsub' : ∀ r, r ∈ blockWrites ((pre ++ [.assign dst rhs]) ++ tail) → r ∈ allWrites := by
          simpa [List.append_assoc, List.singleton_append] using hsub
        have h := ih (pre ++ [.assign dst rhs]) env tr hsub'
        simp only [List.append_assoc, List.singleton_append] at h
        exact h

theorem licmHoistScan_weight_le (iv : Reg) (allWrites : List Reg) (d : Nat) :
    ∀ (rest pre : List Instr) (priorReads : List Reg),
      let (hoisted, rem) := licmHoistScan iv allWrites pre priorReads rest
      (hoisted = [] → rem = pre ++ rest) ∧
      blockWeight d hoisted + blockWeight (d + 1) rem ≤ blockWeight (d + 1) (pre ++ rest) ∧
      (hoisted ≠ [] → blockWeight d hoisted + blockWeight (d + 1) rem < blockWeight (d + 1) (pre ++ rest)) := by
  intro rest
  induction rest with
  | nil =>
    intro pre priorReads
    simp [licmHoistScan, blockWeight]
  | cons i tail ih =>
    intro pre priorReads
    cases i with
    | emit e =>
      have h := ih (pre ++ [.emit e]) (priorReads ++ instrReads (.emit e))
      simpa [licmHoistScan, List.append_assoc, List.singleton_append] using h
    | loop iv2 t2 b2 =>
      have h := ih (pre ++ [.loop iv2 t2 b2]) (priorReads ++ instrReads (.loop iv2 t2 b2))
      simpa [licmHoistScan, List.append_assoc, List.singleton_append] using h
    | assign dst rhs =>
      simp only [licmHoistScan]
      by_cases hc : canHoistAssign iv allWrites priorReads
                      (blockWrites pre ++ blockWrites tail) dst rhs = true
      · simp only [hc, ↓reduceIte]
        have h := ih pre priorReads
        refine ⟨fun hnil => by simp at hnil, ?_, ?_⟩
        · have hle := h.2.1
          simp only [blockWeight, instrWeight, blockWeight_append] at hle ⊢
          omega
        · intro _
          have hle := h.2.1
          simp only [blockWeight, instrWeight, blockWeight_append] at hle ⊢
          omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have h := ih (pre ++ [.assign dst rhs]) (priorReads ++ instrReads (.assign dst rhs))
        simpa [List.append_assoc, List.singleton_append] using h

mutual
  def licmInstr : Instr → List Instr
    | .assign dst rhs => [.assign dst rhs]
    | .emit e => [.emit e]
    | .loop iv 0 body => [.loop iv 0 (licmBlock body)]
    | .loop iv (n + 1) body =>
      let body1 := licmBlock body
      let (hoisted, rem) := licmHoistScan iv (blockWrites body1) [] [] body1
      hoisted ++ [.loop iv (n + 1) rem]

  def licmBlock : List Instr → List Instr
    | [] => []
    | i :: rest => licmInstr i ++ licmBlock rest
end

def licmPass (fn : FunctionIR) : FunctionIR :=
  { fn with body := licmBlock fn.body }

mutual
  theorem licmInstr_sound :
      ∀ (i : Instr) (env : Env) (tr : Trace),
        execBlock (licmInstr i) env tr = execInstr i env tr
    | .assign dst rhs, env, tr => execBlock_singleton (.assign dst rhs) env tr
    | .emit e, env, tr => execBlock_singleton (.emit e) env tr
    | .loop iv 0 body, env, tr => by
      simp [licmInstr, execBlock, execInstr, runLoopSteps]
    | .loop iv (n + 1) body, env, tr => by
      simp only [licmInstr]
      have hscan := licmHoistScan_sound iv n (blockWrites (licmBlock body))
        (licmBlock body) [] env tr (fun _ h => h)
      simp only [blockReads, List.nil_append] at hscan
      rw [hscan, execBlock_singleton]
      simp only [execInstr]
      exact runLoopSteps_congr iv (licmBlock_sound body) (n + 1) 0 env tr

  theorem licmBlock_sound :
      ∀ (b : List Instr) (env : Env) (tr : Trace),
        execBlock (licmBlock b) env tr = execBlock b env tr
    | [], _, _ => rfl
    | i :: rest, env, tr => by
      simp only [licmBlock, execBlock_append, licmInstr_sound i, execBlock]
      cases execInstr i env tr with
      | trap tr' => rfl
      | ok env' tr' => exact licmBlock_sound rest env' tr'
end

theorem licmPass_sound (fn : FunctionIR) : SemEquiv (licmPass fn) fn := by
  intro env
  simp only [licmPass, FunctionIR.eval, licmBlock_sound]

mutual
  theorem licmInstr_weight_le :
      ∀ (i : Instr) (d : Nat),
        blockWeight d (licmInstr i) ≤ instrWeight d i ∧
        (licmInstr i ≠ [i] → blockWeight d (licmInstr i) < instrWeight d i)
    | .assign dst rhs, d => by
      simp [licmInstr, blockWeight, instrWeight]
    | .emit e, d => by
      simp [licmInstr, blockWeight, instrWeight]
    | .loop iv 0 body, d => by
      have hb := licmBlock_weight_le body (d + 1)
      constructor
      · simp only [licmInstr, blockWeight, instrWeight]; omega
      · intro hne
        have hbody_ne : licmBlock body ≠ body := fun heq => hne (by simp [licmInstr, heq])
        have hlt := hb.2 hbody_ne
        simp only [licmInstr, blockWeight, instrWeight]; omega
    | .loop iv (n + 1) body, d => by
      have hb := licmBlock_weight_le body (d + 1)
      have hs := licmHoistScan_weight_le iv (blockWrites (licmBlock body)) d (licmBlock body) [] []
      constructor
      · simp only [licmInstr, blockWeight_append, blockWeight, instrWeight]
        have h1 := hb.1
        have h2 := hs.2.1
        simp only [List.nil_append] at h2
        omega
      · intro hne
        simp only [licmInstr, blockWeight_append, blockWeight, instrWeight] at hne ⊢
        by_cases hhoist : (licmHoistScan iv (blockWrites (licmBlock body)) [] [] (licmBlock body)).1 = []
        · have hrem := hs.1 hhoist
          simp only [List.nil_append] at hrem
          have hbody_ne : licmBlock body ≠ body := by
            intro heq
            apply hne
            rw [hhoist, hrem, heq]
            rfl
          have hlt := hb.2 hbody_ne
          have h2 := hs.2.1
          simp only [List.nil_append] at h2
          omega
        · have hlt := hs.2.2 hhoist
          simp only [List.nil_append] at hlt
          have h1 := hb.1
          omega

  theorem licmBlock_weight_le :
      ∀ (b : List Instr) (d : Nat),
        blockWeight d (licmBlock b) ≤ blockWeight d b ∧
        (licmBlock b ≠ b → blockWeight d (licmBlock b) < blockWeight d b)
    | [], _ => by simp [licmBlock, blockWeight]
    | i :: rest, d => by
      have hi := licmInstr_weight_le i d
      have hr := licmBlock_weight_le rest d
      constructor
      · simp only [licmBlock, blockWeight_append, blockWeight]
        omega
      · intro hne
        simp only [licmBlock, blockWeight_append, blockWeight] at hne ⊢
        by_cases hi_eq : licmInstr i = [i]
        · have hrest_ne : licmBlock rest ≠ rest := by
            intro heq
            apply hne
            simp [hi_eq, heq]
          have hlt := hr.2 hrest_ne
          have h1 := hi.1
          omega
        · have hlt := hi.2 hi_eq
          have h2 := hr.1
          omega
end

theorem licmPass_potential_le (fn : FunctionIR) :
    (licmPass fn).potential ≤ fn.potential :=
  Nat.add_le_add_right (licmBlock_weight_le fn.body 0).1 fn.ret.size

theorem licmPass_strict_potential_of_ne (fn : FunctionIR) (hne : licmPass fn ≠ fn) :
    (licmPass fn).potential < fn.potential := by
  have hbody_ne : licmBlock fn.body ≠ fn.body := by
    intro heq
    apply hne
    cases fn
    simp [licmPass, heq]
  have hlt := (licmBlock_weight_le fn.body 0).2 hbody_ne
  simp only [FunctionIR.potential, licmPass]
  omega

/-! ============================================================================
    Part 7: Pass 4 — Dead Code Elimination (`dcePass`)
    ============================================================================ -/

mutual
  def dceInstr (liveAfter : List Reg) : Instr → List Instr × List Reg
    | .assign dst rhs =>
      if !(dst ∈ liveAfter) && rhs.isTotal then
        ([], liveAfter)
      else
        ([.assign dst rhs], rhs.reads ++ liveAfter.filter (· != dst))
    | .emit e =>
      ([.emit e], e.reads ++ liveAfter)
    | .loop iv trips body =>
      if trips == 0 then
        ([], liveAfter)
      else
        let loopLive := liveAfter ++ blockReads body
        let (body', liveBodyIn) := dceBlock loopLive body
        ([.loop iv trips body'], liveAfter ++ liveBodyIn.filter (· != iv))

  def dceBlock (liveAfter : List Reg) : List Instr → List Instr × List Reg
    | [] => ([], liveAfter)
    | i :: rest =>
      let (rest', liveMid) := dceBlock liveAfter rest
      let (i', liveIn) := dceInstr liveMid i
      (i' ++ rest', liveIn)
end

def dcePass (fn : FunctionIR) : FunctionIR :=
  { fn with body := (dceBlock fn.ret.reads fn.body).1 }

mutual
  theorem dceInstr_live_sub :
      ∀ (i : Instr) (liveAfter : List Reg) (r : Reg),
        r ∈ (dceInstr liveAfter i).2 → r ∈ liveAfter ∨ r ∈ instrReads i
    | .assign dst rhs, liveAfter, r, hr => by
      simp only [dceInstr] at hr
      split at hr
      · exact Or.inl hr
      · rcases List.mem_append.mp hr with h1 | h2
        · exact Or.inr h1
        · exact Or.inl (List.mem_filter.mp h2).1
    | .emit e, liveAfter, r, hr => by
      simp only [dceInstr] at hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    | .loop iv trips body, liveAfter, r, hr => by
      simp only [dceInstr] at hr
      split at hr
      · exact Or.inl hr
      · rcases List.mem_append.mp hr with h1 | h2
        · exact Or.inl h1
        · have hmem := (List.mem_filter.mp h2).1
          rcases dceBlock_live_sub body (liveAfter ++ blockReads body) r hmem with h3 | h4
          · rcases List.mem_append.mp h3 with h5 | h6
            · exact Or.inl h5
            · exact Or.inr h6
          · exact Or.inr h4

  theorem dceBlock_live_sub :
      ∀ (b : List Instr) (liveAfter : List Reg) (r : Reg),
        r ∈ (dceBlock liveAfter b).2 → r ∈ liveAfter ∨ r ∈ blockReads b
    | [], liveAfter, r, hr => Or.inl hr
    | i :: rest, liveAfter, r, hr => by
      simp only [dceBlock] at hr
      rcases dceInstr_live_sub i (dceBlock liveAfter rest).2 r hr with h1 | h2
      · rcases dceBlock_live_sub rest liveAfter r h1 with h3 | h4
        · exact Or.inl h3
        · exact Or.inr (List.mem_append_right _ h4)
      · exact Or.inr (List.mem_append_left _ h2)
end

/-- Outcome equivalence on a set of live registers. -/
def OutcomeEqOn (live : List Reg) : Outcome → Outcome → Prop
  | .trap tr1, .trap tr2 => tr1 = tr2
  | .ok e1 tr1, .ok e2 tr2 => tr1 = tr2 ∧ EnvEqOn live e1 e2
  | _, _ => False

theorem runLoopSteps_dce_eq (s1 s2 : Env → Trace → Outcome) (iv : Reg)
    (liveAfter loopLive liveBodyIn : List Reg)
    (hsub1 : ∀ r, r ∈ liveAfter → r ∈ loopLive)
    (hsub2 : ∀ r, r ∈ liveBodyIn → r ∈ loopLive)
    (hstep : ∀ e1 e2 tr, EnvEqOn liveBodyIn e1 e2 →
      OutcomeEqOn loopLive (s1 e1 tr) (s2 e2 tr)) :
    ∀ n k e1 e2 tr,
      EnvEqOn (liveAfter ++ liveBodyIn.filter (· != iv)) e1 e2 →
      OutcomeEqOn liveAfter (runLoopSteps s1 iv n k e1 tr) (runLoopSteps s2 iv n k e2 tr) := by
  intro n
  induction n with
  | zero =>
    intro k e1 e2 tr heq
    exact ⟨rfl, heq.of_append_left⟩
  | succ n ih =>
    intro k e1 e2 tr heq
    simp only [runLoopSteps]
    have hupd : EnvEqOn liveBodyIn (e1.update iv (Int.ofNat k)) (e2.update iv (Int.ofNat k)) :=
      EnvEqOn.update_self iv (Int.ofNat k) heq.of_append_right
    have hst := hstep _ _ tr hupd
    cases hs1 : s1 (e1.update iv (Int.ofNat k)) tr with
    | trap tr1 =>
      cases hs2 : s2 (e2.update iv (Int.ofNat k)) tr with
      | trap tr2 =>
        simp only [hs1, hs2, OutcomeEqOn] at hst ⊢
        exact hst
      | ok e2' tr2 =>
        simp only [hs1, hs2, OutcomeEqOn] at hst
    | ok e1' tr1 =>
      cases hs2 : s2 (e2.update iv (Int.ofNat k)) tr with
      | trap tr2 =>
        simp only [hs1, hs2, OutcomeEqOn] at hst
      | ok e2' tr2 =>
        simp only [hs1, hs2, OutcomeEqOn] at hst
        rcases hst with ⟨rfl, heq'⟩
        apply ih (k + 1) e1' e2' tr1
        intro r hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact heq' r (hsub1 r h1)
        · exact heq' r (hsub2 r (List.mem_filter.mp h2).1)

mutual
  theorem dceInstr_sound :
      ∀ (i : Instr) (liveAfter : List Reg) (e1 e2 : Env) (tr : Trace),
        EnvEqOn (dceInstr liveAfter i).2 e1 e2 →
        OutcomeEqOn liveAfter (execBlock (dceInstr liveAfter i).1 e1 tr) (execInstr i e2 tr)
    | .assign dst rhs, liveAfter, e1, e2, tr, heq => by
      simp only [dceInstr] at heq ⊢
      by_cases hcond : (!(dst ∈ liveAfter) && rhs.isTotal) = true
      · simp only [hcond, ↓reduceIte] at heq ⊢
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
        rcases hcond with ⟨hdl, htot⟩
        rcases Expr.eval_total_isSome rhs htot e2 with ⟨v, hv⟩
        simp only [execBlock, execInstr, hv, OutcomeEqOn]
        refine ⟨trivial, ?_⟩
        intro r hr
        have hrd : r ≠ dst := fun h => hdl (h ▸ hr)
        rw [Env.update_other e2 dst r v hrd]
        exact heq r hr
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at heq ⊢
        rw [execBlock_singleton]
        simp only [execInstr]
        have hrhs : rhs.eval e1 = rhs.eval e2 :=
          Expr.eval_eq_of_envEqOn rhs heq.of_append_left
        rw [hrhs]
        cases rhs.eval e2 with
        | none => rfl
        | some v =>
          exact ⟨rfl, EnvEqOn.update_self dst v heq.of_append_right⟩
    | .emit e, liveAfter, e1, e2, tr, heq => by
      simp only [dceInstr] at heq ⊢
      rw [execBlock_singleton]
      simp only [execInstr]
      have hev : e.eval e1 = e.eval e2 :=
        Expr.eval_eq_of_envEqOn e heq.of_append_left
      rw [hev]
      cases e.eval e2 with
      | none => rfl
      | some v => exact ⟨rfl, heq.of_append_right⟩
    | .loop iv trips body, liveAfter, e1, e2, tr, heq => by
      simp only [dceInstr] at heq ⊢
      by_cases ht : trips == 0
      · have ht0 : trips = 0 := eq_of_beq ht
        subst ht0
        simp only [ht, ↓reduceIte] at heq ⊢
        exact ⟨rfl, heq⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at heq ⊢
        rw [execBlock_singleton]
        simp only [execInstr]
        exact runLoopSteps_dce_eq
          (execBlock (dceBlock (liveAfter ++ blockReads body) body).1)
          (execBlock body) iv liveAfter (liveAfter ++ blockReads body)
          (dceBlock (liveAfter ++ blockReads body) body).2
          (fun _ hr => List.mem_append_left _ hr)
          (fun r hr => by
            rcases dceBlock_live_sub body (liveAfter ++ blockReads body) r hr with h1 | h2
            · exact h1
            · exact List.mem_append_right _ h2)
          (fun a b t hab => dceBlock_sound body (liveAfter ++ blockReads body) a b t hab)
          trips 0 e1 e2 tr heq

  theorem dceBlock_sound :
      ∀ (b : List Instr) (liveAfter : List Reg) (e1 e2 : Env) (tr : Trace),
        EnvEqOn (dceBlock liveAfter b).2 e1 e2 →
        OutcomeEqOn liveAfter (execBlock (dceBlock liveAfter b).1 e1 tr) (execBlock b e2 tr)
    | [], _, _, _, _, heq => ⟨rfl, heq⟩
    | i :: rest, liveAfter, e1, e2, tr, heq => by
      simp only [dceBlock, execBlock_append, execBlock] at heq ⊢
      have hi := dceInstr_sound i (dceBlock liveAfter rest).2 e1 e2 tr heq
      cases h1 : execBlock (dceInstr (dceBlock liveAfter rest).2 i).1 e1 tr with
      | trap tr1 =>
        cases h2 : execInstr i e2 tr with
        | trap tr2 =>
          simp only [h1, h2, OutcomeEqOn] at hi ⊢
          exact hi
        | ok e2' tr2 =>
          simp only [h1, h2, OutcomeEqOn] at hi
      | ok e1' tr1 =>
        cases h2 : execInstr i e2 tr with
        | trap tr2 =>
          simp only [h1, h2, OutcomeEqOn] at hi
        | ok e2' tr2 =>
          simp only [h1, h2, OutcomeEqOn] at hi
          rcases hi with ⟨rfl, heq'⟩
          exact dceBlock_sound rest liveAfter e1' e2' tr1 heq'
end

theorem dcePass_sound (fn : FunctionIR) : SemEquiv (dcePass fn) fn := by
  intro env
  simp only [dcePass, FunctionIR.eval]
  have h := dceBlock_sound fn.body fn.ret.reads env env [] (EnvEqOn.refl _ env)
  cases h1 : execBlock (dceBlock fn.ret.reads fn.body).1 env [] with
  | trap tr1 =>
    cases h2 : execBlock fn.body env [] with
    | trap tr2 =>
      simp only [h1, h2, OutcomeEqOn] at h
      simp only [h]
    | ok e2' tr2 =>
      simp only [h1, h2, OutcomeEqOn] at h
  | ok e1' tr1 =>
    cases h2 : execBlock fn.body env [] with
    | trap tr2 =>
      simp only [h1, h2, OutcomeEqOn] at h
    | ok e2' tr2 =>
      simp only [h1, h2, OutcomeEqOn] at h
      rcases h with ⟨rfl, heq⟩
      simp only [Expr.eval_eq_of_envEqOn fn.ret heq]

mutual
  theorem dceInstr_weight_le :
      ∀ (i : Instr) (liveAfter : List Reg) (d : Nat),
        blockWeight d (dceInstr liveAfter i).1 ≤ instrWeight d i ∧
        ((dceInstr liveAfter i).1 ≠ [i] → blockWeight d (dceInstr liveAfter i).1 < instrWeight d i)
    | .assign dst rhs, liveAfter, d => by
      simp only [dceInstr]
      split
      · simp only [blockWeight]
        have hpos := instrWeight_pos d (.assign dst rhs)
        exact ⟨Nat.zero_le _, fun _ => by omega⟩
      · simp [blockWeight]
    | .emit e, liveAfter, d => by
      simp [dceInstr, blockWeight]
    | .loop iv trips body, liveAfter, d => by
      simp only [dceInstr]
      split
      · simp only [blockWeight]
        have hpos := instrWeight_pos d (.loop iv trips body)
        exact ⟨Nat.zero_le _, fun _ => by omega⟩
      · have hb := dceBlock_weight_le body (liveAfter ++ blockReads body) (d + 1)
        constructor
        · simp only [blockWeight, instrWeight]; omega
        · intro hne
          have hbody_ne : (dceBlock (liveAfter ++ blockReads body) body).1 ≠ body := by
            intro heq; apply hne; simp [heq]
          have hlt := hb.2 hbody_ne
          simp only [blockWeight, instrWeight]; omega

  theorem dceBlock_weight_le :
      ∀ (b : List Instr) (liveAfter : List Reg) (d : Nat),
        blockWeight d (dceBlock liveAfter b).1 ≤ blockWeight d b ∧
        ((dceBlock liveAfter b).1 ≠ b → blockWeight d (dceBlock liveAfter b).1 < blockWeight d b)
    | [], _, _ => by simp [dceBlock, blockWeight]
    | i :: rest, liveAfter, d => by
      have hi := dceInstr_weight_le i (dceBlock liveAfter rest).2 d
      have hr := dceBlock_weight_le rest liveAfter d
      constructor
      · simp only [dceBlock, blockWeight_append, blockWeight]; omega
      · intro hne
        simp only [dceBlock, blockWeight_append, blockWeight] at hne ⊢
        by_cases hi_eq : (dceInstr (dceBlock liveAfter rest).2 i).1 = [i]
        · have hrest_ne : (dceBlock liveAfter rest).1 ≠ rest := by
            intro heq; apply hne; simp [hi_eq, heq]
          have hlt := hr.2 hrest_ne
          have h1 := hi.1
          omega
        · have hlt := hi.2 hi_eq
          have h2 := hr.1
          omega
end

theorem dcePass_potential_le (fn : FunctionIR) :
    (dcePass fn).potential ≤ fn.potential :=
  Nat.add_le_add_right (dceBlock_weight_le fn.body fn.ret.reads 0).1 fn.ret.size

theorem dcePass_strict_potential_of_ne (fn : FunctionIR) (hne : dcePass fn ≠ fn) :
    (dcePass fn).potential < fn.potential := by
  have hbody_ne : (dceBlock fn.ret.reads fn.body).1 ≠ fn.body := by
    intro heq
    apply hne
    cases fn
    simp [dcePass, heq]
  have hlt := (dceBlock_weight_le fn.body fn.ret.reads 0).2 hbody_ne
  simp only [FunctionIR.potential, dcePass]
  omega

/-! ============================================================================
    Part 8: Pass Composition, Commutativity, Phase-Ordering, & Termination
    ============================================================================ -/

/-- One full optimization round: Peephole → GVN → LICM → DCE. -/
def optRound (fn : FunctionIR) : FunctionIR :=
  dcePass (licmPass (gvnPass (peepholePass fn)))

/-- Bounded fixed-point driver running `optRound` until convergence or `fuel` exhaustion. -/
def optPipelineFuel : Nat → FunctionIR → FunctionIR
  | 0, fn => fn
  | fuel + 1, fn =>
    let fn' := optRound fn
    if fn' == fn then fn else optPipelineFuel fuel fn'

/-- `@cryptosafe`-guarded master pipeline: skips `@cryptosafe` functions verbatim. -/
def optPipelineGuarded (fuel : Nat) (fn : FunctionIR) : FunctionIR :=
  if fn.cryptosafe then fn else optPipelineFuel fuel fn

theorem optRound_sound (fn : FunctionIR) : SemEquiv (optRound fn) fn :=
  (dcePass_sound _).trans <|
  (licmPass_sound _).trans <|
  (gvnPass_sound _).trans (peepholePass_sound fn)

theorem optRound_potential_le (fn : FunctionIR) :
    (optRound fn).potential ≤ fn.potential :=
  Nat.le_trans (dcePass_potential_le _) <|
  Nat.le_trans (licmPass_potential_le _) <|
  Nat.le_trans (gvnPass_potential_le _) (peepholePass_potential_le fn)

theorem optPipelineFuel_sound (fuel : Nat) (fn : FunctionIR) :
    SemEquiv (optPipelineFuel fuel fn) fn := by
  induction fuel generalizing fn with
  | zero => exact SemEquiv.refl fn
  | succ k ih =>
    simp only [optPipelineFuel]
    split
    · exact SemEquiv.refl fn
    · exact (ih (optRound fn)).trans (optRound_sound fn)

theorem optPipelineFuel_potential_le (fuel : Nat) (fn : FunctionIR) :
    (optPipelineFuel fuel fn).potential ≤ fn.potential := by
  induction fuel generalizing fn with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [optPipelineFuel]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (optRound fn)) (optRound_potential_le fn)

/-- **Semantic Commutativity of LICM and DCE**:
    Regardless of whether LICM runs before DCE or DCE runs before LICM,
    the resulting IR functions are observationally equivalent on all environments. -/
theorem licm_dce_sem_commute (fn : FunctionIR) :
    SemEquiv (dcePass (licmPass fn)) (licmPass (dcePass fn)) :=
  ((dcePass_sound (licmPass fn)).trans (licmPass_sound fn)).trans
  (((licmPass_sound (dcePass fn)).trans (dcePass_sound fn)).symm)

/-- **Arbitrary-Order Semantic Preservation**:
    Any sequence of passes chosen from `{Peephole, GVN, LICM, DCE}` preserves exact semantics. -/
inductive PassId where
  | peephole
  | gvn
  | licm
  | dce
  deriving DecidableEq, Repr

def runPass : PassId → FunctionIR → FunctionIR
  | .peephole => peepholePass
  | .gvn => gvnPass
  | .licm => licmPass
  | .dce => dcePass

def runPassSeq : List PassId → FunctionIR → FunctionIR
  | [], fn => fn
  | p :: ps, fn => runPassSeq ps (runPass p fn)

theorem runPass_sound (p : PassId) (fn : FunctionIR) : SemEquiv (runPass p fn) fn := by
  cases p
  · exact peepholePass_sound fn
  · exact gvnPass_sound fn
  · exact licmPass_sound fn
  · exact dcePass_sound fn

theorem runPassSeq_sound (ps : List PassId) (fn : FunctionIR) :
    SemEquiv (runPassSeq ps fn) fn := by
  induction ps generalizing fn with
  | nil => exact SemEquiv.refl fn
  | cons p rest ih =>
    exact (ih (runPass p fn)).trans (runPass_sound p fn)

theorem runPassSeq_commute_sem (ps1 ps2 : List PassId) (fn : FunctionIR) :
    SemEquiv (runPassSeq ps1 fn) (runPassSeq ps2 fn) :=
  (runPassSeq_sound ps1 fn).trans (runPassSeq_sound ps2 fn).symm

/-- **Iterated LICM+DCE Fixed-Point Termination Theorem**:
    Alternating `dcePass ∘ licmPass` strictly decreases `FunctionIR.potential` on every
    non-fixed-point step, so running at most `fn.potential` steps is guaranteed to reach
    a simultaneous fixed point of BOTH `licmPass` and `dcePass`. -/
def licmDceStep (fn : FunctionIR) : FunctionIR :=
  dcePass (licmPass fn)

theorem licmDceStep_potential_le (fn : FunctionIR) :
    (licmDceStep fn).potential ≤ fn.potential :=
  Nat.le_trans (dcePass_potential_le _) (licmPass_potential_le fn)

theorem licmDceStep_strict_of_ne (fn : FunctionIR) (hne : licmDceStep fn ≠ fn) :
    (licmDceStep fn).potential < fn.potential := by
  by_cases h1 : licmPass fn = fn
  · have h2 : dcePass fn ≠ fn := by simpa [licmDceStep, h1] using hne
    simpa [licmDceStep, h1] using dcePass_strict_potential_of_ne fn h2
  · have hlt := licmPass_strict_potential_of_ne fn h1
    have hle := dcePass_potential_le (licmPass fn)
    exact Nat.lt_of_le_of_lt hle hlt

theorem licmDceStep_fixpoint_splits (fn : FunctionIR) (hfp : licmDceStep fn = fn) :
    licmPass fn = fn ∧ dcePass fn = fn := by
  have hlicm : licmPass fn = fn := by
    by_cases h : licmPass fn = fn
    · exact h
    · exfalso
      have hlt := licmPass_strict_potential_of_ne fn h
      have hle := dcePass_potential_le (licmPass fn)
      have heq : (dcePass (licmPass fn)).potential = fn.potential := congrArg FunctionIR.potential hfp
      omega
  refine ⟨hlicm, ?_⟩
  simpa [licmDceStep, hlicm] using hfp

def licmDceIter : Nat → FunctionIR → FunctionIR
  | 0, fn => fn
  | k + 1, fn =>
    let fn' := licmDceStep fn
    if fn' == fn then fn else licmDceIter k fn'

theorem licmDceIter_sound (k : Nat) (fn : FunctionIR) :
    SemEquiv (licmDceIter k fn) fn := by
  induction k generalizing fn with
  | zero => exact SemEquiv.refl fn
  | succ k ih =>
    simp only [licmDceIter]
    split
    · exact SemEquiv.refl fn
    · exact (ih (licmDceStep fn)).trans
        ((dcePass_sound (licmPass fn)).trans (licmPass_sound fn))

theorem licmDceIter_converges_of_fuel :
    ∀ (k : Nat) (fn : FunctionIR),
      fn.potential ≤ k →
      let fp := licmDceIter k fn
      licmPass fp = fp ∧ dcePass fp = fp := by
  intro k
  induction k with
  | zero =>
    intro fn hpot
    simp only [licmDceIter]
    have hfp : licmDceStep fn = fn := by
      by_cases h : licmDceStep fn = fn
      · exact h
      · exfalso
        have hlt := licmDceStep_strict_of_ne fn h
        omega
    exact licmDceStep_fixpoint_splits fn hfp
  | succ k ih =>
    intro fn hpot
    simp only [licmDceIter]
    by_cases heq : licmDceStep fn == fn
    · simp only [heq, ↓reduceIte]
      exact licmDceStep_fixpoint_splits fn (eq_of_beq heq)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hne : licmDceStep fn ≠ fn := fun h => heq (beq_iff_eq.mpr h)
      have hlt := licmDceStep_strict_of_ne fn hne
      exact ih (licmDceStep fn) (by omega)

def licmDceFixpoint (fn : FunctionIR) : FunctionIR :=
  licmDceIter fn.potential fn

theorem licmDceFixpoint_converges (fn : FunctionIR) :
    let fp := licmDceFixpoint fn
    licmPass fp = fp ∧ dcePass fp = fp ∧ SemEquiv fp fn := by
  have hconv := licmDceIter_converges_of_fuel fn.potential fn (Nat.le_refl _)
  exact ⟨hconv.1, hconv.2, licmDceIter_sound fn.potential fn⟩

/-- **Concrete Phase-Ordering Asymmetry Witness (`phase_ordering_licm_dce_syntactic_non_commute`)**:
    In `loop iv=0 trips=3 [assign 2 (const 5), assign 2 (const 6)]` returning `reg 2`:
    - `licmPass` first cannot hoist `assign 2 (const 6)` because `reg 2` is written twice;
      then `dcePass` removes the dead `assign 2 (const 5)`, leaving `assign 2 (const 6)` inside the loop.
    - `dcePass` first removes the dead `assign 2 (const 5)`, exposing a single write to `reg 2`;
      then `licmPass` hoists `assign 2 (const 6)` out of the loop!
    - Thus `dcePass (licmPass fn) ≠ licmPass (dcePass fn)` syntactically, while both are
      semantically equivalent (`SemEquiv`), and `licmDceFixpoint fn` reaches the hoisted fixed point! -/
theorem phase_ordering_licm_dce_syntactic_non_commute :
    let fn : FunctionIR :=
      { body := [.loop 0 3 [.assign 2 (.const 5), .assign 2 (.const 6)]]
        ret := .reg 2 }
    dcePass (licmPass fn) ≠ licmPass (dcePass fn) ∧
    SemEquiv (dcePass (licmPass fn)) (licmPass (dcePass fn)) ∧
    licmDceFixpoint fn = licmPass (dcePass fn) := by
  refine ⟨by decide, licm_dce_sem_commute _, by decide⟩

/-- **Master Soundness & Termination Theorem (`ir_pass_composition_master_sound`)**:
    For every `FunctionIR` and fuel bound `fuel`:
    1. `optPipelineGuarded fuel fn` preserves exact observable semantics (`SemEquiv`).
    2. If `fn.cryptosafe = true`, `optPipelineGuarded fuel fn = fn` verbatim.
    3. `(optPipelineGuarded fuel fn).potential ≤ fn.potential`.
    4. LICM and DCE commute semantically: `SemEquiv (dcePass (licmPass fn)) (licmPass (dcePass fn))`.
    5. `licmDceFixpoint fn` terminates in `≤ fn.potential` steps at a simultaneous fixed point
       of both `licmPass` and `dcePass` that is semantically equivalent to `fn`. -/
theorem ir_pass_composition_master_sound (fuel : Nat) (fn : FunctionIR) :
    SemEquiv (optPipelineGuarded fuel fn) fn ∧
    (fn.cryptosafe = true → optPipelineGuarded fuel fn = fn) ∧
    (optPipelineGuarded fuel fn).potential ≤ fn.potential ∧
    SemEquiv (dcePass (licmPass fn)) (licmPass (dcePass fn)) ∧
    (let fp := licmDceFixpoint fn
     licmPass fp = fp ∧ dcePass fp = fp ∧ SemEquiv fp fn) := by
  refine ⟨?_, ?_, ?_, licm_dce_sem_commute fn, licmDceFixpoint_converges fn⟩
  · unfold optPipelineGuarded
    split
    · exact SemEquiv.refl fn
    · exact optPipelineFuel_sound fuel fn
  · intro hc
    simp [optPipelineGuarded, hc]
  · unfold optPipelineGuarded
    split
    · exact Nat.le_refl _
    · exact optPipelineFuel_potential_le fuel fn

/-! ============================================================================
    Part 9: Six Sharp Negative-Control Counterexample / Refutation Theorems
    ============================================================================ -/

/-- **Negative Control 1 (`neg_ctrl_peephole_mul_zero_trapping_unsound`)**:
    Folding `mul (div 1 0) 0 ↦ const 0` without the `isTotal` guard drops a division-by-zero
    trap (`ok 0 []` instead of `trap []`). Our guarded `peepholePass` refuses to fold it. -/
theorem neg_ctrl_peephole_mul_zero_trapping_unsound :
    let e : Expr := .mul (.div (.const 1) (.const 0)) (.const 0)
    let fnOrig : FunctionIR := { body := [], ret := e }
    let fnBad  : FunctionIR := { body := [], ret := .const 0 }
    e.isTotal = false ∧
    fnOrig.eval Env.zero = .trap [] ∧
    fnBad.eval Env.zero = .ok 0 [] ∧
    fnBad.eval Env.zero ≠ fnOrig.eval Env.zero ∧
    (peepholePass fnOrig).eval Env.zero = fnOrig.eval Env.zero := by
  refine ⟨by decide, by decide, by decide, by decide, peepholePass_sound _ Env.zero⟩

/-- **Negative Control 2 (`neg_ctrl_dce_trapping_assign_unsound`)**:
    Eliminating a dead `assign 1 (div 1 0)` (when `1 ∉ ret.reads`) without the `isTotal`
    guard suppresses a runtime division-by-zero trap. Our guarded `dcePass` preserves it. -/
theorem neg_ctrl_dce_trapping_assign_unsound :
    let rhs : Expr := .div (.const 1) (.const 0)
    let fnOrig : FunctionIR := { body := [.assign 1 rhs], ret := .const 42 }
    let fnBad  : FunctionIR := { body := [], ret := .const 42 }
    rhs.isTotal = false ∧
    fnOrig.eval Env.zero = .trap [] ∧
    fnBad.eval Env.zero = .ok 42 [] ∧
    fnBad.eval Env.zero ≠ fnOrig.eval Env.zero ∧
    (dcePass fnOrig).eval Env.zero = fnOrig.eval Env.zero := by
  refine ⟨by decide, by decide, by decide, by decide, dcePass_sound _ Env.zero⟩

/-- **Negative Control 3 (`neg_ctrl_licm_zero_trip_clobber_unsound`)**:
    Hoisting `assign 1 (const 42)` out of a zero-trip loop (`trips = 0`) without the
    `trips > 0` guard clobbers live register `1` (`ok 42 []` instead of `ok 0 []`). -/
theorem neg_ctrl_licm_zero_trip_clobber_unsound :
    let fnOrig : FunctionIR := { body := [.loop 0 0 [.assign 1 (.const 42)]], ret := .reg 1 }
    let fnBad  : FunctionIR := { body := [.assign 1 (.const 42), .loop 0 0 []], ret := .reg 1 }
    fnOrig.eval Env.zero = .ok 0 [] ∧
    fnBad.eval Env.zero = .ok 42 [] ∧
    fnBad.eval Env.zero ≠ fnOrig.eval Env.zero ∧
    (licmPass fnOrig).eval Env.zero = fnOrig.eval Env.zero := by
  refine ⟨by decide, by decide, by decide, licmPass_sound _ Env.zero⟩

/-- **Negative Control 4 (`neg_ctrl_licm_iv_dependent_unsound`)**:
    Hoisting an induction-variable-dependent assignment `assign 1 (add (reg 0) 1)` out of
    `loop iv=0 trips=3` violates IV-invariance (`canHoistAssign = false`) and yields `1`
    instead of `3`. -/
theorem neg_ctrl_licm_iv_dependent_unsound :
    let rhs : Expr := .add (.reg 0) (.const 1)
    let fnOrig : FunctionIR := { body := [.loop 0 3 [.assign 1 rhs]], ret := .reg 1 }
    let fnBad  : FunctionIR := { body := [.assign 1 rhs, .loop 0 3 []], ret := .reg 1 }
    canHoistAssign 0 [1] [] [] 1 rhs = false ∧
    fnOrig.eval Env.zero = .ok 3 [] ∧
    fnBad.eval Env.zero = .ok 1 [] ∧
    fnBad.eval Env.zero ≠ fnOrig.eval Env.zero ∧
    (licmPass fnOrig).eval Env.zero = fnOrig.eval Env.zero := by
  refine ⟨by decide, by decide, by decide, by decide, licmPass_sound _ Env.zero⟩

/-- **Negative Control 5 (`neg_ctrl_licm_trapping_past_emit_unsound`)**:
    Hoisting a trapping loop-invariant `assign 1 (div 1 0)` past `emit (const 7)` violates
    the totality guard (`canHoistAssign = false`) and drops `7` from the observable trace
    before trapping (`trap []` instead of `trap [7]`). -/
theorem neg_ctrl_licm_trapping_past_emit_unsound :
    let rhs : Expr := .div (.const 1) (.const 0)
    let fnOrig : FunctionIR := { body := [.loop 0 2 [.emit (.const 7), .assign 1 rhs]], ret := .reg 1 }
    let fnBad  : FunctionIR := { body := [.assign 1 rhs, .loop 0 2 [.emit (.const 7)]], ret := .reg 1 }
    canHoistAssign 0 [1] [] [] 1 rhs = false ∧
    fnOrig.eval Env.zero = .trap [7] ∧
    fnBad.eval Env.zero = .trap [] ∧
    fnBad.eval Env.zero ≠ fnOrig.eval Env.zero ∧
    (licmPass fnOrig).eval Env.zero = fnOrig.eval Env.zero := by
  refine ⟨by decide, by decide, by decide, by decide, licmPass_sound _ Env.zero⟩

/-- **Negative Control 6 (`neg_ctrl_gvn_stale_after_overwrite_unsound`)**:
    Reusing GVN entry `(1, add (reg 0) 1)` after overwriting `reg 0 := 10` without
    invalidating dependent entries produces `1` instead of `11`. Our guarded `gvnPass`
    invalidates `(1, add (reg 0) 1)` on `assign 0 (const 10)`. -/
theorem neg_ctrl_gvn_stale_after_overwrite_unsound :
    let e : Expr := .add (.reg 0) (.const 1)
    let fnOrig : FunctionIR :=
      { body := [.assign 1 e, .assign 0 (.const 10), .assign 2 e], ret := .reg 2 }
    let fnBad : FunctionIR :=
      { body := [.assign 1 e, .assign 0 (.const 10), .assign 2 (.reg 1)], ret := .reg 2 }
    fnOrig.eval Env.zero = .ok 11 [] ∧
    fnBad.eval Env.zero = .ok 1 [] ∧
    fnBad.eval Env.zero ≠ fnOrig.eval Env.zero ∧
    (gvnPass fnOrig).eval Env.zero = fnOrig.eval Env.zero := by
  refine ⟨by decide, by decide, by decide, gvnPass_sound _ Env.zero⟩

end ZedVerify.IrPassLicmDceCommutativitySound

#print axioms ZedVerify.IrPassLicmDceCommutativitySound.ir_pass_composition_master_sound
