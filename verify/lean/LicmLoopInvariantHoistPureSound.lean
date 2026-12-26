/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  LICM Loop-Invariant Pure Expression Hoisting & Store-Sink Soundness
  Repository: ZedPL/zedc
  Task: w84_lean_03_licm_hoist
  Module: verify/lean/LicmLoopInvariantHoistPureSound.lean

  Formalizes and proves exact semantic preservation for all iteration counts `n >= 0`:
    1. Machine state (`Env`, `Mem`, `State`), observable traces, and explicit trap outcomes.
    2. Pure total & potentially-trapping expressions (`divInt`, `modInt`) with read-framing
       and totality lemmas.
    3. Structured statements (`assign`, `load`, `store`, `emit`, `seq`, `ite`) with
       computable read/write footprints (`regReads`, `regWrites`, `memReads`, `memWrites`)
       and register/memory framing theorems.
    4. Counted loop semantics (`n >= 0`) with induction-variable stepping and trap propagation.
    5. Loop-Invariant Pure Expression Hoisting:
       - Guarded preheader hoisting (`if n > 0`) for ALL pure expressions (including
         potentially-trapping `divInt`/`modInt`), preventing zero-trip spurious traps
         and zero-trip register clobbers.
       - Unconditional preheader hoisting for total (trap-free) pure expressions.
       - Cascading batched multi-expression guarded preheader hoisting.
    6. Loop-Invariant & Loop-Carried Store Sinking to Exit Blocks:
       - Guarded exit-block store sinking (`if n > 0`) for post-body total stores to
         non-aliased addresses (`addr ∉ body.memReads ∧ addr ∉ body.memWrites`),
         covering both loop-invariant and loop-carried RHS values.
       - Guarded exit-block store sinking for pre-body loop-invariant total stores.
    7. Combined Master Theorem (`licm_hoist_and_store_sink_master_sound`) composing
       guarded pure LICM hoisting + guarded exit-block store sinking + `@cryptosafe` gate,
       preserving exact `Outcome` (final `env`, final `mem`, `trace`, and traps) for all `n >= 0`.
    8. Eight Sharp Negative-Control Counterexample Theorems proving every precondition
       (zero-trip trap guard, zero-trip live-reg guard, IV-invariance, loop-carried invariance,
       zero-trip store-sink guard, read-alias freedom, write-alias freedom, store-RHS totality)
       is strictly necessary.

  Zero external imports (pure Lean 4 core + Init), zero `sorry`/`admit`/`axiom`/`native_decide`.
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/LicmLoopInvariantHoistPureSound.lean
-/

namespace ZedVerify.LicmLoopInvariantHoistPureSound

/-! ============================================================================
    Part 1: Values, Machine State, Observable Traces, & Explicit Trap Outcomes
    ============================================================================ -/

abbrev Reg := Nat
abbrev Addr := Nat
abbrev TrapCode := Nat

def trapDivByZero : TrapCode := 1
def trapIntOverflow : TrapCode := 2
def i64Min : Int := -9223372036854775808

inductive Val where
  | int  (v : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr

abbrev Env := Reg → Val
abbrev Mem := Addr → Val

def Env.set (ρ : Env) (r : Reg) (v : Val) : Env :=
  fun x => if x = r then v else ρ x

def Mem.set (m : Mem) (a : Addr) (v : Val) : Mem :=
  fun x => if x = a then v else m x

theorem Env.set_self (ρ : Env) (r : Reg) (v : Val) :
    (ρ.set r v) r = v := by
  simp [Env.set]

theorem Env.set_other (ρ : Env) (r x : Reg) (v : Val) (h : x ≠ r) :
    (ρ.set r v) x = ρ x := by
  simp [Env.set, h]

theorem Env.set_same_val (ρ : Env) (r : Reg) (v : Val) (h : ρ r = v) :
    ρ.set r v = ρ := by
  funext x
  by_cases hx : x = r
  · subst hx; simp [Env.set, h]
  · simp [Env.set, hx]

theorem Env.set_comm (ρ : Env) (r₁ r₂ : Reg) (v₁ v₂ : Val) (h : r₁ ≠ r₂) :
    (ρ.set r₁ v₁).set r₂ v₂ = (ρ.set r₂ v₂).set r₁ v₁ := by
  funext x
  by_cases h1 : x = r₁
  · subst h1; simp [Env.set, h]
  · by_cases h2 : x = r₂
    · subst h2; simp [Env.set, h1]
    · simp [Env.set, h1, h2]

theorem Mem.set_self (m : Mem) (a : Addr) (v : Val) :
    (m.set a v) a = v := by
  simp [Mem.set]

theorem Mem.set_other (m : Mem) (a x : Addr) (v : Val) (h : x ≠ a) :
    (m.set a v) x = m x := by
  simp [Mem.set, h]

theorem Mem.set_overwrite (m : Mem) (a : Addr) (v₁ v₂ : Val) :
    (m.set a v₁).set a v₂ = m.set a v₂ := by
  funext x
  by_cases hx : x = a
  · subst hx; simp [Mem.set]
  · simp [Mem.set, hx]

theorem Mem.set_comm (m : Mem) (a₁ a₂ : Addr) (v₁ v₂ : Val) (h : a₁ ≠ a₂) :
    (m.set a₁ v₁).set a₂ v₂ = (m.set a₂ v₂).set a₁ v₁ := by
  funext x
  by_cases h1 : x = a₁
  · subst h1; simp [Mem.set, h]
  · by_cases h2 : x = a₂
    · subst h2; simp [Mem.set, h1]
    · simp [Mem.set, h1, h2]

structure State where
  env : Env
  mem : Mem

inductive Event where
  | emit (v : Val)
  deriving DecidableEq, Repr

inductive Outcome where
  | ok      (st : State) (trace : List Event)
  | trapped (code : TrapCode) (trace : List Event)

inductive EvalRes where
  | ok   (v : Val)
  | trap (code : TrapCode)
  deriving DecidableEq, Repr

/-! ============================================================================
    Part 2: Pure Expressions (Total & Potentially-Trapping) & Framing Lemmas
    ============================================================================ -/

/-- Pure side-effect-free expressions. `divInt` and `modInt` may trap on division by zero
    or signed 64-bit `i64Min / -1` overflow, mirroring Zed's `theta_licm.zed` semantics. -/
inductive Expr where
  | constInt  (n : Int)
  | constBool (b : Bool)
  | reg       (r : Reg)
  | add       (a b : Expr)
  | sub       (a b : Expr)
  | mul       (a b : Expr)
  | neg       (a : Expr)
  | divInt    (a b : Expr)
  | modInt    (a b : Expr)
  | eqInt     (a b : Expr)
  | ltInt     (a b : Expr)
  | andBool   (a b : Expr)
  | orBool    (a b : Expr)
  | notBool   (a : Expr)
  | select    (c t f : Expr)
  deriving DecidableEq, Repr

def Expr.eval (ρ : Env) : Expr → EvalRes
  | .constInt n  => .ok (.int n)
  | .constBool b => .ok (.bool b)
  | .reg r       => .ok (ρ r)
  | .add a b =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok va =>
      match b.eval ρ with
      | .trap c => .trap c
      | .ok vb =>
        match va, vb with
        | .int x, .int y => .ok (.int (x + y))
        | _, _ => .ok (.int 0)
  | .sub a b =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok va =>
      match b.eval ρ with
      | .trap c => .trap c
      | .ok vb =>
        match va, vb with
        | .int x, .int y => .ok (.int (x - y))
        | _, _ => .ok (.int 0)
  | .mul a b =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok va =>
      match b.eval ρ with
      | .trap c => .trap c
      | .ok vb =>
        match va, vb with
        | .int x, .int y => .ok (.int (x * y))
        | _, _ => .ok (.int 0)
  | .neg a =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok (.int x) => .ok (.int (-x))
    | .ok _ => .ok (.int 0)
  | .divInt a b =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok va =>
      match b.eval ρ with
      | .trap c => .trap c
      | .ok vb =>
        match va, vb with
        | .int x, .int y =>
          if y = 0 then .trap trapDivByZero
          else if x = i64Min ∧ y = -1 then .trap trapIntOverflow
          else .ok (.int (x / y))
        | _, _ => .trap trapDivByZero
  | .modInt a b =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok va =>
      match b.eval ρ with
      | .trap c => .trap c
      | .ok vb =>
        match va, vb with
        | .int x, .int y =>
          if y = 0 then .trap trapDivByZero
          else if x = i64Min ∧ y = -1 then .trap trapIntOverflow
          else .ok (.int (x % y))
        | _, _ => .trap trapDivByZero
  | .eqInt a b =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok va =>
      match b.eval ρ with
      | .trap c => .trap c
      | .ok vb =>
        match va, vb with
        | .int x, .int y => .ok (.bool (decide (x = y)))
        | _, _ => .ok (.bool false)
  | .ltInt a b =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok va =>
      match b.eval ρ with
      | .trap c => .trap c
      | .ok vb =>
        match va, vb with
        | .int x, .int y => .ok (.bool (decide (x < y)))
        | _, _ => .ok (.bool false)
  | .andBool a b =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok va =>
      match b.eval ρ with
      | .trap c => .trap c
      | .ok vb =>
        match va, vb with
        | .bool x, .bool y => .ok (.bool (x && y))
        | _, _ => .ok (.bool false)
  | .orBool a b =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok va =>
      match b.eval ρ with
      | .trap c => .trap c
      | .ok vb =>
        match va, vb with
        | .bool x, .bool y => .ok (.bool (x || y))
        | _, _ => .ok (.bool false)
  | .notBool a =>
    match a.eval ρ with
    | .trap c => .trap c
    | .ok (.bool x) => .ok (.bool (!x))
    | .ok _ => .ok (.bool false)
  | .select c t f =>
    match c.eval ρ with
    | .trap code => .trap code
    | .ok vc =>
      match t.eval ρ with
      | .trap code => .trap code
      | .ok vt =>
        match f.eval ρ with
        | .trap code => .trap code
        | .ok vf =>
          match vc with
          | .bool true => .ok vt
          | _ => .ok vf

def Expr.reads : Expr → List Reg
  | .constInt _ | .constBool _ => []
  | .reg r => [r]
  | .neg a | .notBool a => a.reads
  | .add a b | .sub a b | .mul a b | .divInt a b | .modInt a b
  | .eqInt a b | .ltInt a b | .andBool a b | .orBool a b => a.reads ++ b.reads
  | .select c t f => c.reads ++ t.reads ++ f.reads

/-- Syntactic totality predicate: `true` guarantees `e.eval ρ` never traps in any environment. -/
def Expr.isTotal : Expr → Bool
  | .constInt _ | .constBool _ | .reg _ => true
  | .neg a | .notBool a => a.isTotal
  | .add a b | .sub a b | .mul a b
  | .eqInt a b | .ltInt a b | .andBool a b | .orBool a b => a.isTotal && b.isTotal
  | .divInt _ _ | .modInt _ _ => false
  | .select c t f => c.isTotal && t.isTotal && f.isTotal

/-- **Theorem 1 (`eval_eq_of_agree_on_reads`)**: Pure expression evaluation depends only on
    registers in `e.reads`. -/
theorem eval_eq_of_agree_on_reads (e : Expr) (ρ₁ ρ₂ : Env)
    (h : ∀ r, r ∈ e.reads → ρ₁ r = ρ₂ r) :
    e.eval ρ₁ = e.eval ρ₂ := by
  induction e with
  | constInt _ | constBool _ => rfl
  | reg r => exact congrArg EvalRes.ok (h r (by simp [Expr.reads]))
  | neg a iha | notBool a iha =>
    simp only [Expr.eval]
    rw [iha (fun r hr => h r (by simp [Expr.reads, hr]))]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | divInt a b iha ihb | modInt a b iha ihb
  | eqInt a b iha ihb | ltInt a b iha ihb
  | andBool a b iha ihb | orBool a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (fun r hr => h r (by simp [Expr.reads, hr]))]
    cases a.eval ρ₂ with
    | trap _ => rfl
    | ok _ =>
      rw [ihb (fun r hr => h r (by simp [Expr.reads, hr]))]
  | select c t f ihc iht ihf =>
    simp only [Expr.eval]
    rw [ihc (fun r hr => h r (by simp [Expr.reads, hr]))]
    cases c.eval ρ₂ with
    | trap _ => rfl
    | ok _ =>
      rw [iht (fun r hr => h r (by simp [Expr.reads, hr]))]
      cases t.eval ρ₂ with
      | trap _ => rfl
      | ok _ =>
        rw [ihf (fun r hr => h r (by simp [Expr.reads, hr]))]

/-- **Theorem 2 (`eval_total_is_ok`)**: Every syntactically total expression evaluates to `.ok v`
    in every environment (never traps). -/
theorem eval_total_is_ok (e : Expr) (ρ : Env) (ht : e.isTotal = true) :
    ∃ v, e.eval ρ = .ok v := by
  induction e with
  | constInt n => exact ⟨.int n, rfl⟩
  | constBool b => exact ⟨.bool b, rfl⟩
  | reg r => exact ⟨ρ r, rfl⟩
  | neg a iha =>
    simp only [Expr.isTotal] at ht
    obtain ⟨va, hva⟩ := iha ht
    cases va with
    | int x => exact ⟨.int (-x), by simp [Expr.eval, hva]⟩
    | bool _ => exact ⟨.int 0, by simp [Expr.eval, hva]⟩
  | notBool a iha =>
    simp only [Expr.isTotal] at ht
    obtain ⟨va, hva⟩ := iha ht
    cases va with
    | bool b => exact ⟨.bool (!b), by simp [Expr.eval, hva]⟩
    | int _ => exact ⟨.bool false, by simp [Expr.eval, hva]⟩
  | add a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    obtain ⟨va, hva⟩ := iha ht.1
    obtain ⟨vb, hvb⟩ := ihb ht.2
    cases va <;> cases vb <;> (simp only [Expr.eval, hva, hvb]; exact ⟨_, rfl⟩)
  | sub a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    obtain ⟨va, hva⟩ := iha ht.1
    obtain ⟨vb, hvb⟩ := ihb ht.2
    cases va <;> cases vb <;> (simp only [Expr.eval, hva, hvb]; exact ⟨_, rfl⟩)
  | mul a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    obtain ⟨va, hva⟩ := iha ht.1
    obtain ⟨vb, hvb⟩ := ihb ht.2
    cases va <;> cases vb <;> (simp only [Expr.eval, hva, hvb]; exact ⟨_, rfl⟩)
  | eqInt a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    obtain ⟨va, hva⟩ := iha ht.1
    obtain ⟨vb, hvb⟩ := ihb ht.2
    cases va <;> cases vb <;> (simp only [Expr.eval, hva, hvb]; exact ⟨_, rfl⟩)
  | ltInt a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    obtain ⟨va, hva⟩ := iha ht.1
    obtain ⟨vb, hvb⟩ := ihb ht.2
    cases va <;> cases vb <;> (simp only [Expr.eval, hva, hvb]; exact ⟨_, rfl⟩)
  | andBool a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    obtain ⟨va, hva⟩ := iha ht.1
    obtain ⟨vb, hvb⟩ := ihb ht.2
    cases va <;> cases vb <;> (simp only [Expr.eval, hva, hvb]; exact ⟨_, rfl⟩)
  | orBool a b iha ihb =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    obtain ⟨va, hva⟩ := iha ht.1
    obtain ⟨vb, hvb⟩ := ihb ht.2
    cases va <;> cases vb <;> (simp only [Expr.eval, hva, hvb]; exact ⟨_, rfl⟩)
  | divInt _ _ | modInt _ _ =>
    simp [Expr.isTotal] at ht
  | select c t f ihc iht ihf =>
    simp only [Expr.isTotal, Bool.and_eq_true] at ht
    obtain ⟨vc, hvc⟩ := ihc ht.1.1
    obtain ⟨vt, hvt⟩ := iht ht.1.2
    obtain ⟨vf, hvf⟩ := ihf ht.2
    cases vc with
    | bool b => cases b <;> (simp only [Expr.eval, hvc, hvt, hvf]; exact ⟨_, rfl⟩)
    | int _ => exact ⟨vf, by simp [Expr.eval, hvc, hvt, hvf]⟩

/-! ============================================================================
    Part 3: Statements, Static Footprints, Big-Step Semantics, & Framing
    ============================================================================ -/

inductive Stmt where
  | nop
  | assign (dst : Reg) (rhs : Expr)
  | load   (dst : Reg) (addr : Addr)
  | store  (addr : Addr) (rhs : Expr)
  | emit   (e : Expr)
  | seq    (s₁ s₂ : Stmt)
  | ite    (cond : Expr) (tBranch fBranch : Stmt)
  deriving DecidableEq, Repr

def Stmt.exec (st : State) : Stmt → Outcome
  | .nop => .ok st []
  | .assign dst rhs =>
    match rhs.eval st.env with
    | .trap code => .trapped code []
    | .ok v => .ok { st with env := st.env.set dst v } []
  | .load dst addr =>
    .ok { st with env := st.env.set dst (st.mem addr) } []
  | .store addr rhs =>
    match rhs.eval st.env with
    | .trap code => .trapped code []
    | .ok v => .ok { st with mem := st.mem.set addr v } []
  | .emit e =>
    match e.eval st.env with
    | .trap code => .trapped code []
    | .ok v => .ok st [.emit v]
  | .seq s₁ s₂ =>
    match s₁.exec st with
    | .trapped code tr₁ => .trapped code tr₁
    | .ok st₁ tr₁ =>
      match s₂.exec st₁ with
      | .trapped code tr₂ => .trapped code (tr₁ ++ tr₂)
      | .ok st₂ tr₂ => .ok st₂ (tr₁ ++ tr₂)
  | .ite cond tBranch fBranch =>
    match cond.eval st.env with
    | .trap code => .trapped code []
    | .ok (.bool true) => tBranch.exec st
    | .ok _ => fBranch.exec st

def Stmt.regWrites : Stmt → List Reg
  | .nop | .store _ _ | .emit _ => []
  | .assign dst _ | .load dst _ => [dst]
  | .seq s₁ s₂ => s₁.regWrites ++ s₂.regWrites
  | .ite _ t f => t.regWrites ++ f.regWrites

def Stmt.regReads : Stmt → List Reg
  | .nop | .load _ _ => []
  | .assign _ rhs | .store _ rhs | .emit rhs => rhs.reads
  | .seq s₁ s₂ => s₁.regReads ++ s₂.regReads
  | .ite c t f => c.reads ++ t.regReads ++ f.regReads

def Stmt.memReads : Stmt → List Addr
  | .nop | .assign _ _ | .store _ _ | .emit _ => []
  | .load _ addr => [addr]
  | .seq s₁ s₂ => s₁.memReads ++ s₂.memReads
  | .ite _ t f => t.memReads ++ f.memReads

def Stmt.memWrites : Stmt → List Addr
  | .nop | .assign _ _ | .load _ _ | .emit _ => []
  | .store addr _ => [addr]
  | .seq s₁ s₂ => s₁.memWrites ++ s₂.memWrites
  | .ite _ t f => t.memWrites ++ f.memWrites

/-- **Theorem 3 (`stmt_frame_reg`)**: A register not in `s.regWrites` is preserved by `s.exec`. -/
theorem stmt_frame_reg (s : Stmt) (st st' : State) (tr : List Event) (r : Reg)
    (hnot : r ∉ s.regWrites) (hexec : s.exec st = .ok st' tr) :
    st'.env r = st.env r := by
  induction s generalizing st st' tr with
  | nop =>
    simp [Stmt.exec] at hexec; rcases hexec with ⟨rfl, rfl⟩; rfl
  | assign dst rhs =>
    simp only [Stmt.regWrites, List.mem_singleton] at hnot
    simp only [Stmt.exec] at hexec
    cases hr : rhs.eval st.env with
    | trap _ => simp [hr] at hexec
    | ok v =>
      simp [hr] at hexec
      rcases hexec with ⟨rfl, rfl⟩
      exact Env.set_other st.env dst r v hnot
  | load dst addr =>
    simp only [Stmt.regWrites, List.mem_singleton] at hnot
    simp [Stmt.exec] at hexec
    rcases hexec with ⟨rfl, rfl⟩
    exact Env.set_other st.env dst r (st.mem addr) hnot
  | store addr rhs =>
    simp only [Stmt.exec] at hexec
    cases hr : rhs.eval st.env with
    | trap _ => simp [hr] at hexec
    | ok v =>
      simp [hr] at hexec
      rcases hexec with ⟨rfl, rfl⟩
      rfl
  | emit e =>
    simp only [Stmt.exec] at hexec
    cases hr : e.eval st.env with
    | trap _ => simp [hr] at hexec
    | ok v =>
      simp [hr] at hexec
      rcases hexec with ⟨rfl, rfl⟩
      rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.regWrites, List.mem_append, not_or] at hnot
    simp only [Stmt.exec] at hexec
    cases h1 : s₁.exec st with
    | trapped _ _ => simp [h1] at hexec
    | ok st₁ tr₁ =>
      simp only [h1] at hexec
      cases h2 : s₂.exec st₁ with
      | trapped _ _ => simp [h2] at hexec
      | ok st₂ tr₂ =>
        simp only [h2] at hexec
        rcases hexec with ⟨rfl, rfl⟩
        rw [ih₂ st₁ st' tr₂ hnot.2 h2, ih₁ st st₁ tr₁ hnot.1 h1]
  | ite cond t f iht ihf =>
    simp only [Stmt.regWrites, List.mem_append, not_or] at hnot
    simp only [Stmt.exec] at hexec
    cases hc : cond.eval st.env with
    | trap _ => simp [hc] at hexec
    | ok vc =>
      simp only [hc] at hexec
      cases vc with
      | bool b =>
        cases b with
        | true => exact iht st st' tr hnot.1 hexec
        | false => exact ihf st st' tr hnot.2 hexec
      | int _ => exact ihf st st' tr hnot.2 hexec

/-- **Theorem 4 (`stmt_frame_mem`)**: A memory address not in `s.memWrites` is preserved by `s.exec`. -/
theorem stmt_frame_mem (s : Stmt) (st st' : State) (tr : List Event) (a : Addr)
    (hnot : a ∉ s.memWrites) (hexec : s.exec st = .ok st' tr) :
    st'.mem a = st.mem a := by
  induction s generalizing st st' tr with
  | nop =>
    simp [Stmt.exec] at hexec; rcases hexec with ⟨rfl, rfl⟩; rfl
  | assign dst rhs =>
    simp only [Stmt.exec] at hexec
    cases hr : rhs.eval st.env with
    | trap _ => simp [hr] at hexec
    | ok v => simp [hr] at hexec; rcases hexec with ⟨rfl, rfl⟩; rfl
  | load dst addr =>
    simp [Stmt.exec] at hexec; rcases hexec with ⟨rfl, rfl⟩; rfl
  | store addr rhs =>
    simp only [Stmt.memWrites, List.mem_singleton] at hnot
    simp only [Stmt.exec] at hexec
    cases hr : rhs.eval st.env with
    | trap _ => simp [hr] at hexec
    | ok v =>
      simp [hr] at hexec
      rcases hexec with ⟨rfl, rfl⟩
      exact Mem.set_other st.mem addr a v hnot
  | emit e =>
    simp only [Stmt.exec] at hexec
    cases hr : e.eval st.env with
    | trap _ => simp [hr] at hexec
    | ok v => simp [hr] at hexec; rcases hexec with ⟨rfl, rfl⟩; rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.memWrites, List.mem_append, not_or] at hnot
    simp only [Stmt.exec] at hexec
    cases h1 : s₁.exec st with
    | trapped _ _ => simp [h1] at hexec
    | ok st₁ tr₁ =>
      simp only [h1] at hexec
      cases h2 : s₂.exec st₁ with
      | trapped _ _ => simp [h2] at hexec
      | ok st₂ tr₂ =>
        simp only [h2] at hexec
        rcases hexec with ⟨rfl, rfl⟩
        rw [ih₂ st₁ st' tr₂ hnot.2 h2, ih₁ st st₁ tr₁ hnot.1 h1]
  | ite cond t f iht ihf =>
    simp only [Stmt.memWrites, List.mem_append, not_or] at hnot
    simp only [Stmt.exec] at hexec
    cases hc : cond.eval st.env with
    | trap _ => simp [hc] at hexec
    | ok vc =>
      simp only [hc] at hexec
      cases vc with
      | bool b =>
        cases b with
        | true => exact iht st st' tr hnot.1 hexec
        | false => exact ihf st st' tr hnot.2 hexec
      | int _ => exact ihf st st' tr hnot.2 hexec

/-- Two states agree everywhere except possibly on memory address `a`. -/
def StateAgreeExceptMem (a : Addr) (st₁ st₂ : State) : Prop :=
  st₁.env = st₂.env ∧ ∀ x, x ≠ a → st₁.mem x = st₂.mem x

/-- Two outcomes agree everywhere except possibly on memory address `a`. -/
def OutcomeAgreeExceptMem (a : Addr) : Outcome → Outcome → Prop
  | .ok st₁ tr₁, .ok st₂ tr₂ => StateAgreeExceptMem a st₁ st₂ ∧ tr₁ = tr₂
  | .trapped c₁ tr₁, .trapped c₂ tr₂ => c₁ = c₂ ∧ tr₁ = tr₂
  | _, _ => False

/-- **Theorem 5 (`stmt_exec_agree_except_mem`)**: If `a ∉ s.memReads`, then `s.exec` is
    completely insensitive to the value stored at `mem[a]` — producing identical traps/traces,
    identical register environments, and memories agreeing on every address `x ≠ a`. -/
theorem stmt_exec_agree_except_mem (s : Stmt) (a : Addr) (st₁ st₂ : State)
    (hnot : a ∉ s.memReads) (hagree : StateAgreeExceptMem a st₁ st₂) :
    OutcomeAgreeExceptMem a (s.exec st₁) (s.exec st₂) := by
  induction s generalizing st₁ st₂ with
  | nop =>
    exact ⟨hagree, rfl⟩
  | assign dst rhs =>
    simp only [Stmt.exec, hagree.1]
    cases rhs.eval st₂.env with
    | trap c => exact ⟨rfl, rfl⟩
    | ok v => exact ⟨⟨rfl, hagree.2⟩, rfl⟩
  | load dst addr =>
    simp only [Stmt.memReads, List.mem_singleton] at hnot
    have hne : addr ≠ a := Ne.symm hnot
    simp only [Stmt.exec, hagree.1, hagree.2 addr hne]
    exact ⟨⟨rfl, hagree.2⟩, rfl⟩
  | store addr rhs =>
    simp only [Stmt.exec, hagree.1]
    cases rhs.eval st₂.env with
    | trap c => exact ⟨rfl, rfl⟩
    | ok v =>
      refine ⟨⟨rfl, fun x hx => ?_⟩, rfl⟩
      by_cases hxa : x = addr
      · subst hxa; simp [Mem.set]
      · simp [Mem.set, hxa, hagree.2 x hx]
  | emit e =>
    simp only [Stmt.exec, hagree.1]
    cases e.eval st₂.env with
    | trap c => exact ⟨rfl, rfl⟩
    | ok v => exact ⟨hagree, rfl⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.memReads, List.mem_append, not_or] at hnot
    have h1 := ih₁ st₁ st₂ hnot.1 hagree
    simp only [Stmt.exec]
    cases hs1 : s₁.exec st₁ with
    | trapped c₁ tr₁ =>
      cases hs2 : s₁.exec st₂ with
      | trapped c₂ tr₂ =>
        rw [hs1, hs2] at h1; exact h1
      | ok _ _ =>
        rw [hs1, hs2] at h1; exact False.elim h1
    | ok st₁' tr₁ =>
      cases hs2 : s₁.exec st₂ with
      | trapped _ _ =>
        rw [hs1, hs2] at h1; exact False.elim h1
      | ok st₂' tr₂ =>
        rw [hs1, hs2] at h1
        rcases h1 with ⟨hagree', rfl⟩
        have h2 := ih₂ st₁' st₂' hnot.2 hagree'
        dsimp only
        cases ht1 : s₂.exec st₁' with
        | trapped c₁ tr₁' =>
          cases ht2 : s₂.exec st₂' with
          | trapped c₂ tr₂' =>
            rw [ht1, ht2] at h2
            rcases h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl⟩
          | ok _ _ =>
            rw [ht1, ht2] at h2; exact False.elim h2
        | ok st₁'' tr₁' =>
          cases ht2 : s₂.exec st₂' with
          | trapped _ _ =>
            rw [ht1, ht2] at h2; exact False.elim h2
          | ok st₂'' tr₂' =>
            rw [ht1, ht2] at h2
            rcases h2 with ⟨hagree'', rfl⟩
            exact ⟨hagree'', rfl⟩
  | ite cond t f iht ihf =>
    simp only [Stmt.memReads, List.mem_append, not_or] at hnot
    simp only [Stmt.exec, hagree.1]
    cases cond.eval st₂.env with
    | trap c => exact ⟨rfl, rfl⟩
    | ok vc =>
      cases vc with
      | bool b =>
        cases b with
        | true => exact iht st₁ st₂ hnot.1 hagree
        | false => exact ihf st₁ st₂ hnot.2 hagree
      | int _ => exact ihf st₁ st₂ hnot.2 hagree

/-- Two states agree everywhere except possibly on register `r`. -/
def StateAgreeExceptReg (r : Reg) (st₁ st₂ : State) : Prop :=
  (∀ x, x ≠ r → st₁.env x = st₂.env x) ∧ st₁.mem = st₂.mem

/-- Two outcomes agree everywhere except possibly on register `r`. -/
def OutcomeAgreeExceptReg (r : Reg) : Outcome → Outcome → Prop
  | .ok st₁ tr₁, .ok st₂ tr₂ => StateAgreeExceptReg r st₁ st₂ ∧ tr₁ = tr₂
  | .trapped c₁ tr₁, .trapped c₂ tr₂ => c₁ = c₂ ∧ tr₁ = tr₂
  | _, _ => False

/-- **Theorem 6 (`stmt_exec_agree_except_reg`)**: If `r ∉ s.regReads`, then `s.exec` is
    insensitive to the value in register `r`. -/
theorem stmt_exec_agree_except_reg (s : Stmt) (r : Reg) (st₁ st₂ : State)
    (hnot : r ∉ s.regReads) (hagree : StateAgreeExceptReg r st₁ st₂) :
    OutcomeAgreeExceptReg r (s.exec st₁) (s.exec st₂) := by
  induction s generalizing st₁ st₂ with
  | nop =>
    exact ⟨hagree, rfl⟩
  | assign dst rhs =>
    simp only [Stmt.regReads] at hnot
    have heval : rhs.eval st₁.env = rhs.eval st₂.env :=
      eval_eq_of_agree_on_reads rhs st₁.env st₂.env (fun x hx =>
        hagree.1 x (fun hxr => hnot (hxr ▸ hx)))
    simp only [Stmt.exec, heval]
    cases rhs.eval st₂.env with
    | trap c => exact ⟨rfl, rfl⟩
    | ok v =>
      refine ⟨⟨fun x hx => ?_, hagree.2⟩, rfl⟩
      by_cases hxd : x = dst
      · subst hxd; simp [Env.set]
      · simp [Env.set, hxd, hagree.1 x hx]
  | load dst addr =>
    simp only [Stmt.exec, hagree.2]
    refine ⟨⟨fun x hx => ?_, rfl⟩, rfl⟩
    by_cases hxd : x = dst
    · subst hxd; simp [Env.set]
    · simp [Env.set, hxd, hagree.1 x hx]
  | store addr rhs =>
    simp only [Stmt.regReads] at hnot
    have heval : rhs.eval st₁.env = rhs.eval st₂.env :=
      eval_eq_of_agree_on_reads rhs st₁.env st₂.env (fun x hx =>
        hagree.1 x (fun hxr => hnot (hxr ▸ hx)))
    simp only [Stmt.exec, heval, hagree.2]
    cases rhs.eval st₂.env with
    | trap c => exact ⟨rfl, rfl⟩
    | ok v => exact ⟨⟨hagree.1, rfl⟩, rfl⟩
  | emit e =>
    simp only [Stmt.regReads] at hnot
    have heval : e.eval st₁.env = e.eval st₂.env :=
      eval_eq_of_agree_on_reads e st₁.env st₂.env (fun x hx =>
        hagree.1 x (fun hxr => hnot (hxr ▸ hx)))
    simp only [Stmt.exec, heval]
    cases e.eval st₂.env with
    | trap c => exact ⟨rfl, rfl⟩
    | ok v => exact ⟨hagree, rfl⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.regReads, List.mem_append, not_or] at hnot
    have h1 := ih₁ st₁ st₂ hnot.1 hagree
    simp only [Stmt.exec]
    cases hs1 : s₁.exec st₁ with
    | trapped c₁ tr₁ =>
      cases hs2 : s₁.exec st₂ with
      | trapped c₂ tr₂ => rw [hs1, hs2] at h1; exact h1
      | ok _ _ => rw [hs1, hs2] at h1; exact False.elim h1
    | ok st₁' tr₁ =>
      cases hs2 : s₁.exec st₂ with
      | trapped _ _ => rw [hs1, hs2] at h1; exact False.elim h1
      | ok st₂' tr₂ =>
        rw [hs1, hs2] at h1
        rcases h1 with ⟨hagree', rfl⟩
        have h2 := ih₂ st₁' st₂' hnot.2 hagree'
        dsimp only
        cases ht1 : s₂.exec st₁' with
        | trapped c₁ tr₁' =>
          cases ht2 : s₂.exec st₂' with
          | trapped c₂ tr₂' =>
            rw [ht1, ht2] at h2; rcases h2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          | ok _ _ => rw [ht1, ht2] at h2; exact False.elim h2
        | ok st₁'' tr₁' =>
          cases ht2 : s₂.exec st₂' with
          | trapped _ _ => rw [ht1, ht2] at h2; exact False.elim h2
          | ok st₂'' tr₂' =>
            rw [ht1, ht2] at h2; rcases h2 with ⟨hagree'', rfl⟩; exact ⟨hagree'', rfl⟩
  | ite cond t f iht ihf =>
    simp only [Stmt.regReads, List.mem_append, not_or] at hnot
    have heval : cond.eval st₁.env = cond.eval st₂.env :=
      eval_eq_of_agree_on_reads cond st₁.env st₂.env (fun x hx =>
        hagree.1 x (fun hxr => hnot.1.1 (hxr ▸ hx)))
    simp only [Stmt.exec, heval]
    cases cond.eval st₂.env with
    | trap c => exact ⟨rfl, rfl⟩
    | ok vc =>
      cases vc with
      | bool b =>
        cases b with
        | true => exact iht st₁ st₂ hnot.1.2 hagree
        | false => exact ihf st₁ st₂ hnot.2 hagree
      | int _ => exact ihf st₁ st₂ hnot.2 hagree

/-! ============================================================================
    Part 4: Counted Loop Semantics (`n >= 0`) & Loop Framing
    ============================================================================ -/

structure CountedLoop where
  iv   : Reg
  body : Stmt

/-- Executes a counted loop for `n` iterations (`k, k+1, ..., k+n-1`), setting `iv` at the
    start of each iteration and immediately propagating traps with exact prefix traces. -/
def CountedLoop.run (L : CountedLoop) : Nat → Int → State → Outcome
  | 0, _, st => .ok st []
  | n + 1, k, st =>
    match L.body.exec { st with env := st.env.set L.iv (.int k) } with
    | .trapped code tr₁ => .trapped code tr₁
    | .ok st₁ tr₁ =>
      match L.run n (k + 1) st₁ with
      | .trapped code tr₂ => .trapped code (tr₁ ++ tr₂)
      | .ok st₂ tr₂ => .ok st₂ (tr₁ ++ tr₂)

theorem CountedLoop.run_succ (L : CountedLoop) (n : Nat) (k : Int) (st : State) :
    L.run (n + 1) k st =
    match L.body.exec { st with env := st.env.set L.iv (.int k) } with
    | .trapped code tr₁ => .trapped code tr₁
    | .ok st₁ tr₁ =>
      match L.run n (k + 1) st₁ with
      | .trapped code tr₂ => .trapped code (tr₁ ++ tr₂)
      | .ok st₂ tr₂ => .ok st₂ (tr₁ ++ tr₂) := rfl

/-- **Theorem 7 (`loop_frame_reg`)**: A register `r` distinct from `L.iv` and not in
    `L.body.regWrites` is invariant across all `n >= 0` iterations. -/
theorem loop_frame_reg (L : CountedLoop) (n : Nat) (k : Int) (st st' : State) (tr : List Event)
    (r : Reg) (hneq : r ≠ L.iv) (hnot : r ∉ L.body.regWrites)
    (hrun : L.run n k st = .ok st' tr) :
    st'.env r = st.env r := by
  induction n generalizing k st st' tr with
  | zero =>
    simp [CountedLoop.run] at hrun; rcases hrun with ⟨rfl, rfl⟩; rfl
  | succ m ih =>
    rw [CountedLoop.run_succ] at hrun
    cases hb : L.body.exec { st with env := st.env.set L.iv (.int k) } with
    | trapped _ _ => simp [hb] at hrun
    | ok st₁ tr₁ =>
      simp only [hb] at hrun
      cases hr : L.run m (k + 1) st₁ with
      | trapped _ _ => simp [hr] at hrun
      | ok st₂ tr₂ =>
        simp only [hr] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        have hstep1 := stmt_frame_reg L.body { st with env := st.env.set L.iv (.int k) } st₁ tr₁ r hnot hb
        have hstep2 := ih (k + 1) st₁ st' tr₂ hr
        rw [hstep2, hstep1]
        exact Env.set_other st.env L.iv r (.int k) hneq

/-- **Theorem 8 (`loop_frame_mem`)**: A memory address `a ∉ L.body.memWrites` is invariant
    across all `n >= 0` iterations. -/
theorem loop_frame_mem (L : CountedLoop) (n : Nat) (k : Int) (st st' : State) (tr : List Event)
    (a : Addr) (hnot : a ∉ L.body.memWrites)
    (hrun : L.run n k st = .ok st' tr) :
    st'.mem a = st.mem a := by
  induction n generalizing k st st' tr with
  | zero =>
    simp [CountedLoop.run] at hrun; rcases hrun with ⟨rfl, rfl⟩; rfl
  | succ m ih =>
    rw [CountedLoop.run_succ] at hrun
    cases hb : L.body.exec { st with env := st.env.set L.iv (.int k) } with
    | trapped _ _ => simp [hb] at hrun
    | ok st₁ tr₁ =>
      simp only [hb] at hrun
      cases hr : L.run m (k + 1) st₁ with
      | trapped _ _ => simp [hr] at hrun
      | ok st₂ tr₂ =>
        simp only [hr] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        have hstep1 := stmt_frame_mem L.body { st with env := st.env.set L.iv (.int k) } st₁ tr₁ a hnot hb
        have hstep2 := ih (k + 1) st₁ st' tr₂ hr
        rw [hstep2, hstep1]

/-- **Theorem 9 (`loop_agree_except_mem`)**: If `a ∉ L.body.memReads`, running `L` for `n`
    iterations from two states agreeing everywhere except `mem[a]` produces outcomes agreeing
    everywhere except `mem[a]`. -/
theorem loop_agree_except_mem (L : CountedLoop) (a : Addr) (hnot : a ∉ L.body.memReads)
    (n : Nat) (k : Int) (st₁ st₂ : State) (hagree : StateAgreeExceptMem a st₁ st₂) :
    OutcomeAgreeExceptMem a (L.run n k st₁) (L.run n k st₂) := by
  induction n generalizing k st₁ st₂ with
  | zero =>
    exact ⟨hagree, rfl⟩
  | succ m ih =>
    have hagree_iv : StateAgreeExceptMem a
        { st₁ with env := st₁.env.set L.iv (.int k) }
        { st₂ with env := st₂.env.set L.iv (.int k) } :=
      ⟨by rw [hagree.1], hagree.2⟩
    have hb := stmt_exec_agree_except_mem L.body a _ _ hnot hagree_iv
    rw [CountedLoop.run_succ, CountedLoop.run_succ]
    cases hb1 : L.body.exec { st₁ with env := st₁.env.set L.iv (.int k) } with
    | trapped c₁ tr₁ =>
      cases hb2 : L.body.exec { st₂ with env := st₂.env.set L.iv (.int k) } with
      | trapped c₂ tr₂ => rw [hb1, hb2] at hb; exact hb
      | ok _ _ => rw [hb1, hb2] at hb; exact False.elim hb
    | ok st₁' tr₁ =>
      cases hb2 : L.body.exec { st₂ with env := st₂.env.set L.iv (.int k) } with
      | trapped _ _ => rw [hb1, hb2] at hb; exact False.elim hb
      | ok st₂' tr₂ =>
        rw [hb1, hb2] at hb
        rcases hb with ⟨hagree', rfl⟩
        have hr := ih (k + 1) st₁' st₂' hagree'
        dsimp only
        cases hr1 : L.run m (k + 1) st₁' with
        | trapped c₁ tr₁' =>
          cases hr2 : L.run m (k + 1) st₂' with
          | trapped c₂ tr₂' =>
            rw [hr1, hr2] at hr; rcases hr with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          | ok _ _ => rw [hr1, hr2] at hr; exact False.elim hr
        | ok st₁'' tr₁' =>
          cases hr2 : L.run m (k + 1) st₂' with
          | trapped _ _ => rw [hr1, hr2] at hr; exact False.elim hr
          | ok st₂'' tr₂' =>
            rw [hr1, hr2] at hr; rcases hr with ⟨hagree'', rfl⟩; exact ⟨hagree'', rfl⟩

/-! ============================================================================
    Part 5: Loop-Invariant Pure Expression Hoisting (Guarded, Unconditional, Batched)
    ============================================================================ -/

/-- Static safety precondition for hoisting `assign dst rhs` out of `CountedLoop`:
    1. `dst ≠ iv` (hoisted register is not the induction variable),
    2. `dst ∉ rest.regWrites` (rest of loop body does not clobber `dst`),
    3. Every register read by `rhs` is distinct from `iv`, distinct from `dst`, and
       never written by `rest`. -/
def HoistSafe (iv dst : Reg) (rhs : Expr) (rest : Stmt) : Prop :=
  dst ≠ iv ∧
  dst ∉ rest.regWrites ∧
  ∀ r, r ∈ rhs.reads → r ≠ iv ∧ r ≠ dst ∧ r ∉ rest.regWrites

/-- Decidable executable checker for `HoistSafe`. -/
def hoistSafeB (iv dst : Reg) (rhs : Expr) (rest : Stmt) : Bool :=
  (dst != iv) &&
  !(rest.regWrites.contains dst) &&
  rhs.reads.all (fun r => (r != iv) && (r != dst) && !(rest.regWrites.contains r))

/-- **Theorem 10 (`hoistSafeB_iff`)**: Executable checker `hoistSafeB` is sound and complete
    with respect to `HoistSafe`. -/
theorem hoistSafeB_iff (iv dst : Reg) (rhs : Expr) (rest : Stmt) :
    hoistSafeB iv dst rhs rest = true ↔ HoistSafe iv dst rhs rest := by
  unfold hoistSafeB HoistSafe
  simp [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, and_assoc]

/-- Guarded preheader hoisting: executes `rhs` in the preheader ONLY when `n > 0`,
    preventing zero-trip spurious traps and zero-trip register clobbers. -/
def runHoistGuarded (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (n : Nat) (k : Int) (st : State) : Outcome :=
  if n = 0 then
    .ok st []
  else
    match rhs.eval st.env with
    | .trap code => .trapped code []
    | .ok v =>
      CountedLoop.run { iv := iv, body := rest } n k { st with env := st.env.set dst v }

/-- Unconditional preheader hoisting (safe against zero-trip traps only when `rhs.isTotal = true`). -/
def runHoistUnconditional (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (n : Nat) (k : Int) (st : State) : Outcome :=
  match rhs.eval st.env with
  | .trap code => .trapped code []
  | .ok v =>
    CountedLoop.run { iv := iv, body := rest } n k { st with env := st.env.set dst v }

/-- Helper lemma: once `dst` holds the invariant value `v = rhs.eval st.env`, re-executing
    `assign dst rhs` at the start of every remaining iteration is a semantic no-op. -/
theorem licm_hoist_steady_state (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (hsafe : HoistSafe iv dst rhs rest) (v : Val) :
    ∀ (n : Nat) (k : Int) (st : State),
      rhs.eval st.env = .ok v →
      st.env dst = v →
      CountedLoop.run { iv := iv, body := .seq (.assign dst rhs) rest } n k st =
      CountedLoop.run { iv := iv, body := rest } n k st := by
  intro n
  induction n with
  | zero =>
    intro k st _ _
    rfl
  | succ m ih =>
    intro k st heval hdst
    rcases hsafe with ⟨hdst_iv, hdst_w, hreads⟩
    have heval_iv : rhs.eval (st.env.set iv (.int k)) = .ok v := by
      rw [eval_eq_of_agree_on_reads rhs (st.env.set iv (.int k)) st.env]
      · exact heval
      · intro r hr
        exact Env.set_other st.env iv r (.int k) (hreads r hr).1
    have hset_noop : (st.env.set iv (.int k)).set dst v = st.env.set iv (.int k) := by
      apply Env.set_same_val
      rw [Env.set_other st.env iv dst (.int k) hdst_iv]
      exact hdst
    rw [CountedLoop.run_succ, CountedLoop.run_succ]
    simp only [Stmt.exec, heval_iv, hset_noop, List.nil_append]
    cases hrest : rest.exec { st with env := st.env.set iv (.int k) } with
    | trapped code tr₁ => rfl
    | ok st₁ tr₁ =>
      have hdst₁ : st₁.env dst = v := by
        have hf := stmt_frame_reg rest { st with env := st.env.set iv (.int k) } st₁ tr₁ dst hdst_w hrest
        dsimp only at hf
        rw [hf, Env.set_other st.env iv dst (.int k) hdst_iv]
        exact hdst
      have heval₁ : rhs.eval st₁.env = .ok v := by
        rw [eval_eq_of_agree_on_reads rhs st₁.env st.env]
        · exact heval
        · intro r hr
          have hrf := hreads r hr
          have hf := stmt_frame_reg rest { st with env := st.env.set iv (.int k) } st₁ tr₁ r hrf.2.2 hrest
          dsimp only at hf
          rw [hf]
          exact Env.set_other st.env iv r (.int k) hrf.1
      dsimp only
      rw [ih (k + 1) st₁ heval₁ hdst₁]

/-- **Theorem 11 (`licm_hoist_guarded_exact`)**: Guarded preheader hoisting preserves the
    EXACT `Outcome` (final `env`, final `mem`, `trace`, and `trapped` status) for ALL
    iteration counts `n >= 0`, even when `rhs` may trap (e.g. `divInt`/`modInt`). -/
theorem licm_hoist_guarded_exact (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (hsafe : HoistSafe iv dst rhs rest) (n : Nat) (k : Int) (st : State) :
    runHoistGuarded iv dst rhs rest n k st =
    CountedLoop.run { iv := iv, body := .seq (.assign dst rhs) rest } n k st := by
  cases n with
  | zero =>
    simp [runHoistGuarded, CountedLoop.run]
  | succ m =>
    rcases hsafe with ⟨hdst_iv, hdst_w, hreads⟩
    have hsafe' : HoistSafe iv dst rhs rest := ⟨hdst_iv, hdst_w, hreads⟩
    have heval_iv : rhs.eval (st.env.set iv (.int k)) = rhs.eval st.env := by
      apply eval_eq_of_agree_on_reads
      intro r hr
      exact Env.set_other st.env iv r (.int k) (hreads r hr).1
    simp only [runHoistGuarded, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    cases he : rhs.eval st.env with
    | trap code =>
      rw [CountedLoop.run_succ]
      simp [Stmt.exec, heval_iv, he]
    | ok v =>
      have hcomm : (st.env.set dst v).set iv (.int k) = (st.env.set iv (.int k)).set dst v :=
        Env.set_comm st.env dst iv v (.int k) hdst_iv
      dsimp only
      rw [CountedLoop.run_succ, CountedLoop.run_succ]
      simp only [Stmt.exec, heval_iv, he, hcomm, List.nil_append]
      cases hrest : rest.exec { st with env := (st.env.set iv (.int k)).set dst v } with
      | trapped code tr₁ => rfl
      | ok st₁ tr₁ =>
        have hdst₁ : st₁.env dst = v := by
          have hf := stmt_frame_reg rest { st with env := (st.env.set iv (.int k)).set dst v } st₁ tr₁ dst hdst_w hrest
          dsimp only at hf
          rw [hf]
          exact Env.set_self _ dst v
        have heval₁ : rhs.eval st₁.env = .ok v := by
          rw [eval_eq_of_agree_on_reads rhs st₁.env st.env]
          · exact he
          · intro r hr
            have hrf := hreads r hr
            have hf := stmt_frame_reg rest { st with env := (st.env.set iv (.int k)).set dst v } st₁ tr₁ r hrf.2.2 hrest
            dsimp only at hf
            rw [hf, Env.set_other _ dst r v hrf.2.1]
            exact Env.set_other st.env iv r (.int k) hrf.1
        dsimp only
        rw [licm_hoist_steady_state iv dst rhs rest hsafe' v m (k + 1) st₁ heval₁ hdst₁]

/-- **Theorem 12 (`licm_hoist_unconditional_nonzero_exact`)**: For `n > 0`, unconditional
    preheader hoisting equals guarded preheader hoisting and preserves exact `Outcome`. -/
theorem licm_hoist_unconditional_nonzero_exact (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (hsafe : HoistSafe iv dst rhs rest) (n : Nat) (hn : n > 0) (k : Int) (st : State) :
    runHoistUnconditional iv dst rhs rest n k st =
    CountedLoop.run { iv := iv, body := .seq (.assign dst rhs) rest } n k st := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  rw [← licm_hoist_guarded_exact iv dst rhs rest hsafe n k st]
  simp [runHoistGuarded, runHoistUnconditional, hne]

/-- **Theorem 13 (`licm_hoist_unconditional_total_all_n`)**: When `rhs.isTotal = true`,
    unconditional preheader hoisting never introduces a zero-trip trap and agrees with
    the original loop on `mem`, `trace`, and every register `r ≠ dst` for ALL `n >= 0`. -/
theorem licm_hoist_unconditional_total_all_n (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (hsafe : HoistSafe iv dst rhs rest) (htotal : rhs.isTotal = true)
    (n : Nat) (k : Int) (st : State) :
    OutcomeAgreeExceptReg dst
      (runHoistUnconditional iv dst rhs rest n k st)
      (CountedLoop.run { iv := iv, body := .seq (.assign dst rhs) rest } n k st) := by
  cases n with
  | zero =>
    obtain ⟨v, hv⟩ := eval_total_is_ok rhs st.env htotal
    simp only [runHoistUnconditional, hv, CountedLoop.run]
    exact ⟨⟨fun x hx => Env.set_other st.env dst x v hx, rfl⟩, rfl⟩
  | succ m =>
    have heq := licm_hoist_unconditional_nonzero_exact iv dst rhs rest hsafe (m + 1) (Nat.succ_pos m) k st
    rw [heq]
    cases CountedLoop.run { iv := iv, body := .seq (.assign dst rhs) rest } (m + 1) k st with
    | ok st' tr => exact ⟨⟨fun _ _ => rfl, rfl⟩, rfl⟩
    | trapped c tr => exact ⟨rfl, rfl⟩

/-- Batched hoisting of a list of loop-invariant bindings `[(dst₁, rhs₁), ..., (dst_k, rhs_k)]`,
    supporting cascading dependencies where `rhs_j` may read earlier hoisted `dst_i` (`i < j`). -/
def mkAssignSeq : List (Reg × Expr) → Stmt → Stmt
  | [], rest => rest
  | (dst, rhs) :: bs, rest => .seq (.assign dst rhs) (mkAssignSeq bs rest)

def evalBindingList (ρ : Env) : List (Reg × Expr) → Except TrapCode Env
  | [] => .ok ρ
  | (dst, rhs) :: bs =>
    match rhs.eval ρ with
    | .trap code => .error code
    | .ok v => evalBindingList (ρ.set dst v) bs

def BatchHoistSafe (iv : Reg) : List (Reg × Expr) → Stmt → Prop
  | [], _ => True
  | (dst, rhs) :: bs, rest =>
    HoistSafe iv dst rhs (mkAssignSeq bs rest) ∧ BatchHoistSafe iv bs rest

def runBatchHoistGuarded (iv : Reg) (bs : List (Reg × Expr)) (rest : Stmt)
    (n : Nat) (k : Int) (st : State) : Outcome :=
  if n = 0 then
    .ok st []
  else
    match evalBindingList st.env bs with
    | .error code => .trapped code []
    | .ok env' => CountedLoop.run { iv := iv, body := rest } n k { st with env := env' }

/-- **Theorem 14 (`licm_batch_hoist_guarded_exact`)**: Guarded hoisting of an entire
    cascading batch of pure loop-invariant bindings preserves exact `Outcome` for all `n >= 0`. -/
theorem licm_batch_hoist_guarded_exact (iv : Reg) (bs : List (Reg × Expr)) (rest : Stmt)
    (hsafe : BatchHoistSafe iv bs rest) (n : Nat) (k : Int) (st : State) :
    runBatchHoistGuarded iv bs rest n k st =
    CountedLoop.run { iv := iv, body := mkAssignSeq bs rest } n k st := by
  induction bs generalizing st with
  | nil =>
    cases n with
    | zero => simp [runBatchHoistGuarded, CountedLoop.run]
    | succ m => simp [runBatchHoistGuarded, evalBindingList, mkAssignSeq]
  | cons hd tl ih =>
    rcases hd with ⟨dst, rhs⟩
    rcases hsafe with ⟨hhead, htail⟩
    cases n with
    | zero =>
      simp [runBatchHoistGuarded, CountedLoop.run]
    | succ m =>
      dsimp only [mkAssignSeq]
      have hstep1 := licm_hoist_guarded_exact iv dst rhs (mkAssignSeq tl rest) hhead (m + 1) k st
      rw [← hstep1]
      simp only [runBatchHoistGuarded, runHoistGuarded, evalBindingList,
                 Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      cases he : rhs.eval st.env with
      | trap code => rfl
      | ok v =>
        have hstep2 := ih htail { st with env := st.env.set dst v }
        simp only [runBatchHoistGuarded, Nat.add_eq_zero_iff, Nat.one_ne_zero,
                   and_false, ↓reduceIte] at hstep2
        exact hstep2

/-! ============================================================================
    Part 6: Loop-Invariant & Loop-Carried Store Sinking to Exit Blocks
    ============================================================================ -/

/-- Static safety precondition for sinking a post-body store `store addr rhs` to the
    guarded exit block:
    1. `addr ∉ body.memReads` (no read in the loop body aliases `addr`),
    2. `addr ∉ body.memWrites` (no other write in the loop body aliases `addr`),
    3. `rhs.isTotal = true` (evaluating `rhs` cannot trap, so sinking never delays/suppresses traps). -/
def PostStoreSinkSafe (addr : Addr) (rhs : Expr) (body : Stmt) : Prop :=
  addr ∉ body.memReads ∧ addr ∉ body.memWrites ∧ rhs.isTotal = true

def postStoreSinkSafeB (addr : Addr) (rhs : Expr) (body : Stmt) : Bool :=
  !(body.memReads.contains addr) && !(body.memWrites.contains addr) && rhs.isTotal

/-- **Theorem 15 (`postStoreSinkSafeB_iff`)**: Executable checker `postStoreSinkSafeB` matches
    `PostStoreSinkSafe`. -/
theorem postStoreSinkSafeB_iff (addr : Addr) (rhs : Expr) (body : Stmt) :
    postStoreSinkSafeB addr rhs body = true ↔ PostStoreSinkSafe addr rhs body := by
  unfold postStoreSinkSafeB PostStoreSinkSafe
  simp [Bool.and_eq_true, and_assoc]

/-- Guarded exit-block store sinking: executes `body` for `n` iterations without the in-loop
    store, then writes `mem[addr] := rhs` ONCE in the exit block ONLY if `n > 0` and the loop
    exited normally (did not trap). -/
def runPostStoreSinkGuarded (iv : Reg) (body : Stmt) (addr : Addr) (rhs : Expr)
    (n : Nat) (k : Int) (st : State) : Outcome :=
  if n = 0 then
    .ok st []
  else
    match CountedLoop.run { iv := iv, body := body } n k st with
    | .trapped code tr => .trapped code tr
    | .ok st' tr =>
      match rhs.eval st'.env with
      | .trap code => .trapped code tr
      | .ok v => .ok { st' with mem := st'.mem.set addr v } tr

/-- Core induction lemma for post-body store sinking over non-empty (`m + 1`) loops:
    comparing `CountedLoop.run { iv, body := .seq body (.store addr rhs) } (m+1) k st₁`
    against `CountedLoop.run { iv, body } (m+1) k st₂` + exit-block store, starting from
    any two states agreeing everywhere except possibly on `mem[addr]`. -/
theorem post_store_sink_succ_aux (iv : Reg) (body : Stmt) (addr : Addr) (rhs : Expr)
    (hsafe : PostStoreSinkSafe addr rhs body) :
    ∀ (m : Nat) (k : Int) (st₁ st₂ : State),
      StateAgreeExceptMem addr st₁ st₂ →
      (match CountedLoop.run { iv := iv, body := body } (m + 1) k st₂ with
       | .trapped code tr => .trapped code tr
       | .ok st' tr =>
         match rhs.eval st'.env with
         | .trap code => .trapped code tr
         | .ok v => .ok { st' with mem := st'.mem.set addr v } tr) =
      CountedLoop.run { iv := iv, body := .seq body (.store addr rhs) } (m + 1) k st₁ := by
  intro m
  induction m with
  | zero =>
    intro k st₁ st₂ hagree
    rcases hsafe with ⟨hnoR, hnoW, htot⟩
    have hagree_iv : StateAgreeExceptMem addr
        { st₁ with env := st₁.env.set iv (.int k) }
        { st₂ with env := st₂.env.set iv (.int k) } :=
      ⟨by rw [hagree.1], hagree.2⟩
    have hb := stmt_exec_agree_except_mem body addr _ _ hnoR hagree_iv
    rw [CountedLoop.run_succ, CountedLoop.run_succ]
    simp only [CountedLoop.run, Stmt.exec, List.append_nil]
    cases hb1 : body.exec { st₁ with env := st₁.env.set iv (.int k) } with
    | trapped c₁ tr₁ =>
      cases hb2 : body.exec { st₂ with env := st₂.env.set iv (.int k) } with
      | trapped c₂ tr₂ =>
        rw [hb1, hb2] at hb; rcases hb with ⟨rfl, rfl⟩; rfl
      | ok _ _ =>
        rw [hb1, hb2] at hb; exact False.elim hb
    | ok st₁' tr₁ =>
      cases hb2 : body.exec { st₂ with env := st₂.env.set iv (.int k) } with
      | trapped _ _ =>
        rw [hb1, hb2] at hb; exact False.elim hb
      | ok st₂' tr₂ =>
        rw [hb1, hb2] at hb
        rcases hb with ⟨hagree', rfl⟩
        obtain ⟨v, hv⟩ := eval_total_is_ok rhs st₂'.env htot
        have hv1 : rhs.eval st₁'.env = .ok v := by rw [hagree'.1]; exact hv
        simp only [hv, hv1, List.append_nil]
        congr 1
        cases st₁' with
        | mk e₁ m₁ =>
          cases st₂' with
          | mk e₂ m₂ =>
            simp only [StateAgreeExceptMem] at hagree'
            rcases hagree' with ⟨rfl, hm⟩
            congr 1
            funext x
            by_cases hxa : x = addr
            · subst hxa; simp [Mem.set]
            · simp [Mem.set, hxa, hm x hxa]
  | succ m' ih =>
    intro k st₁ st₂ hagree
    rcases hsafe with ⟨hnoR, hnoW, htot⟩
    have hagree_iv : StateAgreeExceptMem addr
        { st₁ with env := st₁.env.set iv (.int k) }
        { st₂ with env := st₂.env.set iv (.int k) } :=
      ⟨by rw [hagree.1], hagree.2⟩
    have hb := stmt_exec_agree_except_mem body addr _ _ hnoR hagree_iv
    rw [CountedLoop.run_succ, CountedLoop.run_succ]
    simp only [Stmt.exec]
    cases hb1 : body.exec { st₁ with env := st₁.env.set iv (.int k) } with
    | trapped c₁ tr₁ =>
      cases hb2 : body.exec { st₂ with env := st₂.env.set iv (.int k) } with
      | trapped c₂ tr₂ =>
        rw [hb1, hb2] at hb; rcases hb with ⟨rfl, rfl⟩; rfl
      | ok _ _ =>
        rw [hb1, hb2] at hb; exact False.elim hb
    | ok st₁' tr₁ =>
      cases hb2 : body.exec { st₂ with env := st₂.env.set iv (.int k) } with
      | trapped _ _ =>
        rw [hb1, hb2] at hb; exact False.elim hb
      | ok st₂' tr₂ =>
        rw [hb1, hb2] at hb
        rcases hb with ⟨hagree', rfl⟩
        obtain ⟨v, hv1⟩ := eval_total_is_ok rhs st₁'.env htot
        simp only [hv1, List.append_nil]
        have hagree_next : StateAgreeExceptMem addr
            { st₁' with mem := st₁'.mem.set addr v } st₂' :=
          ⟨hagree'.1, fun x hx => by simp [Mem.set, hx, hagree'.2 x hx]⟩
        have hrec := ih (k + 1) { st₁' with mem := st₁'.mem.set addr v } st₂' hagree_next
        rw [← hrec]
        cases CountedLoop.run { iv := iv, body := body } (m' + 1) (k + 1) st₂' with
        | trapped c₂ tr₂ => rfl
        | ok st₂'' tr₂ =>
          dsimp only
          cases rhs.eval st₂''.env with
          | trap c => rfl
          | ok v₂ => rfl

/-- **Theorem 16 (`licm_post_store_sink_guarded_exact`)**: Guarded exit-block store sinking
    preserves the EXACT `Outcome` (final `env`, final `mem`, `trace`, and `trapped` status)
    for ALL iteration counts `n >= 0` (covering both loop-invariant and loop-carried `rhs`). -/
theorem licm_post_store_sink_guarded_exact (iv : Reg) (body : Stmt) (addr : Addr) (rhs : Expr)
    (hsafe : PostStoreSinkSafe addr rhs body) (n : Nat) (k : Int) (st : State) :
    runPostStoreSinkGuarded iv body addr rhs n k st =
    CountedLoop.run { iv := iv, body := .seq body (.store addr rhs) } n k st := by
  cases n with
  | zero =>
    simp [runPostStoreSinkGuarded, CountedLoop.run]
  | succ m =>
    simp only [runPostStoreSinkGuarded, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    exact post_store_sink_succ_aux iv body addr rhs hsafe m k st st ⟨rfl, fun _ _ => rfl⟩

/-- Static safety precondition for sinking a PRE-body loop-invariant store `store addr rhs; body`
    to the guarded exit block:
    1. `addr ∉ body.memReads` and `addr ∉ body.memWrites`,
    2. `rhs.isTotal = true`,
    3. `rhs` is loop-invariant (`∀ r ∈ rhs.reads, r ≠ iv ∧ r ∉ body.regWrites`). -/
def PreStoreSinkSafe (iv : Reg) (addr : Addr) (rhs : Expr) (body : Stmt) : Prop :=
  addr ∉ body.memReads ∧
  addr ∉ body.memWrites ∧
  rhs.isTotal = true ∧
  ∀ r, r ∈ rhs.reads → r ≠ iv ∧ r ∉ body.regWrites

/-- Helper: a pre-body loop-invariant total store commutes with `body`, reducing pre-body
    store sinking cleanly to post-body store sinking! -/
theorem pre_store_commutes_with_body (iv : Reg) (body : Stmt) (addr : Addr) (rhs : Expr)
    (hsafe : PreStoreSinkSafe iv addr rhs body) (k : Int) (st : State) :
    (Stmt.seq (.store addr rhs) body).exec { st with env := st.env.set iv (.int k) } =
    (Stmt.seq body (.store addr rhs)).exec { st with env := st.env.set iv (.int k) } := by
  rcases hsafe with ⟨hnoR, hnoW, htot, hinv⟩
  obtain ⟨v, hv⟩ := eval_total_is_ok rhs (st.env.set iv (.int k)) htot
  have hagree : StateAgreeExceptMem addr
      { env := st.env.set iv (.int k), mem := st.mem.set addr v }
      { st with env := st.env.set iv (.int k) } :=
    ⟨rfl, fun x hx => Mem.set_other st.mem addr x v hx⟩
  have hb := stmt_exec_agree_except_mem body addr _ _ hnoR hagree
  simp only [Stmt.exec, hv, List.nil_append]
  cases hb1 : body.exec { env := st.env.set iv (.int k), mem := st.mem.set addr v } with
  | trapped c₁ tr₁ =>
    cases hb2 : body.exec { st with env := st.env.set iv (.int k) } with
    | trapped c₂ tr₂ => rw [hb1, hb2] at hb; rcases hb with ⟨rfl, rfl⟩; rfl
    | ok _ _ => rw [hb1, hb2] at hb; exact False.elim hb
  | ok st₁' tr₁ =>
    cases hb2 : body.exec { st with env := st.env.set iv (.int k) } with
    | trapped _ _ => rw [hb1, hb2] at hb; exact False.elim hb
    | ok st₂' tr₂ =>
      rw [hb1, hb2] at hb
      rcases hb with ⟨hagree', rfl⟩
      have hv2 : rhs.eval st₂'.env = .ok v := by
        rw [eval_eq_of_agree_on_reads rhs st₂'.env (st.env.set iv (.int k))]
        · exact hv
        · intro r hr
          exact stmt_frame_reg body { st with env := st.env.set iv (.int k) } st₂' tr₁ r (hinv r hr).2 hb2
      have hmem1_addr : st₁'.mem addr = v := by
        rw [stmt_frame_mem body _ st₁' tr₁ addr hnoW hb1]
        exact Mem.set_self st.mem addr v
      simp only [hv2, List.append_nil]
      congr 1
      cases st₁' with
      | mk e₁ m₁ =>
        cases st₂' with
        | mk e₂ m₂ =>
          simp only [StateAgreeExceptMem] at hagree'
          rcases hagree' with ⟨rfl, hm⟩
          congr 1
          funext x
          by_cases hxa : x = addr
          · subst hxa
            simp only [Mem.set, ↓reduceIte]
            exact hmem1_addr
          · simp [Mem.set, hxa, hm x hxa]

/-- **Theorem 17 (`licm_pre_store_sink_guarded_exact`)**: Guarded exit-block store sinking of
    a pre-body loop-invariant total store preserves exact `Outcome` for all `n >= 0`. -/
theorem licm_pre_store_sink_guarded_exact (iv : Reg) (body : Stmt) (addr : Addr) (rhs : Expr)
    (hsafe : PreStoreSinkSafe iv addr rhs body) (n : Nat) (k : Int) (st : State) :
    runPostStoreSinkGuarded iv body addr rhs n k st =
    CountedLoop.run { iv := iv, body := .seq (.store addr rhs) body } n k st := by
  have hpost : PostStoreSinkSafe addr rhs body := ⟨hsafe.1, hsafe.2.1, hsafe.2.2.1⟩
  rw [licm_post_store_sink_guarded_exact iv body addr rhs hpost n k st]
  induction n generalizing k st with
  | zero => rfl
  | succ m ih =>
    rw [CountedLoop.run_succ, CountedLoop.run_succ]
    rw [← pre_store_commutes_with_body iv body addr rhs hsafe k st]
    cases (Stmt.seq (.store addr rhs) body).exec { st with env := st.env.set iv (.int k) } with
    | trapped code tr₁ => rfl
    | ok st₁ tr₁ =>
      dsimp only
      rw [ih (k + 1) st₁]

/-! ============================================================================
    Part 7: Combined Master Theorem (Hoist + Store-Sink + `@cryptosafe` Gate)
    ============================================================================ -/

/-- Combined LICM transformation:
    - If `cryptosafe = true`: executes the original loop verbatim (fail-closed CT preservation).
    - If `cryptosafe = false`: hoists `dst := rhsHoist` to a zero-trip-guarded preheader AND
      sinks `store addr rhsSink` to a zero-trip-guarded exit block. -/
def runLicmHoistAndStoreSink (cryptosafe : Bool)
    (iv dst : Reg) (rhsHoist : Expr) (mid : Stmt) (addr : Addr) (rhsSink : Expr)
    (n : Nat) (k : Int) (st : State) : Outcome :=
  if cryptosafe then
    CountedLoop.run
      { iv := iv, body := .seq (.assign dst rhsHoist) (.seq mid (.store addr rhsSink)) }
      n k st
  else if n = 0 then
    .ok st []
  else
    match rhsHoist.eval st.env with
    | .trap code => .trapped code []
    | .ok v =>
      match CountedLoop.run { iv := iv, body := mid } n k { st with env := st.env.set dst v } with
      | .trapped code tr => .trapped code tr
      | .ok st' tr =>
        match rhsSink.eval st'.env with
        | .trap code => .trapped code tr
        | .ok vs => .ok { st' with mem := st'.mem.set addr vs } tr

/-- **Theorem 18 (`licm_hoist_and_store_sink_master_sound`)**:
    Master Zero-Trust Soundness Theorem.
    For ALL `cryptosafe : Bool`, ALL iteration counts `n >= 0`, ALL starting indices `k : Int`,
    and ALL initial states `st : State`:
    if `HoistSafe iv dst rhsHoist (.seq mid (.store addr rhsSink))` and
    `PostStoreSinkSafe addr rhsSink mid`, then hoisting `dst := rhsHoist` into a
    zero-trip-guarded preheader AND sinking `store addr rhsSink` into a zero-trip-guarded
    exit block preserves the EXACT `Outcome` (identical final registers, identical final memory,
    identical observable output trace, and identical trap code & prefix trace). -/
theorem licm_hoist_and_store_sink_master_sound (cryptosafe : Bool)
    (iv dst : Reg) (rhsHoist : Expr) (mid : Stmt) (addr : Addr) (rhsSink : Expr)
    (hhoist : HoistSafe iv dst rhsHoist (.seq mid (.store addr rhsSink)))
    (hsink : PostStoreSinkSafe addr rhsSink mid)
    (n : Nat) (k : Int) (st : State) :
    runLicmHoistAndStoreSink cryptosafe iv dst rhsHoist mid addr rhsSink n k st =
    CountedLoop.run
      { iv := iv, body := .seq (.assign dst rhsHoist) (.seq mid (.store addr rhsSink)) }
      n k st := by
  cases cryptosafe with
  | true =>
    simp [runLicmHoistAndStoreSink]
  | false =>
    cases n with
    | zero =>
      simp [runLicmHoistAndStoreSink, CountedLoop.run]
    | succ m =>
      have h1 := licm_hoist_guarded_exact iv dst rhsHoist (.seq mid (.store addr rhsSink))
        hhoist (m + 1) k st
      rw [← h1]
      simp only [runLicmHoistAndStoreSink, runHoistGuarded, Bool.false_eq_true, ↓reduceIte,
                 Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
      cases he : rhsHoist.eval st.env with
      | trap code => rfl
      | ok v =>
        have h2 := licm_post_store_sink_guarded_exact iv mid addr rhsSink hsink
          (m + 1) k { st with env := st.env.set dst v }
        simp only [runPostStoreSinkGuarded, Nat.add_eq_zero_iff, Nat.one_ne_zero,
                   and_false, ↓reduceIte] at h2
        exact h2

/-! ============================================================================
    Part 8: Sharp Negative Controls (Precondition Necessity Counterexamples)
    ============================================================================ -/

def zeroEnv : Env := fun _ => .int 0
def zeroMem : Mem := fun _ => .int 0
def zeroState : State := { env := zeroEnv, mem := zeroMem }

def outcomeTrace : Outcome → List Event
  | .ok _ tr => tr
  | .trapped _ tr => tr

def outcomeTrap : Outcome → Option TrapCode
  | .ok _ _ => none
  | .trapped c _ => some c

def outcomeReg (r : Reg) : Outcome → Option Val
  | .ok st _ => some (st.env r)
  | .trapped _ _ => none

def outcomeMem (a : Addr) : Outcome → Option Val
  | .ok st _ => some (st.mem a)
  | .trapped _ _ => none

/-- **Negative Control 1 (`neg_ctrl_unguarded_hoist_zero_trip_trap`)**:
    Hoisting a potentially-trapping pure expression (`10 / 0`) unconditionally into the
    preheader introduces a spurious `trapDivByZero` on a 0-trip loop (`n = 0`), whereas
    the guarded preheader hoist matches the original `.ok` outcome. -/
theorem neg_ctrl_unguarded_hoist_zero_trip_trap :
    let rhs : Expr := .divInt (.constInt 10) (.constInt 0)
    let orig := CountedLoop.run { iv := 0, body := .seq (.assign 1 rhs) .nop } 0 0 zeroState
    let bad  := runHoistUnconditional 0 1 rhs .nop 0 0 zeroState
    let good := runHoistGuarded 0 1 rhs .nop 0 0 zeroState
    outcomeTrap orig = none ∧
    outcomeTrap bad = some trapDivByZero ∧
    outcomeTrap good = none ∧
    outcomeTrap bad ≠ outcomeTrap orig := by
  decide

/-- **Negative Control 2 (`neg_ctrl_unguarded_hoist_zero_trip_env_clobber`)**:
    Even for a total constant `42`, unguarded preheader hoisting clobbers `env[1]` on `n = 0`,
    whereas guarded preheader hoisting preserves `env[1] = 0`. -/
theorem neg_ctrl_unguarded_hoist_zero_trip_env_clobber :
    let orig := CountedLoop.run { iv := 0, body := .seq (.assign 1 (.constInt 42)) .nop } 0 0 zeroState
    let bad  := runHoistUnconditional 0 1 (.constInt 42) .nop 0 0 zeroState
    let good := runHoistGuarded 0 1 (.constInt 42) .nop 0 0 zeroState
    outcomeReg 1 orig = some (.int 0) ∧
    outcomeReg 1 bad = some (.int 42) ∧
    outcomeReg 1 good = some (.int 0) ∧
    outcomeReg 1 bad ≠ outcomeReg 1 orig := by
  decide

/-- **Negative Control 3 (`neg_ctrl_hoist_iv_dependent_unsound`)**:
    Hoisting an IV-dependent expression (`iv + 1`) violates `HoistSafe` and produces
    wrong observable output on `n = 2` (`[1, 1]` instead of `[1, 2]`). -/
theorem neg_ctrl_hoist_iv_dependent_unsound :
    let rhs : Expr := .add (.reg 0) (.constInt 1)
    let rest : Stmt := .emit (.reg 1)
    let orig := CountedLoop.run { iv := 0, body := .seq (.assign 1 rhs) rest } 2 0 zeroState
    let bad  := runHoistGuarded 0 1 rhs rest 2 0 zeroState
    ¬ HoistSafe 0 1 rhs rest ∧
    outcomeTrace orig = [.emit (.int 1), .emit (.int 2)] ∧
    outcomeTrace bad = [.emit (.int 1), .emit (.int 1)] ∧
    outcomeTrace bad ≠ outcomeTrace orig := by
  refine ⟨fun h => (h.2.2 0 (by simp [Expr.reads])).1 rfl, by decide, by decide, by decide⟩

/-- **Negative Control 4 (`neg_ctrl_hoist_loop_carried_unsound`)**:
    Hoisting an expression reading a loop-carried register (`r2 + 1` where `r2` is updated
    each iteration) violates `HoistSafe` and corrupts the observable trace on `n = 2`. -/
theorem neg_ctrl_hoist_loop_carried_unsound :
    let rhs : Expr := .add (.reg 2) (.constInt 1)
    let rest : Stmt := .seq (.emit (.reg 1)) (.assign 2 (.add (.reg 2) (.constInt 10)))
    let orig := CountedLoop.run { iv := 0, body := .seq (.assign 1 rhs) rest } 2 0 zeroState
    let bad  := runHoistGuarded 0 1 rhs rest 2 0 zeroState
    ¬ HoistSafe 0 1 rhs rest ∧
    outcomeTrace orig = [.emit (.int 1), .emit (.int 11)] ∧
    outcomeTrace bad = [.emit (.int 1), .emit (.int 1)] ∧
    outcomeTrace bad ≠ outcomeTrace orig := by
  refine ⟨fun h => (h.2.2 2 (by simp [Expr.reads])).2.2 (by simp [Stmt.regWrites]),
          by decide, by decide, by decide⟩

/-- Unguarded exit-block store sink (missing `n > 0` guard) for negative control 5. -/
def runPostStoreSinkUnguarded (iv : Reg) (body : Stmt) (addr : Addr) (rhs : Expr)
    (n : Nat) (k : Int) (st : State) : Outcome :=
  match CountedLoop.run { iv := iv, body := body } n k st with
  | .trapped code tr => .trapped code tr
  | .ok st' tr =>
    match rhs.eval st'.env with
    | .trap code => .trapped code tr
    | .ok v => .ok { st' with mem := st'.mem.set addr v } tr

/-- **Negative Control 5 (`neg_ctrl_store_sink_unguarded_zero_trip`)**:
    Sinking a store to the exit block WITHOUT an `n > 0` guard clobbers `mem[0]` on `n = 0`. -/
theorem neg_ctrl_store_sink_unguarded_zero_trip :
    let orig := CountedLoop.run { iv := 0, body := .seq .nop (.store 0 (.constInt 99)) } 0 0 zeroState
    let bad  := runPostStoreSinkUnguarded 0 .nop 0 (.constInt 99) 0 0 zeroState
    let good := runPostStoreSinkGuarded 0 .nop 0 (.constInt 99) 0 0 zeroState
    outcomeMem 0 orig = some (.int 0) ∧
    outcomeMem 0 bad = some (.int 99) ∧
    outcomeMem 0 good = some (.int 0) ∧
    outcomeMem 0 bad ≠ outcomeMem 0 orig := by
  decide

/-- **Negative Control 6 (`neg_ctrl_store_sink_aliased_read_unsound`)**:
    Sinking `store 0 7` when the loop body reads `mem[0]` violates `PostStoreSinkSafe`
    and corrupts the observable output trace on `n = 2` (`[0, 0]` instead of `[0, 7]`). -/
theorem neg_ctrl_store_sink_aliased_read_unsound :
    let body : Stmt := .seq (.load 1 0) (.emit (.reg 1))
    let orig := CountedLoop.run { iv := 0, body := .seq body (.store 0 (.constInt 7)) } 2 0 zeroState
    let bad  := runPostStoreSinkGuarded 0 body 0 (.constInt 7) 2 0 zeroState
    ¬ PostStoreSinkSafe 0 (.constInt 7) body ∧
    outcomeTrace orig = [.emit (.int 0), .emit (.int 7)] ∧
    outcomeTrace bad = [.emit (.int 0), .emit (.int 0)] ∧
    outcomeTrace bad ≠ outcomeTrace orig := by
  refine ⟨fun h => h.1 (by simp [Stmt.memReads]), by decide, by decide, by decide⟩

/-- **Negative Control 7 (`neg_ctrl_store_sink_aliased_write_unsound`)**:
    Sinking a pre-body store `store 0 5` past a loop body that also writes `mem[0] := 9`
    violates `PostStoreSinkSafe` and overwrites the body's store (`5` instead of `9`). -/
theorem neg_ctrl_store_sink_aliased_write_unsound :
    let body : Stmt := .store 0 (.constInt 9)
    let orig := CountedLoop.run { iv := 0, body := .seq (.store 0 (.constInt 5)) body } 1 0 zeroState
    let bad  := runPostStoreSinkGuarded 0 body 0 (.constInt 5) 1 0 zeroState
    ¬ PostStoreSinkSafe 0 (.constInt 5) body ∧
    outcomeMem 0 orig = some (.int 9) ∧
    outcomeMem 0 bad = some (.int 5) ∧
    outcomeMem 0 bad ≠ outcomeMem 0 orig := by
  refine ⟨fun h => h.2.1 (by simp [Stmt.memWrites]), by decide, by decide, by decide⟩

/-- **Negative Control 8 (`neg_ctrl_store_sink_trapping_rhs_unsound`)**:
    Sinking a potentially-trapping store (`store 0 (10 / 0)`) to the exit block violates
    `PostStoreSinkSafe` (`rhs.isTotal = false`) and alters the observable trace before
    trapping on `n = 2` (original traps on iteration 0 after 1 emit; sunk emits twice first). -/
theorem neg_ctrl_store_sink_trapping_rhs_unsound :
    let rhs : Expr := .divInt (.constInt 10) (.constInt 0)
    let body : Stmt := .emit (.reg 0)
    let orig := CountedLoop.run { iv := 0, body := .seq body (.store 0 rhs) } 2 0 zeroState
    let bad  := runPostStoreSinkGuarded 0 body 0 rhs 2 0 zeroState
    ¬ PostStoreSinkSafe 0 rhs body ∧
    outcomeTrace orig = [.emit (.int 0)] ∧
    outcomeTrace bad = [.emit (.int 0), .emit (.int 1)] ∧
    outcomeTrace bad ≠ outcomeTrace orig := by
  refine ⟨fun h => by have ht := h.2.2; simp [Expr.isTotal] at ht, by decide, by decide, by decide⟩

end ZedVerify.LicmLoopInvariantHoistPureSound

#print axioms ZedVerify.LicmLoopInvariantHoistPureSound.licm_hoist_and_store_sink_master_sound
