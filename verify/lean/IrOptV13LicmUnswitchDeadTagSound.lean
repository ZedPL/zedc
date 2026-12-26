/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  V13 LICM, Loop Unswitching & Dominating Tag-Guard Elimination Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IrOptV13LicmUnswitchDeadTagSound.lean

  Formalizes and proves the core soundness invariants of the V13 loop
  optimization pipeline over counted SSA loops with exact observable traces:
    1. Pure Expression Framing & Counted SSA Loop Semantics
    2. V13 Loop-Invariant Code Motion (LICM): single, zero-trip-guarded, & batched
    3. V13 Loop Unswitching: pre/post-wrapped & nested 4-way specialization
    4. V13 Dominating Union Tag-Guard & Dead-Arm Elimination (exact & multi-tag)
    5. Master Combined V13 Pipeline & 7 Sharp Negative Controls

  Zero external imports (pure Lean 4 core + Init), fully kernel-checked proofs.
-/

namespace ZedVerify.IrOptV13LicmUnswitchDeadTagSound

/-! ============================================================================
    Part 1: Values, Tagged Unions, SSA Environments, & Pure Expressions
    ============================================================================ -/

abbrev Reg := Nat
abbrev Tag := Nat

inductive Val where
  | int    (v : Int)
  | bool   (b : Bool)
  | tagged (t : Tag) (payload : Int)
  deriving DecidableEq, Repr

abbrev Env := Reg → Val

def Env.set (ρ : Env) (r : Reg) (v : Val) : Env :=
  fun x => if x = r then v else ρ x

theorem Env.set_self (ρ : Env) (r : Reg) (v : Val) : (ρ.set r v) r = v := by simp [Env.set]
theorem Env.set_other (ρ : Env) (r x : Reg) (v : Val) (h : x ≠ r) : (ρ.set r v) x = ρ x := by simp [Env.set, h]

/-- Predicate asserting register `u` holds a tagged union value with tag `t`. -/
def hasTag (ρ : Env) (u : Reg) (t : Tag) : Prop := ∃ p : Int, ρ u = Val.tagged t p

/-- Pure side-effect-free SSA expressions over integers, booleans, and unions. -/
inductive Expr where
  | constInt    (n : Int)
  | constBool   (b : Bool)
  | constTagged (t : Tag) (p : Int)
  | reg         (r : Reg)
  | add         (a b : Expr)
  | sub         (a b : Expr)
  | ltInt       (a b : Expr)
  | isTag       (e : Expr) (t : Tag)
  | payloadOf   (e : Expr)
  deriving DecidableEq, Repr

def Expr.eval (ρ : Env) : Expr → Val
  | .constInt n      => .int n
  | .constBool b     => .bool b
  | .constTagged t p => .tagged t p
  | .reg r           => ρ r
  | .add a b => match a.eval ρ, b.eval ρ with | .int x, .int y => .int (x + y) | _, _ => .int 0
  | .sub a b => match a.eval ρ, b.eval ρ with | .int x, .int y => .int (x - y) | _, _ => .int 0
  | .ltInt a b => match a.eval ρ, b.eval ρ with | .int x, .int y => .bool (decide (x < y)) | _, _ => .bool false
  | .isTag e t => match e.eval ρ with | .tagged t' _ => .bool (decide (t' = t)) | _ => .bool false
  | .payloadOf e => match e.eval ρ with | .tagged _ p => .int p | _ => .int 0

def Expr.evalBool (ρ : Env) (e : Expr) : Bool :=
  match e.eval ρ with | .bool true => true | _ => false

def Expr.reads : Expr → List Reg
  | .constInt _ | .constBool _ | .constTagged _ _ => []
  | .reg r => [r]
  | .add a b | .sub a b | .ltInt a b => a.reads ++ b.reads
  | .isTag a _ | .payloadOf a => a.reads

def Expr.pureDisjoint (e : Expr) (written : List Reg) : Prop := ∀ r, r ∈ e.reads → r ∉ written
def Expr.pureDisjointB (e : Expr) (written : List Reg) : Bool := e.reads.all (fun r => !written.contains r)

/-- **Theorem 1 (`eval_eq_of_agree_on_reads`)**: Pure evaluation depends only on `e.reads`. -/
theorem eval_eq_of_agree_on_reads (e : Expr) (ρ₁ ρ₂ : Env)
    (h : ∀ r, r ∈ e.reads → ρ₁ r = ρ₂ r) : e.eval ρ₁ = e.eval ρ₂ := by
  induction e with
  | constInt _ | constBool _ | constTagged _ _ => rfl
  | reg r => exact h r (by simp [Expr.reads])
  | add a b iha ihb | sub a b iha ihb | ltInt a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (fun r hr => h r (by simp [Expr.reads, hr])), ihb (fun r hr => h r (by simp [Expr.reads, hr]))]
  | isTag a _ iha | payloadOf a iha =>
    simp only [Expr.eval]; rw [iha (fun r hr => h r (by simp [Expr.reads, hr]))]

/-- **Theorem 2 (`evalBool_eq_of_agree_on_reads`)**: Boolean evaluation depends only on `e.reads`. -/
theorem evalBool_eq_of_agree_on_reads (e : Expr) (ρ₁ ρ₂ : Env)
    (h : ∀ r, r ∈ e.reads → ρ₁ r = ρ₂ r) : e.evalBool ρ₁ = e.evalBool ρ₂ := by
  unfold Expr.evalBool; rw [eval_eq_of_agree_on_reads e ρ₁ ρ₂ h]

/-- **Theorem 3 (`pureDisjointB_iff`)**: Decidable checker `pureDisjointB` matches `pureDisjoint`. -/
theorem pureDisjointB_iff (e : Expr) (written : List Reg) :
    e.pureDisjointB written = true ↔ e.pureDisjoint written := by
  unfold Expr.pureDisjointB Expr.pureDisjoint; simp [List.all_eq_true]

/-- **Theorem 4 (`isTag_evalBool_iff_hasTag`)**: `isTag (reg u) t` holds iff `hasTag ρ u t`. -/
theorem isTag_evalBool_iff_hasTag (ρ : Env) (u : Reg) (t : Tag) :
    (Expr.isTag (Expr.reg u) t).evalBool ρ = true ↔ hasTag ρ u t := by
  unfold Expr.evalBool hasTag
  cases h : ρ u with
  | int _ | bool _ => simp [Expr.eval, h]
  | tagged t' p =>
    by_cases ht : t' = t
    · subst ht; simp [Expr.eval, h]
    · simp [Expr.eval, h, ht]

/-! ============================================================================
    Part 2: SSA Statements, Observable Traces, & Counted SSA Loops
    ============================================================================ -/

inductive TraceEvent where
  | emit (v : Val)
  | trap (code : Nat)
  deriving DecidableEq, Repr

abbrev Trace := List TraceEvent

/-- SSA loop-body statements with tagged-union `tagCase` dispatch. -/
inductive Stmt where
  | nop
  | assign    (dst : Reg) (rhs : Expr)
  | emit      (e : Expr)
  | guardTrap (cond : Expr) (code : Nat)
  | seq       (s₁ s₂ : Stmt)
  | ite       (cond : Expr) (tBranch fBranch : Stmt)
  | tagCase   (scrut : Reg) (tag : Tag) (matchArm elseArm : Stmt)
  deriving DecidableEq, Repr

/-- Multi-arm union switch built as a right-nested `tagCase` chain. -/
def mkTagSwitch (scrut : Reg) : List (Tag × Stmt) → Stmt → Stmt
  | [], fallback => fallback
  | (t, s) :: rest, fallback => .tagCase scrut t s (mkTagSwitch scrut rest fallback)

def Stmt.eval (ρ : Env) : Stmt → Env × Trace
  | .nop => (ρ, [])
  | .assign dst rhs => (ρ.set dst (rhs.eval ρ), [])
  | .emit e => (ρ, [.emit (e.eval ρ)])
  | .guardTrap cond code => if cond.evalBool ρ then (ρ, []) else (ρ, [.trap code])
  | .seq s₁ s₂ => let (ρ₁, tr₁) := s₁.eval ρ; let (ρ₂, tr₂) := s₂.eval ρ₁; (ρ₂, tr₁ ++ tr₂)
  | .ite cond tBranch fBranch => if cond.evalBool ρ then tBranch.eval ρ else fBranch.eval ρ
  | .tagCase scrut tag matchArm elseArm =>
      match ρ scrut with
      | .tagged t _ => if t = tag then matchArm.eval ρ else elseArm.eval ρ
      | _           => elseArm.eval ρ

def Stmt.writes : Stmt → List Reg
  | .nop | .emit _ | .guardTrap _ _ => []
  | .assign dst _ => [dst]
  | .seq s₁ s₂ | .ite _ s₁ s₂ | .tagCase _ _ s₁ s₂ => s₁.writes ++ s₂.writes

/-- **Theorem 5 (`stmt_eval_preserves_unwritten`)**: Unwritten registers are preserved by `Stmt.eval`. -/
theorem stmt_eval_preserves_unwritten (s : Stmt) (ρ : Env) (r : Reg) (hr : r ∉ s.writes) :
    (s.eval ρ).1 r = ρ r := by
  induction s generalizing ρ with
  | nop | emit _ => rfl
  | assign dst _ => simp [Stmt.eval, Env.set, show r ≠ dst from fun h => hr (by simp [Stmt.writes, h])]
  | guardTrap _ _ => simp only [Stmt.eval]; split <;> rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.eval]
    rw [ih₂ _ (fun h => hr (by simp [Stmt.writes, h])), ih₁ _ (fun h => hr (by simp [Stmt.writes, h]))]
  | ite _ _ _ iht ihf =>
    simp only [Stmt.eval]; split
    · exact iht _ (fun h => hr (by simp [Stmt.writes, h]))
    · exact ihf _ (fun h => hr (by simp [Stmt.writes, h]))
  | tagCase scrut tag _ _ ihm ihe =>
    simp only [Stmt.eval]
    cases ρ scrut with
    | int _ | bool _ => exact ihe _ (fun h => hr (by simp [Stmt.writes, h]))
    | tagged t _ =>
      by_cases ht : t = tag
      · simp only [ht, ↓reduceIte]; exact ihm _ (fun h => hr (by simp [Stmt.writes, h]))
      · simp only [ht, ↓reduceIte]; exact ihe _ (fun h => hr (by simp [Stmt.writes, h]))

/-- **Theorem 6 (`expr_invariant_across_stmt`)**: Pure disjoint expressions are invariant across `s`. -/
theorem expr_invariant_across_stmt (e : Expr) (s : Stmt) (ρ : Env) (h : e.pureDisjoint s.writes) :
    e.eval (s.eval ρ).1 = e.eval ρ :=
  eval_eq_of_agree_on_reads e _ _ (fun r hr => stmt_eval_preserves_unwritten s ρ r (h r hr))

/-- **Theorem 7 (`exprBool_invariant_across_stmt`)**: Pure disjoint predicates are invariant across `s`. -/
theorem exprBool_invariant_across_stmt (e : Expr) (s : Stmt) (ρ : Env) (h : e.pureDisjoint s.writes) :
    e.evalBool (s.eval ρ).1 = e.evalBool ρ :=
  evalBool_eq_of_agree_on_reads e _ _ (fun r hr => stmt_eval_preserves_unwritten s ρ r (h r hr))

structure CountedLoop where
  iv   : Reg
  body : Stmt
  deriving DecidableEq, Repr

def CountedLoop.step (L : CountedLoop) (k : Nat) (ρ : Env) : Env × Trace :=
  L.body.eval (ρ.set L.iv (.int (Int.ofNat k)))

def CountedLoop.run (L : CountedLoop) : Nat → Nat → Env → Env × Trace
  | 0, _, ρ => (ρ, [])
  | n + 1, k0, ρ => let (ρ₁, tr₁) := L.step k0 ρ; let (ρ₂, tr₂) := L.run n (k0 + 1) ρ₁; (ρ₂, tr₁ ++ tr₂)

def CountedLoop.writtenRegs (L : CountedLoop) : List Reg := L.iv :: L.body.writes

/-- **Theorem 8 (`loop_run_add`)**: Counted loop execution composes across `m + n`. -/
theorem loop_run_add (L : CountedLoop) (m n k0 : Nat) (ρ : Env) :
    L.run (m + n) k0 ρ =
      let (ρ₁, tr₁) := L.run m k0 ρ; let (ρ₂, tr₂) := L.run n (k0 + m) ρ₁; (ρ₂, tr₁ ++ tr₂) := by
  induction m generalizing k0 ρ with
  | zero => simp [CountedLoop.run]
  | succ m ih =>
    have hadd : m + 1 + n = (m + n) + 1 := by omega
    rw [hadd]; simp only [CountedLoop.run]; rw [ih (k0 + 1) (L.step k0 ρ).1]
    have hk : k0 + 1 + m = k0 + (m + 1) := by omega
    rw [hk]; simp [List.append_assoc]

/-- **Theorem 9 (`loop_step_preserves_unwritten`)**: One step preserves registers outside `writtenRegs`. -/
theorem loop_step_preserves_unwritten (L : CountedLoop) (k : Nat) (ρ : Env) (r : Reg)
    (hr : r ∉ L.writtenRegs) : (L.step k ρ).1 r = ρ r := by
  unfold CountedLoop.step
  rw [stmt_eval_preserves_unwritten L.body _ r (fun h => hr (by simp [CountedLoop.writtenRegs, h])),
      Env.set_other ρ L.iv r _ (fun h => hr (by simp [CountedLoop.writtenRegs, h]))]

/-- **Theorem 10 (`loop_preserves_unwritten`)**: Unwritten registers survive arbitrary `n` iterations. -/
theorem loop_preserves_unwritten (L : CountedLoop) (n k0 : Nat) (ρ : Env) (r : Reg)
    (hr : r ∉ L.writtenRegs) : (L.run n k0 ρ).1 r = ρ r := by
  induction n generalizing k0 ρ with
  | zero => rfl
  | succ n ih => simp only [CountedLoop.run]; rw [ih (k0 + 1) _, loop_step_preserves_unwritten L k0 ρ r hr]

/-- **Theorem 11 (`loop_invariant_expr`)**: Pure disjoint expressions are invariant across `n` trips. -/
theorem loop_invariant_expr (L : CountedLoop) (e : Expr) (n k0 : Nat) (ρ : Env)
    (h : e.pureDisjoint L.writtenRegs) : e.eval (L.run n k0 ρ).1 = e.eval ρ :=
  eval_eq_of_agree_on_reads e _ _ (fun r hr => loop_preserves_unwritten L n k0 ρ r (h r hr))

/-! ============================================================================
    Part 3: V13 Pass 1 — Loop-Invariant Code Motion (LICM)
    ============================================================================ -/

structure LicmSafe (iv dst : Reg) (rhs : Expr) (rest : Stmt) : Prop where
  dst_ne_iv    : dst ≠ iv
  dst_not_rest : dst ∉ rest.writes
  rhs_invar    : rhs.pureDisjoint (iv :: dst :: rest.writes)

def runLicmUnconditional (iv dst : Reg) (rhs : Expr) (rest : Stmt) (n k0 : Nat) (ρ : Env) : Env × Trace :=
  CountedLoop.run { iv := iv, body := rest } n k0 (ρ.set dst (rhs.eval ρ))

def runLicmGuarded (iv dst : Reg) (rhs : Expr) (rest : Stmt) (n k0 : Nat) (ρ : Env) : Env × Trace :=
  if n = 0 then (ρ, []) else runLicmUnconditional iv dst rhs rest n k0 ρ

private theorem licm_assign_idempotent (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (hsafe : LicmSafe iv dst rhs rest) (k : Nat) (ρ : Env) (hinit : ρ dst = rhs.eval ρ) :
    let ρk := ρ.set iv (.int (Int.ofNat k))
    ρk.set dst (rhs.eval ρk) = ρk := by
  intro ρk
  have hrhs_iv : rhs.eval ρk = rhs.eval ρ :=
    eval_eq_of_agree_on_reads rhs ρk ρ fun r hr =>
      Env.set_other ρ iv r _ (fun heq => hsafe.rhs_invar r hr (by simp [heq]))
  funext x; by_cases hx : x = dst
  · subst hx; rw [Env.set_self, hrhs_iv, ← hinit]; exact (Env.set_other ρ iv x _ hsafe.dst_ne_iv).symm
  · exact Env.set_other ρk dst x _ hx

/-- **Theorem 12 (`licm_loop_eq_from_initialized`)**: Once `dst = rhs.eval ρ`, hoisted `rest` matches original. -/
theorem licm_loop_eq_from_initialized (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (hsafe : LicmSafe iv dst rhs rest) (n k0 : Nat) (ρ : Env) (hinit : ρ dst = rhs.eval ρ) :
    CountedLoop.run { iv := iv, body := rest } n k0 ρ =
    CountedLoop.run { iv := iv, body := .seq (.assign dst rhs) rest } n k0 ρ := by
  induction n generalizing k0 ρ with
  | zero => rfl
  | succ n ih =>
    simp only [CountedLoop.run, CountedLoop.step, Stmt.eval]
    have hidem := licm_assign_idempotent iv dst rhs rest hsafe k0 ρ hinit
    dsimp only at hidem; rw [hidem]
    have hstep_init :
        (rest.eval (ρ.set iv (.int (Int.ofNat k0)))).1 dst =
        rhs.eval (rest.eval (ρ.set iv (.int (Int.ofNat k0)))).1 := by
      rw [stmt_eval_preserves_unwritten rest _ dst hsafe.dst_not_rest,
          Env.set_other ρ iv dst _ hsafe.dst_ne_iv, hinit]
      symm; apply eval_eq_of_agree_on_reads; intro r hr
      rw [stmt_eval_preserves_unwritten rest _ r (fun hm => hsafe.rhs_invar r hr (by simp [hm])),
          Env.set_other ρ iv r _ (fun heq => hsafe.rhs_invar r hr (by simp [heq]))]
    rw [ih (k0 + 1) _ hstep_init]; simp

/-- **Theorem 13 (`licm_unconditional_nonzero_exact`)**: Unconditional LICM preserves `(Env, Trace)` for `n + 1`. -/
theorem licm_unconditional_nonzero_exact (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (hsafe : LicmSafe iv dst rhs rest) (n k0 : Nat) (ρ : Env) :
    runLicmUnconditional iv dst rhs rest (n + 1) k0 ρ =
    CountedLoop.run { iv := iv, body := .seq (.assign dst rhs) rest } (n + 1) k0 ρ := by
  unfold runLicmUnconditional
  have hpre_init : (ρ.set dst (rhs.eval ρ)) dst = rhs.eval (ρ.set dst (rhs.eval ρ)) := by
    rw [eval_eq_of_agree_on_reads rhs _ ρ (fun r hr =>
      Env.set_other ρ dst r _ (fun heq => hsafe.rhs_invar r hr (by simp [heq]))), Env.set_self]
  rw [licm_loop_eq_from_initialized iv dst rhs rest hsafe (n + 1) k0 _ hpre_init]
  simp only [CountedLoop.run, CountedLoop.step, Stmt.eval]
  have hstep_eq :
      ((ρ.set dst (rhs.eval ρ)).set iv (.int (Int.ofNat k0))).set dst
        (rhs.eval ((ρ.set dst (rhs.eval ρ)).set iv (.int (Int.ofNat k0)))) =
      (ρ.set iv (.int (Int.ofNat k0))).set dst (rhs.eval (ρ.set iv (.int (Int.ofNat k0)))) := by
    have hrhs_eq :
        rhs.eval ((ρ.set dst (rhs.eval ρ)).set iv (.int (Int.ofNat k0))) =
        rhs.eval (ρ.set iv (.int (Int.ofNat k0))) := by
      apply eval_eq_of_agree_on_reads; intro r hr
      have hne_dst : r ≠ dst := fun heq => hsafe.rhs_invar r hr (by simp [heq])
      by_cases hne_iv : r = iv
      · subst hne_iv; simp [Env.set]
      · simp [Env.set, hne_iv, hne_dst]
    rw [hrhs_eq]; funext x
    by_cases hxd : x = dst
    · subst hxd; simp [Env.set]
    · by_cases hxi : x = iv <;> simp [Env.set, hxd, hxi]
  rw [hstep_eq]

/-- **Theorem 14 (`licm_unconditional_trace_eq`)**: Unconditional LICM preserves exact `Trace` for ALL `n`. -/
theorem licm_unconditional_trace_eq (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (hsafe : LicmSafe iv dst rhs rest) (n k0 : Nat) (ρ : Env) :
    (runLicmUnconditional iv dst rhs rest n k0 ρ).2 =
    (CountedLoop.run { iv := iv, body := .seq (.assign dst rhs) rest } n k0 ρ).2 := by
  cases n with
  | zero => simp [runLicmUnconditional, CountedLoop.run]
  | succ n => rw [licm_unconditional_nonzero_exact iv dst rhs rest hsafe n k0 ρ]

/-- **Theorem 15 (`licm_guarded_exact_all_n`)**: Zero-trip-guarded LICM preserves `(Env, Trace)` for ALL `n`. -/
theorem licm_guarded_exact_all_n (iv dst : Reg) (rhs : Expr) (rest : Stmt)
    (hsafe : LicmSafe iv dst rhs rest) (n k0 : Nat) (ρ : Env) :
    runLicmGuarded iv dst rhs rest n k0 ρ =
    CountedLoop.run { iv := iv, body := .seq (.assign dst rhs) rest } n k0 ρ := by
  cases n with
  | zero => simp [runLicmGuarded, CountedLoop.run]
  | succ n =>
    simp only [runLicmGuarded, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    exact licm_unconditional_nonzero_exact iv dst rhs rest hsafe n k0 ρ

def prependBindings : List (Reg × Expr) → Stmt → Stmt
  | [], rest => rest
  | (d, e) :: bs, rest => .seq (.assign d e) (prependBindings bs rest)

def evalPreheaderBindings : List (Reg × Expr) → Env → Env
  | [], ρ => ρ
  | (d, e) :: bs, ρ => evalPreheaderBindings bs (ρ.set d (e.eval ρ))

def BatchLicmSafe (iv : Reg) : List (Reg × Expr) → Stmt → Prop
  | [], _ => True
  | (d, e) :: bs, rest => LicmSafe iv d e (prependBindings bs rest) ∧ BatchLicmSafe iv bs rest

/-- **Theorem 16 (`licm_multi_hoist_exact`)**: Batch-hoisting invariant bindings preserves `(Env, Trace)`. -/
theorem licm_multi_hoist_exact (iv : Reg) (bs : List (Reg × Expr)) (rest : Stmt)
    (hsafe : BatchLicmSafe iv bs rest) (n k0 : Nat) (ρ : Env) :
    CountedLoop.run { iv := iv, body := rest } (n + 1) k0 (evalPreheaderBindings bs ρ) =
    CountedLoop.run { iv := iv, body := prependBindings bs rest } (n + 1) k0 ρ := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, e⟩; rcases hsafe with ⟨hhead, htail⟩
    simp only [evalPreheaderBindings, prependBindings]
    rw [ih htail (ρ.set d (e.eval ρ))]
    exact licm_unconditional_nonzero_exact iv d e (prependBindings tl rest) hhead n k0 ρ

/-! ============================================================================
    Part 4: V13 Pass 2 — Loop Unswitching
    ============================================================================ -/

def UnswitchSafe (iv : Reg) (pre post tBranch fBranch : Stmt) (cond : Expr) : Prop :=
  cond.pureDisjoint (iv :: (pre.writes ++ tBranch.writes ++ fBranch.writes ++ post.writes))

def unswitchOrigBody (pre post tBranch fBranch : Stmt) (cond : Expr) : Stmt :=
  .seq pre (.seq (.ite cond tBranch fBranch) post)

def unswitchTrueBody (pre post tBranch : Stmt) : Stmt := .seq pre (.seq tBranch post)
def unswitchFalseBody (pre post fBranch : Stmt) : Stmt := .seq pre (.seq fBranch post)

def runUnswitched (iv : Reg) (pre post tBranch fBranch : Stmt) (cond : Expr) (n k0 : Nat) (ρ : Env) : Env × Trace :=
  if cond.evalBool ρ then CountedLoop.run { iv := iv, body := unswitchTrueBody pre post tBranch } n k0 ρ
  else CountedLoop.run { iv := iv, body := unswitchFalseBody pre post fBranch } n k0 ρ

private theorem not_mem_true_of_unswitch {iv r : Reg} {pre post tBranch fBranch : Stmt}
    (h : r ∉ (iv :: (pre.writes ++ tBranch.writes ++ fBranch.writes ++ post.writes))) :
    r ∉ ({ iv := iv, body := unswitchTrueBody pre post tBranch } : CountedLoop).writtenRegs := by
  intro hm; apply h
  simp only [CountedLoop.writtenRegs, unswitchTrueBody, Stmt.writes, List.mem_cons, List.mem_append] at hm ⊢
  rcases hm with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr h1)))
  · exact Or.inr (Or.inr h1)

private theorem not_mem_false_of_unswitch {iv r : Reg} {pre post tBranch fBranch : Stmt}
    (h : r ∉ (iv :: (pre.writes ++ tBranch.writes ++ fBranch.writes ++ post.writes))) :
    r ∉ ({ iv := iv, body := unswitchFalseBody pre post fBranch } : CountedLoop).writtenRegs := by
  intro hm; apply h
  simp only [CountedLoop.writtenRegs, unswitchFalseBody, Stmt.writes, List.mem_cons, List.mem_append] at hm ⊢
  rcases hm with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
  · exact Or.inr (Or.inl (Or.inr h1))
  · exact Or.inr (Or.inr h1)

private theorem unswitch_pre_preserves_cond (iv : Reg) (pre post tBranch fBranch : Stmt)
    (cond : Expr) (hsafe : UnswitchSafe iv pre post tBranch fBranch cond) (k : Nat) (ρ : Env) :
    cond.evalBool (pre.eval (ρ.set iv (.int (Int.ofNat k)))).1 = cond.evalBool ρ := by
  apply evalBool_eq_of_agree_on_reads; intro r hr
  rw [stmt_eval_preserves_unwritten pre _ r (fun hm => hsafe r hr (by simp [hm])),
      Env.set_other ρ iv r _ (fun heq => hsafe r hr (by simp [heq]))]

/-- **Theorem 17 (`unswitch_true_branch_sound`)**: Specialized true-branch loop matches original. -/
theorem unswitch_true_branch_sound (iv : Reg) (pre post tBranch fBranch : Stmt) (cond : Expr)
    (hsafe : UnswitchSafe iv pre post tBranch fBranch cond) (n k0 : Nat) (ρ : Env)
    (hcond : cond.evalBool ρ = true) :
    CountedLoop.run { iv := iv, body := unswitchTrueBody pre post tBranch } n k0 ρ =
    CountedLoop.run { iv := iv, body := unswitchOrigBody pre post tBranch fBranch cond } n k0 ρ := by
  induction n generalizing k0 ρ with
  | zero => rfl
  | succ n ih =>
    have hpre := unswitch_pre_preserves_cond iv pre post tBranch fBranch cond hsafe k0 ρ
    have hstep : CountedLoop.step { iv := iv, body := unswitchTrueBody pre post tBranch } k0 ρ =
        CountedLoop.step { iv := iv, body := unswitchOrigBody pre post tBranch fBranch cond } k0 ρ := by
      simp only [CountedLoop.step, unswitchTrueBody, unswitchOrigBody, Stmt.eval]; rw [hpre, hcond]; simp
    simp only [CountedLoop.run]; rw [hstep]
    have hnext : cond.evalBool (CountedLoop.step { iv := iv, body := unswitchOrigBody pre post tBranch fBranch cond } k0 ρ).1 = true := by
      rw [← hstep, evalBool_eq_of_agree_on_reads cond _ ρ (fun r hr =>
        loop_step_preserves_unwritten _ k0 ρ r (not_mem_true_of_unswitch (hsafe r hr))), hcond]
    rw [ih (k0 + 1) _ hnext]

/-- **Theorem 18 (`unswitch_false_branch_sound`)**: Specialized false-branch loop matches original. -/
theorem unswitch_false_branch_sound (iv : Reg) (pre post tBranch fBranch : Stmt) (cond : Expr)
    (hsafe : UnswitchSafe iv pre post tBranch fBranch cond) (n k0 : Nat) (ρ : Env)
    (hcond : cond.evalBool ρ = false) :
    CountedLoop.run { iv := iv, body := unswitchFalseBody pre post fBranch } n k0 ρ =
    CountedLoop.run { iv := iv, body := unswitchOrigBody pre post tBranch fBranch cond } n k0 ρ := by
  induction n generalizing k0 ρ with
  | zero => rfl
  | succ n ih =>
    have hpre := unswitch_pre_preserves_cond iv pre post tBranch fBranch cond hsafe k0 ρ
    have hstep : CountedLoop.step { iv := iv, body := unswitchFalseBody pre post fBranch } k0 ρ =
        CountedLoop.step { iv := iv, body := unswitchOrigBody pre post tBranch fBranch cond } k0 ρ := by
      simp only [CountedLoop.step, unswitchFalseBody, unswitchOrigBody, Stmt.eval]; rw [hpre, hcond]; simp
    simp only [CountedLoop.run]; rw [hstep]
    have hnext : cond.evalBool (CountedLoop.step { iv := iv, body := unswitchOrigBody pre post tBranch fBranch cond } k0 ρ).1 = false := by
      rw [← hstep, evalBool_eq_of_agree_on_reads cond _ ρ (fun r hr =>
        loop_step_preserves_unwritten _ k0 ρ r (not_mem_false_of_unswitch (hsafe r hr))), hcond]
    rw [ih (k0 + 1) _ hnext]

/-- **Theorem 19 (`unswitch_exact_sound`)**: Loop unswitching preserves exact `(Env, Trace)` for ALL `n`. -/
theorem unswitch_exact_sound (iv : Reg) (pre post tBranch fBranch : Stmt) (cond : Expr)
    (hsafe : UnswitchSafe iv pre post tBranch fBranch cond) (n k0 : Nat) (ρ : Env) :
    runUnswitched iv pre post tBranch fBranch cond n k0 ρ =
    CountedLoop.run { iv := iv, body := unswitchOrigBody pre post tBranch fBranch cond } n k0 ρ := by
  unfold runUnswitched
  cases h : cond.evalBool ρ with
  | true => simp only [↓reduceIte]; exact unswitch_true_branch_sound iv pre post tBranch fBranch cond hsafe n k0 ρ h
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact unswitch_false_branch_sound iv pre post tBranch fBranch cond hsafe n k0 ρ h

private theorem loop_nop_wrap_eq (iv : Reg) (b : Stmt) (n k0 : Nat) (ρ : Env) :
    CountedLoop.run { iv := iv, body := .seq .nop (.seq b .nop) } n k0 ρ =
    CountedLoop.run { iv := iv, body := b } n k0 ρ := by
  induction n generalizing k0 ρ with
  | zero => rfl
  | succ n ih => simp only [CountedLoop.run, CountedLoop.step, Stmt.eval, List.nil_append, List.append_nil]; rw [ih (k0 + 1) _]

/-- **Theorem 20 (`unswitch_nested_sound`)**: Nested 4-way unswitching preserves exact `(Env, Trace)`. -/
theorem unswitch_nested_sound (iv : Reg) (c₁ c₂ : Expr) (sTT sTF sFT sFF : Stmt) (n k0 : Nat) (ρ : Env)
    (h₁ : c₁.pureDisjoint (iv :: (sTT.writes ++ sTF.writes ++ sFT.writes ++ sFF.writes)))
    (h₂T : c₂.pureDisjoint (iv :: (sTT.writes ++ sTF.writes)))
    (h₂F : c₂.pureDisjoint (iv :: (sFT.writes ++ sFF.writes))) :
    (if c₁.evalBool ρ then
      if c₂.evalBool ρ then CountedLoop.run { iv := iv, body := sTT } n k0 ρ
      else CountedLoop.run { iv := iv, body := sTF } n k0 ρ
    else
      if c₂.evalBool ρ then CountedLoop.run { iv := iv, body := sFT } n k0 ρ
      else CountedLoop.run { iv := iv, body := sFF } n k0 ρ) =
    CountedLoop.run { iv := iv, body := .ite c₁ (.ite c₂ sTT sTF) (.ite c₂ sFT sFF) } n k0 ρ := by
  have houter_safe : UnswitchSafe iv .nop .nop (.ite c₂ sTT sTF) (.ite c₂ sFT sFF) c₁ := by
    intro r hr hm; apply h₁ r hr
    simp only [Stmt.writes, List.nil_append, List.append_nil, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with h | ((h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  have houter := unswitch_exact_sound iv .nop .nop (.ite c₂ sTT sTF) (.ite c₂ sFT sFF) c₁ houter_safe n k0 ρ
  unfold unswitchOrigBody at houter; rw [loop_nop_wrap_eq] at houter; rw [← houter]; unfold runUnswitched
  cases hc₁ : c₁.evalBool ρ with
  | true =>
    simp only [↓reduceIte, unswitchTrueBody]; rw [loop_nop_wrap_eq]
    have hiT := unswitch_exact_sound iv .nop .nop sTT sTF c₂
      (fun r hr hm => h₂T r hr (by simpa [Stmt.writes] using hm)) n k0 ρ
    unfold unswitchOrigBody at hiT; rw [loop_nop_wrap_eq] at hiT; rw [← hiT]; unfold runUnswitched
    cases hc₂ : c₂.evalBool ρ <;> simp [unswitchTrueBody, unswitchFalseBody, loop_nop_wrap_eq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, unswitchFalseBody]; rw [loop_nop_wrap_eq]
    have hiF := unswitch_exact_sound iv .nop .nop sFT sFF c₂
      (fun r hr hm => h₂F r hr (by simpa [Stmt.writes] using hm)) n k0 ρ
    unfold unswitchOrigBody at hiF; rw [loop_nop_wrap_eq] at hiF; rw [← hiF]; unfold runUnswitched
    cases hc₂ : c₂.evalBool ρ <;> simp [unswitchTrueBody, unswitchFalseBody, loop_nop_wrap_eq]

/-- **Theorem 21 (`unswitch_preserves_unwritten`)**: Unswitched loops preserve all unwritten registers. -/
theorem unswitch_preserves_unwritten (iv : Reg) (pre post tBranch fBranch : Stmt) (cond : Expr)
    (hsafe : UnswitchSafe iv pre post tBranch fBranch cond) (n k0 : Nat) (ρ : Env) (r : Reg)
    (hr : r ∉ (iv :: (pre.writes ++ tBranch.writes ++ fBranch.writes ++ post.writes))) :
    (runUnswitched iv pre post tBranch fBranch cond n k0 ρ).1 r = ρ r := by
  rw [unswitch_exact_sound iv pre post tBranch fBranch cond hsafe n k0 ρ]
  apply loop_preserves_unwritten; intro hm; apply hr
  simp only [CountedLoop.writtenRegs, unswitchOrigBody, Stmt.writes, List.mem_cons, List.mem_append] at hm ⊢
  rcases hm with h | h | (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr h)

/-! ============================================================================
    Part 5: V13 Pass 3 — Dominating Union Tag-Guard & Dead-Arm Elimination
    ============================================================================ -/

def matchIsTag : Expr → Option (Reg × Tag)
  | .isTag (.reg u) t => some (u, t)
  | _                 => none

/-- Recursive dominating tag-guard and dead-arm eliminator under `hasTag ρ u t`. -/
def elimTagInStmt (u : Reg) (t : Tag) : Stmt → Stmt
  | .nop => .nop
  | .assign dst rhs => .assign dst rhs
  | .emit e => .emit e
  | .guardTrap cond code => if matchIsTag cond = some (u, t) then .nop else .guardTrap cond code
  | .seq s₁ s₂ => .seq (elimTagInStmt u t s₁) (elimTagInStmt u t s₂)
  | .ite cond tBranch fBranch =>
      match matchIsTag cond with
      | some (u', t') =>
          if u' = u then (if t' = t then elimTagInStmt u t tBranch else elimTagInStmt u t fBranch)
          else .ite cond (elimTagInStmt u t tBranch) (elimTagInStmt u t fBranch)
      | none => .ite cond (elimTagInStmt u t tBranch) (elimTagInStmt u t fBranch)
  | .tagCase scrut tag matchArm elseArm =>
      if scrut = u then (if tag = t then elimTagInStmt u t matchArm else elimTagInStmt u t elseArm)
      else .tagCase scrut tag (elimTagInStmt u t matchArm) (elimTagInStmt u t elseArm)

/-- Multi-tag dead-arm pruner: removes every `tagCase u t'` arm with `t' ∉ allowed`. -/
def pruneDeadArms (u : Reg) (allowed : List Tag) : Stmt → Stmt
  | .nop => .nop
  | .assign dst rhs => .assign dst rhs
  | .emit e => .emit e
  | .guardTrap cond code => .guardTrap cond code
  | .seq s₁ s₂ => .seq (pruneDeadArms u allowed s₁) (pruneDeadArms u allowed s₂)
  | .ite cond tBranch fBranch => .ite cond (pruneDeadArms u allowed tBranch) (pruneDeadArms u allowed fBranch)
  | .tagCase scrut tag matchArm elseArm =>
      if scrut = u ∧ !allowed.contains tag then pruneDeadArms u allowed elseArm
      else .tagCase scrut tag (pruneDeadArms u allowed matchArm) (pruneDeadArms u allowed elseArm)

/-- **Theorem 22 (`hasTag_preserved_by_unwritten`)**: `hasTag` survives statements not writing `u`. -/
theorem hasTag_preserved_by_unwritten (s : Stmt) (ρ : Env) (u : Reg) (t : Tag)
    (htag : hasTag ρ u t) (hu : u ∉ s.writes) : hasTag (s.eval ρ).1 u t := by
  rcases htag with ⟨p, hp⟩; exact ⟨p, by rw [stmt_eval_preserves_unwritten s ρ u hu, hp]⟩

private theorem matchIsTag_eq_some {cond : Expr} {u : Reg} {t : Tag}
    (h : matchIsTag cond = some (u, t)) : cond = .isTag (.reg u) t := by
  cases cond with
  | isTag e t' =>
    cases e with
    | reg u' => simp [matchIsTag] at h; rcases h with ⟨rfl, rfl⟩; rfl
    | _ => simp [matchIsTag] at h
  | _ => simp [matchIsTag] at h

/-- **Theorem 23 (`elimTagInStmt_writes_subset`)**: Tag-guard elimination never introduces new writes. -/
theorem elimTagInStmt_writes_subset (u : Reg) (t : Tag) (s : Stmt) (r : Reg)
    (hr : r ∈ (elimTagInStmt u t s).writes) : r ∈ s.writes := by
  induction s with
  | nop | assign _ _ | emit _ => exact hr
  | guardTrap _ _ => simp only [elimTagInStmt] at hr; split at hr <;> simp [Stmt.writes] at hr
  | seq _ _ ih₁ ih₂ =>
    simp only [elimTagInStmt, Stmt.writes, List.mem_append] at hr ⊢
    exact hr.elim (fun h => Or.inl (ih₁ h)) (fun h => Or.inr (ih₂ h))
  | ite cond _ _ iht ihf =>
    simp only [elimTagInStmt] at hr
    cases hm : matchIsTag cond with
    | none =>
      simp only [hm, Stmt.writes, List.mem_append] at hr ⊢
      exact hr.elim (fun h => Or.inl (iht h)) (fun h => Or.inr (ihf h))
    | some p =>
      rcases p with ⟨u', t'⟩; simp only [hm] at hr
      split at hr
      · split at hr
        · simp only [Stmt.writes, List.mem_append]; exact Or.inl (iht hr)
        · simp only [Stmt.writes, List.mem_append]; exact Or.inr (ihf hr)
      · simp only [Stmt.writes, List.mem_append] at hr ⊢
        exact hr.elim (fun h => Or.inl (iht h)) (fun h => Or.inr (ihf h))
  | tagCase _ _ _ _ ihm ihe =>
    simp only [elimTagInStmt] at hr
    split at hr
    · split at hr
      · simp only [Stmt.writes, List.mem_append]; exact Or.inl (ihm hr)
      · simp only [Stmt.writes, List.mem_append]; exact Or.inr (ihe hr)
    · simp only [Stmt.writes, List.mem_append] at hr ⊢
      exact hr.elim (fun h => Or.inl (ihm h)) (fun h => Or.inr (ihe h))

/-- **Theorem 24 (`elimTagInStmt_sound`)**: Under `hasTag ρ u t` and `u ∉ s.writes`, `elimTagInStmt` is exact. -/
theorem elimTagInStmt_sound (u : Reg) (t : Tag) (s : Stmt) (ρ : Env)
    (htag : hasTag ρ u t) (hu : u ∉ s.writes) : (elimTagInStmt u t s).eval ρ = s.eval ρ := by
  induction s generalizing ρ with
  | nop | assign _ _ | emit _ => rfl
  | guardTrap cond _ =>
    simp only [elimTagInStmt]
    by_cases hm : matchIsTag cond = some (u, t)
    · have hc := matchIsTag_eq_some hm; subst hc
      simp only [hm, ↓reduceIte, Stmt.eval, (isTag_evalBool_iff_hasTag ρ u t).mpr htag]
    · simp [hm]
  | seq s₁ s₂ ih₁ ih₂ =>
    have hu₁ : u ∉ s₁.writes := fun hm => hu (by simp [Stmt.writes, hm])
    have hu₂ : u ∉ s₂.writes := fun hm => hu (by simp [Stmt.writes, hm])
    simp only [elimTagInStmt, Stmt.eval]
    rw [ih₁ ρ htag hu₁, ih₂ _ (hasTag_preserved_by_unwritten s₁ ρ u t htag hu₁) hu₂]
  | ite cond tBranch fBranch iht ihf =>
    have hut : u ∉ tBranch.writes := fun hm => hu (by simp [Stmt.writes, hm])
    have huf : u ∉ fBranch.writes := fun hm => hu (by simp [Stmt.writes, hm])
    simp only [elimTagInStmt]
    cases hm : matchIsTag cond with
    | none => simp only [Stmt.eval]; split <;> first | exact iht ρ htag hut | exact ihf ρ htag huf
    | some p =>
      rcases p with ⟨u', t'⟩
      by_cases hsu : u' = u
      · subst hsu; simp only [↓reduceIte]; have hc := matchIsTag_eq_some hm; subst hc
        rcases htag with ⟨pv, hp⟩
        by_cases htt : t' = t
        · subst htt; simp only [↓reduceIte, Stmt.eval, Expr.evalBool, Expr.eval, hp, decide_true]
          exact iht ρ ⟨pv, hp⟩ hut
        · have hne : ¬ (t = t') := fun h => htt h.symm
          simp only [htt, ↓reduceIte, Stmt.eval, Expr.evalBool, Expr.eval, hp, decide_eq_false hne, Bool.false_eq_true]
          exact ihf ρ ⟨pv, hp⟩ huf
      · simp only [hsu, ↓reduceIte, Stmt.eval]; split <;> first | exact iht ρ htag hut | exact ihf ρ htag huf
  | tagCase scrut tag matchArm elseArm ihm ihe =>
    have hum : u ∉ matchArm.writes := fun hm => hu (by simp [Stmt.writes, hm])
    have hue : u ∉ elseArm.writes := fun hm => hu (by simp [Stmt.writes, hm])
    simp only [elimTagInStmt]
    by_cases hsu : scrut = u
    · subst hsu; simp only [↓reduceIte]; rcases htag with ⟨p, hp⟩
      by_cases htt : tag = t
      · subst htt; simp only [↓reduceIte, Stmt.eval, hp]; exact ihm ρ ⟨p, hp⟩ hum
      · simp only [htt, ↓reduceIte, Stmt.eval, hp, show ¬ (t = tag) from fun h => htt h.symm]
        exact ihe ρ ⟨p, hp⟩ hue
    · simp only [hsu, ↓reduceIte, Stmt.eval]
      cases ρ scrut with
      | int _ | bool _ => exact ihe ρ htag hue
      | tagged ts _ =>
        by_cases hts : ts = tag <;> simp only [hts, ↓reduceIte]
        · exact ihm ρ htag hum
        · exact ihe ρ htag hue

/-- **Theorem 25 (`pruneDeadArms_sound`)**: Pruning `tagCase u` arms outside `allowed` is exact. -/
theorem pruneDeadArms_sound (u : Reg) (allowed : List Tag) (s : Stmt) (ρ : Env)
    (htag : ∃ t, t ∈ allowed ∧ hasTag ρ u t) (hu : u ∉ s.writes) :
    (pruneDeadArms u allowed s).eval ρ = s.eval ρ := by
  induction s generalizing ρ with
  | nop | assign _ _ | emit _ | guardTrap _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    have hu₁ : u ∉ s₁.writes := fun hm => hu (by simp [Stmt.writes, hm])
    have hu₂ : u ∉ s₂.writes := fun hm => hu (by simp [Stmt.writes, hm])
    simp only [pruneDeadArms, Stmt.eval]; rw [ih₁ ρ htag hu₁]
    rcases htag with ⟨t, htmem, htu⟩
    exact congrArg (fun p => (p.1, (s₁.eval ρ).2 ++ p.2))
      (ih₂ _ ⟨t, htmem, hasTag_preserved_by_unwritten s₁ ρ u t htu hu₁⟩ hu₂)
  | ite _ _ _ iht ihf =>
    simp only [pruneDeadArms, Stmt.eval]; split
    · exact iht ρ htag (fun hm => hu (by simp [Stmt.writes, hm]))
    · exact ihf ρ htag (fun hm => hu (by simp [Stmt.writes, hm]))
  | tagCase scrut tag matchArm elseArm ihm ihe =>
    have hum : u ∉ matchArm.writes := fun hm => hu (by simp [Stmt.writes, hm])
    have hue : u ∉ elseArm.writes := fun hm => hu (by simp [Stmt.writes, hm])
    simp only [pruneDeadArms]
    by_cases hdrop : scrut = u ∧ !allowed.contains tag
    · rw [ite_eq_left hdrop]
      rcases hdrop with ⟨rfl, hnotmem⟩; rcases htag with ⟨t, htmem, ⟨pu, hpu⟩⟩
      have hne : t ≠ tag := by
        intro heq; subst heq
        rw [List.contains_iff_mem.mpr htmem] at hnotmem; exact Bool.false_ne_true hnotmem
      simp only [Stmt.eval, hpu, hne, ↓reduceIte]; exact ihe ρ ⟨t, htmem, ⟨pu, hpu⟩⟩ hue
    · rw [ite_eq_right hdrop]; simp only [Stmt.eval]
      cases ρ scrut with
      | int _ | bool _ => exact ihe ρ htag hue
      | tagged ts _ =>
        by_cases hts : ts = tag <;> simp only [hts, ↓reduceIte]
        · exact ihm ρ htag hum
        · exact ihe ρ htag hue

/-- **Theorem 26 (`dom_tag_guard_loop_sound`)**: Loop-level dominating tag-guard elimination is exact. -/
theorem dom_tag_guard_loop_sound (L : CountedLoop) (u : Reg) (t : Tag) (n k0 : Nat) (ρ : Env)
    (htag : hasTag ρ u t) (hu : u ∉ L.writtenRegs) :
    CountedLoop.run { iv := L.iv, body := elimTagInStmt u t L.body } n k0 ρ = L.run n k0 ρ := by
  have hne_iv : u ≠ L.iv := fun heq => hu (by simp [CountedLoop.writtenRegs, heq])
  have hu_body : u ∉ L.body.writes := fun hm => hu (by simp [CountedLoop.writtenRegs, hm])
  induction n generalizing k0 ρ with
  | zero => rfl
  | succ n ih =>
    have htag_iv : hasTag (ρ.set L.iv (.int (Int.ofNat k0))) u t := by
      rcases htag with ⟨p, hp⟩; exact ⟨p, by rw [Env.set_other ρ L.iv u _ hne_iv, hp]⟩
    have hstep : CountedLoop.step { iv := L.iv, body := elimTagInStmt u t L.body } k0 ρ = L.step k0 ρ :=
      elimTagInStmt_sound u t L.body _ htag_iv hu_body
    simp only [CountedLoop.run]; rw [hstep]
    have hnext : hasTag (L.step k0 ρ).1 u t := by
      rcases htag with ⟨p, hp⟩; exact ⟨p, by rw [loop_step_preserves_unwritten L k0 ρ u hu, hp]⟩
    rw [ih (k0 + 1) _ hnext]

/-- **Theorem 27 (`unswitch_plus_dead_tag_sound`)**: Unswitching on `isTag u t` enables exact dead-tag elimination. -/
theorem unswitch_plus_dead_tag_sound (iv u : Reg) (t : Tag) (pre post tBranch fBranch : Stmt)
    (n k0 : Nat) (ρ : Env)
    (hu : u ∉ (iv :: (pre.writes ++ tBranch.writes ++ fBranch.writes ++ post.writes))) :
    let cond := Expr.isTag (.reg u) t
    (if cond.evalBool ρ then
      CountedLoop.run { iv := iv, body := elimTagInStmt u t (unswitchTrueBody pre post tBranch) } n k0 ρ
    else CountedLoop.run { iv := iv, body := unswitchFalseBody pre post fBranch } n k0 ρ) =
    CountedLoop.run { iv := iv, body := unswitchOrigBody pre post tBranch fBranch cond } n k0 ρ := by
  dsimp only
  have hsafe : UnswitchSafe iv pre post tBranch fBranch (.isTag (.reg u) t) := by
    intro r hr; simp only [Expr.reads, List.mem_singleton] at hr; subst hr; exact hu
  have hbase := unswitch_exact_sound iv pre post tBranch fBranch (.isTag (.reg u) t) hsafe n k0 ρ
  rw [← hbase]; unfold runUnswitched
  cases hc : (Expr.isTag (.reg u) t).evalBool ρ with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    exact dom_tag_guard_loop_sound _ u t n k0 ρ
      ((isTag_evalBool_iff_hasTag ρ u t).mp hc) (not_mem_true_of_unswitch hu)

/-- **Theorem 28 (`v13_full_pipeline_sound`)**:
    Master V13 Pipeline: guarded preheader LICM + loop unswitching on `isTag u t`
    + dominating tag-guard & dead-arm elimination preserves exact `(Env, Trace)` for ALL `n`. -/
theorem v13_full_pipeline_sound (iv dst u : Reg) (t : Tag) (rhs : Expr)
    (pre post tBranch fBranch : Stmt) (n k0 : Nat) (ρ : Env)
    (hlicm : LicmSafe iv dst rhs (unswitchOrigBody pre post tBranch fBranch (.isTag (.reg u) t)))
    (hu : u ∉ (iv :: (pre.writes ++ tBranch.writes ++ fBranch.writes ++ post.writes))) :
    let cond := Expr.isTag (.reg u) t
    let origLoop : CountedLoop :=
      { iv := iv, body := .seq (.assign dst rhs) (unswitchOrigBody pre post tBranch fBranch cond) }
    let v13Opt : Env × Trace :=
      if n = 0 then (ρ, [])
      else
        let ρPre := ρ.set dst (rhs.eval ρ)
        if cond.evalBool ρPre then
          CountedLoop.run { iv := iv, body := elimTagInStmt u t (unswitchTrueBody pre post tBranch) } n k0 ρPre
        else CountedLoop.run { iv := iv, body := unswitchFalseBody pre post fBranch } n k0 ρPre
    v13Opt = origLoop.run n k0 ρ := by
  dsimp only
  cases n with
  | zero => simp [CountedLoop.run]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    have hstep1 := licm_unconditional_nonzero_exact iv dst rhs
      (unswitchOrigBody pre post tBranch fBranch (.isTag (.reg u) t)) hlicm n k0 ρ
    rw [← hstep1]; unfold runLicmUnconditional
    exact unswitch_plus_dead_tag_sound iv u t pre post tBranch fBranch (n + 1) k0 _ hu

/-! ============================================================================
    Part 6: Sharp Negative Controls & Rejection Counterexamples
    ============================================================================ -/

def zeroEnv : Env := fun _ => .int 0

/-- **Theorem 29 (`neg_ctrl_licm_variant_iv_unsound`)**: Hoisting `iv + 1` diverges on `n = 2`. -/
theorem neg_ctrl_licm_variant_iv_unsound :
    let rhs : Expr := .add (.reg 0) (.constInt 1); let rest : Stmt := .emit (.reg 1)
    let orig := CountedLoop.run { iv := 0, body := .seq (.assign 1 rhs) rest } 2 0 zeroEnv
    let bad  := runLicmUnconditional 0 1 rhs rest 2 0 zeroEnv
    ¬ rhs.pureDisjoint (0 :: 1 :: rest.writes) ∧
    orig.2 = [.emit (.int 1), .emit (.int 2)] ∧ bad.2 = [.emit (.int 1), .emit (.int 1)] ∧ bad.2 ≠ orig.2 := by
  refine ⟨fun h => h 0 (by simp [Expr.reads]) (by simp), by decide, by decide, by decide⟩

/-- **Theorem 30 (`neg_ctrl_licm_loop_carried_unsound`)**: Hoisting loop-carried read diverges on `n = 2`. -/
theorem neg_ctrl_licm_loop_carried_unsound :
    let rhs : Expr := .add (.reg 2) (.constInt 1)
    let rest : Stmt := .seq (.emit (.reg 1)) (.assign 2 (.add (.reg 2) (.constInt 10)))
    let orig := CountedLoop.run { iv := 0, body := .seq (.assign 1 rhs) rest } 2 0 zeroEnv
    let bad  := runLicmUnconditional 0 1 rhs rest 2 0 zeroEnv
    ¬ rhs.pureDisjoint (0 :: 1 :: rest.writes) ∧
    orig.2 = [.emit (.int 1), .emit (.int 11)] ∧ bad.2 = [.emit (.int 1), .emit (.int 1)] ∧ bad.2 ≠ orig.2 := by
  refine ⟨fun h => h 2 (by simp [Expr.reads]) (by simp [Stmt.writes]), by decide, by decide, by decide⟩

/-- **Theorem 31 (`neg_ctrl_licm_zero_trip_env_clobber`)**: Unguarded LICM clobbers `dst` at `n = 0`. -/
theorem neg_ctrl_licm_zero_trip_env_clobber :
    let orig := CountedLoop.run { iv := 0, body := .seq (.assign 1 (.constInt 42)) .nop } 0 0 zeroEnv
    let unguarded := runLicmUnconditional 0 1 (.constInt 42) .nop 0 0 zeroEnv
    let guarded   := runLicmGuarded 0 1 (.constInt 42) .nop 0 0 zeroEnv
    orig.1 1 = .int 0 ∧ unguarded.1 1 = .int 42 ∧ guarded.1 1 = .int 0 ∧ unguarded.1 1 ≠ orig.1 1 := by
  decide

/-- **Theorem 32 (`neg_ctrl_unswitch_variant_cond_unsound`)**: Unswitching on `iv < 1` diverges on `n = 2`. -/
theorem neg_ctrl_unswitch_variant_cond_unsound :
    let cond : Expr := .ltInt (.reg 0) (.constInt 1)
    let orig := CountedLoop.run { iv := 0, body := unswitchOrigBody .nop .nop (.emit (.constInt 10)) (.emit (.constInt 20)) cond } 2 0 zeroEnv
    let bad  := runUnswitched 0 .nop .nop (.emit (.constInt 10)) (.emit (.constInt 20)) cond 2 0 zeroEnv
    ¬ UnswitchSafe 0 .nop .nop (.emit (.constInt 10)) (.emit (.constInt 20)) cond ∧
    orig.2 = [.emit (.int 10), .emit (.int 20)] ∧ bad.2 = [.emit (.int 10), .emit (.int 10)] ∧ bad.2 ≠ orig.2 := by
  refine ⟨fun h => h 0 (by simp [Expr.reads]) (by simp), by decide, by decide, by decide⟩

/-- **Theorem 33 (`neg_ctrl_dead_tag_mutated_union_unsound`)**: Eliminating tag arms when `u` mutates corrupts trace. -/
theorem neg_ctrl_dead_tag_mutated_union_unsound :
    let ρ0 : Env := zeroEnv.set 1 (.tagged 0 7)
    let body : Stmt := .seq (mkTagSwitch 1 [(0, .emit (.constInt 100)), (1, .emit (.constInt 200))] (.emit (.constInt 999))) (.assign 1 (.constTagged 1 9))
    let orig := CountedLoop.run { iv := 0, body := body } 2 0 ρ0
    let bad  := CountedLoop.run { iv := 0, body := elimTagInStmt 1 0 body } 2 0 ρ0
    1 ∈ body.writes ∧ orig.2 = [.emit (.int 100), .emit (.int 200)] ∧
    bad.2 = [.emit (.int 100), .emit (.int 100)] ∧ bad.2 ≠ orig.2 := by
  refine ⟨by simp [mkTagSwitch, Stmt.writes], by decide, by decide, by decide⟩

/-- **Theorem 34 (`neg_ctrl_dead_tag_wrong_dom_tag_unsound`)**: Eliminating `guardTrap` under wrong tag drops live trap. -/
theorem neg_ctrl_dead_tag_wrong_dom_tag_unsound :
    let ρ0 : Env := zeroEnv.set 1 (.tagged 1 5); let s : Stmt := .guardTrap (.isTag (.reg 1) 0) 77
    ¬ hasTag ρ0 1 0 ∧ (s.eval ρ0).2 = [.trap 77] ∧
    ((elimTagInStmt 1 0 s).eval ρ0).2 = [] ∧ ((elimTagInStmt 1 0 s).eval ρ0).2 ≠ (s.eval ρ0).2 := by
  refine ⟨by rintro ⟨p, hp⟩; simp [Env.set] at hp, by decide, by decide, by decide⟩

/-- **Theorem 35 (`neg_ctrl_hoisting_trapping_guard_zero_trip`)**: Hoisting trapping guard from 0-trip loop adds spurious trap. -/
theorem neg_ctrl_hoisting_trapping_guard_zero_trip :
    let guard : Stmt := .guardTrap (.constBool false) 99
    let orig := CountedLoop.run { iv := 0, body := guard } 0 0 zeroEnv
    let bad  := let (ρ₁, tr₁) := guard.eval zeroEnv; let (ρ₂, tr₂) := CountedLoop.run { iv := 0, body := .nop } 0 0 ρ₁; (ρ₂, tr₁ ++ tr₂)
    orig.2 = [] ∧ bad.2 = [.trap 99] ∧ bad.2 ≠ orig.2 := by
  decide

end ZedVerify.IrOptV13LicmUnswitchDeadTagSound
