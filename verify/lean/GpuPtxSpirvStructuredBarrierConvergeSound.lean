/-
  Wave 57 — CUDA PTX & Vulkan SPIR-V Uniform-Control-Flow Structured Barrier Convergence Soundness
  (`verify/lean/GpuPtxSpirvStructuredBarrierConvergeSound.lean`).
  Formalizes structured control-flow barrier convergence soundness for GPU kernels targeting
  CUDA PTX (`bar.sync`) and Vulkan SPIR-V (`OpControlBarrier`):
    1. Uniformity lattice and barrier op model (`bar.sync` / `OpControlBarrier`).
    2. Structured selection/loop AST with `mergeId`/`contId` targets, lowered structured CFG
       (`OpSelectionMerge` / `OpLoopMerge`), and verified executable static checker (`checkWf`).
    3. Big-step barrier-trace semantics: fuel monotonicity, determinism, loop-free & bounded-loop
       termination, lockstep barrier-trace convergence, and divergent non-interference.
    4. Small-step lockstep workgroup machine: preservation, progress, determinism, merge-point
       reconvergence, deadlock-free safety, and big-step/small-step soundness.
    5. PTX-to-SPIR-V translation equivalence and concrete positive/negative kernel witnesses.
  Pure Lean 4.36 core (`Init` only), zero external imports, `--trust=0`.
-/

namespace ZedVerify.GpuPtxSpirvStructuredBarrierConvergeSound

/-! === PART 1: UNIFORMITY LATTICE & GPU BARRIER OPERATIONS === -/
inductive Uniformity where
  | uniform | divergent
  deriving DecidableEq, Repr
def Uniformity.join : Uniformity → Uniformity → Uniformity
  | .uniform, .uniform => .uniform
  | _, _               => .divergent
def Uniformity.le : Uniformity → Uniformity → Prop
  | .uniform, _ | .divergent, .divergent => True
  | .divergent, .uniform                 => False
theorem Uniformity.join_comm (a b : Uniformity) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl
theorem Uniformity.join_assoc (a b c : Uniformity) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem Uniformity.join_eq_uniform_iff (a b : Uniformity) :
    a.join b = .uniform ↔ a = .uniform ∧ b = .uniform := by
  cases a <;> cases b <;> simp [Uniformity.join]
theorem Uniformity.join_mono {a1 a2 b1 b2 : Uniformity}
    (ha : a1.le a2) (hb : b1.le b2) : (a1.join b1).le (a2.join b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [Uniformity.le, Uniformity.join] at ha hb ⊢
inductive BarrierKind where
  | ptxBarSync (barId : Nat)
  | spirvControlBarrier (execScope memScope : Nat)
  deriving DecidableEq, Repr
structure BarrierEvent where
  siteId : Nat
  kind   : BarrierKind
  deriving DecidableEq, Repr
def BarrierKind.toSpirv (execScope memScope : Nat) : BarrierKind → BarrierKind
  | .ptxBarSync _              => .spirvControlBarrier execScope memScope
  | .spirvControlBarrier es ms => .spirvControlBarrier es ms
def BarrierEvent.toSpirv (execScope memScope : Nat) (ev : BarrierEvent) : BarrierEvent :=
  { siteId := ev.siteId, kind := ev.kind.toSpirv execScope memScope }

/-! === PART 2: STRUCTURED SELECTION/LOOP AST, STATIC CHECKER & CFG MODEL === -/

/-- Structured GPU control-flow statement with explicit `mergeId` and `contId` targets. -/
inductive Stmt where
  | nop
  | comp (opId : Nat)
  | barrier (siteId : Nat) (kind : BarrierKind)
  | seq (s1 s2 : Stmt)
  | ite (u : Uniformity) (condId mergeId : Nat) (tBranch fBranch : Stmt)
  | loop (u : Uniformity) (condId mergeId contId : Nat) (body : Stmt)
  deriving DecidableEq, Repr
def Stmt.hasBarrier : Stmt → Bool
  | .nop | .comp _ => false | .barrier _ _ => true
  | .seq s1 s2 => s1.hasBarrier || s2.hasBarrier
  | .ite _ _ _ t f => t.hasBarrier || f.hasBarrier
  | .loop _ _ _ _ body => body.hasBarrier

/-- Static uniform-control-flow well-formedness: barriers are forbidden under divergent context. -/
def Stmt.wf (ctx : Uniformity) : Stmt → Prop
  | .nop | .comp _ => True | .barrier _ _ => ctx = .uniform
  | .seq s1 s2 => s1.wf ctx ∧ s2.wf ctx
  | .ite u _ _ t f => t.wf (ctx.join u) ∧ f.wf (ctx.join u)
  | .loop u _ _ _ body => body.wf (ctx.join u)

/-- Executable static analyzer checking `Stmt.wf`. -/
def Stmt.checkWf (ctx : Uniformity) : Stmt → Bool
  | .nop | .comp _ => true | .barrier _ _ => decide (ctx = .uniform)
  | .seq s1 s2 => s1.checkWf ctx && s2.checkWf ctx
  | .ite u _ _ t f => t.checkWf (ctx.join u) && f.checkWf (ctx.join u)
  | .loop u _ _ _ body => body.checkWf (ctx.join u)
theorem Stmt.wf_divergent_iff_barrierFree (s : Stmt) : s.wf .divergent ↔ s.hasBarrier = false := by
  induction s with
  | nop | comp _ | barrier _ _ => simp [Stmt.wf, Stmt.hasBarrier]
  | seq _ _ ih1 ih2 => simp [Stmt.wf, Stmt.hasBarrier, Bool.or_eq_false_iff, ih1, ih2]
  | ite u _ _ _ _ iht ihf =>
    have hj : Uniformity.divergent.join u = .divergent := by cases u <;> rfl
    simp [Stmt.wf, Stmt.hasBarrier, hj, Bool.or_eq_false_iff, iht, ihf]
  | loop u _ _ _ _ ih =>
    have hj : Uniformity.divergent.join u = .divergent := by cases u <;> rfl
    simp [Stmt.wf, Stmt.hasBarrier, hj, ih]
theorem Stmt.wf_anti_mono {ctx1 ctx2 : Uniformity} (hle : ctx1.le ctx2) {s : Stmt}
    (hwf : s.wf ctx2) : s.wf ctx1 := by
  induction s generalizing ctx1 ctx2 with
  | nop | comp _ => trivial
  | barrier _ _ => cases ctx1 <;> cases ctx2 <;> simp [Stmt.wf, Uniformity.le] at hle hwf ⊢
  | seq _ _ ih1 ih2 => exact ⟨ih1 hle hwf.1, ih2 hle hwf.2⟩
  | ite u _ _ _ _ iht ihf =>
    have hle' := Uniformity.join_mono hle (by cases u <;> simp [Uniformity.le] : u.le u)
    exact ⟨iht hle' hwf.1, ihf hle' hwf.2⟩
  | loop u _ _ _ _ ih =>
    have hle' := Uniformity.join_mono hle (by cases u <;> simp [Uniformity.le] : u.le u)
    exact ih hle' hwf
theorem Stmt.checkWf_iff_wf (ctx : Uniformity) (s : Stmt) : s.checkWf ctx = true ↔ s.wf ctx := by
  induction s generalizing ctx with
  | nop | comp _ | barrier _ _ => simp [Stmt.checkWf, Stmt.wf]
  | seq _ _ ih1 ih2 => simp [Stmt.checkWf, Stmt.wf, Bool.and_eq_true, ih1, ih2]
  | ite _ _ _ _ _ iht ihf => simp [Stmt.checkWf, Stmt.wf, Bool.and_eq_true, iht, ihf]
  | loop _ _ _ _ _ ih => simp [Stmt.checkWf, Stmt.wf, ih]
theorem Stmt.barrierFree_implies_wf (ctx : Uniformity) {s : Stmt}
    (hbf : s.hasBarrier = false) : s.wf ctx :=
  Stmt.wf_anti_mono (by cases ctx <;> simp [Uniformity.le])
    ((Stmt.wf_divergent_iff_barrierFree s).2 hbf)
theorem Stmt.wf_ite_divergent_no_barrier {c m : Nat} {t f : Stmt}
    (hwf : (Stmt.ite .divergent c m t f).wf .uniform) :
    t.hasBarrier = false ∧ f.hasBarrier = false := by
  simp [Stmt.wf, Uniformity.join] at hwf
  exact ⟨(Stmt.wf_divergent_iff_barrierFree t).1 hwf.1,
         (Stmt.wf_divergent_iff_barrierFree f).1 hwf.2⟩
theorem Stmt.wf_loop_divergent_no_barrier {c m k : Nat} {body : Stmt}
    (hwf : (Stmt.loop .divergent c m k body).wf .uniform) : body.hasBarrier = false := by
  simp [Stmt.wf, Uniformity.join] at hwf
  exact (Stmt.wf_divergent_iff_barrierFree body).1 hwf

/-- Structured CFG terminator, merge/continue annotations (`OpSelectionMerge`/`OpLoopMerge`). -/
inductive CfgTerm where | ret | jmp (target : Nat) | brIf (tTarget fTarget : Nat)
  deriving DecidableEq, Repr
inductive MergeAnnot where | none | selectionMerge (mergeId : Nat) | loopMerge (mergeId contId : Nat)
  deriving DecidableEq, Repr
structure CfgBlock where
  uniformity : Uniformity
  barrierOp  : Option BarrierEvent
  annot      : MergeAnnot
  term       : CfgTerm
  deriving DecidableEq, Repr
structure StructuredCfg where
  numBlocks : Nat
  entry     : Nat
  entryLt   : entry < numBlocks
  blocks    : Nat → CfgBlock
def StructuredCfg.Valid (G : StructuredCfg) : Prop :=
  ∀ u, u < G.numBlocks →
    let blk := G.blocks u
    (match blk.annot with
     | .none => True | .selectionMerge m => m < G.numBlocks
     | .loopMerge m c => m < G.numBlocks ∧ c < G.numBlocks ∧ m ≠ c) ∧
    (blk.barrierOp.isSome → blk.uniformity = .uniform) ∧
    (match blk.term with
     | .ret => True | .jmp t => t < G.numBlocks | .brIf t0 t1 => t0 < G.numBlocks ∧ t1 < G.numBlocks)
theorem StructuredCfg.valid_no_divergent_barrier {G : StructuredCfg} (hV : G.Valid)
    {u : Nat} (hu : u < G.numBlocks) {ev : BarrierEvent}
    (hbar : (G.blocks u).barrierOp = some ev) : (G.blocks u).uniformity = .uniform := by
  have h := (hV u hu).2.1; simp [hbar] at h; exact h
theorem StructuredCfg.valid_loopMerge_distinct {G : StructuredCfg} (hV : G.Valid)
    {u m c : Nat} (hu : u < G.numBlocks) (hannot : (G.blocks u).annot = .loopMerge m c) :
    m < G.numBlocks ∧ c < G.numBlocks ∧ m ≠ c := by
  have h := (hV u hu).1; simp [hannot] at h; exact h

/-! === PART 3: BIG-STEP BARRIER-TRACE SEMANTICS & TERMINATION === -/
structure WorkgroupEnv where
  numThreads   : Nat
  posThreads   : 0 < numThreads
  evalIfCond   : Nat → Nat → Bool
  evalLoopCond : Nat → Nat → Nat → Bool

/-- Every uniform selection/loop condition in `s` evaluates identically across all threads. -/
def EnvUniformOn (env : WorkgroupEnv) : Stmt → Prop
  | .nop | .comp _ | .barrier _ _ => True
  | .seq s1 s2 => EnvUniformOn env s1 ∧ EnvUniformOn env s2
  | .ite u c _ t f =>
    (u = .uniform → ∀ t1 t2, t1 < env.numThreads → t2 < env.numThreads →
      env.evalIfCond t1 c = env.evalIfCond t2 c) ∧ EnvUniformOn env t ∧ EnvUniformOn env f
  | .loop u c _ _ body =>
    (u = .uniform → ∀ t1 t2 k, t1 < env.numThreads → t2 < env.numThreads →
      env.evalLoopCond t1 c k = env.evalLoopCond t2 c k) ∧ EnvUniformOn env body
mutual
  def evalTrace (fuel : Nat) (env : WorkgroupEnv) (tid : Nat) (s : Stmt) :
      Option (List BarrierEvent) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match s with
      | .nop | .comp _ => some []
      | .barrier id k  => some [⟨id, k⟩]
      | .seq s1 s2 =>
        match evalTrace fuel' env tid s1, evalTrace fuel' env tid s2 with
        | some tr1, some tr2 => some (tr1 ++ tr2) | _, _ => none
      | .ite _ c _ t f =>
        if env.evalIfCond tid c then evalTrace fuel' env tid t else evalTrace fuel' env tid f
      | .loop _ c _ _ body => evalLoopTrace fuel' env tid c 0 body
  def evalLoopTrace (fuel : Nat) (env : WorkgroupEnv) (tid condId iter : Nat) (body : Stmt) :
      Option (List BarrierEvent) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if env.evalLoopCond tid condId iter then
        match evalTrace fuel' env tid body, evalLoopTrace fuel' env tid condId (iter + 1) body with
        | some tr1, some tr2 => some (tr1 ++ tr2) | _, _ => none
      else some []
end
private theorem evalTrace_loop_barrierFree_empty_aux (fuel : Nat) :
    (∀ env tid s tr, s.hasBarrier = false → evalTrace fuel env tid s = some tr → tr = []) ∧
    (∀ env tid c iter body tr, body.hasBarrier = false →
      evalLoopTrace fuel env tid c iter body = some tr → tr = []) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ _ h => by simp [evalTrace] at h,
                   fun _ _ _ _ _ _ _ h => by simp [evalLoopTrace] at h⟩
  | succ f ih =>
    constructor
    · intro env tid s tr hbf hev
      cases s with
      | nop | comp _ => simp [evalTrace] at hev; exact hev
      | barrier _ _ => simp [Stmt.hasBarrier] at hbf
      | seq s1 s2 =>
        simp [Stmt.hasBarrier, Bool.or_eq_false_iff] at hbf; simp [evalTrace] at hev
        cases h1 : evalTrace f env tid s1 <;> cases h2 : evalTrace f env tid s2 <;> simp [h1, h2] at hev
        have e1 := ih.1 _ _ _ _ hbf.1 h1; have e2 := ih.1 _ _ _ _ hbf.2 h2
        subst e1; subst e2; simp at hev; exact hev
      | ite _ _ _ _ _ =>
        simp [Stmt.hasBarrier, Bool.or_eq_false_iff] at hbf; simp [evalTrace] at hev
        split at hev
        · exact ih.1 _ _ _ _ hbf.1 hev
        · exact ih.1 _ _ _ _ hbf.2 hev
      | loop _ _ _ _ _ => simp [Stmt.hasBarrier] at hbf; simp [evalTrace] at hev; exact ih.2 _ _ _ _ _ _ hbf hev
    · intro env tid c iter body tr hbf hev
      simp [evalLoopTrace] at hev
      split at hev
      · cases h1 : evalTrace f env tid body <;>
          cases h2 : evalLoopTrace f env tid c (iter + 1) body <;> simp [h1, h2] at hev
        have e1 := ih.1 _ _ _ _ hbf h1; have e2 := ih.2 _ _ _ _ _ _ hbf h2
        subst e1; subst e2; simp at hev; exact hev
      · simp at hev; exact hev
theorem evalTrace_barrierFree_empty {fuel : Nat} {env : WorkgroupEnv} {tid : Nat}
    {s : Stmt} {tr : List BarrierEvent}
    (hbf : s.hasBarrier = false) (hev : evalTrace fuel env tid s = some tr) : tr = [] :=
  (evalTrace_loop_barrierFree_empty_aux fuel).1 env tid s tr hbf hev
theorem evalLoopTrace_barrierFree_empty {fuel : Nat} {env : WorkgroupEnv} {tid c iter : Nat}
    {body : Stmt} {tr : List BarrierEvent} (hbf : body.hasBarrier = false)
    (hev : evalLoopTrace fuel env tid c iter body = some tr) : tr = [] :=
  (evalTrace_loop_barrierFree_empty_aux fuel).2 env tid c iter body tr hbf hev
private theorem evalTrace_fuel_mono_aux (f1 : Nat) :
    (∀ f2 env tid s tr, f1 ≤ f2 → evalTrace f1 env tid s = some tr → evalTrace f2 env tid s = some tr) ∧
    (∀ f2 env tid c iter body tr, f1 ≤ f2 →
      evalLoopTrace f1 env tid c iter body = some tr → evalLoopTrace f2 env tid c iter body = some tr) := by
  induction f1 with
  | zero => exact ⟨fun _ _ _ _ _ _ h => by simp [evalTrace] at h,
                   fun _ _ _ _ _ _ _ _ h => by simp [evalLoopTrace] at h⟩
  | succ g1 ih =>
    constructor
    · intro f2 env tid s tr hle hev
      cases f2 with
      | zero => omega
      | succ g2 =>
        have hle' := Nat.le_of_succ_le_succ hle
        cases s with
        | nop | comp _ | barrier _ _ => simp [evalTrace] at hev ⊢; exact hev
        | seq s1 s2 =>
          simp [evalTrace] at hev ⊢
          cases h1 : evalTrace g1 env tid s1 <;> cases h2 : evalTrace g1 env tid s2 <;> simp [h1, h2] at hev
          rw [ih.1 g2 _ _ _ _ hle' h1, ih.1 g2 _ _ _ _ hle' h2]; simp [hev]
        | ite _ _ _ _ _ =>
          simp [evalTrace] at hev ⊢
          split at hev <;> (rename_i hc; simp [hc]; exact ih.1 g2 _ _ _ _ hle' hev)
        | loop _ _ _ _ _ => simp [evalTrace] at hev ⊢; exact ih.2 g2 _ _ _ _ _ _ hle' hev
    · intro f2 env tid c iter body tr hle hev
      cases f2 with
      | zero => omega
      | succ g2 =>
        have hle' := Nat.le_of_succ_le_succ hle
        simp [evalLoopTrace] at hev ⊢
        split at hev
        · rename_i hc; simp [hc]
          cases h1 : evalTrace g1 env tid body <;>
            cases h2 : evalLoopTrace g1 env tid c (iter + 1) body <;> simp [h1, h2] at hev
          rw [ih.1 g2 _ _ _ _ hle' h1, ih.2 g2 _ _ _ _ _ _ hle' h2]; simp [hev]
        · rename_i hc; simp [hc] at hev ⊢; exact hev
theorem evalTrace_fuel_mono {f1 f2 : Nat} {env : WorkgroupEnv} {tid : Nat}
    {s : Stmt} {tr : List BarrierEvent} (hle : f1 ≤ f2) (hev : evalTrace f1 env tid s = some tr) :
    evalTrace f2 env tid s = some tr :=
  (evalTrace_fuel_mono_aux f1).1 f2 env tid s tr hle hev
theorem evalLoopTrace_fuel_mono {f1 f2 : Nat} {env : WorkgroupEnv} {tid c iter : Nat}
    {body : Stmt} {tr : List BarrierEvent} (hle : f1 ≤ f2)
    (hev : evalLoopTrace f1 env tid c iter body = some tr) :
    evalLoopTrace f2 env tid c iter body = some tr :=
  (evalTrace_fuel_mono_aux f1).2 f2 env tid c iter body tr hle hev
theorem evalTrace_deterministic {f1 f2 : Nat} {env : WorkgroupEnv} {tid : Nat}
    {s : Stmt} {tr1 tr2 : List BarrierEvent}
    (h1 : evalTrace f1 env tid s = some tr1) (h2 : evalTrace f2 env tid s = some tr2) : tr1 = tr2 := by
  have hm1 := evalTrace_fuel_mono (Nat.le_max_left f1 f2) h1
  have hm2 := evalTrace_fuel_mono (Nat.le_max_right f1 f2) h2
  rw [hm1] at hm2; injection hm2
def Stmt.loopFree : Stmt → Bool
  | .nop | .comp _ | .barrier _ _ => true | .seq s1 s2 => s1.loopFree && s2.loopFree
  | .ite _ _ _ t f => t.loopFree && f.loopFree | .loop _ _ _ _ _ => false
def Stmt.depth : Stmt → Nat
  | .nop | .comp _ | .barrier _ _ => 0 | .seq s1 s2 => max s1.depth s2.depth + 1
  | .ite _ _ _ t f => max t.depth f.depth + 1 | .loop _ _ _ _ body => body.depth + 1

/-- Termination: every loop-free statement terminates within `s.depth + 1` fuel. -/
theorem evalTrace_loopFree_terminates (env : WorkgroupEnv) (tid : Nat) (s : Stmt)
    (hlf : s.loopFree = true) : ∃ tr, evalTrace (s.depth + 1) env tid s = some tr := by
  induction s with
  | nop | comp _ => exact ⟨[], rfl⟩
  | barrier id k => exact ⟨[⟨id, k⟩], rfl⟩
  | seq s1 s2 ih1 ih2 =>
    simp [Stmt.loopFree, Bool.and_eq_true] at hlf
    obtain ⟨tr1, h1⟩ := ih1 hlf.1; obtain ⟨tr2, h2⟩ := ih2 hlf.2
    have h1' := evalTrace_fuel_mono (Nat.succ_le_succ (Nat.le_max_left s1.depth s2.depth)) h1
    have h2' := evalTrace_fuel_mono (Nat.succ_le_succ (Nat.le_max_right s1.depth s2.depth)) h2
    exact ⟨tr1 ++ tr2, by simp [Stmt.depth, evalTrace, h1', h2']⟩
  | ite _ c _ t f iht ihf =>
    simp [Stmt.loopFree, Bool.and_eq_true] at hlf
    cases hc : env.evalIfCond tid c with
    | true =>
      obtain ⟨tr, ht⟩ := iht hlf.1
      have ht' := evalTrace_fuel_mono (Nat.succ_le_succ (Nat.le_max_left t.depth f.depth)) ht
      exact ⟨tr, by simp [Stmt.depth, evalTrace, hc, ht']⟩
    | false =>
      obtain ⟨tr, hf⟩ := ihf hlf.2
      have hf' := evalTrace_fuel_mono (Nat.succ_le_succ (Nat.le_max_right t.depth f.depth)) hf
      exact ⟨tr, by simp [Stmt.depth, evalTrace, hc, hf']⟩
  | loop _ _ _ _ _ => simp [Stmt.loopFree] at hlf

/-- Bounded-iteration loop termination. -/
theorem evalLoopTrace_bounded_terminates (env : WorkgroupEnv) (tid c : Nat) (body : Stmt)
    (bodyFuel : Nat) (hBody : ∃ tr, evalTrace bodyFuel env tid body = some tr) :
    ∀ (rem iter : Nat), env.evalLoopCond tid c (iter + rem) = false →
      ∃ tr, evalLoopTrace (bodyFuel + rem + 1) env tid c iter body = some tr := by
  intro rem
  induction rem with
  | zero => intro iter hf; simp at hf; exact ⟨[], by simp [evalLoopTrace, hf]⟩
  | succ rem' ih =>
    intro iter hfalse
    cases hc : env.evalLoopCond tid c iter with
    | false => exact ⟨[], by simp [evalLoopTrace, hc]⟩
    | true =>
      obtain ⟨tr1, hb⟩ := hBody
      have hfalse' : env.evalLoopCond tid c ((iter + 1) + rem') = false := by
        have heq : (iter + 1) + rem' = iter + (rem' + 1) := by omega
        rw [heq]; exact hfalse
      obtain ⟨tr2, hr⟩ := ih (iter + 1) hfalse'
      have hb' := evalTrace_fuel_mono (by omega : bodyFuel ≤ bodyFuel + rem' + 1) hb
      refine ⟨tr1 ++ tr2, ?_⟩
      have hfuel : bodyFuel + (rem' + 1) + 1 = (bodyFuel + rem' + 1) + 1 := by omega
      rw [hfuel]; unfold evalLoopTrace; rw [hc]; simp [hb', hr]

/-! === PART 4: NON-INTERFERENCE & LOCKSTEP CONVERGENCE SOUNDNESS === -/
def UniformAgree (env1 env2 : WorkgroupEnv) (t1 t2 : Nat) : Stmt → Prop
  | .nop | .comp _ | .barrier _ _ => True
  | .seq s1 s2 => UniformAgree env1 env2 t1 t2 s1 ∧ UniformAgree env1 env2 t1 t2 s2
  | .ite u c _ t f =>
    (u = .uniform → env1.evalIfCond t1 c = env2.evalIfCond t2 c) ∧
    UniformAgree env1 env2 t1 t2 t ∧ UniformAgree env1 env2 t1 t2 f
  | .loop u c _ _ body =>
    (u = .uniform → ∀ k, env1.evalLoopCond t1 c k = env2.evalLoopCond t2 c k) ∧
    UniformAgree env1 env2 t1 t2 body
theorem EnvUniformOn.toUniformAgree {env : WorkgroupEnv} {s : Stmt}
    (hu : EnvUniformOn env s) {t1 t2 : Nat}
    (ht1 : t1 < env.numThreads) (ht2 : t2 < env.numThreads) : UniformAgree env env t1 t2 s := by
  induction s with
  | nop | comp _ | barrier _ _ => trivial
  | seq _ _ ih1 ih2 => exact ⟨ih1 hu.1, ih2 hu.2⟩
  | ite _ _ _ _ _ iht ihf => exact ⟨fun h => hu.1 h t1 t2 ht1 ht2, iht hu.2.1, ihf hu.2.2⟩
  | loop _ _ _ _ _ ih => exact ⟨fun h k => hu.1 h t1 t2 k ht1 ht2, ih hu.2⟩
private theorem evalTrace_uniformAgree_eq_aux (f : Nat) :
    (∀ env1 env2 t1 t2 s tr1 tr2, s.wf .uniform → UniformAgree env1 env2 t1 t2 s →
      evalTrace f env1 t1 s = some tr1 → evalTrace f env2 t2 s = some tr2 → tr1 = tr2) ∧
    (∀ env1 env2 t1 t2 c iter body tr1 tr2, body.wf .uniform →
      (∀ k, env1.evalLoopCond t1 c k = env2.evalLoopCond t2 c k) →
      UniformAgree env1 env2 t1 t2 body →
      evalLoopTrace f env1 t1 c iter body = some tr1 →
      evalLoopTrace f env2 t2 c iter body = some tr2 → tr1 = tr2) := by
  induction f with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ h _ => by simp [evalTrace] at h,
                   fun _ _ _ _ _ _ _ _ _ _ _ _ h _ => by simp [evalLoopTrace] at h⟩
  | succ f' ih =>
    constructor
    · intro env1 env2 t1 t2 s tr1 tr2 hwf hagree h1 h2
      cases s with
      | nop | comp _ => simp [evalTrace] at h1 h2; rw [h1, h2]
      | barrier _ _ => simp [evalTrace] at h1 h2; rw [← h1, ← h2]
      | seq s1 s2 =>
        simp [Stmt.wf] at hwf; simp [UniformAgree] at hagree; simp [evalTrace] at h1 h2
        cases ha1 : evalTrace f' env1 t1 s1 <;> cases hb1 : evalTrace f' env1 t1 s2 <;>
          cases ha2 : evalTrace f' env2 t2 s1 <;> cases hb2 : evalTrace f' env2 t2 s2 <;>
          simp [ha1, hb1, ha2, hb2] at h1 h2
        rw [← h1, ← h2, ih.1 _ _ _ _ _ _ _ hwf.1 hagree.1 ha1 ha2,
                        ih.1 _ _ _ _ _ _ _ hwf.2 hagree.2 hb1 hb2]
      | ite u c m t fBranch =>
        cases u with
        | uniform =>
          simp [Stmt.wf, Uniformity.join] at hwf; simp [UniformAgree] at hagree
          have hcond : env1.evalIfCond t1 c = env2.evalIfCond t2 c := hagree.1
          cases hc : env2.evalIfCond t2 c <;> simp [evalTrace, hcond, hc] at h1 h2
          · exact ih.1 _ _ _ _ _ _ _ hwf.2 hagree.2.2 h1 h2
          · exact ih.1 _ _ _ _ _ _ _ hwf.1 hagree.2.1 h1 h2
        | divergent =>
          have hno := Stmt.wf_ite_divergent_no_barrier hwf
          have hbf : (Stmt.ite .divergent c m t fBranch).hasBarrier = false := by
            simp [Stmt.hasBarrier, hno.1, hno.2]
          rw [evalTrace_barrierFree_empty hbf h1, evalTrace_barrierFree_empty hbf h2]
      | loop u c m k body =>
        cases u with
        | uniform =>
          simp [Stmt.wf, Uniformity.join] at hwf; simp [UniformAgree] at hagree; simp [evalTrace] at h1 h2
          exact ih.2 _ _ _ _ _ _ _ _ _ hwf hagree.1 hagree.2 h1 h2
        | divergent =>
          have hno := Stmt.wf_loop_divergent_no_barrier hwf
          have hbf : (Stmt.loop .divergent c m k body).hasBarrier = false := by simp [Stmt.hasBarrier, hno]
          rw [evalTrace_barrierFree_empty hbf h1, evalTrace_barrierFree_empty hbf h2]
    · intro env1 env2 t1 t2 c iter body tr1 tr2 hwf hcond hagree h1 h2
      have hc := hcond iter
      cases hval : env2.evalLoopCond t2 c iter with
      | true =>
        simp [evalLoopTrace, hc, hval] at h1 h2
        cases ha1 : evalTrace f' env1 t1 body <;> cases hb1 : evalLoopTrace f' env1 t1 c (iter + 1) body <;>
          cases ha2 : evalTrace f' env2 t2 body <;> cases hb2 : evalLoopTrace f' env2 t2 c (iter + 1) body <;>
          simp [ha1, hb1, ha2, hb2] at h1 h2
        rw [← h1, ← h2, ih.1 _ _ _ _ _ _ _ hwf hagree ha1 ha2,
                        ih.2 _ _ _ _ _ _ _ _ _ hwf hcond hagree hb1 hb2]
      | false => simp [evalLoopTrace, hc, hval] at h1 h2; rw [h1, h2]

/-- Non-interference: executions agreeing on uniform conditions emit identical barrier traces. -/
theorem noninterference_barrier_trace {f1 f2 : Nat} {env1 env2 : WorkgroupEnv}
    {t1 t2 : Nat} {s : Stmt} {tr1 tr2 : List BarrierEvent}
    (hwf : s.wf .uniform) (hagree : UniformAgree env1 env2 t1 t2 s)
    (h1 : evalTrace f1 env1 t1 s = some tr1) (h2 : evalTrace f2 env2 t2 s = some tr2) : tr1 = tr2 :=
  (evalTrace_uniformAgree_eq_aux (max f1 f2)).1 env1 env2 t1 t2 s tr1 tr2 hwf hagree
    (evalTrace_fuel_mono (Nat.le_max_left f1 f2) h1)
    (evalTrace_fuel_mono (Nat.le_max_right f1 f2) h2)

/-- Main Lockstep Convergence Soundness: every thread in a uniform workgroup reaches every
    barrier in exact lockstep order when barriers are forbidden in divergent regions. -/
theorem evalTrace_uniform_lockstep {f1 f2 : Nat} {env : WorkgroupEnv}
    {t1 t2 : Nat} {s : Stmt} {tr1 tr2 : List BarrierEvent}
    (hwf : s.wf .uniform) (hu : EnvUniformOn env s)
    (ht1 : t1 < env.numThreads) (ht2 : t2 < env.numThreads)
    (h1 : evalTrace f1 env t1 s = some tr1) (h2 : evalTrace f2 env t2 s = some tr2) : tr1 = tr2 :=
  noninterference_barrier_trace hwf (hu.toUniformAgree ht1 ht2) h1 h2
theorem evalLoopTrace_uniform_lockstep {f1 f2 : Nat} {env : WorkgroupEnv}
    {t1 t2 c iter : Nat} {body : Stmt} {tr1 tr2 : List BarrierEvent}
    (hwf : body.wf .uniform) (hcond : ∀ k, env.evalLoopCond t1 c k = env.evalLoopCond t2 c k)
    (hu : EnvUniformOn env body) (ht1 : t1 < env.numThreads) (ht2 : t2 < env.numThreads)
    (h1 : evalLoopTrace f1 env t1 c iter body = some tr1)
    (h2 : evalLoopTrace f2 env t2 c iter body = some tr2) : tr1 = tr2 :=
  (evalTrace_uniformAgree_eq_aux (max f1 f2)).2 env env t1 t2 c iter body tr1 tr2
    hwf hcond (hu.toUniformAgree ht1 ht2)
    (evalLoopTrace_fuel_mono (Nat.le_max_left f1 f2) h1)
    (evalLoopTrace_fuel_mono (Nat.le_max_right f1 f2) h2)
theorem all_threads_same_barrier_count_and_events {f1 f2 : Nat} {env : WorkgroupEnv}
    {t1 t2 : Nat} {s : Stmt} {tr1 tr2 : List BarrierEvent}
    (hwf : s.wf .uniform) (hu : EnvUniformOn env s)
    (ht1 : t1 < env.numThreads) (ht2 : t2 < env.numThreads)
    (h1 : evalTrace f1 env t1 s = some tr1) (h2 : evalTrace f2 env t2 s = some tr2) :
    tr1.length = tr2.length ∧ ∀ (i : Nat), tr1[i]? = tr2[i]? := by
  have heq := evalTrace_uniform_lockstep hwf hu ht1 ht2 h1 h2; subst heq; exact ⟨rfl, fun _ => rfl⟩
theorem divergent_suffix_preserves_barrier_trace {f : Nat} {env : WorkgroupEnv} {tid : Nat}
    {s1 s2 : Stmt} {tr1 trTotal : List BarrierEvent}
    (hbf2 : s2.hasBarrier = false) (h1 : evalTrace f env tid s1 = some tr1)
    (hseq : evalTrace (f + 1) env tid (.seq s1 s2) = some trTotal) : trTotal = tr1 := by
  simp [evalTrace, h1] at hseq
  cases h2 : evalTrace f env tid s2 <;> simp [h2] at hseq
  have e2 := evalTrace_barrierFree_empty hbf2 h2; subst e2; simp at hseq; exact hseq.symm

/-! === PART 5: SMALL-STEP LOCKSTEP WORKGROUP MACHINE === -/
inductive KontFrame where
  | kSeq (next : Stmt) | kMerge (mergeId : Nat)
  | kLoopCont (condId mergeId contId iter : Nat) (body : Stmt)
  deriving DecidableEq, Repr
structure ThreadPc where
  cur  : Stmt
  kont : List KontFrame
  deriving DecidableEq, Repr
inductive WgState where | converged (cur : Stmt) (kont : List KontFrame) | halted
  deriving DecidableEq, Repr
def WgState.toMultiThread : WgState → Nat → Option ThreadPc
  | .converged cur kont => fun _ => some ⟨cur, kont⟩
  | .halted             => fun _ => none
def BarrierDeadlock (numThreads : Nat) (mt : Nat → Option ThreadPc) : Prop :=
  ∃ t1 t2 id1 k1, t1 < numThreads ∧ t2 < numThreads ∧
    (∃ kont1, mt t1 = some ⟨.barrier id1 k1, kont1⟩) ∧
    (∀ kont2, mt t2 ≠ some ⟨.barrier id1 k1, kont2⟩)
def KontWf : List KontFrame → Prop
  | [] => True | .kSeq s2 :: ks => s2.wf .uniform ∧ KontWf ks
  | .kMerge _ :: ks => KontWf ks | .kLoopCont _ _ _ _ body :: ks => body.wf .uniform ∧ KontWf ks
def EnvUniformOnKont (env : WorkgroupEnv) : List KontFrame → Prop
  | [] => True | .kSeq s2 :: ks => EnvUniformOn env s2 ∧ EnvUniformOnKont env ks
  | .kMerge _ :: ks => EnvUniformOnKont env ks
  | .kLoopCont c _ _ _ body :: ks =>
    (∀ t1 t2 k, t1 < env.numThreads → t2 < env.numThreads →
      env.evalLoopCond t1 c k = env.evalLoopCond t2 c k) ∧
    EnvUniformOn env body ∧ EnvUniformOnKont env ks
def WgInv (env : WorkgroupEnv) : WgState → Prop
  | .halted => True
  | .converged cur kont => cur.wf .uniform ∧ KontWf kont ∧ EnvUniformOn env cur ∧ EnvUniformOnKont env kont
inductive WgStep (env : WorkgroupEnv) : WgState → Option BarrierEvent → WgState → Prop where
  | stepComp (opId : Nat) (kont : List KontFrame) :
      WgStep env (.converged (.comp opId) kont) none (.converged .nop kont)
  | stepBarrier (siteId : Nat) (kind : BarrierKind) (kont : List KontFrame) :
      WgStep env (.converged (.barrier siteId kind) kont) (some ⟨siteId, kind⟩) (.converged .nop kont)
  | stepSeq (s1 s2 : Stmt) (kont : List KontFrame) :
      WgStep env (.converged (.seq s1 s2) kont) none (.converged s1 (.kSeq s2 :: kont))
  | stepIteUniformTrue (c m : Nat) (t f : Stmt) (kont : List KontFrame) (hc : env.evalIfCond 0 c = true) :
      WgStep env (.converged (.ite .uniform c m t f) kont) none (.converged t (.kMerge m :: kont))
  | stepIteUniformFalse (c m : Nat) (t f : Stmt) (kont : List KontFrame) (hc : env.evalIfCond 0 c = false) :
      WgStep env (.converged (.ite .uniform c m t f) kont) none (.converged f (.kMerge m :: kont))
  | stepIteDivergent (c m : Nat) (t f : Stmt) (kont : List KontFrame)
      (ht : t.hasBarrier = false) (hf : f.hasBarrier = false) :
      WgStep env (.converged (.ite .divergent c m t f) kont) none (.converged .nop (.kMerge m :: kont))
  | stepLoopUniformEnter (c m k : Nat) (body : Stmt) (kont : List KontFrame)
      (hc : env.evalLoopCond 0 c 0 = true) :
      WgStep env (.converged (.loop .uniform c m k body) kont) none
        (.converged body (.kLoopCont c m k 1 body :: kont))
  | stepLoopUniformExit (c m k : Nat) (body : Stmt) (kont : List KontFrame)
      (hc : env.evalLoopCond 0 c 0 = false) :
      WgStep env (.converged (.loop .uniform c m k body) kont) none (.converged .nop (.kMerge m :: kont))
  | stepLoopDivergent (c m k : Nat) (body : Stmt) (kont : List KontFrame) (hb : body.hasBarrier = false) :
      WgStep env (.converged (.loop .divergent c m k body) kont) none (.converged .nop (.kMerge m :: kont))
  | stepNopSeq (s2 : Stmt) (kont : List KontFrame) :
      WgStep env (.converged .nop (.kSeq s2 :: kont)) none (.converged s2 kont)
  | stepNopMerge (m : Nat) (kont : List KontFrame) :
      WgStep env (.converged .nop (.kMerge m :: kont)) none (.converged .nop kont)
  | stepNopLoopNext (c m k iter : Nat) (body : Stmt) (kont : List KontFrame)
      (hc : env.evalLoopCond 0 c iter = true) :
      WgStep env (.converged .nop (.kLoopCont c m k iter body :: kont)) none
        (.converged body (.kLoopCont c m k (iter + 1) body :: kont))
  | stepNopLoopDone (c m k iter : Nat) (body : Stmt) (kont : List KontFrame)
      (hc : env.evalLoopCond 0 c iter = false) :
      WgStep env (.converged .nop (.kLoopCont c m k iter body :: kont)) none
        (.converged .nop (.kMerge m :: kont))
  | stepHalt : WgStep env (.converged .nop []) none .halted
inductive WgSteps (env : WorkgroupEnv) : WgState → List BarrierEvent → WgState → Prop where
  | refl (st : WgState) : WgSteps env st [] st
  | cons {st1 st2 st3 : WgState} {ev : Option BarrierEvent} {tr : List BarrierEvent}
      (hstep : WgStep env st1 ev st2) (hrest : WgSteps env st2 tr st3) :
      WgSteps env st1 (match ev with | none => tr | some e => e :: tr) st3

/-- Preservation (Subject Reduction): every lockstep transition preserves `WgInv`. -/
theorem wg_preservation {env : WorkgroupEnv} {st st' : WgState} {ev : Option BarrierEvent}
    (hinv : WgInv env st) (hstep : WgStep env st ev st') : WgInv env st' := by
  cases hstep with
  | stepComp | stepBarrier | stepIteDivergent | stepLoopUniformExit | stepLoopDivergent
  | stepNopMerge => exact ⟨trivial, hinv.2.1, trivial, hinv.2.2.2⟩
  | stepSeq => exact ⟨hinv.1.1, ⟨hinv.1.2, hinv.2.1⟩, hinv.2.2.1.1, ⟨hinv.2.2.1.2, hinv.2.2.2⟩⟩
  | stepIteUniformTrue =>
    have hwf := hinv.1; simp [Stmt.wf, Uniformity.join] at hwf
    exact ⟨hwf.1, hinv.2.1, hinv.2.2.1.2.1, hinv.2.2.2⟩
  | stepIteUniformFalse =>
    have hwf := hinv.1; simp [Stmt.wf, Uniformity.join] at hwf
    exact ⟨hwf.2, hinv.2.1, hinv.2.2.1.2.2, hinv.2.2.2⟩
  | stepLoopUniformEnter =>
    have hwf := hinv.1; simp [Stmt.wf, Uniformity.join] at hwf
    exact ⟨hwf, ⟨hwf, hinv.2.1⟩, hinv.2.2.1.2, ⟨hinv.2.2.1.1 rfl, hinv.2.2.1.2, hinv.2.2.2⟩⟩
  | stepNopSeq => exact ⟨hinv.2.1.1, hinv.2.1.2, hinv.2.2.2.1, hinv.2.2.2.2⟩
  | stepNopLoopNext => exact ⟨hinv.2.1.1, hinv.2.1, hinv.2.2.2.2.1, hinv.2.2.2⟩
  | stepNopLoopDone => exact ⟨trivial, hinv.2.1.2, trivial, hinv.2.2.2.2.2⟩
  | stepHalt => trivial
theorem wg_multi_preservation {env : WorkgroupEnv} {st st' : WgState} {tr : List BarrierEvent}
    (hinv : WgInv env st) (hsteps : WgSteps env st tr st') : WgInv env st' := by
  induction hsteps with
  | refl _ => exact hinv
  | cons hstep _ ih => exact ih (wg_preservation hinv hstep)

/-- Progress: every non-halted well-formed workgroup state can take a lockstep transition. -/
theorem wg_progress {env : WorkgroupEnv} {st : WgState}
    (hinv : WgInv env st) (hne : st ≠ .halted) : ∃ ev st', WgStep env st ev st' := by
  cases st with
  | halted => exact absurd rfl hne
  | converged cur kont =>
    cases cur with
    | comp opId => exact ⟨none, _, .stepComp opId kont⟩
    | barrier siteId kind => exact ⟨some ⟨siteId, kind⟩, _, .stepBarrier siteId kind kont⟩
    | seq s1 s2 => exact ⟨none, _, .stepSeq s1 s2 kont⟩
    | ite u c m t f =>
      cases u with
      | uniform =>
        cases hc : env.evalIfCond 0 c
        · exact ⟨none, _, .stepIteUniformFalse c m t f kont hc⟩
        · exact ⟨none, _, .stepIteUniformTrue c m t f kont hc⟩
      | divergent =>
        have hno := Stmt.wf_ite_divergent_no_barrier hinv.1
        exact ⟨none, _, .stepIteDivergent c m t f kont hno.1 hno.2⟩
    | loop u c m k body =>
      cases u with
      | uniform =>
        cases hc : env.evalLoopCond 0 c 0
        · exact ⟨none, _, .stepLoopUniformExit c m k body kont hc⟩
        · exact ⟨none, _, .stepLoopUniformEnter c m k body kont hc⟩
      | divergent =>
        exact ⟨none, _, .stepLoopDivergent c m k body kont (Stmt.wf_loop_divergent_no_barrier hinv.1)⟩
    | nop =>
      cases kont with
      | nil => exact ⟨none, .halted, .stepHalt⟩
      | cons fr ks =>
        cases fr with
        | kSeq s2 => exact ⟨none, _, .stepNopSeq s2 ks⟩
        | kMerge m => exact ⟨none, _, .stepNopMerge m ks⟩
        | kLoopCont c m k iter body =>
          cases hc : env.evalLoopCond 0 c iter
          · exact ⟨none, _, .stepNopLoopDone c m k iter body ks hc⟩
          · exact ⟨none, _, .stepNopLoopNext c m k iter body ks hc⟩
theorem wg_step_deterministic {env : WorkgroupEnv} {st st1 st2 : WgState}
    {ev1 ev2 : Option BarrierEvent}
    (h1 : WgStep env st ev1 st1) (h2 : WgStep env st ev2 st2) : ev1 = ev2 ∧ st1 = st2 := by
  cases h1 <;> cases h2 <;> first | exact ⟨rfl, rfl⟩ | simp_all
theorem wg_barrier_lockstep_arrival {env : WorkgroupEnv} {st st' : WgState} {ev : BarrierEvent}
    (hstep : WgStep env st (some ev) st') :
    ∀ t1 t2, t1 < env.numThreads → t2 < env.numThreads →
      ∃ kont, st.toMultiThread t1 = some ⟨.barrier ev.siteId ev.kind, kont⟩ ∧
              st.toMultiThread t2 = some ⟨.barrier ev.siteId ev.kind, kont⟩ := by
  cases hstep with | stepBarrier _ _ kont => intro _ _ _ _; exact ⟨kont, rfl, rfl⟩

/-- Safety (Deadlock Freedom): no reachable lockstep state is ever barrier-deadlocked. -/
theorem wg_safety_deadlock_free {env : WorkgroupEnv} {s : Stmt} {tr : List BarrierEvent}
    {st' : WgState} (_hwf : s.wf .uniform) (_hu : EnvUniformOn env s)
    (_hsteps : WgSteps env (.converged s []) tr st') :
    ¬ BarrierDeadlock env.numThreads st'.toMultiThread := by
  intro ⟨_, _, _, _, _, _, ⟨kont1, h1⟩, h2⟩
  cases st' with
  | halted => simp [WgState.toMultiThread] at h1
  | converged _ kont => simp [WgState.toMultiThread] at h1; rcases h1 with ⟨rfl, rfl⟩; exact h2 kont rfl
theorem wg_divergent_reconverges_at_merge {env : WorkgroupEnv} {c m : Nat}
    {t f : Stmt} {kont : List KontFrame}
    (hwf : (Stmt.ite .divergent c m t f).wf .uniform) :
    WgStep env (.converged (.ite .divergent c m t f) kont) none (.converged .nop (.kMerge m :: kont)) := by
  have hno := Stmt.wf_ite_divergent_no_barrier hwf; exact .stepIteDivergent c m t f kont hno.1 hno.2
theorem WgSteps.trans {env : WorkgroupEnv} {s1 s2 s3 : WgState} {tr1 tr2 : List BarrierEvent}
    (h1 : WgSteps env s1 tr1 s2) (h2 : WgSteps env s2 tr2 s3) : WgSteps env s1 (tr1 ++ tr2) s3 := by
  induction h1 with
  | refl _ => exact h2
  | @cons _ _ _ ev _ hstep _ ih => cases ev <;> exact .cons hstep (ih h2)
private theorem bigstep_to_wgsteps_aux (fuel : Nat) :
    (∀ env s tr kont, s.wf .uniform → EnvUniformOn env s →
      evalTrace fuel env 0 s = some tr → WgSteps env (.converged s kont) tr (.converged .nop kont)) ∧
    (∀ env c m k iter body tr kont, body.wf .uniform →
      (∀ t1 t2 j, t1 < env.numThreads → t2 < env.numThreads →
        env.evalLoopCond t1 c j = env.evalLoopCond t2 c j) →
      EnvUniformOn env body → evalLoopTrace fuel env 0 c iter body = some tr →
      WgSteps env (.converged .nop (.kLoopCont c m k iter body :: kont)) tr (.converged .nop kont)) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ _ _ h => by simp [evalTrace] at h,
                   fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [evalLoopTrace] at h⟩
  | succ f ih =>
    constructor
    · intro env s tr kont hwf hu hev
      cases s with
      | nop => simp [evalTrace] at hev; subst hev; exact .refl _
      | comp opId => simp [evalTrace] at hev; subst hev; exact .cons (.stepComp opId kont) (.refl _)
      | barrier siteId kind =>
        simp [evalTrace] at hev; subst hev; exact .cons (.stepBarrier siteId kind kont) (.refl _)
      | seq s1 s2 =>
        simp [evalTrace] at hev
        cases h1 : evalTrace f env 0 s1 <;> cases h2 : evalTrace f env 0 s2 <;> simp [h1, h2] at hev; subst hev
        exact .cons (.stepSeq s1 s2 kont)
          (WgSteps.trans (ih.1 _ _ _ _ hwf.1 hu.1 h1) (.cons (.stepNopSeq s2 kont) (ih.1 _ _ _ _ hwf.2 hu.2 h2)))
      | ite u c m t fBranch =>
        cases u with
        | uniform =>
          simp [Stmt.wf, Uniformity.join] at hwf
          cases hc : env.evalIfCond 0 c <;> simp [evalTrace, hc] at hev
          · have htot := WgSteps.trans (ih.1 _ _ _ (.kMerge m :: kont) hwf.2 hu.2.2 hev) (.cons (.stepNopMerge m kont) (.refl _))
            simp at htot; exact .cons (.stepIteUniformFalse c m t fBranch kont hc) htot
          · have htot := WgSteps.trans (ih.1 _ _ _ (.kMerge m :: kont) hwf.1 hu.2.1 hev) (.cons (.stepNopMerge m kont) (.refl _))
            simp at htot; exact .cons (.stepIteUniformTrue c m t fBranch kont hc) htot
        | divergent =>
          have hno := Stmt.wf_ite_divergent_no_barrier hwf
          have hbf : (Stmt.ite .divergent c m t fBranch).hasBarrier = false := by simp [Stmt.hasBarrier, hno.1, hno.2]
          have etr := evalTrace_barrierFree_empty hbf hev; subst etr
          exact .cons (.stepIteDivergent c m t fBranch kont hno.1 hno.2) (.cons (.stepNopMerge m kont) (.refl _))
      | loop u c m k body =>
        cases u with
        | uniform =>
          simp [Stmt.wf, Uniformity.join] at hwf; simp [evalTrace] at hev
          cases f with
          | zero => simp [evalLoopTrace] at hev
          | succ f' =>
            cases hc : env.evalLoopCond 0 c 0 <;> simp [evalLoopTrace, hc] at hev
            · subst hev; exact .cons (.stepLoopUniformExit c m k body kont hc) (.cons (.stepNopMerge m kont) (.refl _))
            · cases hb : evalTrace f' env 0 body <;> cases hr : evalLoopTrace f' env 0 c 1 body <;>
                simp [hb, hr] at hev; subst hev
              exact .cons (.stepLoopUniformEnter c m k body kont hc)
                (WgSteps.trans (ih.1 _ _ _ _ hwf hu.2 (evalTrace_fuel_mono (Nat.le_succ f') hb))
                  (ih.2 _ _ _ _ _ _ _ _ hwf (hu.1 rfl) hu.2 (evalLoopTrace_fuel_mono (Nat.le_succ f') hr)))
        | divergent =>
          have hno := Stmt.wf_loop_divergent_no_barrier hwf
          have hbf : (Stmt.loop .divergent c m k body).hasBarrier = false := by simp [Stmt.hasBarrier, hno]
          have etr := evalTrace_barrierFree_empty hbf hev; subst etr
          exact .cons (.stepLoopDivergent c m k body kont hno) (.cons (.stepNopMerge m kont) (.refl _))
    · intro env c m k iter body tr kont hwf hcond hu hev
      cases hc : env.evalLoopCond 0 c iter <;> simp [evalLoopTrace, hc] at hev
      · subst hev; exact .cons (.stepNopLoopDone c m k iter body kont hc) (.cons (.stepNopMerge m kont) (.refl _))
      · cases hb : evalTrace f env 0 body <;> cases hr : evalLoopTrace f env 0 c (iter + 1) body <;>
          simp [hb, hr] at hev; subst hev
        exact .cons (.stepNopLoopNext c m k iter body kont hc)
          (WgSteps.trans (ih.1 _ _ _ _ hwf hu hb) (ih.2 _ _ _ _ _ _ _ _ hwf hcond hu hr))

/-- Big-step to small-step lockstep equivalence. -/
theorem bigstep_smallstep_lockstep_sound {fuel : Nat} {env : WorkgroupEnv}
    {tid : Nat} {s : Stmt} {tr : List BarrierEvent}
    (hwf : s.wf .uniform) (hu : EnvUniformOn env s) (htid : tid < env.numThreads)
    (hev : evalTrace fuel env tid s = some tr) (h0 : ∃ tr0, evalTrace fuel env 0 s = some tr0) :
    WgSteps env (.converged s []) tr .halted := by
  obtain ⟨tr0, hev0⟩ := h0
  have heq := evalTrace_uniform_lockstep hwf hu env.posThreads htid hev0 hev; subst heq
  have htot := WgSteps.trans ((bigstep_to_wgsteps_aux fuel).1 env s tr0 [] hwf hu hev0)
    (.cons .stepHalt (.refl _))
  simp at htot; exact htot

/-! === PART 6: PTX `bar.sync` ↔ SPIR-V `OpControlBarrier` TRANSLATION EQUIVALENCE === -/
def Stmt.translatePtxToSpirv (execScope memScope : Nat) : Stmt → Stmt
  | .nop => .nop | .comp opId => .comp opId
  | .barrier id k => .barrier id (k.toSpirv execScope memScope)
  | .seq s1 s2 => .seq (s1.translatePtxToSpirv execScope memScope) (s2.translatePtxToSpirv execScope memScope)
  | .ite u c m t f => .ite u c m (t.translatePtxToSpirv execScope memScope) (f.translatePtxToSpirv execScope memScope)
  | .loop u c m k body => .loop u c m k (body.translatePtxToSpirv execScope memScope)
theorem Stmt.translate_preserves_hasBarrier (es ms : Nat) (s : Stmt) :
    (s.translatePtxToSpirv es ms).hasBarrier = s.hasBarrier := by
  induction s with
  | nop | comp _ | barrier _ _ => rfl
  | seq _ _ ih1 ih2 => simp [Stmt.translatePtxToSpirv, Stmt.hasBarrier, ih1, ih2]
  | ite _ _ _ _ _ iht ihf => simp [Stmt.translatePtxToSpirv, Stmt.hasBarrier, iht, ihf]
  | loop _ _ _ _ _ ih => simp [Stmt.translatePtxToSpirv, Stmt.hasBarrier, ih]
theorem Stmt.translate_preserves_wf (es ms : Nat) (ctx : Uniformity) (s : Stmt) :
    (s.translatePtxToSpirv es ms).wf ctx ↔ s.wf ctx := by
  induction s generalizing ctx with
  | nop | comp _ | barrier _ _ => simp [Stmt.translatePtxToSpirv, Stmt.wf]
  | seq _ _ ih1 ih2 => simp [Stmt.translatePtxToSpirv, Stmt.wf, ih1, ih2]
  | ite _ _ _ _ _ iht ihf => simp [Stmt.translatePtxToSpirv, Stmt.wf, iht, ihf]
  | loop _ _ _ _ _ ih => simp [Stmt.translatePtxToSpirv, Stmt.wf, ih]
theorem Stmt.translate_preserves_envUniform (es ms : Nat) (env : WorkgroupEnv) (s : Stmt) :
    EnvUniformOn env (s.translatePtxToSpirv es ms) ↔ EnvUniformOn env s := by
  induction s with
  | nop | comp _ | barrier _ _ => simp [Stmt.translatePtxToSpirv, EnvUniformOn]
  | seq _ _ ih1 ih2 => simp [Stmt.translatePtxToSpirv, EnvUniformOn, ih1, ih2]
  | ite _ _ _ _ _ iht ihf => simp [Stmt.translatePtxToSpirv, EnvUniformOn, iht, ihf]
  | loop _ _ _ _ _ ih => simp [Stmt.translatePtxToSpirv, EnvUniformOn, ih]
private theorem translate_evalTrace_hom_aux (es ms fuel : Nat) :
    (∀ env tid s, evalTrace fuel env tid (s.translatePtxToSpirv es ms) =
      (evalTrace fuel env tid s).map (List.map (BarrierEvent.toSpirv es ms))) ∧
    (∀ env tid c iter body, evalLoopTrace fuel env tid c iter (body.translatePtxToSpirv es ms) =
      (evalLoopTrace fuel env tid c iter body).map (List.map (BarrierEvent.toSpirv es ms))) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | succ f ih =>
    constructor
    · intro env tid s
      cases s with
      | nop | comp _ | barrier _ _ => rfl
      | seq s1 s2 =>
        simp [Stmt.translatePtxToSpirv, evalTrace, ih.1]
        cases evalTrace f env tid s1 <;> cases evalTrace f env tid s2 <;> simp [List.map_append]
      | ite _ _ _ _ _ => simp [Stmt.translatePtxToSpirv, evalTrace]; split <;> exact ih.1 _ _ _
      | loop _ _ _ _ _ => simp [Stmt.translatePtxToSpirv, evalTrace]; exact ih.2 _ _ _ _ _
    · intro env tid c iter body
      simp [evalLoopTrace]
      split
      · rw [ih.1, ih.2]
        cases evalTrace f env tid body <;> cases evalLoopTrace f env tid c (iter + 1) body <;> simp [List.map_append]
      · rfl
theorem translate_evalTrace_homomorphism (es ms fuel : Nat) (env : WorkgroupEnv) (tid : Nat) (s : Stmt) :
    evalTrace fuel env tid (s.translatePtxToSpirv es ms) =
    (evalTrace fuel env tid s).map (List.map (BarrierEvent.toSpirv es ms)) :=
  (translate_evalTrace_hom_aux es ms fuel).1 env tid s
theorem translate_preserves_lockstep_convergence {es ms f1 f2 : Nat} {env : WorkgroupEnv}
    {t1 t2 : Nat} {s : Stmt} {tr1 tr2 : List BarrierEvent}
    (hwf : s.wf .uniform) (hu : EnvUniformOn env s)
    (ht1 : t1 < env.numThreads) (ht2 : t2 < env.numThreads)
    (h1 : evalTrace f1 env t1 (s.translatePtxToSpirv es ms) = some tr1)
    (h2 : evalTrace f2 env t2 (s.translatePtxToSpirv es ms) = some tr2) : tr1 = tr2 :=
  evalTrace_uniform_lockstep ((Stmt.translate_preserves_wf es ms .uniform s).2 hwf)
    ((Stmt.translate_preserves_envUniform es ms env s).2 hu) ht1 ht2 h1 h2

/-! === PART 7: CONCRETE POSITIVE & NEGATIVE KERNEL WITNESSES === -/
def tiledReductionKernel : Stmt :=
  .loop .uniform 0 10 11 (.seq (.ite .divergent 1 12 (.comp 100) .nop) (.barrier 0 (.ptxBarSync 0)))
theorem tiledReductionKernel_wf : tiledReductionKernel.wf .uniform := by
  have hchk : tiledReductionKernel.checkWf .uniform = true := by decide
  exact (Stmt.checkWf_iff_wf .uniform tiledReductionKernel).1 hchk
theorem tiledReductionKernel_converges {f1 f2 : Nat} {env : WorkgroupEnv}
    {t1 t2 : Nat} {tr1 tr2 : List BarrierEvent} (hu : EnvUniformOn env tiledReductionKernel)
    (ht1 : t1 < env.numThreads) (ht2 : t2 < env.numThreads)
    (h1 : evalTrace f1 env t1 tiledReductionKernel = some tr1)
    (h2 : evalTrace f2 env t2 tiledReductionKernel = some tr2) : tr1 = tr2 :=
  evalTrace_uniform_lockstep tiledReductionKernel_wf hu ht1 ht2 h1 h2
def buggyDivergentBarrierKernel : Stmt :=
  .ite .divergent 0 20 (.barrier 0 (.ptxBarSync 0)) .nop
theorem buggyDivergentBarrierKernel_not_wf : ¬ buggyDivergentBarrierKernel.wf .uniform := by
  intro hwf
  have hchk := (Stmt.checkWf_iff_wf .uniform buggyDivergentBarrierKernel).2 hwf
  simp [buggyDivergentBarrierKernel, Stmt.checkWf, Uniformity.join] at hchk
theorem buggyDivergentBarrierKernel_deadlock_witness :
    ∃ (env : WorkgroupEnv) (tr0 tr1 : List BarrierEvent),
      0 < env.numThreads ∧ 1 < env.numThreads ∧
      evalTrace 3 env 0 buggyDivergentBarrierKernel = some tr0 ∧
      evalTrace 3 env 1 buggyDivergentBarrierKernel = some tr1 ∧ tr0 ≠ tr1 := by
  let env : WorkgroupEnv :=
    { numThreads := 2, posThreads := by omega
      evalIfCond := fun tid _ => decide (tid = 0), evalLoopCond := fun _ _ _ => false }
  refine ⟨env, [⟨0, .ptxBarSync 0⟩], [], by simp [env], by simp [env], ?_, ?_, ?_⟩
  · simp [env, buggyDivergentBarrierKernel, evalTrace]
  · simp [env, buggyDivergentBarrierKernel, evalTrace]
  · intro h; cases h

end ZedVerify.GpuPtxSpirvStructuredBarrierConvergeSound
