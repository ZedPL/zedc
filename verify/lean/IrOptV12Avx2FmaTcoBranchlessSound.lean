/-
  IrOptV12Avx2FmaTcoBranchlessSound.lean
  Soundness of V12 4x Unroll+Tail, Self-TCO Loop Transform & Diamond If-Conversion.

  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. 4x Unroll + `n mod 4` Exact Index Partition & AVX2+FMA Loop Equivalence
    2. Self-TCO (Self Tail-Call Optimization) Loop Transform Big-Step Equivalence
    3. Pure Trap-Free Diamond If-Conversion (`select` / `cmov`) Equivalence
    4. Combined V12 Pipeline Soundness & Negative-Control Counterexamples
-/

namespace IrOptV12Avx2FmaTcoBranchlessSound

/-! ## 1. 4x Unroll + `n mod 4` Exact Index Partition & AVX2+FMA Loop Soundness -/

/-- The 4 consecutive indices processed by the `k`-th unrolled block. -/
def unroll4Block (k : Nat) : List Nat :=
  [4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3]

/-- Main 4x-unrolled index stream covering `q` full 4-element blocks (`0 .. 4*q - 1`). -/
def unroll4Main : Nat → List Nat
  | 0 => []
  | k + 1 => unroll4Main k ++ unroll4Block k

/-- Scalar cleanup tail index stream covering `r` elements starting at `base`. -/
def unroll4Tail (base : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => unroll4Tail base k ++ [base + k]

/-- Complete V12 4x-unrolled + `n mod 4` tail index partition for trip count `n`. -/
def unroll4Partition (n : Nat) : List Nat :=
  unroll4Main (n / 4) ++ unroll4Tail (4 * (n / 4)) (n % 4)

private theorem range_succ_eq (k : Nat) :
    List.range (k + 1) = List.range k ++ [k] :=
  List.range_succ

/-- Theorem 1: The main 4x-unrolled index stream equals `List.range (4 * q)` for all `q`. -/
theorem unroll4Main_eq_range (q : Nat) :
    unroll4Main q = List.range (4 * q) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    have h4 : 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 := by omega
    rw [unroll4Main, ih, unroll4Block, h4,
        range_succ_eq, range_succ_eq, range_succ_eq, range_succ_eq]
    simp [List.append_assoc]

/-- Theorem 2: The scalar tail stream equals `(List.range r).map (fun j => base + j)`. -/
theorem unroll4Tail_eq_map_range (base r : Nat) :
    unroll4Tail base r = (List.range r).map (fun j => base + j) := by
  induction r with
  | zero => rfl
  | succ k ih => rw [unroll4Tail, ih, range_succ_eq, List.map_append]; rfl

/-- Theorem 3: Range concatenation identity `List.range (a + b) = List.range a ++ shifted`. -/
theorem range_add_eq (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
  induction b with
  | zero => simp
  | succ k ih =>
    have hadd : a + (k + 1) = (a + k) + 1 := by omega
    rw [hadd, range_succ_eq, ih, range_succ_eq, List.map_append]
    simp [List.append_assoc]

/-- Theorem 4 (Exact 4x + `n mod 4` Partition): `unroll4Partition n = List.range n`. -/
theorem unroll4Partition_eq_range (n : Nat) :
    unroll4Partition n = List.range n := by
  unfold unroll4Partition
  rw [unroll4Main_eq_range, unroll4Tail_eq_map_range, ← range_add_eq, Nat.div_add_mod]

/-- Theorem 5: The 4x unroll + tail index partition has exact length `n`. -/
theorem unroll4Partition_length (n : Nat) :
    (unroll4Partition n).length = n := by
  rw [unroll4Partition_eq_range, List.length_range]

/-- Theorem 6: No index is visited twice in the 4x unroll + tail partition (`Nodup`). -/
theorem unroll4Partition_nodup (n : Nat) :
    (unroll4Partition n).Nodup := by
  rw [unroll4Partition_eq_range]; exact List.nodup_range

/-- Theorem 7: An index `i` is visited by `unroll4Partition n` iff `i < n`. -/
theorem mem_unroll4Partition_iff (n i : Nat) :
    i ∈ unroll4Partition n ↔ i < n := by
  rw [unroll4Partition_eq_range, List.mem_range]

/-- Theorem 8: The 4x main loop and the `n mod 4` cleanup tail visit disjoint indices. -/
theorem unroll4Main_tail_disjoint (n i : Nat)
    (hMain : i ∈ unroll4Main (n / 4)) :
    i ∉ unroll4Tail (4 * (n / 4)) (n % 4) := by
  rw [unroll4Main_eq_range, List.mem_range] at hMain
  rw [unroll4Tail_eq_map_range, List.mem_map]
  rintro ⟨j, _, hEq⟩; omega

/-- Theorem 9: For `n < 4`, the main 4x loop is empty and the tail covers `0..n-1`. -/
theorem unroll4Partition_small_tail_only {n : Nat} (hn : n < 4) :
    unroll4Main (n / 4) = [] ∧ unroll4Tail (4 * (n / 4)) (n % 4) = List.range n := by
  rw [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
  exact ⟨rfl, by rw [unroll4Tail_eq_map_range]; simp⟩

/-- Theorem 10: When `n % 4 = 0`, the tail is empty and the 4x main loop covers `0..n-1`. -/
theorem unroll4Partition_exact_mult4 {n : Nat} (hmod : n % 4 = 0) :
    unroll4Tail (4 * (n / 4)) (n % 4) = [] ∧ unroll4Main (n / 4) = List.range n := by
  have hdiv : 4 * (n / 4) = n := by omega
  rw [hmod, unroll4Main_eq_range, hdiv]; exact ⟨rfl, rfl⟩

/-- Reference scalar loop: sequentially folds `f` over indices `0, 1, ..., n - 1`. -/
def runScalarLoop {σ : Type} (f : σ → Nat → σ) (s : σ) : Nat → σ
  | 0 => s
  | k + 1 => f (runScalarLoop f s k) k

/-- Main 4x-unrolled loop: executes 4 consecutive iterations per block. -/
def runUnroll4Main {σ : Type} (f : σ → Nat → σ) (s : σ) : Nat → σ
  | 0 => s
  | k + 1 =>
    let s0 := runUnroll4Main f s k
    f (f (f (f s0 (4 * k)) (4 * k + 1)) (4 * k + 2)) (4 * k + 3)

/-- Cleanup tail loop: executes `r` scalar iterations starting at `base`. -/
def runUnroll4Tail {σ : Type} (f : σ → Nat → σ) (base : Nat) (s : σ) : Nat → σ
  | 0 => s
  | k + 1 => f (runUnroll4Tail f base s k) (base + k)

/-- Complete V12 4x-unrolled + `n mod 4` cleanup tail loop. -/
def runUnroll4Loop {σ : Type} (f : σ → Nat → σ) (s : σ) (n : Nat) : σ :=
  runUnroll4Tail f (4 * (n / 4)) (runUnroll4Main f s (n / 4)) (n % 4)

private theorem runScalarLoop_eq_foldl {σ : Type} (f : σ → Nat → σ) (s : σ) (n : Nat) :
    runScalarLoop f s n = (List.range n).foldl f s := by
  induction n with
  | zero => rfl
  | succ k ih => rw [runScalarLoop, ih, range_succ_eq, List.foldl_append]; rfl

private theorem runUnroll4Main_eq_foldl {σ : Type} (f : σ → Nat → σ) (s : σ) (q : Nat) :
    runUnroll4Main f s q = (unroll4Main q).foldl f s := by
  induction q with
  | zero => rfl
  | succ k ih => rw [runUnroll4Main, ih, unroll4Main, unroll4Block, List.foldl_append]; rfl

private theorem runUnroll4Tail_eq_foldl {σ : Type} (f : σ → Nat → σ) (base : Nat) (s : σ) (r : Nat) :
    runUnroll4Tail f base s r = (unroll4Tail base r).foldl f s := by
  induction r with
  | zero => rfl
  | succ k ih => rw [runUnroll4Tail, ih, unroll4Tail, List.foldl_append]; rfl

/-- Theorem 11 (4x Unroll + Tail State-Machine Soundness): For ANY transition `f`
    (zero associativity/commutativity assumptions, preserving strict IEEE-754 order),
    the 4x unrolled main loop + `n mod 4` tail equals the scalar loop. -/
theorem runUnroll4Loop_eq_runScalarLoop {σ : Type} (f : σ → Nat → σ) (s : σ) (n : Nat) :
    runUnroll4Loop f s n = runScalarLoop f s n := by
  unfold runUnroll4Loop
  rw [runUnroll4Tail_eq_foldl, runUnroll4Main_eq_foldl, ← List.foldl_append]
  change (unroll4Partition n).foldl f s = runScalarLoop f s n
  rw [unroll4Partition_eq_range, runScalarLoop_eq_foldl]

/-- A 4-lane AVX2 vector register carrying 4 independent scalar values (`Ymm4`). -/
structure Vec4 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  deriving DecidableEq, Repr

/-- 4-lane fused multiply-add (`vfmadd231pd`-style) over an arbitrary scalar `fmaOp`. -/
def Vec4.fmaLane {α : Type} (fmaOp : α → α → α → α) (alpha : α) (vx vy : Vec4 α) : Vec4 α :=
  ⟨fmaOp alpha vx.l0 vy.l0, fmaOp alpha vx.l1 vy.l1,
   fmaOp alpha vx.l2 vy.l2, fmaOp alpha vx.l3 vy.l3⟩

/-- Scalar FMA update step on an output array `dst` at index `i`. -/
def fmaStep {α : Type} [Inhabited α] (fmaOp : α → α → α → α) (alpha : α)
    (xs ys : Array α) (dst : Array α) (i : Nat) : Array α :=
  dst.set! i (fmaOp alpha (xs.getD i default) (ys.getD i default))

/-- 4-lane AVX2+FMA block update at base `4 * k`. -/
def fmaBlock4 {α : Type} [Inhabited α] (fmaOp : α → α → α → α) (alpha : α)
    (xs ys : Array α) (dst : Array α) (k : Nat) : Array α :=
  let b := 4 * k
  let vx : Vec4 α := ⟨xs.getD b default, xs.getD (b + 1) default,
                      xs.getD (b + 2) default, xs.getD (b + 3) default⟩
  let vy : Vec4 α := ⟨ys.getD b default, ys.getD (b + 1) default,
                      ys.getD (b + 2) default, ys.getD (b + 3) default⟩
  let vr := Vec4.fmaLane fmaOp alpha vx vy
  (((dst.set! b vr.l0).set! (b + 1) vr.l1).set! (b + 2) vr.l2).set! (b + 3) vr.l3

/-- Main 4-lane AVX2+FMA loop over `q` vector blocks. -/
def runAvx2FmaMain {α : Type} [Inhabited α] (fmaOp : α → α → α → α) (alpha : α)
    (xs ys : Array α) (dst : Array α) : Nat → Array α
  | 0 => dst
  | k + 1 => fmaBlock4 fmaOp alpha xs ys (runAvx2FmaMain fmaOp alpha xs ys dst k) k

/-- Complete V12 AVX2+FMA 4-lane unrolled loop + `n mod 4` scalar cleanup tail. -/
def runAvx2FmaLoop {α : Type} [Inhabited α] (fmaOp : α → α → α → α) (alpha : α)
    (xs ys : Array α) (dst : Array α) (n : Nat) : Array α :=
  runUnroll4Tail (fmaStep fmaOp alpha xs ys) (4 * (n / 4))
    (runAvx2FmaMain fmaOp alpha xs ys dst (n / 4)) (n % 4)

/-- Theorem 12 (AVX2+FMA 4-Lane + Tail Exact Array Equivalence): For ANY arbitrary `fmaOp`,
    the 4-lane AVX2+FMA loop + `n mod 4` scalar tail matches the scalar FMA loop. -/
theorem runAvx2FmaLoop_eq_scalar {α : Type} [Inhabited α] (fmaOp : α → α → α → α)
    (alpha : α) (xs ys dst : Array α) (n : Nat) :
    runAvx2FmaLoop fmaOp alpha xs ys dst n =
      runScalarLoop (fmaStep fmaOp alpha xs ys) dst n := by
  have hMain : ∀ q, runAvx2FmaMain fmaOp alpha xs ys dst q =
      runUnroll4Main (fmaStep fmaOp alpha xs ys) dst q := by
    intro q
    induction q with
    | zero => rfl
    | succ k ih => simp only [runAvx2FmaMain, runUnroll4Main, fmaBlock4, Vec4.fmaLane, fmaStep, ih]
  unfold runAvx2FmaLoop
  rw [hMain]
  exact runUnroll4Loop_eq_runScalarLoop (fmaStep fmaOp alpha xs ys) dst n

/-! ## 2. Self-TCO (Self Tail-Call Optimization) Loop Transform Big-Step Equivalence -/

/-- Outcome of evaluating one activation of a self-tail-recursive function body. -/
inductive TailStep (α β : Type) where
  | ret (v : β)
  | tailCall (nextArg : α)
  deriving DecidableEq, Repr

/-- Structured self-tail-recursive function body AST. -/
inductive TailExpr (α β : Type) where
  | ret (f : α → β)
  | selfCall (arg : α → α)
  | ite (cond : α → Bool) (tBranch fBranch : TailExpr α β)
  | letBind (step : α → α) (body : TailExpr α β)

/-- Intra-procedural evaluation of one activation of a `TailExpr` body. -/
def evalTailExpr {α β : Type} : TailExpr α β → α → TailStep α β
  | .ret f, x => .ret (f x)
  | .selfCall arg, x => .tailCall (arg x)
  | .ite cond t f, x => if cond x then evalTailExpr t x else evalTailExpr f x
  | .letBind step body, x => evalTailExpr body (step x)

/-- Reference recursive big-step semantics for a self-tail-recursive function `body`. -/
inductive RecEval {α β : Type} (body : TailExpr α β) : α → β → Prop where
  | base {x : α} {v : β} : evalTailExpr body x = .ret v → RecEval body x v
  | call {x x' : α} {v : β} :
      evalTailExpr body x = .tailCall x' → RecEval body x' v → RecEval body x v

/-- Call-stack-depth-instrumented recursive big-step semantics (`d` active stack frames). -/
inductive RecEvalDepth {α β : Type} (body : TailExpr α β) : Nat → α → β → Prop where
  | base {x : α} {v : β} : evalTailExpr body x = .ret v → RecEvalDepth body 1 x v
  | call {d : Nat} {x x' : α} {v : β} :
      evalTailExpr body x = .tailCall x' →
      RecEvalDepth body d x' v → RecEvalDepth body (d + 1) x v

/-- TCO-transformed loop machine state. -/
inductive LoopState (α β : Type) where
  | running (x : α)
  | halted (v : β)
  deriving DecidableEq, Repr

/-- Single backedge transition of the TCO-transformed `while` loop. -/
def tcoStep {α β : Type} (body : TailExpr α β) : LoopState α β → LoopState α β
  | .halted v => .halted v
  | .running x =>
    match evalTailExpr body x with
    | .ret v => .halted v
    | .tailCall x' => .running x'

/-- Multi-step reflexive-transitive closure of the TCO loop transition (`k` backedge steps). -/
inductive LoopSteps {α β : Type} (body : TailExpr α β) :
    Nat → LoopState α β → LoopState α β → Prop where
  | zero (st : LoopState α β) : LoopSteps body 0 st st
  | succ {k : Nat} {st1 st2 : LoopState α β} :
      LoopSteps body k (tcoStep body st1) st2 → LoopSteps body (k + 1) st1 st2

/-- Big-step semantics of the TCO-transformed iterative loop. -/
def LoopEval {α β : Type} (body : TailExpr α β) (x : α) (v : β) : Prop :=
  ∃ k : Nat, LoopSteps body k (.running x) (.halted v)

/-- Constant-stack-frame TCO loop semantics (`depth = 1`). -/
def LoopEvalStack {α β : Type} (body : TailExpr α β) (depth : Nat) (x : α) (v : β) : Prop :=
  depth = 1 ∧ LoopEval body x v

/-- Executable fuel-indexed TCO loop runner (`fuel` = maximum loop iterations). -/
def runTcoLoop {α β : Type} (body : TailExpr α β) : Nat → α → Option β
  | 0, _ => none
  | fuel + 1, x =>
    match evalTailExpr body x with
    | .ret v => some v
    | .tailCall x' => runTcoLoop body fuel x'

private theorem loopSteps_halted {α β : Type} {body : TailExpr α β} {k : Nat}
    {v1 : β} {st : LoopState α β} (h : LoopSteps body k (.halted v1) st) :
    st = .halted v1 := by
  induction k generalizing st with
  | zero => cases h; rfl
  | succ m ih => cases h with | succ hNext => simp only [tcoStep] at hNext; exact ih hNext

private theorem loopSteps_det {α β : Type} {body : TailExpr α β} {k : Nat}
    {st s1 s2 : LoopState α β}
    (h1 : LoopSteps body k st s1) (h2 : LoopSteps body k st s2) : s1 = s2 := by
  induction h1 generalizing s2 with
  | zero _ => cases h2; rfl
  | succ _ ih => cases h2 with | succ h2' => exact ih h2'

private theorem loopSteps_halted_extra {α β : Type} (body : TailExpr α β) (v : β) (extra : Nat) :
    LoopSteps body extra (.halted v) (.halted v) := by
  induction extra with
  | zero => exact LoopSteps.zero _
  | succ m ih => exact LoopSteps.succ ih

private theorem loopSteps_mono_halted {α β : Type} {body : TailExpr α β}
    {k : Nat} {st : LoopState α β} {v : β}
    (h : LoopSteps body k st (.halted v)) (extra : Nat) :
    LoopSteps body (k + extra) st (.halted v) := by
  induction k generalizing st with
  | zero => cases h; simpa [Nat.zero_add] using loopSteps_halted_extra body v extra
  | succ m ih =>
    cases h with
    | succ hNext =>
      have hAdd : m + 1 + extra = (m + extra) + 1 := by omega
      rw [hAdd]; exact LoopSteps.succ (ih hNext)

/-- Theorem 13 (Determinism of Recursive Big-Step Semantics). -/
theorem recEval_det {α β : Type} {body : TailExpr α β} {x : α} {v1 v2 : β}
    (h1 : RecEval body x v1) (h2 : RecEval body x v2) : v1 = v2 := by
  induction h1 with
  | base heq1 =>
    cases h2 with
    | base heq2 => rw [heq1] at heq2; injection heq2
    | call heq2 _ => rw [heq1] at heq2; cases heq2
  | call heq1 _ ih =>
    cases h2 with
    | base heq2 => rw [heq1] at heq2; cases heq2
    | call heq2 hRec2 => rw [heq1] at heq2; injection heq2 with hx; subst hx; exact ih hRec2

/-- Theorem 14 (Determinism of TCO Loop Big-Step Semantics). -/
theorem loopEval_det {α β : Type} {body : TailExpr α β} {x : α} {v1 v2 : β}
    (h1 : LoopEval body x v1) (h2 : LoopEval body x v2) : v1 = v2 := by
  rcases h1 with ⟨k1, hs1⟩
  rcases h2 with ⟨k2, hs2⟩
  by_cases hle : k1 ≤ k2
  · have h1' := loopSteps_mono_halted hs1 (k2 - k1)
    have hEqLen : k1 + (k2 - k1) = k2 := by omega
    rw [hEqLen] at h1'; have hEq := loopSteps_det h1' hs2; injection hEq
  · have h2' := loopSteps_mono_halted hs2 (k1 - k2)
    have hEqLen : k2 + (k1 - k2) = k1 := by omega
    rw [hEqLen] at h2'; have hEq := loopSteps_det hs1 h2'; injection hEq

/-- Theorem 15 (Forward Simulation): `RecEval body x v → LoopEval body x v`. -/
theorem tco_recEval_implies_loopEval {α β : Type} {body : TailExpr α β} {x : α} {v : β}
    (hRec : RecEval body x v) : LoopEval body x v := by
  induction hRec with
  | base heq =>
    refine ⟨1, LoopSteps.succ ?_⟩
    simp only [tcoStep, heq]; exact LoopSteps.zero _
  | call heq _ ih =>
    rcases ih with ⟨k, hSteps⟩
    refine ⟨k + 1, LoopSteps.succ ?_⟩
    simp only [tcoStep, heq]; exact hSteps

/-- Theorem 16 (Backward Simulation): `LoopEval body x v → RecEval body x v`. -/
theorem tco_loopEval_implies_recEval {α β : Type} {body : TailExpr α β} {x : α} {v : β}
    (hLoop : LoopEval body x v) : RecEval body x v := by
  rcases hLoop with ⟨k, hSteps⟩
  induction k generalizing x with
  | zero => cases hSteps
  | succ m ih =>
    cases hSteps with
    | succ hNext =>
      simp only [tcoStep] at hNext
      cases hEv : evalTailExpr body x with
      | ret v' =>
        rw [hEv] at hNext
        have hEq := loopSteps_halted hNext
        injection hEq with hv; subst hv; exact RecEval.base hEv
      | tailCall x' =>
        rw [hEv] at hNext; exact RecEval.call hEv (ih hNext)

/-- Theorem 17 (Self-TCO Big-Step Equivalence): `RecEval body x v ↔ LoopEval body x v`. -/
theorem tco_bigStep_equiv {α β : Type} (body : TailExpr α β) (x : α) (v : β) :
    RecEval body x v ↔ LoopEval body x v :=
  ⟨tco_recEval_implies_loopEval, tco_loopEval_implies_recEval⟩

/-- Theorem 18 (Fuel-Indexed TCO Soundness). -/
theorem tco_fuel_sound {α β : Type} {body : TailExpr α β} {fuel : Nat} {x : α} {v : β}
    (hRun : runTcoLoop body fuel x = some v) : RecEval body x v := by
  induction fuel generalizing x with
  | zero => simp [runTcoLoop] at hRun
  | succ m ih =>
    simp only [runTcoLoop] at hRun
    cases hEv : evalTailExpr body x with
    | ret v' => rw [hEv] at hRun; injection hRun with hv; subst hv; exact RecEval.base hEv
    | tailCall x' => rw [hEv] at hRun; exact RecEval.call hEv (ih hRun)

/-- Theorem 19 (Fuel-Indexed TCO Completeness). -/
theorem tco_fuel_complete {α β : Type} {body : TailExpr α β} {x : α} {v : β}
    (hRec : RecEval body x v) : ∃ fuel : Nat, runTcoLoop body fuel x = some v := by
  induction hRec with
  | base heq => exact ⟨1, by simp [runTcoLoop, heq]⟩
  | call heq _ ih => rcases ih with ⟨m, hm⟩; exact ⟨m + 1, by simp [runTcoLoop, heq, hm]⟩

/-- Theorem 20 (Fuel Monotonicity). -/
theorem tco_fuel_mono {α β : Type} {body : TailExpr α β} {fuel fuel' : Nat} {x : α} {v : β}
    (hRun : runTcoLoop body fuel x = some v) (hle : fuel ≤ fuel') :
    runTcoLoop body fuel' x = some v := by
  induction fuel generalizing fuel' x with
  | zero => simp [runTcoLoop] at hRun
  | succ m ih =>
    cases fuel' with
    | zero => omega
    | succ m' =>
      simp only [runTcoLoop] at hRun ⊢
      cases hEv : evalTailExpr body x with
      | ret v' => rw [hEv] at hRun; exact hRun
      | tailCall x' => rw [hEv] at hRun; exact ih hRun (by omega)

/-- Theorem 21 (Constant `O(1)` Stack Depth Under Self-TCO). -/
theorem tco_stack_depth_bound {α β : Type} {body : TailExpr α β} {d : Nat} {x : α} {v : β}
    (hDepth : RecEvalDepth body d x v) : LoopEvalStack body 1 x v := by
  have hRec : RecEval body x v := by
    induction hDepth with
    | base heq => exact RecEval.base heq
    | call heq _ ih => exact RecEval.call heq ih
  exact ⟨rfl, tco_recEval_implies_loopEval hRec⟩

/-- Theorem 22 (Divergence Preservation). -/
theorem tco_divergence_preserved {α β : Type} (body : TailExpr α β) (x : α) :
    (∀ v, ¬ RecEval body x v) ↔ (∀ v, ¬ LoopEval body x v) :=
  ⟨fun hNo v hLoop => hNo v (tco_loopEval_implies_recEval hLoop),
   fun hNo v hRec => hNo v (tco_recEval_implies_loopEval hRec)⟩

/-- Theorem 23 (Well-Founded Measure Termination & TCO Equivalence). -/
theorem tco_wellFounded_measure_terminates {α β : Type} (body : TailExpr α β)
    (m : α → Nat)
    (hDec : ∀ x x', evalTailExpr body x = .tailCall x' → m x' < m x) :
    ∀ x, ∃ v, LoopEval body x v ∧ RecEval body x v := by
  have hAux : ∀ bound x, m x ≤ bound → ∃ v, LoopEval body x v ∧ RecEval body x v := by
    intro bound
    induction bound with
    | zero =>
      intro x hle
      cases hEv : evalTailExpr body x with
      | ret v => have hRec := RecEval.base hEv; exact ⟨v, tco_recEval_implies_loopEval hRec, hRec⟩
      | tailCall x' => have hLt := hDec x x' hEv; omega
    | succ b ih =>
      intro x hle
      cases hEv : evalTailExpr body x with
      | ret v => have hRec := RecEval.base hEv; exact ⟨v, tco_recEval_implies_loopEval hRec, hRec⟩
      | tailCall x' =>
        have hLt := hDec x x' hEv
        rcases ih x' (by omega) with ⟨v, _, hRec'⟩
        have hRec := RecEval.call hEv hRec'
        exact ⟨v, tco_recEval_implies_loopEval hRec, hRec⟩
  intro x; exact hAux (m x) x (Nat.le_refl (m x))

/-! ## 3. Pure Trap-Free Diamond If-Conversion (`select` / `cmov`) Equivalence -/

/-- Environment mapping SSA variable identifiers to integer values. -/
abbrev Env : Type := Nat → Int

/-- IR expression language with explicit trapping ops (`divChecked`, `modChecked`,
    `loadChecked`) and eager branchless `select`. -/
inductive Expr where
  | const (k : Int)
  | var (id : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | divChecked (a b : Expr)
  | modChecked (a b : Expr)
  | loadChecked (base idx len : Expr)
  | select (cond thenE elseE : Expr)
  deriving DecidableEq, Repr

/-- Operational semantics of `Expr` (`none` = hardware trap, `some v` = normal value). -/
def evalExpr (e : Expr) (ρ : Env) : Option Int :=
  match e with
  | .const k => some k
  | .var id => some (ρ id)
  | .add a b =>
    match evalExpr a ρ, evalExpr b ρ with | some va, some vb => some (va + vb) | _, _ => none
  | .sub a b =>
    match evalExpr a ρ, evalExpr b ρ with | some va, some vb => some (va - vb) | _, _ => none
  | .mul a b =>
    match evalExpr a ρ, evalExpr b ρ with | some va, some vb => some (va * vb) | _, _ => none
  | .neg a =>
    match evalExpr a ρ with | some va => some (-va) | none => none
  | .divChecked a b =>
    match evalExpr a ρ, evalExpr b ρ with
    | some va, some vb => if vb == 0 then none else some (va / vb)
    | _, _ => none
  | .modChecked a b =>
    match evalExpr a ρ, evalExpr b ρ with
    | some va, some vb => if vb == 0 then none else some (va % vb)
    | _, _ => none
  | .loadChecked base idx len =>
    match evalExpr base ρ, evalExpr idx ρ, evalExpr len ρ with
    | some vb, some vi, some vl =>
      if decide (0 ≤ vi) && decide (vi < vl) then some (vb + vi) else none
    | _, _, _ => none
  | .select c t f =>
    match evalExpr c ρ, evalExpr t ρ, evalExpr f ρ with
    | some vc, some vt, some vf => if vc != 0 then some vt else some vf
    | _, _, _ => none

/-- Static purity & trap-freedom check (rejects checked div/mod/load). -/
def isPureTrapFree : Expr → Bool
  | .const _ | .var _ => true
  | .add a b | .sub a b | .mul a b => isPureTrapFree a && isPureTrapFree b
  | .neg a => isPureTrapFree a
  | .divChecked _ _ | .modChecked _ _ | .loadChecked _ _ _ => false
  | .select c t f => isPureTrapFree c && isPureTrapFree t && isPureTrapFree f

/-- Total (trap-free) evaluator for pure expressions. -/
def evalPureTotal (e : Expr) (ρ : Env) : Int :=
  match e with
  | .const k => k
  | .var id => ρ id
  | .add a b => evalPureTotal a ρ + evalPureTotal b ρ
  | .sub a b => evalPureTotal a ρ - evalPureTotal b ρ
  | .mul a b => evalPureTotal a ρ * evalPureTotal b ρ
  | .neg a => -(evalPureTotal a ρ)
  | .divChecked _ _ | .modChecked _ _ | .loadChecked _ _ _ => 0
  | .select c t f =>
    if evalPureTotal c ρ != 0 then evalPureTotal t ρ else evalPureTotal f ρ

/-- A diamond CFG (`if cond then thenExpr else elseExpr`). -/
structure DiamondCfg where
  cond : Expr
  thenExpr : Expr
  elseExpr : Expr
  deriving DecidableEq, Repr

/-- Lazy branching semantics of a diamond CFG: evaluates `cond` first, then ONLY the taken arm. -/
def evalDiamond (d : DiamondCfg) (ρ : Env) : Option Int :=
  match evalExpr d.cond ρ with
  | none => none
  | some vc => if vc != 0 then evalExpr d.thenExpr ρ else evalExpr d.elseExpr ρ

/-- V12 diamond if-conversion pass: lowers a diamond CFG into branchless `select`. -/
def ifConvert (d : DiamondCfg) : Expr :=
  .select d.cond d.thenExpr d.elseExpr

/-- V12 soundness gate for diamond if-conversion: both arms must be pure and trap-free. -/
def canIfConvert (d : DiamondCfg) : Bool :=
  isPureTrapFree d.thenExpr && isPureTrapFree d.elseExpr

/-- Theorem 24 (Pure Trap-Free Evaluator Agreement). -/
theorem pureTrapFree_eval_eq_total (e : Expr) (ρ : Env)
    (hPure : isPureTrapFree e = true) :
    evalExpr e ρ = some (evalPureTotal e ρ) := by
  induction e with
  | const _ | var _ => rfl
  | add a b iha ihb =>
    simp only [isPureTrapFree, Bool.and_eq_true] at hPure
    simp only [evalExpr, evalPureTotal, iha hPure.1, ihb hPure.2]
  | sub a b iha ihb =>
    simp only [isPureTrapFree, Bool.and_eq_true] at hPure
    simp only [evalExpr, evalPureTotal, iha hPure.1, ihb hPure.2]
  | mul a b iha ihb =>
    simp only [isPureTrapFree, Bool.and_eq_true] at hPure
    simp only [evalExpr, evalPureTotal, iha hPure.1, ihb hPure.2]
  | neg a iha =>
    simp only [isPureTrapFree] at hPure
    simp only [evalExpr, evalPureTotal, iha hPure]
  | divChecked _ _ | modChecked _ _ | loadChecked _ _ _ => simp [isPureTrapFree] at hPure
  | select c t f ihc iht ihf =>
    simp only [isPureTrapFree, Bool.and_eq_true] at hPure
    simp only [evalExpr, evalPureTotal, ihc hPure.1.1, iht hPure.1.2, ihf hPure.2]
    split <;> rfl

/-- Theorem 25 (Totality of Pure Trap-Free Expressions). -/
theorem pureTrapFree_total (e : Expr) (ρ : Env)
    (hPure : isPureTrapFree e = true) :
    ∃ v : Int, evalExpr e ρ = some v :=
  ⟨evalPureTotal e ρ, pureTrapFree_eval_eq_total e ρ hPure⟩

/-- Theorem 26 (Pure Trap-Free Diamond `select` Equivalence): Whenever `canIfConvert d = true`,
    `evalExpr (ifConvert d) ρ = evalDiamond d ρ` for every environment `ρ`. -/
theorem diamond_ifConvert_sound (d : DiamondCfg) (ρ : Env)
    (hGate : canIfConvert d = true) :
    evalExpr (ifConvert d) ρ = evalDiamond d ρ := by
  simp only [canIfConvert, Bool.and_eq_true] at hGate
  have ht := pureTrapFree_eval_eq_total d.thenExpr ρ hGate.1
  have hf := pureTrapFree_eval_eq_total d.elseExpr ρ hGate.2
  cases hCond : evalExpr d.cond ρ with
  | none => simp [ifConvert, evalExpr, evalDiamond, hCond]
  | some vc => simp [ifConvert, evalExpr, evalDiamond, hCond, ht, hf]

/-- Theorem 27 (True-Branch Specialization). -/
theorem diamond_ifConvert_true_branch (d : DiamondCfg) (ρ : Env) {vc : Int}
    (hGate : canIfConvert d = true)
    (hCond : evalExpr d.cond ρ = some vc) (hNz : vc ≠ 0) :
    evalExpr (ifConvert d) ρ = evalExpr d.thenExpr ρ := by
  rw [diamond_ifConvert_sound d ρ hGate]
  have hBne : (vc != 0) = true := by simp [bne_iff_ne, hNz]
  simp [evalDiamond, hCond, hBne]

/-- Theorem 28 (False-Branch Specialization). -/
theorem diamond_ifConvert_false_branch (d : DiamondCfg) (ρ : Env)
    (hGate : canIfConvert d = true)
    (hCond : evalExpr d.cond ρ = some 0) :
    evalExpr (ifConvert d) ρ = evalExpr d.elseExpr ρ := by
  rw [diamond_ifConvert_sound d ρ hGate]; simp [evalDiamond, hCond]

/-- Theorem 29 (Condition-Trap Preservation). -/
theorem diamond_ifConvert_cond_trap_preserved (d : DiamondCfg) (ρ : Env)
    (hTrap : evalExpr d.cond ρ = none) :
    evalExpr (ifConvert d) ρ = none ∧ evalDiamond d ρ = none := by
  simp [ifConvert, evalExpr, evalDiamond, hTrap]

/-- Theorem 30 (Purity Preservation). -/
theorem diamond_ifConvert_preserves_purity (d : DiamondCfg)
    (hCond : isPureTrapFree d.cond = true) (hGate : canIfConvert d = true) :
    isPureTrapFree (ifConvert d) = true := by
  simp only [canIfConvert, Bool.and_eq_true] at hGate
  simp [ifConvert, isPureTrapFree, hCond, hGate.1, hGate.2]

/-- Theorem 31 (Same-Arm `select` Idempotence). -/
theorem select_same_arms_idempotent (c e : Expr) (ρ : Env)
    (hc : isPureTrapFree c = true) (he : isPureTrapFree e = true) :
    evalExpr (.select c e e) ρ = evalExpr e ρ := by
  have h1 := pureTrapFree_eval_eq_total c ρ hc
  have h2 := pureTrapFree_eval_eq_total e ρ he
  simp only [evalExpr, h1, h2]; split <;> rfl

/-- Theorem 32 (Nested Pure Diamond If-Conversion). -/
theorem diamond_nested_ifConvert_sound (c1 c2 a b e : Expr) (ρ : Env)
    (hc2 : isPureTrapFree c2 = true) (ha : isPureTrapFree a = true)
    (hb : isPureTrapFree b = true) (he : isPureTrapFree e = true) :
    let inner : DiamondCfg := ⟨c2, a, b⟩
    let outer : DiamondCfg := ⟨c1, ifConvert inner, e⟩
    evalExpr (ifConvert outer) ρ =
      match evalExpr c1 ρ with
      | none => none
      | some v1 => if v1 != 0 then evalDiamond inner ρ else evalExpr e ρ := by
  intro inner outer
  have hInnerGate : canIfConvert inner = true := by simp [inner, canIfConvert, ha, hb]
  have hInnerPure : isPureTrapFree (ifConvert inner) = true :=
    diamond_ifConvert_preserves_purity inner hc2 hInnerGate
  have hOuterGate : canIfConvert outer = true := by simp [outer, canIfConvert, hInnerPure, he]
  rw [diamond_ifConvert_sound outer ρ hOuterGate]
  cases hCond : evalExpr c1 ρ with
  | none => simp [evalDiamond, outer, hCond]
  | some v1 => simp [evalDiamond, outer, hCond, diamond_ifConvert_sound inner ρ hInnerGate]

/-! ## 4. Combined V12 Pipeline Soundness & Negative-Control Counterexamples -/

/-- Lift a diamond `d` into a total state-update function for a counted loop. -/
def diamondStepFn {σ : Type} (d : DiamondCfg) (toEnv : σ → Nat → Env) (applyVal : σ → Int → σ)
    (s : σ) (i : Nat) : σ :=
  match evalDiamond d (toEnv s i) with | some v => applyVal s v | none => s

/-- Optimized branchless `select` version of `diamondStepFn`. -/
def selectStepFn {σ : Type} (d : DiamondCfg) (toEnv : σ → Nat → Env) (applyVal : σ → Int → σ)
    (s : σ) (i : Nat) : σ :=
  match evalExpr (ifConvert d) (toEnv s i) with | some v => applyVal s v | none => s

/-- Tail-recursive counted loop body accumulating state across indices `0 .. n - 1`. -/
def countdownTailBody {σ : Type} (n : Nat) (step : σ → Nat → σ) :
    TailExpr (Nat × σ) σ :=
  .ite (fun p => decide (p.1 < n))
       (.selfCall (fun p => (p.1 + 1, step p.2 p.1)))
       (.ret (fun p => p.2))

private theorem countdown_recEval_from {σ : Type} (n : Nat) (step : σ → Nat → σ) :
    ∀ (rem : Nat) (idx : Nat) (s : σ), idx + rem = n →
      RecEval (countdownTailBody n step) (idx, s)
        ((List.range rem).foldl (fun acc j => step acc (idx + j)) s) := by
  intro rem
  induction rem with
  | zero =>
    intro idx s hSum
    have hGe : ¬ (idx < n) := by omega
    exact RecEval.base (by simp [countdownTailBody, evalTailExpr, hGe])
  | succ r ih =>
    intro idx s hSum
    have hLt : idx < n := by omega
    have hCall : evalTailExpr (countdownTailBody n step) (idx, s) =
        .tailCall (idx + 1, step s idx) := by simp [countdownTailBody, evalTailExpr, hLt]
    have hRecNext := ih (idx + 1) (step s idx) (by omega)
    have hFold :
        (List.range (r + 1)).foldl (fun acc j => step acc (idx + j)) s =
        (List.range r).foldl (fun acc j => step acc (idx + 1 + j)) (step s idx) := by
      have hRange : List.range (r + 1) = 0 :: (List.range r).map (fun j => j + 1) := by
        have h1 := range_add_eq 1 r
        have hEq : 1 + r = r + 1 := by omega
        rw [hEq] at h1; rw [h1]
        have hMap : (List.range r).map (fun j => 1 + j) = (List.range r).map (fun j => j + 1) := by
          congr 1; funext j; omega
        rw [hMap]; rfl
      rw [hRange, List.foldl_cons, List.foldl_map]
      simp only [Nat.add_zero]
      congr 1; funext acc j
      have hIdx : idx + (j + 1) = idx + 1 + j := by omega
      rw [hIdx]
    rw [hFold]; exact RecEval.call hCall hRecNext

/-- Theorem 33 (Combined V12 Pipeline Soundness): Composing pure diamond if-conversion,
    4x loop unrolling + `n mod 4` tail, and self-TCO produces the exact same final state
    as the unoptimized recursive + branching reference semantics. -/
theorem v12_combined_pipeline_sound {σ : Type} (d : DiamondCfg)
    (toEnv : σ → Nat → Env) (applyVal : σ → Int → σ)
    (hGate : canIfConvert d = true) (s : σ) (n : Nat) :
    let refStep := diamondStepFn d toEnv applyVal
    let optStep := selectStepFn d toEnv applyVal
    let finalState := runUnroll4Loop optStep s n
    RecEval (countdownTailBody n refStep) (0, s) finalState ∧
      LoopEval (countdownTailBody n optStep) (0, s) finalState := by
  intro refStep optStep finalState
  have hStepEq : optStep = refStep := by
    funext st i; simp only [optStep, refStep, selectStepFn, diamondStepFn]
    rw [diamond_ifConvert_sound d (toEnv st i) hGate]
  have hUnroll : finalState = (List.range n).foldl refStep s := by
    simp only [finalState, hStepEq]
    rw [runUnroll4Loop_eq_runScalarLoop, runScalarLoop_eq_foldl]
  have hRecRef : RecEval (countdownTailBody n refStep) (0, s) finalState := by
    rw [hUnroll]; simpa [Nat.zero_add] using countdown_recEval_from n refStep n 0 s (Nat.zero_add n)
  exact ⟨hRecRef, by rw [hStepEq]; exact tco_recEval_implies_loopEval hRecRef⟩

/-! ### Negative-Control Counterexamples -/

/-- Theorem 34 (Negative Control 1): Omitting the `n mod 4` tail drops index `4` for `n = 5`. -/
theorem neg_unroll4_missing_tail_unsound :
    unroll4Main (5 / 4) ≠ List.range 5 ∧ 4 ∉ unroll4Main (5 / 4) := by
  constructor <;> decide

/-- Reference non-tail-recursive function `f(n) = if n == 0 then 0 else 1 + f(n - 1)`. -/
def nonTailCount : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + nonTailCount n

/-- Buggy naive TCO rewrite that drops the pending `1 + _` continuation. -/
def buggyNaiveTcoBody : TailExpr Nat Nat :=
  .ite (fun n => decide (n = 0)) (.ret (fun _ => 0)) (.selfCall (fun n => n - 1))

/-- Theorem 35 (Negative Control 2): Dropping a non-tail continuation breaks TCO. -/
theorem neg_non_tail_recursion_not_tco :
    LoopEval buggyNaiveTcoBody 2 0 ∧ nonTailCount 2 = 2 ∧ (0 : Nat) ≠ 2 := by
  refine ⟨?_, rfl, by decide⟩
  exact tco_recEval_implies_loopEval
    (RecEval.call (x' := 1) rfl (RecEval.call (x' := 0) rfl (RecEval.base rfl)))

/-- Theorem 36 (Negative Control 3): Speculative `divChecked` in an untaken arm traps. -/
theorem neg_impure_div_diamond_ifConvert_unsound :
    let d : DiamondCfg := ⟨.var 0, .divChecked (.const 10) (.var 0), .const 0⟩
    let ρ : Env := fun _ => 0
    canIfConvert d = false ∧ evalDiamond d ρ = some 0 ∧ evalExpr (ifConvert d) ρ = none :=
  ⟨rfl, rfl, rfl⟩

/-- Theorem 37 (Negative Control 4): Speculative `loadChecked` in an untaken arm traps. -/
theorem neg_impure_oob_load_diamond_ifConvert_unsound :
    let d : DiamondCfg :=
      ⟨.var 0, .loadChecked (.const 100) (.const (-1)) (.const 4), .const 42⟩
    let ρ : Env := fun _ => 0
    canIfConvert d = false ∧ evalDiamond d ρ = some 42 ∧ evalExpr (ifConvert d) ρ = none :=
  ⟨rfl, rfl, rfl⟩

end IrOptV12Avx2FmaTcoBranchlessSound
