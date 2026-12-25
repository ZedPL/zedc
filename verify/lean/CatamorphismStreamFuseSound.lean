/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Algebraic Producer-Consumer Deforestation & Catamorphism Stream Fusion
  (`map` / `where` / `flatMap` / `fold` / Array-Builder Single-Loop Fusion)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CatamorphismStreamFuseSound.lean
  Compiler Grounding:
    - zed/selfhost/opt/stream_fuse_lower_fuse.zed
    - zed/selfhost/opt/stream_fuse_eval_ops.zed
    - zed/selfhost/check/rec_fold/map.zed
    - zed/selfhost/check/rec_fold/types.zed
    - zed/selfhost/driver/middle_end/stream_fuse_pass.zed
    - zed/selfhost/verify/stream_fuse_check.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Algebraic Catamorphism (`cata`), Short-Cut Deforestation (`build` / `augment`),
             Functor / Filter Composition Laws, and Continuation Left-Fold Duality
    Part 2 — Multi-Stage Pipeline IR (`StageOp`: `map`, `where_`, `flatMap`) and
             Allocation-Instrumented Unfused vs. Single-Loop Fused Semantics
    Part 3 — Flat `Array`-Builder & `Array`-Fold Single-Loop Deforestation
             (Exact `Array` Equality via Index-Loop Invariants)
    Part 4 — Effect-Guarded & Fallible (`Except`) Stream Fusion
             (`StreamEffect`, Same-Failure-Tag Soundness, Chain Fusibility Guard)
    Part 5 — Impure Observable Effect-Trace Semantics & Pure-Chain Trace Preservation
    Part 6 — Constructive Negative-Control Counterexample Theorems
             (Proving Strict Necessity of Every Fusion Side Condition)
    Part 7 — Executable Finite Kernel Witnesses (`rfl` / `decide`) & Master
             End-to-End Soundness Theorem
    Part 8 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CatamorphismStreamFuseSound.lean
-/

namespace ZedVerify.CatamorphismStreamFuseSound

/-! ============================================================================
    Part 1: Algebraic Catamorphism (`cata`), Short-Cut Deforestation
            (`build` / `augment`), Functor / Filter Laws, and Fold Duality
    ============================================================================ -/

/-- Structural list catamorphism (`foldr`), the universal morphism from the
    initial `List α` algebra `(List.cons, [])` to any carrier algebra `(c, n)`. -/
def cata {α β : Type} (c : α → β → β) (n : β) : List α → β
  | [] => n
  | x :: xs => c x (cata c n xs)

/-- Church-encoded list producer (polymorphic over any consumer carrier `β`). -/
abbrev BuildList (α : Type) := {β : Type} → (α → β → β) → β → β

/-- Materialize a Church-encoded producer into a concrete `List α`. -/
def build {α : Type} (g : BuildList α) : List α :=
  g List.cons []

/-- Augment-encoded list producer parameterized by both cons and tail. -/
abbrev AugmentList (α : Type) := {β : Type} → (α → β → β) → β → β

/-- Materialize an augmented producer appended before an existing tail `ys`. -/
def augment {α : Type} (g : AugmentList α) (ys : List α) : List α :=
  g List.cons ys

/-- Parametricity condition for a `BuildList` producer: replacing `(List.cons, [])`
    by any algebra `(c, n)` equals applying `cata c n` to the materialized list. -/
def IsParametricProducer {α : Type} (g : BuildList α) : Prop :=
  ∀ {β : Type} (c : α → β → β) (n : β), cata c n (build g) = g c n

/-- Reflection law: folding a list with its own constructors is the identity. -/
theorem cata_id {α : Type} (xs : List α) : cata List.cons [] xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [cata, ih]

/-- Append law for catamorphisms: `cata c n (xs ++ ys) = cata c (cata c n ys) xs`. -/
theorem cata_append {α β : Type} (c : α → β → β) (n : β) (xs ys : List α) :
    cata c n (xs ++ ys) = cata c (cata c n ys) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [cata, ih]

/-- Universal Catamorphism Fusion Law (Banana-Split / Fold-Fusion):
    If `h : β → γ` is an algebra homomorphism from `(f, b)` to `(g, c)` —
    i.e., `h b = c` and `∀ a r, h (f a r) = g a (h r)` — then `h ∘ cata f b = cata g c`. -/
theorem cata_fusion {α β γ : Type}
    (h : β → γ) (f : α → β → β) (b : β) (g : α → γ → γ) (c : γ)
    (hbase : h b = c)
    (hstep : ∀ (a : α) (r : β), h (f a r) = g a (h r))
    (xs : List α) :
    h (cata f b xs) = cata g c xs := by
  induction xs with
  | nil =>
    exact hbase
  | cons x rest ih =>
    simp only [cata]
    rw [hstep, ih]

/-- Short-cut deforestation (`foldr / build` rule) for any parametric producer. -/
theorem cata_build_fusion {α β : Type} (g : BuildList α)
    (hparam : IsParametricProducer g) (c : α → β → β) (n : β) :
    cata c n (build g) = g c n :=
  hparam c n

/-- Concrete `map` producer encoded in `BuildList` form. -/
def mapProducer {α β : Type} (f : α → β) (xs : List α) : BuildList β :=
  fun c n => cata (fun a r => c (f a) r) n xs

/-- Concrete `where` (`filter`) producer encoded in `BuildList` form. -/
def whereProducer {α : Type} (p : α → Bool) (xs : List α) : BuildList α :=
  fun c n => cata (fun a r => if p a then c a r else r) n xs

/-- Concrete `flatMap` producer encoded in `BuildList` form. -/
def flatMapProducer {α β : Type} (k : α → List β) (xs : List α) : BuildList β :=
  fun c n => cata (fun a r => cata c r (k a)) n xs

/-- Concrete natural-number range producer `[start, start + count)` in `BuildList` form. -/
def rangeProducer (start : Nat) : Nat → BuildList Nat
  | 0 => fun _ n => n
  | count + 1 => fun c n => c start (rangeProducer (start + 1) count c n)

/-- `map` materialized via `build (mapProducer f xs)` equals `List.map f xs`. -/
theorem build_mapProducer_eq_map {α β : Type} (f : α → β) (xs : List α) :
    build (mapProducer f xs) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [build, mapProducer, cata, List.map]
    exact congrArg (List.cons (f x)) ih

/-- `where` materialized via `build (whereProducer p xs)` equals `List.filter p xs`. -/
theorem build_whereProducer_eq_filter {α : Type} (p : α → Bool) (xs : List α) :
    build (whereProducer p xs) = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [build, whereProducer, cata, List.filter]
    cases hp : p x with
    | false => exact ih
    | true => exact congrArg (List.cons x) ih

/-- `flatMap` materialized via `build (flatMapProducer k xs)` equals `List.flatMap k xs`. -/
theorem build_flatMapProducer_eq_flatMap {α β : Type} (k : α → List β) (xs : List α) :
    build (flatMapProducer k xs) = xs.flatMap k := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [build, flatMapProducer, cata, List.flatMap_cons]
    have happ : ∀ (zs ws : List β), cata List.cons ws zs = zs ++ ws := by
      intro zs ws
      induction zs with
      | nil => rfl
      | cons z zrest zih =>
        simp [cata, zih]
    have ih' : cata (fun a r => cata List.cons r (k a)) [] rest = rest.flatMap k := ih
    rw [happ, ih']

/-- `map`-`cata` fusion: `cata c n (xs.map f) = cata (fun a r => c (f a) r) n xs`. -/
theorem cata_map_fusion {α β γ : Type} (f : α → β) (c : β → γ → γ) (n : γ) (xs : List α) :
    cata c n (xs.map f) = cata (fun a r => c (f a) r) n xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [cata, ih]

/-- `where`-`cata` fusion: `cata c n (xs.filter p) = cata (fun a r => if p a then c a r else r) n xs`. -/
theorem cata_filter_fusion {α γ : Type} (p : α → Bool) (c : α → γ → γ) (n : γ) (xs : List α) :
    cata c n (xs.filter p) = cata (fun a r => if p a then c a r else r) n xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter, cata]
    cases hp : p x with
    | false => exact ih
    | true => simp [cata, ih]

/-- `flatMap`-`cata` fusion: `cata c n (xs.flatMap k) = cata (fun a r => cata c r (k a)) n xs`. -/
theorem cata_flatMap_fusion {α β γ : Type} (k : α → List β) (c : β → γ → γ) (n : γ) (xs : List α) :
    cata c n (xs.flatMap k) = cata (fun a r => cata c r (k a)) n xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, cata]
    rw [cata_append, ih]

/-- `mapProducer` is a parametric producer. -/
theorem mapProducer_parametric {α β : Type} (f : α → β) (xs : List α) :
    IsParametricProducer (mapProducer f xs) := by
  intro γ c n
  rw [build_mapProducer_eq_map, cata_map_fusion]
  rfl

/-- `whereProducer` is a parametric producer. -/
theorem whereProducer_parametric {α : Type} (p : α → Bool) (xs : List α) :
    IsParametricProducer (whereProducer p xs) := by
  intro γ c n
  rw [build_whereProducer_eq_filter, cata_filter_fusion]
  rfl

/-- `flatMapProducer` is a parametric producer. -/
theorem flatMapProducer_parametric {α β : Type} (k : α → List β) (xs : List α) :
    IsParametricProducer (flatMapProducer k xs) := by
  intro γ c n
  rw [build_flatMapProducer_eq_flatMap, cata_flatMap_fusion]
  rfl

/-- `rangeProducer` is a parametric producer. -/
theorem rangeProducer_parametric (start count : Nat) :
    IsParametricProducer (rangeProducer start count) := by
  intro γ c n
  induction count generalizing start with
  | zero => rfl
  | succ k ih =>
    simp only [build, rangeProducer, cata]
    exact congrArg (c start) (ih (start + 1))

/-- Functor composition law (`map`-`map` fusion): `(xs.map f).map g = xs.map (fun x => g (f x))`. -/
theorem map_map_fusion {α β γ : Type} (f : α → β) (g : β → γ) (xs : List α) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [ih]

/-- Predicate conjunction law (`where`-`where` fusion):
    `(xs.filter p).filter q = xs.filter (fun x => p x && q x)`. -/
theorem filter_filter_fusion {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter p).filter q = xs.filter (fun x => p x && q x) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter]
    cases hp : p x with
    | false =>
      simp [ih]
    | true =>
      simp only [Bool.true_and, List.filter]
      cases hq : q x with
      | false => exact ih
      | true => exact congrArg (List.cons x) ih

/-- `where`-after-`map` fusion law:
    `(xs.map f).filter p = (xs.filter (fun x => p (f x))).map f`. -/
theorem filter_map_commute {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).filter p = (xs.filter (fun x => p (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map, List.filter]
    cases hp : p (f x) with
    | false => exact ih
    | true =>
      simp only [List.map]
      exact congrArg (List.cons (f x)) ih

/-- Continuation catamorphism duality: `List.foldl` is an exact instance of `cata`
    over the continuation carrier `β → β`, unifying left-fold single-loop fusion
    under the same catamorphism algebra. -/
theorem foldl_eq_cata_cont {α β : Type} (f : β → α → β) (init : β) (xs : List α) :
    xs.foldl f init = cata (fun x (k : β → β) (acc : β) => k (f acc x)) id xs init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl, cata]
    exact ih (f init x)

/-- Direct `map`-`foldl` fusion theorem derived from `foldl_eq_cata_cont` and `cata_map_fusion`. -/
theorem foldl_map_fusion {α β γ : Type} (f : α → β) (g : γ → β → γ) (init : γ) (xs : List α) :
    (xs.map f).foldl g init = xs.foldl (fun acc x => g acc (f x)) init := by
  rw [foldl_eq_cata_cont, cata_map_fusion, foldl_eq_cata_cont]

/-- Direct `where`-`foldl` fusion theorem derived from `foldl_eq_cata_cont` and `cata_filter_fusion`. -/
theorem foldl_filter_fusion {α β : Type} (p : α → Bool) (g : β → α → β) (init : β) (xs : List α) :
    (xs.filter p).foldl g init = xs.foldl (fun acc x => if p x then g acc x else acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter, List.foldl]
    cases hp : p x with
    | false => exact ih init
    | true => exact ih (g init x)

/-- Direct `flatMap`-`foldl` fusion theorem. -/
theorem foldl_flatMap_fusion {α β γ : Type} (k : α → List β) (g : γ → β → γ) (init : γ) (xs : List α) :
    (xs.flatMap k).foldl g init = xs.foldl (fun acc x => (k x).foldl g acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl]
    exact ih ((k x).foldl g init)

/-! ============================================================================
    Part 2: Multi-Stage Pipeline IR (`StageOp`) & Allocation-Instrumented
            Unfused vs. Single-Loop Fused Deforestation
    ============================================================================ -/

/-- Allocation-instrumented execution result recording the observable value
    and the number of intermediate heap buffers materialized. -/
structure AllocResult (α : Type) where
  val    : α
  allocs : Nat
  deriving DecidableEq, Repr

/-- Deep-embedded stateless streaming stage operator (`map`, `where`, `flatMap`). -/
inductive StageOp (α : Type) where
  | map (f : α → α)
  | where_ (p : α → Bool)
  | flatMap (k : α → List α)

/-- Unfused single-stage materialization on a list buffer. -/
def evalStageUnfused {α : Type} (op : StageOp α) (xs : List α) : List α :=
  match op with
  | .map f => xs.map f
  | .where_ p => xs.filter p
  | .flatMap k => xs.flatMap k

/-- Unfused multi-stage materializing pipeline: evaluates each stage left-to-right,
    allocating one intermediate buffer per stage. -/
def evalStagesUnfused {α : Type} : List (StageOp α) → List α → AllocResult (List α)
  | [], xs => { val := xs, allocs := 0 }
  | op :: rest, xs =>
    let mid := evalStageUnfused op xs
    let res := evalStagesUnfused rest mid
    { val := res.val, allocs := res.allocs + 1 }

/-- Exact intermediate allocation count of `evalStagesUnfused`. -/
theorem evalStagesUnfused_allocs {α : Type} (stages : List (StageOp α)) (xs : List α) :
    (evalStagesUnfused stages xs).allocs = stages.length := by
  induction stages generalizing xs with
  | nil => rfl
  | cons op rest ih =>
    simp only [evalStagesUnfused, List.length]
    exact congrArg Nat.succ (ih (evalStageUnfused op xs))

/-- Compiled push-based single-element transducer for a chain of `StageOp`s.
    Given a downstream left-fold reducer `emit : β → α → β`, `compilePush stages emit`
    is a single fused reducer `β → α → β` that executes the entire pipeline for one
    element without allocating any intermediate stage buffers. -/
def compilePush {α β : Type} : List (StageOp α) → (β → α → β) → (β → α → β)
  | [], emit => emit
  | .map f :: rest, emit =>
    let next := compilePush rest emit
    fun acc x => next acc (f x)
  | .where_ p :: rest, emit =>
    let next := compilePush rest emit
    fun acc x => if p x then next acc x else acc
  | .flatMap k :: rest, emit =>
    let next := compilePush rest emit
    fun acc x => (k x).foldl next acc

/-- Compiled pull-based catamorphism (`foldr`) transducer for a chain of `StageOp`s. -/
def compileCata {α β : Type} : List (StageOp α) → (α → β → β) → (α → β → β)
  | [], cons => cons
  | .map f :: rest, cons =>
    let next := compileCata rest cons
    fun x acc => next (f x) acc
  | .where_ p :: rest, cons =>
    let next := compileCata rest cons
    fun x acc => if p x then next x acc else acc
  | .flatMap k :: rest, cons =>
    let next := compileCata rest cons
    fun x acc => cata next acc (k x)

/-- Terminal pipeline consumer. -/
inductive Consumer (α β : Type) where
  | foldl (step : β → α → β) (init : β)
  | foldr (step : α → β → β) (init : β)

/-- Unfused end-to-end pipeline execution: materialize all stages, then consume. -/
def runPipelineUnfused {α β : Type} (stages : List (StageOp α))
    (cons : Consumer α β) (xs : List α) : AllocResult β :=
  let mat := evalStagesUnfused stages xs
  match cons with
  | .foldl step init => { val := mat.val.foldl step init, allocs := mat.allocs }
  | .foldr step init => { val := cata step init mat.val, allocs := mat.allocs }

/-- Fused single-loop pipeline execution: compile the entire stage chain into one
    fused reducer and traverse `xs` exactly once with `0` intermediate allocations. -/
def runPipelineFused {α β : Type} (stages : List (StageOp α))
    (cons : Consumer α β) (xs : List α) : AllocResult β :=
  match cons with
  | .foldl step init => { val := xs.foldl (compilePush stages step) init, allocs := 0 }
  | .foldr step init => { val := cata (compileCata stages step) init xs, allocs := 0 }

/-- Key Left-Fold Deforestation Lemma: compiling a multi-stage chain into `compilePush`
    and running a single `List.foldl` is identical to materializing every stage first. -/
theorem compilePush_foldl_sound {α β : Type} (stages : List (StageOp α))
    (emit : β → α → β) (init : β) (xs : List α) :
    xs.foldl (compilePush stages emit) init =
      (evalStagesUnfused stages xs).val.foldl emit init := by
  induction stages generalizing xs init with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | map f =>
      simp only [compilePush, evalStagesUnfused, evalStageUnfused]
      rw [← ih init (xs.map f)]
      exact (foldl_map_fusion f (compilePush rest emit) init xs).symm
    | where_ p =>
      simp only [compilePush, evalStagesUnfused, evalStageUnfused]
      rw [← ih init (xs.filter p)]
      exact (foldl_filter_fusion p (compilePush rest emit) init xs).symm
    | flatMap k =>
      simp only [compilePush, evalStagesUnfused, evalStageUnfused]
      rw [← ih init (xs.flatMap k)]
      exact (foldl_flatMap_fusion k (compilePush rest emit) init xs).symm

/-- Key Catamorphism (`foldr`) Deforestation Lemma: compiling a multi-stage chain into
    `compileCata` and running a single `cata` is identical to materializing every stage. -/
theorem compileCata_sound {α β : Type} (stages : List (StageOp α))
    (cons : α → β → β) (init : β) (xs : List α) :
    cata (compileCata stages cons) init xs =
      cata cons init (evalStagesUnfused stages xs).val := by
  induction stages generalizing xs with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | map f =>
      simp only [compileCata, evalStagesUnfused, evalStageUnfused]
      rw [← ih (xs.map f)]
      exact (cata_map_fusion f (compileCata rest cons) init xs).symm
    | where_ p =>
      simp only [compileCata, evalStagesUnfused, evalStageUnfused]
      rw [← ih (xs.filter p)]
      exact (cata_filter_fusion p (compileCata rest cons) init xs).symm
    | flatMap k =>
      simp only [compileCata, evalStagesUnfused, evalStageUnfused]
      rw [← ih (xs.flatMap k)]
      exact (cata_flatMap_fusion k (compileCata rest cons) init xs).symm

/-- Main Multi-Stage Pipeline Deforestation Soundness Theorem:
    Fused single-loop execution yields the exact same observable value as unfused
    multi-pass materialization for arbitrary stage chains and consumers. -/
theorem runPipelineFused_val_eq_unfused {α β : Type} (stages : List (StageOp α))
    (cons : Consumer α β) (xs : List α) :
    (runPipelineFused stages cons xs).val = (runPipelineUnfused stages cons xs).val := by
  cases cons with
  | foldl step init =>
    exact compilePush_foldl_sound stages step init xs
  | foldr step init =>
    exact compileCata_sound stages step init xs

/-- Allocation-Elimination Theorem: fused execution performs strictly `0` intermediate
    allocations, saving `stages.length` intermediate buffers. -/
theorem runPipelineFused_zero_allocs {α β : Type} (stages : List (StageOp α))
    (cons : Consumer α β) (xs : List α) :
    (runPipelineFused stages cons xs).allocs = 0 ∧
      (runPipelineUnfused stages cons xs).allocs = stages.length := by
  cases cons <;> simp [runPipelineFused, runPipelineUnfused, evalStagesUnfused_allocs]

/-- List-materialization specialization: fusing an arbitrary stage chain directly into
    a single list builder (`cata (compileCata stages List.cons) [] xs`) yields the exact
    same list as executing every intermediate stage separately. -/
theorem fused_list_builder_eq_unfused {α : Type} (stages : List (StageOp α)) (xs : List α) :
    cata (compileCata stages List.cons) [] xs = (evalStagesUnfused stages xs).val := by
  rw [compileCata_sound stages List.cons [] xs, cata_id]

/-! ============================================================================
    Part 3: Flat `Array`-Builder & `Array`-Fold Single-Loop Deforestation
            (Exact `Array` Equality via Index-Loop Invariants)
    ============================================================================ -/

/-- Index-driven single-loop fold over an `Array α` from index `i` to `arr.size`,
    mirroring Zed's lowered counted loop (`loop i { while i < arr.size; ... }`). -/
def arrayLoopFold {α β : Type} (arr : Array α) (step : β → α → β)
    (i : Nat) (acc : β) : β :=
  if h : i < arr.size then
    arrayLoopFold arr step (i + 1) (step acc arr[i])
  else
    acc
termination_by arr.size - i

/-- Helper lemma: `List.drop i arr.toList` unfolds cleanly when `i < arr.size`. -/
theorem drop_toList_cons {α : Type} (arr : Array α) (i : Nat) (h : i < arr.size) :
    arr.toList.drop i = arr[i] :: arr.toList.drop (i + 1) := by
  have hlen : i < arr.toList.length := by
    simpa [Array.length_toList] using h
  rw [List.drop_eq_getElem_cons hlen]
  simp [Array.getElem_toList]

/-- Helper lemma: `List.drop i arr.toList = []` when `¬ (i < arr.size)`. -/
theorem drop_toList_nil {α : Type} (arr : Array α) (i : Nat) (h : ¬ i < arr.size) :
    arr.toList.drop i = [] := by
  have hge : arr.toList.length ≤ i := by
    rw [Array.length_toList]
    exact Nat.le_of_not_lt h
  exact List.drop_eq_nil_of_le hge

/-- Fundamental Array Loop Invariant:
    `arrayLoopFold arr step i acc = (arr.toList.drop i).foldl step acc`. -/
theorem arrayLoopFold_eq_drop_foldl {α β : Type} (arr : Array α) (step : β → α → β)
    (i : Nat) (acc : β) :
    arrayLoopFold arr step i acc = (arr.toList.drop i).foldl step acc := by
  unfold arrayLoopFold
  split
  · rename_i h
    rw [drop_toList_cons arr i h, List.foldl_cons]
    exact arrayLoopFold_eq_drop_foldl arr step (i + 1) (step acc arr[i])
  · rename_i h
    rw [drop_toList_nil arr i h]
    rfl
termination_by arr.size - i

/-- Corollary at `i = 0`: `arrayLoopFold arr step 0 init = arr.toList.foldl step init`. -/
theorem arrayLoopFold_zero_eq_toList_foldl {α β : Type} (arr : Array α)
    (step : β → α → β) (init : β) :
    arrayLoopFold arr step 0 init = arr.toList.foldl step init := by
  rw [arrayLoopFold_eq_drop_foldl, List.drop_zero]

/-- Unfused multi-stage `Array` materialization (`map` / `where_` / `flatMap` per stage). -/
def evalArrayStageUnfused {α : Type} (op : StageOp α) (arr : Array α) : Array α :=
  match op with
  | .map f => arr.map f
  | .where_ p => arr.filter p
  | .flatMap k => (arr.toList.flatMap k).toArray

/-- `toList` homomorphism for `evalArrayStageUnfused`. -/
theorem evalArrayStageUnfused_toList {α : Type} (op : StageOp α) (arr : Array α) :
    (evalArrayStageUnfused op arr).toList = evalStageUnfused op arr.toList := by
  cases op with
  | map f =>
    simp [evalArrayStageUnfused, evalStageUnfused, Array.toList_map]
  | where_ p =>
    simp [evalArrayStageUnfused, evalStageUnfused]
  | flatMap k =>
    simp [evalArrayStageUnfused, evalStageUnfused]

/-- Unfused multi-stage `Array` pipeline materializing an intermediate `Array` per stage. -/
def evalArrayStagesUnfused {α : Type} : List (StageOp α) → Array α → AllocResult (Array α)
  | [], arr => { val := arr, allocs := 0 }
  | op :: rest, arr =>
    let mid := evalArrayStageUnfused op arr
    let res := evalArrayStagesUnfused rest mid
    { val := res.val, allocs := res.allocs + 1 }

/-- `toList` preservation between unfused `Array` stages and unfused `List` stages. -/
theorem evalArrayStagesUnfused_toList {α : Type} (stages : List (StageOp α)) (arr : Array α) :
    (evalArrayStagesUnfused stages arr).val.toList = (evalStagesUnfused stages arr.toList).val := by
  induction stages generalizing arr with
  | nil => rfl
  | cons op rest ih =>
    simp only [evalArrayStagesUnfused, evalStagesUnfused]
    rw [ih (evalArrayStageUnfused op arr), evalArrayStageUnfused_toList]

/-- Single-loop fused `Array` fold: traverses `arr` once via `arrayLoopFold` using the
    compiled push reducer `compilePush stages step`, with `0` intermediate array allocations. -/
def fusedArrayChainFold {α β : Type} (stages : List (StageOp α))
    (step : β → α → β) (init : β) (arr : Array α) : AllocResult β :=
  { val := arrayLoopFold arr (compilePush stages step) 0 init, allocs := 0 }

/-- Unfused `Array` chain fold: materializes all intermediate arrays, then folds the final array. -/
def unfusedArrayChainFold {α β : Type} (stages : List (StageOp α))
    (step : β → α → β) (init : β) (arr : Array α) : AllocResult β :=
  let mat := evalArrayStagesUnfused stages arr
  { val := mat.val.foldl step init, allocs := mat.allocs }

/-- Main Array-Chain Fold Deforestation Theorem:
    Single-loop `fusedArrayChainFold` equals multi-pass `unfusedArrayChainFold` for
    any stage chain and any fold step function. -/
theorem fusedArrayChainFold_eq_unfused {α β : Type} (stages : List (StageOp α))
    (step : β → α → β) (init : β) (arr : Array α) :
    (fusedArrayChainFold stages step init arr).val =
      (unfusedArrayChainFold stages step init arr).val := by
  simp only [fusedArrayChainFold, unfusedArrayChainFold]
  rw [arrayLoopFold_zero_eq_toList_foldl]
  rw [compilePush_foldl_sound stages step init arr.toList]
  rw [← evalArrayStagesUnfused_toList stages arr]
  exact (Array.foldl_toList (f := step) (init := init) (xs := (evalArrayStagesUnfused stages arr).val))

/-- Helper lemma: pushing each element of `xs` onto `acc : Array α` appends `xs` to `acc.toList`. -/
theorem foldl_arrayPush_toList {α : Type} (acc : Array α) (xs : List α) :
    (xs.foldl Array.push acc).toList = acc.toList ++ xs := by
  induction xs generalizing acc with
  | nil =>
    simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (acc.push x), Array.toList_push, List.append_assoc]
    rfl

/-- Single-loop fused `Array` builder: traverses `arr` once and pushes surviving transformed
    elements directly into one output `Array α` (`#[]` accumulator), allocating `0`
    intermediate arrays. -/
def fusedArrayChainBuilder {α : Type} (stages : List (StageOp α)) (arr : Array α) :
    AllocResult (Array α) :=
  { val := arrayLoopFold arr (compilePush stages Array.push) 0 #[], allocs := 0 }

/-- Main Exact Array-Builder Deforestation Theorem:
    `fusedArrayChainBuilder stages arr` produces the **exact same `Array α`** as
    materializing every stage in `evalArrayStagesUnfused stages arr`. -/
theorem fusedArrayChainBuilder_eq_unfused {α : Type} (stages : List (StageOp α)) (arr : Array α) :
    (fusedArrayChainBuilder stages arr).val = (evalArrayStagesUnfused stages arr).val := by
  apply Array.ext'
  simp only [fusedArrayChainBuilder]
  rw [arrayLoopFold_zero_eq_toList_foldl]
  rw [compilePush_foldl_sound stages Array.push #[] arr.toList]
  rw [foldl_arrayPush_toList]
  simp only [List.nil_append]
  exact (evalArrayStagesUnfused_toList stages arr).symm

/-- Specialized `map -> where -> Array` single-loop builder exact `Array` equality. -/
theorem fusedArrayMapWhereBuilder_eq_unfused {α : Type}
    (f : α → α) (p : α → Bool) (arr : Array α) :
    (fusedArrayChainBuilder [.map f, .where_ p] arr).val = (arr.map f).filter p := by
  have h := fusedArrayChainBuilder_eq_unfused [.map f, .where_ p] arr
  simpa [evalArrayStagesUnfused, evalArrayStageUnfused] using h

/-- Specialized `map -> where -> foldl` single-loop `Array` fold exact equality. -/
theorem fusedArrayMapWhereFold_eq_unfused {α β : Type}
    (f : α → α) (p : α → Bool) (g : β → α → β) (init : β) (arr : Array α) :
    (fusedArrayChainFold [.map f, .where_ p] g init arr).val =
      ((arr.map f).filter p).foldl g init := by
  have h := fusedArrayChainFold_eq_unfused [.map f, .where_ p] g init arr
  simpa [unfusedArrayChainFold, evalArrayStagesUnfused, evalArrayStageUnfused] using h

/-! ============================================================================
    Part 4: Effect-Guarded & Fallible (`Except`) Stream Fusion
            (Mirroring `stream_fuse_lower_fuse.zed` & `stream_fuse_eval_ops.zed`)
    ============================================================================ -/

/-- Hard anti-OOM upper bound on stage identifiers inside one fused chain
    (mirrors `max_fused_chain_steps() = 4096` in `stream_fuse_check_types.zed`). -/
def MAX_FUSED_CHAIN_STEPS : Nat := 4096

/-- Stage effect classification mirroring `zir.stream_ir_ops.StreamEffect`. -/
inductive StreamEffect where
  | pure
  | mayFailPure (tag : Nat)
  | impure (port : Nat)
  deriving DecidableEq, Repr

/-- Optional active failure tag tracked while extending a fusible chain
    (mirrors `OptFailTag` in `stream_fuse_lower_fuse.zed`). -/
inductive OptFailTag where
  | none
  | some (tag : Nat)
  deriving DecidableEq, Repr

/-- Stage effect check: returns updated `OptFailTag` if `eff` can legally join a chain
    whose active failure tag is `active`, or `Option.none` if fusion is forbidden.
    Forbids `#impure` barriers and forbids mixing distinct `#mayFailPure` tags. -/
def checkExtendEffect (active : OptFailTag) (eff : StreamEffect) : Option OptFailTag :=
  match eff with
  | .pure => Option.some active
  | .impure _ => Option.none
  | .mayFailPure tag =>
    match active with
    | .none => Option.some (.some tag)
    | .some t => if t == tag then Option.some (.some t) else Option.none

/-- Metadata-annotated pipeline stage for fusion eligibility auditing. -/
structure GuardedStageMeta where
  effect         : StreamEffect
  singleConsumer : Bool
  deriving DecidableEq, Repr

/-- Fold `checkExtendEffect` across a list of stage metadata records, verifying
    single-consumer ownership, effect compatibility, and absence of impure barriers. -/
def checkStagesEffects : OptFailTag → List GuardedStageMeta → Option OptFailTag
  | active, [] => Option.some active
  | active, st :: rest =>
    if st.singleConsumer then
      match checkExtendEffect active st.effect with
      | Option.none => Option.none
      | Option.some nextActive => checkStagesEffects nextActive rest
    else
      Option.none

/-- Full chain fusibility predicate mirroring `stream_fuse_lower_fuse.zed`:
    at least 2 stages, capped at `MAX_FUSED_CHAIN_STEPS = 4096`, all single-consumer,
    zero `#impure` barriers, and at most one distinct `#mayFailPure` failure tag. -/
def chainFusible (metas : List GuardedStageMeta) : Bool :=
  2 ≤ metas.length &&
  metas.length ≤ MAX_FUSED_CHAIN_STEPS &&
  (checkStagesEffects .none metas).isSome

/-- A fallible row-level step (covering both fallible `map` and fallible `where`).
    Returns `Except.error tag` on failure, `Except.ok none` when filtered out,
    or `Except.ok (some y)` when an output row is emitted. -/
abbrev FallibleRowStep (α : Type) := α → Except Nat (Option α)

/-- Soundness invariant linking a fallible row step to its declared failure tag `tag`:
    whenever the step fails, its error code equals `tag`. -/
def HasFailTag {α : Type} (tag : Nat) (step : FallibleRowStep α) : Prop :=
  ∀ (x : α) (e : Nat), step x = Except.error e → e = tag

/-- Pure row step wrapped into `FallibleRowStep`: never fails, so it satisfies
    `HasFailTag tag` vacuously for every `tag`. -/
def pureRowStep {α : Type} (f : α → Option α) : FallibleRowStep α :=
  fun x => Except.ok (f x)

theorem pureRowStep_hasFailTag {α : Type} (tag : Nat) (f : α → Option α) :
    HasFailTag tag (pureRowStep f) := by
  intro x e h
  cases h

/-- Unfused single-stage fallible batch evaluation: processes all rows of `xs`
    left-to-right, short-circuiting on the first failure. -/
def evalFallibleStage {α : Type} (step : FallibleRowStep α) : List α → Except Nat (List α)
  | [] => Except.ok []
  | x :: rest =>
    match step x with
    | Except.error e => Except.error e
    | Except.ok none => evalFallibleStage step rest
    | Except.ok (some y) =>
      match evalFallibleStage step rest with
      | Except.error e => Except.error e
      | Except.ok ys => Except.ok (y :: ys)

/-- Unfused multi-stage fallible pipeline: evaluates each stage over the entire
    intermediate batch before invoking the next stage. -/
def evalFallibleUnfused {α : Type} : List (FallibleRowStep α) → List α → Except Nat (List α)
  | [], xs => Except.ok xs
  | step :: rest, xs =>
    match evalFallibleStage step xs with
    | Except.error e => Except.error e
    | Except.ok mid => evalFallibleUnfused rest mid

/-- Single-element fused fallible composition of a chain of row steps. -/
def runFallibleRowChain {α : Type} : List (FallibleRowStep α) → α → Except Nat (Option α)
  | [], x => Except.ok (some x)
  | step :: rest, x =>
    match step x with
    | Except.error e => Except.error e
    | Except.ok none => Except.ok none
    | Except.ok (some y) => runFallibleRowChain rest y

/-- Fused single-pass fallible pipeline: runs the entire row chain on each element
    before advancing to the next input element. -/
def evalFallibleFused {α : Type} (steps : List (FallibleRowStep α)) (xs : List α) :
    Except Nat (List α) :=
  evalFallibleStage (runFallibleRowChain steps) xs

/-- Every error raised by `evalFallibleStage step xs` equals `tag` when `HasFailTag tag step`. -/
theorem evalFallibleStage_error_tag {α : Type} (tag : Nat) (step : FallibleRowStep α)
    (htag : HasFailTag tag step) (xs : List α) (e : Nat)
    (herr : evalFallibleStage step xs = Except.error e) : e = tag := by
  induction xs with
  | nil =>
    cases herr
  | cons x rest ih =>
    simp only [evalFallibleStage] at herr
    cases hx : step x with
    | error e' =>
      rw [hx] at herr
      injection herr with heq
      subst heq
      exact htag x e' hx
    | ok opt =>
      rw [hx] at herr
      cases opt with
      | none => exact ih herr
      | some y =>
        cases hrest : evalFallibleStage step rest with
        | error e' =>
          rw [hrest] at herr
          injection herr with heq
          subst heq
          exact ih hrest
        | ok ys =>
          rw [hrest] at herr
          cases herr

/-- Every error raised by `runFallibleRowChain steps x` equals `tag` when all stages
    in `steps` satisfy `HasFailTag tag`. -/
theorem runFallibleRowChain_hasFailTag {α : Type} (tag : Nat) (steps : List (FallibleRowStep α))
    (hall : ∀ s, s ∈ steps → HasFailTag tag s) :
    HasFailTag tag (runFallibleRowChain steps) := by
  induction steps with
  | nil =>
    intro x e h
    cases h
  | cons s rest ih =>
    intro x e h
    simp only [runFallibleRowChain] at h
    cases hx : s x with
    | error e' =>
      rw [hx] at h
      injection h with heq
      subst heq
      exact hall s (List.Mem.head rest) x e' hx
    | ok opt =>
      rw [hx] at h
      cases opt with
      | none => cases h
      | some y =>
        exact ih (fun s' hs' => hall s' (List.Mem.tail s hs')) y e h

/-- Two-Stage Same-Tag Fallible Fusion Lemma:
    If both `s1` and `s2` can only fail with the same deterministic tag `tag`, then
    fusing `s1` followed by `s2` into a single pass produces the **exact same**
    `Except Nat (List α)` outcome as running `s1` to completion then `s2`. -/
theorem evalFallible_two_stage_fuse_sound {α : Type} (tag : Nat)
    (s1 s2 : FallibleRowStep α)
    (h1 : HasFailTag tag s1) (h2 : HasFailTag tag s2) (xs : List α) :
    evalFallibleStage (fun x =>
      match s1 x with
      | Except.error e => Except.error e
      | Except.ok none => Except.ok none
      | Except.ok (some y) => s2 y) xs =
    (match evalFallibleStage s1 xs with
      | Except.error e => Except.error e
      | Except.ok mid => evalFallibleStage s2 mid) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [evalFallibleStage]
    cases hx : s1 x with
    | error e =>
      simp
    | ok opt =>
      cases opt with
      | none =>
        simpa using ih
      | some y =>
        simp only []
        cases hy : s2 y with
        | error e2 =>
          have he2 : e2 = tag := h2 y e2 hy
          cases hrest1 : evalFallibleStage s1 rest with
          | error e1 =>
            have he1 : e1 = tag := evalFallibleStage_error_tag tag s1 h1 rest e1 hrest1
            simp [he1, he2]
          | ok ys =>
            simp [evalFallibleStage, hy]
        | ok opt2 =>
          cases opt2 with
          | none =>
            cases hrest1 : evalFallibleStage s1 rest with
            | error e1 =>
              rw [hrest1] at ih
              simpa [evalFallibleStage, hy] using ih
            | ok ys =>
              rw [hrest1] at ih
              simpa [evalFallibleStage, hy] using ih
          | some z =>
            cases hrest1 : evalFallibleStage s1 rest with
            | error e1 =>
              rw [hrest1] at ih
              simp only [] at ih
              rw [ih]
            | ok ys =>
              rw [hrest1] at ih
              simp only [evalFallibleStage, hy]
              rw [ih]

/-- Main Multi-Stage Fallible Fusion Theorem:
    For ANY chain of fallible `map`/`where` stages sharing a single deterministic
    failure tag `tag`, single-pass `evalFallibleFused` produces the exact same
    `Except Nat (List α)` result as stage-by-stage `evalFallibleUnfused`. -/
theorem evalFallibleFused_eq_unfused {α : Type} (tag : Nat)
    (steps : List (FallibleRowStep α))
    (hall : ∀ s, s ∈ steps → HasFailTag tag s)
    (xs : List α) :
    evalFallibleFused steps xs = evalFallibleUnfused steps xs := by
  induction steps generalizing xs with
  | nil =>
    simp only [evalFallibleFused, evalFallibleUnfused]
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [evalFallibleStage]
      rw [ih]
      rfl
  | cons s rest ih =>
    have hs : HasFailTag tag s := hall s (List.Mem.head rest)
    have hrest : ∀ s', s' ∈ rest → HasFailTag tag s' :=
      fun s' hs' => hall s' (List.Mem.tail s hs')
    have hchain : HasFailTag tag (runFallibleRowChain rest) :=
      runFallibleRowChain_hasFailTag tag rest hrest
    have htwo := evalFallible_two_stage_fuse_sound tag s (runFallibleRowChain rest) hs hchain xs
    simp only [evalFallibleFused, evalFallibleUnfused]
    have hstep_eq : runFallibleRowChain (s :: rest) =
        (fun x =>
          match s x with
          | Except.error e => Except.error e
          | Except.ok none => Except.ok none
          | Except.ok (some y) => runFallibleRowChain rest y) := rfl
    rw [hstep_eq, htwo]
    cases hsxs : evalFallibleStage s xs with
    | error e => rfl
    | ok mid =>
      exact ih hrest mid

/-! ============================================================================
    Part 5: Impure Observable Effect-Trace Semantics & Pure-Chain Preservation
    ============================================================================ -/

/-- Observable I/O / side-effect event tagging the stage ID and element payload. -/
structure EffectEvent (α : Type) where
  stageId : Nat
  payload : α
  deriving DecidableEq, Repr

/-- An effectful map stage emitting an observable trace `log x` alongside `fn x`. -/
structure TracedStage (α : Type) where
  fn  : α → α
  log : α → List (EffectEvent α)

/-- Unfused execution of a single traced stage across a list, concatenating all
    element traces in stage order. -/
def evalTracedStage {α : Type} (st : TracedStage α) : List α → List α × List (EffectEvent α)
  | [] => ([], [])
  | x :: rest =>
    let (ys, tr) := evalTracedStage st rest
    (st.fn x :: ys, st.log x ++ tr)

/-- Unfused two-stage traced pipeline: stage 1 runs to completion (emitting all
    stage-1 events), then stage 2 runs on the output (emitting all stage-2 events). -/
def evalTracedTwoUnfused {α : Type} (s1 s2 : TracedStage α) (xs : List α) :
    List α × List (EffectEvent α) :=
  let (mid, t1) := evalTracedStage s1 xs
  let (out, t2) := evalTracedStage s2 mid
  (out, t1 ++ t2)

/-- Fused two-stage traced pipeline: each element runs stage 1 then stage 2 immediately,
    interleaving stage-1 and stage-2 events per element. -/
def evalTracedTwoFused {α : Type} (s1 s2 : TracedStage α) : List α → List α × List (EffectEvent α)
  | [] => ([], [])
  | x :: rest =>
    let y := s1.fn x
    let z := s2.fn y
    let (zs, tr) := evalTracedTwoFused s1 s2 rest
    (z :: zs, s1.log x ++ s2.log y ++ tr)

/-- Pure-stage helper: a stage with empty trace (`∀ x, st.log x = []`) produces
    an empty batch trace and maps `st.fn`. -/
theorem evalTracedStage_pure {α : Type} (st : TracedStage α)
    (hpure : ∀ x, st.log x = []) (xs : List α) :
    evalTracedStage st xs = (xs.map st.fn, []) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [evalTracedStage, ih, hpure]

/-- Pure-Chain Trace Preservation Theorem:
    When both stages are pure (`log x = []`), fused and unfused execution produce
    both the exact same output list AND the exact same observable effect trace (`[]`). -/
theorem evalTracedTwo_pure_equiv {α : Type} (s1 s2 : TracedStage α)
    (h1 : ∀ x, s1.log x = []) (h2 : ∀ x, s2.log x = []) (xs : List α) :
    evalTracedTwoFused s1 s2 xs = evalTracedTwoUnfused s1 s2 xs := by
  have huf : evalTracedTwoUnfused s1 s2 xs = ((xs.map s1.fn).map s2.fn, []) := by
    simp [evalTracedTwoUnfused, evalTracedStage_pure s1 h1, evalTracedStage_pure s2 h2]
  have hf : ∀ ys : List α, evalTracedTwoFused s1 s2 ys = ((ys.map s1.fn).map s2.fn, []) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      simp [evalTracedTwoFused, ih, h1, h2]
  rw [hf xs, huf]

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample Theorems
            (Proving Strict Necessity of Every Fusion Side Condition)
    ============================================================================ -/

/-- Negative Control 1 (Distinct Failure Tags Break Fallible Fusion):
    If stage 1 can fail with `tag = 1` on `x = 2` and stage 2 can fail with `tag = 2`
    on `x = 1`, then on `[1, 2]`:
      - Unfused returns `Except.error 1` (stage 1 fails on element `2` before stage 2 runs)
      - Fused returns `Except.error 2` (element `1` enters stage 2 immediately and fails)
    Hence the same-failure-tag guard (`checkExtendEffect`) is strictly necessary. -/
theorem neg_ctrl_1_distinct_fail_tags_break_fusion :
    ∃ (s1 s2 : FallibleRowStep Nat) (xs : List Nat),
      HasFailTag 1 s1 ∧
      HasFailTag 2 s2 ∧
      evalFallibleFused [s1, s2] xs ≠ evalFallibleUnfused [s1, s2] xs := by
  refine ⟨
    (fun x => if x == 2 then Except.error 1 else Except.ok (some x)),
    (fun x => if x == 1 then Except.error 2 else Except.ok (some x)),
    [1, 2], ?_, ?_, ?_⟩
  · intro x e h
    cases hx : (x == 2) <;> simp [hx] at h
    exact h.symm
  · intro x e h
    cases hx : (x == 1) <;> simp [hx] at h
    exact h.symm
  · intro h
    cases h

/-- Negative Control 2 (Impure Effect Reordering Breaks Observable Trace):
    Fusing two impure stages on `[1, 2]` interleaves their observable I/O traces
    (`[e1(1), e2(1), e1(2), e2(2)] ≠ [e1(1), e1(2), e2(1), e2(2)]`).
    Hence the `#impure` barrier guard is strictly necessary. -/
theorem neg_ctrl_2_impure_effect_reordering_breaks_trace :
    ∃ (s1 s2 : TracedStage Nat) (xs : List Nat),
      (evalTracedTwoFused s1 s2 xs).2 ≠ (evalTracedTwoUnfused s1 s2 xs).2 := by
  refine ⟨
    { fn := id, log := fun x => [{ stageId := 1, payload := x }] },
    { fn := id, log := fun x => [{ stageId := 2, payload := x }] },
    [1, 2], ?_⟩
  decide

/-- Negative Control 3 (Catamorphism Fusion Fails Without Homomorphism Condition):
    Dropping `∀ a r, h (f a r) = g a (h r)` breaks `h (cata f b xs) = cata g (h b) xs`.
    Concrete witness: `h(r) = r * r`, `f = (· + ·)`, `g = (· + ·)`, `b = 0`, `xs = [1, 1]`
    gives `(1 + 1)^2 = 4 ≠ 2 = 1 + 1`. -/
theorem neg_ctrl_3_cata_fusion_fails_without_homomorphism :
    ∃ (h : Nat → Nat) (f g : Nat → Nat → Nat) (b : Nat) (xs : List Nat),
      h b = b ∧ h (cata f b xs) ≠ cata g (h b) xs := by
  refine ⟨(fun r => r * r), (· + ·), (· + ·), 0, [1, 1], rfl, ?_⟩
  decide

/-- Negative Control 4 (Catamorphism Fusion Fails Without Base-Case Condition):
    Dropping `h b = c` breaks `h (cata f b xs) = cata g c xs` even when the step
    homomorphism holds everywhere (`h = id`, `b = 0`, `c = 1`, `xs = []`). -/
theorem neg_ctrl_4_cata_fusion_fails_without_base_condition :
    ∃ (h : Nat → Nat) (f g : Nat → Nat → Nat) (b c : Nat) (xs : List Nat),
      (∀ a r, h (f a r) = g a (h r)) ∧ h (cata f b xs) ≠ cata g c xs := by
  refine ⟨id, (· + ·), (· + ·), 0, 1, [], fun _ _ => rfl, ?_⟩
  decide

/-- Negative Control 5 (Multi-Consumer Stage Rejected by `chainFusible`):
    A 2-stage pure pipeline where stage 1 has `singleConsumer = false` (fan-out > 1)
    is rejected by `chainFusible`, preventing unsound elimination of a shared buffer. -/
theorem neg_ctrl_5_multi_consumer_rejected_by_guard :
    chainFusible [
      { effect := .pure, singleConsumer := false },
      { effect := .pure, singleConsumer := true }
    ] = false := rfl

/-- Negative Control 6 (Distinct Failure Tags & Impure Barriers Rejected by `chainFusible`):
    Both mixed failure tags (`mayFailPure 1` + `mayFailPure 2`) and impure barriers
    (`impure 0`) are rejected by `chainFusible`. -/
theorem neg_ctrl_6_incompatible_effects_rejected_by_guard :
    chainFusible [
      { effect := .mayFailPure 1, singleConsumer := true },
      { effect := .mayFailPure 2, singleConsumer := true }
    ] = false ∧
    chainFusible [
      { effect := .pure, singleConsumer := true },
      { effect := .impure 0, singleConsumer := true }
    ] = false := ⟨rfl, rfl⟩

/-- Negative Control 7 (Non-Associative `foldl` vs `foldr` Swap Is Unsound):
    Deforesting a left fold into a right fold without associativity/commutativity
    changes the result on subtraction: `foldl (· - ·) 0 [1, 2] = -3 ≠ -1 = cata (· - ·) 0 [1, 2]`. -/
theorem neg_ctrl_7_non_associative_foldl_cata_swap_unsound :
    ([1, 2] : List Int).foldl (· - ·) 0 ≠ cata (· - ·) (0 : Int) [1, 2] := by
  decide

/-- Negative Control 8 (Chain Cap Boundary Rejects Oversized Chains):
    A chain of `MAX_FUSED_CHAIN_STEPS + 1 = 4097` pure single-consumer stages is
    rejected by `chainFusible`, enforcing the anti-OOM bound. -/
theorem neg_ctrl_8_chain_cap_boundary_rejected :
    chainFusible (List.replicate (MAX_FUSED_CHAIN_STEPS + 1)
      { effect := .pure, singleConsumer := true }) = false := by
  unfold chainFusible
  rw [List.length_replicate]
  have h : decide (MAX_FUSED_CHAIN_STEPS + 1 ≤ MAX_FUSED_CHAIN_STEPS) = false := rfl
  rw [h, Bool.and_false, Bool.false_and]

/-! ============================================================================
    Part 7: Executable Finite Kernel Witnesses (`rfl` / `decide`) & Master
            End-to-End Soundness Theorem
    ============================================================================ -/

/-- Witness 1: 4-stage `map -> where -> map -> foldl` pipeline deforestation on a concrete list. -/
theorem witness_1_four_stage_map_where_foldl :
    let stages : List (StageOp Int) :=
      [ .map (fun x => x * 3),
        .where_ (fun x => x > 5),
        .map (fun x => x + 1) ]
    let xs : List Int := [1, 2, 3, 4, 5]
    (runPipelineFused stages (.foldl (· + ·) 0) xs).val =
      (runPipelineUnfused stages (.foldl (· + ·) 0) xs).val ∧
    (runPipelineFused stages (.foldl (· + ·) 0) xs).val = 46 ∧
    (runPipelineFused stages (.foldl (· + ·) 0) xs).allocs = 0 ∧
    (runPipelineUnfused stages (.foldl (· + ·) 0) xs).allocs = 3 := by
  decide

/-- Witness 2: Single-loop `Array` builder (`map -> where -> Array.push`) exact equality. -/
theorem witness_2_array_builder_map_where_exact :
    let arr : Array Nat := #[1, 2, 3, 4, 5, 6]
    (fusedArrayChainBuilder [.map (fun x => x * x), .where_ (fun x => x % 2 == 0)] arr).val =
      #[4, 16, 36] ∧
    (fusedArrayChainBuilder [.map (fun x => x * x), .where_ (fun x => x % 2 == 0)] arr).val =
      ((arr.map (fun x => x * x)).filter (fun x => x % 2 == 0)) := by
  dsimp only
  have h := fusedArrayMapWhereBuilder_eq_unfused
    (fun x => x * x) (fun x => x % 2 == 0) #[1, 2, 3, 4, 5, 6]
  refine ⟨?_, h⟩
  rw [h]
  apply Array.ext'
  simp only [Array.toList_filter, Array.toList_map]
  rfl

/-- Witness 3: `flatMap -> map -> where -> foldl` deforestation exact equality. -/
theorem witness_3_flatMap_map_where_foldl :
    let stages : List (StageOp Nat) :=
      [ .flatMap (fun x => [x, x + 10]),
        .map (fun x => x * 2),
        .where_ (fun x => x ≥ 20) ]
    let xs : List Nat := [1, 2, 3]
    (runPipelineFused stages (.foldl (· + ·) 0) xs).val =
      (runPipelineUnfused stages (.foldl (· + ·) 0) xs).val ∧
    (runPipelineFused stages (.foldl (· + ·) 0) xs).val = 72 := by
  decide

/-- Witness 4: Same-tag fallible 2-stage pipeline (`mayFailPure 7`) matches on both
    succeeding and failing inputs. -/
theorem witness_4_same_tag_fallible_fusion :
    let s1 : FallibleRowStep Nat :=
      fun x => if x == 0 then Except.error 7 else Except.ok (some (x + 1))
    let s2 : FallibleRowStep Nat :=
      fun x => if x > 10 then Except.error 7 else if x % 2 == 0 then Except.ok (some x) else Except.ok none
    evalFallibleFused [s1, s2] [1, 2, 3, 4] = evalFallibleUnfused [s1, s2] [1, 2, 3, 4] ∧
    evalFallibleFused [s1, s2] [1, 2, 3, 4] = Except.ok [2, 4] ∧
    evalFallibleFused [s1, s2] [12, 0] = evalFallibleUnfused [s1, s2] [12, 0] ∧
    evalFallibleFused [s1, s2] [12, 0] = Except.error 7 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Witness 5: Short-cut deforestation (`cata` / `rangeProducer`) fused sum over `[1, 6)`. -/
theorem witness_5_range_cata_shortcut :
    cata (fun x acc => x * x + acc) 0 (build (rangeProducer 1 5)) =
      rangeProducer 1 5 (fun x acc => x * x + acc) 0 ∧
    rangeProducer 1 5 (fun x acc => x * x + acc) 0 = 55 := by
  decide

/-- Master End-to-End Catamorphism & Stream Fusion Soundness Theorem:
    Unifies algebraic catamorphism fusion, multi-stage `map`/`where`/`flatMap`/`fold`
    deforestation with zero intermediate allocations, exact `Array`-builder & `Array`-fold
    single-loop equivalence, and same-tag fallible pipeline soundness. -/
theorem catamorphism_stream_fuse_master_soundness
    {α β : Type}
    (stages : List (StageOp α))
    (step : β → α → β) (init : β)
    (xs : List α) (arr : Array α)
    (tag : Nat) (fsteps : List (FallibleRowStep α))
    (hftag : ∀ s, s ∈ fsteps → HasFailTag tag s) :
    (runPipelineFused stages (.foldl step init) xs).val =
      (runPipelineUnfused stages (.foldl step init) xs).val ∧
    (runPipelineFused stages (.foldl step init) xs).allocs = 0 ∧
    (fusedArrayChainFold stages step init arr).val =
      (unfusedArrayChainFold stages step init arr).val ∧
    (fusedArrayChainBuilder stages arr).val =
      (evalArrayStagesUnfused stages arr).val ∧
    evalFallibleFused fsteps xs = evalFallibleUnfused fsteps xs :=
  ⟨ runPipelineFused_val_eq_unfused stages (.foldl step init) xs,
    (runPipelineFused_zero_allocs stages (.foldl step init) xs).1,
    fusedArrayChainFold_eq_unfused stages step init arr,
    fusedArrayChainBuilder_eq_unfused stages arr,
    evalFallibleFused_eq_unfused tag fsteps hftag xs ⟩

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.cata_fusion' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.cata_fusion

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.cata_build_fusion' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.cata_build_fusion

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.foldl_eq_cata_cont' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.foldl_eq_cata_cont

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.runPipelineFused_val_eq_unfused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.runPipelineFused_val_eq_unfused

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.fusedArrayChainFold_eq_unfused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.fusedArrayChainFold_eq_unfused

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.fusedArrayChainBuilder_eq_unfused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.fusedArrayChainBuilder_eq_unfused

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.evalFallibleFused_eq_unfused' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.evalFallibleFused_eq_unfused

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.evalTracedTwo_pure_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.evalTracedTwo_pure_equiv

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.neg_ctrl_1_distinct_fail_tags_break_fusion' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.neg_ctrl_1_distinct_fail_tags_break_fusion

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.neg_ctrl_2_impure_effect_reordering_breaks_trace' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.neg_ctrl_2_impure_effect_reordering_breaks_trace

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.catamorphism_stream_fuse_master_soundness' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.catamorphism_stream_fuse_master_soundness

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.witness_1_four_stage_map_where_foldl' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.witness_1_four_stage_map_where_foldl

/-- info: 'ZedVerify.CatamorphismStreamFuseSound.witness_2_array_builder_map_where_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CatamorphismStreamFuseSound.witness_2_array_builder_map_where_exact

end ZedVerify.CatamorphismStreamFuseSound
