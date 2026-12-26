/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Initial Algebra (μF) Catamorphism `.fold(alg)` Fusion Eliminating
  Intermediate Recursive Tree Allocations

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/InitialAlgebraCatamorphismFusionSound.lean
  Compiler Grounding:
    - zed/selfhost/check/rec_fold/fold.zed
    - zed/selfhost/check/rec_fold/map.zed
    - zed/selfhost/zir/rec.zed
    - zed/selfhost/zir/rec/eval.zed
    - zed/selfhost/zir/rec/eval_tour.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — General Initial Algebra (`Mu S P`) Catamorphism:
             Computation (Lambek/β), Initiality (Uniqueness), Reflection (η),
             Algebra-Homomorphism Fusion (Acid-Rain), and Banana-Split
    Part 2 — Parameterized Recursive Tree (`MuTree α`), `.fold(alg)` & `.map(f)`:
             Structural Mutual Induction Principle, Map-as-Fold, Map-Fold Fusion,
             Map-Map Fusion, Multi-Stage Chain Fusion, Distributive Structural-Transform
             Fusion, Banana-Split, and Fuel-Bounded Hylomorphism Deforestation
    Part 3 — Allocation-Instrumented Tree Pipeline IR & Zero-Allocation Soundness:
             Exact Value Preservation and `allocNodes = 0` vs. `k * nodeCount ≥ 1`
    Part 4 — Flat-Arena Constant-Stack Euler-Tour Machine (`stepEuler` / `runEulerSteps`):
             Exact Iterative-Recursive Bisimulation and Fused Zero-Slot Allocation
    Part 5 — Effect Discipline, Fusion Guard, Pure Trace Preservation, and
             Fallible-Algebra (`Except`) Total-Mapper Fusion Soundness
    Part 6 — Five Constructive Negative-Control Counterexample / Refutation Theorems
    Part 7 — Executable Finite Kernel Witnesses (`rfl`) & Master Soundness Theorem
    Part 8 — Zero-Trust Axiom Audit (`#print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/InitialAlgebraCatamorphismFusionSound.lean
-/

namespace ZedVerify.InitialAlgebraCatamorphismFusionSound

/-! ============================================================================
    Part 1: General Initial Algebra (`Mu S P`) Catamorphism & Universal Laws
    ============================================================================ -/

/-- General polynomial / container initial algebra `μF` for shape type `S`
    and position family `P : S → Type`. -/
inductive Mu (S : Type) (P : S → Type) : Type where
  | in_ : (s : S) → (P s → Mu S P) → Mu S P

/-- An `F`-algebra over carrier `A` for container `(S, P)`. -/
abbrev FAlg (S : Type) (P : S → Type) (A : Type) : Type :=
  (s : S) → (P s → A) → A

/-- Structural catamorphism (`cata alg : μF → A`), the unique `F`-algebra
    homomorphism out of the initial algebra `(Mu S P, Mu.in_)`. -/
def cata {S : Type} {P : S → Type} {A : Type} (alg : FAlg S P A) : Mu S P → A
  | Mu.in_ s k => alg s (fun p => cata alg (k p))

/-- Lambek / β-computation law for `cata`. -/
theorem cata_beta {S : Type} {P : S → Type} {A : Type}
    (alg : FAlg S P A) (s : S) (k : P s → Mu S P) :
    cata alg (Mu.in_ s k) = alg s (fun p => cata alg (k p)) :=
  rfl

/-- An `F`-algebra homomorphism predicate from `algA` to `algB`. -/
def IsAlgHom {S : Type} {P : S → Type} {A B : Type}
    (h : A → B) (algA : FAlg S P A) (algB : FAlg S P B) : Prop :=
  ∀ (s : S) (k : P s → A), h (algA s k) = algB s (fun p => h (k p))

/-- Initiality (uniqueness) of `μF`: any `F`-algebra homomorphism from
    `(Mu S P, Mu.in_)` into `(A, alg)` equals `cata alg` pointwise. -/
theorem cata_unique {S : Type} {P : S → Type} {A : Type}
    (alg : FAlg S P A) (h : Mu S P → A)
    (hhom : IsAlgHom h Mu.in_ alg) :
    ∀ t : Mu S P, h t = cata alg t := by
  intro t
  induction t with
  | in_ s k ih =>
    rw [hhom s k, cata_beta]
    congr
    funext p
    exact ih p

/-- Reflection (η) law: folding with the initial constructor algebra `Mu.in_`
    is the identity function. -/
theorem cata_reflection {S : Type} {P : S → Type} (t : Mu S P) :
    cata Mu.in_ t = t := by
  have hid : IsAlgHom (fun x : Mu S P => x) Mu.in_ Mu.in_ := by
    intro s k
    rfl
  exact (cata_unique Mu.in_ (fun x => x) hid t).symm

/-- Fundamental Catamorphism Fusion Law (Acid-Rain / Algebra-Homomorphism Fusion):
    if `h : A → B` is an `F`-algebra homomorphism from `algA` to `algB`, then
    `h ∘ cata algA` fuses into `cata algB` without constructing intermediate `A` values. -/
theorem cata_fusion {S : Type} {P : S → Type} {A B : Type}
    (h : A → B) (algA : FAlg S P A) (algB : FAlg S P B)
    (hhom : IsAlgHom h algA algB) :
    ∀ t : Mu S P, h (cata algA t) = cata algB t := by
  apply cata_unique algB (fun t => h (cata algA t))
  intro s k
  dsimp only
  rw [cata_beta, hhom s (fun p => cata algA (k p))]

/-- Product algebra for Banana-Split (parallel dual catamorphism fusion). -/
def prodAlg {S : Type} {P : S → Type} {A B : Type}
    (algA : FAlg S P A) (algB : FAlg S P B) : FAlg S P (A × B) :=
  fun s k => (algA s (fun p => (k p).1), algB s (fun p => (k p).2))

/-- Banana-Split theorem: two independent catamorphisms over the same `μF` tree
    fuse into a single traversal returning the pair of results. -/
theorem cata_banana_split {S : Type} {P : S → Type} {A B : Type}
    (algA : FAlg S P A) (algB : FAlg S P B) (t : Mu S P) :
    (cata algA t, cata algB t) = cata (prodAlg algA algB) t := by
  apply cata_unique (prodAlg algA algB) (fun x => (cata algA x, cata algB x))
  intro s k
  rfl

/-! ============================================================================
    Part 2: Parameterized Recursive Tree (`MuTree α`), `.fold(alg)`, `.map(f)`,
            Multi-Stage Fusion, Structural-Transform Fusion & Hylomorphisms
    ============================================================================ -/

/-- Concrete parameterized initial-algebra recursive tree mirroring Zed's
    recursive ADT representation: a variant tag, a scalar payload of type `α`,
    and a finite ordered list of recursive children. -/
inductive MuTree (α : Type) : Type where
  | node : Nat → α → List (MuTree α) → MuTree α

mutual
  /-- Structural induction principle for the nested inductive type `MuTree α`. -/
  theorem muTree_ind {α : Type} {P : MuTree α → Prop} {Q : List (MuTree α) → Prop}
      (hnode : ∀ tag a cs, Q cs → P (MuTree.node tag a cs))
      (hnil : Q [])
      (hcons : ∀ c cs, P c → Q cs → Q (c :: cs)) :
      ∀ t, P t
    | MuTree.node tag a cs => hnode tag a cs (muTreeList_ind hnode hnil hcons cs)

  /-- Mutual list induction companion for `muTree_ind`. -/
  theorem muTreeList_ind {α : Type} {P : MuTree α → Prop} {Q : List (MuTree α) → Prop}
      (hnode : ∀ tag a cs, Q cs → P (MuTree.node tag a cs))
      (hnil : Q [])
      (hcons : ∀ c cs, P c → Q cs → Q (c :: cs)) :
      ∀ cs, Q cs
    | [] => hnil
    | c :: cs => hcons c cs (muTree_ind hnode hnil hcons c) (muTreeList_ind hnode hnil hcons cs)
end

/-- A `MuTree` fold algebra `(tag, payload, childResults) → result`, matching
    Zed's `FoldAlg` signature in `zed/selfhost/zir/rec/eval.zed`. -/
abbrev TreeAlg (α β : Type) : Type :=
  Nat → α → List β → β

mutual
  /-- Structural catamorphism `t.fold(alg)` over `MuTree α`. -/
  def foldTree {α β : Type} (alg : TreeAlg α β) : MuTree α → β
    | MuTree.node tag a cs => alg tag a (foldTreeList alg cs)

  /-- Structural helper mapping `foldTree alg` across a child list. -/
  def foldTreeList {α β : Type} (alg : TreeAlg α β) : List (MuTree α) → List β
    | [] => []
    | c :: cs => foldTree alg c :: foldTreeList alg cs
end

/-- `foldTreeList alg` agrees pointwise with `List.map (foldTree alg)`. -/
theorem foldTreeList_eq_map {α β : Type} (alg : TreeAlg α β) (cs : List (MuTree α)) :
    foldTreeList alg cs = cs.map (foldTree alg) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [foldTreeList, ih]

mutual
  /-- Functorial payload map `t.map(f)` over `MuTree α` (allocates a fresh tree). -/
  def mapTree {α β : Type} (f : α → β) : MuTree α → MuTree β
    | MuTree.node tag a cs => MuTree.node tag (f a) (mapTreeList f cs)

  /-- Structural helper mapping `mapTree f` across a child list. -/
  def mapTreeList {α β : Type} (f : α → β) : List (MuTree α) → List (MuTree β)
    | [] => []
    | c :: cs => mapTree f c :: mapTreeList f cs
end

mutual
  /-- Total number of allocated nodes in a `MuTree`. -/
  def nodeCount {α : Type} : MuTree α → Nat
    | MuTree.node _ _ cs => 1 + nodeCountList cs

  /-- Sum of node counts across a list of child trees. -/
  def nodeCountList {α : Type} : List (MuTree α) → Nat
    | [] => 0
    | c :: cs => nodeCount c + nodeCountList cs
end

/-- Every `MuTree` contains at least its root node (`0 < nodeCount t`). -/
theorem nodeCount_pos {α : Type} (t : MuTree α) : 0 < nodeCount t := by
  cases t with
  | node tag a cs =>
    simp only [nodeCount]
    omega

/-- `mapTree f` preserves exact node count. -/
theorem mapTree_nodeCount {α β : Type} (f : α → β) (t : MuTree α) :
    nodeCount (mapTree f t) = nodeCount t := by
  refine muTree_ind
    (P := fun x => nodeCount (mapTree f x) = nodeCount x)
    (Q := fun l => nodeCountList (mapTreeList f l) = nodeCountList l)
    ?_ rfl ?_ t
  · intro tag a cs hcs
    simp only [mapTree, nodeCount, hcs]
  · intro c cs hc hcs
    simp only [mapTreeList, nodeCountList, hc, hcs]

/-- Composed algebra for fusing `t.map(f).fold(alg)` into a single `t.fold(fuseMapAlg f alg)`. -/
def fuseMapAlg {α β γ : Type} (f : α → β) (alg : TreeAlg β γ) : TreeAlg α γ :=
  fun tag a cs => alg tag (f a) cs

/-- `mapTree f` is itself a `MuTree` catamorphism constructing `MuTree β`. -/
theorem mapTree_eq_foldTree {α β : Type} (f : α → β) (t : MuTree α) :
    mapTree f t = foldTree (fun tag a cs => MuTree.node tag (f a) cs) t := by
  refine muTree_ind
    (P := fun x => mapTree f x = foldTree (fun tag a cs => MuTree.node tag (f a) cs) x)
    (Q := fun l => mapTreeList f l = foldTreeList (fun tag a cs => MuTree.node tag (f a) cs) l)
    ?_ rfl ?_ t
  · intro tag a cs hcs
    simp only [mapTree, foldTree, hcs]
  · intro c cs hc hcs
    simp only [mapTreeList, foldTreeList, hc, hcs]

/-- Core Map-Fold Catamorphism Fusion Theorem (`t.map(f).fold(alg) = t.fold(fuseMapAlg f alg)`):
    eliminates the intermediate `MuTree β` allocation completely. -/
theorem map_fold_fusion {α β γ : Type} (f : α → β) (alg : TreeAlg β γ) (t : MuTree α) :
    foldTree alg (mapTree f t) = foldTree (fuseMapAlg f alg) t := by
  refine muTree_ind
    (P := fun x => foldTree alg (mapTree f x) = foldTree (fuseMapAlg f alg) x)
    (Q := fun l => foldTreeList alg (mapTreeList f l) = foldTreeList (fuseMapAlg f alg) l)
    ?_ rfl ?_ t
  · intro tag a cs hcs
    simp only [mapTree, foldTree, fuseMapAlg, hcs]
  · intro c cs hc hcs
    simp only [mapTreeList, foldTreeList, hc, hcs]

/-- Functorial Map-Map Fusion Theorem (`t.map(f).map(g) = t.map(g ∘ f)`). -/
theorem map_map_fusion {α β γ : Type} (f : α → β) (g : β → γ) (t : MuTree α) :
    mapTree g (mapTree f t) = mapTree (fun a => g (f a)) t := by
  refine muTree_ind
    (P := fun x => mapTree g (mapTree f x) = mapTree (fun a => g (f a)) x)
    (Q := fun l => mapTreeList g (mapTreeList f l) = mapTreeList (fun a => g (f a)) l)
    ?_ rfl ?_ t
  · intro tag a cs hcs
    simp only [mapTree, hcs]
  · intro c cs hc hcs
    simp only [mapTreeList, hc, hcs]

/-- Functorial Identity Law (`t.map(id) = t`). -/
theorem map_id {α : Type} (t : MuTree α) :
    mapTree (fun a => a) t = t := by
  refine muTree_ind
    (P := fun x => mapTree (fun a => a) x = x)
    (Q := fun l => mapTreeList (fun a => a) l = l)
    ?_ rfl ?_ t
  · intro tag a cs hcs
    simp only [mapTree, hcs]
  · intro c cs hc hcs
    simp only [mapTreeList, hc, hcs]

/-- Apply a list of endomorphic mappers sequentially, allocating one intermediate
    tree per stage. -/
def applyMapChain {α : Type} : List (α → α) → MuTree α → MuTree α
  | [], t => t
  | f :: fs, t => applyMapChain fs (mapTree f t)

/-- Compose a list of scalar mappers into a single scalar function (left-to-right). -/
def composeMappers {α : Type} : List (α → α) → α → α
  | [], a => a
  | f :: fs, a => composeMappers fs (f a)

/-- Multi-stage map-chain fusion into a single `mapTree`. -/
theorem applyMapChain_eq_single_map {α : Type} (fs : List (α → α)) (t : MuTree α) :
    applyMapChain fs t = mapTree (composeMappers fs) t := by
  induction fs generalizing t with
  | nil =>
    exact (map_id t).symm
  | cons f fs ih =>
    simp only [applyMapChain]
    rw [ih (mapTree f t), map_map_fusion]
    rfl

/-- Multi-Stage Map-Chain + Fold Fusion: an arbitrary pipeline
    `t.map(f₁).map(f₂)...map(fₖ).fold(alg)` fuses into one single pass
    `t.fold(fuseMapAlg (composeMappers fs) alg)`. -/
theorem map_chain_fold_fusion {α β : Type} (fs : List (α → α)) (alg : TreeAlg α β) (t : MuTree α) :
    foldTree alg (applyMapChain fs t) = foldTree (fuseMapAlg (composeMappers fs) alg) t := by
  rw [applyMapChain_eq_single_map, map_fold_fusion]

/-- Structural-Transform Distributivity Condition:
    a consumer algebra `alg` distributes over a tree-producing algebra `phi` via
    `fusedAlg` iff folding `alg` over any `phi`-constructed layer equals applying
    `fusedAlg` directly to the folded children. -/
def DistributesOver {α β γ : Type}
    (alg : TreeAlg β γ) (phi : TreeAlg α (MuTree β)) (fusedAlg : TreeAlg α γ) : Prop :=
  ∀ (tag : Nat) (a : α) (cs : List (MuTree β)),
    foldTree alg (phi tag a cs) = fusedAlg tag a (cs.map (foldTree alg))

/-- General Structural-Transform Catamorphism Fusion:
    when `alg` distributes over a tree-building catamorphism `phi` via `fusedAlg`,
    `foldTree alg (foldTree phi t)` fuses into `foldTree fusedAlg t`, eliminating
    the entire intermediate `MuTree β` structure. -/
theorem structural_transform_fold_fusion {α β γ : Type}
    (alg : TreeAlg β γ) (phi : TreeAlg α (MuTree β)) (fusedAlg : TreeAlg α γ)
    (hdist : DistributesOver alg phi fusedAlg) (t : MuTree α) :
    foldTree alg (foldTree phi t) = foldTree fusedAlg t := by
  refine muTree_ind
    (P := fun x => foldTree alg (foldTree phi x) = foldTree fusedAlg x)
    (Q := fun l => (foldTreeList phi l).map (foldTree alg) = foldTreeList fusedAlg l)
    ?_ rfl ?_ t
  · intro tag a cs hcs
    simp only [foldTree]
    rw [hdist tag a (foldTreeList phi cs), hcs]
  · intro c cs hc hcs
    simp only [foldTreeList, List.map, hc, hcs]

/-- Product algebra for `MuTree` Banana-Split fusion. -/
def pairTreeAlg {α β γ : Type} (alg1 : TreeAlg α β) (alg2 : TreeAlg α γ) : TreeAlg α (β × γ) :=
  fun tag a cs => (alg1 tag a (cs.map Prod.fst), alg2 tag a (cs.map Prod.snd))

/-- `MuTree` Banana-Split Fusion: two independent folds over the same tree
    fuse into a single pass. -/
theorem tree_banana_split {α β γ : Type}
    (alg1 : TreeAlg α β) (alg2 : TreeAlg α γ) (t : MuTree α) :
    (foldTree alg1 t, foldTree alg2 t) = foldTree (pairTreeAlg alg1 alg2) t := by
  refine muTree_ind
    (P := fun x => (foldTree alg1 x, foldTree alg2 x) = foldTree (pairTreeAlg alg1 alg2) x)
    (Q := fun l =>
      (foldTreeList (pairTreeAlg alg1 alg2) l).map Prod.fst = foldTreeList alg1 l ∧
      (foldTreeList (pairTreeAlg alg1 alg2) l).map Prod.snd = foldTreeList alg2 l)
    ?_ ⟨rfl, rfl⟩ ?_ t
  · intro tag a cs hcs
    simp only [foldTree, pairTreeAlg, hcs.1, hcs.2]
  · intro c cs hc hcs
    constructor
    · simp only [foldTreeList, List.map, ← hc, hcs.1]
    · simp only [foldTreeList, List.map, ← hc, hcs.2]

/-- A coalgebra step unfolding a seed `σ` into `(tag, payload, childSeeds)`. -/
abbrev TreeCoalg (σ α : Type) : Type :=
  σ → Nat × α × List σ

/-- Fuel-bounded anamorphism `unfoldTree`: materializes a `MuTree α` from a seed. -/
def unfoldTree {σ α : Type} (coalg : TreeCoalg σ α) : Nat → σ → MuTree α
  | 0, s =>
    let (tag, a, _) := coalg s
    MuTree.node tag a []
  | n + 1, s =>
    let (tag, a, kids) := coalg s
    MuTree.node tag a (kids.map (unfoldTree coalg n))

/-- Deforested fuel-bounded hylomorphism `hyloTree`: fuses `unfoldTree` and
    `foldTree` into one pass allocating zero intermediate `MuTree` nodes. -/
def hyloTree {σ α β : Type} (coalg : TreeCoalg σ α) (alg : TreeAlg α β) : Nat → σ → β
  | 0, s =>
    let (tag, a, _) := coalg s
    alg tag a []
  | n + 1, s =>
    let (tag, a, kids) := coalg s
    alg tag a (kids.map (hyloTree coalg alg n))

/-- Hylomorphism Deforestation Theorem:
    `foldTree alg (unfoldTree coalg fuel seed) = hyloTree coalg alg fuel seed`. -/
theorem hylo_deforestation {σ α β : Type}
    (coalg : TreeCoalg σ α) (alg : TreeAlg α β) :
    ∀ (fuel : Nat) (s : σ),
      foldTree alg (unfoldTree coalg fuel s) = hyloTree coalg alg fuel s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s
    simp [unfoldTree, foldTree, foldTreeList, hyloTree]
  | succ n ih =>
    intro s
    simp only [unfoldTree, foldTree, hyloTree]
    rw [foldTreeList_eq_map, List.map_map]
    have hcomp : (foldTree alg ∘ unfoldTree coalg n) = hyloTree coalg alg n := by
      funext x
      exact ih x
    rw [hcomp]

/-! ============================================================================
    Part 3: Allocation-Instrumented Tree IR & Zero-Allocation Soundness
    ============================================================================ -/

/-- Allocation-instrumented evaluation result: pairs the computed value with
    the exact count of intermediate `MuTree` nodes allocated during evaluation. -/
structure AllocRes (β : Type) : Type where
  val : β
  allocNodes : Nat
  deriving Repr, DecidableEq

/-- Unfused `t.map(f).fold(alg)`: allocates `nodeCount t` intermediate nodes
    to materialize `mapTree f t`, then folds. -/
def evalUnfusedMapFold {α β γ : Type}
    (f : α → β) (alg : TreeAlg β γ) (t : MuTree α) : AllocRes γ :=
  let mid := mapTree f t
  { val := foldTree alg mid, allocNodes := nodeCount mid }

/-- Fused `t.fold(fuseMapAlg f alg)`: zero intermediate tree nodes allocated. -/
def evalFusedMapFold {α β γ : Type}
    (f : α → β) (alg : TreeAlg β γ) (t : MuTree α) : AllocRes γ :=
  { val := foldTree (fuseMapAlg f alg) t, allocNodes := 0 }

/-- Unfused Map-Fold allocates exactly `nodeCount t` intermediate tree nodes (`> 0`). -/
theorem evalUnfusedMapFold_alloc {α β γ : Type}
    (f : α → β) (alg : TreeAlg β γ) (t : MuTree α) :
    (evalUnfusedMapFold f alg t).allocNodes = nodeCount t ∧
    0 < (evalUnfusedMapFold f alg t).allocNodes := by
  simp only [evalUnfusedMapFold]
  rw [mapTree_nodeCount]
  exact ⟨rfl, nodeCount_pos t⟩

/-- Map-Fold Fusion Allocation-Elimination Soundness:
    exact value preservation AND zero intermediate tree allocations. -/
theorem evalFusedMapFold_sound {α β γ : Type}
    (f : α → β) (alg : TreeAlg β γ) (t : MuTree α) :
    (evalFusedMapFold f alg t).val = (evalUnfusedMapFold f alg t).val ∧
    (evalFusedMapFold f alg t).allocNodes = 0 ∧
    (evalFusedMapFold f alg t).allocNodes < (evalUnfusedMapFold f alg t).allocNodes := by
  refine ⟨?_, rfl, ?_⟩
  · exact (map_fold_fusion f alg t).symm
  · exact (evalUnfusedMapFold_alloc f alg t).2

/-- Unfused multi-stage map-chain evaluation accumulating every intermediate
    tree's node count. -/
def evalUnfusedMapChain {α : Type} : List (α → α) → MuTree α → AllocRes (MuTree α)
  | [], t => { val := t, allocNodes := 0 }
  | f :: fs, t =>
    let mid := mapTree f t
    let rest := evalUnfusedMapChain fs mid
    { val := rest.val, allocNodes := nodeCount mid + rest.allocNodes }

/-- Exact value and allocation count of an unfused `k`-stage map chain. -/
theorem evalUnfusedMapChain_spec {α : Type} (fs : List (α → α)) (t : MuTree α) :
    (evalUnfusedMapChain fs t).val = applyMapChain fs t ∧
    (evalUnfusedMapChain fs t).allocNodes = fs.length * nodeCount t := by
  induction fs generalizing t with
  | nil =>
    simp [evalUnfusedMapChain, applyMapChain]
  | cons f fs ih =>
    simp only [evalUnfusedMapChain, applyMapChain, List.length]
    have hrest := ih (mapTree f t)
    refine ⟨hrest.1, ?_⟩
    rw [hrest.2, mapTree_nodeCount]
    rw [Nat.succ_mul, Nat.add_comm]

/-- Unfused `k`-stage map-chain followed by `.fold(alg)`. -/
def evalUnfusedMapChainFold {α β : Type}
    (fs : List (α → α)) (alg : TreeAlg α β) (t : MuTree α) : AllocRes β :=
  let r := evalUnfusedMapChain fs t
  { val := foldTree alg r.val, allocNodes := r.allocNodes }

/-- Fused `k`-stage map-chain followed by `.fold(alg)`: zero intermediate allocations. -/
def evalFusedMapChainFold {α β : Type}
    (fs : List (α → α)) (alg : TreeAlg α β) (t : MuTree α) : AllocRes β :=
  { val := foldTree (fuseMapAlg (composeMappers fs) alg) t, allocNodes := 0 }

/-- Multi-stage Map-Chain Fold Fusion Soundness:
    exact value equivalence and elimination of all `fs.length * nodeCount t` allocations. -/
theorem evalFusedMapChainFold_sound {α β : Type}
    (fs : List (α → α)) (alg : TreeAlg α β) (t : MuTree α) :
    (evalFusedMapChainFold fs alg t).val = (evalUnfusedMapChainFold fs alg t).val ∧
    (evalFusedMapChainFold fs alg t).allocNodes = 0 ∧
    (evalUnfusedMapChainFold fs alg t).allocNodes = fs.length * nodeCount t := by
  have hspec := evalUnfusedMapChain_spec fs t
  refine ⟨?_, rfl, hspec.2⟩
  simp only [evalFusedMapChainFold, evalUnfusedMapChainFold]
  rw [hspec.1, map_chain_fold_fusion]

/-- Unfused `unfoldTree` + `foldTree` allocates the full unfolded tree. -/
def evalUnfusedHylo {σ α β : Type}
    (coalg : TreeCoalg σ α) (alg : TreeAlg α β) (fuel : Nat) (s : σ) : AllocRes β :=
  let mid := unfoldTree coalg fuel s
  { val := foldTree alg mid, allocNodes := nodeCount mid }

/-- Fused hylomorphism allocates zero intermediate tree nodes. -/
def evalFusedHylo {σ α β : Type}
    (coalg : TreeCoalg σ α) (alg : TreeAlg α β) (fuel : Nat) (s : σ) : AllocRes β :=
  { val := hyloTree coalg alg fuel s, allocNodes := 0 }

/-- Hylomorphism Allocation-Elimination Soundness. -/
theorem evalFusedHylo_sound {σ α β : Type}
    (coalg : TreeCoalg σ α) (alg : TreeAlg α β) (fuel : Nat) (s : σ) :
    (evalFusedHylo coalg alg fuel s).val = (evalUnfusedHylo coalg alg fuel s).val ∧
    (evalFusedHylo coalg alg fuel s).allocNodes = 0 ∧
    (evalFusedHylo coalg alg fuel s).allocNodes < (evalUnfusedHylo coalg alg fuel s).allocNodes := by
  refine ⟨?_, rfl, ?_⟩
  · exact (hylo_deforestation coalg alg fuel s).symm
  · exact nodeCount_pos (unfoldTree coalg fuel s)

/-! ============================================================================
    Part 4: Constant-Stack Explicit-Worklist Euler-Tour Machine
            (Mirroring `zed/selfhost/zir/rec/eval_tour.zed`)
    ============================================================================ -/

/-- Work-stack frame of Zed's constant-native-stack Euler-tour evaluator:
    `enter t` expands a node into its children followed by an `exit` frame,
    and `exit tag a arity` pops `arity` child results and contracts via `alg`. -/
inductive EulerFrame (α : Type) : Type where
  | enter : MuTree α → EulerFrame α
  | exit : Nat → α → Nat → EulerFrame α

/-- Machine state: explicit work stack and result stack (top = head of list). -/
structure EulerState (α β : Type) : Type where
  work : List (EulerFrame α)
  res : List β

/-- Pop `k` elements from the top of `stk` into `acc`, reversing them back
    into left-to-right child order. -/
def popChildrenAux {β : Type} : Nat → List β → List β → List β × List β
  | 0, acc, stk => (acc, stk)
  | _ + 1, acc, [] => (acc, [])
  | k + 1, acc, x :: stk => popChildrenAux k (x :: acc) stk

/-- Popping `rev.length` items from `rev ++ stk` prepends `rev.reverse` onto `acc`. -/
theorem popChildrenAux_append {β : Type} (rev acc stk : List β) :
    popChildrenAux rev.length acc (rev ++ stk) = (rev.reverse ++ acc, stk) := by
  induction rev generalizing acc stk with
  | nil =>
    simp [popChildrenAux]
  | cons x xs ih =>
    simp only [List.length, List.cons_append, popChildrenAux, List.reverse_cons, List.append_assoc]
    exact ih (x :: acc) stk

/-- Popping `cs.length` items pushed in reverse (`cs.reverse ++ stk`) recovers
    `(cs, stk)` in original left-to-right order. -/
theorem popChildrenAux_reverse_append {β : Type} (cs stk : List β) :
    popChildrenAux cs.length [] (cs.reverse ++ stk) = (cs, stk) := by
  have h := popChildrenAux_append cs.reverse [] stk
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h
  exact h

/-- One small-step transition of the constant-stack Euler-tour machine. -/
def stepEuler {α β : Type} (alg : TreeAlg α β) (st : EulerState α β) : EulerState α β :=
  match st.work with
  | [] => st
  | EulerFrame.enter (MuTree.node tag a cs) :: rest =>
    { work := cs.map EulerFrame.enter ++ (EulerFrame.exit tag a cs.length :: rest)
      res := st.res }
  | EulerFrame.exit tag a arity :: rest =>
    let (childRes, remRes) := popChildrenAux arity [] st.res
    { work := rest
      res := alg tag a childRes :: remRes }

/-- Execute `steps` small-step transitions of the Euler-tour machine. -/
def runEulerSteps {α β : Type} (alg : TreeAlg α β) : Nat → EulerState α β → EulerState α β
  | 0, st => st
  | n + 1, st => runEulerSteps alg n (stepEuler alg st)

/-- Sequential composition of Euler-tour machine step counts. -/
theorem runEulerSteps_add {α β : Type} (alg : TreeAlg α β) (m n : Nat) (st : EulerState α β) :
    runEulerSteps alg (m + n) st = runEulerSteps alg n (runEulerSteps alg m st) := by
  induction m generalizing st with
  | zero =>
    simp [runEulerSteps]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [runEulerSteps]
    exact ih (stepEuler alg st)

/-- Exact step count required to traverse a `MuTree`: 1 enter + 1 exit per node
    = `2 * nodeCount t`. -/
theorem euler_enter_and_list_sound {α β : Type} (alg : TreeAlg α β) :
    ∀ (t : MuTree α) (rest : List (EulerFrame α)) (stk : List β),
      runEulerSteps alg (2 * nodeCount t)
        { work := EulerFrame.enter t :: rest, res := stk } =
        { work := rest, res := foldTree alg t :: stk } := by
  refine muTree_ind
    (P := fun t => ∀ (rest : List (EulerFrame α)) (stk : List β),
      runEulerSteps alg (2 * nodeCount t)
        { work := EulerFrame.enter t :: rest, res := stk } =
        { work := rest, res := foldTree alg t :: stk })
    (Q := fun l => ∀ (r : List (EulerFrame α)) (s : List β),
      runEulerSteps alg (2 * nodeCountList l)
        { work := l.map EulerFrame.enter ++ r, res := s } =
        { work := r, res := (foldTreeList alg l).reverse ++ s })
    ?_ ?_ ?_
  · intro tag a cs hcs rest stk
    have hbudget : 2 * nodeCount (MuTree.node tag a cs) = (1 + 2 * nodeCountList cs) + 1 := by
      simp only [nodeCount]
      omega
    rw [hbudget, runEulerSteps_add, runEulerSteps_add]
    simp only [runEulerSteps, stepEuler]
    rw [hcs (EulerFrame.exit tag a cs.length :: rest) stk]
    have hlen : (foldTreeList alg cs).length = cs.length := by
      rw [foldTreeList_eq_map, List.length_map]
    dsimp only [stepEuler]
    rw [← hlen, popChildrenAux_reverse_append]
    rfl
  · intro r s
    simp [nodeCountList, foldTreeList, runEulerSteps]
  · intro x xs hx hxs r s
    simp only [nodeCountList, List.map, List.cons_append, foldTreeList, List.reverse_cons,
      List.append_assoc]
    rw [Nat.mul_add, runEulerSteps_add]
    rw [hx (xs.map EulerFrame.enter ++ r) s]
    exact hxs r (foldTree alg x :: s)

/-- Constant-Stack Euler-Tour Fused Map-Fold Bisimulation:
    running Zed's iterative Euler-tour machine with the fused algebra
    `fuseMapAlg f alg` on the original tree `t` (allocating 0 intermediate nodes)
    computes the exact same root value as `foldTree alg (mapTree f t)`. -/
theorem euler_fused_map_fold_bisim {α β γ : Type}
    (f : α → β) (alg : TreeAlg β γ) (t : MuTree α) :
    runEulerSteps (fuseMapAlg f alg) (2 * nodeCount t)
      { work := [EulerFrame.enter t], res := [] } =
      { work := [], res := [foldTree alg (mapTree f t)] } := by
  rw [euler_enter_and_list_sound (fuseMapAlg f alg) t [] []]
  rw [map_fold_fusion f alg t]

/-! ============================================================================
    Part 5: Effect Discipline, Fusion Guard, Pure Trace Preservation, and
            Fallible-Algebra (`Except`) Total-Mapper Fusion Soundness
    ============================================================================ -/

/-- Effect classification for a tree mapper or fold algebra. -/
inductive FoldEffect : Type where
  | pure : FoldEffect
  | writesState : FoldEffect
  | raisesErr : FoldEffect
  deriving Repr, DecidableEq

/-- Static fusion eligibility guard for `t.map(f).fold(alg)` -> `t.fold(fuseMapAlg f alg)`.
    Requires:
    1. Pure mapper (`mapEff = .pure`),
    2. Pure algebra (`algEff = .pure`) — or total mapper with fallible algebra handled separately,
    3. Intermediate mapped tree does not escape (`treeEscapes = false`),
    4. Strict evaluation discipline (`isStrict = true`). -/
def canFuseMapFold (mapEff algEff : FoldEffect) (treeEscapes isStrict : Bool) : Bool :=
  (mapEff == FoldEffect.pure) &&
  (algEff == FoldEffect.pure) &&
  (!treeEscapes) &&
  isStrict

/-- Effect-logged tree evaluation result: pairs value with observable effect trace. -/
structure TraceRes (β : Type) : Type where
  val : β
  trace : List Nat
  deriving Repr, DecidableEq

/-- Effect-emitting scalar mapper `(a → (b, log))`. -/
abbrev EffectMapper (α β : Type) : Type :=
  α → β × List Nat

/-- Effect-emitting fold algebra `(tag, b, childVals → (c, log))`. -/
abbrev EffectAlg (β γ : Type) : Type :=
  Nat → β → List γ → γ × List Nat

mutual
  /-- Unfused effect-logged `mapTree`: traverses entire tree first, collecting all
      mapper effect events in post-order. -/
  def mapTreeTrace {α β : Type} (f : EffectMapper α β) : MuTree α → TraceRes (MuTree β)
    | MuTree.node tag a cs =>
      let rcs := mapTreeListTrace f cs
      let (b, ev) := f a
      { val := MuTree.node tag b rcs.val, trace := rcs.trace ++ ev }

  /-- List companion for `mapTreeTrace`. -/
  def mapTreeListTrace {α β : Type} (f : EffectMapper α β) : List (MuTree α) → TraceRes (List (MuTree β))
    | [] => { val := [], trace := [] }
    | c :: cs =>
      let rc := mapTreeTrace f c
      let rcs := mapTreeListTrace f cs
      { val := rc.val :: rcs.val, trace := rc.trace ++ rcs.trace }
end

mutual
  /-- Effect-logged `foldTree`: evaluates children then contracts via `alg`,
      collecting fold effect events in post-order. -/
  def foldTreeTrace {β γ : Type} (alg : EffectAlg β γ) : MuTree β → TraceRes γ
    | MuTree.node tag b cs =>
      let rcs := foldTreeListTrace alg cs
      let (v, ev) := alg tag b rcs.val
      { val := v, trace := rcs.trace ++ ev }

  /-- List companion for `foldTreeTrace`. -/
  def foldTreeListTrace {β γ : Type} (alg : EffectAlg β γ) : List (MuTree β) → TraceRes (List γ)
    | [] => { val := [], trace := [] }
    | c :: cs =>
      let rc := foldTreeTrace alg c
      let rcs := foldTreeListTrace alg cs
      { val := rc.val :: rcs.val, trace := rc.trace ++ rcs.trace }
end

/-- Unfused effect-logged `t.map(f).fold(alg)`: all map events occur before all fold events. -/
def evalUnfusedTrace {α β γ : Type}
    (f : EffectMapper α β) (alg : EffectAlg β γ) (t : MuTree α) : TraceRes γ :=
  let rm := mapTreeTrace f t
  let rf := foldTreeTrace alg rm.val
  { val := rf.val, trace := rm.trace ++ rf.trace }

mutual
  /-- Fused effect-logged `t.fold(fuse(f, alg))`: at each node, runs `f` then `alg`
      immediately, interleaving map and fold events per node. -/
  def evalFusedTrace {α β γ : Type}
      (f : EffectMapper α β) (alg : EffectAlg β γ) : MuTree α → TraceRes γ
    | MuTree.node tag a cs =>
      let rcs := evalFusedListTrace f alg cs
      let (b, evM) := f a
      let (v, evF) := alg tag b rcs.val
      { val := v, trace := rcs.trace ++ evM ++ evF }

  /-- List companion for `evalFusedTrace`. -/
  def evalFusedListTrace {α β γ : Type}
      (f : EffectMapper α β) (alg : EffectAlg β γ) : List (MuTree α) → TraceRes (List γ)
    | [] => { val := [], trace := [] }
    | c :: cs =>
      let rc := evalFusedTrace f alg c
      let rcs := evalFusedListTrace f alg cs
      { val := rc.val :: rcs.val, trace := rc.trace ++ rcs.trace }
end

/-- A mapper is observably pure iff it always emits an empty effect trace. -/
def IsPureMapper {α β : Type} (f : EffectMapper α β) : Prop :=
  ∀ a, (f a).2 = []

/-- An algebra is observably pure iff it always emits an empty effect trace. -/
def IsPureAlg {β γ : Type} (alg : EffectAlg β γ) : Prop :=
  ∀ tag b cs, (alg tag b cs).2 = []

/-- Pure `mapTreeTrace` produces `mapTree (fun a => (f a).1) t` with empty trace. -/
theorem mapTreeTrace_pure {α β : Type} (f : EffectMapper α β) (hp : IsPureMapper f)
    (t : MuTree α) :
    mapTreeTrace f t = { val := mapTree (fun a => (f a).1) t, trace := [] } := by
  refine muTree_ind
    (P := fun x => mapTreeTrace f x = { val := mapTree (fun a => (f a).1) x, trace := [] })
    (Q := fun l => mapTreeListTrace f l = { val := mapTreeList (fun a => (f a).1) l, trace := [] })
    ?_ rfl ?_ t
  · intro tag a cs hcs
    simp only [mapTreeTrace, mapTree, hcs]
    have hfa : f a = ((f a).1, []) := by
      cases h : f a with
      | mk b tr =>
        have htr : tr = [] := by
          have := hp a
          rw [h] at this
          exact this
        rw [htr]
    rw [hfa]
    rfl
  · intro c cs hc hcs
    simp only [mapTreeListTrace, mapTreeList, hc, hcs]
    rfl

/-- Pure `foldTreeTrace` produces `foldTree (fun tag b cs => (alg tag b cs).1) t` with empty trace. -/
theorem foldTreeTrace_pure {β γ : Type} (alg : EffectAlg β γ) (hp : IsPureAlg alg)
    (t : MuTree β) :
    foldTreeTrace alg t = { val := foldTree (fun tag b cs => (alg tag b cs).1) t, trace := [] } := by
  refine muTree_ind
    (P := fun x => foldTreeTrace alg x = { val := foldTree (fun tag b cs => (alg tag b cs).1) x, trace := [] })
    (Q := fun l => foldTreeListTrace alg l = { val := foldTreeList (fun tag b cs => (alg tag b cs).1) l, trace := [] })
    ?_ rfl ?_ t
  · intro tag b cs hcs
    simp only [foldTreeTrace, foldTree, hcs]
    have halg : alg tag b (foldTreeList (fun tag b cs => (alg tag b cs).1) cs) =
        ((alg tag b (foldTreeList (fun tag b cs => (alg tag b cs).1) cs)).1, []) := by
      cases h : alg tag b (foldTreeList (fun tag b cs => (alg tag b cs).1) cs) with
      | mk v tr =>
        have htr : tr = [] := by
          have := hp tag b (foldTreeList (fun tag b cs => (alg tag b cs).1) cs)
          rw [h] at this
          exact this
        rw [htr]
    rw [halg]
    rfl
  · intro c cs hc hcs
    simp only [foldTreeListTrace, foldTreeList, hc, hcs]
    rfl

/-- Pure `evalFusedTrace` produces `foldTree (fuseMapAlg ...) t` with empty trace. -/
theorem evalFusedTrace_pure {α β γ : Type}
    (f : EffectMapper α β) (alg : EffectAlg β γ)
    (hpf : IsPureMapper f) (hpa : IsPureAlg alg) (t : MuTree α) :
    evalFusedTrace f alg t =
      { val := foldTree (fuseMapAlg (fun a => (f a).1) (fun tag b cs => (alg tag b cs).1)) t
        trace := [] } := by
  refine muTree_ind
    (P := fun x => evalFusedTrace f alg x =
      { val := foldTree (fuseMapAlg (fun a => (f a).1) (fun tag b cs => (alg tag b cs).1)) x
        trace := [] })
    (Q := fun l => evalFusedListTrace f alg l =
      { val := foldTreeList (fuseMapAlg (fun a => (f a).1) (fun tag b cs => (alg tag b cs).1)) l
        trace := [] })
    ?_ rfl ?_ t
  · intro tag a cs hcs
    simp only [evalFusedTrace, foldTree, fuseMapAlg, hcs]
    have hfa : f a = ((f a).1, []) := by
      cases h : f a with
      | mk b tr =>
        have htr : tr = [] := by
          have := hpf a
          rw [h] at this
          exact this
        rw [htr]
    rw [hfa]
    have halg : alg tag (f a).1 (foldTreeList (fuseMapAlg (fun a => (f a).1) (fun tag b cs => (alg tag b cs).1)) cs) =
        ((alg tag (f a).1 (foldTreeList (fuseMapAlg (fun a => (f a).1) (fun tag b cs => (alg tag b cs).1)) cs)).1, []) := by
      cases h : alg tag (f a).1 (foldTreeList (fuseMapAlg (fun a => (f a).1) (fun tag b cs => (alg tag b cs).1)) cs) with
      | mk v tr =>
        have htr : tr = [] := by
          have := hpa tag (f a).1 (foldTreeList (fuseMapAlg (fun a => (f a).1) (fun tag b cs => (alg tag b cs).1)) cs)
          rw [h] at this
          exact this
        rw [htr]
    rw [halg]
    rfl
  · intro c cs hc hcs
    simp only [evalFusedListTrace, foldTreeList, hc, hcs]
    rfl

/-- Guarded Pure-Chain Trace & Value Preservation Theorem:
    whenever both mapper and algebra are pure, unfused and fused evaluations
    return the exact same value AND identical empty effect traces. -/
theorem pure_map_fold_trace_preserved {α β γ : Type}
    (f : EffectMapper α β) (alg : EffectAlg β γ)
    (hpf : IsPureMapper f) (hpa : IsPureAlg alg) (t : MuTree α) :
    evalFusedTrace f alg t = evalUnfusedTrace f alg t := by
  simp only [evalUnfusedTrace]
  rw [mapTreeTrace_pure f hpf t]
  rw [foldTreeTrace_pure alg hpa (mapTree (fun a => (f a).1) t)]
  rw [evalFusedTrace_pure f alg hpf hpa t]
  simp only [List.append_nil]
  rw [map_fold_fusion (fun a => (f a).1) (fun tag b cs => (alg tag b cs).1) t]

/-- Fallible (`Except`) algebra fusion with a **total/pure** mapper:
    even when the fold algebra can fail (`Except Err γ`), fusing a total/pure
    mapper `f : α → β` preserves exact `Except.ok` / `Except.error` results! -/
theorem fallible_alg_total_map_fusion {α β γ Err : Type}
    (f : α → β) (alg : TreeAlg β (Except Err γ)) (t : MuTree α) :
    foldTree alg (mapTree f t) = foldTree (fuseMapAlg f alg) t :=
  map_fold_fusion f alg t

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample / Refutation Theorems
    ============================================================================ -/

/-- Negative Control 1 (Non-Homomorphism Refutation):
    When `h : Nat → Nat` is NOT an algebra homomorphism from `algA` to `algB`,
    fusing `h ∘ foldTree algA` into `foldTree algB` is UNSOUND. -/
theorem neg_non_homomorphism_fusion_unsound :
    ∃ (h : Nat → Nat) (algA algB : TreeAlg Nat Nat) (t : MuTree Nat),
      (¬ ∀ (tag : Nat) (a : Nat) (cs : List Nat), h (algA tag a cs) = algB tag a (cs.map h)) ∧
      h (foldTree algA t) ≠ foldTree algB t := by
  let h : Nat → Nat := fun x => x + 1
  let algA : TreeAlg Nat Nat := fun _ a cs => a + cs.foldl (· + ·) 0
  let algB : TreeAlg Nat Nat := fun _ a cs => a + cs.foldl (· + ·) 0
  let t : MuTree Nat := MuTree.node 0 1 [MuTree.node 0 2 []]
  refine ⟨h, algA, algB, t, ?_, ?_⟩
  · intro hhom
    have hcontra := hhom 0 0 []
    simp [h, algA, algB] at hcontra
  · decide

/-- Negative Control 2 (Impure Effect-Reordering Refutation):
    When both `map` and `fold` emit observable side effects, unfused evaluation
    runs all map effects before all fold effects, whereas fused evaluation
    interleaves them per node — producing strictly different observable traces!
    Thus the purity side condition in `canFuseMapFold` is strictly necessary. -/
theorem neg_impure_effect_reordering :
    ∃ (f : EffectMapper Nat Nat) (alg : EffectAlg Nat Nat) (t : MuTree Nat),
      canFuseMapFold FoldEffect.writesState FoldEffect.writesState false true = false ∧
      (evalFusedTrace f alg t).val = (evalUnfusedTrace f alg t).val ∧
      (evalFusedTrace f alg t).trace ≠ (evalUnfusedTrace f alg t).trace := by
  let f : EffectMapper Nat Nat := fun a => (a + 1, [10 + a])
  let alg : EffectAlg Nat Nat := fun _ b cs => (b + cs.foldl (· + ·) 0, [100 + b])
  let t : MuTree Nat := MuTree.node 0 1 [MuTree.node 0 2 []]
  refine ⟨f, alg, t, rfl, ?_, ?_⟩
  · decide
  · decide

/- Fallible mapper returning `Except Nat β`. -/
mutual
  /-- Fallible `mapTree` over `Except Nat`. -/
  def mapTreeExcept {α β : Type} (f : α → Except Nat β) : MuTree α → Except Nat (MuTree β)
    | MuTree.node tag a cs =>
      match mapTreeListExcept f cs with
      | Except.error e => Except.error e
      | Except.ok mcs =>
        match f a with
        | Except.error e => Except.error e
        | Except.ok b => Except.ok (MuTree.node tag b mcs)

  /-- List companion for `mapTreeExcept`. -/
  def mapTreeListExcept {α β : Type} (f : α → Except Nat β) : List (MuTree α) → Except Nat (List (MuTree β))
    | [] => Except.ok []
    | c :: cs =>
      match mapTreeExcept f c with
      | Except.error e => Except.error e
      | Except.ok mc =>
        match mapTreeListExcept f cs with
        | Except.error e => Except.error e
        | Except.ok mcs => Except.ok (mc :: mcs)
end

/-- Unfused fallible `map` followed by a non-strict / root-only fold:
    must evaluate `f` on every child before folding, so a child error aborts. -/
def evalUnfusedFallibleMapRootFold (f : Nat → Except Nat Nat) (t : MuTree Nat) : Except Nat Nat :=
  match mapTreeExcept f t with
  | Except.error e => Except.error e
  | Except.ok (MuTree.node _ b _) => Except.ok b

/-- Naive fused fallible root-only fold: only maps the root payload, skipping children. -/
def evalNaiveFusedFallibleRootFold (f : Nat → Except Nat Nat) : MuTree Nat → Except Nat Nat
  | MuTree.node _ a _ => f a

/-- Negative Control 3 (Fallible Mapper + Short-Circuiting Fold Refutation):
    When the mapper can fail (`Except.error`) and the fold ignores a child,
    unfused fails with the child's error while naive fusion succeeds with `Except.ok`.
    Thus totality/purity of the mapper is strictly necessary! -/
theorem neg_fallible_mapper_short_circuit_unsound :
    ∃ (f : Nat → Except Nat Nat) (t : MuTree Nat),
      canFuseMapFold FoldEffect.raisesErr FoldEffect.pure false true = false ∧
      evalUnfusedFallibleMapRootFold f t ≠ evalNaiveFusedFallibleRootFold f t := by
  let f : Nat → Except Nat Nat := fun a => if a == 0 then Except.error 99 else Except.ok (a + 1)
  let t : MuTree Nat := MuTree.node 0 5 [MuTree.node 0 0 []]
  refine ⟨f, t, rfl, ?_⟩
  intro h
  have h1 : evalUnfusedFallibleMapRootFold f t = Except.error 99 := rfl
  have h2 : evalNaiveFusedFallibleRootFold f t = Except.ok 6 := rfl
  rw [h1, h2] at h
  cases h

/-- Negative Control 4 (Escaping Intermediate Tree Refutation):
    When `treeEscapes = true`, an external consumer observes the materialized
    intermediate tree (e.g., its mapped root payload), so `canFuseMapFold`
    must reject allocation elision; dropping the allocation would lose the
    escaped mapped tree unless it is reconstructed. -/
theorem neg_escaping_tree_guard_rejects :
    ∃ (f : Nat → Nat) (alg : TreeAlg Nat Nat) (t : MuTree Nat),
      canFuseMapFold FoldEffect.pure FoldEffect.pure true true = false ∧
      (evalUnfusedMapFold f alg t).allocNodes > 0 ∧
      (match mapTree f t with | MuTree.node _ b _ => b) ≠
        (match t with | MuTree.node _ a _ => a) := by
  let f : Nat → Nat := fun a => a * 10
  let alg : TreeAlg Nat Nat := fun _ b cs => b + cs.foldl (· + ·) 0
  let t : MuTree Nat := MuTree.node 0 3 [MuTree.node 0 4 []]
  refine ⟨f, alg, t, rfl, ?_, ?_⟩
  · decide
  · decide

/-- Negative Control 5 (Non-Distributive Structural Transform Refutation):
    When `alg` does NOT distribute over a tree-transforming catamorphism `phi`
    via `naiveFused`, fusing `foldTree alg (foldTree phi t)` into
    `foldTree naiveFused t` is UNSOUND. -/
theorem neg_non_distributive_transform_fusion_unsound :
    ∃ (alg : TreeAlg Nat Nat) (phi : TreeAlg Nat (MuTree Nat))
      (naiveFused : TreeAlg Nat Nat) (t : MuTree Nat),
      (¬ DistributesOver alg phi naiveFused) ∧
      foldTree alg (foldTree phi t) ≠ foldTree naiveFused t := by
  -- `phi` duplicates every child subtree at each node; `alg` sums payloads;
  -- `naiveFused` forgets the duplication.
  let phi : TreeAlg Nat (MuTree Nat) := fun tag a cs => MuTree.node tag a (cs ++ cs)
  let alg : TreeAlg Nat Nat := fun _ a cs => a + cs.foldl (· + ·) 0
  let naiveFused : TreeAlg Nat Nat := fun _ a cs => a + cs.foldl (· + ·) 0
  let t : MuTree Nat := MuTree.node 0 1 [MuTree.node 0 5 []]
  refine ⟨alg, phi, naiveFused, t, ?_, ?_⟩
  · intro hdist
    have hcontra := hdist 0 1 [MuTree.node 0 5 []]
    simp [alg, phi, naiveFused, foldTree, foldTreeList] at hcontra
  · decide

/-! ============================================================================
    Part 7: Executable Finite Kernel Witnesses (`rfl`) & Master Soundness Theorem
    ============================================================================ -/

/-- Sample 4-node recursive tree for kernel witnesses. -/
def sampleTree : MuTree Nat :=
  MuTree.node 1 10
    [ MuTree.node 2 20 [MuTree.node 3 30 []]
    , MuTree.node 2 40 [] ]

/-- Sample sum algebra. -/
def sumAlg : TreeAlg Nat Nat :=
  fun _ a cs => a + cs.foldl (· + ·) 0

/-- Kernel witness 1: Map-Fold fusion preserves value (`200`) and eliminates
    all `4` intermediate tree node allocations (`4 → 0`). -/
theorem witness_map_fold_zero_alloc :
    evalUnfusedMapFold (· * 2) sumAlg sampleTree = { val := 200, allocNodes := 4 } ∧
    evalFusedMapFold (· * 2) sumAlg sampleTree = { val := 200, allocNodes := 0 } :=
  ⟨rfl, rfl⟩

/-- Kernel witness 2: 3-stage map-chain fusion eliminates `3 * 4 = 12`
    intermediate tree node allocations (`12 → 0`) while preserving exact value. -/
theorem witness_3stage_chain_zero_alloc :
    evalUnfusedMapChainFold [(· + 1), (· * 2), (· + 3)] sumAlg sampleTree =
      { val := 220, allocNodes := 12 } ∧
    evalFusedMapChainFold [(· + 1), (· * 2), (· + 3)] sumAlg sampleTree =
      { val := 220, allocNodes := 0 } :=
  ⟨rfl, rfl⟩

/-- Sample binary-countdown coalgebra for hylomorphism witness. -/
def countdownCoalg : TreeCoalg Nat Nat :=
  fun n =>
    match n with
    | 0 => (0, 1, [])
    | k + 1 => (1, k + 1, [k, k])

/-- Kernel witness 3: Hylomorphism deforestation eliminates `7` intermediate
    unfolded tree nodes (`7 → 0`) while preserving exact value (`8`). -/
theorem witness_hylo_zero_alloc :
    evalUnfusedHylo countdownCoalg sumAlg 2 2 = { val := 8, allocNodes := 7 } ∧
    evalFusedHylo countdownCoalg sumAlg 2 2 = { val := 8, allocNodes := 0 } :=
  ⟨rfl, rfl⟩

/-- Kernel witness 4: Constant-stack Euler-tour machine with fused algebra
    matches recursive `foldTree sumAlg (mapTree (· * 2) sampleTree)` in `8` steps. -/
theorem witness_euler_fused_machine :
    runEulerSteps (fuseMapAlg (· * 2) sumAlg) (2 * nodeCount sampleTree)
      { work := [EulerFrame.enter sampleTree], res := [] } =
      { work := [], res := [200] } :=
  rfl

/-- Master End-to-End Soundness Theorem for Initial Algebra `μF` Catamorphism
    `.fold(alg)` Fusion Eliminating Intermediate Recursive Tree Allocations. -/
theorem initial_algebra_cata_fusion_master_sound :
    -- 1. General initial algebra `μF` reflection and homomorphism fusion
    (∀ {S : Type} {P : S → Type} (t : Mu S P), cata Mu.in_ t = t) ∧
    (∀ {S : Type} {P : S → Type} {A B : Type}
        (h : A → B) (algA : FAlg S P A) (algB : FAlg S P B),
        IsAlgHom h algA algB → ∀ t : Mu S P, h (cata algA t) = cata algB t) ∧
    -- 2. `MuTree` map-fold fusion with zero intermediate tree allocation
    (∀ {α β γ : Type} (f : α → β) (alg : TreeAlg β γ) (t : MuTree α),
        (evalFusedMapFold f alg t).val = (evalUnfusedMapFold f alg t).val ∧
        (evalFusedMapFold f alg t).allocNodes = 0 ∧
        (evalFusedMapFold f alg t).allocNodes < (evalUnfusedMapFold f alg t).allocNodes) ∧
    -- 3. Multi-stage map-chain fusion eliminating `k * nodeCount t` allocations
    (∀ {α β : Type} (fs : List (α → α)) (alg : TreeAlg α β) (t : MuTree α),
        (evalFusedMapChainFold fs alg t).val = (evalUnfusedMapChainFold fs alg t).val ∧
        (evalFusedMapChainFold fs alg t).allocNodes = 0 ∧
        (evalUnfusedMapChainFold fs alg t).allocNodes = fs.length * nodeCount t) ∧
    -- 4. General distributive structural-transform fusion
    (∀ {α β γ : Type} (alg : TreeAlg β γ) (phi : TreeAlg α (MuTree β)) (fusedAlg : TreeAlg α γ),
        DistributesOver alg phi fusedAlg →
        ∀ t : MuTree α, foldTree alg (foldTree phi t) = foldTree fusedAlg t) ∧
    -- 5. Hylomorphism deforestation eliminating unfolded tree allocations
    (∀ {σ α β : Type} (coalg : TreeCoalg σ α) (alg : TreeAlg α β) (fuel : Nat) (s : σ),
        (evalFusedHylo coalg alg fuel s).val = (evalUnfusedHylo coalg alg fuel s).val ∧
        (evalFusedHylo coalg alg fuel s).allocNodes = 0 ∧
        (evalFusedHylo coalg alg fuel s).allocNodes < (evalUnfusedHylo coalg alg fuel s).allocNodes) ∧
    -- 6. Constant-stack Euler-tour iterative machine bisimulation
    (∀ {α β γ : Type} (f : α → β) (alg : TreeAlg β γ) (t : MuTree α),
        runEulerSteps (fuseMapAlg f alg) (2 * nodeCount t)
          { work := [EulerFrame.enter t], res := [] } =
          { work := [], res := [foldTree alg (mapTree f t)] }) ∧
    -- 7. Pure-effect trace preservation
    (∀ {α β γ : Type} (f : EffectMapper α β) (alg : EffectAlg β γ),
        IsPureMapper f → IsPureAlg alg →
        ∀ t : MuTree α, evalFusedTrace f alg t = evalUnfusedTrace f alg t) ∧
    -- 8. Five constructive negative-control refutations
    ((∃ (h : Nat → Nat) (algA algB : TreeAlg Nat Nat) (t : MuTree Nat),
        (¬ ∀ (tag : Nat) (a : Nat) (cs : List Nat), h (algA tag a cs) = algB tag a (cs.map h)) ∧
        h (foldTree algA t) ≠ foldTree algB t) ∧
     (∃ (f : EffectMapper Nat Nat) (alg : EffectAlg Nat Nat) (t : MuTree Nat),
        canFuseMapFold FoldEffect.writesState FoldEffect.writesState false true = false ∧
        (evalFusedTrace f alg t).val = (evalUnfusedTrace f alg t).val ∧
        (evalFusedTrace f alg t).trace ≠ (evalUnfusedTrace f alg t).trace) ∧
     (∃ (f : Nat → Except Nat Nat) (t : MuTree Nat),
        canFuseMapFold FoldEffect.raisesErr FoldEffect.pure false true = false ∧
        evalUnfusedFallibleMapRootFold f t ≠ evalNaiveFusedFallibleRootFold f t) ∧
     (∃ (f : Nat → Nat) (alg : TreeAlg Nat Nat) (t : MuTree Nat),
        canFuseMapFold FoldEffect.pure FoldEffect.pure true true = false ∧
        (evalUnfusedMapFold f alg t).allocNodes > 0 ∧
        (match mapTree f t with | MuTree.node _ b _ => b) ≠
          (match t with | MuTree.node _ a _ => a)) ∧
     (∃ (alg : TreeAlg Nat Nat) (phi : TreeAlg Nat (MuTree Nat))
        (naiveFused : TreeAlg Nat Nat) (t : MuTree Nat),
        (¬ DistributesOver alg phi naiveFused) ∧
        foldTree alg (foldTree phi t) ≠ foldTree naiveFused t)) :=
  ⟨fun t => cata_reflection t,
   fun h algA algB hhom t => cata_fusion h algA algB hhom t,
   fun f alg t => evalFusedMapFold_sound f alg t,
   fun fs alg t => evalFusedMapChainFold_sound fs alg t,
   fun alg phi fusedAlg hdist t => structural_transform_fold_fusion alg phi fusedAlg hdist t,
   fun coalg alg fuel s => evalFusedHylo_sound coalg alg fuel s,
   fun f alg t => euler_fused_map_fold_bisim f alg t,
   fun f alg hpf hpa t => pure_map_fold_trace_preserved f alg hpf hpa t,
   ⟨neg_non_homomorphism_fusion_unsound,
    neg_impure_effect_reordering,
    neg_fallible_mapper_short_circuit_unsound,
    neg_escaping_tree_guard_rejects,
    neg_non_distributive_transform_fusion_unsound⟩⟩

end ZedVerify.InitialAlgebraCatamorphismFusionSound

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit
    ============================================================================ -/

#print axioms ZedVerify.InitialAlgebraCatamorphismFusionSound.initial_algebra_cata_fusion_master_sound
