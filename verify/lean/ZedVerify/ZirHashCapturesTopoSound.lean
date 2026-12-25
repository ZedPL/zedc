/-
  ZedVerify.ZirHashCapturesTopoSound — Zero-Trust Lean 4 Proof of Sparse
  Control-Capture Dependency Equivalence & α-Hash Topological Order Invariance
  (`lean --trust=0 -DwarningAsError=true`).

  Formalizes `zed/selfhost/zir/hash/captures.zed` and `zed/selfhost/zir/hash_region.zed`:
  1. Sparse control-capture dependency table (keyed strictly by control nodes with
     non-empty captured producers, skipping regions at control-ancestor depth 0)
     yields the exact same capture edge set as a dense full-module table.
  2. Any two valid topological orderings of a DAG region honoring direct inputs,
     keypath dependencies, and control-capture dependencies assign identical
     content-addressed digests to every value and region result (`alpha_hash`
     order-invariance theorem), including the already-ordered fast path.
  3. Concrete counterexample rejection theorems proving that omitting a capture
     (or keypath) dependency edge admits an invalid node reordering that breaks
     content-addressed digest soundness.
-/

namespace ZedVerify.ZirHashCapturesTopoSound

/-! ## 1. Sparse vs. Dense Control-Capture Dependency Table Equivalence -/

inductive ValueOrigin where
  | regionParam
  | nodeOutput (defNode : Nat)
  deriving DecidableEq, Repr

structure ValueDef where
  region : Nat
  origin : ValueOrigin
  deriving DecidableEq, Repr

/-- A visited region in the DFS walk with its ancestor chain `(parentRid, optCtrlOwner)`
    and all value uses in the region (node inputs, region results, keypath deps). -/
structure RegionVisit where
  rid : Nat
  ancestors : List (Nat × Option Nat)
  uses : List Nat
  deriving DecidableEq, Repr

/-- Number of active control-node ancestors on the DFS region stack. -/
def ctrlDepth : List (Nat × Option Nat) → Nat
  | [] => 0
  | (_, none) :: rest => ctrlDepth rest
  | (_, some _) :: rest => ctrlDepth rest + 1

/-- Active control owner for ancestor region `r` (innermost matching ancestor). -/
def activeOwner : List (Nat × Option Nat) → Nat → Option Nat
  | [], _ => none
  | (pRid, optCtrl) :: rest, r =>
      if pRid = r then optCtrl else activeOwner rest r

/-- Mirrors `record_capture` in `zed/selfhost/zir/hash/captures.zed`. -/
def captureEdge (valDefs : Nat → Option ValueDef)
    (anc : List (Nat × Option Nat)) (useRid vid : Nat) : Option (Nat × Nat) :=
  match valDefs vid with
  | some defv =>
      if defv.region ≠ useRid then
        match defv.origin with
        | ValueOrigin.nodeOutput defNid =>
            match activeOwner anc defv.region with
            | some ownerNid => some (ownerNid, defNid)
            | none => none
        | ValueOrigin.regionParam => none
      else none
  | none => none

/-- Raw capture edges emitted by scanning a single visited region. -/
def scanRegionEdges (valDefs : Nat → Option ValueDef) (v : RegionVisit) : List (Nat × Nat) :=
  v.uses.filterMap (captureEdge valDefs v.ancestors v.rid)

/-- Dense raw edge collection: scans every region regardless of `ctrlDepth`. -/
def collectEdgesDense (valDefs : Nat → Option ValueDef) (visits : List RegionVisit) :
    List (Nat × Nat) :=
  visits.flatMap (scanRegionEdges valDefs)

/-- Sparse raw edge collection: skips every region at `ctrlDepth = 0`. -/
def collectEdgesSparse (valDefs : Nat → Option ValueDef) (visits : List RegionVisit) :
    List (Nat × Nat) :=
  (visits.filter (fun v => ctrlDepth v.ancestors ≠ 0)).flatMap (scanRegionEdges valDefs)

/-- Adjacent deduplication push mirroring `if list.last() != Some(&def_nid) { list.push(def_nid); }`. -/
def pushDedup (xs : List Nat) (y : Nat) : List Nat :=
  match xs.getLast? with
  | some z => if z = y then xs else xs ++ [y]
  | none => [y]

/-- Insert edge `(owner, defNid)` into a sparse associative table (only non-empty keys). -/
def insertSparseEdge : List (Nat × List Nat) → Nat × Nat → List (Nat × List Nat)
  | [], (owner, defNid) => [(owner, [defNid])]
  | (k, ps) :: rest, (owner, defNid) =>
      if k = owner then (k, pushDedup ps defNid) :: rest
      else (k, ps) :: insertSparseEdge rest (owner, defNid)

/-- Sparse control-capture dependency table: skips `ctrlDepth = 0` regions and stores
    only control owners with non-empty captured producer lists. -/
def sparseCaptureTable (valDefs : Nat → Option ValueDef) (visits : List RegionVisit) :
    List (Nat × List Nat) :=
  (collectEdgesSparse valDefs visits).foldl insertSparseEdge []

/-- Dense full-module table: scans all regions and allocates an entry for every node in `allNodes`. -/
def denseCaptureTable (valDefs : Nat → Option ValueDef) (visits : List RegionVisit)
    (allNodes : List Nat) : List (Nat × List Nat) :=
  let edges := collectEdgesDense valDefs visits
  allNodes.map (fun nid =>
    (nid, (edges.filter (fun e => e.1 = nid)).map Prod.snd))

/-- Lookup captured producers for `owner` in an associative dependency table. -/
def lookupDeps : List (Nat × List Nat) → Nat → List Nat
  | [], _ => []
  | (k, ps) :: rest, owner => if k = owner then ps else lookupDeps rest owner

/-- Edge membership predicate for a dependency table. -/
def tableHasEdge (tbl : List (Nat × List Nat)) (owner defNid : Nat) : Prop :=
  defNid ∈ lookupDeps tbl owner

/-- Any control owner appearing as `some k` in some visit's ancestor chain. -/
def IsControlOwner (visits : List RegionVisit) (k : Nat) : Prop :=
  ∃ v ∈ visits, ∃ r, (r, some k) ∈ v.ancestors

theorem activeOwner_none_of_ctrlDepth_zero (anc : List (Nat × Option Nat))
    (h0 : ctrlDepth anc = 0) (r : Nat) :
    activeOwner anc r = none := by
  induction anc with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨pRid, optCtrl⟩
      cases optCtrl with
      | none =>
          simp only [ctrlDepth] at h0
          simp only [activeOwner]
          split
          · rfl
          · exact ih h0
      | some _ =>
          simp only [ctrlDepth] at h0
          omega

theorem captureEdge_none_of_ctrlDepth_zero (valDefs : Nat → Option ValueDef)
    (anc : List (Nat × Option Nat)) (h0 : ctrlDepth anc = 0) (useRid vid : Nat) :
    captureEdge valDefs anc useRid vid = none := by
  unfold captureEdge
  cases valDefs vid with
  | none => rfl
  | some defv =>
      dsimp only
      split
      · cases defv.origin with
        | regionParam => rfl
        | nodeOutput defNid =>
            rw [activeOwner_none_of_ctrlDepth_zero anc h0 defv.region]
      · rfl

theorem scanRegionEdges_nil_of_ctrlDepth_zero (valDefs : Nat → Option ValueDef)
    (v : RegionVisit) (h0 : ctrlDepth v.ancestors = 0) :
    scanRegionEdges valDefs v = [] := by
  unfold scanRegionEdges
  induction v.uses with
  | nil => rfl
  | cons u us ih =>
      simp only [List.filterMap_cons, captureEdge_none_of_ctrlDepth_zero valDefs v.ancestors h0 v.rid u]
      exact ih

theorem collectEdgesSparse_eq_dense (valDefs : Nat → Option ValueDef)
    (visits : List RegionVisit) :
    collectEdgesSparse valDefs visits = collectEdgesDense valDefs visits := by
  unfold collectEdgesSparse collectEdgesDense
  induction visits with
  | nil => rfl
  | cons v vs ih =>
      by_cases h0 : ctrlDepth v.ancestors = 0
      · simp only [List.filter_cons, h0, ne_eq, not_true_eq_false, decide_false,
          List.flatMap_cons, scanRegionEdges_nil_of_ctrlDepth_zero valDefs v h0, List.nil_append]
        exact ih
      · have hDec : decide (ctrlDepth v.ancestors ≠ 0) = true := decide_eq_true h0
        simp only [List.filter_cons, hDec, ↓reduceIte, List.flatMap_cons]
        rw [ih]

theorem no_control_ancestors_empty (valDefs : Nat → Option ValueDef)
    (visits : List RegionVisit) (hAll : ∀ v ∈ visits, ctrlDepth v.ancestors = 0) :
    sparseCaptureTable valDefs visits = [] := by
  unfold sparseCaptureTable collectEdgesSparse
  have hFilt : visits.filter (fun v => ctrlDepth v.ancestors ≠ 0) = [] := by
    induction visits with
    | nil => rfl
    | cons v vs ih =>
        have hv : ctrlDepth v.ancestors = 0 := hAll v (List.Mem.head vs)
        simp only [List.filter_cons, hv, ne_eq, not_true_eq_false, decide_false]
        exact ih (fun w hw => hAll w (List.Mem.tail v hw))
  rw [hFilt]
  rfl

theorem mem_pushDedup (xs : List Nat) (y x : Nat) :
    x ∈ pushDedup xs y ↔ x = y ∨ x ∈ xs := by
  unfold pushDedup
  cases hLast : xs.getLast? with
  | none =>
      have hNil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons _ _ => simp [List.getLast?_cons] at hLast
      subst hNil
      simp
  | some z =>
      have hzMem : z ∈ xs := List.mem_of_getLast? hLast
      by_cases hzy : z = y
      · simp only [hzy, ite_true]
        constructor
        · intro hx; exact Or.inr hx
        · intro h
          rcases h with rfl | hx
          · rw [← hzy]; exact hzMem
          · exact hx
      · simp only [hzy, ite_false, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl h

theorem lookupDeps_insertSparseEdge (tbl : List (Nat × List Nat)) (owner defNid q : Nat) :
    ∀ x, x ∈ lookupDeps (insertSparseEdge tbl (owner, defNid)) q ↔
      (q = owner ∧ x = defNid) ∨ x ∈ lookupDeps tbl q := by
  induction tbl with
  | nil =>
      intro x
      simp only [insertSparseEdge, lookupDeps]
      by_cases h : owner = q
      · subst h; simp
      · have hne : q ≠ owner := Ne.symm h
        simp [h, hne]
  | cons hd tl ih =>
      rcases hd with ⟨k, ps⟩
      intro x
      simp only [insertSparseEdge]
      by_cases hko : k = owner
      · simp only [hko, ↓reduceIte]
        subst hko
        simp only [lookupDeps]
        by_cases hkq : k = q
        · simp only [hkq, ↓reduceIte, mem_pushDedup]
          subst hkq
          constructor
          · rintro (rfl | hx)
            · exact Or.inl ⟨trivial, rfl⟩
            · exact Or.inr hx
          · rintro (⟨_, rfl⟩ | hx)
            · exact Or.inl rfl
            · exact Or.inr hx
        · simp only [hkq, ↓reduceIte]
          have hne : q ≠ k := Ne.symm hkq
          simp [hne]
      · simp only [hko, ↓reduceIte]
        simp only [lookupDeps]
        by_cases hkq : k = q
        · simp only [hkq, ↓reduceIte]
          subst hkq
          simp [hko]
        · simp only [hkq, ↓reduceIte]
          exact ih x

theorem mem_lookupDeps_foldl_insert (tbl : List (Nat × List Nat)) (edges : List (Nat × Nat))
    (q x : Nat) :
    x ∈ lookupDeps (edges.foldl insertSparseEdge tbl) q ↔
      (q, x) ∈ edges ∨ x ∈ lookupDeps tbl q := by
  induction edges generalizing tbl with
  | nil => simp
  | cons e es ih =>
      rcases e with ⟨o, d⟩
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih (insertSparseEdge tbl (o, d))]
      rw [lookupDeps_insertSparseEdge tbl o d q x]
      constructor
      · intro h
        rcases h with hEs | (⟨rfl, rfl⟩ | hTbl)
        · exact Or.inl (Or.inr hEs)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hTbl
      · intro h
        rcases h with (hEq | hEs) | hTbl
        · cases hEq; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl hEs
        · exact Or.inr (Or.inr hTbl)

theorem mem_lookupDeps_sparse (valDefs : Nat → Option ValueDef) (visits : List RegionVisit)
    (owner defNid : Nat) :
    defNid ∈ lookupDeps (sparseCaptureTable valDefs visits) owner ↔
      (owner, defNid) ∈ collectEdgesDense valDefs visits := by
  unfold sparseCaptureTable
  rw [mem_lookupDeps_foldl_insert [] (collectEdgesSparse valDefs visits) owner defNid]
  rw [collectEdgesSparse_eq_dense]
  simp [lookupDeps]

theorem lookupDeps_dense_of_mem (edges : List (Nat × Nat)) (allNodes : List Nat)
    (owner : Nat) (hIn : owner ∈ allNodes) :
    lookupDeps (allNodes.map (fun nid => (nid, (edges.filter (fun e => e.1 = nid)).map Prod.snd)))
      owner = (edges.filter (fun e => e.1 = owner)).map Prod.snd := by
  induction allNodes with
  | nil => cases hIn
  | cons n ns ih =>
      simp only [List.map_cons, lookupDeps]
      by_cases h : n = owner
      · subst h; simp
      · simp only [h, ite_false]
        rcases List.mem_cons.mp hIn with rfl | hTail
        · exact absurd rfl h
        · exact ih hTail

theorem lookupDeps_dense_of_not_mem (edges : List (Nat × Nat)) (allNodes : List Nat)
    (owner : Nat) (hOut : owner ∉ allNodes) :
    lookupDeps (allNodes.map (fun nid => (nid, (edges.filter (fun e => e.1 = nid)).map Prod.snd)))
      owner = [] := by
  induction allNodes with
  | nil => rfl
  | cons n ns ih =>
      simp only [List.map_cons, lookupDeps]
      have hne : n ≠ owner := fun heq => hOut (heq ▸ List.Mem.head ns)
      simp only [hne, ite_false]
      exact ih (fun h => hOut (List.Mem.tail n h))

theorem activeOwner_mem_ancestors (anc : List (Nat × Option Nat)) (r k : Nat)
    (h : activeOwner anc r = some k) :
    (r, some k) ∈ anc := by
  induction anc with
  | nil => simp [activeOwner] at h
  | cons hd tl ih =>
      rcases hd with ⟨pRid, optCtrl⟩
      simp only [activeOwner] at h
      by_cases hEq : pRid = r
      · subst hEq
        simp only [ite_true] at h
        subst h
        exact List.Mem.head tl
      · simp only [hEq, ite_false] at h
        exact List.Mem.tail _ (ih h)

theorem edge_in_dense_is_control_owner (valDefs : Nat → Option ValueDef)
    (visits : List RegionVisit) (owner defNid : Nat)
    (hEdge : (owner, defNid) ∈ collectEdgesDense valDefs visits) :
    IsControlOwner visits owner := by
  unfold collectEdgesDense at hEdge
  rw [List.mem_flatMap] at hEdge
  rcases hEdge with ⟨v, hvMem, hScan⟩
  unfold scanRegionEdges at hScan
  rw [List.mem_filterMap] at hScan
  rcases hScan with ⟨vid, _, hCap⟩
  unfold captureEdge at hCap
  cases hDef : valDefs vid with
  | none => simp [hDef] at hCap
  | some defv =>
      simp only [hDef] at hCap
      split at hCap
      · cases hOrig : defv.origin with
        | regionParam => simp [hOrig] at hCap
        | nodeOutput dn =>
            simp only [hOrig] at hCap
            cases hAct : activeOwner v.ancestors defv.region with
            | none => simp [hAct] at hCap
            | some ow =>
                simp only [hAct, Option.some.injEq, Prod.mk.injEq] at hCap
                rcases hCap with ⟨rfl, _⟩
                exact ⟨v, hvMem, defv.region, activeOwner_mem_ancestors v.ancestors defv.region ow hAct⟩
      · cases hCap

/-- Core Theorem 1: Sparse control-capture table yields the exact same edge set as
    the dense full-module table (provided `allNodes` contains all control owners). -/
theorem sparse_dense_edge_set_equiv (valDefs : Nat → Option ValueDef)
    (visits : List RegionVisit) (allNodes : List Nat)
    (hCover : ∀ k, IsControlOwner visits k → k ∈ allNodes)
    (owner defNid : Nat) :
    tableHasEdge (sparseCaptureTable valDefs visits) owner defNid ↔
      tableHasEdge (denseCaptureTable valDefs visits allNodes) owner defNid := by
  unfold tableHasEdge
  rw [mem_lookupDeps_sparse]
  unfold denseCaptureTable
  by_cases hIn : owner ∈ allNodes
  · rw [lookupDeps_dense_of_mem _ allNodes owner hIn]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hMem
      exact ⟨(owner, defNid), ⟨hMem, rfl⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hMem, rfl⟩, rfl⟩
      exact hMem
  · rw [lookupDeps_dense_of_not_mem _ allNodes owner hIn]
    simp only [List.not_mem_nil, iff_false]
    intro hMem
    exact hIn (hCover owner (edge_in_dense_is_control_owner valDefs visits owner defNid hMem))

theorem insertSparseEdge_preserves_nonempty (tbl : List (Nat × List Nat)) (e : Nat × Nat)
    (hNon : ∀ p ∈ tbl, p.2 ≠ []) :
    ∀ p ∈ insertSparseEdge tbl e, p.2 ≠ [] := by
  rcases e with ⟨owner, defNid⟩
  induction tbl with
  | nil =>
      intro p hp
      simp only [insertSparseEdge, List.mem_singleton] at hp
      subst hp
      simp
  | cons hd tl ih =>
      rcases hd with ⟨k, ps⟩
      intro p hp
      simp only [insertSparseEdge] at hp
      by_cases hko : k = owner
      · simp only [hko, ite_true, List.mem_cons] at hp
        rcases hp with rfl | hTail
        · unfold pushDedup
          cases hLast : ps.getLast? with
          | none => simp
          | some z =>
              by_cases hzy : z = defNid
              · simp only [hzy, ite_true]
                exact hNon (k, ps) (List.Mem.head tl)
              · simp [hzy]
        · exact hNon p (List.Mem.tail _ hTail)
      · simp only [hko, ite_false, List.mem_cons] at hp
        rcases hp with rfl | hTail
        · exact hNon (k, ps) (List.Mem.head tl)
        · exact ih (fun q hq => hNon q (List.Mem.tail _ hq)) p hTail

/-- Every entry in `sparseCaptureTable` has a non-empty producer list. -/
theorem sparse_keys_nonempty (valDefs : Nat → Option ValueDef) (visits : List RegionVisit) :
    ∀ p ∈ sparseCaptureTable valDefs visits, p.2 ≠ [] := by
  unfold sparseCaptureTable
  suffices h : ∀ (tbl : List (Nat × List Nat)) (es : List (Nat × Nat)),
      (∀ p ∈ tbl, p.2 ≠ []) → ∀ p ∈ es.foldl insertSparseEdge tbl, p.2 ≠ [] by
    exact h [] (collectEdgesSparse valDefs visits) (fun _ hp => by cases hp)
  intro tbl es
  induction es generalizing tbl with
  | nil => intro hNon; exact hNon
  | cons e rest ih =>
      intro hNon
      exact ih (insertSparseEdge tbl e) (insertSparseEdge_preserves_nonempty tbl e hNon)

theorem insertSparseEdge_keys_mem (tbl : List (Nat × List Nat)) (e : Nat × Nat) (k : Nat)
    (ps : List Nat) (hMem : (k, ps) ∈ insertSparseEdge tbl e) :
    k = e.1 ∨ ∃ qs, (k, qs) ∈ tbl := by
  rcases e with ⟨owner, defNid⟩
  induction tbl with
  | nil =>
      simp only [insertSparseEdge, List.mem_singleton, Prod.mk.injEq] at hMem
      exact Or.inl hMem.1
  | cons hd tl ih =>
      rcases hd with ⟨hk, hps⟩
      simp only [insertSparseEdge] at hMem
      by_cases hko : hk = owner
      · subst hko
        simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, _⟩ | hTail
        · exact Or.inl rfl
        · exact Or.inr ⟨ps, List.Mem.tail _ hTail⟩
      · simp only [hko, ↓reduceIte] at hMem
        simp only [List.mem_cons, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, _⟩ | hTail
        · exact Or.inr ⟨hps, List.Mem.head tl⟩
        · rcases ih hTail with rfl | ⟨qs, hqs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨qs, List.Mem.tail _ hqs⟩

/-- Every key in `sparseCaptureTable` is a genuine control-node owner from `visits`. -/
theorem sparse_keys_are_control_owners (valDefs : Nat → Option ValueDef)
    (visits : List RegionVisit) (k : Nat) (ps : List Nat)
    (hMem : (k, ps) ∈ sparseCaptureTable valDefs visits) :
    IsControlOwner visits k := by
  have hAux : ∀ (tbl : List (Nat × List Nat)) (es : List (Nat × Nat)),
      (∀ a b, (a, b) ∈ tbl → IsControlOwner visits a) →
      (∀ e ∈ es, IsControlOwner visits e.1) →
      ∀ a b, (a, b) ∈ es.foldl insertSparseEdge tbl → IsControlOwner visits a := by
    intro tbl es
    induction es generalizing tbl with
    | nil => intro hTbl _ a b hab; exact hTbl a b hab
    | cons e rest ih =>
        intro hTbl hEs a b hab
        apply ih (insertSparseEdge tbl e) _ (fun x hx => hEs x (List.Mem.tail e hx)) a b hab
        intro c d hcd
        rcases insertSparseEdge_keys_mem tbl e c d hcd with rfl | ⟨qs, hqs⟩
        · exact hEs e (List.Mem.head rest)
        · exact hTbl c qs hqs
  apply hAux [] (collectEdgesSparse valDefs visits) (fun _ _ h => by cases h) _ k ps hMem
  intro e he
  rw [collectEdgesSparse_eq_dense] at he
  exact edge_in_dense_is_control_owner valDefs visits e.1 e.2 he

/-! ## 2. Intra-Region DAG Dependencies & Valid Topological Orderings -/

/-- Intra-region DAG with direct input deps, keypath deps, control-capture deps, and results. -/
structure DagRegion where
  nodes : List Nat
  directInputs : Nat → List Nat
  keypathDeps : Nat → List Nat
  captureDeps : Nat → List Nat
  results : List Nat

/-- Combined dependency list of node `u` (order-deterministic per node). -/
def allDeps (r : DagRegion) (u : Nat) : List Nat :=
  r.directInputs u ++ r.keypathDeps u ++ r.captureDeps u

/-- Local dependency predicate: `d` is a direct input, keypath dep, or control-capture dep of `u`. -/
def LocalDep (r : DagRegion) (u d : Nat) : Prop :=
  d ∈ r.directInputs u ∨ d ∈ r.keypathDeps u ∨ d ∈ r.captureDeps u

theorem mem_allDeps_iff (r : DagRegion) (u d : Nat) :
    d ∈ allDeps r u ↔ LocalDep r u d := by
  unfold allDeps LocalDep
  simp only [List.mem_append, or_assoc]

/-- `Precedes ord d u` holds iff `d` appears strictly before `u` in `ord`. -/
def Precedes (ord : List Nat) (d u : Nat) : Prop :=
  ∃ p m s, ord = p ++ d :: m ++ u :: s

/-- `ValidTopoOrder r ord`: `ord` is a duplicate-free permutation of `r.nodes` honoring
    every local dependency (`directInputs`, `keypathDeps`, and `captureDeps`). -/
structure ValidTopoOrder (r : DagRegion) (ord : List Nat) : Prop where
  nodup : ord.Nodup
  mem_iff : ∀ x, x ∈ ord ↔ x ∈ r.nodes
  respects_deps : ∀ u d, u ∈ r.nodes → d ∈ r.nodes → LocalDep r u d → Precedes ord d u

/-- Fast-path predicate (`zed/selfhost/zir/hash/captures.zed` lines 270–289): `r.nodes` is already topological. -/
def IsAlreadyTopo (r : DagRegion) : Prop :=
  r.nodes.Nodup ∧ ∀ u d, u ∈ r.nodes → d ∈ r.nodes → LocalDep r u d → Precedes r.nodes d u

theorem already_ordered_is_valid_topo (r : DagRegion) (h : IsAlreadyTopo r) :
    ValidTopoOrder r r.nodes :=
  ⟨h.1, fun _ => Iff.rfl, h.2⟩

theorem precedes_irrefl (ord : List Nat) (hNodup : ord.Nodup) (x : Nat) :
    ¬ Precedes ord x x := by
  rintro ⟨p, m, s, hEq⟩
  subst hEq
  have hAssoc : (p ++ x :: (m ++ x :: s)).Nodup := by
    simpa [List.append_assoc] using hNodup
  have h1 : (x :: (m ++ x :: s)).Nodup := (List.nodup_append.mp hAssoc).2.1
  have h2 : x ∉ m ++ x :: s := (List.nodup_cons.mp h1).1
  exact h2 (List.mem_append_right m (List.Mem.head s))

theorem list_split_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ p s, xs = p ++ x :: s := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hTail
      · exact ⟨[], ys, rfl⟩
      · rcases ih hTail with ⟨p, s, rfl⟩
        exact ⟨y :: p, s, rfl⟩

theorem nodup_split_unique {α : Type} {p1 s1 p2 s2 : List α} {x : α}
    (hNodup : (p1 ++ x :: s1).Nodup) (hEq : p1 ++ x :: s1 = p2 ++ x :: s2) :
    p1 = p2 ∧ s1 = s2 := by
  induction p1 generalizing p2 with
  | nil =>
      cases p2 with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hEq
          exact ⟨rfl, hEq.2⟩
      | cons y p2' =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
          rcases hEq with ⟨hxy, hTail⟩
          subst hxy
          have hNotIn : x ∉ s1 := (List.nodup_cons.mp hNodup).1
          rw [hTail] at hNotIn
          exact absurd (List.mem_append_right p2' (List.Mem.head s2)) hNotIn
  | cons a p1' ih =>
      cases p2 with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
          rcases hEq with ⟨hax, _⟩
          subst hax
          have hNotIn : a ∉ p1' ++ a :: s1 := (List.nodup_cons.mp hNodup).1
          exact absurd (List.mem_append_right p1' (List.Mem.head s1)) hNotIn
      | cons b p2' =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          rcases hEq with ⟨hab, hTail⟩
          subst hab
          have hNodup' : (p1' ++ x :: s1).Nodup := (List.nodup_cons.mp hNodup).2
          rcases ih hNodup' hTail with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩

theorem precedes_mem_prefix {ord p s : List Nat} {d u : Nat}
    (hNodup : ord.Nodup) (hSplit : ord = p ++ u :: s) (hPrec : Precedes ord d u) :
    d ∈ p ∧ d ∉ u :: s := by
  rcases hPrec with ⟨p', m', s', hEq⟩
  have hRewrite : p' ++ d :: m' ++ u :: s' = (p' ++ d :: m') ++ u :: s' := by
    simp [List.append_assoc]
  rw [hSplit] at hNodup
  have hSame : p ++ u :: s = (p' ++ d :: m') ++ u :: s' := by
    rw [← hSplit, hEq, hRewrite]
  rcases nodup_split_unique hNodup hSame with ⟨rfl, rfl⟩
  have hIn : d ∈ p' ++ d :: m' := List.mem_append_right p' (List.Mem.head m')
  have hDisj := (List.nodup_append.mp hNodup).2.2
  exact ⟨hIn, fun hd => hDisj d hIn d hd rfl⟩

theorem precedes_prefix_len_lt {ord p1 s1 p2 s2 : List Nat} {d u : Nat}
    (hNodup : ord.Nodup) (hSplitU : ord = p1 ++ u :: s1)
    (hSplitD : ord = p2 ++ d :: s2) (hPrec : Precedes ord d u) :
    p2.length < p1.length := by
  rcases precedes_mem_prefix hNodup hSplitU hPrec with ⟨hdInP1, _⟩
  rcases list_split_of_mem hdInP1 with ⟨a, b, hp1⟩
  have hSame : p2 ++ d :: s2 = a ++ d :: (b ++ u :: s1) := by
    rw [← hSplitD, hSplitU, hp1]
    simp [List.append_assoc]
  rw [hSplitD] at hNodup
  rcases nodup_split_unique hNodup hSame with ⟨rfl, _⟩
  rw [hp1]
  simp [List.length_append]

/-! ## 3. Content-Addressed Digest Evaluation & α-Hash Order-Invariance Theorem -/

/-- Update digest environment `env` at node `u` with digest `d`. -/
def updateEnv {δ : Type} (env : Nat → Option δ) (u : Nat) (d : δ) : Nat → Option δ :=
  fun x => if x = u then some d else env x

/-- Content-addressed digest of node `u` given current scoped digest environment `env`.
    Depends strictly on `u`'s static metadata and the digests of `allDeps r u`. -/
def evalNode {δ : Type} (r : DagRegion) (combine : Nat → List (Option δ) → δ)
    (env : Nat → Option δ) (u : Nat) : δ :=
  combine u ((allDeps r u).map env)

/-- Evaluate a region's nodes sequentially along topological order `ord`. -/
def evalOrder {δ : Type} (r : DagRegion) (combine : Nat → List (Option δ) → δ)
    (env0 : Nat → Option δ) : List Nat → (Nat → Option δ)
  | [] => env0
  | u :: rest =>
      let d := evalNode r combine env0 u
      evalOrder r combine (updateEnv env0 u d) rest

/-- Region result digests produced by evaluating along `ord`. -/
def evalRegionResults {δ : Type} (r : DagRegion) (combine : Nat → List (Option δ) → δ)
    (env0 : Nat → Option δ) (ord : List Nat) : List (Option δ) :=
  r.results.map (evalOrder r combine env0 ord)

theorem evalOrder_append {δ : Type} (r : DagRegion) (combine : Nat → List (Option δ) → δ)
    (env0 : Nat → Option δ) (xs ys : List Nat) :
    evalOrder r combine env0 (xs ++ ys) =
      evalOrder r combine (evalOrder r combine env0 xs) ys := by
  induction xs generalizing env0 with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, evalOrder]
      exact ih _

theorem evalOrder_not_mem {δ : Type} (r : DagRegion) (combine : Nat → List (Option δ) → δ)
    (env0 : Nat → Option δ) (ord : List Nat) (v : Nat) (hNot : v ∉ ord) :
    evalOrder r combine env0 ord v = env0 v := by
  induction ord generalizing env0 with
  | nil => rfl
  | cons u us ih =>
      have hne : v ≠ u := fun h => hNot (h ▸ List.Mem.head us)
      have hTail : v ∉ us := fun h => hNot (List.Mem.tail u h)
      simp only [evalOrder]
      rw [ih (updateEnv env0 u (evalNode r combine env0 u)) hTail]
      simp [updateEnv, hne]

theorem evalOrder_at_split {δ : Type} (r : DagRegion) (combine : Nat → List (Option δ) → δ)
    (env0 : Nat → Option δ) (p s : List Nat) (v : Nat) (hNotS : v ∉ s) :
    evalOrder r combine env0 (p ++ v :: s) v =
      some (evalNode r combine (evalOrder r combine env0 p) v) := by
  rw [evalOrder_append]
  simp only [evalOrder]
  rw [evalOrder_not_mem r combine _ s v hNotS]
  simp [updateEnv]

theorem evalNode_congr {δ : Type} (r : DagRegion) (combine : Nat → List (Option δ) → δ)
    (env1 env2 : Nat → Option δ) (u : Nat)
    (hEq : ∀ d, LocalDep r u d → env1 d = env2 d) :
    evalNode r combine env1 u = evalNode r combine env2 u := by
  unfold evalNode
  congr 1
  apply List.map_congr_left
  intro d hd
  exact hEq d ((mem_allDeps_iff r u d).mp hd)

/-- Core Theorem 2 (`alpha_hash` Value Digest Topological Order Invariance):
    Any two valid topological orderings of a DAG region honoring direct inputs,
    keypath deps, and control-capture deps assign identical content-addressed
    digests to every value `v`. -/
theorem alpha_hash_topo_order_invariant {δ : Type} (r : DagRegion)
    (combine : Nat → List (Option δ) → δ) (env0 : Nat → Option δ)
    (ord1 ord2 : List Nat) (h1 : ValidTopoOrder r ord1) (h2 : ValidTopoOrder r ord2) :
    ∀ v, evalOrder r combine env0 ord1 v = evalOrder r combine env0 ord2 v := by
  have hInside : ∀ (k : Nat) (v : Nat) (p1 s1 : List Nat),
      p1.length = k → ord1 = p1 ++ v :: s1 →
      evalOrder r combine env0 ord1 v = evalOrder r combine env0 ord2 v := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro v p1 s1 hLen hSplit1
        have hvIn1 : v ∈ ord1 := hSplit1 ▸ List.mem_append_right p1 (List.Mem.head s1)
        have hvInR : v ∈ r.nodes := (h1.mem_iff v).mp hvIn1
        have hvIn2 : v ∈ ord2 := (h2.mem_iff v).mpr hvInR
        rcases list_split_of_mem hvIn2 with ⟨p2, s2, hSplit2⟩
        have hvNotS1 : v ∉ s1 := by
          have hN := h1.nodup
          rw [hSplit1] at hN
          exact (List.nodup_cons.mp (List.nodup_append.mp hN).2.1).1
        have hvNotS2 : v ∉ s2 := by
          have hN := h2.nodup
          rw [hSplit2] at hN
          exact (List.nodup_cons.mp (List.nodup_append.mp hN).2.1).1
        rw [hSplit1, evalOrder_at_split r combine env0 p1 s1 v hvNotS1]
        rw [hSplit2, evalOrder_at_split r combine env0 p2 s2 v hvNotS2]
        congr 1
        apply evalNode_congr
        intro d hDep
        by_cases hdInR : d ∈ r.nodes
        · have hPrec1 : Precedes ord1 d v := h1.respects_deps v d hvInR hdInR hDep
          have hPrec2 : Precedes ord2 d v := h2.respects_deps v d hvInR hdInR hDep
          rcases precedes_mem_prefix h1.nodup hSplit1 hPrec1 with ⟨_, hdNotTail1⟩
          rcases precedes_mem_prefix h2.nodup hSplit2 hPrec2 with ⟨_, hdNotTail2⟩
          have hdEq1 : evalOrder r combine env0 p1 d = evalOrder r combine env0 ord1 d := by
            rw [hSplit1, evalOrder_append, evalOrder_not_mem r combine _ (v :: s1) d hdNotTail1]
          have hdEq2 : evalOrder r combine env0 p2 d = evalOrder r combine env0 ord2 d := by
            rw [hSplit2, evalOrder_append, evalOrder_not_mem r combine _ (v :: s2) d hdNotTail2]
          rw [hdEq1, hdEq2]
          have hdIn1 : d ∈ ord1 := (h1.mem_iff d).mpr hdInR
          rcases list_split_of_mem hdIn1 with ⟨pd, sd, hSplitD⟩
          have hLt : pd.length < k := by
            rw [← hLen]
            exact precedes_prefix_len_lt h1.nodup hSplit1 hSplitD hPrec1
          exact ih pd.length hLt d pd sd rfl hSplitD
        · have hdNot1 : d ∉ ord1 := fun h => hdInR ((h1.mem_iff d).mp h)
          have hdNot2 : d ∉ ord2 := fun h => hdInR ((h2.mem_iff d).mp h)
          have hdNotP1 : d ∉ p1 := fun h => hdNot1 (hSplit1 ▸ List.mem_append_left (v :: s1) h)
          have hdNotP2 : d ∉ p2 := fun h => hdNot2 (hSplit2 ▸ List.mem_append_left (v :: s2) h)
          rw [evalOrder_not_mem r combine env0 p1 d hdNotP1]
          rw [evalOrder_not_mem r combine env0 p2 d hdNotP2]
  intro v
  by_cases hv : v ∈ r.nodes
  · rcases list_split_of_mem ((h1.mem_iff v).mpr hv) with ⟨p1, s1, hSplit1⟩
    exact hInside p1.length v p1 s1 rfl hSplit1
  · have hvNot1 : v ∉ ord1 := fun h => hv ((h1.mem_iff v).mp h)
    have hvNot2 : v ∉ ord2 := fun h => hv ((h2.mem_iff v).mp h)
    rw [evalOrder_not_mem r combine env0 ord1 v hvNot1]
    rw [evalOrder_not_mem r combine env0 ord2 v hvNot2]

/-- Core Theorem 2b (`alpha_hash` Region Result Order Invariance):
    Any two valid topological orderings yield identical region result digests. -/
theorem alpha_hash_region_results_order_invariant {δ : Type} (r : DagRegion)
    (combine : Nat → List (Option δ) → δ) (env0 : Nat → Option δ)
    (ord1 ord2 : List Nat) (h1 : ValidTopoOrder r ord1) (h2 : ValidTopoOrder r ord2) :
    evalRegionResults r combine env0 ord1 = evalRegionResults r combine env0 ord2 := by
  unfold evalRegionResults
  apply List.map_congr_left
  intro v _
  exact alpha_hash_topo_order_invariant r combine env0 ord1 ord2 h1 h2 v

/-- Core Theorem 2c (`zed/selfhost/zir/hash/captures.zed` Already-Ordered Fast Path Soundness):
    When `r.nodes` is already topologically ordered, skipping CSR `topo_sort`
    produces the exact same value and region-result digests as any valid topological sort. -/
theorem fast_path_already_topo_eq_topo_sort {δ : Type} (r : DagRegion)
    (combine : Nat → List (Option δ) → δ) (env0 : Nat → Option δ)
    (hFast : IsAlreadyTopo r) (ord : List Nat) (hOrd : ValidTopoOrder r ord) :
    (∀ v, evalOrder r combine env0 r.nodes v = evalOrder r combine env0 ord v) ∧
      evalRegionResults r combine env0 r.nodes = evalRegionResults r combine env0 ord :=
  ⟨alpha_hash_topo_order_invariant r combine env0 r.nodes ord
      (already_ordered_is_valid_topo r hFast) hOrd,
   alpha_hash_region_results_order_invariant r combine env0 r.nodes ord
      (already_ordered_is_valid_topo r hFast) hOrd⟩

/-- Core Theorem 2d (End-to-End Sparse-Table Topological Order Equivalence):
    A region built from the sparse control-capture table admits the exact same
    valid topological orders as one built from the dense full-module table, and
    therefore yields identical `alpha_hash` value and region-result digests. -/
theorem sparse_table_topo_equiv_dense_table {δ : Type}
    (valDefs : Nat → Option ValueDef) (visits : List RegionVisit) (allNodes : List Nat)
    (hCover : ∀ k, IsControlOwner visits k → k ∈ allNodes)
    (nodes : List Nat) (directInputs keypathDeps : Nat → List Nat) (results : List Nat)
    (combine : Nat → List (Option δ) → δ) (env0 : Nat → Option δ)
    (ordS ordD : List Nat)
    (hS : ValidTopoOrder
      ⟨nodes, directInputs, keypathDeps, lookupDeps (sparseCaptureTable valDefs visits), results⟩ ordS)
    (hD : ValidTopoOrder
      ⟨nodes, directInputs, keypathDeps, lookupDeps (denseCaptureTable valDefs visits allNodes), results⟩ ordD) :
    ∀ v,
      evalOrder ⟨nodes, directInputs, keypathDeps, lookupDeps (sparseCaptureTable valDefs visits), results⟩
        combine env0 ordS v =
      evalOrder ⟨nodes, directInputs, keypathDeps, lookupDeps (sparseCaptureTable valDefs visits), results⟩
        combine env0 ordD v := by
  have hDAsSparse :
      ValidTopoOrder
        ⟨nodes, directInputs, keypathDeps, lookupDeps (sparseCaptureTable valDefs visits), results⟩ ordD := by
    refine ⟨hD.nodup, hD.mem_iff, ?_⟩
    intro u d hu hd hDep
    apply hD.respects_deps u d hu hd
    rcases hDep with hIn | hKp | hCap
    · exact Or.inl hIn
    · exact Or.inr (Or.inl hKp)
    · exact Or.inr (Or.inr ((sparse_dense_edge_set_equiv valDefs visits allNodes hCover u d).mp hCap))
  exact alpha_hash_topo_order_invariant _ combine env0 ordS ordD hS hDAsSparse

/-! ## 4. Concrete Counterexample Rejection Theorems -/

/-- Concrete collision-free digest combiner over `Nat` for counterexample witnesses. -/
def ceCombine (u : Nat) (depDigests : List (Option Nat)) : Nat :=
  let depSum := depDigests.foldl (fun acc opt =>
    match opt with
    | none => acc * 131 + 1
    | some d => acc * 131 + d + 2) 0
  (u + 1) * 1000 + depSum

/-- Concrete 2-node region: node `0` is captured inside control node `1`'s child region. -/
def ceCaptureRegion : DagRegion :=
  { nodes := [0, 1]
    directInputs := fun _ => []
    keypathDeps := fun _ => []
    captureDeps := fun u => if u = 1 then [0] else []
    results := [1] }

/-- Broken region omitting the control-capture dependency edge `(1, 0)`. -/
def ceMissingCaptureRegion : DagRegion :=
  { nodes := [0, 1]
    directInputs := fun _ => []
    keypathDeps := fun _ => []
    captureDeps := fun _ => []
    results := [1] }

/-- Concrete 2-node region: node `1`'s output keypath depends on node `0`. -/
def ceKeypathRegion : DagRegion :=
  { nodes := [0, 1]
    directInputs := fun _ => []
    keypathDeps := fun u => if u = 1 then [0] else []
    captureDeps := fun _ => []
    results := [1] }

def emptyEnv : Nat → Option Nat := fun _ => none

theorem ce_valid_order_01 : ValidTopoOrder ceCaptureRegion [0, 1] := by
  refine ⟨by decide, fun x => Iff.rfl, ?_⟩
  intro u d hu hd hDep
  simp only [ceCaptureRegion, LocalDep, List.mem_cons, List.not_mem_nil, or_false] at hu hd hDep
  rcases hDep with h1 | h2 | h3
  · cases h1
  · cases h2
  · rcases hu with rfl | rfl
    · simp at h3
    · simp only [ite_true, List.mem_singleton] at h3
      subst h3
      exact ⟨[], [], [], rfl⟩

theorem ce_invalid_order_10_rejected : ¬ ValidTopoOrder ceCaptureRegion [1, 0] := by
  intro hValid
  have hPrec : Precedes [1, 0] 0 1 :=
    hValid.respects_deps 1 0 (by simp [ceCaptureRegion]) (by simp [ceCaptureRegion])
      (Or.inr (Or.inr (by simp [ceCaptureRegion])))
  rcases hPrec with ⟨p, m, s, hEq⟩
  cases p with
  | nil => simp at hEq
  | cons a p' =>
      cases p' with
      | nil =>
          cases m with
          | nil => simp at hEq
          | cons b m' => simp at hEq
      | cons c p'' => simp at hEq

theorem ce_missing_capture_admits_invalid_order :
    ValidTopoOrder ceMissingCaptureRegion [1, 0] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro x
    simp only [ceMissingCaptureRegion, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h
  · intro u d _ _ hDep
    simp [ceMissingCaptureRegion, LocalDep] at hDep

theorem ce_missing_capture_breaks_node_digest :
    evalOrder ceCaptureRegion ceCombine emptyEnv [1, 0] 1 ≠
      evalOrder ceCaptureRegion ceCombine emptyEnv [0, 1] 1 := by
  decide

theorem ce_missing_capture_breaks_region_result :
    evalRegionResults ceCaptureRegion ceCombine emptyEnv [1, 0] ≠
      evalRegionResults ceCaptureRegion ceCombine emptyEnv [0, 1] := by
  decide

theorem ce_missing_keypath_rejects_and_breaks_digest :
    ¬ ValidTopoOrder ceKeypathRegion [1, 0] ∧
      evalOrder ceKeypathRegion ceCombine emptyEnv [1, 0] 1 ≠
        evalOrder ceKeypathRegion ceCombine emptyEnv [0, 1] 1 := by
  constructor
  · intro hValid
    have hPrec : Precedes [1, 0] 0 1 :=
      hValid.respects_deps 1 0 (by simp [ceKeypathRegion]) (by simp [ceKeypathRegion])
        (Or.inr (Or.inl (by simp [ceKeypathRegion])))
    rcases hPrec with ⟨p, m, s, hEq⟩
    cases p with
    | nil => simp at hEq
    | cons a p' =>
        cases p' with
        | nil =>
            cases m with
            | nil => simp at hEq
            | cons b m' => simp at hEq
        | cons c p'' => simp at hEq
  · decide

/-- Concrete witness: depth-0 region skipped while depth-1 control-nested region emits `(1, 0)`. -/
def ceValDefs : Nat → Option ValueDef
  | 10 => some ⟨0, ValueOrigin.nodeOutput 0⟩
  | _ => none

def ceVisits : List RegionVisit :=
  [ ⟨0, [], [10]⟩,
    ⟨1, [(0, some 1)], [10]⟩ ]

theorem ce_depth_zero_skip_matches_dense :
    lookupDeps (sparseCaptureTable ceValDefs ceVisits) 1 = [0] ∧
      lookupDeps (denseCaptureTable ceValDefs ceVisits [0, 1]) 1 = [0] ∧
      lookupDeps (sparseCaptureTable ceValDefs ceVisits) 0 = [] := by
  decide

/-! ## 5. Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.ZirHashCapturesTopoSound.activeOwner_none_of_ctrlDepth_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.activeOwner_none_of_ctrlDepth_zero
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.captureEdge_none_of_ctrlDepth_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.captureEdge_none_of_ctrlDepth_zero
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.scanRegionEdges_nil_of_ctrlDepth_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.scanRegionEdges_nil_of_ctrlDepth_zero
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.collectEdgesSparse_eq_dense' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.collectEdgesSparse_eq_dense
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.no_control_ancestors_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.no_control_ancestors_empty
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.mem_pushDedup' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.mem_pushDedup
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.lookupDeps_insertSparseEdge' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.lookupDeps_insertSparseEdge
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.mem_lookupDeps_foldl_insert' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.mem_lookupDeps_foldl_insert
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.mem_lookupDeps_sparse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.mem_lookupDeps_sparse
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.lookupDeps_dense_of_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.lookupDeps_dense_of_mem
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.lookupDeps_dense_of_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.lookupDeps_dense_of_not_mem
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.activeOwner_mem_ancestors' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.activeOwner_mem_ancestors
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.edge_in_dense_is_control_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.edge_in_dense_is_control_owner
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.sparse_dense_edge_set_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.sparse_dense_edge_set_equiv
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.insertSparseEdge_preserves_nonempty' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.insertSparseEdge_preserves_nonempty
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.sparse_keys_nonempty' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.sparse_keys_nonempty
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.insertSparseEdge_keys_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.insertSparseEdge_keys_mem
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.sparse_keys_are_control_owners' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.sparse_keys_are_control_owners
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.mem_allDeps_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.mem_allDeps_iff
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.already_ordered_is_valid_topo' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.already_ordered_is_valid_topo
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.precedes_irrefl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.precedes_irrefl
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.list_split_of_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.list_split_of_mem
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.nodup_split_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.nodup_split_unique
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.precedes_mem_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.precedes_mem_prefix
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.precedes_prefix_len_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.precedes_prefix_len_lt
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.evalOrder_append' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.evalOrder_append
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.evalOrder_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.evalOrder_not_mem
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.evalOrder_at_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.evalOrder_at_split
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.evalNode_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.evalNode_congr
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.alpha_hash_topo_order_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.alpha_hash_topo_order_invariant
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.alpha_hash_region_results_order_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.alpha_hash_region_results_order_invariant
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.fast_path_already_topo_eq_topo_sort' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.fast_path_already_topo_eq_topo_sort
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.sparse_table_topo_equiv_dense_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.sparse_table_topo_equiv_dense_table
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.ce_valid_order_01' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.ce_valid_order_01
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.ce_invalid_order_10_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.ce_invalid_order_10_rejected
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.ce_missing_capture_admits_invalid_order' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.ce_missing_capture_admits_invalid_order
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.ce_missing_capture_breaks_node_digest' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.ce_missing_capture_breaks_node_digest
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.ce_missing_capture_breaks_region_result' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.ce_missing_capture_breaks_region_result
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.ce_missing_keypath_rejects_and_breaks_digest' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.ce_missing_keypath_rejects_and_breaks_digest
/-- info: 'ZedVerify.ZirHashCapturesTopoSound.ce_depth_zero_skip_matches_dense' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ZirHashCapturesTopoSound.ce_depth_zero_skip_matches_dense

end ZedVerify.ZirHashCapturesTopoSound
