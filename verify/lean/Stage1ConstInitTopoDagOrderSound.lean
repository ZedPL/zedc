/-
  Stage1ConstInitTopoDagOrderSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for C51: Topological DAG Constant Initialization & Cycle-Detection Soundness.

  Standalone zero-trust Lean 4.36.0 proof using pure Lean 4 core + `Init` with zero external
  imports, kernel-checked under `--trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Stage1ConstInitTopoDagOrderSound

/-! === PART 1: CONSTANT AST, DEPENDENCY GRAPHS, AND WELL-FORMEDNESS === -/

abbrev ConstId := Nat
inductive ConstExpr where
  | lit (v : Int)
  | ref (c : ConstId)
  | neg (e : ConstExpr)
  | add (a b : ConstExpr)
  | sub (a b : ConstExpr)
  | mul (a b : ConstExpr)
  deriving Repr, DecidableEq
def exprDeps : ConstExpr → List ConstId
  | .lit _ => []
  | .ref c => [c]
  | .neg e => exprDeps e
  | .add a b | .sub a b | .mul a b => exprDeps a ++ exprDeps b
structure ConstDecl where
  id : ConstId
  expr : ConstExpr
  deriving Repr, DecidableEq
structure DepGraph where
  nodes : List ConstId
  deps : ConstId → List ConstId
def findDecl (decls : List ConstDecl) (c : ConstId) : Option ConstDecl :=
  decls.find? (fun d => d.id == c)
def progToGraph (decls : List ConstDecl) : DepGraph where
  nodes := decls.map (·.id)
  deps u := match findDecl decls u with | some decl => exprDeps decl.expr | none => []
def DepEdge (g : DepGraph) (d u : ConstId) : Prop := d ∈ g.deps u
def GraphClosed (g : DepGraph) : Prop := ∀ u, u ∈ g.nodes → ∀ d, d ∈ g.deps u → d ∈ g.nodes
def ProgWellFormed (decls : List ConstDecl) : Prop :=
  (decls.map (·.id)).Nodup ∧ GraphClosed (progToGraph decls)
/-- Theorem 1: In a duplicate-free declaration list, `findDecl` recovers every member. -/
theorem findDecl_of_mem_nodup :
    ∀ (decls : List ConstDecl) (decl : ConstDecl),
      (decls.map (·.id)).Nodup → decl ∈ decls → findDecl decls decl.id = some decl
  | [], _, _, hMem => by cases hMem
  | d :: ds, decl, hNodup, hMem => by
    simp only [List.map_cons, List.nodup_cons] at hNodup
    cases hMem with
    | head => simp [findDecl]
    | tail _ hInTail =>
      have hNe : d.id ≠ decl.id := fun hEq => hNodup.1 (hEq ▸ List.mem_map_of_mem hInTail)
      simp only [findDecl, List.find?_cons, beq_false_of_ne hNe]
      exact findDecl_of_mem_nodup ds decl hNodup.2 hInTail
/-- Theorem 2: If `findDecl decls c = some decl`, then `decl ∈ decls` and `decl.id = c`. -/
theorem findDecl_some_mem_and_id (decls : List ConstDecl) (c : ConstId) (decl : ConstDecl)
    (h : findDecl decls c = some decl) : decl ∈ decls ∧ decl.id = c := by
  unfold findDecl at h
  exact ⟨List.mem_of_find?_eq_some h, eq_of_beq (by simpa using List.find?_some h)⟩
/-- Theorem 3: For a duplicate-free declaration list, `progToGraph` maps every declared constant
    to its exact expression dependency list. -/
theorem progToGraph_deps_of_mem (decls : List ConstDecl) (decl : ConstDecl)
    (hNodup : (decls.map (·.id)).Nodup) (hMem : decl ∈ decls) :
    (progToGraph decls).deps decl.id = exprDeps decl.expr := by
  simp [progToGraph, findDecl_of_mem_nodup decls decl hNodup hMem]

/-! === PART 2: REACHABILITY, CYCLES, AND TOPOLOGICAL ORDERING SPECIFICATION === -/
inductive DepPath (g : DepGraph) : ConstId → ConstId → Prop where
  | single {a b : ConstId} : DepEdge g a b → DepPath g a b
  | step {a b c : ConstId} : DepEdge g a b → DepPath g b c → DepPath g a c
def HasCycle (g : DepGraph) : Prop := ∃ u, u ∈ g.nodes ∧ DepPath g u u
def IsAcyclic (g : DepGraph) : Prop := ¬ HasCycle g
def Precedes (ord : List ConstId) (a b : ConstId) : Prop :=
  ∃ (i j : Nat), i < j ∧ ord[i]? = some a ∧ ord[j]? = some b
def IsTopoOrder (g : DepGraph) (ord : List ConstId) : Prop :=
  ord.Nodup ∧ (∀ u, u ∈ ord ↔ u ∈ g.nodes) ∧
  (∀ u, u ∈ g.nodes → ∀ d, d ∈ g.deps u → Precedes ord d u)
/-- Theorem 4: Directed dependency paths are transitive. -/
theorem depPath_trans {g : DepGraph} {a b c : ConstId}
    (h1 : DepPath g a b) (h2 : DepPath g b c) : DepPath g a c := by
  induction h1 with
  | single hEdge => exact .step hEdge h2
  | step hEdge _ ih => exact .step hEdge (ih h2)
private theorem nodup_getElem?_inj {α : Type} :
    ∀ (xs : List α) {i j : Nat} {x : α}, xs.Nodup → xs[i]? = some x → xs[j]? = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | _ :: _, 0, _ + 1, _, hNd, hi, hj => by
    simp only [List.nodup_cons] at hNd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    simp only [List.getElem?_cons_succ] at hj
    subst hi; exact absurd (List.mem_of_getElem? hj) hNd.1
  | _ :: _, _ + 1, 0, _, hNd, hi, hj => by
    simp only [List.nodup_cons] at hNd
    simp only [List.getElem?_cons_succ] at hi
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj; exact absurd (List.mem_of_getElem? hi) hNd.1
  | _ :: as, _ + 1, _ + 1, _, hNd, hi, hj =>
    congrArg Nat.succ (nodup_getElem?_inj as (List.nodup_cons.mp hNd).2 hi hj)
/-- Theorem 5: Strict precedence is transitive on duplicate-free orders. -/
theorem precedes_trans_nodup {ord : List ConstId} {a b c : ConstId}
    (hNodup : ord.Nodup) (hab : Precedes ord a b) (hbc : Precedes ord b c) : Precedes ord a c := by
  obtain ⟨i, j, hij, hi, hj⟩ := hab; obtain ⟨j', k, hjk, hj', hk⟩ := hbc
  have hEq : j = j' := nodup_getElem?_inj ord hNodup hj hj'
  subst hEq; exact ⟨i, k, Nat.lt_trans hij hjk, hi, hk⟩
/-- Theorem 6: Strict precedence is irreflexive on duplicate-free orders. -/
theorem precedes_irrefl_nodup {ord : List ConstId} {u : ConstId}
    (hNodup : ord.Nodup) : ¬ Precedes ord u u := by
  rintro ⟨i, j, hij, hi, hj⟩
  have hEq : i = j := nodup_getElem?_inj ord hNodup hi hj
  omega
/-- Theorem 7: Strict precedence is asymmetric on duplicate-free orders. -/
theorem precedes_asymm_nodup {ord : List ConstId} {a b : ConstId}
    (hNodup : ord.Nodup) (hab : Precedes ord a b) : ¬ Precedes ord b a :=
  fun hba => precedes_irrefl_nodup hNodup (precedes_trans_nodup hNodup hab hba)
private theorem depPath_source_mem {g : DepGraph} {a b : ConstId}
    (hClosed : GraphClosed g) (hPath : DepPath g a b) (hb : b ∈ g.nodes) : a ∈ g.nodes := by
  induction hPath with
  | single he => exact hClosed _ hb _ he
  | step he _ ih => exact hClosed _ (ih hb) _ he
/-- Theorem 8: Every transitive dependency precedes its dependent in any topological order. -/
theorem isTopoOrder_path_precedes {g : DepGraph} {ord : List ConstId} {a b : ConstId}
    (hClosed : GraphClosed g) (hTopo : IsTopoOrder g ord)
    (hPath : DepPath g a b) (hb : b ∈ g.nodes) : Precedes ord a b := by
  induction hPath with
  | single hEdge => exact hTopo.2.2 _ hb _ hEdge
  | @step x y _ hEdge hRest ih =>
    exact precedes_trans_nodup hTopo.1 (hTopo.2.2 y (depPath_source_mem hClosed hRest hb) x hEdge) (ih hb)
/-- Theorem 9: Existence of a valid topological order implies the dependency graph is acyclic. -/
theorem isTopoOrder_implies_acyclic {g : DepGraph} {ord : List ConstId}
    (hClosed : GraphClosed g) (hTopo : IsTopoOrder g ord) : IsAcyclic g := by
  rintro ⟨u, hu, hCycle⟩
  exact precedes_irrefl_nodup hTopo.1 (isTopoOrder_path_precedes hClosed hTopo hCycle hu)
/-- Theorem 10: No valid topological order can exist for any closed cyclic dependency graph. -/
theorem hasCycle_no_topoOrder {g : DepGraph}
    (hClosed : GraphClosed g) (hCyc : HasCycle g) : ¬ ∃ ord, IsTopoOrder g ord := by
  rintro ⟨ord, hTopo⟩; exact isTopoOrder_implies_acyclic hClosed hTopo hCyc
/-- Theorem 11: Any self-dependency (`u ∈ g.deps u`) immediately creates a cycle. -/
theorem selfLoop_implies_hasCycle {g : DepGraph} {u : ConstId}
    (hu : u ∈ g.nodes) (hSelf : u ∈ g.deps u) : HasCycle g := ⟨u, hu, .single hSelf⟩
/-- Theorem 12: Any mutual dependency (`u ∈ g.deps v ∧ v ∈ g.deps u`) creates a cycle. -/
theorem mutualCycle_implies_hasCycle {g : DepGraph} {u v : ConstId}
    (hu : u ∈ g.nodes) (huv : u ∈ g.deps v) (hvu : v ∈ g.deps u) : HasCycle g :=
  ⟨u, hu, .step huv (.single hvu)⟩

/-! === PART 3: EXECUTABLE KAHN TOPOLOGICAL SORT — SOUNDNESS & COMPLETENESS === -/
def isReady (g : DepGraph) (done : List ConstId) (u : ConstId) : Bool :=
  (g.deps u).all (fun d => done.contains d)
def pickReady (g : DepGraph) (done : List ConstId) : List ConstId → Option (ConstId × List ConstId)
  | [] => none
  | u :: rest =>
    if isReady g done u then some (u, rest)
    else match pickReady g done rest with
      | none => none
      | some (v, rest') => some (v, u :: rest')
def kahnLoop (g : DepGraph) : Nat → List ConstId → List ConstId → Option (List ConstId)
  | _, done, [] => some done
  | 0, _, _ :: _ => none
  | fuel + 1, done, rem =>
    match pickReady g done rem with
    | none => none
    | some (u, rem') => kahnLoop g fuel (done ++ [u]) rem'
def kahnTopoSort (g : DepGraph) : Option (List ConstId) :=
  kahnLoop g g.nodes.length [] g.nodes
private theorem isReady_iff (g : DepGraph) (done : List ConstId) (u : ConstId) :
    isReady g done u = true ↔ ∀ d, d ∈ g.deps u → d ∈ done := by
  simp [isReady, List.all_eq_true]
private theorem pickReady_spec (g : DepGraph) (done : List ConstId) :
    ∀ (rem : List ConstId) (u : ConstId) (rem' : List ConstId),
      pickReady g done rem = some (u, rem') →
      isReady g done u = true ∧ u ∈ rem ∧ rem'.length + 1 = rem.length ∧
      (∀ x, x ∈ u :: rem' ↔ x ∈ rem) ∧ (rem.Nodup → u ∉ rem' ∧ rem'.Nodup)
  | [], _, _, h => by simp [pickReady] at h
  | a :: rest, u, rem', h => by
    unfold pickReady at h; split at h
    · rename_i hReady
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hReady, List.mem_cons_self, rfl, fun _ => Iff.rfl, List.nodup_cons.mp⟩
    · cases hRec : pickReady g done rest with
      | none => simp [hRec] at h
      | some vr =>
        rcases vr with ⟨v, rest'⟩
        simp only [hRec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hReady, hInRest, hLen, hMem, hNdImp⟩ := pickReady_spec g done rest v rest' hRec
        refine ⟨hReady, List.mem_cons_of_mem a hInRest, by simp [hLen], ?_, ?_⟩
        · intro x; constructor
          · intro hx; rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem a hInRest
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem a ((hMem x).mp (List.mem_cons_of_mem _ hx''))
          · intro hx; rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp ((hMem x).mpr hx') with rfl | hx''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem a hx'')
        · intro hNd
          obtain ⟨hANotIn, hRestNd⟩ := List.nodup_cons.mp hNd
          obtain ⟨hVNotIn, hRest'Nd⟩ := hNdImp hRestNd
          have hNe : v ≠ a := fun hEq => hANotIn (hEq ▸ hInRest)
          have hANotIn' : a ∉ rest' := fun hIn => hANotIn ((hMem a).mp (List.mem_cons_of_mem _ hIn))
          exact ⟨by simp [hNe, hVNotIn], List.nodup_cons.mpr ⟨hANotIn', hRest'Nd⟩⟩
private theorem pickReady_none_iff (g : DepGraph) (done : List ConstId) :
    ∀ (rem : List ConstId), pickReady g done rem = none ↔ ∀ u, u ∈ rem → isReady g done u = false
  | [] => by simp [pickReady]
  | a :: rest => by
    unfold pickReady
    by_cases hA : isReady g done a = true
    · simp only [hA, ↓reduceIte, reduceCtorEq, false_iff]
      intro hAll; have hF := hAll a List.mem_cons_self; rw [hA] at hF; cases hF
    · have hAF : isReady g done a = false := Bool.eq_false_iff.mpr hA
      simp only [hAF, Bool.false_eq_true, ↓reduceIte]
      have ih := pickReady_none_iff g done rest
      cases hRec : pickReady g done rest with
      | none =>
        simp only [true_iff]; intro u hu
        rcases List.mem_cons.mp hu with rfl | hIn
        · exact hAF
        · exact (ih.mp hRec) u hIn
      | some _ =>
        simp only [reduceCtorEq, false_iff]; intro hAll
        rw [ih.mpr (fun u hu => hAll u (List.mem_cons_of_mem a hu))] at hRec; cases hRec
private theorem precedes_append_right {xs ys : List ConstId} {a b : ConstId}
    (h : Precedes xs a b) : Precedes (xs ++ ys) a b := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  have hiLt : i < xs.length := by
    by_cases hLt : i < xs.length
    · exact hLt
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hLt)] at hi; cases hi
  have hjLt : j < xs.length := by
    by_cases hLt : j < xs.length
    · exact hLt
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hLt)] at hj; cases hj
  exact ⟨i, j, hij, by rw [List.getElem?_append_left hiLt]; exact hi,
    by rw [List.getElem?_append_left hjLt]; exact hj⟩
private theorem precedes_snoc_of_mem {xs : List ConstId} {d u : ConstId}
    (hd : d ∈ xs) : Precedes (xs ++ [u]) d u := by
  obtain ⟨i, hiLt, hiEq⟩ := List.getElem_of_mem hd
  exact ⟨i, xs.length, hiLt,
    by rw [List.getElem?_append_left hiLt, List.getElem?_eq_getElem hiLt, hiEq],
    by rw [List.getElem?_append_right (Nat.le_refl _)]; simp⟩
private def KahnInv (g : DepGraph) (done rem : List ConstId) : Prop :=
  (done ++ rem).Nodup ∧ (∀ x, x ∈ done ++ rem ↔ x ∈ g.nodes) ∧
  (∀ u, u ∈ done → ∀ d, d ∈ g.deps u → Precedes done d u)
private theorem kahnInv_step {g : DepGraph} {done rem rem' : List ConstId} {u : ConstId}
    (hInv : KahnInv g done rem) (hPick : pickReady g done rem = some (u, rem')) :
    KahnInv g (done ++ [u]) rem' ∧ rem'.length + 1 = rem.length := by
  obtain ⟨hReady, hInRem, hLen, hRemMem, hRemNd⟩ := pickReady_spec g done rem u rem' hPick
  obtain ⟨hNd, hCov, hPrec⟩ := hInv
  obtain ⟨hDoneNd, hRemOrigNd, hDisj⟩ := List.nodup_append.mp hNd
  obtain ⟨hUNotInRem', hRem'Nd⟩ := hRemNd hRemOrigNd
  refine ⟨⟨?_, ?_, ?_⟩, hLen⟩
  · rw [List.append_assoc]
    exact List.nodup_append.mpr ⟨hDoneNd, List.nodup_cons.mpr ⟨hUNotInRem', hRem'Nd⟩,
      fun x hx y hy hxy => by subst hxy; exact hDisj x hx x ((hRemMem x).mp hy) rfl⟩
  · intro x; rw [← hCov x]; simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h1 | rfl) | h2)
      · exact Or.inl h1
      · exact Or.inr hInRem
      · exact Or.inr ((hRemMem x).mp (List.mem_cons_of_mem _ h2))
    · rintro (h1 | h2)
      · exact Or.inl (Or.inl h1)
      · rcases List.mem_cons.mp ((hRemMem x).mpr h2) with rfl | h2'
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h2'
  · intro v hv d hd; rcases List.mem_append.mp hv with hInDone | hEqU
    · exact precedes_append_right (hPrec v hInDone d hd)
    · simp only [List.mem_singleton] at hEqU; subst hEqU
      exact precedes_snoc_of_mem ((isReady_iff g done v).mp hReady d hd)
private theorem kahnLoop_sound (g : DepGraph) :
    ∀ (fuel : Nat) (done rem ord : List ConstId),
      KahnInv g done rem → kahnLoop g fuel done rem = some ord → IsTopoOrder g ord
  | _, done, [], ord, hInv, hEq => by
    simp only [kahnLoop, Option.some.injEq] at hEq; subst hEq
    obtain ⟨hNd, hCov, hPrec⟩ := hInv; simp only [List.append_nil] at hNd hCov
    exact ⟨hNd, hCov, fun u hu d hd => hPrec u ((hCov u).mpr hu) d hd⟩
  | 0, _, _ :: _, _, _, hEq => by simp [kahnLoop] at hEq
  | fuel + 1, done, a :: rest, ord, hInv, hEq => by
    unfold kahnLoop at hEq
    cases hPick : pickReady g done (a :: rest) with
    | none => simp [hPick] at hEq
    | some ur =>
      rcases ur with ⟨u, rem'⟩; simp only [hPick] at hEq
      exact kahnLoop_sound g fuel (done ++ [u]) rem' ord (kahnInv_step hInv hPick).1 hEq
/-- Theorem 13: Kahn soundness — whenever `kahnTopoSort g = some ord` on a graph with unique
    node IDs, `ord` is a valid topological initialization order. -/
theorem kahnTopoSort_sound {g : DepGraph} {ord : List ConstId}
    (hNodup : g.nodes.Nodup) (hKahn : kahnTopoSort g = some ord) : IsTopoOrder g ord :=
  kahnLoop_sound g g.nodes.length [] g.nodes ord ⟨hNodup, fun _ => Iff.rfl, fun _ hu => by cases hu⟩ hKahn
/-- Theorem 14: Kahn fail-closed on cycles — any closed cyclic graph returns `none`. -/
theorem kahnTopoSort_fail_closed_on_cycle {g : DepGraph}
    (hNodup : g.nodes.Nodup) (hClosed : GraphClosed g) (hCyc : HasCycle g) :
    kahnTopoSort g = none := by
  cases hRes : kahnTopoSort g with
  | none => rfl
  | some ord => exact absurd ⟨ord, kahnTopoSort_sound hNodup hRes⟩ (hasCycle_no_topoOrder hClosed hCyc)
private theorem not_nodup_of_subset_longer :
    ∀ (xs ys : List ConstId), (∀ x, x ∈ xs → x ∈ ys) → ys.length < xs.length → ¬ xs.Nodup
  | [], _, _, hLen => by simp at hLen
  | a :: as, ys, hSub, hLen => by
    intro hNd; obtain ⟨hANotIn, hAsNd⟩ := List.nodup_cons.mp hNd
    have hAInYs : a ∈ ys := hSub a List.mem_cons_self
    have hSub' : ∀ x, x ∈ as → x ∈ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun hEq => hANotIn (by rw [← hEq]; exact hx))).mpr
        (hSub x (List.mem_cons_of_mem a hx))
    have hLen' : (ys.erase a).length < as.length := by
      have h1 := List.length_erase_of_mem hAInYs; have h2 := List.length_pos_of_mem hAInYs
      simp only [List.length_cons] at hLen; omega
    exact not_nodup_of_subset_longer as (ys.erase a) hSub' hLen' hAsNd
private def IsRevEdgeChain (g : DepGraph) : List ConstId → Prop
  | [] | [_] => True
  | a :: b :: rest => DepEdge g a b ∧ IsRevEdgeChain g (b :: rest)
private theorem depPath_of_revEdgeChain_mem (g : DepGraph) :
    ∀ (a : ConstId) (rest : List ConstId) (x : ConstId),
      IsRevEdgeChain g (a :: rest) → x ∈ rest → DepPath g a x
  | _, [], _, _, hMem => by cases hMem
  | a, b :: rest, x, ⟨hEdge, hTail⟩, hMem => by
    rcases List.mem_cons.mp hMem with rfl | hInRest
    · exact .single hEdge
    · exact .step hEdge (depPath_of_revEdgeChain_mem g b rest x hTail hInRest)
private theorem cycle_of_not_nodup_revEdgeChain (g : DepGraph) :
    ∀ (chain : List ConstId),
      IsRevEdgeChain g chain → (∀ x, x ∈ chain → x ∈ g.nodes) → ¬ chain.Nodup → HasCycle g
  | [], _, _, hNotNd => absurd List.nodup_nil hNotNd
  | a :: rest, hChain, hInNodes, hNotNd => by
    by_cases hAInRest : a ∈ rest
    · exact ⟨a, hInNodes a List.mem_cons_self, depPath_of_revEdgeChain_mem g a rest a hChain hAInRest⟩
    · have hRestChain : IsRevEdgeChain g rest := by cases rest with | nil => trivial | cons _ _ => exact hChain.2
      exact cycle_of_not_nodup_revEdgeChain g rest hRestChain
        (fun x hx => hInNodes x (List.mem_cons_of_mem a hx))
        (fun h => hNotNd (List.nodup_cons.mpr ⟨hAInRest, h⟩))
private theorem build_revEdgeChain_head (g : DepGraph) (rem : List ConstId)
    (hStep : ∀ u, u ∈ rem → ∃ d, d ∈ rem ∧ DepEdge g d u) :
    ∀ (k : Nat) (start : ConstId), start ∈ rem →
      ∃ (head : ConstId) (tail : List ConstId),
        head ∈ rem ∧ (head :: tail).length = k + 1 ∧
        IsRevEdgeChain g (head :: tail) ∧ (∀ x, x ∈ head :: tail → x ∈ rem)
  | 0, start, hStart => ⟨start, [], hStart, rfl, trivial, fun x hx => by simp at hx; subst hx; exact hStart⟩
  | k + 1, start, hStart => by
    obtain ⟨head, tail, hHeadMem, hLen, hChain, hSub⟩ := build_revEdgeChain_head g rem hStep k start hStart
    obtain ⟨prev, hPrevMem, hEdge⟩ := hStep head hHeadMem
    refine ⟨prev, head :: tail, hPrevMem, by simp [hLen], ⟨hEdge, hChain⟩, ?_⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · exact hPrevMem
    · exact hSub x hx'
/-- Theorem 15: Every non-empty remaining set of an acyclic closed graph contains a Kahn-ready node. -/
theorem exists_ready_of_acyclic {g : DepGraph} {done rem : List ConstId}
    (hClosed : GraphClosed g) (hAcyc : IsAcyclic g)
    (hCov : ∀ x, x ∈ done ++ rem ↔ x ∈ g.nodes) (hNonEmpty : rem ≠ []) :
    ∃ u, u ∈ rem ∧ isReady g done u = true := by
  by_cases hEx : ∃ u, u ∈ rem ∧ isReady g done u = true
  · exact hEx
  · exfalso
    have hStep : ∀ u, u ∈ rem → ∃ d, d ∈ rem ∧ DepEdge g d u := by
      intro u hu
      have hNotReady : isReady g done u = false := by
        cases hR : isReady g done u
        · rfl
        · exact absurd ⟨u, hu, hR⟩ hEx
      unfold isReady at hNotReady; rw [List.all_eq_false] at hNotReady
      obtain ⟨d, hdDep, hdNotDone⟩ := hNotReady
      have hdInBoth : d ∈ done ++ rem :=
        (hCov d).mpr (hClosed u ((hCov u).mp (List.mem_append_right done hu)) d hdDep)
      rcases List.mem_append.mp hdInBoth with hdDone | hdRem
      · exact absurd (List.contains_iff_mem.mpr hdDone) hdNotDone
      · exact ⟨d, hdRem, hdDep⟩
    cases rem with
    | nil => exact hNonEmpty rfl
    | cons r0 rs =>
      obtain ⟨head, tail, _, hLen, hChain, hSub⟩ :=
        build_revEdgeChain_head g (r0 :: rs) hStep (r0 :: rs).length r0 List.mem_cons_self
      exact hAcyc (cycle_of_not_nodup_revEdgeChain g (head :: tail) hChain
        (fun x hx => (hCov x).mp (List.mem_append_right done (hSub x hx)))
        (not_nodup_of_subset_longer (head :: tail) (r0 :: rs) hSub (by omega)))
private theorem kahnLoop_complete_acyclic (g : DepGraph) (hClosed : GraphClosed g) (hAcyc : IsAcyclic g) :
    ∀ (fuel : Nat) (done rem : List ConstId),
      rem.length ≤ fuel → KahnInv g done rem → ∃ ord, kahnLoop g fuel done rem = some ord
  | _, done, [], _, _ => ⟨done, by simp [kahnLoop]⟩
  | 0, _, _ :: _, hLe, _ => by simp at hLe
  | fuel + 1, done, a :: rest, hLe, hInv => by
    obtain ⟨u0, hu0Mem, hu0Ready⟩ := exists_ready_of_acyclic hClosed hAcyc hInv.2.1 (by simp)
    cases hPick : pickReady g done (a :: rest) with
    | none => have hF := (pickReady_none_iff g done (a :: rest)).mp hPick u0 hu0Mem; rw [hu0Ready] at hF; cases hF
    | some ur =>
      rcases ur with ⟨u, rem'⟩
      obtain ⟨hNextInv, hLen⟩ := kahnInv_step hInv hPick
      have hLe' : rem'.length ≤ fuel := by simp only [List.length_cons] at hLen hLe; omega
      obtain ⟨ord, hOrd⟩ := kahnLoop_complete_acyclic g hClosed hAcyc fuel (done ++ [u]) rem' hLe' hNextInv
      exact ⟨ord, by simp [kahnLoop, hPick, hOrd]⟩
/-- Theorem 16: Kahn completeness on acyclic graphs — every closed acyclic graph with unique
    node IDs yields a valid topological initialization order. -/
theorem kahnTopoSort_complete_acyclic {g : DepGraph}
    (hNodup : g.nodes.Nodup) (hClosed : GraphClosed g) (hAcyc : IsAcyclic g) :
    ∃ ord, kahnTopoSort g = some ord ∧ IsTopoOrder g ord := by
  obtain ⟨ord, hOrd⟩ := kahnLoop_complete_acyclic g hClosed hAcyc g.nodes.length [] g.nodes
    (Nat.le_refl _) ⟨hNodup, fun _ => Iff.rfl, fun _ hu => by cases hu⟩
  exact ⟨ord, hOrd, kahnTopoSort_sound hNodup hOrd⟩
/-- Theorem 17: Exact biconditional characterization of Kahn success (`some`) vs. acyclicity. -/
theorem kahnTopoSort_some_iff_acyclic {g : DepGraph}
    (hNodup : g.nodes.Nodup) (hClosed : GraphClosed g) :
    (∃ ord, kahnTopoSort g = some ord) ↔ IsAcyclic g :=
  ⟨fun ⟨_, hOrd⟩ => isTopoOrder_implies_acyclic hClosed (kahnTopoSort_sound hNodup hOrd),
   fun hAcyc => let ⟨ord, hOrd, _⟩ := kahnTopoSort_complete_acyclic hNodup hClosed hAcyc; ⟨ord, hOrd⟩⟩
/-- Theorem 18: Exact biconditional characterization of Kahn failure (`none`) vs. cycles. -/
theorem kahnTopoSort_none_iff_hasCycle {g : DepGraph}
    (hNodup : g.nodes.Nodup) (hClosed : GraphClosed g) :
    kahnTopoSort g = none ↔ HasCycle g := by
  constructor
  · intro hNone
    by_cases hCyc : HasCycle g
    · exact hCyc
    · obtain ⟨_, hOrd, _⟩ := kahnTopoSort_complete_acyclic hNodup hClosed hCyc
      rw [hNone] at hOrd; cases hOrd
  · exact kahnTopoSort_fail_closed_on_cycle hNodup hClosed

/-! === PART 4: 3-COLOR DFS TOPOLOGICAL SORT & CYCLE DETECTION === -/
def dfsVisitListWith (visit : List ConstId → List ConstId → ConstId → Option (List ConstId))
    (gray black : List ConstId) : List ConstId → Option (List ConstId)
  | [] => some black
  | d :: ds => match visit gray black d with
    | none => none
    | some black' => dfsVisitListWith visit gray black' ds
def dfsVisit (g : DepGraph) : Nat → List ConstId → List ConstId → ConstId → Option (List ConstId)
  | 0, _, _, _ => none
  | fuel + 1, gray, black, u =>
    if black.contains u then some black
    else if gray.contains u then none
    else match dfsVisitListWith (dfsVisit g fuel) (u :: gray) black (g.deps u) with
      | none => none
      | some black' => some (black' ++ [u])
def dfsTopoSort (g : DepGraph) : Option (List ConstId) :=
  dfsVisitListWith (dfsVisit g (g.nodes.length + 1)) [] [] g.nodes
private def DfsInv (g : DepGraph) (gray black : List ConstId) : Prop :=
  black.Nodup ∧ (∀ x, x ∈ black → x ∈ g.nodes) ∧ (∀ x, x ∈ gray → x ∉ black) ∧
  (∀ u, u ∈ black → ∀ d, d ∈ g.deps u → Precedes black d u)
private theorem dfsVisitListWith_sound {g : DepGraph}
    {visit : List ConstId → List ConstId → ConstId → Option (List ConstId)}
    (hVisit : ∀ gray black u black', u ∈ g.nodes → DfsInv g gray black →
      visit gray black u = some black' →
      DfsInv g gray black' ∧ (∀ x, x ∈ black → x ∈ black') ∧ u ∈ black') :
    ∀ (ds : List ConstId) (gray black black' : List ConstId),
      (∀ d, d ∈ ds → d ∈ g.nodes) → DfsInv g gray black →
      dfsVisitListWith visit gray black ds = some black' →
      DfsInv g gray black' ∧ (∀ x, x ∈ black → x ∈ black') ∧ (∀ d, d ∈ ds → d ∈ black')
  | [], _, black, black', _, hInv, hEq => by
    simp only [dfsVisitListWith, Option.some.injEq] at hEq; subst hEq
    exact ⟨hInv, fun _ hx => hx, fun _ hd => by cases hd⟩
  | d :: rest, gray, black, black', hDsNodes, hInv, hEq => by
    unfold dfsVisitListWith at hEq
    cases hFirst : visit gray black d with
    | none => simp [hFirst] at hEq
    | some b1 =>
      simp only [hFirst] at hEq
      obtain ⟨hB1Inv, hB1Mono, hDInB1⟩ := hVisit gray black d b1 (hDsNodes d List.mem_cons_self) hInv hFirst
      obtain ⟨hB2Inv, hB2Mono, hRestInB2⟩ := dfsVisitListWith_sound hVisit rest gray b1 black'
        (fun x hx => hDsNodes x (List.mem_cons_of_mem d hx)) hB1Inv hEq
      refine ⟨hB2Inv, fun x hx => hB2Mono x (hB1Mono x hx), ?_⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hB2Mono _ hDInB1
      · exact hRestInB2 x hx'
private theorem dfsVisit_sound (g : DepGraph) (hClosed : GraphClosed g) :
    ∀ (fuel : Nat) (gray black : List ConstId) (u : ConstId) (black' : List ConstId),
      u ∈ g.nodes → DfsInv g gray black → dfsVisit g fuel gray black u = some black' →
      DfsInv g gray black' ∧ (∀ x, x ∈ black → x ∈ black') ∧ u ∈ black'
  | 0, _, _, _, _, _, _, hEq => by simp [dfsVisit] at hEq
  | fuel + 1, gray, black, u, black', hu, hInv, hEq => by
    unfold dfsVisit at hEq
    by_cases hBlack : black.contains u = true
    · simp only [hBlack, ↓reduceIte, Option.some.injEq] at hEq; subst hEq
      exact ⟨hInv, fun _ hx => hx, List.contains_iff_mem.mp hBlack⟩
    · simp only [Bool.eq_false_iff.mpr hBlack, Bool.false_eq_true, ↓reduceIte] at hEq
      by_cases hGray : gray.contains u = true
      · simp only [hGray, ↓reduceIte] at hEq; cases hEq
      · simp only [Bool.eq_false_iff.mpr hGray, Bool.false_eq_true, ↓reduceIte] at hEq
        cases hSub : dfsVisitListWith (dfsVisit g fuel) (u :: gray) black (g.deps u) with
        | none => simp [hSub] at hEq
        | some b1 =>
          simp only [hSub, Option.some.injEq] at hEq; subst hEq
          have hInvPush : DfsInv g (u :: gray) black := by
            obtain ⟨hNd, hNodes, hDisj, hPrec⟩ := hInv
            exact ⟨hNd, hNodes, fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact fun hIn => hBlack (List.contains_iff_mem.mpr hIn)
              · exact hDisj x hx', hPrec⟩
          obtain ⟨⟨hB1Nd, hB1Nodes, hB1Disj, hB1Prec⟩, hB1Mono, hB1Deps⟩ :=
            dfsVisitListWith_sound (dfsVisit_sound g hClosed fuel) (g.deps u) (u :: gray) black b1
              (fun d hd => hClosed u hu d hd) hInvPush hSub
          refine ⟨⟨?_, ?_, ?_, ?_⟩, fun x hx => List.mem_append_left [u] (hB1Mono x hx),
            List.mem_append_right b1 List.mem_cons_self⟩
          · exact List.nodup_append.mpr ⟨hB1Nd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
              fun x hx y hy hxy => by simp only [List.mem_singleton] at hy; subst hy hxy; exact hB1Disj x List.mem_cons_self hx⟩
          · intro x hx; rcases List.mem_append.mp hx with h1 | h2
            · exact hB1Nodes x h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hu
          · intro x hx hIn; rcases List.mem_append.mp hIn with h1 | h2
            · exact hB1Disj x (List.mem_cons_of_mem u hx) h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hGray (List.contains_iff_mem.mpr hx)
          · intro v hv d hd; rcases List.mem_append.mp hv with h1 | h2
            · exact precedes_append_right (hB1Prec v h1 d hd)
            · simp only [List.mem_singleton] at h2; subst h2; exact precedes_snoc_of_mem (hB1Deps d hd)
/-- Theorem 19: 3-color DFS soundness — whenever `dfsTopoSort g = some ord` on a closed graph,
    `ord` is a valid topological initialization order. -/
theorem dfsTopoSort_sound {g : DepGraph} {ord : List ConstId}
    (hClosed : GraphClosed g) (hDfs : dfsTopoSort g = some ord) : IsTopoOrder g ord := by
  have hInit : DfsInv g [] [] :=
    ⟨List.nodup_nil, (fun _ hx => by cases hx), (fun _ hx => by cases hx), (fun _ hx => by cases hx)⟩
  obtain ⟨⟨hNd, hSub, _, hPrec⟩, _, hCov⟩ :=
    dfsVisitListWith_sound (dfsVisit_sound g hClosed (g.nodes.length + 1))
      g.nodes [] [] ord (fun _ hx => hx) hInit hDfs
  exact ⟨hNd, fun u => ⟨hSub u, hCov u⟩, fun u hu d hd => hPrec u (hCov u hu) d hd⟩
/-- Theorem 20: 3-color DFS fail-closed on cycles — any closed cyclic graph returns `none`. -/
theorem dfsTopoSort_fail_closed_on_cycle {g : DepGraph}
    (hClosed : GraphClosed g) (hCyc : HasCycle g) : dfsTopoSort g = none := by
  cases hRes : dfsTopoSort g with
  | none => rfl
  | some ord => exact absurd ⟨ord, dfsTopoSort_sound hClosed hRes⟩ (hasCycle_no_topoOrder hClosed hCyc)
/-- Theorem 21: Kahn and 3-color DFS agree on fail-closed rejection of every closed cyclic graph. -/
theorem kahn_and_dfs_agree_on_cycle {g : DepGraph}
    (hNodup : g.nodes.Nodup) (hClosed : GraphClosed g) (hCyc : HasCycle g) :
    kahnTopoSort g = none ∧ dfsTopoSort g = none :=
  ⟨kahnTopoSort_fail_closed_on_cycle hNodup hClosed hCyc,
   dfsTopoSort_fail_closed_on_cycle hClosed hCyc⟩

/-! === PART 5: STAGE-1 CONSTANT EVALUATION SEMANTICS & ORDER CONFLUENCE === -/

abbrev ConstEnv := List (ConstId × Int)
def lookupEnv (env : ConstEnv) (c : ConstId) : Option Int :=
  match env.find? (fun kv => kv.1 == c) with | some (_, v) => some v | none => none
def evalBinOp (f : Int → Int → Int) : Option Int → Option Int → Option Int
  | some va, some vb => some (f va vb)
  | _, _ => none
def evalConstExpr (env : ConstEnv) : ConstExpr → Option Int
  | .lit v => some v
  | .ref c => lookupEnv env c
  | .neg e => (evalConstExpr env e).map (fun v => -v)
  | .add a b => evalBinOp (· + ·) (evalConstExpr env a) (evalConstExpr env b)
  | .sub a b => evalBinOp (· - ·) (evalConstExpr env a) (evalConstExpr env b)
  | .mul a b => evalBinOp (· * ·) (evalConstExpr env a) (evalConstExpr env b)
def initOne (decls : List ConstDecl) (env : ConstEnv) (c : ConstId) : Option ConstEnv :=
  match findDecl decls c with
  | none => none
  | some decl => match evalConstExpr env decl.expr with | none => none | some v => some ((c, v) :: env)
def initAlongOrder (decls : List ConstDecl) (env : ConstEnv) : List ConstId → Option ConstEnv
  | [] => some env
  | c :: cs => match initOne decls env c with | none => none | some env' => initAlongOrder decls env' cs
def initProgramKahn (decls : List ConstDecl) : Option ConstEnv :=
  match kahnTopoSort (progToGraph decls) with | none => none | some ord => initAlongOrder decls [] ord
def initProgramDfs (decls : List ConstDecl) : Option ConstEnv :=
  match dfsTopoSort (progToGraph decls) with | none => none | some ord => initAlongOrder decls [] ord
private theorem lookupEnv_cons_eq (env : ConstEnv) (c : ConstId) (v : Int) :
    lookupEnv ((c, v) :: env) c = some v := by simp [lookupEnv]
private theorem lookupEnv_cons_ne (env : ConstEnv) {c k : ConstId} (v : Int) (hNe : c ≠ k) :
    lookupEnv ((c, v) :: env) k = lookupEnv env k := by simp [lookupEnv, beq_false_of_ne hNe]
/-- Theorem 22: Expression evaluation is total whenever every referenced dependency is defined. -/
theorem evalConstExpr_total_of_deps_defined (env : ConstEnv) :
    ∀ (e : ConstExpr), (∀ d, d ∈ exprDeps e → (lookupEnv env d).isSome = true) →
      ∃ v, evalConstExpr env e = some v
  | .lit v, _ => ⟨v, rfl⟩
  | .ref c, hDef => by
    have hSome := hDef c List.mem_cons_self
    cases hLk : lookupEnv env c with
    | none => simp [hLk] at hSome
    | some v => exact ⟨v, by simp [evalConstExpr, hLk]⟩
  | .neg e, hDef => by
    obtain ⟨v, hv⟩ := evalConstExpr_total_of_deps_defined env e hDef
    exact ⟨-v, by simp [evalConstExpr, hv]⟩
  | .add a b, hDef => by
    obtain ⟨va, hva⟩ := evalConstExpr_total_of_deps_defined env a (fun d hd => hDef d (List.mem_append_left _ hd))
    obtain ⟨vb, hvb⟩ := evalConstExpr_total_of_deps_defined env b (fun d hd => hDef d (List.mem_append_right _ hd))
    exact ⟨va + vb, by simp [evalConstExpr, evalBinOp, hva, hvb]⟩
  | .sub a b, hDef => by
    obtain ⟨va, hva⟩ := evalConstExpr_total_of_deps_defined env a (fun d hd => hDef d (List.mem_append_left _ hd))
    obtain ⟨vb, hvb⟩ := evalConstExpr_total_of_deps_defined env b (fun d hd => hDef d (List.mem_append_right _ hd))
    exact ⟨va - vb, by simp [evalConstExpr, evalBinOp, hva, hvb]⟩
  | .mul a b, hDef => by
    obtain ⟨va, hva⟩ := evalConstExpr_total_of_deps_defined env a (fun d hd => hDef d (List.mem_append_left _ hd))
    obtain ⟨vb, hvb⟩ := evalConstExpr_total_of_deps_defined env b (fun d hd => hDef d (List.mem_append_right _ hd))
    exact ⟨va * vb, by simp [evalConstExpr, evalBinOp, hva, hvb]⟩
/-- Theorem 23: Expression evaluation depends only on `lookupEnv` at `exprDeps e`. -/
theorem evalConstExpr_congr (env1 env2 : ConstEnv) :
    ∀ (e : ConstExpr), (∀ d, d ∈ exprDeps e → lookupEnv env1 d = lookupEnv env2 d) →
      evalConstExpr env1 e = evalConstExpr env2 e
  | .lit _, _ => rfl
  | .ref c, hEq => hEq c List.mem_cons_self
  | .neg e, hEq => by simp [evalConstExpr, evalConstExpr_congr env1 env2 e hEq]
  | .add a b, hEq => by
    simp [evalConstExpr, evalConstExpr_congr env1 env2 a (fun d hd => hEq d (List.mem_append_left _ hd)),
      evalConstExpr_congr env1 env2 b (fun d hd => hEq d (List.mem_append_right _ hd))]
  | .sub a b, hEq => by
    simp [evalConstExpr, evalConstExpr_congr env1 env2 a (fun d hd => hEq d (List.mem_append_left _ hd)),
      evalConstExpr_congr env1 env2 b (fun d hd => hEq d (List.mem_append_right _ hd))]
  | .mul a b, hEq => by
    simp [evalConstExpr, evalConstExpr_congr env1 env2 a (fun d hd => hEq d (List.mem_append_left _ hd)),
      evalConstExpr_congr env1 env2 b (fun d hd => hEq d (List.mem_append_right _ hd))]
private theorem evalConstExpr_extend_fresh (env : ConstEnv) (c : ConstId) (v : Int)
    (e : ConstExpr) (hFresh : c ∉ exprDeps e) :
    evalConstExpr ((c, v) :: env) e = evalConstExpr env e :=
  evalConstExpr_congr _ _ e (fun _ hd => lookupEnv_cons_ne env v (fun hEq => hFresh (hEq ▸ hd)))
private def EvalPrefixInv (decls : List ConstDecl) (done : List ConstId) (env : ConstEnv) : Prop :=
  (∀ c, (lookupEnv env c).isSome = true ↔ c ∈ done) ∧
  (∀ decl, decl ∈ decls → decl.id ∈ done → lookupEnv env decl.id = evalConstExpr env decl.expr)
private theorem precedes_in_prefix_of_split {done rem : List ConstId} {d c : ConstId}
    (hNd : (done ++ c :: rem).Nodup) (hPrec : Precedes (done ++ c :: rem) d c) : d ∈ done := by
  obtain ⟨i, j, hij, hi, hj⟩ := hPrec
  have hAtLen : (done ++ c :: rem)[done.length]? = some c := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  have hjEq : j = done.length := nodup_getElem?_inj (done ++ c :: rem) hNd hj hAtLen
  subst hjEq; rw [List.getElem?_append_left hij] at hi; exact List.mem_of_getElem? hi
private theorem initAlongOrder_prefix_sound (decls : List ConstDecl) (hWF : ProgWellFormed decls) :
    ∀ (rem done : List ConstId) (env : ConstEnv),
      IsTopoOrder (progToGraph decls) (done ++ rem) → EvalPrefixInv decls done env →
      ∃ env', initAlongOrder decls env rem = some env' ∧ EvalPrefixInv decls (done ++ rem) env'
  | [], done, env, _, hInv => ⟨env, rfl, by simpa using hInv⟩
  | c :: rem, done, env, hTopo, hInv => by
    have ⟨hDeclsNd, _⟩ := hWF; have ⟨hOrdNd, hOrdCov, hOrdPrec⟩ := hTopo; obtain ⟨hDom, hEqs⟩ := hInv
    have hcInNodes : c ∈ (progToGraph decls).nodes :=
      (hOrdCov c).mp (List.mem_append_right done List.mem_cons_self)
    obtain ⟨decl, hDeclMem, hDeclId⟩ := List.mem_map.mp hcInNodes; subst hDeclId
    have hFind : findDecl decls decl.id = some decl := findDecl_of_mem_nodup decls decl hDeclsNd hDeclMem
    have hDepsInDone : ∀ d, d ∈ exprDeps decl.expr → d ∈ done := fun d hd =>
      precedes_in_prefix_of_split hOrdNd
        (hOrdPrec decl.id hcInNodes d (by rw [progToGraph_deps_of_mem decls decl hDeclsNd hDeclMem]; exact hd))
    obtain ⟨v, hv⟩ := evalConstExpr_total_of_deps_defined env decl.expr (fun d hd => (hDom d).mpr (hDepsInDone d hd))
    have hStep : initOne decls env decl.id = some ((decl.id, v) :: env) := by simp [initOne, hFind, hv]
    have hCNotInDone : decl.id ∉ done :=
      fun hIn => (List.nodup_append.mp hOrdNd).2.2 decl.id hIn decl.id List.mem_cons_self rfl
    have hNextDom : ∀ x, (lookupEnv ((decl.id, v) :: env) x).isSome = true ↔ x ∈ done ++ [decl.id] := by
      intro x; by_cases hEq : decl.id = x
      · subst hEq; simp [lookupEnv_cons_eq]
      · rw [lookupEnv_cons_ne env v hEq, hDom x]; simp [Ne.symm hEq]
    have hNextEqs : ∀ d0, d0 ∈ decls → d0.id ∈ done ++ [decl.id] →
        lookupEnv ((decl.id, v) :: env) d0.id = evalConstExpr ((decl.id, v) :: env) d0.expr := by
      intro d0 hd0Mem hd0In; rcases List.mem_append.mp hd0In with hInDone | hEqC
      · have hNe : decl.id ≠ d0.id := fun hEq => hCNotInDone (hEq ▸ hInDone)
        have hNotDep : decl.id ∉ exprDeps d0.expr := by
          intro hDep
          have hPrec := hOrdPrec d0.id (List.mem_map_of_mem hd0Mem) decl.id
            (by rw [progToGraph_deps_of_mem decls d0 hDeclsNd hd0Mem]; exact hDep)
          obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hInDone
          exact precedes_asymm_nodup hOrdNd
            ⟨k, done.length, hkLt, by rw [List.getElem?_append_left hkLt, List.getElem?_eq_getElem hkLt, hkEq],
              by rw [List.getElem?_append_right (Nat.le_refl _)]; simp⟩ hPrec
        rw [lookupEnv_cons_ne env v hNe, evalConstExpr_extend_fresh env decl.id v d0.expr hNotDep]
        exact hEqs d0 hd0Mem hInDone
      · simp only [List.mem_singleton] at hEqC
        have hDeclEq : d0 = decl := by
          have h1 := findDecl_of_mem_nodup decls d0 hDeclsNd hd0Mem
          rw [hEqC, hFind] at h1; exact Option.some.inj h1.symm
        rw [hDeclEq, lookupEnv_cons_eq,
          evalConstExpr_extend_fresh env decl.id v decl.expr (fun hS => hCNotInDone (hDepsInDone decl.id hS)), hv]
    have hAssoc : (done ++ [decl.id]) ++ rem = done ++ decl.id :: rem := by simp
    obtain ⟨env', hRun, hFinalInv⟩ :=
      initAlongOrder_prefix_sound decls hWF rem (done ++ [decl.id]) ((decl.id, v) :: env)
        (by rw [hAssoc]; exact hTopo) ⟨hNextDom, hNextEqs⟩
    rw [hAssoc] at hFinalInv
    exact ⟨env', by simp [initAlongOrder, hStep, hRun], hFinalInv⟩
/-- Theorem 24: Any valid topological order evaluates every constant totally and satisfies
    every declaration's semantic defining equation. -/
theorem initAlongOrder_sound {decls : List ConstDecl} {ord : List ConstId}
    (hWF : ProgWellFormed decls) (hTopo : IsTopoOrder (progToGraph decls) ord) :
    ∃ env, initAlongOrder decls [] ord = some env ∧
      (∀ c, (lookupEnv env c).isSome = true ↔ c ∈ (progToGraph decls).nodes) ∧
      (∀ decl, decl ∈ decls → lookupEnv env decl.id = evalConstExpr env decl.expr) := by
  obtain ⟨env, hRun, hDom, hEqs⟩ := initAlongOrder_prefix_sound decls hWF ord [] [] hTopo
    ⟨fun c => by simp [lookupEnv], fun _ _ hIn => by cases hIn⟩
  refine ⟨env, hRun, fun c => by simpa using (hDom c).trans (hTopo.2.1 c), ?_⟩
  intro decl hMem
  exact hEqs decl hMem (by simpa using (hTopo.2.1 decl.id).mpr (List.mem_map_of_mem hMem))
/-- Theorem 25: Order-independence (confluence) — any two environments satisfying the defining
    equations of a well-formed acyclic program assign identical values to every constant. -/
theorem topoOrder_value_confluence {decls : List ConstDecl} {ord : List ConstId}
    {env1 env2 : ConstEnv} (hWF : ProgWellFormed decls)
    (hTopo : IsTopoOrder (progToGraph decls) ord)
    (hEq1 : ∀ decl, decl ∈ decls → lookupEnv env1 decl.id = evalConstExpr env1 decl.expr)
    (hEq2 : ∀ decl, decl ∈ decls → lookupEnv env2 decl.id = evalConstExpr env2 decl.expr) :
    ∀ c, c ∈ (progToGraph decls).nodes → lookupEnv env1 c = lookupEnv env2 c := by
  have hByIdx : ∀ (n : Nat) (c : ConstId), ord[n]? = some c → lookupEnv env1 c = lookupEnv env2 c := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hcAt
      have hcInNodes : c ∈ (progToGraph decls).nodes := (hTopo.2.1 c).mp (List.mem_of_getElem? hcAt)
      obtain ⟨decl, hDeclMem, hDeclId⟩ := List.mem_map.mp hcInNodes; subst hDeclId
      rw [hEq1 decl hDeclMem, hEq2 decl hDeclMem]
      apply evalConstExpr_congr; intro d hd
      obtain ⟨i, j, hij, hi, hj⟩ := hTopo.2.2 decl.id hcInNodes d
        (by rw [progToGraph_deps_of_mem decls decl hWF.1 hDeclMem]; exact hd)
      have hjEq : j = n := nodup_getElem?_inj ord hTopo.1 hj hcAt
      subst hjEq; exact ih i hij d hi
  intro c hcInNodes
  obtain ⟨i, hiLt, hiEq⟩ := List.getElem_of_mem ((hTopo.2.1 c).mpr hcInNodes)
  exact hByIdx i c (by rw [List.getElem?_eq_getElem hiLt, hiEq])
/-- Theorem 26: End-to-end Kahn initialization soundness and completeness on acyclic programs. -/
theorem initProgramKahn_sound_and_complete {decls : List ConstDecl}
    (hWF : ProgWellFormed decls) (hAcyc : IsAcyclic (progToGraph decls)) :
    ∃ env, initProgramKahn decls = some env ∧
      (∀ decl, decl ∈ decls → lookupEnv env decl.id = evalConstExpr env decl.expr) := by
  obtain ⟨ord, hKahn, hTopo⟩ := kahnTopoSort_complete_acyclic hWF.1 hWF.2 hAcyc
  obtain ⟨env, hRun, _, hEqs⟩ := initAlongOrder_sound hWF hTopo
  exact ⟨env, by simp [initProgramKahn, hKahn, hRun], hEqs⟩
/-- Theorem 27: End-to-end Kahn initialization fails closed (`none`) on every cyclic program. -/
theorem initProgramKahn_fail_closed_on_cycle {decls : List ConstDecl}
    (hWF : ProgWellFormed decls) (hCyc : HasCycle (progToGraph decls)) :
    initProgramKahn decls = none := by
  simp [initProgramKahn, kahnTopoSort_fail_closed_on_cycle hWF.1 hWF.2 hCyc]
/-- Theorem 28: End-to-end 3-color DFS initialization fails closed (`none`) on every cyclic program. -/
theorem initProgramDfs_fail_closed_on_cycle {decls : List ConstDecl}
    (hClosed : GraphClosed (progToGraph decls)) (hCyc : HasCycle (progToGraph decls)) :
    initProgramDfs decls = none := by
  simp [initProgramDfs, dfsTopoSort_fail_closed_on_cycle hClosed hCyc]
/-- Theorem 29: Kahn and 3-color DFS produce identical constant values whenever both succeed. -/
theorem kahn_dfs_value_agreement {decls : List ConstDecl} {envK envD : ConstEnv}
    (hWF : ProgWellFormed decls)
    (hK : initProgramKahn decls = some envK) (hD : initProgramDfs decls = some envD) :
    ∀ c, c ∈ (progToGraph decls).nodes → lookupEnv envK c = lookupEnv envD c := by
  unfold initProgramKahn at hK
  cases hKOrd : kahnTopoSort (progToGraph decls) with
  | none => simp [hKOrd] at hK
  | some ordK =>
    simp only [hKOrd] at hK; unfold initProgramDfs at hD
    cases hDOrd : dfsTopoSort (progToGraph decls) with
    | none => simp [hDOrd] at hD
    | some ordD =>
      simp only [hDOrd] at hD
      have hTopoK := kahnTopoSort_sound hWF.1 hKOrd
      obtain ⟨_, hRunK, _, hEqK⟩ := initAlongOrder_sound hWF hTopoK
      obtain ⟨_, hRunD, _, hEqD⟩ := initAlongOrder_sound hWF (dfsTopoSort_sound hWF.2 hDOrd)
      rw [hRunK] at hK; cases hK; rw [hRunD] at hD; cases hD
      exact topoOrder_value_confluence hWF hTopoK hEqK hEqD

/-! === PART 6: CONCRETE POSITIVE DAGs & NEGATIVE REJECTION COUNTEREXAMPLES === -/
def chainProg : List ConstDecl :=
  [ { id := 0, expr := .add (.ref 1) (.lit 1) }
  , { id := 1, expr := .mul (.ref 2) (.lit 2) }
  , { id := 2, expr := .lit 10 } ]
def diamondProg : List ConstDecl :=
  [ { id := 3, expr := .add (.ref 1) (.ref 2) }
  , { id := 2, expr := .mul (.ref 0) (.lit 5) }
  , { id := 1, expr := .add (.ref 0) (.lit 4) }
  , { id := 0, expr := .lit 3 } ]
def selfCycleProg : List ConstDecl :=
  [ { id := 0, expr := .add (.ref 0) (.lit 1) } ]
def mutualCycleProg : List ConstDecl :=
  [ { id := 0, expr := .add (.ref 1) (.lit 1) }
  , { id := 1, expr := .add (.ref 0) (.lit 1) } ]
def stemCycleTailProg : List ConstDecl :=
  [ { id := 0, expr := .lit 5 }
  , { id := 1, expr := .add (.ref 2) (.ref 0) }
  , { id := 2, expr := .add (.ref 3) (.lit 1) }
  , { id := 3, expr := .add (.ref 1) (.lit 1) }
  , { id := 4, expr := .mul (.ref 1) (.lit 2) } ]
def danglingRefProg : List ConstDecl :=
  [ { id := 0, expr := .add (.ref 99) (.lit 1) } ]
/-- Theorem 30: Negative control — naive source-order initialization fails on forward references
    (`chainProg`), whereas both Kahn and DFS initialize `C2 = 10, C1 = 20, C0 = 21`. -/
theorem chainProg_naive_fails_topo_succeeds :
    initAlongOrder chainProg [] [0, 1, 2] = none ∧
    kahnTopoSort (progToGraph chainProg) = some [2, 1, 0] ∧
    dfsTopoSort (progToGraph chainProg) = some [2, 1, 0] ∧
    initProgramKahn chainProg = some [(0, 21), (1, 20), (2, 10)] ∧
    initProgramDfs chainProg = some [(0, 21), (1, 20), (2, 10)] := by decide
/-- Theorem 31: Positive diamond DAG — both Kahn and DFS succeed and agree on `D = 22`. -/
theorem diamondProg_kahn_dfs_agree :
    (initProgramKahn diamondProg).bind (fun env => lookupEnv env 3) = some 22 ∧
    (initProgramDfs diamondProg).bind (fun env => lookupEnv env 3) = some 22 ∧
    (initProgramKahn diamondProg).bind (fun env => lookupEnv env 1) = some 7 ∧
    (initProgramDfs diamondProg).bind (fun env => lookupEnv env 2) = some 15 := by decide
/-- Theorem 32: Negative rejection — self-cycle `C0 = C0 + 1` is cyclic and rejected fail-closed. -/
theorem selfCycleProg_rejected :
    HasCycle (progToGraph selfCycleProg) ∧
    kahnTopoSort (progToGraph selfCycleProg) = none ∧
    dfsTopoSort (progToGraph selfCycleProg) = none ∧
    initProgramKahn selfCycleProg = none ∧
    initProgramDfs selfCycleProg = none :=
  ⟨selfLoop_implies_hasCycle (u := 0) (by decide) (by decide),
   by decide, by decide, by decide, by decide⟩
/-- Theorem 33: Negative rejection — mutual 2-cycle `C0 <-> C1` is cyclic and rejected fail-closed. -/
theorem mutualCycleProg_rejected :
    HasCycle (progToGraph mutualCycleProg) ∧
    kahnTopoSort (progToGraph mutualCycleProg) = none ∧
    dfsTopoSort (progToGraph mutualCycleProg) = none ∧
    initProgramKahn mutualCycleProg = none ∧
    initProgramDfs mutualCycleProg = none :=
  ⟨mutualCycle_implies_hasCycle (u := 0) (v := 1) (by decide) (by decide) (by decide),
   by decide, by decide, by decide, by decide⟩
/-- Theorem 34: Negative rejection — mixed acyclic stem + 3-cycle + dependent tail fails closed
    in both Kahn and DFS without returning a partial environment. -/
theorem stemCycleTailProg_rejected :
    HasCycle (progToGraph stemCycleTailProg) ∧
    kahnTopoSort (progToGraph stemCycleTailProg) = none ∧
    dfsTopoSort (progToGraph stemCycleTailProg) = none ∧
    initProgramKahn stemCycleTailProg = none ∧
    initProgramDfs stemCycleTailProg = none := by
  have hE1 : DepEdge (progToGraph stemCycleTailProg) 1 3 := by unfold DepEdge; decide
  have hE2 : DepEdge (progToGraph stemCycleTailProg) 3 2 := by unfold DepEdge; decide
  have hE3 : DepEdge (progToGraph stemCycleTailProg) 2 1 := by unfold DepEdge; decide
  exact ⟨⟨1, by decide, .step hE1 (.step hE2 (.single hE3))⟩,
    by decide, by decide, by decide, by decide⟩
/-- Theorem 35: Negative rejection — dangling/undeclared reference violates `GraphClosed` and
    fails closed in Kahn and evaluation. -/
theorem danglingRefProg_rejected :
    ¬ GraphClosed (progToGraph danglingRefProg) ∧
    kahnTopoSort (progToGraph danglingRefProg) = none ∧
    initProgramKahn danglingRefProg = none ∧
    initAlongOrder danglingRefProg [] [0] = none := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro hClosed
  have hIn : (99 : ConstId) ∈ (progToGraph danglingRefProg).nodes := hClosed 0 (by decide) 99 (by decide)
  revert hIn; decide
/-- Theorem 36: Boundary case — empty constant program is trivially acyclic and initializes to `[]`. -/
theorem emptyProg_sound :
    IsAcyclic (progToGraph []) ∧
    kahnTopoSort (progToGraph []) = some [] ∧
    dfsTopoSort (progToGraph []) = some [] ∧
    initProgramKahn [] = some [] ∧
    initProgramDfs [] = some [] := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  rintro ⟨_, hu, _⟩; cases hu

end ZedVerify.Stage1ConstInitTopoDagOrderSound
