/-
  Zero-Trust Lean 4 Formal Verification (`w103_27_lean_tsort_dag`)
  Repository: ZedPL/zedc
  Module: verify/lean/W103_TsortDagCompleteness.lean

  Formalizes topological ordering over finite directed graphs (`Digraph n`):
    1. Finite directed graphs (`Digraph n`), non-empty directed reachability (`Reach`),
       cycles (`HasCycle`), and directed acyclic graphs (`IsDag`).
    2. Position function (`posOf`), duplicate-free full vertex permutations (`IsPermAll`),
       and topological ordering (`IsTopoOrder`): every edge `(u, v)` satisfies
       `posOf order u < posOf order v`.
    3. Cycle impossibility (`cyclic_no_topo_order`): any graph with a directed cycle
       (including self-loops and 2-cycles) admits no topological order.
    4. Executable Kahn source-peeling topological sort (`tsort`), proved sound
       (`tsort_sound`) and complete (`tsort_complete`) via a self-contained finite
       pigeonhole principle (`fin_pigeonhole`).
    5. Master equivalences: `tsort_dag_completeness_iff`, `tsort_some_iff_dag`,
       and `tsort_none_iff_has_cycle`, plus machine-checked DAG & cycle witnesses.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W103_TsortDagCompleteness.lean
-/
namespace ZedVerify.W103TsortDagCompleteness

/-! ## Part 1: Finite Directed Graphs, Reachability, Cycles & DAGs -/

/-- A finite directed graph on `n` vertices `Fin n`, given by a decidable adjacency matrix. -/
structure Digraph (n : Nat) where
  adj : Fin n → Fin n → Bool

/-- Direct edge predicate: `(u, v)` is a directed edge in `G`. -/
def Edge {n : Nat} (G : Digraph n) (u v : Fin n) : Prop := G.adj u v = true

/-- Non-empty directed path from `u` to `v` in `G`. -/
inductive Reach {n : Nat} (G : Digraph n) : Fin n → Fin n → Prop where
  | step  {u v : Fin n}   : Edge G u v → Reach G u v
  | trans {u v w : Fin n} : Edge G u v → Reach G v w → Reach G u w

theorem Reach.compose {n : Nat} {G : Digraph n} {u v w : Fin n}
    (h1 : Reach G u v) (h2 : Reach G v w) : Reach G u w := by
  induction h1 with
  | step huv => exact Reach.trans huv h2
  | trans huv _ ih => exact Reach.trans huv (ih h2)

/-- `G` contains a directed cycle (a non-empty path from some vertex `u` back to `u`). -/
def HasCycle {n : Nat} (G : Digraph n) : Prop := ∃ u : Fin n, Reach G u u

/-- `G` is a directed acyclic graph (no vertex can reach itself via a non-empty path). -/
def IsDag {n : Nat} (G : Digraph n) : Prop := ∀ u : Fin n, ¬ Reach G u u

theorem isDag_iff_not_hasCycle {n : Nat} (G : Digraph n) : IsDag G ↔ ¬ HasCycle G :=
  ⟨fun hdag ⟨u, hcyc⟩ => hdag u hcyc, fun hnc u hcyc => hnc ⟨u, hcyc⟩⟩

theorem hasCycle_iff_not_isDag {n : Nat} (G : Digraph n) : HasCycle G ↔ ¬ IsDag G :=
  ⟨fun ⟨u, hcyc⟩ hdag => hdag u hcyc,
   fun hnd => Classical.byContradiction fun hnc => hnd fun u hcyc => hnc ⟨u, hcyc⟩⟩

/-! ## Part 2: Positions, Duplicate-Free Permutations & Topological Order -/

/-- Zero-based index of `v` in `xs` (returns `xs.length` if absent). -/
def posOf {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, v => if x = v then 0 else posOf xs v + 1

theorem posOf_cons_eq {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    posOf (x :: xs) x = 0 := by simp [posOf]

theorem posOf_cons_ne {α : Type} [DecidableEq α] {x v : α} (hne : x ≠ v) (xs : List α) :
    posOf (x :: xs) v = posOf xs v + 1 := by simp [posOf, hne]

theorem posOf_lt_length {α : Type} [DecidableEq α] {xs : List α} {v : α} (hv : v ∈ xs) :
    posOf xs v < xs.length := by
  induction xs with
  | nil => cases hv
  | cons x xs ih =>
    by_cases h : x = v
    · subst h; simp [posOf]
    · simp only [posOf, h, ↓reduceIte, List.length_cons]
      have hv' : v ∈ xs := by cases hv with | head => exact absurd rfl h | tail _ hm => exact hm
      exact Nat.succ_lt_succ (ih hv')

/-- Inductive predicate asserting all elements of a list are pairwise distinct. -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem NoDup.filter {α : Type} {xs : List α} (h : NoDup xs) (p : α → Bool) :
    NoDup (xs.filter p) := by
  induction h with
  | nil => exact NoDup.nil
  | @cons x xs hnx _ ih =>
    simp only [List.filter_cons]
    cases p x
    · exact ih
    · exact NoDup.cons (fun hm => hnx (List.mem_filter.mp hm).1) ih

/-- `order` is a duplicate-free permutation of all `n` vertices `Fin n`. -/
def IsPermAll {n : Nat} (order : List (Fin n)) : Prop :=
  NoDup order ∧ ∀ v : Fin n, v ∈ order

/-- Every directed edge `(u, v)` in `G` appears strictly forward in `order`. -/
def RespectsEdges {n : Nat} (G : Digraph n) (order : List (Fin n)) : Prop :=
  ∀ u v : Fin n, Edge G u v → posOf order u < posOf order v

/-- `order` is a valid topological ordering of `G`. -/
def IsTopoOrder {n : Nat} (G : Digraph n) (order : List (Fin n)) : Prop :=
  IsPermAll order ∧ RespectsEdges G order

/-! ## Part 3: Cycle Impossibility & Soundness of Acyclicity -/

/-- Along any non-empty directed path in a topologically ordered graph, `posOf` strictly increases. -/
theorem topo_reach_pos_lt {n : Nat} {G : Digraph n} {order : List (Fin n)}
    (htopo : IsTopoOrder G order) {u v : Fin n} (hr : Reach G u v) :
    posOf order u < posOf order v := by
  induction hr with
  | step huv => exact htopo.2 _ _ huv
  | trans huv _ ih => exact Nat.lt_trans (htopo.2 _ _ huv) ih

/-- **Cycle Impossibility Theorem**: No cyclic directed graph has a topological order. -/
theorem cyclic_no_topo_order {n : Nat} {G : Digraph n} (hcyc : HasCycle G) :
    ¬ ∃ order : List (Fin n), IsTopoOrder G order := by
  intro ⟨order, htopo⟩
  rcases hcyc with ⟨u, huu⟩
  exact Nat.lt_irrefl _ (topo_reach_pos_lt htopo huu)

/-- Any graph with a self-loop `(u, u)` admits no topological order. -/
theorem self_loop_no_topo_order {n : Nat} {G : Digraph n} {u : Fin n} (h : Edge G u u) :
    ¬ ∃ order : List (Fin n), IsTopoOrder G order :=
  cyclic_no_topo_order ⟨u, Reach.step h⟩

/-- Any graph with a mutual 2-cycle `(u, v)` and `(v, u)` admits no topological order. -/
theorem two_cycle_no_topo_order {n : Nat} {G : Digraph n} {u v : Fin n}
    (huv : Edge G u v) (hvu : Edge G v u) :
    ¬ ∃ order : List (Fin n), IsTopoOrder G order :=
  cyclic_no_topo_order ⟨u, Reach.trans huv (Reach.step hvu)⟩

/-- Existence of any topological order implies `G` is a DAG. -/
theorem topo_order_implies_dag {n : Nat} {G : Digraph n}
    (h : ∃ order : List (Fin n), IsTopoOrder G order) : IsDag G :=
  (isDag_iff_not_hasCycle G).mpr fun hcyc => cyclic_no_topo_order hcyc h

/-! ## Part 4: Executable Kahn Source-Peeling Algorithm (`tsort`) -/

/-- `v` has in-degree 0 within the remaining vertex set `rem`. -/
def isSource {n : Nat} (G : Digraph n) (rem : List (Fin n)) (v : Fin n) : Bool :=
  rem.all (fun u => !(G.adj u v))

/-- Locate the first source vertex in `rem`, if one exists. -/
def findSource {n : Nat} (G : Digraph n) (rem : List (Fin n)) : Option (Fin n) :=
  rem.find? (isSource G rem)

/-- Bounded Kahn source-peeling loop: repeatedly emit a zero-in-degree vertex and remove it. -/
def kahnLoop {n : Nat} (G : Digraph n) : Nat → List (Fin n) → Option (List (Fin n))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, rem =>
    match findSource G rem with
    | none => none
    | some v =>
      match kahnLoop G fuel (rem.filter (· != v)) with
      | none => none
      | some rest => some (v :: rest)

/-- All vertices `0, 1, ..., n - 1` as a list. -/
def allVertices (n : Nat) : List (Fin n) := List.finRange n

/-- Executable topological sort over `Digraph n`. Returns `some order` iff `G` is a DAG. -/
def tsort {n : Nat} (G : Digraph n) : Option (List (Fin n)) := kahnLoop G n (allVertices n)

/-! ## Part 5: Soundness of `tsort` -/

theorem isSource_true_iff {n : Nat} (G : Digraph n) (rem : List (Fin n)) (v : Fin n) :
    isSource G rem v = true ↔ ∀ u ∈ rem, G.adj u v = false := by
  simp [isSource, List.all_eq_true]

theorem findSource_some_spec {n : Nat} {G : Digraph n} {rem : List (Fin n)} {v : Fin n}
    (h : findSource G rem = some v) : v ∈ rem ∧ isSource G rem v = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem findSource_none_spec {n : Nat} {G : Digraph n} {rem : List (Fin n)}
    (h : findSource G rem = none) : ∀ v ∈ rem, ∃ u ∈ rem, Edge G u v := by
  intro v hv
  have hnotall : ¬ (∀ u ∈ rem, G.adj u v = false) := fun hall =>
    List.find?_eq_none.mp h v hv ((isSource_true_iff G rem v).mpr hall)
  exact Classical.byContradiction fun hnex =>
    hnotall fun u hu => by
      cases hadj : G.adj u v
      · rfl
      · exact False.elim (hnex ⟨u, hu, hadj⟩)

theorem mem_filter_ne_iff {α : Type} [DecidableEq α] {xs : List α} {v x : α} :
    x ∈ xs.filter (· != v) ↔ x ∈ xs ∧ x ≠ v := by simp [List.mem_filter]

theorem length_filter_ne_lt {α : Type} [DecidableEq α] {xs : List α} {v : α} (hv : v ∈ xs) :
    (xs.filter (· != v)).length < xs.length := by
  induction xs with
  | nil => cases hv
  | cons y ys ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases hy : y = v
    · subst hy; simp only [bne_self_eq_false]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have hbne : (y != v) = true := bne_iff_ne.mpr hy
      simp only [hbne]
      have hv' : v ∈ ys := by cases hv with | head => exact absurd rfl hy | tail _ hm => exact hm
      exact Nat.succ_lt_succ (ih hv')

/-- Core inductive soundness invariant for `kahnLoop`. -/
theorem kahnLoop_sound {n : Nat} (G : Digraph n) :
    ∀ (fuel : Nat) (rem order : List (Fin n)), NoDup rem → kahnLoop G fuel rem = some order →
      NoDup order ∧ (∀ x, x ∈ order ↔ x ∈ rem) ∧
      (∀ u v, u ∈ rem → v ∈ rem → Edge G u v → posOf order u < posOf order v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem order _ hloop
    cases rem with
    | nil => simp [kahnLoop] at hloop; subst hloop
             exact ⟨NoDup.nil, fun _ => Iff.rfl, fun _ _ hu => nomatch hu⟩
    | cons _ _ => simp [kahnLoop] at hloop
  | succ f ih =>
    intro rem order hnd hloop
    cases rem with
    | nil => simp [kahnLoop] at hloop; subst hloop
             exact ⟨NoDup.nil, fun _ => Iff.rfl, fun _ _ hu => nomatch hu⟩
    | cons r rs =>
      simp only [kahnLoop] at hloop
      cases hfind : findSource G (r :: rs) with
      | none => simp [hfind] at hloop
      | some v0 =>
        simp only [hfind] at hloop
        cases hrec : kahnLoop G f ((r :: rs).filter (· != v0)) with
        | none => simp [hrec] at hloop
        | some rest =>
          simp only [hrec] at hloop
          injection hloop with hord; subst hord
          have ⟨hv0_mem, hv0_src⟩ := findSource_some_spec hfind
          have hv0_no_in := (isSource_true_iff G (r :: rs) v0).mp hv0_src
          have ⟨hnd_rest, hmem_rest, hord_rest⟩ := ih _ _ (hnd.filter _) hrec
          have hv0_notin : v0 ∉ rest := fun hm =>
            (mem_filter_ne_iff.mp ((hmem_rest v0).mp hm)).2 rfl
          refine ⟨NoDup.cons hv0_notin hnd_rest, ?_, ?_⟩
          · intro x
            constructor
            · intro hx; cases hx with
              | head => exact hv0_mem
              | tail _ hxr => exact (mem_filter_ne_iff.mp ((hmem_rest x).mp hxr)).1
            · intro hx
              by_cases hxv0 : x = v0
              · subst hxv0; exact List.Mem.head _
              · exact List.Mem.tail _ ((hmem_rest x).mpr (mem_filter_ne_iff.mpr ⟨hx, hxv0⟩))
          · intro u v hu hv huv
            have hv_ne : v ≠ v0 := by
              intro hveq; subst hveq
              have hf := hv0_no_in u hu; unfold Edge at huv; rw [hf] at huv; cases huv
            by_cases hu_eq : u = v0
            · subst hu_eq; rw [posOf_cons_eq, posOf_cons_ne (Ne.symm hv_ne)]
              exact Nat.zero_lt_succ _
            · rw [posOf_cons_ne (Ne.symm hu_eq), posOf_cons_ne (Ne.symm hv_ne)]
              exact Nat.succ_lt_succ
                (hord_rest u v (mem_filter_ne_iff.mpr ⟨hu, hu_eq⟩)
                  (mem_filter_ne_iff.mpr ⟨hv, hv_ne⟩) huv)

theorem noDup_of_nodup {α : Type} {xs : List α} (h : xs.Nodup) : NoDup xs := by
  induction xs with
  | nil => exact NoDup.nil
  | cons x xs ih => rw [List.nodup_cons] at h; exact NoDup.cons h.1 (ih h.2)

/-- **Soundness Theorem**: Every order returned by `tsort G` is a valid topological order. -/
theorem tsort_sound {n : Nat} {G : Digraph n} {order : List (Fin n)}
    (h : tsort G = some order) : IsTopoOrder G order := by
  have ⟨hnd, hmem, hedge⟩ :=
    kahnLoop_sound G n (allVertices n) order (noDup_of_nodup (List.nodup_finRange n)) h
  exact ⟨⟨hnd, fun v => (hmem v).mpr (List.mem_finRange v)⟩,
    fun u v huv => hedge u v (List.mem_finRange u) (List.mem_finRange v) huv⟩

/-- Direct edge-ordering corollary for any order returned by `tsort`. -/
theorem tsort_edge_pos_lt {n : Nat} {G : Digraph n} {order : List (Fin n)}
    (h : tsort G = some order) {u v : Fin n} (huv : Edge G u v) :
    posOf order u < posOf order v :=
  (tsort_sound h).2 u v huv

/-! ## Part 6: Finite Pigeonhole Principle & Completeness of `tsort` -/

/-- Self-contained finite pigeonhole principle: any map `Nat → Fin n` repeats within `0 .. n`. -/
theorem fin_pigeonhole : ∀ (n : Nat) (f : Nat → Fin n),
    ∃ i j : Nat, i < j ∧ j ≤ n ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro f; exact Fin.elim0 (f 0)
  | succ m ih =>
    intro f
    by_cases hex : ∃ k : Nat, k ≤ m + 1 ∧ (f k).val = m
    · rcases hex with ⟨k1, hk1_le, hk1_val⟩
      by_cases hex2 : ∃ k2 : Nat, k2 ≤ m + 1 ∧ k2 ≠ k1 ∧ (f k2).val = m
      · rcases hex2 with ⟨k2, hk2_le, hne, hk2_val⟩
        have heq : f k1 = f k2 := Fin.ext (hk1_val.trans hk2_val.symm)
        by_cases hlt : k1 < k2
        · exact ⟨k1, k2, hlt, hk2_le, heq⟩
        · exact ⟨k2, k1, by omega, hk1_le, heq.symm⟩
      · have hother : ∀ k : Nat, k ≤ m + 1 → k ≠ k1 → (f k).val < m := fun k hk hne => by
          have hlt := (f k).isLt; have hv : (f k).val ≠ m := fun h => hex2 ⟨k, hk, hne, h⟩; omega
        let skip : Nat → Nat := fun t => if t < k1 then t else t + 1
        have hskip_le : ∀ t, t ≤ m → skip t ≤ m + 1 := fun t ht => by dsimp [skip]; split <;> omega
        have hskip_ne : ∀ t, skip t ≠ k1 := fun t => by dsimp [skip]; split <;> omega
        have hskip_mono : ∀ a b, a < b → skip a < skip b := fun a b hab => by
          dsimp [skip]; split <;> split <;> omega
        cases m with
        | zero => have h0 := hother (skip 0) (hskip_le 0 (Nat.le_refl 0)) (hskip_ne 0); omega
        | succ m' =>
          let g : Nat → Fin (m' + 1) := fun t =>
            if ht : t ≤ m' + 1 then ⟨(f (skip t)).val, hother (skip t) (hskip_le t ht) (hskip_ne t)⟩
            else ⟨0, Nat.zero_lt_succ m'⟩
          rcases ih g with ⟨i, j, hij, hj_le, hgeq⟩
          have hi_le : i ≤ m' + 1 := Nat.le_trans (Nat.le_of_lt hij) hj_le
          have hval : (f (skip i)).val = (f (skip j)).val := by
            have := congrArg Fin.val hgeq; simp only [g, hi_le, hj_le, ↓reduceDIte] at this; exact this
          exact ⟨skip i, skip j, hskip_mono i j hij, hskip_le j hj_le, Fin.ext hval⟩
    · have hall_lt : ∀ k : Nat, k ≤ m + 1 → (f k).val < m := fun k hk => by
        have hlt := (f k).isLt; have hv : (f k).val ≠ m := fun h => hex ⟨k, hk, h⟩; omega
      cases m with
      | zero => have h0 := hall_lt 0 (Nat.zero_le 1); omega
      | succ m' =>
        let g : Nat → Fin (m' + 1) := fun t =>
          if ht : t ≤ m' + 1 then ⟨(f t).val, hall_lt t (Nat.le_trans ht (Nat.le_succ _))⟩
          else ⟨0, Nat.zero_lt_succ m'⟩
        rcases ih g with ⟨i, j, hij, hj_le, hgeq⟩
        have hi_le : i ≤ m' + 1 := Nat.le_trans (Nat.le_of_lt hij) hj_le
        have hval : (f i).val = (f j).val := by
          have := congrArg Fin.val hgeq; simp only [g, hi_le, hj_le, ↓reduceDIte] at this; exact this
        exact ⟨i, j, hij, Nat.le_trans hj_le (Nat.le_succ _), Fin.ext hval⟩

/-- If a non-empty subset `rem` has no source vertex, then `G` contains a directed cycle. -/
theorem no_source_implies_cycle {n : Nat} {G : Digraph n} {rem : List (Fin n)}
    (hne : rem ≠ []) (hnone : findSource G rem = none) : HasCycle G := by
  have hpred : ∀ v ∈ rem, ∃ u ∈ rem, Edge G u v := findSource_none_spec hnone
  cases rem with
  | nil => exact absurd rfl hne
  | cons v0 vs =>
    let stepFn : { x : Fin n // x ∈ v0 :: vs } → { x : Fin n // x ∈ v0 :: vs } :=
      fun ⟨v, hv⟩ => ⟨Classical.choose (hpred v hv), (Classical.choose_spec (hpred v hv)).1⟩
    let walk : Nat → { x : Fin n // x ∈ v0 :: vs } :=
      Nat.rec ⟨v0, List.Mem.head _⟩ (fun _ cur => stepFn cur)
    have hstep_edge : ∀ k : Nat, Edge G (walk (k + 1)).val (walk k).val := fun k =>
      (Classical.choose_spec (hpred (walk k).val (walk k).property)).2
    have hwalk_reach : ∀ d i : Nat, Reach G (walk (i + d + 1)).val (walk i).val := by
      intro d
      induction d with
      | zero => intro i; exact Reach.step (hstep_edge i)
      | succ d ih =>
        intro i
        have h1 : Edge G (walk (i + (d + 1) + 1)).val (walk (i + d + 1)).val := by
          have heq : i + (d + 1) + 1 = (i + d + 1) + 1 := by omega
          rw [heq]; exact hstep_edge (i + d + 1)
        exact Reach.trans h1 (ih i)
    rcases fin_pigeonhole n (fun k => (walk k).val) with ⟨i, j, hij, _, heq⟩
    obtain ⟨d, hd⟩ : ∃ d : Nat, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    have hr : Reach G (walk j).val (walk i).val := by rw [hd]; exact hwalk_reach d i
    rw [← heq] at hr
    exact ⟨(walk i).val, hr⟩

/-- Every non-empty vertex subset of a DAG contains at least one source vertex. -/
theorem dag_has_source {n : Nat} {G : Digraph n} (hdag : IsDag G)
    {rem : List (Fin n)} (hne : rem ≠ []) : ∃ v : Fin n, findSource G rem = some v := by
  cases h : findSource G rem with
  | some v => exact ⟨v, rfl⟩
  | none => exact False.elim ((isDag_iff_not_hasCycle G).mp hdag (no_source_implies_cycle hne h))

/-- Core inductive completeness invariant for `kahnLoop` on DAGs. -/
theorem kahnLoop_complete {n : Nat} {G : Digraph n} (hdag : IsDag G) :
    ∀ (fuel : Nat) (rem : List (Fin n)),
      rem.length ≤ fuel → ∃ order : List (Fin n), kahnLoop G fuel rem = some order := by
  intro fuel
  induction fuel with
  | zero => intro rem hlen; cases rem with | nil => exact ⟨[], rfl⟩ | cons _ _ => simp at hlen
  | succ f ih =>
    intro rem hlen
    cases rem with
    | nil => exact ⟨[], rfl⟩
    | cons r rs =>
      rcases dag_has_source hdag (List.cons_ne_nil r rs) with ⟨v, hv⟩
      have hlt := length_filter_ne_lt (findSource_some_spec hv).1
      rcases ih ((r :: rs).filter (· != v)) (by omega) with ⟨rest, hrest⟩
      exact ⟨v :: rest, by simp [kahnLoop, hv, hrest]⟩

/-- **Completeness Theorem**: On every DAG, `tsort G` succeeds and returns a valid `IsTopoOrder`. -/
theorem tsort_complete {n : Nat} {G : Digraph n} (hdag : IsDag G) :
    ∃ order : List (Fin n), tsort G = some order ∧ IsTopoOrder G order := by
  rcases kahnLoop_complete hdag n (allVertices n) (Nat.le_of_eq List.length_finRange) with ⟨o, ho⟩
  exact ⟨o, ho, tsort_sound ho⟩

/-! ## Part 7: Master Equivalence Theorems -/

/-- **Master Topological Sort Completeness Equivalence**:
    A finite directed graph admits a topological ordering if and only if it is a DAG. -/
theorem tsort_dag_completeness_iff {n : Nat} (G : Digraph n) :
    IsDag G ↔ ∃ order : List (Fin n), IsTopoOrder G order :=
  ⟨fun hdag => let ⟨o, _, ht⟩ := tsort_complete hdag; ⟨o, ht⟩, topo_order_implies_dag⟩

/-- Algorithmic soundness and completeness: `tsort G` returns `some order` iff `G` is a DAG. -/
theorem tsort_some_iff_dag {n : Nat} (G : Digraph n) :
    (∃ order : List (Fin n), tsort G = some order) ↔ IsDag G :=
  ⟨fun ⟨o, h⟩ => topo_order_implies_dag ⟨o, tsort_sound h⟩,
   fun hdag => let ⟨o, h, _⟩ := tsort_complete hdag; ⟨o, h⟩⟩

/-- Algorithmic cycle detection completeness: `tsort G = none` iff `G` has a directed cycle. -/
theorem tsort_none_iff_has_cycle {n : Nat} (G : Digraph n) : tsort G = none ↔ HasCycle G := by
  rw [hasCycle_iff_not_isDag, ← tsort_some_iff_dag]
  cases tsort G <;> simp

/-! ## Part 8: Concrete Machine-Checked Positive & Negative Witnesses -/

/-- Diamond DAG on 4 vertices: `0 -> 1`, `0 -> 2`, `1 -> 3`, `2 -> 3`. -/
def diamondDag : Digraph 4 where
  adj u v :=
    (u.val == 0 && v.val == 1) || (u.val == 0 && v.val == 2) ||
    (u.val == 1 && v.val == 3) || (u.val == 2 && v.val == 3)

theorem diamondDag_tsort_eq :
    tsort diamondDag = some [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := by decide

theorem diamondDag_is_topo_order :
    IsTopoOrder diamondDag [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] :=
  tsort_sound diamondDag_tsort_eq

theorem diamondDag_is_dag : IsDag diamondDag :=
  topo_order_implies_dag ⟨_, diamondDag_is_topo_order⟩

/-- Directed 3-cycle on 3 vertices: `0 -> 1 -> 2 -> 0`. -/
def cycle3Graph : Digraph 3 where
  adj u v :=
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 0)

theorem cycle3Graph_has_cycle : HasCycle cycle3Graph :=
  ⟨⟨0, by omega⟩, Reach.trans (v := ⟨1, by omega⟩) rfl
    (Reach.trans (v := ⟨2, by omega⟩) rfl (Reach.step rfl))⟩

theorem cycle3Graph_no_topo_order : ¬ ∃ order : List (Fin 3), IsTopoOrder cycle3Graph order :=
  cyclic_no_topo_order cycle3Graph_has_cycle

theorem cycle3Graph_tsort_none : tsort cycle3Graph = none :=
  (tsort_none_iff_has_cycle cycle3Graph).mpr cycle3Graph_has_cycle

/-- Self-loop graph on 1 vertex: `0 -> 0`. -/
def selfLoopGraph : Digraph 1 where
  adj _ _ := true

theorem selfLoopGraph_no_topo_order : ¬ ∃ order : List (Fin 1), IsTopoOrder selfLoopGraph order :=
  self_loop_no_topo_order (u := ⟨0, by omega⟩) rfl

theorem selfLoopGraph_tsort_none : tsort selfLoopGraph = none := by decide

end ZedVerify.W103TsortDagCompleteness
