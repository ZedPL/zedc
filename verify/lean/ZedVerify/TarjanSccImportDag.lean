/-
  ZedVerify.TarjanSccImportDag — Zero-trust Lean 4 (`--trust=0`) formal proofs for
  Tarjan SCC condensation DAG acyclicity, shortest-cycle import witness soundness,
  and deterministic topological compile-order invariance (`crates/zed-ds/src/scc.rs`,
  `crates/zed-ds/src/graph.rs`, `crates/zed-resolve/src/cycles.rs`).
  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.TarjanSccImportDag

structure DiGraph (V : Type) where
  edge : V → V → Prop

inductive Path (g : DiGraph V) : V → V → Nat → Prop where
  | nil (u : V) : Path g u u 0
  | cons {u v w : V} {k : Nat} : g.edge u v → Path g v w k → Path g u w (k + 1)

def Reach (g : DiGraph V) (u v : V) : Prop := ∃ k, Path g u v k
def MutReach (g : DiGraph V) (u v : V) : Prop := Reach g u v ∧ Reach g v u
def IsAcyclic (g : DiGraph V) : Prop := ∀ u k, 0 < k → ¬ Path g u u k
def IsSccPartition (g : DiGraph V) (comp : V → C) : Prop := ∀ u v, comp u = comp v ↔ MutReach g u v

def CondEdge (g : DiGraph V) (comp : V → C) (c₁ c₂ : C) : Prop :=
  c₁ ≠ c₂ ∧ ∃ u v, comp u = c₁ ∧ comp v = c₂ ∧ g.edge u v

def condGraph (g : DiGraph V) (comp : V → C) : DiGraph C := ⟨CondEdge g comp⟩

def IsRevTopoOrder (g : DiGraph V) (comp : V → Nat) : Prop :=
  ∀ u v, g.edge u v → comp u ≠ comp v → comp v < comp u

inductive EdgeChain (g : DiGraph V) : V → List V → V → Prop where
  | single (u : V) : EdgeChain g u [u] u
  | step {u v w : V} {rest : List V} :
      g.edge u v → EdgeChain g v rest w → EdgeChain g u (u :: rest) w

def ValidCycleWitness (g : DiGraph V) (s : V) (w : List V) : Prop :=
  EdgeChain g s w s ∧ 2 ≤ w.length

def IsShortestCycleWitness (g : DiGraph V) (s : V) (w : List V) : Prop :=
  ValidCycleWitness g s w ∧ ∀ w', ValidCycleWitness g s w' → w.length ≤ w'.length

def IsTopoOrder (g : DiGraph V) (rank : V → Nat) : Prop :=
  ∀ u v, g.edge u v → rank u < rank v

structure GraphIso (g₁ : DiGraph V₁) (g₂ : DiGraph V₂) where
  toFun : V₁ → V₂
  invFun : V₂ → V₁
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_edge : ∀ u v, g₁.edge u v ↔ g₂.edge (toFun u) (toFun v)

def DepLocal (g : DiGraph V) (eval : (V → Out) → V → Out) : Prop :=
  ∀ t₁ t₂ v, (∀ u, g.edge u v → t₁ u = t₂ u) → eval t₁ v = eval t₂ v

def IsCompileFixpoint (eval : (V → Out) → V → Out) (t : V → Out) : Prop :=
  ∀ v, t v = eval t v

/-! ### Section 1: Paths & SCC Partition Equivalence -/

theorem path_append {g : DiGraph V} {u v w : V} {k₁ k₂ : Nat}
    (p₁ : Path g u v k₁) (p₂ : Path g v w k₂) : Path g u w (k₁ + k₂) := by
  induction p₁ with
  | nil _ => simpa [Nat.zero_add] using p₂
  | cons he _ ih => simpa [Nat.succ_add] using Path.cons he (ih p₂)
/-- info: 'ZedVerify.TarjanSccImportDag.path_append' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.path_append

theorem reach_refl (g : DiGraph V) (u : V) : Reach g u u := ⟨0, Path.nil u⟩
/-- info: 'ZedVerify.TarjanSccImportDag.reach_refl' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.reach_refl

theorem reach_trans {g : DiGraph V} {u v w : V}
    (h₁ : Reach g u v) (h₂ : Reach g v w) : Reach g u w := by
  rcases h₁ with ⟨k₁, p₁⟩; rcases h₂ with ⟨k₂, p₂⟩; exact ⟨k₁ + k₂, path_append p₁ p₂⟩
/-- info: 'ZedVerify.TarjanSccImportDag.reach_trans' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.reach_trans

theorem mutReach_refl (g : DiGraph V) (u : V) : MutReach g u u := ⟨reach_refl g u, reach_refl g u⟩
/-- info: 'ZedVerify.TarjanSccImportDag.mutReach_refl' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.mutReach_refl

theorem mutReach_symm {g : DiGraph V} {u v : V} (h : MutReach g u v) : MutReach g v u := ⟨h.2, h.1⟩
/-- info: 'ZedVerify.TarjanSccImportDag.mutReach_symm' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.mutReach_symm

theorem mutReach_trans {g : DiGraph V} {u v w : V}
    (h₁ : MutReach g u v) (h₂ : MutReach g v w) : MutReach g u w :=
  ⟨reach_trans h₁.1 h₂.1, reach_trans h₂.2 h₁.2⟩
/-- info: 'ZedVerify.TarjanSccImportDag.mutReach_trans' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.mutReach_trans

theorem scc_partition_equivalence (g : DiGraph V) : Equivalence (MutReach g) where
  refl := mutReach_refl g
  symm := mutReach_symm
  trans := mutReach_trans
/-- info: 'ZedVerify.TarjanSccImportDag.scc_partition_equivalence' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.scc_partition_equivalence

theorem scc_partition_disjoint_or_eq {g : DiGraph V} {comp : V → C}
    (hp : IsSccPartition g comp) (u v : V) : comp u = comp v ∨ ¬ MutReach g u v :=
  (Classical.em (MutReach g u v)).imp (hp u v).mpr id
/-- info: 'ZedVerify.TarjanSccImportDag.scc_partition_disjoint_or_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.scc_partition_disjoint_or_eq

theorem scc_assignment_kernel_invariant {g : DiGraph V} {c₁ : V → C₁} {c₂ : V → C₂}
    (h₁ : IsSccPartition g c₁) (h₂ : IsSccPartition g c₂) (u v : V) :
    c₁ u = c₁ v ↔ c₂ u = c₂ v := (h₁ u v).trans (h₂ u v).symm
/-- info: 'ZedVerify.TarjanSccImportDag.scc_assignment_kernel_invariant' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.scc_assignment_kernel_invariant

/-! ### Section 2: Condensation DAG Acyclicity & Tarjan Reverse-Topo Invariant -/

theorem cond_edge_irrefl (g : DiGraph V) (comp : V → C) (c : C) :
    ¬ CondEdge g comp c c := fun h => h.1 rfl
/-- info: 'ZedVerify.TarjanSccImportDag.cond_edge_irrefl' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.cond_edge_irrefl

theorem cond_edge_lifts_reach {g : DiGraph V} {comp : V → C} (hp : IsSccPartition g comp)
    {c₁ c₂ : C} (he : CondEdge g comp c₁ c₂) {u v : V} (hu : comp u = c₁) (hv : comp v = c₂) :
    Reach g u v := by
  rcases he with ⟨_, x, y, hx, hy, hxy⟩
  have hux : Reach g u x := ((hp u x).mp (hu.trans hx.symm)).1
  have hyv : Reach g y v := ((hp y v).mp (hy.trans hv.symm)).1
  exact reach_trans hux (reach_trans ⟨1, Path.cons hxy (Path.nil y)⟩ hyv)
/-- info: 'ZedVerify.TarjanSccImportDag.cond_edge_lifts_reach' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.cond_edge_lifts_reach

theorem cond_path_lifts_reach {g : DiGraph V} {comp : V → C} (hp : IsSccPartition g comp)
    {c₁ c₂ : C} {k : Nat} (p : Path (condGraph g comp) c₁ c₂ k) :
    ∀ {u v : V}, comp u = c₁ → comp v = c₂ → Reach g u v := by
  induction p with
  | nil _ => intro u v hu hv; exact ((hp u v).mp (hu.trans hv.symm)).1
  | @cons a b d m hab _ ih =>
    intro u v hu hv
    rcases hab with ⟨_, x, y, hx, hy, hxy⟩
    have hux : Reach g u x := ((hp u x).mp (hu.trans hx.symm)).1
    exact reach_trans hux (reach_trans ⟨1, Path.cons hxy (Path.nil y)⟩ (ih hy hv))
/-- info: 'ZedVerify.TarjanSccImportDag.cond_path_lifts_reach' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.cond_path_lifts_reach

theorem condensation_acyclic {g : DiGraph V} {comp : V → C} (hp : IsSccPartition g comp) :
    IsAcyclic (condGraph g comp) := by
  intro c k hk p
  cases p with
  | nil => exact Nat.lt_irrefl 0 hk
  | @cons _ b _ m hcb rest =>
    rcases hcb with ⟨hne, x, y, hx, hy, hxy⟩
    have hyx : Reach g y x := cond_path_lifts_reach hp rest hy hx
    have heq : comp x = comp y := (hp x y).mpr ⟨⟨1, Path.cons hxy (Path.nil y)⟩, hyx⟩
    exact hne (hx.symm.trans (heq.trans hy))
/-- info: 'ZedVerify.TarjanSccImportDag.condensation_acyclic' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.condensation_acyclic

theorem tarjan_rev_topo_path_strict_decrease {g : DiGraph V} {comp : V → Nat}
    (hrev : IsRevTopoOrder g comp) {c₁ c₂ : Nat} {k : Nat}
    (p : Path (condGraph g comp) c₁ c₂ k) : c₂ + k ≤ c₁ := by
  induction p with
  | nil _ => exact Nat.le_refl _
  | @cons a b d m hab _ ih =>
    rcases hab with ⟨hne, x, y, hx, hy, hxy⟩
    have hlt : b < a := by
      have h := hrev x y hxy (by rw [hx, hy]; exact hne)
      rwa [hx, hy] at h
    omega
/-- info: 'ZedVerify.TarjanSccImportDag.tarjan_rev_topo_path_strict_decrease' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.tarjan_rev_topo_path_strict_decrease

theorem tarjan_rev_topo_implies_cond_acyclic {g : DiGraph V} {comp : V → Nat}
    (hrev : IsRevTopoOrder g comp) : IsAcyclic (condGraph g comp) := by
  intro c k hk p
  have hle := tarjan_rev_topo_path_strict_decrease hrev p
  omega
/-- info: 'ZedVerify.TarjanSccImportDag.tarjan_rev_topo_implies_cond_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.tarjan_rev_topo_implies_cond_acyclic

theorem is_dag_iff_singleton_no_self_loop (g : DiGraph V) :
    IsAcyclic g ↔ (∀ u v, MutReach g u v → u = v) ∧ (∀ u, ¬ g.edge u u) := by
  constructor
  · intro hacyc
    refine ⟨?_, fun u hs => hacyc u 1 (Nat.succ_pos 0) (Path.cons hs (Path.nil u))⟩
    intro u v ⟨⟨k₁, p₁⟩, ⟨k₂, p₂⟩⟩
    cases p₁ with
    | nil => rfl
    | @cons _ w _ m he rest =>
      exact absurd (path_append (Path.cons he rest) p₂) (hacyc u (m + 1 + k₂) (by omega))
  · intro ⟨hsing, hnoself⟩ u k hk p
    cases p with
    | nil => exact Nat.lt_irrefl 0 hk
    | @cons _ v _ m huv pvu =>
      have heq : u = v := hsing u v ⟨⟨1, Path.cons huv (Path.nil v)⟩, ⟨m, pvu⟩⟩
      subst heq; exact hnoself u huv
/-- info: 'ZedVerify.TarjanSccImportDag.is_dag_iff_singleton_no_self_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.is_dag_iff_singleton_no_self_loop

/-! ### Section 3: Shortest-Cycle Import Witness Soundness -/

theorem edgeChain_len_pos {g : DiGraph V} {u v : V} {w : List V}
    (hc : EdgeChain g u w v) : 1 ≤ w.length := by
  cases hc <;> simp
/-- info: 'ZedVerify.TarjanSccImportDag.edgeChain_len_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.edgeChain_len_pos

theorem edgeChain_to_path {g : DiGraph V} {u v : V} {w : List V}
    (hc : EdgeChain g u w v) : Path g u v (w.length - 1) := by
  induction hc with
  | single x => exact Path.nil x
  | @step a b c rest he hrest ih =>
    have hpos := edgeChain_len_pos hrest
    have hlen : rest.length - 1 + 1 = (a :: rest).length - 1 := by simp; omega
    exact hlen ▸ Path.cons he ih
/-- info: 'ZedVerify.TarjanSccImportDag.edgeChain_to_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.edgeChain_to_path

theorem path_to_edgeChain {g : DiGraph V} {u v : V} {k : Nat}
    (p : Path g u v k) : ∃ w, EdgeChain g u w v ∧ w.length = k + 1 := by
  induction p with
  | nil x => exact ⟨[x], EdgeChain.single x, rfl⟩
  | cons he _ ih =>
    rcases ih with ⟨w, hw, hlen⟩
    exact ⟨_ :: w, EdgeChain.step he hw, by simp [hlen]⟩
/-- info: 'ZedVerify.TarjanSccImportDag.path_to_edgeChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.path_to_edgeChain

theorem valid_cycle_witness_refutes_acyclic {g : DiGraph V} {s : V} {w : List V}
    (hw : ValidCycleWitness g s w) : ¬ IsAcyclic g := by
  intro hacyc
  have hpos : 0 < w.length - 1 := by have := hw.2; omega
  exact hacyc s (w.length - 1) hpos (edgeChain_to_path hw.1)
/-- info: 'ZedVerify.TarjanSccImportDag.valid_cycle_witness_refutes_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.valid_cycle_witness_refutes_acyclic

theorem self_import_witness_valid_and_shortest {g : DiGraph V} {u : V}
    (hself : g.edge u u) : IsShortestCycleWitness g u [u, u] :=
  ⟨⟨EdgeChain.step hself (EdgeChain.single u), by simp⟩, fun _ hw' => hw'.2⟩
/-- info: 'ZedVerify.TarjanSccImportDag.self_import_witness_valid_and_shortest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.self_import_witness_valid_and_shortest

theorem edgeChain_mem_reach {g : DiGraph V} {u v : V} {w : List V}
    (hc : EdgeChain g u w v) {x : V} (hx : x ∈ w) : Reach g u x ∧ Reach g x v := by
  induction hc with
  | single a =>
    have hxa : x = a := by simpa using hx
    subst hxa; exact ⟨reach_refl g x, reach_refl g x⟩
  | @step a b c rest hab hrest ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨reach_refl g x, ⟨_, edgeChain_to_path (EdgeChain.step hab hrest)⟩⟩
    · rcases ih hmem with ⟨hbx, hxc⟩
      exact ⟨reach_trans ⟨1, Path.cons hab (Path.nil b)⟩ hbx, hxc⟩
/-- info: 'ZedVerify.TarjanSccImportDag.edgeChain_mem_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.edgeChain_mem_reach

theorem cycle_witness_vertices_same_scc {g : DiGraph V} {s : V} {w : List V}
    (hw : ValidCycleWitness g s w) {x : V} (hx : x ∈ w) : MutReach g s x :=
  edgeChain_mem_reach hw.1 hx
/-- info: 'ZedVerify.TarjanSccImportDag.cycle_witness_vertices_same_scc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.cycle_witness_vertices_same_scc

theorem bfs_dist_lower_bounds_path {g : DiGraph V} (dist : V → Nat) (start : V)
    (h0 : dist start = 0) (htri : ∀ x y, g.edge x y → dist y ≤ dist x + 1)
    {v : V} {k : Nat} (p : Path g start v k) : dist v ≤ k := by
  have aux : ∀ {a b : V} {m : Nat}, Path g a b m → dist b ≤ dist a + m := by
    intro a b m pm
    induction pm with
    | nil _ => exact Nat.le_refl _
    | cons he _ ih => have := htri _ _ he; omega
  have := aux p; omega
/-- info: 'ZedVerify.TarjanSccImportDag.bfs_dist_lower_bounds_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.bfs_dist_lower_bounds_path

theorem edgeChain_split_last {g : DiGraph V} {a t : V} {l : List V}
    (hc : EdgeChain g a l t) (hlen : 2 ≤ l.length) :
    ∃ x, g.edge x t ∧ Path g a x (l.length - 2) := by
  induction hc with
  | single _ => simp at hlen
  | @step a' b' t' rest hab hrest ih =>
    cases hrest with
    | single _ => exact ⟨a', hab, Path.nil a'⟩
    | @step _ c' _ rest2 hbc hrest2 =>
      have hpos := edgeChain_len_pos hrest2
      have hlen' : 2 ≤ (b' :: rest2).length := by simp; omega
      rcases ih hlen' with ⟨x, hxt, hbx⟩
      have heq : ((b' :: rest2).length - 2) + 1 = (a' :: b' :: rest2).length - 2 := by simp; omega
      exact ⟨x, hxt, heq ▸ Path.cons hab hbx⟩
/-- info: 'ZedVerify.TarjanSccImportDag.edgeChain_split_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.edgeChain_split_last

theorem bfs_closing_edge_yields_shortest_cycle {g : DiGraph V} (dist : V → Nat) (start u : V)
    (h0 : dist start = 0) (htri : ∀ x y, g.edge x y → dist y ≤ dist x + 1)
    (hmin : ∀ x, g.edge x start → dist u ≤ dist x)
    {w : List V} (hw : ValidCycleWitness g start w) : dist u + 2 ≤ w.length := by
  rcases edgeChain_split_last hw.1 hw.2 with ⟨x, hxs, hpx⟩
  have hdx : dist x ≤ w.length - 2 := bfs_dist_lower_bounds_path dist start h0 htri hpx
  have hdu : dist u ≤ dist x := hmin x hxs
  have h2 := hw.2; omega
/-- info: 'ZedVerify.TarjanSccImportDag.bfs_closing_edge_yields_shortest_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.bfs_closing_edge_yields_shortest_cycle

theorem nontrivial_scc_has_cycle_witness {g : DiGraph V} {u v : V}
    (hne : u ≠ v) (hmut : MutReach g u v) :
    ∃ w, ValidCycleWitness g u w ∧ 3 ≤ w.length := by
  rcases hmut with ⟨⟨k₁, p₁⟩, ⟨k₂, p₂⟩⟩
  have hk₁ : 1 ≤ k₁ := by cases p₁ with | nil => exact absurd rfl hne | cons _ _ => omega
  have hk₂ : 1 ≤ k₂ := by cases p₂ with | nil => exact absurd rfl hne.symm | cons _ _ => omega
  rcases path_to_edgeChain (path_append p₁ p₂) with ⟨w, hw, hlen⟩
  exact ⟨w, ⟨hw, by omega⟩, by omega⟩
/-- info: 'ZedVerify.TarjanSccImportDag.nontrivial_scc_has_cycle_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.nontrivial_scc_has_cycle_witness

theorem shortest_cycle_no_early_return {g : DiGraph V} {s u : V} {rest : List V}
    (hshort : IsShortestCycleWitness g s (s :: rest))
    (_hstep : g.edge s u) (hrest : EdgeChain g u rest s) (h2 : 2 ≤ rest.length) : u ≠ s := by
  intro heq; subst heq
  have hle := hshort.2 rest ⟨hrest, h2⟩
  simp at hle; omega
/-- info: 'ZedVerify.TarjanSccImportDag.shortest_cycle_no_early_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.shortest_cycle_no_early_return

/-! ### Section 4: Deterministic Topological Compile-Order Invariance -/

theorem topo_order_path_strict_increase {g : DiGraph V} {rank : V → Nat}
    (htopo : IsTopoOrder g rank) {u v : V} {k : Nat} (p : Path g u v k) :
    rank u + k ≤ rank v := by
  induction p with
  | nil _ => exact Nat.le_refl _
  | cons he _ ih => have := htopo _ _ he; omega
/-- info: 'ZedVerify.TarjanSccImportDag.topo_order_path_strict_increase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.topo_order_path_strict_increase

theorem topo_order_implies_acyclic {g : DiGraph V} {rank : V → Nat}
    (htopo : IsTopoOrder g rank) : IsAcyclic g := by
  intro u k hk p; have := topo_order_path_strict_increase htopo p; omega
/-- info: 'ZedVerify.TarjanSccImportDag.topo_order_implies_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.topo_order_implies_acyclic

theorem iso_preserves_path {g₁ : DiGraph V₁} {g₂ : DiGraph V₂} (iso : GraphIso g₁ g₂)
    {u v : V₁} {k : Nat} (p : Path g₁ u v k) : Path g₂ (iso.toFun u) (iso.toFun v) k := by
  induction p with
  | nil x => exact Path.nil (iso.toFun x)
  | cons he _ ih => exact Path.cons ((iso.map_edge _ _).mp he) ih
/-- info: 'ZedVerify.TarjanSccImportDag.iso_preserves_path' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.iso_preserves_path

theorem iso_preserves_mutReach {g₁ : DiGraph V₁} {g₂ : DiGraph V₂} (iso : GraphIso g₁ g₂)
    (u v : V₁) : MutReach g₁ u v ↔ MutReach g₂ (iso.toFun u) (iso.toFun v) := by
  constructor
  · intro ⟨⟨k₁, p₁⟩, ⟨k₂, p₂⟩⟩
    exact ⟨⟨k₁, iso_preserves_path iso p₁⟩, ⟨k₂, iso_preserves_path iso p₂⟩⟩
  · intro ⟨⟨k₁, p₁⟩, ⟨k₂, p₂⟩⟩
    let invIso : GraphIso g₂ g₁ :=
      { toFun := iso.invFun, invFun := iso.toFun
        left_inv := iso.right_inv, right_inv := iso.left_inv
        map_edge := fun a b => by
          have h := iso.map_edge (iso.invFun a) (iso.invFun b)
          rw [iso.right_inv a, iso.right_inv b] at h; exact h.symm }
    have q₁ := iso_preserves_path invIso p₁
    have q₂ := iso_preserves_path invIso p₂
    dsimp [invIso] at q₁ q₂
    rw [iso.left_inv u, iso.left_inv v] at q₁ q₂
    exact ⟨⟨k₁, q₁⟩, ⟨k₂, q₂⟩⟩
/-- info: 'ZedVerify.TarjanSccImportDag.iso_preserves_mutReach' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.iso_preserves_mutReach

theorem iso_preserves_topo_order {g₁ : DiGraph V₁} {g₂ : DiGraph V₂} (iso : GraphIso g₁ g₂)
    {rank : V₁ → Nat} (htopo : IsTopoOrder g₁ rank) :
    IsTopoOrder g₂ (fun v => rank (iso.invFun v)) := by
  intro a b hab
  have h := (iso.map_edge (iso.invFun a) (iso.invFun b)).mpr
  rw [iso.right_inv a, iso.right_inv b] at h
  exact htopo _ _ (h hab)
/-- info: 'ZedVerify.TarjanSccImportDag.iso_preserves_topo_order' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.iso_preserves_topo_order

theorem compile_eval_order_invariant {g : DiGraph V} {rank : V → Nat}
    (htopo : IsTopoOrder g rank) {eval : (V → Out) → V → Out} (hloc : DepLocal g eval)
    {t₁ t₂ : V → Out} (hf₁ : IsCompileFixpoint eval t₁) (hf₂ : IsCompileFixpoint eval t₂) :
    ∀ v, t₁ v = t₂ v := by
  have aux : ∀ n v, rank v ≤ n → t₁ v = t₂ v := by
    intro n
    induction n with
    | zero =>
      intro v hrv; rw [hf₁ v, hf₂ v]
      exact hloc t₁ t₂ v (fun u huv => by have := htopo u v huv; omega)
    | succ m ih =>
      intro v hrv; rw [hf₁ v, hf₂ v]
      exact hloc t₁ t₂ v (fun u huv => ih u (by have := htopo u v huv; omega))
  exact fun v => aux (rank v) v (Nat.le_refl _)
/-- info: 'ZedVerify.TarjanSccImportDag.compile_eval_order_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.compile_eval_order_invariant

/-! ### Section 5: Fail-Closed Negative Controls -/

def selfLoopGraph : DiGraph Nat := ⟨fun u v => u = 0 ∧ v = 0⟩
def twoCycleGraph : DiGraph Nat := ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩
def chordCycleGraph : DiGraph Nat :=
  ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩

theorem neg_ctrl_self_loop_no_topo_order : ¬ ∃ rank, IsTopoOrder selfLoopGraph rank := by
  intro ⟨rank, htopo⟩; have := htopo 0 0 ⟨rfl, rfl⟩; omega
/-- info: 'ZedVerify.TarjanSccImportDag.neg_ctrl_self_loop_no_topo_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.neg_ctrl_self_loop_no_topo_order

theorem neg_ctrl_two_cycle_no_topo_order : ¬ ∃ rank, IsTopoOrder twoCycleGraph rank := by
  intro ⟨rank, htopo⟩
  have h01 := htopo 0 1 (Or.inl ⟨rfl, rfl⟩)
  have h10 := htopo 1 0 (Or.inr ⟨rfl, rfl⟩)
  omega
/-- info: 'ZedVerify.TarjanSccImportDag.neg_ctrl_two_cycle_no_topo_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.neg_ctrl_two_cycle_no_topo_order

theorem neg_ctrl_longer_cycle_not_shortest :
    ¬ IsShortestCycleWitness chordCycleGraph 0 [0, 1, 2, 0] := by
  intro hshort
  have h2 : ValidCycleWitness chordCycleGraph 0 [0, 1, 0] :=
    ⟨EdgeChain.step (Or.inl ⟨rfl, rfl⟩)
      (EdgeChain.step (Or.inr (Or.inl ⟨rfl, rfl⟩)) (EdgeChain.single 0)), by simp⟩
  have hle := hshort.2 [0, 1, 0] h2; simp at hle
/-- info: 'ZedVerify.TarjanSccImportDag.neg_ctrl_longer_cycle_not_shortest' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.neg_ctrl_longer_cycle_not_shortest

theorem neg_ctrl_missing_edge_witness_invalid :
    ¬ ValidCycleWitness chordCycleGraph 0 [0, 2, 0] := by
  intro ⟨hc, _⟩
  cases hc with
  | step h02 hrest =>
    cases hrest with
    | step _ _ => rcases h02 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
/-- info: 'ZedVerify.TarjanSccImportDag.neg_ctrl_missing_edge_witness_invalid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.TarjanSccImportDag.neg_ctrl_missing_edge_witness_invalid

end ZedVerify.TarjanSccImportDag
