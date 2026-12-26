/-
  Zero-Trust Lean 4 Formal Verification (`w102_32_lean_dylib_dag_acyclic`)
  Repository: ZedPL/zedc
  Module: verify/lean/W102_ZabiDylibDagAcyclic.lean

  Formalizes the `zedc-cross` -> `(libzed_be_*, libzed_os_*)` -> `ZedRtContextV1`
  orthogonal ZABI v1 plugin dependency graph:
    1. Stratified plugin graph (`zedc-cross`, 8 `libzed_be_*`, 4 `libzed_os_*`,
       shared `ZedRtContextV1`) and target-specific active subgraphs.
    2. Strict acyclicity (`¬ Reach Dep u u`), no directed cycles, and asymmetry
       for both the full 14-node catalog and every hosted or bare-metal target subgraph.
    3. Topological init order (`IsTopoInitOrder`) and reverse-topological safe unload order
       (`IsSafeUnloadOrder`), with exact reversal duality and transitive-closure lift.
    4. Operational dynamic-loader lifecycle (`CanLoad`, `CanUnload`, `ValidInitTrace`,
       `ValidUnloadTrace`) proving `DepsSatisfied` (no dangling references) at every step
       and guaranteed first-in/last-out teardown of `ZedRtContextV1`.
    5. Negative-control counterexamples proving necessity of acyclicity, topological init,
       reverse-topological unload, and no-live-dependents preconditions.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W102_ZabiDylibDagAcyclic.lean
-/
namespace ZedVerify.W102ZabiDylibDagAcyclic

/-! ## Part 1: ZABI v1 Plugin Graph & Target Configurations -/

/-- Orthogonal ISA / accelerator backend dynlibs (`libzed_be_*`). -/
inductive BackendIsa where
  | x64 | arm64 | riscv64 | wasm | kintex7 | ptx | spirv | mcu
  deriving DecidableEq, Repr

/-- Orthogonal OS-intrinsic dynlibs (`libzed_os_*`). -/
inductive OsIntrinsic where
  | linux | macos | windows | wasi
  deriving DecidableEq, Repr

/-- Nodes of the `zedc-cross` ZABI v1 plugin dependency graph. -/
inductive PluginNode where
  | rtContext
  | osLib (os : OsIntrinsic)
  | beLib (isa : BackendIsa)
  | zedcCross
  deriving DecidableEq, Repr

/-- Strict layer rank: 0 = `ZedRtContextV1`, 1 = `(libzed_be_*, libzed_os_*)`, 2 = `zedc-cross`. -/
def PluginNode.layer : PluginNode → Nat
  | .rtContext => 0 | .osLib _ => 1 | .beLib _ => 1 | .zedcCross => 2

/-- Direct dependency `Dep u v`: `u` depends on `v` (`v` inits before `u`, `u` unloads before `v`). -/
inductive Dep : PluginNode → PluginNode → Prop where
  | crossBe (isa : BackendIsa) : Dep .zedcCross (.beLib isa)
  | crossOs (os : OsIntrinsic) : Dep .zedcCross (.osLib os)
  | crossRt                    : Dep .zedcCross .rtContext
  | beRt    (isa : BackendIsa) : Dep (.beLib isa) .rtContext
  | osRt    (os : OsIntrinsic) : Dep (.osLib os) .rtContext

/-- Concrete cross-target selecting one backend dynlib and an optional OS dynlib (`none` = bare-metal). -/
structure TargetConfig where
  isa : BackendIsa
  os  : Option OsIntrinsic
  deriving DecidableEq, Repr
def TargetConfig.active (cfg : TargetConfig) : PluginNode → Prop
  | .rtContext => True
  | .beLib isa => isa = cfg.isa
  | .osLib os  => cfg.os = some os
  | .zedcCross => True
def ActiveDep (cfg : TargetConfig) (u v : PluginNode) : Prop :=
  cfg.active u ∧ cfg.active v ∧ Dep u v

/-! ## Part 2: General Stratified DAG Acyclicity & ZABI Instantiation -/
inductive Reach (R : α → α → Prop) : α → α → Prop where
  | step  {u v : α} : R u v → Reach R u v
  | trans {u v w : α} : Reach R u v → Reach R v w → Reach R u w
inductive DirectedWalk (R : α → α → Prop) : α → α → Prop where
  | single {u v : α} : R u v → DirectedWalk R u v
  | cons   {u v w : α} : R u v → DirectedWalk R v w → DirectedWalk R u w
theorem reach_rank_lt {R : α → α → Prop} (rank : α → Nat)
    (hRank : ∀ u v, R u v → rank v < rank u) {u v : α} (h : Reach R u v) : rank v < rank u := by
  induction h with
  | step hEdge => exact hRank _ _ hEdge
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih2 ih1
theorem irrefl_reach_of_rank {R : α → α → Prop} (rank : α → Nat)
    (hRank : ∀ u v, R u v → rank v < rank u) (u : α) : ¬ Reach R u u :=
  fun h => Nat.lt_irrefl (rank u) (reach_rank_lt rank hRank h)
theorem asymm_reach_of_rank {R : α → α → Prop} (rank : α → Nat)
    (hRank : ∀ u v, R u v → rank v < rank u) {u v : α} (huv : Reach R u v) : ¬ Reach R v u :=
  fun hvu => irrefl_reach_of_rank rank hRank u (Reach.trans huv hvu)
theorem walk_to_reach {R : α → α → Prop} {u v : α} (w : DirectedWalk R u v) : Reach R u v := by
  induction w with
  | single h => exact Reach.step h
  | cons h _ ih => exact Reach.trans (Reach.step h) ih
theorem no_directed_cycle_of_rank {R : α → α → Prop} (rank : α → Nat)
    (hRank : ∀ u v, R u v → rank v < rank u) (u : α) : ¬ DirectedWalk R u u :=
  fun w => irrefl_reach_of_rank rank hRank u (walk_to_reach w)

/-- Every `Dep` edge strictly decreases `PluginNode.layer`. -/
theorem zabi_dep_strict_rank {u v : PluginNode} (h : Dep u v) : v.layer < u.layer := by
  cases h <;> simp [PluginNode.layer]

/-- Main Acyclicity Theorem: the full ZABI v1 plugin dependency graph is strictly acyclic. -/
theorem zabi_dag_acyclic (u : PluginNode) : ¬ Reach Dep u u :=
  irrefl_reach_of_rank PluginNode.layer (fun _ _ h => zabi_dep_strict_rank h) u
theorem zabi_dag_no_cycle (u : PluginNode) : ¬ DirectedWalk Dep u u :=
  no_directed_cycle_of_rank PluginNode.layer (fun _ _ h => zabi_dep_strict_rank h) u
theorem zabi_dag_asymm {u v : PluginNode} (h : Reach Dep u v) : ¬ Reach Dep v u :=
  asymm_reach_of_rank PluginNode.layer (fun _ _ h => zabi_dep_strict_rank h) h
theorem zabi_active_dag_acyclic (cfg : TargetConfig) (u : PluginNode) :
    ¬ Reach (ActiveDep cfg) u u :=
  irrefl_reach_of_rank PluginNode.layer (fun _ _ h => zabi_dep_strict_rank h.2.2) u

/-- Orthogonality: `libzed_be_*` and `libzed_os_*` never depend on each other. -/
theorem zabi_orthogonal_no_cross_edge (isa : BackendIsa) (os : OsIntrinsic) :
    ¬ Dep (.beLib isa) (.osLib os) ∧ ¬ Dep (.osLib os) (.beLib isa) := by
  constructor <;> intro h <;> cases h
theorem zabi_rtContext_sink (v : PluginNode) : ¬ Dep .rtContext v := by intro h; cases h
theorem zabi_zedcCross_source (u : PluginNode) : ¬ Dep u .zedcCross := by intro h; cases h

/-! ## Part 3: Topological Init Order & Reverse-Topological Safe Unload Order -/
inductive Nodup : List α → Prop where
  | nil  : Nodup []
  | cons {x : α} {xs : List α} : x ∉ xs → Nodup xs → Nodup (x :: xs)
inductive OccursBefore (a b : α) : List α → Prop where
  | here  {xs : List α} : b ∈ xs → OccursBefore a b (a :: xs)
  | there {x : α} {xs : List α} : OccursBefore a b xs → OccursBefore a b (x :: xs)
theorem occursBefore_left_mem {a b : α} {l : List α} (h : OccursBefore a b l) : a ∈ l := by
  induction h with | here _ => exact List.mem_cons_self | there _ ih => exact List.mem_cons_of_mem _ ih
theorem occursBefore_right_mem {a b : α} {l : List α} (h : OccursBefore a b l) : b ∈ l := by
  induction h with | here hb => exact List.mem_cons_of_mem _ hb | there _ ih => exact List.mem_cons_of_mem _ ih
theorem occursBefore_irrefl {a : α} {l : List α} (hn : Nodup l) (h : OccursBefore a a l) : False := by
  induction h with
  | here hm => cases hn with | cons hnot _ => exact hnot hm
  | there _ ih => cases hn with | cons _ hxs => exact ih hxs
theorem occursBefore_trans {a b c : α} {l : List α} (hn : Nodup l)
    (hab : OccursBefore a b l) (hbc : OccursBefore b c l) : OccursBefore a c l := by
  induction hab with
  | here _ => cases hbc with | here hc => exact OccursBefore.here hc | there h' => exact OccursBefore.here (occursBefore_right_mem h')
  | there hab' ih =>
    cases hn with | cons hnot hxs =>
      cases hbc with
      | here _ => exact False.elim (hnot (occursBefore_right_mem hab'))
      | there hbc' => exact OccursBefore.there (ih hxs hbc')
theorem occursBefore_append_left {a b : α} {l1 l2 : List α} (h : OccursBefore a b l1) :
    OccursBefore a b (l1 ++ l2) := by
  induction h with
  | here hb => exact OccursBefore.here (List.mem_append_left l2 hb)
  | there _ ih => exact OccursBefore.there ih
theorem occursBefore_append_right {a b : α} {l1 l2 : List α} (ha : a ∈ l1) (hb : b ∈ l2) :
    OccursBefore a b (l1 ++ l2) := by
  induction l1 with
  | nil => cases ha
  | cons x xs ih =>
    cases List.mem_cons.mp ha with
    | inl h => subst h; exact OccursBefore.here (List.mem_append_right xs hb)
    | inr h => exact OccursBefore.there (ih h)
theorem occursBefore_reverse {a b : α} {l : List α} (h : OccursBefore a b l) :
    OccursBefore b a l.reverse := by
  induction h with
  | @here xs hb => rw [List.reverse_cons]; exact occursBefore_append_right (List.mem_reverse.mpr hb) List.mem_cons_self
  | @there x xs _ ih => rw [List.reverse_cons]; exact occursBefore_append_left ih
theorem nodup_append {l1 l2 : List α} (h1 : Nodup l1) (h2 : Nodup l2)
    (hdisj : ∀ x, x ∈ l1 → x ∉ l2) : Nodup (l1 ++ l2) := by
  induction h1 with
  | nil => exact h2
  | @cons x xs hnot _ ih =>
    refine Nodup.cons ?_ (ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy)))
    intro hm; cases List.mem_append.mp hm with | inl h => exact hnot h | inr h => exact hdisj x List.mem_cons_self h
theorem nodup_reverse {l : List α} (h : Nodup l) : Nodup l.reverse := by
  induction h with
  | nil => exact Nodup.nil
  | @cons x xs hnot _ ih =>
    rw [List.reverse_cons]
    refine nodup_append ih (Nodup.cons (fun hm => by cases hm) Nodup.nil) ?_
    intro y hy hm
    cases List.mem_cons.mp hm with | inl heq => subst heq; exact hnot (List.mem_reverse.mp hy) | inr hnil => cases hnil

/-- Every dependency `v` of `u` is initialized strictly before `u`. -/
def IsTopoInitOrder (R : α → α → Prop) (order : List α) : Prop :=
  Nodup order ∧ ∀ u v, u ∈ order → v ∈ order → R u v → OccursBefore v u order

/-- Every dependent `u` is unloaded strictly before any dependency `v` it relies on. -/
def IsSafeUnloadOrder (R : α → α → Prop) (order : List α) : Prop :=
  Nodup order ∧ ∀ u v, u ∈ order → v ∈ order → R u v → OccursBefore u v order

/-- Exact Duality: reversing any topological init order yields a safe unload order. -/
theorem reverse_topo_is_safe_unload {R : α → α → Prop} {order : List α}
    (h : IsTopoInitOrder R order) : IsSafeUnloadOrder R order.reverse :=
  ⟨nodup_reverse h.1, fun u v hu hv hR =>
    occursBefore_reverse (h.2 u v (List.mem_reverse.mp hu) (List.mem_reverse.mp hv) hR)⟩
theorem reverse_unload_is_topo_init {R : α → α → Prop} {order : List α}
    (h : IsSafeUnloadOrder R order) : IsTopoInitOrder R order.reverse :=
  ⟨nodup_reverse h.1, fun u v hu hv hR =>
    occursBefore_reverse (h.2 u v (List.mem_reverse.mp hu) (List.mem_reverse.mp hv) hR)⟩
def ClosedUnderDeps (R : α → α → Prop) (l : List α) : Prop := ∀ u v, u ∈ l → R u v → v ∈ l
theorem topo_init_respects_reach {R : α → α → Prop} {order : List α}
    (hTopo : IsTopoInitOrder R order) (hClosed : ClosedUnderDeps R order)
    {u v : α} (hu : u ∈ order) (hReach : Reach R u v) : OccursBefore v u order := by
  induction hReach with
  | step hEdge => exact hTopo.2 _ _ hu (hClosed _ _ hu hEdge) hEdge
  | trans _ _ ih1 ih2 =>
    have hb_before_a := ih1 hu
    exact occursBefore_trans hTopo.1 (ih2 (occursBefore_left_mem hb_before_a)) hb_before_a
theorem safe_unload_respects_reach {R : α → α → Prop} {order : List α}
    (hTopo : IsTopoInitOrder R order) (hClosed : ClosedUnderDeps R order)
    {u v : α} (hu : u ∈ order) (hReach : Reach R u v) : OccursBefore u v order.reverse :=
  occursBefore_reverse (topo_init_respects_reach hTopo hClosed hu hReach)

/-! ## Part 4: Operational Dynamic-Loader Lifecycle & Stepwise Safety -/

/-- Invariant: no live module holds a dangling reference to an unloaded dependency. -/
def DepsSatisfied (R : α → α → Prop) (loaded : List α) : Prop :=
  ∀ u v, u ∈ loaded → R u v → v ∈ loaded
def CanLoad (R : α → α → Prop) (loaded : List α) (n : α) : Prop :=
  n ∉ loaded ∧ ∀ d, R n d → d ∈ loaded
def CanUnload (R : α → α → Prop) (loaded : List α) (n : α) : Prop :=
  n ∈ loaded ∧ ∀ u, u ∈ loaded → ¬ R u n
def eraseNode [DecidableEq α] (n : α) : List α → List α
  | [] => []
  | x :: xs => if x = n then xs else x :: eraseNode n xs
theorem mem_eraseNode_of_ne [DecidableEq α] {x n : α} {l : List α}
    (hne : x ≠ n) (hx : x ∈ l) : x ∈ eraseNode n l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [eraseNode]; split
    · next h => subst h; cases List.mem_cons.mp hx with | inl hxy => exact False.elim (hne hxy) | inr hys => exact hys
    · cases List.mem_cons.mp hx with | inl hxy => subst hxy; exact List.mem_cons_self | inr hys => exact List.mem_cons_of_mem _ (ih hys)
theorem mem_of_mem_eraseNode [DecidableEq α] {x n : α} {l : List α} (hx : x ∈ eraseNode n l) : x ∈ l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [eraseNode] at hx; split at hx
    · exact List.mem_cons_of_mem _ hx
    · cases List.mem_cons.mp hx with | inl h => subst h; exact List.mem_cons_self | inr h => exact List.mem_cons_of_mem _ (ih h)
theorem nodup_eraseNode [DecidableEq α] {n : α} {l : List α} (hn : Nodup l) : Nodup (eraseNode n l) := by
  induction hn with
  | nil => exact Nodup.nil
  | @cons y ys hnot hys ih =>
    simp only [eraseNode]; split
    · exact hys
    · exact Nodup.cons (fun hm => hnot (mem_of_mem_eraseNode hm)) ih
theorem loadStep_safe {R : α → α → Prop} {loaded : List α} {n : α}
    (hSat : DepsSatisfied R loaded) (hNodup : Nodup loaded) (hLoad : CanLoad R loaded n) :
    DepsSatisfied R (n :: loaded) ∧ Nodup (n :: loaded) := by
  refine ⟨fun u v hu hR => ?_, Nodup.cons hLoad.1 hNodup⟩
  cases List.mem_cons.mp hu with
  | inl heq => subst heq; exact List.mem_cons_of_mem _ (hLoad.2 v hR)
  | inr hmem => exact List.mem_cons_of_mem _ (hSat u v hmem hR)
theorem unloadStep_safe [DecidableEq α] {R : α → α → Prop} {loaded : List α} {n : α}
    (hSat : DepsSatisfied R loaded) (hNodup : Nodup loaded) (hUnload : CanUnload R loaded n) :
    DepsSatisfied R (eraseNode n loaded) ∧ Nodup (eraseNode n loaded) := by
  refine ⟨fun u v hu hR => ?_, nodup_eraseNode hNodup⟩
  have hu' : u ∈ loaded := mem_of_mem_eraseNode hu
  exact mem_eraseNode_of_ne (fun heq => hUnload.2 u hu' (heq ▸ hR)) (hSat u v hu' hR)
inductive ValidInitTrace (R : α → α → Prop) : List α → List α → List α → Prop where
  | nil  {loaded : List α} : ValidInitTrace R [] loaded loaded
  | cons {n : α} {rest loaded final : List α} :
      CanLoad R loaded n → ValidInitTrace R rest (n :: loaded) final → ValidInitTrace R (n :: rest) loaded final
inductive ValidUnloadTrace [DecidableEq α] (R : α → α → Prop) : List α → List α → List α → Prop where
  | nil  {loaded : List α} : ValidUnloadTrace R [] loaded loaded
  | cons {n : α} {rest loaded final : List α} :
      CanUnload R loaded n → ValidUnloadTrace R rest (eraseNode n loaded) final → ValidUnloadTrace R (n :: rest) loaded final
theorem topo_init_executes {R : α → α → Prop} :
    ∀ (seq loaded : List α), Nodup seq → (∀ x, x ∈ seq → x ∉ loaded) →
      (∀ u v, u ∈ seq → R u v → v ∈ loaded ∨ OccursBefore v u seq) →
      ValidInitTrace R seq loaded (seq.reverse ++ loaded)
  | [], loaded, _, _, _ => by simp only [List.reverse_nil, List.nil_append]; exact ValidInitTrace.nil
  | n :: rest, loaded, hNodup, hDisj, hDeps => by
      cases hNodup with | cons hnot hRestNodup =>
        have hCan : CanLoad R loaded n := by
          refine ⟨hDisj n List.mem_cons_self, fun d hR => ?_⟩
          cases hDeps n d List.mem_cons_self hR with
          | inl hd => exact hd
          | inr hbef => cases hbef with | here hm => exact False.elim (hnot hm) | there h' => exact False.elim (hnot (occursBefore_right_mem h'))
        have hSub : ValidInitTrace R rest (n :: loaded) (rest.reverse ++ (n :: loaded)) := by
          refine topo_init_executes rest (n :: loaded) hRestNodup ?_ ?_
          · intro x hx hm; cases List.mem_cons.mp hm with | inl h => subst h; exact hnot hx | inr h => exact hDisj x (List.mem_cons_of_mem _ hx) h
          · intro u v hu hR
            cases hDeps u v (List.mem_cons_of_mem _ hu) hR with
            | inl hv => exact Or.inl (List.mem_cons_of_mem _ hv)
            | inr hbef => cases hbef with | here _ => exact Or.inl List.mem_cons_self | there h' => exact Or.inr h'
        have hEq : (n :: rest).reverse ++ loaded = rest.reverse ++ (n :: loaded) := by simp [List.reverse_cons, List.append_assoc]
        rw [hEq]; exact ValidInitTrace.cons hCan hSub
theorem topo_init_trace_from_empty {R : α → α → Prop} {order : List α}
    (hTopo : IsTopoInitOrder R order) (hClosed : ClosedUnderDeps R order) :
    ValidInitTrace R order [] order.reverse := by
  simpa using topo_init_executes order [] hTopo.1 (fun _ _ hm => by cases hm)
    (fun u v hu hR => Or.inr (hTopo.2 u v hu (hClosed u v hu hR) hR))
theorem safe_unload_trace_to_empty [DecidableEq α] {R : α → α → Prop} :
    ∀ (order : List α), IsSafeUnloadOrder R order → ValidUnloadTrace R order order []
  | [], _ => ValidUnloadTrace.nil
  | n :: rest, hSafe => by
      cases hSafe.1 with | cons hnot hRestNodup =>
        have hCan : CanUnload R (n :: rest) n := by
          refine ⟨List.mem_cons_self, fun u hu hR => ?_⟩
          cases hSafe.2 u n hu List.mem_cons_self hR with
          | here hm => exact hnot hm | there h' => exact hnot (occursBefore_right_mem h')
        have hRestSafe : IsSafeUnloadOrder R rest := by
          refine ⟨hRestNodup, fun u v hu hv hR => ?_⟩
          cases hSafe.2 u v (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv) hR with
          | here _ => exact False.elim (hnot hu) | there h' => exact h'
        refine ValidUnloadTrace.cons hCan ?_
        simpa [eraseNode] using safe_unload_trace_to_empty rest hRestSafe

/-- End-to-End Lifecycle Theorem: init along `order`, then safely unload along `order.reverse`. -/
theorem full_lifecycle_init_then_reverse_unload [DecidableEq α] {R : α → α → Prop}
    {order : List α} (hTopo : IsTopoInitOrder R order) (hClosed : ClosedUnderDeps R order) :
    ValidInitTrace R order [] order.reverse ∧ ValidUnloadTrace R order.reverse order.reverse [] :=
  ⟨topo_init_trace_from_empty hTopo hClosed,
   safe_unload_trace_to_empty order.reverse (reverse_topo_is_safe_unload hTopo)⟩

/-! ## Part 5: Concrete ZABI v1 Init & Unload Schedules -/
def hostedInitOrder (isa : BackendIsa) (os : OsIntrinsic) : List PluginNode :=
  [.rtContext, .osLib os, .beLib isa, .zedcCross]
def hostedUnloadOrder (isa : BackendIsa) (os : OsIntrinsic) : List PluginNode :=
  (hostedInitOrder isa os).reverse
def bareMetalInitOrder (isa : BackendIsa) : List PluginNode :=
  [.rtContext, .beLib isa, .zedcCross]
def allPlugins : List PluginNode :=
  [ .osLib .linux, .osLib .macos, .osLib .windows, .osLib .wasi,
    .beLib .x64, .beLib .arm64, .beLib .riscv64, .beLib .wasm,
    .beLib .kintex7, .beLib .ptx, .beLib .spirv, .beLib .mcu ]
def fullCatalogInitOrder : List PluginNode := [.rtContext] ++ allPlugins ++ [.zedcCross]
theorem hostedInitOrder_is_topo (isa : BackendIsa) (os : OsIntrinsic) :
    IsTopoInitOrder (ActiveDep ⟨isa, some os⟩) (hostedInitOrder isa os) := by
  refine ⟨by refine Nodup.cons ?_ (Nodup.cons ?_ (Nodup.cons ?_ (Nodup.cons ?_ Nodup.nil))) <;> simp, ?_⟩
  intro u v hu _ hDep; rcases hDep with ⟨_, hvAct, hD⟩
  cases hD with
  | crossBe _ => cases hvAct; exact OccursBefore.there (OccursBefore.there (OccursBefore.here List.mem_cons_self))
  | crossOs _ => cases hvAct; exact OccursBefore.there (OccursBefore.here (by simp))
  | crossRt   => exact OccursBefore.here (by simp)
  | beRt _ => simp only [hostedInitOrder, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with h|h|h|h <;> cases h; exact OccursBefore.here (by simp)
  | osRt _ => simp only [hostedInitOrder, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with h|h|h|h <;> cases h; exact OccursBefore.here (by simp)
theorem hostedInitOrder_closed (isa : BackendIsa) (os : OsIntrinsic) :
    ClosedUnderDeps (ActiveDep ⟨isa, some os⟩) (hostedInitOrder isa os) := by
  intro u v _ hDep; rcases hDep with ⟨_, hvAct, hD⟩
  cases hD with | crossBe _ => cases hvAct; simp [hostedInitOrder] | crossOs _ => cases hvAct; simp [hostedInitOrder] | _ => simp [hostedInitOrder]
theorem hosted_target_lifecycle_safe (isa : BackendIsa) (os : OsIntrinsic) :
    IsSafeUnloadOrder (ActiveDep ⟨isa, some os⟩) (hostedUnloadOrder isa os) ∧
    ValidInitTrace (ActiveDep ⟨isa, some os⟩) (hostedInitOrder isa os) [] (hostedUnloadOrder isa os) ∧
    ValidUnloadTrace (ActiveDep ⟨isa, some os⟩) (hostedUnloadOrder isa os) (hostedUnloadOrder isa os) [] :=
  ⟨reverse_topo_is_safe_unload (hostedInitOrder_is_topo isa os),
   full_lifecycle_init_then_reverse_unload (hostedInitOrder_is_topo isa os) (hostedInitOrder_closed isa os)⟩
theorem bareMetalInitOrder_is_topo (isa : BackendIsa) :
    IsTopoInitOrder (ActiveDep ⟨isa, none⟩) (bareMetalInitOrder isa) := by
  refine ⟨by refine Nodup.cons ?_ (Nodup.cons ?_ (Nodup.cons ?_ Nodup.nil)) <;> simp, ?_⟩
  intro u v hu _ hDep; rcases hDep with ⟨_, hvAct, hD⟩
  cases hD with
  | crossBe _ => cases hvAct; exact OccursBefore.there (OccursBefore.here List.mem_cons_self)
  | crossOs _ => cases hvAct
  | crossRt   => exact OccursBefore.here (by simp)
  | beRt _ => simp only [bareMetalInitOrder, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with h|h|h <;> cases h; exact OccursBefore.here (by simp)
  | osRt _ => simp only [bareMetalInitOrder, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with h|h|h <;> cases h
theorem bareMetalInitOrder_closed (isa : BackendIsa) :
    ClosedUnderDeps (ActiveDep ⟨isa, none⟩) (bareMetalInitOrder isa) := by
  intro u v _ hDep; rcases hDep with ⟨_, hvAct, hD⟩
  cases hD with | crossBe _ => cases hvAct; simp [bareMetalInitOrder] | crossOs _ => cases hvAct | _ => simp [bareMetalInitOrder]
theorem bareMetal_target_lifecycle_safe (isa : BackendIsa) :
    IsSafeUnloadOrder (ActiveDep ⟨isa, none⟩) (bareMetalInitOrder isa).reverse ∧
    ValidInitTrace (ActiveDep ⟨isa, none⟩) (bareMetalInitOrder isa) [] (bareMetalInitOrder isa).reverse ∧
    ValidUnloadTrace (ActiveDep ⟨isa, none⟩) (bareMetalInitOrder isa).reverse (bareMetalInitOrder isa).reverse [] :=
  ⟨reverse_topo_is_safe_unload (bareMetalInitOrder_is_topo isa),
   full_lifecycle_init_then_reverse_unload (bareMetalInitOrder_is_topo isa) (bareMetalInitOrder_closed isa)⟩
theorem mem_allPlugins_os (os : OsIntrinsic) : .osLib os ∈ allPlugins := by cases os <;> decide
theorem mem_allPlugins_be (isa : BackendIsa) : .beLib isa ∈ allPlugins := by cases isa <;> decide
theorem mem_fullCatalog (n : PluginNode) : n ∈ fullCatalogInitOrder := by
  cases n with
  | rtContext => decide | zedcCross => decide
  | osLib os => cases os <;> decide | beLib isa => cases isa <;> decide
theorem fullCatalogInitOrder_is_topo : IsTopoInitOrder Dep fullCatalogInitOrder := by
  refine ⟨?_, ?_⟩
  · unfold fullCatalogInitOrder allPlugins
    repeat (first | exact Nodup.nil | refine Nodup.cons (by decide) ?_)
  · intro u v _ _ hD
    cases hD with
    | crossRt => exact occursBefore_append_right (by simp) List.mem_cons_self
    | osRt os => exact occursBefore_append_left (OccursBefore.here (mem_allPlugins_os os))
    | beRt isa => exact occursBefore_append_left (OccursBefore.here (mem_allPlugins_be isa))
    | crossOs os => exact occursBefore_append_right (List.mem_cons_of_mem _ (mem_allPlugins_os os)) List.mem_cons_self
    | crossBe isa => exact occursBefore_append_right (List.mem_cons_of_mem _ (mem_allPlugins_be isa)) List.mem_cons_self
theorem full_catalog_lifecycle_safe :
    IsSafeUnloadOrder Dep fullCatalogInitOrder.reverse ∧
    ValidInitTrace Dep fullCatalogInitOrder [] fullCatalogInitOrder.reverse ∧
    ValidUnloadTrace Dep fullCatalogInitOrder.reverse fullCatalogInitOrder.reverse [] :=
  ⟨reverse_topo_is_safe_unload fullCatalogInitOrder_is_topo,
   full_lifecycle_init_then_reverse_unload fullCatalogInitOrder_is_topo (fun _ v _ _ => mem_fullCatalog v)⟩

/-- `ZedRtContextV1` initializes strictly first and unloads strictly last. -/
theorem rtContext_first_in_last_out (isa : BackendIsa) (os : OsIntrinsic) (n : PluginNode)
    (hn : n ∈ hostedInitOrder isa os) (hne : n ≠ .rtContext) :
    OccursBefore .rtContext n (hostedInitOrder isa os) ∧
    OccursBefore n .rtContext (hostedUnloadOrder isa os) := by
  have h1 : OccursBefore .rtContext n (hostedInitOrder isa os) := by
    simp only [hostedInitOrder, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact OccursBefore.here (by simp)
    · exact OccursBefore.here (by simp)
    · exact OccursBefore.here (by simp)
  exact ⟨h1, occursBefore_reverse h1⟩

/-! ## Part 6: Negative-Control Counterexamples (Necessity of Preconditions) -/

/-- Counterexample 1: Adding a back-edge `rtContext -> beLib .x64` creates a cycle
    and makes any topological initialization order impossible. -/
inductive DepWithBackEdge : PluginNode → PluginNode → Prop where
  | base {u v : PluginNode} : Dep u v → DepWithBackEdge u v
  | rogueBackEdge : DepWithBackEdge .rtContext (.beLib .x64)
theorem neg_backEdge_creates_cycle : Reach DepWithBackEdge .rtContext .rtContext :=
  Reach.trans (Reach.step DepWithBackEdge.rogueBackEdge)
              (Reach.step (DepWithBackEdge.base (Dep.beRt .x64)))
theorem neg_backEdge_no_topo_order :
    ¬ ∃ ord : List PluginNode,
      .rtContext ∈ ord ∧ .beLib .x64 ∈ ord ∧ IsTopoInitOrder DepWithBackEdge ord := by
  rintro ⟨ord, hRt, hBe, hTopo⟩
  exact occursBefore_irrefl hTopo.1 (occursBefore_trans hTopo.1
    (hTopo.2 .rtContext (.beLib .x64) hRt hBe DepWithBackEdge.rogueBackEdge)
    (hTopo.2 (.beLib .x64) .rtContext hBe hRt (DepWithBackEdge.base (Dep.beRt .x64))))

/-- Counterexample 2: Initializing `libzed_be_x64` before `ZedRtContextV1` fails `CanLoad` & `IsTopoInitOrder`. -/
theorem neg_premature_plugin_init_fails :
    ¬ CanLoad Dep [] (.beLib .x64) ∧ ¬ IsTopoInitOrder Dep [.beLib .x64, .rtContext, .zedcCross] := by
  constructor
  · intro hLoad; exact List.not_mem_nil (hLoad.2 .rtContext (Dep.beRt .x64))
  · intro hTopo
    have hBef := hTopo.2 (.beLib .x64) .rtContext List.mem_cons_self (by simp) (Dep.beRt .x64)
    cases hBef with | there h => cases h with | here hm => simp at hm | there h2 => cases h2 with | there h3 => cases h3

/-- Counterexample 3: Unloading `ZedRtContextV1` while `libzed_be_x64` is live breaks `CanUnload` & `DepsSatisfied`. -/
theorem neg_premature_rtContext_unload_fails :
    ¬ CanUnload Dep [.beLib .x64, .rtContext] .rtContext ∧
    ¬ DepsSatisfied Dep (eraseNode .rtContext [.beLib .x64, .rtContext]) := by
  constructor
  · intro hUnload; exact hUnload.2 (.beLib .x64) List.mem_cons_self (Dep.beRt .x64)
  · intro hSat
    have hMem : PluginNode.rtContext ∈ eraseNode PluginNode.rtContext [PluginNode.beLib .x64, PluginNode.rtContext] :=
      hSat (.beLib .x64) .rtContext (by decide) (Dep.beRt .x64)
    simp [eraseNode] at hMem

/-- Counterexample 4: Reusing the init order (FIFO) as the unload order is NOT a safe unload order. -/
theorem neg_fifo_unload_order_unsafe :
    ¬ IsSafeUnloadOrder (ActiveDep ⟨.x64, some .linux⟩) (hostedInitOrder .x64 .linux) := by
  intro hSafe
  have hBef := hSafe.2 (.beLib .x64) .rtContext (by simp [hostedInitOrder])
    (by simp [hostedInitOrder]) ⟨rfl, trivial, Dep.beRt .x64⟩
  cases hBef with | there h1 => cases h1 with | there h2 => cases h2 with | here hm => simp at hm | there h3 => cases h3 with | there h4 => cases h4

end ZedVerify.W102ZabiDylibDagAcyclic
