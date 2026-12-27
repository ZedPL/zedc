/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Exact CFG Edge-Dominance (`rg_edge_dom_blk`) for SSA Branch-Guard Narrowing
  and Static Signed `IR_CMP` Folding
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/EdgeDominanceBranchGuardSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed`
      (`GK`, `Guard`, `push_s_pair`, `collect_guards`, `query_guard`,
       `eval_guarded_op`, `narrow_block_ops`, `optimize_branch_guards_fn`)
    - `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed`
      (`guard_dominates_blk` and short-circuit `&&` join-chain dominance)
    - `zed/selfhost/stage1_driver/ir_opt_arr_licm_ext.zed` (`rg_edge_dom_blk`) and
      `zed/selfhost/stage1_driver/ir_opt_licm_arr_dom.zed`
      (exact CFG edge-dominance and predecessor discipline)
    - `zed/backend/x64_full/ir_dom.zed`
      (`DomTree`, `ir_dom_dominates` Euler-tour `O(1)` dominance queries)
    - `zed/selfhost/stage1_driver/ir_opt_bigint_elim_facts.zed`
      (`BI_K[#safe] = 4611686018427387903`, `in_safe_i62`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Control-Flow Graph, Execution Paths, Reachability & Block Dominance
    Part 2 — Exact CFG Edge-Dominance (`EdgeDominates` & `rgEdgeDomBlk`)
    Part 3 — Safe-`i62` Interval Domain, Signed/Unsigned `IR_CMP` & Branch-Guard Extraction
    Part 4 — Static Signed `IR_CMP` Folding & Guarded Arithmetic Narrowing
    Part 5 — SSA IR Operational Semantics, Preservation, Progress & End-to-End Soundness
    Part 6 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Part 7 — Positive Control: Loop Header with Backedge & Executable Witnesses
    Part 8 — Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/EdgeDominanceBranchGuardSound.lean
-/

namespace ZedVerify.EdgeDominanceBranchGuardSound

/-! ============================================================================
    Part 1: Control-Flow Graph, Execution Paths, Reachability & Block Dominance
    ============================================================================ -/

/-- Basic block identifier in an `IrFunc` CFG. -/
abbrev BlockId := Nat

/-- SSA virtual register (instruction index) identifier. -/
abbrev VReg := Nat

/-- Finite directed Control-Flow Graph mirroring `IrFunc` block terminators. -/
structure Cfg where
  numBlocks : Nat
  entry     : BlockId
  succs     : BlockId → List BlockId

/-- Structural well-formedness of a finite CFG. -/
structure CfgWF (g : Cfg) : Prop where
  entry_lt : g.entry < g.numBlocks
  succs_lt : ∀ u v, u < g.numBlocks → v ∈ g.succs u → v < g.numBlocks

/-- Directed CFG edge relation `u → v`. -/
def CfgEdge (g : Cfg) (u v : BlockId) : Prop :=
  v ∈ g.succs u

/-- Computable list of predecessors of block `v` in `[0, g.numBlocks)`. -/
def preds (g : Cfg) (v : BlockId) : List BlockId :=
  (List.range g.numBlocks).filter (fun u => (g.succs u).contains v)

theorem mem_preds_iff (g : Cfg) (u v : BlockId) :
    u ∈ preds g v ↔ u < g.numBlocks ∧ CfgEdge g u v := by
  simp only [preds, List.mem_filter, List.mem_range, List.contains_eq_mem,
    decide_eq_true_eq, CfgEdge]

/-- Inductive CFG path `Path g u w p`: `p` is the non-empty sequence of blocks
    starting at `u` and ending at `w` following valid `CfgEdge` transitions. -/
inductive Path (g : Cfg) : BlockId → BlockId → List BlockId → Prop where
  | nil  (b : BlockId) : Path g b b [b]
  | cons {u v w : BlockId} {p : List BlockId}
      (hedge : CfgEdge g u v) (hrest : Path g v w p) :
      Path g u w (u :: p)

theorem Path.head_mem {g : Cfg} {u w : BlockId} {p : List BlockId}
    (hp : Path g u w p) : u ∈ p := by
  cases hp with
  | nil => exact List.mem_cons_self
  | cons _ _ => exact List.mem_cons_self

theorem Path.last_mem {g : Cfg} {u w : BlockId} {p : List BlockId}
    (hp : Path g u w p) : w ∈ p := by
  induction hp with
  | nil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Path.ne_nil {g : Cfg} {u w : BlockId} {p : List BlockId}
    (hp : Path g u w p) : p ≠ [] := by
  cases hp <;> simp

theorem Path.nodes_lt {g : Cfg} (hwf : CfgWF g) {u w : BlockId} {p : List BlockId}
    (hp : Path g u w p) (hu : u < g.numBlocks) : ∀ b ∈ p, b < g.numBlocks := by
  induction hp with
  | nil b =>
    intro x hx
    simp only [List.mem_singleton] at hx
    rw [hx]
    exact hu
  | cons hedge hrest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hu
    · exact ih (hwf.succs_lt _ _ hu hedge) x hmem

/-- Concatenate `Path g u v p1` and `Path g v w p2` (removing the duplicate join node `v`). -/
def pathJoin (p1 p2 : List BlockId) : List BlockId :=
  match p1 with
  | [] => p2
  | [_] => p2
  | a :: rest => a :: pathJoin rest p2

theorem Path.append {g : Cfg} {u v w : BlockId} {p1 p2 : List BlockId}
    (h1 : Path g u v p1) (h2 : Path g v w p2) :
    Path g u w (pathJoin p1 p2) := by
  induction h1 with
  | nil => exact h2
  | @cons a b c rest hedge hrest ih =>
    cases hrest with
    | nil =>
      exact Path.cons hedge h2
    | cons hedge2 hrest2 =>
      exact Path.cons hedge (ih h2)

theorem mem_pathJoin_iff {g : Cfg} {u v w : BlockId} {p1 p2 : List BlockId}
    (h1 : Path g u v p1) (h2 : Path g v w p2) (x : BlockId) :
    x ∈ pathJoin p1 p2 ↔ x ∈ p1 ∨ x ∈ p2 := by
  induction h1 with
  | nil b =>
    simp only [pathJoin, List.mem_singleton]
    constructor
    · intro hx; exact Or.inr hx
    · intro hx
      rcases hx with rfl | hx
      · exact h2.head_mem
      · exact hx
  | @cons a b c rest hedge hrest ih =>
    cases hrest with
    | nil =>
      simp only [pathJoin, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hx
        rcases hx with rfl | hx
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hx
      · intro hx
        rcases hx with (rfl | rfl) | hx
        · exact Or.inl rfl
        · exact Or.inr h2.head_mem
        · exact Or.inr hx
    | cons hedge2 hrest2 =>
      have hsub := ih h2
      simp only [pathJoin, List.mem_cons]
      constructor
      · intro hx
        rcases hx with rfl | hx
        · exact Or.inl (Or.inl rfl)
        · rcases hsub.mp hx with hmem | hmem
          · exact Or.inl (Or.inr (List.mem_cons.mp hmem))
          · exact Or.inr hmem
      · intro hx
        rcases hx with (rfl | hmem) | hmem
        · exact Or.inl rfl
        · exact Or.inr (hsub.mpr (Or.inl (List.mem_cons.mpr hmem)))
        · exact Or.inr (hsub.mpr (Or.inr hmem))

theorem Path.length_pos {g : Cfg} {u w : BlockId} {p : List BlockId}
    (hp : Path g u w p) : 0 < p.length := by
  cases hp <;> simp

/-- Constructive first-occurrence decomposition. -/
theorem Path.split_first_occ {g : Cfg} {u w x : BlockId} {p : List BlockId}
    (hp : Path g u w p) (hx : x ∈ p) :
    u = x ∨
    ∃ pred p1 p2,
      Path g u pred p1 ∧
      CfgEdge g pred x ∧
      Path g x w p2 ∧
      x ∉ p1 ∧
      p = p1 ++ p2 := by
  induction hp with
  | nil b =>
    simp only [List.mem_singleton] at hx
    exact Or.inl hx.symm
  | @cons a b c rest hedge hrest ih =>
    by_cases hax : a = x
    · exact Or.inl hax
    · have hxrest : x ∈ rest := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hax
        · exact h
      rcases ih hxrest with rfl | ⟨pred, p1, p2, hp1, hpe, hp2, hnotin, hpeq⟩
      · right
        refine ⟨a, [a], rest, Path.nil a, hedge, hrest, ?_, rfl⟩
        simp only [List.mem_singleton]
        exact fun h => hax h.symm
      · right
        refine ⟨pred, a :: p1, p2, Path.cons hedge hp1, hpe, hp2, ?_, ?_⟩
        · intro hmem
          rcases List.mem_cons.mp hmem with h | h
          · exact hax h.symm
          · exact hnotin h
        · simp [hpeq]

/-- Prefix extraction to any member `x ∈ p`. -/
theorem Path.prefix_to_mem {g : Cfg} {u w x : BlockId} {p : List BlockId}
    (hp : Path g u w p) (hx : x ∈ p) :
    ∃ p1, Path g u x p1 ∧ p1.length ≤ p.length ∧ (∀ y ∈ p1, y ∈ p) := by
  induction hp with
  | nil b =>
    simp only [List.mem_singleton] at hx
    rw [hx]
    exact ⟨[b], Path.nil b, Nat.le_refl _, fun _ hy => hy⟩
  | @cons a b c rest hedge hrest ih =>
    by_cases hax : a = x
    · subst hax
      refine ⟨[a], Path.nil a, by simp, ?_⟩
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact List.mem_cons_self
    · have hxrest : x ∈ rest := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hax
        · exact h
      rcases ih hxrest with ⟨p1, hp1, hlen, hsub⟩
      refine ⟨a :: p1, Path.cons hedge hp1, by simp; omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub y hmem)

/-- Reachability from `g.entry`. -/
def Reachable (g : Cfg) (b : BlockId) : Prop :=
  ∃ p, Path g g.entry b p

theorem Reachable.entry (g : Cfg) : Reachable g g.entry :=
  ⟨[g.entry], Path.nil g.entry⟩

theorem Reachable.step {g : Cfg} {u v : BlockId}
    (hu : Reachable g u) (hedge : CfgEdge g u v) : Reachable g v := by
  rcases hu with ⟨p, hp⟩
  exact ⟨pathJoin p [u, v], hp.append (Path.cons hedge (Path.nil v))⟩

/-- Semantic block dominance: `d` dominates `b` iff every path from `g.entry` to `b`
    contains `d`. -/
def Dominates (g : Cfg) (d b : BlockId) : Prop :=
  ∀ p, Path g g.entry b p → d ∈ p

theorem Dominates.refl (g : Cfg) (b : BlockId) : Dominates g b b :=
  fun _ hp => hp.last_mem

theorem Dominates.entry (g : Cfg) (b : BlockId) : Dominates g g.entry b :=
  fun _ hp => hp.head_mem

theorem Dominates.trans {g : Cfg} {a b c : BlockId}
    (hab : Dominates g a b) (hbc : Dominates g b c) : Dominates g a c := by
  intro p hp
  have hb : b ∈ p := hbc p hp
  rcases hp.prefix_to_mem hb with ⟨p1, hp1, _, hsub⟩
  exact hsub a (hab p1 hp1)

theorem Dominates.not_dom_exists_avoiding {g : Cfg} {d b : BlockId}
    (hnd : ¬ Dominates g d b) : ∃ p, Path g g.entry b p ∧ d ∉ p := by
  unfold Dominates at hnd
  exact Classical.byContradiction fun h =>
    hnd (fun p hp => Classical.byContradiction fun hnotin => h ⟨p, hp, hnotin⟩)

theorem Dominates.not_dom_of_avoiding_path {g : Cfg} {d b u : BlockId} {q : List BlockId}
    (hnd : ¬ Dominates g d b) (hq : Path g b u q) (havoid : d ∉ q) :
    ¬ Dominates g d u := by
  intro hdu
  rcases Dominates.not_dom_exists_avoiding hnd with ⟨p, hp, hdp⟩
  have hjoin : Path g g.entry u (pathJoin p q) := hp.append hq
  have hmem : d ∈ pathJoin p q := hdu (pathJoin p q) hjoin
  rcases (mem_pathJoin_iff hp hq d).mp hmem with hd1 | hd2
  · exact hdp hd1
  · exact havoid hd2

/-- Dominator tree Euler-tour representation matching `DomTree` in `ir_dom.zed`. -/
structure DomTree where
  tin  : BlockId → Nat
  tout : BlockId → Nat

/-- Exact `O(1)` Euler-tour dominance query matching `ir_dom_dominates` in `ir_dom.zed`. -/
def irDomDominates (dt : DomTree) (defB useB : BlockId) : Bool :=
  decide (dt.tin defB ≤ dt.tin useB) && decide (dt.tout useB ≤ dt.tout defB)

theorem irDomDominates_eq_true_iff (dt : DomTree) (defB useB : BlockId) :
    irDomDominates dt defB useB = true ↔
      dt.tin defB ≤ dt.tin useB ∧ dt.tout useB ≤ dt.tout defB := by
  simp [irDomDominates]

theorem irDomDominates_refl (dt : DomTree) (b : BlockId) :
    irDomDominates dt b b = true := by
  simp [irDomDominates]

theorem irDomDominates_trans (dt : DomTree) {a b c : BlockId}
    (hab : irDomDominates dt a b = true) (hbc : irDomDominates dt b c = true) :
    irDomDominates dt a c = true := by
  rw [irDomDominates_eq_true_iff] at hab hbc ⊢
  omega

/-- Soundness of a precomputed `DomTree`. -/
def DomTreeSound (g : Cfg) (dt : DomTree) : Prop :=
  ∀ d b, irDomDominates dt d b = true → Dominates g d b

/-- Exactness (soundness and completeness) of a precomputed `DomTree`. -/
def DomTreeExact (g : Cfg) (dt : DomTree) : Prop :=
  ∀ d b, irDomDominates dt d b = true ↔ Dominates g d b

theorem DomTreeExact.sound {g : Cfg} {dt : DomTree} (h : DomTreeExact g dt) :
    DomTreeSound g dt :=
  fun d b hdom => (h d b).mp hdom

/-! ============================================================================
    Part 2: Exact CFG Edge-Dominance (`EdgeDominates` & `rgEdgeDomBlk`)
    ============================================================================ -/

/-- `EdgeOnPath u v p` holds iff the directed edge `(u → v)` appears as two
    consecutive blocks in `p`. -/
def EdgeOnPath (u v : BlockId) : List BlockId → Prop
  | a :: b :: rest => (a = u ∧ b = v) ∨ EdgeOnPath u v (b :: rest)
  | _ => False

theorem EdgeOnPath.of_append_left {u v : BlockId} {p1 p2 : List BlockId}
    (h : EdgeOnPath u v p1) : EdgeOnPath u v (p1 ++ p2) := by
  induction p1 with
  | nil => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil => exact False.elim h
    | cons b tail =>
      simp only [List.cons_append, EdgeOnPath] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | htail
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (ih htail)

theorem EdgeOnPath.of_append_right {u v : BlockId} {p1 p2 : List BlockId}
    (h : EdgeOnPath u v p2) : EdgeOnPath u v (p1 ++ p2) := by
  induction p1 with
  | nil => exact h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases p2 with
      | nil => exact False.elim h
      | cons b tail => exact Or.inr h
    | cons b tail =>
      exact Or.inr ih

theorem EdgeOnPath.of_boundary {g : Cfg} {u pred dst w : BlockId} {p1 p2 : List BlockId}
    (hp1 : Path g u pred p1) (hp2 : Path g dst w p2) :
    EdgeOnPath pred dst (p1 ++ p2) := by
  induction hp1 with
  | nil b =>
    cases hp2 with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons _ _ => exact Or.inl ⟨rfl, rfl⟩
  | @cons a b c rest hedge hrest ih =>
    cases rest with
    | nil => exact False.elim (hrest.ne_nil rfl)
    | cons d tail =>
      simp only [List.cons_append, EdgeOnPath]
      exact Or.inr ih

/-- Semantic CFG edge-dominance: edge `(srcB → dstB)` dominates `targetB` iff every
    CFG path from `g.entry` to `targetB` traverses the directed edge `srcB → dstB`. -/
def EdgeDominates (g : Cfg) (srcB dstB targetB : BlockId) : Prop :=
  ∀ p, Path g g.entry targetB p → EdgeOnPath srcB dstB p

/-- Computable backedge-aware predecessor check: every CFG predecessor `p` of `dstB`
    is either `srcB` itself or a backedge predecessor dominated by `dstB`. -/
def allNonBackedgePredsEq (g : Cfg) (dt : DomTree) (srcB dstB : BlockId) : Bool :=
  (preds g dstB).all (fun p => decide (p = srcB) || irDomDominates dt dstB p)

theorem allNonBackedgePredsEq_eq_true_iff (g : Cfg) (dt : DomTree) (srcB dstB : BlockId) :
    allNonBackedgePredsEq g dt srcB dstB = true ↔
      ∀ p, p < g.numBlocks → CfgEdge g p dstB →
        p = srcB ∨ irDomDominates dt dstB p = true := by
  simp only [allNonBackedgePredsEq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, mem_preds_iff]
  constructor
  · intro h p hlt hedge
    exact h p ⟨hlt, hedge⟩
  · intro h p ⟨hlt, hedge⟩
    exact h p hlt hedge

/-- Exact CFG edge-dominance predicate `rg_edge_dom_blk(src_b, dst_b, target_b)`. -/
def rgEdgeDomBlk (g : Cfg) (dt : DomTree) (srcB dstB targetB : BlockId) : Bool :=
  decide (dstB ≠ g.entry) &&
  irDomDominates dt dstB targetB &&
  allNonBackedgePredsEq g dt srcB dstB

theorem rgEdgeDomBlk_eq_true_iff (g : Cfg) (dt : DomTree) (srcB dstB targetB : BlockId) :
    rgEdgeDomBlk g dt srcB dstB targetB = true ↔
      dstB ≠ g.entry ∧
      irDomDominates dt dstB targetB = true ∧
      allNonBackedgePredsEq g dt srcB dstB = true := by
  simp [rgEdgeDomBlk, Bool.and_assoc]

theorem rgEdgeDomBlk_trans {g : Cfg} {dt : DomTree} {srcB dstB midB targetB : BlockId}
    (h1 : rgEdgeDomBlk g dt srcB dstB midB = true)
    (h2 : irDomDominates dt midB targetB = true) :
    rgEdgeDomBlk g dt srcB dstB targetB = true := by
  rw [rgEdgeDomBlk_eq_true_iff] at h1 ⊢
  exact ⟨h1.1, irDomDominates_trans dt h1.2.1 h2, h1.2.2⟩

/-- Core Soundness Theorem for `rg_edge_dom_blk`. -/
theorem rgEdgeDomBlk_sound {g : Cfg} {dt : DomTree}
    (hwf : CfgWF g) (hdt : DomTreeSound g dt)
    {srcB dstB targetB : BlockId}
    (hrg : rgEdgeDomBlk g dt srcB dstB targetB = true) :
    EdgeDominates g srcB dstB targetB := by
  rw [rgEdgeDomBlk_eq_true_iff] at hrg
  rcases hrg with ⟨hneEntry, hdomTgt, hallPreds⟩
  rw [allNonBackedgePredsEq_eq_true_iff] at hallPreds
  have hdomSem : Dominates g dstB targetB := hdt dstB targetB hdomTgt
  intro p hp
  have hdstMem : dstB ∈ p := hdomSem p hp
  rcases hp.split_first_occ hdstMem with hEq | ⟨pred, p1, p2, hp1, hpe, hp2, hnotin, hpeq⟩
  · exact absurd hEq.symm hneEntry
  · have hpredLt : pred < g.numBlocks := hp1.nodes_lt hwf hwf.entry_lt pred hp1.last_mem
    rcases hallPreds pred hpredLt hpe with rfl | hdomPred
    · rw [hpeq]
      exact EdgeOnPath.of_boundary hp1 hp2
    · have hdstInP1 : dstB ∈ p1 := hdt dstB pred hdomPred p1 hp1
      exact absurd hdstInP1 hnotin

theorem rgEdgeDomBlk_implies_not_dom_dst_src {g : Cfg} {dt : DomTree}
    (hwf : CfgWF g) (hdt : DomTreeSound g dt)
    {srcB dstB targetB : BlockId}
    (hrg : rgEdgeDomBlk g dt srcB dstB targetB = true)
    (hreach : Reachable g targetB) :
    CfgEdge g srcB dstB ∧ ¬ Dominates g dstB srcB := by
  rw [rgEdgeDomBlk_eq_true_iff] at hrg
  rcases hrg with ⟨hneEntry, hdomTgt, hallPreds⟩
  rw [allNonBackedgePredsEq_eq_true_iff] at hallPreds
  rcases hreach with ⟨p, hp⟩
  have hdstMem : dstB ∈ p := hdt dstB targetB hdomTgt p hp
  rcases hp.split_first_occ hdstMem with hEq | ⟨pred, p1, p2, hp1, hpe, _, hnotin, _⟩
  · exact absurd hEq.symm hneEntry
  · have hpredLt : pred < g.numBlocks := hp1.nodes_lt hwf hwf.entry_lt pred hp1.last_mem
    rcases hallPreds pred hpredLt hpe with rfl | hdomPred
    · refine ⟨hpe, ?_⟩
      intro hdomSrc
      exact hnotin (hdomSrc p1 hp1)
    · exact absurd (hdt dstB pred hdomPred p1 hp1) hnotin

/-- Post-Definition Edge Dominance Theorem (handles arbitrary outer loops & redefinitions). -/
theorem rgEdgeDomBlk_post_def_sound {g : Cfg} {dt : DomTree}
    (hwf : CfgWF g) (hdt : DomTreeSound g dt)
    {srcB dstB targetB defB : BlockId}
    (hrg : rgEdgeDomBlk g dt srcB dstB targetB = true)
    (hreach : Reachable g targetB)
    (hdefDomSrc : Dominates g defB srcB) :
    ¬ Dominates g dstB defB ∧
    ∀ q, Path g defB targetB q → EdgeOnPath srcB dstB q := by
  have ⟨_, hnotDomSrc⟩ := rgEdgeDomBlk_implies_not_dom_dst_src hwf hdt hrg hreach
  have hnotDomDef : ¬ Dominates g dstB defB := fun hdomDef =>
    hnotDomSrc (Dominates.trans hdomDef hdefDomSrc)
  refine ⟨hnotDomDef, ?_⟩
  rw [rgEdgeDomBlk_eq_true_iff] at hrg
  rcases hrg with ⟨_, hdomTgt, hallPreds⟩
  rw [allNonBackedgePredsEq_eq_true_iff] at hallPreds
  intro q hq
  have hdstInQ : dstB ∈ q :=
    Classical.byContradiction fun hnotinQ =>
      (Dominates.not_dom_of_avoiding_path hnotDomDef hq hnotinQ) (hdt dstB targetB hdomTgt)
  rcases hq.split_first_occ hdstInQ with hEq | ⟨pred, q1, q2, hq1, hpe, hq2, hnotin, hqeq⟩
  · subst hEq
    exact absurd (Dominates.refl g defB) hnotDomDef
  · have hdefLt : defB < g.numBlocks := by
      rcases Dominates.not_dom_exists_avoiding hnotDomDef with ⟨pDef, hpDef, _⟩
      exact hpDef.nodes_lt hwf hwf.entry_lt defB hpDef.last_mem
    have hpredLt : pred < g.numBlocks := hq1.nodes_lt hwf hdefLt pred hq1.last_mem
    rcases hallPreds pred hpredLt hpe with rfl | hdomPred
    · rw [hqeq]
      exact EdgeOnPath.of_boundary hq1 hq2
    · have hnotDomPred : ¬ Dominates g dstB pred :=
        Dominates.not_dom_of_avoiding_path hnotDomDef hq1 hnotin
      exact absurd (hdt dstB pred hdomPred) hnotDomPred

/-- Short-circuit `&&` join-chain witness hardened with exact `rgEdgeDomBlk`. -/
structure AndJoinWitness (g : Cfg) (dt : DomTree) (curSrc curDst nextSrc nextDst : BlockId) : Prop where
  join_neq_entry : nextSrc ≠ g.entry
  non_dom_preds_false :
    ∀ p, p < g.numBlocks → CfgEdge g p nextSrc →
      irDomDominates dt curDst p = true ∨ p ≠ nextSrc
  edge_dom_next :
    rgEdgeDomBlk g dt nextSrc nextDst nextDst = true

theorem and_join_edge_dom_chain {g : Cfg} {dt : DomTree}
    (hwf : CfgWF g) (hdt : DomTreeSound g dt)
    {curSrc curDst nextSrc nextDst targetB : BlockId}
    (hcurEdge : rgEdgeDomBlk g dt curSrc curDst curDst = true)
    (hnextEdge : rgEdgeDomBlk g dt nextSrc nextDst targetB = true)
    (hjoinReachViaCur : ∀ p, Path g g.entry nextSrc p → curDst ∈ p) :
    EdgeDominates g curSrc curDst targetB := by
  intro p hp
  have hnextDom : EdgeDominates g nextSrc nextDst targetB :=
    rgEdgeDomBlk_sound hwf hdt hnextEdge
  have hnextMem : nextSrc ∈ p := by
    have hnextOn := hnextDom p hp
    clear hnextDom hcurEdge hnextEdge hjoinReachViaCur hp
    induction p with
    | nil => exact False.elim hnextOn
    | cons a rest ih =>
      cases rest with
      | nil => exact False.elim hnextOn
      | cons b tail =>
        rcases hnextOn with ⟨rfl, _⟩ | htail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih htail)
  rcases hp.split_first_occ (by
    rcases hp.prefix_to_mem hnextMem with ⟨p1', hp1', _, hsub'⟩
    exact hsub' curDst (hjoinReachViaCur p1' hp1')) with hEq | ⟨pred, q1, q2, hq1, hpe, hq2, hnotin, hqeq⟩
  · rw [rgEdgeDomBlk_eq_true_iff] at hcurEdge
    exact absurd hEq.symm hcurEdge.1
  · rw [rgEdgeDomBlk_eq_true_iff] at hcurEdge
    rw [allNonBackedgePredsEq_eq_true_iff] at hcurEdge
    have hpredLt : pred < g.numBlocks := hq1.nodes_lt hwf hwf.entry_lt pred hq1.last_mem
    rcases hcurEdge.2.2 pred hpredLt hpe with rfl | hdomPred
    · rw [hqeq]
      exact EdgeOnPath.of_boundary hq1 hq2
    · exact absurd (hdt curDst pred hdomPred q1 hq1) hnotin

/-! ============================================================================
    Part 3: Safe-`i62` Interval Domain, Signed/Unsigned `IR_CMP` & Branch-Guard Extraction
    ============================================================================ -/

/-- Exact `BI_K[#safe] = 2^62 - 1` constant from `ir_opt_bigint_elim_facts.zed`. -/
def SAFE_I62_MAX : Int := 4611686018427387903

/-- Safe `i62` interval check matching `in_safe_i62(lo, hi)`. -/
def inSafeI62 (lo hi : Int) : Bool :=
  decide (lo ≤ hi) && decide (-SAFE_I62_MAX ≤ lo) && decide (hi ≤ SAFE_I62_MAX)

theorem inSafeI62_eq_true_iff (lo hi : Int) :
    inSafeI62 lo hi = true ↔ lo ≤ hi ∧ -SAFE_I62_MAX ≤ lo ∧ hi ≤ SAFE_I62_MAX := by
  simp [inSafeI62, Bool.and_assoc]

/-- Concrete integer fits in unboxed safe `i62`. -/
def valInSafeI62 (x : Int) : Prop :=
  -SAFE_I62_MAX ≤ x ∧ x ≤ SAFE_I62_MAX

theorem valInSafeI62_of_interval {lo hi x : Int}
    (hsafe : inSafeI62 lo hi = true) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    valInSafeI62 x := by
  rw [inSafeI62_eq_true_iff] at hsafe
  exact ⟨Int.le_trans hsafe.2.1 hlo, Int.le_trans hhi hsafe.2.2⟩

/-- Abstract integer interval matching `(known, lo, hi)` in `FullRange` / `RangeState`. -/
structure Interval where
  known : Bool
  lo    : Int
  hi    : Int
  deriving DecidableEq, Repr

def Interval.top : Interval :=
  { known := false, lo := -SAFE_I62_MAX, hi := SAFE_I62_MAX }

def Interval.inRange (iv : Interval) (x : Int) : Prop :=
  iv.known = true → iv.lo ≤ x ∧ x ≤ iv.hi

theorem Interval.top_inRange (x : Int) : Interval.top.inRange x := by
  intro h
  simp [Interval.top] at h

abbrev RangeEnv := VReg → Interval
abbrev ValEnv := VReg → Int

def RangeEnvSound (fr : RangeEnv) (env : ValEnv) : Prop :=
  ∀ v, (fr v).inRange (env v)

/-- Comparison condition codes matching `inst.{CC}`. -/
inductive CmpOp where
  | lt  : CmpOp
  | le  : CmpOp
  | gt  : CmpOp
  | ge  : CmpOp
  | eq  : CmpOp
  | ne  : CmpOp
  | ult : CmpOp
  | ule : CmpOp
  | ugt : CmpOp
  | uge : CmpOp
  deriving DecidableEq, Repr

def toU64 (x : Int) : Int :=
  if x < 0 then x + 18446744073709551616 else x

theorem toU64_nonneg {x : Int} (hx : 0 ≤ x) : toU64 x = x := by
  unfold toU64
  have h : ¬ (x < 0) := by omega
  simp [h]

theorem toU64_lt_iff_nonneg {a b : Int}
    (hb0 : 0 ≤ b) (hbHi : b ≤ SAFE_I62_MAX) (haMin : -9223372036854775808 ≤ a) :
    toU64 a < toU64 b ↔ 0 ≤ a ∧ a < b := by
  rw [toU64_nonneg hb0]
  unfold toU64 SAFE_I62_MAX at *
  split <;> omega

theorem toU64_le_iff_nonneg {a b : Int}
    (hb0 : 0 ≤ b) (hbHi : b ≤ SAFE_I62_MAX) (haMin : -9223372036854775808 ≤ a) :
    toU64 a ≤ toU64 b ↔ 0 ≤ a ∧ a ≤ b := by
  rw [toU64_nonneg hb0]
  unfold toU64 SAFE_I62_MAX at *
  split <;> omega

def evalCmp (cc : CmpOp) (a b : Int) : Bool :=
  match cc with
  | .lt  => decide (a < b)
  | .le  => decide (a ≤ b)
  | .gt  => decide (a > b)
  | .ge  => decide (a ≥ b)
  | .eq  => decide (a = b)
  | .ne  => decide (a ≠ b)
  | .ult => decide (toU64 a < toU64 b)
  | .ule => decide (toU64 a ≤ toU64 b)
  | .ugt => decide (toU64 a > toU64 b)
  | .uge => decide (toU64 a ≥ toU64 b)

def negateCmp (cc : CmpOp) : CmpOp :=
  match cc with
  | .lt  => .ge
  | .le  => .gt
  | .gt  => .le
  | .ge  => .lt
  | .eq  => .ne
  | .ne  => .eq
  | .ult => .uge
  | .ule => .ugt
  | .ugt => .ule
  | .uge => .ult

theorem evalCmp_negate (cc : CmpOp) (a b : Int) :
    evalCmp (negateCmp cc) a b = !evalCmp cc a b := by
  cases cc <;> simp only [negateCmp, evalCmp]
  · by_cases h : a < b <;> simp [h] <;> omega
  · by_cases h : a ≤ b <;> simp [h] <;> omega
  · by_cases h : a > b <;> simp [h] <;> omega
  · by_cases h : a ≥ b <;> simp [h] <;> omega
  · by_cases h : a = b <;> simp [h]
  · by_cases h : a = b <;> simp [h]
  · by_cases h : toU64 a < toU64 b <;> simp [h] <;> omega
  · by_cases h : toU64 a ≤ toU64 b <;> simp [h] <;> omega
  · by_cases h : toU64 a > toU64 b <;> simp [h] <;> omega
  · by_cases h : toU64 a ≥ toU64 b <;> simp [h] <;> omega

def valInI64 (x : Int) : Prop :=
  -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807

inductive GuardKind where
  | uBound : GuardKind
  | sLo    : GuardKind
  | sHi    : GuardKind
  deriving DecidableEq, Repr

structure BranchGuard where
  v    : VReg
  kind : GuardKind
  bnd  : Int
  srcB : BlockId
  dstB : BlockId
  altB : BlockId
  deriving DecidableEq, Repr

def guardHolds (g : BranchGuard) (x : Int) : Prop :=
  match g.kind with
  | .uBound => 0 ≤ x ∧ x ≤ g.bnd
  | .sLo    => g.bnd ≤ x
  | .sHi    => x ≤ g.bnd

def pushSPair (v : VReg) (k1 : GuardKind) (b1 : Int) (k2 : GuardKind) (b2 : Int)
    (hb tb fb : BlockId) : List BranchGuard :=
  [ { v := v, kind := k1, bnd := b1, srcB := hb, dstB := tb, altB := fb },
    { v := v, kind := k2, bnd := b2, srcB := hb, dstB := fb, altB := tb } ]

def extractGuardsFromCmp (fr : RangeEnv) (ca cb : VReg) (cc : CmpOp)
    (hb tb fb : BlockId) : List BranchGuard :=
  let ia := fr ca
  let ib := fr cb
  if (cc == .ult || cc == .ule) && ib.known && decide (0 ≤ ib.lo) && decide (ib.hi ≤ SAFE_I62_MAX) then
    let bnd := if cc == .ult && decide (0 < ib.hi) then ib.hi - 1 else ib.hi
    [ { v := ca, kind := .uBound, bnd := bnd, srcB := hb, dstB := tb, altB := fb } ]
  else if (cc == .ugt || cc == .uge) && ia.known && decide (0 ≤ ia.lo) && decide (ia.hi ≤ SAFE_I62_MAX) then
    let bnd := if cc == .ugt && decide (0 < ia.hi) then ia.hi - 1 else ia.hi
    [ { v := cb, kind := .uBound, bnd := bnd, srcB := hb, dstB := tb, altB := fb } ]
  else if ib.known && (cc == .lt || cc == .le) then
    let b1 := if cc == .lt then ib.hi - 1 else ib.hi
    let b2 := if cc == .lt then ib.lo else ib.lo + 1
    pushSPair ca .sHi b1 .sLo b2 hb tb fb
  else if ib.known && (cc == .gt || cc == .ge) then
    let b1 := if cc == .gt then ib.lo + 1 else ib.lo
    let b2 := if cc == .gt then ib.hi else ib.hi - 1
    pushSPair ca .sLo b1 .sHi b2 hb tb fb
  else if ia.known && (cc == .lt || cc == .le) then
    let b1 := if cc == .lt then ia.lo + 1 else ia.lo
    let b2 := if cc == .lt then ia.hi else ia.hi - 1
    pushSPair cb .sLo b1 .sHi b2 hb tb fb
  else if ia.known && (cc == .gt || cc == .ge) then
    let b1 := if cc == .gt then ia.hi - 1 else ia.hi
    let b2 := if cc == .gt then ia.lo else ia.lo + 1
    pushSPair cb .sHi b1 .sLo b2 hb tb fb
  else
    []

theorem extractGuardsFromCmp_edges (fr : RangeEnv) (ca cb : VReg) (cc : CmpOp)
    (hb tb fb : BlockId) (g : BranchGuard)
    (hmem : g ∈ extractGuardsFromCmp fr ca cb cc hb tb fb) :
    g.srcB = hb ∧ ((g.dstB = tb ∧ g.altB = fb) ∨ (g.dstB = fb ∧ g.altB = tb)) ∧
    (g.v = ca ∨ g.v = cb) := by
  dsimp only [extractGuardsFromCmp] at hmem
  split at hmem
  · simp only [List.mem_singleton] at hmem; subst hmem; simp
  · split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; simp
    · split at hmem
      · simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp
      · split at hmem
        · simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> simp
        · split at hmem
          · simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> simp
          · split at hmem
            · simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> simp
            · simp at hmem

theorem extractGuardsFromCmp_true_sound {fr : RangeEnv} {env : ValEnv}
    (hfr : RangeEnvSound fr env)
    {ca cb : VReg} {cc : CmpOp} {hb tb fb : BlockId}
    (hne : tb ≠ fb)
    (hi64a : valInI64 (env ca)) (hi64b : valInI64 (env cb))
    (hcmp : evalCmp cc (env ca) (env cb) = true)
    {g : BranchGuard}
    (hmem : g ∈ extractGuardsFromCmp fr ca cb cc hb tb fb)
    (hdst : g.dstB = tb) :
    guardHolds g (env g.v) := by
  dsimp only [extractGuardsFromCmp] at hmem
  split at hmem
  · rename_i hc1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
    rcases hc1 with ⟨⟨⟨hcc, hkb⟩, hlb0⟩, hhbSafe⟩
    simp only [List.mem_singleton] at hmem
    subst hmem
    have ⟨hloB, hhiB⟩ := hfr cb hkb
    have hb0 : 0 ≤ env cb := Int.le_trans hlb0 hloB
    have hbHi : env cb ≤ SAFE_I62_MAX := Int.le_trans hhiB hhbSafe
    rcases hcc with rfl | rfl
    · simp only [evalCmp, decide_eq_true_eq] at hcmp
      have ⟨ha0, halt⟩ := (toU64_lt_iff_nonneg hb0 hbHi hi64a.1).mp hcmp
      unfold guardHolds
      simp only []
      split <;> omega
    · simp only [evalCmp, decide_eq_true_eq] at hcmp
      have ⟨ha0, hale⟩ := (toU64_le_iff_nonneg hb0 hbHi hi64a.1).mp hcmp
      unfold guardHolds
      have hneC : (CmpOp.ule == CmpOp.ult) = false := rfl
      simp only [hneC, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      omega
  · split at hmem
    · rename_i hc2
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      rcases hc2 with ⟨⟨⟨hcc, hka⟩, hla0⟩, hhaSafe⟩
      simp only [List.mem_singleton] at hmem
      subst hmem
      have ⟨hloA, hhiA⟩ := hfr ca hka
      have ha0 : 0 ≤ env ca := Int.le_trans hla0 hloA
      have haHi : env ca ≤ SAFE_I62_MAX := Int.le_trans hhiA hhaSafe
      rcases hcc with rfl | rfl
      · simp only [evalCmp, decide_eq_true_eq] at hcmp
        have hlt : toU64 (env cb) < toU64 (env ca) := hcmp
        have ⟨hb0, hblt⟩ := (toU64_lt_iff_nonneg ha0 haHi hi64b.1).mp hlt
        unfold guardHolds
        simp only []
        split <;> omega
      · simp only [evalCmp, decide_eq_true_eq] at hcmp
        have hle : toU64 (env cb) ≤ toU64 (env ca) := hcmp
        have ⟨hb0, hble⟩ := (toU64_le_iff_nonneg ha0 haHi hi64b.1).mp hle
        unfold guardHolds
        have hneC : (CmpOp.uge == CmpOp.ugt) = false := rfl
        simp only [hneC, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        omega
    · split at hmem
      · rename_i hc3
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc3
        rcases hc3 with ⟨hkb, hcc⟩
        simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · have ⟨_, hhiB⟩ := hfr cb hkb
          rcases hcc with rfl | rfl <;>
            (simp only [evalCmp, decide_eq_true_eq] at hcmp; unfold guardHolds; simp; omega)
        · exact absurd hdst.symm hne
      · split at hmem
        · rename_i hc4
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc4
          rcases hc4 with ⟨hkb, hcc⟩
          simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · have ⟨hloB, _⟩ := hfr cb hkb
            rcases hcc with rfl | rfl <;>
              (simp only [evalCmp, decide_eq_true_eq] at hcmp; unfold guardHolds; simp; omega)
          · exact absurd hdst.symm hne
        · split at hmem
          · rename_i hc5
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc5
            rcases hc5 with ⟨hka, hcc⟩
            simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · have ⟨hloA, _⟩ := hfr ca hka
              rcases hcc with rfl | rfl <;>
                (simp only [evalCmp, decide_eq_true_eq] at hcmp; unfold guardHolds; simp; omega)
            · exact absurd hdst.symm hne
          · split at hmem
            · rename_i hc6
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc6
              rcases hc6 with ⟨hka, hcc⟩
              simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · have ⟨_, hhiA⟩ := hfr ca hka
                rcases hcc with rfl | rfl <;>
                  (simp only [evalCmp, decide_eq_true_eq] at hcmp; unfold guardHolds; simp; omega)
              · exact absurd hdst.symm hne
            · simp at hmem

theorem extractGuardsFromCmp_false_sound {fr : RangeEnv} {env : ValEnv}
    (hfr : RangeEnvSound fr env)
    {ca cb : VReg} {cc : CmpOp} {hb tb fb : BlockId}
    (hne : tb ≠ fb)
    (hcmp : evalCmp cc (env ca) (env cb) = false)
    {g : BranchGuard}
    (hmem : g ∈ extractGuardsFromCmp fr ca cb cc hb tb fb)
    (hdst : g.dstB = fb) :
    guardHolds g (env g.v) := by
  dsimp only [extractGuardsFromCmp] at hmem
  split at hmem
  · simp only [List.mem_singleton] at hmem; subst hmem; exact absurd hdst hne
  · split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; exact absurd hdst hne
    · split at hmem
      · rename_i hc3
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc3
        rcases hc3 with ⟨hkb, hcc⟩
        simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact absurd hdst hne
        · have ⟨hloB, _⟩ := hfr cb hkb
          rcases hcc with rfl | rfl <;>
            (simp only [evalCmp, decide_eq_false_iff_not] at hcmp; unfold guardHolds; simp; omega)
      · split at hmem
        · rename_i hc4
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc4
          rcases hc4 with ⟨hkb, hcc⟩
          simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact absurd hdst hne
          · have ⟨_, hhiB⟩ := hfr cb hkb
            rcases hcc with rfl | rfl <;>
              (simp only [evalCmp, decide_eq_false_iff_not] at hcmp; unfold guardHolds; simp; omega)
        · split at hmem
          · rename_i hc5
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc5
            rcases hc5 with ⟨hka, hcc⟩
            simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · exact absurd hdst hne
            · have ⟨_, hhiA⟩ := hfr ca hka
              rcases hcc with rfl | rfl <;>
                (simp only [evalCmp, decide_eq_false_iff_not] at hcmp; unfold guardHolds; simp; omega)
          · split at hmem
            · rename_i hc6
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc6
              rcases hc6 with ⟨hka, hcc⟩
              simp only [pushSPair, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · exact absurd hdst hne
              · have ⟨hloA, _⟩ := hfr ca hka
                rcases hcc with rfl | rfl <;>
                  (simp only [evalCmp, decide_eq_false_iff_not] at hcmp; unfold guardHolds; simp; omega)
            · simp at hmem

structure GuardAcc where
  hlo : Bool
  hhi : Bool
  lo  : Int
  hi  : Int
  deriving DecidableEq, Repr

def GuardAcc.sound (acc : GuardAcc) (x : Int) : Prop :=
  (acc.hlo = true → acc.lo ≤ x) ∧ (acc.hhi = true → x ≤ acc.hi)

def applyGuardToAcc (cfg : Cfg) (dt : DomTree) (targetB : BlockId) (v : VReg)
    (acc : GuardAcc) (g : BranchGuard) : GuardAcc :=
  if g.v == v && decide (g.dstB ≠ g.altB) && rgEdgeDomBlk cfg dt g.srcB g.dstB targetB then
    match g.kind with
    | .uBound =>
      { hlo := true
        hhi := true
        lo  := if acc.hlo then max acc.lo 0 else 0
        hi  := if acc.hhi then min acc.hi g.bnd else g.bnd }
    | .sLo =>
      { acc with
        hlo := true
        lo  := if acc.hlo then max acc.lo g.bnd else g.bnd }
    | .sHi =>
      { acc with
        hhi := true
        hi  := if acc.hhi then min acc.hi g.bnd else g.bnd }
  else
    acc

theorem applyGuardToAcc_sound {cfg : Cfg} {dt : DomTree} {targetB : BlockId} {v : VReg}
    {acc : GuardAcc} {g : BranchGuard} {x : Int}
    (hacc : acc.sound x)
    (hguard : g.v = v → g.dstB ≠ g.altB → rgEdgeDomBlk cfg dt g.srcB g.dstB targetB = true → guardHolds g x) :
    (applyGuardToAcc cfg dt targetB v acc g).sound x := by
  unfold applyGuardToAcc
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hv, hne⟩, hrg⟩
    have hgh := hguard hv hne hrg
    cases hk : g.kind with
    | uBound =>
      unfold guardHolds at hgh
      rw [hk] at hgh
      simp only [GuardAcc.sound]
      constructor
      · intro _
        cases hlo : acc.hlo
        · simp; exact hgh.1
        · simp; exact Int.max_le.mpr ⟨hacc.1 hlo, hgh.1⟩
      · intro _
        cases hhi : acc.hhi
        · simp; exact hgh.2
        · simp; exact Int.le_min.mpr ⟨hacc.2 hhi, hgh.2⟩
    | sLo =>
      unfold guardHolds at hgh
      rw [hk] at hgh
      simp only [GuardAcc.sound]
      constructor
      · intro _
        cases hlo : acc.hlo
        · simp; exact hgh
        · simp; exact Int.max_le.mpr ⟨hacc.1 hlo, hgh⟩
      · exact hacc.2
    | sHi =>
      unfold guardHolds at hgh
      rw [hk] at hgh
      simp only [GuardAcc.sound]
      constructor
      · exact hacc.1
      · intro _
        cases hhi : acc.hhi
        · simp; exact hgh
        · simp; exact Int.le_min.mpr ⟨hacc.2 hhi, hgh⟩
  · exact hacc

def queryGuard (cfg : Cfg) (dt : DomTree) (fr : RangeEnv) (gs : List BranchGuard)
    (targetB : BlockId) (v : VReg) : Interval :=
  let iv0 := fr v
  let acc0 : GuardAcc :=
    { hlo := iv0.known
      hhi := iv0.known
      lo  := if iv0.known then iv0.lo else -SAFE_I62_MAX
      hi  := if iv0.known then iv0.hi else SAFE_I62_MAX }
  let accF := gs.foldl (applyGuardToAcc cfg dt targetB v) acc0
  if accF.hlo && accF.hhi && inSafeI62 accF.lo accF.hi then
    { known := true, lo := accF.lo, hi := accF.hi }
  else
    iv0

theorem queryGuard_sound {cfg : Cfg} {dt : DomTree} {fr : RangeEnv} {gs : List BranchGuard}
    {targetB : BlockId} {v : VReg} {env : ValEnv}
    (hfr : RangeEnvSound fr env)
    (hgs : ∀ g ∈ gs, g.dstB ≠ g.altB → rgEdgeDomBlk cfg dt g.srcB g.dstB targetB = true →
      guardHolds g (env g.v)) :
    (queryGuard cfg dt fr gs targetB v).inRange (env v) := by
  dsimp only [queryGuard]
  let acc0 : GuardAcc :=
    { hlo := (fr v).known, hhi := (fr v).known,
      lo := if (fr v).known then (fr v).lo else -SAFE_I62_MAX,
      hi := if (fr v).known then (fr v).hi else SAFE_I62_MAX }
  have hacc0 : acc0.sound (env v) := by
    constructor <;> intro hk
    · dsimp only [acc0] at hk ⊢; simp only [hk, ↓reduceIte]; exact (hfr v hk).1
    · dsimp only [acc0] at hk ⊢; simp only [hk, ↓reduceIte]; exact (hfr v hk).2
  have hfold : ∀ (l : List BranchGuard) (acc : GuardAcc),
      acc.sound (env v) →
      (∀ g ∈ l, g.dstB ≠ g.altB → rgEdgeDomBlk cfg dt g.srcB g.dstB targetB = true →
        guardHolds g (env g.v)) →
      (l.foldl (applyGuardToAcc cfg dt targetB v) acc).sound (env v) := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons g rest ih =>
      intro acc hacc hall
      simp only [List.foldl_cons]
      apply ih
      · apply applyGuardToAcc_sound hacc
        intro hv hne hrg
        have hg := hall g List.mem_cons_self hne hrg
        rw [hv] at hg
        exact hg
      · intro g' hg'
        exact hall g' (List.mem_cons_of_mem _ hg')
  have haccF : (gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).sound (env v) :=
    hfold gs acc0 hacc0 hgs
  change (if ((gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).hlo &&
              (gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).hhi &&
              inSafeI62 (gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).lo
                        (gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).hi) = true
          then { known := true,
                 lo := (gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).lo,
                 hi := (gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).hi }
          else fr v).inRange (env v)
  by_cases hcond : ((gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).hlo &&
                    (gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).hhi &&
                    inSafeI62 (gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).lo
                              (gs.foldl (applyGuardToAcc cfg dt targetB v) acc0).hi) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true] at hcond
    intro _
    exact ⟨haccF.1 hcond.1.1, haccF.2 hcond.1.2⟩
  · simp only [hcond]
    exact hfr v

/-! ============================================================================
    Part 4: Static Signed `IR_CMP` Folding & Guarded Arithmetic Narrowing
    ============================================================================ -/

def foldSignedCmp (cc : CmpOp) (ia ib : Interval) : Option Bool :=
  if !(ia.known && ib.known) then
    none
  else
    match cc with
    | .lt =>
      if decide (ia.hi < ib.lo) then some true
      else if decide (ib.hi ≤ ia.lo) then some false
      else none
    | .le =>
      if decide (ia.hi ≤ ib.lo) then some true
      else if decide (ib.hi < ia.lo) then some false
      else none
    | .gt =>
      if decide (ib.hi < ia.lo) then some true
      else if decide (ia.hi ≤ ib.lo) then some false
      else none
    | .ge =>
      if decide (ib.hi ≤ ia.lo) then some true
      else if decide (ia.hi < ib.lo) then some false
      else none
    | .eq =>
      if decide (ia.lo = ia.hi) && decide (ib.lo = ib.hi) && decide (ia.lo = ib.lo) then some true
      else if decide (ia.hi < ib.lo) || decide (ib.hi < ia.lo) then some false
      else none
    | .ne =>
      if decide (ia.hi < ib.lo) || decide (ib.hi < ia.lo) then some true
      else if decide (ia.lo = ia.hi) && decide (ib.lo = ib.hi) && decide (ia.lo = ib.lo) then some false
      else none
    | _ => none

theorem foldSignedCmp_sound {cc : CmpOp} {ia ib : Interval} {va vb : Int} {res : Bool}
    (ha : ia.inRange va) (hb : ib.inRange vb)
    (hfold : foldSignedCmp cc ia ib = some res) :
    evalCmp cc va vb = res := by
  dsimp only [foldSignedCmp] at hfold
  cases hka : ia.known <;> cases hkb : ib.known
  · simp [hka, hkb] at hfold
  · simp [hka, hkb] at hfold
  · simp [hka, hkb] at hfold
  · simp only [hka, hkb, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfold
    have ⟨hloa, hhia⟩ := ha hka
    have ⟨hlob, hhib⟩ := hb hkb
    cases cc with
    | lt =>
      dsimp only at hfold
      split at hfold
      · rename_i h1; simp only [Option.some.injEq] at hfold; subst hfold
        simp only [decide_eq_true_eq] at h1; simp [evalCmp]; omega
      · split at hfold
        · rename_i h2; simp only [Option.some.injEq] at hfold; subst hfold
          simp only [decide_eq_true_eq] at h2; simp [evalCmp]; omega
        · simp at hfold
    | le =>
      dsimp only at hfold
      split at hfold
      · rename_i h1; simp only [Option.some.injEq] at hfold; subst hfold
        simp only [decide_eq_true_eq] at h1; simp [evalCmp]; omega
      · split at hfold
        · rename_i h2; simp only [Option.some.injEq] at hfold; subst hfold
          simp only [decide_eq_true_eq] at h2; simp [evalCmp]; omega
        · simp at hfold
    | gt =>
      dsimp only at hfold
      split at hfold
      · rename_i h1; simp only [Option.some.injEq] at hfold; subst hfold
        simp only [decide_eq_true_eq] at h1; simp [evalCmp]; omega
      · split at hfold
        · rename_i h2; simp only [Option.some.injEq] at hfold; subst hfold
          simp only [decide_eq_true_eq] at h2; simp [evalCmp]; omega
        · simp at hfold
    | ge =>
      dsimp only at hfold
      split at hfold
      · rename_i h1; simp only [Option.some.injEq] at hfold; subst hfold
        simp only [decide_eq_true_eq] at h1; simp [evalCmp]; omega
      · split at hfold
        · rename_i h2; simp only [Option.some.injEq] at hfold; subst hfold
          simp only [decide_eq_true_eq] at h2; simp [evalCmp]; omega
        · simp at hfold
    | eq =>
      dsimp only at hfold
      split at hfold
      · rename_i h1; simp only [Option.some.injEq] at hfold; subst hfold
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; simp [evalCmp]; omega
      · split at hfold
        · rename_i h2; simp only [Option.some.injEq] at hfold; subst hfold
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h2; simp [evalCmp]; omega
        · simp at hfold
    | ne =>
      dsimp only at hfold
      split at hfold
      · rename_i h1; simp only [Option.some.injEq] at hfold; subst hfold
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; simp [evalCmp]; omega
      · split at hfold
        · rename_i h2; simp only [Option.some.injEq] at hfold; subst hfold
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; simp [evalCmp]; omega
        · simp at hfold
    | ult => simp at hfold
    | ule => simp at hfold
    | ugt => simp at hfold
    | uge => simp at hfold

inductive GuardedArithOp where
  | add : GuardedArithOp
  | sub : GuardedArithOp
  | neg : GuardedArithOp
  | mul : GuardedArithOp
  deriving DecidableEq, Repr

def evalGuardedArith (op : GuardedArithOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .neg => -a
  | .mul => a * b

def evalGuardedOp (op : GuardedArithOp) (ia ib : Interval) : Option (Int × Int) :=
  match op with
  | .add =>
    if ia.known && ib.known && inSafeI62 (ia.lo + ib.lo) (ia.hi + ib.hi) then
      some (ia.lo + ib.lo, ia.hi + ib.hi)
    else none
  | .sub =>
    if ia.known && ib.known && inSafeI62 (ia.lo - ib.hi) (ia.hi - ib.lo) then
      some (ia.lo - ib.hi, ia.hi - ib.lo)
    else none
  | .neg =>
    if ia.known && inSafeI62 (-ia.hi) (-ia.lo) then
      some (-ia.hi, -ia.lo)
    else none
  | .mul =>
    if ia.known && ib.known then
      let p0 := ia.lo * ib.lo
      let p1 := ia.lo * ib.hi
      let p2 := ia.hi * ib.lo
      let p3 := ia.hi * ib.hi
      let rlo := min (min p0 p1) (min p2 p3)
      let rhi := max (max p0 p1) (max p2 p3)
      if inSafeI62 rlo rhi then some (rlo, rhi) else none
    else none

theorem mul_in_corners {la ha lb hb a b : Int}
    (hla : la ≤ a) (hha : a ≤ ha) (hlb : lb ≤ b) (hhb : b ≤ hb) :
    min (min (la * lb) (la * hb)) (min (ha * lb) (ha * hb)) ≤ a * b ∧
    a * b ≤ max (max (la * lb) (la * hb)) (max (ha * lb) (ha * hb)) := by
  have hmin1 : min (la * b) (ha * b) ≤ a * b := by
    by_cases hb0 : 0 ≤ b
    · have h1 : la * b ≤ a * b := Int.mul_le_mul_of_nonneg_right hla hb0
      exact Int.le_trans (Int.min_le_left _ _) h1
    · have hbNeg : b ≤ 0 := by omega
      have h1 : ha * b ≤ a * b := Int.mul_le_mul_of_nonpos_right hha hbNeg
      exact Int.le_trans (Int.min_le_right _ _) h1
  have hmax1 : a * b ≤ max (la * b) (ha * b) := by
    by_cases hb0 : 0 ≤ b
    · have h1 : a * b ≤ ha * b := Int.mul_le_mul_of_nonneg_right hha hb0
      exact Int.le_trans h1 (Int.le_max_right _ _)
    · have hbNeg : b ≤ 0 := by omega
      have h1 : a * b ≤ la * b := Int.mul_le_mul_of_nonpos_right hla hbNeg
      exact Int.le_trans h1 (Int.le_max_left _ _)
  have hlaMin : min (la * lb) (la * hb) ≤ la * b := by
    by_cases hla0 : 0 ≤ la
    · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hlb hla0)
    · exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left (by omega) hhb)
  have hhaMin : min (ha * lb) (ha * hb) ≤ ha * b := by
    by_cases hha0 : 0 ≤ ha
    · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hlb hha0)
    · exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left (by omega) hhb)
  have hlaMax : la * b ≤ max (la * lb) (la * hb) := by
    by_cases hla0 : 0 ≤ la
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hhb hla0) (Int.le_max_right _ _)
    · exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) hlb) (Int.le_max_left _ _)
  have hhaMax : ha * b ≤ max (ha * lb) (ha * hb) := by
    by_cases hha0 : 0 ≤ ha
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hhb hha0) (Int.le_max_right _ _)
    · exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) hlb) (Int.le_max_left _ _)
  constructor
  · exact Int.le_trans (Int.le_min.mpr
      ⟨Int.le_trans (Int.min_le_left _ _) hlaMin, Int.le_trans (Int.min_le_right _ _) hhaMin⟩) hmin1
  · exact Int.le_trans hmax1 (Int.max_le.mpr
      ⟨Int.le_trans hlaMax (Int.le_max_left _ _), Int.le_trans hhaMax (Int.le_max_right _ _)⟩)

theorem evalGuardedOp_sound {op : GuardedArithOp} {ia ib : Interval} {va vb rlo rhi : Int}
    (ha : ia.inRange va) (hb : ib.inRange vb)
    (heval : evalGuardedOp op ia ib = some (rlo, rhi)) :
    rlo ≤ evalGuardedArith op va vb ∧
    evalGuardedArith op va vb ≤ rhi ∧
    valInSafeI62 (evalGuardedArith op va vb) := by
  cases op with
  | add =>
    dsimp only [evalGuardedOp] at heval
    split at heval
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      have ⟨hloa, hhia⟩ := ha hc.1.1
      have ⟨hlob, hhib⟩ := hb hc.1.2
      have hlo : ia.lo + ib.lo ≤ va + vb := by omega
      have hhi : va + vb ≤ ia.hi + ib.hi := by omega
      exact ⟨hlo, hhi, valInSafeI62_of_interval hc.2 hlo hhi⟩
    · simp at heval
  | sub =>
    dsimp only [evalGuardedOp] at heval
    split at heval
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      have ⟨hloa, hhia⟩ := ha hc.1.1
      have ⟨hlob, hhib⟩ := hb hc.1.2
      have hlo : ia.lo - ib.hi ≤ va - vb := by omega
      have hhi : va - vb ≤ ia.hi - ib.lo := by omega
      exact ⟨hlo, hhi, valInSafeI62_of_interval hc.2 hlo hhi⟩
    · simp at heval
  | neg =>
    dsimp only [evalGuardedOp] at heval
    split at heval
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      have ⟨hloa, hhia⟩ := ha hc.1
      have hlo : -ia.hi ≤ -va := by omega
      have hhi : -va ≤ -ia.lo := by omega
      exact ⟨hlo, hhi, valInSafeI62_of_interval hc.2 hlo hhi⟩
    · simp at heval
  | mul =>
    dsimp only [evalGuardedOp] at heval
    split at heval
    · rename_i hkn
      simp only [Bool.and_eq_true] at hkn
      split at heval
      · rename_i hsafe
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        have ⟨hloa, hhia⟩ := ha hkn.1
        have ⟨hlob, hhib⟩ := hb hkn.2
        have ⟨hlo, hhi⟩ := mul_in_corners hloa hhia hlob hhib
        exact ⟨hlo, hhi, valInSafeI62_of_interval hsafe hlo hhi⟩
      · simp at heval
    · simp at heval

/-! ============================================================================
    Part 5: SSA IR Operational Semantics, Preservation, Progress & End-to-End Soundness
    ============================================================================ -/

/-- SSA IR instruction inside a basic block. -/
inductive Instr where
  | constI64 (dst : VReg) (imm : Int) : Instr
  | arith    (dst : VReg) (op : GuardedArithOp) (a b : VReg) (checked : Bool) : Instr
  | cmp      (dst : VReg) (cc : CmpOp) (a b : VReg) : Instr
  deriving DecidableEq, Repr

def Instr.dst : Instr → VReg
  | .constI64 d _ => d
  | .arith d _ _ _ _ => d
  | .cmp d _ _ _ => d

/-- Basic block terminator mirroring `IR[#jmp]`, `IR[#br_if]`, and `IR[#ret]`. -/
inductive Term where
  | jmp  (target : BlockId) (phis : List (VReg × VReg)) : Term
  | brIf (cc : CmpOp) (ca cb : VReg) (tb fb : BlockId) : Term
  | ret  (v : VReg) : Term
  deriving DecidableEq, Repr

structure BasicBlock where
  instrs : List Instr
  term   : Term
  deriving DecidableEq, Repr

structure IrFn where
  numBlocks : Nat
  entry     : BlockId
  blocks    : BlockId → BasicBlock
  defBlk    : VReg → BlockId

def IrFn.cfg (fn : IrFn) : Cfg where
  numBlocks := fn.numBlocks
  entry     := fn.entry
  succs     := fun b =>
    match (fn.blocks b).term with
    | .jmp t _          => [t]
    | .brIf _ _ _ tb fb => [tb, fb]
    | .ret _            => []

def updateEnv (env : ValEnv) (dst : VReg) (val : Int) : ValEnv :=
  fun v => if v == dst then val else env v

theorem updateEnv_eq_of_ne (env : ValEnv) {dst v : VReg} (val : Int) (hne : v ≠ dst) :
    updateEnv env dst val v = env v := by
  unfold updateEnv
  have h : (v == dst) = false := beq_false_of_ne hne
  simp [h]

def execInstr (env : ValEnv) (ins : Instr) : ValEnv :=
  match ins with
  | .constI64 d imm     => updateEnv env d imm
  | .arith d op a b _   => updateEnv env d (evalGuardedArith op (env a) (env b))
  | .cmp d cc a b       => updateEnv env d (if evalCmp cc (env a) (env b) then 1 else 0)

def execInstrs (env : ValEnv) (l : List Instr) : ValEnv :=
  l.foldl execInstr env

theorem execInstr_preserves_other (env : ValEnv) (ins : Instr) {v : VReg}
    (hne : v ≠ ins.dst) : execInstr env ins v = env v := by
  cases ins <;> exact updateEnv_eq_of_ne env _ hne

theorem execInstrs_preserves_other (env : ValEnv) (l : List Instr) {v : VReg}
    (h : ∀ ins ∈ l, v ≠ ins.dst) : execInstrs env l v = env v := by
  induction l generalizing env with
  | nil => rfl
  | cons ins rest ih =>
    simp only [execInstrs, List.foldl_cons]
    change execInstrs (execInstr env ins) rest v = env v
    rw [ih (execInstr env ins) (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    exact execInstr_preserves_other env ins (h ins List.mem_cons_self)

def applyPhis (envSrc envCur : ValEnv) (phis : List (VReg × VReg)) : ValEnv :=
  phis.foldl (fun acc p => updateEnv acc p.1 (envSrc p.2)) envCur

theorem applyPhis_preserves_other (envSrc envCur : ValEnv) (phis : List (VReg × VReg)) {v : VReg}
    (h : ∀ p ∈ phis, v ≠ p.1) : applyPhis envSrc envCur phis v = envCur v := by
  induction phis generalizing envCur with
  | nil => rfl
  | cons p rest ih =>
    simp only [applyPhis, List.foldl_cons]
    change applyPhis envSrc (updateEnv envCur p.1 (envSrc p.2)) rest v = envCur v
    rw [ih (updateEnv envCur p.1 (envSrc p.2)) (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    exact updateEnv_eq_of_ne envCur _ (h p List.mem_cons_self)

structure SsaFnWF (fn : IrFn) : Prop where
  cfg_wf        : CfgWF fn.cfg
  instr_def_blk : ∀ b ins, b < fn.numBlocks → ins ∈ (fn.blocks b).instrs → fn.defBlk ins.dst = b
  phi_def_blk   : ∀ b t phis dst src, b < fn.numBlocks →
                    (fn.blocks b).term = Term.jmp t phis → (dst, src) ∈ phis → fn.defBlk dst = t
  br_uses_dom   : ∀ b cc ca cb tb fb, b < fn.numBlocks →
                    (fn.blocks b).term = Term.brIf cc ca cb tb fb →
                    Dominates fn.cfg (fn.defBlk ca) b ∧ Dominates fn.cfg (fn.defBlk cb) b

structure ExecState where
  curBlk : BlockId
  env    : ValEnv

inductive Step (fn : IrFn) : ExecState → ExecState → Prop where
  | jmp {s : ExecState} {t : BlockId} {phis : List (VReg × VReg)}
      (hterm : (fn.blocks s.curBlk).term = Term.jmp t phis) :
      Step fn s
        { curBlk := t,
          env := applyPhis (execInstrs s.env (fn.blocks s.curBlk).instrs)
                           (execInstrs s.env (fn.blocks s.curBlk).instrs) phis }
  | brTrue {s : ExecState} {cc : CmpOp} {ca cb : VReg} {tb fb : BlockId}
      (hterm : (fn.blocks s.curBlk).term = Term.brIf cc ca cb tb fb)
      (hcond : evalCmp cc (execInstrs s.env (fn.blocks s.curBlk).instrs ca)
                          (execInstrs s.env (fn.blocks s.curBlk).instrs cb) = true) :
      Step fn s { curBlk := tb, env := execInstrs s.env (fn.blocks s.curBlk).instrs }
  | brFalse {s : ExecState} {cc : CmpOp} {ca cb : VReg} {tb fb : BlockId}
      (hterm : (fn.blocks s.curBlk).term = Term.brIf cc ca cb tb fb)
      (hcond : evalCmp cc (execInstrs s.env (fn.blocks s.curBlk).instrs ca)
                          (execInstrs s.env (fn.blocks s.curBlk).instrs cb) = false) :
      Step fn s { curBlk := fb, env := execInstrs s.env (fn.blocks s.curBlk).instrs }

theorem Step.cfgEdge {fn : IrFn} {s1 s2 : ExecState} (hst : Step fn s1 s2) :
    CfgEdge fn.cfg s1.curBlk s2.curBlk := by
  cases hst with
  | jmp hterm => simp [CfgEdge, IrFn.cfg, hterm]
  | brTrue hterm _ => simp [CfgEdge, IrFn.cfg, hterm]
  | brFalse hterm _ => simp [CfgEdge, IrFn.cfg, hterm]

theorem Step.preserves_vreg {fn : IrFn} (hwf : SsaFnWF fn) {s1 s2 : ExecState}
    (hlt : s1.curBlk < fn.numBlocks) (hst : Step fn s1 s2) {v : VReg}
    (hne1 : fn.defBlk v ≠ s1.curBlk) (hne2 : fn.defBlk v ≠ s2.curBlk) :
    s2.env v = s1.env v := by
  have hinstr : execInstrs s1.env (fn.blocks s1.curBlk).instrs v = s1.env v := by
    apply execInstrs_preserves_other
    intro ins hins hEq
    subst hEq
    exact hne1 (hwf.instr_def_blk s1.curBlk ins hlt hins)
  cases hst with
  | jmp hterm =>
    dsimp only
    rw [applyPhis_preserves_other]
    · exact hinstr
    · intro p hp hEq
      subst hEq
      exact hne2 (hwf.phi_def_blk s1.curBlk _ _ p.1 p.2 hlt hterm hp)
  | brTrue _ _ => exact hinstr
  | brFalse _ _ => exact hinstr

theorem ssa_step_progress (fn : IrFn) (s : ExecState) :
    (∃ v, (fn.blocks s.curBlk).term = Term.ret v) ∨ (∃ s', Step fn s s') := by
  cases hterm : (fn.blocks s.curBlk).term with
  | ret v => exact Or.inl ⟨v, rfl⟩
  | jmp t phis => exact Or.inr ⟨_, Step.jmp hterm⟩
  | brIf cc ca cb tb fb =>
    cases hcond : evalCmp cc (execInstrs s.env (fn.blocks s.curBlk).instrs ca)
                             (execInstrs s.env (fn.blocks s.curBlk).instrs cb)
    · exact Or.inr ⟨_, Step.brFalse hterm hcond⟩
    · exact Or.inr ⟨_, Step.brTrue hterm hcond⟩

inductive Trace (fn : IrFn) : ExecState → ExecState → List ExecState → Prop where
  | nil  (s : ExecState) : Trace fn s s [s]
  | cons {s1 s2 s3 : ExecState} {tr : List ExecState}
      (hst : Step fn s1 s2) (hrest : Trace fn s2 s3 tr) :
      Trace fn s1 s3 (s1 :: tr)

theorem Trace.toPath {fn : IrFn} {s1 s2 : ExecState} {tr : List ExecState}
    (htr : Trace fn s1 s2 tr) :
    Path fn.cfg s1.curBlk s2.curBlk (tr.map ExecState.curBlk) := by
  induction htr with
  | nil s => exact Path.nil s.curBlk
  | cons hst _ ih => exact Path.cons hst.cfgEdge ih

theorem Trace.preserves_vreg {fn : IrFn} (hwf : SsaFnWF fn)
    {s1 s2 : ExecState} {tr : List ExecState}
    (htr : Trace fn s1 s2 tr) (hlt : s1.curBlk < fn.numBlocks) {v : VReg}
    (havoid : ∀ s ∈ tr, fn.defBlk v ≠ s.curBlk) :
    s2.env v = s1.env v := by
  induction htr with
  | nil _ => rfl
  | @cons a b c rest hst hrest ih =>
    have hneA : fn.defBlk v ≠ a.curBlk := havoid a List.mem_cons_self
    have hltB : b.curBlk < fn.numBlocks := hwf.cfg_wf.succs_lt a.curBlk b.curBlk hlt hst.cfgEdge
    have hbMem : b ∈ rest := by
      cases hrest <;> exact List.mem_cons_self
    have hneB : fn.defBlk v ≠ b.curBlk := havoid b (List.mem_cons_of_mem _ hbMem)
    have hstepEq : b.env v = a.env v := hst.preserves_vreg hwf hlt hneA hneB
    rw [ih hltB (fun s hs => havoid s (List.mem_cons_of_mem _ hs)), hstepEq]

theorem Trace.split_last_pred {fn : IrFn} {s1 s2 : ExecState} {tr : List ExecState}
    (P : BlockId → Bool) (htr : Trace fn s1 s2 tr) :
    (∀ s ∈ tr, P s.curBlk = false) ∨
    ∃ sm suf, Trace fn sm s2 (sm :: suf) ∧
      P sm.curBlk = true ∧
      (∀ s ∈ suf, P s.curBlk = false) := by
  induction htr with
  | nil s =>
    cases hp : P s.curBlk
    · left
      intro x hx
      simp only [List.mem_singleton] at hx
      rw [hx]
      exact hp
    · right
      exact ⟨s, [], Trace.nil s, hp, fun _ hx => False.elim (List.not_mem_nil hx)⟩
  | @cons a b c rest hst hrest ih =>
    rcases ih with hnone | ⟨sm, suf, hsuf, hpsm, hrestFalse⟩
    · cases hp : P a.curBlk
      · left
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hp
        · exact hnone x hmem
      · right
        exact ⟨a, rest, Trace.cons hst hrest, hp, hnone⟩
    · right
      exact ⟨sm, suf, hsuf, hpsm, hrestFalse⟩

theorem Trace.edge_step_of_edgeOnPath {fn : IrFn} {s1 s2 : ExecState} {tr : List ExecState}
    (htr : Trace fn s1 s2 tr) {u v : BlockId}
    (hedge : EdgeOnPath u v (tr.map ExecState.curBlk)) :
    ∃ sa sb suf,
      Step fn sa sb ∧
      sa.curBlk = u ∧
      sb.curBlk = v ∧
      Trace fn sb s2 suf ∧
      (∀ s ∈ suf, s ∈ tr.tail) := by
  induction htr with
  | nil s =>
    simp [EdgeOnPath] at hedge
  | @cons a b c rest hst hrest ih =>
    cases hrest with
    | nil =>
      simp only [List.map_cons, List.map_nil, EdgeOnPath] at hedge
      rcases hedge with ⟨rfl, rfl⟩ | hfalse
      · refine ⟨a, b, [b], hst, rfl, rfl, Trace.nil b, ?_⟩
        intro s hs
        simp only [List.tail_cons]
        exact hs
      · exact False.elim hfalse
    | cons hst' hrest' =>
      simp only [List.map_cons, EdgeOnPath] at hedge
      rcases hedge with ⟨rfl, rfl⟩ | htail
      · refine ⟨a, b, b :: _, hst, rfl, rfl, Trace.cons hst' hrest', ?_⟩
        intro s hs
        simp only [List.tail_cons]
        exact hs
      · rcases ih htail with ⟨sa, sb, suf, hsab, hu, hv, hsuf, hsub⟩
        refine ⟨sa, sb, suf, hsab, hu, hv, hsuf, ?_⟩
        intro s hs
        simp only [List.tail_cons]
        exact List.mem_cons_of_mem _ (hsub s hs)

/-- Master Edge-Dominated Branch-Guard Invariant Theorem. -/
theorem edge_dom_guard_holds_at_state {fn : IrFn} {dt : DomTree}
    (hwf : SsaFnWF fn) (hdt : DomTreeSound fn.cfg dt)
    {s0 st : ExecState} {tr : List ExecState}
    (hentry : s0.curBlk = fn.entry)
    (htr : Trace fn s0 st tr)
    {srcB dstB tb fb : BlockId} {cc : CmpOp} {ca cb : VReg}
    (hsrcLt : srcB < fn.numBlocks)
    (hterm : (fn.blocks srcB).term = Term.brIf cc ca cb tb fb)
    (hne : tb ≠ fb)
    (hrg : rgEdgeDomBlk fn.cfg dt srcB dstB st.curBlk = true) :
    (dstB = tb → evalCmp cc (st.env ca) (st.env cb) = true) ∧
    (dstB = fb → evalCmp cc (st.env ca) (st.env cb) = false) := by
  have hpath0 : Path fn.cfg fn.entry st.curBlk (tr.map ExecState.curBlk) := by
    rw [← hentry]; exact htr.toPath
  have hreach : Reachable fn.cfg st.curBlk := ⟨tr.map ExecState.curBlk, hpath0⟩
  have ⟨hdomCa, hdomCb⟩ := hwf.br_uses_dom srcB cc ca cb tb fb hsrcLt hterm
  let isDef : BlockId → Bool := fun b => (b == fn.defBlk ca) || (b == fn.defBlk cb)
  rcases htr.split_last_pred isDef with hnone | ⟨sm, suf, hsuf, hpsm, hrestFalse⟩
  · have hedgeAll : EdgeOnPath srcB dstB (tr.map ExecState.curBlk) :=
      rgEdgeDomBlk_sound hwf.cfg_wf hdt hrg (tr.map ExecState.curBlk) hpath0
    rcases htr.edge_step_of_edgeOnPath hedgeAll with ⟨sa, sb, suf', hsab, hsau, hsbv, hsuf', hsub⟩
    have hsbLt : sb.curBlk < fn.numBlocks := by
      have hsrcLt' : sa.curBlk < fn.numBlocks := by rw [hsau]; exact hsrcLt
      exact hwf.cfg_wf.succs_lt sa.curBlk sb.curBlk hsrcLt' hsab.cfgEdge
    have hpresCa : st.env ca = sb.env ca := by
      apply hsuf'.preserves_vreg hwf hsbLt
      intro s hs hEq
      have hsInTr : s ∈ tr := List.mem_of_mem_tail (hsub s hs)
      have hf := hnone s hsInTr
      simp only [isDef, ← hEq, beq_self_eq_true, Bool.true_or] at hf
      exact Bool.noConfusion hf
    have hpresCb : st.env cb = sb.env cb := by
      apply hsuf'.preserves_vreg hwf hsbLt
      intro s hs hEq
      have hsInTr : s ∈ tr := List.mem_of_mem_tail (hsub s hs)
      have hf := hnone s hsInTr
      simp only [isDef, ← hEq, beq_self_eq_true, Bool.or_true] at hf
      exact Bool.noConfusion hf
    rw [hpresCa, hpresCb]
    cases hsab with
    | jmp hterm' =>
      rw [hsau, hterm] at hterm'
      exact Term.noConfusion hterm'
    | brTrue hterm' hcond =>
      rw [hsau, hterm] at hterm'
      injection hterm' with hcc' hca' hcb' htb' hfb'
      subst hcc'; subst hca'; subst hcb'; subst htb'; subst hfb'
      exact ⟨fun _ => hcond, fun hfb => absurd hsbv (by rw [hfb]; exact hne)⟩
    | brFalse hterm' hcond =>
      rw [hsau, hterm] at hterm'
      injection hterm' with hcc' hca' hcb' htb' hfb'
      subst hcc'; subst hca'; subst hcb'; subst htb'; subst hfb'
      exact ⟨fun htb => absurd hsbv.symm (by rw [htb]; exact hne), fun _ => hcond⟩
  · have hsmDomSrc : Dominates fn.cfg sm.curBlk srcB := by
      simp only [isDef, Bool.or_eq_true, beq_iff_eq] at hpsm
      rcases hpsm with hEq | hEq <;> rw [hEq]
      · exact hdomCa
      · exact hdomCb
    have hedgeSuf : EdgeOnPath srcB dstB ((sm :: suf).map ExecState.curBlk) :=
      (rgEdgeDomBlk_post_def_sound hwf.cfg_wf hdt hrg hreach hsmDomSrc).2
        ((sm :: suf).map ExecState.curBlk) hsuf.toPath
    rcases hsuf.edge_step_of_edgeOnPath hedgeSuf with ⟨sa, sb, suf', hsab, hsau, hsbv, hsuf', hsub⟩
    have hsbLt : sb.curBlk < fn.numBlocks := by
      have hsrcLt' : sa.curBlk < fn.numBlocks := by rw [hsau]; exact hsrcLt
      exact hwf.cfg_wf.succs_lt sa.curBlk sb.curBlk hsrcLt' hsab.cfgEdge
    have hpresCa : st.env ca = sb.env ca := by
      apply hsuf'.preserves_vreg hwf hsbLt
      intro s hs hEq
      have hsInSuf : s ∈ suf := hsub s hs
      have hf := hrestFalse s hsInSuf
      simp only [isDef, ← hEq, beq_self_eq_true, Bool.true_or] at hf
      exact Bool.noConfusion hf
    have hpresCb : st.env cb = sb.env cb := by
      apply hsuf'.preserves_vreg hwf hsbLt
      intro s hs hEq
      have hsInSuf : s ∈ suf := hsub s hs
      have hf := hrestFalse s hsInSuf
      simp only [isDef, ← hEq, beq_self_eq_true, Bool.or_true] at hf
      exact Bool.noConfusion hf
    rw [hpresCa, hpresCb]
    cases hsab with
    | jmp hterm' =>
      rw [hsau, hterm] at hterm'
      exact Term.noConfusion hterm'
    | brTrue hterm' hcond =>
      rw [hsau, hterm] at hterm'
      injection hterm' with hcc' hca' hcb' htb' hfb'
      subst hcc'; subst hca'; subst hcb'; subst htb'; subst hfb'
      exact ⟨fun _ => hcond, fun hfb => absurd hsbv (by rw [hfb]; exact hne)⟩
    | brFalse hterm' hcond =>
      rw [hsau, hterm] at hterm'
      injection hterm' with hcc' hca' hcb' htb' hfb'
      subst hcc'; subst hca'; subst hcb'; subst htb'; subst hfb'
      exact ⟨fun htb => absurd hsbv.symm (by rw [htb]; exact hne), fun _ => hcond⟩

def GuardsFromFn (fn : IrFn) (fr : RangeEnv) (gs : List BranchGuard) : Prop :=
  ∀ g ∈ gs, ∃ cc ca cb tb fb,
    g.srcB < fn.numBlocks ∧
    (fn.blocks g.srcB).term = Term.brIf cc ca cb tb fb ∧
    g ∈ extractGuardsFromCmp fr ca cb cc g.srcB tb fb

theorem queryGuard_sound_at_state {fn : IrFn} {dt : DomTree} {fr : RangeEnv}
    {gs : List BranchGuard} {s0 st : ExecState} {tr : List ExecState}
    (hwf : SsaFnWF fn) (hdt : DomTreeSound fn.cfg dt)
    (hentry : s0.curBlk = fn.entry)
    (htr : Trace fn s0 st tr)
    (hfr : RangeEnvSound fr st.env)
    (hi64 : ∀ v, valInI64 (st.env v))
    (hgs : GuardsFromFn fn fr gs)
    (v : VReg) :
    (queryGuard fn.cfg dt fr gs st.curBlk v).inRange (st.env v) := by
  apply queryGuard_sound hfr
  intro g hgMem hne hrg
  rcases hgs g hgMem with ⟨cc, ca, cb, tb, fb, hsrcLt, hterm, hextr⟩
  have ⟨_, hdstAlt, _⟩ := extractGuardsFromCmp_edges fr ca cb cc g.srcB tb fb g hextr
  rcases hdstAlt with ⟨hdstTb, haltFb⟩ | ⟨hdstFb, haltTb⟩
  · have htbNeFb : tb ≠ fb := by rw [← hdstTb, ← haltFb]; exact hne
    have hcmpTrue : evalCmp cc (st.env ca) (st.env cb) = true :=
      (edge_dom_guard_holds_at_state hwf hdt hentry htr hsrcLt hterm htbNeFb hrg).1 hdstTb
    exact extractGuardsFromCmp_true_sound hfr htbNeFb (hi64 ca) (hi64 cb) hcmpTrue hextr hdstTb
  · have htbNeFb : tb ≠ fb := by rw [← haltTb, ← hdstFb]; exact fun h => hne h.symm
    have hcmpFalse : evalCmp cc (st.env ca) (st.env cb) = false :=
      (edge_dom_guard_holds_at_state hwf hdt hentry htr hsrcLt hterm htbNeFb hrg).2 hdstFb
    exact extractGuardsFromCmp_false_sound hfr htbNeFb hcmpFalse hextr hdstFb

theorem static_cmp_fold_sound {fn : IrFn} {dt : DomTree} {fr : RangeEnv}
    {gs : List BranchGuard} {s0 st : ExecState} {tr : List ExecState}
    (hwf : SsaFnWF fn) (hdt : DomTreeSound fn.cfg dt)
    (hentry : s0.curBlk = fn.entry)
    (htr : Trace fn s0 st tr)
    (hfr : RangeEnvSound fr st.env)
    (hi64 : ∀ v, valInI64 (st.env v))
    (hgs : GuardsFromFn fn fr gs)
    {cc : CmpOp} {va vb : VReg} {res : Bool}
    (hfold : foldSignedCmp cc
               (queryGuard fn.cfg dt fr gs st.curBlk va)
               (queryGuard fn.cfg dt fr gs st.curBlk vb) = some res) :
    evalCmp cc (st.env va) (st.env vb) = res := by
  have ha := queryGuard_sound_at_state hwf hdt hentry htr hfr hi64 hgs va
  have hb := queryGuard_sound_at_state hwf hdt hentry htr hfr hi64 hgs vb
  exact foldSignedCmp_sound ha hb hfold

theorem checked_op_strip_sound {fn : IrFn} {dt : DomTree} {fr : RangeEnv}
    {gs : List BranchGuard} {s0 st : ExecState} {tr : List ExecState}
    (hwf : SsaFnWF fn) (hdt : DomTreeSound fn.cfg dt)
    (hentry : s0.curBlk = fn.entry)
    (htr : Trace fn s0 st tr)
    (hfr : RangeEnvSound fr st.env)
    (hi64 : ∀ v, valInI64 (st.env v))
    (hgs : GuardsFromFn fn fr gs)
    {op : GuardedArithOp} {va vb : VReg} {rlo rhi : Int}
    (heval : evalGuardedOp op
               (queryGuard fn.cfg dt fr gs st.curBlk va)
               (queryGuard fn.cfg dt fr gs st.curBlk vb) = some (rlo, rhi)) :
    rlo ≤ evalGuardedArith op (st.env va) (st.env vb) ∧
    evalGuardedArith op (st.env va) (st.env vb) ≤ rhi ∧
    valInSafeI62 (evalGuardedArith op (st.env va) (st.env vb)) := by
  have ha := queryGuard_sound_at_state hwf hdt hentry htr hfr hi64 hgs va
  have hb := queryGuard_sound_at_state hwf hdt hentry htr hfr hi64 hgs vb
  exact evalGuardedOp_sound ha hb heval

/-- Master Soundness Theorem `edge_dominance_branch_guard_sound`. -/
theorem edge_dominance_branch_guard_sound {fn : IrFn} {dt : DomTree} {fr : RangeEnv}
    {gs : List BranchGuard} {s0 st : ExecState} {tr : List ExecState}
    (hwf : SsaFnWF fn) (hdt : DomTreeSound fn.cfg dt)
    (hentry : s0.curBlk = fn.entry)
    (htr : Trace fn s0 st tr)
    (hfr : RangeEnvSound fr st.env)
    (hi64 : ∀ v, valInI64 (st.env v))
    (hgs : GuardsFromFn fn fr gs) :
    (∀ v, (queryGuard fn.cfg dt fr gs st.curBlk v).inRange (st.env v)) ∧
    (∀ cc va vb res,
      foldSignedCmp cc (queryGuard fn.cfg dt fr gs st.curBlk va)
                       (queryGuard fn.cfg dt fr gs st.curBlk vb) = some res →
      evalCmp cc (st.env va) (st.env vb) = res) ∧
    (∀ op va vb rlo rhi,
      evalGuardedOp op (queryGuard fn.cfg dt fr gs st.curBlk va)
                       (queryGuard fn.cfg dt fr gs st.curBlk vb) = some (rlo, rhi) →
      valInSafeI62 (evalGuardedArith op (st.env va) (st.env vb))) ∧
    ((∃ v, (fn.blocks st.curBlk).term = Term.ret v) ∨ (∃ s', Step fn st s')) := by
  refine ⟨?_, ?_, ?_, ssa_step_progress fn st⟩
  · intro v
    exact queryGuard_sound_at_state hwf hdt hentry htr hfr hi64 hgs v
  · intro cc va vb res hfold
    exact static_cmp_fold_sound hwf hdt hentry htr hfr hi64 hgs hfold
  · intro op va vb rlo rhi heval
    exact (checked_op_strip_sound hwf hdt hentry htr hfr hi64 hgs heval).2.2

/-! ============================================================================
    Part 6: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

def whileAndCfg : Cfg where
  numBlocks := 4
  entry     := 0
  succs     := fun b =>
    match b with
    | 0 => [1, 3]
    | 1 => [2, 3]
    | 2 => [0]
    | _ => []

def whileAndDomTree : DomTree where
  tin  := fun b => match b with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 99
  tout := fun b => match b with | 0 => 4 | 1 => 3 | 2 => 3 | 3 => 4 | _ => 0

theorem whileAndCfg_wf : CfgWF whileAndCfg := by
  constructor
  · decide
  · intro u v hu hv
    match u with
    | 0 => simp [whileAndCfg] at hv; rcases hv with rfl | rfl <;> decide
    | 1 => simp [whileAndCfg] at hv; rcases hv with rfl | rfl <;> decide
    | 2 => simp [whileAndCfg] at hv; rw [hv]; decide
    | 3 => simp [whileAndCfg] at hv
    | n + 4 => simp [whileAndCfg] at hu; omega

theorem neg_ctrl_while_and_merge_exit_dom_alone_unsound :
    irDomDominates whileAndDomTree 3 3 = true ∧
    ¬ EdgeDominates whileAndCfg 1 3 3 ∧
    ¬ EdgeDominates whileAndCfg 0 3 3 ∧
    rgEdgeDomBlk whileAndCfg whileAndDomTree 1 3 3 = false ∧
    rgEdgeDomBlk whileAndCfg whileAndDomTree 0 3 3 = false := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · intro hEdge
    have hp : Path whileAndCfg 0 3 [0, 3] :=
      Path.cons (by simp [CfgEdge, whileAndCfg]) (Path.nil 3)
    have hon := hEdge [0, 3] hp
    simp [EdgeOnPath] at hon
  · intro hEdge
    have hp : Path whileAndCfg 0 3 [0, 1, 3] :=
      Path.cons (by simp [CfgEdge, whileAndCfg])
        (Path.cons (by simp [CfgEdge, whileAndCfg]) (Path.nil 3))
    have hon := hEdge [0, 1, 3] hp
    simp [EdgeOnPath] at hon

def whileAndFn : IrFn where
  numBlocks := 4
  entry     := 0
  defBlk    := fun _ => 0
  blocks    := fun b =>
    match b with
    | 0 => { instrs := [], term := Term.brIf .lt 0 1 1 3 }
    | 1 => { instrs := [], term := Term.brIf .lt 2 3 2 3 }
    | 2 => { instrs := [], term := Term.jmp 0 [] }
    | _ => { instrs := [], term := Term.ret 2 }

theorem neg_ctrl_while_and_merge_exit_miscompiles_cmp_fold :
    ∃ s0 st tr,
      s0.curBlk = whileAndFn.entry ∧
      Trace whileAndFn s0 st tr ∧
      st.curBlk = 3 ∧
      evalCmp .lt (st.env 2) (st.env 3) = true ∧
      foldSignedCmp .lt { known := true, lo := 0, hi := 100 }
                        { known := true, lo := 0, hi := 0 } = some false := by
  let env0 : ValEnv := fun v => match v with | 0 => 10 | 1 => 10 | 2 => -1 | _ => 0
  let s0 : ExecState := { curBlk := 0, env := env0 }
  let st : ExecState := { curBlk := 3, env := env0 }
  have hstep : Step whileAndFn s0 st := by
    have hcond : evalCmp .lt (execInstrs s0.env (whileAndFn.blocks 0).instrs 0)
                             (execInstrs s0.env (whileAndFn.blocks 0).instrs 1) = false := by
      decide
    exact Step.brFalse (s := s0) (cc := .lt) (ca := 0) (cb := 1) (tb := 1) (fb := 3) rfl hcond
  refine ⟨s0, st, [s0, st], rfl, Trace.cons hstep (Trace.nil st), rfl, ?_, rfl⟩
  decide

def whileAndExtCfg : Cfg where
  numBlocks := 5
  entry     := 0
  succs     := fun b =>
    match b with
    | 0 => [1, 3]
    | 1 => [2, 3]
    | 2 => [0]
    | 3 => [4]
    | _ => []

def whileAndExtDomTree : DomTree where
  tin  := fun b => match b with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 99
  tout := fun b => match b with | 0 => 5 | 1 => 3 | 2 => 3 | 3 => 5 | 4 => 5 | _ => 0

theorem neg_ctrl_merge_exit_dominated_successor_unsound :
    irDomDominates whileAndExtDomTree 3 4 = true ∧
    ¬ EdgeDominates whileAndExtCfg 1 3 4 ∧
    rgEdgeDomBlk whileAndExtCfg whileAndExtDomTree 1 3 4 = false := by
  refine ⟨rfl, ?_, rfl⟩
  intro hEdge
  have hp : Path whileAndExtCfg 0 4 [0, 3, 4] :=
    Path.cons (by simp [CfgEdge, whileAndExtCfg])
      (Path.cons (by simp [CfgEdge, whileAndExtCfg]) (Path.nil 4))
  have hon := hEdge [0, 3, 4] hp
  simp [EdgeOnPath] at hon

def entryLoopCfg : Cfg where
  numBlocks := 2
  entry     := 0
  succs     := fun b => match b with | 0 => [1] | 1 => [0] | _ => []

def entryLoopDomTree : DomTree where
  tin  := fun b => match b with | 0 => 1 | 1 => 2 | _ => 99
  tout := fun b => match b with | 0 => 2 | 1 => 2 | _ => 0

theorem neg_ctrl_entry_block_dst_unsound :
    irDomDominates entryLoopDomTree 0 0 = true ∧
    allNonBackedgePredsEq entryLoopCfg entryLoopDomTree 1 0 = true ∧
    ¬ EdgeDominates entryLoopCfg 1 0 0 ∧
    rgEdgeDomBlk entryLoopCfg entryLoopDomTree 1 0 0 = false := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro hEdge
  have hp : Path entryLoopCfg 0 0 [0] := Path.nil 0
  have hon := hEdge [0] hp
  simp [EdgeOnPath] at hon

def equalTargetsFn : IrFn where
  numBlocks := 2
  entry     := 0
  defBlk    := fun _ => 0
  blocks    := fun b =>
    match b with
    | 0 => { instrs := [], term := Term.brIf .lt 0 1 1 1 }
    | _ => { instrs := [], term := Term.ret 0 }

def equalTargetsDomTree : DomTree where
  tin  := fun b => match b with | 0 => 1 | 1 => 2 | _ => 99
  tout := fun b => match b with | 0 => 2 | 1 => 2 | _ => 0

theorem neg_ctrl_equal_branch_targets_tb_eq_fb_unsound :
    rgEdgeDomBlk equalTargetsFn.cfg equalTargetsDomTree 0 1 1 = true ∧
    ∃ s0 st,
      s0.curBlk = equalTargetsFn.entry ∧
      Step equalTargetsFn s0 st ∧
      st.curBlk = 1 ∧
      evalCmp .lt (st.env 0) (st.env 1) = false := by
  refine ⟨rfl, ?_⟩
  let env0 : ValEnv := fun v => if v == 0 then 10 else 5
  let s0 : ExecState := { curBlk := 0, env := env0 }
  let st : ExecState := { curBlk := 1, env := env0 }
  have hcond : evalCmp .lt (execInstrs s0.env (equalTargetsFn.blocks 0).instrs 0)
                           (execInstrs s0.env (equalTargetsFn.blocks 0).instrs 1) = false := by
    decide
  exact ⟨s0, st, rfl, Step.brFalse rfl hcond, rfl, by decide⟩

def diamondCfg : Cfg where
  numBlocks := 4
  entry     := 0
  succs     := fun b =>
    match b with
    | 0 => [1, 2]
    | 1 => [3]
    | 2 => [3]
    | _ => []

def diamondDomTree : DomTree where
  tin  := fun b => match b with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 99
  tout := fun b => match b with | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 0

theorem neg_ctrl_diamond_merge_omitting_pred_check_unsound :
    irDomDominates diamondDomTree 3 3 = true ∧
    ¬ EdgeDominates diamondCfg 1 3 3 ∧
    allNonBackedgePredsEq diamondCfg diamondDomTree 1 3 = false ∧
    rgEdgeDomBlk diamondCfg diamondDomTree 1 3 3 = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro hEdge
  have hp : Path diamondCfg 0 3 [0, 2, 3] :=
    Path.cons (by simp [CfgEdge, diamondCfg])
      (Path.cons (by simp [CfgEdge, diamondCfg]) (Path.nil 3))
  have hon := hEdge [0, 2, 3] hp
  simp [EdgeOnPath] at hon

def phiRedefLoopFn : IrFn where
  numBlocks := 4
  entry     := 0
  defBlk    := fun v => if v == 0 then 1 else 0
  blocks    := fun b =>
    match b with
    | 0 => { instrs := [], term := Term.brIf .ge 0 1 1 3 }
    | 1 => { instrs := [], term := Term.jmp 2 [] }
    | 2 => { instrs := [Instr.constI64 2 (-1)], term := Term.jmp 1 [(0, 2)] }
    | _ => { instrs := [], term := Term.ret 0 }

def loopHdrDomTree : DomTree where
  tin  := fun b => match b with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 99
  tout := fun b => match b with | 0 => 4 | 1 => 3 | 2 => 3 | 3 => 4 | _ => 0

theorem neg_ctrl_backedge_phi_redef_at_dst_unsound :
    rgEdgeDomBlk phiRedefLoopFn.cfg loopHdrDomTree 0 1 1 = true ∧
    ∃ s0 s1 s2 s3,
      s0.curBlk = 0 ∧
      Step phiRedefLoopFn s0 s1 ∧
      Step phiRedefLoopFn s1 s2 ∧
      Step phiRedefLoopFn s2 s3 ∧
      s3.curBlk = 1 ∧
      evalCmp .ge (s3.env 0) (s3.env 1) = false := by
  refine ⟨rfl, ?_⟩
  let env0 : ValEnv := fun v => if v == 0 then 5 else 0
  let s0 : ExecState := { curBlk := 0, env := env0 }
  let s1 : ExecState := { curBlk := 1, env := env0 }
  let s2 : ExecState := { curBlk := 2, env := env0 }
  let env2 := execInstrs env0 (phiRedefLoopFn.blocks 2).instrs
  let s3 : ExecState := { curBlk := 1, env := applyPhis env2 env2 [(0, 2)] }
  have hst0 : Step phiRedefLoopFn s0 s1 :=
    Step.brTrue (s := s0) (cc := .ge) (ca := 0) (cb := 1) (tb := 1) (fb := 3) rfl (by decide)
  have hst1 : Step phiRedefLoopFn s1 s2 :=
    Step.jmp (s := s1) (t := 2) (phis := []) rfl
  have hst2 : Step phiRedefLoopFn s2 s3 :=
    Step.jmp (s := s2) (t := 1) (phis := [(0, 2)]) rfl
  refine ⟨s0, s1, s2, s3, rfl, hst0, hst1, hst2, rfl, ?_⟩
  decide

theorem neg_ctrl_unsigned_cmp_negative_rhs_unsound :
    evalCmp .ult 5 (-1) = true ∧ ¬ (5 ≤ (-1 : Int)) := by
  constructor
  · decide
  · omega

theorem neg_ctrl_one_sided_interval_cmp_fold_unsound :
    evalCmp .lt 5 10 = true ∧
    evalCmp .lt 20 10 = false ∧
    foldSignedCmp .lt Interval.top { known := true, lo := 10, hi := 10 } = none := by
  exact ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    Part 7: Positive Control — Loop Header with Backedge & Executable Witnesses
    ============================================================================ -/

def loopHdrCfg : Cfg where
  numBlocks := 4
  entry     := 0
  succs     := fun b =>
    match b with
    | 0 => [1, 3]
    | 1 => [2, 3]
    | 2 => [1]
    | _ => []

theorem loopHdrCfg_wf : CfgWF loopHdrCfg := by
  constructor
  · decide
  · intro u v hu hv
    match u with
    | 0 => simp [loopHdrCfg] at hv; rcases hv with rfl | rfl <;> decide
    | 1 => simp [loopHdrCfg] at hv; rcases hv with rfl | rfl <;> decide
    | 2 => simp [loopHdrCfg] at hv; rw [hv]; decide
    | 3 => simp [loopHdrCfg] at hv
    | n + 4 => simp [loopHdrCfg] at hu; omega

theorem loopHdrDomTree_sound : DomTreeSound loopHdrCfg loopHdrDomTree := by
  intro d b hdom p hp
  have hpath1 : ∀ {u w : BlockId} {q : List BlockId}, Path loopHdrCfg u w q → w = 2 → u = 2 ∨ 1 ∈ q := by
    intro u w q hq hw
    induction hq with
    | nil x => exact Or.inl hw
    | @cons a c w' rest hedge hrest ih =>
      rcases ih hw with rfl | hmem
      · match a with
        | 0 => simp [CfgEdge, loopHdrCfg] at hedge
        | 1 => exact Or.inr List.mem_cons_self
        | 2 => simp [CfgEdge, loopHdrCfg] at hedge
        | n + 3 => simp [CfgEdge, loopHdrCfg] at hedge
      · exact Or.inr (List.mem_cons_of_mem _ hmem)
  have hdom12 : Dominates loopHdrCfg 1 2 := by
    intro q hq
    rcases hpath1 hq rfl with hEq | hmem
    · exact absurd hEq (by decide)
    · exact hmem
  match d, b with
  | 0, _ => exact hp.head_mem
  | 1, 1 => exact hp.last_mem
  | 1, 2 => exact hdom12 p hp
  | 2, 2 => exact hp.last_mem
  | 3, 3 => exact hp.last_mem
  | 1, 0 => simp [irDomDominates, loopHdrDomTree] at hdom
  | 1, 3 => simp [irDomDominates, loopHdrDomTree] at hdom
  | 2, 0 => simp [irDomDominates, loopHdrDomTree] at hdom
  | 2, 1 => simp [irDomDominates, loopHdrDomTree] at hdom
  | 2, 3 => simp [irDomDominates, loopHdrDomTree] at hdom
  | 3, 0 => simp [irDomDominates, loopHdrDomTree] at hdom
  | 3, 1 => simp [irDomDominates, loopHdrDomTree] at hdom
  | 3, 2 => simp [irDomDominates, loopHdrDomTree] at hdom
  | d + 4, b =>
    match b with
    | 0 => simp [irDomDominates, loopHdrDomTree] at hdom
    | 1 => simp [irDomDominates, loopHdrDomTree] at hdom
    | 2 => simp [irDomDominates, loopHdrDomTree] at hdom
    | 3 => simp [irDomDominates, loopHdrDomTree] at hdom
    | b + 4 =>
      have hlt := hp.nodes_lt loopHdrCfg_wf (by decide) (b + 4) hp.last_mem
      simp only [loopHdrCfg] at hlt; exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 4 b))
  | d, b + 4 =>
    have hlt := hp.nodes_lt loopHdrCfg_wf (by decide) (b + 4) hp.last_mem
    simp only [loopHdrCfg] at hlt; exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 4 b))

theorem pos_ctrl_loop_header_backedge_accepted_and_sound :
    (preds loopHdrCfg 1).length = 2 ∧
    rgEdgeDomBlk loopHdrCfg loopHdrDomTree 0 1 1 = true ∧
    rgEdgeDomBlk loopHdrCfg loopHdrDomTree 0 1 2 = true ∧
    rgEdgeDomBlk loopHdrCfg loopHdrDomTree 0 3 3 = false ∧
    rgEdgeDomBlk loopHdrCfg loopHdrDomTree 1 3 3 = false ∧
    EdgeDominates loopHdrCfg 0 1 1 ∧
    EdgeDominates loopHdrCfg 0 1 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact rgEdgeDomBlk_sound loopHdrCfg_wf loopHdrDomTree_sound rfl
  · exact rgEdgeDomBlk_sound loopHdrCfg_wf loopHdrDomTree_sound rfl

theorem exec_witness_loop_body_narrow_and_fold :
    let fr : RangeEnv := fun v =>
      if v == 0 then { known := true, lo := 0, hi := 100 }
      else if v == 1 then { known := true, lo := 10, hi := 10 }
      else Interval.top
    let gs := extractGuardsFromCmp fr 0 1 .lt 0 1 3
    let ivBody := queryGuard loopHdrCfg loopHdrDomTree fr gs 2 0
    let ivExit := queryGuard loopHdrCfg loopHdrDomTree fr gs 3 0
    ivBody = { known := true, lo := 0, hi := 9 } ∧
    ivExit = { known := true, lo := 0, hi := 100 } ∧
    foldSignedCmp .lt ivBody (fr 1) = some true ∧
    foldSignedCmp .ge ivBody (fr 1) = some false ∧
    foldSignedCmp .lt ivExit (fr 1) = none := by
  decide

theorem exec_witness_eval_guarded_op_safe_i62 :
    evalGuardedOp .add { known := true, lo := 0, hi := 9 } { known := true, lo := 0, hi := 10 }
      = some (0, 19) ∧
    evalGuardedOp .mul { known := true, lo := -100, hi := 100 } { known := true, lo := 0, hi := 50 }
      = some (-5000, 5000) := by
  decide

end ZedVerify.EdgeDominanceBranchGuardSound

/-! ============================================================================
    Part 8: Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.rgEdgeDomBlk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.rgEdgeDomBlk_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.rgEdgeDomBlk_post_def_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.rgEdgeDomBlk_post_def_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.and_join_edge_dom_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.and_join_edge_dom_chain

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.extractGuardsFromCmp_true_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.extractGuardsFromCmp_true_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.extractGuardsFromCmp_false_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.extractGuardsFromCmp_false_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.queryGuard_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.queryGuard_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.foldSignedCmp_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.foldSignedCmp_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.evalGuardedOp_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.evalGuardedOp_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.ssa_step_progress' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.ssa_step_progress

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.edge_dom_guard_holds_at_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.edge_dom_guard_holds_at_state

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.static_cmp_fold_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.static_cmp_fold_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.checked_op_strip_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.checked_op_strip_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.edge_dominance_branch_guard_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.edge_dominance_branch_guard_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_while_and_merge_exit_dom_alone_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_while_and_merge_exit_dom_alone_unsound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_while_and_merge_exit_miscompiles_cmp_fold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_while_and_merge_exit_miscompiles_cmp_fold

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_merge_exit_dominated_successor_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_merge_exit_dominated_successor_unsound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_entry_block_dst_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_entry_block_dst_unsound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_equal_branch_targets_tb_eq_fb_unsound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_equal_branch_targets_tb_eq_fb_unsound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_diamond_merge_omitting_pred_check_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_diamond_merge_omitting_pred_check_unsound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_backedge_phi_redef_at_dst_unsound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_backedge_phi_redef_at_dst_unsound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_unsigned_cmp_negative_rhs_unsound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_unsigned_cmp_negative_rhs_unsound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_one_sided_interval_cmp_fold_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.neg_ctrl_one_sided_interval_cmp_fold_unsound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.pos_ctrl_loop_header_backedge_accepted_and_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.pos_ctrl_loop_header_backedge_accepted_and_sound

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.exec_witness_loop_body_narrow_and_fold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.exec_witness_loop_body_narrow_and_fold

/-- info: 'ZedVerify.EdgeDominanceBranchGuardSound.exec_witness_eval_guarded_op_safe_i62' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.EdgeDominanceBranchGuardSound.exec_witness_eval_guarded_op_safe_i62
