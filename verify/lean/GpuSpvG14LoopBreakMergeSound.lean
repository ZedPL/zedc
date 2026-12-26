/-
  CLAUDE_AUDIT G14 & G16 — SPIR-V Structured CFG Loop-Break Post-Exit Merge Block
  Validity & No-Regression Soundness (`verify/lean/GpuSpvG14LoopBreakMergeSound.lean`).

  MECHANIZED MODEL PROOF NOTICE (per CLAUDE_AUDIT L1):
  This file is a mechanized Lean 4.36 formal model proof of the SPIR-V structured CFG
  loop-break post-exit merge selection and construct-exit verification passes/invariants
  implemented in Zed's GPU SPIR-V backend:
    * `zed/backend/gpu_full/zir_spv_cfg_check.zed`
      - `is_back`, `in_dr`, `encl_loop_hdr`, `sel_edge_ok`, `sel_cand_valid`
      - `lc_edge_ok`, `loop_cand_check`, `loop_branch_hits`, `loop_branches_ok`
      - `spv_pdom_loop_merge`, `spv_select_loop_merge`, `spv_select_merge`
    * `zed/backend/gpu_full/zir_spv_cfg_verify.zed`
      - `build_cfg_graph`, `cfg_reach`, `cfg_eok`, `build_loop_reach`,
        `cfg_check_sel`, `spv_cfg_ok`
    * `zed/backend/gpu_full/zir_to_gpu_helpers.zed`
      - `nat_loop_exit`, `init_loops_cfg`, `zir_build_spv_cfg` (merge-block claiming
        and synthetic continue/trampoline/unreachable nodes `GH[#sc]`, `GH[#ss]`, `GH[#su]`)
    * RTG test suites:
      - `zed/backend/gpu_full/tests/audit_g14_g13_spv_cuda_rtg_tests.zed`
      - `zed/backend/gpu_full/tests/audit_claude_g16_spv_nested_break_and_cleanup_rtg_tests.zed`

  What is proved (pure Lean 4.36 `Init`, zero extra imports, `--trust=0`):
    1. Finite SPIR-V CFG, walks, walk-based dominance, avoiding-node reachability
       (`cfg_reach`), dominated back-edges (`is_back`), and non-back-edge forward
       reachability (`fr.reach`), with exact equivalence
       `Dom G d v ↔ ¬ ReachAvoiding G (some d) entry v`.
    2. G14 Natural Loop Post-Exit Absorption (`lc_edge_ok` / `loop_cand_check`):
       - Extended loop region `ExtLoop = inLoop ∪ Absorbed` is dominated by `hdr`.
       - Single-Entry Invariant: every entry-to-`ExtLoop` walk first enters through `hdr`.
       - No Post-Merge Re-Entry: no forward walk from `cand = some m` enters `Absorbed`.
       - No Unstructured Re-Entry: no forward edge from `Absorbed` jumps back into `inLoop`.
       - Single-Exit Post-Exit Merge Gate: every forward edge leaving `ExtLoop` targets `m`
         (and when `cand = none`, no forward edge ever leaves `ExtLoop`).
       - Walk-Level Merge Gate: every forward walk starting in `ExtLoop` and ending outside
         `ExtLoop` must pass through `m`.
       - Back-Edge Containment: every back-edge from `ExtLoop` stays in `Dom(hdr) ∪ {cand}`
         (and in `Dom(hdr)` whenever `spv_pdom_loop_merge` selects a dominated post-exit merge).
    3. G14 + G16 Selection-Inside-Loop & Nested-Loop Enclosures (`sel_edge_ok`,
       `sel_cand_valid`, `loop_branch_hits`, `loop_branches_ok`):
       - Conservative extension of G14 inner-loop back-edges inside selections
         (`StrictDom G b h`) preserving single-entry dominance and structured exits
         `{cand, elm, elc}`.
       - G16 loop-local selection nesting invariant: no inner selection `c` dominated by
         outer selection `b` inside loop `(hdr, m)` may bypass `b`'s `m` or `continue` target.
       - Inner-loop branch scoping (`in_in` exclusion) soundness for nested loops.
    4. Post-Lowering Verifier (`spv_cfg_ok` / `cfg_check_sel` / `MergeUnique`):
       - Pairwise merge-block uniqueness across all reachable loop and selection headers.
       - First-exit theorem for lowered selections under G16 `elm`-exclusion (`InSelG16`).
       - Unified End-to-End G14 + G16 Master Soundness Theorem.
    5. Decidable executable validators (`execReachAvoiding`, `execDom`, `execFwdReach`,
       `execLcEdgeOk`, `execLoopCandCheck`, `execSelEdgeOk`, `execLoopBranchesOk`,
       `execMergeUnique`, `execCfgCheckSel`, `execSpvCfgOk`) with formal soundness bridges.
    6. Concrete Positive Witnesses (all 4 real Zed RTG positive graphs: G14 loop-break merge,
       G14 loop-in-if-arm, G16 nested-loop break, G16 nested-loop break with post-merge block)
       AND 7 Negative Counterexample Theorems proving every bug class is strictly rejected.
-/

namespace ZedVerify.GpuSpvG14LoopBreakMergeSound

/-! ============================================================================
    PART 1: FINITE SPIR-V CFG, WALKS, DOMINANCE, BACK-EDGES & FORWARD REACH
    ============================================================================ -/

/-- Basic-block terminator matching `zir_spv_cfg_check.zed` / `zir_spv_cfg_verify.zed`. -/
inductive Term where
  | ret
  | jmp (t0 : Nat)
  | brIf (t0 t1 : Nat)
  deriving DecidableEq, Repr

/-- Outgoing successor targets of a terminator. -/
def Term.targets : Term → List Nat
  | .ret        => []
  | .jmp t0     => [t0]
  | .brIf t0 t1 => [t0, t1]

/-- Finite control-flow graph with `numBlocks` nodes (`0 .. numBlocks - 1`). -/
structure SpvCfg where
  numBlocks : Nat
  entry     : Nat := 0
  entryLt   : entry < numBlocks
  term      : Nat → Term

/-- Directed CFG edge `u → v` between in-bounds blocks. -/
def SpvCfg.Edge (G : SpvCfg) (u v : Nat) : Prop :=
  u < G.numBlocks ∧ v < G.numBlocks ∧ v ∈ (G.term u).targets

/-- Non-empty directed walk from `u` to `v`, recording every visited block. -/
inductive Walk (G : SpvCfg) : Nat → Nat → List Nat → Prop where
  | single {u : Nat} (hu : u < G.numBlocks) : Walk G u u [u]
  | cons {u w v : Nat} {p : List Nat}
      (he : G.Edge u w) (hw : Walk G w v p) : Walk G u v (u :: p)

/-- Standard reachability `u ~> v` in `G`. -/
def Reach (G : SpvCfg) (u v : Nat) : Prop :=
  ∃ p, Walk G u v p

/-- Reachability `u ~> v` avoiding optional skipped block `skip`
    (exact relational model of `cfg_reach(g, skip)` in `zir_spv_cfg_verify.zed`). -/
def ReachAvoiding (G : SpvCfg) (skip : Option Nat) (u v : Nat) : Prop :=
  ∃ p, Walk G u v p ∧ ∀ x, skip = some x → x ∉ p

/-- Walk-based dominance: `d` dominates `v` iff every walk from `G.entry` to `v` visits `d`. -/
def Dom (G : SpvCfg) (d v : Nat) : Prop :=
  ∀ p, Walk G G.entry v p → d ∈ p

/-- Strict dominance: `d` dominates `v` and `d ≠ v`. -/
def StrictDom (G : SpvCfg) (d v : Nat) : Prop :=
  Dom G d v ∧ d ≠ v

/-- Dominated natural loop back-edge `u → v` (matches `is_back(dom, u, v)`). -/
def IsBackEdge (G : SpvCfg) (u v : Nat) : Prop :=
  G.Edge u v ∧ Dom G v u

/-- Forward (non-back) CFG edge `u → v` (matches `fwd_edge` in `spv_build_fwd_reach`). -/
def FwdEdge (G : SpvCfg) (u v : Nat) : Prop :=
  G.Edge u v ∧ ¬ Dom G v u

/-- Non-empty walk traversing only forward (non-back) edges. -/
inductive FwdWalk (G : SpvCfg) : Nat → Nat → List Nat → Prop where
  | single {u : Nat} (hu : u < G.numBlocks) : FwdWalk G u u [u]
  | cons {u w v : Nat} {p : List Nat}
      (he : FwdEdge G u w) (hw : FwdWalk G w v p) : FwdWalk G u v (u :: p)

/-- Forward-edge reachability `u ~>_fwd v` (matches `fr.reach[u, v]` in `spv_build_fwd_reach`). -/
def FwdReach (G : SpvCfg) (u v : Nat) : Prop :=
  ∃ p, FwdWalk G u v p

/-- Dominance region strictly before optional merge `m` (matches `in_dr(dom, h, m, u)`). -/
def InDr (G : SpvCfg) (h : Nat) (m : Option Nat) (u : Nat) : Prop :=
  Dom G h u ∧ ∀ mv, m = some mv → u ≠ mv ∧ ¬ Dom G mv u

/-! --- Basic Walk & Reachability Lemmas --- -/

theorem walk_head_mem {G : SpvCfg} {u v : Nat} {p : List Nat} (h : Walk G u v p) : u ∈ p := by
  cases h <;> exact List.Mem.head _

theorem walk_last_mem {G : SpvCfg} {u v : Nat} {p : List Nat} (h : Walk G u v p) : v ∈ p := by
  induction h with
  | single _ => exact List.Mem.head _
  | cons _ _ ih => exact List.Mem.tail _ ih

theorem walk_start_lt {G : SpvCfg} {u v : Nat} {p : List Nat} (h : Walk G u v p) :
    u < G.numBlocks := by
  cases h with
  | single hu => exact hu
  | cons he _ => exact he.1

theorem walk_end_lt {G : SpvCfg} {u v : Nat} {p : List Nat} (h : Walk G u v p) :
    v < G.numBlocks := by
  induction h with
  | single hu => exact hu
  | cons _ _ ih => exact ih

theorem walk_mem_lt {G : SpvCfg} {u v z : Nat} {p : List Nat}
    (h : Walk G u v p) (hz : z ∈ p) : z < G.numBlocks := by
  induction h with
  | single hu =>
    cases hz with
    | head => exact hu
    | tail _ h' => cases h'
  | cons he _ ih =>
    cases hz with
    | head => exact he.1
    | tail _ h' => exact ih h'

theorem walk_append {G : SpvCfg} {u w v : Nat} {p q : List Nat}
    (h1 : Walk G u w p) (h2 : Walk G w v q) :
    ∃ r, Walk G u v r ∧ ∀ z, z ∈ r → z ∈ p ∨ z ∈ q := by
  induction h1 with
  | single _ => exact ⟨q, h2, fun _ hz => Or.inr hz⟩
  | cons he _ ih =>
    rcases ih h2 with ⟨r, hr, hmem⟩
    refine ⟨_ :: r, Walk.cons he hr, fun z hz => ?_⟩
    cases hz with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ hzr =>
      rcases hmem z hzr with hp | hq
      · exact Or.inl (List.Mem.tail _ hp)
      · exact Or.inr hq

/-- Splitting a walk at any visited vertex `z ∈ p` produces a prefix `u ~> z` and suffix `z ~> v`. -/
theorem walk_split {G : SpvCfg} {u v z : Nat} {p : List Nat}
    (hw : Walk G u v p) (hz : z ∈ p) :
    ∃ p1 p2, Walk G u z p1 ∧ Walk G z v p2 ∧
      (∀ x, x ∈ p1 → x ∈ p) ∧ (∀ x, x ∈ p2 → x ∈ p) := by
  induction hw with
  | single hu =>
    cases hz with
    | head =>
      exact ⟨[_], [_], Walk.single hu, Walk.single hu, fun _ h => h, fun _ h => h⟩
    | tail _ h' => cases h'
  | cons he hw ih =>
    cases hz with
    | head =>
      refine ⟨[_], _ :: _, Walk.single he.1, Walk.cons he hw, ?_, fun _ h => h⟩
      intro _ h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => cases h'
    | tail _ hzp =>
      rcases ih hzp with ⟨p1, p2, hp1, hp2, hs1, hs2⟩
      refine ⟨_ :: p1, p2, Walk.cons he hp1, hp2, ?_, fun x hx => List.Mem.tail _ (hs2 x hx)⟩
      intro x hx
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hx1 => exact List.Mem.tail _ (hs1 x hx1)

/-- First-exit lemma: if a walk starts in predicate `P` and ends outside `P`, there is a first
    crossing edge `x → y` with `P x`, `¬ P y`, and `x, y ∈ p`. -/
theorem walk_first_exit {G : SpvCfg} {P : Nat → Prop} [DecidablePred P]
    {u v : Nat} {p : List Nat}
    (hw : Walk G u v p) (hu : P u) (hv : ¬ P v) :
    ∃ x y, G.Edge x y ∧ P x ∧ ¬ P y ∧ x ∈ p ∧ y ∈ p := by
  induction hw with
  | single _ => exact False.elim (hv hu)
  | cons he hw ih =>
    rename_i a b c rest
    by_cases hb : P b
    · rcases ih hb hv with ⟨x, y, hxy, hx, hy, hxp, hyp⟩
      exact ⟨x, y, hxy, hx, hy, List.Mem.tail _ hxp, List.Mem.tail _ hyp⟩
    · exact ⟨a, b, he, hu, hb, List.Mem.head _, List.Mem.tail _ (walk_head_mem hw)⟩

/-- First-entry lemma (dual of first-exit): if a walk starts outside `P` and ends in `P`,
    there is an edge `x → y` with `¬ P x` and `P y`. -/
theorem walk_first_entry {G : SpvCfg} {P : Nat → Prop} [DecidablePred P]
    {u v : Nat} {p : List Nat}
    (hw : Walk G u v p) (hu : ¬ P u) (hv : P v) :
    ∃ x y, G.Edge x y ∧ ¬ P x ∧ P y ∧ x ∈ p ∧ y ∈ p := by
  induction hw with
  | single _ => exact False.elim (hu hv)
  | cons he hw ih =>
    rename_i a b c rest
    by_cases hb : P b
    · exact ⟨a, b, he, hu, hb, List.Mem.head _, List.Mem.tail _ (walk_head_mem hw)⟩
    · rcases ih hb hv with ⟨x, y, hxy, hx, hy, hxp, hyp⟩
      exact ⟨x, y, hxy, hx, hy, List.Mem.tail _ hxp, List.Mem.tail _ hyp⟩

theorem reach_refl {G : SpvCfg} {u : Nat} (hu : u < G.numBlocks) : Reach G u u :=
  ⟨[u], Walk.single hu⟩

theorem reach_step {G : SpvCfg} {u w v : Nat} (h1 : Reach G u w) (he : G.Edge w v) :
    Reach G u v := by
  rcases h1 with ⟨p, hp⟩
  rcases walk_append hp (Walk.cons he (Walk.single he.2.1)) with ⟨r, hr, _⟩
  exact ⟨r, hr⟩

theorem reach_trans {G : SpvCfg} {u w v : Nat} (h1 : Reach G u w) (h2 : Reach G w v) :
    Reach G u v := by
  rcases h1 with ⟨p, hp⟩; rcases h2 with ⟨q, hq⟩
  rcases walk_append hp hq with ⟨r, hr, _⟩
  exact ⟨r, hr⟩

theorem reachAvoiding_to_reach {G : SpvCfg} {skip : Option Nat} {u v : Nat}
    (h : ReachAvoiding G skip u v) : Reach G u v :=
  let ⟨p, hp, _⟩ := h; ⟨p, hp⟩

theorem reachAvoiding_none_iff {G : SpvCfg} {u v : Nat} :
    ReachAvoiding G none u v ↔ Reach G u v :=
  ⟨reachAvoiding_to_reach, fun ⟨p, hp⟩ => ⟨p, hp, fun _ h => by cases h⟩⟩

theorem reachAvoiding_ne_dst {G : SpvCfg} {x u v : Nat}
    (h : ReachAvoiding G (some x) u v) : v ≠ x := by
  rcases h with ⟨p, hp, ha⟩
  intro heq; subst heq; exact ha v rfl (walk_last_mem hp)

theorem reachAvoiding_step {G : SpvCfg} {x u w v : Nat}
    (h : ReachAvoiding G (some x) u w) (he : G.Edge w v) (hne : v ≠ x) :
    ReachAvoiding G (some x) u v := by
  rcases h with ⟨p, hp, ha⟩
  have hv_walk : Walk G w v [w, v] := Walk.cons he (Walk.single he.2.1)
  rcases walk_append hp hv_walk with ⟨r, hr, hmem⟩
  refine ⟨r, hr, fun y hy hyr => ?_⟩
  cases hy
  rcases hmem x hyr with hxp | hxq
  · exact ha x rfl hxp
  · cases hxq with
    | head => exact ha x rfl (walk_last_mem hp)
    | tail _ h2 =>
      cases h2 with
      | head => exact hne rfl
      | tail _ h3 => cases h3

theorem reachAvoiding_trans {G : SpvCfg} {skip : Option Nat} {u w v : Nat}
    (h1 : ReachAvoiding G skip u w) (h2 : ReachAvoiding G skip w v) :
    ReachAvoiding G skip u v := by
  rcases h1 with ⟨p, hp, ha1⟩; rcases h2 with ⟨q, hq, ha2⟩
  rcases walk_append hp hq with ⟨r, hr, hmem⟩
  refine ⟨r, hr, fun x hx hxr => ?_⟩
  rcases hmem x hxr with hxp | hxq
  · exact ha1 x hx hxp
  · exact ha2 x hx hxq

/-! --- Dominance Theorems & Exact Bridge to `ReachAvoiding` (`cfg_reach`) --- -/

theorem dom_refl {G : SpvCfg} (v : Nat) : Dom G v v :=
  fun _ hw => walk_last_mem hw

theorem dom_entry {G : SpvCfg} (v : Nat) : Dom G G.entry v :=
  fun _ hw => walk_head_mem hw

theorem dom_trans {G : SpvCfg} {a b c : Nat} (hab : Dom G a b) (hbc : Dom G b c) :
    Dom G a c := by
  intro p hw
  have hbp : b ∈ p := hbc p hw
  rcases walk_split hw hbp with ⟨p1, _, hp1, _, hs1, _⟩
  exact hs1 a (hab p1 hp1)

/-- Exact equivalence between walk-based dominance and avoiding-node reachability
    (justifies `gi(ns, u, 0) == 0` in `zir_spv_cfg_verify.zed`). -/
theorem dom_iff_not_reachAvoiding {G : SpvCfg} {d v : Nat} :
    Dom G d v ↔ ¬ ReachAvoiding G (some d) G.entry v := by
  constructor
  · intro hdom ⟨p, hp, ha⟩
    exact ha d rfl (hdom p hp)
  · intro hno p hp
    by_cases hd : d ∈ p
    · exact hd
    · exact False.elim (hno ⟨p, hp, fun x hx => by cases hx; exact hd⟩)

/-- If `d` dominates `v` and `u → v` is an edge, then either `d = v` or `d` dominates `u`. -/
theorem dom_pred_or_eq {G : SpvCfg} {d u v : Nat}
    (hdom : Dom G d v) (he : G.Edge u v) : d = v ∨ Dom G d u := by
  by_cases hdv : d = v
  · exact Or.inl hdv
  · right
    intro p hp
    rcases walk_append hp (Walk.cons he (Walk.single he.2.1)) with ⟨r, hr, hmem⟩
    have hdr : d ∈ r := hdom r hr
    rcases hmem d hdr with hdp | hdq
    · exact hdp
    · cases hdq with
      | head => exact walk_last_mem hp
      | tail _ h2 =>
        cases h2 with
        | head => exact False.elim (hdv rfl)
        | tail _ h3 => cases h3

/-- Forward walk embeds into a regular walk. -/
theorem fwdWalk_to_walk {G : SpvCfg} {u v : Nat} {p : List Nat}
    (hw : FwdWalk G u v p) : Walk G u v p := by
  induction hw with
  | single hu => exact Walk.single hu
  | cons he _ ih => exact Walk.cons he.1 ih

theorem fwdReach_refl {G : SpvCfg} {u : Nat} (hu : u < G.numBlocks) : FwdReach G u u :=
  ⟨[u], FwdWalk.single hu⟩

theorem fwdReach_step {G : SpvCfg} {u w v : Nat}
    (h1 : FwdReach G u w) (he : FwdEdge G w v) : FwdReach G u v := by
  rcases h1 with ⟨p, hp⟩
  have hstep : ∀ {a b c : Nat} {q : List Nat},
      FwdWalk G a b q → FwdEdge G b c → FwdReach G a c := by
    intro a b c q hq
    induction hq with
    | single _ => intro hbc; exact ⟨[_, c], FwdWalk.cons hbc (FwdWalk.single hbc.1.2.1)⟩
    | cons hed _ ih =>
      intro hbc
      rcases ih hbc with ⟨r, hr⟩
      exact ⟨_ :: r, FwdWalk.cons hed hr⟩
  exact hstep hp he

theorem fwdReach_trans {G : SpvCfg} {u w v : Nat}
    (h1 : FwdReach G u w) (h2 : FwdReach G w v) : FwdReach G u v := by
  rcases h1 with ⟨p, hp⟩
  induction hp with
  | single _ => exact h2
  | cons he _ ih =>
    rcases ih h2 with ⟨r, hr⟩
    exact ⟨_ :: r, FwdWalk.cons he hr⟩

theorem fwdReach_subset_reach {G : SpvCfg} {u v : Nat} (h : FwdReach G u v) : Reach G u v :=
  let ⟨p, hp⟩ := h; ⟨p, fwdWalk_to_walk hp⟩

/-- First-exit lemma for forward walks: if a forward walk starts in `P` and ends outside `P`,
    there is a forward edge `x → y` crossing from `P` to `¬ P`. -/
theorem fwdWalk_first_exit {G : SpvCfg} {P : Nat → Prop} [DecidablePred P]
    {u v : Nat} {p : List Nat}
    (hw : FwdWalk G u v p) (hu : P u) (hv : ¬ P v) :
    ∃ x y, FwdEdge G x y ∧ P x ∧ ¬ P y ∧ x ∈ p ∧ y ∈ p := by
  induction hw with
  | single _ => exact False.elim (hv hu)
  | cons he hw ih =>
    rename_i a b c rest
    by_cases hb : P b
    · rcases ih hb hv with ⟨x, y, hxy, hx, hy, hxp, hyp⟩
      exact ⟨x, y, hxy, hx, hy, List.Mem.tail _ hxp, List.Mem.tail _ hyp⟩
    · exact ⟨a, b, he, hu, hb, List.Mem.head _, List.Mem.tail _ (walk_head_mem (fwdWalk_to_walk hw))⟩

/-! ============================================================================
    PART 2: NATURAL LOOPS, POST-EXIT ABSORPTION REGION & G14 SOUNDNESS
    ============================================================================ -/

/-- Natural loop specification matching `nat_loop_exit` in `zir_to_gpu_helpers.zed`
    and `spv_select_loop_merge` in `zir_spv_cfg_check.zed`. -/
structure NatLoop (G : SpvCfg) where
  hdr       : Nat
  hdrLt     : hdr < G.numBlocks
  inLoop    : Nat → Bool
  exits     : List Nat
  hdrIn     : inLoop hdr = true
  inLoopLt  : ∀ u, inLoop u = true → u < G.numBlocks
  inLoopDom : ∀ u, inLoop u = true → Dom G hdr u
  /-- Every outgoing edge from `inLoop` either stays in `inLoop` or targets a listed exit. -/
  exitCover : ∀ u v, inLoop u = true → G.Edge u v → inLoop v = true ∨ v ∈ exits
  /-- Every listed exit is outside `inLoop` and in-bounds. -/
  exitOut   : ∀ e, e ∈ exits → e < G.numBlocks ∧ inLoop e = false

/-- Relational formalization of `lc_edge_ok` (`zir_spv_cfg_check.zed:197-203`).
    An edge `u → t` leaving an absorbed post-exit block `u` is valid for `(hdr, cand)` iff:
    (1) `u → t` is a back-edge whose target is dominated by `hdr`, OR
    (2) `t` equals the merge candidate `cand`, OR
    (3) `t` is outside `inLoop`, dominated by `hdr`, and not forward-reachable from `cand`. -/
def LcEdgeOk (G : SpvCfg) (L : NatLoop G) (cand : Option Nat) (u t : Nat) : Prop :=
  (IsBackEdge G u t ∧ Dom G L.hdr t) ∨
  (cand = some t) ∨
  (L.inLoop t = false ∧ Dom G L.hdr t ∧ ∀ m, cand = some m → ¬ FwdReach G m t)

/-- Relational formalization of `loop_cand_check` (`zir_spv_cfg_check.zed:207-256`).
    `absorbed : Nat → Bool` is the BFS-visited set `vis` of post-exit blocks absorbed
    into loop `L` before reaching `cand` (`none` = `-1` unreachable merge, `some m` = merge block `m`). -/
structure LoopCandValid (G : SpvCfg) (L : NatLoop G) (cand : Option Nat) where
  absorbed  : Nat → Bool
  /-- Merge block `m` (if present) is in-bounds and outside `inLoop` (matches `spv_pdom_loop_merge`). -/
  candOut   : ∀ m, cand = some m → m < G.numBlocks ∧ L.inLoop m = false
  /-- Absorbed blocks are in-bounds, outside `inLoop`, dominated by `hdr`, not `cand`,
      and not forward-reachable from `cand`. -/
  absBounds : ∀ u, absorbed u = true →
    u < G.numBlocks ∧ L.inLoop u = false ∧ Dom G L.hdr u ∧ cand ≠ some u ∧
    (∀ m, cand = some m → ¬ FwdReach G m u)
  /-- Seed check (lines 217-234): every exit `e ∈ L.exits` either equals `cand` or is seeded in `absorbed`. -/
  seedOk    : ∀ e, e ∈ L.exits → cand = some e ∨ absorbed e = true
  /-- Hit check (line 235): when `cand = some m`, at least one exit reaches `m` (directly or forward). -/
  hasHit    : ∀ m, cand = some m → ∃ e, e ∈ L.exits ∧ (e = m ∨ FwdReach G e m)
  /-- BFS edge check (lines 245-251): every edge from an absorbed block satisfies `LcEdgeOk`,
      and every non-back, non-`cand` successor is also absorbed. -/
  bfsEdgeOk : ∀ u t, absorbed u = true → G.Edge u t → LcEdgeOk G L cand u t
  bfsClosed : ∀ u t, absorbed u = true → FwdEdge G u t → cand ≠ some t → absorbed t = true

/-- Extended loop region `ExtLoop = inLoop ∪ absorbed`: all blocks belonging to the natural
    loop body plus all post-exit break blocks absorbed before merge `cand`. -/
def ExtLoop {G : SpvCfg} {L : NatLoop G} {cand : Option Nat}
    (V : LoopCandValid G L cand) (u : Nat) : Bool :=
  L.inLoop u || V.absorbed u

/-! --- Core G14 Loop-Break Post-Exit Soundness Theorems --- -/

/-- **Theorem 2.1 (Extended Loop Region Dominance)**:
    Every block in `ExtLoop = inLoop ∪ absorbed` is dominated by the loop header `L.hdr`. -/
theorem extLoop_dom {G : SpvCfg} {L : NatLoop G} {cand : Option Nat}
    (V : LoopCandValid G L cand) {u : Nat} (hu : ExtLoop V u = true) :
    Dom G L.hdr u := by
  unfold ExtLoop at hu
  cases h1 : L.inLoop u
  · rw [h1] at hu; simp at hu
    exact (V.absBounds u hu).2.2.1
  · exact L.inLoopDom u h1

/-- **Theorem 2.2 (Merge Block Excluded from Extended Loop Region)**:
    The selected post-exit merge block `m` never lies inside `ExtLoop`. -/
theorem cand_not_in_extLoop {G : SpvCfg} {L : NatLoop G} {m : Nat}
    (V : LoopCandValid G L (some m)) : ExtLoop V m = false := by
  unfold ExtLoop
  have h1 : L.inLoop m = false := (V.candOut m rfl).2
  have h2 : V.absorbed m = false := by
    cases hab : V.absorbed m
    · rfl
    · exact False.elim ((V.absBounds m hab).2.2.2.1 rfl)
  rw [h1, h2]; rfl

/-- **Theorem 2.3 (Single-Entry Invariant for Extended Loop Region)**:
    Any walk from `G.entry` to any block `u ∈ ExtLoop` (whether in `inLoop` or in the
    post-exit break-absorption region `absorbed`) MUST visit `L.hdr`. -/
theorem extLoop_single_entry {G : SpvCfg} {L : NatLoop G} {cand : Option Nat}
    (V : LoopCandValid G L cand) {u : Nat} {p : List Nat}
    (hu : ExtLoop V u = true) (hw : Walk G G.entry u p) :
    L.hdr ∈ p :=
  extLoop_dom V hu p hw

/-- **Theorem 2.4 (No Side-Entry Edge into Non-Header `ExtLoop` Block)**:
    If an edge `x → y` enters `ExtLoop` at a non-header block (`y ≠ L.hdr`), then `L.hdr`
    already dominates `x` (so `x` cannot be reached from `G.entry` without first visiting `L.hdr`). -/
theorem extLoop_no_side_entry {G : SpvCfg} {L : NatLoop G} {cand : Option Nat}
    (V : LoopCandValid G L cand) {x y : Nat}
    (hy : ExtLoop V y = true) (hne : y ≠ L.hdr) (he : G.Edge x y) :
    Dom G L.hdr x := by
  rcases dom_pred_or_eq (extLoop_dom V hy) he with heq | hdomx
  · exact False.elim (hne heq.symm)
  · exact hdomx

/-- **Theorem 2.5 (No Post-Merge Re-Entry into Absorption Region)**:
    No forward walk starting at the post-exit merge block `m` can ever reach any absorbed
    post-exit block `u ∈ V.absorbed`. -/
theorem no_post_merge_reentry {G : SpvCfg} {L : NatLoop G} {m u : Nat}
    (V : LoopCandValid G L (some m)) (hu : V.absorbed u = true) :
    ¬ FwdReach G m u :=
  (V.absBounds u hu).2.2.2.2 m rfl

/-- **Theorem 2.6 (No Unstructured Forward Re-Entry from Post-Exit into Natural Loop)**:
    No forward (non-back) edge from an absorbed post-exit block `u` can jump back into `L.inLoop`. -/
theorem no_fwd_reentry_into_natLoop {G : SpvCfg} {L : NatLoop G} {cand : Option Nat}
    (V : LoopCandValid G L cand) {u t : Nat}
    (hu : V.absorbed u = true) (hfwd : FwdEdge G u t) :
    L.inLoop t = false := by
  rcases V.bfsEdgeOk u t hu hfwd.1 with hback | hcand | hrest
  · exact False.elim (hfwd.2 hback.1.2)
  · exact (V.candOut t hcand).2
  · exact hrest.1

/-- **Theorem 2.7 (G14 Single-Exit Closure for Forward Edges Leaving `ExtLoop`)**:
    Every forward (non-back) edge `u → v` leaving `ExtLoop` (`ExtLoop V u = true` and
    `ExtLoop V v = false`) MUST target the selected post-exit merge block `m` (`cand = some v`). -/
theorem extLoop_fwd_exit_eq_cand {G : SpvCfg} {L : NatLoop G} {cand : Option Nat}
    (V : LoopCandValid G L cand) {u v : Nat}
    (hu : ExtLoop V u = true) (hv : ExtLoop V v = false) (hfwd : FwdEdge G u v) :
    cand = some v := by
  unfold ExtLoop at hu hv
  have hv_il : L.inLoop v = false := by
    cases h : L.inLoop v
    · rfl
    · rw [h] at hv; simp at hv
  have hv_ab : V.absorbed v = false := by
    cases h : V.absorbed v
    · rfl
    · rw [h] at hv; simp at hv
  cases hu_il : L.inLoop u
  · rw [hu_il] at hu; simp at hu
    by_cases hcv : cand = some v
    · exact hcv
    · have habv : V.absorbed v = true := V.bfsClosed u v hu hfwd hcv
      rw [hv_ab] at habv; cases habv
  · rcases L.exitCover u v hu_il hfwd.1 with hvin | hvex
    · rw [hv_il] at hvin; cases hvin
    · rcases V.seedOk v hvex with hcv | habv
      · exact hcv
      · rw [hv_ab] at habv; cases habv

/-- **Theorem 2.8 (G14 Unreachable-Merge Closure)**:
    When `cand = none` (`-1`, unreachable merge), NO forward edge can ever leave `ExtLoop`. -/
theorem extLoop_unreachable_no_fwd_exit {G : SpvCfg} {L : NatLoop G}
    (V : LoopCandValid G L none) {u v : Nat}
    (hu : ExtLoop V u = true) (hfwd : FwdEdge G u v) :
    ExtLoop V v = true := by
  cases hv : ExtLoop V v
  · have h := extLoop_fwd_exit_eq_cand V hu hv hfwd
    cases h
  · rfl

/-- **Theorem 2.9 (G14 Walk-Level Post-Exit Merge Gate)**:
    Every forward walk starting inside `ExtLoop` and ending at any block `w ∉ ExtLoop`
    MUST pass through the post-exit merge block `m` (`m ∈ p`). -/
theorem extLoop_fwd_walk_passes_merge {G : SpvCfg} {L : NatLoop G} {m : Nat}
    (V : LoopCandValid G L (some m)) {u w : Nat} {p : List Nat}
    (hw : FwdWalk G u w p) (hu : ExtLoop V u = true) (hwn : ExtLoop V w = false) :
    m ∈ p := by
  have hwn' : ¬ (ExtLoop V w = true) := by rw [hwn]; decide
  rcases fwdWalk_first_exit (P := fun x => ExtLoop V x = true) hw hu hwn' with
    ⟨x, y, hxy, hx, hy, _, hyp⟩
  have hyf : ExtLoop V y = false := by
    cases h : ExtLoop V y
    · rfl
    · exact False.elim (hy h)
  have hcm : some m = some y := extLoop_fwd_exit_eq_cand V hx hyf hxy
  injection hcm with hmy
  subst hmy
  exact hyp

/-- **Theorem 2.10 (G14 Back-Edge Containment)**:
    Every back-edge `u → t` originating in `ExtLoop` targets either a block dominated by
    `L.hdr` or the merge block `cand`. -/
theorem extLoop_back_edge_dom_hdr_or_cand {G : SpvCfg} {L : NatLoop G} {cand : Option Nat}
    (V : LoopCandValid G L cand) {u t : Nat}
    (hu : ExtLoop V u = true) (hback : IsBackEdge G u t) :
    Dom G L.hdr t ∨ cand = some t := by
  unfold ExtLoop at hu
  cases hu_il : L.inLoop u
  · rw [hu_il] at hu; simp at hu
    rcases V.bfsEdgeOk u t hu hback.1 with hb | hcand | hrest
    · exact Or.inl hb.2
    · exact Or.inr hcand
    · exact Or.inl hrest.2.1
  · rcases L.exitCover u t hu_il hback.1 with htin | htex
    · exact Or.inl (L.inLoopDom t htin)
    · rcases V.seedOk t htex with hcand | hab
      · exact Or.inr hcand
      · exact Or.inl (V.absBounds t hab).2.2.1

/-- **Corollary 2.11 (Post-Dominator Loop Merge Back-Edge Containment)**:
    When `cand = some m` is chosen by `spv_pdom_loop_merge` (`zir_spv_cfg_check.zed:367`,
    which enforces `Dom G L.hdr m`), EVERY back-edge from `ExtLoop` stays inside `Dom(L.hdr)`. -/
theorem extLoop_back_edge_dom_hdr_pdom {G : SpvCfg} {L : NatLoop G} {m : Nat}
    (V : LoopCandValid G L (some m)) (hdom_m : Dom G L.hdr m)
    {u t : Nat} (hu : ExtLoop V u = true) (hback : IsBackEdge G u t) :
    Dom G L.hdr t := by
  rcases extLoop_back_edge_dom_hdr_or_cand V hu hback with hdom | hcand
  · exact hdom
  · injection hcand with hmt; subst hmt; exact hdom_m

/-- **Theorem 2.12 (Reachability of Post-Exit Merge from Loop Header)**:
    Whenever `L.hdr` can reach an exit `e` that hits `m` (as guaranteed by `hasHit` when
    all exits are reachable from `L.hdr`), `L.hdr` can reach `m`. -/
theorem hdr_reaches_post_exit_merge {G : SpvCfg} {L : NatLoop G} {m : Nat}
    (V : LoopCandValid G L (some m))
    (hexReach : ∀ e, e ∈ L.exits → Reach G L.hdr e) :
    Reach G L.hdr m := by
  rcases V.hasHit m rfl with ⟨e, he, hhit⟩
  have hr : Reach G L.hdr e := hexReach e he
  rcases hhit with rfl | hfwd
  · exact hr
  · exact reach_trans hr (fwdReach_subset_reach hfwd)

/-! ============================================================================
    PART 3: SELECTIONS INSIDE LOOPS, NESTED LOOPS & G16 `loop_branches_ok`
    ============================================================================ -/

/-- Encoded edge target matching `zir_spv_cfg_check.zed` (`e < nb` for forward block `e`,
    `nb + h` for back-edge to loop header `h`, `2 * nb` for virtual unreachable exit `vx`). -/
inductive EncTarget where
  | blk (b : Nat)
  | back (h : Nat)
  | virtExit
  deriving DecidableEq, Repr

/-- Encodes CFG edge `u → t` using dominance back-edge classification (`is_back`). -/
def encodeEdge (isBackB : Nat → Nat → Bool) (u t : Nat) : EncTarget :=
  if isBackB u t then .back t else .blk t

/-- Legacy (Pre-G14) `sel_edge_ok`: omits inner-loop back-edges dominated by selection `b`. -/
def SelEdgeOkLegacy (G : SpvCfg) (b : Nat) (cand : EncTarget)
    (elc elm : Option EncTarget) (e : EncTarget) : Prop :=
  e = cand ∨
  elc = some e ∨
  elm = some e ∨
  (∃ v, e = .blk v ∧ v < G.numBlocks ∧ Dom G b v)

/-- G14 Fixed `sel_edge_ok` (`zir_spv_cfg_check.zed:83-88`):
    accepts forward blocks in `Dom(b)`, merge `cand`, enclosing loop `(elc, elm)`, AND
    inner-loop back-edges `.back h` with `Dom G b h` (strictly nested loop inside `if` arm). -/
def SelEdgeOkG14 (G : SpvCfg) (b : Nat) (cand : EncTarget)
    (elc elm : Option EncTarget) (e : EncTarget) : Prop :=
  SelEdgeOkLegacy G b cand elc elm e ∨
  (∃ h, e = .back h ∧ h < G.numBlocks ∧ Dom G b h)

/-- **Theorem 3.1 (G14 Selection Conservative Extension)**:
    Every edge accepted by legacy `sel_edge_ok` remains accepted under G14. -/
theorem selEdgeOk_conservative {G : SpvCfg} {b : Nat} {cand : EncTarget}
    {elc elm : Option EncTarget} {t : EncTarget}
    (h : SelEdgeOkLegacy G b cand elc elm t) :
    SelEdgeOkG14 G b cand elc elm t :=
  Or.inl h

/-- **Theorem 3.2 (G14 Inner-Loop Back-Edge Preserves Selection Dominance)**:
    Any edge accepted by G14 `SelEdgeOkG14` either targets one of the three structured
    exit targets `{cand, elc, elm}`, OR stays strictly inside `Dom(b)` (whether as a
    forward block `v` or as a back-edge to a loop header `h` dominated by `b`). -/
theorem selEdgeOkG14_dom_or_exit {G : SpvCfg} {b : Nat} {cand : EncTarget}
    {elc elm : Option EncTarget} {e : EncTarget}
    (h : SelEdgeOkG14 G b cand elc elm e) :
    (e = cand ∨ elc = some e ∨ elm = some e) ∨
    (∃ v, (e = .blk v ∨ e = .back v) ∧ v < G.numBlocks ∧ Dom G b v) := by
  rcases h with hleg | ⟨h, rfl, hlt, hdom⟩
  · rcases hleg with rfl | h1 | h2 | ⟨v, rfl, vlt, vdom⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inr (Or.inr h2))
    · exact Or.inr ⟨v, Or.inl rfl, vlt, vdom⟩
  · exact Or.inr ⟨h, Or.inr rfl, hlt, hdom⟩

/-- Relational formalization of G16 `loop_branch_hits` + `loop_branches_ok`
    (`zir_spv_cfg_check.zed:260-345`).
    For a loop `(hdr, m)` with loop-local selection branches `brs` (excluding branches inside
    any inner loop header `ih ∈ innerHs`, lines 301-310) and per-branch selected merge
    `selMerge : Nat → EncTarget`:
    1. Every loop-local branch `b ∈ brs` has a valid structured selection merge (`selValid b`).
    2. For any two distinct loop-local branches `b, c ∈ brs` with `Dom G b c`:
       - If `selMerge b = .blk m` and `selMerge c ≠ .blk m`, then NO block `u` in
         `InDr G c (rcBlk c) ∩ InDr G hdr m` has an edge targeting `.blk m` (mask bit 0).
       - If `selMerge b = .back hdr` and `selMerge c ≠ .back hdr`, then NO block `u` in
         `InDr G c (rcBlk c) ∩ InDr G hdr m` has an edge targeting `.back hdr` (mask bit 1). -/
def encTargetBlk : EncTarget → Option Nat
  | .blk v => some v
  | _      => none

structure LoopBranchesValid (G : SpvCfg) (hdr : Nat) (m : Option Nat)
    (innerHs : List Nat) (brs : List Nat) (selMerge : Nat → EncTarget)
    (isBackB : Nat → Nat → Bool) where
  /-- Inner loop headers are distinct from `hdr` and strictly inside `InDr G hdr m`. -/
  innerHsOk : ∀ ih, ih ∈ innerHs → ih ≠ hdr ∧ InDr G hdr m ih
  /-- Loop-local branches are distinct from `hdr`, inside `InDr G hdr m`, and not dominated
      by any inner loop header (`!in_in`, lines 302-309). -/
  brsScope  : ∀ b, b ∈ brs →
    b ≠ hdr ∧ InDr G hdr m b ∧ ∀ ih, ih ∈ innerHs → ¬ Dom G ih b
  /-- G16 Mask Bit 0: if outer branch `b` claims loop merge `m` and dominated inner branch `c`
      has a different merge `rc ≠ .blk mv`, no block in `InDr c rc ∩ InDr hdr m` may jump to `mv`. -/
  noMergeBypass : ∀ b c mv u t,
    b ∈ brs → c ∈ brs → b ≠ c → Dom G b c →
    m = some mv → selMerge b = .blk mv → selMerge c ≠ .blk mv →
    InDr G c (encTargetBlk (selMerge c)) u → InDr G hdr m u →
    G.Edge u t → encodeEdge isBackB u t ≠ .blk mv
  /-- G16 Mask Bit 1: if outer branch `b` claims loop continue `.back hdr` and dominated inner
      branch `c` has a different merge `rc ≠ .back hdr`, no block in `InDr c rc ∩ InDr hdr m`
      may jump to `.back hdr`. -/
  noContBypass : ∀ b c u t,
    b ∈ brs → c ∈ brs → b ≠ c → Dom G b c →
    selMerge b = .back hdr → selMerge c ≠ .back hdr →
    InDr G c (encTargetBlk (selMerge c)) u → InDr G hdr m u →
    G.Edge u t → encodeEdge isBackB u t ≠ .back hdr

/-- **Theorem 3.3 (G16 Nested-Selection Break/Continue Non-Bypass)**:
    Under `LoopBranchesValid`, if an outer selection `b` inside loop `(hdr, some mv)` claims
    loop merge `mv` (respectively continue `hdr`), then NO block inside a dominated inner
    selection `c` with a distinct merge can jump directly to `mv` (respectively `cont(hdr)`). -/
theorem g16_nested_sel_no_merge_bypass {G : SpvCfg} {hdr mv : Nat}
    {innerHs brs : List Nat} {selMerge : Nat → EncTarget} {isBackB : Nat → Nat → Bool}
    (H : LoopBranchesValid G hdr (some mv) innerHs brs selMerge isBackB)
    {b c u t : Nat}
    (hb : b ∈ brs) (hc : c ∈ brs) (hne : b ≠ c) (hdom : Dom G b c)
    (hmb : selMerge b = .blk mv) (hmc : selMerge c ≠ .blk mv)
    (huc : InDr G c (encTargetBlk (selMerge c)) u) (hul : InDr G hdr (some mv) u)
    (he : G.Edge u t) :
    encodeEdge isBackB u t ≠ .blk mv :=
  H.noMergeBypass b c mv u t hb hc hne hdom rfl hmb hmc huc hul he

/-- **Theorem 3.4 (Inner-Loop Branch Scoping Disjointness)**:
    Any branch `u` dominated by an inner loop header `ih ∈ innerHs` is automatically excluded
    from the outer loop's `brs` list, preventing false G16 conflicts between an inner loop's
    structured breaks (to the inner loop's own merge) and the outer loop's merge. -/
theorem inner_loop_branch_disjoint_from_outer {G : SpvCfg} {hdr : Nat} {m : Option Nat}
    {innerHs brs : List Nat} {selMerge : Nat → EncTarget} {isBackB : Nat → Nat → Bool}
    (H : LoopBranchesValid G hdr m innerHs brs selMerge isBackB)
    {ih u : Nat} (hih : ih ∈ innerHs) (hdom : Dom G ih u) :
    u ∉ brs := by
  intro hub
  exact (H.brsScope u hub).2.2 ih hih hdom

/-! ============================================================================
    PART 4: POST-LOWERING VERIFIER (`spv_cfg_ok` / `cfg_check_sel` / `MergeUnique`)
    ============================================================================ -/

/-- Lowered SPIR-V structured CFG matching `ZirSpvCfg` (`zir_to_gpu_helpers.zed` &
    `zir_spv_cfg_verify.zed`), over `nt = nb + syn_next.len` total nodes. -/
structure LoweredSpvCfg where
  cfg       : SpvCfg
  nb        : Nat
  nbLe      : nb ≤ cfg.numBlocks
  isLoopHdr : Nat → Bool
  loopMerge : Nat → Option Nat
  loopCont  : Nat → Option Nat
  selMerge  : Nat → Option Nat

/-- Pairwise merge-block uniqueness matching the `uniq` loop in `spv_cfg_ok`
    (`zir_spv_cfg_verify.zed:139-151`):
    every reachable loop header's `loopMerge` and every reachable selection header's `selMerge`
    are in-bounds and pairwise distinct (no two reachable constructs share a merge block, and
    a block that is both a loop header and a selection header has `loopMerge i ≠ selMerge i`). -/
structure MergeUnique (L : LoweredSpvCfg) : Prop where
  loopBounds : ∀ i m, i < L.nb → L.isLoopHdr i = true → Reach L.cfg L.cfg.entry i →
    L.loopMerge i = some m → m < L.cfg.numBlocks
  loopPresent : ∀ i, i < L.nb → L.isLoopHdr i = true → Reach L.cfg L.cfg.entry i →
    ∃ m, L.loopMerge i = some m
  selBounds : ∀ i m, i < L.nb → Reach L.cfg L.cfg.entry i →
    L.selMerge i = some m → m < L.cfg.numBlocks
  loopLoopDisj : ∀ i j m, i < L.nb → j < L.nb →
    L.isLoopHdr i = true → L.isLoopHdr j = true →
    Reach L.cfg L.cfg.entry i → Reach L.cfg L.cfg.entry j →
    L.loopMerge i = some m → L.loopMerge j = some m → i = j
  selSelDisj : ∀ i j m, i < L.nb → j < L.nb →
    Reach L.cfg L.cfg.entry i → Reach L.cfg L.cfg.entry j →
    L.selMerge i = some m → L.selMerge j = some m → i = j
  loopSelDisj : ∀ i j m, i < L.nb → j < L.nb →
    L.isLoopHdr i = true →
    Reach L.cfg L.cfg.entry i → Reach L.cfg L.cfg.entry j →
    L.loopMerge i = some m → L.selMerge j = some m → False

/-- Enclosing loop context `(eh, elm, elc)` for a selection header `s`
    (matches `en` loop in `cfg_check_sel`, `zir_spv_cfg_verify.zed:95-118`). -/
structure EnclLoop (G : SpvCfg) where
  eh  : Nat
  elm : Nat
  elc : Nat

/-- G16 interior predicate `InSelG16` for selection `(s, m)` with optional enclosing loop `enc`
    (exact relational model of lines 122-126 of `zir_spv_cfg_verify.zed`):
    a node `u` is checked as an interior block of selection `(s, m)` iff:
    - `u` is reachable from `G.entry`,
    - `s` dominates `u` (`¬ ReachAvoiding G (some s) entry u`),
    - `u ≠ m`, and if `m` is reachable then `u` is reachable avoiding `m`,
    - if enclosed in loop `(eh, elm, elc)`, then `u ≠ elc`, `u ≠ elm`, and if `elm` is
      reachable then `u` is reachable avoiding `elm` (G16 exclusion of post-merge blocks!). -/
def InSelG16 (G : SpvCfg) (s m : Nat) (enc : Option (EnclLoop G)) (u : Nat) : Prop :=
  Reach G G.entry u ∧
  Dom G s u ∧
  u ≠ m ∧
  (Reach G G.entry m → ReachAvoiding G (some m) G.entry u) ∧
  (∀ e, enc = some e →
    u ≠ e.elc ∧ u ≠ e.elm ∧
    (Reach G G.entry e.elm → ReachAvoiding G (some e.elm) G.entry u))

/-- Legal lowered selection edge target `CfgEok` (exact relational model of `cfg_eok`,
    `zir_spv_cfg_verify.zed:55-58`). -/
def CfgEok (G : SpvCfg) (s m : Nat) (enc : Option (EnclLoop G)) (v : Nat) : Prop :=
  v = m ∨
  (∃ e, enc = some e ∧ (v = e.elm ∨ v = e.elc)) ∨
  (Dom G s v ∧ (Reach G G.entry m → ReachAvoiding G (some m) G.entry v))

/-- Relational specification of `cfg_check_sel` (`zir_spv_cfg_verify.zed:91-132`). -/
structure CfgCheckSelValid (G : SpvCfg) (s m : Nat) (enc : Option (EnclLoop G)) : Prop where
  /-- Header dominates reachable merge strictly (`!(mr && (m == s || gi(ns, m, 0) != 0))`). -/
  hdrDomMerge : Reach G G.entry m → m ≠ s ∧ Dom G s m
  /-- Every outgoing edge from every interior node `u ∈ InSelG16` satisfies `CfgEok`. -/
  edgesOk     : ∀ u v, InSelG16 G s m enc u → G.Edge u v → CfgEok G s m enc v

/-- **Theorem 4.1 (Lowered Selection Single-Step Structured Exit)**:
    Under `CfgCheckSelValid`, any edge `u → v` leaving `InSelG16` (i.e., `u ∈ InSelG16`,
    `v ∉ InSelG16`) MUST target either `m`, or (when enclosed in loop `e`) `e.elm` or `e.elc`!
    Proof uses `reachAvoiding_step` to show that if `v ∉ {m, e.elm, e.elc}`, then `v`
    automatically satisfies all `InSelG16` conditions (contradiction). -/
theorem cfgCheckSel_exit_target {G : SpvCfg} {s m : Nat} {enc : Option (EnclLoop G)}
    (H : CfgCheckSelValid G s m enc) {u v : Nat}
    (hu : InSelG16 G s m enc u) (hv : ¬ InSelG16 G s m enc v) (he : G.Edge u v) :
    v = m ∨ ∃ e, enc = some e ∧ (v = e.elm ∨ v = e.elc) := by
  rcases H.edgesOk u v hu he with rfl | hex | ⟨hdomv, hnmv⟩
  · exact Or.inl rfl
  · exact Or.inr hex
  · by_cases hvm : v = m
    · exact Or.inl hvm
    · cases enc with
      | none =>
        exfalso
        apply hv
        refine ⟨reach_step hu.1 he, hdomv, hvm, hnmv, fun _ h => by cases h⟩
      | some e =>
        by_cases hvc : v = e.elc
        · exact Or.inr ⟨e, rfl, Or.inr hvc⟩
        · by_cases hvm' : v = e.elm
          · exact Or.inr ⟨e, rfl, Or.inl hvm'⟩
          · exfalso
            apply hv
            have hue := hu.2.2.2.2 e rfl
            refine ⟨reach_step hu.1 he, hdomv, hvm, hnmv, ?_⟩
            intro e' he'
            injection he' with hEq
            subst hEq
            exact ⟨hvc, hvm', fun hrelm => reachAvoiding_step (hue.2.2 hrelm) he hvm'⟩

/-- **Theorem 4.2 (Lowered Selection First-Exit Walk Theorem)**:
    Under `CfgCheckSelValid`, every walk starting at `u ∈ InSelG16` and ending at
    `w ∉ InSelG16` MUST pass through one of `{m, e.elm, e.elc}`. -/
theorem cfgCheckSel_walk_first_exit {G : SpvCfg} {s m : Nat} {enc : Option (EnclLoop G)}
    [DecidablePred (InSelG16 G s m enc)]
    (H : CfgCheckSelValid G s m enc) {u w : Nat} {p : List Nat}
    (hw : Walk G u w p) (hu : InSelG16 G s m enc u) (hwn : ¬ InSelG16 G s m enc w) :
    ∃ y, y ∈ p ∧ (y = m ∨ ∃ e, enc = some e ∧ (y = e.elm ∨ y = e.elc)) := by
  rcases walk_first_exit (P := InSelG16 G s m enc) hw hu hwn with ⟨x, y, hxy, hx, hy, _, hyp⟩
  exact ⟨y, hyp, cfgCheckSel_exit_target H hx hy hxy⟩

/-- **Theorem 4.3 (Unified End-to-End G14 + G16 Master Soundness Theorem)**:
    Combines all four SPIR-V structured control-flow invariants for a loop `(L, some m)`
    with lowered representation `Lw`:
    1. Single-entry extended loop dominance (`ExtLoop V u = true → Dom G L.hdr u`).
    2. Single-exit post-exit merge gate (every forward walk leaving `ExtLoop` visits `m`).
    3. No post-merge re-entry into absorbed post-exit blocks (`¬ FwdReach G m u`) and
       no forward re-entry from absorbed blocks back into `L.inLoop`.
    4. Lowered merge-block uniqueness (`MergeUnique Lw`) and structured selection exits
       (`CfgCheckSelValid`) with G16 non-bypass (`LoopBranchesValid`). -/
theorem g14_g16_master_soundness {G : SpvCfg} {L : NatLoop G} {m : Nat}
    (V : LoopCandValid G L (some m))
    {innerHs brs : List Nat} {selMerge : Nat → EncTarget} {isBackB : Nat → Nat → Bool}
    (HB : LoopBranchesValid G L.hdr (some m) innerHs brs selMerge isBackB)
    {Lw : LoweredSpvCfg} (HU : MergeUnique Lw) :
    (∀ u, ExtLoop V u = true → Dom G L.hdr u) ∧
    (∀ u w p, FwdWalk G u w p → ExtLoop V u = true → ExtLoop V w = false → m ∈ p) ∧
    (∀ u, V.absorbed u = true → ¬ FwdReach G m u) ∧
    (∀ u t, V.absorbed u = true → FwdEdge G u t → L.inLoop t = false) ∧
    (∀ b c u t, b ∈ brs → c ∈ brs → b ≠ c → Dom G b c →
      selMerge b = .blk m → selMerge c ≠ .blk m →
      InDr G c (encTargetBlk (selMerge c)) u → InDr G L.hdr (some m) u →
      G.Edge u t → encodeEdge isBackB u t ≠ .blk m) ∧
    (∀ i j km, i < Lw.nb → j < Lw.nb → Lw.isLoopHdr i = true →
      Reach Lw.cfg Lw.cfg.entry i → Reach Lw.cfg Lw.cfg.entry j →
      Lw.loopMerge i = some km → Lw.selMerge j = some km → False) :=
  ⟨fun _ hu => extLoop_dom V hu,
   fun _ _ _ hw hu hwn => extLoop_fwd_walk_passes_merge V hw hu hwn,
   fun _ hu => no_post_merge_reentry V hu,
   fun _ _ hu hfwd => no_fwd_reentry_into_natLoop V hu hfwd,
   fun _ _ _ _ hb hc hne hdom hmb hmc huc hul he =>
     g16_nested_sel_no_merge_bypass HB hb hc hne hdom hmb hmc huc hul he,
   HU.loopSelDisj⟩

/-! ============================================================================
    PART 5: DECIDABLE EXECUTABLE VALIDATORS & SOUNDNESS BRIDGES
    ============================================================================ -/

/-- Decidable finite list `0, 1, ..., n-1`. -/
def nodes (n : Nat) : List Nat := List.range n

/-- Decidable directed edge test matching `SpvCfg.Edge`. -/
def execEdge (G : SpvCfg) (u v : Nat) : Bool :=
  decide (u < G.numBlocks) && decide (v < G.numBlocks) && (G.term u).targets.contains v

theorem execEdge_iff (G : SpvCfg) (u v : Nat) :
    execEdge G u v = true ↔ G.Edge u v := by
  unfold execEdge SpvCfg.Edge
  simp [Bool.and_eq_true, List.contains_eq_mem, and_assoc]

/-- One step of monotone reachability expansion avoiding `skip`. -/
def reachStep (G : SpvCfg) (skip : Option Nat) (vis : List Bool) : List Bool :=
  (nodes G.numBlocks).map fun v =>
    if skip == some v then false
    else vis.getD v false ||
      (nodes G.numBlocks).any fun u => vis.getD u false && execEdge G u v

/-- Iterated reachability fixed-point over `k` steps starting from `src` avoiding `skip`. -/
def reachIter (G : SpvCfg) (skip : Option Nat) (src : Nat) : Nat → List Bool
  | 0     => (nodes G.numBlocks).map fun v => decide (v = src) && (skip != some v)
  | k + 1 => reachStep G skip (reachIter G skip src k)

/-- Executable `cfg_reach(g, skip)` from `src` (exact fixed-point in `G.numBlocks` steps). -/
def execReachAvoiding (G : SpvCfg) (skip : Option Nat) (src dst : Nat) : Bool :=
  (reachIter G skip src G.numBlocks).getD dst false

/-- Executable dominance `execDom G d v`: `d` dominates `v` iff `v` is NOT reachable from
    `G.entry` when skipping `d` (exact counterpart of `dom_iff_not_reachAvoiding`). -/
def execDom (G : SpvCfg) (d v : Nat) : Bool :=
  !execReachAvoiding G (some d) G.entry v

/-- Executable back-edge predicate `is_back(dom, u, v)`. -/
def execIsBack (G : SpvCfg) (u v : Nat) : Bool :=
  execEdge G u v && execDom G v u

/-- Executable forward edge `u → v` (non-back edge). -/
def execFwdEdge (G : SpvCfg) (u v : Nat) : Bool :=
  execEdge G u v && !execDom G v u

/-- One step of forward-edge reachability expansion. -/
def fwdReachStep (G : SpvCfg) (vis : List Bool) : List Bool :=
  (nodes G.numBlocks).map fun v =>
    vis.getD v false ||
      (nodes G.numBlocks).any fun u => vis.getD u false && execFwdEdge G u v

def fwdReachIter (G : SpvCfg) (src : Nat) : Nat → List Bool
  | 0     => (nodes G.numBlocks).map fun v => decide (v = src)
  | k + 1 => fwdReachStep G (fwdReachIter G src k)

/-- Executable `fr.reach[src, dst]` (`spv_build_fwd_reach`). -/
def execFwdReach (G : SpvCfg) (src dst : Nat) : Bool :=
  (fwdReachIter G src G.numBlocks).getD dst false

/-- Executable `in_dr(dom, h, m, u)` (`zir_spv_cfg_check.zed:67-68`). -/
def execInDr (G : SpvCfg) (h : Nat) (m : Option Nat) (u : Nat) : Bool :=
  execDom G h u &&
    match m with
    | none    => true
    | some mv => decide (u ≠ mv) && !execDom G mv u

/-! --- Soundness Bridge for `execReachAvoiding` → `ReachAvoiding` --- -/

private theorem getD_map_range {α : Type} (n v : Nat) (f : Nat → α) (d : α) (hv : v < n) :
    ((List.range n).map f).getD v d = f v := by
  simp [List.getD_eq_getElem?_getD, hv]

private theorem getD_map_range_ge {α : Type} (n v : Nat) (f : Nat → α) (d : α) (hv : ¬ v < n) :
    ((List.range n).map f).getD v d = d := by
  have hge : n ≤ v := Nat.le_of_not_lt hv
  simp [List.getD_eq_getElem?_getD, hge]

/-- Every `true` entry in `reachIter G skip src k` corresponds to an actual `ReachAvoiding` walk. -/
theorem reachIter_sound (G : SpvCfg) (skip : Option Nat) (src : Nat) :
    ∀ k v, (reachIter G skip src k).getD v false = true →
      ReachAvoiding G skip src v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    by_cases hlt : v < G.numBlocks
    · unfold reachIter nodes at hv
      rw [getD_map_range G.numBlocks v _ false hlt] at hv
      simp [Bool.and_eq_true] at hv
      rcases hv with ⟨rfl, hne⟩
      refine ⟨[v], Walk.single hlt, fun x hx hmem => ?_⟩
      cases hmem with
      | head =>
        rw [hx] at hne
        simp at hne
      | tail _ h' => cases h'
    · unfold reachIter nodes at hv
      rw [getD_map_range_ge G.numBlocks v _ false hlt] at hv
      cases hv
  | succ k ih =>
    intro v hv
    by_cases hlt : v < G.numBlocks
    · unfold reachIter reachStep nodes at hv
      rw [getD_map_range G.numBlocks v _ false hlt] at hv
      cases hsk : (skip == some v)
      · rw [hsk] at hv; simp at hv
        rcases hv with hprev | ⟨u, _, hu_vis, hedge⟩
        · exact ih v hprev
        · have hru : ReachAvoiding G skip src u := ih u hu_vis
          have he : G.Edge u v := (execEdge_iff G u v).mp hedge
          cases skip with
          | none =>
            exact reachAvoiding_none_iff.mpr (reach_step (reachAvoiding_to_reach hru) he)
          | some x =>
            have hvx : v ≠ x := by
              intro hEq; subst hEq; simp at hsk
            exact reachAvoiding_step hru he hvx
      · rw [hsk] at hv; simp at hv
    · unfold reachIter reachStep nodes at hv
      rw [getD_map_range_ge G.numBlocks v _ false hlt] at hv
      cases hv

/-- **Theorem 5.1 (Executable Reachability Soundness Bridge)**:
    If `execReachAvoiding G skip src dst = true`, then `ReachAvoiding G skip src dst` holds
    semantically (with a concrete walk avoiding `skip`). -/
theorem execReachAvoiding_sound (G : SpvCfg) (skip : Option Nat) (src dst : Nat)
    (h : execReachAvoiding G skip src dst = true) :
    ReachAvoiding G skip src dst :=
  reachIter_sound G skip src G.numBlocks dst h

/-- **Theorem 5.2 (Executable Non-Dominance Soundness Bridge)**:
    If `execDom G d v = false`, then `¬ Dom G d v` holds semantically! -/
theorem execDom_false_implies_not_dom (G : SpvCfg) (d v : Nat)
    (h : execDom G d v = false) : ¬ Dom G d v := by
  unfold execDom at h
  have hr : execReachAvoiding G (some d) G.entry v = true := by
    cases h' : execReachAvoiding G (some d) G.entry v
    · rw [h'] at h; cases h
    · rfl
  intro hdom
  exact (dom_iff_not_reachAvoiding.mp hdom) (execReachAvoiding_sound G (some d) G.entry v hr)

/-! --- Executable G14 `lc_edge_ok`, `loop_cand_check`, `sel_edge_ok`, `loop_branches_ok`, `spv_cfg_ok` --- -/

/-- Executable `lc_edge_ok` (`zir_spv_cfg_check.zed:197-203`). -/
def execLcEdgeOk (G : SpvCfg) (inLoop : Nat → Bool) (hdr : Nat) (cand : Option Nat)
    (u t : Nat) : Bool :=
  (execIsBack G u t && execDom G hdr t) ||
  (cand == some t) ||
  (!inLoop t && execDom G hdr t &&
    match cand with
    | none   => true
    | some m => !execFwdReach G m t)

/-- One BFS-closure step of `loop_cand_check` (`zir_spv_cfg_check.zed:236-254`). -/
def absStep (G : SpvCfg) (cand : Option Nat) (vis : List Bool) : List Bool :=
  (nodes G.numBlocks).map fun t =>
    vis.getD t false ||
      ((cand != some t) &&
        (nodes G.numBlocks).any fun u => vis.getD u false && execFwdEdge G u t)

def absIter (G : SpvCfg) (cand : Option Nat) (seed : List Bool) : Nat → List Bool
  | 0     => seed
  | k + 1 => absStep G cand (absIter G cand seed k)

/-- Executable `loop_cand_check` (`zir_spv_cfg_check.zed:207-256`):
    returns `true` iff `cand` validly closes multi-exit `exits` of natural loop `(hdr, inLoop)`. -/
def execLoopCandCheck (G : SpvCfg) (inLoop : Nat → Bool) (hdr : Nat)
    (exits : List Nat) (cand : Option Nat) : Bool :=
  let candOutOk := match cand with
    | none   => true
    | some m => decide (m < G.numBlocks) && !inLoop m
  let seedOk := exits.all fun e =>
    (cand == some e) ||
    (execDom G hdr e &&
      match cand with
      | none   => true
      | some m => !execFwdReach G m e)
  let hitOk := match cand with
    | none   => true
    | some m => exits.any fun e => decide (e = m) || execFwdReach G e m
  let seedVec := (nodes G.numBlocks).map fun u =>
    exits.contains u && (cand != some u)
  let absVec := absIter G cand seedVec G.numBlocks
  let edgesOk := (nodes G.numBlocks).all fun u =>
    if absVec.getD u false then
      (G.term u).targets.all fun t => execLcEdgeOk G inLoop hdr cand u t
    else true
  candOutOk && seedOk && hitOk && edgesOk

/-- Executable Legacy vs. G14 `sel_edge_ok` (`zir_spv_cfg_check.zed:83-88`). -/
def execSelEdgeOkLegacy (G : SpvCfg) (b : Nat) (cand : EncTarget)
    (elc elm : Option EncTarget) (e : EncTarget) : Bool :=
  (e == cand) || (elc == some e) || (elm == some e) ||
    match e with
    | .blk v => decide (v < G.numBlocks) && execDom G b v
    | _      => false

def execSelEdgeOkG14 (G : SpvCfg) (b : Nat) (cand : EncTarget)
    (elc elm : Option EncTarget) (e : EncTarget) : Bool :=
  execSelEdgeOkLegacy G b cand elc elm e ||
    match e with
    | .back h => decide (h < G.numBlocks) && execDom G b h
    | _       => false

/-- Executable `loop_branch_hits` (`zir_spv_cfg_check.zed:260-280`). -/
def execLoopBranchHits (G : SpvCfg) (hdr : Nat) (m : Option Nat)
    (c : Nat) (rc : EncTarget) (chkM chkC : Bool) : Bool :=
  let rcM := encTargetBlk rc
  (nodes G.numBlocks).any fun u =>
    execInDr G c rcM u && execInDr G hdr m u &&
      (G.term u).targets.any fun t =>
        let et := encodeEdge (execIsBack G) u t
        (chkM && match m with | some mv => et == .blk mv | none => false) ||
        (chkC && (et == .back hdr))

/-- Executable `loop_branches_ok` (`zir_spv_cfg_check.zed:284-345`) given precomputed
    per-branch merge table `selMerge : Nat → Option EncTarget` (`none` represents `-2` error). -/
def execLoopBranchesOk (G : SpvCfg) (isLh : Nat → Bool) (hdr : Nat) (m : Option Nat)
    (selMerge : Nat → Option EncTarget) : Bool :=
  let innerHs := (nodes G.numBlocks).filter fun ih =>
    decide (ih ≠ hdr) && isLh ih && execInDr G hdr m ih
  let brs := (nodes G.numBlocks).filter fun u =>
    let isBrIf := match G.term u with | .brIf _ _ => true | _ => false
    decide (u ≠ hdr) && isBrIf && execInDr G hdr m u &&
      !(innerHs.any fun ih => execDom G ih u)
  let allValid := brs.all fun b => (selMerge b).isSome
  let noConflict := brs.all fun c =>
    match selMerge c with
    | none => false
    | some rc =>
      let chkM := brs.any fun b =>
        decide (b ≠ c) && execDom G b c &&
          match m, selMerge b with
          | some mv, some (.blk mb) => decide (mb = mv) && (rc != .blk mv)
          | _, _ => false
      let chkC := brs.any fun b =>
        decide (b ≠ c) && execDom G b c &&
          match selMerge b with
          | some (.back bh) => decide (bh = hdr) && (rc != .back hdr)
          | _ => false
      !(chkM || chkC) || !execLoopBranchHits G hdr m c rc chkM chkC
  allValid && noConflict

/-- Executable `MergeUnique` check matching `spv_cfg_ok` (`zir_spv_cfg_verify.zed:139-151`). -/
def execMergeUnique (L : LoweredSpvCfg) : Bool :=
  let r0 := fun u => execReachAvoiding L.cfg none L.cfg.entry u
  let loopMerges := (nodes L.nb).filterMap fun i =>
    if L.isLoopHdr i && r0 i then some (L.loopMerge i) else none
  let allLoopsHaveMerge := loopMerges.all Option.isSome
  let allTargets :=
    ((nodes L.nb).filterMap fun i =>
      if L.isLoopHdr i && r0 i then L.loopMerge i else none) ++
    ((nodes L.nb).filterMap fun i =>
      if r0 i then L.selMerge i else none)
  let inBounds := allTargets.all fun m => decide (m < L.cfg.numBlocks)
  let pairwiseDistinct :=
    (List.range allTargets.length).all fun i =>
      (List.range allTargets.length).all fun j =>
        decide (i = j) || decide (allTargets.getD i 0 ≠ allTargets.getD j 0)
  allLoopsHaveMerge && inBounds && pairwiseDistinct

/-- Executable `cfg_eok` (`zir_spv_cfg_verify.zed:55-58`). -/
def execCfgEok (G : SpvCfg) (s m : Nat) (mr : Bool)
    (enc : Option (EnclLoop G)) (v : Nat) : Bool :=
  decide (v = m) ||
  (match enc with
   | none   => false
   | some e => decide (v = e.elm || v = e.elc)) ||
  (execDom G s v && (!mr || execReachAvoiding G (some m) G.entry v))

/-- Executable innermost enclosing loop lookup (lines 95-118 of `zir_spv_cfg_verify.zed`). -/
def execFindEnclLoop (L : LoweredSpvCfg) (s : Nat) : Option (EnclLoop L.cfg) :=
  let G := L.cfg
  let r0 := fun u => execReachAvoiding G none G.entry u
  let cands := (nodes L.nb).filterMap fun h =>
    if L.isLoopHdr h && r0 h then
      match L.loopMerge h, L.loopCont h with
      | some lmh, some lch =>
        let lmr := r0 lmh
        if execDom G h s && decide (s ≠ lmh) &&
           (!lmr || execReachAvoiding G (some lmh) G.entry s) &&
           decide (s ≠ lch) then
          some (EnclLoop.mk h lmh lch)
        else none
      | _, _ => none
    else none
  cands.foldl (fun best cur =>
    match best with
    | none   => some cur
    | some b => if execDom G b.eh cur.eh then some cur else some b) none

/-- Executable `cfg_check_sel` (`zir_spv_cfg_verify.zed:91-132`). -/
def execCfgCheckSel (L : LoweredSpvCfg) (s m : Nat) : Bool :=
  let G := L.cfg
  let r0 := fun u => execReachAvoiding G none G.entry u
  let mr := r0 m
  if mr && (decide (m = s) || !execDom G s m) then false
  else
    let enc := execFindEnclLoop L s
    (nodes G.numBlocks).all fun u =>
      let inSel :=
        r0 u && execDom G s u && decide (u ≠ m) &&
        (!mr || execReachAvoiding G (some m) G.entry u) &&
        match enc with
        | none   => true
        | some e =>
          decide (u ≠ e.elc) && decide (u ≠ e.elm) &&
          (!r0 e.elm || execReachAvoiding G (some e.elm) G.entry u)
      if inSel then
        (G.term u).targets.all fun v => execCfgEok G s m mr enc v
      else true

/-- Executable full `spv_cfg_ok` (`zir_spv_cfg_verify.zed:136-162`). -/
def execSpvCfgOk (L : LoweredSpvCfg) : Bool :=
  let r0 := fun u => execReachAvoiding L.cfg none L.cfg.entry u
  execMergeUnique L &&
    (nodes L.nb).all fun s =>
      match L.selMerge s with
      | some m => if r0 s then execCfgCheckSel L s m else true
      | none   => true

/-! ============================================================================
    PART 6: CONCRETE POSITIVE WITNESSES (G14) & NEGATIVE COUNTEREXAMPLES (G16)
    ============================================================================ -/

/-! --- Positive Witness 1: Exact G14 Loop-Break Post-Exit Merge Graph
        (`mk_g14_loop_break_merge_fn` in `audit_g14_g13_spv_cuda_rtg_tests.zed:69`)
        CFG: `0->1, 1->2|6, 2->3|4, 3->7, 4->5, 5->1, 6->7, 7:ret`
        Natural loop `{1, 2, 4, 5}`, exits `[3, 6]`, post-exit break merge `7`. --- -/

def g14LoopBreakTerm : Nat → Term
  | 0 => .jmp 1
  | 1 => .brIf 2 6
  | 2 => .brIf 3 4
  | 3 => .jmp 7
  | 4 => .jmp 5
  | 5 => .jmp 1
  | 6 => .jmp 7
  | _ => .ret

def g14LoopBreakCfg : SpvCfg :=
  { numBlocks := 8, entry := 0, entryLt := by decide, term := g14LoopBreakTerm }

def g14LoopBreakInLoop (u : Nat) : Bool :=
  u == 1 || u == 2 || u == 4 || u == 5

def g14LoopBreakLowered : LoweredSpvCfg :=
  -- Synthetic continue node 8 (`8 -> 1`), back-edge `5 -> 1` redirected to `5 -> 8`.
  { cfg := {
      numBlocks := 9, entry := 0, entryLt := by decide,
      term := fun
        | 0 => .jmp 1
        | 1 => .brIf 2 6
        | 2 => .brIf 3 4
        | 3 => .jmp 7
        | 4 => .jmp 5
        | 5 => .jmp 8
        | 6 => .jmp 7
        | 7 => .ret
        | 8 => .jmp 1
        | _ => .ret }
    nb := 8, nbLe := by decide,
    isLoopHdr := fun u => u == 1,
    loopMerge := fun u => if u == 1 then some 7 else none,
    loopCont  := fun u => if u == 1 then some 8 else none,
    selMerge  := fun u => if u == 2 then some 4 else none }

/-- **Theorem 6.1 (Positive Control 1 — G14 Loop-Break Post-Exit Merge Accepted)**:
    On `mk_g14_loop_break_merge_fn`, `execLoopCandCheck` accepts post-exit merge `some 7`
    for multi-exit list `[3, 6]` (where a naive single-exit-only checker fails because
    `[3, 6].length = 2 > 1`), `execLoopBranchesOk` accepts, AND lowered `execSpvCfgOk` passes! -/
theorem witness_g14_loop_break_merge_accepted :
    execLoopCandCheck g14LoopBreakCfg g14LoopBreakInLoop 1 [3, 6] (some 7) = true ∧
    execLoopBranchesOk g14LoopBreakCfg (fun u => u == 1) 1 (some 7)
      (fun u => if u == 2 then some (.blk 4) else none) = true ∧
    execSpvCfgOk g14LoopBreakLowered = true := by
  decide

/-! --- Positive Witness 2: Exact G14 Loop Inside `if` Arm Graph
        (`mk_g14_loop_in_if_fn` in `audit_g14_g13_spv_cuda_rtg_tests.zed:33`)
        CFG: `0->1|5, 1->2, 2->3|4, 3->2, 4->6, 5->6, 6:ret`
        Selection `0` (merge `6`) contains inner loop `2` (back-edge `3 -> 2`). --- -/

def g14LoopInIfTerm : Nat → Term
  | 0 => .brIf 1 5
  | 1 => .jmp 2
  | 2 => .brIf 3 4
  | 3 => .jmp 2
  | 4 => .jmp 6
  | 5 => .jmp 6
  | _ => .ret

def g14LoopInIfCfg : SpvCfg :=
  { numBlocks := 7, entry := 0, entryLt := by decide, term := g14LoopInIfTerm }

/-- **Theorem 6.2 (Positive Control 2 — G14 Strict Separation over Legacy `sel_edge_ok`)**:
    For `mk_g14_loop_in_if_fn`, inner loop back-edge `.back 2` (from `3 → 2`) is:
    - FALSELY REJECTED by Legacy pre-G14 `execSelEdgeOkLegacy` (`= false`),
    - ACCEPTED by G14 `execSelEdgeOkG14` (`= true`) because `0` dominates `2`! -/
theorem witness_g14_loop_in_if_separation :
    execSelEdgeOkLegacy g14LoopInIfCfg 0 (.blk 6) none none (.back 2) = false ∧
    execSelEdgeOkG14 g14LoopInIfCfg 0 (.blk 6) none none (.back 2) = true := by
  decide

/-! --- Positive Witness 3: Exact G16 Nested-Loop Break Graph
        (`mk_nested_loop_break_fn` in `audit_claude_g16_spv_nested_break_and_cleanup_rtg_tests.zed:67`)
        CFG: `0->1, 1->2|9, 2->3, 3->4|7, 4->5|6, 5->8, 6->3, 7->8, 8->1, 9:ret`
        Outer loop `1` (merge `9`), inner loop `3` (exits `[5, 7]`, post-exit merge `8`). --- -/

def g16NestedBreakTerm : Nat → Term
  | 0 => .jmp 1
  | 1 => .brIf 2 9
  | 2 => .jmp 3
  | 3 => .brIf 4 7
  | 4 => .brIf 5 6
  | 5 => .jmp 8
  | 6 => .jmp 3
  | 7 => .jmp 8
  | 8 => .jmp 1
  | _ => .ret

def g16NestedBreakCfg : SpvCfg :=
  { numBlocks := 10, entry := 0, entryLt := by decide, term := g16NestedBreakTerm }

def g16NestedBreakOuterInLoop (u : Nat) : Bool :=
  u ≥ 1 && u ≤ 8

def g16NestedBreakInnerInLoop (u : Nat) : Bool :=
  u == 3 || u == 4 || u == 6

def g16NestedBreakLowered : LoweredSpvCfg :=
  -- Synthetic continue nodes: 10 (`10 -> 1` for outer loop 1), 11 (`11 -> 3` for inner loop 3).
  { cfg := {
      numBlocks := 12, entry := 0, entryLt := by decide,
      term := fun
        | 0  => .jmp 1
        | 1  => .brIf 2 9
        | 2  => .jmp 3
        | 3  => .brIf 4 7
        | 4  => .brIf 5 6
        | 5  => .jmp 8
        | 6  => .jmp 11
        | 7  => .jmp 8
        | 8  => .jmp 10
        | 9  => .ret
        | 10 => .jmp 1
        | 11 => .jmp 3
        | _  => .ret }
    nb := 10, nbLe := by decide,
    isLoopHdr := fun u => u == 1 || u == 3,
    loopMerge := fun
      | 1 => some 9
      | 3 => some 8
      | _ => none,
    loopCont  := fun
      | 1 => some 10
      | 3 => some 11
      | _ => none,
    selMerge  := fun u => if u == 4 then some 6 else none }

/-- **Theorem 6.3 (Positive Control 3 — G16 Nested-Loop Break Accepted)**:
    On `mk_nested_loop_break_fn`:
    - Outer loop `1` validly merges at `some 9`,
    - Inner loop `3` validly absorbs post-exit break blocks `[5, 7]` into merge `some 8`,
    - Both outer and inner `execLoopBranchesOk` pass,
    - Post-lowering `execSpvCfgOk` passes! -/
theorem witness_g16_nested_loop_break_accepted :
    execLoopCandCheck g16NestedBreakCfg g16NestedBreakOuterInLoop 1 [9] (some 9) = true ∧
    execLoopCandCheck g16NestedBreakCfg g16NestedBreakInnerInLoop 3 [5, 7] (some 8) = true ∧
    execLoopBranchesOk g16NestedBreakCfg (fun u => u == 1 || u == 3) 1 (some 9)
      (fun u => if u == 4 then some (.blk 6) else none) = true ∧
    execLoopBranchesOk g16NestedBreakCfg (fun u => u == 1 || u == 3) 3 (some 8)
      (fun u => if u == 4 then some (.blk 6) else none) = true ∧
    execSpvCfgOk g16NestedBreakLowered = true := by
  decide

/-! --- Positive Witness 4: Exact G16 Nested-Loop Break with Post-Merge Block
        (`mk_nested_loop_break_postmerge_fn` in `audit_claude_g16_spv_nested_break_and_cleanup_rtg_tests.zed:90`)
        CFG: `0->1, 1->2|10, 2->3, 3->4|7, 4->5|6, 5->8, 6->3, 7->8, 8->9, 9->1, 10:ret` --- -/

def g16NestedPostMergeLowered : LoweredSpvCfg :=
  -- Synthetic continue nodes: 11 (`11 -> 1` for outer loop 1), 12 (`12 -> 3` for inner loop 3).
  { cfg := {
      numBlocks := 13, entry := 0, entryLt := by decide,
      term := fun
        | 0  => .jmp 1
        | 1  => .brIf 2 10
        | 2  => .jmp 3
        | 3  => .brIf 4 7
        | 4  => .brIf 5 6
        | 5  => .jmp 8
        | 6  => .jmp 12
        | 7  => .jmp 8
        | 8  => .jmp 9
        | 9  => .jmp 11
        | 10 => .ret
        | 11 => .jmp 1
        | 12 => .jmp 3
        | _  => .ret }
    nb := 11, nbLe := by decide,
    isLoopHdr := fun u => u == 1 || u == 3,
    loopMerge := fun
      | 1 => some 10
      | 3 => some 8
      | _ => none,
    loopCont  := fun
      | 1 => some 11
      | 3 => some 12
      | _ => none,
    selMerge  := fun u => if u == 4 then some 6 else none }

/-- **Theorem 6.4 (Positive Control 4 — Nested-Loop Break with Post-Merge Block Accepted)**:
    Post-merge block `9` (`8 -> 9 -> 11 -> 1`) strictly dominated by inner loop merge `8`
    is accepted by `execSpvCfgOk` thanks to the G16 `elm`-exclusion rule. -/
theorem witness_g16_nested_postmerge_accepted :
    execSpvCfgOk g16NestedPostMergeLowered = true := by
  decide

/-! --- Negative Counterexample 1: Unstructured Multi-Exit Loop (`mk_unstructured_multi_exit_fn`)
        `audit_g14_g13_spv_cuda_rtg_tests.zed:124`
        CFG: `0->1|5, 1->2|4, 2->3|5, 3->1, 4->6, 5->6, 6:ret`
        Natural loop `{1, 2, 3}`, exits `[4, 5]`. Exit `5` is NOT dominated by header `1`
        (path `0 -> 5` bypasses `1`). --- -/

def badUnstructuredMultiExitTerm : Nat → Term
  | 0 => .brIf 1 5
  | 1 => .brIf 2 4
  | 2 => .brIf 3 5
  | 3 => .jmp 1
  | 4 => .jmp 6
  | 5 => .jmp 6
  | _ => .ret

def badUnstructuredMultiExitCfg : SpvCfg :=
  { numBlocks := 7, entry := 0, entryLt := by decide, term := badUnstructuredMultiExitTerm }

def badUnstructuredInLoop (u : Nat) : Bool :=
  u == 1 || u == 2 || u == 3

/-- **Theorem 6.5 (Negative Control 1 — Non-Dominated Multi-Exit Strictly Rejected)**:
    On `mk_unstructured_multi_exit_fn`:
    1. Semantically, `¬ Dom badUnstructuredMultiExitCfg 1 5` (proved via `execDom_false_implies_not_dom`).
    2. `execLoopCandCheck` rejects `cand = some 6`, `cand = some 4`, and `cand = none` (`= false`)! -/
theorem counterexample_unstructured_multi_exit_rejected :
    ¬ Dom badUnstructuredMultiExitCfg 1 5 ∧
    execLoopCandCheck badUnstructuredMultiExitCfg badUnstructuredInLoop 1 [4, 5] (some 6) = false ∧
    execLoopCandCheck badUnstructuredMultiExitCfg badUnstructuredInLoop 1 [4, 5] (some 4) = false ∧
    execLoopCandCheck badUnstructuredMultiExitCfg badUnstructuredInLoop 1 [4, 5] none = false := by
  refine ⟨execDom_false_implies_not_dom badUnstructuredMultiExitCfg 1 5 (by decide), ?_⟩
  decide

/-! --- Negative Counterexample 2: Exact G16 Invalid Multi-Exit Loop (`mk_invalid_multi_exit_loop_fn`)
        `audit_claude_g16_spv_nested_break_and_cleanup_rtg_tests.zed:113`
        CFG: `0->1, 1->3|2, 2->10, 3->9|4, 4->8|5, 5->6, 6->7, 7->1, 8->10, 9->10, 10:ret`
        Outer selection `3` claims loop merge `10`; dominated inner selection `4` merges at `5`
        (or `8`), yet block `8` inside `InDr(4, 5)` jumps directly to loop merge `10`! --- -/

def badG16MultiExitTerm : Nat → Term
  | 0  => .jmp 1
  | 1  => .brIf 3 2
  | 2  => .jmp 10
  | 3  => .brIf 9 4
  | 4  => .brIf 8 5
  | 5  => .jmp 6
  | 6  => .jmp 7
  | 7  => .jmp 1
  | 8  => .jmp 10
  | 9  => .jmp 10
  | _  => .ret

def badG16MultiExitCfg : SpvCfg :=
  { numBlocks := 11, entry := 0, entryLt := by decide, term := badG16MultiExitTerm }

/-- **Theorem 6.6 (Negative Control 2 — G16 Multi-Exit Loop Strictly Rejected)**:
    On `mk_invalid_multi_exit_loop_fn`, `execLoopBranchHits` detects the illegal merge jump
    from dominated inner selection `4` (merge `.blk 5`) to loop merge `10` (claimed by outer
    selection `3`), so `execLoopBranchesOk` returns `false`! -/
theorem counterexample_g16_multi_exit_loop_rejected :
    execLoopBranchHits badG16MultiExitCfg 1 (some 10) 4 (.blk 5) true false = true ∧
    execLoopBranchesOk badG16MultiExitCfg (fun u => u == 1) 1 (some 10)
      (fun u => if u == 3 then some (.blk 10) else if u == 4 then some (.blk 5) else none) = false := by
  decide

/-! --- Negative Counterexample 3: Post-Exit Forward Re-Entry into Natural Loop Body
        CFG: `0->1, 1->2|6, 2->3|4, 3->4, 4->5, 5->1, 6->7, 7:ret`
        (Here we model an exit `3` wrongly labeled outside `inLoop = {1,2,4,5}` jumping via
        forward edge `3 -> 4` back into `inLoop`.) --- -/

def badPostExitReentryTerm : Nat → Term
  | 0 => .jmp 1
  | 1 => .brIf 2 6
  | 2 => .brIf 3 4
  | 3 => .jmp 4
  | 4 => .jmp 5
  | 5 => .jmp 1
  | 6 => .jmp 7
  | _ => .ret

def badPostExitReentryCfg : SpvCfg :=
  { numBlocks := 8, entry := 0, entryLt := by decide, term := badPostExitReentryTerm }

/-- **Theorem 6.7 (Negative Control 3 — Post-Exit Forward Re-Entry into `inLoop` Rejected)**:
    `execLcEdgeOk` rejects the forward edge `3 → 4` back into `inLoop`, and
    `execLoopCandCheck` rejects `some 7` (`= false`). -/
theorem counterexample_post_exit_reentry_rejected :
    execLcEdgeOk badPostExitReentryCfg g14LoopBreakInLoop 1 (some 7) 3 4 = false ∧
    execLoopCandCheck badPostExitReentryCfg g14LoopBreakInLoop 1 [3, 6] (some 7) = false := by
  decide

/-! --- Negative Counterexample 4: Post-Merge Loopback into Absorbed Exit (`fr.reach[cand, e]`)
        CFG: `0->1, 1->2|6, 2->3|4, 3->7, 4->5, 5->1, 6->7, 7->3`
        Merge candidate `7` has a forward edge back to exit `3` (`execFwdReach 7 3 = true`). --- -/

def badPostMergeLoopbackTerm : Nat → Term
  | 0 => .jmp 1
  | 1 => .brIf 2 6
  | 2 => .brIf 3 4
  | 3 => .jmp 7
  | 4 => .jmp 5
  | 5 => .jmp 1
  | 6 => .jmp 7
  | _ => .jmp 3

def badPostMergeLoopbackCfg : SpvCfg :=
  { numBlocks := 8, entry := 0, entryLt := by decide, term := badPostMergeLoopbackTerm }

/-- **Theorem 6.8 (Negative Control 4 — Post-Merge Forward Loopback into Absorbed Exit Rejected)**:
    When `cand = some 7` can forward-reach exit `3`, `execLoopCandCheck` strictly rejects (`= false`). -/
theorem counterexample_post_merge_loopback_rejected :
    execFwdReach badPostMergeLoopbackCfg 7 3 = true ∧
    execLoopCandCheck badPostMergeLoopbackCfg g14LoopBreakInLoop 1 [3, 6] (some 7) = false := by
  decide

/-! --- Negative Counterexample 5: Tampered Lowered CFG Bypassing Inner Loop Merge
        (`test_invalid_multi_exit_rejected` in `audit_claude_g16_spv_nested_break_and_cleanup_rtg_tests.zed:207`)
        Redirect block `5` in `g16NestedBreakLowered` from inner merge `8` directly to outer merge `9`. --- -/

def badTamperedBypassLowered : LoweredSpvCfg :=
  { g16NestedBreakLowered with
    cfg := {
      numBlocks := 12, entry := 0, entryLt := by decide,
      term := fun
        | 0  => .jmp 1
        | 1  => .brIf 2 9
        | 2  => .jmp 3
        | 3  => .brIf 4 7
        | 4  => .brIf 5 6
        | 5  => .jmp 9  -- TAMPERED: bypasses inner loop merge `8` straight to outer merge `9`!
        | 6  => .jmp 11
        | 7  => .jmp 8
        | 8  => .jmp 10
        | 9  => .ret
        | 10 => .jmp 1
        | 11 => .jmp 3
        | _  => .ret } }

/-- **Theorem 6.9 (Negative Control 5 — Tampered Bypass of Inner Loop Merge Strictly Rejected)**:
    Before tampering, `execSpvCfgOk g16NestedBreakLowered = true`; after redirecting `5 → 9`,
    `execSpvCfgOk badTamperedBypassLowered = false`! -/
theorem counterexample_tampered_bypass_rejected :
    execSpvCfgOk g16NestedBreakLowered = true ∧
    execSpvCfgOk badTamperedBypassLowered = false := by
  decide

/-! --- Negative Counterexample 6: Merge-Block Collision (Non-Uniqueness)
        Two reachable headers (loop `1` and selection `2`) both claim merge block `7`. --- -/

def badMergeCollisionLowered : LoweredSpvCfg :=
  { g14LoopBreakLowered with
    selMerge := fun u => if u == 2 then some 7 else none }

/-- **Theorem 6.10 (Negative Control 6 — Merge-Block Collision Strictly Rejected)**:
    When reachable selection `2` collides with reachable loop `1` on merge block `7`,
    both `execMergeUnique` and `execSpvCfgOk` return `false`. -/
theorem counterexample_merge_collision_rejected :
    execMergeUnique badMergeCollisionLowered = false ∧
    execSpvCfgOk badMergeCollisionLowered = false := by
  decide

/-! --- Negative Counterexample 7: Irreducible 2-Entry Loop (`mk_irreducible_2entry_fn`)
        `audit_g14_g13_spv_cuda_rtg_tests.zed:105`
        CFG: `0->1|2, 1->2|3, 2->1|3, 3:ret` --- -/

def badIrreducible2EntryTerm : Nat → Term
  | 0 => .brIf 1 2
  | 1 => .brIf 2 3
  | 2 => .brIf 1 3
  | _ => .ret

def badIrreducible2EntryCfg : SpvCfg :=
  { numBlocks := 4, entry := 0, entryLt := by decide, term := badIrreducible2EntryTerm }

/-- **Theorem 6.11 (Negative Control 7 — Irreducible 2-Entry Loop Has No Dominating Header)**:
    Neither block `1` nor block `2` dominates the other, so neither cycle edge `1 → 2` nor
    `2 → 1` is a valid SPIR-V natural loop back-edge (`¬ Dom 1 2 ∧ ¬ Dom 2 1`). -/
theorem counterexample_irreducible_2entry_no_header :
    ¬ Dom badIrreducible2EntryCfg 1 2 ∧
    ¬ Dom badIrreducible2EntryCfg 2 1 ∧
    execIsBack badIrreducible2EntryCfg 1 2 = false ∧
    execIsBack badIrreducible2EntryCfg 2 1 = false := by
  refine ⟨execDom_false_implies_not_dom badIrreducible2EntryCfg 1 2 (by decide),
          execDom_false_implies_not_dom badIrreducible2EntryCfg 2 1 (by decide), ?_⟩
  decide

end ZedVerify.GpuSpvG14LoopBreakMergeSound
