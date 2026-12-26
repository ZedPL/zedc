/-
  CLAUDE G16 — SPIR-V Structured Nested-Loop Break CFG Validation Soundness
  (`verify/lean/SpirvNestedLoopBreakCfgValidSound.lean`).
  Formalizes the G16 structured SPIR-V CFG validator (`zed/backend/gpu_full/zir_spv_cfg_verify.zed`)
  and RTG suite (`audit_claude_g16_spv_nested_break_and_cleanup_rtg_tests.zed`):
  - Models SPIR-V structured selection (`OpSelectionMerge`) and loop (`OpLoopMerge`) constructs.
  - Proves equivalence between walk-based dominance and avoiding-node reachability (`cfg_reach`).
  - Proves excluding blocks reachable only via the enclosing loop merge `elm` is sound: every
    internal selection path stays in `InSelG16` and its first exit targets `{m, elm, elc}`.
  - Proves all unstructured and multi-exit invalid CFGs are rejected, plus a strict separation
    witness where pre-G16 naive checking falsely rejects a valid nested-loop break.
  - Bridges to a decidable fixed-point reachability checker and verifies the G16 RTG graphs.
  Pure Lean 4.36 core (`Init` only), zero external imports, `--trust=0`.
-/

namespace ZedVerify.SpirvNestedLoopBreakCfgValidSound

/-! === PART 1: SPIR-V CFG, WALKS & AVOIDING-NODE REACHABILITY === -/
/-- Block terminator matching lowered SPIR-V structured CFG nodes. -/
inductive Term where
  | ret
  | jmp (t0 : Nat)
  | brIf (t0 t1 : Nat)
  deriving DecidableEq, Repr
/-- Outgoing successor targets of a block terminator. -/
def Term.targets : Term → List Nat
  | .ret        => []
  | .jmp t0     => [t0]
  | .brIf t0 t1 => [t0, t1]
/-- Finite SPIR-V control-flow graph with `numBlocks` blocks (`0 .. numBlocks - 1`). -/
structure SpvCfg where
  numBlocks : Nat
  entry     : Nat := 0
  entryLt   : entry < numBlocks
  term      : Nat → Term
/-- Directed CFG edge `u → v` between valid in-bounds basic blocks. -/
def SpvCfg.Edge (G : SpvCfg) (u v : Nat) : Prop :=
  u < G.numBlocks ∧ v < G.numBlocks ∧ v ∈ (G.term u).targets
/-- Directed walk from `u` to `v` recording every visited block in `p`. -/
inductive Walk (G : SpvCfg) : Nat → Nat → List Nat → Prop where
  | single {u : Nat} (hu : u < G.numBlocks) : Walk G u u [u]
  | cons {u w v : Nat} {p : List Nat}
      (he : G.Edge u w) (hw : Walk G w v p) : Walk G u v (u :: p)
/-- Standard reachability `u ~> v` in `G`. -/
def Reach (G : SpvCfg) (u v : Nat) : Prop := ∃ p, Walk G u v p
/-- Reachability `u ~> v` avoiding optional skipped block `skip` (models `cfg_reach(g, skip)`). -/
def ReachAvoiding (G : SpvCfg) (skip : Option Nat) (u v : Nat) : Prop :=
  ∃ p, Walk G u v p ∧ ∀ x, skip = some x → x ∉ p
theorem walk_head_mem {G : SpvCfg} {u v : Nat} {p : List Nat} (h : Walk G u v p) : u ∈ p := by
  cases h <;> exact List.Mem.head _
theorem walk_last_mem {G : SpvCfg} {u v : Nat} {p : List Nat} (h : Walk G u v p) : v ∈ p := by
  induction h with
  | single _ => exact List.Mem.head _
  | cons _ _ ih => exact List.Mem.tail _ ih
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
theorem reach_step {G : SpvCfg} {u w v : Nat} (h1 : Reach G u w) (he : G.Edge w v) :
    Reach G u v := by
  rcases h1 with ⟨p, hp⟩
  rcases walk_append hp (Walk.cons he (Walk.single he.2.1)) with ⟨r, hr, _⟩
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
theorem reachAvoiding_trans {G : SpvCfg} {skip : Option Nat} {u w v : Nat}
    (h1 : ReachAvoiding G skip u w) (h2 : ReachAvoiding G skip w v) :
    ReachAvoiding G skip u v := by
  rcases h1 with ⟨p, hp, ha1⟩; rcases h2 with ⟨q, hq, ha2⟩
  rcases walk_append hp hq with ⟨r, hr, hmem⟩
  refine ⟨r, hr, fun x hx hxr => ?_⟩
  rcases hmem x hxr with hxp | hxq
  · exact ha1 x hx hxp
  · exact ha2 x hx hxq
theorem reachAvoiding_step {G : SpvCfg} {x u w v : Nat}
    (h1 : ReachAvoiding G (some x) u w) (he : G.Edge w v) (hv : v ≠ x) :
    ReachAvoiding G (some x) u v := by
  apply reachAvoiding_trans h1
  refine ⟨[w, v], Walk.cons he (Walk.single he.2.1), fun y hy hm => ?_⟩
  injection hy with hxy; subst hxy
  cases hm with
  | head => exact reachAvoiding_ne_dst h1 rfl
  | tail _ ht =>
    cases ht with
    | head => exact hv rfl
    | tail _ hnil => cases hnil
/-- Any walk `u ~> v` visiting `x` splits into a prefix `u ~> x` and suffix `x ~> v`. -/
theorem walk_split_at {G : SpvCfg} {u v x : Nat} {p : List Nat}
    (h : Walk G u v p) (hx : x ∈ p) :
    (∃ q, Walk G u x q ∧ ∀ z, z ∈ q → z ∈ p) ∧
    (∃ r, Walk G x v r ∧ ∀ z, z ∈ r → z ∈ p) := by
  induction h with
  | single hu =>
    cases hx with
    | head => exact ⟨⟨[_], Walk.single hu, fun _ hz => hz⟩, ⟨[_], Walk.single hu, fun _ hz => hz⟩⟩
    | tail _ hnil => cases hnil
  | @cons a b c p' he hw ih =>
    by_cases hax : a = x
    · subst hax
      refine ⟨⟨[a], Walk.single he.1, fun z hz => ?_⟩,
              ⟨a :: p', Walk.cons he hw, fun _ hz => hz⟩⟩
      cases hz with | head => exact List.Mem.head _ | tail _ hnil => cases hnil
    · have hxp' : x ∈ p' := by
        cases hx with | head => exact absurd rfl hax | tail _ hm => exact hm
      rcases ih hxp' with ⟨⟨q, hq, hqmem⟩, ⟨r, hr, hrmem⟩⟩
      refine ⟨⟨a :: q, Walk.cons he hq, fun z hz => ?_⟩,
              ⟨r, hr, fun z hz => List.Mem.tail _ (hrmem z hz)⟩⟩
      cases hz with
      | head => exact List.Mem.head _
      | tail _ hzq => exact List.Mem.tail _ (hqmem z hzq)
/-- First-hit decomposition: if `x ∈ p` for a walk `u ~> v` with `u ≠ x`, there is an edge
    `a → x` whose source `a` is reachable from `u` while avoiding `x`. -/
theorem walk_first_hit_pred {G : SpvCfg} {u v x : Nat} {p : List Nat}
    (h : Walk G u v p) (hx : x ∈ p) (hux : u ≠ x) :
    ∃ a, ReachAvoiding G (some x) u a ∧ G.Edge a x := by
  induction h with
  | single _ =>
    cases hx with | head => exact absurd rfl hux | tail _ hnil => cases hnil
  | @cons a b c p' he hw ih =>
    by_cases hbx : b = x
    · subst hbx
      refine ⟨a, ⟨[a], Walk.single he.1, fun y hy hm => ?_⟩, he⟩
      injection hy with hxy; subst hxy
      cases hm with | head => exact hux rfl | tail _ hnil => cases hnil
    · have hxp' : x ∈ p' := by
        cases hx with | head => exact absurd rfl hux | tail _ hm => exact hm
      rcases ih hxp' hbx with ⟨pred, ⟨q, hq, hqav⟩, hpe⟩
      refine ⟨pred, ⟨a :: q, Walk.cons he hq, fun y hy hm => ?_⟩, hpe⟩
      injection hy with hxy; subst hxy
      cases hm with | head => exact hux rfl | tail _ hmq => exact hqav x rfl hmq

/-! === PART 2: DOMINANCE & EQUIVALENCE TO `cfg_reach` BITMASKS === -/
/-- `Dom G d u`: `u` is reachable from `G.entry` and every walk `G.entry ~> u` contains `d`. -/
def Dom (G : SpvCfg) (d u : Nat) : Prop :=
  Reach G G.entry u ∧ ∀ p, Walk G G.entry u p → d ∈ p
/-- Strict dominance: `d` dominates `u` and `d ≠ u`. -/
def StrictDom (G : SpvCfg) (d u : Nat) : Prop := Dom G d u ∧ d ≠ u
/-- Fundamental equivalence bridging graph dominance to `zir_spv_cfg_verify.zed`'s
    `cfg_reach(g, d)` avoiding-node bitmask. -/
theorem dom_iff_not_reachAvoiding {G : SpvCfg} {d u : Nat} :
    Dom G d u ↔ Reach G G.entry u ∧ ¬ ReachAvoiding G (some d) G.entry u := by
  constructor
  · rintro ⟨hr, hdom⟩
    exact ⟨hr, fun ⟨p, hp, havoid⟩ => havoid d rfl (hdom p hp)⟩
  · rintro ⟨hr, hno⟩
    refine ⟨hr, fun p hp => Classical.byContradiction fun hnot => hno ⟨p, hp, fun y hy => ?_⟩⟩
    injection hy with hdy; subst hdy; exact hnot
theorem dom_refl {G : SpvCfg} {u : Nat} (hu : Reach G G.entry u) : Dom G u u :=
  ⟨hu, fun _ hp => walk_last_mem hp⟩
theorem dom_entry {G : SpvCfg} {u : Nat} (hu : Reach G G.entry u) : Dom G G.entry u :=
  ⟨hu, fun _ hp => walk_head_mem hp⟩
theorem dom_trans {G : SpvCfg} {a b c : Nat} (hab : Dom G a b) (hbc : Dom G b c) :
    Dom G a c := by
  refine ⟨hbc.1, fun p hp => ?_⟩
  rcases walk_split_at hp (hbc.2 p hp) with ⟨⟨q, hq, hqmem⟩, _⟩
  exact hqmem a (hab.2 q hq)
/-- Dominance antisymmetry on reachable nodes. -/
theorem dom_antisymm {G : SpvCfg} {a b : Nat} (hab : Dom G a b) (hba : Dom G b a) : a = b := by
  refine Classical.byContradiction fun hne => ?_
  rcases hab.1 with ⟨p, hp⟩
  have hea : G.entry ≠ a := fun heq => by
    subst heq
    have hba' : b ∈ [G.entry] := hba.2 [G.entry] (Walk.single G.entryLt)
    cases hba' with | head => exact hne rfl | tail _ hnil => cases hnil
  rcases walk_first_hit_pred hp (hab.2 p hp) hea with ⟨pred, ⟨q, hq, hqav⟩, hpredEdge⟩
  rcases walk_append hq (Walk.cons hpredEdge (Walk.single hpredEdge.2.1)) with ⟨r, hr, hrmem⟩
  rcases hrmem b (hba.2 r hr) with hbq | hbtail
  · rcases walk_split_at hq hbq with ⟨⟨q', hq', hq'mem⟩, _⟩
    exact hqav a rfl (hq'mem a (hab.2 q' hq'))
  · cases hbtail with
    | head => exact hqav a rfl (hab.2 q hq)
    | tail _ ht2 => cases ht2 with | head => exact hne rfl | tail _ hnil => cases hnil
/-- Dominance-entry property: an edge from outside `Dom(d)` into `Dom(d)` must target `d`. -/
theorem dom_edge_entry {G : SpvCfg} {d u v : Nat}
    (hu : Reach G G.entry u) (he : G.Edge u v)
    (hndom : ¬ Dom G d u) (hdomv : Dom G d v) : v = d := by
  have hav : ReachAvoiding G (some d) G.entry u :=
    Classical.byContradiction fun hno => hndom (dom_iff_not_reachAvoiding.mpr ⟨hu, hno⟩)
  exact Classical.byContradiction fun hvne =>
    (dom_iff_not_reachAvoiding.mp hdomv).2 (reachAvoiding_step hav he hvne)
theorem strictDom_irrefl {G : SpvCfg} {u : Nat} : ¬ StrictDom G u u := fun h => h.2 rfl
theorem strictDom_trans {G : SpvCfg} {a b c : Nat}
    (hab : StrictDom G a b) (hbc : StrictDom G b c) : StrictDom G a c :=
  ⟨dom_trans hab.1 hbc.1, fun heq => hab.2 (dom_antisymm hab.1 (heq ▸ hbc.1))⟩

/-! === PART 3: SPIR-V STRUCTURED CONSTRUCTS (NAIVE vs. CLAUDE G16) === -/
/-- Structured loop construct (`OpLoopMerge %merge %cont`). -/
structure LoopConstruct where
  hdr   : Nat
  merge : Nat
  cont  : Nat
  deriving DecidableEq, Repr
/-- Structured selection construct (`OpSelectionMerge %merge`). -/
structure SelConstruct where
  hdr   : Nat
  merge : Nat
  deriving DecidableEq, Repr
/-- A node `u` is strictly inside loop `lp` (`hdr` dominates `u`, `u ≠ merge`, `u ≠ cont`,
    and if `merge` is reachable then `u` is reachable from `entry` avoiding `merge`). -/
def InLoop (G : SpvCfg) (lp : LoopConstruct) (u : Nat) : Prop :=
  Dom G lp.hdr u ∧ u ≠ lp.merge ∧ u ≠ lp.cont ∧
  (Reach G G.entry lp.merge → ReachAvoiding G (some lp.merge) G.entry u)
/-- A selection header `s` is properly enclosed by optional loop `enc`. -/
def EnclosesSel (G : SpvCfg) (enc : Option LoopConstruct) (s : Nat) : Prop :=
  match enc with | none => True | some lp => InLoop G lp s
/-- Selection header/merge dominance precondition in `cfg_check_sel`. -/
def SelHeaderOk (G : SpvCfg) (s m : Nat) : Prop :=
  Reach G G.entry m → m ≠ s ∧ Dom G s m
/-- Pre-G16 (naive) selection membership: reachable `u`, dominated by `s`, `u ≠ m`,
    and not dominated by reachable `m`. -/
def InSelNaive (G : SpvCfg) (s m u : Nat) : Prop :=
  Reach G G.entry u ∧ Dom G s u ∧ u ≠ m ∧
  (Reach G G.entry m → ReachAvoiding G (some m) G.entry u)
/-- CLAUDE G16 selection membership (`zir_spv_cfg_verify.zed:cfg_check_sel`):
    excludes `lp.cont`, `lp.merge`, and any block reachable only through `lp.merge`. -/
def InSelG16 (G : SpvCfg) (s m : Nat) (enc : Option LoopConstruct) (u : Nat) : Prop :=
  InSelNaive G s m u ∧
  match enc with
  | none    => True
  | some lp =>
      u ≠ lp.cont ∧ u ≠ lp.merge ∧
      (Reach G G.entry lp.merge → ReachAvoiding G (some lp.merge) G.entry u)
/-- Structured exit targets of selection `(s, m)` inside optional enclosing loop `enc`. -/
def IsStructuredExit (m : Nat) (enc : Option LoopConstruct) (v : Nat) : Prop :=
  v = m ∨ match enc with | none => False | some lp => v = lp.merge ∨ v = lp.cont
/-- Exact formalization of `cfg_eok` in `zir_spv_cfg_verify.zed`. -/
def EdgeOk (G : SpvCfg) (s m : Nat) (enc : Option LoopConstruct) (v : Nat) : Prop :=
  IsStructuredExit m enc v ∨
  (Dom G s v ∧ (Reach G G.entry m → ReachAvoiding G (some m) G.entry v))
/-- Pre-G16 (naive) selection check: checks `EdgeOk` on all `InSelNaive` blocks. -/
def CheckSelNaive (G : SpvCfg) (s m : Nat) (enc : Option LoopConstruct) : Prop :=
  SelHeaderOk G s m ∧ ∀ u v, InSelNaive G s m u → G.Edge u v → EdgeOk G s m enc v
/-- CLAUDE G16 selection check (`cfg_check_sel`): checks `EdgeOk` on all `InSelG16` blocks. -/
def CheckSelG16 (G : SpvCfg) (s m : Nat) (enc : Option LoopConstruct) : Prop :=
  SelHeaderOk G s m ∧ ∀ u v, InSelG16 G s m enc u → G.Edge u v → EdgeOk G s m enc v
theorem inSelG16_subset_naive {G : SpvCfg} {s m u : Nat} {enc : Option LoopConstruct}
    (h : InSelG16 G s m enc u) : InSelNaive G s m u := h.1
theorem checkSelNaive_implies_checkSelG16 {G : SpvCfg} {s m : Nat} {enc : Option LoopConstruct}
    (h : CheckSelNaive G s m enc) : CheckSelG16 G s m enc :=
  ⟨h.1, fun u v hu he => h.2 u v hu.1 he⟩
theorem inSelG16_hdr_mem {G : SpvCfg} {s m : Nat} {enc : Option LoopConstruct}
    (hs : Reach G G.entry s) (hhdr : SelHeaderOk G s m) (henc : EnclosesSel G enc s) :
    InSelG16 G s m enc s := by
  refine ⟨⟨hs, dom_refl hs, fun hsm => (hhdr (hsm ▸ hs)).1 hsm.symm, fun hrm => ?_⟩, ?_⟩
  · exact Classical.byContradiction fun hno =>
      (hhdr hrm).1 (dom_antisymm (dom_iff_not_reachAvoiding.mpr ⟨hs, hno⟩) (hhdr hrm).2)
  · cases enc with
    | none => trivial
    | some lp => exact ⟨henc.2.2.1, henc.2.1, henc.2.2.2⟩
/-- Core G16 Exactness Lemma: if `lp` encloses `s`, no block reachable from `s` without
    passing through `lp.merge` is ever excluded by the G16 filter. -/
theorem reach_from_sel_avoids_enclosing_merge {G : SpvCfg} {lp : LoopConstruct} {s u : Nat}
    (henc : InLoop G lp s) (hrm : Reach G G.entry lp.merge)
    (hsu : ReachAvoiding G (some lp.merge) s u) :
    ReachAvoiding G (some lp.merge) G.entry u :=
  reachAvoiding_trans (henc.2.2.2 hrm) hsu
/-- Core G16 Exclusion Characterization: any block in `InSelNaive \ InSelG16` is either
    `lp.cont`, `lp.merge`, or strictly dominated by `lp.merge`. -/
theorem excluded_by_g16_characterization {G : SpvCfg} {s m u : Nat} {lp : LoopConstruct}
    (hna : InSelNaive G s m u) (hnot : ¬ InSelG16 G s m (some lp) u) :
    u = lp.cont ∨ u = lp.merge ∨ (Reach G G.entry lp.merge ∧ StrictDom G lp.merge u) := by
  by_cases hc : u = lp.cont
  · exact Or.inl hc
  · by_cases hm : u = lp.merge
    · exact Or.inr (Or.inl hm)
    · right; right
      have hfail : ¬ (Reach G G.entry lp.merge → ReachAvoiding G (some lp.merge) G.entry u) :=
        fun h => hnot ⟨hna, hc, hm, h⟩
      have hrm : Reach G G.entry lp.merge :=
        Classical.byContradiction fun hnrm => hfail (fun h => absurd h hnrm)
      have hnoav : ¬ ReachAvoiding G (some lp.merge) G.entry u := fun hav => hfail (fun _ => hav)
      exact ⟨hrm, ⟨dom_iff_not_reachAvoiding.mpr ⟨hna.1, hnoav⟩, fun heq => hm heq.symm⟩⟩
/-- Any block dominated by `lp.merge` cannot be reached from `s` (inside `lp`) without
    first visiting `lp.merge`. -/
theorem strictDom_enclosing_merge_blocks_direct_walk {G : SpvCfg} {lp : LoopConstruct} {s u : Nat}
    (henc : InLoop G lp s) (hrm : Reach G G.entry lp.merge) (hdom : Dom G lp.merge u) :
    ¬ ReachAvoiding G (some lp.merge) s u := fun hsu =>
  (dom_iff_not_reachAvoiding.mp hdom).2 (reach_from_sel_avoids_enclosing_merge henc hrm hsu)

/-! === PART 4: SOUNDNESS OF G16 STRUCTURED EXIT VALIDATION === -/
/-- A walk from `u` to `v` that stays internal to selection `(s, m)` inside `enc`. -/
def InternalWalk (G : SpvCfg) (m : Nat) (enc : Option LoopConstruct)
    (u v : Nat) (p : List Nat) : Prop :=
  Walk G u v p ∧ ∀ z, z ∈ p → ¬ IsStructuredExit m enc z
/-- Inductive Step Soundness: under `CheckSelG16`, any non-exit edge from `InSelG16`
    lands inside `InSelG16`, preserving both `Dom(s)` and `ReachAvoiding elm`. -/
theorem checkSelG16_step_preserves_inSelG16 {G : SpvCfg} {s m u v : Nat}
    {enc : Option LoopConstruct}
    (hchk : CheckSelG16 G s m enc) (hu : InSelG16 G s m enc u)
    (he : G.Edge u v) (hnotExit : ¬ IsStructuredExit m enc v) :
    InSelG16 G s m enc v := by
  rcases hchk.2 u v hu he with hexit | ⟨hdomv, hnmv⟩
  · exact absurd hexit hnotExit
  · refine ⟨⟨reach_step hu.1.1 he, hdomv, fun hvm => hnotExit (Or.inl hvm), hnmv⟩, ?_⟩
    cases enc with
    | none => trivial
    | some lp =>
      have hne_lm : v ≠ lp.merge := fun h => hnotExit (Or.inr (Or.inl h))
      have hne_lc : v ≠ lp.cont  := fun h => hnotExit (Or.inr (Or.inr h))
      exact ⟨hne_lc, hne_lm, fun hrlm => reachAvoiding_step (hu.2.2.2 hrlm) he hne_lm⟩
/-- Path-Level Soundness: under `CheckSelG16`, every block reached from `s` by an
    `InternalWalk` belongs to `InSelG16` (and hence is dominated by `s`). -/
theorem checkSelG16_internalWalk_inSelG16 {G : SpvCfg} {s m v : Nat}
    {enc : Option LoopConstruct} {p : List Nat}
    (hchk : CheckSelG16 G s m enc)
    (hs : Reach G G.entry s) (henc : EnclosesSel G enc s)
    (hiw : InternalWalk G m enc s v p) :
    InSelG16 G s m enc v := by
  have go : ∀ {a b : Nat} {q : List Nat},
      Walk G a b q → InSelG16 G s m enc a → (∀ z, z ∈ q → ¬ IsStructuredExit m enc z) →
      InSelG16 G s m enc b := by
    intro a b q hq
    induction hq with
    | single _ => intro ha _; exact ha
    | @cons x y z q' hxy hyz ih =>
      intro hx hno
      have hy := checkSelG16_step_preserves_inSelG16 hchk hx hxy
        (hno y (List.Mem.tail _ (walk_head_mem hyz)))
      exact ih hy (fun w hw => hno w (List.Mem.tail _ hw))
  exact go hiw.1 (inSelG16_hdr_mem hs hchk.1 henc) hiw.2
/-- Main Soundness Theorem: under `CheckSelG16`, the first edge leaving `InSelG16` along
    any internal walk from `s` MUST target a legal SPIR-V structured exit (`m`, `elm`, `elc`). -/
theorem checkSelG16_first_exit_is_structured {G : SpvCfg} {s m u v : Nat}
    {enc : Option LoopConstruct} {p : List Nat}
    (hchk : CheckSelG16 G s m enc)
    (hs : Reach G G.entry s) (henc : EnclosesSel G enc s)
    (hiw : InternalWalk G m enc s u p) (he : G.Edge u v) (hleave : ¬ InSelG16 G s m enc v) :
    IsStructuredExit m enc v :=
  Classical.byContradiction fun hnotExit =>
    hleave (checkSelG16_step_preserves_inSelG16 hchk
      (checkSelG16_internalWalk_inSelG16 hchk hs henc hiw) he hnotExit)
/-- Merge-Bypass Soundness: under `CheckSelG16`, no internal walk from `s` can jump directly
    into `StrictDom G m` bypassing reachable selection merge `m`. -/
theorem checkSelG16_no_bypass_merge {G : SpvCfg} {s m u v : Nat}
    {enc : Option LoopConstruct} {p : List Nat}
    (hchk : CheckSelG16 G s m enc)
    (hs : Reach G G.entry s) (henc : EnclosesSel G enc s)
    (hiw : InternalWalk G m enc s u p) (he : G.Edge u v)
    (hrm : Reach G G.entry m) (hsdom : StrictDom G m v)
    (hnotLoopExit : match enc with | none => True | some lp => v ≠ lp.merge ∧ v ≠ lp.cont) :
    False := by
  have hu := checkSelG16_internalWalk_inSelG16 hchk hs henc hiw
  rcases hchk.2 u v hu he with hexit | ⟨_, hnmv⟩
  · rcases hexit with hvm | hlp
    · exact hsdom.2 hvm.symm
    · cases enc with
      | none => exact hlp
      | some lp => rcases hlp with h1 | h2; exact hnotLoopExit.1 h1; exact hnotLoopExit.2 h2
  · exact (dom_iff_not_reachAvoiding.mp hsdom.1).2 (hnmv hrm)
/-- Outer-Escape Soundness: under `CheckSelG16`, any edge from an internal walk escaping
    `Dom(s)` must target a legal structured exit `{m, elm, elc}`. -/
theorem checkSelG16_no_unstructured_escape {G : SpvCfg} {s m u v : Nat}
    {enc : Option LoopConstruct} {p : List Nat}
    (hchk : CheckSelG16 G s m enc)
    (hs : Reach G G.entry s) (henc : EnclosesSel G enc s)
    (hiw : InternalWalk G m enc s u p) (he : G.Edge u v) (hndom : ¬ Dom G s v) :
    IsStructuredExit m enc v := by
  rcases hchk.2 u v (checkSelG16_internalWalk_inSelG16 hchk hs henc hiw) he with hexit | ⟨hdomv, _⟩
  · exact hexit
  · exact absurd hdomv hndom

/-! === PART 5: MULTI-EXIT REJECTION COMPLETENESS & WHOLE-CFG VALIDATION === -/
/-- Witness of an unstructured exit from selection `(s, m)` inside `enc`. -/
def HasUnstructuredExit (G : SpvCfg) (s m : Nat) (enc : Option LoopConstruct) : Prop :=
  ∃ u v p, InternalWalk G m enc s u p ∧ G.Edge u v ∧ ¬ Dom G s v ∧ ¬ IsStructuredExit m enc v
/-- Main Rejection Theorem: G16 provably rejects EVERY CFG with an unstructured exit. -/
theorem unstructured_exit_rejected_by_g16 {G : SpvCfg} {s m : Nat}
    {enc : Option LoopConstruct}
    (hs : Reach G G.entry s) (henc : EnclosesSel G enc s)
    (hbad : HasUnstructuredExit G s m enc) : ¬ CheckSelG16 G s m enc := by
  intro hchk
  rcases hbad with ⟨u, v, p, hiw, he, hndom, hnotExit⟩
  exact hnotExit (checkSelG16_no_unstructured_escape hchk hs henc hiw he hndom)
/-- Multi-exit violation: selection inside `lp` escapes to a second exit `e2 ∉ {m, elm, elc}`. -/
def HasMultiExitViolation (G : SpvCfg) (s m : Nat) (lp : LoopConstruct) (e2 : Nat) : Prop :=
  e2 ≠ m ∧ e2 ≠ lp.merge ∧ e2 ≠ lp.cont ∧ ¬ Dom G s e2 ∧
  ∃ u p, InternalWalk G m (some lp) s u p ∧ G.Edge u e2
/-- Every multi-exit invalid loop/selection CFG is provably rejected by G16. -/
theorem multi_exit_violation_rejected_by_g16 {G : SpvCfg} {s m e2 : Nat} {lp : LoopConstruct}
    (hs : Reach G G.entry s) (henc : InLoop G lp s)
    (hviol : HasMultiExitViolation G s m lp e2) : ¬ CheckSelG16 G s m (some lp) := by
  rcases hviol with ⟨h1, h2, h3, hndom, u, p, hiw, he⟩
  apply unstructured_exit_rejected_by_g16 (enc := some lp) hs henc
  refine ⟨u, e2, p, hiw, he, hndom, fun hex => ?_⟩
  rcases hex with hm | hlp
  · exact h1 hm
  · rcases hlp with hlm | hlc; exact h2 hlm; exact h3 hlc
/-- Direct break from an inner-loop selection to an outer loop merge `outerMerge` is rejected. -/
theorem outer_loop_direct_break_rejected {G : SpvCfg} {s m outerMerge : Nat}
    {innerLp : LoopConstruct}
    (hs : Reach G G.entry s) (henc : InLoop G innerLp s)
    (hne_m : outerMerge ≠ m) (hne_lm : outerMerge ≠ innerLp.merge)
    (hne_lc : outerMerge ≠ innerLp.cont) (hndom : ¬ Dom G s outerMerge)
    (u : Nat) (p : List Nat) (hiw : InternalWalk G m (some innerLp) s u p)
    (he : G.Edge u outerMerge) : ¬ CheckSelG16 G s m (some innerLp) :=
  multi_exit_violation_rejected_by_g16 hs henc ⟨hne_m, hne_lm, hne_lc, hndom, u, p, hiw, he⟩
/-- If a reachable selection merge `m` equals `s` or is not dominated by `s`, G16 rejects. -/
theorem undominated_merge_rejected {G : SpvCfg} {s m : Nat} {enc : Option LoopConstruct}
    (hrm : Reach G G.entry m) (hbad : m = s ∨ ¬ Dom G s m) : ¬ CheckSelG16 G s m enc := by
  intro hchk
  rcases hchk.1 hrm with ⟨hne, hdom⟩
  rcases hbad with heq | hnd; exact hne heq; exact hnd hdom
/-- Whole-CFG structured metadata pairing loops and selections with enclosing loops. -/
structure SpvCfgMeta where
  loops : List LoopConstruct
  sels  : List (SelConstruct × Option LoopConstruct)
/-- Merge targets of all in-bounds loop and selection constructs. -/
def MergeTargets (G : SpvCfg) (cfgMeta : SpvCfgMeta) : List Nat :=
  (cfgMeta.loops.filter (fun lp => decide (lp.hdr < G.numBlocks))).map (·.merge) ++
  (cfgMeta.sels.filter (fun p => decide (p.1.hdr < G.numBlocks))).map (fun p => p.1.merge)
/-- Merge-block uniqueness (`spv_cfg_ok` first pass). -/
def UniqueMergeBlocks (G : SpvCfg) (cfgMeta : SpvCfgMeta) : Prop :=
  let ms := MergeTargets G cfgMeta
  (∀ m, m ∈ ms → m < G.numBlocks) ∧ ms.Nodup
/-- Whole-CFG G16 validity (`spv_cfg_ok`): merge uniqueness plus `CheckSelG16` on every
    reachable selection construct. -/
def SpvCfgValidG16 (G : SpvCfg) (cfgMeta : SpvCfgMeta) : Prop :=
  UniqueMergeBlocks G cfgMeta ∧
  ∀ sc enc, (sc, enc) ∈ cfgMeta.sels →
    Reach G G.entry sc.hdr →
    EnclosesSel G enc sc.hdr ∧ CheckSelG16 G sc.hdr sc.merge enc
theorem duplicate_merge_rejected {G : SpvCfg} {cfgMeta : SpvCfgMeta}
    (hdup : ¬ (MergeTargets G cfgMeta).Nodup) : ¬ SpvCfgValidG16 G cfgMeta :=
  fun h => hdup h.1.2
theorem invalid_sel_rejects_whole_cfg {G : SpvCfg} {cfgMeta : SpvCfgMeta}
    {sc : SelConstruct} {enc : Option LoopConstruct}
    (hmem : (sc, enc) ∈ cfgMeta.sels) (hreach : Reach G G.entry sc.hdr)
    (hbad : ¬ CheckSelG16 G sc.hdr sc.merge enc) : ¬ SpvCfgValidG16 G cfgMeta :=
  fun h => hbad (h.2 sc enc hmem hreach).2

/-! === PART 6: DECIDABLE REACHABILITY ENGINE & SOUNDNESS BRIDGE === -/
/-- Decidable edge predicate on `SpvCfg`. -/
def edgeB (G : SpvCfg) (u v : Nat) : Bool :=
  decide (u < G.numBlocks ∧ v < G.numBlocks ∧ v ∈ (G.term u).targets)
theorem edgeB_eq_true_iff {G : SpvCfg} {u v : Nat} : edgeB G u v = true ↔ G.Edge u v := by
  unfold edgeB SpvCfg.Edge; simp
/-- One step of forward reachability relaxation avoiding `skip`. -/
def relaxStep (G : SpvCfg) (skip : Option Nat) (vis : Nat → Bool) (v : Nat) : Bool :=
  if skip == some v then false
  else if vis v then true
  else (List.range G.numBlocks).any (fun u => vis u && edgeB G u v)
/-- `k`-step bounded forward reachability from `G.entry` avoiding `skip`. -/
def reachMaskAux (G : SpvCfg) (skip : Option Nat) : Nat → Nat → Bool
  | 0, v     => decide (v = G.entry ∧ skip ≠ some v)
  | k + 1, v => relaxStep G skip (reachMaskAux G skip k) v
/-- Full reachability mask computed in `G.numBlocks` rounds (models `cfg_reach`). -/
def reachMask (G : SpvCfg) (skip : Option Nat) (v : Nat) : Bool :=
  reachMaskAux G skip G.numBlocks v
theorem reachMaskAux_sound {G : SpvCfg} {skip : Option Nat} :
    ∀ k v, reachMaskAux G skip k v = true → ReachAvoiding G skip G.entry v
  | 0, v, h => by
    have ⟨hve, hne⟩ : v = G.entry ∧ skip ≠ some v := of_decide_eq_true h
    subst hve
    refine ⟨[G.entry], Walk.single G.entryLt, fun x hx hm => ?_⟩
    cases hm with | head => exact hne hx | tail _ hnil => cases hnil
  | k + 1, v, h => by
    unfold reachMaskAux relaxStep at h
    by_cases hsk : (skip == some v) = true
    · simp [hsk] at h
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hvis : reachMaskAux G skip k v = true
      · exact reachMaskAux_sound k v hvis
      · simp only [hvis, Bool.false_eq_true, ↓reduceIte] at h
        rw [List.any_eq_true] at h
        rcases h with ⟨u, _, hu_and⟩
        rw [Bool.and_eq_true] at hu_and
        have hu_av := reachMaskAux_sound k u hu_and.1
        have huv := edgeB_eq_true_iff.mp hu_and.2
        cases skip with
        | none => exact reachAvoiding_none_iff.mpr (reach_step (reachAvoiding_to_reach hu_av) huv)
        | some x =>
          have hvx : v ≠ x := fun heq => hsk (by subst heq; simp)
          exact reachAvoiding_step hu_av huv hvx
theorem reachMask_sound {G : SpvCfg} {skip : Option Nat} {v : Nat}
    (h : reachMask G skip v = true) : ReachAvoiding G skip G.entry v :=
  reachMaskAux_sound G.numBlocks v h
/-- A boolean mask `vis` is closed under avoiding-`skip` edges from `G.entry`. -/
def IsReachClosed (G : SpvCfg) (skip : Option Nat) (vis : Nat → Bool) : Prop :=
  (skip ≠ some G.entry → vis G.entry = true) ∧
  ∀ u v, u < G.numBlocks → v < G.numBlocks →
    vis u = true → G.Edge u v → skip ≠ some v → vis v = true
theorem reachClosed_complete {G : SpvCfg} {skip : Option Nat} {vis : Nat → Bool}
    (hcl : IsReachClosed G skip vis) {v : Nat}
    (h : ReachAvoiding G skip G.entry v) : vis v = true := by
  rcases h with ⟨p, hp, havoid⟩
  have go : ∀ {a b : Nat} {q : List Nat},
      Walk G a b q → vis a = true → (∀ x, skip = some x → x ∉ q) → vis b = true := by
    intro a b q hq
    induction hq with
    | single _ => intro ha _; exact ha
    | @cons x y z q' hxy hyz ih =>
      intro hx hav
      have hney : skip ≠ some y := fun hsk => hav y hsk (List.Mem.tail _ (walk_head_mem hyz))
      exact ih (hcl.2 x y hxy.1 hxy.2.1 hx hxy hney) (fun w hw hm => hav w hw (List.Mem.tail _ hm))
  exact go hp (hcl.1 (fun hsk => havoid G.entry hsk (walk_head_mem hp))) havoid
/-- Decidable fixed-point closure check for `reachMask G skip`. -/
def reachMaskClosedB (G : SpvCfg) (skip : Option Nat) : Bool :=
  (decide (skip = some G.entry) || reachMask G skip G.entry) &&
  (List.range G.numBlocks).all (fun u =>
    if reachMask G skip u then
      (G.term u).targets.all (fun v =>
        decide (v ≥ G.numBlocks) || (skip == some v) || reachMask G skip v)
    else true)
theorem reachMaskClosedB_sound {G : SpvCfg} {skip : Option Nat}
    (h : reachMaskClosedB G skip = true) : IsReachClosed G skip (reachMask G skip) := by
  unfold reachMaskClosedB at h
  rw [Bool.and_eq_true] at h
  constructor
  · intro hne
    rw [Bool.or_eq_true] at h
    rcases h.1 with heq | hr
    · exact absurd (of_decide_eq_true heq) hne
    · exact hr
  · intro u v hu hv hru he hnev
    rw [List.all_eq_true] at h
    have hstep := h.2 u (List.mem_range.mpr hu)
    simp only [hru, ↓reduceIte] at hstep
    rw [List.all_eq_true] at hstep
    have hv_step := hstep v he.2.2
    rw [Bool.or_eq_true, Bool.or_eq_true] at hv_step
    rcases hv_step with (hge | hsk) | hrv
    · exact absurd hv (Nat.not_lt.mpr (of_decide_eq_true hge))
    · exact absurd (beq_iff_eq.mp hsk) hnev
    · exact hrv
theorem reachMask_iff_reachAvoiding {G : SpvCfg} {skip : Option Nat}
    (hcl : reachMaskClosedB G skip = true) {v : Nat} :
    reachMask G skip v = true ↔ ReachAvoiding G skip G.entry v :=
  ⟨reachMask_sound, reachClosed_complete (reachMaskClosedB_sound hcl)⟩
/-- Decidable dominance test via `reachMask`. -/
def domB (G : SpvCfg) (d v : Nat) : Bool :=
  reachMask G none v && !reachMask G (some d) v
theorem domB_iff_dom {G : SpvCfg} {d v : Nat}
    (hcl0 : reachMaskClosedB G none = true) (hcld : reachMaskClosedB G (some d) = true) :
    domB G d v = true ↔ Dom G d v := by
  unfold domB
  rw [Bool.and_eq_true, Bool.not_eq_true', dom_iff_not_reachAvoiding,
      reachMask_iff_reachAvoiding hcl0, reachAvoiding_none_iff]
  constructor
  · rintro ⟨hr, hno⟩
    exact ⟨hr, fun hav => by have ht := (reachMask_iff_reachAvoiding hcld).mpr hav; rw [hno] at ht; cases ht⟩
  · rintro ⟨hr, hno⟩
    refine ⟨hr, ?_⟩
    cases hm : reachMask G (some d) v
    · rfl
    · exact absurd ((reachMask_iff_reachAvoiding hcld).mp hm) hno
/-- Decidable `CheckSelG16` verifier matching `zir_spv_cfg_verify.zed:cfg_check_sel`. -/
def edgeOkB (G : SpvCfg) (s m : Nat) (enc : Option LoopConstruct) (v : Nat) : Bool :=
  decide (v = m) ||
  (match enc with | none => false | some lp => decide (v = lp.merge ∨ v = lp.cont)) ||
  (!reachMask G (some s) v && (!reachMask G none m || reachMask G (some m) v))
def inSelG16B (G : SpvCfg) (s m : Nat) (enc : Option LoopConstruct) (u : Nat) : Bool :=
  (reachMask G none u && !reachMask G (some s) u && decide (u ≠ m) &&
    (!reachMask G none m || reachMask G (some m) u)) &&
  match enc with
  | none    => true
  | some lp => decide (u ≠ lp.cont) && decide (u ≠ lp.merge) &&
      (!reachMask G none lp.merge || reachMask G (some lp.merge) u)
def checkSelG16B (G : SpvCfg) (s m : Nat) (enc : Option LoopConstruct) : Bool :=
  (!reachMask G none m || (decide (m ≠ s) && !reachMask G (some s) m)) &&
  (List.range G.numBlocks).all (fun u =>
    if inSelG16B G s m enc u then
      (G.term u).targets.all (fun v => decide (v ≥ G.numBlocks) || edgeOkB G s m enc v)
    else true)
/-- Soundness of the executable `checkSelG16B` checker with respect to abstract `CheckSelG16`. -/
theorem checkSelG16B_sound {G : SpvCfg} {s m : Nat} {enc : Option LoopConstruct}
    (hcl0 : reachMaskClosedB G none = true)
    (hcls : reachMaskClosedB G (some s) = true)
    (hclm : reachMaskClosedB G (some m) = true)
    (hcllm : match enc with | none => True | some lp => reachMaskClosedB G (some lp.merge) = true)
    (hchk : checkSelG16B G s m enc = true) : CheckSelG16 G s m enc := by
  unfold checkSelG16B at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hhdr, hall⟩
  have hdoms : ∀ x, Reach G G.entry x → reachMask G (some s) x = false → Dom G s x := fun x hrx hfx =>
    dom_iff_not_reachAvoiding.mpr ⟨hrx, fun hav => by
      have ht := (reachMask_iff_reachAvoiding hcls).mpr hav; rw [hfx] at ht; cases ht⟩
  constructor
  · intro hrm
    have hrm_b : reachMask G none m = true :=
      (reachMask_iff_reachAvoiding hcl0).mpr (reachAvoiding_none_iff.mpr hrm)
    simp only [hrm_b, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hhdr
    exact ⟨of_decide_eq_true hhdr.1, hdoms m hrm hhdr.2⟩
  · intro u v hu he
    rw [List.all_eq_true] at hall
    have hstep := hall u (List.mem_range.mpr he.1)
    have hr0u : reachMask G none u = true :=
      (reachMask_iff_reachAvoiding hcl0).mpr (reachAvoiding_none_iff.mpr hu.1.1)
    have hnsu : reachMask G (some s) u = false := by
      cases hx : reachMask G (some s) u
      · rfl
      · exact absurd ((reachMask_iff_reachAvoiding hcls).mp hx) (dom_iff_not_reachAvoiding.mp hu.1.2.1).2
    have hnm_u : (!reachMask G none m || reachMask G (some m) u) = true := by
      cases hrmb : reachMask G none m
      · simp
      · simp only [Bool.not_true, Bool.false_or]
        exact (reachMask_iff_reachAvoiding hclm).mpr
          (hu.1.2.2.2 (reachAvoiding_none_iff.mp ((reachMask_iff_reachAvoiding hcl0).mp hrmb)))
    have hinNaive : (reachMask G none u && !reachMask G (some s) u &&
        decide (u ≠ m) && (!reachMask G none m || reachMask G (some m) u)) = true := by
      simp [hr0u, hnsu, hu.1.2.2.1, hnm_u, decide_eq_true]
    have hinB : inSelG16B G s m enc u = true := by
      unfold inSelG16B; rw [hinNaive, Bool.true_and]
      cases enc with
      | none => rfl
      | some lp =>
        have hnlm_u : (!reachMask G none lp.merge || reachMask G (some lp.merge) u) = true := by
          cases hrlmb : reachMask G none lp.merge
          · simp
          · simp only [Bool.not_true, Bool.false_or]
            exact (reachMask_iff_reachAvoiding hcllm).mpr
              (hu.2.2.2 (reachAvoiding_none_iff.mp ((reachMask_iff_reachAvoiding hcl0).mp hrlmb)))
        simp [hu.2.1, hu.2.2.1, hnlm_u, decide_eq_true]
    simp only [hinB, ↓reduceIte] at hstep
    rw [List.all_eq_true] at hstep
    have hv_ok := hstep v he.2.2
    rw [Bool.or_eq_true] at hv_ok
    rcases hv_ok with hge | heok
    · exact absurd he.2.1 (Nat.not_lt.mpr (of_decide_eq_true hge))
    · unfold edgeOkB at heok
      rw [Bool.or_eq_true, Bool.or_eq_true] at heok
      rcases heok with (hvm | hlp) | hint
      · exact Or.inl (Or.inl (of_decide_eq_true hvm))
      · cases enc with
        | none => cases hlp
        | some lp => exact Or.inl (Or.inr (of_decide_eq_true hlp))
      · rw [Bool.and_eq_true, Bool.not_eq_true'] at hint
        right
        refine ⟨hdoms v (reach_step hu.1.1 he) hint.1, fun hrm => ?_⟩
        have hrmb : reachMask G none m = true :=
          (reachMask_iff_reachAvoiding hcl0).mpr (reachAvoiding_none_iff.mpr hrm)
        have hnmv := hint.2
        simp only [hrmb, Bool.not_true, Bool.false_or] at hnmv
        exact (reachMask_iff_reachAvoiding hclm).mp hnmv

/-! === PART 7: POSITIVE WITNESSES, SEPARATION & NEGATIVE COUNTEREXAMPLES === -/
private theorem reach_of_mask {G : SpvCfg} {v : Nat}
    (h : reachMask G none v = true) : Reach G G.entry v :=
  reachAvoiding_none_iff.mp (reachMask_sound h)
private theorem not_dom_of_mask {G : SpvCfg} {d v : Nat}
    (h : reachMask G (some d) v = true) : ¬ Dom G d v :=
  fun hdom => (dom_iff_not_reachAvoiding.mp hdom).2 (reachMask_sound h)
private theorem inLoop_of_masks {G : SpvCfg} {lp : LoopConstruct} {s : Nat}
    (hcl0 : reachMaskClosedB G none = true) (hclh : reachMaskClosedB G (some lp.hdr) = true)
    (hdom : domB G lp.hdr s = true) (h1 : s ≠ lp.merge) (h2 : s ≠ lp.cont)
    (hav : reachMask G (some lp.merge) s = true) : InLoop G lp s :=
  ⟨(domB_iff_dom hcl0 hclh).mp hdom, h1, h2, fun _ => reachMask_sound hav⟩
/-- Positive Witness A (G16 Separation Graph): outer loop `(1,7,6)`, inner loop `(2,5,4)`,
    selection `s=3, m=4`. Inner loop exits ONLY via `3→5`; post-merge `6` is dominated by `3`. -/
def g16SepCfg : SpvCfg where
  numBlocks := 8; entry := 0; entryLt := by decide
  term
    | 0 => .jmp 1 | 1 => .brIf 2 7 | 2 => .jmp 3 | 3 => .brIf 5 4
    | 4 => .jmp 2 | 5 => .jmp 6    | 6 => .jmp 1 | _ => .ret
def g16SepInnerLoop : LoopConstruct := ⟨2, 5, 4⟩
/-- Pre-G16 naive check FALSELY REJECTS valid nested-loop break `g16SepCfg`. -/
theorem g16SepCfg_rejected_by_naive :
    ¬ CheckSelNaive g16SepCfg 3 4 (some g16SepInnerLoop) := by
  intro hnaive
  have h6 : InSelNaive g16SepCfg 3 4 6 :=
    ⟨reach_of_mask (by decide), (domB_iff_dom (by decide) (by decide)).mp (by decide),
     by decide, fun _ => reachMask_sound (show reachMask g16SepCfg (some 4) 6 = true by decide)⟩
  have he61 : g16SepCfg.Edge 6 1 := by unfold SpvCfg.Edge g16SepCfg Term.targets; decide
  rcases hnaive.2 6 1 h6 he61 with hexit | ⟨hdom31, _⟩
  · rcases hexit with h | h | h <;> cases h
  · exact not_dom_of_mask (show reachMask g16SepCfg (some 3) 1 = true by decide) hdom31
/-- CLAUDE G16 ACCEPTS `g16SepCfg` by soundly excluding post-merge block `6`. -/
theorem g16SepCfg_accepted_by_g16 : CheckSelG16 g16SepCfg 3 4 (some g16SepInnerLoop) :=
  checkSelG16B_sound (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Strict Separation Theorem: G16 accepts valid nested-loop break CFGs that naive rejects. -/
theorem g16_strictly_more_complete_than_naive :
    ∃ G s m enc, CheckSelG16 G s m enc ∧ ¬ CheckSelNaive G s m enc :=
  ⟨g16SepCfg, 3, 4, some g16SepInnerLoop, g16SepCfg_accepted_by_g16, g16SepCfg_rejected_by_naive⟩
/-- Positive Witness B (Exact 10-block RTG graph `mk_nested_loop_break_fn`). -/
def rtgNestedBreakCfg : SpvCfg where
  numBlocks := 10; entry := 0; entryLt := by decide
  term
    | 0 => .jmp 1 | 1 => .brIf 2 9 | 2 => .jmp 3 | 3 => .brIf 4 7 | 4 => .brIf 5 6
    | 5 => .jmp 8 | 6 => .jmp 3    | 7 => .jmp 8 | 8 => .jmp 1    | _ => .ret
def rtgNestedBreakMeta : SpvCfgMeta := ⟨[⟨1, 9, 8⟩, ⟨3, 8, 6⟩], [(⟨4, 6⟩, some ⟨3, 8, 6⟩)]⟩
/-- Exact 10-block RTG nested-loop break CFG is accepted by full `SpvCfgValidG16`. -/
theorem rtgNestedBreak_valid_g16 : SpvCfgValidG16 rtgNestedBreakCfg rtgNestedBreakMeta := by
  refine ⟨⟨fun m hm => by simp [MergeTargets, rtgNestedBreakMeta, rtgNestedBreakCfg] at hm ⊢; omega,
           by decide⟩, fun sc enc hmem _ => ?_⟩
  simp [rtgNestedBreakMeta] at hmem; rcases hmem with ⟨rfl, rfl⟩
  exact ⟨inLoop_of_masks (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
         checkSelG16B_sound (by decide) (by decide) (by decide) (by decide) (by decide)⟩
/-- Positive Witness C (Exact 11-block RTG graph `mk_nested_loop_break_postmerge_fn`). -/
def rtgPostMergeCfg : SpvCfg where
  numBlocks := 11; entry := 0; entryLt := by decide
  term
    | 0 => .jmp 1 | 1 => .brIf 2 10 | 2 => .jmp 3 | 3 => .brIf 4 7 | 4 => .brIf 5 6
    | 5 => .jmp 8 | 6 => .jmp 3     | 7 => .jmp 8 | 8 => .jmp 9    | 9 => .jmp 1 | _ => .ret
def rtgPostMergeMeta : SpvCfgMeta := ⟨[⟨1, 10, 9⟩, ⟨3, 8, 6⟩], [(⟨4, 6⟩, some ⟨3, 8, 6⟩)]⟩
/-- Exact 11-block RTG post-merge nested-loop break CFG is accepted by full `SpvCfgValidG16`. -/
theorem rtgPostMerge_valid_g16 : SpvCfgValidG16 rtgPostMergeCfg rtgPostMergeMeta := by
  refine ⟨⟨fun m hm => by simp [MergeTargets, rtgPostMergeMeta, rtgPostMergeCfg] at hm ⊢; omega,
           by decide⟩, fun sc enc hmem _ => ?_⟩
  simp [rtgPostMergeMeta] at hmem; rcases hmem with ⟨rfl, rfl⟩
  exact ⟨inLoop_of_masks (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
         checkSelG16B_sound (by decide) (by decide) (by decide) (by decide) (by decide)⟩
/-- Negative Counterexample 1 (Exact 11-block RTG `mk_invalid_multi_exit_loop_fn`). -/
def rtgInvalidMultiExitCfg : SpvCfg where
  numBlocks := 11; entry := 0; entryLt := by decide
  term
    | 0 => .jmp 1  | 1 => .brIf 3 2 | 2 => .jmp 10 | 3 => .brIf 9 4 | 4 => .brIf 8 5
    | 5 => .jmp 6  | 6 => .jmp 7    | 7 => .jmp 1  | 8 => .jmp 10   | 9 => .jmp 10 | _ => .ret
/-- G16 provably REJECTS the exact 11-block RTG multi-exit invalid loop CFG. -/
theorem rtgInvalidMultiExit_rejected_by_g16 :
    ¬ CheckSelG16 rtgInvalidMultiExitCfg 3 5 (some ⟨1, 2, 7⟩) := by
  have he39 : rtgInvalidMultiExitCfg.Edge 3 9 := by
    unfold SpvCfg.Edge rtgInvalidMultiExitCfg Term.targets; decide
  have he910 : rtgInvalidMultiExitCfg.Edge 9 10 := by
    unfold SpvCfg.Edge rtgInvalidMultiExitCfg Term.targets; decide
  have hiw : InternalWalk rtgInvalidMultiExitCfg 5 (some ⟨1, 2, 7⟩) 3 9 [3, 9] := by
    refine ⟨Walk.cons he39 (Walk.single he39.2.1), fun z hz hex => ?_⟩
    cases hz with
    | head => rcases hex with h | h | h <;> cases h
    | tail _ ht => cases ht with | head => rcases hex with h | h | h <;> cases h | tail _ hnil => cases hnil
  exact multi_exit_violation_rejected_by_g16 (reach_of_mask (by decide))
    (inLoop_of_masks (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    ⟨by decide, by decide, by decide, not_dom_of_mask (by decide), 9, [3, 9], hiw, he910⟩
/-- Negative Counterexample 2: Direct break from inner-loop selection to outer loop merge `7`. -/
def directOuterBreakCfg : SpvCfg where
  numBlocks := 8; entry := 0; entryLt := by decide
  term
    | 0 => .jmp 1 | 1 => .brIf 2 7 | 2 => .jmp 3 | 3 => .brIf 7 4
    | 4 => .jmp 2 | 5 => .jmp 6    | 6 => .jmp 1 | _ => .ret
/-- G16 provably REJECTS a direct break from an inner-loop selection to the outer loop merge. -/
theorem directOuterBreak_rejected_by_g16 :
    ¬ CheckSelG16 directOuterBreakCfg 3 4 (some ⟨2, 5, 4⟩) := by
  have he37 : directOuterBreakCfg.Edge 3 7 := by
    unfold SpvCfg.Edge directOuterBreakCfg Term.targets; decide
  have hiw : InternalWalk directOuterBreakCfg 4 (some ⟨2, 5, 4⟩) 3 3 [3] := by
    refine ⟨Walk.single (by decide), fun z hz hex => ?_⟩
    cases hz with | head => rcases hex with h | h | h <;> cases h | tail _ hnil => cases hnil
  exact outer_loop_direct_break_rejected (reach_of_mask (by decide))
    (inLoop_of_masks (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (not_dom_of_mask (by decide)) 3 [3] hiw he37
/-- Negative Counterexample 3: Cross-branch escape leaving `Dom(1)` to non-merge target `4`. -/
def crossBranchEscapeCfg : SpvCfg where
  numBlocks := 5; entry := 0; entryLt := by decide
  term
    | 0 => .brIf 1 4 | 1 => .brIf 2 3 | 2 => .jmp 4 | 3 => .jmp 4 | _ => .ret
/-- G16 provably REJECTS cross-branch escapes leaving `Dom(s)` to a non-merge target. -/
theorem crossBranchEscape_rejected_by_g16 :
    ¬ CheckSelG16 crossBranchEscapeCfg 1 3 none := by
  have he12 : crossBranchEscapeCfg.Edge 1 2 := by
    unfold SpvCfg.Edge crossBranchEscapeCfg Term.targets; decide
  have he24 : crossBranchEscapeCfg.Edge 2 4 := by
    unfold SpvCfg.Edge crossBranchEscapeCfg Term.targets; decide
  have hiw : InternalWalk crossBranchEscapeCfg 3 none 1 2 [1, 2] := by
    refine ⟨Walk.cons he12 (Walk.single he12.2.1), fun z hz hex => ?_⟩
    cases hz with
    | head => rcases hex with h | h <;> cases h
    | tail _ ht => cases ht with | head => rcases hex with h | h <;> cases h | tail _ hnil => cases hnil
  exact unstructured_exit_rejected_by_g16 (reach_of_mask (by decide)) trivial
    ⟨2, 4, [1, 2], hiw, he24, not_dom_of_mask (by decide), fun hex => by rcases hex with h | h <;> cases h⟩
/-- Negative Counterexample 4: Undominated reachable selection merge `4` for header `1`. -/
theorem undominatedMerge_rejected_by_g16 :
    ¬ CheckSelG16 crossBranchEscapeCfg 1 4 none :=
  undominated_merge_rejected (reach_of_mask (by decide)) (Or.inr (not_dom_of_mask (by decide)))
/-- Negative Counterexample 5: Duplicate merge block shared by a loop and a selection. -/
def dupMergeMeta : SpvCfgMeta := ⟨[⟨1, 8, 6⟩], [(⟨4, 8⟩, some ⟨1, 8, 6⟩)]⟩
theorem dupMerge_rejected_by_g16 : ¬ SpvCfgValidG16 rtgNestedBreakCfg dupMergeMeta :=
  duplicate_merge_rejected (by decide)

end ZedVerify.SpirvNestedLoopBreakCfgValidSound
