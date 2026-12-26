/-
  verify/lean/SsaPhiDominanceFrontierSound.lean

  Standalone zero-trust Lean 4.36 formalization of:
    SSA Phi Placement at the Iterated Dominance Frontier (IDF / DF+)
    Preserving Value Dominance, Unique Reaching Definitions, and Dynamic Semantics.

  Zero external imports (Lean 4 core `Init` only).
  Zero `sorry`, zero `axiom`, zero `admit`, zero `unsafe`, zero `implemented_by`.
-/

namespace SsaPhiDominanceFrontierSound

/-! ==========================================================================
    Section 1: Control Flow Graph (CFG), Paths, Reachability, and Dominance
    ========================================================================== -/

abbrev BlockId := Nat
abbrev VarId   := Nat
abbrev Val     := Int

/-- A control-flow graph with a designated entry block and directed edge relation. -/
structure CFG where
  entry : BlockId
  edge  : BlockId → BlockId → Prop

/-- Standard entry-block well-formedness: no CFG edge targets the entry block. -/
def EntryHasNoPred (g : CFG) : Prop :=
  ∀ u : BlockId, ¬ g.edge u g.entry

/-- Non-empty directed paths in `g`, constructed by appending edges at the end. -/
inductive Path (g : CFG) : BlockId → BlockId → List BlockId → Prop where
  | single (u : BlockId) : Path g u u [u]
  | step {u v w : BlockId} {p : List BlockId} :
      Path g u v p → g.edge v w → Path g u w (p ++ [w])

theorem Path.mem_start {g : CFG} {u w : BlockId} {p : List BlockId}
    (hp : Path g u w p) : u ∈ p := by
  induction hp with
  | single => exact List.mem_cons_self
  | step _ _ ih => exact List.mem_append_left _ ih

theorem Path.mem_end {g : CFG} {u w : BlockId} {p : List BlockId}
    (hp : Path g u w p) : w ∈ p := by
  induction hp with
  | single => exact List.mem_cons_self
  | step _ _ _ => exact List.mem_append_right _ List.mem_cons_self

theorem Path.append {g : CFG} {u v w : BlockId} {p1 p2 : List BlockId}
    (hp1 : Path g u v p1) (hp2 : Path g v w p2) :
    ∃ p, Path g u w p ∧ ∀ x, x ∈ p ↔ x ∈ p1 ∨ x ∈ p2 := by
  induction hp2 with
  | single =>
    refine ⟨p1, hp1, ?_⟩
    intro x
    constructor
    · intro hx; exact Or.inl hx
    · intro hx
      rcases hx with hx | hx
      · exact hx
      · simp at hx
        subst hx
        exact hp1.mem_end
  | step _ hedge ih =>
    rcases ih with ⟨p, hp, hmem⟩
    refine ⟨p ++ [_], Path.step hp hedge, ?_⟩
    intro x
    simp only [List.mem_append, List.mem_singleton, hmem]
    constructor
    · intro h
      rcases h with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · intro h
      rcases h with h1 | (h2 | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3

theorem Path.prefix_of_mem_ne {g : CFG} {u w x : BlockId} {p : List BlockId}
    (hp : Path g u w p) (hx : x ∈ p) (hne : x ≠ w) :
    ∃ p1, Path g u x p1 ∧ p1.length < p.length ∧ ∀ y, y ∈ p1 → y ∈ p := by
  induction hp with
  | single =>
    simp at hx
    exact absurd hx hne
  | @step v w' p' hp' _ ih =>
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · by_cases hxv : x = v
      · subst hxv
        refine ⟨p', hp', ?_, ?_⟩
        · simp [List.length_append]
        · intro y hy; exact List.mem_append_left _ hy
      · rcases ih hx' hxv with ⟨p1, hp1, hlen, hsub⟩
        refine ⟨p1, hp1, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · intro y hy; exact List.mem_append_left _ (hsub y hy)
    · exact absurd rfl hne

/-- Any path containing at least one node in `S` splits at the LAST node in `S`. -/
theorem Path.last_in_set {g : CFG} {u w : BlockId} {p : List BlockId}
    (S : BlockId → Prop) (hp : Path g u w p) (hex : ∃ x, x ∈ p ∧ S x) :
    ∃ d p1 p2, Path g u d p1 ∧ Path g d w p2 ∧ S d ∧
      (∀ y, y ∈ p1 → y ∈ p) ∧ (∀ y, y ∈ p2 → y ∈ p) ∧
      (∀ y, y ∈ p2 → y ≠ d → ¬ S y) := by
  induction hp with
  | single =>
    rcases hex with ⟨x, hx, hSx⟩
    simp at hx
    subst hx
    refine ⟨x, [x], [x], Path.single x, Path.single x, hSx, ?_, ?_, ?_⟩
    · intro y hy; exact hy
    · intro y hy; exact hy
    · intro y hy hne
      simp at hy
      exact absurd hy hne
  | @step v w' p' hp' hedge ih =>
    by_cases hSw : S w'
    · refine ⟨w', p' ++ [w'], [w'], Path.step hp' hedge, Path.single w', hSw, ?_, ?_, ?_⟩
      · intro y hy; exact hy
      · intro y hy
        simp at hy
        subst hy
        exact List.mem_append_right _ List.mem_cons_self
      · intro y hy hne
        simp at hy
        exact absurd hy hne
    · have hex' : ∃ x, x ∈ p' ∧ S x := by
        rcases hex with ⟨x, hx, hSx⟩
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · exact ⟨x, hx', hSx⟩
        · exact absurd hSx hSw
      rcases ih hex' with ⟨d, p1, p2', hp1, hp2', hSd, hsub1, hsub2, hlast⟩
      refine ⟨d, p1, p2' ++ [w'], hp1, Path.step hp2' hedge, hSd, ?_, ?_, ?_⟩
      · intro y hy; exact List.mem_append_left _ (hsub1 y hy)
      · intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy' | rfl
        · exact List.mem_append_left _ (hsub2 y hy')
        · exact List.mem_append_right _ List.mem_cons_self
      · intro y hy hne
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy' | rfl
        · exact hlast y hy' hne
        · exact hSw

/-- A block is reachable if there exists a path from `g.entry` to it. -/
def Reachable (g : CFG) (b : BlockId) : Prop :=
  ∃ p, Path g g.entry b p

theorem reachable_entry (g : CFG) : Reachable g g.entry :=
  ⟨[g.entry], Path.single g.entry⟩

theorem reachable_step {g : CFG} {u v : BlockId}
    (hu : Reachable g u) (hedge : g.edge u v) : Reachable g v := by
  rcases hu with ⟨p, hp⟩
  exact ⟨p ++ [v], Path.step hp hedge⟩

theorem reachable_of_path {g : CFG} {u v : BlockId} {p : List BlockId}
    (hu : Reachable g u) (hp : Path g u v p) : Reachable g v := by
  rcases hu with ⟨p0, hp0⟩
  rcases hp0.append hp with ⟨p', hp', _⟩
  exact ⟨p', hp'⟩

/-- `Dom g d b`: block `d` dominates block `b` (every path from `entry` to `b` passes through `d`). -/
def Dom (g : CFG) (d b : BlockId) : Prop :=
  ∀ p, Path g g.entry b p → d ∈ p

/-- `SDom g d b`: block `d` strictly dominates block `b`. -/
def SDom (g : CFG) (d b : BlockId) : Prop :=
  Dom g d b ∧ d ≠ b

theorem dom_refl (g : CFG) (b : BlockId) : Dom g b b := by
  intro p hp
  exact hp.mem_end

theorem dom_entry (g : CFG) (b : BlockId) : Dom g g.entry b := by
  intro p hp
  exact hp.mem_start

theorem dom_trans {g : CFG} {a b c : BlockId}
    (hab : Dom g a b) (hbc : Dom g b c) : Dom g a c := by
  intro p hp
  have hb : b ∈ p := hbc p hp
  by_cases hbc_eq : b = c
  · subst hbc_eq
    exact hab p hp
  · rcases hp.prefix_of_mem_ne hb hbc_eq with ⟨p1, hp1, _, hsub⟩
    exact hsub a (hab p1 hp1)

private theorem dom_antisym_aux {g : CFG} {a b : BlockId} :
    ∀ n : Nat, ∀ p : List BlockId, p.length = n →
      Path g g.entry a p → Dom g a b → Dom g b a → a = b := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih p hlen hp hab hba
  by_cases heq : a = b
  · exact heq
  · have hb : b ∈ p := hba p hp
    have hba_ne : b ≠ a := fun h => heq h.symm
    rcases hp.prefix_of_mem_ne hb hba_ne with ⟨p1, hp1, hlt1, _⟩
    have ha1 : a ∈ p1 := hab p1 hp1
    rcases hp1.prefix_of_mem_ne ha1 heq with ⟨p2, hp2, hlt2, _⟩
    have hlt : p2.length < n := by omega
    exact ih p2.length hlt p2 rfl hp2 hab hba

theorem dom_antisym {g : CFG} {a b : BlockId}
    (ha : Reachable g a) (hab : Dom g a b) (hba : Dom g b a) : a = b := by
  rcases ha with ⟨p, hp⟩
  exact dom_antisym_aux p.length p rfl hp hab hba

theorem sdom_irrefl (g : CFG) (b : BlockId) : ¬ SDom g b b := by
  intro ⟨_, hne⟩
  exact hne rfl

theorem sdom_asym {g : CFG} {a b : BlockId}
    (ha : Reachable g a) (hab : SDom g a b) : ¬ SDom g b a := by
  intro hba
  exact hab.2 (dom_antisym ha hab.1 hba.1)

theorem sdom_trans {g : CFG} {a b c : BlockId}
    (ha : Reachable g a) (hab : SDom g a b) (hbc : SDom g b c) : SDom g a c := by
  refine ⟨dom_trans hab.1 hbc.1, ?_⟩
  intro heq
  subst heq
  exact hab.2 (dom_antisym ha hab.1 hbc.1)

/-- Dominator tree linearity: any two dominators of a reachable block are ordered by dominance. -/
theorem dom_total_on_ancestors {g : CFG} {a b c : BlockId}
    (hc : Reachable g c) (hac : Dom g a c) (hbc : Dom g b c) :
    Dom g a b ∨ Dom g b a := by
  rcases hc with ⟨p, hp⟩
  have hex : ∃ x, x ∈ p ∧ (x = a ∨ x = b) := ⟨a, hac p hp, Or.inl rfl⟩
  rcases hp.last_in_set (fun x => x = a ∨ x = b) hex with
    ⟨d, _, p2, _, hp2, hSd, _, _, hlast⟩
  rcases hSd with rfl | rfl
  · right
    by_cases heq : b = d
    · subst heq; exact dom_refl g b
    · intro q hq
      rcases hq.append hp2 with ⟨r, hr, hmem⟩
      have hb_r : b ∈ r := hbc r hr
      rcases (hmem b).mp hb_r with hb_q | hb_p2
      · exact hb_q
      · exact absurd (Or.inr rfl) (hlast b hb_p2 heq)
  · left
    by_cases heq : a = d
    · subst heq; exact dom_refl g a
    · intro q hq
      rcases hq.append hp2 with ⟨r, hr, hmem⟩
      have ha_r : a ∈ r := hac r hr
      rcases (hmem a).mp ha_r with ha_q | ha_p2
      · exact ha_q
      · exact absurd (Or.inl rfl) (hlast a ha_p2 heq)

/-- If `d` strictly dominates `b`, then `d` dominates every predecessor `u` of `b`. -/
theorem sdom_imp_dom_pred {g : CFG} {d u b : BlockId}
    (hsdom : SDom g d b) (hedge : g.edge u b) : Dom g d u := by
  intro p hp
  have hmem := hsdom.1 (p ++ [b]) (Path.step hp hedge)
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with h | rfl
  · exact h
  · exact absurd rfl hsdom.2


/-! ==========================================================================
    Section 2: Dominance Frontier (DF) and Iterated Dominance Frontier (IDF)
    ========================================================================== -/

/-- Dominance Frontier `DF g x y` (Cytron et al. 1991):
    `x` dominates a reachable predecessor `p` of `y`, and `x` does not strictly dominate `y`. -/
def DF (g : CFG) (x y : BlockId) : Prop :=
  (∃ p, Reachable g p ∧ g.edge p y ∧ Dom g x p) ∧ ¬ SDom g x y

/-- One-step Dominance Frontier of a set of blocks `S`. -/
def DFSet (g : CFG) (S : BlockId → Prop) (y : BlockId) : Prop :=
  ∃ x, S x ∧ DF g x y

/-- Iterated Dominance Frontier `IDF g S` (least fixed point `DF+(S)`). -/
inductive IDF (g : CFG) (S : BlockId → Prop) : BlockId → Prop where
  | base {x y : BlockId} : S x → DF g x y → IDF g S y
  | step {x y : BlockId} : IDF g S x → DF g x y → IDF g S y

/-- The augmented definition set `S ∪ IDF(S)`: original definitions plus placed Phi blocks. -/
def DefPlusPhi (g : CFG) (S : BlockId → Prop) (b : BlockId) : Prop :=
  S b ∨ IDF g S b

theorem df_sub_idf {g : CFG} {S : BlockId → Prop} {y : BlockId}
    (h : DFSet g S y) : IDF g S y := by
  rcases h with ⟨x, hSx, hdf⟩
  exact IDF.base hSx hdf

theorem idf_closed {g : CFG} {S : BlockId → Prop} {x y : BlockId}
    (hx : DefPlusPhi g S x) (hdf : DF g x y) : IDF g S y := by
  rcases hx with hSx | hIx
  · exact IDF.base hSx hdf
  · exact IDF.step hIx hdf

theorem idf_mono {g : CFG} {S1 S2 : BlockId → Prop}
    (hsub : ∀ x, S1 x → S2 x) {y : BlockId} (hy : IDF g S1 y) : IDF g S2 y := by
  induction hy with
  | base hSx hdf => exact IDF.base (hsub _ hSx) hdf
  | step _ hdf ih => exact IDF.step ih hdf

theorem idf_idempotent {g : CFG} {S : BlockId → Prop} {y : BlockId} :
    IDF g (DefPlusPhi g S) y ↔ IDF g S y := by
  constructor
  · intro h
    induction h with
    | base hx hdf => exact idf_closed hx hdf
    | step _ hdf ih => exact IDF.step ih hdf
  · exact idf_mono (fun _ hx => Or.inl hx)

theorem not_idf_entry_of_no_pred {g : CFG} {S : BlockId → Prop}
    (hno : EntryHasNoPred g) : ¬ IDF g S g.entry := by
  intro h
  cases h with
  | base _ hdf =>
    rcases hdf.1 with ⟨p, _, hedge, _⟩
    exact hno p hedge
  | step _ hdf =>
    rcases hdf.1 with ⟨p, _, hedge, _⟩
    exact hno p hedge

/-- **Key Cytron et al. Path Lemma**:
    If `d ∈ S ∪ IDF(S)` is reachable, `p` is a path from `d` to `w`, and `d` does NOT
    dominate `w`, then `p` MUST visit some block `y ≠ d` in `IDF g S`. -/
theorem idf_path_lemma {g : CFG} {S : BlockId → Prop} {d w : BlockId} {p : List BlockId}
    (hd_reach : Reachable g d)
    (hd_def : DefPlusPhi g S d)
    (hp : Path g d w p)
    (hndom : ¬ Dom g d w) :
    ∃ y, y ∈ p ∧ y ≠ d ∧ IDF g S y := by
  induction hp with
  | single =>
    exact absurd (dom_refl g d) hndom
  | @step u w' p' hp' hedge ih =>
    by_cases hdom_u : Dom g d u
    · have hu_reach : Reachable g u := reachable_of_path hd_reach hp'
      have hnsdom : ¬ SDom g d w' := fun hs => hndom hs.1
      have hdf : DF g d w' := ⟨⟨u, hu_reach, hedge, hdom_u⟩, hnsdom⟩
      have hidf : IDF g S w' := idf_closed hd_def hdf
      have hne : w' ≠ d := by
        intro heq
        subst heq
        exact hndom (dom_refl g w')
      exact ⟨w', List.mem_append_right _ List.mem_cons_self, hne, hidf⟩
    · rcases ih hdom_u with ⟨y, hy_mem, hy_ne, hy_idf⟩
      exact ⟨y, List.mem_append_left _ hy_mem, hy_ne, hy_idf⟩


/-! ==========================================================================
    Section 3: Reaching Definitions, Value Dominance, and Path Independence
    ========================================================================== -/

/-- `ReachingDef g D d u`: `d ∈ D` is a reaching definition at `u`, witnessed by a path
    from `entry` to `d` and a suffix from `d` to `u` containing no other node in `D`. -/
def ReachingDef (g : CFG) (D : BlockId → Prop) (d u : BlockId) : Prop :=
  D d ∧ Reachable g d ∧
  ∃ p2, Path g d u p2 ∧ ∀ y, y ∈ p2 → y ≠ d → ¬ D y

/-- `EnteringReachingDef g D d u`: `d ∈ D` reaches the ENTRY of `u` along some
    incoming edge `pred → u` from a reachable predecessor `pred`. -/
def EnteringReachingDef (g : CFG) (D : BlockId → Prop) (d u : BlockId) : Prop :=
  ∃ pred, g.edge pred u ∧ ReachingDef g D d pred

/-- Existence of a reaching definition on any path that visits `D`. -/
theorem exists_reaching_def_of_path {g : CFG} {D : BlockId → Prop} {u : BlockId} {p : List BlockId}
    (hp : Path g g.entry u p) (hex : ∃ x, x ∈ p ∧ D x) :
    ∃ d, ReachingDef g D d u := by
  rcases hp.last_in_set D hex with ⟨d, p1, p2, hp1, hp2, hDd, _, _, hlast⟩
  exact ⟨d, hDd, ⟨p1, hp1⟩, p2, hp2, hlast⟩

/-- **Pillar 1 (SSA Value Dominance Theorem)**:
    When Phi nodes are placed at `IDF g S`, EVERY reaching definition `d` in `S ∪ IDF(S)`
    at block `u` dominates `u` (`Dom g d u`). -/
theorem reaching_def_dominates_use {g : CFG} {S : BlockId → Prop} {d u : BlockId}
    (hreach : ReachingDef g (DefPlusPhi g S) d u) :
    Dom g d u := by
  rcases hreach with ⟨hd_def, hd_reach, p2, hp2, hlast⟩
  by_cases hdom : Dom g d u
  · exact hdom
  · rcases idf_path_lemma hd_reach hd_def hp2 hdom with ⟨y, hy_mem, hy_ne, hy_idf⟩
    exact absurd (Or.inr hy_idf) (hlast y hy_mem hy_ne)

/-- **Pillar 2 (Unique / Path-Independent Reaching Definition Theorem)**:
    When Phi nodes are placed at `IDF g S`, any two reaching definitions `d1, d2`
    at the same block `u` MUST be equal (`d1 = d2`). -/
theorem reaching_def_unique {g : CFG} {S : BlockId → Prop} {d1 d2 u : BlockId}
    (h1 : ReachingDef g (DefPlusPhi g S) d1 u)
    (h2 : ReachingDef g (DefPlusPhi g S) d2 u) :
    d1 = d2 := by
  have hdom1 : Dom g d1 u := reaching_def_dominates_use h1
  have hdom2 : Dom g d2 u := reaching_def_dominates_use h2
  rcases h1 with ⟨hd1_def, hd1_reach, p1_suf, hp1_suf, hlast1⟩
  rcases h2 with ⟨hd2_def, hd2_reach, p2_suf, hp2_suf, hlast2⟩
  have hu_reach : Reachable g u := reachable_of_path hd1_reach hp1_suf
  by_cases heq : d1 = d2
  · exact heq
  · rcases dom_total_on_ancestors hu_reach hdom1 hdom2 with h12 | h21
    · have hndom21 : ¬ Dom g d2 d1 := fun h => heq (dom_antisym hd1_reach h12 h)
      have hex_avoid : ∃ r, Path g g.entry d1 r ∧ d2 ∉ r := by
        by_cases h : ∀ r, Path g g.entry d1 r → d2 ∈ r
        · exact absurd h hndom21
        · exact Classical.not_forall.mp h |> fun ⟨r, hr⟩ =>
            ⟨r, Classical.not_imp.mp hr⟩
      rcases hex_avoid with ⟨r, hr, hd2_not_r⟩
      rcases hr.append hp1_suf with ⟨q, hq, hmem⟩
      have hd2_q : d2 ∈ q := hdom2 q hq
      rcases (hmem d2).mp hd2_q with hd2_r | hd2_suf
      · exact absurd hd2_r hd2_not_r
      · exact absurd hd2_def (hlast1 d2 hd2_suf (fun h => heq h.symm))
    · have hndom12 : ¬ Dom g d1 d2 := fun h => heq (dom_antisym hd1_reach h h21)
      have hex_avoid : ∃ r, Path g g.entry d2 r ∧ d1 ∉ r := by
        by_cases h : ∀ r, Path g g.entry d2 r → d1 ∈ r
        · exact absurd h hndom12
        · exact Classical.not_forall.mp h |> fun ⟨r, hr⟩ =>
            ⟨r, Classical.not_imp.mp hr⟩
      rcases hex_avoid with ⟨r, hr, hd1_not_r⟩
      rcases hr.append hp2_suf with ⟨q, hq, hmem⟩
      have hd1_q : d1 ∈ q := hdom1 q hq
      rcases (hmem d1).mp hd1_q with hd1_r | hd1_suf
      · exact absurd hd1_r hd1_not_r
      · exact absurd hd1_def (hlast2 d1 hd1_suf heq)

/-- If `u ∉ IDF g S`, every reaching definition entering `u` from a predecessor
    STRICTLY dominates `u`. -/
theorem entering_reaching_def_sdom_of_not_idf {g : CFG} {S : BlockId → Prop} {d u : BlockId}
    (hnot_idf : ¬ IDF g S u)
    (hent : EnteringReachingDef g (DefPlusPhi g S) d u) :
    SDom g d u := by
  rcases hent with ⟨pred, hedge, hd_def, hd_reach, p2, hp2, hlast⟩
  have hpred_reach : Reachable g pred := reachable_of_path hd_reach hp2
  have hdom_pred : Dom g d pred :=
    reaching_def_dominates_use ⟨hd_def, hd_reach, p2, hp2, hlast⟩
  by_cases hsdom : SDom g d u
  · exact hsdom
  · have hdf : DF g d u := ⟨⟨pred, hpred_reach, hedge, hdom_pred⟩, hsdom⟩
    exact absurd (idf_closed hd_def hdf) hnot_idf

/-- If `u ∉ IDF g S`, the reaching definition entering `u` is unique across ALL
    reachable predecessors and ALL incoming paths. -/
theorem entering_reaching_def_unique_of_not_idf {g : CFG} {S : BlockId → Prop} {d1 d2 u : BlockId}
    (hnot_idf : ¬ IDF g S u)
    (h1 : EnteringReachingDef g (DefPlusPhi g S) d1 u)
    (h2 : EnteringReachingDef g (DefPlusPhi g S) d2 u) :
    d1 = d2 := by
  have hs1 : SDom g d1 u := entering_reaching_def_sdom_of_not_idf hnot_idf h1
  have hs2 : SDom g d2 u := entering_reaching_def_sdom_of_not_idf hnot_idf h2
  rcases h1 with ⟨pred1, hedge1, hd1_def, hd1_reach, p1, hp1, hlast1⟩
  rcases h2 with ⟨pred2, hedge2, hd2_def, hd2_reach, p2, hp2, hlast2⟩
  have hdom1_pred2 : Dom g d1 pred2 := sdom_imp_dom_pred hs1 hedge2
  have hdom2_pred1 : Dom g d2 pred1 := sdom_imp_dom_pred hs2 hedge1
  have hu_reach : Reachable g u := reachable_step (reachable_of_path hd1_reach hp1) hedge1
  by_cases heq : d1 = d2
  · exact heq
  · rcases dom_total_on_ancestors hu_reach hs1.1 hs2.1 with h12 | h21
    · have hndom21 : ¬ Dom g d2 d1 := fun h => heq (dom_antisym hd1_reach h12 h)
      have hex_avoid : ∃ r, Path g g.entry d1 r ∧ d2 ∉ r := by
        by_cases h : ∀ r, Path g g.entry d1 r → d2 ∈ r
        · exact absurd h hndom21
        · exact Classical.not_forall.mp h |> fun ⟨r, hr⟩ =>
            ⟨r, Classical.not_imp.mp hr⟩
      rcases hex_avoid with ⟨r, hr, hd2_not_r⟩
      rcases hr.append hp1 with ⟨q, hq, hmem⟩
      have hd2_q : d2 ∈ q := hdom2_pred1 q hq
      rcases (hmem d2).mp hd2_q with hd2_r | hd2_suf
      · exact absurd hd2_r hd2_not_r
      · exact absurd hd2_def (hlast1 d2 hd2_suf (fun h => heq h.symm))
    · have hndom12 : ¬ Dom g d1 d2 := fun h => heq (dom_antisym hd1_reach h h21)
      have hex_avoid : ∃ r, Path g g.entry d2 r ∧ d1 ∉ r := by
        by_cases h : ∀ r, Path g g.entry d2 r → d1 ∈ r
        · exact absurd h hndom12
        · exact Classical.not_forall.mp h |> fun ⟨r, hr⟩ =>
            ⟨r, Classical.not_imp.mp hr⟩
      rcases hex_avoid with ⟨r, hr, hd1_not_r⟩
      rcases hr.append hp2 with ⟨q, hq, hmem⟩
      have hd1_q : d1 ∈ q := hdom1_pred2 q hq
      rcases (hmem d1).mp hd1_q with hd1_r | hd1_suf
      · exact absurd hd1_r hd1_not_r
      · exact absurd hd1_def (hlast2 d1 hd1_suf heq)

/-- **Pillar 3 (Phi Operand Dominance Theorem)**:
    For every Phi node placed at `y ∈ IDF g S` and every reachable predecessor `pred` of `y`,
    any reaching definition `d_pred` at `pred` dominates `pred` (`Dom g d_pred pred`) and is unique. -/
theorem phi_operand_dominates_pred {g : CFG} {S : BlockId → Prop} {y pred d1 d2 : BlockId}
    (_hphi : IDF g S y) (_hedge : g.edge pred y)
    (h1 : ReachingDef g (DefPlusPhi g S) d1 pred)
    (h2 : ReachingDef g (DefPlusPhi g S) d2 pred) :
    Dom g d1 pred ∧ d1 = d2 :=
  ⟨reaching_def_dominates_use h1, reaching_def_unique h1 h2⟩


/-! ==========================================================================
    Section 4: Concrete Imperative IR, SSA IR, Construction, and Semantics
    ========================================================================== -/

/-- Source-level arithmetic expressions over mutable variables. -/
inductive Expr where
  | const (k : Val)
  | var   (v : VarId)
  | add   (e1 e2 : Expr)
  | sub   (e1 e2 : Expr)

/-- Source variable environment. -/
abbrev Env := VarId → Val

def evalExpr (env : Env) : Expr → Val
  | .const k    => k
  | .var v      => env v
  | .add e1 e2  => evalExpr env e1 + evalExpr env e2
  | .sub e1 e2  => evalExpr env e1 - evalExpr env e2

/-- A concrete imperative CFG program:
    - `cfg`: control flow graph
    - `initEnv`: initial values of variables at `cfg.entry`
    - `blockDef b v`: optional assignment `v := e` executed in block `b`'s body
      (all RHS expressions in `b` evaluate against the block-entry environment). -/
structure SrcProg where
  cfg      : CFG
  initEnv  : Env
  blockDef : BlockId → VarId → Option Expr

/-- Source definition blocks for variable `v`: `entry` (initialization) plus every block
    whose body assigns `v`. -/
def SrcDefs (prog : SrcProg) (v : VarId) (b : BlockId) : Prop :=
  b = prog.cfg.entry ∨ (prog.blockDef b v).isSome

/-- All SSA-defining blocks for variable `v`: source definitions plus IDF Phi blocks. -/
def AllDefs (prog : SrcProg) (v : VarId) (b : BlockId) : Prop :=
  DefPlusPhi prog.cfg (SrcDefs prog v) b

/-- Single-block source state transition. -/
def stepBlockSrc (prog : SrcProg) (b : BlockId) (env : Env) : Env :=
  fun v =>
    match prog.blockDef b v with
    | some e => evalExpr env e
    | none   => env v

/-- Dynamic execution of `SrcProg` along a CFG block trace `p`,
    returning the variable environment at the EXIT of the last block in `p`. -/
def execSrcAux (prog : SrcProg) (env : Env) : List BlockId → Env
  | []      => env
  | b :: bs => execSrcAux prog (stepBlockSrc prog b env) bs

def execSrc (prog : SrcProg) (p : List BlockId) : Env :=
  execSrcAux prog prog.initEnv p

theorem execSrcAux_append (prog : SrcProg) (env : Env) (p : List BlockId) (w : BlockId) :
    execSrcAux prog env (p ++ [w]) = stepBlockSrc prog w (execSrcAux prog env p) := by
  induction p generalizing env with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, execSrcAux]
    exact ih (stepBlockSrc prog b env)

theorem execSrc_single (prog : SrcProg) (b : BlockId) :
    execSrc prog [b] = stepBlockSrc prog b prog.initEnv := rfl

theorem execSrc_snoc (prog : SrcProg) (p : List BlockId) (w : BlockId) :
    execSrc prog (p ++ [w]) = stepBlockSrc prog w (execSrc prog p) :=
  execSrcAux_append prog prog.initEnv p w

/-- Entering environment at the final block of a non-empty trace `p`. -/
def enterSrcEnv (prog : SrcProg) (p : List BlockId) : Env :=
  execSrc prog p.dropLast

theorem enterSrcEnv_single (prog : SrcProg) (b : BlockId) :
    enterSrcEnv prog [b] = prog.initEnv := rfl

theorem enterSrcEnv_snoc (prog : SrcProg) (p : List BlockId) (w : BlockId) :
    enterSrcEnv prog (p ++ [w]) = execSrc prog p := by
  simp [enterSrcEnv]

/-- SSA definition site within a block: entry initialization, Phi node, or body assignment. -/
inductive DefSite where
  | init
  | phi
  | body
  deriving DecidableEq

/-- An SSA value name uniquely identifies its source variable, defining block, and phase. -/
structure SsaName where
  var   : VarId
  block : BlockId
  site  : DefSite
  deriving DecidableEq

/-- SSA-level expressions reference immutable SSA value names. -/
inductive SsaExpr where
  | const (k : Val)
  | ssa   (n : SsaName)
  | add   (e1 e2 : SsaExpr)
  | sub   (e1 e2 : SsaExpr)

abbrev SsaEnv := SsaName → Val

def evalSsaExpr (env : SsaEnv) : SsaExpr → Val
  | .const k    => k
  | .ssa n      => env n
  | .add e1 e2  => evalSsaExpr env e1 + evalSsaExpr env e2
  | .sub e1 e2  => evalSsaExpr env e1 - evalSsaExpr env e2

/-- Every reachable block has a reaching definition in `AllDefs prog v` (since `entry ∈ SrcDefs`). -/
theorem exists_reaching_def_of_reachable (prog : SrcProg) (v : VarId) {b : BlockId}
    (hb : Reachable prog.cfg b) :
    ∃ d, ReachingDef prog.cfg (AllDefs prog v) d b := by
  rcases hb with ⟨p, hp⟩
  exact exists_reaching_def_of_path hp
    ⟨prog.cfg.entry, hp.mem_start, Or.inl (Or.inl rfl)⟩

section ClassicalConstruction
attribute [local instance] Classical.propDecidable

/-- The unique reaching definition block of variable `v` at the exit of a reachable block `b`. -/
noncomputable def reachDefBlock (prog : SrcProg) (v : VarId) (b : BlockId) : BlockId :=
  if h : Reachable prog.cfg b then
    Classical.choose (exists_reaching_def_of_reachable prog v h)
  else
    prog.cfg.entry

theorem reachDefBlock_spec (prog : SrcProg) (v : VarId) {b : BlockId}
    (hb : Reachable prog.cfg b) :
    ReachingDef prog.cfg (AllDefs prog v) (reachDefBlock prog v b) b := by
  unfold reachDefBlock
  simp only [hb, ↓reduceDIte]
  exact Classical.choose_spec (exists_reaching_def_of_reachable prog v hb)

theorem reachDefBlock_eq_of_reaching (prog : SrcProg) (v : VarId) {d b : BlockId}
    (hb : Reachable prog.cfg b)
    (hreach : ReachingDef prog.cfg (AllDefs prog v) d b) :
    reachDefBlock prog v b = d :=
  reaching_def_unique (reachDefBlock_spec prog v hb) hreach

theorem reachDefBlock_self_of_allDefs (prog : SrcProg) (v : VarId) {b : BlockId}
    (hb : Reachable prog.cfg b) (hdef : AllDefs prog v b) :
    reachDefBlock prog v b = b := by
  apply reachDefBlock_eq_of_reaching prog v hb
  refine ⟨hdef, hb, [b], Path.single b, ?_⟩
  intro y hy hne
  simp at hy
  exact absurd hy hne

/-- The exiting SSA name produced directly by a defining block `d ∈ AllDefs prog v`. -/
noncomputable def defBlockExitName (prog : SrcProg) (v : VarId) (d : BlockId) : SsaName :=
  if (prog.blockDef d v).isSome then
    ⟨v, d, .body⟩
  else if IDF prog.cfg (SrcDefs prog v) d then
    ⟨v, d, .phi⟩
  else
    ⟨v, d, .init⟩

/-- The unique SSA name holding variable `v`'s live value at the EXIT of block `b`. -/
noncomputable def exitSsaName (prog : SrcProg) (v : VarId) (b : BlockId) : SsaName :=
  defBlockExitName prog v (reachDefBlock prog v b)

/-- Entering reaching definition block of `v` at `b` (when `b ≠ entry`). -/
theorem exists_entering_reaching_def (prog : SrcProg) (v : VarId) {b : BlockId}
    (hb : Reachable prog.cfg b) (hne : b ≠ prog.cfg.entry) :
    ∃ d, EnteringReachingDef prog.cfg (AllDefs prog v) d b := by
  rcases hb with ⟨p, hp⟩
  cases hp with
  | single => exact absurd rfl hne
  | @step pred _ p_pred hp_pred hedge =>
    have hpred_reach : Reachable prog.cfg pred := ⟨p_pred, hp_pred⟩
    rcases exists_reaching_def_of_reachable prog v hpred_reach with ⟨d, hd⟩
    exact ⟨d, pred, hedge, hd⟩

/-- The unique SSA name holding variable `v`'s live value at the ENTRY of block `b`
    (immediately after `b`'s Phi nodes execute, before `b`'s body assignments execute). -/
noncomputable def entrySsaName (prog : SrcProg) (v : VarId) (b : BlockId) : SsaName :=
  if IDF prog.cfg (SrcDefs prog v) b then
    ⟨v, b, .phi⟩
  else if h : b = prog.cfg.entry then
    ⟨v, prog.cfg.entry, .init⟩
  else if hreach : Reachable prog.cfg b then
    defBlockExitName prog v
      (Classical.choose (exists_entering_reaching_def prog v hreach h))
  else
    ⟨v, prog.cfg.entry, .init⟩

/-- Phi operand for variable `v` at Phi block `b` coming from predecessor `pred`. -/
noncomputable def phiArg (prog : SrcProg) (v : VarId) (_b pred : BlockId) : SsaName :=
  exitSsaName prog v pred

/-- Rename a source expression at block `b` using `entrySsaName`. -/
noncomputable def renameExpr (prog : SrcProg) (b : BlockId) : Expr → SsaExpr
  | .const k    => .const k
  | .var v      => .ssa (entrySsaName prog v b)
  | .add e1 e2  => .add (renameExpr prog b e1) (renameExpr prog b e2)
  | .sub e1 e2  => .sub (renameExpr prog b e1) (renameExpr prog b e2)

/-- Phi phase transition when entering block `w` from predecessor `u`:
    simultaneously writes `(v, w, .phi) := ssaEnv (phiArg prog v w u)` for every `v`
    with `w ∈ IDF(SrcDefs v)`. -/
noncomputable def stepPhiSsa (prog : SrcProg) (u w : BlockId) (ssaEnv : SsaEnv) : SsaEnv :=
  fun n =>
    if n.block = w ∧ n.site = .phi ∧ IDF prog.cfg (SrcDefs prog n.var) w then
      ssaEnv (phiArg prog n.var w u)
    else
      ssaEnv n

/-- Body phase transition at block `w`:
    simultaneously writes `(v, w, .body) := evalSsaExpr ssaEnv (renameExpr prog w e)`
    for every `v` with `blockDef w v = some e`. -/
noncomputable def stepBodySsa (prog : SrcProg) (w : BlockId) (ssaEnv : SsaEnv) : SsaEnv :=
  fun n =>
    if n.block = w ∧ n.site = .body then
      match prog.blockDef w n.var with
      | some e => evalSsaExpr ssaEnv (renameExpr prog w e)
      | none   => ssaEnv n
    else
      ssaEnv n

/-- Initial SSA register file at `entry` before `entry`'s body executes. -/
def initSsaEnv (prog : SrcProg) : SsaEnv :=
  fun n =>
    if n.block = prog.cfg.entry ∧ n.site = .init then
      prog.initEnv n.var
    else
      0

/-- Dynamic execution of the constructed SSA program along a block trace `p`,
    returning the SSA register file at the EXIT of the last block in `p`. -/
noncomputable def execSsaAux (prog : SrcProg) (prev : BlockId) (ssaEnv : SsaEnv) :
    List BlockId → SsaEnv
  | []      => ssaEnv
  | b :: bs => execSsaAux prog b (stepBodySsa prog b (stepPhiSsa prog prev b ssaEnv)) bs

noncomputable def execSsa (prog : SrcProg) : List BlockId → SsaEnv
  | []      => initSsaEnv prog
  | b :: bs => execSsaAux prog b (stepBodySsa prog b (initSsaEnv prog)) bs

theorem execSsaAux_snoc (prog : SrcProg) (prev : BlockId) (ssaEnv : SsaEnv)
    (bs : List BlockId) (w : BlockId) :
    execSsaAux prog prev ssaEnv (bs ++ [w]) =
      stepBodySsa prog w (stepPhiSsa prog (bs.getLast?.getD prev) w
        (execSsaAux prog prev ssaEnv bs)) := by
  induction bs generalizing prev ssaEnv with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, execSsaAux]
    rw [ih b (stepBodySsa prog b (stepPhiSsa prog prev b ssaEnv))]
    cases bs with
    | nil => rfl
    | cons b2 bs2 =>
      simp only [List.getLast?_cons_cons]
      cases hgl : (b2 :: bs2).getLast? with
      | none => simp at hgl
      | some x => rfl

theorem Path.getLast_eq {g : CFG} {u w : BlockId} {p : List BlockId}
    (hp : Path g u w p) : p.getLast? = some w := by
  induction hp with
  | single => rfl
  | step _ _ _ => simp [List.getLast?_append]

theorem execSsa_single (prog : SrcProg) (b : BlockId) :
    execSsa prog [b] = stepBodySsa prog b (initSsaEnv prog) := rfl

theorem execSsa_snoc_of_path (prog : SrcProg) {u w : BlockId} {p : List BlockId}
    (hp : Path prog.cfg prog.cfg.entry u p) :
    execSsa prog (p ++ [w]) =
      stepBodySsa prog w (stepPhiSsa prog u w (execSsa prog p)) := by
  have hlast : p.getLast? = some u := hp.getLast_eq
  cases p with
  | nil => simp at hlast
  | cons b bs =>
    simp only [List.cons_append, execSsa]
    rw [execSsaAux_snoc]
    cases bs with
    | nil =>
      simp at hlast
      subst hlast
      rfl
    | cons b2 bs2 =>
      simp only [List.getLast?_cons_cons] at hlast
      simp [hlast]

/-- SSA register file at the ENTRY of the final block in a trace `p`
    (right after Phi phase, before Body phase). -/
noncomputable def enterSsaEnv (prog : SrcProg) : List BlockId → SsaEnv
  | []      => initSsaEnv prog
  | [_]     => initSsaEnv prog
  | b :: bs =>
    match bs.getLast? with
    | none => initSsaEnv prog
    | some w =>
      let prevTrace := b :: bs.dropLast
      let u := prevTrace.getLast?.getD b
      stepPhiSsa prog u w (execSsa prog prevTrace)

theorem enterSsaEnv_single (prog : SrcProg) (b : BlockId) :
    enterSsaEnv prog [b] = initSsaEnv prog := rfl

theorem enterSsaEnv_snoc_of_path (prog : SrcProg) {u w : BlockId} {p : List BlockId}
    (hp : Path prog.cfg prog.cfg.entry u p) :
    enterSsaEnv prog (p ++ [w]) = stepPhiSsa prog u w (execSsa prog p) := by
  have hlast : p.getLast? = some u := hp.getLast_eq
  cases p with
  | nil => simp at hlast
  | cons b bs =>
    cases bs with
    | nil =>
      simp at hlast
      subst hlast
      rfl
    | cons b2 bs2 =>
      simp only [List.cons_append, enterSsaEnv]
      have hgl : (b2 :: (bs2 ++ [w])).getLast? = some w := by
        rw [← List.cons_append]
        exact List.getLast?_concat
      have hdl : (b2 :: (bs2 ++ [w])).dropLast = b2 :: bs2 := by
        rw [← List.cons_append]
        exact List.dropLast_concat
      rw [hgl, hdl]
      simp [hlast]


/-! ==========================================================================
    Section 5: Static SSA Well-Formedness & Value Dominance Proofs
    ========================================================================== -/

theorem defBlockExitName_var (prog : SrcProg) (v : VarId) (d : BlockId) :
    (defBlockExitName prog v d).var = v := by
  unfold defBlockExitName
  split
  · rfl
  · split <;> rfl

theorem defBlockExitName_block (prog : SrcProg) (v : VarId) (d : BlockId) :
    (defBlockExitName prog v d).block = d := by
  unfold defBlockExitName
  split
  · rfl
  · split <;> rfl

theorem exitSsaName_var (prog : SrcProg) (v : VarId) (b : BlockId) :
    (exitSsaName prog v b).var = v :=
  defBlockExitName_var prog v _

theorem exitSsaName_block (prog : SrcProg) (v : VarId) (b : BlockId) :
    (exitSsaName prog v b).block = reachDefBlock prog v b :=
  defBlockExitName_block prog v _

/-- **Static Value Dominance for Exit SSA Names**:
    Every live exiting SSA value at a reachable block `b` is defined in a block dominating `b`. -/
theorem exitSsaName_dominates (prog : SrcProg) (v : VarId) {b : BlockId}
    (hb : Reachable prog.cfg b) :
    Dom prog.cfg (exitSsaName prog v b).block b := by
  rw [exitSsaName_block]
  exact reaching_def_dominates_use (reachDefBlock_spec prog v hb)

/-- **Static Value Dominance for Entry SSA Names**:
    Every SSA value read inside a reachable block `b`'s body is defined in a block
    dominating `b` — specifically, either by `b`'s own Phi node (if `b ∈ IDF`) or by a
    block strictly dominating `b` (or `entry` when `b = entry`). -/
theorem entrySsaName_dominates (prog : SrcProg) (v : VarId) {b : BlockId}
    (hb : Reachable prog.cfg b) :
    Dom prog.cfg (entrySsaName prog v b).block b := by
  unfold entrySsaName
  by_cases hidf : IDF prog.cfg (SrcDefs prog v) b
  · simp only [hidf, ↓reduceIte]
    exact dom_refl prog.cfg b
  · simp only [hidf, ↓reduceIte]
    by_cases hent : b = prog.cfg.entry
    · simp only [hent, ↓reduceDIte]
      exact dom_refl prog.cfg prog.cfg.entry
    · simp only [hent, ↓reduceDIte, hb, defBlockExitName_block]
      have hspec := Classical.choose_spec (exists_entering_reaching_def prog v hb hent)
      exact (entering_reaching_def_sdom_of_not_idf hidf hspec).1

/-- Stronger strict-dominance version when `b ∉ IDF` and `b ≠ entry`. -/
theorem entrySsaName_sdom_of_not_idf (prog : SrcProg) (v : VarId) {b : BlockId}
    (hb : Reachable prog.cfg b) (hne : b ≠ prog.cfg.entry)
    (hnot_idf : ¬ IDF prog.cfg (SrcDefs prog v) b) :
    SDom prog.cfg (entrySsaName prog v b).block b := by
  unfold entrySsaName
  simp only [hnot_idf, ↓reduceIte, hne, ↓reduceDIte, hb, defBlockExitName_block]
  have hspec := Classical.choose_spec (exists_entering_reaching_def prog v hb hne)
  exact entering_reaching_def_sdom_of_not_idf hnot_idf hspec

/-- Every SSA name referenced in a renamed expression at reachable block `b` dominates `b`. -/
def SsaExprDominates (g : CFG) (b : BlockId) : SsaExpr → Prop
  | .const _    => True
  | .ssa n      => Dom g n.block b
  | .add e1 e2  => SsaExprDominates g b e1 ∧ SsaExprDominates g b e2
  | .sub e1 e2  => SsaExprDominates g b e1 ∧ SsaExprDominates g b e2

theorem renameExpr_dominates (prog : SrcProg) {b : BlockId} (hb : Reachable prog.cfg b) (e : Expr) :
    SsaExprDominates prog.cfg b (renameExpr prog b e) := by
  induction e with
  | const _ => trivial
  | var v => exact entrySsaName_dominates prog v hb
  | add _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | sub _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

/-- **Static Phi Operand Dominance**:
    Every Phi operand `phiArg prog v w pred` for a reachable predecessor `pred` of `w`
    is defined in a block dominating `pred`. -/
theorem phiArg_dominates_pred (prog : SrcProg) (v : VarId) {w pred : BlockId}
    (hpred : Reachable prog.cfg pred) :
    Dom prog.cfg (phiArg prog v w pred).block pred :=
  exitSsaName_dominates prog v hpred


/-! ==========================================================================
    Section 6: Dynamic Semantic Preservation (SSA ≡ Source Execution)
    ========================================================================== -/

/-- Key bridge lemma: when `w ∉ IDF` and `u → w` is an edge from a reachable predecessor `u`,
    the SSA name entering `w` is IDENTICAL to the SSA name exiting `u`. -/
theorem entrySsaName_eq_exitSsaName_pred (prog : SrcProg) (v : VarId) {u w : BlockId}
    (hno : EntryHasNoPred prog.cfg)
    (hu : Reachable prog.cfg u)
    (hedge : prog.cfg.edge u w)
    (hnot_idf : ¬ IDF prog.cfg (SrcDefs prog v) w) :
    entrySsaName prog v w = exitSsaName prog v u := by
  have hw : Reachable prog.cfg w := reachable_step hu hedge
  have hne : w ≠ prog.cfg.entry := fun h => hno u (h ▸ hedge)
  unfold entrySsaName exitSsaName
  simp only [hnot_idf, ↓reduceIte, hne, ↓reduceDIte, hw]
  have hspec1 := Classical.choose_spec (exists_entering_reaching_def prog v hw hne)
  have hspec2 : EnteringReachingDef prog.cfg (AllDefs prog v) (reachDefBlock prog v u) w :=
    ⟨u, hedge, reachDefBlock_spec prog v hu⟩
  have heq := entering_reaching_def_unique_of_not_idf hnot_idf hspec1 hspec2
  rw [heq]

/-- Key bridge lemma: when `w` has no body assignment for `v` (`blockDef w v = none`),
    the exiting SSA name at `w` equals the entering SSA name at `w`. -/
theorem exitSsaName_eq_entrySsaName_of_none (prog : SrcProg) (v : VarId) {w : BlockId}
    (hw : Reachable prog.cfg w)
    (hnone : prog.blockDef w v = none) :
    exitSsaName prog v w = entrySsaName prog v w := by
  unfold exitSsaName entrySsaName
  by_cases hidf : IDF prog.cfg (SrcDefs prog v) w
  · simp only [hidf, ↓reduceIte]
    have hall : AllDefs prog v w := Or.inr hidf
    rw [reachDefBlock_self_of_allDefs prog v hw hall]
    unfold defBlockExitName
    simp [hnone, hidf]
  · simp only [hidf, ↓reduceIte]
    by_cases hent : w = prog.cfg.entry
    · simp only [hent, ↓reduceDIte]
      subst hent
      have hall : AllDefs prog v prog.cfg.entry := Or.inl (Or.inl rfl)
      rw [reachDefBlock_self_of_allDefs prog v hw hall]
      unfold defBlockExitName
      simp [hnone, hidf]
    · simp only [hent, ↓reduceDIte, hw]
      have hnot_all : ¬ AllDefs prog v w := by
        intro h
        rcases h with (rfl | hsome) | hidf'
        · exact hent rfl
        · simp [hnone] at hsome
        · exact hidf hidf'
      have hspec := Classical.choose_spec (exists_entering_reaching_def prog v hw hent)
      rcases hspec with ⟨pred, hedge, hd_def, hd_reach, p2, hp2, hlast⟩
      have hreach_w : ReachingDef prog.cfg (AllDefs prog v)
          (Classical.choose (exists_entering_reaching_def prog v hw hent)) w := by
        refine ⟨hd_def, hd_reach, p2 ++ [w], Path.step hp2 hedge, ?_⟩
        intro y hy hne_y
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy' | rfl
        · exact hlast y hy' hne_y
        · exact hnot_all
      have heq := reachDefBlock_eq_of_reaching prog v hw hreach_w
      rw [heq]

/-- When `blockDef w v = some e`, the exiting SSA name at `w` is `(v, w, .body)`. -/
theorem exitSsaName_eq_body_of_some (prog : SrcProg) (v : VarId) {w : BlockId} {e : Expr}
    (hw : Reachable prog.cfg w) (hsome : prog.blockDef w v = some e) :
    exitSsaName prog v w = ⟨v, w, .body⟩ := by
  unfold exitSsaName
  have hall : AllDefs prog v w := Or.inl (Or.inr (by simp [hsome]))
  rw [reachDefBlock_self_of_allDefs prog v hw hall]
  unfold defBlockExitName
  simp [hsome]

/-- Evaluation of a renamed expression agrees with source expression evaluation
    whenever the SSA environment agrees with the source environment on all `entrySsaName`s. -/
theorem evalSsaExpr_rename_eq (prog : SrcProg) (b : BlockId) (ssaEnv : SsaEnv) (srcEnv : Env)
    (hagree : ∀ v, ssaEnv (entrySsaName prog v b) = srcEnv v) (e : Expr) :
    evalSsaExpr ssaEnv (renameExpr prog b e) = evalExpr srcEnv e := by
  induction e with
  | const _ => rfl
  | var v => exact hagree v
  | add _ _ ih1 ih2 => simp [renameExpr, evalSsaExpr, evalExpr, ih1, ih2]
  | sub _ _ ih1 ih2 => simp [renameExpr, evalSsaExpr, evalExpr, ih1, ih2]

/-- Phi phase does not clobber any `exitSsaName` of a variable whose `w ∉ IDF`. -/
theorem stepPhiSsa_preserves_of_not_idf (prog : SrcProg) (u w : BlockId) (ssaEnv : SsaEnv)
    (n : SsaName) (hnot_idf : ¬ IDF prog.cfg (SrcDefs prog n.var) w) :
    stepPhiSsa prog u w ssaEnv n = ssaEnv n := by
  unfold stepPhiSsa
  simp [hnot_idf]

/-- Body phase preserves any SSA name of variable `v` when `blockDef w v = none`. -/
theorem stepBodySsa_preserves_of_none (prog : SrcProg) (w : BlockId) (ssaEnv : SsaEnv)
    (n : SsaName) (hnone : prog.blockDef w n.var = none) :
    stepBodySsa prog w ssaEnv n = ssaEnv n := by
  unfold stepBodySsa
  split
  · simp [hnone]
  · rfl

/-- **Master Dynamic Semantic Preservation Theorem**:
    For any program whose entry block has no predecessors and ANY execution path `hp`
    from `entry` to `b`, the SSA register file at the exit of `b` evaluates every live
    variable's `exitSsaName` to the exact same value as the imperative source execution. -/
theorem ssa_exec_preserves_src_semantics (prog : SrcProg)
    (hno : EntryHasNoPred prog.cfg) :
    ∀ {b : BlockId} {p : List BlockId}, Path prog.cfg prog.cfg.entry b p → ∀ (v : VarId),
      execSsa prog p (exitSsaName prog v b) = execSrc prog p v := by
  intro b p hp
  induction hp with
  | single =>
    have hent_reach : Reachable prog.cfg prog.cfg.entry := reachable_entry prog.cfg
    have hnot_idf : ∀ x, ¬ IDF prog.cfg (SrcDefs prog x) prog.cfg.entry :=
      fun _ => not_idf_entry_of_no_pred hno
    have hagree_init : ∀ x, initSsaEnv prog (entrySsaName prog x prog.cfg.entry) = prog.initEnv x := by
      intro x
      unfold entrySsaName initSsaEnv
      simp [hnot_idf x]
    intro v
    rw [execSsa_single, execSrc_single]
    unfold stepBlockSrc
    cases hdef : prog.blockDef prog.cfg.entry v with
    | some e =>
      rw [exitSsaName_eq_body_of_some prog v hent_reach hdef]
      unfold stepBodySsa
      simp [hdef, evalSsaExpr_rename_eq prog prog.cfg.entry _ _ hagree_init e]
    | none =>
      rw [exitSsaName_eq_entrySsaName_of_none prog v hent_reach hdef]
      have hvar : (entrySsaName prog v prog.cfg.entry).var = v := by
        unfold entrySsaName
        simp [hnot_idf v]
      rw [stepBodySsa_preserves_of_none prog prog.cfg.entry (initSsaEnv prog) _ (by rw [hvar]; exact hdef)]
      exact hagree_init v
  | @step u w p_u hp_u hedge ih =>
    have hu_reach : Reachable prog.cfg u := ⟨p_u, hp_u⟩
    have hw_reach : Reachable prog.cfg w := reachable_step hu_reach hedge
    have hagree_enter :
        ∀ x, stepPhiSsa prog u w (execSsa prog p_u) (entrySsaName prog x w) =
             execSrc prog p_u x := by
      intro x
      by_cases hidf : IDF prog.cfg (SrcDefs prog x) w
      · have hent_eq : entrySsaName prog x w = ⟨x, w, .phi⟩ := by
          unfold entrySsaName
          simp [hidf]
        rw [hent_eq]
        unfold stepPhiSsa phiArg
        simp [hidf, ih x]
      · rw [entrySsaName_eq_exitSsaName_pred prog x hno hu_reach hedge hidf]
        have hvar : (exitSsaName prog x u).var = x := exitSsaName_var prog x u
        rw [stepPhiSsa_preserves_of_not_idf prog u w _ _ (by rw [hvar]; exact hidf)]
        exact ih x
    intro v
    rw [execSsa_snoc_of_path prog hp_u, execSrc_snoc]
    unfold stepBlockSrc
    cases hdef : prog.blockDef w v with
    | some e =>
      rw [exitSsaName_eq_body_of_some prog v hw_reach hdef]
      unfold stepBodySsa
      simp [hdef, evalSsaExpr_rename_eq prog w _ _ hagree_enter e]
    | none =>
      rw [exitSsaName_eq_entrySsaName_of_none prog v hw_reach hdef]
      have hvar : (entrySsaName prog v w).var = v := by
        rw [← exitSsaName_eq_entrySsaName_of_none prog v hw_reach hdef]
        exact exitSsaName_var prog v w
      rw [stepBodySsa_preserves_of_none prog w _ _ (by rw [hvar]; exact hdef)]
      exact hagree_enter v

/-- Corollary: every expression evaluated at the entry of `b` evaluates identically
    in SSA form and in the original imperative source program. -/
theorem ssa_enter_expr_preserves_src (prog : SrcProg)
    (hno : EntryHasNoPred prog.cfg)
    {b : BlockId} {p : List BlockId} (hp : Path prog.cfg prog.cfg.entry b p) (e : Expr) :
    evalSsaExpr (enterSsaEnv prog p) (renameExpr prog b e) =
      evalExpr (enterSrcEnv prog p) e := by
  apply evalSsaExpr_rename_eq prog b
  cases hp with
  | single =>
    intro x
    have hnot_idf : ¬ IDF prog.cfg (SrcDefs prog x) prog.cfg.entry :=
      not_idf_entry_of_no_pred hno
    rw [enterSsaEnv_single, enterSrcEnv_single]
    unfold entrySsaName initSsaEnv
    simp [hnot_idf]
  | @step u _ p_u hp_u hedge =>
    intro x
    have hu_reach : Reachable prog.cfg u := ⟨p_u, hp_u⟩
    rw [enterSsaEnv_snoc_of_path prog hp_u, enterSrcEnv_snoc]
    by_cases hidf : IDF prog.cfg (SrcDefs prog x) b
    · have hent_eq : entrySsaName prog x b = ⟨x, b, .phi⟩ := by
        unfold entrySsaName
        simp [hidf]
      rw [hent_eq]
      unfold stepPhiSsa phiArg
      simp [hidf, ssa_exec_preserves_src_semantics prog hno hp_u x]
    · rw [entrySsaName_eq_exitSsaName_pred prog x hno hu_reach hedge hidf]
      have hvar : (exitSsaName prog x u).var = x := exitSsaName_var prog x u
      rw [stepPhiSsa_preserves_of_not_idf prog u b _ _ (by rw [hvar]; exact hidf)]
      exact ssa_exec_preserves_src_semantics prog hno hp_u x

end ClassicalConstruction


/-! ==========================================================================
    Section 7: Concrete Negative-Control Counterexample / Refutation Theorems
    ========================================================================== -/

/-! ### Negative Control 1: Diamond CFG — Omitting Phi at DF breaks Dominance & Uniqueness -/

/-- Classic diamond CFG: `0 -> 1`, `0 -> 2`, `1 -> 3`, `2 -> 3`. -/
def diamondCFG : CFG where
  entry := 0
  edge u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

def diamondDefs : BlockId → Prop := fun b => b = 1 ∨ b = 2

def diamondProg : SrcProg where
  cfg := diamondCFG
  initEnv := fun _ => 0
  blockDef b v :=
    if v = 0 then
      if b = 1 then some (.const 10)
      else if b = 2 then some (.const 20)
      else none
    else none

theorem diamond_path_left : Path diamondCFG 0 3 [0, 1, 3] :=
  Path.step (Path.step (Path.single 0) (Or.inl ⟨rfl, rfl⟩))
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem diamond_path_right : Path diamondCFG 0 3 [0, 2, 3] :=
  Path.step (Path.step (Path.single 0) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- **Negative Control 1**:
    In `diamondCFG`, block `3 ∈ IDF({1, 2})`. If we omit the Phi node at `3`,
    neither `1` nor `2` dominates `3`, both `1` and `2` are distinct reaching definitions
    at `3` (violating uniqueness), and the two paths evaluate variable `0` to `10 ≠ 20`. -/
theorem neg_ctrl_1_diamond_missing_phi_refutation :
    IDF diamondCFG diamondDefs 3 ∧
    ¬ Dom diamondCFG 1 3 ∧
    ¬ Dom diamondCFG 2 3 ∧
    ReachingDef diamondCFG diamondDefs 1 3 ∧
    ReachingDef diamondCFG diamondDefs 2 3 ∧
    execSrc diamondProg [0, 1, 3] 0 ≠ execSrc diamondProg [0, 2, 3] 0 := by
  have hnot_dom_1_3 : ¬ Dom diamondCFG 1 3 := by
    intro h
    have hmem := h [0, 2, 3] diamond_path_right
    simp at hmem
  have hnot_dom_2_3 : ¬ Dom diamondCFG 2 3 := by
    intro h
    have hmem := h [0, 1, 3] diamond_path_left
    simp at hmem
  have hr1 : Reachable diamondCFG 1 :=
    ⟨[0, 1], Path.step (Path.single 0) (Or.inl ⟨rfl, rfl⟩)⟩
  have hr2 : Reachable diamondCFG 2 :=
    ⟨[0, 2], Path.step (Path.single 0) (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hdf13 : DF diamondCFG 1 3 :=
    ⟨⟨1, hr1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), dom_refl diamondCFG 1⟩,
     fun hs => hnot_dom_1_3 hs.1⟩
  have hidf3 : IDF diamondCFG diamondDefs 3 := IDF.base (Or.inl rfl) hdf13
  have hreach1 : ReachingDef diamondCFG diamondDefs 1 3 := by
    refine ⟨Or.inl rfl, hr1, [1, 3],
      Path.step (Path.single 1) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
    intro y hy hne hdef
    simp at hy
    rcases hy with rfl | rfl
    · exact hne rfl
    · rcases hdef with h | h <;> cases h
  have hreach2 : ReachingDef diamondCFG diamondDefs 2 3 := by
    refine ⟨Or.inr rfl, hr2, [2, 3],
      Path.step (Path.single 2) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), ?_⟩
    intro y hy hne hdef
    simp at hy
    rcases hy with rfl | rfl
    · exact hne rfl
    · rcases hdef with h | h <;> cases h
  have hne_exec : execSrc diamondProg [0, 1, 3] 0 ≠ execSrc diamondProg [0, 2, 3] 0 := by
    decide
  exact ⟨hidf3, hnot_dom_1_3, hnot_dom_2_3, hreach1, hreach2, hne_exec⟩


/-! ### Negative Control 2: Single-Step DF is Insufficient — IDF (DF+) is Strictly Required -/

/-- Cascading 2-level merge CFG:
    `0 -> 1`, `0 -> 4`, `1 -> 2`, `1 -> 3`, `2 -> 3`, `3 -> 4`.
    Defs of `x`: `{0, 2}`.
    1-step `DF({0, 2}) = {3}` misses block `4`, whereas `4 ∈ IDF({0, 2})`. -/
def cascadeCFG : CFG where
  entry := 0
  edge u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 4) ∨
    (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

def cascadeDefs : BlockId → Prop := fun b => b = 0 ∨ b = 2

/-- Augmented set with ONLY 1-step DF (missing iterated frontier node `4`): `{0, 2, 3}`. -/
def cascadeOneStepDF : BlockId → Prop := fun b => cascadeDefs b ∨ DFSet cascadeCFG cascadeDefs b

theorem cascade_path_04 : Path cascadeCFG 0 4 [0, 4] :=
  Path.step (Path.single 0) (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem cascade_path_013 : Path cascadeCFG 0 3 [0, 1, 3] :=
  Path.step (Path.step (Path.single 0) (Or.inl ⟨rfl, rfl⟩))
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-- **Negative Control 2**:
    In `cascadeCFG` with definitions `{0, 2}`:
    1. `4 ∉ DFSet cascadeCFG cascadeDefs` (1-step DF misses `4`).
    2. `4 ∈ IDF cascadeCFG cascadeDefs` (iterated DF catches `4` via `2 →df 3 →df 4`).
    3. Under 1-step DF placement (`{0, 2, 3}`), block `3` is a reaching definition at `4`
       that does NOT dominate `4`, and BOTH `0` and `3` reach `4` (uniqueness fails!). -/
theorem neg_ctrl_2_single_step_df_insufficient_needs_idf :
    ¬ DFSet cascadeCFG cascadeDefs 4 ∧
    IDF cascadeCFG cascadeDefs 4 ∧
    ¬ Dom cascadeCFG 3 4 ∧
    ReachingDef cascadeCFG cascadeOneStepDF 0 4 ∧
    ReachingDef cascadeCFG cascadeOneStepDF 3 4 := by
  have hnot_dom_2_0 : ¬ Dom cascadeCFG 2 0 := by
    intro h
    have hmem := h [0] (Path.single 0)
    simp at hmem
  have hnot_dom_2_3 : ¬ Dom cascadeCFG 2 3 := by
    intro h
    have hmem := h [0, 1, 3] cascade_path_013
    simp at hmem
  have hnot_dom_3_4 : ¬ Dom cascadeCFG 3 4 := by
    intro h
    have hmem := h [0, 4] cascade_path_04
    simp at hmem
  have hnot_df_4 : ¬ DFSet cascadeCFG cascadeDefs 4 := by
    intro ⟨x, hx, ⟨p, _, hedge, hdom_xp⟩, hnsdom⟩
    rcases hx with rfl | rfl
    · exact hnsdom ⟨dom_entry cascadeCFG 4, by decide⟩
    · rcases hedge with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
      · cases h
      · exact hnot_dom_2_0 hdom_xp
      · cases h
      · cases h
      · cases h
      · exact hnot_dom_2_3 hdom_xp
  have hr2 : Reachable cascadeCFG 2 :=
    ⟨[0, 1, 2], Path.step (Path.step (Path.single 0) (Or.inl ⟨rfl, rfl⟩))
                          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hr3 : Reachable cascadeCFG 3 := ⟨[0, 1, 3], cascade_path_013⟩
  have hdf23 : DF cascadeCFG 2 3 :=
    ⟨⟨2, hr2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), dom_refl cascadeCFG 2⟩,
     fun hs => hnot_dom_2_3 hs.1⟩
  have hdf34 : DF cascadeCFG 3 4 :=
    ⟨⟨3, hr3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), dom_refl cascadeCFG 3⟩,
     fun hs => hnot_dom_3_4 hs.1⟩
  have hidf4 : IDF cascadeCFG cascadeDefs 4 :=
    IDF.step (IDF.base (Or.inr rfl) hdf23) hdf34
  have hnot_one_4 : ¬ cascadeOneStepDF 4 := by
    intro h
    rcases h with (h0 | h2) | hdf
    · cases h0
    · cases h2
    · exact hnot_df_4 hdf
  have hreach0 : ReachingDef cascadeCFG cascadeOneStepDF 0 4 := by
    refine ⟨Or.inl (Or.inl rfl), reachable_entry cascadeCFG, [0, 4], cascade_path_04, ?_⟩
    intro y hy hne
    simp at hy
    rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact hnot_one_4
  have hreach3 : ReachingDef cascadeCFG cascadeOneStepDF 3 4 := by
    refine ⟨Or.inr ⟨2, Or.inr rfl, hdf23⟩, hr3, [3, 4],
      Path.step (Path.single 3) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))), ?_⟩
    intro y hy hne
    simp at hy
    rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact hnot_one_4
  exact ⟨hnot_df_4, hidf4, hnot_dom_3_4, hreach0, hreach3⟩


/-! ### Negative Control 3: Loop Backedge — Omitting Header Phi breaks Dominance & Uniqueness -/

/-- Loop CFG: `0 (entry) -> 1 (header)`, `1 -> 2 (body)`, `2 -> 1 (backedge)`, `1 -> 3 (exit)`. -/
def loopCFG : CFG where
  entry := 0
  edge u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3)

def loopDefs : BlockId → Prop := fun b => b = 0 ∨ b = 2

def loopProg : SrcProg where
  cfg := loopCFG
  initEnv := fun _ => 0
  blockDef b v :=
    if v = 0 then
      if b = 2 then some (.add (.var 0) (.const 1))
      else none
    else none

theorem loop_path_iter0 : Path loopCFG 0 1 [0, 1] :=
  Path.step (Path.single 0) (Or.inl ⟨rfl, rfl⟩)

theorem loop_path_iter1 : Path loopCFG 0 1 [0, 1, 2, 1] :=
  Path.step
    (Path.step
      (Path.step (Path.single 0) (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- **Negative Control 3**:
    In `loopCFG` with definitions `{0, 2}`, loop header `1 ∈ IDF({0, 2})`.
    Without a Phi at loop header `1`:
    - Body block `2` does NOT dominate header `1`.
    - Both `0` (before loop) and `2` (after backedge) are reaching definitions at `1`.
    - Dynamic execution evaluates variable `0` to `0` on `[0, 1]` vs `1` on `[0, 1, 2, 1]`. -/
theorem neg_ctrl_3_loop_missing_header_phi_refutation :
    IDF loopCFG loopDefs 1 ∧
    ¬ Dom loopCFG 2 1 ∧
    ReachingDef loopCFG loopDefs 0 1 ∧
    ReachingDef loopCFG loopDefs 2 1 ∧
    execSrc loopProg [0, 1] 0 ≠ execSrc loopProg [0, 1, 2, 1] 0 := by
  have hnot_dom_2_1 : ¬ Dom loopCFG 2 1 := by
    intro h
    have hmem := h [0, 1] loop_path_iter0
    simp at hmem
  have hr2 : Reachable loopCFG 2 :=
    ⟨[0, 1, 2], Path.step loop_path_iter0 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hdf21 : DF loopCFG 2 1 :=
    ⟨⟨2, hr2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), dom_refl loopCFG 2⟩,
     fun hs => hnot_dom_2_1 hs.1⟩
  have hidf1 : IDF loopCFG loopDefs 1 := IDF.base (Or.inr rfl) hdf21
  have hreach0 : ReachingDef loopCFG loopDefs 0 1 := by
    refine ⟨Or.inl rfl, reachable_entry loopCFG, [0, 1], loop_path_iter0, ?_⟩
    intro y hy hne hdef
    simp at hy
    rcases hy with rfl | rfl
    · exact hne rfl
    · rcases hdef with h | h <;> cases h
  have hreach2 : ReachingDef loopCFG loopDefs 2 1 := by
    refine ⟨Or.inr rfl, hr2, [2, 1],
      Path.step (Path.single 2) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
    intro y hy hne hdef
    simp at hy
    rcases hy with rfl | rfl
    · exact hne rfl
    · rcases hdef with h | h <;> cases h
  have hne_exec : execSrc loopProg [0, 1] 0 ≠ execSrc loopProg [0, 1, 2, 1] 0 := by
    decide
  exact ⟨hidf1, hnot_dom_2_1, hreach0, hreach2, hne_exec⟩


/-! ### Negative Control 4: Unreachable Predecessor Does NOT Create Spurious Phi -/

/-- CFG with an unreachable dead predecessor `2 -> 1` alongside `0 (entry) -> 1`. -/
def deadPredCFG : CFG where
  entry := 0
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)

def deadPredDefs : BlockId → Prop := fun b => b = 0 ∨ b = 2

/-- **Negative Control 4**:
    In `deadPredCFG`, dead block `2` is unreachable, so `2` cannot witness `DF` into `1`,
    and `1 ∉ IDF({0, 2})` — no spurious Phi is placed at `1`. -/
theorem neg_ctrl_4_unreachable_pred_no_spurious_phi :
    ¬ Reachable deadPredCFG 2 ∧
    SDom deadPredCFG 0 1 ∧
    ¬ DF deadPredCFG 2 1 ∧
    ¬ IDF deadPredCFG deadPredDefs 1 := by
  have hunreach2 : ¬ Reachable deadPredCFG 2 := by
    intro ⟨p, hp⟩
    cases hp with
    | step _ hedge =>
      rcases hedge with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hsdom01 : SDom deadPredCFG 0 1 := ⟨dom_entry deadPredCFG 1, by decide⟩
  have hnot_df21 : ¬ DF deadPredCFG 2 1 := by
    intro ⟨⟨p, hp_reach, hedge, hdom2p⟩, _⟩
    rcases hedge with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hmem := hdom2p [0] (Path.single 0)
      simp at hmem
    · exact hunreach2 hp_reach
  have hnot_idf1 : ¬ IDF deadPredCFG deadPredDefs 1 := by
    intro h
    have hno_df_to_1 : ∀ x, ¬ DF deadPredCFG x 1 := by
      intro x ⟨⟨p, hp_reach, hedge, hdom_xp⟩, hnsdom⟩
      rcases hedge with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have hx0 : x = 0 := by
          have hmem := hdom_xp [0] (Path.single 0)
          simp at hmem
          exact hmem
        subst hx0
        exact hnsdom hsdom01
      · exact hunreach2 hp_reach
    cases h with
    | base _ hdf => exact hno_df_to_1 _ hdf
    | step _ hdf => exact hno_df_to_1 _ hdf
  exact ⟨hunreach2, hsdom01, hnot_df21, hnot_idf1⟩


/-! ==========================================================================
    Section 8: Master Soundness Theorem & Zero-Trust Axiom Audit
    ========================================================================== -/

/-- **Master Soundness Theorem**:
    SSA Phi placement at the Iterated Dominance Frontier (`IDF`) satisfies:
    1. **Value Dominance**: every reaching definition in `S ∪ IDF(S)` dominates its use block.
    2. **Unique Reaching Definitions**: reaching definitions in `S ∪ IDF(S)` are path-independent.
    3. **Phi Operand Dominance**: every Phi operand at `y ∈ IDF(S)` dominates its predecessor.
    4. **Static SSA Expression Dominance**: every renamed expression operand dominates its block.
    5. **Dynamic Semantic Preservation**: SSA execution preserves imperative source execution
       at every block exit and every block-entry expression evaluation along all reachable paths. -/
theorem ssa_phi_dominance_frontier_sound :
    (∀ (g : CFG) (S : BlockId → Prop) (d u : BlockId),
        ReachingDef g (DefPlusPhi g S) d u → Dom g d u) ∧
    (∀ (g : CFG) (S : BlockId → Prop) (d1 d2 u : BlockId),
        ReachingDef g (DefPlusPhi g S) d1 u →
        ReachingDef g (DefPlusPhi g S) d2 u → d1 = d2) ∧
    (∀ (g : CFG) (S : BlockId → Prop) (y pred d1 d2 : BlockId),
        IDF g S y → g.edge pred y →
        ReachingDef g (DefPlusPhi g S) d1 pred →
        ReachingDef g (DefPlusPhi g S) d2 pred →
        Dom g d1 pred ∧ d1 = d2) ∧
    (∀ (prog : SrcProg) (b : BlockId) (e : Expr),
        Reachable prog.cfg b → SsaExprDominates prog.cfg b (renameExpr prog b e)) ∧
    (∀ (prog : SrcProg), EntryHasNoPred prog.cfg →
        ∀ (b : BlockId) (p : List BlockId), Path prog.cfg prog.cfg.entry b p → ∀ (v : VarId),
          execSsa prog p (exitSsaName prog v b) = execSrc prog p v) ∧
    (∀ (prog : SrcProg), EntryHasNoPred prog.cfg →
        ∀ (b : BlockId) (p : List BlockId), Path prog.cfg prog.cfg.entry b p → ∀ (e : Expr),
          evalSsaExpr (enterSsaEnv prog p) (renameExpr prog b e) =
            evalExpr (enterSrcEnv prog p) e) :=
  ⟨fun _ _ _ _ h => reaching_def_dominates_use h,
   fun _ _ _ _ _ h1 h2 => reaching_def_unique h1 h2,
   fun _ _ _ _ _ _ hphi hedge h1 h2 => phi_operand_dominates_pred hphi hedge h1 h2,
   fun prog _ e hb => renameExpr_dominates prog hb e,
   fun prog hno _ _ hp v => ssa_exec_preserves_src_semantics prog hno hp v,
   fun prog hno _ _ hp e => ssa_enter_expr_preserves_src prog hno hp e⟩

#print axioms SsaPhiDominanceFrontierSound.ssa_phi_dominance_frontier_sound

end SsaPhiDominanceFrontierSound
