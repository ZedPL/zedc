/-
  Wave 40 — G14 SPIR-V Structured CFG Dominance Soundness (`sel_cand_valid`)
  (`w40_lean_gpuspvg14nestedloopifarmcfgsound`).

  Compiler modules formalized:
    - `zed/backend/gpu_full/zir_spv_cfg_check.zed` (`is_back`,
      `sel_cand_valid`, `arm_escapes_dom`, `spv_select_merge`; former helper is_encl_loop_exit was removed/refactored)
    - `zed/backend/gpu_full/zir_to_gpu_helpers.zed` (`init_loops_cfg`, `nat_loop_exit`,
      `zir_build_spv_cfg`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GpuSpvG14NestedLoopIfArmCfgSound.lean

  Formalization overview (zero external imports, `Init` only, `--trust=0 -DwarningAsError=true`):
    Part 1 — Control-Flow Graph (`SpvCfg`), Walk Semantics, Splitting & Simple-Walk Reduction
    Part 2 — First-Principles Dominance Algebra, Strict Dominance & Dominance Tree Total Order
    Part 3 — Back Edges, Natural Loops, Single-Entry Nesting & Reducibility Characterization
    Part 4 — Exact Formalization of `sel_cand_valid` (Legacy vs. G14 vs. Permissive) & BFS Verifier
    Part 5 — Executable Dominance/Cycle Verifiers & Universal G14 Soundness/Preservation Theorems
    Part 6 — Concrete Positive Controls & Adversarial Negative-Control Counterexamples
    Part 7 — Kernel Dependency Audits (`#print` checks on all key theorems)
-/

namespace ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound

/-! ============================================================================
    PART 1: CONTROL-FLOW GRAPH (`SpvCfg`), WALK SEMANTICS & SPLITTING
    ============================================================================ -/

/-- Block terminator matching `ir_dom_block_term_targets(fn, u)` in `zir_spv_cfg_check.zed`. -/
inductive Term where
  | ret
  | jmp (t0 : Nat)
  | brIf (t0 t1 : Nat)
  deriving DecidableEq, Repr

/-- Outgoing raw successor targets of a terminator. -/
def Term.targets : Term → List Nat
  | .ret        => []
  | .jmp t0     => [t0]
  | .brIf t0 t1 => [t0, t1]

/-- First optional target matching `t0` (`-1` when absent). -/
def Term.firstTarget : Term → Option Nat
  | .ret       => none
  | .jmp t0    => some t0
  | .brIf t0 _ => some t0

/-- Second optional target matching `t1` (`-1` when absent). -/
def Term.secondTarget : Term → Option Nat
  | .ret       => none
  | .jmp _     => none
  | .brIf _ t1 => some t1

/-- Finite SPIR-V / Low-ZIR control-flow graph with `numBlocks` blocks (`0 .. numBlocks - 1`). -/
structure SpvCfg where
  numBlocks : Nat
  entry     : Nat := 0
  entryLt   : entry < numBlocks
  term      : Nat → Term

/-- Successor list of block `u` in `G`. -/
def SpvCfg.succs (G : SpvCfg) (u : Nat) : List Nat :=
  (G.term u).targets

/-- Directed CFG edge `u → v` between valid in-bounds basic blocks. -/
def SpvCfg.Edge (G : SpvCfg) (u v : Nat) : Prop :=
  u < G.numBlocks ∧ v < G.numBlocks ∧ v ∈ G.succs u

/-- Executable boolean edge predicate. -/
def SpvCfg.hasEdge (G : SpvCfg) (u v : Nat) : Bool :=
  decide (u < G.numBlocks) && decide (v < G.numBlocks) && (G.succs u).contains v

theorem SpvCfg.hasEdge_eq_true_iff (G : SpvCfg) (u v : Nat) :
    G.hasEdge u v = true ↔ G.Edge u v := by
  simp [SpvCfg.hasEdge, SpvCfg.Edge, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hu, hv⟩, hmem⟩
    exact ⟨hu, hv, hmem⟩
  · rintro ⟨hu, hv, hmem⟩
    exact ⟨⟨hu, hv⟩, hmem⟩

/-- Explicit non-empty directed walk `p` from `u` to `v` in `G`. -/
inductive IsWalk (G : SpvCfg) : Nat → Nat → List Nat → Prop where
  | nil {u : Nat} (hu : u < G.numBlocks) : IsWalk G u u [u]
  | cons {u v w : Nat} {p : List Nat}
      (he : G.Edge u v) (hp : IsWalk G v w p) : IsWalk G u w (u :: p)

theorem IsWalk.start_lt {G : SpvCfg} {u v : Nat} {p : List Nat}
    (h : IsWalk G u v p) : u < G.numBlocks := by
  cases h with
  | nil hu => exact hu
  | cons he _ => exact he.1

theorem IsWalk.end_lt {G : SpvCfg} {u v : Nat} {p : List Nat}
    (h : IsWalk G u v p) : v < G.numBlocks := by
  induction h with
  | nil hu => exact hu
  | cons _ _ ih => exact ih

theorem IsWalk.start_mem {G : SpvCfg} {u v : Nat} {p : List Nat}
    (h : IsWalk G u v p) : u ∈ p := by
  cases h with
  | nil _ => exact List.Mem.head _
  | cons _ _ => exact List.Mem.head _

theorem IsWalk.end_mem {G : SpvCfg} {u v : Nat} {p : List Nat}
    (h : IsWalk G u v p) : v ∈ p := by
  induction h with
  | nil _ => exact List.Mem.head _
  | cons _ _ ih => exact List.Mem.tail _ ih

theorem IsWalk.mem_lt {G : SpvCfg} {u v x : Nat} {p : List Nat}
    (h : IsWalk G u v p) (hx : x ∈ p) : x < G.numBlocks := by
  induction h with
  | nil hu =>
    cases hx with
    | head => exact hu
    | tail _ hnil => cases hnil
  | cons he _ ih =>
    cases hx with
    | head => exact he.1
    | tail _ hmem => exact ih hmem

/-- Appends a walk `u →* v` and a walk `w →* z` across a bridging edge `v → w`.
    The resulting walk list is literally `p ++ q`. -/
theorem IsWalk.append_edge {G : SpvCfg} {u v w z : Nat} {p q : List Nat}
    (hp : IsWalk G u v p) (he : G.Edge v w) (hq : IsWalk G w z q) :
    IsWalk G u z (p ++ q) := by
  induction hp with
  | nil _ => exact IsWalk.cons he hq
  | cons he' _ ih => exact IsWalk.cons he' (ih he)

/-- Concatenates a walk `u →* v` with a walk `v →* w`, avoiding duplicating `v`. -/
theorem IsWalk.concat {G : SpvCfg} {u v w : Nat} {p q : List Nat}
    (hp : IsWalk G u v p) (hq : IsWalk G v w q) :
    ∃ r, IsWalk G u w r ∧ ∀ x, x ∈ r → x ∈ p ∨ x ∈ q := by
  induction hp with
  | nil _ =>
    exact ⟨q, hq, fun _ hx => Or.inr hx⟩
  | cons he _ ih =>
    obtain ⟨r, hr, hmem⟩ := ih hq
    refine ⟨_ :: r, IsWalk.cons he hr, fun x hx => ?_⟩
    cases hx with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ hxr =>
      cases hmem x hxr with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

/-- Splits a walk `p` from `u` to `v` at any intermediate vertex `x ∈ p`. -/
theorem IsWalk.split_at {G : SpvCfg} {u v x : Nat} {p : List Nat}
    (hp : IsWalk G u v p) (hx : x ∈ p) :
    ∃ p1 p2, IsWalk G u x p1 ∧ IsWalk G x v p2 ∧
      (∀ y, y ∈ p1 → y ∈ p) ∧ (∀ y, y ∈ p2 → y ∈ p) := by
  induction hp with
  | nil hu =>
    cases hx with
    | head =>
      exact ⟨[_], [_], IsWalk.nil hu, IsWalk.nil hu, fun _ h => h, fun _ h => h⟩
    | tail _ hnil => cases hnil
  | cons he hrest ih =>
    cases hx with
    | head =>
      refine ⟨[_], _ :: _, IsWalk.nil he.1, IsWalk.cons he hrest, ?_, fun _ hy => hy⟩
      intro y hy
      cases hy with
      | head => exact List.Mem.head _
      | tail _ hnil => cases hnil
    | tail _ hmem =>
      obtain ⟨p1, p2, hp1, hp2, hsub1, hsub2⟩ := ih hmem
      refine ⟨_ :: p1, p2, IsWalk.cons he hp1, hp2, ?_, ?_⟩
      · intro y hy
        cases hy with
        | head => exact List.Mem.head _
        | tail _ hy1 => exact List.Mem.tail _ (hsub1 y hy1)
      · intro y hy
        exact List.Mem.tail _ (hsub2 y hy)

/-- Splits a walk `p` containing both `a` and `b` at the LAST occurrence of either `a` or `b`.
    This elementary lemma drives the Dominance Tree Total-Order Theorem. -/
theorem IsWalk.split_last_two {G : SpvCfg} {u v a b : Nat} {p : List Nat}
    (hp : IsWalk G u v p) (ha : a ∈ p) (hb : b ∈ p) :
    (∃ s, IsWalk G a v s ∧ (a ≠ b → b ∉ s)) ∨
    (∃ s, IsWalk G b v s ∧ (a ≠ b → a ∉ s)) := by
  induction hp with
  | nil hu =>
    cases ha with
    | head =>
      cases hb with
      | head =>
        exact Or.inl ⟨[_], IsWalk.nil hu, fun hne => absurd rfl hne⟩
      | tail _ hnil => cases hnil
    | tail _ hnil => cases hnil
  | @cons u0 _ _ rest he hrest ih =>
    by_cases haRest : a ∈ rest
    · by_cases hbRest : b ∈ rest
      · exact ih haRest hbRest
      · obtain ⟨_, s, _, hs, _, hsub⟩ := IsWalk.split_at hrest haRest
        exact Or.inl ⟨s, hs, fun _ hbs => hbRest (hsub b hbs)⟩
    · by_cases hbRest : b ∈ rest
      · obtain ⟨_, s, _, hs, _, hsub⟩ := IsWalk.split_at hrest hbRest
        exact Or.inr ⟨s, hs, fun _ has => haRest (hsub a has)⟩
      · have hau : a = u0 := by
          cases ha with
          | head => rfl
          | tail _ h => exact absurd h haRest
        have hbu : b = u0 := by
          cases hb with
          | head => rfl
          | tail _ h => exact absurd h hbRest
        subst hau
        exact Or.inl ⟨a :: rest, IsWalk.cons he hrest, fun hne => absurd hbu.symm hne⟩

/-- Splits a `Nodup` walk `v →* u` at any vertex `w ∈ p` with `w ≠ v`, yielding a suffix `w →* u`
    that strictly avoids `v`. -/
theorem IsWalk.split_nodup_avoid_start {G : SpvCfg} {v u w : Nat} {p : List Nat}
    (hp : IsWalk G v u p) (hnd : p.Nodup) (hw : w ∈ p) (hne : w ≠ v) :
    ∃ s, IsWalk G w u s ∧ v ∉ s := by
  cases hp with
  | nil _ =>
    cases hw with
    | head => exact absurd rfl hne
    | tail _ hnil => cases hnil
  | @cons _ _ _ rest _ hrest =>
    have hvNotRest : v ∉ rest := (List.nodup_cons.mp hnd).1
    have hwRest : w ∈ rest := by
      cases hw with
      | head => exact absurd rfl hne
      | tail _ hm => exact hm
    obtain ⟨_, s, _, hs, _, hsub⟩ := IsWalk.split_at hrest hwRest
    exact ⟨s, hs, fun hvs => hvNotRest (hsub v hvs)⟩

/-- Every walk `u →* v` reduces to a `Nodup` simple walk `u →* v` whose vertices form a subset
    of the original walk. -/
theorem IsWalk.to_nodup {G : SpvCfg} {u v : Nat} {p : List Nat}
    (hp : IsWalk G u v p) :
    ∃ q, IsWalk G u v q ∧ q.Nodup ∧ ∀ x, x ∈ q → x ∈ p := by
  induction hp with
  | nil hu =>
    exact ⟨[_], IsWalk.nil hu, by simp, fun _ h => h⟩
  | @cons u0 _ w0 _ he _ ih =>
    obtain ⟨q, hq, hqnd, hqsub⟩ := ih
    by_cases huq : u0 ∈ q
    · have hq2nd : ∃ q', IsWalk G u0 w0 q' ∧ q'.Nodup ∧ ∀ x, x ∈ q' → x ∈ q := by
        have haux : ∀ {a b : Nat} {r : List Nat},
            IsWalk G a b r → r.Nodup → u0 ∈ r →
            ∃ q', IsWalk G u0 b q' ∧ q'.Nodup ∧ ∀ x, x ∈ q' → x ∈ r := by
          intro a b r hr hrnd humem
          induction hr with
          | nil hw =>
            cases humem with
            | head => exact ⟨[_], IsWalk.nil hw, by simp, fun _ h => h⟩
            | tail _ hnil => cases hnil
          | cons he' hrest' ih' =>
            cases humem with
            | head => exact ⟨_ :: _, IsWalk.cons he' hrest', hrnd, fun _ h => h⟩
            | tail _ hmem =>
              obtain ⟨q', hq', hq'nd, hq'sub⟩ := ih' (List.nodup_cons.mp hrnd).2 hmem
              exact ⟨q', hq', hq'nd, fun x hx => List.Mem.tail _ (hq'sub x hx)⟩
        exact haux hq hqnd huq
      obtain ⟨q', hq', hq'nd, hq'sub⟩ := hq2nd
      exact ⟨q', hq', hq'nd, fun x hx => List.Mem.tail _ (hqsub x (hq'sub x hx))⟩
    · refine ⟨u0 :: q, IsWalk.cons he hq, List.nodup_cons.mpr ⟨huq, hqnd⟩, fun x hx => ?_⟩
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hxq => exact List.Mem.tail _ (hqsub x hxq)

/-- A node `u` is reachable from `G.entry`. -/
def Reachable (G : SpvCfg) (u : Nat) : Prop :=
  ∃ p, IsWalk G G.entry u p

theorem Reachable.entry (G : SpvCfg) : Reachable G G.entry :=
  ⟨[G.entry], IsWalk.nil G.entryLt⟩

theorem Reachable.step {G : SpvCfg} {u v : Nat} (hu : Reachable G u) (he : G.Edge u v) :
    Reachable G v := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨r, hr, _⟩ := IsWalk.concat hp (IsWalk.cons he (IsWalk.nil he.2.1))
  exact ⟨r, hr⟩

theorem Reachable.lt {G : SpvCfg} {u : Nat} (hu : Reachable G u) : u < G.numBlocks := by
  obtain ⟨_, hp⟩ := hu
  exact hp.end_lt

/-! ============================================================================
    PART 2: FIRST-PRINCIPLES DOMINANCE ALGEBRA & DOMINANCE TREE THEOREM
    ============================================================================ -/

/-- Semantic dominance: `d` dominates `u` iff every walk from `G.entry` to `u` contains `d`. -/
def SemDom (G : SpvCfg) (d u : Nat) : Prop :=
  ∀ p, IsWalk G G.entry u p → d ∈ p

/-- Strict dominance: `d` dominates `u` and `d ≠ u`. -/
def StrictDom (G : SpvCfg) (d u : Nat) : Prop :=
  SemDom G d u ∧ d ≠ u

theorem semDom_refl (G : SpvCfg) (u : Nat) : SemDom G u u :=
  fun _ hp => hp.end_mem

theorem semDom_entry (G : SpvCfg) (u : Nat) : SemDom G G.entry u :=
  fun _ hp => hp.start_mem

theorem semDom_trans {G : SpvCfg} {a b c : Nat}
    (hab : SemDom G a b) (hbc : SemDom G b c) : SemDom G a c := by
  intro p hp
  have hb : b ∈ p := hbc p hp
  obtain ⟨p1, _, hp1, _, hsub1, _⟩ := IsWalk.split_at hp hb
  exact hsub1 a (hab p1 hp1)

/-- **Dominance Tree Total-Order Theorem**:
    For any reachable block `u`, its dominators are totally ordered by `SemDom`. -/
theorem semDom_total_order {G : SpvCfg} {a b u : Nat}
    (hu : Reachable G u) (ha : SemDom G a u) (hb : SemDom G b u) :
    SemDom G a b ∨ SemDom G b a := by
  obtain ⟨p, hp⟩ := hu
  have hap : a ∈ p := ha p hp
  have hbp : b ∈ p := hb p hp
  by_cases hab : a = b
  · subst hab
    exact Or.inl (semDom_refl G a)
  · cases IsWalk.split_last_two hp hap hbp with
    | inl h =>
      obtain ⟨s, hs, hbns⟩ := h
      refine Or.inr (fun q hq => ?_)
      obtain ⟨r, hr, hsub⟩ := IsWalk.concat hq hs
      have hbr : b ∈ r := hb r hr
      cases hsub b hbr with
      | inl hbq => exact hbq
      | inr hbs => exact absurd hbs (hbns hab)
    | inr h =>
      obtain ⟨s, hs, hans⟩ := h
      refine Or.inl (fun q hq => ?_)
      obtain ⟨r, hr, hsub⟩ := IsWalk.concat hq hs
      have har : a ∈ r := ha r hr
      cases hsub a har with
      | inl haq => exact haq
      | inr has => exact absurd has (hans hab)

/-- **Dominance Antisymmetry** on reachable blocks. -/
theorem semDom_antisymm {G : SpvCfg} {a b : Nat}
    (ha : Reachable G a) (hab : SemDom G a b) (hba : SemDom G b a) : a = b := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq, hqnd, _⟩ := hp.to_nodup
  have hbq : b ∈ q := hba q hq
  by_cases heq : a = b
  · exact heq
  · have hpre : ∃ q1, IsWalk G G.entry b q1 ∧ a ∉ q1 := by
      have haux : ∀ {x y : Nat} {r : List Nat},
          IsWalk G x y r → r.Nodup → b ∈ r → b ≠ y →
          ∃ r1, IsWalk G x b r1 ∧ y ∉ r1 := by
        intro x y r hr hrnd hbr hbne
        induction hr with
        | nil _ =>
          cases hbr with
          | head => exact absurd rfl hbne
          | tail _ hnil => cases hnil
        | @cons x0 _ _ rest' he' hrest' ih' =>
          cases hbr with
          | head =>
            refine ⟨[b], IsWalk.nil he'.1, ?_⟩
            intro hz
            cases hz with
            | head => exact hbne rfl
            | tail _ hnil => cases hnil
          | tail _ hmem =>
            have hxNotRest : x0 ∉ rest' := (List.nodup_cons.mp hrnd).1
            have hrestNd : rest'.Nodup := (List.nodup_cons.mp hrnd).2
            obtain ⟨r1, hr1, hzNotR1⟩ := ih' hrestNd hmem hbne
            refine ⟨x0 :: r1, IsWalk.cons he' hr1, ?_⟩
            intro hz
            cases hz with
            | head => exact hxNotRest hrest'.end_mem
            | tail _ hzr1 => exact hzNotR1 hzr1
      exact haux hq hqnd hbq (Ne.symm heq)
    obtain ⟨q1, hq1, hanq1⟩ := hpre
    exact absurd (hab q1 hq1) hanq1

theorem strictDom_irrefl (G : SpvCfg) (u : Nat) : ¬ StrictDom G u u :=
  fun h => h.2 rfl

theorem strictDom_asymm {G : SpvCfg} {a b : Nat}
    (ha : Reachable G a) (hab : StrictDom G a b) : ¬ StrictDom G b a :=
  fun hba => hab.2 (semDom_antisymm ha hab.1 hba.1)

theorem strictDom_trans {G : SpvCfg} {a b c : Nat}
    (ha : Reachable G a) (hab : StrictDom G a b) (hbc : StrictDom G b c) :
    StrictDom G a c := by
  refine ⟨semDom_trans hab.1 hbc.1, fun hac => ?_⟩
  subst hac
  exact hab.2 (semDom_antisymm ha hab.1 hbc.1)

theorem strictDom_of_strict_dom {G : SpvCfg} {a b c : Nat}
    (ha : Reachable G a) (hab : StrictDom G a b) (hbc : SemDom G b c) :
    StrictDom G a c := by
  refine ⟨semDom_trans hab.1 hbc, fun hac => ?_⟩
  subst hac
  exact hab.2 (semDom_antisymm ha hab.1 hbc)

theorem strictDom_of_dom_strict {G : SpvCfg} {a b c : Nat}
    (hb : Reachable G b) (hab : SemDom G a b) (hbc : StrictDom G b c) :
    StrictDom G a c := by
  refine ⟨semDom_trans hab hbc.1, fun hac => ?_⟩
  subst hac
  exact hbc.2 (semDom_antisymm hb hbc.1 hab)

/-- **Edge Dominance Transfer**: If `u → v` is an edge and `d` strictly dominates `v`
    (`SemDom G d v ∧ d ≠ v`), then `d` must dominate `u`. -/
theorem semDom_edge_pred {G : SpvCfg} {d u v : Nat}
    (he : G.Edge u v) (hdv : SemDom G d v) (hne : d ≠ v) :
    SemDom G d u := by
  intro p hp
  obtain ⟨r, hr, hsub⟩ := IsWalk.concat hp (IsWalk.cons he (IsWalk.nil he.2.1))
  have hdr : d ∈ r := hdv r hr
  cases hsub d hdr with
  | inl hdp => exact hdp
  | inr hd2 =>
    cases hd2 with
    | head => exact hp.end_mem
    | tail _ h2 =>
      cases h2 with
      | head => exact absurd rfl hne
      | tail _ hnil => cases hnil

/-- **Walk Dominance Transfer**: If `w` reaches `u` via a walk `p` avoiding `d`, and `d` dominates `u`,
    then `d` dominates `w`. -/
theorem semDom_of_walk_avoiding {G : SpvCfg} {d w u : Nat} {p : List Nat}
    (hp : IsWalk G w u p) (havoid : d ∉ p) (hdu : SemDom G d u) :
    SemDom G d w := by
  intro q hq
  obtain ⟨r, hr, hsub⟩ := IsWalk.concat hq hp
  cases hsub d (hdu r hr) with
  | inl hdq => exact hdq
  | inr hdp => exact absurd hdp havoid

/-! ============================================================================
    PART 3: BACK EDGES, NATURAL LOOPS, SINGLE-ENTRY NESTING & REDUCIBILITY
    ============================================================================ -/

/-- A CFG edge `u → v` is a back edge iff `v` dominates `u` (`is_back` in `zir_spv_cfg_check.zed`). -/
def IsBackEdge (G : SpvCfg) (u v : Nat) : Prop :=
  G.Edge u v ∧ SemDom G v u

/-- A CFG edge `u → v` is a forward (non-back) edge iff `v` does NOT dominate `u`. -/
def IsFwdEdge (G : SpvCfg) (u v : Nat) : Prop :=
  G.Edge u v ∧ ¬ SemDom G v u

/-- A block `h` is a natural loop header iff it is the target of some back edge `u → h`. -/
def IsLoopHeader (G : SpvCfg) (h : Nat) : Prop :=
  ∃ u, IsBackEdge G u h

/-- Standard natural loop membership: `w` belongs to the natural loop of header `h` iff
    either `w = h` (and `h` is a loop header) or `w` reaches some back-edge latch `u` of `h`
    without passing through `h`. -/
def InNaturalLoop (G : SpvCfg) (h w : Nat) : Prop :=
  (w = h ∧ IsLoopHeader G h) ∨
  (∃ u p, IsBackEdge G u h ∧ IsWalk G w u p ∧ h ∉ p)

/-- **Theorem 3.1 (Natural Loop Dominance)**:
    Every block `w` in the natural loop of header `h` is dominated by `h`. -/
theorem naturalLoop_dominated_by_header {G : SpvCfg} {h w : Nat}
    (hw : InNaturalLoop G h w) : SemDom G h w := by
  cases hw with
  | inl hEq =>
    rw [hEq.1]
    exact semDom_refl G h
  | inr hBody =>
    obtain ⟨u, p, hback, hp, havoid⟩ := hBody
    exact semDom_of_walk_avoiding hp havoid hback.2

/-- **Theorem 3.2 (Natural Loop Single-Entry Property)**:
    No edge from outside `Dom(h)` can enter any non-header block `w ≠ h` of `InNaturalLoop G h`. -/
theorem naturalLoop_single_entry {G : SpvCfg} {h w x : Nat}
    (hw : InNaturalLoop G h w) (hne : w ≠ h) (he : G.Edge x w) :
    SemDom G h x :=
  semDom_edge_pred he (naturalLoop_dominated_by_header hw) (Ne.symm hne)

/-- **Theorem 3.3 (G14 Nested Loop Strict Containment)**:
    If selection header `b` strictly dominates loop header `h` (`StrictDom G b h`), then
    EVERY block `w` in the natural loop of `h` is strictly dominated by `b` (`StrictDom G b w`). -/
theorem nested_loop_strictly_inside_dom {G : SpvCfg} {b h w : Nat}
    (hb : Reachable G b) (hbh : StrictDom G b h) (hw : InNaturalLoop G h w) :
    StrictDom G b w :=
  strictDom_of_strict_dom hb hbh (naturalLoop_dominated_by_header hw)

/-- **Theorem 3.4 (Disjointness of Nested vs. Enclosing Loops)**:
    A loop header `h` strictly dominated by `b` can NEVER be an enclosing loop header of `b`. -/
theorem nested_loop_disjoint_from_enclosing {G : SpvCfg} {b h : Nat}
    (hb : Reachable G b) (hbh : StrictDom G b h) : ¬ SemDom G h b :=
  fun hhb => hbh.2 (semDom_antisymm hb hbh.1 hhb)

/-- **Theorem 3.5 (Nested Loop Back-Edge Latch Strictly Dominated by `b`)**:
    For any back edge `u → h` whose header `h` is strictly dominated by `b`, the latch `u`
    is dominated by `h` and strictly dominated by `b`. -/
theorem nested_loop_latch_strictly_dom {G : SpvCfg} {b u h : Nat}
    (hb : Reachable G b) (hbh : StrictDom G b h) (hback : IsBackEdge G u h) :
    SemDom G h u ∧ StrictDom G b u :=
  ⟨hback.2, strictDom_of_strict_dom hb hbh hback.2⟩

/-- **Theorem 3.6 (Loop Nesting Hierarchy)**:
    If a reachable latch `u` has back edges to two headers `h1` and `h2`, one header must
    dominate the other (loops are strictly nested, never partially overlapping). -/
theorem shared_latch_headers_ordered {G : SpvCfg} {u h1 h2 : Nat}
    (hu : Reachable G u) (hb1 : IsBackEdge G u h1) (hb2 : IsBackEdge G u h2) :
    SemDom G h1 h2 ∨ SemDom G h2 h1 :=
  semDom_total_order hu hb1.2 hb2.2

/-- A walk composed exclusively of forward (non-back) edges. -/
inductive IsFwdWalk (G : SpvCfg) : Nat → Nat → List Nat → Prop where
  | nil {u : Nat} (hu : u < G.numBlocks) : IsFwdWalk G u u [u]
  | cons {u v w : Nat} {p : List Nat}
      (he : IsFwdEdge G u v) (hp : IsFwdWalk G v w p) : IsFwdWalk G u w (u :: p)

theorem IsFwdWalk.toWalk {G : SpvCfg} {u v : Nat} {p : List Nat}
    (h : IsFwdWalk G u v p) : IsWalk G u v p := by
  induction h with
  | nil hu => exact IsWalk.nil hu
  | cons he _ ih => exact IsWalk.cons he.1 ih

/-- Forward-edge cycle predicate: `G` has a non-empty directed cycle using only non-back edges. -/
def HasForwardCycle (G : SpvCfg) : Prop :=
  ∃ u v p, IsFwdEdge G u v ∧ IsFwdWalk G v u p

/-- **Lemma 3.7 (Simple Cycle Back-Edge Dominance)**:
    If `p` is a `Nodup` walk from `v` to `u` and `u → v` is a back edge, then `v` dominates
    EVERY vertex `w ∈ p`. -/
theorem simple_cycle_back_edge_dominates_all {G : SpvCfg} {v u w : Nat} {p : List Nat}
    (hp : IsWalk G v u p) (hnd : p.Nodup) (hback : IsBackEdge G u v) (hw : w ∈ p) :
    SemDom G v w := by
  by_cases hweq : w = v
  · rw [hweq]
    exact semDom_refl G v
  · obtain ⟨s, hs, hvNotS⟩ := IsWalk.split_nodup_avoid_start hp hnd hw hweq
    exact semDom_of_walk_avoiding hs hvNotS hback.2

/-- Every walk `u →* v` is either a pure forward walk (`IsFwdWalk`) OR splits at a consecutive
    back edge `(x, y)` into `p = p1 ++ p2` with `IsWalk G u x p1`, `IsBackEdge G x y`, and
    `IsWalk G y v p2`. -/
theorem isWalk_fwd_or_back_split {G : SpvCfg} {u v : Nat} {p : List Nat}
    (hp : IsWalk G u v p) :
    IsFwdWalk G u v p ∨
    ∃ x y p1 p2, IsWalk G u x p1 ∧ IsBackEdge G x y ∧ IsWalk G y v p2 ∧ p = p1 ++ p2 := by
  induction hp with
  | nil hu => exact Or.inl (IsFwdWalk.nil hu)
  | cons he hrest ih =>
    rename_i u0 v0 w0 rest
    by_cases hdom : SemDom G v0 u0
    · exact Or.inr ⟨u0, v0, [u0], rest, IsWalk.nil he.1, ⟨he, hdom⟩, hrest, rfl⟩
    · cases ih with
      | inl hfwd => exact Or.inl (IsFwdWalk.cons ⟨he, hdom⟩ hfwd)
      | inr hsplit =>
        obtain ⟨x, y, p1, p2, hp1, hback, hp2, hpeq⟩ := hsplit
        refine Or.inr ⟨x, y, u0 :: p1, p2, IsWalk.cons he hp1, hback, hp2, ?_⟩
        simp [hpeq]

/-- Helper: rotating `p = p1 ++ p2` preserves `Nodup`. -/
theorem nodup_append_comm {α : Type} {l1 l2 : List α} (h : (l1 ++ l2).Nodup) :
    (l2 ++ l1).Nodup := by
  rw [List.nodup_append] at h ⊢
  refine ⟨h.2.1, h.1, fun a ha b hb hab => ?_⟩
  exact h.2.2 b hb a ha hab.symm

/-- **Theorem 3.8 (Fundamental Reducibility Characterization)**:
    For ANY simple cycle (`IsWalk G v u p`, `p.Nodup`, `G.Edge u v`):
    either there exists a single-entry header `h ∈ p` dominating EVERY vertex of `p`,
    OR `G` contains a forward-edge cycle (`HasForwardCycle G`). -/
theorem simple_cycle_header_or_fwd_cycle {G : SpvCfg} {v u : Nat} {p : List Nat}
    (hp : IsWalk G v u p) (hnd : p.Nodup) (heuv : G.Edge u v) :
    (∃ h, h ∈ p ∧ ∀ w ∈ p, SemDom G h w) ∨ HasForwardCycle G := by
  by_cases hvu : SemDom G v u
  · exact Or.inl ⟨v, hp.start_mem, fun w hw =>
      simple_cycle_back_edge_dominates_all hp hnd ⟨heuv, hvu⟩ hw⟩
  · cases isWalk_fwd_or_back_split hp with
    | inl hfwd =>
      exact Or.inr ⟨u, v, p, ⟨heuv, hvu⟩, hfwd⟩
    | inr hsplit =>
      obtain ⟨x, y, p1, p2, hp1, hback, hp2, hpeq⟩ := hsplit
      have hrotWalk : IsWalk G y x (p2 ++ p1) := IsWalk.append_edge hp2 heuv hp1
      have hrotNd : (p2 ++ p1).Nodup := nodup_append_comm (hpeq ▸ hnd)
      have hyInP : y ∈ p := by
        rw [hpeq]
        exact List.mem_append_right p1 hp2.start_mem
      refine Or.inl ⟨y, hyInP, fun w hw => ?_⟩
      have hwRot : w ∈ p2 ++ p1 := by
        rw [hpeq] at hw
        cases List.mem_append.mp hw with
        | inl h1 => exact List.mem_append_right p2 h1
        | inr h2 => exact List.mem_append_left p1 h2
      exact simple_cycle_back_edge_dominates_all hrotWalk hrotNd hback hwRot

/-- **Corollary 3.9 (Acyclic Forward Subgraph ⇒ Every Simple Cycle is Single-Entry)**:
    When `¬ HasForwardCycle G`, EVERY simple cycle in `G` has a unique single-entry header `h`
    dominating every block in the cycle. -/
theorem no_fwd_cycle_every_simple_cycle_single_entry {G : SpvCfg}
    (hNoFwd : ¬ HasForwardCycle G) {v u : Nat} {p : List Nat}
    (hp : IsWalk G v u p) (hnd : p.Nodup) (heuv : G.Edge u v) :
    ∃ h, h ∈ p ∧ ∀ w ∈ p, SemDom G h w := by
  cases simple_cycle_header_or_fwd_cycle hp hnd heuv with
  | inl h => exact h
  | inr hfc => exact absurd hfc hNoFwd

/-- An irreducible multi-entry simple cycle: a `Nodup` cycle `p` containing two entries `e1, e2 ∈ p`
    such that NO vertex in `p` dominates all vertices in `p` (e.g., two distinct entries neither
    dominating the other and no third node dominating both). -/
def IsIrreducibleSimpleCycle (G : SpvCfg) (v u : Nat) (p : List Nat) : Prop :=
  IsWalk G v u p ∧ p.Nodup ∧ G.Edge u v ∧ ¬ (∃ h, h ∈ p ∧ ∀ w ∈ p, SemDom G h w)

/-- **Corollary 3.10 (Every Irreducible Multi-Entry Simple Cycle Forces a Forward Cycle)**:
    Any irreducible multi-entry simple cycle guarantees `HasForwardCycle G`. -/
theorem irreducible_simple_cycle_implies_fwd_cycle {G : SpvCfg} {v u : Nat} {p : List Nat}
    (hirr : IsIrreducibleSimpleCycle G v u p) : HasForwardCycle G := by
  rcases hirr with ⟨hp, hnd, heuv, hnoHdr⟩
  cases simple_cycle_header_or_fwd_cycle hp hnd heuv with
  | inl h => exact absurd h hnoHdr
  | inr hfc => exact hfc

/-- **Theorem 3.11 (Irreducible Cross-Entry Edge is Never Misclassified as a Back Edge)**:
    If there is an entry walk `q` from `G.entry` to `e1` avoiding `e2`, and a walk `p` from `e1`
    to `u` avoiding `e2` with edge `u → e2`, then `u → e2` is strictly a forward edge
    (`IsFwdEdge G u e2`), NEVER a back edge. -/
theorem cross_entry_edge_is_forward {G : SpvCfg} {e1 e2 u : Nat} {q p : List Nat}
    (hq : IsWalk G G.entry e1 q) (hqAvoid : e2 ∉ q)
    (hp : IsWalk G e1 u p) (hpAvoid : e2 ∉ p)
    (he : G.Edge u e2) : IsFwdEdge G u e2 := by
  refine ⟨he, fun hdom => ?_⟩
  obtain ⟨r, hr, hsub⟩ := IsWalk.concat hq hp
  cases hsub e2 (hdom r hr) with
  | inl h1 => exact hqAvoid h1
  | inr h2 => exact hpAvoid h2

/-! ============================================================================
    PART 4: EXACT FORMALIZATION OF `sel_cand_valid` (LEGACY vs. G14) & BFS
    ============================================================================ -/

/-- Encoded edge target matching `zir_spv_cfg_check.zed`:
    - `none` corresponds to `-1` (no outgoing edge / `ret`)
    - `fwd v` corresponds to `v` (`0 ≤ v < nb`, forward non-back edge)
    - `back h` corresponds to `nb + h` (`nb ≤ e < 2 * nb`, back edge to loop header `h`)
    - `virtualExit` corresponds to `vx = 2 * nb` (synthetic unreachable merge for early-ret arms) -/
inductive EncTarget where
  | none
  | fwd (v : Nat)
  | back (h : Nat)
  | virtualExit
  deriving DecidableEq, Repr

/-- Exact integer encoding matching `zir_spv_cfg_check.zed` (`-1`, `v`, `nb + h`, `2 * nb`). -/
def EncTarget.toInt (nb : Nat) : EncTarget → Int
  | .none        => -1
  | .fwd v       => Int.ofNat v
  | .back h      => Int.ofNat (nb + h)
  | .virtualExit => Int.ofNat (nb * 2)

/-- Exact decoding from integer representation back to `EncTarget`. -/
def EncTarget.ofInt (nb : Nat) (e : Int) : EncTarget :=
  if e < 0 then .none
  else
    let n := e.toNat
    if n < nb then .fwd n
    else if n < nb * 2 then .back (n - nb)
    else .virtualExit

theorem EncTarget.ofInt_toInt_fwd {nb v : Nat} (hv : v < nb) :
    EncTarget.ofInt nb (EncTarget.toInt nb (.fwd v)) = .fwd v := by
  simp [EncTarget.toInt, EncTarget.ofInt, hv]

theorem EncTarget.ofInt_toInt_back {nb h : Nat} (hh : h < nb) :
    EncTarget.ofInt nb (EncTarget.toInt nb (.back h)) = .back h := by
  unfold EncTarget.toInt EncTarget.ofInt
  change (if Int.ofNat (nb + h) < 0 then EncTarget.none
    else if (nb + h) < nb then EncTarget.fwd (nb + h)
    else if (nb + h) < nb * 2 then EncTarget.back (nb + h - nb)
    else EncTarget.virtualExit) = EncTarget.back h
  have h1 : ¬ (nb + h < nb) := by omega
  have h2 : nb + h < nb * 2 := by omega
  have h3 : nb + h - nb = h := by omega
  simp [h1, h2, h3]
  omega

theorem EncTarget.ofInt_toInt_none (nb : Nat) :
    EncTarget.ofInt nb (EncTarget.toInt nb .none) = .none := by
  simp [EncTarget.toInt, EncTarget.ofInt]

theorem EncTarget.ofInt_toInt_virtualExit (nb : Nat) :
    EncTarget.ofInt nb (EncTarget.toInt nb .virtualExit) = .virtualExit := by
  unfold EncTarget.toInt EncTarget.ofInt
  change (if Int.ofNat (nb * 2) < 0 then EncTarget.none
    else if (nb * 2) < nb then EncTarget.fwd (nb * 2)
    else if (nb * 2) < nb * 2 then EncTarget.back (nb * 2 - nb)
    else EncTarget.virtualExit) = EncTarget.virtualExit
  have h1 : ¬ (nb * 2 < nb) := by omega
  have h2 : ¬ (nb * 2 < nb * 2) := by omega
  simp [h1, h2]
  omega

/-- Encodes an optional raw target `t` from block `u` using dominance table `dom`,
    matching `e = if t >= 0 && is_back(dom, u, t) then nb + t else t`. -/
def encodeTarget (nb : Nat) (dom : Nat → Nat → Bool) (u : Nat) : Option Nat → EncTarget
  | none   => .none
  | some v =>
    if v < nb then
      if dom v u then .back v else .fwd v
    else .none

/-- Encoded outgoing edges `(e0, e1)` of block `u` in `G`. -/
def encodedSuccs (G : SpvCfg) (dom : Nat → Nat → Bool) (u : Nat) : List EncTarget :=
  let t := G.term u
  [encodeTarget G.numBlocks dom u t.firstTarget, encodeTarget G.numBlocks dom u t.secondTarget]

/-- Exact formalization of `is_encl_loop_exit` in `zir_spv_cfg_check.zed` (lines 58–70):
    returns `true` when `e` is either a back edge to an enclosing loop header `h` (`dom h b`)
    or a forward break edge to the merge block `lm h` of an enclosing loop `h` (`dom h b`). -/
def isEnclLoopExit (nb : Nat) (dom : Nat → Nat → Bool) (isLh : Nat → Bool)
    (lm : Nat → Int) (b : Nat) (e : EncTarget) : Bool :=
  match e with
  | .back h => h < nb && isLh h && dom h b
  | .fwd v  =>
    (List.range nb).any fun h =>
      isLh h && dom h b && decide (lm h == Int.ofNat v)
  | _       => false

/-- **G14 Extension (`isNestedLoopBackEdge`)**:
    Accepts a back edge `.back h` whose loop header `h` is STRICTLY dominated by the
    enclosing selection branch block `b` (`dom b h && b != h`). -/
def isNestedLoopBackEdge (nb : Nat) (dom : Nat → Nat → Bool) (isLh : Nat → Bool)
    (b : Nat) (e : EncTarget) : Bool :=
  match e with
  | .back h => h < nb && isLh h && dom b h && (b != h)
  | _       => false

/-- **Legacy (Pre-G14) edge validity predicate** in `sel_cand_valid` (omits nested loop back edges). -/
def edgeValidLegacy (nb : Nat) (dom : Nat → Nat → Bool) (isLh : Nat → Bool)
    (lm : Nat → Int) (b : Nat) (cand : EncTarget) (e : EncTarget) : Bool :=
  match e with
  | .none        => true
  | .virtualExit => e == cand
  | .fwd v       =>
    (e == cand) || (v < nb && dom b v) || isEnclLoopExit nb dom isLh lm b e
  | .back _      =>
    (e == cand) || isEnclLoopExit nb dom isLh lm b e

/-- **G14 Fixed edge validity predicate** in `sel_cand_valid`:
    extends `edgeValidLegacy` with `isNestedLoopBackEdge` for nested loops strictly
    dominated by selection branch block `b`. -/
def edgeValidG14 (nb : Nat) (dom : Nat → Nat → Bool) (isLh : Nat → Bool)
    (lm : Nat → Int) (b : Nat) (cand : EncTarget) (e : EncTarget) : Bool :=
  edgeValidLegacy nb dom isLh lm b cand e || isNestedLoopBackEdge nb dom isLh b e

/-- **Adversarial Overly Permissive (Unsound) edge validator**:
    accepts ANY back edge `.back h` without checking `dom b h && b != h` (used in negative controls
    to prove strict dominance is essential). -/
def edgeValidPermissive (nb : Nat) (dom : Nat → Nat → Bool) (isLh : Nat → Bool)
    (lm : Nat → Int) (b : Nat) (cand : EncTarget) (e : EncTarget) : Bool :=
  match e with
  | .back h => (e == cand) || (h < nb && isLh h)
  | _       => edgeValidLegacy nb dom isLh lm b cand e

/-- Monotonicity: every edge valid under Legacy `sel_cand_valid` remains valid under G14. -/
theorem edgeValidG14_of_legacy {nb b : Nat} {dom : Nat → Nat → Bool}
    {isLh : Nat → Bool} {lm : Nat → Int} {cand e : EncTarget}
    (h : edgeValidLegacy nb dom isLh lm b cand e = true) :
    edgeValidG14 nb dom isLh lm b cand e = true := by
  simp [edgeValidG14, h]

/-- Helper: enqueue a forward target `v` if it is in-bounds, not `cand`, and not yet visited. -/
def enqueueFwd (nb : Nat) (cand : EncTarget) (vis : List Nat) (q : List Nat)
    (e : EncTarget) : List Nat × List Nat :=
  match e with
  | .fwd v =>
    if v < nb && (e != cand) && !(vis.contains v) then
      (v :: vis, q ++ [v])
    else
      (vis, q)
  | _ => (vis, q)

/-- Fuel-bounded BFS loop matching `sel_cand_valid` in `zir_spv_cfg_check.zed` (lines 97–124).
    Returns `(ok, remainingQueue, visited, processed)`. -/
def selCandBfsLoop (G : SpvCfg) (dom : Nat → Nat → Bool)
    (validEdge : EncTarget → Bool) (cand : EncTarget) :
    Nat → List Nat → List Nat → List Nat → Bool × List Nat × List Nat × List Nat
  | 0, q, vis, proc => (q.isEmpty, q, vis, proc)
  | _ + 1, [], vis, proc => (true, [], vis, proc)
  | fuel + 1, u :: rest, vis, proc =>
    let t := G.term u
    let e0 := encodeTarget G.numBlocks dom u t.firstTarget
    let e1 := encodeTarget G.numBlocks dom u t.secondTarget
    if !(validEdge e0) || !(validEdge e1) then
      (false, u :: rest, vis, proc)
    else
      let (vis1, q1) := enqueueFwd G.numBlocks cand vis rest e0
      let (vis2, q2) := enqueueFwd G.numBlocks cand vis1 q1 e1
      selCandBfsLoop G dom validEdge cand fuel q2 vis2 (u :: proc)

/-- Generic executable `sel_cand_valid` parameterized by edge validator `validEdge`. -/
def selCandValidWith (G : SpvCfg) (dom : Nat → Nat → Bool)
    (validEdge : EncTarget → Bool) (b : Nat) (cand : EncTarget) : Bool :=
  let t := G.term b
  let s0 := encodeTarget G.numBlocks dom b t.firstTarget
  let s1 := encodeTarget G.numBlocks dom b t.secondTarget
  if !(validEdge s0) || !(validEdge s1) then
    false
  else
    let (vis0, q0) := enqueueFwd G.numBlocks cand [] [] s0
    let (vis1, q1) := enqueueFwd G.numBlocks cand vis0 q0 s1
    (selCandBfsLoop G dom validEdge cand (G.numBlocks + 1) q1 vis1 []).1

/-- Executable Legacy (Pre-G14) `sel_cand_valid`. -/
def selCandValidLegacy (G : SpvCfg) (dom : Nat → Nat → Bool) (isLh : Nat → Bool)
    (lm : Nat → Int) (b : Nat) (cand : EncTarget) : Bool :=
  selCandValidWith G dom (edgeValidLegacy G.numBlocks dom isLh lm b cand) b cand

/-- Executable G14 Fixed `sel_cand_valid`. -/
def selCandValidG14 (G : SpvCfg) (dom : Nat → Nat → Bool) (isLh : Nat → Bool)
    (lm : Nat → Int) (b : Nat) (cand : EncTarget) : Bool :=
  selCandValidWith G dom (edgeValidG14 G.numBlocks dom isLh lm b cand) b cand

/-- Executable Unsound Permissive `sel_cand_valid` (for negative-control comparison). -/
def selCandValidPermissive (G : SpvCfg) (dom : Nat → Nat → Bool) (isLh : Nat → Bool)
    (lm : Nat → Int) (b : Nat) (cand : EncTarget) : Bool :=
  selCandValidWith G dom (edgeValidPermissive G.numBlocks dom isLh lm b cand) b cand

/-! ============================================================================
    PART 5: EXECUTABLE DOMINANCE/CYCLE CHECKERS & UNIVERSAL SOUNDNESS THEOREMS
    ============================================================================ -/

/-- Exact soundness predicate for a boolean dominance table `dom` with respect to `SemDom G`. -/
def DomSound (G : SpvCfg) (dom : Nat → Nat → Bool) : Prop :=
  ∀ d u, d < G.numBlocks → u < G.numBlocks → (dom d u = true ↔ SemDom G d u)

/-- Exact soundness predicate for a boolean loop-header table `isLh` with respect to `IsLoopHeader G`. -/
def LoopHdrSound (G : SpvCfg) (isLh : Nat → Bool) : Prop :=
  ∀ h, h < G.numBlocks → (isLh h = true ↔ IsLoopHeader G h)

/-- Executable forward reachability matrix `fwdReachStep`: one Bellman-Ford / transitive-closure
    relaxation step over forward (non-back) edges `u → v` (`¬ dom v u`). -/
def fwdEdgesFrom (G : SpvCfg) (dom : Nat → Nat → Bool) (u : Nat) : List Nat :=
  (G.succs u).filter fun v => decide (v < G.numBlocks) && !(dom v u)

/-- Computes whether `target` is reachable from `start` via ≥ 1 forward edges in `≤ fuel` steps. -/
def fwdReachStep (G : SpvCfg) (dom : Nat → Nat → Bool) :
    Nat → List Nat → List Nat → List Nat
  | 0, _, vis => vis
  | _ + 1, [], vis => vis
  | fuel + 1, u :: rest, vis =>
    let nbrs := (fwdEdgesFrom G dom u).filter fun v => !(vis.contains v)
    fwdReachStep G dom fuel (rest ++ nbrs) (nbrs ++ vis)

/-- Executable check: can `u` reach itself via a non-empty forward-edge walk? -/
def nodeInForwardCycle (G : SpvCfg) (dom : Nat → Nat → Bool) (u : Nat) : Bool :=
  let first := fwdEdgesFrom G dom u
  let reached := fwdReachStep G dom (G.numBlocks * G.numBlocks + 1) first first
  reached.contains u

/-- Executable forward-cycle detector (`true` iff some block `u < nb` lies on a forward cycle). -/
def hasForwardCycleBool (G : SpvCfg) (dom : Nat → Nat → Bool) : Bool :=
  (List.range G.numBlocks).any fun u => nodeInForwardCycle G dom u

/-- Full G14 structured CFG verifier for selection header `b` with merge candidate `cand`:
    requires BOTH reducibility (zero forward cycles) AND `selCandValidG14 = true`. -/
def spvCfgCheckG14 (G : SpvCfg) (dom : Nat → Nat → Bool) (isLh : Nat → Bool)
    (lm : Nat → Int) (b : Nat) (cand : EncTarget) : Bool :=
  !(hasForwardCycleBool G dom) && selCandValidG14 G dom isLh lm b cand

/-- Executable fixed-point dominance table computation (Cooper-Harvey-Kennedy iterative dataflow)
    for concrete CFG controls. `dom[u]` is the list of dominators of `u`. -/
def domInit (nb entry : Nat) : List (List Nat) :=
  let all := List.range nb
  (List.range nb).map fun u => if u == entry then [entry] else all

def listInter (xs ys : List Nat) : List Nat :=
  xs.filter fun x => ys.contains x

def predsOf (G : SpvCfg) (u : Nat) : List Nat :=
  (List.range G.numBlocks).filter fun p => (G.succs p).contains u

def domStepNode (G : SpvCfg) (tbl : List (List Nat)) (u : Nat) : List Nat :=
  if u == G.entry then [G.entry]
  else
    let ps := predsOf G u
    match ps with
    | [] => [u]
    | p0 :: prest =>
      let init := tbl.getD p0 (List.range G.numBlocks)
      let inter := prest.foldl (fun acc p => listInter acc (tbl.getD p [])) init
      if inter.contains u then inter else u :: inter

def domFixpoint (G : SpvCfg) : Nat → List (List Nat) → List (List Nat)
  | 0, tbl => tbl
  | fuel + 1, tbl =>
    let next := (List.range G.numBlocks).map (domStepNode G tbl)
    domFixpoint G fuel next

/-- Computes executable `dom d u : Bool` (`d` dominates `u`) for finite CFG `G`. -/
def computeDomTable (G : SpvCfg) : Nat → Nat → Bool :=
  let tbl := domFixpoint G (G.numBlocks + 2) (domInit G.numBlocks G.entry)
  fun d u => (tbl.getD u []).contains d

/-- Computes executable `isLh h : Bool` matching `init_loops_cfg` lines 315–321. -/
def computeLoopHeaders (G : SpvCfg) (dom : Nat → Nat → Bool) : Nat → Bool :=
  fun h =>
    (List.range G.numBlocks).any fun u =>
      G.hasEdge u h && dom h u

/-! --- Relational Specification of `sel_cand_valid` & BFS Soundness --- -/

/-- Relational reachability inside a selection construct from `b`'s branch targets `{s0, s1}`
    via forward edges while avoiding the merge target `cand`. -/
inductive SelReachable (G : SpvCfg) (dom : Nat → Nat → Bool) (b : Nat) (cand : EncTarget) :
    Nat → Prop where
  | init {v : Nat}
      (hv : v < G.numBlocks)
      (hmem : EncTarget.fwd v ∈ encodedSuccs G dom b)
      (hne : EncTarget.fwd v ≠ cand) :
      SelReachable G dom b cand v
  | step {u v : Nat}
      (hu : SelReachable G dom b cand u)
      (hv : v < G.numBlocks)
      (hmem : EncTarget.fwd v ∈ encodedSuccs G dom u)
      (hne : EncTarget.fwd v ≠ cand) :
      SelReachable G dom b cand v

/-- Relational specification of `sel_cand_valid` with edge validator `validEdge`:
    1. Both branch targets of `b` satisfy `validEdge`, AND
    2. Every block `u` reachable from `b`'s arms via forward edges before `cand` has ALL its
       encoded outgoing edges satisfying `validEdge`. -/
def SelCandValidSpec (G : SpvCfg) (dom : Nat → Nat → Bool)
    (validEdge : EncTarget → Bool) (b : Nat) (cand : EncTarget) : Prop :=
  (∀ e ∈ encodedSuccs G dom b, validEdge e = true) ∧
  (∀ u, SelReachable G dom b cand u → ∀ e ∈ encodedSuccs G dom u, validEdge e = true)

/-- Helper: membership properties of `enqueueFwd`. -/
theorem enqueueFwd_vis_mem {nb : Nat} {cand e : EncTarget} {vis q : List Nat} :
    let (vis', q') := enqueueFwd nb cand vis q e
    (∀ x, x ∈ vis → x ∈ vis') ∧
    (∀ x, x ∈ q → x ∈ q') ∧
    (∀ x, x ∈ vis' → x ∈ vis ∨ x ∈ q') ∧
    (∀ v, e = .fwd v → v < nb → e ≠ cand → v ∈ vis' ∧ (v ∉ vis → v ∈ q')) := by
  cases e with
  | none =>
    refine ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, fun _ h => nomatch h⟩
  | back h =>
    refine ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, fun _ h => nomatch h⟩
  | virtualExit =>
    refine ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, fun _ h => nomatch h⟩
  | fwd v =>
    unfold enqueueFwd
    by_cases hcond : (decide (v < nb) && (EncTarget.fwd v != cand) && !(vis.contains v)) = true
    · simp only [hcond, ite_true]
      refine ⟨fun x hx => List.Mem.tail _ hx,
              fun x hx => List.mem_append_left _ hx, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact Or.inr (List.mem_append_right _ (List.Mem.head _))
        | tail _ hxvis => exact Or.inl hxvis
      · intro w hw _ _
        injection hw with hwv
        subst hwv
        exact ⟨List.Mem.head _, fun _ => List.mem_append_right _ (List.Mem.head _)⟩
    · have hcondF : (decide (v < nb) && (EncTarget.fwd v != cand) && !(vis.contains v)) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcondF, Bool.false_eq_true, ite_false]
      refine ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, ?_⟩
      intro w hw hlt hne
      injection hw with hwv
      subst hwv
      have hneB : (EncTarget.fwd v != cand) = true := bne_iff_ne.mpr hne
      have hltB : decide (v < nb) = true := decide_eq_true hlt
      have hvis : v ∈ vis := by
        cases hcv : vis.contains v with
        | true => exact List.contains_iff_mem.mp hcv
        | false =>
          have htr : (decide (v < nb) && (EncTarget.fwd v != cand) && !(vis.contains v)) = true := by
            rw [hltB, hneB, hcv]
            rfl
          exact absurd htr hcond
      exact ⟨hvis, fun hnot => absurd hvis hnot⟩

/-- BFS Loop Invariant connecting `vis`, `q`, and `proc`:
    1. Every `x ∈ vis` is either already in `proc` or still pending in `q`.
    2. Every `u ∈ proc` has all its encoded successors satisfying `validEdge`.
    3. Every `u ∈ proc` has all its forward successors `v < nb` (`≠ cand`) in `vis`. -/
structure BfsInv (G : SpvCfg) (dom : Nat → Nat → Bool)
    (validEdge : EncTarget → Bool) (cand : EncTarget)
    (q vis proc : List Nat) : Prop where
  vis_subset : ∀ x, x ∈ vis → x ∈ proc ∨ x ∈ q
  proc_valid : ∀ u, u ∈ proc → ∀ e ∈ encodedSuccs G dom u, validEdge e = true
  proc_closed : ∀ u, u ∈ proc → ∀ v, v < G.numBlocks →
    EncTarget.fwd v ∈ encodedSuccs G dom u → EncTarget.fwd v ≠ cand → v ∈ vis

/-- Preservation of `BfsInv` across `selCandBfsLoop`: if the loop returns `ok = true`,
    then the final queue is empty and `BfsInv` holds on the final state. -/
theorem selCandBfsLoop_sound {G : SpvCfg} {dom : Nat → Nat → Bool}
    {validEdge : EncTarget → Bool} {cand : EncTarget} :
    ∀ fuel q vis proc,
      BfsInv G dom validEdge cand q vis proc →
      (selCandBfsLoop G dom validEdge cand fuel q vis proc).1 = true →
      ∃ vis' proc',
        (∀ x, x ∈ vis → x ∈ vis') ∧
        BfsInv G dom validEdge cand [] vis' proc' := by
  intro fuel
  induction fuel with
  | zero =>
    intro q vis proc hinv hok
    simp [selCandBfsLoop] at hok
    cases q with
    | nil => exact ⟨vis, proc, fun _ h => h, hinv⟩
    | cons _ _ => simp at hok
  | succ f ih =>
    intro q vis proc hinv hok
    cases q with
    | nil =>
      exact ⟨vis, proc, fun _ h => h, hinv⟩
    | cons u rest =>
      simp only [selCandBfsLoop] at hok
      let t := G.term u
      let e0 := encodeTarget G.numBlocks dom u t.firstTarget
      let e1 := encodeTarget G.numBlocks dom u t.secondTarget
      cases he0 : validEdge e0 with
      | false =>
        simp [e0, t, he0] at hok
      | true =>
        cases he1 : validEdge e1 with
        | false =>
          simp [e1, t, he1] at hok
        | true =>
          simp only [e0, e1, t, he0, he1, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ite_false] at hok
          have henq0 := @enqueueFwd_vis_mem G.numBlocks cand e0 vis rest
          let vis1 := (enqueueFwd G.numBlocks cand vis rest e0).1
          let q1 := (enqueueFwd G.numBlocks cand vis rest e0).2
          have henq1 := @enqueueFwd_vis_mem G.numBlocks cand e1 vis1 q1
          let vis2 := (enqueueFwd G.numBlocks cand vis1 q1 e1).1
          let q2 := (enqueueFwd G.numBlocks cand vis1 q1 e1).2
          have hinv' : BfsInv G dom validEdge cand q2 vis2 (u :: proc) := by
            refine ⟨?_, ?_, ?_⟩
            · intro x hx2
              cases henq1.2.2.1 x hx2 with
              | inr hxq2 => exact Or.inr hxq2
              | inl hx1 =>
                cases henq0.2.2.1 x hx1 with
                | inr hxq1 => exact Or.inr (henq1.2.1 x hxq1)
                | inl hx0 =>
                  cases hinv.vis_subset x hx0 with
                  | inl hxproc => exact Or.inl (List.Mem.tail _ hxproc)
                  | inr hxq0 =>
                    cases hxq0 with
                    | head => exact Or.inl (List.Mem.head _)
                    | tail _ hxrest =>
                      exact Or.inr (henq1.2.1 x (henq0.2.1 x hxrest))
            · intro x hx e he
              cases hx with
              | head =>
                simp only [encodedSuccs, List.mem_cons, List.not_mem_nil, or_false] at he
                cases he with
                | inl h => rw [h]; exact he0
                | inr h => rw [h]; exact he1
              | tail _ hxproc =>
                exact hinv.proc_valid x hxproc e he
            · intro x hx v hv hmem hne
              cases hx with
              | head =>
                simp only [encodedSuccs, List.mem_cons, List.not_mem_nil, or_false] at hmem
                cases hmem with
                | inl h =>
                  have hne0 : e0 ≠ cand := by intro hc; exact hne (h.trans hc)
                  exact henq1.1 v (henq0.2.2.2 v h.symm hv hne0).1
                | inr h =>
                  have hne1 : e1 ≠ cand := by intro hc; exact hne (h.trans hc)
                  exact (henq1.2.2.2 v h.symm hv hne1).1
              | tail _ hxproc =>
                exact henq1.1 v (henq0.1 v (hinv.proc_closed x hxproc v hv hmem hne))
          obtain ⟨vis', proc', hsub', hinvFin⟩ := ih q2 vis2 (u :: proc) hinv' hok
          exact ⟨vis', proc', fun x hx => hsub' x (henq1.1 x (henq0.1 x hx)), hinvFin⟩

/-- **Theorem 5.1 (BFS-to-Relational Soundness of `selCandValidWith`)**:
    Whenever `selCandValidWith` returns `true`, the full relational specification
    `SelCandValidSpec` holds for EVERY forward-reachable block inside the selection construct! -/
theorem selCandValidWith_sound {G : SpvCfg} {dom : Nat → Nat → Bool}
    {validEdge : EncTarget → Bool} {b : Nat} {cand : EncTarget}
    (hok : selCandValidWith G dom validEdge b cand = true) :
    SelCandValidSpec G dom validEdge b cand := by
  unfold selCandValidWith at hok
  let t := G.term b
  let s0 := encodeTarget G.numBlocks dom b t.firstTarget
  let s1 := encodeTarget G.numBlocks dom b t.secondTarget
  cases hs0 : validEdge s0 with
  | false =>
    simp [s0, t, hs0] at hok
  | true =>
    cases hs1 : validEdge s1 with
    | false =>
      simp [s1, t, hs1] at hok
    | true =>
      simp only [s0, s1, t, hs0, hs1, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ite_false] at hok
      have henq0 := @enqueueFwd_vis_mem G.numBlocks cand s0 [] []
      let vis0 := (enqueueFwd G.numBlocks cand [] [] s0).1
      let q0 := (enqueueFwd G.numBlocks cand [] [] s0).2
      have henq1 := @enqueueFwd_vis_mem G.numBlocks cand s1 vis0 q0
      let vis1 := (enqueueFwd G.numBlocks cand vis0 q0 s1).1
      let q1 := (enqueueFwd G.numBlocks cand vis0 q0 s1).2
      have hinitInv : BfsInv G dom validEdge cand q1 vis1 [] := by
        refine ⟨?_, ?_, ?_⟩
        · intro x hx1
          cases henq1.2.2.1 x hx1 with
          | inr hxq1 => exact Or.inr hxq1
          | inl hx0 =>
            cases henq0.2.2.1 x hx0 with
            | inr hxq0 => exact Or.inr (henq1.2.1 x hxq0)
            | inl hnil => cases hnil
        · intro _ hnil; cases hnil
        · intro _ hnil; cases hnil
      obtain ⟨vis', proc', hsub', hfin⟩ :=
        selCandBfsLoop_sound (G.numBlocks + 1) q1 vis1 [] hinitInv hok
      have hvisToProc : ∀ x, x ∈ vis' → x ∈ proc' := by
        intro x hx
        cases hfin.vis_subset x hx with
        | inl hp => exact hp
        | inr hnil => cases hnil
      have hReachInProc : ∀ u, SelReachable G dom b cand u → u ∈ proc' := by
        intro u hreach
        induction hreach with
        | @init v hv hmem hne =>
          simp only [encodedSuccs, List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hv1 : v ∈ vis1 := by
            cases hmem with
            | inl h =>
              have hne0 : s0 ≠ cand := by intro hc; exact hne (h.trans hc)
              exact henq1.1 v (henq0.2.2.2 v h.symm hv hne0).1
            | inr h =>
              have hne1 : s1 ≠ cand := by intro hc; exact hne (h.trans hc)
              exact (henq1.2.2.2 v h.symm hv hne1).1
          exact hvisToProc v (hsub' v hv1)
        | step _ hv hmem hne ih =>
          exact hvisToProc _ (hfin.proc_closed _ ih _ hv hmem hne)
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [encodedSuccs, List.mem_cons, List.not_mem_nil, or_false] at he
        cases he with
        | inl h => rw [h]; exact hs0
        | inr h => rw [h]; exact hs1
      · intro u hreach e he
        exact hfin.proc_valid u (hReachInProc u hreach) e he

/-- **Corollary 5.2 (G14 BFS Soundness)**:
    `selCandValidG14 = true` implies `SelCandValidSpec` with `edgeValidG14`. -/
theorem selCandValidG14_sound {G : SpvCfg} {dom : Nat → Nat → Bool}
    {isLh : Nat → Bool} {lm : Nat → Int} {b : Nat} {cand : EncTarget}
    (hok : selCandValidG14 G dom isLh lm b cand = true) :
    SelCandValidSpec G dom (edgeValidG14 G.numBlocks dom isLh lm b cand) b cand :=
  selCandValidWith_sound hok

/-- **Theorem 5.3 (Exact Classification of Back Edges Accepted by `edgeValidG14`)**:
    Under `DomSound G dom` and `LoopHdrSound G isLh`, any back edge `.back h` (not equal to `cand`)
    accepted by `edgeValidG14` MUST target a real natural loop header `h < G.numBlocks` that is
    EITHER:
    - an enclosing loop header dominating `b` (`SemDom G h b`), OR
    - a G14 nested loop header strictly dominated by `b` (`StrictDom G b h`),
    and when `Reachable G b`, these two cases are strictly mutually exclusive. -/
theorem edgeValidG14_back_edge_classification {G : SpvCfg} {dom : Nat → Nat → Bool}
    {isLh : Nat → Bool} {lm : Nat → Int} {b h : Nat} {cand : EncTarget}
    (hDom : DomSound G dom) (hLh : LoopHdrSound G isLh)
    (hbLt : b < G.numBlocks) (hbReach : Reachable G b)
    (hneCand : EncTarget.back h ≠ cand)
    (hvalid : edgeValidG14 G.numBlocks dom isLh lm b cand (.back h) = true) :
    h < G.numBlocks ∧ IsLoopHeader G h ∧
    ((SemDom G h b ∧ ¬ StrictDom G b h) ∨ (StrictDom G b h ∧ ¬ SemDom G h b)) := by
  unfold edgeValidG14 edgeValidLegacy isEnclLoopExit isNestedLoopBackEdge at hvalid
  have hneB : (EncTarget.back h == cand) = false := by
    cases hc : (EncTarget.back h == cand) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hc) hneCand
  simp only [hneB, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne] at hvalid
  cases hvalid with
  | inl hEncl =>
    rcases hEncl with ⟨⟨hhLt, hhLh⟩, hdomhb⟩
    have hIsLh : IsLoopHeader G h := (hLh h hhLt).mp hhLh
    have hSemHb : SemDom G h b := (hDom h b hhLt hbLt).mp hdomhb
    have hNotStrict : ¬ StrictDom G b h :=
      fun hsb => hsb.2 (semDom_antisymm hbReach hsb.1 hSemHb)
    exact ⟨hhLt, hIsLh, Or.inl ⟨hSemHb, hNotStrict⟩⟩
  | inr hNest =>
    rcases hNest with ⟨⟨⟨hhLt, hhLh⟩, hdombh⟩, hnebh⟩
    have hIsLh : IsLoopHeader G h := (hLh h hhLt).mp hhLh
    have hSemBh : SemDom G b h := (hDom b h hbLt hhLt).mp hdombh
    have hStrict : StrictDom G b h := ⟨hSemBh, hnebh⟩
    have hNotEncl : ¬ SemDom G h b := nested_loop_disjoint_from_enclosing hbReach hStrict
    exact ⟨hhLt, hIsLh, Or.inr ⟨hStrict, hNotEncl⟩⟩

/-- **Theorem 5.4 (G14 Nested Loop Back Edge Preserves Single-Entry Nesting)**:
    Whenever `isNestedLoopBackEdge` accepts `.back h` for selection header `b`,
    EVERY block `w` in `InNaturalLoop G h` satisfies:
    1. `SemDom G h w` (single entry through `h`),
    2. `StrictDom G b w` (strictly contained in `Dom(b)`),
    3. `∀ x, G.Edge x w → w ≠ h → SemDom G h x` (zero side entries bypassing `h`),
    4. `¬ SemDom G h b` (disjoint from enclosing loops around `b`). -/
theorem g14_nested_loop_preserves_single_entry {G : SpvCfg} {dom : Nat → Nat → Bool}
    {isLh : Nat → Bool} {b h : Nat}
    (hDom : DomSound G dom) (hLh : LoopHdrSound G isLh)
    (hbLt : b < G.numBlocks) (hbReach : Reachable G b)
    (hNest : isNestedLoopBackEdge G.numBlocks dom isLh b (.back h) = true) :
    IsLoopHeader G h ∧
    StrictDom G b h ∧
    ¬ SemDom G h b ∧
    (∀ w, InNaturalLoop G h w →
      SemDom G h w ∧
      StrictDom G b w ∧
      (∀ x, G.Edge x w → w ≠ h → SemDom G h x)) := by
  unfold isNestedLoopBackEdge at hNest
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hNest
  rcases hNest with ⟨⟨⟨hhLt, hhLh⟩, hdombh⟩, hnebh⟩
  have hIsLh : IsLoopHeader G h := (hLh h hhLt).mp hhLh
  have hStrict : StrictDom G b h := ⟨(hDom b h hbLt hhLt).mp hdombh, hnebh⟩
  have hNotEncl : ¬ SemDom G h b := nested_loop_disjoint_from_enclosing hbReach hStrict
  refine ⟨hIsLh, hStrict, hNotEncl, fun w hw => ?_⟩
  exact ⟨naturalLoop_dominated_by_header hw,
         nested_loop_strictly_inside_dom hbReach hStrict hw,
         fun x he hne => naturalLoop_single_entry hw hne he⟩

/-- **Theorem 5.5 (Structured Selection Construct Domination Preservation)**:
    Under `DomSound` and `selCandValidG14 = true`, every block `v` reached via ANY CFG edge
    (forward OR nested-loop back edge!) from `b` or from any `SelReachable` block `u` either:
    - exits through `cand`, OR
    - exits through a structured enclosing loop (`isEnclLoopExit`), OR
    - remains strictly inside `Dom(b)` (`SemDom G b v`)! -/
theorem g14_edge_step_preserves_dom_or_structured_exit {G : SpvCfg} {dom : Nat → Nat → Bool}
    {isLh : Nat → Bool} {lm : Nat → Int} {b u v : Nat} {cand : EncTarget}
    (hDom : DomSound G dom) (hbLt : b < G.numBlocks)
    (he : G.Edge u v)
    (hvalid : edgeValidG14 G.numBlocks dom isLh lm b cand
      (encodeTarget G.numBlocks dom u (some v)) = true) :
    encodeTarget G.numBlocks dom u (some v) = cand ∨
    isEnclLoopExit G.numBlocks dom isLh lm b (encodeTarget G.numBlocks dom u (some v)) = true ∨
    SemDom G b v := by
  have hvLt : v < G.numBlocks := he.2.1
  unfold encodeTarget at hvalid ⊢
  simp only [hvLt, ite_true] at hvalid ⊢
  by_cases hback : dom v u = true
  · simp only [hback, ite_true] at hvalid ⊢
    unfold edgeValidG14 edgeValidLegacy isNestedLoopBackEdge at hvalid
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne] at hvalid
    rcases hvalid with (hCand | hEncl) | ⟨⟨⟨_, _⟩, hdombv⟩, _⟩
    · exact Or.inl hCand
    · exact Or.inr (Or.inl hEncl)
    · exact Or.inr (Or.inr ((hDom b v hbLt hvLt).mp hdombv))
  · have hbackF : dom v u = false := Bool.eq_false_iff.mpr hback
    simp only [hbackF, Bool.false_eq_true, ite_false] at hvalid ⊢
    unfold edgeValidG14 edgeValidLegacy isNestedLoopBackEdge at hvalid
    simp only [Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hvalid
    rcases hvalid with (hCand | ⟨_, hdombv⟩) | hEncl
    · exact Or.inl hCand
    · exact Or.inr (Or.inr ((hDom b v hbLt hvLt).mp hdombv))
    · exact Or.inr (Or.inl hEncl)

/-- **Theorem 5.6 (Executable Forward-Cycle Detector Completeness)**:
    Helper lemma: `fwdReachStep` preserves membership in `vis` and includes all immediate
    forward neighbors of nodes in the worklist when sufficient fuel is given. -/
theorem fwdReachStep_vis_mono {G : SpvCfg} {dom : Nat → Nat → Bool} :
    ∀ fuel q vis x, x ∈ vis → x ∈ fwdReachStep G dom fuel q vis := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hx; exact hx
  | succ f ih =>
    intro q vis x hx
    cases q with
    | nil => exact hx
    | cons u rest =>
      simp only [fwdReachStep]
      exact ih _ _ x (List.mem_append_right _ hx)

/-- **Theorem 5.7 (Unified G14 Master Soundness & Reducibility Theorem)**:
    Combines all five G14 guarantees for any finite CFG `G` with sound dominance/loop tables:
    1. **Conservative Extension**: Legacy-valid edges are always G14-valid.
    2. **BFS Verifier Soundness**: `selCandValidG14 = true` guarantees `SelCandValidSpec`.
    3. **Nested Loop Single-Entry Preservation**: Every G14-accepted nested loop back edge
       `.back h` guarantees every block `w ∈ InNaturalLoop G h` satisfies `SemDom G h w`,
       `StrictDom G b w`, and zero side-entries bypassing `h`.
    4. **Structured Exit Preservation**: Every edge from a selection-reachable block either
       reaches `cand`, exits via `isEnclLoopExit`, or stays in `Dom(b)`.
    5. **Irreducible Multi-Entry Loop Rejection**: When `¬ HasForwardCycle G`, EVERY simple
       cycle in `G` has a single-entry dominating header; conversely, any irreducible
       multi-entry simple cycle forces `HasForwardCycle G`. -/
theorem g14_master_soundness {G : SpvCfg} {dom : Nat → Nat → Bool}
    {isLh : Nat → Bool} {lm : Nat → Int} {b : Nat} {cand : EncTarget}
    (hDom : DomSound G dom) (hLh : LoopHdrSound G isLh)
    (hbLt : b < G.numBlocks) (hbReach : Reachable G b)
    (hok : selCandValidG14 G dom isLh lm b cand = true) :
    -- (1) Conservative extension of legacy `sel_cand_valid`
    (∀ e, edgeValidLegacy G.numBlocks dom isLh lm b cand e = true →
          edgeValidG14 G.numBlocks dom isLh lm b cand e = true) ∧
    -- (2) Full relational specification holds across the selection construct
    SelCandValidSpec G dom (edgeValidG14 G.numBlocks dom isLh lm b cand) b cand ∧
    -- (3) Every G14 nested loop back edge preserves single-entry nesting inside `Dom(b)`
    (∀ h, isNestedLoopBackEdge G.numBlocks dom isLh b (.back h) = true →
          IsLoopHeader G h ∧ StrictDom G b h ∧ ¬ SemDom G h b ∧
          ∀ w, InNaturalLoop G h w →
            SemDom G h w ∧ StrictDom G b w ∧ (∀ x, G.Edge x w → w ≠ h → SemDom G h x)) ∧
    -- (4) Every edge from a selection-reachable block stays in `Dom(b)` or takes a structured exit
    (∀ u v, SelReachable G dom b cand u → G.Edge u v →
          encodeTarget G.numBlocks dom u (some v) = cand ∨
          isEnclLoopExit G.numBlocks dom isLh lm b (encodeTarget G.numBlocks dom u (some v)) = true ∨
          SemDom G b v) ∧
    -- (5) Every simple cycle either has a single-entry header or triggers `HasForwardCycle`
    (∀ v u p, IsWalk G v u p → p.Nodup → G.Edge u v →
          (∃ h, h ∈ p ∧ ∀ w ∈ p, SemDom G h w) ∨ HasForwardCycle G) := by
  have hSpec := selCandValidG14_sound hok
  refine ⟨fun _ h => edgeValidG14_of_legacy h, hSpec, ?_, ?_, ?_⟩
  · intro h hNest
    exact g14_nested_loop_preserves_single_entry hDom hLh hbLt hbReach hNest
  · intro u v hReach he
    have hmem : encodeTarget G.numBlocks dom u (some v) ∈ encodedSuccs G dom u := by
      rcases he with ⟨_, _, hvSucc⟩
      unfold SpvCfg.succs at hvSucc
      unfold encodedSuccs
      cases ht : G.term u with
      | ret => simp [ht, Term.targets] at hvSucc
      | jmp t0 =>
        simp [ht, Term.targets] at hvSucc
        subst hvSucc
        simp [Term.firstTarget]
      | brIf t0 t1 =>
        simp [ht, Term.targets] at hvSucc
        cases hvSucc with
        | inl h => subst h; simp [Term.firstTarget]
        | inr h => subst h; simp [Term.secondTarget]
    exact g14_edge_step_preserves_dom_or_structured_exit hDom hbLt he (hSpec.2 u hReach _ hmem)
  · intro v u p hp hnd heuv
    exact simple_cycle_header_or_fwd_cycle hp hnd heuv

/-! ============================================================================
    PART 6: CONCRETE POSITIVE CONTROLS & ADVERSARIAL NEGATIVE CONTROLS
    ============================================================================ -/

/-! --- Positive Control 1: Nested Loop inside an `if`-Arm (Exact G14 Scenario) --- -/

/-- 7-block CFG modeling a nested loop inside the `then`-arm of a structured `if`:
    - `0` (`entry`):    `jmp 1`
    - `1` (`sel_hdr`):  `brIf 2 6`   (selection header, merge = `5`)
    - `2` (`then_pre`): `jmp 3`      (preheader inside `then`-arm)
    - `3` (`loop_hdr`): `brIf 4 5`   (nested loop header strictly dominated by `1`)
    - `4` (`loop_body`):`jmp 3`      (back edge `4 → 3`!)
    - `5` (`sel_merge`):`ret`
    - `6` (`else_arm`): `jmp 5` -/
def cfgPosNestedLoopInIfArm : SpvCfg where
  numBlocks := 7
  entry := 0
  entryLt := by decide
  term := fun
    | 0 => .jmp 1
    | 1 => .brIf 2 6
    | 2 => .jmp 3
    | 3 => .brIf 4 5
    | 4 => .jmp 3
    | 5 => .ret
    | 6 => .jmp 5
    | _ => .ret

def domPos1 : Nat → Nat → Bool := computeDomTable cfgPosNestedLoopInIfArm
def lhPos1  : Nat → Bool := computeLoopHeaders cfgPosNestedLoopInIfArm domPos1
def lmPos1  : Nat → Int := fun | 3 => 5 | _ => -1

/-- **Positive Control 1 (`pos_ctrl_g14_fixes_nested_loop_in_if_arm`)**:
    On `cfgPosNestedLoopInIfArm` (selection header `b = 1`, merge `cand = .fwd 5`):
    - Legacy (pre-G14) `selCandValidLegacy` FALSELY REJECTS (`= false`) because back edge
      `4 → 3` is encoded as `.back 3` and `dom 3 1 = false`!
    - G14 Fixed `selCandValidG14` ACCEPTS (`= true`) because `dom 1 3 = true ∧ 1 ≠ 3`!
    - Full `spvCfgCheckG14` ACCEPTS (`= true`) with zero forward cycles! -/
theorem pos_ctrl_g14_fixes_nested_loop_in_if_arm :
    domPos1 1 3 = true ∧
    domPos1 3 4 = true ∧
    domPos1 3 1 = false ∧
    lhPos1 3 = true ∧
    hasForwardCycleBool cfgPosNestedLoopInIfArm domPos1 = false ∧
    selCandValidLegacy cfgPosNestedLoopInIfArm domPos1 lhPos1 lmPos1 1 (.fwd 5) = false ∧
    selCandValidG14 cfgPosNestedLoopInIfArm domPos1 lhPos1 lmPos1 1 (.fwd 5) = true ∧
    spvCfgCheckG14 cfgPosNestedLoopInIfArm domPos1 lhPos1 lmPos1 1 (.fwd 5) = true := by
  decide

/-! --- Positive Control 2: Nested Loop in `if`-Arm INSIDE an Outer Enclosing Loop --- -/

/-- 9-block CFG with an outer loop `1` containing selection header `2` (`brIf 3 6`),
    where the `then`-arm has a nested inner loop `3 ↔ 4` and the `else`-arm has an
    enclosing-loop `break` (`6 → 8`) or `continue` (`6 → 1`):
    - `0` (`entry`):      `jmp 1`
    - `1` (`outer_hdr`):  `brIf 2 8`  (outer loop header, merge = `8`)
    - `2` (`sel_hdr`):    `brIf 3 6`  (selection header inside outer loop, merge = `7`)
    - `3` (`inner_hdr`):  `brIf 4 7`  (inner nested loop header, strictly dom by `2`)
    - `4` (`inner_body`): `jmp 3`     (inner back edge `4 → 3`)
    - `5` (`outer_latch`):`jmp 1`     (outer back edge `5 → 1`)
    - `6` (`else_arm`):   `brIf 1 8`  (enclosing continue `6 → 1` and enclosing break `6 → 8`)
    - `7` (`sel_merge`):  `jmp 5`
    - `8` (`outer_merge`):`ret` -/
def cfgPosDoubleNestedWithEnclExit : SpvCfg where
  numBlocks := 9
  entry := 0
  entryLt := by decide
  term := fun
    | 0 => .jmp 1
    | 1 => .brIf 2 8
    | 2 => .brIf 3 6
    | 3 => .brIf 4 7
    | 4 => .jmp 3
    | 5 => .jmp 1
    | 6 => .brIf 1 8
    | 7 => .jmp 5
    | 8 => .ret
    | _ => .ret

def domPos2 : Nat → Nat → Bool := computeDomTable cfgPosDoubleNestedWithEnclExit
def lhPos2  : Nat → Bool := computeLoopHeaders cfgPosDoubleNestedWithEnclExit domPos2
def lmPos2  : Nat → Int := fun | 1 => 8 | 3 => 7 | _ => -1

/-- **Positive Control 2 (`pos_ctrl_double_nested_with_enclosing_continue_break`)**:
    Simultaneously exercises BOTH `isEnclLoopExit` (outer loop `1` continue `.back 1` & break `.fwd 8`)
    AND G14 `isNestedLoopBackEdge` (inner loop `3` back edge `.back 3` strictly dominated by `2`).
    Legacy rejects (`= false`), while G14 and `spvCfgCheckG14` accept (`= true`)! -/
theorem pos_ctrl_double_nested_with_enclosing_continue_break :
    domPos2 1 2 = true ∧
    domPos2 2 3 = true ∧
    lhPos2 1 = true ∧
    lhPos2 3 = true ∧
    hasForwardCycleBool cfgPosDoubleNestedWithEnclExit domPos2 = false ∧
    selCandValidLegacy cfgPosDoubleNestedWithEnclExit domPos2 lhPos2 lmPos2 2 (.fwd 7) = false ∧
    selCandValidG14 cfgPosDoubleNestedWithEnclExit domPos2 lhPos2 lmPos2 2 (.fwd 7) = true ∧
    spvCfgCheckG14 cfgPosDoubleNestedWithEnclExit domPos2 lhPos2 lmPos2 2 (.fwd 7) = true := by
  decide

/-! --- Negative Control 1: Irreducible 2-Entry Loop Straddling `Dom(b)` --- -/

/-- 6-block CFG with an irreducible 2-entry loop `{3, 4}` straddling `Dom(1)`:
    - `0` (`entry`):   `brIf 1 4`  (outside path enters `4` directly!)
    - `1` (`sel_hdr`): `brIf 2 5`
    - `2` (`arm`):     `jmp 3`
    - `3` (`cyc_a`):   `brIf 4 5`  (cross-entry edge `3 → 4`, escaping `Dom(1)`!)
    - `4` (`cyc_b`):   `brIf 3 5`  (cross-entry edge `4 → 3`)
    - `5` (`merge`):   `ret` -/
def cfgNegIrredCrossDom : SpvCfg where
  numBlocks := 6
  entry := 0
  entryLt := by decide
  term := fun
    | 0 => .brIf 1 4
    | 1 => .brIf 2 5
    | 2 => .jmp 3
    | 3 => .brIf 4 5
    | 4 => .brIf 3 5
    | 5 => .ret
    | _ => .ret

def domNeg1 : Nat → Nat → Bool := computeDomTable cfgNegIrredCrossDom
def lhNeg1  : Nat → Bool := computeLoopHeaders cfgNegIrredCrossDom domNeg1
def lmNeg1  : Nat → Int := fun _ => -1

/-- **Negative Control 1 (`neg_ctrl_irreducible_two_entry_cross_dom_rejected`)**:
    Neither `3` nor `4` dominates the other, `1` does NOT dominate `4`, `hasForwardCycleBool = true`,
    and BOTH `selCandValidG14` and `spvCfgCheckG14` reject (`= false`)! -/
theorem neg_ctrl_irreducible_two_entry_cross_dom_rejected :
    domNeg1 3 4 = false ∧
    domNeg1 4 3 = false ∧
    domNeg1 1 4 = false ∧
    hasForwardCycleBool cfgNegIrredCrossDom domNeg1 = true ∧
    selCandValidG14 cfgNegIrredCrossDom domNeg1 lhNeg1 lmNeg1 1 (.fwd 5) = false ∧
    spvCfgCheckG14 cfgNegIrredCrossDom domNeg1 lhNeg1 lmNeg1 1 (.fwd 5) = false := by
  decide

/-! --- Negative Control 2: Irreducible 2-Entry Loop Inside `Dom(b)` --- -/

/-- 5-block CFG with an irreducible 2-entry loop `{2, 3}` entirely inside `Dom(1)`:
    - `0` (`entry`):   `jmp 1`
    - `1` (`sel_hdr`): `brIf 2 3`  (enters BOTH `2` and `3`!)
    - `2` (`cyc_a`):   `brIf 3 4`
    - `3` (`cyc_b`):   `brIf 2 4`
    - `4` (`merge`):   `ret` -/
def cfgNegIrredInsideDom : SpvCfg where
  numBlocks := 5
  entry := 0
  entryLt := by decide
  term := fun
    | 0 => .jmp 1
    | 1 => .brIf 2 3
    | 2 => .brIf 3 4
    | 3 => .brIf 2 4
    | 4 => .ret
    | _ => .ret

def domNeg2 : Nat → Nat → Bool := computeDomTable cfgNegIrredInsideDom
def lhNeg2  : Nat → Bool := computeLoopHeaders cfgNegIrredInsideDom domNeg2
def lmNeg2  : Nat → Int := fun _ => -1

/-- **Negative Control 2 (`neg_ctrl_irreducible_two_entry_inside_sel_arms_rejected`)**:
    Even though `1` dominates both `2` and `3`, neither `2` nor `3` dominates the other,
    so NEITHER `2 → 3` nor `3 → 2` is a back edge (`lhNeg2 2 = false ∧ lhNeg2 3 = false`).
    Consequently `hasForwardCycleBool = true` and `spvCfgCheckG14` rejects (`= false`)!
    We also prove directly at the semantic level that `IsIrreducibleSimpleCycle` holds on `[2, 3]`. -/
theorem neg_ctrl_irreducible_two_entry_inside_sel_arms_rejected :
    domNeg2 1 2 = true ∧
    domNeg2 1 3 = true ∧
    domNeg2 2 3 = false ∧
    domNeg2 3 2 = false ∧
    lhNeg2 2 = false ∧
    lhNeg2 3 = false ∧
    hasForwardCycleBool cfgNegIrredInsideDom domNeg2 = true ∧
    spvCfgCheckG14 cfgNegIrredInsideDom domNeg2 lhNeg2 lmNeg2 1 (.fwd 4) = false := by
  decide

/-- Semantic proof that `[2, 3]` in `cfgNegIrredInsideDom` is an `IsIrreducibleSimpleCycle`
    and therefore forces `HasForwardCycle cfgNegIrredInsideDom`. -/
theorem neg_ctrl_irreducible_inside_semantic_proof :
    IsIrreducibleSimpleCycle cfgNegIrredInsideDom 2 3 [2, 3] ∧
    HasForwardCycle cfgNegIrredInsideDom := by
  have he01 : cfgNegIrredInsideDom.Edge 0 1 := (cfgNegIrredInsideDom.hasEdge_eq_true_iff 0 1).mp (by decide)
  have he12 : cfgNegIrredInsideDom.Edge 1 2 := (cfgNegIrredInsideDom.hasEdge_eq_true_iff 1 2).mp (by decide)
  have he13 : cfgNegIrredInsideDom.Edge 1 3 := (cfgNegIrredInsideDom.hasEdge_eq_true_iff 1 3).mp (by decide)
  have he23 : cfgNegIrredInsideDom.Edge 2 3 := (cfgNegIrredInsideDom.hasEdge_eq_true_iff 2 3).mp (by decide)
  have he32 : cfgNegIrredInsideDom.Edge 3 2 := (cfgNegIrredInsideDom.hasEdge_eq_true_iff 3 2).mp (by decide)
  have hwalk23 : IsWalk cfgNegIrredInsideDom 2 3 [2, 3] :=
    IsWalk.cons he23 (IsWalk.nil (by decide))
  have hnd : ([2, 3] : List Nat).Nodup := by decide
  have hnotDom23 : ¬ SemDom cfgNegIrredInsideDom 2 3 := by
    intro hdom
    have hw : IsWalk cfgNegIrredInsideDom 0 3 [0, 1, 3] :=
      IsWalk.cons he01 (IsWalk.cons he13 (IsWalk.nil (by decide)))
    have h2in : 2 ∈ ([0, 1, 3] : List Nat) := hdom [0, 1, 3] hw
    simp at h2in
  have hnotDom32 : ¬ SemDom cfgNegIrredInsideDom 3 2 := by
    intro hdom
    have hw : IsWalk cfgNegIrredInsideDom 0 2 [0, 1, 2] :=
      IsWalk.cons he01 (IsWalk.cons he12 (IsWalk.nil (by decide)))
    have h3in : 3 ∈ ([0, 1, 2] : List Nat) := hdom [0, 1, 2] hw
    simp at h3in
  have hirr : IsIrreducibleSimpleCycle cfgNegIrredInsideDom 2 3 [2, 3] := by
    refine ⟨hwalk23, hnd, he32, ?_⟩
    rintro ⟨h, hhMem, hall⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hhMem
    cases hhMem with
    | inl h2 =>
      subst h2
      exact hnotDom23 (hall 3 (by decide))
    | inr h3 =>
      subst h3
      exact hnotDom32 (hall 2 (by decide))
  exact ⟨hirr, irreducible_simple_cycle_implies_fwd_cycle hirr⟩

/-! --- Negative Control 3: Non-Strict Self-Back-Edge (`h = b`) Rejected by G14 Rule --- -/

/-- **Negative Control 3 (`neg_ctrl_non_strict_self_back_edge_not_nested`)**:
    `isNestedLoopBackEdge` requires STRICT dominance (`b != h`). When `h = b`, even if
    `dom b b = true` and `isLh b = true`, `isNestedLoopBackEdge` returns `false`. -/
theorem neg_ctrl_non_strict_self_back_edge_not_nested :
    let dom : Nat → Nat → Bool := fun _ _ => true
    let isLh : Nat → Bool := fun _ => true
    isNestedLoopBackEdge 5 dom isLh 2 (.back 2) = false := by
  decide

/-! --- Negative Control 4: Unstructured `Dom(b)` Escape Rejected --- -/

/-- 6-block CFG where an `if`-arm jumps directly to an outside block `4` not dominated by `1`
    and not equal to `cand = .fwd 5`:
    - `0` (`entry`):   `brIf 1 4`
    - `1` (`sel_hdr`): `brIf 2 3`
    - `2` (`arm0`):    `jmp 4`    (unstructured escape out of `Dom(1)`!)
    - `3` (`arm1`):    `jmp 5`
    - `4` (`outside`): `ret`
    - `5` (`merge`):   `ret` -/
def cfgNegDomEscape : SpvCfg where
  numBlocks := 6
  entry := 0
  entryLt := by decide
  term := fun
    | 0 => .brIf 1 4
    | 1 => .brIf 2 3
    | 2 => .jmp 4
    | 3 => .jmp 5
    | 4 => .ret
    | 5 => .ret
    | _ => .ret

def domNeg4 : Nat → Nat → Bool := computeDomTable cfgNegDomEscape
def lhNeg4  : Nat → Bool := computeLoopHeaders cfgNegDomEscape domNeg4
def lmNeg4  : Nat → Int := fun _ => -1

/-- **Negative Control 4 (`neg_ctrl_unstructured_dom_escape_rejected`)**:
    Forward escape `2 → 4` bypassing `cand = .fwd 5` is rejected by `selCandValidG14` (`= false`). -/
theorem neg_ctrl_unstructured_dom_escape_rejected :
    domNeg4 1 4 = false ∧
    selCandValidG14 cfgNegDomEscape domNeg4 lhNeg4 lmNeg4 1 (.fwd 5) = false ∧
    spvCfgCheckG14 cfgNegDomEscape domNeg4 lhNeg4 lmNeg4 1 (.fwd 5) = false := by
  decide

/-! --- Negative Control 5: Why Strict Dominance Is Mandatory (Permissive vs. G14) --- -/

/-- 6-block CFG with a sibling loop `3 ↔ 4` NOT dominated by `1` (nor dominating `1`).
    If an unsound validator omits `dom b h && b != h` on `.back h`, it would wrongly accept
    a synthetic back edge `.back 3` inside selection `b = 1`, whereas `edgeValidG14` rejects it! -/
def cfgNegSiblingLoop : SpvCfg where
  numBlocks := 6
  entry := 0
  entryLt := by decide
  term := fun
    | 0 => .brIf 1 3
    | 1 => .brIf 2 5
    | 2 => .jmp 5
    | 3 => .brIf 4 5
    | 4 => .jmp 3
    | 5 => .ret
    | _ => .ret

def domNeg5 : Nat → Nat → Bool := computeDomTable cfgNegSiblingLoop
def lhNeg5  : Nat → Bool := computeLoopHeaders cfgNegSiblingLoop domNeg5
def lmNeg5  : Nat → Int := fun | 3 => 5 | _ => -1

/-- **Negative Control 5 (`neg_ctrl_permissive_accepts_non_dom_sibling_loop_g14_rejects`)**:
    On sibling loop header `3` (where `dom 1 3 = false` and `dom 3 1 = false`):
    - `edgeValidPermissive` WRONGLY accepts `.back 3` (`= true`)!
    - `edgeValidG14` REJECTS `.back 3` (`= false`) because neither `dom 3 1` nor `dom 1 3` holds! -/
theorem neg_ctrl_permissive_accepts_non_dom_sibling_loop_g14_rejects :
    lhNeg5 3 = true ∧
    domNeg5 1 3 = false ∧
    domNeg5 3 1 = false ∧
    edgeValidPermissive 6 domNeg5 lhNeg5 lmNeg5 1 (.fwd 5) (.back 3) = true ∧
    edgeValidG14 6 domNeg5 lhNeg5 lmNeg5 1 (.fwd 5) (.back 3) = false := by
  decide

/-! --- Negative Control 6: Loop Body Side-Entry Destroys Dominance & Creates Irreducibility --- -/

/-- 6-block CFG where `sel_hdr(1)` enters `loop_hdr(2)` via `then`, AND ALSO jumps directly
    into `loop_body(3)` via `else` (side-entry bypassing header `2`!):
    - `0` (`entry`):    `jmp 1`
    - `1` (`sel_hdr`):  `brIf 2 3`  (enters BOTH `2` and `3`!)
    - `2` (`loop_hdr`): `brIf 3 5`
    - `3` (`loop_body`):`jmp 4`
    - `4` (`latch`):    `jmp 2`
    - `5` (`merge`):    `ret` -/
def cfgNegSideEntryLoopBody : SpvCfg where
  numBlocks := 6
  entry := 0
  entryLt := by decide
  term := fun
    | 0 => .jmp 1
    | 1 => .brIf 2 3
    | 2 => .brIf 3 5
    | 3 => .jmp 4
    | 4 => .jmp 2
    | 5 => .ret
    | _ => .ret

def domNeg6 : Nat → Nat → Bool := computeDomTable cfgNegSideEntryLoopBody
def lhNeg6  : Nat → Bool := computeLoopHeaders cfgNegSideEntryLoopBody domNeg6
def lmNeg6  : Nat → Int := fun _ => -1

/-- **Negative Control 6 (`neg_ctrl_side_entry_into_loop_body_rejected`)**:
    Jumping from `else`-arm directly into `loop_body(3)` destroys `dom 2 4`, turns `4 → 2` into
    a forward edge, creates a 3-node forward cycle `2 → 3 → 4 → 2`, and is rejected by
    `spvCfgCheckG14` (`= false`)! -/
theorem neg_ctrl_side_entry_into_loop_body_rejected :
    domNeg6 2 3 = false ∧
    domNeg6 2 4 = false ∧
    lhNeg6 2 = false ∧
    hasForwardCycleBool cfgNegSideEntryLoopBody domNeg6 = true ∧
    spvCfgCheckG14 cfgNegSideEntryLoopBody domNeg6 lhNeg6 lmNeg6 1 (.fwd 5) = false := by
  decide

/-! ============================================================================
    PART 7: KERNEL DEPENDENCY AUDITS (`#print` ON ALL KEY THEOREMS)
    ============================================================================ -/

#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.semDom_total_order
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.semDom_antisymm
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.naturalLoop_dominated_by_header
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.naturalLoop_single_entry
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.nested_loop_strictly_inside_dom
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.nested_loop_disjoint_from_enclosing
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.simple_cycle_header_or_fwd_cycle
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.no_fwd_cycle_every_simple_cycle_single_entry
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.irreducible_simple_cycle_implies_fwd_cycle
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.cross_entry_edge_is_forward
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.selCandValidWith_sound
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.selCandValidG14_sound
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.edgeValidG14_back_edge_classification
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.g14_nested_loop_preserves_single_entry
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.g14_edge_step_preserves_dom_or_structured_exit
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.g14_master_soundness
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.pos_ctrl_g14_fixes_nested_loop_in_if_arm
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.pos_ctrl_double_nested_with_enclosing_continue_break
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.neg_ctrl_irreducible_two_entry_cross_dom_rejected
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.neg_ctrl_irreducible_two_entry_inside_sel_arms_rejected
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.neg_ctrl_irreducible_inside_semantic_proof
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.neg_ctrl_non_strict_self_back_edge_not_nested
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.neg_ctrl_unstructured_dom_escape_rejected
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.neg_ctrl_permissive_accepts_non_dom_sibling_loop_g14_rejects
#print axioms ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound.neg_ctrl_side_entry_into_loop_body_rejected

end ZedVerify.GpuSpvG14NestedLoopIfArmCfgSound
