/-
  Zero-Trust Lean 4 Proofs: CALM Monotonicity, Barrier Placement, LVar Freeze,
  & Commitment Signer Safety
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CalmBarrierSignerSound.lean

  Complete zero-trust formal proofs covering four distributed-coordination and
  monotonicity soundness pillars plus explicit fail-closed negative-control
  counterexample theorems:

    Part 1 — Bounded Join-Semilattice, Finite-Height Fixpoints, & Chaotic Confluence
      - Positive:
          * `monotone_fix_terminates`
          * `syncStep_monotone`
          * `chaotic_trace_le_lfp`
          * `chaotic_quiescent_eq_lfp`
          * `chaotic_fix_confluent`
      - Negative Control:
          * `neg_nonmonotone_chaotic_diverges`

    Part 2 — CALM Pen-Lane Composition vs. Non-Monotone Commitment Operators
      - Positive:
          * `calm_where_monotone`
          * `calm_map_monotone`
          * `calm_inner_join_monotone`
          * `calm_semilattice_reducer_monotone`
          * `calm_any_monotone`
          * `calm_threshold_card_ge_no_retraction`
          * `calm_pipeline_composition_monotone`
      - Negative Controls:
          * `neg_not_contains_nonmonotone`
          * `neg_exact_count_nonmonotone`
          * `neg_else_not_found_nonmonotone`
          * `neg_first_ordering_nonmonotone`

    Part 3 — LVar `#notYetFinal` Threshold Freeze Quasi-Determinism
      - Positive:
          * `lvar_threshold_read_no_retraction`
          * `lvar_put_order_invariant`
          * `lvar_freeze_quasi_deterministic`
      - Negative Control:
          * `neg_premature_freeze_non_deterministic`

    Part 4 — Commitment Signer Safety & Majority Quorum Intersection
      - Positive:
          * `quorum_majority_intersects`
          * `commitment_quorum_agreement`
          * `single_owner_uniqueness`
      - Negative Control:
          * `neg_submajority_quorum_split_brain`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CalmBarrierSignerSound.lean
-/

namespace ZedVerify.CalmBarrierSignerSound

/-! ============================================================================
    Part 1: Bounded Join-Semilattice, Finite-Height Fixpoints, & Chaotic Confluence
    ============================================================================ -/

/-- Bounded join-semilattice `(α, ⊥, ⊔, ≤)`. -/
class Semilattice (α : Type) where
  bot : α
  join : α → α → α
  le : α → α → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  bot_le : ∀ x, le bot x
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ {x y z}, le x z → le y z → le (join x y) z

namespace Semilattice

variable {α : Type} [Semilattice α]

theorem join_comm (x y : α) : join x y = join y x :=
  le_antisymm
    (join_le (le_join_right y x) (le_join_left y x))
    (join_le (le_join_right x y) (le_join_left x y))

theorem join_assoc (x y z : α) : join (join x y) z = join x (join y z) :=
  le_antisymm
    (join_le
      (join_le (le_join_left x (join y z))
               (le_trans (le_join_left y z) (le_join_right x (join y z))))
      (le_trans (le_join_right y z) (le_join_right x (join y z))))
    (join_le
      (le_trans (le_join_left x y) (le_join_left (join x y) z))
      (join_le (le_trans (le_join_right x y) (le_join_left (join x y) z))
               (le_join_right (join x y) z)))

theorem join_idem (x : α) : join x x = x :=
  le_antisymm (join_le (le_refl x) (le_refl x)) (le_join_left x x)

theorem join_bot_left (x : α) : join bot x = x :=
  le_antisymm (join_le (bot_le x) (le_refl x)) (le_join_right bot x)

theorem join_bot_right (x : α) : join x bot = x :=
  le_antisymm (join_le (le_refl x) (bot_le x)) (le_join_left x bot)

theorem join_mono {x₁ x₂ y₁ y₂ : α} (hx : le x₁ x₂) (hy : le y₁ y₂) :
    le (join x₁ y₁) (join x₂ y₂) :=
  join_le (le_trans hx (le_join_left x₂ y₂)) (le_trans hy (le_join_right x₂ y₂))

theorem le_iff_join_eq {x y : α} : le x y ↔ join x y = y := by
  constructor
  · intro h
    exact le_antisymm (join_le h (le_refl y)) (le_join_right x y)
  · intro h
    rw [← h]
    exact le_join_left x y

end Semilattice

/-- Monotonicity of an endofunction `f : α → α` on a `Semilattice α`. -/
def IsMonotone {α : Type} [Semilattice α] (f : α → α) : Prop :=
  ∀ {x y : α}, Semilattice.le x y → Semilattice.le (f x) (f y)

/-- Finite-height rank witness on a `Semilattice α`: every strictly ascending
    step strictly increases `rank`, and `rank` is bounded above by `maxHeight`. -/
class FiniteHeight (α : Type) [Semilattice α] where
  maxHeight : Nat
  rank : α → Nat
  rank_le_max : ∀ x : α, rank x ≤ maxHeight
  strict_lt_rank : ∀ {x y : α}, Semilattice.le x y → x ≠ y → rank x < rank y

/-- Synchronous Kleene iteration starting from `⊥`. -/
def iter {α : Type} [Semilattice α] (f : α → α) : Nat → α
  | 0 => Semilattice.bot
  | n + 1 => f (iter f n)

/-- Least fixpoint candidate obtained at `maxHeight` Kleene iterations. -/
def lfp {α : Type} [Semilattice α] [FiniteHeight α] (f : α → α) : α :=
  iter f (FiniteHeight.maxHeight (α := α))

private theorem iter_step_le {α : Type} [Semilattice α] {f : α → α} (hf : IsMonotone f) :
    ∀ n : Nat, Semilattice.le (iter f n) (iter f (n + 1))
  | 0 => Semilattice.bot_le (f Semilattice.bot)
  | n + 1 => hf (iter_step_le hf n)

private theorem iter_stabilizes_from {α : Type} [Semilattice α] {f : α → α} {k : Nat}
    (hfix : f (iter f k) = iter f k) : ∀ m : Nat, iter f (k + m) = iter f k
  | 0 => rfl
  | m + 1 => by
      change f (iter f (k + m)) = iter f k
      rw [iter_stabilizes_from hfix m, hfix]

private theorem iter_le_prefixpoint {α : Type} [Semilattice α] {f : α → α}
    (hf : IsMonotone f) {y : α} (hy : Semilattice.le (f y) y) :
    ∀ n : Nat, Semilattice.le (iter f n) y
  | 0 => Semilattice.bot_le y
  | n + 1 => Semilattice.le_trans (hf (iter_le_prefixpoint hf hy n)) hy

private theorem iter_strict_rank_lower {α : Type} [Semilattice α] [FiniteHeight α]
    {f : α → α} (hf : IsMonotone f) :
    ∀ n : Nat,
      (∀ i : Nat, i < n → iter f i ≠ iter f (i + 1)) →
      n ≤ FiniteHeight.rank (iter f n)
  | 0, _ => Nat.zero_le _
  | n + 1, hne => by
      have ih : n ≤ FiniteHeight.rank (iter f n) :=
        iter_strict_rank_lower hf n (fun i hi => hne i (Nat.lt_succ_of_lt hi))
      have hlt : FiniteHeight.rank (iter f n) < FiniteHeight.rank (iter f (n + 1)) :=
        FiniteHeight.strict_lt_rank (iter_step_le hf n) (hne n (Nat.lt_succ_self n))
      omega

private theorem iter_finds_fixpoint_within_height {α : Type} [Semilattice α] [FiniteHeight α]
    {f : α → α} (hf : IsMonotone f) :
    ∃ k : Nat, k ≤ FiniteHeight.maxHeight (α := α) ∧ f (iter f k) = iter f k := by
  apply Classical.byContradiction
  intro hno
  have hstrict : ∀ i : Nat, i < FiniteHeight.maxHeight (α := α) + 1 →
      iter f i ≠ iter f (i + 1) := by
    intro i hi heq
    apply hno
    exact ⟨i, Nat.lt_succ_iff.mp hi, heq.symm⟩
  have hlb : FiniteHeight.maxHeight (α := α) + 1 ≤
      FiniteHeight.rank (iter f (FiniteHeight.maxHeight (α := α) + 1)) :=
    iter_strict_rank_lower hf (FiniteHeight.maxHeight (α := α) + 1) hstrict
  have hub : FiniteHeight.rank (iter f (FiniteHeight.maxHeight (α := α) + 1)) ≤
      FiniteHeight.maxHeight (α := α) :=
    FiniteHeight.rank_le_max _
  omega

/-- **Theorem 1 (`monotone_fix_terminates`)**:
    Every monotone operator `f` on a finite-height bounded join-semilattice
    reaches its exact least fixpoint `lfp f = iter f maxHeight`:
    1. `f (lfp f) = lfp f` (termination at a fixpoint), and
    2. `∀ y, le (f y) y → le (lfp f) y` (least pre-fixpoint / least fixpoint). -/
theorem monotone_fix_terminates {α : Type} [Semilattice α] [FiniteHeight α]
    {f : α → α} (hf : IsMonotone f) :
    f (lfp f) = lfp f ∧ ∀ y : α, Semilattice.le (f y) y → Semilattice.le (lfp f) y := by
  rcases iter_finds_fixpoint_within_height hf with ⟨k, hk, hfix⟩
  have hkm : k + (FiniteHeight.maxHeight (α := α) - k) = FiniteHeight.maxHeight (α := α) := by
    omega
  have hlfp : lfp f = iter f k := by
    unfold lfp
    rw [← hkm]
    exact iter_stabilizes_from hfix (FiniteHeight.maxHeight (α := α) - k)
  constructor
  · rw [hlfp]
    exact hfix
  · intro y hy
    exact iter_le_prefixpoint hf hy (FiniteHeight.maxHeight (α := α))

/--
info: 'ZedVerify.CalmBarrierSignerSound.monotone_fix_terminates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.monotone_fix_terminates

/-- Synchronous combined step of a finite list of monotone propagators `fs`:
    `syncStep fs x = ⊥ ⊔ f₁(x) ⊔ ... ⊔ fₖ(x)`. -/
def syncStep {α : Type} [Semilattice α] (fs : List (α → α)) (x : α) : α :=
  fs.foldl (fun acc g => Semilattice.join acc (g x)) Semilattice.bot

private theorem foldl_join_mono {α : Type} [Semilattice α] :
    ∀ (fs : List (α → α)) {a₁ a₂ x₁ x₂ : α},
      (∀ g ∈ fs, IsMonotone g) →
      Semilattice.le a₁ a₂ →
      Semilattice.le x₁ x₂ →
      Semilattice.le
        (fs.foldl (fun acc g => Semilattice.join acc (g x₁)) a₁)
        (fs.foldl (fun acc g => Semilattice.join acc (g x₂)) a₂)
  | [], _, _, _, _, _, ha, _ => ha
  | g :: gs, _, _, _, _, hfs, ha, hx => by
      simp only [List.foldl]
      have hg : IsMonotone g := hfs g (List.mem_cons_self ..)
      have hgs : ∀ h ∈ gs, IsMonotone h := fun h hh => hfs h (List.mem_cons_of_mem g hh)
      exact foldl_join_mono gs hgs (Semilattice.join_mono ha (hg hx)) hx

/-- **Theorem 2 (`syncStep_monotone`)**:
    If every propagator `g ∈ fs` is monotone, then their synchronous join step
    `syncStep fs` is monotone. -/
theorem syncStep_monotone {α : Type} [Semilattice α] {fs : List (α → α)}
    (hfs : ∀ g ∈ fs, IsMonotone g) : IsMonotone (syncStep fs) := by
  intro x y hxy
  exact foldl_join_mono fs hfs (Semilattice.le_refl Semilattice.bot) hxy

/--
info: 'ZedVerify.CalmBarrierSignerSound.syncStep_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.syncStep_monotone

private theorem foldl_join_ge_acc {α : Type} [Semilattice α] :
    ∀ (fs : List (α → α)) (a x : α),
      Semilattice.le a (fs.foldl (fun acc g => Semilattice.join acc (g x)) a)
  | [], a, _ => Semilattice.le_refl a
  | g :: gs, a, x => by
      simp only [List.foldl]
      exact Semilattice.le_trans
        (Semilattice.le_join_left a (g x))
        (foldl_join_ge_acc gs (Semilattice.join a (g x)) x)

private theorem le_syncStep_of_mem {α : Type} [Semilattice α] :
    ∀ (fs : List (α → α)) (a x : α) (g : α → α),
      g ∈ fs →
      Semilattice.le (g x) (fs.foldl (fun acc h => Semilattice.join acc (h x)) a)
  | [], _, _, _, hmem => nomatch hmem
  | h :: hs, a, x, g, hmem => by
      simp only [List.foldl]
      cases hmem with
      | head =>
          exact Semilattice.le_trans
            (Semilattice.le_join_right a (h x))
            (foldl_join_ge_acc hs (Semilattice.join a (h x)) x)
      | tail _ htail =>
          exact le_syncStep_of_mem hs (Semilattice.join a (h x)) x g htail

private theorem foldl_join_le_of_all {α : Type} [Semilattice α] :
    ∀ (fs : List (α → α)) (a x z : α),
      Semilattice.le a z →
      (∀ g ∈ fs, Semilattice.le (g x) z) →
      Semilattice.le (fs.foldl (fun acc g => Semilattice.join acc (g x)) a) z
  | [], _, _, _, ha, _ => ha
  | g :: gs, a, x, z, ha, hall => by
      simp only [List.foldl]
      apply foldl_join_le_of_all gs (Semilattice.join a (g x)) x z
      · exact Semilattice.join_le ha (hall g (List.mem_cons_self ..))
      · intro h hh
        exact hall h (List.mem_cons_of_mem g hh)

/-- Asynchronous / chaotic out-of-order monotone step:
    pick any propagator `g ∈ fs` and any (possibly stale) snapshot `y ≤ x`,
    and join `g y` into the current state `x`. -/
inductive ChaoticStep {α : Type} [Semilattice α] (fs : List (α → α)) : α → α → Prop where
  | fire (g : α → α) (hg : g ∈ fs) (x y : α) (hy : Semilattice.le y x) :
      ChaoticStep fs x (Semilattice.join x (g y))

/-- Reflexive-transitive closure of `ChaoticStep` starting from `⊥`. -/
inductive ChaoticTrace {α : Type} [Semilattice α] (fs : List (α → α)) : α → Prop where
  | start : ChaoticTrace fs Semilattice.bot
  | step {x x' : α} : ChaoticTrace fs x → ChaoticStep fs x x' → ChaoticTrace fs x'

/-- Quiescence: no propagator `g ∈ fs` can produce any new information beyond `x`. -/
def IsQuiescent {α : Type} [Semilattice α] (fs : List (α → α)) (x : α) : Prop :=
  ∀ g ∈ fs, Semilattice.le (g x) x

/-- **Theorem 3 (`chaotic_trace_le_lfp`)**:
    Every state `x` reachable by any asynchronous / chaotic out-of-order trace
    (including stale snapshot reads `y ≤ x`) stays below `lfp (syncStep fs)`. -/
theorem chaotic_trace_le_lfp {α : Type} [Semilattice α] [FiniteHeight α]
    {fs : List (α → α)} (hfs : ∀ g ∈ fs, IsMonotone g)
    {x : α} (htr : ChaoticTrace fs x) :
    Semilattice.le x (lfp (syncStep fs)) := by
  have hsync : IsMonotone (syncStep fs) := syncStep_monotone hfs
  have hfix : syncStep fs (lfp (syncStep fs)) = lfp (syncStep fs) :=
    (monotone_fix_terminates hsync).1
  induction htr with
  | start => exact Semilattice.bot_le _
  | step _ hstep ih =>
      cases hstep with
      | fire g hg x₀ y hy =>
          have hylfp : Semilattice.le y (lfp (syncStep fs)) := Semilattice.le_trans hy ih
          have hgy : Semilattice.le (g y) (g (lfp (syncStep fs))) := hfs g hg hylfp
          have hglfp : Semilattice.le (g (lfp (syncStep fs))) (syncStep fs (lfp (syncStep fs))) :=
            le_syncStep_of_mem fs Semilattice.bot (lfp (syncStep fs)) g hg
          rw [hfix] at hglfp
          exact Semilattice.join_le ih (Semilattice.le_trans hgy hglfp)

/--
info: 'ZedVerify.CalmBarrierSignerSound.chaotic_trace_le_lfp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.chaotic_trace_le_lfp

/-- **Theorem 4 (`chaotic_quiescent_eq_lfp`)**:
    Any quiescent state `x` reachable by a chaotic trace equals the exact least
    fixpoint `lfp (syncStep fs)`. -/
theorem chaotic_quiescent_eq_lfp {α : Type} [Semilattice α] [FiniteHeight α]
    {fs : List (α → α)} (hfs : ∀ g ∈ fs, IsMonotone g)
    {x : α} (htr : ChaoticTrace fs x) (hq : IsQuiescent fs x) :
    x = lfp (syncStep fs) := by
  have hle1 : Semilattice.le x (lfp (syncStep fs)) := chaotic_trace_le_lfp hfs htr
  have hpre : Semilattice.le (syncStep fs x) x :=
    foldl_join_le_of_all fs Semilattice.bot x x (Semilattice.bot_le x) hq
  have hle2 : Semilattice.le (lfp (syncStep fs)) x :=
    (monotone_fix_terminates (syncStep_monotone hfs)).2 x hpre
  exact Semilattice.le_antisymm hle1 hle2

/--
info: 'ZedVerify.CalmBarrierSignerSound.chaotic_quiescent_eq_lfp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.chaotic_quiescent_eq_lfp

/-- **Theorem 5 (`chaotic_fix_confluent`)**:
    Confluence of asynchronous / chaotic monotone loops: any two chaotic traces
    from `⊥` that reach quiescent states `x₁` and `x₂` converge to the exact
    same state `x₁ = x₂` (independent of scheduling order or message delay). -/
theorem chaotic_fix_confluent {α : Type} [Semilattice α] [FiniteHeight α]
    {fs : List (α → α)} (hfs : ∀ g ∈ fs, IsMonotone g)
    {x₁ x₂ : α}
    (htr₁ : ChaoticTrace fs x₁) (hq₁ : IsQuiescent fs x₁)
    (htr₂ : ChaoticTrace fs x₂) (hq₂ : IsQuiescent fs x₂) :
    x₁ = x₂ := by
  rw [chaotic_quiescent_eq_lfp hfs htr₁ hq₁, chaotic_quiescent_eq_lfp hfs htr₂ hq₂]

/--
info: 'ZedVerify.CalmBarrierSignerSound.chaotic_fix_confluent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.chaotic_fix_confluent

/-- Concrete 2-bit powerset lattice `{∅, {A}, {B}, {A, B}}` used for negative controls. -/
structure BitPair where
  a : Bool
  b : Bool
  deriving DecidableEq, Repr

/-- Explicit join on `BitPair` (componentwise boolean OR). -/
def BitPair.join (x y : BitPair) : BitPair :=
  ⟨x.a || y.a, x.b || y.b⟩

/-- Explicit partial order on `BitPair` (componentwise implication). -/
def BitPair.le (x y : BitPair) : Prop :=
  (x.a = true → y.a = true) ∧ (x.b = true → y.b = true)

instance : Semilattice BitPair where
  bot := ⟨false, false⟩
  join := BitPair.join
  le := BitPair.le
  le_refl _ := ⟨id, id⟩
  le_trans h1 h2 := ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  le_antisymm := by
    intro x y h1 h2
    cases x with | mk xa xb =>
    cases y with | mk ya yb =>
    cases xa <;> cases ya <;> cases xb <;> cases yb <;> simp_all [BitPair.le]
  bot_le _ := ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  le_join_left x y := by
    cases x with | mk xa xb =>
    cases y with | mk ya yb =>
    cases xa <;> cases xb <;> simp [BitPair.le, BitPair.join]
  le_join_right x y := by
    cases x with | mk xa xb =>
    cases y with | mk ya yb =>
    cases ya <;> cases yb <;> simp [BitPair.le, BitPair.join]
  join_le := by
    intro x y z h1 h2
    cases x with | mk xa xb =>
    cases y with | mk ya yb =>
    cases z with | mk za zb =>
    cases xa <;> cases ya <;> cases xb <;> cases yb <;> cases za <;> cases zb <;>
      simp_all [BitPair.le, BitPair.join]

/-- Non-monotone rule `gA`: adds `A` only if `B` is NOT yet present. -/
def nonMonoRuleA (x : BitPair) : BitPair :=
  if x.b then ⟨false, false⟩ else ⟨true, false⟩

/-- Non-monotone rule `gB`: adds `B` only if `A` is NOT yet present. -/
def nonMonoRuleB (x : BitPair) : BitPair :=
  if x.a then ⟨false, false⟩ else ⟨false, true⟩

/-- **Negative Control 1 (`neg_nonmonotone_chaotic_diverges`)**:
    Without monotonicity (`IsMonotone`), two chaotic schedules of `[nonMonoRuleA, nonMonoRuleB]`
    starting from `⊥` reach TWO DIFFERENT quiescent states (`⟨true, false⟩ ≠ ⟨false, true⟩`),
    proving that monotonicity is strictly required for chaotic confluence! -/
theorem neg_nonmonotone_chaotic_diverges :
    let fs := [nonMonoRuleA, nonMonoRuleB]
    let x₁ : BitPair := ⟨true, false⟩
    let x₂ : BitPair := ⟨false, true⟩
    ¬ IsMonotone nonMonoRuleA ∧
    ChaoticTrace fs x₁ ∧ IsQuiescent fs x₁ ∧
    ChaoticTrace fs x₂ ∧ IsQuiescent fs x₂ ∧
    x₁ ≠ x₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro hmono
    have hle : Semilattice.le (⟨false, false⟩ : BitPair) ⟨false, true⟩ :=
      ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    have hres := hmono hle
    have hcontra : false = true := hres.1 rfl
    exact Bool.noConfusion hcontra
  · have hstep : ChaoticStep [nonMonoRuleA, nonMonoRuleB]
        (Semilattice.bot : BitPair)
        (Semilattice.join (Semilattice.bot : BitPair) (nonMonoRuleA Semilattice.bot)) :=
      ChaoticStep.fire nonMonoRuleA (List.mem_cons_self ..) Semilattice.bot Semilattice.bot
        (Semilattice.le_refl _)
    exact ChaoticTrace.step ChaoticTrace.start hstep
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Semilattice.le_refl _
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      · exact nomatch hg
  · have hstep : ChaoticStep [nonMonoRuleA, nonMonoRuleB]
        (Semilattice.bot : BitPair)
        (Semilattice.join (Semilattice.bot : BitPair) (nonMonoRuleB Semilattice.bot)) :=
      ChaoticStep.fire nonMonoRuleB
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        Semilattice.bot Semilattice.bot (Semilattice.le_refl _)
    exact ChaoticTrace.step ChaoticTrace.start hstep
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact Semilattice.le_refl _
      · exact nomatch hg

/--
info: 'ZedVerify.CalmBarrierSignerSound.neg_nonmonotone_chaotic_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.neg_nonmonotone_chaotic_diverges

/-! ============================================================================
    Part 2: CALM Pen-Lane Composition vs. Non-Monotone Commitment Operators
    ============================================================================ -/

/-- A set-valued relation (fact table) over domain `α`. -/
abbrev Rel (α : Type) := α → Prop

/-- Subset inclusion order on relations (`R₁ ⊆ R₂`). -/
def RelSub {α : Type} (R₁ R₂ : Rel α) : Prop :=
  ∀ a : α, R₁ a → R₂ a

/-- Monotonicity of a unary relational operator `op : Rel α → Rel β`. -/
def RelMono {α β : Type} (op : Rel α → Rel β) : Prop :=
  ∀ {R₁ R₂ : Rel α}, RelSub R₁ R₂ → RelSub (op R₁) (op R₂)

/-- Pen-lane `where` (selection / filter). -/
def opWhere {α : Type} (p : α → Prop) (R : Rel α) : Rel α :=
  fun a => R a ∧ p a

/-- Pen-lane `map` (projection / functional transform). -/
def opMap {α β : Type} (f : α → β) (R : Rel α) : Rel β :=
  fun b => ∃ a, R a ∧ f a = b

/-- Pen-lane equi-`innerJoin` on key functions `k₁`, `k₂`. -/
def opInnerJoin {α β κ : Type} (k₁ : α → κ) (k₂ : β → κ) (R : Rel α) (S : Rel β) :
    Rel (α × β) :=
  fun p => R p.1 ∧ S p.2 ∧ k₁ p.1 = k₂ p.2

/-- Pen-lane existential `any` predicate. -/
def opAny {α : Type} (p : α → Prop) (R : Rel α) : Prop :=
  ∃ a, R a ∧ p a

/-- **Theorem 6 (`calm_where_monotone`)**:
    `where p` is CALM-monotone: growing the input relation never retracts output rows. -/
theorem calm_where_monotone {α : Type} (p : α → Prop) : RelMono (opWhere p) := by
  intro R₁ R₂ hsub a ⟨hR, hp⟩
  exact ⟨hsub a hR, hp⟩

/-- **Theorem 7 (`calm_map_monotone`)**:
    `map f` is CALM-monotone: growing the input relation never retracts projected rows. -/
theorem calm_map_monotone {α β : Type} (f : α → β) : RelMono (opMap f) := by
  intro R₁ R₂ hsub b ⟨a, hR, hfa⟩
  exact ⟨a, hsub a hR, hfa⟩

/-- **Theorem 8 (`calm_inner_join_monotone`)**:
    `innerJoin` is CALM-monotone in both input relations simultaneously. -/
theorem calm_inner_join_monotone {α β κ : Type} (k₁ : α → κ) (k₂ : β → κ)
    {R₁ R₂ : Rel α} {S₁ S₂ : Rel β}
    (hR : RelSub R₁ R₂) (hS : RelSub S₁ S₂) :
    RelSub (opInnerJoin k₁ k₂ R₁ S₁) (opInnerJoin k₁ k₂ R₂ S₂) := by
  intro p ⟨hpR, hpS, hk⟩
  exact ⟨hR p.1 hpR, hS p.2 hpS, hk⟩

/-- **Theorem 9 (`calm_any_monotone`)**:
    Existential `any p` is CALM-monotone: once satisfied, adding rows never retracts it. -/
theorem calm_any_monotone {α : Type} (p : α → Prop)
    {R₁ R₂ : Rel α} (hsub : RelSub R₁ R₂) :
    opAny p R₁ → opAny p R₂ := by
  intro ⟨a, hR, hp⟩
  exact ⟨a, hsub a hR, hp⟩

/-- **Theorem 10 (`calm_pipeline_composition_monotone`)**:
    Composing any two CALM-monotone pen-lane operators yields a CALM-monotone operator
    (so an entire pure pen-lane pipeline executes barrier-free). -/
theorem calm_pipeline_composition_monotone {α β γ : Type}
    {op₁ : Rel α → Rel β} {op₂ : Rel β → Rel γ}
    (h₁ : RelMono op₁) (h₂ : RelMono op₂) :
    RelMono (fun R => op₂ (op₁ R)) := by
  intro R₁ R₂ hsub
  exact h₂ (h₁ hsub)

/-- Decidable finite-domain subset order (`Bool`-valued membership). -/
def BoolRelSub {α : Type} (R₁ R₂ : α → Bool) : Prop :=
  ∀ a : α, R₁ a = true → R₂ a = true

/-- Semilattice reducer over a finite domain `dom`: folds `Semilattice.join`
    over `f a` for every `a ∈ dom` present in `R`. -/
def opSemilatticeReduce {α β : Type} [Semilattice β]
    (dom : List α) (f : α → β) (R : α → Bool) : β :=
  dom.foldl (fun acc a => if R a then Semilattice.join acc (f a) else acc) Semilattice.bot

private theorem foldl_reduce_mono {α β : Type} [Semilattice β]
    (f : α → β) {R₁ R₂ : α → Bool} (hsub : BoolRelSub R₁ R₂) :
    ∀ (dom : List α) {acc₁ acc₂ : β},
      Semilattice.le acc₁ acc₂ →
      Semilattice.le
        (dom.foldl (fun acc a => if R₁ a then Semilattice.join acc (f a) else acc) acc₁)
        (dom.foldl (fun acc a => if R₂ a then Semilattice.join acc (f a) else acc) acc₂)
  | [], _, _, hacc => hacc
  | a :: ds, acc₁, acc₂, hacc => by
      simp only [List.foldl]
      apply foldl_reduce_mono f hsub ds
      cases h1 : R₁ a
      · cases h2 : R₂ a
        · exact hacc
        · exact Semilattice.le_trans hacc (Semilattice.le_join_left acc₂ (f a))
      · have h2 : R₂ a = true := hsub a h1
        rw [h2]
        exact Semilattice.join_mono hacc (Semilattice.le_refl (f a))

/-- **Theorem 11 (`calm_semilattice_reducer_monotone`)**:
    Semilattice reducers (e.g., `max`, `min`, set union, OR) are CALM-monotone
    with respect to growing input relations. -/
theorem calm_semilattice_reducer_monotone {α β : Type} [Semilattice β]
    (dom : List α) (f : α → β) {R₁ R₂ : α → Bool} (hsub : BoolRelSub R₁ R₂) :
    Semilattice.le (opSemilatticeReduce dom f R₁) (opSemilatticeReduce dom f R₂) :=
  foldl_reduce_mono f hsub dom (Semilattice.le_refl Semilattice.bot)

/-- Cardinality of `R` over a finite domain `dom`. -/
def relCard {α : Type} (dom : List α) (R : α → Bool) : Nat :=
  (dom.filter R).length

private theorem relCard_mono {α : Type} {R₁ R₂ : α → Bool} (hsub : BoolRelSub R₁ R₂) :
    ∀ dom : List α, relCard dom R₁ ≤ relCard dom R₂
  | [] => Nat.le_refl 0
  | a :: ds => by
      unfold relCard
      simp only [List.filter]
      have ih : (ds.filter R₁).length ≤ (ds.filter R₂).length := relCard_mono hsub ds
      cases h1 : R₁ a
      · cases h2 : R₂ a
        · exact ih
        · simp only [List.length_cons]; omega
      · have h2 : R₂ a = true := hsub a h1
        rw [h2]
        simp only [List.length_cons]; omega

/-- **Theorem 12 (`calm_threshold_card_ge_no_retraction`)**:
    Threshold cardinality `card >= k` is CALM-monotone with zero retraction:
    once `relCard dom R₁ ≥ k` holds, any superset `R₂ ⊇ R₁` also satisfies
    `relCard dom R₂ ≥ k`. -/
theorem calm_threshold_card_ge_no_retraction {α : Type}
    (dom : List α) (k : Nat) {R₁ R₂ : α → Bool} (hsub : BoolRelSub R₁ R₂) :
    relCard dom R₁ ≥ k → relCard dom R₂ ≥ k := by
  intro hk
  exact Nat.le_trans hk (relCard_mono hsub dom)

/--
info: 'ZedVerify.CalmBarrierSignerSound.calm_where_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.calm_where_monotone

/--
info: 'ZedVerify.CalmBarrierSignerSound.calm_map_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.calm_map_monotone

/--
info: 'ZedVerify.CalmBarrierSignerSound.calm_inner_join_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.calm_inner_join_monotone

/--
info: 'ZedVerify.CalmBarrierSignerSound.calm_any_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.calm_any_monotone

/--
info: 'ZedVerify.CalmBarrierSignerSound.calm_pipeline_composition_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.calm_pipeline_composition_monotone

/--
info: 'ZedVerify.CalmBarrierSignerSound.calm_semilattice_reducer_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.calm_semilattice_reducer_monotone

/--
info: 'ZedVerify.CalmBarrierSignerSound.calm_threshold_card_ge_no_retraction' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.calm_threshold_card_ge_no_retraction

/-- Boolean implication order (`false ≤ true`) for boolean-valued queries. -/
def BoolOpMono {α : Type} (q : (α → Bool) → Bool) : Prop :=
  ∀ {R₁ R₂ : α → Bool}, BoolRelSub R₁ R₂ → q R₁ = true → q R₂ = true

/-- **Negative Control 2a (`neg_not_contains_nonmonotone`)**:
    Negation `!contains x R` is NOT monotone: adding `x` retracts `true` to `false`,
    so a coordination barrier is mandatory before committing on `!contains`. -/
theorem neg_not_contains_nonmonotone :
    ¬ BoolOpMono (fun R : Nat → Bool => !R 1) := by
  intro hmono
  let R₁ : Nat → Bool := fun _ => false
  let R₂ : Nat → Bool := fun n => n == 1
  have hsub : BoolRelSub R₁ R₂ := fun _ h => nomatch h
  have hres := hmono hsub rfl
  exact Bool.noConfusion hres

/-- **Negative Control 2b (`neg_exact_count_nonmonotone`)**:
    Exact count `count == k` is NOT monotone: growing `{0}` to `{0, 1}` over `[0, 1]`
    retracts `count == 1` from `true` to `false`, requiring a barrier. -/
theorem neg_exact_count_nonmonotone :
    ¬ BoolOpMono (fun R : Nat → Bool => relCard [0, 1] R == 1) := by
  intro hmono
  let R₁ : Nat → Bool := fun n => n == 0
  let R₂ : Nat → Bool := fun n => (n == 0) || (n == 1)
  have hsub : BoolRelSub R₁ R₂ := by
    intro a ha
    have h0 : a = 0 := beq_iff_eq.mp ha
    subst h0
    rfl
  have hres := hmono hsub rfl
  exact Bool.noConfusion hres

/-- Result of a keyed lookup with `#notFound` fallback (`else #notFound`). -/
inductive LookupRes (β : Type) where
  | notFound
  | found (v : β)
  deriving DecidableEq, Repr

/-- Keyed lookup returning `.notFound` when key `0` is absent from `R`. -/
def lookupElseNotFound (R : Nat → Bool) : LookupRes Nat :=
  if R 0 then .found 42 else .notFound

/-- **Negative Control 2c (`neg_else_not_found_nonmonotone`)**:
    `else #notFound` is NOT monotone: on `∅ ⊆ {0}`, the `#notFound` decision is
    retracted once key `0` arrives, proving why `else #notFound` requires a barrier. -/
theorem neg_else_not_found_nonmonotone :
    let R₁ : Nat → Bool := fun _ => false
    let R₂ : Nat → Bool := fun n => n == 0
    BoolRelSub R₁ R₂ ∧
    lookupElseNotFound R₁ = .notFound ∧
    lookupElseNotFound R₂ = .found 42 ∧
    lookupElseNotFound R₁ ≠ lookupElseNotFound R₂ := by
  refine ⟨(fun _ h => nomatch h), rfl, rfl, by decide⟩

/-- Arrival-order `first` operator on a stream of elements. -/
def opFirst {α : Type} : List α → Option α
  | [] => none
  | x :: _ => some x

/-- Two lists contain the exact same set of elements. -/
def SameElements {α : Type} (xs ys : List α) : Prop :=
  ∀ a : α, a ∈ xs ↔ a ∈ ys

/-- **Negative Control 2d (`neg_first_ordering_nonmonotone`)**:
    `first` (arrival-order selection) is NOT order-invariant / CALM-safe:
    `[1, 2]` and `[2, 1]` have the exact same set of elements, yet
    `opFirst [1, 2] = some 1 ≠ some 2 = opFirst [2, 1]`. -/
theorem neg_first_ordering_nonmonotone :
    SameElements [1, 2] [2, 1] ∧
    opFirst [1, 2] = some 1 ∧
    opFirst [2, 1] = some 2 ∧
    opFirst [1, 2] ≠ opFirst [2, 1] := by
  refine ⟨?_, rfl, rfl, by decide⟩
  intro a
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h; rcases h with rfl | rfl <;> simp
  · intro h; rcases h with rfl | rfl <;> simp

/--
info: 'ZedVerify.CalmBarrierSignerSound.neg_not_contains_nonmonotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.neg_not_contains_nonmonotone

/--
info: 'ZedVerify.CalmBarrierSignerSound.neg_exact_count_nonmonotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.neg_exact_count_nonmonotone

/--
info: 'ZedVerify.CalmBarrierSignerSound.neg_else_not_found_nonmonotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.neg_else_not_found_nonmonotone

/--
info: 'ZedVerify.CalmBarrierSignerSound.neg_first_ordering_nonmonotone' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.neg_first_ordering_nonmonotone

/-! ============================================================================
    Part 3: LVar `#notYetFinal` Threshold Freeze Quasi-Determinism
    ============================================================================ -/

/-- Outcome of a non-blocking LVar threshold read. -/
inductive ThresholdRead (α : Type) where
  | notYetFinal
  | ready (t : α)
  deriving DecidableEq, Repr

/-- Non-blocking threshold read: returns `.ready t` once `t ≤ s`, else `.notYetFinal`. -/
noncomputable def readThreshold {α : Type} [Semilattice α] (t s : α) : ThresholdRead α := by
  classical
  exact if Semilattice.le t s then .ready t else .notYetFinal

/-- **Theorem 13 (`lvar_threshold_read_no_retraction`)**:
    Once a threshold read on an LVar returns `.ready t` at state `s`, any later
    monotonic state `s'` (`s ≤ s'`) also returns `.ready t` (never reverts to
    `.notYetFinal`). -/
theorem lvar_threshold_read_no_retraction {α : Type} [Semilattice α]
    {t s s' : α} (hle : Semilattice.le s s')
    (hready : readThreshold t s = .ready t) :
    readThreshold t s' = .ready t := by
  classical
  unfold readThreshold at hready ⊢
  split at hready
  · rename_i hts
    have hts' : Semilattice.le t s' := Semilattice.le_trans hts hle
    simp [hts']
  · cases hready

/--
info: 'ZedVerify.CalmBarrierSignerSound.lvar_threshold_read_no_retraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.lvar_threshold_read_no_retraction

/-- Join of all writes in a list `ws`, starting from accumulator `acc`. -/
def applyPuts {α : Type} [Semilattice α] (acc : α) (ws : List α) : α :=
  ws.foldl Semilattice.join acc

private theorem applyPuts_le_of_all {α : Type} [Semilattice α] :
    ∀ (ws : List α) {acc z : α},
      Semilattice.le acc z →
      (∀ w ∈ ws, Semilattice.le w z) →
      Semilattice.le (applyPuts acc ws) z
  | [], _, _, hacc, _ => hacc
  | w :: ws, acc, z, hacc, hall => by
      simp only [applyPuts, List.foldl]
      apply applyPuts_le_of_all ws
      · exact Semilattice.join_le hacc (hall w (List.mem_cons_self ..))
      · intro u hu
        exact hall u (List.mem_cons_of_mem w hu)

private theorem acc_le_applyPuts {α : Type} [Semilattice α] :
    ∀ (ws : List α) (acc : α), Semilattice.le acc (applyPuts acc ws)
  | [], acc => Semilattice.le_refl acc
  | w :: ws, acc => by
      simp only [applyPuts, List.foldl]
      exact Semilattice.le_trans
        (Semilattice.le_join_left acc w)
        (acc_le_applyPuts ws (Semilattice.join acc w))

private theorem mem_le_applyPuts {α : Type} [Semilattice α] :
    ∀ (ws : List α) (acc w : α), w ∈ ws → Semilattice.le w (applyPuts acc ws)
  | [], _, _, hmem => nomatch hmem
  | u :: us, acc, w, hmem => by
      simp only [applyPuts, List.foldl]
      cases hmem with
      | head =>
          exact Semilattice.le_trans
            (Semilattice.le_join_right acc u)
            (acc_le_applyPuts us (Semilattice.join acc u))
      | tail _ htail =>
          exact mem_le_applyPuts us (Semilattice.join acc u) w htail

/-- **Theorem 14 (`lvar_put_order_invariant`)**:
    Any two schedules `ws₁`, `ws₂` executing the same set of `put` writes
    (even with duplicates or arbitrary reordering) produce the exact same LVar state. -/
theorem lvar_put_order_invariant {α : Type} [Semilattice α]
    {ws₁ ws₂ : List α} (hsame : SameElements ws₁ ws₂) :
    applyPuts Semilattice.bot ws₁ = applyPuts Semilattice.bot ws₂ := by
  apply Semilattice.le_antisymm
  · apply applyPuts_le_of_all ws₁ (Semilattice.bot_le _)
    intro w hw
    exact mem_le_applyPuts ws₂ Semilattice.bot w ((hsame w).mp hw)
  · apply applyPuts_le_of_all ws₂ (Semilattice.bot_le _)
    intro w hw
    exact mem_le_applyPuts ws₁ Semilattice.bot w ((hsame w).mpr hw)

/--
info: 'ZedVerify.CalmBarrierSignerSound.lvar_put_order_invariant' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.lvar_put_order_invariant

/-- LVar execution outcome under threshold-freeze semantics:
    - `.frozen v`: froze cleanly at state `v` with no subsequent conflicting write;
    - `.notYetFinal`: threshold guard not yet satisfied at freeze attempt;
    - `.writeAfterFreeze`: a late `put` attempted to advance the state past the frozen value. -/
inductive FreezeOutcome (α : Type) where
  | frozen (v : α)
  | notYetFinal
  | writeAfterFreeze
  deriving DecidableEq, Repr

/-- Execute an LVar schedule split at the `freeze` point into `pre` writes (before freeze)
    and `post` writes (after freeze), guarded by threshold `thresh`:
    - If `thresh ≰ sPre`, returns `.notYetFinal`.
    - Otherwise freezes at `sPre`; if any `w ∈ post` is NOT already `≤ sPre`,
      raises `.writeAfterFreeze`; else returns `.frozen sPre`. -/
noncomputable def execThresholdFreeze {α : Type} [Semilattice α]
    (thresh : α) (pre post : List α) : FreezeOutcome α := by
  classical
  exact
    if ¬ Semilattice.le thresh (applyPuts Semilattice.bot pre) then
      .notYetFinal
    else if ∀ w ∈ post, Semilattice.le w (applyPuts Semilattice.bot pre) then
      .frozen (applyPuts Semilattice.bot pre)
    else
      .writeAfterFreeze

/-- **Theorem 15 (`lvar_freeze_quasi_deterministic`)**:
    Quasi-determinism of LVar `#notYetFinal` threshold freeze:
    Given any two schedules `(pre₁, post₁)` and `(pre₂, post₂)` whose total write sets
    `pre₁ ++ post₁` and `pre₂ ++ post₂` contain the same elements, if BOTH runs succeed
    with `.frozen v₁` and `.frozen v₂` (i.e., neither hits `.notYetFinal` nor
    `.writeAfterFreeze`), then `v₁ = v₂`! -/
theorem lvar_freeze_quasi_deterministic {α : Type} [Semilattice α]
    (thresh : α) {pre₁ post₁ pre₂ post₂ : List α} {v₁ v₂ : α}
    (hsame : SameElements (pre₁ ++ post₁) (pre₂ ++ post₂))
    (h₁ : execThresholdFreeze thresh pre₁ post₁ = .frozen v₁)
    (h₂ : execThresholdFreeze thresh pre₂ post₂ = .frozen v₂) :
    v₁ = v₂ := by
  classical
  unfold execThresholdFreeze at h₁ h₂
  split at h₁
  · cases h₁
  · split at h₁
    · rename_i _ hpost₁
      injection h₁ with hv₁
      split at h₂
      · cases h₂
      · split at h₂
        · rename_i _ hpost₂
          injection h₂ with hv₂
          have hEq₁ : applyPuts Semilattice.bot pre₁ =
              applyPuts Semilattice.bot (pre₁ ++ post₁) := by
            apply Semilattice.le_antisymm
            · apply applyPuts_le_of_all pre₁ (Semilattice.bot_le _)
              intro w hw
              exact mem_le_applyPuts (pre₁ ++ post₁) Semilattice.bot w
                (List.mem_append_left post₁ hw)
            · apply applyPuts_le_of_all (pre₁ ++ post₁) (Semilattice.bot_le _)
              intro w hw
              rcases List.mem_append.mp hw with hpre | hpost
              · exact mem_le_applyPuts pre₁ Semilattice.bot w hpre
              · exact hpost₁ w hpost
          have hEq₂ : applyPuts Semilattice.bot pre₂ =
              applyPuts Semilattice.bot (pre₂ ++ post₂) := by
            apply Semilattice.le_antisymm
            · apply applyPuts_le_of_all pre₂ (Semilattice.bot_le _)
              intro w hw
              exact mem_le_applyPuts (pre₂ ++ post₂) Semilattice.bot w
                (List.mem_append_left post₂ hw)
            · apply applyPuts_le_of_all (pre₂ ++ post₂) (Semilattice.bot_le _)
              intro w hw
              rcases List.mem_append.mp hw with hpre | hpost
              · exact mem_le_applyPuts pre₂ Semilattice.bot w hpre
              · exact hpost₂ w hpost
          rw [← hv₁, ← hv₂, hEq₁, hEq₂]
          exact lvar_put_order_invariant hsame
        · cases h₂
    · cases h₁

/--
info: 'ZedVerify.CalmBarrierSignerSound.lvar_freeze_quasi_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.lvar_freeze_quasi_deterministic

/-- Unchecked premature freeze (silently drops `post` writes instead of signaling
    `.writeAfterFreeze`). -/
def execUncheckedFreeze {α : Type} [Semilattice α] (pre _post : List α) : α :=
  applyPuts Semilattice.bot pre

/-- **Negative Control 3 (`neg_premature_freeze_non_deterministic`)**:
    If `freeze` silently ignores late writes instead of trapping with `.writeAfterFreeze`,
    two interleavings of the exact same write set `{⟨true, false⟩, ⟨false, true⟩}`
    return TWO DIFFERENT non-error values (`⟨true, false⟩ ≠ ⟨true, true⟩`),
    violating quasi-determinism! -/
theorem neg_premature_freeze_non_deterministic :
    let wA : BitPair := ⟨true, false⟩
    let wB : BitPair := ⟨false, true⟩
    SameElements ([wA] ++ [wB]) ([wA, wB] ++ []) ∧
    execUncheckedFreeze [wA] [wB] = ⟨true, false⟩ ∧
    execUncheckedFreeze [wA, wB] [] = ⟨true, true⟩ ∧
    execUncheckedFreeze [wA] [wB] ≠ execUncheckedFreeze [wA, wB] [] := by
  have h1 : execUncheckedFreeze ([⟨true, false⟩] : List BitPair) [⟨false, true⟩] =
      ⟨true, false⟩ := by
    simp [execUncheckedFreeze, applyPuts, Semilattice.bot, Semilattice.join, BitPair.join]
  have h2 : execUncheckedFreeze ([⟨true, false⟩, ⟨false, true⟩] : List BitPair) [] =
      ⟨true, true⟩ := by
    simp [execUncheckedFreeze, applyPuts, Semilattice.bot, Semilattice.join, BitPair.join]
  refine ⟨?_, h1, h2, ?_⟩
  · intro a; simp
  · rw [h1, h2]; decide

/--
info: 'ZedVerify.CalmBarrierSignerSound.neg_premature_freeze_non_deterministic' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.neg_premature_freeze_non_deterministic

/-! ============================================================================
    Part 4: Commitment Signer Safety & Majority Quorum Intersection
    ============================================================================ -/

/-- Exact cardinality of a decidable subset `Q : Fin n → Bool`. -/
def finCard : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, Q =>
      (if Q ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      finCard (fun i : Fin n => Q i.succ)

private theorem bool_indicator_add_le (b₁ b₂ : Bool) :
    (if b₁ then 1 else 0) + (if b₂ then 1 else 0) ≤ (if b₁ && b₂ then 1 else 0) + 1 := by
  cases b₁ <;> cases b₂ <;> decide

private theorem finCard_add_le_inter_add_n :
    ∀ {n : Nat} (Q₁ Q₂ : Fin n → Bool),
      finCard Q₁ + finCard Q₂ ≤ finCard (fun i => Q₁ i && Q₂ i) + n
  | 0, _, _ => Nat.le_refl 0
  | n + 1, Q₁, Q₂ => by
      simp only [finCard]
      have ih := finCard_add_le_inter_add_n
        (fun i : Fin n => Q₁ i.succ) (fun i : Fin n => Q₂ i.succ)
      have hhead := bool_indicator_add_le
        (Q₁ ⟨0, Nat.zero_lt_succ n⟩) (Q₂ ⟨0, Nat.zero_lt_succ n⟩)
      omega

private theorem exists_of_finCard_pos :
    ∀ {n : Nat} (Q : Fin n → Bool), 0 < finCard Q → ∃ i : Fin n, Q i = true
  | 0, _, h => by simp [finCard] at h
  | n + 1, Q, h => by
      simp only [finCard] at h
      cases h0 : Q ⟨0, Nat.zero_lt_succ n⟩
      · rw [h0] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
        rcases exists_of_finCard_pos (fun i : Fin n => Q i.succ) h with ⟨i, hi⟩
        exact ⟨i.succ, hi⟩
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩

/-- Strict majority quorum predicate: `2 * |Q| > n`. -/
def IsMajorityQuorum {n : Nat} (Q : Fin n → Bool) : Prop :=
  2 * finCard Q > n

/-- **Theorem 16 (`quorum_majority_intersects`)**:
    Any two strict-majority quorums `Q₁` and `Q₂` over `n` signers MUST share at
    least one common signer `s : Fin n`. -/
theorem quorum_majority_intersects {n : Nat} {Q₁ Q₂ : Fin n → Bool}
    (h₁ : IsMajorityQuorum Q₁) (h₂ : IsMajorityQuorum Q₂) :
    ∃ s : Fin n, Q₁ s = true ∧ Q₂ s = true := by
  have hbound := finCard_add_le_inter_add_n Q₁ Q₂
  have hsum : finCard Q₁ + finCard Q₂ > n := by
    unfold IsMajorityQuorum at h₁ h₂
    omega
  have hinter : 0 < finCard (fun i => Q₁ i && Q₂ i) := by omega
  rcases exists_of_finCard_pos (fun i => Q₁ i && Q₂ i) hinter with ⟨s, hs⟩
  exact ⟨s, Bool.and_eq_true_iff.mp hs⟩

/--
info: 'ZedVerify.CalmBarrierSignerSound.quorum_majority_intersects' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.quorum_majority_intersects

/-- Signer log relation: `signed s e v` means signer `s` signed commitment value `v`
    in epoch `e`. -/
abbrev SignerLog (n : Nat) (Epoch Val : Type) := Fin n → Epoch → Val → Prop

/-- Honest-signer invariant: no signer signs two distinct values in the same epoch. -/
def HonestSigners {n : Nat} {Epoch Val : Type} (log : SignerLog n Epoch Val) : Prop :=
  ∀ (s : Fin n) (e : Epoch) (v₁ v₂ : Val), log s e v₁ → log s e v₂ → v₁ = v₂

/-- A valid majority commitment certificate for `(e, v)` backed by quorum `Q`. -/
def HasMajorityCert {n : Nat} {Epoch Val : Type}
    (log : SignerLog n Epoch Val) (Q : Fin n → Bool) (e : Epoch) (v : Val) : Prop :=
  IsMajorityQuorum Q ∧ ∀ s : Fin n, Q s = true → log s e v

/-- **Theorem 17 (`commitment_quorum_agreement`)**:
    Under honest signers, any two majority commitment certificates in the same epoch `e`
    MUST commit the exact same value `v₁ = v₂` (no split-brain). -/
theorem commitment_quorum_agreement {n : Nat} {Epoch Val : Type}
    {log : SignerLog n Epoch Val} (hhonest : HonestSigners log)
    {Q₁ Q₂ : Fin n → Bool} {e : Epoch} {v₁ v₂ : Val}
    (hc₁ : HasMajorityCert log Q₁ e v₁) (hc₂ : HasMajorityCert log Q₂ e v₂) :
    v₁ = v₂ := by
  rcases quorum_majority_intersects hc₁.1 hc₂.1 with ⟨s, hs₁, hs₂⟩
  exact hhonest s e v₁ v₂ (hc₁.2 s hs₁) (hc₂.2 s hs₂)

/--
info: 'ZedVerify.CalmBarrierSignerSound.commitment_quorum_agreement' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.commitment_quorum_agreement

/-- Single-owner commitment certificate: the unique designated owner `owner` signed `(e, v)`. -/
def HasSingleOwnerCert {n : Nat} {Epoch Val : Type}
    (log : SignerLog n Epoch Val) (owner : Fin n) (e : Epoch) (v : Val) : Prop :=
  log owner e v

/-- **Theorem 18 (`single_owner_uniqueness`)**:
    A single-owner commitment signer (a designated owner `owner : Fin n` signing at most
    once per epoch, equivalently a 1-of-1 majority quorum) guarantees unique commitment
    per epoch: any two certificates issued by `owner` in epoch `e` agree (`v₁ = v₂`). -/
theorem single_owner_uniqueness {n : Nat} {Epoch Val : Type}
    {log : SignerLog n Epoch Val} (hhonest : HonestSigners log)
    (owner : Fin n) {e : Epoch} {v₁ v₂ : Val}
    (hc₁ : HasSingleOwnerCert log owner e v₁)
    (hc₂ : HasSingleOwnerCert log owner e v₂) :
    v₁ = v₂ :=
  hhonest owner e v₁ v₂ hc₁ hc₂

/--
info: 'ZedVerify.CalmBarrierSignerSound.single_owner_uniqueness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.single_owner_uniqueness

/-- Submajority quorum A on 4 signers: `{0, 1}` (size 2 out of 4). -/
def subQuorumA : Fin 4 → Bool := fun i => i.val < 2

/-- Submajority quorum B on 4 signers: `{2, 3}` (size 2 out of 4). -/
def subQuorumB : Fin 4 → Bool := fun i => i.val ≥ 2

/-- Honest signer log where `{0, 1}` sign value `0` and `{2, 3}` sign value `1` in epoch `0`. -/
def splitBrainLog : SignerLog 4 Nat Nat :=
  fun s e v => e = 0 ∧ ((s.val < 2 ∧ v = 0) ∨ (s.val ≥ 2 ∧ v = 1))

/-- **Negative Control 4 (`neg_submajority_quorum_split_brain`)**:
    Relaxing strict majority (`2 * |Q| > n`) to a `n/2` submajority (`|Q| = 2` of `n = 4`)
    allows TWO COMPLETELY DISJOINT quorums (`{0, 1}` and `{2, 3}`) to commit conflicting
    values (`0 ≠ 1`) in the exact same epoch `0` even when 100% of signers are honest! -/
theorem neg_submajority_quorum_split_brain :
    HonestSigners splitBrainLog ∧
    finCard subQuorumA = 2 ∧
    finCard subQuorumB = 2 ∧
    ¬ IsMajorityQuorum subQuorumA ∧
    ¬ IsMajorityQuorum subQuorumB ∧
    (∀ s : Fin 4, ¬ (subQuorumA s = true ∧ subQuorumB s = true)) ∧
    (∀ s : Fin 4, subQuorumA s = true → splitBrainLog s 0 0) ∧
    (∀ s : Fin 4, subQuorumB s = true → splitBrainLog s 0 1) ∧
    (0 : Nat) ≠ 1 := by
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro s e v₁ v₂ h₁ h₂
    rcases h₁ with ⟨_, ⟨h1a, rfl⟩ | ⟨h1b, rfl⟩⟩ <;>
    rcases h₂ with ⟨_, ⟨h2a, rfl⟩ | ⟨h2b, rfl⟩⟩ <;> omega
  · unfold IsMajorityQuorum; decide
  · unfold IsMajorityQuorum; decide
  · decide
  · intro s hs
    exact ⟨rfl, Or.inl ⟨by simpa [subQuorumA] using hs, rfl⟩⟩
  · intro s hs
    exact ⟨rfl, Or.inr ⟨by simpa [subQuorumB] using hs, rfl⟩⟩

/--
info: 'ZedVerify.CalmBarrierSignerSound.neg_submajority_quorum_split_brain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBarrierSignerSound.neg_submajority_quorum_split_brain

end ZedVerify.CalmBarrierSignerSound
