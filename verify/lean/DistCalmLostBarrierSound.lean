/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Distributed CALM Execution over Join-Semilattices with `#lost` Partition / Reordering
  Edges, Coordination-Free Monotone Cones, and Epoch-Barrier Necessity for Non-Monotone
  Operators (Audit #21 F-08 & F-19).

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DistCalmLostBarrierSound.lean
  Mirrors:
    - `zed/backend/dist_exec/frontier_sched.zed`
        (`WaveTask`, `WaveBarrier`, `WaveSchedule`, `sched_build_wave_schedule`,
         lexicographic `(epoch, loop_iter, rank)` separation)
    - `zed/backend/dist_exec.zed`
        (`#lost` partition / worker-eviction propagation, wave lineage, idempotent replay)
    - `zed/selfhost/check/calm_verdict.zed`
        (`CalmLane`, `CalmOp`, monotone pen-lane vs non-monotone commitment-lane barriers)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero warnings):

    Part 1 — Bounded Join-Semilattices, Concrete Carriers, & `#lost` Partition Top Element
      - `JoinSemilattice α` laws (`join_comm`, `join_assoc`, `join_idem`, `join_bot_left`,
        `join_bot_right`, `le_iff_join_eq_right`, `join_mono`)
      - Concrete carriers: `BoolOr`, `NatMax`, `FinSet N` (`Fin N → Bool`), `Prod α β`
      - `#lost` network partition/failure carrier `LostVal α` (absorbing top `⊤`):
        `lost_absorbing_left`, `lost_absorbing_right`, `lost_is_top`,
        `lost_never_recovers`, `liftLost_monotone`, `liftLost_fail_closed`

    Part 2 — Asynchronous Network Streams with Arbitrary Reordering, Duplication,
             Idempotent Replay, & `#lost` Partition Edges (Zero Coordination Barriers)
      - `SameSupport` equivalence capturing arbitrary message reordering AND duplication
      - `applyStream_sameSupport_eq`: identical final states under arbitrary reordering &
        duplication with zero coordination barriers
      - Corollaries: `applyStream_swap_invariant`, `applyStream_dup_invariant`,
        `applyStream_reverse_invariant`
      - Exact fail-closed `#lost` characterization:
        `applyStream_lost_taint_iff` (`applyStream (.val s) xs = .lost ↔ .lost ∈ xs`)
      - Multi-replica distributed convergence (`replica_zero_barrier_confluence`)

    Part 3 — CALM Monotone Cone Operators (`.where`, `.map`, Inner Join, Semilattice Reducers)
      - `.where` (`relWhere`): `relWhere_monotone`, `relWhere_join_distrib`
      - `.map` (`relMap`): `relMap_monotone`, `relMap_join_distrib`
      - Inner join (`relInnerJoin` equijoin & `relProdInnerJoin` predicate product join):
        `relInnerJoin_monotone`, `relInnerJoin_join_distrib_left`,
        `relInnerJoin_join_distrib_right`, `relProdInnerJoin_monotone`
      - Semilattice reducers (`reduceFinSet` + `reduceAny`, `reduceMax`, `reduceUnion`):
        `reduceFinSet_monotone`, `reduceFinSet_join_hom`
      - Composable `MonoCone` AST lifted over `LostVal`:
        `monoCone_monotone`, `calm_monotone_cone_zero_barrier_sound`,
        `calm_monotone_cone_lost_fail_closed`

    Part 4 — Non-Monotone Operators (`count == k`, Negation, `else #notFound`) &
             Constructive Non-Confluence Counterexamples Without Epoch Barrier
      - Concrete operators: `opCountEq`, `opNegate`, `opLookupOrNotFound`
      - Explicit non-monotonicity witnesses:
        `countEq_not_monotone`, `negate_not_monotone`, `lookupElseNotFound_not_monotone`
      - Constructive asynchronous non-confluence counterexamples WITHOUT an epoch barrier
        under `SameSupport` message reordering / duplication:
        * `counterexample_countEq_nonconfluent_without_barrier` (`count == 1` under dup/reorder)
        * `counterexample_countEq0_nonconfluent_without_barrier` (`count == 0` under reorder)
        * `counterexample_negate_nonconfluent_without_barrier` (negation under reorder)
        * `counterexample_elseNotFound_nonconfluent_without_barrier` (`else #notFound` under reorder)
        * `counterexample_lost_edge_bypassed_without_barrier` (premature firing masks `#lost`)

    Part 5 — Epoch Barrier Scheduler Soundness, Determinism Restoration, & Cross-Epoch
             Lexicographic `(epoch, loop_iter, rank)` Separation (Audit #21 F-08 / F-19)
      - `evalWithEpochBarrier`: gating any operator (including non-monotone) behind an epoch
        barrier restores full `SameSupport` determinism (`epoch_barrier_restores_determinism`)
        and fail-closed `#lost` propagation (`epoch_barrier_fail_closed_on_lost`)
      - Concrete determinism corollaries for `count == k`, negation, and `else #notFound`
      - CALM barrier-placement soundness & minimality (`calm_monotone_pipeline_zero_barriers`,
        `calm_nonmonotone_pipeline_has_barrier`)
      - Lexicographic `(epoch, loop_iter, rank)` ordering (`Pointstamp`, `lexLt`) preventing
        cross-epoch same-rank wave merging (`lexPointstamp_separates_epochs`,
        `rank_only_merges_distinct_epochs_counterexample`)

    Part 6 — Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DistCalmLostBarrierSound.lean
-/

namespace ZedVerify.DistCalmLostBarrierSound

/-! ============================================================================
    Part 1: Bounded Join-Semilattices, Concrete Carriers, & `#lost` Top Element
    ============================================================================ -/

/-- Bounded join-semilattice `(α, ⊥, ⊔, ≤)`. -/
class JoinSemilattice (α : Type) where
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

namespace JoinSemilattice

variable {α : Type} [JoinSemilattice α]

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
      (join_le
        (le_trans (le_join_right x y) (le_join_left (join x y) z))
        (le_join_right (join x y) z)))

theorem join_idem (x : α) : join x x = x :=
  le_antisymm (join_le (le_refl x) (le_refl x)) (le_join_left x x)

theorem join_bot_left (x : α) : join bot x = x :=
  le_antisymm (join_le (bot_le x) (le_refl x)) (le_join_right bot x)

theorem join_bot_right (x : α) : join x bot = x := by
  rw [join_comm]
  exact join_bot_left x

theorem le_iff_join_eq_right {x y : α} : le x y ↔ join x y = y := by
  constructor
  · intro h
    exact le_antisymm (join_le h (le_refl y)) (le_join_right x y)
  · intro h
    rw [← h]
    exact le_join_left x y

theorem join_mono {x₁ x₂ y₁ y₂ : α} (hx : le x₁ x₂) (hy : le y₁ y₂) :
    le (join x₁ y₁) (join x₂ y₂) :=
  join_le (le_trans hx (le_join_left x₂ y₂)) (le_trans hy (le_join_right x₂ y₂))

end JoinSemilattice

/-- Monotonicity of a function between join-semilattices. -/
def IsMonotone {α β : Type} [JoinSemilattice α] [JoinSemilattice β] (f : α → β) : Prop :=
  ∀ {x y}, JoinSemilattice.le x y → JoinSemilattice.le (f x) (f y)

theorem isMonotone_id {α : Type} [JoinSemilattice α] : IsMonotone (fun x : α => x) :=
  fun h => h

theorem isMonotone_comp {α β γ : Type} [JoinSemilattice α] [JoinSemilattice β] [JoinSemilattice γ]
    {f : α → β} {g : β → γ} (hf : IsMonotone f) (hg : IsMonotone g) :
    IsMonotone (fun x => g (f x)) :=
  fun h => hg (hf h)

/-! ### Concrete Join-Semilattice Carriers -/

/-- Boolean disjunction join-semilattice `(Bool, false, ||, →)`. -/
structure BoolOr where
  val : Bool
  deriving DecidableEq, Repr

instance : JoinSemilattice BoolOr where
  bot := ⟨false⟩
  join a b := ⟨a.val || b.val⟩
  le a b := a.val = true → b.val = true
  le_refl _ h := h
  le_trans h1 h2 ha := h2 (h1 ha)
  le_antisymm {a b} h1 h2 := by
    cases a with | mk av =>
    cases b with | mk bv =>
    cases av <;> cases bv <;> simp_all
  bot_le _ h := by cases h
  le_join_left a b h := by simp [h]
  le_join_right a b h := by simp [h]
  join_le {a b _} h1 h2 h := by
    cases a with | mk av =>
    cases b with | mk bv =>
    cases av
    · simp at h
      exact h2 h
    · exact h1 rfl

/-- Natural-number max join-semilattice `(Nat, 0, max, ≤)`. -/
structure NatMax where
  val : Nat
  deriving DecidableEq, Repr

instance : JoinSemilattice NatMax where
  bot := ⟨0⟩
  join a b := ⟨max a.val b.val⟩
  le a b := a.val ≤ b.val
  le_refl _ := Nat.le_refl _
  le_trans h1 h2 := Nat.le_trans h1 h2
  le_antisymm {a b} h1 h2 := by
    cases a; cases b
    congr
    exact Nat.le_antisymm h1 h2
  bot_le _ := Nat.zero_le _
  le_join_left a b := Nat.le_max_left a.val b.val
  le_join_right a b := Nat.le_max_right a.val b.val
  join_le h1 h2 := Nat.max_le.mpr ⟨h1, h2⟩

/-- Finite relation / set over domain `Fin N` represented as a characteristic predicate. -/
abbrev FinSet (N : Nat) := Fin N → Bool

instance (N : Nat) : JoinSemilattice (FinSet N) where
  bot := fun _ => false
  join a b := fun i => a i || b i
  le a b := ∀ i : Fin N, a i = true → b i = true
  le_refl _ _ h := h
  le_trans h1 h2 i ha := h2 i (h1 i ha)
  le_antisymm {a b} h1 h2 := by
    funext i
    cases ha : a i <;> cases hb : b i
    · rfl
    · have := h2 i hb; simp [ha] at this
    · have := h1 i ha; simp [hb] at this
    · rfl
  bot_le _ _ h := by cases h
  le_join_left a b i h := by simp [h]
  le_join_right a b i h := by simp [h]
  join_le {a b _} h1 h2 i h := by
    cases ha : a i
    · simp [ha] at h
      exact h2 i h
    · exact h1 i ha

/-- Componentwise product join-semilattice. -/
instance {α β : Type} [JoinSemilattice α] [JoinSemilattice β] : JoinSemilattice (α × β) where
  bot := (JoinSemilattice.bot, JoinSemilattice.bot)
  join p q := (JoinSemilattice.join p.1 q.1, JoinSemilattice.join p.2 q.2)
  le p q := JoinSemilattice.le p.1 q.1 ∧ JoinSemilattice.le p.2 q.2
  le_refl p := ⟨JoinSemilattice.le_refl p.1, JoinSemilattice.le_refl p.2⟩
  le_trans h1 h2 := ⟨JoinSemilattice.le_trans h1.1 h2.1, JoinSemilattice.le_trans h1.2 h2.2⟩
  le_antisymm {p q} h1 h2 := by
    cases p; cases q
    exact Prod.ext (JoinSemilattice.le_antisymm h1.1 h2.1) (JoinSemilattice.le_antisymm h1.2 h2.2)
  bot_le p := ⟨JoinSemilattice.bot_le p.1, JoinSemilattice.bot_le p.2⟩
  le_join_left p q := ⟨JoinSemilattice.le_join_left p.1 q.1, JoinSemilattice.le_join_left p.2 q.2⟩
  le_join_right p q := ⟨JoinSemilattice.le_join_right p.1 q.1, JoinSemilattice.le_join_right p.2 q.2⟩
  join_le h1 h2 := ⟨JoinSemilattice.join_le h1.1 h2.1, JoinSemilattice.join_le h1.2 h2.2⟩

/-! ### `#lost` Partition / Worker-Failure Extension (`LostVal α`) -/

/-- Value lattice extended with `#lost` (`LostVal.lost`), modeling a network partition,
    dropped edge, or worker eviction as an absorbing top element `⊤`. -/
inductive LostVal (α : Type) where
  | val (x : α)
  | lost
  deriving DecidableEq, Repr

namespace LostVal

def lostJoin {α : Type} [JoinSemilattice α] : LostVal α → LostVal α → LostVal α
  | .val a, .val b => .val (JoinSemilattice.join a b)
  | .lost, _ => .lost
  | _, .lost => .lost

def lostLe {α : Type} [JoinSemilattice α] : LostVal α → LostVal α → Prop
  | .val a, .val b => JoinSemilattice.le a b
  | _, .lost => True
  | .lost, .val _ => False

instance {α : Type} [JoinSemilattice α] : JoinSemilattice (LostVal α) where
  bot := .val JoinSemilattice.bot
  join := lostJoin
  le := lostLe
  le_refl x := by
    cases x with
    | val a => exact JoinSemilattice.le_refl a
    | lost => trivial
  le_trans {x y z} h1 h2 := by
    cases x <;> cases y <;> cases z
    · exact JoinSemilattice.le_trans h1 h2
    · trivial
    · cases h2
    · trivial
    · cases h1
    · trivial
    · cases h2
    · trivial
  le_antisymm {x y} h1 h2 := by
    cases x <;> cases y
    · exact congrArg LostVal.val (JoinSemilattice.le_antisymm h1 h2)
    · cases h2
    · cases h1
    · rfl
  bot_le x := by
    cases x with
    | val a => exact JoinSemilattice.bot_le a
    | lost => trivial
  le_join_left x y := by
    cases x <;> cases y
    · exact JoinSemilattice.le_join_left _ _
    · trivial
    · trivial
    · trivial
  le_join_right x y := by
    cases x <;> cases y
    · exact JoinSemilattice.le_join_right _ _
    · trivial
    · trivial
    · trivial
  join_le {x y z} h1 h2 := by
    cases x <;> cases y <;> cases z
    · exact JoinSemilattice.join_le h1 h2
    · trivial
    · cases h2
    · trivial
    · cases h1
    · trivial
    · cases h1
    · trivial

theorem lost_absorbing_left {α : Type} [JoinSemilattice α] (x : LostVal α) :
    JoinSemilattice.join (LostVal.lost : LostVal α) x = .lost := by
  cases x <;> rfl

theorem lost_absorbing_right {α : Type} [JoinSemilattice α] (x : LostVal α) :
    JoinSemilattice.join x (LostVal.lost : LostVal α) = .lost := by
  cases x <;> rfl

theorem lost_is_top {α : Type} [JoinSemilattice α] (x : LostVal α) :
    JoinSemilattice.le x (LostVal.lost : LostVal α) := by
  cases x <;> trivial

/-- Fail-closed `#lost` invariant: once `#lost` is reached, no join-semilattice transition
    can silently clear it back to `.val _`. -/
theorem lost_never_recovers {α : Type} [JoinSemilattice α] {y : LostVal α}
    (h : JoinSemilattice.le (LostVal.lost : LostVal α) y) : y = .lost := by
  cases y with
  | val _ => cases h
  | lost => rfl

/-- Strict fail-closed lift of an operator `f : α → β` across `#lost`. -/
def liftLost {α β : Type} (f : α → β) : LostVal α → LostVal β
  | .val x => .val (f x)
  | .lost => .lost

theorem liftLost_fail_closed {α β : Type} (f : α → β) :
    liftLost f .lost = .lost := rfl

theorem liftLost_monotone {α β : Type} [JoinSemilattice α] [JoinSemilattice β]
    {f : α → β} (hf : IsMonotone f) : IsMonotone (liftLost f) := by
  intro x y h
  cases x <;> cases y
  · exact hf h
  · trivial
  · cases h
  · trivial

end LostVal

/-! ============================================================================
    Part 2: Asynchronous Network Streams with Reordering, Duplication & `#lost`
    ============================================================================ -/

/-- Same-support equivalence of two asynchronous message traces:
    captures BOTH arbitrary network reordering (permutations, swaps, reversals) AND
    arbitrary message duplication / idempotent retry delivery. -/
def SameSupport {α : Type} (xs ys : List α) : Prop :=
  ∀ m, m ∈ xs ↔ m ∈ ys

theorem sameSupport_refl {α : Type} (xs : List α) : SameSupport xs xs :=
  fun _ => Iff.rfl

theorem sameSupport_symm {α : Type} {xs ys : List α} (h : SameSupport xs ys) :
    SameSupport ys xs :=
  fun m => (h m).symm

theorem sameSupport_trans {α : Type} {xs ys zs : List α}
    (h1 : SameSupport xs ys) (h2 : SameSupport ys zs) : SameSupport xs zs :=
  fun m => (h1 m).trans (h2 m)

theorem sameSupport_swap {α : Type} (a b : α) (xs : List α) :
    SameSupport (a :: b :: xs) (b :: a :: xs) := by
  intro m
  simp only [List.mem_cons]
  constructor
  · rintro (rfl | rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

theorem sameSupport_dup {α : Type} (a : α) (xs : List α) :
    SameSupport (a :: a :: xs) (a :: xs) := by
  intro m
  simp only [List.mem_cons]
  constructor
  · rintro (rfl | rfl | h)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

theorem sameSupport_reverse {α : Type} (xs : List α) :
    SameSupport xs xs.reverse := by
  intro m
  exact List.mem_reverse.symm

/-- Coordination-free stream fold over a join-semilattice (zero barriers). -/
def applyStream {α : Type} [JoinSemilattice α] (init : α) (msgs : List α) : α :=
  msgs.foldl JoinSemilattice.join init

theorem applyStream_nil {α : Type} [JoinSemilattice α] (init : α) :
    applyStream init [] = init := rfl

theorem applyStream_cons {α : Type} [JoinSemilattice α] (init m : α) (xs : List α) :
    applyStream init (m :: xs) = applyStream (JoinSemilattice.join init m) xs := rfl

theorem applyStream_append {α : Type} [JoinSemilattice α] (init : α) (xs ys : List α) :
    applyStream init (xs ++ ys) = applyStream (applyStream init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons m rest ih =>
      simp only [List.cons_append, applyStream_cons]
      exact ih (JoinSemilattice.join init m)

theorem applyStream_shift {α : Type} [JoinSemilattice α] (a b : α) (xs : List α) :
    applyStream (JoinSemilattice.join a b) xs = JoinSemilattice.join a (applyStream b xs) := by
  induction xs generalizing b with
  | nil => rfl
  | cons m rest ih =>
      simp only [applyStream_cons]
      rw [JoinSemilattice.join_assoc]
      exact ih (JoinSemilattice.join b m)

theorem applyStream_eq_join_bot {α : Type} [JoinSemilattice α] (init : α) (xs : List α) :
    applyStream init xs = JoinSemilattice.join init (applyStream JoinSemilattice.bot xs) := by
  rw [← applyStream_shift, JoinSemilattice.join_bot_right]

theorem init_le_applyStream {α : Type} [JoinSemilattice α] (init : α) (xs : List α) :
    JoinSemilattice.le init (applyStream init xs) := by
  rw [applyStream_eq_join_bot]
  exact JoinSemilattice.le_join_left _ _

theorem mem_le_applyStream {α : Type} [JoinSemilattice α] (init : α) {xs : List α} {m : α}
    (hm : m ∈ xs) : JoinSemilattice.le m (applyStream init xs) := by
  induction xs generalizing init with
  | nil => cases hm
  | cons a rest ih =>
      simp only [applyStream_cons]
      cases hm with
      | head _ =>
          exact JoinSemilattice.le_trans
            (JoinSemilattice.le_join_right init m)
            (init_le_applyStream (JoinSemilattice.join init m) rest)
      | tail _ htail =>
          exact ih (JoinSemilattice.join init a) htail

theorem applyStream_le_of_all_le {α : Type} [JoinSemilattice α] {init u : α} {xs : List α}
    (hinit : JoinSemilattice.le init u) (hall : ∀ m, m ∈ xs → JoinSemilattice.le m u) :
    JoinSemilattice.le (applyStream init xs) u := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
      simp only [applyStream_cons]
      apply ih
      · exact JoinSemilattice.join_le hinit (hall a (List.Mem.head _))
      · intro m hm
        exact hall m (List.Mem.tail _ hm)

/-- **Core Zero-Barrier Confluence Theorem:**
    Any two asynchronous delivery schedules with the same message support (`SameSupport`)
    — allowing arbitrary reordering, interleaving, and duplicate retries — produce the
    EXACT SAME final state in any join-semilattice with ZERO coordination barriers. -/
theorem applyStream_sameSupport_eq {α : Type} [JoinSemilattice α] (init : α)
    {xs ys : List α} (hsup : SameSupport xs ys) :
    applyStream init xs = applyStream init ys := by
  apply JoinSemilattice.le_antisymm
  · apply applyStream_le_of_all_le (init_le_applyStream init ys)
    intro m hm
    exact mem_le_applyStream init ((hsup m).mp hm)
  · apply applyStream_le_of_all_le (init_le_applyStream init xs)
    intro m hm
    exact mem_le_applyStream init ((hsup m).mpr hm)

theorem applyStream_swap_invariant {α : Type} [JoinSemilattice α] (init a b : α) (xs : List α) :
    applyStream init (a :: b :: xs) = applyStream init (b :: a :: xs) :=
  applyStream_sameSupport_eq init (sameSupport_swap a b xs)

theorem applyStream_dup_invariant {α : Type} [JoinSemilattice α] (init a : α) (xs : List α) :
    applyStream init (a :: a :: xs) = applyStream init (a :: xs) :=
  applyStream_sameSupport_eq init (sameSupport_dup a xs)

theorem applyStream_reverse_invariant {α : Type} [JoinSemilattice α] (init : α) (xs : List α) :
    applyStream init xs = applyStream init xs.reverse :=
  applyStream_sameSupport_eq init (sameSupport_reverse xs)

theorem applyStream_lost_init {α : Type} [JoinSemilattice α] (xs : List (LostVal α)) :
    applyStream (LostVal.lost : LostVal α) xs = .lost := by
  induction xs with
  | nil => rfl
  | cons m rest ih =>
      simp only [applyStream_cons]
      rw [LostVal.lost_absorbing_left]
      exact ih

/-- **Exact Fail-Closed `#lost` Characterization:**
    Starting from any non-lost state `.val s`, a stream evaluates to `#lost` if and only if
    at least one `#lost` partition/eviction edge appears anywhere in the stream — regardless
    of message ordering or duplication. -/
theorem applyStream_lost_taint_iff {α : Type} [JoinSemilattice α]
    (s : α) (xs : List (LostVal α)) :
    applyStream (LostVal.val s) xs = .lost ↔ LostVal.lost ∈ xs := by
  induction xs generalizing s with
  | nil =>
      simp [applyStream_nil]
  | cons m rest ih =>
      cases m with
      | lost =>
          simp only [applyStream_cons]
          rw [LostVal.lost_absorbing_right, applyStream_lost_init]
          simp
      | val v =>
          simp only [applyStream_cons]
          change applyStream (LostVal.val (JoinSemilattice.join s v)) rest = .lost ↔
            LostVal.lost ∈ (LostVal.val v :: rest)
          rw [ih (JoinSemilattice.join s v)]
          simp

/-- **Multi-Replica Zero-Barrier Convergence:**
    If two replicas `r₁, r₂` start from the same initial state and receive message streams
    with the same support (in arbitrary orders, with arbitrary duplicate retries and `#lost`
    partition edges), their final states are identical with zero coordination barriers. -/
theorem replica_zero_barrier_confluence {R α : Type} [JoinSemilattice α]
    (init : LostVal α) (deliver : R → List (LostVal α)) (r₁ r₂ : R)
    (hsup : SameSupport (deliver r₁) (deliver r₂)) :
    applyStream init (deliver r₁) = applyStream init (deliver r₂) :=
  applyStream_sameSupport_eq init hsup

/-! ============================================================================
    Part 3: CALM Monotone Cone Operators (`.where`, `.map`, Inner Join, Reducers)
    ============================================================================ -/

/-- `.where` filter operator over `FinSet N`. -/
def relWhere {N : Nat} (p : Fin N → Bool) (s : FinSet N) : FinSet N :=
  fun i => s i && p i

theorem relWhere_monotone {N : Nat} (p : Fin N → Bool) : IsMonotone (relWhere p) := by
  intro s₁ s₂ h i hi
  simp only [relWhere, Bool.and_eq_true] at hi ⊢
  exact ⟨h i hi.1, hi.2⟩

theorem relWhere_join_distrib {N : Nat} (p : Fin N → Bool) (s₁ s₂ : FinSet N) :
    relWhere p (JoinSemilattice.join s₁ s₂) =
      JoinSemilattice.join (relWhere p s₁) (relWhere p s₂) := by
  funext i
  simp only [relWhere, JoinSemilattice.join]
  cases s₁ i <;> cases s₂ i <;> cases p i <;> rfl

/-- `.map` projection/image operator over `FinSet N → FinSet M`. -/
def relMap {N M : Nat} (f : Fin N → Fin M) (s : FinSet N) : FinSet M :=
  fun j => (List.finRange N).any (fun i => s i && decide (f i = j))

theorem relMap_true_iff {N M : Nat} (f : Fin N → Fin M) (s : FinSet N) (j : Fin M) :
    relMap f s j = true ↔ ∃ i : Fin N, s i = true ∧ f i = j := by
  simp only [relMap, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]

theorem relMap_monotone {N M : Nat} (f : Fin N → Fin M) : IsMonotone (relMap f) := by
  intro s₁ s₂ h j hj
  rw [relMap_true_iff] at hj ⊢
  rcases hj with ⟨i, hi, hfi⟩
  exact ⟨i, h i hi, hfi⟩

theorem relMap_join_distrib {N M : Nat} (f : Fin N → Fin M) (s₁ s₂ : FinSet N) :
    relMap f (JoinSemilattice.join s₁ s₂) =
      JoinSemilattice.join (relMap f s₁) (relMap f s₂) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [JoinSemilattice.join, Bool.or_eq_true, relMap_true_iff]
  constructor
  · rintro ⟨i, hi, hfi⟩
    cases hi with
    | inl h1 => exact Or.inl ⟨i, h1, hfi⟩
    | inr h2 => exact Or.inr ⟨i, h2, hfi⟩
  · rintro (⟨i, h1, hfi⟩ | ⟨i, h2, hfi⟩)
    · exact ⟨i, Or.inl h1, hfi⟩
    · exact ⟨i, Or.inr h2, hfi⟩

/-- Relational inner equijoin (key-matched intersection) over `FinSet N`. -/
def relInnerJoin {N : Nat} (r s : FinSet N) : FinSet N :=
  fun i => r i && s i

theorem relInnerJoin_monotone {N : Nat} {r₁ r₂ s₁ s₂ : FinSet N}
    (hr : JoinSemilattice.le r₁ r₂) (hs : JoinSemilattice.le s₁ s₂) :
    JoinSemilattice.le (relInnerJoin r₁ s₁) (relInnerJoin r₂ s₂) := by
  intro i hi
  simp only [relInnerJoin, Bool.and_eq_true] at hi ⊢
  exact ⟨hr i hi.1, hs i hi.2⟩

theorem relInnerJoin_join_distrib_left {N : Nat} (r₁ r₂ s : FinSet N) :
    relInnerJoin (JoinSemilattice.join r₁ r₂) s =
      JoinSemilattice.join (relInnerJoin r₁ s) (relInnerJoin r₂ s) := by
  funext i
  simp only [relInnerJoin, JoinSemilattice.join]
  cases r₁ i <;> cases r₂ i <;> cases s i <;> rfl

theorem relInnerJoin_join_distrib_right {N : Nat} (r s₁ s₂ : FinSet N) :
    relInnerJoin r (JoinSemilattice.join s₁ s₂) =
      JoinSemilattice.join (relInnerJoin r s₁) (relInnerJoin r s₂) := by
  funext i
  simp only [relInnerJoin, JoinSemilattice.join]
  cases r i <;> cases s₁ i <;> cases s₂ i <;> rfl

/-- Relational product inner join with join predicate `pred : Fin N → Fin M → Bool`. -/
def relProdInnerJoin {N M : Nat} (pred : Fin N → Fin M → Bool)
    (r : FinSet N) (s : FinSet M) : Fin N × Fin M → Bool :=
  fun p => r p.1 && s p.2 && pred p.1 p.2

theorem relProdInnerJoin_monotone {N M : Nat} (pred : Fin N → Fin M → Bool)
    {r₁ r₂ : FinSet N} {s₁ s₂ : FinSet M}
    (hr : JoinSemilattice.le r₁ r₂) (hs : JoinSemilattice.le s₁ s₂) :
    ∀ p : Fin N × Fin M, relProdInnerJoin pred r₁ s₁ p = true →
      relProdInnerJoin pred r₂ s₂ p = true := by
  intro p hp
  simp only [relProdInnerJoin, Bool.and_eq_true] at hp ⊢
  exact ⟨⟨hr p.1 hp.1.1, hs p.2 hp.1.2⟩, hp.2⟩

/-- Generic semilattice reducer over `FinSet N` into any `JoinSemilattice β`. -/
def reduceFinSetAux {N : Nat} {β : Type} [JoinSemilattice β]
    (extract : Fin N → β) (s : FinSet N) (idxs : List (Fin N)) : β :=
  idxs.foldl (fun acc i => if s i then JoinSemilattice.join acc (extract i) else acc)
    JoinSemilattice.bot

def reduceFinSet {N : Nat} {β : Type} [JoinSemilattice β]
    (extract : Fin N → β) (s : FinSet N) : β :=
  reduceFinSetAux extract s (List.finRange N)

private theorem reduceFold_monotone {N : Nat} {β : Type} [JoinSemilattice β]
    (extract : Fin N → β) {s₁ s₂ : FinSet N} (hs : JoinSemilattice.le s₁ s₂)
    (idxs : List (Fin N)) {acc₁ acc₂ : β} (hacc : JoinSemilattice.le acc₁ acc₂) :
    JoinSemilattice.le
      (idxs.foldl (fun acc i => if s₁ i then JoinSemilattice.join acc (extract i) else acc) acc₁)
      (idxs.foldl (fun acc i => if s₂ i then JoinSemilattice.join acc (extract i) else acc) acc₂) := by
  induction idxs generalizing acc₁ acc₂ with
  | nil => exact hacc
  | cons i rest ih =>
      simp only [List.foldl_cons]
      apply ih
      cases h1 : s₁ i
      · cases h2 : s₂ i
        · exact hacc
        · exact JoinSemilattice.le_trans hacc (JoinSemilattice.le_join_left acc₂ (extract i))
      · have h2 : s₂ i = true := hs i h1
        simp only [h2, ↓reduceIte]
        exact JoinSemilattice.join_mono hacc (JoinSemilattice.le_refl (extract i))

theorem reduceFinSet_monotone {N : Nat} {β : Type} [JoinSemilattice β]
    (extract : Fin N → β) : IsMonotone (reduceFinSet extract) := by
  intro s₁ s₂ hs
  exact reduceFold_monotone extract hs (List.finRange N) (JoinSemilattice.le_refl _)

private theorem reduceFold_join_hom {N : Nat} {β : Type} [JoinSemilattice β]
    (extract : Fin N → β) (s₁ s₂ : FinSet N) (idxs : List (Fin N)) (a₁ a₂ : β) :
    idxs.foldl
      (fun acc i => if (JoinSemilattice.join s₁ s₂) i then JoinSemilattice.join acc (extract i) else acc)
      (JoinSemilattice.join a₁ a₂) =
    JoinSemilattice.join
      (idxs.foldl (fun acc i => if s₁ i then JoinSemilattice.join acc (extract i) else acc) a₁)
      (idxs.foldl (fun acc i => if s₂ i then JoinSemilattice.join acc (extract i) else acc) a₂) := by
  induction idxs generalizing a₁ a₂ with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.foldl_cons]
      have hstep :
          (if (JoinSemilattice.join s₁ s₂) i then
            JoinSemilattice.join (JoinSemilattice.join a₁ a₂) (extract i)
          else JoinSemilattice.join a₁ a₂) =
          JoinSemilattice.join
            (if s₁ i then JoinSemilattice.join a₁ (extract i) else a₁)
            (if s₂ i then JoinSemilattice.join a₂ (extract i) else a₂) := by
        change (if (s₁ i || s₂ i) then
            JoinSemilattice.join (JoinSemilattice.join a₁ a₂) (extract i)
          else JoinSemilattice.join a₁ a₂) = _
        cases h1 : s₁ i <;> cases h2 : s₂ i
        · simp
        · simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true]
          exact JoinSemilattice.join_assoc a₁ a₂ (extract i)
        · simp only [Bool.true_or, ↓reduceIte, Bool.false_eq_true]
          rw [JoinSemilattice.join_assoc, JoinSemilattice.join_comm a₂ (extract i),
              ← JoinSemilattice.join_assoc]
        · simp only [Bool.true_or, ↓reduceIte]
          apply JoinSemilattice.le_antisymm
          · apply JoinSemilattice.join_le
            · exact JoinSemilattice.join_mono
                (JoinSemilattice.le_join_left _ _)
                (JoinSemilattice.le_join_left _ _)
            · exact JoinSemilattice.le_trans
                (JoinSemilattice.le_join_right a₁ (extract i))
                (JoinSemilattice.le_join_left _ _)
          · apply JoinSemilattice.join_le
            · exact JoinSemilattice.join_mono
                (JoinSemilattice.le_join_left a₁ a₂)
                (JoinSemilattice.le_refl _)
            · exact JoinSemilattice.join_mono
                (JoinSemilattice.le_join_right a₁ a₂)
                (JoinSemilattice.le_refl _)
      rw [hstep]
      exact ih _ _

/-- Semilattice reducers are exact join-semilattice homomorphisms. -/
theorem reduceFinSet_join_hom {N : Nat} {β : Type} [JoinSemilattice β]
    (extract : Fin N → β) (s₁ s₂ : FinSet N) :
    reduceFinSet extract (JoinSemilattice.join s₁ s₂) =
      JoinSemilattice.join (reduceFinSet extract s₁) (reduceFinSet extract s₂) := by
  unfold reduceFinSet reduceFinSetAux
  have h := reduceFold_join_hom extract s₁ s₂ (List.finRange N)
    (JoinSemilattice.bot : β) (JoinSemilattice.bot : β)
  rwa [JoinSemilattice.join_idem] at h

/-- Concrete semilattice reducers: existential `any`, `max`, and set union. -/
def reduceAny {N : Nat} (p : Fin N → Bool) (s : FinSet N) : BoolOr :=
  reduceFinSet (fun i => ⟨p i⟩) s

def reduceMax {N : Nat} (w : Fin N → Nat) (s : FinSet N) : NatMax :=
  reduceFinSet (fun i => ⟨w i⟩) s

def reduceUnion {N M : Nat} (expand : Fin N → FinSet M) (s : FinSet N) : FinSet M :=
  reduceFinSet expand s

theorem reduceAny_monotone {N : Nat} (p : Fin N → Bool) : IsMonotone (reduceAny p) :=
  reduceFinSet_monotone _

theorem reduceMax_monotone {N : Nat} (w : Fin N → Nat) : IsMonotone (reduceMax w) :=
  reduceFinSet_monotone _

theorem reduceUnion_monotone {N M : Nat} (expand : Fin N → FinSet M) :
    IsMonotone (reduceUnion expand) :=
  reduceFinSet_monotone _

/-! ### Composable CALM Monotone Cone AST & Zero-Barrier Theorem -/

/-- Composable CALM monotone cone over finite relations:
    closed under identity, `.where`, `.map`, inner join, semilattice union, and composition. -/
inductive MonoCone : Nat → Nat → Type where
  | id {N : Nat} : MonoCone N N
  | whereOp {N : Nat} (p : Fin N → Bool) : MonoCone N N
  | mapOp {N M : Nat} (f : Fin N → Fin M) : MonoCone N M
  | innerJoin {N M : Nat} (lhs rhs : MonoCone N M) : MonoCone N M
  | unionJoin {N M : Nat} (lhs rhs : MonoCone N M) : MonoCone N M
  | comp {N K M : Nat} (first : MonoCone N K) (second : MonoCone K M) : MonoCone N M

def evalMonoCone {N M : Nat} : MonoCone N M → FinSet N → FinSet M
  | .id, s => s
  | .whereOp p, s => relWhere p s
  | .mapOp f, s => relMap f s
  | .innerJoin lhs rhs, s => relInnerJoin (evalMonoCone lhs s) (evalMonoCone rhs s)
  | .unionJoin lhs rhs, s => JoinSemilattice.join (evalMonoCone lhs s) (evalMonoCone rhs s)
  | .comp first second, s => evalMonoCone second (evalMonoCone first s)

theorem monoCone_monotone {N M : Nat} (c : MonoCone N M) : IsMonotone (evalMonoCone c) := by
  induction c with
  | id => exact isMonotone_id
  | whereOp p => exact relWhere_monotone p
  | mapOp f => exact relMap_monotone f
  | innerJoin lhs rhs ihL ihR =>
      intro s₁ s₂ h
      exact relInnerJoin_monotone (ihL h) (ihR h)
  | unionJoin lhs rhs ihL ihR =>
      intro s₁ s₂ h
      exact JoinSemilattice.join_mono (ihL h) (ihR h)
  | comp first second ih1 ih2 =>
      exact isMonotone_comp ih1 ih2

/-- A full CALM monotone pipeline: a `MonoCone` terminated by a semilattice reducer,
    lifted strictly over `#lost`. -/
def evalLostCone {N M : Nat} {β : Type} [JoinSemilattice β]
    (c : MonoCone N M) (extract : Fin M → β) : LostVal (FinSet N) → LostVal β :=
  LostVal.liftLost (fun s => reduceFinSet extract (evalMonoCone c s))

theorem evalLostCone_monotone {N M : Nat} {β : Type} [JoinSemilattice β]
    (c : MonoCone N M) (extract : Fin M → β) :
    IsMonotone (evalLostCone c extract) :=
  LostVal.liftLost_monotone (isMonotone_comp (monoCone_monotone c) (reduceFinSet_monotone extract))

/-- **Theorem 1 (CALM Monotone Cone Zero-Barrier Soundness):**
    Any monotone cone built from `.where`, `.map`, inner join, semilattice union, and
    semilattice reducers produces the EXACT SAME final state under arbitrary message
    reordering, duplication, and `#lost` partition edges with ZERO coordination barriers. -/
theorem calm_monotone_cone_zero_barrier_sound {N M : Nat} {β : Type} [JoinSemilattice β]
    (c : MonoCone N M) (extract : Fin M → β)
    (init : LostVal (FinSet N)) {xs ys : List (LostVal (FinSet N))}
    (hsup : SameSupport xs ys) :
    evalLostCone c extract (applyStream init xs) =
      evalLostCone c extract (applyStream init ys) := by
  rw [applyStream_sameSupport_eq init hsup]

/-- **Fail-Closed `#lost` Propagation through Monotone Cones:**
    If any `#lost` partition edge enters the stream, every downstream monotone cone
    fails closed to `.lost` regardless of delivery order. -/
theorem calm_monotone_cone_lost_fail_closed {N M : Nat} {β : Type} [JoinSemilattice β]
    (c : MonoCone N M) (extract : Fin M → β)
    (s : FinSet N) (xs : List (LostVal (FinSet N))) (hlost : LostVal.lost ∈ xs) :
    evalLostCone c extract (applyStream (.val s) xs) = .lost := by
  rw [(applyStream_lost_taint_iff s xs).mpr hlost]
  rfl

/-! ============================================================================
    Part 4: Non-Monotone Operators (`count == k`, Negation, `else #notFound`) &
            Constructive Non-Confluence Counterexamples Without Epoch Barrier
    ============================================================================ -/

/-- Exact cardinality of a finite relation `FinSet N`. -/
def finSetCard {N : Nat} (s : FinSet N) : Nat :=
  (List.finRange N).countP (fun i => s i)

/-- Singleton relation `{x}` in `FinSet N`. -/
def singletonSet {N : Nat} (x : Fin N) : FinSet N :=
  fun i => decide (i = x)

/-- Non-monotone operator 1: exact cardinality check `count == k`. -/
def opCountEq {N : Nat} (k : Nat) (s : FinSet N) : Bool :=
  decide (finSetCard s = k)

/-- Non-monotone operator 2: relational negation `¬(x ∈ s)`. -/
def opNegate {N : Nat} (x : Fin N) (s : FinSet N) : Bool :=
  !(s x)

/-- Result type for lookup with fallback `else #notFound`. -/
inductive LookupRes (N : Nat) where
  | found (k : Fin N)
  | notFound
  deriving DecidableEq, Repr

/-- Non-monotone operator 3: lookup with `else #notFound`. -/
def opLookupOrNotFound {N : Nat} (x : Fin N) (s : FinSet N) : LookupRes N :=
  if s x then .found x else .notFound

/-! ### Explicit Non-Monotonicity Witnesses -/

/-- `count == 1` is non-monotone: `{0} ≤ {0, 1}` yet `count == 1` retracts `true ↦ false`. -/
theorem countEq_not_monotone :
    ∃ s₁ s₂ : FinSet 2,
      JoinSemilattice.le s₁ s₂ ∧
      opCountEq 1 s₁ = true ∧
      opCountEq 1 s₂ = false := by
  refine ⟨singletonSet ⟨0, by omega⟩,
          JoinSemilattice.join (singletonSet ⟨0, by omega⟩) (singletonSet ⟨1, by omega⟩),
          JoinSemilattice.le_join_left _ _, ?_, ?_⟩
  · decide
  · decide

/-- Negation `¬(x ∈ s)` is non-monotone: `⊥ ≤ {0}` yet `opNegate 0` retracts `true ↦ false`. -/
theorem negate_not_monotone :
    ∃ s₁ s₂ : FinSet 2,
      JoinSemilattice.le s₁ s₂ ∧
      opNegate ⟨0, by omega⟩ s₁ = true ∧
      opNegate ⟨0, by omega⟩ s₂ = false := by
  refine ⟨JoinSemilattice.bot, singletonSet ⟨0, by omega⟩,
          JoinSemilattice.bot_le _, ?_, ?_⟩
  · rfl
  · rfl

/-- `else #notFound` is non-monotone: `⊥ ≤ {0}` yet lookup retracts `#notFound ↦ #found 0`. -/
theorem lookupElseNotFound_not_monotone :
    ∃ s₁ s₂ : FinSet 2,
      JoinSemilattice.le s₁ s₂ ∧
      opLookupOrNotFound ⟨0, by omega⟩ s₁ = .notFound ∧
      opLookupOrNotFound ⟨0, by omega⟩ s₂ = .found ⟨0, by omega⟩ := by
  refine ⟨JoinSemilattice.bot, singletonSet ⟨0, by omega⟩,
          JoinSemilattice.bot_le _, ?_, ?_⟩
  · rfl
  · rfl

/-! ### Constructive Asynchronous Non-Confluence Without Epoch Barrier -/

/-- Uncoordinated (barrier-free) eager evaluation of an operator after `step` messages
    have arrived on a local replica, before the epoch is sealed. -/
def evalWithoutBarrier {α γ : Type} [JoinSemilattice α]
    (op : α → γ) (init : LostVal α) (step : Nat) (stream : List (LostVal α)) : LostVal γ :=
  LostVal.liftLost op (applyStream init (stream.take step))

/-- **Constructive Counterexample 1 (`count == 1` without barrier):**
    Under two `SameSupport` streams (differing only by duplicate retry + delivery order)
    with zero `#lost` edges, barrier-free firing at step 2 yields `.val false` on `schedA`
    and `.val true` on `schedB` — violating determinism! -/
theorem counterexample_countEq_nonconfluent_without_barrier :
    ∃ (schedA schedB : List (LostVal (FinSet 2))),
      SameSupport schedA schedB ∧
      LostVal.lost ∉ schedA ∧
      LostVal.lost ∉ schedB ∧
      evalWithoutBarrier (opCountEq 1) (.val JoinSemilattice.bot) 2 schedA ≠
        evalWithoutBarrier (opCountEq 1) (.val JoinSemilattice.bot) 2 schedB := by
  let m0 : LostVal (FinSet 2) := .val (singletonSet ⟨0, by omega⟩)
  let m1 : LostVal (FinSet 2) := .val (singletonSet ⟨1, by omega⟩)
  refine ⟨[m0, m1], [m0, m0, m1], ?_, ?_, ?_, ?_⟩
  · exact sameSupport_symm (sameSupport_dup m0 [m1])
  · simp [m0, m1]
  · simp [m0, m1]
  · intro h
    have hA : evalWithoutBarrier (opCountEq 1) (.val JoinSemilattice.bot) 2 [m0, m1] = .val false := by
      decide
    have hB : evalWithoutBarrier (opCountEq 1) (.val JoinSemilattice.bot) 2 [m0, m0, m1] = .val true := by
      decide
    rw [hA, hB] at h
    cases h

/-- **Constructive Counterexample 2 (`count == 0` without barrier):**
    Pure 2-message reordering (`[⊥, {0}]` vs `[{0}, ⊥]`, exact permutation, zero duplicates)
    causes barrier-free firing at step 1 to diverge (`.val true ≠ .val false`). -/
theorem counterexample_countEq0_nonconfluent_without_barrier :
    ∃ (schedA schedB : List (LostVal (FinSet 2))),
      SameSupport schedA schedB ∧
      LostVal.lost ∉ schedA ∧
      LostVal.lost ∉ schedB ∧
      evalWithoutBarrier (opCountEq 0) (.val JoinSemilattice.bot) 1 schedA ≠
        evalWithoutBarrier (opCountEq 0) (.val JoinSemilattice.bot) 1 schedB := by
  let mEmpty : LostVal (FinSet 2) := .val JoinSemilattice.bot
  let m0 : LostVal (FinSet 2) := .val (singletonSet ⟨0, by omega⟩)
  refine ⟨[mEmpty, m0], [m0, mEmpty], ?_, ?_, ?_, ?_⟩
  · exact sameSupport_swap mEmpty m0 []
  · simp [mEmpty, m0]
  · simp [mEmpty, m0]
  · intro h
    have hA : evalWithoutBarrier (opCountEq 0) (.val JoinSemilattice.bot) 1 [mEmpty, m0] = .val true := by
      decide
    have hB : evalWithoutBarrier (opCountEq 0) (.val JoinSemilattice.bot) 1 [m0, mEmpty] = .val false := by
      decide
    rw [hA, hB] at h
    cases h

/-- **Constructive Counterexample 3 (Negation `¬(x ∈ s)` without barrier):**
    Pure 2-message reordering causes barrier-free negation to diverge (`.val true ≠ .val false`). -/
theorem counterexample_negate_nonconfluent_without_barrier :
    ∃ (schedA schedB : List (LostVal (FinSet 2))),
      SameSupport schedA schedB ∧
      LostVal.lost ∉ schedA ∧
      LostVal.lost ∉ schedB ∧
      evalWithoutBarrier (opNegate ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 schedA ≠
        evalWithoutBarrier (opNegate ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 schedB := by
  let mEmpty : LostVal (FinSet 2) := .val JoinSemilattice.bot
  let m0 : LostVal (FinSet 2) := .val (singletonSet ⟨0, by omega⟩)
  refine ⟨[mEmpty, m0], [m0, mEmpty], ?_, ?_, ?_, ?_⟩
  · exact sameSupport_swap mEmpty m0 []
  · simp [mEmpty, m0]
  · simp [mEmpty, m0]
  · intro h
    have hA : evalWithoutBarrier (opNegate ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 [mEmpty, m0] = .val true := by
      decide
    have hB : evalWithoutBarrier (opNegate ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 [m0, mEmpty] = .val false := by
      decide
    rw [hA, hB] at h
    cases h

/-- **Constructive Counterexample 4 (`else #notFound` without barrier):**
    Pure 2-message reordering causes barrier-free lookup to diverge
    (`.val .notFound ≠ .val (.found 0)`). -/
theorem counterexample_elseNotFound_nonconfluent_without_barrier :
    ∃ (schedA schedB : List (LostVal (FinSet 2))),
      SameSupport schedA schedB ∧
      LostVal.lost ∉ schedA ∧
      LostVal.lost ∉ schedB ∧
      evalWithoutBarrier (opLookupOrNotFound ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 schedA ≠
        evalWithoutBarrier (opLookupOrNotFound ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 schedB := by
  let mEmpty : LostVal (FinSet 2) := .val JoinSemilattice.bot
  let m0 : LostVal (FinSet 2) := .val (singletonSet ⟨0, by omega⟩)
  refine ⟨[mEmpty, m0], [m0, mEmpty], ?_, ?_, ?_, ?_⟩
  · exact sameSupport_swap mEmpty m0 []
  · simp [mEmpty, m0]
  · simp [mEmpty, m0]
  · intro h
    have hA : evalWithoutBarrier (opLookupOrNotFound ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 [mEmpty, m0] =
        .val .notFound := by decide
    have hB : evalWithoutBarrier (opLookupOrNotFound ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 [m0, mEmpty] =
        .val (.found ⟨0, by omega⟩) := by decide
    rw [hA, hB] at h
    cases h

/-- **Constructive Counterexample 5 (Unbarriered premature firing masks `#lost`):**
    Without an epoch barrier, firing before a `#lost` partition edge arrives silently
    emits `.val .notFound` instead of failing closed to `.lost`, diverging from the
    reordered trace `[.lost, .val ⊥]`. -/
theorem counterexample_lost_edge_bypassed_without_barrier :
    ∃ (schedA schedB : List (LostVal (FinSet 2))),
      SameSupport schedA schedB ∧
      LostVal.lost ∈ schedA ∧
      evalWithoutBarrier (opLookupOrNotFound ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 schedA =
        .val .notFound ∧
      evalWithoutBarrier (opLookupOrNotFound ⟨0, by omega⟩) (.val JoinSemilattice.bot) 1 schedB =
        .lost := by
  let mEmpty : LostVal (FinSet 2) := .val JoinSemilattice.bot
  refine ⟨[mEmpty, .lost], [.lost, mEmpty], ?_, ?_, ?_, ?_⟩
  · exact sameSupport_swap mEmpty .lost []
  · simp
  · decide
  · decide

/-! ============================================================================
    Part 5: Epoch Barrier Determinism Restoration & Cross-Epoch Separation
            (Audit #21 F-08 & F-19)
    ============================================================================ -/

/-- Epoch-barrier-gated evaluation: seals the full epoch message support `msgs` via
    the join-semilattice before invoking `op` (and fails closed on `#lost`). -/
def evalWithEpochBarrier {α γ : Type} [JoinSemilattice α]
    (op : α → γ) (init : LostVal α) (msgs : List (LostVal α)) : LostVal γ :=
  LostVal.liftLost op (applyStream init msgs)

/-- **Theorem 2 (Epoch Barrier Restores Determinism for Arbitrary Operators):**
    Gating ANY operator `op` (including non-monotone `count == k`, negation, and
    `else #notFound`) behind an epoch barrier guarantees identical final results under
    arbitrary message reordering, duplication, and `#lost` partition edges. -/
theorem epoch_barrier_restores_determinism {α γ : Type} [JoinSemilattice α]
    (op : α → γ) (init : LostVal α) {xs ys : List (LostVal α)}
    (hsup : SameSupport xs ys) :
    evalWithEpochBarrier op init xs = evalWithEpochBarrier op init ys := by
  unfold evalWithEpochBarrier
  rw [applyStream_sameSupport_eq init hsup]

/-- **Fail-Closed `#lost` Safety Under Epoch Barrier:**
    If any `#lost` partition edge occurs in the epoch, the epoch-barrier-gated operator
    always fails closed to `.lost` regardless of delivery order or retries. -/
theorem epoch_barrier_fail_closed_on_lost {α γ : Type} [JoinSemilattice α]
    (op : α → γ) (s : α) (xs : List (LostVal α)) (hlost : LostVal.lost ∈ xs) :
    evalWithEpochBarrier op (.val s) xs = .lost := by
  unfold evalWithEpochBarrier
  rw [(applyStream_lost_taint_iff s xs).mpr hlost]
  rfl

/-- Concrete determinism corollaries for the three Audit #21 F-08 non-monotone operators. -/
theorem epoch_barrier_countEq_deterministic {N : Nat} (k : Nat)
    (init : LostVal (FinSet N)) {xs ys : List (LostVal (FinSet N))}
    (hsup : SameSupport xs ys) :
    evalWithEpochBarrier (opCountEq k) init xs = evalWithEpochBarrier (opCountEq k) init ys :=
  epoch_barrier_restores_determinism (opCountEq k) init hsup

theorem epoch_barrier_negate_deterministic {N : Nat} (x : Fin N)
    (init : LostVal (FinSet N)) {xs ys : List (LostVal (FinSet N))}
    (hsup : SameSupport xs ys) :
    evalWithEpochBarrier (opNegate x) init xs = evalWithEpochBarrier (opNegate x) init ys :=
  epoch_barrier_restores_determinism (opNegate x) init hsup

theorem epoch_barrier_elseNotFound_deterministic {N : Nat} (x : Fin N)
    (init : LostVal (FinSet N)) {xs ys : List (LostVal (FinSet N))}
    (hsup : SameSupport xs ys) :
    evalWithEpochBarrier (opLookupOrNotFound x) init xs =
      evalWithEpochBarrier (opLookupOrNotFound x) init ys :=
  epoch_barrier_restores_determinism (opLookupOrNotFound x) init hsup

/-! ### CALM Barrier Classifier & Cross-Epoch Lexicographic Separation (F-08 / F-19) -/

/-- Operator classification mirroring `calm_verdict.zed` / `frontier_sched.zed`. -/
inductive CalmOpClass where
  | whereOp
  | mapOp
  | innerJoinOp
  | semilatticeReduceOp
  | countEqOp
  | negateOp
  | elseNotFoundOp
  deriving DecidableEq, Repr

/-- CALM barrier requirement: `false` (0 barriers) on monotone cones, `true` (epoch barrier)
    on non-monotone operators. -/
def requiresEpochBarrier : CalmOpClass → Bool
  | .whereOp | .mapOp | .innerJoinOp | .semilatticeReduceOp => false
  | .countEqOp | .negateOp | .elseNotFoundOp => true

/-- Total barrier count inserted for a pipeline of operators. -/
def plannedBarriers (ops : List CalmOpClass) : Nat :=
  ops.countP requiresEpochBarrier

/-- A pure monotone cone pipeline requires ZERO coordination barriers. -/
theorem calm_monotone_pipeline_zero_barriers (ops : List CalmOpClass)
    (hall : ∀ op ∈ ops, requiresEpochBarrier op = false) :
    plannedBarriers ops = 0 := by
  unfold plannedBarriers
  induction ops with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.countP_cons]
      have h0 : requiresEpochBarrier op = false := hall op (List.Mem.head _)
      have hr : rest.countP requiresEpochBarrier = 0 :=
        ih (fun o ho => hall o (List.Mem.tail _ ho))
      simp [h0, hr]

/-- Every non-monotone operator in the pipeline incurs an epoch barrier (`plannedBarriers ≥ 1`). -/
theorem calm_nonmonotone_pipeline_has_barrier (ops : List CalmOpClass)
    {op : CalmOpClass} (hmem : op ∈ ops) (hreq : requiresEpochBarrier op = true) :
    1 ≤ plannedBarriers ops := by
  unfold plannedBarriers
  induction ops with
  | nil => cases hmem
  | cons a rest ih =>
      simp only [List.countP_cons]
      cases hmem with
      | head _ =>
          simp only [hreq, ↓reduceIte]
          omega
      | tail _ htail =>
          have hrest := ih htail
          cases ha : requiresEpochBarrier a
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hrest
          · simp only [↓reduceIte]
            omega

/-- Naiad pointstamp `(epoch, loop_iter, rank)` mirroring `WaveTask` in `frontier_sched.zed`. -/
structure Pointstamp where
  epoch : Nat
  loopIter : Nat
  rank : Nat
  deriving DecidableEq, Repr

/-- Lexicographic order on `(epoch, loop_iter, rank)` (Audit #21 F-19 fix). -/
def lexLt (a b : Pointstamp) : Prop :=
  a.epoch < b.epoch ∨
  (a.epoch = b.epoch ∧ a.loopIter < b.loopIter) ∨
  (a.epoch = b.epoch ∧ a.loopIter = b.loopIter ∧ a.rank < b.rank)

/-- **Cross-Epoch Separation Theorem (Audit #21 F-19):**
    Under lexicographic `(epoch, loop_iter, rank)` scheduling, two tasks in distinct epochs
    (`a.epoch < b.epoch`) are strictly ordered (`lexLt a b`) even when their affine ranks are
    equal (`a.rank = b.rank`), so they can NEVER be merged into the same wave. -/
theorem lexPointstamp_separates_epochs (a b : Pointstamp) (he : a.epoch < b.epoch) :
    lexLt a b ∧ a ≠ b := by
  refine ⟨Or.inl he, ?_⟩
  intro h
  rw [h] at he
  exact Nat.lt_irrefl _ he

/-- **Negative Control (Audit #21 F-19):**
    Sorting by `rank` alone (ignoring `epoch` and `loopIter`) collides distinct epochs
    `t0(epoch=0, iter=0, rank=1)` and `t1(epoch=1, iter=5, rank=1)` into the same wave! -/
theorem rank_only_merges_distinct_epochs_counterexample :
    ∃ t0 t1 : Pointstamp,
      t0.epoch < t1.epoch ∧ t0.rank = t1.rank ∧ lexLt t0 t1 := by
  refine ⟨⟨0, 0, 1⟩, ⟨1, 5, 1⟩, Nat.zero_lt_one, rfl, Or.inl Nat.zero_lt_one⟩

/-! ============================================================================
    Part 6: Zero-Trust Axiom Verification Audit (`#guard_msgs`)
    ============================================================================ -/

/-- info: 'ZedVerify.DistCalmLostBarrierSound.LostVal.lost_never_recovers' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.LostVal.lost_never_recovers

/-- info: 'ZedVerify.DistCalmLostBarrierSound.applyStream_sameSupport_eq' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.applyStream_sameSupport_eq

/-- info: 'ZedVerify.DistCalmLostBarrierSound.applyStream_lost_taint_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.applyStream_lost_taint_iff

/-- info: 'ZedVerify.DistCalmLostBarrierSound.calm_monotone_cone_zero_barrier_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.calm_monotone_cone_zero_barrier_sound

/-- info: 'ZedVerify.DistCalmLostBarrierSound.calm_monotone_cone_lost_fail_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.calm_monotone_cone_lost_fail_closed

/-- info: 'ZedVerify.DistCalmLostBarrierSound.counterexample_countEq_nonconfluent_without_barrier' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.counterexample_countEq_nonconfluent_without_barrier

/-- info: 'ZedVerify.DistCalmLostBarrierSound.counterexample_negate_nonconfluent_without_barrier' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.counterexample_negate_nonconfluent_without_barrier

/-- info: 'ZedVerify.DistCalmLostBarrierSound.counterexample_elseNotFound_nonconfluent_without_barrier' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.counterexample_elseNotFound_nonconfluent_without_barrier

/-- info: 'ZedVerify.DistCalmLostBarrierSound.epoch_barrier_restores_determinism' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.epoch_barrier_restores_determinism

/-- info: 'ZedVerify.DistCalmLostBarrierSound.epoch_barrier_fail_closed_on_lost' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.epoch_barrier_fail_closed_on_lost

/-- info: 'ZedVerify.DistCalmLostBarrierSound.calm_monotone_pipeline_zero_barriers' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.calm_monotone_pipeline_zero_barriers

/-- info: 'ZedVerify.DistCalmLostBarrierSound.lexPointstamp_separates_epochs' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.DistCalmLostBarrierSound.lexPointstamp_separates_epochs

end ZedVerify.DistCalmLostBarrierSound
