/-
  Stage1MonotoneFixLatticeTermSound.lean
  Stage1 Monotone Join-Semilattice `fix` Loop Termination & Confluence Soundness.
  Self-contained, zero-trust Lean 4.36 formalization (pure core + `Init`, zero imports).
-/

namespace Stage1MonotoneFixLatticeTermSound

/-! ## Section 1: Finite-Height Join-Semilattices -/

/-- A finite-height join-semilattice `(L, <=, join, bot, rank, height)` whose
    strictly ascending rank is bounded above by `height`. -/
structure FinHeightJoinSemilattice (α : Type) where
  le          : α → α → Prop
  join        : α → α → α
  bot         : α
  rank        : α → Nat
  height      : Nat
  le_refl     : ∀ a, le a a
  le_trans    : ∀ a b c, le a b → le b c → le a c
  le_antisym  : ∀ a b, le a b → le b a → a = b
  bot_le      : ∀ a, le bot a
  le_join_l   : ∀ a b, le a (join a b)
  le_join_r   : ∀ a b, le b (join a b)
  join_lub    : ∀ a b c, le a c → le b c → le (join a b) c
  rank_mono   : ∀ a b, le a b → rank a ≤ rank b
  rank_strict : ∀ a b, le a b → a ≠ b → rank a < rank b
  rank_bound  : ∀ a, rank a ≤ height

theorem join_comm {α : Type} (L : FinHeightJoinSemilattice α) (a b : α) :
    L.join a b = L.join b a :=
  L.le_antisym _ _
    (L.join_lub a b _ (L.le_join_r b a) (L.le_join_l b a))
    (L.join_lub b a _ (L.le_join_r a b) (L.le_join_l a b))

theorem join_assoc {α : Type} (L : FinHeightJoinSemilattice α) (a b c : α) :
    L.join (L.join a b) c = L.join a (L.join b c) := by
  apply L.le_antisym
  · exact L.join_lub _ _ _
      (L.join_lub _ _ _ (L.le_join_l a _) (L.le_trans b _ _ (L.le_join_l b c) (L.le_join_r a _)))
      (L.le_trans c _ _ (L.le_join_r b c) (L.le_join_r a _))
  · exact L.join_lub _ _ _
      (L.le_trans a _ _ (L.le_join_l a b) (L.le_join_l _ c))
      (L.join_lub _ _ _ (L.le_trans b _ _ (L.le_join_r a b) (L.le_join_l _ c)) (L.le_join_r _ c))

theorem join_idem {α : Type} (L : FinHeightJoinSemilattice α) (a : α) :
    L.join a a = a :=
  L.le_antisym _ _ (L.join_lub a a a (L.le_refl a) (L.le_refl a)) (L.le_join_l a a)

theorem join_bot_left {α : Type} (L : FinHeightJoinSemilattice α) (a : α) :
    L.join L.bot a = a :=
  L.le_antisym _ _ (L.join_lub L.bot a a (L.bot_le a) (L.le_refl a)) (L.le_join_r L.bot a)

theorem join_bot_right {α : Type} (L : FinHeightJoinSemilattice α) (a : α) :
    L.join a L.bot = a := by
  rw [join_comm, join_bot_left]

theorem le_iff_join_eq_right {α : Type} (L : FinHeightJoinSemilattice α) (a b : α) :
    L.le a b ↔ L.join a b = b := by
  constructor
  · intro hab; exact L.le_antisym _ _ (L.join_lub a b b hab (L.le_refl b)) (L.le_join_r a b)
  · intro hEq; rw [← hEq]; exact L.le_join_l a b

theorem join_mono {α : Type} (L : FinHeightJoinSemilattice α) {a₁ a₂ b₁ b₂ : α}
    (ha : L.le a₁ a₂) (hb : L.le b₁ b₂) :
    L.le (L.join a₁ b₁) (L.join a₂ b₂) :=
  L.join_lub _ _ _ (L.le_trans _ _ _ ha (L.le_join_l a₂ b₂)) (L.le_trans _ _ _ hb (L.le_join_r a₂ b₂))

theorem eq_of_le_of_rank_eq {α : Type} (L : FinHeightJoinSemilattice α) {a b : α}
    (hle : L.le a b) (hr : L.rank a = L.rank b) : a = b := by
  by_cases h : a = b
  · exact h
  · have hlt := L.rank_strict a b hle h; omega

/-! ## Section 2: Monotone Functions, Kleene Chains, and Tarski/Kleene Least Fixpoint -/

def Monotone {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) : Prop :=
  ∀ a b, L.le a b → L.le (f a) (f b)

def Inflationary {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) : Prop :=
  ∀ a, L.le a (f a)

def IsPreFixpoint {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) (x : α) : Prop :=
  L.le (f x) x

def IsPostFixpoint {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) (x : α) : Prop :=
  L.le x (f x)

def IsFixpoint {α : Type} (f : α → α) (x : α) : Prop :=
  f x = x

def IsLeastFixpoint {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) (x : α) : Prop :=
  IsFixpoint f x ∧ ∀ y, IsFixpoint f y → L.le x y

def IsLeastPreFixpoint {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) (x : α) : Prop :=
  IsPreFixpoint L f x ∧ ∀ y, IsPreFixpoint L f y → L.le x y

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

def kleene {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) (n : Nat) : α :=
  iter f n L.bot

def kleeneLfp {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) : α :=
  kleene L f L.height

theorem iter_succ_inner {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change f (iter f (k + 1) x) = f (iter f k (f x))
    rw [ih]

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction m with
  | zero => simp [iter]
  | succ k ih => rw [Nat.succ_add]; simp [iter, ih]

theorem iter_mono {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) (n : Nat) {x y : α} (hxy : L.le x y) :
    L.le (iter f n x) (iter f n y) := by
  induction n with
  | zero => exact hxy
  | succ k ih => exact hf _ _ ih

theorem iter_of_fixpoint {α : Type} {f : α → α} {x : α} (hfix : f x = x) (n : Nat) :
    iter f n x = x := by
  induction n with
  | zero => rfl
  | succ k ih => simp [iter, ih, hfix]

theorem kleene_chain_step {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) (n : Nat) :
    L.le (kleene L f n) (kleene L f (n + 1)) := by
  unfold kleene
  induction n with
  | zero => exact L.bot_le (f L.bot)
  | succ k ih => exact hf _ _ ih

theorem kleene_chain_mono {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) {m n : Nat} (hmn : m ≤ n) :
    L.le (kleene L f m) (kleene L f n) := by
  induction hmn with
  | refl => exact L.le_refl _
  | @step k _ ih => exact L.le_trans _ _ _ ih (kleene_chain_step L hf k)

theorem kleene_stabilizes_once_fixed {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    {k : Nat} (hfix : f (kleene L f k) = kleene L f k) {n : Nat} (hkn : k ≤ n) :
    kleene L f n = kleene L f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  unfold kleene at hfix ⊢
  rw [Nat.add_comm, iter_add]
  exact iter_of_fixpoint hfix d

theorem kleene_rank_growth {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) (n : Nat)
    (hstrict : ∀ i, i < n → kleene L f i ≠ kleene L f (i + 1)) :
    L.rank L.bot + n ≤ L.rank (kleene L f n) := by
  induction n with
  | zero => simp [kleene, iter]
  | succ k ih =>
    have ih' := ih (fun i hi => hstrict i (Nat.lt_succ_of_lt hi))
    have hlt := L.rank_strict _ _ (kleene_chain_step L hf k) (hstrict k (Nat.lt_succ_self k))
    omega

/-- Termination in `<= height` steps: every monotone update reaches a fixpoint within `L.height`. -/
theorem kleene_terminates_within_height {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) :
    ∃ k, k ≤ L.height ∧ IsFixpoint f (kleene L f k) := by
  by_cases h : ∃ k, k ≤ L.height ∧ kleene L f k = kleene L f (k + 1)
  · obtain ⟨k, hkh, heq⟩ := h
    exact ⟨k, hkh, heq.symm⟩
  · exfalso
    have hstrict : ∀ i, i < L.height + 1 → kleene L f i ≠ kleene L f (i + 1) :=
      fun i hi heq => h ⟨i, Nat.lt_succ_iff.mp hi, heq⟩
    have hgrow := kleene_rank_growth L hf (L.height + 1) hstrict
    have hbound := L.rank_bound (kleene L f (L.height + 1))
    omega

theorem kleene_height_is_fixpoint {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) :
    IsFixpoint f (kleeneLfp L f) := by
  obtain ⟨k, hkh, hfix⟩ := kleene_terminates_within_height L hf
  unfold kleeneLfp IsFixpoint
  rw [kleene_stabilizes_once_fixed L hfix hkh]
  exact hfix

theorem kleene_beyond_height_stable {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) {n : Nat} (hn : L.height ≤ n) :
    kleene L f n = kleeneLfp L f :=
  kleene_stabilizes_once_fixed L (kleene_height_is_fixpoint L hf) hn

theorem kleene_le_every_prefixpoint {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) {y : α} (hy : IsPreFixpoint L f y) (n : Nat) :
    L.le (kleene L f n) y := by
  unfold kleene
  induction n with
  | zero => exact L.bot_le y
  | succ k ih => exact L.le_trans _ (f y) y (hf _ _ ih) hy

/-- Tarski/Kleene Least Pre-Fixpoint Theorem for finite-height join-semilattices. -/
theorem kleene_tarski_least_prefixpoint {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) :
    IsLeastPreFixpoint L f (kleeneLfp L f) := by
  refine ⟨?_, fun y hy => kleene_le_every_prefixpoint L hf hy L.height⟩
  unfold IsPreFixpoint
  rw [kleene_height_is_fixpoint L hf]
  exact L.le_refl _

/-- Tarski/Kleene Least Fixpoint Theorem for finite-height join-semilattices. -/
theorem kleene_tarski_least_fixpoint {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) :
    IsLeastFixpoint L f (kleeneLfp L f) := by
  refine ⟨kleene_height_is_fixpoint L hf, fun y hy => ?_⟩
  have hpre : IsPreFixpoint L f y := by unfold IsPreFixpoint; rw [hy]; exact L.le_refl y
  exact kleene_le_every_prefixpoint L hf hpre L.height

theorem least_fixpoint_unique {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α} {x y : α}
    (hx : IsLeastFixpoint L f x) (hy : IsLeastFixpoint L f y) : x = y :=
  L.le_antisym x y (hx.2 y hy.1) (hy.2 x hx.1)

theorem kleeneLfp_mono_fn {α : Type} (L : FinHeightJoinSemilattice α) {f g : α → α}
    (hf : Monotone L f) (hg : Monotone L g) (hfg : ∀ x, L.le (f x) (g x)) :
    L.le (kleeneLfp L f) (kleeneLfp L g) := by
  have hpre : IsPreFixpoint L f (kleeneLfp L g) := by
    unfold IsPreFixpoint
    exact L.le_trans _ (g (kleeneLfp L g)) _ (hfg _)
      (by rw [kleene_height_is_fixpoint L hg]; exact L.le_refl _)
  exact (kleene_tarski_least_prefixpoint L hf).2 _ hpre

/-! ## Section 3: Stage1 `fix` Loop Driver & Inflationary Join Wrapper -/

/-- Inflationary join-wrapper `x ↦ x ⊔ f x` used by Stage1 dataflow passes. -/
def joinUpdate {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) (x : α) : α :=
  L.join x (f x)

theorem joinUpdate_inflationary {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) :
    Inflationary L (joinUpdate L f) :=
  fun a => L.le_join_l a (f a)

theorem joinUpdate_monotone {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) :
    Monotone L (joinUpdate L f) :=
  fun _ _ hab => join_mono L hab (hf _ _ hab)

theorem joinUpdate_prefixpoint_iff {α : Type} (L : FinHeightJoinSemilattice α) (f : α → α) (x : α) :
    IsPreFixpoint L (joinUpdate L f) x ↔ IsPreFixpoint L f x := by
  unfold IsPreFixpoint joinUpdate
  exact ⟨fun h => L.le_trans _ _ _ (L.le_join_r x (f x)) h,
         fun h => L.join_lub x (f x) x (L.le_refl x) h⟩

theorem joinUpdate_fixpoint_iff_prefixpoint {α : Type} (L : FinHeightJoinSemilattice α)
    (f : α → α) (x : α) :
    IsFixpoint (joinUpdate L f) x ↔ IsPreFixpoint L f x := by
  unfold IsFixpoint joinUpdate IsPreFixpoint
  constructor
  · intro h; have hle := L.le_join_r x (f x); rw [h] at hle; exact hle
  · intro h; exact L.le_antisym _ _ (L.join_lub x (f x) x (L.le_refl x) h) (L.le_join_l x (f x))

theorem joinUpdate_same_lfp {α : Type} (L : FinHeightJoinSemilattice α) {f : α → α}
    (hf : Monotone L f) :
    kleeneLfp L (joinUpdate L f) = kleeneLfp L f := by
  have h1 := kleene_tarski_least_prefixpoint L (joinUpdate_monotone L hf)
  have h2 := kleene_tarski_least_prefixpoint L hf
  exact L.le_antisym _ _
    (h1.2 _ ((joinUpdate_prefixpoint_iff L f _).mpr h2.1))
    (h2.2 _ ((joinUpdate_prefixpoint_iff L f _).mp h1.1))

/-- Fuel-bounded Stage1 `fix` loop with early fixed-point exit. -/
def stage1FixLoop {α : Type} [DecidableEq α] (f : α → α) : Nat → α → α
  | 0, curr => curr
  | fuel + 1, curr =>
    let next := f curr
    if next = curr then curr else stage1FixLoop f fuel next

/-- Number of strict steps executed by `stage1FixLoop` before stopping. -/
def stage1FixSteps {α : Type} [DecidableEq α] (f : α → α) : Nat → α → Nat
  | 0, _ => 0
  | fuel + 1, curr =>
    let next := f curr
    if next = curr then 0 else 1 + stage1FixSteps f fuel next

theorem stage1FixLoop_eq_iter_of_fixed {α : Type} [DecidableEq α] (f : α → α) :
    ∀ (fuel k : Nat) (x : α), k ≤ fuel → f (iter f k x) = iter f k x →
      stage1FixLoop f fuel x = iter f k x
  | 0, k, x, hk, _ => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; rfl
  | fuel + 1, k, x, hk, hfix => by
    unfold stage1FixLoop; dsimp only
    by_cases heq : f x = x
    · simp only [heq, ↓reduceIte]; exact (iter_of_fixpoint heq k).symm
    · simp only [heq, ↓reduceIte]
      cases k with
      | zero => exact False.elim (heq hfix)
      | succ k' =>
        rw [iter_succ_inner] at hfix ⊢
        exact stage1FixLoop_eq_iter_of_fixed f fuel k' (f x) (Nat.le_of_succ_le_succ hk) hfix

theorem stage1FixSteps_le_fuel {α : Type} [DecidableEq α] (f : α → α) :
    ∀ (fuel : Nat) (x : α), stage1FixSteps f fuel x ≤ fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, x => by
    unfold stage1FixSteps; dsimp only
    by_cases heq : f x = x
    · simp only [heq, ↓reduceIte]; exact Nat.zero_le _
    · simp only [heq, ↓reduceIte]; have ih := stage1FixSteps_le_fuel f fuel (f x); omega

theorem stage1FixLoop_eq_iter_steps {α : Type} [DecidableEq α] (f : α → α) :
    ∀ (fuel : Nat) (x : α), stage1FixLoop f fuel x = iter f (stage1FixSteps f fuel x) x
  | 0, _ => rfl
  | fuel + 1, x => by
    unfold stage1FixLoop stage1FixSteps; dsimp only
    by_cases heq : f x = x
    · simp only [heq, ↓reduceIte]; rfl
    · simp only [heq, ↓reduceIte]
      rw [stage1FixLoop_eq_iter_steps f fuel (f x), Nat.add_comm, iter_succ_inner]

theorem stage1FixLoop_from_bot_eq_lfp {α : Type} [DecidableEq α]
    (L : FinHeightJoinSemilattice α) {f : α → α} (hf : Monotone L f)
    {fuel : Nat} (hfuel : L.height ≤ fuel) :
    stage1FixLoop f fuel L.bot = kleeneLfp L f :=
  stage1FixLoop_eq_iter_of_fixed f fuel L.height L.bot hfuel (kleene_height_is_fixpoint L hf)

theorem stage1FixLoop_terminates_at_fixpoint {α : Type} [DecidableEq α]
    (L : FinHeightJoinSemilattice α) {f : α → α} (hf : Monotone L f)
    {fuel : Nat} (hfuel : L.height ≤ fuel) :
    IsFixpoint f (stage1FixLoop f fuel L.bot) := by
  rw [stage1FixLoop_from_bot_eq_lfp L hf hfuel]
  exact kleene_height_is_fixpoint L hf

theorem stage1FixLoop_le_prefixpoint {α : Type} [DecidableEq α]
    (L : FinHeightJoinSemilattice α) {f : α → α} (hf : Monotone L f)
    {y : α} (hy : IsPreFixpoint L f y) (fuel : Nat) :
    L.le (stage1FixLoop f fuel L.bot) y := by
  rw [stage1FixLoop_eq_iter_steps]
  exact kleene_le_every_prefixpoint L hf hy (stage1FixSteps f fuel L.bot)

theorem stage1FixSteps_exact_termination {α : Type} [DecidableEq α]
    (L : FinHeightJoinSemilattice α) {f : α → α} (hf : Monotone L f) :
    stage1FixSteps f L.height L.bot ≤ L.height ∧
      kleene L f (stage1FixSteps f L.height L.bot) = kleeneLfp L f := by
  refine ⟨stage1FixSteps_le_fuel f L.height L.bot, ?_⟩
  unfold kleene
  rw [← stage1FixLoop_eq_iter_steps]
  exact stage1FixLoop_from_bot_eq_lfp L hf (Nat.le_refl L.height)

/-! ## Section 4: Finite Product Lattice & Component-Wise Monotone Systems -/

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => g ⟨n, Nat.lt_succ_self n⟩ + sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem sumFin_le_sumFin : ∀ (n : Nat) (g₁ g₂ : Fin n → Nat),
    (∀ i, g₁ i ≤ g₂ i) → sumFin n g₁ ≤ sumFin n g₂
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, g₁, g₂, hle => by
    unfold sumFin
    have hhead := hle ⟨n, Nat.lt_succ_self n⟩
    have htail := sumFin_le_sumFin n
      (fun i => g₁ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g₂ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    omega

theorem sumFin_lt_of_le_of_exists_lt : ∀ (n : Nat) (g₁ g₂ : Fin n → Nat),
    (∀ i, g₁ i ≤ g₂ i) → (∃ j, g₁ j < g₂ j) → sumFin n g₁ < sumFin n g₂
  | 0, _, _, _, ⟨j, _⟩ => Fin.elim0 j
  | n + 1, g₁, g₂, hle, ⟨j, hj⟩ => by
    unfold sumFin
    have hhead_le := hle ⟨n, Nat.lt_succ_self n⟩
    have htail_le := sumFin_le_sumFin n
      (fun i => g₁ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g₂ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    by_cases hjn : j.val = n
    · have hjEq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
      subst hjEq; omega
    · have hjlt : j.val < n := by have := j.isLt; omega
      have htail_lt := sumFin_lt_of_le_of_exists_lt n
        (fun i => g₁ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => g₂ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨⟨j.val, hjlt⟩, hj⟩
      omega

theorem sumFin_le_mul_bound : ∀ (n h : Nat) (g : Fin n → Nat),
    (∀ i, g i ≤ h) → sumFin n g ≤ n * h
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, h, g, hb => by
    unfold sumFin
    have hhead := hb ⟨n, Nat.lt_succ_self n⟩
    have htail := sumFin_le_mul_bound n h
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hb ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [Nat.succ_mul]; omega

/-- Pointwise `n`-fold product lattice `(Fin n → α)` of height `n * L.height`. -/
def prodLattice {α : Type} (L : FinHeightJoinSemilattice α) (n : Nat) :
    FinHeightJoinSemilattice (Fin n → α) where
  le s₁ s₂ := ∀ i, L.le (s₁ i) (s₂ i)
  join s₁ s₂ := fun i => L.join (s₁ i) (s₂ i)
  bot := fun _ => L.bot
  rank s := sumFin n (fun i => L.rank (s i))
  height := n * L.height
  le_refl s := fun i => L.le_refl (s i)
  le_trans _ _ _ h12 h23 := fun i => L.le_trans _ _ _ (h12 i) (h23 i)
  le_antisym _ _ h12 h21 := funext fun i => L.le_antisym _ _ (h12 i) (h21 i)
  bot_le s := fun i => L.bot_le (s i)
  le_join_l s₁ s₂ := fun i => L.le_join_l (s₁ i) (s₂ i)
  le_join_r s₁ s₂ := fun i => L.le_join_r (s₁ i) (s₂ i)
  join_lub _ _ _ hac hbc := fun i => L.join_lub _ _ _ (hac i) (hbc i)
  rank_mono _ _ hle := sumFin_le_sumFin n _ _ (fun i => L.rank_mono _ _ (hle i))
  rank_strict s₁ s₂ hle hneq := by
    apply sumFin_lt_of_le_of_exists_lt n _ _ (fun i => L.rank_mono _ _ (hle i))
    by_cases hex : ∃ j, s₁ j ≠ s₂ j
    · obtain ⟨j, hj⟩ := hex; exact ⟨j, L.rank_strict _ _ (hle j) hj⟩
    · exfalso; apply hneq; funext i
      by_cases hi : s₁ i = s₂ i
      · exact hi
      · exact False.elim (hex ⟨i, hi⟩)
  rank_bound s := sumFin_le_mul_bound n L.height _ (fun i => L.rank_bound (s i))

abbrev TransferSystem (α : Type) (n : Nat) := Fin n → (Fin n → α) → α

def SysMonotone {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    (F : TransferSystem α n) : Prop :=
  ∀ i s₁ s₂, (prodLattice L n).le s₁ s₂ → L.le (F i s₁) (F i s₂)

def syncStep {α : Type} {n : Nat} (F : TransferSystem α n) (s : Fin n → α) : Fin n → α :=
  fun i => F i s

def updateNode {α : Type} {n : Nat} (F : TransferSystem α n) (i : Fin n)
    (s : Fin n → α) : Fin n → α :=
  fun j => if j = i then F i s else s j

def runSchedule {α : Type} {n : Nat} (F : TransferSystem α n) :
    List (Fin n) → (Fin n → α) → (Fin n → α)
  | [], s => s
  | i :: rest, s => runSchedule F rest (updateNode F i s)

def runWavefronts {α : Type} {n : Nat} (F : TransferSystem α n) :
    List (List (Fin n)) → (Fin n → α) → (Fin n → α)
  | [], s => s
  | wf :: rest, s => runWavefronts F rest (runSchedule F wf s)

def IsCoveringWavefront {n : Nat} (wf : List (Fin n)) : Prop :=
  ∀ i : Fin n, i ∈ wf

theorem syncStep_monotone {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) :
    Monotone (prodLattice L n) (syncStep F) :=
  fun _ _ hle i => hF i _ _ hle

theorem bot_is_postfixpoint {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    (F : TransferSystem α n) :
    IsPostFixpoint (prodLattice L n) (syncStep F) (prodLattice L n).bot :=
  (prodLattice L n).bot_le _

theorem updateNode_ascending {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} {s : Fin n → α}
    (hpost : IsPostFixpoint (prodLattice L n) (syncStep F) s) (i : Fin n) :
    (prodLattice L n).le s (updateNode F i s) := by
  intro j; unfold updateNode
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte]; exact hpost j
  · simp only [hj, ↓reduceIte]; exact L.le_refl (s j)

theorem updateNode_preserves_postfix {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) {s : Fin n → α}
    (hpost : IsPostFixpoint (prodLattice L n) (syncStep F) s) (i : Fin n) :
    IsPostFixpoint (prodLattice L n) (syncStep F) (updateNode F i s) := by
  have hasc := updateNode_ascending L hpost i
  intro j; unfold syncStep updateNode
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte]; exact hF j s (updateNode F j s) hasc
  · simp only [hj, ↓reduceIte]
    exact L.le_trans (s j) (F j s) (F j (updateNode F i s)) (hpost j) (hF j s _ hasc)

theorem updateNode_preserves_le_prefix {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) {s y : Fin n → α}
    (hy : IsPreFixpoint (prodLattice L n) (syncStep F) y)
    (hsy : (prodLattice L n).le s y) (i : Fin n) :
    (prodLattice L n).le (updateNode F i s) y := by
  intro j; unfold updateNode
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte]
    exact L.le_trans (F j s) (F j y) (y j) (hF j s y hsy) (hy j)
  · simp only [hj, ↓reduceIte]; exact hsy j

theorem runSchedule_append {α : Type} {n : Nat} (F : TransferSystem α n)
    (sched₁ sched₂ : List (Fin n)) (s : Fin n → α) :
    runSchedule F (sched₁ ++ sched₂) s = runSchedule F sched₂ (runSchedule F sched₁ s) := by
  induction sched₁ generalizing s with
  | nil => rfl
  | cons i rest ih => simp [runSchedule, ih]

theorem runWavefronts_eq_runSchedule_flatten {α : Type} {n : Nat} (F : TransferSystem α n)
    (wfs : List (List (Fin n))) (s : Fin n → α) :
    runWavefronts F wfs s = runSchedule F wfs.flatten s := by
  induction wfs generalizing s with
  | nil => rfl
  | cons wf rest ih => simp [runWavefronts, List.flatten, runSchedule_append, ih]

theorem runSchedule_preserves_postfix {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) :
    ∀ (sched : List (Fin n)) (s : Fin n → α),
      IsPostFixpoint (prodLattice L n) (syncStep F) s →
      IsPostFixpoint (prodLattice L n) (syncStep F) (runSchedule F sched s)
  | [], _, hpost => hpost
  | i :: rest, s, hpost =>
    runSchedule_preserves_postfix L hF rest (updateNode F i s)
      (updateNode_preserves_postfix L hF hpost i)

theorem runSchedule_ascending {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) :
    ∀ (sched : List (Fin n)) (s : Fin n → α),
      IsPostFixpoint (prodLattice L n) (syncStep F) s →
      (prodLattice L n).le s (runSchedule F sched s)
  | [], s, _ => (prodLattice L n).le_refl s
  | i :: rest, s, hpost =>
    (prodLattice L n).le_trans s (updateNode F i s) _
      (updateNode_ascending L hpost i)
      (runSchedule_ascending L hF rest _ (updateNode_preserves_postfix L hF hpost i))

theorem runSchedule_preserves_le_prefix {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) {y : Fin n → α}
    (hy : IsPreFixpoint (prodLattice L n) (syncStep F) y) :
    ∀ (sched : List (Fin n)) (s : Fin n → α),
      (prodLattice L n).le s y →
      (prodLattice L n).le (runSchedule F sched s) y
  | [], _, hsy => hsy
  | i :: rest, s, hsy =>
    runSchedule_preserves_le_prefix L hF hy rest (updateNode F i s)
      (updateNode_preserves_le_prefix L hF hy hsy i)

theorem runSchedule_from_bot_le_lfp {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) (sched : List (Fin n)) :
    (prodLattice L n).le
      (runSchedule F sched (prodLattice L n).bot)
      (kleeneLfp (prodLattice L n) (syncStep F)) := by
  have hlfp := kleene_tarski_least_prefixpoint (prodLattice L n) (syncStep_monotone L hF)
  exact runSchedule_preserves_le_prefix L hF hlfp.1 sched _ ((prodLattice L n).bot_le _)

theorem updateNode_mono_state {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) (i : Fin n) {s₁ s₂ : Fin n → α}
    (h12 : (prodLattice L n).le s₁ s₂) :
    (prodLattice L n).le (updateNode F i s₁) (updateNode F i s₂) := by
  intro j; unfold updateNode
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte]; exact hF j s₁ s₂ h12
  · simp only [hj, ↓reduceIte]; exact h12 j

theorem runSchedule_mono_state {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) (sched : List (Fin n))
    {s₁ s₂ : Fin n → α} (h12 : (prodLattice L n).le s₁ s₂) :
    (prodLattice L n).le (runSchedule F sched s₁) (runSchedule F sched s₂) := by
  induction sched generalizing s₁ s₂ with
  | nil => exact h12
  | cons i rest ih => exact ih (updateNode_mono_state L hF i h12)

/-! ## Section 5: Schedule-Independent Chaotic & Wavefront Confluence -/

/-- Any chaotic schedule from `bot` that reaches a fixpoint must equal the unique least fixpoint. -/
theorem chaotic_fixpoint_confluence {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) (sched : List (Fin n))
    (hfix : IsFixpoint (syncStep F) (runSchedule F sched (prodLattice L n).bot)) :
    runSchedule F sched (prodLattice L n).bot = kleeneLfp (prodLattice L n) (syncStep F) :=
  (prodLattice L n).le_antisym _ _
    (runSchedule_from_bot_le_lfp L hF sched)
    ((kleene_tarski_least_fixpoint (prodLattice L n) (syncStep_monotone L hF)).2 _ hfix)

/-- Wavefront Progress Lemma: on any post-fixpoint `s`, a single covering wavefront sweep
    in ANY order advances at least as far as a synchronous step `syncStep F s`. -/
theorem covering_wavefront_ge_syncStep {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) {wf : List (Fin n)}
    (hcov : IsCoveringWavefront wf) {s : Fin n → α}
    (hpost : IsPostFixpoint (prodLattice L n) (syncStep F) s) :
    (prodLattice L n).le (syncStep F s) (runSchedule F wf s) := by
  intro i
  obtain ⟨wf₁, wf₂, hwf⟩ := List.append_of_mem (hcov i)
  rw [hwf, runSchedule_append]
  let s₁ := runSchedule F wf₁ s
  have hs₁_ge := runSchedule_ascending L hF wf₁ s hpost
  have hs₁_post := runSchedule_preserves_postfix L hF wf₁ s hpost
  let s₂ := updateNode F i s₁
  have hs₂_i : s₂ i = F i s₁ := by unfold s₂ updateNode; simp only [↓reduceIte]
  have hrest_ge := runSchedule_ascending L hF wf₂ s₂ (updateNode_preserves_postfix L hF hs₁_post i)
  change L.le (F i s) (runSchedule F wf₂ s₂ i)
  exact L.le_trans (F i s) (F i s₁) _ (hF i s s₁ hs₁_ge) (by rw [← hs₂_i]; exact hrest_ge i)

/-- Multi-wavefront lower bound: `k` arbitrary covering wavefronts advance at least as far
    as `k` synchronous iterations `iter (syncStep F) k s`. -/
theorem runWavefronts_ge_iter_syncStep {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F) :
    ∀ (wfs : List (List (Fin n))) (s : Fin n → α),
      (∀ wf, wf ∈ wfs → IsCoveringWavefront wf) →
      IsPostFixpoint (prodLattice L n) (syncStep F) s →
      (prodLattice L n).le (iter (syncStep F) wfs.length s) (runWavefronts F wfs s)
  | [], s, _, _ => (prodLattice L n).le_refl s
  | wf :: rest, s, hcovs, hpost => by
    have h1 := covering_wavefront_ge_syncStep L hF (hcovs wf (List.Mem.head rest)) hpost
    have hpost₁ := runSchedule_preserves_postfix L hF wf s hpost
    have h2 := runWavefronts_ge_iter_syncStep L hF rest (runSchedule F wf s)
      (fun w hw => hcovs w (List.Mem.tail wf hw)) hpost₁
    have hmono := iter_mono (prodLattice L n) (syncStep_monotone L hF) rest.length h1
    simp only [List.length_cons, runWavefronts]
    rw [iter_succ_inner]
    exact (prodLattice L n).le_trans _ _ _ hmono h2

/-- Wavefront Termination & Confluence: any sequence of `>= n * L.height` covering wavefronts
    (with arbitrary per-sweep node orderings) from `bot` equals the unique least fixpoint. -/
theorem wavefront_confluence_eq_lfp {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F)
    (wfs : List (List (Fin n)))
    (hcovs : ∀ wf, wf ∈ wfs → IsCoveringWavefront wf)
    (hlen : n * L.height ≤ wfs.length) :
    runWavefronts F wfs (prodLattice L n).bot = kleeneLfp (prodLattice L n) (syncStep F) := by
  apply (prodLattice L n).le_antisym
  · rw [runWavefronts_eq_runSchedule_flatten]
    exact runSchedule_from_bot_le_lfp L hF wfs.flatten
  · have hge := runWavefronts_ge_iter_syncStep L hF wfs (prodLattice L n).bot
      hcovs (bot_is_postfixpoint L F)
    have hstab := kleene_beyond_height_stable (prodLattice L n) (syncStep_monotone L hF) hlen
    rw [← hstab]; exact hge

/-- Schedule Independence: any two sequences of `>= n * L.height` covering wavefronts
    yield the exact same final lattice state. -/
theorem wavefront_schedule_independence {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F)
    (wfs₁ wfs₂ : List (List (Fin n)))
    (hcov₁ : ∀ wf, wf ∈ wfs₁ → IsCoveringWavefront wf)
    (hcov₂ : ∀ wf, wf ∈ wfs₂ → IsCoveringWavefront wf)
    (hlen₁ : n * L.height ≤ wfs₁.length)
    (hlen₂ : n * L.height ≤ wfs₂.length) :
    runWavefronts F wfs₁ (prodLattice L n).bot =
      runWavefronts F wfs₂ (prodLattice L n).bot := by
  rw [wavefront_confluence_eq_lfp L hF wfs₁ hcov₁ hlen₁,
      wavefront_confluence_eq_lfp L hF wfs₂ hcov₂ hlen₂]

theorem repeated_wavefront_eq_lfp {α : Type} (L : FinHeightJoinSemilattice α) {n : Nat}
    {F : TransferSystem α n} (hF : SysMonotone L F)
    (wf : List (Fin n)) (hcov : IsCoveringWavefront wf)
    {k : Nat} (hk : n * L.height ≤ k) :
    iter (runSchedule F wf) k (prodLattice L n).bot =
      kleeneLfp (prodLattice L n) (syncStep F) := by
  have hiter : ∀ (m : Nat) (s : Fin n → α),
      iter (runSchedule F wf) m s = runWavefronts F (List.replicate m wf) s := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ d ih => intro s; rw [iter_succ_inner, ih (runSchedule F wf s)]; rfl
  rw [hiter]
  exact wavefront_confluence_eq_lfp L hF (List.replicate k wf)
    (fun w hw => by rw [List.eq_of_mem_replicate hw]; exact hcov)
    (by rw [List.length_replicate]; exact hk)

/-- Stage1 `fix` loop driven by any covering wavefront `wf` with `fuel >= n * L.height`
    terminates at the exact same least fixpoint as synchronous Kleene iteration. -/
theorem stage1FixLoop_wavefront_confluence {α : Type}
    (L : FinHeightJoinSemilattice α) {n : Nat} {F : TransferSystem α n}
    (hF : SysMonotone L F) (wf : List (Fin n)) (hcov : IsCoveringWavefront wf)
    {fuel : Nat} (hfuel : n * L.height ≤ fuel)
    [DecidableEq (Fin n → α)] :
    stage1FixLoop (runSchedule F wf) fuel (prodLattice L n).bot =
      kleeneLfp (prodLattice L n) (syncStep F) := by
  have hrep := repeated_wavefront_eq_lfp L hF wf hcov (Nat.le_refl (n * L.height))
  have hrep1 := repeated_wavefront_eq_lfp L hF wf hcov (Nat.le_succ (n * L.height))
  have hiter_fix : runSchedule F wf
      (iter (runSchedule F wf) (n * L.height) (prodLattice L n).bot) =
      iter (runSchedule F wf) (n * L.height) (prodLattice L n).bot :=
    calc
      runSchedule F wf (iter (runSchedule F wf) (n * L.height) (prodLattice L n).bot)
          = iter (runSchedule F wf) (n * L.height + 1) (prodLattice L n).bot := rfl
      _ = kleeneLfp (prodLattice L n) (syncStep F) := hrep1
      _ = iter (runSchedule F wf) (n * L.height) (prodLattice L n).bot := hrep.symm
  rw [stage1FixLoop_eq_iter_of_fixed (runSchedule F wf) fuel (n * L.height)
        (prodLattice L n).bot hfuel hiter_fix, hrep]

/-! ## Section 6: Concrete Inhabited Lattice Instances -/

def boolLattice : FinHeightJoinSemilattice Bool where
  le a b := a = true → b = true
  join a b := a || b
  bot := false
  rank a := if a then 1 else 0
  height := 1
  le_refl _ h := h
  le_trans _ _ _ h1 h2 ha := h2 (h1 ha)
  le_antisym a b h1 h2 := by cases a <;> cases b <;> simp_all
  bot_le _ h := Bool.noConfusion h
  le_join_l a b ha := by simp [ha]
  le_join_r a b hb := by simp [hb]
  join_lub a b c hac hbc hab := by cases a <;> cases b <;> simp_all
  rank_mono a b h := by cases a <;> cases b <;> simp_all
  rank_strict a b h hneq := by cases a <;> cases b <;> simp_all
  rank_bound a := by cases a <;> simp

inductive Chain3 where
  | bot : Chain3
  | mid : Chain3
  | top : Chain3
  deriving DecidableEq

def Chain3.rank : Chain3 → Nat
  | .bot => 0
  | .mid => 1
  | .top => 2

def Chain3.join : Chain3 → Chain3 → Chain3
  | .top, _ => .top
  | _, .top => .top
  | .mid, _ => .mid
  | _, .mid => .mid
  | .bot, .bot => .bot

def chain3Lattice : FinHeightJoinSemilattice Chain3 where
  le a b := a.rank ≤ b.rank
  join := Chain3.join
  bot := .bot
  rank := Chain3.rank
  height := 2
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisym a b h1 h2 := by cases a <;> cases b <;> simp [Chain3.rank] at h1 h2 ⊢
  bot_le a := by cases a <;> simp [Chain3.rank]
  le_join_l a b := by cases a <;> cases b <;> simp [Chain3.join, Chain3.rank]
  le_join_r a b := by cases a <;> cases b <;> simp [Chain3.join, Chain3.rank]
  join_lub a b c hac hbc := by cases a <;> cases b <;> cases c <;> simp [Chain3.join, Chain3.rank] at hac hbc ⊢
  rank_mono _ _ h := h
  rank_strict a b h hneq := by cases a <;> cases b <;> simp [Chain3.rank] at h hneq ⊢
  rank_bound a := by cases a <;> simp [Chain3.rank]

theorem boolLattice_lfp_one_step {f : Bool → Bool} (hf : Monotone boolLattice f) :
    IsLeastFixpoint boolLattice f (f false) :=
  kleene_tarski_least_fixpoint boolLattice hf

theorem chain3Lattice_lfp_two_steps {f : Chain3 → Chain3} (hf : Monotone chain3Lattice f) :
    IsLeastFixpoint chain3Lattice f (f (f .bot)) :=
  kleene_tarski_least_fixpoint chain3Lattice hf

theorem boolProd_wavefront_confluence {n : Nat} {F : TransferSystem Bool n}
    (hF : SysMonotone boolLattice F) (wfs : List (List (Fin n)))
    (hcov : ∀ wf, wf ∈ wfs → IsCoveringWavefront wf) (hlen : n ≤ wfs.length) :
    runWavefronts F wfs (prodLattice boolLattice n).bot =
      kleeneLfp (prodLattice boolLattice n) (syncStep F) :=
  wavefront_confluence_eq_lfp boolLattice hF wfs hcov (by simpa [boolLattice] using hlen)

end Stage1MonotoneFixLatticeTermSound
