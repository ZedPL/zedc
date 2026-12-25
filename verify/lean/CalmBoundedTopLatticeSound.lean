/-
  Zero-Trust Lean 4 Proofs: CALM Bounded `#top` Lattices & LVar Threshold Reads
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CalmBoundedTopLatticeSound.lean

  Complete zero-trust formal proofs covering bounded join-semilattices with an
  explicit `#top` overflow element, monotonic `LVar` threshold witness reads,
  and fail-closed negative-control counterexamples for raw truncation:

    Part 1 — Abstract Bounded Join-Semilattice & `LVar` Schedule-Invariant Threshold Reads
      - `BoundedJoinSemilattice` typeclass (reflexivity, antisymmetry, transitivity,
        bottom, top, commutativity, associativity, idempotence, upper bounds,
        least upper bound, finite height `≤ cap + 1`)
      - `readThreshold t s := if leq t s then some t else none`
      - `lvar_readThreshold_monotone`
      - `lvar_readThreshold_schedule_invariant_of_le`
      - `lvar_applyPuts_monotone`
      - `lvar_applyPuts_perm_eq`
      - `lvar_applyPuts_perm_readThreshold_eq`
      - `lvar_reachable_threshold_reads_agree`

    Part 2 — `BoundedSetTop (cap : Nat)` with Explicit `#top` Overflow
      - Canonical strictly-sorted finite sets of `Nat` bounded by `cap`, plus `.top`
      - All join-semilattice axioms (`join_comm`, `join_assoc`, `join_idem`,
        `leq_join_left`, `leq_join_right`, `join_lub`, `leq_refl`, `leq_antisymm`,
        `leq_trans`, `leq_bot`, `leq_top`, `leq_iff_join_eq`)
      - Finite height `≤ cap + 1` (`rank_le`, `rank_lt_of_strict_lt`,
        `strict_chain_length_le`)
      - `BoundedJoinSemilattice (BoundedSetTop cap)` instance & LVar corollaries

    Part 3 — `BoundedMapTop (cap : Nat)` with Explicit `#top` Overflow & Conflict-to-`#top`
      - Canonical key-sorted finite maps `Nat → Nat` bounded by `cap`, plus `.top`
        for capacity overflow or conflicting key-value bindings
      - All join-semilattice axioms (`join_comm`, `join_assoc`, `join_idem`,
        `leq_join_left`, `leq_join_right`, `join_lub`, `leq_refl`, `leq_antisymm`,
        `leq_trans`, `leq_bot`, `leq_top`, `leq_iff_join_eq`)
      - Finite height `≤ cap + 1` (`rank_le`, `rank_lt_of_strict_lt`,
        `strict_chain_length_le`)
      - `BoundedJoinSemilattice (BoundedMapTop cap)` instance & LVar corollaries

    Part 4 — Fail-Closed Negative Controls: Raw Truncation Counterexamples
      - `neg_raw_truncation_set_not_commutative`
      - `neg_raw_truncation_set_lvar_schedule_diverges`
      - `neg_raw_truncation_map_not_commutative`
      - `neg_sorted_truncation_violates_upper_bound_and_retracts_threshold`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CalmBoundedTopLatticeSound.lean
-/

namespace ZedVerify.CalmBoundedTopLatticeSound

/-! ============================================================================
    Part 1: Abstract Bounded Join-Semilattice & LVar Threshold Reads
    ============================================================================ -/

/-- A bounded join-semilattice with computable `leq`, `join`, `bot`, `top`,
    and a finite height bound `≤ cap + 1` witnessed by a strictly monotone `rank`. -/
class BoundedJoinSemilattice (α : Type) (cap : Nat) where
  leq : α → α → Bool
  join : α → α → α
  bot : α
  top : α
  rank : α → Nat
  leq_refl : ∀ a, leq a a = true
  leq_antisymm : ∀ a b, leq a b = true → leq b a = true → a = b
  leq_trans : ∀ a b c, leq a b = true → leq b c = true → leq a c = true
  leq_bot : ∀ a, leq bot a = true
  leq_top : ∀ a, leq a top = true
  join_comm : ∀ a b, join a b = join b a
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_idem : ∀ a, join a a = a
  leq_join_left : ∀ a b, leq a (join a b) = true
  leq_join_right : ∀ a b, leq b (join a b) = true
  join_lub : ∀ a b c, leq a c = true → leq b c = true → leq (join a b) c = true
  rank_le : ∀ a, rank a ≤ cap + 1
  rank_lt_of_strict_lt : ∀ a b, leq a b = true → a ≠ b → rank a < rank b

section LVarTheory

variable {α : Type} {cap : Nat} [L : BoundedJoinSemilattice α cap]

/-- Monotonic `LVar` threshold witness read: returns `some t` once the state `s`
    reaches or exceeds threshold `t`, and `none` otherwise. -/
def readThreshold (t s : α) : Option α :=
  if L.leq t s then some t else none

/-- Any strictly ascending chain `c 0 < c 1 < ... < c k` has length `k ≤ cap + 1`. -/
theorem strict_chain_length_le_general {k : Nat} (c : Fin (k + 1) → α)
    (hchain : ∀ i : Fin k, L.leq (c i.castSucc) (c i.succ) = true ∧ c i.castSucc ≠ c i.succ) :
    k ≤ cap + 1 := by
  have hrank : ∀ n : Nat, (hn : n ≤ k) → L.rank (c ⟨0, Nat.zero_lt_succ k⟩) + n ≤
      L.rank (c ⟨n, Nat.lt_succ_of_le hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have ih_m := ih (Nat.le_of_lt hm_lt)
      have hstep := hchain ⟨m, hm_lt⟩
      have hlt := L.rank_lt_of_strict_lt _ _ hstep.1 hstep.2
      exact Nat.le_trans (Nat.succ_le_succ ih_m) hlt
  have h0k := hrank k (Nat.le_refl k)
  have htop := L.rank_le (c ⟨k, Nat.lt_succ_self k⟩)
  omega

/-- Once a threshold read succeeds at state `s`, it cannot retract at any later state `s' ≥ s`. -/
theorem lvar_readThreshold_monotone (t s s' : α)
    (hle : L.leq s s' = true)
    (hread : readThreshold (cap := cap) t s = some t) :
    readThreshold (cap := cap) t s' = some t := by
  unfold readThreshold at hread ⊢
  split at hread
  · rename_i hts
    have hts' : L.leq t s' = true := L.leq_trans t s s' hts hle
    simp [hts']
  · cases hread

/-- Schedule-invariance of `LVar` threshold reads: for any two states `s1, s2`
    satisfying `leq t s1` and `leq t s2`, `readThreshold t s1 = readThreshold t s2 = some t`. -/
theorem lvar_readThreshold_schedule_invariant_of_le (t s1 s2 : α)
    (h1 : L.leq t s1 = true) (h2 : L.leq t s2 = true) :
    readThreshold (cap := cap) t s1 = some t ∧
    readThreshold (cap := cap) t s2 = some t ∧
    readThreshold (cap := cap) t s1 = readThreshold (cap := cap) t s2 := by
  unfold readThreshold
  simp [h1, h2]

/-- Apply a schedule (list) of `LVar` `put` updates via left-folded semilattice joins. -/
def applyPuts (s0 : α) (ops : List α) : α :=
  ops.foldl L.join s0

/-- Reachability of an `LVar` state from an initial state `s0` via a finite schedule of puts. -/
def Reachable (s0 s : α) : Prop :=
  ∃ ops : List α, applyPuts (cap := cap) s0 ops = s

theorem applyPuts_nil (s0 : α) : applyPuts (cap := cap) s0 [] = s0 := rfl

theorem applyPuts_cons (s0 x : α) (xs : List α) :
    applyPuts (cap := cap) s0 (x :: xs) = applyPuts (cap := cap) (L.join s0 x) xs := rfl

theorem applyPuts_monotone (s0 : α) (ops : List α) :
    L.leq s0 (applyPuts (cap := cap) s0 ops) = true := by
  induction ops generalizing s0 with
  | nil => exact L.leq_refl s0
  | cons x xs ih =>
    exact L.leq_trans s0 (L.join s0 x) (applyPuts (cap := cap) (L.join s0 x) xs)
      (L.leq_join_left s0 x) (ih (L.join s0 x))

theorem join_right_comm (s x y : α) :
    L.join (L.join s x) y = L.join (L.join s y) x := by
  rw [L.join_assoc, L.join_comm x y, ← L.join_assoc]

/-- Inductive list permutation relation (self-contained, zero external imports). -/
inductive ListPerm {β : Type} : List β → List β → Prop where
  | nil : ListPerm [] []
  | cons (x : β) {l1 l2 : List β} : ListPerm l1 l2 → ListPerm (x :: l1) (x :: l2)
  | swap (x y : β) (l : List β) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l1 l2 l3 : List β} : ListPerm l1 l2 → ListPerm l2 l3 → ListPerm l1 l3

/-- Any permutation of `LVar` `put` operations produces the exact same final state. -/
theorem lvar_applyPuts_perm_eq (s0 : α) {ops1 ops2 : List α} (hp : ListPerm ops1 ops2) :
    applyPuts (cap := cap) s0 ops1 = applyPuts (cap := cap) s0 ops2 := by
  induction hp generalizing s0 with
  | nil => rfl
  | cons x _ ih => exact ih (L.join s0 x)
  | swap x y l =>
    simp only [applyPuts_cons]
    rw [join_right_comm (cap := cap) s0 y x]
  | trans _ _ ih1 ih2 => exact Eq.trans (ih1 s0) (ih2 s0)

/-- Any two permuted `LVar` put schedules yield identical threshold read outcomes. -/
theorem lvar_applyPuts_perm_readThreshold_eq (t s0 : α) {ops1 ops2 : List α}
    (hp : ListPerm ops1 ops2) :
    readThreshold (cap := cap) t (applyPuts (cap := cap) s0 ops1) =
    readThreshold (cap := cap) t (applyPuts (cap := cap) s0 ops2) := by
  rw [lvar_applyPuts_perm_eq (cap := cap) s0 hp]

/-- For any two reachable states `s1, s2` from `s0` that both exceed threshold `t`,
    their threshold witness reads are identical and equal to `some t`. -/
theorem lvar_reachable_threshold_reads_agree (t s0 s1 s2 : α)
    (_hr1 : Reachable (cap := cap) s0 s1)
    (_hr2 : Reachable (cap := cap) s0 s2)
    (h1 : L.leq t s1 = true)
    (h2 : L.leq t s2 = true) :
    readThreshold (cap := cap) t s1 = some t ∧
    readThreshold (cap := cap) t s2 = some t ∧
    readThreshold (cap := cap) t s1 = readThreshold (cap := cap) t s2 :=
  lvar_readThreshold_schedule_invariant_of_le (cap := cap) t s1 s2 h1 h2

end LVarTheory

/-! ============================================================================
    Part 2: `BoundedSetTop (cap : Nat)` with Explicit `#top` Overflow
    ============================================================================ -/

/-- Canonical strictly increasing list of `Nat` keys (represents a finite set uniquely). -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictlySorted xs

theorem strictlySorted_tail {x : Nat} {xs : List Nat} (h : StrictlySorted (x :: xs)) :
    StrictlySorted xs := h.2

/-- Extensionality for strictly sorted lists: same membership implies literal equality. -/
theorem strictlySorted_ext {xs ys : List Nat}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys)
    (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      have : y ∈ ([] : List Nat) := (hmem y).mpr (by simp)
      cases this
  | cons x xs' ih =>
    cases ys with
    | nil =>
      have : x ∈ ([] : List Nat) := (hmem x).mp (by simp)
      cases this
    | cons y ys' =>
      have hx_in : x ∈ y :: ys' := (hmem x).mp (by simp)
      have hy_in : y ∈ x :: xs' := (hmem y).mpr (by simp)
      have hxy : x = y := by
        rcases List.mem_cons.mp hx_in with rfl | hx_tail
        · rfl
        · rcases List.mem_cons.mp hy_in with rfl | hy_tail
          · rfl
          · have h1 : y < x := hys.1 x hx_tail
            have h2 : x < y := hxs.1 y hy_tail
            omega
      subst hxy
      congr 1
      apply ih hxs.2 hys.2
      intro z
      constructor
      · intro hz
        have hzx : x < z := hxs.1 z hz
        have hz_in : z ∈ x :: ys' := (hmem z).mp (List.mem_cons_of_mem x hz)
        rcases List.mem_cons.mp hz_in with rfl | hz_tail
        · omega
        · exact hz_tail
      · intro hz
        have hzx : x < z := hys.1 z hz
        have hz_in : z ∈ x :: xs' := (hmem z).mpr (List.mem_cons_of_mem x hz)
        rcases List.mem_cons.mp hz_in with rfl | hz_tail
        · omega
        · exact hz_tail

/-- Subset cardinality bound for strictly sorted lists. -/
theorem strictlySorted_subset_length_le {xs ys : List Nat}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys)
    (hsub : ∀ z, z ∈ xs → z ∈ ys) : xs.length ≤ ys.length := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x xs' =>
      have : x ∈ ([] : List Nat) := hsub x (by simp)
      cases this
  | cons y ys' ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs' =>
      have hx_in : x ∈ y :: ys' := hsub x (by simp)
      rcases List.mem_cons.mp hx_in with rfl | hx_tail
      · have hsub' : ∀ z, z ∈ xs' → z ∈ ys' := by
          intro z hz
          have hxz : x < z := hxs.1 z hz
          have hz_in : z ∈ x :: ys' := hsub z (List.mem_cons_of_mem x hz)
          rcases List.mem_cons.mp hz_in with rfl | hz_tail
          · omega
          · exact hz_tail
        have hle := ih hxs.2 hys.2 hsub'
        exact Nat.succ_le_succ hle
      · have hyx : y < x := hys.1 x hx_tail
        have hsub' : ∀ z, z ∈ x :: xs' → z ∈ ys' := by
          intro z hz
          have hz_in : z ∈ y :: ys' := hsub z hz
          rcases List.mem_cons.mp hz_in with hzy | hz_tail
          · rcases List.mem_cons.mp hz with hzx | hz_tail'
            · omega
            · have : x < z := hxs.1 z hz_tail'
              omega
          · exact hz_tail
        have hle := ih hxs hys.2 hsub'
        exact Nat.le_succ_of_le hle

/-- If `xs ⊆ ys` and `xs.length = ys.length` for strictly sorted lists, then `xs = ys`. -/
theorem strictlySorted_subset_length_eq_imp_eq {xs ys : List Nat}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys)
    (hsub : ∀ z, z ∈ xs → z ∈ ys) (hlen : xs.length = ys.length) : xs = ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons y ys' ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs' =>
      have hx_in : x ∈ y :: ys' := hsub x (by simp)
      rcases List.mem_cons.mp hx_in with rfl | hx_tail
      · have hsub' : ∀ z, z ∈ xs' → z ∈ ys' := by
          intro z hz
          have hxz : x < z := hxs.1 z hz
          have hz_in : z ∈ x :: ys' := hsub z (List.mem_cons_of_mem x hz)
          rcases List.mem_cons.mp hz_in with rfl | hz_tail
          · omega
          · exact hz_tail
        have hlen' : xs'.length = ys'.length := Nat.succ.inj hlen
        congr 1
        exact ih hxs.2 hys.2 hsub' hlen'
      · have hyx : y < x := hys.1 x hx_tail
        have hsub' : ∀ z, z ∈ x :: xs' → z ∈ ys' := by
          intro z hz
          have hz_in : z ∈ y :: ys' := hsub z hz
          rcases List.mem_cons.mp hz_in with hzy | hz_tail
          · rcases List.mem_cons.mp hz with hzx | hz_tail'
            · omega
            · have : x < z := hxs.1 z hz_tail'
              omega
          · exact hz_tail
        have hle := strictlySorted_subset_length_le hxs hys.2 hsub'
        simp at hlen hle
        omega

/-- Proper subset of strictly sorted lists has strictly smaller length. -/
theorem strictlySorted_strict_subset_length_lt {xs ys : List Nat}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys)
    (hsub : ∀ z, z ∈ xs → z ∈ ys) (hne : xs ≠ ys) : xs.length < ys.length := by
  have hle := strictlySorted_subset_length_le hxs hys hsub
  have hne_len : xs.length ≠ ys.length := by
    intro heq
    exact hne (strictlySorted_subset_length_eq_imp_eq hxs hys hsub heq)
  omega

/-- Canonical merge-union of two strictly sorted `Nat` lists. -/
def sortedUnion : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: sortedUnion xs (y :: ys)
    else if y < x then y :: sortedUnion (x :: xs) ys
    else x :: sortedUnion xs ys
termination_by xs ys => xs.length + ys.length

theorem mem_sortedUnion (xs ys : List Nat) (z : Nat) :
    z ∈ sortedUnion xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  match xs, ys with
  | [], ys => simp [sortedUnion]
  | x :: xs, [] => simp [sortedUnion]
  | x :: xs, y :: ys =>
    unfold sortedUnion
    split
    · simp only [List.mem_cons, mem_sortedUnion xs (y :: ys) z]
      exact ⟨fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h,
             fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
    · split
      · simp only [List.mem_cons, mem_sortedUnion (x :: xs) ys z]
        exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
               fun h => by rcases h with h | (h | h); exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
      · rename_i h1 h2
        have heq : x = y := by omega
        subst heq
        simp only [List.mem_cons, mem_sortedUnion xs ys z]
        exact ⟨fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr (Or.inr h),
               fun h => by rcases h with (h | h) | (h | h); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
termination_by xs.length + ys.length

theorem strictlySorted_sortedUnion {xs ys : List Nat}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) :
    StrictlySorted (sortedUnion xs ys) := by
  match xs, ys with
  | [], ys => simpa [sortedUnion] using hys
  | x :: xs, [] => simpa [sortedUnion] using hxs
  | x :: xs, y :: ys =>
    unfold sortedUnion
    split
    · rename_i hlt
      refine ⟨?_, strictlySorted_sortedUnion hxs.2 hys⟩
      intro z hz
      rw [mem_sortedUnion] at hz
      rcases hz with hz_xs | hz_yys
      · exact hxs.1 z hz_xs
      · rcases List.mem_cons.mp hz_yys with rfl | hz_ys
        · exact hlt
        · exact Nat.lt_trans hlt (hys.1 z hz_ys)
    · split
      · rename_i _ hlt2
        refine ⟨?_, strictlySorted_sortedUnion hxs hys.2⟩
        intro z hz
        rw [mem_sortedUnion] at hz
        rcases hz with hz_xxs | hz_ys
        · rcases List.mem_cons.mp hz_xxs with rfl | hz_xs
          · exact hlt2
          · exact Nat.lt_trans hlt2 (hxs.1 z hz_xs)
        · exact hys.1 z hz_ys
      · rename_i h1 h2
        have heq : x = y := by omega
        subst heq
        refine ⟨?_, strictlySorted_sortedUnion hxs.2 hys.2⟩
        intro z hz
        rw [mem_sortedUnion] at hz
        rcases hz with hz_xs | hz_ys
        · exact hxs.1 z hz_xs
        · exact hys.1 z hz_ys
termination_by xs.length + ys.length

theorem sortedUnion_comm {xs ys : List Nat}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) :
    sortedUnion xs ys = sortedUnion ys xs := by
  apply strictlySorted_ext (strictlySorted_sortedUnion hxs hys) (strictlySorted_sortedUnion hys hxs)
  intro z
  rw [mem_sortedUnion, mem_sortedUnion]
  exact Or.comm

theorem sortedUnion_assoc {xs ys zs : List Nat}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys) (hzs : StrictlySorted zs) :
    sortedUnion (sortedUnion xs ys) zs = sortedUnion xs (sortedUnion ys zs) := by
  apply strictlySorted_ext
    (strictlySorted_sortedUnion (strictlySorted_sortedUnion hxs hys) hzs)
    (strictlySorted_sortedUnion hxs (strictlySorted_sortedUnion hys hzs))
  intro z
  simp only [mem_sortedUnion]
  exact or_assoc

theorem sortedUnion_idem {xs : List Nat} (hxs : StrictlySorted xs) :
    sortedUnion xs xs = xs := by
  apply strictlySorted_ext (strictlySorted_sortedUnion hxs hxs) hxs
  intro z
  rw [mem_sortedUnion]
  exact ⟨fun h => h.elim id id, Or.inl⟩

/-- Computable subset test on `List Nat`. -/
def listSubsetBool (xs ys : List Nat) : Bool :=
  xs.all (fun x => ys.contains x)

theorem listSubsetBool_eq_true_iff (xs ys : List Nat) :
    listSubsetBool xs ys = true ↔ ∀ z, z ∈ xs → z ∈ ys := by
  unfold listSubsetBool
  simp [List.all_eq_true, List.contains_eq_mem]

/-- Bounded finite set lattice over `Nat` with capacity `cap` and explicit `#top` overflow. -/
inductive BoundedSetTop (cap : Nat) where
  | elem (xs : List Nat) (hsorted : StrictlySorted xs) (hbound : xs.length ≤ cap)
  | top

namespace BoundedSetTop

/-- Bottom element: empty set `∅`. -/
def bot (cap : Nat) : BoundedSetTop cap :=
  .elem [] trivial (Nat.zero_le cap)

/-- Lattice partial order `a ⊑ b`. -/
def leq {cap : Nat} : BoundedSetTop cap → BoundedSetTop cap → Bool
  | _, .top => true
  | .top, .elem _ _ _ => false
  | .elem xs _ _, .elem ys _ _ => listSubsetBool xs ys

/-- Lattice join `a ⊔ b` with explicit `#top` overflow whenever `|a ∪ b| > cap`. -/
def join {cap : Nat} : BoundedSetTop cap → BoundedSetTop cap → BoundedSetTop cap
  | .top, _ => .top
  | _, .top => .top
  | .elem xs hxs _, .elem ys hys _ =>
    let u := sortedUnion xs ys
    if h : u.length ≤ cap then
      .elem u (strictlySorted_sortedUnion hxs hys) h
    else
      .top

/-- Rank function witnessing finite height `≤ cap + 1`. -/
def rank {cap : Nat} : BoundedSetTop cap → Nat
  | .elem xs _ _ => xs.length
  | .top => cap + 1

theorem elem_eq_iff {cap : Nat} {xs ys : List Nat}
    {hxs : StrictlySorted xs} {hys : StrictlySorted ys}
    {hbx : xs.length ≤ cap} {hby : ys.length ≤ cap} :
    (BoundedSetTop.elem xs hxs hbx : BoundedSetTop cap) = .elem ys hys hby ↔ xs = ys := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst h
    rfl

theorem leq_refl {cap : Nat} (a : BoundedSetTop cap) : leq a a = true := by
  cases a with
  | top => rfl
  | elem xs _ _ =>
    rw [leq, listSubsetBool_eq_true_iff]
    intro z hz
    exact hz

theorem leq_antisymm {cap : Nat} (a b : BoundedSetTop cap)
    (hab : leq a b = true) (hba : leq b a = true) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | elem _ _ _ => simp [leq] at hab
  | elem xs hxs hbx =>
    cases b with
    | top => simp [leq] at hba
    | elem ys hys hby =>
      rw [leq, listSubsetBool_eq_true_iff] at hab hba
      have hxy : xs = ys := strictlySorted_ext hxs hys (fun z => ⟨hab z, hba z⟩)
      exact elem_eq_iff.mpr hxy

theorem leq_trans {cap : Nat} (a b c : BoundedSetTop cap)
    (hab : leq a b = true) (hbc : leq b c = true) : leq a c = true := by
  cases c with
  | top => rfl
  | elem zs _ _ =>
    cases b with
    | top => simp [leq] at hbc
    | elem ys _ _ =>
      cases a with
      | top => simp [leq] at hab
      | elem xs _ _ =>
        rw [leq, listSubsetBool_eq_true_iff] at hab hbc ⊢
        intro z hz
        exact hbc z (hab z hz)

theorem leq_bot {cap : Nat} (a : BoundedSetTop cap) : leq (bot cap) a = true := by
  cases a with
  | top => rfl
  | elem ys _ _ =>
    unfold bot leq
    rw [listSubsetBool_eq_true_iff]
    intro z hz
    cases hz

theorem leq_top {cap : Nat} (a : BoundedSetTop cap) : leq a .top = true := by
  cases a <;> rfl

theorem join_top_right {cap : Nat} (a : BoundedSetTop cap) : join a .top = .top := by
  cases a <;> rfl

theorem join_comm {cap : Nat} (a b : BoundedSetTop cap) : join a b = join b a := by
  cases a with
  | top =>
    cases b <;> rfl
  | elem xs hxs hbx =>
    cases b with
    | top => rfl
    | elem ys hys hby =>
      simp only [join]
      have hcomm : sortedUnion xs ys = sortedUnion ys xs := sortedUnion_comm hxs hys
      by_cases h1 : (sortedUnion xs ys).length ≤ cap
      · have h2 : (sortedUnion ys xs).length ≤ cap := by rw [← hcomm]; exact h1
        simp only [h1, h2, ↓reduceDIte]
        exact elem_eq_iff.mpr hcomm
      · have h2 : ¬ (sortedUnion ys xs).length ≤ cap := by rw [← hcomm]; exact h1
        simp only [h1, h2, ↓reduceDIte]

theorem join_assoc {cap : Nat} (a b c : BoundedSetTop cap) :
    join (join a b) c = join a (join b c) := by
  cases a with
  | top => simp [join]
  | elem xs hxs hbx =>
    cases b with
    | top => simp [join]
    | elem ys hys hby =>
      cases c with
      | top => simp [join_top_right]
      | elem zs hzs hbz =>
        have h12_s := strictlySorted_sortedUnion hxs hys
        have h23_s := strictlySorted_sortedUnion hys hzs
        have h123_s := strictlySorted_sortedUnion h12_s hzs
        have hassoc : sortedUnion (sortedUnion xs ys) zs = sortedUnion xs (sortedUnion ys zs) :=
          sortedUnion_assoc hxs hys hzs
        have h12_le : (sortedUnion xs ys).length ≤ (sortedUnion (sortedUnion xs ys) zs).length :=
          strictlySorted_subset_length_le h12_s h123_s
            (fun z hz => (mem_sortedUnion _ _ z).mpr (Or.inl hz))
        have h23_le : (sortedUnion ys zs).length ≤ (sortedUnion xs (sortedUnion ys zs)).length :=
          strictlySorted_subset_length_le h23_s (strictlySorted_sortedUnion hxs h23_s)
            (fun z hz => (mem_sortedUnion _ _ z).mpr (Or.inr hz))
        have hjoin12 : join (.elem xs hxs hbx) (.elem ys hys hby) =
            if h : (sortedUnion xs ys).length ≤ cap then .elem (sortedUnion xs ys) h12_s h else .top := rfl
        have hjoin23 : join (.elem ys hys hby) (.elem zs hzs hbz) =
            if h : (sortedUnion ys zs).length ≤ cap then .elem (sortedUnion ys zs) h23_s h else .top := rfl
        rw [hjoin12, hjoin23]
        by_cases h12 : (sortedUnion xs ys).length ≤ cap
        · by_cases h23 : (sortedUnion ys zs).length ≤ cap
          · simp only [h12, h23, ↓reduceDIte, join]
            by_cases h123 : (sortedUnion (sortedUnion xs ys) zs).length ≤ cap
            · have h123' : (sortedUnion xs (sortedUnion ys zs)).length ≤ cap := by rw [← hassoc]; exact h123
              simp only [h123, h123', ↓reduceDIte]
              exact elem_eq_iff.mpr hassoc
            · have h123' : ¬ (sortedUnion xs (sortedUnion ys zs)).length ≤ cap := by rw [← hassoc]; exact h123
              simp only [h123, h123', ↓reduceDIte]
          · simp only [h12, h23, ↓reduceDIte, join]
            have h123_gt : ¬ (sortedUnion (sortedUnion xs ys) zs).length ≤ cap := by
              rw [hassoc]; omega
            simp only [h123_gt, ↓reduceDIte]
        · by_cases h23 : (sortedUnion ys zs).length ≤ cap
          · simp only [h12, h23, ↓reduceDIte, join]
            have h123_gt : ¬ (sortedUnion xs (sortedUnion ys zs)).length ≤ cap := by
              rw [← hassoc]; omega
            simp only [h123_gt, ↓reduceDIte]
          · simp only [h12, h23, ↓reduceDIte, join]

theorem join_idem {cap : Nat} (a : BoundedSetTop cap) : join a a = a := by
  cases a with
  | top => rfl
  | elem xs hxs hbx =>
    simp only [join]
    have hidem : sortedUnion xs xs = xs := sortedUnion_idem hxs
    have hle : (sortedUnion xs xs).length ≤ cap := by rw [hidem]; exact hbx
    simp only [hle, ↓reduceDIte]
    exact elem_eq_iff.mpr hidem

theorem leq_join_left {cap : Nat} (a b : BoundedSetTop cap) : leq a (join a b) = true := by
  cases a with
  | top => rfl
  | elem xs hxs hbx =>
    cases b with
    | top => rfl
    | elem ys hys hby =>
      simp only [join]
      split
      · rw [leq, listSubsetBool_eq_true_iff]
        intro z hz
        exact (mem_sortedUnion xs ys z).mpr (Or.inl hz)
      · rfl

theorem leq_join_right {cap : Nat} (a b : BoundedSetTop cap) : leq b (join a b) = true := by
  rw [join_comm]
  exact leq_join_left b a

theorem join_lub {cap : Nat} (a b c : BoundedSetTop cap)
    (hac : leq a c = true) (hbc : leq b c = true) : leq (join a b) c = true := by
  cases c with
  | top => exact leq_top _
  | elem zs hzs hbz =>
    cases a with
    | top => simp [leq] at hac
    | elem xs hxs hbx =>
      cases b with
      | top => simp [leq] at hbc
      | elem ys hys hby =>
        rw [leq, listSubsetBool_eq_true_iff] at hac hbc
        have hu_sub : ∀ z, z ∈ sortedUnion xs ys → z ∈ zs := by
          intro z hz
          rcases (mem_sortedUnion xs ys z).mp hz with hx | hy
          · exact hac z hx
          · exact hbc z hy
        have hu_le : (sortedUnion xs ys).length ≤ cap :=
          Nat.le_trans
            (strictlySorted_subset_length_le (strictlySorted_sortedUnion hxs hys) hzs hu_sub)
            hbz
        simp only [join, hu_le, ↓reduceDIte]
        rw [leq, listSubsetBool_eq_true_iff]
        exact hu_sub

theorem leq_iff_join_eq {cap : Nat} (a b : BoundedSetTop cap) :
    leq a b = true ↔ join a b = b := by
  constructor
  · intro hab
    exact leq_antisymm _ _ (join_lub a b b hab (leq_refl b)) (leq_join_right a b)
  · intro hjoin
    rw [← hjoin]
    exact leq_join_left a b

theorem rank_le {cap : Nat} (a : BoundedSetTop cap) : rank a ≤ cap + 1 := by
  cases a with
  | top => exact Nat.le_refl (cap + 1)
  | elem xs _ hbx => exact Nat.le_succ_of_le hbx

theorem rank_lt_of_strict_lt {cap : Nat} (a b : BoundedSetTop cap)
    (hle : leq a b = true) (hne : a ≠ b) : rank a < rank b := by
  cases a with
  | top =>
    cases b with
    | top => exact absurd rfl hne
    | elem _ _ _ => simp [leq] at hle
  | elem xs hxs hbx =>
    cases b with
    | top =>
      simp only [rank]
      omega
    | elem ys hys hby =>
      rw [leq, listSubsetBool_eq_true_iff] at hle
      have hne_list : xs ≠ ys := fun heq => hne (elem_eq_iff.mpr heq)
      exact strictlySorted_strict_subset_length_lt hxs hys hle hne_list

instance instBoundedJoinSemilattice (cap : Nat) :
    BoundedJoinSemilattice (BoundedSetTop cap) cap where
  leq := leq
  join := join
  bot := bot cap
  top := .top
  rank := rank
  leq_refl := leq_refl
  leq_antisymm := leq_antisymm
  leq_trans := leq_trans
  leq_bot := leq_bot
  leq_top := leq_top
  join_comm := join_comm
  join_assoc := join_assoc
  join_idem := join_idem
  leq_join_left := leq_join_left
  leq_join_right := leq_join_right
  join_lub := join_lub
  rank_le := rank_le
  rank_lt_of_strict_lt := rank_lt_of_strict_lt

/-- Finite height theorem for `BoundedSetTop cap`: any strictly ascending chain has length `≤ cap + 1`. -/
theorem strict_chain_length_le {cap k : Nat} (c : Fin (k + 1) → BoundedSetTop cap)
    (hchain : ∀ i : Fin k, leq (c i.castSucc) (c i.succ) = true ∧ c i.castSucc ≠ c i.succ) :
    k ≤ cap + 1 :=
  strict_chain_length_le_general (cap := cap) c hchain

/-- Schedule-invariance of `LVar` threshold reads instantiated for `BoundedSetTop cap`. -/
theorem lvar_threshold_read_schedule_invariant {cap : Nat}
    (t s0 s1 s2 : BoundedSetTop cap)
    (hr1 : Reachable (cap := cap) s0 s1)
    (hr2 : Reachable (cap := cap) s0 s2)
    (h1 : leq t s1 = true)
    (h2 : leq t s2 = true) :
    readThreshold (cap := cap) t s1 = some t ∧
    readThreshold (cap := cap) t s2 = some t ∧
    readThreshold (cap := cap) t s1 = readThreshold (cap := cap) t s2 :=
  lvar_reachable_threshold_reads_agree (cap := cap) t s0 s1 s2 hr1 hr2 h1 h2

end BoundedSetTop

/-! ============================================================================
    Part 3: `BoundedMapTop (cap : Nat)` with Explicit `#top` Overflow
    ============================================================================ -/

/-- Canonical strictly key-sorted association list `Nat → Nat` (unique keys). -/
def KeysStrictlySorted : List (Nat × Nat) → Prop
  | [] => True
  | (k, _) :: rest => (∀ kv ∈ rest, k < kv.1) ∧ KeysStrictlySorted rest

/-- Functional uniqueness of values per key in a key-sorted association list. -/
theorem keysStrictlySorted_functional {xs : List (Nat × Nat)} (h : KeysStrictlySorted xs)
    {k v1 v2 : Nat} (h1 : (k, v1) ∈ xs) (h2 : (k, v2) ∈ xs) : v1 = v2 := by
  induction xs with
  | nil => cases h1
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    rcases List.mem_cons.mp h1 with h1eq | h1rest
    · cases h1eq
      rcases List.mem_cons.mp h2 with h2eq | h2rest
      · cases h2eq; rfl
      · have hlt : k < k := h.1 (k, v2) h2rest
        omega
    · rcases List.mem_cons.mp h2 with h2eq | h2rest
      · cases h2eq
        have hlt : k < k := h.1 (k, v1) h1rest
        omega
      · exact ih h.2 h1rest h2rest

/-- Extensionality for key-sorted association lists: same `(k, v)` membership implies equality. -/
theorem keysStrictlySorted_ext {xs ys : List (Nat × Nat)}
    (hxs : KeysStrictlySorted xs) (hys : KeysStrictlySorted ys)
    (hmem : ∀ kv, kv ∈ xs ↔ kv ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      have : y ∈ ([] : List (Nat × Nat)) := (hmem y).mpr (by simp)
      cases this
  | cons x xs' ih =>
    cases ys with
    | nil =>
      have : x ∈ ([] : List (Nat × Nat)) := (hmem x).mp (by simp)
      cases this
    | cons y ys' =>
      rcases x with ⟨kx, vx⟩
      rcases y with ⟨ky, vy⟩
      have hx_in : (kx, vx) ∈ (ky, vy) :: ys' := (hmem (kx, vx)).mp (by simp)
      have hy_in : (ky, vy) ∈ (kx, vx) :: xs' := (hmem (ky, vy)).mpr (by simp)
      have hxy : (kx, vx) = (ky, vy) := by
        rcases List.mem_cons.mp hx_in with h1 | hx_tail
        · exact h1
        · rcases List.mem_cons.mp hy_in with h2 | hy_tail
          · exact h2.symm
          · have hlt1 : ky < kx := hys.1 (kx, vx) hx_tail
            have hlt2 : kx < ky := hxs.1 (ky, vy) hy_tail
            omega
      cases hxy
      congr 1
      apply ih hxs.2 hys.2
      intro kv
      constructor
      · intro hkv
        have hlt : kx < kv.1 := hxs.1 kv hkv
        have hkv_in : kv ∈ (kx, vx) :: ys' := (hmem kv).mp (List.mem_cons_of_mem _ hkv)
        rcases List.mem_cons.mp hkv_in with rfl | hkv_tail
        · simp at hlt
        · exact hkv_tail
      · intro hkv
        have hlt : kx < kv.1 := hys.1 kv hkv
        have hkv_in : kv ∈ (kx, vx) :: xs' := (hmem kv).mpr (List.mem_cons_of_mem _ hkv)
        rcases List.mem_cons.mp hkv_in with rfl | hkv_tail
        · simp at hlt
        · exact hkv_tail

/-- Subset cardinality bound for key-sorted association lists. -/
theorem keysStrictlySorted_subset_length_le {xs ys : List (Nat × Nat)}
    (hxs : KeysStrictlySorted xs) (hys : KeysStrictlySorted ys)
    (hsub : ∀ kv, kv ∈ xs → kv ∈ ys) : xs.length ≤ ys.length := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have : x ∈ ([] : List (Nat × Nat)) := hsub x (by simp)
      cases this
  | cons y ys' ih =>
    rcases y with ⟨ky, vy⟩
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs' =>
      rcases x with ⟨kx, vx⟩
      have hx_in : (kx, vx) ∈ (ky, vy) :: ys' := hsub (kx, vx) (by simp)
      rcases List.mem_cons.mp hx_in with hEq | hx_tail
      · cases hEq
        have hsub' : ∀ kv, kv ∈ xs' → kv ∈ ys' := by
          intro kv hkv
          have hlt : ky < kv.1 := hxs.1 kv hkv
          have hkv_in : kv ∈ (ky, vy) :: ys' := hsub kv (List.mem_cons_of_mem _ hkv)
          rcases List.mem_cons.mp hkv_in with rfl | hkv_tail
          · simp at hlt
          · exact hkv_tail
        exact Nat.succ_le_succ (ih hxs.2 hys.2 hsub')
      · have hkyx : ky < kx := hys.1 (kx, vx) hx_tail
        have hsub' : ∀ kv, kv ∈ (kx, vx) :: xs' → kv ∈ ys' := by
          intro kv hkv
          have hkv_in : kv ∈ (ky, vy) :: ys' := hsub kv hkv
          rcases List.mem_cons.mp hkv_in with hEqy | hkv_tail
          · rcases List.mem_cons.mp hkv with hEqx | hkv_tail'
            · rw [hEqx] at hEqy; cases hEqy; omega
            · have : kx < kv.1 := hxs.1 kv hkv_tail'
              rw [hEqy] at this
              simp at this
              omega
          · exact hkv_tail
        exact Nat.le_succ_of_le (ih hxs hys.2 hsub')

/-- Equal-length subset of key-sorted association lists is equal. -/
theorem keysStrictlySorted_subset_length_eq_imp_eq {xs ys : List (Nat × Nat)}
    (hxs : KeysStrictlySorted xs) (hys : KeysStrictlySorted ys)
    (hsub : ∀ kv, kv ∈ xs → kv ∈ ys) (hlen : xs.length = ys.length) : xs = ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons y ys' ih =>
    rcases y with ⟨ky, vy⟩
    cases xs with
    | nil => simp at hlen
    | cons x xs' =>
      rcases x with ⟨kx, vx⟩
      have hx_in : (kx, vx) ∈ (ky, vy) :: ys' := hsub (kx, vx) (by simp)
      rcases List.mem_cons.mp hx_in with hEq | hx_tail
      · cases hEq
        have hsub' : ∀ kv, kv ∈ xs' → kv ∈ ys' := by
          intro kv hkv
          have hlt : ky < kv.1 := hxs.1 kv hkv
          have hkv_in : kv ∈ (ky, vy) :: ys' := hsub kv (List.mem_cons_of_mem _ hkv)
          rcases List.mem_cons.mp hkv_in with rfl | hkv_tail
          · simp at hlt
          · exact hkv_tail
        congr 1
        exact ih hxs.2 hys.2 hsub' (Nat.succ.inj hlen)
      · have hkyx : ky < kx := hys.1 (kx, vx) hx_tail
        have hsub' : ∀ kv, kv ∈ (kx, vx) :: xs' → kv ∈ ys' := by
          intro kv hkv
          have hkv_in : kv ∈ (ky, vy) :: ys' := hsub kv hkv
          rcases List.mem_cons.mp hkv_in with hEqy | hkv_tail
          · rcases List.mem_cons.mp hkv with hEqx | hkv_tail'
            · rw [hEqx] at hEqy; cases hEqy; omega
            · have : kx < kv.1 := hxs.1 kv hkv_tail'
              rw [hEqy] at this
              simp at this
              omega
          · exact hkv_tail
        have hle := keysStrictlySorted_subset_length_le hxs hys.2 hsub'
        simp at hlen hle
        omega

theorem keysStrictlySorted_strict_subset_length_lt {xs ys : List (Nat × Nat)}
    (hxs : KeysStrictlySorted xs) (hys : KeysStrictlySorted ys)
    (hsub : ∀ kv, kv ∈ xs → kv ∈ ys) (hne : xs ≠ ys) : xs.length < ys.length := by
  have hle := keysStrictlySorted_subset_length_le hxs hys hsub
  have hne_len : xs.length ≠ ys.length := fun heq =>
    hne (keysStrictlySorted_subset_length_eq_imp_eq hxs hys hsub heq)
  omega

/-- Consistency predicate: two maps agree on all shared keys. -/
def MapsConsistent (xs ys : List (Nat × Nat)) : Prop :=
  ∀ k v1 v2, (k, v1) ∈ xs → (k, v2) ∈ ys → v1 = v2

/-- Merge two key-sorted association lists, returning `none` on any key-value conflict. -/
def mergeMaps : List (Nat × Nat) → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], ys => some ys
  | xs, [] => some xs
  | (kx, vx) :: xs, (ky, vy) :: ys =>
    if kx < ky then
      (mergeMaps xs ((ky, vy) :: ys)).map ((kx, vx) :: ·)
    else if ky < kx then
      (mergeMaps ((kx, vx) :: xs) ys).map ((ky, vy) :: ·)
    else if vx == vy then
      (mergeMaps xs ys).map ((kx, vx) :: ·)
    else
      none
termination_by xs ys => xs.length + ys.length

/-- Characterization of `mergeMaps` returning `some u`: exact union of bindings + sortedness. -/
theorem mergeMaps_some_spec {xs ys u : List (Nat × Nat)}
    (hxs : KeysStrictlySorted xs) (hys : KeysStrictlySorted ys)
    (hm : mergeMaps xs ys = some u) :
    KeysStrictlySorted u ∧
    MapsConsistent xs ys ∧
    (∀ kv, kv ∈ u ↔ kv ∈ xs ∨ kv ∈ ys) := by
  match xs, ys with
  | [], ys =>
    simp [mergeMaps] at hm
    subst hm
    refine ⟨hys, ?_, ?_⟩
    · intro k v1 v2 h1; cases h1
    · intro kv; simp
  | x :: xs, [] =>
    simp [mergeMaps] at hm
    subst hm
    refine ⟨hxs, ?_, ?_⟩
    · intro k v1 v2 _ h2; cases h2
    · intro kv; simp
  | (kx, vx) :: xs, (ky, vy) :: ys =>
    unfold mergeMaps at hm
    split at hm
    · rename_i hlt
      cases hm_rec : mergeMaps xs ((ky, vy) :: ys) with
      | none => simp [hm_rec] at hm
      | some u' =>
        simp [hm_rec] at hm
        subst hm
        have ⟨hu'_s, hu'_c, hu'_m⟩ := mergeMaps_some_spec hxs.2 hys hm_rec
        refine ⟨⟨?_, hu'_s⟩, ?_, ?_⟩
        · intro kv hkv
          rw [hu'_m] at hkv
          rcases hkv with h1 | h2
          · exact hxs.1 kv h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact hlt
            · exact Nat.lt_trans hlt (hys.1 kv h2')
        · intro k v1 v2 h1 h2
          rcases List.mem_cons.mp h1 with hEq | h1'
          · cases hEq
            rcases List.mem_cons.mp h2 with hEq2 | h2'
            · cases hEq2; omega
            · have : ky < kx := hys.1 (kx, v2) h2'
              omega
          · exact hu'_c k v1 v2 h1' h2
        · intro kv
          simp only [List.mem_cons, hu'_m]
          exact ⟨fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h,
                 fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
    · split at hm
      · rename_i _ hlt2
        cases hm_rec : mergeMaps ((kx, vx) :: xs) ys with
        | none => simp [hm_rec] at hm
        | some u' =>
          simp [hm_rec] at hm
          subst hm
          have ⟨hu'_s, hu'_c, hu'_m⟩ := mergeMaps_some_spec hxs hys.2 hm_rec
          refine ⟨⟨?_, hu'_s⟩, ?_, ?_⟩
          · intro kv hkv
            rw [hu'_m] at hkv
            rcases hkv with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact hlt2
              · exact Nat.lt_trans hlt2 (hxs.1 kv h1')
            · exact hys.1 kv h2
          · intro k v1 v2 h1 h2
            rcases List.mem_cons.mp h2 with hEq | h2'
            · cases hEq
              rcases List.mem_cons.mp h1 with hEq1 | h1'
              · cases hEq1; omega
              · have : kx < ky := hxs.1 (ky, v1) h1'
                omega
            · exact hu'_c k v1 v2 h1 h2'
          · intro kv
            simp only [List.mem_cons, hu'_m]
            exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
                   fun h => by rcases h with h | (h | h); exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
      · split at hm
        · rename_i h1 h2 hveq
          have hkeq : kx = ky := by omega
          have hv : vx = vy := beq_iff_eq.mp hveq
          subst hkeq hv
          cases hm_rec : mergeMaps xs ys with
          | none => simp [hm_rec] at hm
          | some u' =>
            simp [hm_rec] at hm
            subst hm
            have ⟨hu'_s, hu'_c, hu'_m⟩ := mergeMaps_some_spec hxs.2 hys.2 hm_rec
            refine ⟨⟨?_, hu'_s⟩, ?_, ?_⟩
            · intro kv hkv
              rw [hu'_m] at hkv
              rcases hkv with h1' | h2'
              · exact hxs.1 kv h1'
              · exact hys.1 kv h2'
            · intro k v1 v2 h1' h2'
              rcases List.mem_cons.mp h1' with hEq1 | h1t
              · cases hEq1
                rcases List.mem_cons.mp h2' with hEq2 | h2t
                · cases hEq2; rfl
                · have : kx < kx := hys.1 (kx, v2) h2t
                  omega
              · rcases List.mem_cons.mp h2' with hEq2 | h2t
                · cases hEq2
                  have : kx < kx := hxs.1 (kx, v1) h1t
                  omega
                · exact hu'_c k v1 v2 h1t h2t
            · intro kv
              simp only [List.mem_cons, hu'_m]
              exact ⟨fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr (Or.inr h),
                     fun h => by rcases h with (h | h) | (h | h); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
        · cases hm
termination_by xs.length + ys.length

/-- Completeness of `mergeMaps`: if two key-sorted maps are consistent, `mergeMaps` succeeds. -/
theorem mergeMaps_isSome_of_consistent {xs ys : List (Nat × Nat)}
    (hxs : KeysStrictlySorted xs) (hys : KeysStrictlySorted ys)
    (hcons : MapsConsistent xs ys) :
    ∃ u, mergeMaps xs ys = some u := by
  match xs, ys with
  | [], ys => exact ⟨ys, by simp [mergeMaps]⟩
  | x :: xs, [] => exact ⟨x :: xs, by simp [mergeMaps]⟩
  | (kx, vx) :: xs, (ky, vy) :: ys =>
    unfold mergeMaps
    split
    · have hcons' : MapsConsistent xs ((ky, vy) :: ys) := fun k v1 v2 h1 h2 =>
        hcons k v1 v2 (List.mem_cons_of_mem _ h1) h2
      obtain ⟨u', hu'⟩ := mergeMaps_isSome_of_consistent hxs.2 hys hcons'
      exact ⟨(kx, vx) :: u', by simp [hu']⟩
    · split
      · have hcons' : MapsConsistent ((kx, vx) :: xs) ys := fun k v1 v2 h1 h2 =>
          hcons k v1 v2 h1 (List.mem_cons_of_mem _ h2)
        obtain ⟨u', hu'⟩ := mergeMaps_isSome_of_consistent hxs hys.2 hcons'
        exact ⟨(ky, vy) :: u', by simp [hu']⟩
      · rename_i h1 h2
        have hkeq : kx = ky := by omega
        subst hkeq
        have hv : vx = vy := hcons kx vx vy (by simp) (by simp)
        subst hv
        have hcons' : MapsConsistent xs ys := fun k v1 v2 h1' h2' =>
          hcons k v1 v2 (List.mem_cons_of_mem _ h1') (List.mem_cons_of_mem _ h2')
        obtain ⟨u', hu'⟩ := mergeMaps_isSome_of_consistent hxs.2 hys.2 hcons'
        exact ⟨(kx, vx) :: u', by simp [hu']⟩
termination_by xs.length + ys.length

theorem mergeMaps_comm {xs ys : List (Nat × Nat)}
    (hxs : KeysStrictlySorted xs) (hys : KeysStrictlySorted ys) :
    mergeMaps xs ys = mergeMaps ys xs := by
  cases hL : mergeMaps xs ys with
  | none =>
    cases hR : mergeMaps ys xs with
    | none => rfl
    | some uR =>
      have ⟨_, hconsR, _⟩ := mergeMaps_some_spec hys hxs hR
      have hconsL : MapsConsistent xs ys := fun k v1 v2 h1 h2 => (hconsR k v2 v1 h2 h1).symm
      obtain ⟨uL, huL⟩ := mergeMaps_isSome_of_consistent hxs hys hconsL
      rw [huL] at hL
      cases hL
  | some uL =>
    have ⟨huL_s, hconsL, huL_m⟩ := mergeMaps_some_spec hxs hys hL
    have hconsR : MapsConsistent ys xs := fun k v1 v2 h1 h2 => (hconsL k v2 v1 h2 h1).symm
    obtain ⟨uR, huR⟩ := mergeMaps_isSome_of_consistent hys hxs hconsR
    have ⟨huR_s, _, huR_m⟩ := mergeMaps_some_spec hys hxs huR
    rw [huR]
    congr 1
    apply keysStrictlySorted_ext huL_s huR_s
    intro kv
    rw [huL_m, huR_m]
    exact Or.comm

theorem mergeMaps_idem {xs : List (Nat × Nat)} (hxs : KeysStrictlySorted xs) :
    mergeMaps xs xs = some xs := by
  have hcons : MapsConsistent xs xs := fun _ _ _ h1 h2 => keysStrictlySorted_functional hxs h1 h2
  obtain ⟨u, hu⟩ := mergeMaps_isSome_of_consistent hxs hxs hcons
  have ⟨hu_s, _, hu_m⟩ := mergeMaps_some_spec hxs hxs hu
  rw [hu]
  congr 1
  apply keysStrictlySorted_ext hu_s hxs
  intro kv
  rw [hu_m]
  exact ⟨fun h => h.elim id id, Or.inl⟩

/-- Computable binding-subset test on `List (Nat × Nat)`. -/
def mapSubsetBool (xs ys : List (Nat × Nat)) : Bool :=
  xs.all (fun kv => ys.contains kv)

theorem mapSubsetBool_eq_true_iff (xs ys : List (Nat × Nat)) :
    mapSubsetBool xs ys = true ↔ ∀ kv, kv ∈ xs → kv ∈ ys := by
  unfold mapSubsetBool
  simp [List.all_eq_true, List.contains_eq_mem]

/-- Bounded finite map lattice `Nat → Nat` with capacity `cap` and explicit `#top`
    for capacity overflow or conflicting bindings on the same key. -/
inductive BoundedMapTop (cap : Nat) where
  | entries (xs : List (Nat × Nat)) (hsorted : KeysStrictlySorted xs) (hbound : xs.length ≤ cap)
  | top

namespace BoundedMapTop

/-- Bottom element: empty map `{}`. -/
def bot (cap : Nat) : BoundedMapTop cap :=
  .entries [] trivial (Nat.zero_le cap)

/-- Lattice partial order `a ⊑ b`. -/
def leq {cap : Nat} : BoundedMapTop cap → BoundedMapTop cap → Bool
  | _, .top => true
  | .top, .entries _ _ _ => false
  | .entries xs _ _, .entries ys _ _ => mapSubsetBool xs ys

/-- Lattice join `a ⊔ b`: merges consistent bindings; returns `#top` on key conflict or `|a ∪ b| > cap`. -/
def join {cap : Nat} : BoundedMapTop cap → BoundedMapTop cap → BoundedMapTop cap
  | .top, _ => .top
  | _, .top => .top
  | .entries xs hxs _, .entries ys hys _ =>
    match hm : mergeMaps xs ys with
    | none => .top
    | some u =>
      if h : u.length ≤ cap then
        .entries u (mergeMaps_some_spec hxs hys hm).1 h
      else
        .top

/-- Rank function witnessing finite height `≤ cap + 1`. -/
def rank {cap : Nat} : BoundedMapTop cap → Nat
  | .entries xs _ _ => xs.length
  | .top => cap + 1

theorem entries_eq_iff {cap : Nat} {xs ys : List (Nat × Nat)}
    {hxs : KeysStrictlySorted xs} {hys : KeysStrictlySorted ys}
    {hbx : xs.length ≤ cap} {hby : ys.length ≤ cap} :
    (BoundedMapTop.entries xs hxs hbx : BoundedMapTop cap) = .entries ys hys hby ↔ xs = ys := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; rfl

theorem leq_refl {cap : Nat} (a : BoundedMapTop cap) : leq a a = true := by
  cases a with
  | top => rfl
  | entries xs _ _ =>
    rw [leq, mapSubsetBool_eq_true_iff]
    intro kv hkv
    exact hkv

theorem leq_antisymm {cap : Nat} (a b : BoundedMapTop cap)
    (hab : leq a b = true) (hba : leq b a = true) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | entries _ _ _ => simp [leq] at hab
  | entries xs hxs hbx =>
    cases b with
    | top => simp [leq] at hba
    | entries ys hys hby =>
      rw [leq, mapSubsetBool_eq_true_iff] at hab hba
      exact entries_eq_iff.mpr (keysStrictlySorted_ext hxs hys (fun kv => ⟨hab kv, hba kv⟩))

theorem leq_trans {cap : Nat} (a b c : BoundedMapTop cap)
    (hab : leq a b = true) (hbc : leq b c = true) : leq a c = true := by
  cases c with
  | top => rfl
  | entries zs _ _ =>
    cases b with
    | top => simp [leq] at hbc
    | entries ys _ _ =>
      cases a with
      | top => simp [leq] at hab
      | entries xs _ _ =>
        rw [leq, mapSubsetBool_eq_true_iff] at hab hbc ⊢
        intro kv hkv
        exact hbc kv (hab kv hkv)

theorem leq_bot {cap : Nat} (a : BoundedMapTop cap) : leq (bot cap) a = true := by
  cases a with
  | top => rfl
  | entries ys _ _ =>
    unfold bot leq
    rw [mapSubsetBool_eq_true_iff]
    intro kv hkv
    cases hkv

theorem leq_top {cap : Nat} (a : BoundedMapTop cap) : leq a .top = true := by
  cases a <;> rfl

theorem join_top_right {cap : Nat} (a : BoundedMapTop cap) : join a .top = .top := by
  cases a <;> rfl

theorem join_entries_none {cap : Nat} {xs ys : List (Nat × Nat)}
    {hxs : KeysStrictlySorted xs} {hys : KeysStrictlySorted ys}
    {hbx : xs.length ≤ cap} {hby : ys.length ≤ cap}
    (hm : mergeMaps xs ys = none) :
    join (.entries xs hxs hbx) (.entries ys hys hby) = .top := by
  simp only [join]
  split
  · rfl
  · rename_i u hu; rw [hm] at hu; cases hu

theorem join_entries_some_le {cap : Nat} {xs ys u : List (Nat × Nat)}
    {hxs : KeysStrictlySorted xs} {hys : KeysStrictlySorted ys}
    {hbx : xs.length ≤ cap} {hby : ys.length ≤ cap}
    (hm : mergeMaps xs ys = some u) (hcap : u.length ≤ cap) :
    join (.entries xs hxs hbx) (.entries ys hys hby) =
      .entries u (mergeMaps_some_spec hxs hys hm).1 hcap := by
  simp only [join]
  split
  · rename_i hnone; rw [hm] at hnone; cases hnone
  · rename_i u' hu'
    rw [hm] at hu'
    have hEq := Option.some.inj hu'
    subst hEq
    simp only [hcap, ↓reduceDIte]

theorem join_entries_some_gt {cap : Nat} {xs ys u : List (Nat × Nat)}
    {hxs : KeysStrictlySorted xs} {hys : KeysStrictlySorted ys}
    {hbx : xs.length ≤ cap} {hby : ys.length ≤ cap}
    (hm : mergeMaps xs ys = some u) (hgt : ¬ u.length ≤ cap) :
    join (.entries xs hxs hbx) (.entries ys hys hby) = .top := by
  simp only [join]
  split
  · rfl
  · rename_i u' hu'
    rw [hm] at hu'
    have hEq := Option.some.inj hu'
    subst hEq
    simp only [hgt, ↓reduceDIte]

theorem join_comm {cap : Nat} (a b : BoundedMapTop cap) : join a b = join b a := by
  cases a with
  | top => cases b <;> rfl
  | entries xs hxs hbx =>
    cases b with
    | top => rfl
    | entries ys hys hby =>
      have hcomm := mergeMaps_comm hxs hys
      cases hL : mergeMaps xs ys with
      | none =>
        have hR : mergeMaps ys xs = none := by rw [← hcomm, hL]
        rw [join_entries_none hL, join_entries_none hR]
      | some u =>
        have hR : mergeMaps ys xs = some u := by rw [← hcomm, hL]
        by_cases hcap : u.length ≤ cap
        · rw [join_entries_some_le hL hcap, join_entries_some_le hR hcap]
        · rw [join_entries_some_gt hL hcap, join_entries_some_gt hR hcap]

theorem join_assoc {cap : Nat} (a b c : BoundedMapTop cap) :
    join (join a b) c = join a (join b c) := by
  cases a with
  | top => simp [join]
  | entries xs hxs hbx =>
    cases b with
    | top => simp [join]
    | entries ys hys hby =>
      cases c with
      | top => simp [join_top_right]
      | entries zs hzs hbz =>
        cases hxy : mergeMaps xs ys with
        | none =>
          rw [join_entries_none hxy]
          cases hyz : mergeMaps ys zs with
          | none => rw [join_entries_none hyz]; rfl
          | some uyz =>
            by_cases huyz_cap : uyz.length ≤ cap
            · rw [join_entries_some_le hyz huyz_cap]
              have ⟨huyz_s, _, huyz_m⟩ := mergeMaps_some_spec hys hzs hyz
              have hx_yz_none : mergeMaps xs uyz = none := by
                cases h : mergeMaps xs uyz with
                | none => rfl
                | some uxyz =>
                  have ⟨_, hcons_x_yz, _⟩ := mergeMaps_some_spec hxs huyz_s h
                  have hcons_xy : MapsConsistent xs ys := fun k v1 v2 h1 h2 =>
                    hcons_x_yz k v1 v2 h1 ((huyz_m (k, v2)).mpr (Or.inl h2))
                  obtain ⟨u, hu⟩ := mergeMaps_isSome_of_consistent hxs hys hcons_xy
                  rw [hu] at hxy; cases hxy
              rw [join_entries_none hx_yz_none]; rfl
            · rw [join_entries_some_gt hyz huyz_cap]; rfl
        | some uxy =>
          have ⟨huxy_s, hcons_xy, huxy_m⟩ := mergeMaps_some_spec hxs hys hxy
          cases hyz : mergeMaps ys zs with
          | none =>
            rw [join_entries_none hyz]
            by_cases huxy_cap : uxy.length ≤ cap
            · rw [join_entries_some_le hxy huxy_cap]
              have hxy_z_none : mergeMaps uxy zs = none := by
                cases h : mergeMaps uxy zs with
                | none => rfl
                | some uxyz =>
                  have ⟨_, hcons_xy_z, _⟩ := mergeMaps_some_spec huxy_s hzs h
                  have hcons_yz : MapsConsistent ys zs := fun k v1 v2 h1 h2 =>
                    hcons_xy_z k v1 v2 ((huxy_m (k, v1)).mpr (Or.inr h1)) h2
                  obtain ⟨u, hu⟩ := mergeMaps_isSome_of_consistent hys hzs hcons_yz
                  rw [hu] at hyz; cases hyz
              rw [join_entries_none hxy_z_none]; rfl
            · rw [join_entries_some_gt hxy huxy_cap]; rfl
          | some uyz =>
            have ⟨huyz_s, hcons_yz, huyz_m⟩ := mergeMaps_some_spec hys hzs hyz
            by_cases hcons_xz : MapsConsistent xs zs
            · have hcons_xy_z : MapsConsistent uxy zs := by
                intro k v1 v2 h1 h2
                rcases (huxy_m (k, v1)).mp h1 with hx | hy
                · exact hcons_xz k v1 v2 hx h2
                · exact hcons_yz k v1 v2 hy h2
              have hcons_x_yz : MapsConsistent xs uyz := by
                intro k v1 v2 h1 h2
                rcases (huyz_m (k, v2)).mp h2 with hy | hz
                · exact hcons_xy k v1 v2 h1 hy
                · exact hcons_xz k v1 v2 h1 hz
              obtain ⟨uL, huL⟩ := mergeMaps_isSome_of_consistent huxy_s hzs hcons_xy_z
              obtain ⟨uR, huR⟩ := mergeMaps_isSome_of_consistent hxs huyz_s hcons_x_yz
              have ⟨huL_s, _, huL_m⟩ := mergeMaps_some_spec huxy_s hzs huL
              have ⟨huR_s, _, huR_m⟩ := mergeMaps_some_spec hxs huyz_s huR
              have huEq : uL = uR := by
                apply keysStrictlySorted_ext huL_s huR_s
                intro kv
                simp only [huL_m, huR_m, huxy_m, huyz_m]
                exact or_assoc
              have hxy_le_uL : uxy.length ≤ uL.length :=
                keysStrictlySorted_subset_length_le huxy_s huL_s
                  (fun kv hkv => (huL_m kv).mpr (Or.inl hkv))
              have hyz_le_uR : uyz.length ≤ uR.length :=
                keysStrictlySorted_subset_length_le huyz_s huR_s
                  (fun kv hkv => (huR_m kv).mpr (Or.inr hkv))
              by_cases huxy_cap : uxy.length ≤ cap
              · by_cases huyz_cap : uyz.length ≤ cap
                · rw [join_entries_some_le hxy huxy_cap, join_entries_some_le hyz huyz_cap]
                  by_cases huL_cap : uL.length ≤ cap
                  · have huR_cap : uR.length ≤ cap := by rw [← huEq]; exact huL_cap
                    rw [join_entries_some_le huL huL_cap, join_entries_some_le huR huR_cap]
                    exact entries_eq_iff.mpr huEq
                  · have huR_cap : ¬ uR.length ≤ cap := by rw [← huEq]; exact huL_cap
                    rw [join_entries_some_gt huL huL_cap, join_entries_some_gt huR huR_cap]
                · rw [join_entries_some_le hxy huxy_cap, join_entries_some_gt hyz huyz_cap]
                  have huL_gt : ¬ uL.length ≤ cap := by rw [huEq]; omega
                  rw [join_entries_some_gt huL huL_gt]; rfl
              · by_cases huyz_cap : uyz.length ≤ cap
                · rw [join_entries_some_gt hxy huxy_cap, join_entries_some_le hyz huyz_cap]
                  have huR_gt : ¬ uR.length ≤ cap := by rw [← huEq]; omega
                  rw [join_entries_some_gt huR huR_gt]; rfl
                · rw [join_entries_some_gt hxy huxy_cap, join_entries_some_gt hyz huyz_cap]; rfl
            · have hL_none : mergeMaps uxy zs = none := by
                cases h : mergeMaps uxy zs with
                | none => rfl
                | some u =>
                  have ⟨_, hc, _⟩ := mergeMaps_some_spec huxy_s hzs h
                  exact absurd (fun k v1 v2 h1 h2 =>
                    hc k v1 v2 ((huxy_m (k, v1)).mpr (Or.inl h1)) h2) hcons_xz
              have hR_none : mergeMaps xs uyz = none := by
                cases h : mergeMaps xs uyz with
                | none => rfl
                | some u =>
                  have ⟨_, hc, _⟩ := mergeMaps_some_spec hxs huyz_s h
                  exact absurd (fun k v1 v2 h1 h2 =>
                    hc k v1 v2 h1 ((huyz_m (k, v2)).mpr (Or.inr h2))) hcons_xz
              by_cases huxy_cap : uxy.length ≤ cap
              · by_cases huyz_cap : uyz.length ≤ cap
                · rw [join_entries_some_le hxy huxy_cap, join_entries_some_le hyz huyz_cap,
                      join_entries_none hL_none, join_entries_none hR_none]
                · rw [join_entries_some_le hxy huxy_cap, join_entries_some_gt hyz huyz_cap,
                      join_entries_none hL_none]; rfl
              · by_cases huyz_cap : uyz.length ≤ cap
                · rw [join_entries_some_gt hxy huxy_cap, join_entries_some_le hyz huyz_cap,
                      join_entries_none hR_none]; rfl
                · rw [join_entries_some_gt hxy huxy_cap, join_entries_some_gt hyz huyz_cap]; rfl

theorem join_idem {cap : Nat} (a : BoundedMapTop cap) : join a a = a := by
  cases a with
  | top => rfl
  | entries xs hxs hbx =>
    rw [join_entries_some_le (mergeMaps_idem hxs) hbx]

theorem leq_join_left {cap : Nat} (a b : BoundedMapTop cap) : leq a (join a b) = true := by
  cases a with
  | top => rfl
  | entries xs hxs hbx =>
    cases b with
    | top => rfl
    | entries ys hys hby =>
      cases hm : mergeMaps xs ys with
      | none => rw [join_entries_none hm]; rfl
      | some u =>
        by_cases hcap : u.length ≤ cap
        · rw [join_entries_some_le hm hcap, leq, mapSubsetBool_eq_true_iff]
          have ⟨_, _, hm_mem⟩ := mergeMaps_some_spec hxs hys hm
          intro kv hkv
          exact (hm_mem kv).mpr (Or.inl hkv)
        · rw [join_entries_some_gt hm hcap]; rfl

theorem leq_join_right {cap : Nat} (a b : BoundedMapTop cap) : leq b (join a b) = true := by
  rw [join_comm]
  exact leq_join_left b a

theorem join_lub {cap : Nat} (a b c : BoundedMapTop cap)
    (hac : leq a c = true) (hbc : leq b c = true) : leq (join a b) c = true := by
  cases c with
  | top => exact leq_top _
  | entries zs hzs hbz =>
    cases a with
    | top => simp [leq] at hac
    | entries xs hxs hbx =>
      cases b with
      | top => simp [leq] at hbc
      | entries ys hys hby =>
        rw [leq, mapSubsetBool_eq_true_iff] at hac hbc
        have hcons : MapsConsistent xs ys := fun k v1 v2 h1 h2 =>
          keysStrictlySorted_functional hzs (hac (k, v1) h1) (hbc (k, v2) h2)
        obtain ⟨u, hu⟩ := mergeMaps_isSome_of_consistent hxs hys hcons
        have ⟨hu_s, _, hu_m⟩ := mergeMaps_some_spec hxs hys hu
        have hu_sub : ∀ kv, kv ∈ u → kv ∈ zs := by
          intro kv hkv
          rcases (hu_m kv).mp hkv with hx | hy
          · exact hac kv hx
          · exact hbc kv hy
        have hu_cap : u.length ≤ cap :=
          Nat.le_trans (keysStrictlySorted_subset_length_le hu_s hzs hu_sub) hbz
        rw [join_entries_some_le hu hu_cap, leq, mapSubsetBool_eq_true_iff]
        exact hu_sub

theorem leq_iff_join_eq {cap : Nat} (a b : BoundedMapTop cap) :
    leq a b = true ↔ join a b = b := by
  constructor
  · intro hab
    exact leq_antisymm _ _ (join_lub a b b hab (leq_refl b)) (leq_join_right a b)
  · intro hjoin
    rw [← hjoin]
    exact leq_join_left a b

theorem rank_le {cap : Nat} (a : BoundedMapTop cap) : rank a ≤ cap + 1 := by
  cases a with
  | top => exact Nat.le_refl (cap + 1)
  | entries xs _ hbx => exact Nat.le_succ_of_le hbx

theorem rank_lt_of_strict_lt {cap : Nat} (a b : BoundedMapTop cap)
    (hle : leq a b = true) (hne : a ≠ b) : rank a < rank b := by
  cases a with
  | top =>
    cases b with
    | top => exact absurd rfl hne
    | entries _ _ _ => simp [leq] at hle
  | entries xs hxs hbx =>
    cases b with
    | top =>
      simp only [rank]
      omega
    | entries ys hys hby =>
      rw [leq, mapSubsetBool_eq_true_iff] at hle
      have hne_list : xs ≠ ys := fun heq => hne (entries_eq_iff.mpr heq)
      exact keysStrictlySorted_strict_subset_length_lt hxs hys hle hne_list

instance instBoundedJoinSemilattice (cap : Nat) :
    BoundedJoinSemilattice (BoundedMapTop cap) cap where
  leq := leq
  join := join
  bot := bot cap
  top := .top
  rank := rank
  leq_refl := leq_refl
  leq_antisymm := leq_antisymm
  leq_trans := leq_trans
  leq_bot := leq_bot
  leq_top := leq_top
  join_comm := join_comm
  join_assoc := join_assoc
  join_idem := join_idem
  leq_join_left := leq_join_left
  leq_join_right := leq_join_right
  join_lub := join_lub
  rank_le := rank_le
  rank_lt_of_strict_lt := rank_lt_of_strict_lt

/-- Finite height theorem for `BoundedMapTop cap`: any strictly ascending chain has length `≤ cap + 1`. -/
theorem strict_chain_length_le {cap k : Nat} (c : Fin (k + 1) → BoundedMapTop cap)
    (hchain : ∀ i : Fin k, leq (c i.castSucc) (c i.succ) = true ∧ c i.castSucc ≠ c i.succ) :
    k ≤ cap + 1 :=
  strict_chain_length_le_general (cap := cap) c hchain

/-- Schedule-invariance of `LVar` threshold reads instantiated for `BoundedMapTop cap`. -/
theorem lvar_threshold_read_schedule_invariant {cap : Nat}
    (t s0 s1 s2 : BoundedMapTop cap)
    (hr1 : Reachable (cap := cap) s0 s1)
    (hr2 : Reachable (cap := cap) s0 s2)
    (h1 : leq t s1 = true)
    (h2 : leq t s2 = true) :
    readThreshold (cap := cap) t s1 = some t ∧
    readThreshold (cap := cap) t s2 = some t ∧
    readThreshold (cap := cap) t s1 = readThreshold (cap := cap) t s2 :=
  lvar_reachable_threshold_reads_agree (cap := cap) t s0 s1 s2 hr1 hr2 h1 h2

end BoundedMapTop

/-! ============================================================================
    Part 4: Fail-Closed Negative Controls — Raw Truncation Counterexamples
    ============================================================================ -/

/-- Naive arrival-order raw truncation join for bounded sets: appends new elements
    from `ys` and silently drops anything past `cap` instead of transitioning to `#top`. -/
def rawTruncJoinSet (cap : Nat) (xs ys : List Nat) : List Nat :=
  (xs ++ ys.filter (fun y => !xs.contains y)).take cap

/-- **Negative Control 1 (`neg_raw_truncation_set_not_commutative`)**:
    Raw truncation with `cap = 2` violates commutativity on `a = [1, 2]` and `b = [3]`:
    `rawTruncJoinSet 2 [1, 2] [3] = [1, 2]` whereas `rawTruncJoinSet 2 [3] [1, 2] = [3, 1]`.
    Even as unordered sets, they contain different elements (`2 ∈ left ∧ 2 ∉ right`,
    `3 ∉ left ∧ 3 ∈ right`). -/
theorem neg_raw_truncation_set_not_commutative :
    let a : List Nat := [1, 2]
    let b : List Nat := [3]
    rawTruncJoinSet 2 a b = [1, 2] ∧
    rawTruncJoinSet 2 b a = [3, 1] ∧
    rawTruncJoinSet 2 a b ≠ rawTruncJoinSet 2 b a ∧
    (2 ∈ rawTruncJoinSet 2 a b ∧ 2 ∉ rawTruncJoinSet 2 b a) ∧
    (3 ∉ rawTruncJoinSet 2 a b ∧ 3 ∈ rawTruncJoinSet 2 b a) := by
  decide

/-- **Negative Control 2 (`neg_raw_truncation_set_lvar_schedule_diverges`)**:
    Because raw truncation is non-commutative, two permuted `LVar` put schedules
    `[[1, 2], [3]]` vs `[[3], [1, 2]]` from `[]` produce divergent threshold reads for
    threshold `t = [3]` (`none ≠ some [3]`). -/
theorem neg_raw_truncation_set_lvar_schedule_diverges :
    let readRaw (t s : List Nat) : Option (List Nat) :=
      if listSubsetBool t s then some t else none
    let s1 := ([([1, 2] : List Nat), [3]]).foldl (rawTruncJoinSet 2) []
    let s2 := ([([3] : List Nat), [1, 2]]).foldl (rawTruncJoinSet 2) []
    readRaw [3] s1 = none ∧
    readRaw [3] s2 = some [3] ∧
    readRaw [3] s1 ≠ readRaw [3] s2 := by
  decide

/-- Naive arrival-order raw truncation join for bounded maps: keeps first `cap` entries. -/
def rawTruncJoinMap (cap : Nat) (xs ys : List (Nat × Nat)) : List (Nat × Nat) :=
  (xs ++ ys.filter (fun kv => !(xs.any (fun p => p.1 == kv.1)))).take cap

/-- **Negative Control 3 (`neg_raw_truncation_map_not_commutative`)**:
    Raw map truncation with `cap = 1` violates commutativity on `[(1, 10)]` and `[(2, 20)]`. -/
theorem neg_raw_truncation_map_not_commutative :
    let a : List (Nat × Nat) := [(1, 10)]
    let b : List (Nat × Nat) := [(2, 20)]
    rawTruncJoinMap 1 a b = [(1, 10)] ∧
    rawTruncJoinMap 1 b a = [(2, 20)] ∧
    rawTruncJoinMap 1 a b ≠ rawTruncJoinMap 1 b a := by
  decide

/-- Even sorted truncation `(sortedUnion xs ys).take cap` fails semilattice soundness:
    it violates the upper-bound axiom (`b ⊈ join a b`) AND causes an `LVar` threshold read
    to retract from `some [2]` back to `none` after a later `put [0]`. -/
def sortedTruncJoinSet (cap : Nat) (xs ys : List Nat) : List Nat :=
  (sortedUnion xs ys).take cap

/-- **Negative Control 4 (`neg_sorted_truncation_violates_upper_bound_and_retracts_threshold`)**:
    Sorted truncation with `cap = 2` drops `3` when joining `[1, 2]` with `[3]` (violating
    `leq b (join a b)`), and evicts `2` when joining `[1, 2]` with `[0]` (retracting
    threshold read `[2]` from `some [2]` to `none`). -/
theorem neg_sorted_truncation_violates_upper_bound_and_retracts_threshold :
    let readRaw (t s : List Nat) : Option (List Nat) :=
      if listSubsetBool t s then some t else none
    listSubsetBool [3] (sortedTruncJoinSet 2 [1, 2] [3]) = false ∧
    readRaw [2] [1, 2] = some [2] ∧
    readRaw [2] (sortedTruncJoinSet 2 [1, 2] [0]) = none := by
  have h1 : sortedUnion [1, 2] [3] = [1, 2, 3] := by simp [sortedUnion]
  have h2 : sortedUnion [1, 2] [0] = [0, 1, 2] := by simp [sortedUnion]
  simp [sortedTruncJoinSet, h1, h2, listSubsetBool]

/-! ============================================================================
    Zero-Trust Axiom Verification Guards
    ============================================================================ -/

/--
info: 'ZedVerify.CalmBoundedTopLatticeSound.BoundedSetTop.join_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBoundedTopLatticeSound.BoundedSetTop.join_assoc

/--
info: 'ZedVerify.CalmBoundedTopLatticeSound.BoundedSetTop.strict_chain_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBoundedTopLatticeSound.BoundedSetTop.strict_chain_length_le

/--
info: 'ZedVerify.CalmBoundedTopLatticeSound.BoundedSetTop.lvar_threshold_read_schedule_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBoundedTopLatticeSound.BoundedSetTop.lvar_threshold_read_schedule_invariant

/--
info: 'ZedVerify.CalmBoundedTopLatticeSound.BoundedMapTop.join_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBoundedTopLatticeSound.BoundedMapTop.join_assoc

/--
info: 'ZedVerify.CalmBoundedTopLatticeSound.BoundedMapTop.strict_chain_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBoundedTopLatticeSound.BoundedMapTop.strict_chain_length_le

/--
info: 'ZedVerify.CalmBoundedTopLatticeSound.BoundedMapTop.lvar_threshold_read_schedule_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBoundedTopLatticeSound.BoundedMapTop.lvar_threshold_read_schedule_invariant

/--
info: 'ZedVerify.CalmBoundedTopLatticeSound.lvar_applyPuts_perm_readThreshold_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CalmBoundedTopLatticeSound.lvar_applyPuts_perm_readThreshold_eq

/--
info: 'ZedVerify.CalmBoundedTopLatticeSound.neg_raw_truncation_set_not_commutative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CalmBoundedTopLatticeSound.neg_raw_truncation_set_not_commutative

end ZedVerify.CalmBoundedTopLatticeSound
