/-
  Zero-Trust Lean 4 Formal Soundness Proof:
  Coreutils Stable Merge-Sort over Total Preorders —
  Sortedness, Permutation Conservation, Equal-Key Stability,
  Original-Index Relative-Order Preservation, and Negative Controls
  (`verify/lean/W104CuSortStableSound.lean`)

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W104CuSortStableSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/W104CuSortStableSound.lean
-/

namespace ZedVerify.W104CuSortStableSound

/-! ## Part 1: Total Preorders & Key-Projected Preorders -/

/-- Decidable total preorder on `α` given by a reflexive, transitive, total Boolean `le`. -/
structure TotalPreorder (α : Type u) where
  le : α → α → Bool
  refl : ∀ a, le a a = true
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  total : ∀ a b, le a b = true ∨ le b a = true

namespace TotalPreorder

/-- Preorder equivalence: `a` and `b` have equivalent keys iff `a ≤ b` and `b ≤ a`. -/
def equiv (ord : TotalPreorder α) (a b : α) : Bool :=
  ord.le a b && ord.le b a

/-- Strict preorder relation: `a < b` iff `¬(b ≤ a)`. -/
def lt (ord : TotalPreorder α) (a b : α) : Bool :=
  !ord.le b a

theorem equiv_refl (ord : TotalPreorder α) (a : α) : ord.equiv a a = true := by
  simp [equiv, ord.refl]

theorem equiv_symm (ord : TotalPreorder α) (a b : α) : ord.equiv a b = ord.equiv b a := by
  simp [equiv, Bool.and_comm]

theorem equiv_trans (ord : TotalPreorder α) {a b c : α}
    (hab : ord.equiv a b = true) (hbc : ord.equiv b c = true) :
    ord.equiv a c = true := by
  simp only [equiv, Bool.and_eq_true] at hab hbc ⊢
  exact ⟨ord.trans a b c hab.1 hbc.1, ord.trans c b a hbc.2 hab.2⟩

theorem le_of_not_le (ord : TotalPreorder α) {a b : α} (h : ord.le a b = false) :
    ord.le b a = true := by
  rcases ord.total a b with h1 | h2
  · rw [h] at h1
    cases h1
  · exact h2

theorem not_equiv_of_gt (ord : TotalPreorder α) {x y k z : α}
    (hxy : ord.le x y = false) (hyk : ord.equiv y k = true) (hxz : ord.le x z = true) :
    ord.equiv z k = false := by
  cases hzk : ord.equiv z k
  · rfl
  · simp only [equiv, Bool.and_eq_true] at hyk hzk
    have hxy' : ord.le x y = true :=
      ord.trans x k y (ord.trans x z k hxz hzk.1) hyk.2
    rw [hxy] at hxy'
    cases hxy'

theorem le_of_equiv_left (ord : TotalPreorder α) {a b c : α}
    (hab : ord.equiv a b = true) (hbc : ord.le b c = true) : ord.le a c = true := by
  simp only [equiv, Bool.and_eq_true] at hab
  exact ord.trans a b c hab.1 hbc

theorem le_of_equiv_right (ord : TotalPreorder α) {a b c : α}
    (hab : ord.le a b = true) (hbc : ord.equiv b c = true) : ord.le a c = true := by
  simp only [equiv, Bool.and_eq_true] at hbc
  exact ord.trans a b c hab hbc.1

/-- Pull back a total preorder along a key-extraction function `key : β → α`. -/
def onKey {α : Type u} {β : Type v} (key : β → α) (ord : TotalPreorder α) : TotalPreorder β where
  le a b := ord.le (key a) (key b)
  refl a := ord.refl (key a)
  trans a b c hab hbc := ord.trans (key a) (key b) (key c) hab hbc
  total a b := ord.total (key a) (key b)

theorem onKey_equiv {α : Type u} {β : Type v} (key : β → α) (ord : TotalPreorder α) (a b : β) :
    (ord.onKey key).equiv a b = ord.equiv (key a) (key b) := rfl

/-- Standard total preorder on `Nat`. -/
def natOrder : TotalPreorder Nat where
  le a b := decide (a ≤ b)
  refl a := by simp
  trans a b c hab hbc := by
    simp only [decide_eq_true_eq] at hab hbc ⊢
    omega
  total a b := by
    by_cases h : a ≤ b
    · left; simp [h]
    · right; simp; omega

/-- Standard total preorder on `Int`. -/
def intOrder : TotalPreorder Int where
  le a b := decide (a ≤ b)
  refl a := by simp
  trans a b c hab hbc := by
    simp only [decide_eq_true_eq] at hab hbc ⊢
    omega
  total a b := by
    by_cases h : a ≤ b
    · left; simp [h]
    · right; simp; omega

end TotalPreorder

/-! ## Part 2: Stable Top-Down Merge Sort -/

section Core
variable {α : Type u}

/-- Stable two-way merge: when `ord.le x y = true` (including equal/equivalent keys),
    emit `x` from the left run first to preserve original relative order. -/
def merge (ord : TotalPreorder α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if ord.le x y then
        x :: merge ord xs (y :: ys)
      else
        y :: merge ord (x :: xs) ys

/-- Contiguous-split top-down merge sort (`xs.take mid ++ xs.drop mid = xs`). -/
def mergeSort (ord : TotalPreorder α) (xs : List α) : List α :=
  if _h : xs.length ≤ 1 then
    xs
  else
    let mid := xs.length / 2
    merge ord (mergeSort ord (xs.take mid)) (mergeSort ord (xs.drop mid))
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

theorem merge_nil_left (ord : TotalPreorder α) (ys : List α) :
    merge ord [] ys = ys := by
  simp [merge]

theorem merge_nil_right (ord : TotalPreorder α) (xs : List α) :
    merge ord xs [] = xs := by
  cases xs <;> simp [merge]

theorem merge_length (ord : TotalPreorder α) :
    ∀ xs ys : List α, (merge ord xs ys).length = xs.length + ys.length
  | [], ys => by simp [merge_nil_left]
  | x :: xs, [] => by simp [merge_nil_right]
  | x :: xs, y :: ys => by
      simp only [merge]
      split
      · simp [merge_length ord xs (y :: ys)]
        omega
      · simp [merge_length ord (x :: xs) ys]
        omega

theorem mergeSort_length (ord : TotalPreorder α) (xs : List α) :
    (mergeSort ord xs).length = xs.length := by
  unfold mergeSort
  split
  · rfl
  · dsimp only
    rw [merge_length, mergeSort_length ord (xs.take (xs.length / 2)),
        mergeSort_length ord (xs.drop (xs.length / 2))]
    simp only [List.length_take, List.length_drop]
    omega
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

/-! ## Part 3: Sortedness & Pairwise Characterization -/

/-- Adjacent sortedness predicate for lists under `ord`. -/
inductive Sorted (ord : TotalPreorder α) : List α → Prop
  | nil : Sorted ord []
  | singleton (x : α) : Sorted ord [x]
  | cons {x y : α} {rest : List α} :
      ord.le x y = true → Sorted ord (y :: rest) → Sorted ord (x :: y :: rest)

theorem sorted_tail {ord : TotalPreorder α} {x : α} {xs : List α}
    (h : Sorted ord (x :: xs)) : Sorted ord xs := by
  cases h with
  | singleton _ => exact Sorted.nil
  | cons _ htail => exact htail

theorem sorted_cons_of_all {ord : TotalPreorder α} {x : α} {xs : List α}
    (hall : ∀ y ∈ xs, ord.le x y = true) (hxs : Sorted ord xs) : Sorted ord (x :: xs) := by
  cases xs with
  | nil => exact Sorted.singleton x
  | cons y _ => exact Sorted.cons (hall y List.mem_cons_self) hxs

theorem sorted_all_le {ord : TotalPreorder α} :
    ∀ {x : α} {xs : List α}, Sorted ord (x :: xs) → ∀ y ∈ xs, ord.le x y = true
  | _, [], _, _, hmem => by cases hmem
  | x, z :: rest, h, y, hmem => by
      cases h with
      | cons hxz htail =>
          cases hmem with
          | head => exact hxz
          | tail _ hmem' =>
              exact ord.trans x z y hxz (sorted_all_le htail y hmem')

theorem sorted_iff_pairwise (ord : TotalPreorder α) :
    ∀ xs : List α, Sorted ord xs ↔ List.Pairwise (fun a b => ord.le a b = true) xs
  | [] => ⟨fun _ => List.Pairwise.nil, fun _ => Sorted.nil⟩
  | [x] => ⟨fun _ => List.pairwise_singleton _ x, fun _ => Sorted.singleton x⟩
  | x :: y :: rest => by
      constructor
      · intro h
        have hall : ∀ z ∈ y :: rest, ord.le x z = true := sorted_all_le h
        have htail : List.Pairwise (fun a b => ord.le a b = true) (y :: rest) :=
          (sorted_iff_pairwise ord (y :: rest)).mp (sorted_tail h)
        exact List.Pairwise.cons hall htail
      · intro h
        cases h with
        | cons hall htail =>
            exact Sorted.cons (hall y List.mem_cons_self)
              ((sorted_iff_pairwise ord (y :: rest)).mpr htail)

theorem sorted_of_length_le_one {ord : TotalPreorder α} {xs : List α} (h : xs.length ≤ 1) :
    Sorted ord xs := by
  cases xs with
  | nil => exact Sorted.nil
  | cons x rest =>
      cases rest with
      | nil => exact Sorted.singleton x
      | cons _ _ => simp at h

theorem merge_mem (ord : TotalPreorder α) :
    ∀ (xs ys : List α) (z : α), z ∈ merge ord xs ys ↔ z ∈ xs ∨ z ∈ ys
  | [], ys, z => by simp [merge_nil_left]
  | x :: xs, [], z => by simp [merge_nil_right]
  | x :: xs, y :: ys, z => by
      simp only [merge]
      split
      · simp only [List.mem_cons, merge_mem ord xs (y :: ys) z]
        constructor
        · intro h
          rcases h with rfl | hxs | rfl | hys
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr hxs)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hys)
        · intro h
          rcases h with (rfl | hxs) | (rfl | hys)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hxs)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr hys))
      · simp only [List.mem_cons, merge_mem ord (x :: xs) ys z]
        constructor
        · intro h
          rcases h with rfl | (rfl | hxs) | hys
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr hxs)
          · exact Or.inr (Or.inr hys)
        · intro h
          rcases h with (rfl | hxs) | (rfl | hys)
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inr hxs))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hys)

theorem merge_sorted (ord : TotalPreorder α) :
    ∀ {xs ys : List α}, Sorted ord xs → Sorted ord ys → Sorted ord (merge ord xs ys)
  | [], ys, _, hys => by simpa [merge_nil_left] using hys
  | x :: xs, [], hxs, _ => by simpa [merge_nil_right] using hxs
  | x :: xs, y :: ys, hxs, hys => by
      simp only [merge]
      split
      · rename_i hxy
        have htail : Sorted ord (merge ord xs (y :: ys)) :=
          merge_sorted ord (sorted_tail hxs) hys
        apply sorted_cons_of_all _ htail
        intro z hz
        rw [merge_mem] at hz
        rcases hz with hzx | hzy
        · exact sorted_all_le hxs z hzx
        · cases hzy with
          | head => exact hxy
          | tail _ hzy' => exact ord.trans x y z hxy (sorted_all_le hys z hzy')
      · rename_i hxy
        have hxy_false : ord.le x y = false := Bool.eq_false_iff.mpr hxy
        have hyx : ord.le y x = true := ord.le_of_not_le hxy_false
        have htail : Sorted ord (merge ord (x :: xs) ys) :=
          merge_sorted ord hxs (sorted_tail hys)
        apply sorted_cons_of_all _ htail
        intro z hz
        rw [merge_mem] at hz
        rcases hz with hzx | hzy
        · cases hzx with
          | head => exact hyx
          | tail _ hzx' => exact ord.trans y x z hyx (sorted_all_le hxs z hzx')
        · exact sorted_all_le hys z hzy

/-- Theorem 1: `mergeSort` always returns a `Sorted` list under `ord`. -/
theorem mergeSort_sorted (ord : TotalPreorder α) (xs : List α) :
    Sorted ord (mergeSort ord xs) := by
  unfold mergeSort
  split
  · rename_i h
    exact sorted_of_length_le_one h
  · exact merge_sorted ord
      (mergeSort_sorted ord (xs.take (xs.length / 2)))
      (mergeSort_sorted ord (xs.drop (xs.length / 2)))
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- Corollary: `mergeSort` output satisfies `List.Pairwise (ord.le · · = true)`. -/
theorem mergeSort_pairwise_le (ord : TotalPreorder α) (xs : List α) :
    List.Pairwise (fun a b => ord.le a b = true) (mergeSort ord xs) :=
  (sorted_iff_pairwise ord (mergeSort ord xs)).mp (mergeSort_sorted ord xs)

theorem sorted_append_left {ord : TotalPreorder α} {xs ys : List α}
    (h : Sorted ord (xs ++ ys)) : Sorted ord xs := by
  rw [sorted_iff_pairwise] at h ⊢
  exact (List.pairwise_append.mp h).1

theorem sorted_append_right {ord : TotalPreorder α} {xs ys : List α}
    (h : Sorted ord (xs ++ ys)) : Sorted ord ys := by
  rw [sorted_iff_pairwise] at h ⊢
  exact (List.pairwise_append.mp h).2.1

theorem merge_eq_append_of_all_le (ord : TotalPreorder α) :
    ∀ {xs ys : List α}, (∀ x ∈ xs, ∀ y ∈ ys, ord.le x y = true) →
      merge ord xs ys = xs ++ ys
  | [], ys, _ => by simp [merge_nil_left]
  | x :: xs, [], _ => by simp [merge_nil_right]
  | x :: xs, y :: ys, hall => by
      have hxy : ord.le x y = true := hall x List.mem_cons_self y List.mem_cons_self
      simp only [merge, hxy, ↓reduceIte, List.cons_append]
      congr 1
      apply merge_eq_append_of_all_le ord
      intro a ha b hb
      exact hall a (List.mem_cons_of_mem x ha) b hb

/-- Theorem 2: `mergeSort` is the identity on already-sorted inputs. -/
theorem mergeSort_of_sorted (ord : TotalPreorder α) (xs : List α) (hxs : Sorted ord xs) :
    mergeSort ord xs = xs := by
  unfold mergeSort
  split
  · rfl
  · dsimp only
    have hsplit : xs.take (xs.length / 2) ++ xs.drop (xs.length / 2) = xs :=
      List.take_append_drop (xs.length / 2) xs
    have hxs_split : Sorted ord (xs.take (xs.length / 2) ++ xs.drop (xs.length / 2)) := by
      rw [hsplit]
      exact hxs
    have hL : Sorted ord (xs.take (xs.length / 2)) := sorted_append_left hxs_split
    have hR : Sorted ord (xs.drop (xs.length / 2)) := sorted_append_right hxs_split
    rw [mergeSort_of_sorted ord (xs.take (xs.length / 2)) hL,
        mergeSort_of_sorted ord (xs.drop (xs.length / 2)) hR]
    have hall : ∀ a ∈ xs.take (xs.length / 2), ∀ b ∈ xs.drop (xs.length / 2),
        ord.le a b = true := by
      have hp := (sorted_iff_pairwise ord _).mp hxs_split
      exact (List.pairwise_append.mp hp).2.2
    rw [merge_eq_append_of_all_le ord hall, hsplit]
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- Corollary: `mergeSort` is idempotent. -/
theorem mergeSort_idempotent (ord : TotalPreorder α) (xs : List α) :
    mergeSort ord (mergeSort ord xs) = mergeSort ord xs :=
  mergeSort_of_sorted ord (mergeSort ord xs) (mergeSort_sorted ord xs)

/-! ## Part 4: Permutation & Multiplicity Conservation -/

/-- Self-contained inductive list permutation relation (zero external imports). -/
inductive Perm : List α → List α → Prop
  | nil : Perm [] []
  | cons (x : α) {l₁ l₂ : List α} : Perm l₁ l₂ → Perm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : Perm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : Perm l₁ l₂ → Perm l₂ l₃ → Perm l₁ l₃

theorem Perm.refl : ∀ l : List α, Perm l l
  | [] => Perm.nil
  | x :: xs => Perm.cons x (Perm.refl xs)

theorem Perm.symm {l₁ l₂ : List α} (h : Perm l₁ l₂) : Perm l₂ l₁ := by
  induction h with
  | nil => exact Perm.nil
  | cons x _ ih => exact Perm.cons x ih
  | swap x y l => exact Perm.swap y x l
  | trans _ _ ih₁ ih₂ => exact Perm.trans ih₂ ih₁

theorem Perm.append_left (l : List α) {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    Perm (l ++ l₁) (l ++ l₂) := by
  induction l with
  | nil => exact h
  | cons x xs ih => exact Perm.cons x ih

theorem Perm.append_right {l₁ l₂ : List α} (h : Perm l₁ l₂) (l : List α) :
    Perm (l₁ ++ l) (l₂ ++ l) := by
  induction h with
  | nil => exact Perm.refl l
  | cons x _ ih => exact Perm.cons x ih
  | swap x y xs => exact Perm.swap x y (xs ++ l)
  | trans _ _ ih₁ ih₂ => exact Perm.trans ih₁ ih₂

theorem Perm.append {l₁ l₂ r₁ r₂ : List α} (hl : Perm l₁ l₂) (hr : Perm r₁ r₂) :
    Perm (l₁ ++ r₁) (l₂ ++ r₂) :=
  Perm.trans (Perm.append_right hl r₁) (Perm.append_left l₂ hr)

theorem Perm.middle (x : α) : ∀ (l₁ l₂ : List α), Perm (x :: (l₁ ++ l₂)) (l₁ ++ x :: l₂)
  | [], _ => Perm.refl _
  | a :: as, l₂ =>
      Perm.trans (Perm.swap a x (as ++ l₂)) (Perm.cons a (Perm.middle x as l₂))

theorem Perm.length_eq {l₁ l₂ : List α} (h : Perm l₁ l₂) : l₁.length = l₂.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Perm.countP_eq (p : α → Bool) {l₁ l₂ : List α} (h : Perm l₁ l₂) :
    l₁.countP p = l₂.countP p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.countP_cons, ih]
  | swap x y l =>
      simp only [List.countP_cons]
      omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Perm.mem_iff {l₁ l₂ : List α} (h : Perm l₁ l₂) (a : α) : a ∈ l₁ ↔ a ∈ l₂ := by
  induction h with
  | nil => exact Iff.rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
      simp only [List.mem_cons]
      constructor
      · intro hm
        rcases hm with rfl | rfl | hl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hl)
      · intro hm
        rcases hm with rfl | rfl | hl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hl)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem merge_perm (ord : TotalPreorder α) :
    ∀ xs ys : List α, Perm (merge ord xs ys) (xs ++ ys)
  | [], ys => by simpa [merge_nil_left] using Perm.refl ys
  | x :: xs, [] => by simpa [merge_nil_right] using Perm.refl (x :: xs)
  | x :: xs, y :: ys => by
      simp only [merge]
      split
      · exact Perm.cons x (merge_perm ord xs (y :: ys))
      · exact Perm.trans
          (Perm.cons y (merge_perm ord (x :: xs) ys))
          (Perm.middle y (x :: xs) ys)

/-- Theorem 3: `mergeSort` output is a permutation of its input. -/
theorem mergeSort_perm (ord : TotalPreorder α) (xs : List α) :
    Perm (mergeSort ord xs) xs := by
  unfold mergeSort
  split
  · exact Perm.refl xs
  · dsimp only
    have hL : Perm (mergeSort ord (xs.take (xs.length / 2))) (xs.take (xs.length / 2)) :=
      mergeSort_perm ord (xs.take (xs.length / 2))
    have hR : Perm (mergeSort ord (xs.drop (xs.length / 2))) (xs.drop (xs.length / 2)) :=
      mergeSort_perm ord (xs.drop (xs.length / 2))
    have hm : Perm (merge ord (mergeSort ord (xs.take (xs.length / 2)))
                               (mergeSort ord (xs.drop (xs.length / 2))))
                   (mergeSort ord (xs.take (xs.length / 2)) ++
                    mergeSort ord (xs.drop (xs.length / 2))) :=
      merge_perm ord _ _
    have happ : Perm (mergeSort ord (xs.take (xs.length / 2)) ++
                      mergeSort ord (xs.drop (xs.length / 2)))
                     (xs.take (xs.length / 2) ++ xs.drop (xs.length / 2)) :=
      Perm.append hL hR
    rw [List.take_append_drop] at happ
    exact Perm.trans hm happ
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- Corollary: `mergeSort` preserves predicate counts `countP p`. -/
theorem mergeSort_countP (ord : TotalPreorder α) (p : α → Bool) (xs : List α) :
    (mergeSort ord xs).countP p = xs.countP p :=
  (mergeSort_perm ord xs).countP_eq p

/-- Corollary: `mergeSort` preserves exact element multiplicities. -/
theorem mergeSort_count [BEq α] (ord : TotalPreorder α) (xs : List α) (a : α) :
    (mergeSort ord xs).count a = xs.count a := by
  simp only [List.count]
  exact mergeSort_countP ord (· == a) xs

/-! ## Part 5: Equal-Key Stability (Equivalence-Class Filter Invariance & Relative Order) -/

theorem filter_eq_nil_of_all_false {p : α → Bool} :
    ∀ {xs : List α}, (∀ z ∈ xs, p z = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, hall => by
      have hx : p x = false := hall x List.mem_cons_self
      simp only [List.filter_cons, hx]
      exact filter_eq_nil_of_all_false (fun z hz => hall z (List.mem_cons_of_mem x hz))

theorem merge_filter_equiv (ord : TotalPreorder α) (k : α) :
    ∀ {xs ys : List α}, Sorted ord xs → Sorted ord ys →
      (merge ord xs ys).filter (fun z => ord.equiv z k) =
        xs.filter (fun z => ord.equiv z k) ++ ys.filter (fun z => ord.equiv z k)
  | [], ys, _, _ => by simp [merge_nil_left]
  | x :: xs, [], _, _ => by simp [merge_nil_right]
  | x :: xs, y :: ys, hxs, hys => by
      simp only [merge]
      split
      · rename_i hxy
        have ih := merge_filter_equiv ord k (sorted_tail hxs) hys
        cases hxk : ord.equiv x k
        · simp [List.filter_cons, hxk, ih]
        · simp [List.filter_cons, hxk, ih]
      · rename_i hxy
        have hxy_false : ord.le x y = false := Bool.eq_false_iff.mpr hxy
        have ih := merge_filter_equiv ord k hxs (sorted_tail hys)
        cases hyk : ord.equiv y k
        · simp [List.filter_cons, hyk, ih]
        · -- Since `x > y` and `y ≡ k`, every element in `x :: xs` is `≥ x > y ≡ k`,
          -- so no element in `x :: xs` is equivalent to `k`.
          have hno : ∀ z ∈ x :: xs, ord.equiv z k = false := by
            intro z hz
            have hxz : ord.le x z = true := by
              cases hz with
              | head => exact ord.refl x
              | tail _ hz' => exact sorted_all_le hxs z hz'
            exact ord.not_equiv_of_gt hxy_false hyk hxz
          have hfx : (x :: xs).filter (fun z => ord.equiv z k) = [] :=
            filter_eq_nil_of_all_false hno
          simp [hyk, ih, hfx]

/-- Theorem 4 (Equivalence-Class Stability): For every key `k`, filtering `mergeSort ord xs`
    to elements preorder-equivalent to `k` produces the exact same list (in the exact same
    order and multiplicity) as filtering the original input `xs`. -/
theorem mergeSort_stable_filter (ord : TotalPreorder α) (k : α) (xs : List α) :
    (mergeSort ord xs).filter (fun z => ord.equiv z k) =
      xs.filter (fun z => ord.equiv z k) := by
  unfold mergeSort
  split
  · rfl
  · dsimp only
    rw [merge_filter_equiv ord k
          (mergeSort_sorted ord (xs.take (xs.length / 2)))
          (mergeSort_sorted ord (xs.drop (xs.length / 2)))]
    rw [mergeSort_stable_filter ord k (xs.take (xs.length / 2)),
        mergeSort_stable_filter ord k (xs.drop (xs.length / 2))]
    rw [← List.filter_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

/-! ### Original-Index Tagging & Pairwise Relative-Order Preservation -/

/-- Tag each element of `xs` with its 0-based position starting at `start`. -/
def tagWithIndexFrom (start : Nat) : List α → List (α × Nat)
  | [] => []
  | x :: xs => (x, start) :: tagWithIndexFrom (start + 1) xs

/-- Tag each element of `xs` with its original 0-based index. -/
def tagWithIndex (xs : List α) : List (α × Nat) :=
  tagWithIndexFrom 0 xs

theorem tagWithIndexFrom_length (start : Nat) :
    ∀ xs : List α, (tagWithIndexFrom start xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [tagWithIndexFrom, tagWithIndexFrom_length (start + 1) xs]

theorem tagWithIndexFrom_map_fst (start : Nat) :
    ∀ xs : List α, (tagWithIndexFrom start xs).map Prod.fst = xs
  | [] => rfl
  | x :: xs => by simp [tagWithIndexFrom, tagWithIndexFrom_map_fst (start + 1) xs]

theorem tagWithIndex_map_fst (xs : List α) :
    (tagWithIndex xs).map Prod.fst = xs :=
  tagWithIndexFrom_map_fst 0 xs

theorem tagWithIndexFrom_snd_ge (start : Nat) :
    ∀ {xs : List α} {p : α × Nat}, p ∈ tagWithIndexFrom start xs → start ≤ p.2
  | [], _, h => by cases h
  | x :: xs, p, h => by
      simp only [tagWithIndexFrom, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Nat.le_refl start
      · have hge := tagWithIndexFrom_snd_ge (start + 1) hmem
        omega

theorem tagWithIndexFrom_pairwise_lt (start : Nat) :
    ∀ xs : List α, List.Pairwise (fun a b => a.2 < b.2) (tagWithIndexFrom start xs)
  | [] => List.Pairwise.nil
  | x :: xs => by
      simp only [tagWithIndexFrom]
      apply List.Pairwise.cons
      · intro p hp
        have hge := tagWithIndexFrom_snd_ge (start + 1) hp
        omega
      · exact tagWithIndexFrom_pairwise_lt (start + 1) xs

theorem tagWithIndex_pairwise_lt (xs : List α) :
    List.Pairwise (fun a b => a.2 < b.2) (tagWithIndex xs) :=
  tagWithIndexFrom_pairwise_lt 0 xs

theorem pairwise_filter {R : α → α → Prop} {p : α → Bool} :
    ∀ {xs : List α}, List.Pairwise R xs → List.Pairwise R (xs.filter p)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
      cases h with
      | cons hall htail =>
          simp only [List.filter_cons]
          split
          · apply List.Pairwise.cons
            · intro y hy
              exact hall y (List.mem_filter.mp hy).1
            · exact pairwise_filter htail
          · exact pairwise_filter htail

/-- Helper: if `a` and `b` appear in order in `ys` with `ord.equiv a b = true`,
    and every equivalence class `ys.filter (ord.equiv · k)` is pairwise `R`,
    then `R a b` holds. -/
theorem pairwise_rel_of_filter_pairwise {ord : TotalPreorder α} {R : α → α → Prop} :
    ∀ {ys : List α},
      (∀ k : α, List.Pairwise R (ys.filter (fun z => ord.equiv z k))) →
      List.Pairwise (fun a b => ord.equiv a b = true → R a b) ys
  | [], _ => List.Pairwise.nil
  | x :: ys, hfilt => by
      apply List.Pairwise.cons
      · intro y hy hxy
        have hfx := hfilt x
        simp only [List.filter_cons, ord.equiv_refl x, ↓reduceIte] at hfx
        cases hfx with
        | cons hall _ =>
            have hy_mem : y ∈ ys.filter (fun z => ord.equiv z x) := by
              rw [List.mem_filter]
              exact ⟨hy, by rw [ord.equiv_symm]; exact hxy⟩
            exact hall y hy_mem
      · apply pairwise_rel_of_filter_pairwise
        intro k
        have hfk := hfilt k
        simp only [List.filter_cons] at hfk
        split at hfk
        · cases hfk with
          | cons _ htail => exact htail
        · exact hfk

/-- Theorem 5 (Pairwise Original-Index Stability): Sorting `tagWithIndex xs` under
    `ord.onKey Prod.fst` strictly preserves original input order (`a.2 < b.2`) for
    every pair of equivalent-key elements. -/
theorem mergeSort_stable_pairwise_index (ord : TotalPreorder α) (xs : List α) :
    List.Pairwise (fun a b => ord.equiv a.1 b.1 = true → a.2 < b.2)
      (mergeSort (ord.onKey Prod.fst) (tagWithIndex xs)) := by
  let ordTag := ord.onKey (Prod.fst : α × Nat → α)
  apply pairwise_rel_of_filter_pairwise (ord := ordTag)
  intro k
  rw [mergeSort_stable_filter ordTag k (tagWithIndex xs)]
  exact pairwise_filter (tagWithIndex_pairwise_lt xs)

theorem pairwise_getElem {R : α → α → Prop} :
    ∀ {xs : List α}, List.Pairwise R xs →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → R xs[i] xs[j]
  | [], _, _, _, hi, _, _ => by simp at hi
  | x :: xs, h, 0, j + 1, _, hj, _ => by
      cases h with
      | cons hall _ =>
          have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
          exact hall (xs[j]'hj') (List.getElem_mem hj')
  | x :: xs, h, i + 1, j + 1, hi, hj, hij => by
      cases h with
      | cons _ htail =>
          exact pairwise_getElem htail i j
            (Nat.lt_of_succ_lt_succ hi)
            (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hij)

/-- Theorem 6 (Indexed Relative-Order Stability): For any two output indices `i < j` in
    `ys = mergeSort (ord.onKey Prod.fst) (tagWithIndex xs)`, if `ys[i]` and `ys[j]` have
    equivalent keys, then `ys[i]` appeared strictly earlier than `ys[j]` in `xs`. -/
theorem mergeSort_stable_index (ord : TotalPreorder α) (xs : List α)
    (i j : Nat)
    (hi : i < (mergeSort (ord.onKey Prod.fst) (tagWithIndex xs)).length)
    (hj : j < (mergeSort (ord.onKey Prod.fst) (tagWithIndex xs)).length)
    (hij : i < j)
    (heq : ord.equiv
      (mergeSort (ord.onKey Prod.fst) (tagWithIndex xs))[i].1
      (mergeSort (ord.onKey Prod.fst) (tagWithIndex xs))[j].1 = true) :
    (mergeSort (ord.onKey Prod.fst) (tagWithIndex xs))[i].2 <
    (mergeSort (ord.onKey Prod.fst) (tagWithIndex xs))[j].2 :=
  pairwise_getElem (mergeSort_stable_pairwise_index ord xs) i j hi hj hij heq

/-- Map-commutation for `merge` along a key-preserving projection `f`. -/
theorem merge_map_onKey {β : Type v} (f : β → α) (ord : TotalPreorder α) :
    ∀ xs ys : List β,
      (merge (ord.onKey f) xs ys).map f = merge ord (xs.map f) (ys.map f)
  | [], ys => by simp [merge_nil_left]
  | x :: xs, [] => by simp [merge_nil_right]
  | x :: xs, y :: ys => by
      simp only [merge, List.map_cons]
      have hle : (ord.onKey f).le x y = ord.le (f x) (f y) := rfl
      rw [hle]
      split
      · simp only [List.map_cons]
        congr 1
        simpa [List.map_cons] using merge_map_onKey f ord xs (y :: ys)
      · simp only [List.map_cons]
        congr 1
        simpa [List.map_cons] using merge_map_onKey f ord (x :: xs) ys

/-- Map-commutation for `mergeSort` along a key-preserving projection `f`. -/
theorem mergeSort_map_onKey {β : Type v} (f : β → α) (ord : TotalPreorder α) (xs : List β) :
    (mergeSort (ord.onKey f) xs).map f = mergeSort ord (xs.map f) := by
  unfold mergeSort
  simp only [List.length_map]
  split
  · rfl
  · rw [merge_map_onKey f ord,
        mergeSort_map_onKey f ord (xs.take (xs.length / 2)),
        mergeSort_map_onKey f ord (xs.drop (xs.length / 2)),
        List.map_take, List.map_drop]
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- Corollary: Tagging with original indices does not alter the sorted sequence of elements. -/
theorem mergeSort_tagWithIndex_map_fst (ord : TotalPreorder α) (xs : List α) :
    (mergeSort (ord.onKey Prod.fst) (tagWithIndex xs)).map Prod.fst = mergeSort ord xs := by
  rw [mergeSort_map_onKey Prod.fst ord (tagWithIndex xs), tagWithIndex_map_fst]

/-- Master Soundness Specification: `mergeSort` over any `TotalPreorder` simultaneously
    guarantees sortedness, permutation conservation, equivalence-class filter invariance,
    original-index relative-order preservation, and idempotence on sorted inputs. -/
theorem mergeSort_sound (ord : TotalPreorder α) (xs : List α) :
    Sorted ord (mergeSort ord xs) ∧
    Perm (mergeSort ord xs) xs ∧
    (∀ k : α, (mergeSort ord xs).filter (fun z => ord.equiv z k) =
              xs.filter (fun z => ord.equiv z k)) ∧
    List.Pairwise (fun a b => ord.equiv a.1 b.1 = true → a.2 < b.2)
      (mergeSort (ord.onKey Prod.fst) (tagWithIndex xs)) ∧
    (Sorted ord xs → mergeSort ord xs = xs) :=
  ⟨mergeSort_sorted ord xs,
   mergeSort_perm ord xs,
   fun k => mergeSort_stable_filter ord k xs,
   mergeSort_stable_pairwise_index ord xs,
   mergeSort_of_sorted ord xs⟩

/-- Keyed-Record Stability Corollary (e.g., `cu_sort` lines keyed by extracted sort key):
    for any key extractor `key : β → α` and antisymmetric key order, filtering by exact key
    equality is invariant under `mergeSort (ord.onKey key)`. -/
theorem mergeSort_stable_filter_eq_key {β : Type v} [BEq α] [LawfulBEq α]
    (key : β → α) (ord : TotalPreorder α)
    (hanti : ∀ a b, ord.equiv a b = true → a = b)
    (k : α) (xs : List β) :
    (mergeSort (ord.onKey key) xs).filter (fun z => key z == k) =
      xs.filter (fun z => key z == k) := by
  cases xs with
  | nil => simp [mergeSort]
  | cons x0 rest =>
      by_cases hex : ∃ w ∈ x0 :: rest, key w = k
      · rcases hex with ⟨w, _, hw⟩
        have hpred : ∀ z : β, (key z == k) = (ord.onKey key).equiv z w := by
          intro z
          rw [TotalPreorder.onKey_equiv, hw]
          cases hzk : (key z == k)
          · cases heq : ord.equiv (key z) k
            · rfl
            · have hk : key z = k := hanti (key z) k heq
              simp [hk] at hzk
          · have hk : key z = k := beq_iff_eq.mp hzk
            rw [hk, ord.equiv_refl]
        have hfun : (fun z : β => key z == k) = (fun z => (ord.onKey key).equiv z w) :=
          funext hpred
        rw [hfun]
        exact mergeSort_stable_filter (ord.onKey key) w (x0 :: rest)
      · have hnone_in : ∀ z ∈ x0 :: rest, (key z == k) = false := by
          intro z hz
          cases hzk : (key z == k)
          · rfl
          · exact False.elim (hex ⟨z, hz, beq_iff_eq.mp hzk⟩)
        have hnone_out : ∀ z ∈ mergeSort (ord.onKey key) (x0 :: rest), (key z == k) = false := by
          intro z hz
          have hz_in : z ∈ x0 :: rest :=
            ((mergeSort_perm (ord.onKey key) (x0 :: rest)).mem_iff z).mp hz
          exact hnone_in z hz_in
        rw [filter_eq_nil_of_all_false hnone_out, filter_eq_nil_of_all_false hnone_in]

end Core

/-! ## Part 6: Negative-Control Counterexamples (Necessity of Invariants & Preconditions) -/

section NegativeControls

/-- Control 1: Unstable merge using strict `<` (`!ord.le y x`) instead of `≤` (`ord.le x y`). -/
def strictMerge (ord : TotalPreorder α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if !ord.le y x then
        x :: strictMerge ord xs (y :: ys)
      else
        y :: strictMerge ord (x :: xs) ys

def strictMergeSort (ord : TotalPreorder α) (xs : List α) : List α :=
  if _h : xs.length ≤ 1 then
    xs
  else
    let mid := xs.length / 2
    strictMerge ord (strictMergeSort ord (xs.take mid)) (strictMergeSort ord (xs.drop mid))
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

theorem strictMergeSort_single (ord : TotalPreorder α) (x : α) :
    strictMergeSort ord [x] = [x] := by
  unfold strictMergeSort
  simp

theorem strictMergeSort_pair (ord : TotalPreorder α) (x y : α) :
    strictMergeSort ord [x, y] = strictMerge ord [x] [y] := by
  unfold strictMergeSort
  simp [strictMergeSort_single]

/-- Negative Control 1: Replacing `≤` with strict `<` tie-breaking in `merge` breaks stability. -/
theorem strictMergeSort_not_stable :
    let ord := TotalPreorder.natOrder.onKey (Prod.fst : Nat × Nat → Nat)
    let xs : List (Nat × Nat) := [(1, 0), (1, 1)]
    (strictMergeSort ord xs).filter (fun z => ord.equiv z (1, 0)) ≠
      xs.filter (fun z => ord.equiv z (1, 0)) := by
  dsimp only
  rw [strictMergeSort_pair]
  simp [strictMerge, TotalPreorder.onKey, TotalPreorder.natOrder, TotalPreorder.equiv]

/-- Control 2: Non-contiguous alternating split (even/odd indices). -/
def splitAlt : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      let (ls, rs) := splitAlt rest
      (x :: ls, y :: rs)

theorem splitAlt_length_fst :
    ∀ xs : List α, (splitAlt xs).1.length = (xs.length + 1) / 2
  | [] => by simp [splitAlt]
  | [_] => by simp [splitAlt]
  | _ :: _ :: rest => by
      simp only [splitAlt, List.length_cons, splitAlt_length_fst rest]
      omega

theorem splitAlt_length_snd :
    ∀ xs : List α, (splitAlt xs).2.length = xs.length / 2
  | [] => by simp [splitAlt]
  | [_] => by simp [splitAlt]
  | _ :: _ :: rest => by
      simp only [splitAlt, List.length_cons, splitAlt_length_snd rest]
      omega

def altSplitMergeSort (ord : TotalPreorder α) (xs : List α) : List α :=
  if _h : xs.length ≤ 1 then
    xs
  else
    let p := splitAlt xs
    merge ord (altSplitMergeSort ord p.1) (altSplitMergeSort ord p.2)
termination_by xs.length
decreasing_by
  · rw [splitAlt_length_fst]; omega
  · rw [splitAlt_length_snd]; omega

theorem altSplitMergeSort_single (ord : TotalPreorder α) (x : α) :
    altSplitMergeSort ord [x] = [x] := by
  unfold altSplitMergeSort
  simp

theorem altSplitMergeSort_pair (ord : TotalPreorder α) (x y : α) :
    altSplitMergeSort ord [x, y] = merge ord [x] [y] := by
  unfold altSplitMergeSort
  simp [splitAlt, altSplitMergeSort_single]

theorem altSplitMergeSort_triple (ord : TotalPreorder α) (x y z : α) :
    altSplitMergeSort ord [x, y, z] = merge ord (merge ord [x] [z]) [y] := by
  unfold altSplitMergeSort
  simp [splitAlt, altSplitMergeSort_pair, altSplitMergeSort_single]

/-- Negative Control 2: Using a non-contiguous alternating split breaks stability even with
    the exact same stable `merge` function. -/
theorem altSplitMergeSort_not_stable :
    let ord := TotalPreorder.natOrder.onKey (Prod.fst : Nat × Nat → Nat)
    let xs : List (Nat × Nat) := [(2, 0), (1, 1), (1, 2)]
    (altSplitMergeSort ord xs).filter (fun z => ord.equiv z (1, 1)) ≠
      xs.filter (fun z => ord.equiv z (1, 1)) := by
  dsimp only
  rw [altSplitMergeSort_triple]
  simp [merge, TotalPreorder.onKey, TotalPreorder.natOrder, TotalPreorder.equiv]

/-- Raw merge/sort parameterized by an arbitrary unvalidated comparator `le : α → α → Bool`. -/
def rawMerge (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if le x y then
        x :: rawMerge le xs (y :: ys)
      else
        y :: rawMerge le (x :: xs) ys

def rawMergeSort (le : α → α → Bool) (xs : List α) : List α :=
  if _h : xs.length ≤ 1 then
    xs
  else
    let mid := xs.length / 2
    rawMerge le (rawMergeSort le (xs.take mid)) (rawMergeSort le (xs.drop mid))
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

theorem rawMergeSort_single (le : α → α → Bool) (x : α) :
    rawMergeSort le [x] = [x] := by
  unfold rawMergeSort
  simp

theorem rawMergeSort_pair (le : α → α → Bool) (x y : α) :
    rawMergeSort le [x, y] = rawMerge le [x] [y] := by
  unfold rawMergeSort
  simp [rawMergeSort_single]

theorem rawMergeSort_triple (le : α → α → Bool) (x y z : α) :
    rawMergeSort le [x, y, z] = rawMerge le [x] (rawMerge le [y] [z]) := by
  unfold rawMergeSort
  simp [rawMergeSort_single, rawMergeSort_pair]

/-- Cyclic rock-paper-scissors comparator on `{0, 1, 2}`: reflexive and total, but NOT transitive. -/
def rpsLe (a b : Nat) : Bool :=
  a == b || (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 0)

/-- Negative Control 3: Without transitivity, `rawMergeSort` fails to produce a globally
    `Pairwise`-ordered list (`rpsLe 0 2 = false` on `[0, 1, 2]`). -/
theorem nontransitive_not_pairwise_sorted :
    ¬ List.Pairwise (fun a b => rpsLe a b = true) (rawMergeSort rpsLe [0, 1, 2]) := by
  intro h
  rw [rawMergeSort_triple] at h
  have hval : rawMerge rpsLe [0] (rawMerge rpsLe [1] [2]) = [0, 1, 2] := by
    simp [rawMerge, rpsLe]
  rw [hval] at h
  cases h with
  | cons hall _ =>
      have h02 : rpsLe 0 2 = true := hall 2 (by simp)
      simp [rpsLe] at h02

/-- Discrete equality comparator: reflexive and transitive, but NOT total. -/
def eqOnlyLe (a b : Nat) : Bool :=
  a == b

/-- Negative Control 4: Without totality, `rawMergeSort` fails to produce a globally
    `Pairwise`-ordered list (`eqOnlyLe 2 1 = false` on `[1, 2]`). -/
theorem nontotal_not_pairwise_sorted :
    ¬ List.Pairwise (fun a b => eqOnlyLe a b = true) (rawMergeSort eqOnlyLe [1, 2]) := by
  intro h
  rw [rawMergeSort_pair] at h
  simp only [rawMerge, eqOnlyLe] at h
  cases h with
  | cons hall _ =>
      have hne : eqOnlyLe 2 1 = true := hall 1 (by simp)
      simp [eqOnlyLe] at hne

end NegativeControls

end ZedVerify.W104CuSortStableSound
