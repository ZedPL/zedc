/-!
# W102_MergeSortStability

Self-contained, stdlib-only Lean 4 formalization of top-down merge sort over
keyed pairs `(k, id)` ordered by an arbitrary total preorder `k1 <= k2`.

Core kernel-checked theorems:
1. `mergeSort_sorted` / `mergeSort_pairwise_le`: output is sorted under `ord`.
2. `mergeSort_countP` / `mergeSort_count` / `mergeSort_perm` / `mergeSort_length`:
   preserves element multiplicity and is a permutation of the input.
3. `mergeSort_stable_filter` / `mergeSort_stable_filter_eq`: filtering by
   key-equivalence `ord.equiv · k` (or exact key equality) is invariant.
4. `mergeSort_stable_pairwise` / `mergeSort_stable_index`: strictly preserves
   original relative order of equal/equivalent-key elements.
5. `mergeSort_spec`: combined theorem packaging sortedness, multiplicity, and stability.
6. Negative controls (`badMerge_not_stable`, `altSplitSort_not_stable`): strict-`<`
   tie-breaking and alternating splits both break stability.
-/

namespace W102.MergeSortStability

/-! ## 1. Total Preorders -/

/-- Decidable total preorder on keys `K` given by a Boolean `le` predicate. -/
structure TotalPreorder (K : Type u) where
  le : K → K → Bool
  refl : ∀ a, le a a = true
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  total : ∀ a b, le a b = true ∨ le b a = true

namespace TotalPreorder

/-- Preorder equivalence: `a` and `b` are equivalent iff `a ≤ b` and `b ≤ a`. -/
def equiv (ord : TotalPreorder K) (a b : K) : Bool := ord.le a b && ord.le b a

theorem equiv_refl (ord : TotalPreorder K) (a : K) : ord.equiv a a = true := by
  simp [equiv, ord.refl]

theorem equiv_symm (ord : TotalPreorder K) (a b : K) : ord.equiv a b = ord.equiv b a := by
  simp [equiv, Bool.and_comm]

theorem le_of_not_le (ord : TotalPreorder K) {a b : K} (h : ord.le a b = false) :
    ord.le b a = true := by
  rcases ord.total a b with h1 | h2
  · rw [h] at h1; cases h1
  · exact h2

theorem not_equiv_of_gt (ord : TotalPreorder K) {x y k z : K}
    (hxy : ord.le x y = false) (hyk : ord.equiv y k = true) (hxz : ord.le x z = true) :
    ord.equiv z k = false := by
  cases hzk : ord.equiv z k
  · rfl
  · simp only [equiv, Bool.and_eq_true] at hyk hzk
    have hxy' : ord.le x y = true := ord.trans x k y (ord.trans x z k hxz hzk.1) hyk.2
    rw [hxy] at hxy'; cases hxy'

end TotalPreorder

section Core
variable {K : Type u} {Id : Type v}

/-! ## 2. Stable Top-Down Merge Sort on Keyed Pairs `(k, id)` -/

/-- Stable merge: on equal/equivalent keys (`ord.le x.1 y.1 = true`), take left first. -/
def merge (ord : TotalPreorder K) : List (K × Id) → List (K × Id) → List (K × Id)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if ord.le x.1 y.1 then x :: merge ord xs (y :: ys)
      else y :: merge ord (x :: xs) ys

/-- Contiguous-split top-down merge sort (`take mid ++ drop mid = xs`). -/
def mergeSort (ord : TotalPreorder K) (xs : List (K × Id)) : List (K × Id) :=
  if h : xs.length ≤ 1 then xs
  else
    let mid := xs.length / 2
    merge ord (mergeSort ord (xs.take mid)) (mergeSort ord (xs.drop mid))
termination_by xs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-! ## 3. Sortedness -/

/-- Adjacent sortedness predicate for lists of keyed pairs under `ord`. -/
inductive Sorted (ord : TotalPreorder K) : List (K × Id) → Prop
  | nil : Sorted ord []
  | singleton (x : K × Id) : Sorted ord [x]
  | cons {x y : K × Id} {rest : List (K × Id)} :
      ord.le x.1 y.1 = true → Sorted ord (y :: rest) → Sorted ord (x :: y :: rest)

theorem sorted_tail {ord : TotalPreorder K} {x : K × Id} {xs : List (K × Id)}
    (h : Sorted ord (x :: xs)) : Sorted ord xs := by
  cases h with
  | singleton _ => exact Sorted.nil
  | cons _ htail => exact htail

theorem sorted_cons_of_all {ord : TotalPreorder K} {x : K × Id} {xs : List (K × Id)}
    (hall : ∀ y ∈ xs, ord.le x.1 y.1 = true) (hxs : Sorted ord xs) : Sorted ord (x :: xs) := by
  cases xs with
  | nil => exact Sorted.singleton x
  | cons y _ => exact Sorted.cons (hall y List.mem_cons_self) hxs

theorem sorted_head_le_all {ord : TotalPreorder K} {x : K × Id} {xs : List (K × Id)}
    (h : Sorted ord (x :: xs)) : ∀ y ∈ xs, ord.le x.1 y.1 = true := by
  induction xs generalizing x with
  | nil => intro _ hy; cases hy
  | cons z rest ih =>
      cases h with
      | cons hxz htail =>
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hxz
          · exact ord.trans x.1 z.1 y.1 hxz (ih htail y hmem)

theorem sorted_iff_pairwise (ord : TotalPreorder K) (xs : List (K × Id)) :
    Sorted ord xs ↔ List.Pairwise (fun a b => ord.le a.1 b.1 = true) xs := by
  induction xs with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => Sorted.nil⟩
  | cons x rest ih =>
      constructor
      · intro h; exact List.Pairwise.cons (sorted_head_le_all h) (ih.mp (sorted_tail h))
      · intro h; cases h with | cons hall hpair => exact sorted_cons_of_all hall (ih.mpr hpair)

theorem mem_merge (ord : TotalPreorder K) (xs ys : List (K × Id)) (z : K × Id) :
    z ∈ merge ord xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [merge]
      | cons y ys ihy =>
          simp only [merge]
          split
          · simp only [List.mem_cons, ihx (y :: ys)]
            exact ⟨by rintro (rfl | h | rfl | h) <;> simp_all,
                   by rintro ((rfl | h) | (rfl | h)) <;> simp_all⟩
          · simp only [List.mem_cons, ihy]
            exact ⟨by rintro (rfl | (rfl | h) | h) <;> simp_all,
                   by rintro ((rfl | h) | (rfl | h)) <;> simp_all⟩

theorem merge_sorted (ord : TotalPreorder K) {xs ys : List (K × Id)}
    (hxs : Sorted ord xs) (hys : Sorted ord ys) : Sorted ord (merge ord xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [merge] using hys
  | cons x xs ihx =>
      induction ys with
      | nil => simpa [merge] using hxs
      | cons y ys ihy =>
          simp only [merge]
          split
          · rename_i hxy
            refine sorted_cons_of_all (fun z hz => ?_) (ihx (sorted_tail hxs) hys)
            rcases (mem_merge ord xs (y :: ys) z).mp hz with hzx | hzy
            · exact sorted_head_le_all hxs z hzx
            · rcases List.mem_cons.mp hzy with rfl | hzy'
              · exact hxy
              · exact ord.trans x.1 y.1 z.1 hxy (sorted_head_le_all hys z hzy')
          · rename_i hxy
            have hyx : ord.le y.1 x.1 = true :=
              ord.le_of_not_le (by cases h : ord.le x.1 y.1 <;> simp_all)
            refine sorted_cons_of_all (fun z hz => ?_) (ihy (sorted_tail hys))
            rcases (mem_merge ord (x :: xs) ys z).mp hz with hzx | hzy
            · rcases List.mem_cons.mp hzx with rfl | hzx'
              · exact hyx
              · exact ord.trans y.1 x.1 z.1 hyx (sorted_head_le_all hxs z hzx')
            · exact sorted_head_le_all hys z hzy

/-- Main sortedness theorem: `mergeSort ord xs` is always sorted under `ord`. -/
theorem mergeSort_sorted (ord : TotalPreorder K) (xs : List (K × Id)) :
    Sorted ord (mergeSort ord xs) := by
  unfold mergeSort
  split
  · rename_i hle
    match xs with
    | [] => exact Sorted.nil
    | [x] => exact Sorted.singleton x
    | _ :: _ :: _ => simp at hle
  · exact merge_sorted ord
      (mergeSort_sorted ord (xs.take (xs.length / 2)))
      (mergeSort_sorted ord (xs.drop (xs.length / 2)))
termination_by xs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- Pairwise sortedness corollary: every earlier element is `≤` every later element. -/
theorem mergeSort_pairwise_le (ord : TotalPreorder K) (xs : List (K × Id)) :
    List.Pairwise (fun a b => ord.le a.1 b.1 = true) (mergeSort ord xs) :=
  (sorted_iff_pairwise ord (mergeSort ord xs)).mp (mergeSort_sorted ord xs)

/-! ## 4. Element Multiplicity and Permutation Preservation -/

theorem merge_countP (ord : TotalPreorder K) (p : K × Id → Bool) (xs ys : List (K × Id)) :
    (merge ord xs ys).countP p = xs.countP p + ys.countP p := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [merge]
      | cons y ys ihy =>
          simp only [merge]
          split
          · simp only [List.countP_cons, ihx (y :: ys)]; omega
          · simp only [List.countP_cons, ihy]; omega

/-- General multiplicity preservation for any Boolean predicate `p`. -/
theorem mergeSort_countP (ord : TotalPreorder K) (p : K × Id → Bool) (xs : List (K × Id)) :
    (mergeSort ord xs).countP p = xs.countP p := by
  unfold mergeSort
  split
  · rfl
  · rw [merge_countP, mergeSort_countP ord p (xs.take (xs.length / 2)),
        mergeSort_countP ord p (xs.drop (xs.length / 2)),
        ← List.countP_append, List.take_append_drop]
termination_by xs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- Exact element multiplicity preservation for decidable equality. -/
theorem mergeSort_count [DecidableEq K] [DecidableEq Id]
    (ord : TotalPreorder K) (x : K × Id) (xs : List (K × Id)) :
    (mergeSort ord xs).count x = xs.count x := by
  simp only [List.count]; exact mergeSort_countP ord (· == x) xs

theorem mergeSort_length (ord : TotalPreorder K) (xs : List (K × Id)) :
    (mergeSort ord xs).length = xs.length := by
  simpa [List.countP_true] using mergeSort_countP ord (fun _ => true) xs

theorem merge_perm (ord : TotalPreorder K) (xs ys : List (K × Id)) :
    List.Perm (merge ord xs ys) (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [merge]
      | cons y ys ihy =>
          simp only [merge]
          split
          · exact List.Perm.cons x (ihx (y :: ys))
          · exact (List.Perm.cons y ihy).trans List.perm_middle.symm

/-- Permutation soundness: `mergeSort ord xs` is a permutation of `xs`. -/
theorem mergeSort_perm (ord : TotalPreorder K) (xs : List (K × Id)) :
    List.Perm (mergeSort ord xs) xs := by
  unfold mergeSort
  split
  · exact List.Perm.refl xs
  · have h3 := (merge_perm ord _ _).trans
      ((mergeSort_perm ord (xs.take (xs.length / 2))).append
       (mergeSort_perm ord (xs.drop (xs.length / 2))))
    rwa [List.take_append_drop] at h3
termination_by xs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-! ## 5. Stability: Strict Preservation of Equal-Key Relative Order -/

theorem filter_eq_nil_of_forall_false {α : Type w} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.filter_cons, h x List.mem_cons_self]
      exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Key stability lemma for `merge`: when `xs` is sorted, filtering `merge ord xs ys`
    by equivalence to `k` equals `xs.filter ++ ys.filter`. -/
theorem merge_filter_equiv (ord : TotalPreorder K) (k : K) (xs ys : List (K × Id))
    (hxs : Sorted ord xs) :
    (merge ord xs ys).filter (fun p => ord.equiv p.1 k) =
      xs.filter (fun p => ord.equiv p.1 k) ++ ys.filter (fun p => ord.equiv p.1 k) := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [merge]
      | cons y ys ihy =>
          simp only [merge]
          split
          · cases hx : ord.equiv x.1 k
            · simpa [List.filter_cons, hx] using ihx (y :: ys) (sorted_tail hxs)
            · simpa [List.filter_cons, hx] using
                congrArg (x :: ·) (ihx (y :: ys) (sorted_tail hxs))
          · rename_i hxy
            have hxy_f : ord.le x.1 y.1 = false := by cases h : ord.le x.1 y.1 <;> simp_all
            simp only [List.filter_cons]
            cases hy : ord.equiv y.1 k
            · simpa [List.filter_cons] using ihy
            · have hnone : ∀ z ∈ (x :: xs), ord.equiv z.1 k = false := by
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact ord.not_equiv_of_gt hxy_f hy (ord.refl z.1)
                · exact ord.not_equiv_of_gt hxy_f hy (sorted_head_le_all hxs z hz')
              have hx_nil : (x :: xs).filter (fun p => ord.equiv p.1 k) = [] :=
                filter_eq_nil_of_forall_false hnone
              have hxs_nil : xs.filter (fun p => ord.equiv p.1 k) = [] :=
                filter_eq_nil_of_forall_false (fun z hz => hnone z (List.mem_cons_of_mem x hz))
              rw [hnone x List.mem_cons_self, hxs_nil]
              have hrec := ihy
              rw [hx_nil, List.nil_append] at hrec
              exact congrArg (y :: ·) hrec

/-- Main stability theorem (filter form): for every key `k`, the subsequence of
    elements with keys preorder-equivalent to `k` is preserved verbatim. -/
theorem mergeSort_stable_filter (ord : TotalPreorder K) (k : K) (xs : List (K × Id)) :
    (mergeSort ord xs).filter (fun p => ord.equiv p.1 k) =
      xs.filter (fun p => ord.equiv p.1 k) := by
  unfold mergeSort
  split
  · rfl
  · rw [merge_filter_equiv ord k _ _ (mergeSort_sorted ord (xs.take (xs.length / 2))),
        mergeSort_stable_filter ord k (xs.take (xs.length / 2)),
        mergeSort_stable_filter ord k (xs.drop (xs.length / 2)),
        ← List.filter_append, List.take_append_drop]
termination_by xs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

theorem filter_filter_sub {α : Type w} (p q : α → Bool) (xs : List α)
    (himp : ∀ x, q x = true → p x = true) : (xs.filter p).filter q = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases hq : q x
      · cases hp : p x <;> simp [hp, hq, ih]
      · have hp : p x = true := himp x hq; simp [hp, hq, ih]

/-- Stability for exact key equality (`==`). -/
theorem mergeSort_stable_filter_eq [DecidableEq K]
    (ord : TotalPreorder K) (k : K) (xs : List (K × Id)) :
    (mergeSort ord xs).filter (fun p => p.1 == k) = xs.filter (fun p => p.1 == k) := by
  have himp : ∀ p : K × Id, (p.1 == k) = true → ord.equiv p.1 k = true := by
    intro p hp; rw [eq_of_beq hp]; exact ord.equiv_refl k
  rw [← filter_filter_sub (fun p => ord.equiv p.1 k) (fun p => p.1 == k) (mergeSort ord xs) himp,
      mergeSort_stable_filter ord k xs,
      filter_filter_sub (fun p => ord.equiv p.1 k) (fun p => p.1 == k) xs himp]

/-! ## 6. Pairwise and Index-Based Relative Order Stability -/

theorem pairwise_filter_of_equiv (ord : TotalPreorder K) (R : Id → Id → Prop) (k : K)
    {xs : List (K × Id)}
    (h : List.Pairwise (fun a b => ord.equiv a.1 b.1 = true → R a.2 b.2) xs) :
    List.Pairwise (fun a b => R a.2 b.2) (xs.filter (fun p => ord.equiv p.1 k)) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
      cases h with
      | cons hall hrest =>
          simp only [List.filter_cons]
          cases hxk : ord.equiv x.1 k
          · exact ih hrest
          · refine List.Pairwise.cons (fun y hy => ?_) (ih hrest)
            rw [List.mem_filter] at hy
            have hxy : ord.equiv x.1 y.1 = true := by
              simp only [TotalPreorder.equiv, Bool.and_eq_true] at hxk hy ⊢
              exact ⟨ord.trans x.1 k y.1 hxk.1 hy.2.2, ord.trans y.1 k x.1 hy.2.1 hxk.2⟩
            exact hall y hy.1 hxy

theorem pairwise_equiv_of_filters (ord : TotalPreorder K) (R : Id → Id → Prop) (ys : List (K × Id))
    (h : ∀ k, List.Pairwise (fun a b => R a.2 b.2) (ys.filter (fun p => ord.equiv p.1 k))) :
    List.Pairwise (fun a b => ord.equiv a.1 b.1 = true → R a.2 b.2) ys := by
  induction ys with
  | nil => exact List.Pairwise.nil
  | cons y rest ih =>
      apply List.Pairwise.cons
      · intro z hz hyz
        have hfy := h y.1
        simp only [List.filter_cons, ord.equiv_refl y.1] at hfy
        cases hfy with
        | cons hall _ =>
            have hzy : ord.equiv z.1 y.1 = true := by rw [ord.equiv_symm z.1 y.1]; exact hyz
            exact hall z (List.mem_filter.mpr ⟨hz, hzy⟩)
      · refine ih (fun k => ?_)
        have hfk := h k
        simp only [List.filter_cons] at hfk
        cases hyk : ord.equiv y.1 k
        · rw [hyk] at hfk; exact hfk
        · rw [hyk] at hfk; cases hfk with | cons _ htail => exact htail

/-- Pairwise stability: any relation `R` on IDs of equivalent-key pairs is preserved. -/
theorem mergeSort_stable_pairwise (ord : TotalPreorder K) (R : Id → Id → Prop)
    {xs : List (K × Id)}
    (h : List.Pairwise (fun a b => ord.equiv a.1 b.1 = true → R a.2 b.2) xs) :
    List.Pairwise (fun a b => ord.equiv a.1 b.1 = true → R a.2 b.2) (mergeSort ord xs) := by
  refine pairwise_equiv_of_filters ord R (mergeSort ord xs) (fun k => ?_)
  rw [mergeSort_stable_filter ord k xs]
  exact pairwise_filter_of_equiv ord R k h

theorem pairwise_getElem {α : Type w} {R : α → α → Prop} {xs : List α} (h : List.Pairwise R xs) :
    ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → R (xs[i]'hi) (xs[j]'hj) := by
  induction xs with
  | nil => intro _ _ hi _ _; simp at hi
  | cons _ rest ih =>
      cases h with
      | cons hall hrest =>
          intro i j hi hj hij
          match i, j with
          | 0, 0 => omega
          | 0, j' + 1 =>
              have hj' : j' < rest.length := by simp at hj; omega
              exact hall (rest[j']'hj') (List.getElem_mem hj')
          | _ + 1, 0 => omega
          | i' + 1, j' + 1 =>
              exact ih hrest i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Strict index-order stability: when inputs carry strictly increasing original IDs,
    equal/equivalent-key pairs at output positions `i < j` strictly preserve `id_i < id_j`. -/
theorem mergeSort_stable_index (ord : TotalPreorder K) {xs : List (K × Nat)}
    (hinc : List.Pairwise (fun a b => a.2 < b.2) xs) :
    ∀ i j (hi : i < (mergeSort ord xs).length) (hj : j < (mergeSort ord xs).length),
      i < j →
      ord.equiv ((mergeSort ord xs)[i]'hi).1 ((mergeSort ord xs)[j]'hj).1 = true →
      ((mergeSort ord xs)[i]'hi).2 < ((mergeSort ord xs)[j]'hj).2 := by
  have hweak : List.Pairwise (fun a b => ord.equiv a.1 b.1 = true → a.2 < b.2) xs :=
    List.Pairwise.imp (fun {a b} (h : a.2 < b.2) (_ : ord.equiv a.1 b.1 = true) => h) hinc
  exact pairwise_getElem (mergeSort_stable_pairwise ord (· < ·) hweak)

/-! ## 7. Combined Master Theorem & Negative Controls -/

/-- Combined soundness and stability specification for `mergeSort`. -/
theorem mergeSort_spec [DecidableEq K] [DecidableEq Id]
    (ord : TotalPreorder K) (xs : List (K × Id)) :
    Sorted ord (mergeSort ord xs) ∧
    (∀ x, (mergeSort ord xs).count x = xs.count x) ∧
    (∀ k, (mergeSort ord xs).filter (fun p => ord.equiv p.1 k) =
          xs.filter (fun p => ord.equiv p.1 k)) :=
  ⟨mergeSort_sorted ord xs, fun x => mergeSort_count ord x xs, fun k => mergeSort_stable_filter ord k xs⟩

end Core

def natPreorder : TotalPreorder Nat where
  le a b := Nat.ble a b
  refl a := Nat.ble_eq.mpr (Nat.le_refl a)
  trans a b c hab hbc := Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp hab) (Nat.ble_eq.mp hbc))
  total a b := by
    by_cases h : a ≤ b
    · exact Or.inl (Nat.ble_eq.mpr h)
    · exact Or.inr (Nat.ble_eq.mpr (by omega))

/-- Buggy merge using strict `<` (`!ord.le y.1 x.1`) instead of `≤` (`ord.le x.1 y.1`). -/
def badMerge {K : Type u} {Id : Type v} (ord : TotalPreorder K) :
    List (K × Id) → List (K × Id) → List (K × Id)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if !ord.le y.1 x.1 then x :: badMerge ord xs (y :: ys)
      else y :: badMerge ord (x :: xs) ys

/-- Negative control 1: strict-`<` tie-breaking in `merge` violates stability. -/
theorem badMerge_not_stable :
    (badMerge natPreorder [(1, 0)] [(1, 1)]).filter (fun p => natPreorder.equiv p.1 1) ≠
      ([(1, 0)] ++ [(1, 1)]).filter (fun p => natPreorder.equiv p.1 1) := by
  simp [badMerge, natPreorder, TotalPreorder.equiv]

/-- Buggy alternating split that separates adjacent equal-key elements across halves. -/
def altSplit {α : Type u} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest => let (l, r) := altSplit rest; (a :: l, b :: r)

def altSplitSort {K : Type u} {Id : Type v} (ord : TotalPreorder K) :
    Nat → List (K × Id) → List (K × Id)
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
      let (l, r) := altSplit xs
      merge ord (altSplitSort ord fuel l) (altSplitSort ord fuel r)

/-- Negative control 2: alternating split breaks stability even with a stable `merge`. -/
theorem altSplitSort_not_stable :
    (altSplitSort natPreorder 4 [(1, 0), (1, 1), (1, 2)]).filter
        (fun p => natPreorder.equiv p.1 1) ≠
      ([(1, 0), (1, 1), (1, 2)]).filter (fun p => natPreorder.equiv p.1 1) := by
  simp [altSplitSort, altSplit, merge, natPreorder, TotalPreorder.equiv]

end W102.MergeSortStability
