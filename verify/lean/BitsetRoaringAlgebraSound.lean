/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Hybrid Roaring Bitset Container Algebra & Conversion Equivalence
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BitsetRoaringAlgebraSound.lean

  Complete zero-trust, zero-import formal proofs covering the Hybrid Roaring
  Bitset container algebra (sorted array container, 64-bit bitmap container,
  run-length interval container), exact bidirectional container conversions
  (`array <-> bitmap <-> run`), canonical uniqueness, Boolean set algebra
  laws, exact cardinality laws, and fail-closed negative-control theorems:

    Part 0 — Universe Constants & Denotational Cardinality (`countRange`, `denotCard`)
    Part 1 — Sorted Array Container (`ArrayContainer`, `ArrayWF`, linear merge algebra)
    Part 2 — 64-bit Bitmap Container (`BitmapContainer`, `BitmapWF`, bitwise algebra)
    Part 3 — Run-Length Interval Container (`RunContainer`, `RunWF`, canonical uniqueness)
    Part 4 — Exact Container Conversions (`array <-> bitmap <-> run`, round-trip identity)
    Part 5 — Hybrid Roaring Container (`RoaringContainer`), Boolean Set Algebra & Cardinality Laws
    Part 6 — Fail-Closed Negative Controls & Zero-Trust Axiom Certification

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BitsetRoaringAlgebraSound.lean
-/

namespace ZedVerify.BitsetRoaringAlgebraSound

/-! ============================================================================
    Part 0: Universe Constants & Denotational Cardinality
    ============================================================================ -/

/-- Standard 64-bit machine word width used by Zed's `BitSet`. -/
def wordBits : Nat := 64

/-- Standard Roaring 16-bit chunk size in 64-bit words (`1024 * 64 = 65536`). -/
def roaringWords : Nat := 1024

/-- Standard Roaring sparse-array to dense-bitmap cardinality threshold (`4096`). -/
def roaringThreshold : Nat := 4096

/-- Universe size in bits for a container of `W` 64-bit words. -/
def universeSize (W : Nat) : Nat := W * wordBits

/-- Count elements in `[lo, lo + n)` satisfying predicate `p`. -/
def countRange (p : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if p lo then 1 else 0) + countRange p (lo + 1) n

/-- Denotational cardinality of a membership predicate over `[0, W * 64)`. -/
def denotCard (W : Nat) (p : Nat → Bool) : Nat :=
  countRange p 0 (universeSize W)

theorem countRange_congr {p q : Nat → Bool} {lo n : Nat}
    (h : ∀ x, lo ≤ x → x < lo + n → p x = q x) :
    countRange p lo n = countRange q lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [countRange]
    have h0 : p lo = q lo := h lo (Nat.le_refl _) (by omega)
    have hrest : countRange p (lo + 1) n = countRange q (lo + 1) n :=
      ih (fun x h1 h2 => h x (by omega) (by omega))
    rw [h0, hrest]

theorem countRange_add (p : Nat → Bool) (lo m n : Nat) :
    countRange p lo (m + n) = countRange p lo m + countRange p (lo + m) n := by
  induction m generalizing lo with
  | zero =>
    simp [countRange]
  | succ m ih =>
    have h1 : m + 1 + n = (m + n) + 1 := by omega
    rw [h1]
    simp only [countRange]
    have h2 : lo + (m + 1) = (lo + 1) + m := by omega
    rw [ih (lo + 1), h2]
    omega

theorem countRange_shift (p : Nat → Bool) (lo k n : Nat) :
    countRange p (lo + k) n = countRange (fun x => p (x + k)) lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [countRange]
    have h1 : lo + k + 1 = (lo + 1) + k := by omega
    rw [h1, ih (lo + 1)]

theorem countRange_zero_of_false {p : Nat → Bool} {lo n : Nat}
    (h : ∀ x, lo ≤ x → x < lo + n → p x = false) :
    countRange p lo n = 0 := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [countRange]
    rw [h lo (Nat.le_refl _) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun x h1 h2 => h x (by omega) (by omega))

theorem countRange_eq_len_of_true {p : Nat → Bool} {lo n : Nat}
    (h : ∀ x, lo ≤ x → x < lo + n → p x = true) :
    countRange p lo n = n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [countRange]
    rw [h lo (Nat.le_refl _) (by omega)]
    simp only [↓reduceIte]
    rw [ih (fun x h1 h2 => h x (by omega) (by omega))]
    omega

theorem countRange_le (p : Nat → Bool) (lo n : Nat) :
    countRange p lo n ≤ n := by
  induction n generalizing lo with
  | zero => simp [countRange]
  | succ n ih =>
    simp only [countRange]
    have h := ih (lo + 1)
    cases hp : p lo <;> simp <;> omega

theorem countRange_eq_zero_iff (p : Nat → Bool) (lo n : Nat) :
    countRange p lo n = 0 ↔ ∀ x, lo ≤ x → x < lo + n → p x = false := by
  constructor
  · intro hz x h1 h2
    induction n generalizing lo with
    | zero => omega
    | succ n ih =>
      simp only [countRange] at hz
      by_cases hx : x = lo
      · subst hx
        cases hp : p x with
        | false => rfl
        | true => simp [hp] at hz
      · have hz' : countRange p (lo + 1) n = 0 := by
          cases hp : p lo <;> simp [hp] at hz <;> omega
        exact ih (lo + 1) hz' (by omega) (by omega)
  · exact countRange_zero_of_false

theorem countRange_incl_excl (p q : Nat → Bool) (lo n : Nat) :
    countRange (fun x => p x || q x) lo n + countRange (fun x => p x && q x) lo n =
    countRange p lo n + countRange q lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [countRange]
    have h := ih (lo + 1)
    rcases Bool.eq_false_or_eq_true (p lo) with hp | hp <;>
    rcases Bool.eq_false_or_eq_true (q lo) with hq | hq <;>
    simp [hp, hq] <;> omega

theorem countRange_diff (p q : Nat → Bool) (lo n : Nat) :
    countRange (fun x => p x && !q x) lo n + countRange (fun x => p x && q x) lo n =
    countRange p lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [countRange]
    have h := ih (lo + 1)
    rcases Bool.eq_false_or_eq_true (p lo) with hp | hp <;>
    rcases Bool.eq_false_or_eq_true (q lo) with hq | hq <;>
    simp [hp, hq] <;> omega

theorem countRange_sym_diff (p q : Nat → Bool) (lo n : Nat) :
    countRange (fun x => xor (p x) (q x)) lo n + 2 * countRange (fun x => p x && q x) lo n =
    countRange p lo n + countRange q lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [countRange]
    have h := ih (lo + 1)
    rcases Bool.eq_false_or_eq_true (p lo) with hp | hp <;>
    rcases Bool.eq_false_or_eq_true (q lo) with hq | hq <;>
    simp [hp, hq] <;> omega

theorem countRange_complement (p : Nat → Bool) (lo n : Nat) :
    countRange (fun x => !p x) lo n + countRange p lo n = n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [countRange]
    have h := ih (lo + 1)
    rcases Bool.eq_false_or_eq_true (p lo) with hp | hp <;>
    simp [hp] <;> omega

theorem countRange_mono {p q : Nat → Bool} {lo n : Nat}
    (h : ∀ x, lo ≤ x → x < lo + n → p x = true → q x = true) :
    countRange p lo n ≤ countRange q lo n := by
  induction n generalizing lo with
  | zero => simp [countRange]
  | succ n ih =>
    simp only [countRange]
    have hrest : countRange p (lo + 1) n ≤ countRange q (lo + 1) n :=
      ih (lo := lo + 1) (fun x h1 h2 hp => h x (by omega) (by omega) hp)
    cases hp : p lo with
    | false =>
      cases hq : q lo <;> simp <;> omega
    | true =>
      have hq : q lo = true := h lo (Nat.le_refl _) (by omega) hp
      rw [hq]
      simp
      omega

theorem denotCard_congr {W : Nat} {p q : Nat → Bool}
    (h : ∀ x, x < universeSize W → p x = q x) :
    denotCard W p = denotCard W q :=
  countRange_congr (fun x _ h2 => h x (by simpa using h2))

/-! ============================================================================
    Part 1: Sorted Array Container (Sparse Container)
    ============================================================================ -/

/-- Strict lower-bound sortedness: every element in `xs` is strictly greater
    than `lo`, and elements are strictly increasing. -/
inductive StrictlySortedFrom : Nat → List Nat → Prop where
  | nil (lo : Nat) : StrictlySortedFrom lo []
  | cons {lo x : Nat} {xs : List Nat} :
      lo < x → StrictlySortedFrom x xs → StrictlySortedFrom lo (x :: xs)

/-- Strictly increasing list of natural numbers (no duplicates). -/
inductive StrictlySorted : List Nat → Prop where
  | nil : StrictlySorted []
  | cons {x : Nat} {xs : List Nat} :
      StrictlySortedFrom x xs → StrictlySorted (x :: xs)

theorem strictlySortedFrom_weaken {a b : Nat} {xs : List Nat}
    (hab : a ≤ b) (h : StrictlySortedFrom b xs) : StrictlySortedFrom a xs := by
  cases h with
  | nil => exact StrictlySortedFrom.nil a
  | cons hlt hrest => exact StrictlySortedFrom.cons (Nat.lt_of_le_of_lt hab hlt) hrest

theorem strictlySortedFrom_gt {lo : Nat} {xs : List Nat}
    (h : StrictlySortedFrom lo xs) : ∀ y ∈ xs, lo < y := by
  induction h with
  | nil => intro y hy; cases hy
  | cons hlt hrest ih =>
    intro y hy
    cases hy with
    | head => exact hlt
    | tail _ hmem => exact Nat.lt_trans hlt (ih y hmem)

theorem strictlySorted_tail {x : Nat} {xs : List Nat}
    (h : StrictlySorted (x :: xs)) : StrictlySorted xs := by
  cases h with
  | cons hfrom =>
    cases hfrom with
    | nil => exact StrictlySorted.nil
    | cons _ hrest => exact StrictlySorted.cons hrest

theorem strictlySorted_head_lt {x : Nat} {xs : List Nat}
    (h : StrictlySorted (x :: xs)) : ∀ y ∈ xs, x < y := by
  cases h with
  | cons hfrom => exact strictlySortedFrom_gt hfrom

theorem strictlySorted_not_mem_tail {x : Nat} {xs : List Nat}
    (h : StrictlySorted (x :: xs)) : x ∉ xs := by
  intro hmem
  have hlt := strictlySorted_head_lt h x hmem
  omega

/-- Canonical uniqueness of strictly sorted lists with identical membership. -/
theorem strictlySorted_eq_of_mem_iff {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys)
    (heq : ∀ v, v ∈ xs ↔ v ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      have h := (heq y).mpr (List.mem_cons_self ..)
      cases h
  | cons x xs' ih =>
    cases ys with
    | nil =>
      have h := (heq x).mp (List.mem_cons_self ..)
      cases h
    | cons y ys' =>
      have hx_in : x ∈ y :: ys' := (heq x).mp (List.mem_cons_self ..)
      have hy_in : y ∈ x :: xs' := (heq y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        cases hx_in with
        | head => rfl
        | tail _ hxy_tail =>
          have h1 : y < x := strictlySorted_head_lt hy x hxy_tail
          cases hy_in with
          | head => omega
          | tail _ hyx_tail =>
            have h2 : x < y := strictlySorted_head_lt hx y hyx_tail
            omega
      subst hxy
      congr 1
      apply ih (strictlySorted_tail hx) (strictlySorted_tail hy)
      intro v
      constructor
      · intro hv
        have h1 : v ∈ x :: ys' := (heq v).mp (List.mem_cons_of_mem x hv)
        cases h1 with
        | head =>
          exfalso
          exact strictlySorted_not_mem_tail hx hv
        | tail _ htail => exact htail
      · intro hv
        have h1 : v ∈ x :: xs' := (heq v).mpr (List.mem_cons_of_mem x hv)
        cases h1 with
        | head =>
          exfalso
          exact strictlySorted_not_mem_tail hy hv
        | tail _ htail => exact htail

/-- Sorted array container storing strictly ascending bit indices. -/
structure ArrayContainer where
  elems : List Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a sorted array container over `W` 64-bit words. -/
def ArrayWF (W : Nat) (a : ArrayContainer) : Prop :=
  StrictlySorted a.elems ∧ ∀ x ∈ a.elems, x < universeSize W

/-- Membership test for a sorted array container. -/
def arrayMem (a : ArrayContainer) (x : Nat) : Bool :=
  a.elems.elem x

theorem arrayMem_eq_true_iff (a : ArrayContainer) (x : Nat) :
    arrayMem a x = true ↔ x ∈ a.elems := by
  simp [arrayMem]

theorem arrayMem_eq_false_iff (a : ArrayContainer) (x : Nat) :
    arrayMem a x = false ↔ x ∉ a.elems := by
  constructor
  · intro hf hmem
    have ht := (arrayMem_eq_true_iff a x).mpr hmem
    rw [ht] at hf
    cases hf
  · intro hnot
    cases h : arrayMem a x with
    | false => rfl
    | true => exact absurd ((arrayMem_eq_true_iff a x).mp h) hnot

theorem arrayMem_out_of_bounds {W : Nat} {a : ArrayContainer}
    (ha : ArrayWF W a) {x : Nat} (hx : universeSize W ≤ x) :
    arrayMem a x = false := by
  rw [arrayMem_eq_false_iff]
  intro hmem
  have hlt := ha.2 x hmem
  omega

/-- Cardinality of a sorted array container. -/
def arrayCard (a : ArrayContainer) : Nat :=
  a.elems.length

theorem arrayContainer_eq_of_mem_eq {W : Nat} {a b : ArrayContainer}
    (ha : ArrayWF W a) (hb : ArrayWF W b)
    (heq : ∀ x, arrayMem a x = arrayMem b x) : a = b := by
  cases a with | mk ea =>
  cases b with | mk eb =>
  congr 1
  apply strictlySorted_eq_of_mem_iff ha.1 hb.1
  intro v
  rw [← arrayMem_eq_true_iff ⟨ea⟩ v, ← arrayMem_eq_true_iff ⟨eb⟩ v, heq v]

/-- `countRange` of membership in a strictly sorted list bounded by `[lo, lo + n)` equals its length. -/
theorem countRange_mem_sorted {xs : List Nat} {lo n : Nat}
    (hsort : StrictlySorted xs)
    (hlo : ∀ x ∈ xs, lo ≤ x)
    (hhi : ∀ x ∈ xs, x < lo + n) :
    countRange (fun x => xs.elem x) lo n = xs.length := by
  induction xs generalizing lo n with
  | nil =>
    have hz : countRange (fun _ => false) lo n = 0 :=
      countRange_zero_of_false (fun _ _ _ => rfl)
    simpa [List.elem] using hz
  | cons y ys ih =>
    have hy_lo : lo ≤ y := hlo y (List.mem_cons_self ..)
    have hy_hi : y < lo + n := hhi y (List.mem_cons_self ..)
    have hn_split : n = (y - lo) + (1 + (lo + n - y - 1)) := by omega
    rw [hn_split, countRange_add]
    have hleft : countRange (fun x => (y :: ys).elem x) lo (y - lo) = 0 := by
      apply countRange_zero_of_false
      intro x hx1 hx2
      have hxy : x < y := by omega
      cases hmem : (y :: ys).elem x with
      | false => rfl
      | true =>
        have hin : x ∈ y :: ys := List.elem_iff.mp hmem
        cases hin with
        | head => omega
        | tail _ htail =>
          have hlt := strictlySorted_head_lt hsort x htail
          omega
    rw [hleft, Nat.zero_add]
    have hloc : lo + (y - lo) = y := by omega
    rw [hloc, countRange_add]
    have hmid : countRange (fun x => (y :: ys).elem x) y 1 = 1 := by
      simp [countRange]
    rw [hmid]
    have hright_congr :
        countRange (fun x => (y :: ys).elem x) (y + 1) (lo + n - y - 1) =
        countRange (fun x => ys.elem x) (y + 1) (lo + n - y - 1) := by
      apply countRange_congr
      intro x hx1 _
      have hbeq : (x == y) = false := beq_false_of_ne (by omega)
      simp [List.elem, hbeq]
    rw [hright_congr]
    have hih : countRange (fun x => ys.elem x) (y + 1) (lo + n - y - 1) = ys.length :=
      ih (lo := y + 1) (n := lo + n - y - 1)
        (strictlySorted_tail hsort)
        (fun z hz => Nat.succ_le_of_lt (strictlySorted_head_lt hsort z hz))
        (fun z hz => by
          have hz_hi := hhi z (List.mem_cons_of_mem y hz)
          omega)
    rw [hih]
    simp [Nat.add_comm]

theorem arrayCard_eq_denotCard {W : Nat} {a : ArrayContainer} (ha : ArrayWF W a) :
    arrayCard a = denotCard W (arrayMem a) := by
  unfold arrayCard denotCard arrayMem
  exact (countRange_mem_sorted ha.1 (fun _ _ => Nat.zero_le _) (fun x hx => by
    simpa using ha.2 x hx)).symm

/-- Linear sorted merge union of two strictly sorted lists. -/
def mergeUnion : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeUnion xs (y :: ys)
    else if y < x then y :: mergeUnion (x :: xs) ys
    else x :: mergeUnion xs ys

/-- Linear sorted merge intersection of two strictly sorted lists. -/
def mergeInter : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x < y then mergeInter xs (y :: ys)
    else if y < x then mergeInter (x :: xs) ys
    else x :: mergeInter xs ys

/-- Linear sorted merge difference (`xs \ ys`) of two strictly sorted lists. -/
def mergeDiff : List Nat → List Nat → List Nat
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeDiff xs (y :: ys)
    else if y < x then mergeDiff (x :: xs) ys
    else mergeDiff xs ys

/-- Linear sorted merge symmetric difference (`xs ^ ys`) of two strictly sorted lists. -/
def mergeSymDiff : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeSymDiff xs (y :: ys)
    else if y < x then y :: mergeSymDiff (x :: xs) ys
    else mergeSymDiff xs ys

theorem mem_mergeUnion {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys) (v : Nat) :
    v ∈ mergeUnion xs ys ↔ v ∈ xs ∨ v ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeUnion]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeUnion]
    | cons y ys ihy =>
      simp only [mergeUnion]
      split
      · rename_i hlt
        simp only [List.mem_cons]
        rw [ihx (strictlySorted_tail hx) hy]
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | h | h) <;> simp_all
        · rintro ((rfl | h) | h) <;> simp_all
      · split
        · rename_i _ hgt
          simp only [List.mem_cons]
          rw [ihy (strictlySorted_tail hy)]
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | h | h) <;> simp_all
          · rintro (h | (rfl | h)) <;> simp_all
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          simp only [List.mem_cons]
          rw [ihx (strictlySorted_tail hx) (strictlySorted_tail hy)]
          constructor
          · rintro (rfl | h | h) <;> simp_all
          · rintro ((rfl | h) | (rfl | h)) <;> simp_all

theorem strictlySortedFrom_mergeUnion {lo : Nat} {xs ys : List Nat}
    (hx : StrictlySortedFrom lo xs) (hy : StrictlySortedFrom lo ys) :
    StrictlySortedFrom lo (mergeUnion xs ys) := by
  induction xs generalizing lo ys with
  | nil => simpa [mergeUnion] using hy
  | cons x xs ihx =>
    induction ys generalizing lo with
    | nil => simpa [mergeUnion] using hx
    | cons y ys ihy =>
      cases hx with | cons hlo_x hxs =>
      cases hy with | cons hlo_y hys =>
      simp only [mergeUnion]
      split
      · rename_i hlt
        exact StrictlySortedFrom.cons hlo_x
          (ihx hxs (StrictlySortedFrom.cons hlt hys))
      · split
        · rename_i _ hgt
          exact StrictlySortedFrom.cons hlo_y
            (ihy (StrictlySortedFrom.cons hgt hxs) hys)
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          exact StrictlySortedFrom.cons hlo_x (ihx hxs hys)

theorem strictlySorted_mergeUnion {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys) :
    StrictlySorted (mergeUnion xs ys) := by
  cases xs with
  | nil => simpa [mergeUnion] using hy
  | cons x xs =>
    cases ys with
    | nil => simpa [mergeUnion] using hx
    | cons y ys =>
      cases hx with | cons hxs =>
      cases hy with | cons hys =>
      simp only [mergeUnion]
      split
      · rename_i hlt
        exact StrictlySorted.cons (strictlySortedFrom_mergeUnion hxs (StrictlySortedFrom.cons hlt hys))
      · split
        · rename_i _ hgt
          exact StrictlySorted.cons (strictlySortedFrom_mergeUnion (StrictlySortedFrom.cons hgt hxs) hys)
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          exact StrictlySorted.cons (strictlySortedFrom_mergeUnion hxs hys)

theorem mem_mergeInter {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys) (v : Nat) :
    v ∈ mergeInter xs ys ↔ v ∈ xs ∧ v ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeInter]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeInter]
    | cons y ys ihy =>
      simp only [mergeInter]
      split
      · rename_i hlt
        rw [ihx (strictlySorted_tail hx) hy]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem x h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head =>
            cases h2 with
            | head => omega
            | tail _ h2t =>
              have := strictlySorted_head_lt hy v h2t
              omega
          | tail _ h1t => exact ⟨h1t, h2⟩
      · split
        · rename_i _ hgt
          rw [ihy (strictlySorted_tail hy)]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨h1, List.mem_cons_of_mem y h2⟩
          · intro ⟨h1, h2⟩
            cases h2 with
            | head =>
              cases h1 with
              | head => omega
              | tail _ h1t =>
                have := strictlySorted_head_lt hx v h1t
                omega
            | tail _ h2t => exact ⟨h1, h2t⟩
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          simp only [List.mem_cons]
          rw [ihx (strictlySorted_tail hx) (strictlySorted_tail hy)]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr h1, Or.inr h2⟩
          · rintro ⟨h1, h2⟩
            rcases h1 with h1 | h1
            · exact Or.inl h1
            · rcases h2 with h2 | h2
              · exact Or.inl h2
              · exact Or.inr ⟨h1, h2⟩

theorem strictlySortedFrom_mergeInter {lo : Nat} {xs ys : List Nat}
    (hx : StrictlySortedFrom lo xs) (hy : StrictlySortedFrom lo ys) :
    StrictlySortedFrom lo (mergeInter xs ys) := by
  induction xs generalizing lo ys with
  | nil => simp [mergeInter]; exact StrictlySortedFrom.nil lo
  | cons x xs ihx =>
    induction ys generalizing lo with
    | nil => simp [mergeInter]; exact StrictlySortedFrom.nil lo
    | cons y ys ihy =>
      cases hx with | cons hlo_x hxs =>
      cases hy with | cons hlo_y hys =>
      simp only [mergeInter]
      split
      · rename_i hlt
        exact ihx (strictlySortedFrom_weaken (Nat.le_of_lt hlo_x) hxs)
          (StrictlySortedFrom.cons hlo_y hys)
      · split
        · rename_i _ hgt
          exact ihy (StrictlySortedFrom.cons hlo_x hxs)
            (strictlySortedFrom_weaken (Nat.le_of_lt hlo_y) hys)
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          exact StrictlySortedFrom.cons hlo_x (ihx hxs hys)

theorem strictlySorted_mergeInter {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys) :
    StrictlySorted (mergeInter xs ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeInter]; exact StrictlySorted.nil
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeInter]; exact StrictlySorted.nil
    | cons y ys ihy =>
      simp only [mergeInter]
      split
      · exact ihx (strictlySorted_tail hx) hy
      · split
        · exact ihy (strictlySorted_tail hy)
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          cases hx with | cons hxs =>
          cases hy with | cons hys =>
          exact StrictlySorted.cons (strictlySortedFrom_mergeInter hxs hys)

theorem mem_mergeDiff {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys) (v : Nat) :
    v ∈ mergeDiff xs ys ↔ v ∈ xs ∧ v ∉ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeDiff]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeDiff]
    | cons y ys ihy =>
      simp only [mergeDiff]
      split
      · rename_i hlt
        rw [List.mem_cons, ihx (strictlySorted_tail hx) hy]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · refine ⟨List.mem_cons_self .., ?_⟩
            intro hin
            cases hin with
            | head => omega
            | tail _ htail =>
              have := strictlySorted_head_lt hy v htail
              omega
          · exact ⟨List.mem_cons_of_mem x h1, h2⟩
        · intro ⟨h1, h2⟩
          cases h1 with
          | head => exact Or.inl rfl
          | tail _ h1t => exact Or.inr ⟨h1t, h2⟩
      · split
        · rename_i _ hgt
          rw [ihy (strictlySorted_tail hy)]
          constructor
          · intro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            intro hin
            cases hin with
            | head =>
              cases h1 with
              | head => omega
              | tail _ h1t =>
                have := strictlySorted_head_lt hx v h1t
                omega
            | tail _ htail => exact h2 htail
          · intro ⟨h1, h2⟩
            exact ⟨h1, fun hin => h2 (List.mem_cons_of_mem y hin)⟩
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          rw [ihx (strictlySorted_tail hx) (strictlySorted_tail hy)]
          constructor
          · intro ⟨hm1, hm2⟩
            refine ⟨List.mem_cons_of_mem x hm1, ?_⟩
            intro hin
            cases hin with
            | head => exact strictlySorted_not_mem_tail hx hm1
            | tail _ htail => exact hm2 htail
          · intro ⟨hm1, hm2⟩
            cases hm1 with
            | head => exact absurd (List.mem_cons_self ..) hm2
            | tail _ h1t => exact ⟨h1t, fun hin => hm2 (List.mem_cons_of_mem x hin)⟩

theorem strictlySortedFrom_mergeDiff {lo : Nat} {xs ys : List Nat}
    (hx : StrictlySortedFrom lo xs) (hy : StrictlySortedFrom lo ys) :
    StrictlySortedFrom lo (mergeDiff xs ys) := by
  induction xs generalizing lo ys with
  | nil => simp [mergeDiff]; exact StrictlySortedFrom.nil lo
  | cons x xs ihx =>
    induction ys generalizing lo with
    | nil => simpa [mergeDiff] using hx
    | cons y ys ihy =>
      cases hx with | cons hlo_x hxs =>
      cases hy with | cons hlo_y hys =>
      simp only [mergeDiff]
      split
      · rename_i hlt
        exact StrictlySortedFrom.cons hlo_x
          (ihx hxs (StrictlySortedFrom.cons hlt hys))
      · split
        · rename_i _ hgt
          exact ihy (StrictlySortedFrom.cons hlo_x hxs)
            (strictlySortedFrom_weaken (Nat.le_of_lt hlo_y) hys)
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          exact ihx (strictlySortedFrom_weaken (Nat.le_of_lt hlo_x) hxs)
            (strictlySortedFrom_weaken (Nat.le_of_lt hlo_y) hys)

theorem strictlySorted_mergeDiff {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys) :
    StrictlySorted (mergeDiff xs ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeDiff]; exact StrictlySorted.nil
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [mergeDiff] using hx
    | cons y ys ihy =>
      simp only [mergeDiff]
      split
      · rename_i hlt
        cases hx with | cons hxs =>
        cases hy with | cons hys =>
        exact StrictlySorted.cons (strictlySortedFrom_mergeDiff hxs (StrictlySortedFrom.cons hlt hys))
      · split
        · exact ihy (strictlySorted_tail hy)
        · exact ihx (strictlySorted_tail hx) (strictlySorted_tail hy)

theorem mem_mergeSymDiff {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys) (v : Nat) :
    v ∈ mergeSymDiff xs ys ↔ (v ∈ xs ∧ v ∉ ys) ∨ (v ∉ xs ∧ v ∈ ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeSymDiff]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeSymDiff]
    | cons y ys ihy =>
      simp only [mergeSymDiff]
      split
      · rename_i hlt
        rw [List.mem_cons, ihx (strictlySorted_tail hx) hy]
        constructor
        · rintro (rfl | ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
          · refine Or.inl ⟨List.mem_cons_self .., ?_⟩
            intro hin
            cases hin with
            | head => omega
            | tail _ ht => have := strictlySorted_head_lt hy v ht; omega
          · exact Or.inl ⟨List.mem_cons_of_mem x hm1, hm2⟩
          · refine Or.inr ⟨?_, hm2⟩
            intro hin
            cases hin with
            | head =>
              cases hm2 with
              | head => omega
              | tail _ ht => have := strictlySorted_head_lt hy v ht; omega
            | tail _ ht => exact hm1 ht
        · rintro (⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
          · cases hm1 with
            | head => exact Or.inl rfl
            | tail _ ht => exact Or.inr (Or.inl ⟨ht, hm2⟩)
          · exact Or.inr (Or.inr ⟨fun ht => hm1 (List.mem_cons_of_mem x ht), hm2⟩)
      · split
        · rename_i _ hgt
          rw [List.mem_cons, ihy (strictlySorted_tail hy)]
          constructor
          · rintro (rfl | ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
            · refine Or.inr ⟨?_, List.mem_cons_self ..⟩
              intro hin
              cases hin with
              | head => omega
              | tail _ ht => have := strictlySorted_head_lt hx v ht; omega
            · refine Or.inl ⟨hm1, ?_⟩
              intro hin
              cases hin with
              | head =>
                cases hm1 with
                | head => omega
                | tail _ ht => have := strictlySorted_head_lt hx v ht; omega
              | tail _ ht => exact hm2 ht
            · exact Or.inr ⟨hm1, List.mem_cons_of_mem y hm2⟩
          · rintro (⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
            · exact Or.inr (Or.inl ⟨hm1, fun ht => hm2 (List.mem_cons_of_mem y ht)⟩)
            · cases hm2 with
              | head => exact Or.inl rfl
              | tail _ ht => exact Or.inr (Or.inr ⟨hm1, ht⟩)
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          rw [ihx (strictlySorted_tail hx) (strictlySorted_tail hy)]
          constructor
          · rintro (⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
            · refine Or.inl ⟨List.mem_cons_of_mem x hm1, ?_⟩
              intro hin
              cases hin with
              | head => exact strictlySorted_not_mem_tail hx hm1
              | tail _ ht => exact hm2 ht
            · refine Or.inr ⟨?_, List.mem_cons_of_mem x hm2⟩
              intro hin
              cases hin with
              | head => exact strictlySorted_not_mem_tail hy hm2
              | tail _ ht => exact hm1 ht
          · rintro (⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
            · cases hm1 with
              | head => exact absurd (List.mem_cons_self ..) hm2
              | tail _ ht => exact Or.inl ⟨ht, fun hin => hm2 (List.mem_cons_of_mem x hin)⟩
            · cases hm2 with
              | head => exact absurd (List.mem_cons_self ..) hm1
              | tail _ ht => exact Or.inr ⟨fun hin => hm1 (List.mem_cons_of_mem x hin), ht⟩

theorem strictlySortedFrom_mergeSymDiff {lo : Nat} {xs ys : List Nat}
    (hx : StrictlySortedFrom lo xs) (hy : StrictlySortedFrom lo ys) :
    StrictlySortedFrom lo (mergeSymDiff xs ys) := by
  induction xs generalizing lo ys with
  | nil => simpa [mergeSymDiff] using hy
  | cons x xs ihx =>
    induction ys generalizing lo with
    | nil => simpa [mergeSymDiff] using hx
    | cons y ys ihy =>
      cases hx with | cons hlo_x hxs =>
      cases hy with | cons hlo_y hys =>
      simp only [mergeSymDiff]
      split
      · rename_i hlt
        exact StrictlySortedFrom.cons hlo_x
          (ihx hxs (StrictlySortedFrom.cons hlt hys))
      · split
        · rename_i _ hgt
          exact StrictlySortedFrom.cons hlo_y
            (ihy (StrictlySortedFrom.cons hgt hxs) hys)
        · rename_i h1 h2
          have heq : x = y := by omega
          subst heq
          exact ihx (strictlySortedFrom_weaken (Nat.le_of_lt hlo_x) hxs)
            (strictlySortedFrom_weaken (Nat.le_of_lt hlo_y) hys)

theorem strictlySorted_mergeSymDiff {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys) :
    StrictlySorted (mergeSymDiff xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [mergeSymDiff] using hy
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [mergeSymDiff] using hx
    | cons y ys ihy =>
      simp only [mergeSymDiff]
      split
      · rename_i hlt
        cases hx with | cons hxs =>
        cases hy with | cons hys =>
        exact StrictlySorted.cons (strictlySortedFrom_mergeSymDiff hxs (StrictlySortedFrom.cons hlt hys))
      · split
        · rename_i _ hgt
          cases hx with | cons hxs =>
          cases hy with | cons hys =>
          exact StrictlySorted.cons (strictlySortedFrom_mergeSymDiff (StrictlySortedFrom.cons hgt hxs) hys)
        · exact ihx (strictlySorted_tail hx) (strictlySorted_tail hy)

def arrayUnion (a b : ArrayContainer) : ArrayContainer :=
  ⟨mergeUnion a.elems b.elems⟩

def arrayInter (a b : ArrayContainer) : ArrayContainer :=
  ⟨mergeInter a.elems b.elems⟩

def arrayDiff (a b : ArrayContainer) : ArrayContainer :=
  ⟨mergeDiff a.elems b.elems⟩

def arraySymDiff (a b : ArrayContainer) : ArrayContainer :=
  ⟨mergeSymDiff a.elems b.elems⟩

theorem arrayUnion_wf {W : Nat} {a b : ArrayContainer}
    (ha : ArrayWF W a) (hb : ArrayWF W b) : ArrayWF W (arrayUnion a b) := by
  refine ⟨strictlySorted_mergeUnion ha.1 hb.1, ?_⟩
  intro x hx
  rcases (mem_mergeUnion ha.1 hb.1 x).mp hx with h | h
  · exact ha.2 x h
  · exact hb.2 x h

theorem arrayInter_wf {W : Nat} {a b : ArrayContainer}
    (ha : ArrayWF W a) (hb : ArrayWF W b) : ArrayWF W (arrayInter a b) := by
  refine ⟨strictlySorted_mergeInter ha.1 hb.1, ?_⟩
  intro x hx
  exact ha.2 x ((mem_mergeInter ha.1 hb.1 x).mp hx).1

theorem arrayDiff_wf {W : Nat} {a b : ArrayContainer}
    (ha : ArrayWF W a) (hb : ArrayWF W b) : ArrayWF W (arrayDiff a b) := by
  refine ⟨strictlySorted_mergeDiff ha.1 hb.1, ?_⟩
  intro x hx
  exact ha.2 x ((mem_mergeDiff ha.1 hb.1 x).mp hx).1

theorem arraySymDiff_wf {W : Nat} {a b : ArrayContainer}
    (ha : ArrayWF W a) (hb : ArrayWF W b) : ArrayWF W (arraySymDiff a b) := by
  refine ⟨strictlySorted_mergeSymDiff ha.1 hb.1, ?_⟩
  intro x hx
  rcases (mem_mergeSymDiff ha.1 hb.1 x).mp hx with ⟨h, _⟩ | ⟨_, h⟩
  · exact ha.2 x h
  · exact hb.2 x h

theorem arrayMem_union {W : Nat} {a b : ArrayContainer}
    (ha : ArrayWF W a) (hb : ArrayWF W b) (x : Nat) :
    arrayMem (arrayUnion a b) x = (arrayMem a x || arrayMem b x) := by
  apply Bool.eq_iff_iff.mpr
  rw [arrayMem_eq_true_iff, Bool.or_eq_true, arrayMem_eq_true_iff, arrayMem_eq_true_iff]
  exact mem_mergeUnion ha.1 hb.1 x

theorem arrayMem_inter {W : Nat} {a b : ArrayContainer}
    (ha : ArrayWF W a) (hb : ArrayWF W b) (x : Nat) :
    arrayMem (arrayInter a b) x = (arrayMem a x && arrayMem b x) := by
  apply Bool.eq_iff_iff.mpr
  rw [arrayMem_eq_true_iff, Bool.and_eq_true, arrayMem_eq_true_iff, arrayMem_eq_true_iff]
  exact mem_mergeInter ha.1 hb.1 x

theorem arrayMem_diff {W : Nat} {a b : ArrayContainer}
    (ha : ArrayWF W a) (hb : ArrayWF W b) (x : Nat) :
    arrayMem (arrayDiff a b) x = (arrayMem a x && !arrayMem b x) := by
  apply Bool.eq_iff_iff.mpr
  rw [arrayMem_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true',
      arrayMem_eq_true_iff, arrayMem_eq_false_iff]
  exact mem_mergeDiff ha.1 hb.1 x

theorem arrayMem_symDiff {W : Nat} {a b : ArrayContainer}
    (ha : ArrayWF W a) (hb : ArrayWF W b) (x : Nat) :
    arrayMem (arraySymDiff a b) x = xor (arrayMem a x) (arrayMem b x) := by
  apply Bool.eq_iff_iff.mpr
  rw [arrayMem_eq_true_iff]
  simp only [arraySymDiff]
  rw [mem_mergeSymDiff ha.1 hb.1 x]
  cases ha_m : arrayMem a x <;> cases hb_m : arrayMem b x
  · rw [arrayMem_eq_false_iff] at ha_m hb_m
    simp [ha_m, hb_m]
  · rw [arrayMem_eq_false_iff] at ha_m
    rw [arrayMem_eq_true_iff] at hb_m
    simp [ha_m, hb_m]
  · rw [arrayMem_eq_true_iff] at ha_m
    rw [arrayMem_eq_false_iff] at hb_m
    simp [ha_m, hb_m]
  · rw [arrayMem_eq_true_iff] at ha_m hb_m
    simp [ha_m, hb_m]

/-! ============================================================================
    Part 2: 64-bit Bitmap Container (Dense Container)
    ============================================================================ -/

/-- Exact 64-bit machine word backing dense Roaring bitmap containers. -/
abbrev Word64 := BitVec 64

/-- Dense 64-bit word bitmap container. -/
structure BitmapContainer where
  words : List Word64
  deriving DecidableEq, Repr

/-- Well-formedness of a 64-bit bitmap container of exactly `W` words. -/
def BitmapWF (W : Nat) (b : BitmapContainer) : Prop :=
  b.words.length = W

/-- Word-list membership at bit index `x`. -/
def wordsMem (ws : List Word64) (x : Nat) : Bool :=
  match ws[x / wordBits]? with
  | some w => w.getLsbD (x % wordBits)
  | none => false

/-- Membership test for a 64-bit bitmap container. -/
def bitmapMem (b : BitmapContainer) (x : Nat) : Bool :=
  wordsMem b.words x

theorem bitmapMem_out_of_bounds {W : Nat} {b : BitmapContainer}
    (hb : BitmapWF W b) {x : Nat} (hx : universeSize W ≤ x) :
    bitmapMem b x = false := by
  unfold bitmapMem wordsMem
  have hge : b.words.length ≤ x / wordBits := by
    rw [hb]
    unfold universeSize wordBits at hx
    unfold wordBits
    omega
  rw [List.getElem?_eq_none hge]

/-- Popcount of a single 64-bit word. -/
def wordPopcount (w : Word64) : Nat :=
  countRange (fun bi => w.getLsbD bi) 0 wordBits

/-- Total popcount across a list of 64-bit words. -/
def wordsPopcount : List Word64 → Nat
  | [] => 0
  | w :: ws => wordPopcount w + wordsPopcount ws

/-- Cardinality of a 64-bit bitmap container. -/
def bitmapCard (b : BitmapContainer) : Nat :=
  wordsPopcount b.words

theorem wordsPopcount_eq_countRange (ws : List Word64) :
    wordsPopcount ws = countRange (wordsMem ws) 0 (universeSize ws.length) := by
  induction ws with
  | nil =>
    simp [wordsPopcount, universeSize, countRange]
  | cons w ws ih =>
    simp only [wordsPopcount, List.length_cons]
    have hsplit : universeSize (ws.length + 1) = wordBits + universeSize ws.length := by
      unfold universeSize wordBits
      omega
    rw [hsplit, countRange_add]
    have hhead : countRange (wordsMem (w :: ws)) 0 wordBits = wordPopcount w := by
      unfold wordPopcount
      apply countRange_congr
      intro x _ hx2
      have hdiv : x / wordBits = 0 := by unfold wordBits at hx2 ⊢; omega
      have hmod : x % wordBits = x := by unfold wordBits at hx2 ⊢; omega
      simp [wordsMem, hdiv, hmod]
    have htail : countRange (wordsMem (w :: ws)) (0 + wordBits) (universeSize ws.length) =
                 countRange (wordsMem ws) 0 (universeSize ws.length) := by
      rw [countRange_shift]
      apply countRange_congr
      intro x _ _
      have hdiv : (x + wordBits) / wordBits = x / wordBits + 1 := by
        unfold wordBits; omega
      have hmod : (x + wordBits) % wordBits = x % wordBits := by
        unfold wordBits; omega
      simp [wordsMem, hdiv, hmod]
    rw [hhead, htail, ih]

theorem bitmapCard_eq_denotCard {W : Nat} {b : BitmapContainer} (hb : BitmapWF W b) :
    bitmapCard b = denotCard W (bitmapMem b) := by
  unfold bitmapCard denotCard bitmapMem
  rw [wordsPopcount_eq_countRange, hb]

theorem bitmapContainer_eq_of_mem_eq {W : Nat} {a b : BitmapContainer}
    (ha : BitmapWF W a) (hb : BitmapWF W b)
    (heq : ∀ x, bitmapMem a x = bitmapMem b x) : a = b := by
  cases a with | mk wa =>
  cases b with | mk wb =>
  congr 1
  apply List.ext_getElem (by rw [ha, hb])
  intro i hi1 hi2
  apply BitVec.eq_of_getLsbD_eq
  intro bi hbi
  have h := heq (i * wordBits + bi)
  unfold bitmapMem wordsMem at h
  have hdiv : (i * wordBits + bi) / wordBits = i := by
    unfold wordBits; omega
  have hmod : (i * wordBits + bi) % wordBits = bi := by
    unfold wordBits; omega
  rw [hdiv, hmod, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h
  exact h

/-- Word-by-word bitwise union of two 64-bit bitmap containers. -/
def bitmapUnion (a b : BitmapContainer) : BitmapContainer :=
  ⟨List.zipWith (· ||| ·) a.words b.words⟩

/-- Word-by-word bitwise intersection of two 64-bit bitmap containers. -/
def bitmapInter (a b : BitmapContainer) : BitmapContainer :=
  ⟨List.zipWith (· &&& ·) a.words b.words⟩

/-- Word-by-word bitwise difference (`a \ b`) of two 64-bit bitmap containers. -/
def bitmapDiff (a b : BitmapContainer) : BitmapContainer :=
  ⟨List.zipWith (fun wa wb => wa &&& ~~~wb) a.words b.words⟩

/-- Word-by-word bitwise symmetric difference (`a ^ b`) of two 64-bit bitmap containers. -/
def bitmapSymDiff (a b : BitmapContainer) : BitmapContainer :=
  ⟨List.zipWith (· ^^^ ·) a.words b.words⟩

theorem bitmapUnion_wf {W : Nat} {a b : BitmapContainer}
    (ha : BitmapWF W a) (hb : BitmapWF W b) : BitmapWF W (bitmapUnion a b) := by
  unfold BitmapWF at ha hb ⊢
  simp [bitmapUnion, ha, hb]

theorem bitmapInter_wf {W : Nat} {a b : BitmapContainer}
    (ha : BitmapWF W a) (hb : BitmapWF W b) : BitmapWF W (bitmapInter a b) := by
  unfold BitmapWF at ha hb ⊢
  simp [bitmapInter, ha, hb]

theorem bitmapDiff_wf {W : Nat} {a b : BitmapContainer}
    (ha : BitmapWF W a) (hb : BitmapWF W b) : BitmapWF W (bitmapDiff a b) := by
  unfold BitmapWF at ha hb ⊢
  simp [bitmapDiff, ha, hb]

theorem bitmapSymDiff_wf {W : Nat} {a b : BitmapContainer}
    (ha : BitmapWF W a) (hb : BitmapWF W b) : BitmapWF W (bitmapSymDiff a b) := by
  unfold BitmapWF at ha hb ⊢
  simp [bitmapSymDiff, ha, hb]

theorem bitmapMem_union {W : Nat} {a b : BitmapContainer}
    (ha : BitmapWF W a) (hb : BitmapWF W b) (x : Nat) :
    bitmapMem (bitmapUnion a b) x = (bitmapMem a x || bitmapMem b x) := by
  unfold BitmapWF at ha hb
  unfold bitmapMem wordsMem bitmapUnion
  by_cases h : x / wordBits < W
  · have h1 : x / wordBits < a.words.length := by omega
    have h2 : x / wordBits < b.words.length := by omega
    have h3 : x / wordBits < (List.zipWith (· ||| ·) a.words b.words).length := by
      simp [ha, hb, h]
    rw [List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp [BitVec.getLsbD_or]
  · have h1 : a.words.length ≤ x / wordBits := by omega
    have h2 : b.words.length ≤ x / wordBits := by omega
    have h3 : (List.zipWith (· ||| ·) a.words b.words).length ≤ x / wordBits := by
      simp [ha, hb]; omega
    rw [List.getElem?_eq_none h3, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    rfl

theorem bitmapMem_inter {W : Nat} {a b : BitmapContainer}
    (ha : BitmapWF W a) (hb : BitmapWF W b) (x : Nat) :
    bitmapMem (bitmapInter a b) x = (bitmapMem a x && bitmapMem b x) := by
  unfold BitmapWF at ha hb
  unfold bitmapMem wordsMem bitmapInter
  by_cases h : x / wordBits < W
  · have h1 : x / wordBits < a.words.length := by omega
    have h2 : x / wordBits < b.words.length := by omega
    have h3 : x / wordBits < (List.zipWith (· &&& ·) a.words b.words).length := by
      simp [ha, hb, h]
    rw [List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp [BitVec.getLsbD_and]
  · have h1 : a.words.length ≤ x / wordBits := by omega
    have h2 : b.words.length ≤ x / wordBits := by omega
    have h3 : (List.zipWith (· &&& ·) a.words b.words).length ≤ x / wordBits := by
      simp [ha, hb]; omega
    rw [List.getElem?_eq_none h3, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    rfl

theorem bitmapMem_diff {W : Nat} {a b : BitmapContainer}
    (ha : BitmapWF W a) (hb : BitmapWF W b) (x : Nat) :
    bitmapMem (bitmapDiff a b) x = (bitmapMem a x && !bitmapMem b x) := by
  unfold BitmapWF at ha hb
  unfold bitmapMem wordsMem bitmapDiff
  by_cases h : x / wordBits < W
  · have h1 : x / wordBits < a.words.length := by omega
    have h2 : x / wordBits < b.words.length := by omega
    have h3 : x / wordBits < (List.zipWith (fun wa wb => wa &&& ~~~wb) a.words b.words).length := by
      simp [ha, hb, h]
    have hmod : x % wordBits < 64 := by unfold wordBits; omega
    rw [List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp [hmod]
  · have h1 : a.words.length ≤ x / wordBits := by omega
    have h2 : b.words.length ≤ x / wordBits := by omega
    have h3 : (List.zipWith (fun wa wb => wa &&& ~~~wb) a.words b.words).length ≤ x / wordBits := by
      simp [ha, hb]; omega
    rw [List.getElem?_eq_none h3, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    rfl

theorem bitmapMem_symDiff {W : Nat} {a b : BitmapContainer}
    (ha : BitmapWF W a) (hb : BitmapWF W b) (x : Nat) :
    bitmapMem (bitmapSymDiff a b) x = xor (bitmapMem a x) (bitmapMem b x) := by
  unfold BitmapWF at ha hb
  unfold bitmapMem wordsMem bitmapSymDiff
  by_cases h : x / wordBits < W
  · have h1 : x / wordBits < a.words.length := by omega
    have h2 : x / wordBits < b.words.length := by omega
    have h3 : x / wordBits < (List.zipWith (· ^^^ ·) a.words b.words).length := by
      simp [ha, hb, h]
    rw [List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp [BitVec.getLsbD_xor]
  · have h1 : a.words.length ≤ x / wordBits := by omega
    have h2 : b.words.length ≤ x / wordBits := by omega
    have h3 : (List.zipWith (· ^^^ ·) a.words b.words).length ≤ x / wordBits := by
      simp [ha, hb]; omega
    rw [List.getElem?_eq_none h3, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    rfl

/-! ============================================================================
    Part 3: Run-Length Interval Container
    ============================================================================ -/

/-- A closed non-empty interval `[start, start + len]` of consecutive bit indices. -/
structure Run where
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Inclusive upper endpoint of a run. -/
def Run.endIdx (r : Run) : Nat := r.start + r.len

/-- Number of elements in a run (`len + 1 ≥ 1`). -/
def Run.size (r : Run) : Nat := r.len + 1

/-- Membership test for a single run `[start, start + len]`. -/
def runContains (r : Run) (x : Nat) : Bool :=
  decide (r.start ≤ x ∧ x ≤ r.endIdx)

theorem runContains_eq_true (r : Run) (x : Nat) :
    runContains r x = true ↔ r.start ≤ x ∧ x ≤ r.endIdx := by
  simp [runContains]

/-- Run-length interval container storing canonical maximally merged runs. -/
structure RunContainer where
  runs : List Run
  deriving DecidableEq, Repr

/-- Strictly separated runs: every run starts strictly after `lo`, and consecutive
    runs have at least a 1-element gap (`r1.endIdx + 1 < r2.start`). -/
inductive RunsSeparatedFrom : Nat → List Run → Prop where
  | nil (lo : Nat) : RunsSeparatedFrom lo []
  | cons {lo : Nat} {r : Run} {rs : List Run} :
      lo < r.start → RunsSeparatedFrom (r.endIdx + 1) rs → RunsSeparatedFrom lo (r :: rs)

/-- Canonical run list: sorted, disjoint, and maximally merged (no adjacent runs). -/
inductive RunsCanonical : List Run → Prop where
  | nil : RunsCanonical []
  | cons {r : Run} {rs : List Run} :
      RunsSeparatedFrom (r.endIdx + 1) rs → RunsCanonical (r :: rs)

/-- Well-formedness of a run container over `W` 64-bit words. -/
def RunWF (W : Nat) (rc : RunContainer) : Prop :=
  RunsCanonical rc.runs ∧ ∀ r ∈ rc.runs, r.endIdx < universeSize W

/-- Membership test over a list of runs. -/
def runsMem : List Run → Nat → Bool
  | [], _ => false
  | r :: rs, x => runContains r x || runsMem rs x

/-- Membership test for a run-length interval container. -/
def runMem (rc : RunContainer) (x : Nat) : Bool :=
  runsMem rc.runs x

/-- Total cardinality across a list of runs. -/
def runsCard : List Run → Nat
  | [] => 0
  | r :: rs => r.size + runsCard rs

/-- Cardinality of a run-length interval container. -/
def runCard (rc : RunContainer) : Nat :=
  runsCard rc.runs

theorem runsSeparatedFrom_gt {lo : Nat} {rs : List Run}
    (h : RunsSeparatedFrom lo rs) : ∀ r ∈ rs, lo < r.start := by
  induction h with
  | nil => intro r hr; cases hr
  | cons hlt _ ih =>
    intro r' hr'
    cases hr' with
    | head => exact hlt
    | tail _ hmem =>
      have h1 := ih r' hmem
      unfold Run.endIdx at h1
      omega

theorem runsCanonical_tail {r : Run} {rs : List Run}
    (h : RunsCanonical (r :: rs)) : RunsCanonical rs := by
  cases h with
  | cons hsep =>
    cases hsep with
    | nil => exact RunsCanonical.nil
    | cons _ hrest => exact RunsCanonical.cons hrest

theorem runsSeparatedFrom_mem_false {lo : Nat} {rs : List Run}
    (h : RunsSeparatedFrom lo rs) {x : Nat} (hx : x ≤ lo) :
    runsMem rs x = false := by
  induction rs generalizing lo with
  | nil => rfl
  | cons r rs ih =>
    cases h with | cons hlt hrest =>
    simp only [runsMem, Bool.or_eq_false_iff]
    constructor
    · simp only [runContains, decide_eq_false_iff_not]
      omega
    · exact ih hrest (by unfold Run.endIdx; omega)

theorem runsMem_eq_true_iff (rs : List Run) (x : Nat) :
    runsMem rs x = true ↔ ∃ r ∈ rs, r.start ≤ x ∧ x ≤ r.endIdx := by
  induction rs with
  | nil => simp [runsMem]
  | cons r rs ih =>
    simp only [runsMem, Bool.or_eq_true, runContains, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨r', hr', h'⟩)
      · exact ⟨r, Or.inl rfl, h⟩
      · exact ⟨r', Or.inr hr', h'⟩
    · rintro ⟨r', (rfl | hr'), h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨r', hr', h'⟩

theorem runMem_out_of_bounds {W : Nat} {rc : RunContainer}
    (hrc : RunWF W rc) {x : Nat} (hx : universeSize W ≤ x) :
    runMem rc x = false := by
  cases h : runMem rc x with
  | false => rfl
  | true =>
    rcases (runsMem_eq_true_iff rc.runs x).mp h with ⟨r, hr, _, hle⟩
    have hlt := hrc.2 r hr
    omega

/-- Canonical uniqueness of `RunsCanonical` lists with identical membership. -/
theorem runsCanonical_eq_of_mem_eq {rs1 rs2 : List Run}
    (h1 : RunsCanonical rs1) (h2 : RunsCanonical rs2)
    (heq : ∀ x, runsMem rs1 x = runsMem rs2 x) : rs1 = rs2 := by
  induction rs1 generalizing rs2 with
  | nil =>
    cases rs2 with
    | nil => rfl
    | cons r2 rs2' =>
      have h := heq r2.start
      simp [runsMem, runContains, Run.endIdx] at h
  | cons r1 rs1' ih =>
    cases rs2 with
    | nil =>
      have h := heq r1.start
      simp [runsMem, runContains, Run.endIdx] at h
    | cons r2 rs2' =>
      cases h1 with | cons hsep1 =>
      cases h2 with | cons hsep2 =>
      have hstart : r1.start = r2.start := by
        by_cases heqs : r1.start = r2.start
        · exact heqs
        · exfalso
          by_cases hlt : r1.start < r2.start
          · have hm := heq r1.start
            have hl : runsMem (r1 :: rs1') r1.start = true := by
              simp [runsMem, runContains, Run.endIdx]
            have hr : runsMem (r2 :: rs2') r1.start = false := by
              simp only [runsMem, Bool.or_eq_false_iff]
              constructor
              · simp [runContains]; omega
              · exact runsSeparatedFrom_mem_false hsep2 (by unfold Run.endIdx; omega)
            rw [hl, hr] at hm
            cases hm
          · have hgt : r2.start < r1.start := by omega
            have hm := heq r2.start
            have hr : runsMem (r2 :: rs2') r2.start = true := by
              simp [runsMem, runContains, Run.endIdx]
            have hl : runsMem (r1 :: rs1') r2.start = false := by
              simp only [runsMem, Bool.or_eq_false_iff]
              constructor
              · simp [runContains]; omega
              · exact runsSeparatedFrom_mem_false hsep1 (by unfold Run.endIdx; omega)
            rw [hl, hr] at hm
            cases hm
      have hend : r1.endIdx = r2.endIdx := by
        by_cases heqe : r1.endIdx = r2.endIdx
        · exact heqe
        · exfalso
          by_cases hlt : r1.endIdx < r2.endIdx
          · have hm := heq (r1.endIdx + 1)
            have hl : runsMem (r1 :: rs1') (r1.endIdx + 1) = false := by
              simp only [runsMem, Bool.or_eq_false_iff]
              constructor
              · simp [runContains]
              · exact runsSeparatedFrom_mem_false hsep1 (Nat.le_refl _)
            have hr : runsMem (r2 :: rs2') (r1.endIdx + 1) = true := by
              simp only [runsMem, Bool.or_eq_true, runContains_eq_true]
              left
              unfold Run.endIdx at *
              omega
            rw [hl, hr] at hm
            cases hm
          · have hgt : r2.endIdx < r1.endIdx := by omega
            have hm := heq (r2.endIdx + 1)
            have hr : runsMem (r2 :: rs2') (r2.endIdx + 1) = false := by
              simp only [runsMem, Bool.or_eq_false_iff]
              constructor
              · simp [runContains]
              · exact runsSeparatedFrom_mem_false hsep2 (Nat.le_refl _)
            have hl : runsMem (r1 :: rs1') (r2.endIdx + 1) = true := by
              simp only [runsMem, Bool.or_eq_true, runContains_eq_true]
              left
              unfold Run.endIdx at *
              omega
            rw [hl, hr] at hm
            cases hm
      have hlen : r1.len = r2.len := by
        unfold Run.endIdx at hend
        omega
      have hr_eq : r1 = r2 := by
        cases r1; cases r2; simp only at hstart hlen; subst hstart; subst hlen; rfl
      subst hr_eq
      congr 1
      apply ih (runsCanonical_tail (RunsCanonical.cons hsep1))
               (runsCanonical_tail (RunsCanonical.cons hsep2))
      intro x
      by_cases hx : x ≤ r1.endIdx + 1
      · rw [runsSeparatedFrom_mem_false hsep1 hx, runsSeparatedFrom_mem_false hsep2 hx]
      · have hnot : runContains r1 x = false := by
          simp [runContains]; omega
        have hm := heq x
        simp only [runsMem, hnot, Bool.false_or] at hm
        exact hm

theorem runContainer_eq_of_mem_eq {W : Nat} {a b : RunContainer}
    (ha : RunWF W a) (hb : RunWF W b)
    (heq : ∀ x, runMem a x = runMem b x) : a = b := by
  cases a; cases b
  congr 1
  exact runsCanonical_eq_of_mem_eq ha.1 hb.1 heq

theorem countRange_runsMem {rs : List Run} {lo n : Nat}
    (hcan : RunsCanonical rs)
    (hlo : ∀ r ∈ rs, lo ≤ r.start)
    (hhi : ∀ r ∈ rs, r.endIdx < lo + n) :
    countRange (runsMem rs) lo n = runsCard rs := by
  induction rs generalizing lo n with
  | nil =>
    exact countRange_zero_of_false (fun _ _ _ => rfl)
  | cons r rs ih =>
    cases hcan with | cons hsep =>
    have hr_lo : lo ≤ r.start := hlo r (List.mem_cons_self ..)
    have hr_hi : r.endIdx < lo + n := hhi r (List.mem_cons_self ..)
    have hsplit : n = (r.start - lo) + (r.size + (lo + n - (r.endIdx + 1))) := by
      unfold Run.size Run.endIdx at *; omega
    rw [hsplit, countRange_add]
    have hleft : countRange (runsMem (r :: rs)) lo (r.start - lo) = 0 := by
      apply countRange_zero_of_false
      intro x _ hx2
      simp only [runsMem, Bool.or_eq_false_iff]
      constructor
      · simp [runContains]; omega
      · exact runsSeparatedFrom_mem_false hsep (by unfold Run.endIdx; omega)
    rw [hleft, Nat.zero_add]
    have hloc1 : lo + (r.start - lo) = r.start := by omega
    rw [hloc1, countRange_add]
    have hmid : countRange (runsMem (r :: rs)) r.start r.size = r.size := by
      apply countRange_eq_len_of_true
      intro x hx1 hx2
      simp only [runsMem, Bool.or_eq_true, runContains, decide_eq_true_eq]
      left
      unfold Run.size Run.endIdx at *
      omega
    rw [hmid]
    have hloc2 : r.start + r.size = r.endIdx + 1 := by
      unfold Run.size Run.endIdx; omega
    rw [hloc2]
    have hright_congr :
        countRange (runsMem (r :: rs)) (r.endIdx + 1) (lo + n - (r.endIdx + 1)) =
        countRange (runsMem rs) (r.endIdx + 1) (lo + n - (r.endIdx + 1)) := by
      apply countRange_congr
      intro x hx1 _
      have hnot : runContains r x = false := by
        simp [runContains]; omega
      simp [runsMem, hnot]
    rw [hright_congr]
    have hih := ih (lo := r.endIdx + 1) (n := lo + n - (r.endIdx + 1))
      (runsCanonical_tail (RunsCanonical.cons hsep))
      (fun r' hr' => Nat.le_of_lt (runsSeparatedFrom_gt hsep r' hr'))
      (fun r' hr' => by
        have := hhi r' (List.mem_cons_of_mem r hr')
        omega)
    rw [hih]
    rfl

theorem runCard_eq_denotCard {W : Nat} {rc : RunContainer} (hrc : RunWF W rc) :
    runCard rc = denotCard W (runMem rc) := by
  unfold runCard denotCard runMem
  exact (countRange_runsMem hrc.1 (fun _ _ => Nat.zero_le _) (fun r hr => by
    simpa using hrc.2 r hr)).symm

/-! ============================================================================
    Part 4: Exact Container Conversions (`array <-> bitmap <-> run`)
    ============================================================================ -/

/-- Build a 64-bit word setting bit `bi ∈ [0, k)` iff `p (base + bi) = true`. -/
def buildWord (p : Nat → Bool) (base : Nat) : Nat → Word64
  | 0 => 0#64
  | k + 1 =>
    let acc := buildWord p base k
    if p (base + k) then acc ||| (1#64 <<< k) else acc

theorem buildWord_getLsbD (p : Nat → Bool) (base : Nat) (k : Nat) (bi : Nat) (hbi : bi < 64) :
    (buildWord p base k).getLsbD bi = (decide (bi < k) && p (base + bi)) := by
  induction k with
  | zero =>
    simp [buildWord]
  | succ k ih =>
    simp only [buildWord]
    split
    · rename_i hp
      rw [BitVec.getLsbD_or, ih]
      by_cases heq : bi = k
      · subst heq
        simp [hp, hbi]
      · have hshift : (1#64 <<< k).getLsbD bi = false := by
          rw [BitVec.getLsbD_shiftLeft]
          by_cases hlt : bi < k
          · have hnot : ¬(k ≤ bi) := by omega
            simp [hnot]
          · have hsub : bi - k ≠ 0 := by omega
            simp [hbi, BitVec.getLsbD_one, hsub]
        rw [hshift, Bool.or_false]
        have hiff : (bi < k) ↔ (bi < k + 1) := by omega
        by_cases hlt : bi < k
        · simp [hlt, hiff.mp hlt]
        · have hnot : ¬(bi < k + 1) := by omega
          simp [hlt, hnot]
    · rename_i hp
      rw [ih]
      by_cases heq : bi = k
      · subst heq
        have hpf : p (base + bi) = false := by
          cases h : p (base + bi) with
          | false => rfl
          | true => exact absurd h hp
        simp [hpf]
      · by_cases hlt : bi < k
        · have hlt' : bi < k + 1 := by omega
          simp [hlt, hlt']
        · have hnot : ¬(bi < k + 1) := by omega
          simp [hlt, hnot]

/-- Build `n` 64-bit words starting at word index `startWord`. -/
def buildWords (p : Nat → Bool) (startWord : Nat) : Nat → List Word64
  | 0 => []
  | n + 1 => buildWord p (startWord * wordBits) wordBits :: buildWords p (startWord + 1) n

theorem buildWords_length (p : Nat → Bool) (startWord n : Nat) :
    (buildWords p startWord n).length = n := by
  induction n generalizing startWord with
  | zero => rfl
  | succ n ih => simp [buildWords, ih]

theorem buildWords_getElem? (p : Nat → Bool) (startWord n i : Nat) :
    (buildWords p startWord n)[i]? =
      if i < n then some (buildWord p ((startWord + i) * wordBits) wordBits) else none := by
  induction n generalizing startWord i with
  | zero => simp [buildWords]
  | succ n ih =>
    cases i with
    | zero => simp [buildWords]
    | succ i =>
      simp only [buildWords, List.getElem?_cons_succ]
      rw [ih (startWord + 1) i]
      have h1 : startWord + 1 + i = startWord + (i + 1) := by omega
      have h2 : (i < n) ↔ (i + 1 < n + 1) := by omega
      by_cases hlt : i < n
      · simp [hlt, h2.mp hlt, h1]
      · have hnot : ¬(i + 1 < n + 1) := by omega
        simp [hlt, hnot]

/-- Convert a sorted array container into a 64-bit bitmap container of `W` words. -/
def arrayToBitmap (W : Nat) (a : ArrayContainer) : BitmapContainer :=
  ⟨buildWords (arrayMem a) 0 W⟩

theorem arrayToBitmap_wf (W : Nat) (a : ArrayContainer) :
    BitmapWF W (arrayToBitmap W a) := by
  simp [BitmapWF, arrayToBitmap, buildWords_length]

theorem bitmapMem_arrayToBitmap {W : Nat} {a : ArrayContainer}
    (ha : ArrayWF W a) (x : Nat) :
    bitmapMem (arrayToBitmap W a) x = arrayMem a x := by
  unfold bitmapMem wordsMem arrayToBitmap
  rw [buildWords_getElem?]
  by_cases h : x / wordBits < W
  · simp only [h, ↓reduceIte, Nat.zero_add]
    have hmod : x % wordBits < 64 := by unfold wordBits; omega
    rw [buildWord_getLsbD (arrayMem a) (x / wordBits * wordBits) wordBits (x % wordBits) hmod]
    have hlt : x % wordBits < wordBits := hmod
    have hrecon : x / wordBits * wordBits + x % wordBits = x := by
      unfold wordBits; omega
    simp [hlt, hrecon]
  · simp only [h, ↓reduceIte]
    have hoob : universeSize W ≤ x := by
      unfold universeSize wordBits at *; omega
    exact (arrayMem_out_of_bounds ha hoob).symm

/-- Collect all indices in `[lo, lo + n)` satisfying predicate `p` in ascending order. -/
def collectRange (p : Nat → Bool) (lo : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    if p lo then lo :: collectRange p (lo + 1) n
    else collectRange p (lo + 1) n

theorem mem_collectRange (p : Nat → Bool) (lo n x : Nat) :
    x ∈ collectRange p lo n ↔ lo ≤ x ∧ x < lo + n ∧ p x = true := by
  induction n generalizing lo with
  | zero =>
    simp [collectRange]
    omega
  | succ n ih =>
    simp only [collectRange]
    split
    · rename_i hp
      rw [List.mem_cons, ih (lo + 1)]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Nat.le_refl _, by omega, hp⟩
        · exact ⟨by omega, by omega, h3⟩
      · intro ⟨h1, h2, h3⟩
        by_cases heq : x = lo
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, by omega, h3⟩
    · rename_i hp
      rw [ih (lo + 1)]
      constructor
      · intro ⟨h1, h2, h3⟩
        exact ⟨by omega, by omega, h3⟩
      · intro ⟨h1, h2, h3⟩
        have hne : x ≠ lo := by
          intro heq
          subst heq
          exact hp h3
        exact ⟨by omega, by omega, h3⟩

theorem strictlySortedFrom_collectRange (p : Nat → Bool) (prev lo n : Nat) (hlt : prev < lo) :
    StrictlySortedFrom prev (collectRange p lo n) := by
  induction n generalizing prev lo with
  | zero => exact StrictlySortedFrom.nil prev
  | succ n ih =>
    simp only [collectRange]
    split
    · exact StrictlySortedFrom.cons hlt (ih lo (lo + 1) (by omega))
    · exact ih prev (lo + 1) (by omega)

theorem strictlySorted_collectRange (p : Nat → Bool) (lo n : Nat) :
    StrictlySorted (collectRange p lo n) := by
  induction n generalizing lo with
  | zero => exact StrictlySorted.nil
  | succ n ih =>
    simp only [collectRange]
    split
    · exact StrictlySorted.cons (strictlySortedFrom_collectRange p lo (lo + 1) n (by omega))
    · exact ih (lo + 1)

/-- Convert a 64-bit bitmap container into a sorted array container. -/
def bitmapToArray (b : BitmapContainer) : ArrayContainer :=
  ⟨collectRange (bitmapMem b) 0 (universeSize b.words.length)⟩

theorem bitmapToArray_wf {W : Nat} {b : BitmapContainer} (hb : BitmapWF W b) :
    ArrayWF W (bitmapToArray b) := by
  refine ⟨strictlySorted_collectRange .., ?_⟩
  intro x hx
  have h := (mem_collectRange (bitmapMem b) 0 (universeSize b.words.length) x).mp hx
  rw [hb] at h
  omega

theorem arrayMem_bitmapToArray (b : BitmapContainer) (x : Nat) :
    arrayMem (bitmapToArray b) x = bitmapMem b x := by
  apply Bool.eq_iff_iff.mpr
  rw [arrayMem_eq_true_iff]
  simp only [bitmapToArray]
  rw [mem_collectRange]
  constructor
  · intro ⟨_, _, hm⟩; exact hm
  · intro hm
    refine ⟨Nat.zero_le _, ?_, hm⟩
    by_cases hlt : x < universeSize b.words.length
    · omega
    · exfalso
      have hoob : universeSize b.words.length ≤ x := by omega
      have hf := bitmapMem_out_of_bounds (W := b.words.length) (b := b) rfl hoob
      rw [hf] at hm
      cases hm

/-- Expand a single run `[start, start + len]` into an ascending list. -/
def expandRun (start : Nat) : Nat → List Nat
  | 0 => [start]
  | k + 1 => start :: expandRun (start + 1) k

theorem mem_expandRun (start k x : Nat) :
    x ∈ expandRun start k ↔ start ≤ x ∧ x ≤ start + k := by
  induction k generalizing start with
  | zero =>
    simp [expandRun]
    omega
  | succ k ih =>
    simp only [expandRun, List.mem_cons, ih (start + 1)]
    omega

/-- Expand a list of runs into an ascending list of elements. -/
def expandRuns : List Run → List Nat
  | [] => []
  | r :: rs => expandRun r.start r.len ++ expandRuns rs

theorem mem_expandRuns (rs : List Run) (x : Nat) :
    x ∈ expandRuns rs ↔ runsMem rs x = true := by
  induction rs with
  | nil => simp [expandRuns, runsMem]
  | cons r rs ih =>
    simp only [expandRuns, List.mem_append, mem_expandRun, ih, runsMem,
               Bool.or_eq_true, runContains_eq_true, Run.endIdx]

theorem strictlySortedFrom_expandRun_append {lo start k : Nat} {tail : List Nat}
    (hlt : lo < start) (htail : StrictlySortedFrom (start + k) tail) :
    StrictlySortedFrom lo (expandRun start k ++ tail) := by
  induction k generalizing lo start with
  | zero =>
    simp only [expandRun, List.cons_append, List.nil_append]
    exact StrictlySortedFrom.cons hlt (by simpa using htail)
  | succ k ih =>
    simp only [expandRun, List.cons_append]
    exact StrictlySortedFrom.cons hlt (ih (by omega) (by
      have h : start + 1 + k = start + (k + 1) := by omega
      rwa [h]))

theorem strictlySortedFrom_expandRuns {lo : Nat} {rs : List Run}
    (hsep : RunsSeparatedFrom lo rs) : StrictlySortedFrom lo (expandRuns rs) := by
  induction hsep with
  | nil lo => exact StrictlySortedFrom.nil lo
  | @cons lo r rs hlt _ ih =>
    simp only [expandRuns]
    apply strictlySortedFrom_expandRun_append hlt
    exact strictlySortedFrom_weaken (by unfold Run.endIdx; omega) ih

theorem strictlySorted_expandRuns {rs : List Run}
    (hcan : RunsCanonical rs) : StrictlySorted (expandRuns rs) := by
  cases hcan with
  | nil => exact StrictlySorted.nil
  | @cons r rs hsep =>
    simp only [expandRuns]
    cases hlen : r.len with
    | zero =>
      simp only [expandRun, List.cons_append, List.nil_append]
      exact StrictlySorted.cons (strictlySortedFrom_weaken
        (by unfold Run.endIdx; omega) (strictlySortedFrom_expandRuns hsep))
    | succ k =>
      simp only [expandRun, List.cons_append]
      exact StrictlySorted.cons (strictlySortedFrom_expandRun_append (by omega)
        (strictlySortedFrom_weaken (by unfold Run.endIdx; omega) (strictlySortedFrom_expandRuns hsep)))

/-- Convert a run-length interval container into a sorted array container. -/
def runToArray (rc : RunContainer) : ArrayContainer :=
  ⟨expandRuns rc.runs⟩

theorem runToArray_wf {W : Nat} {rc : RunContainer} (hrc : RunWF W rc) :
    ArrayWF W (runToArray rc) := by
  refine ⟨strictlySorted_expandRuns hrc.1, ?_⟩
  intro x hx
  have hm := (mem_expandRuns rc.runs x).mp hx
  rcases (runsMem_eq_true_iff rc.runs x).mp hm with ⟨r, hr, _, hle⟩
  have hlt := hrc.2 r hr
  omega

theorem arrayMem_runToArray (rc : RunContainer) (x : Nat) :
    arrayMem (runToArray rc) x = runMem rc x := by
  apply Bool.eq_iff_iff.mpr
  rw [arrayMem_eq_true_iff]
  exact mem_expandRuns rc.runs x

/-- Coalesce a strictly ascending list of indices into canonical maximal runs. -/
def coalesceRuns : List Nat → List Run
  | [] => []
  | x :: xs =>
    match coalesceRuns xs with
    | [] => [{ start := x, len := 0 }]
    | r :: rs =>
      if x + 1 == r.start then
        { start := x, len := r.len + 1 } :: rs
      else
        { start := x, len := 0 } :: r :: rs

/-- Convert a sorted array container into a canonical run-length interval container. -/
def arrayToRun (a : ArrayContainer) : RunContainer :=
  ⟨coalesceRuns a.elems⟩

theorem coalesceRuns_cons_shape (x : Nat) (xs : List Nat) :
    ∃ r rs, coalesceRuns (x :: xs) = r :: rs ∧ r.start = x := by
  unfold coalesceRuns
  cases h : coalesceRuns xs with
  | nil => exact ⟨{ start := x, len := 0 }, [], rfl, rfl⟩
  | cons r rs =>
    dsimp only
    split
    · exact ⟨{ start := x, len := r.len + 1 }, rs, rfl, rfl⟩
    · exact ⟨{ start := x, len := 0 }, r :: rs, rfl, rfl⟩

theorem coalesceRuns_canonical {xs : List Nat} (h : StrictlySorted xs) :
    RunsCanonical (coalesceRuns xs) := by
  induction xs with
  | nil => exact RunsCanonical.nil
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [coalesceRuns]
      exact RunsCanonical.cons (RunsSeparatedFrom.nil _)
    | cons y ys =>
      have hxy : x < y := strictlySorted_head_lt h y (List.mem_cons_self ..)
      have hih := ih (strictlySorted_tail h)
      rcases coalesceRuns_cons_shape y ys with ⟨r, rs, heq, hr_start⟩
      rw [coalesceRuns, heq]
      rw [heq] at hih
      cases hih with | cons hsep =>
      dsimp only
      split
      · rename_i hadj
        have hadj_eq : x + 1 = r.start := eq_of_beq hadj
        apply RunsCanonical.cons
        have hend : ({ start := x, len := r.len + 1 } : Run).endIdx = r.endIdx := by
          simp only [Run.endIdx]; omega
        rw [hend]
        exact hsep
      · rename_i hnot
        have hne : x + 1 ≠ r.start := by
          intro heq'
          exact hnot (beq_iff_eq.mpr heq')
        apply RunsCanonical.cons
        have hgap : ({ start := x, len := 0 } : Run).endIdx + 1 < r.start := by
          simp only [Run.endIdx]; omega
        exact RunsSeparatedFrom.cons hgap hsep

theorem coalesceRuns_mem (xs : List Nat) (v : Nat) :
    runsMem (coalesceRuns xs) v = xs.elem v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [coalesceRuns]
    cases h : coalesceRuns xs with
    | nil =>
      rw [h] at ih
      dsimp only
      have hnone : xs.elem v = false := by simpa [runsMem] using ih.symm
      have hv_not : v ∉ xs := by
        intro hin
        have ht := List.elem_iff.mpr hin
        rw [ht] at hnone
        cases hnone
      apply Bool.eq_iff_iff.mpr
      simp only [runsMem, Bool.or_false, runContains_eq_true, Run.endIdx,
                 List.elem_iff, List.mem_cons]
      constructor
      · intro ⟨h1, h2⟩; left; omega
      · rintro (rfl | hin)
        · omega
        · exact absurd hin hv_not
    | cons r rs =>
      rw [h] at ih
      dsimp only
      split
      · rename_i hadj
        have hadj_eq : x + 1 = r.start := eq_of_beq hadj
        apply Bool.eq_iff_iff.mpr
        rw [List.elem_iff, List.mem_cons, ← List.elem_iff, ← ih]
        simp only [runsMem, Bool.or_eq_true, runContains_eq_true, Run.endIdx]
        constructor
        · rintro (⟨h1, h2⟩ | hrest)
          · by_cases hvx : v = x
            · exact Or.inl hvx
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr hrest)
        · rintro (rfl | ⟨h1, h2⟩ | hrest)
          · exact Or.inl ⟨Nat.le_refl _, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr hrest
      · apply Bool.eq_iff_iff.mpr
        rw [List.elem_iff, List.mem_cons, ← List.elem_iff, ← ih]
        simp only [runsMem, Bool.or_eq_true, runContains_eq_true, Run.endIdx]
        constructor
        · rintro (⟨h1, h2⟩ | hrest)
          · exact Or.inl (by omega)
          · exact Or.inr hrest
        · rintro (rfl | hrest)
          · exact Or.inl ⟨Nat.le_refl _, by omega⟩
          · exact Or.inr hrest

theorem coalesceRuns_bound {W : Nat} {xs : List Nat}
    (hb : ∀ x ∈ xs, x < universeSize W) :
    ∀ r ∈ coalesceRuns xs, r.endIdx < universeSize W := by
  induction xs with
  | nil => intro r hr; cases hr
  | cons x xs ih =>
    have hx : x < universeSize W := hb x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
    rw [coalesceRuns]
    cases h : coalesceRuns xs with
    | nil =>
      dsimp only
      intro r hr
      cases hr with
      | head => simp only [Run.endIdx]; omega
      | tail _ ht => cases ht
    | cons r0 rs0 =>
      rw [h] at hrest
      dsimp only
      split
      · rename_i hadj
        have hadj_eq : x + 1 = r0.start := eq_of_beq hadj
        intro r hr
        cases hr with
        | head =>
          have hr0 := hrest r0 (List.mem_cons_self ..)
          simp only [Run.endIdx] at hr0 ⊢
          omega
        | tail _ ht => exact hrest r (List.mem_cons_of_mem r0 ht)
      · intro r hr
        cases hr with
        | head => simp only [Run.endIdx]; omega
        | tail _ ht => exact hrest r ht

theorem arrayToRun_wf {W : Nat} {a : ArrayContainer} (ha : ArrayWF W a) :
    RunWF W (arrayToRun a) :=
  ⟨coalesceRuns_canonical ha.1, coalesceRuns_bound ha.2⟩

theorem runMem_arrayToRun (a : ArrayContainer) (x : Nat) :
    runMem (arrayToRun a) x = arrayMem a x :=
  coalesceRuns_mem a.elems x

/-- Convert a 64-bit bitmap container directly to a run-length interval container. -/
def bitmapToRun (b : BitmapContainer) : RunContainer :=
  arrayToRun (bitmapToArray b)

/-- Convert a run-length interval container directly to a 64-bit bitmap container. -/
def runToBitmap (W : Nat) (rc : RunContainer) : BitmapContainer :=
  arrayToBitmap W (runToArray rc)

theorem bitmapToRun_wf {W : Nat} {b : BitmapContainer} (hb : BitmapWF W b) :
    RunWF W (bitmapToRun b) :=
  arrayToRun_wf (bitmapToArray_wf hb)

theorem runToBitmap_wf (W : Nat) (rc : RunContainer) :
    BitmapWF W (runToBitmap W rc) :=
  arrayToBitmap_wf W (runToArray rc)

theorem runMem_bitmapToRun (b : BitmapContainer) (x : Nat) :
    runMem (bitmapToRun b) x = bitmapMem b x := by
  unfold bitmapToRun
  rw [runMem_arrayToRun, arrayMem_bitmapToArray]

theorem bitmapMem_runToBitmap {W : Nat} {rc : RunContainer}
    (hrc : RunWF W rc) (x : Nat) :
    bitmapMem (runToBitmap W rc) x = runMem rc x := by
  unfold runToBitmap
  rw [bitmapMem_arrayToBitmap (runToArray_wf hrc), arrayMem_runToArray]

/-- Exact round-trip canonical identity: `bitmapToArray (arrayToBitmap W a) = a`. -/
theorem bitmapToArray_arrayToBitmap {W : Nat} {a : ArrayContainer} (ha : ArrayWF W a) :
    bitmapToArray (arrayToBitmap W a) = a :=
  arrayContainer_eq_of_mem_eq (bitmapToArray_wf (arrayToBitmap_wf W a)) ha
    (fun x => by rw [arrayMem_bitmapToArray, bitmapMem_arrayToBitmap ha])

/-- Exact round-trip canonical identity: `arrayToBitmap W (bitmapToArray b) = b`. -/
theorem arrayToBitmap_bitmapToArray {W : Nat} {b : BitmapContainer} (hb : BitmapWF W b) :
    arrayToBitmap W (bitmapToArray b) = b :=
  bitmapContainer_eq_of_mem_eq (arrayToBitmap_wf W (bitmapToArray b)) hb
    (fun x => by rw [bitmapMem_arrayToBitmap (bitmapToArray_wf hb), arrayMem_bitmapToArray])

/-- Exact round-trip canonical identity: `runToArray (arrayToRun a) = a`. -/
theorem runToArray_arrayToRun {W : Nat} {a : ArrayContainer} (ha : ArrayWF W a) :
    runToArray (arrayToRun a) = a :=
  arrayContainer_eq_of_mem_eq (runToArray_wf (arrayToRun_wf ha)) ha
    (fun x => by rw [arrayMem_runToArray, runMem_arrayToRun])

/-- Exact round-trip canonical identity: `arrayToRun (runToArray rc) = rc`. -/
theorem arrayToRun_runToArray {W : Nat} {rc : RunContainer} (hrc : RunWF W rc) :
    arrayToRun (runToArray rc) = rc :=
  runContainer_eq_of_mem_eq (arrayToRun_wf (runToArray_wf hrc)) hrc
    (fun x => by rw [runMem_arrayToRun, arrayMem_runToArray])

/-- Exact round-trip canonical identity: `runToBitmap W (bitmapToRun b) = b`. -/
theorem runToBitmap_bitmapToRun {W : Nat} {b : BitmapContainer} (hb : BitmapWF W b) :
    runToBitmap W (bitmapToRun b) = b :=
  bitmapContainer_eq_of_mem_eq (runToBitmap_wf W (bitmapToRun b)) hb
    (fun x => by rw [bitmapMem_runToBitmap (bitmapToRun_wf hb), runMem_bitmapToRun])

/-- Exact round-trip canonical identity: `bitmapToRun (runToBitmap W rc) = rc`. -/
theorem bitmapToRun_runToBitmap {W : Nat} {rc : RunContainer} (hrc : RunWF W rc) :
    bitmapToRun (runToBitmap W rc) = rc :=
  runContainer_eq_of_mem_eq (bitmapToRun_wf (runToBitmap_wf W rc)) hrc
    (fun x => by rw [runMem_bitmapToRun, bitmapMem_runToBitmap hrc])

/-! ============================================================================
    Part 5: Hybrid Roaring Container, Boolean Set Algebra & Cardinality Laws
    ============================================================================ -/

/-- Hybrid Roaring container unifying sorted array, 64-bit bitmap, and run-length containers. -/
inductive RoaringContainer where
  | array (a : ArrayContainer)
  | bitmap (b : BitmapContainer)
  | run (r : RunContainer)
  deriving DecidableEq, Repr

/-- Well-formedness of a hybrid Roaring container over `W` 64-bit words. -/
def RoaringWF (W : Nat) : RoaringContainer → Prop
  | .array a => ArrayWF W a
  | .bitmap b => BitmapWF W b
  | .run r => RunWF W r

/-- Unified denotational membership semantics for any hybrid Roaring container. -/
def mem : RoaringContainer → Nat → Bool
  | .array a, x => arrayMem a x
  | .bitmap b, x => bitmapMem b x
  | .run r, x => runMem r x

/-- Representation-specific cardinality for any hybrid Roaring container. -/
def cardinality : RoaringContainer → Nat
  | .array a => arrayCard a
  | .bitmap b => bitmapCard b
  | .run r => runCard r

/-- Semantic (extensional) equivalence of hybrid Roaring containers. -/
def Equiv (c1 c2 : RoaringContainer) : Prop :=
  ∀ x : Nat, mem c1 x = mem c2 x

theorem equiv_refl (c : RoaringContainer) : Equiv c c := fun _ => rfl
theorem equiv_symm {c1 c2 : RoaringContainer} (h : Equiv c1 c2) : Equiv c2 c1 :=
  fun x => (h x).symm
theorem equiv_trans {c1 c2 c3 : RoaringContainer} (h1 : Equiv c1 c2) (h2 : Equiv c2 c3) :
    Equiv c1 c3 := fun x => (h1 x).trans (h2 x)

/-- Convert any hybrid Roaring container into an `ArrayContainer`. -/
def toArray : RoaringContainer → ArrayContainer
  | .array a => a
  | .bitmap b => bitmapToArray b
  | .run r => runToArray r

/-- Convert any hybrid Roaring container into a `BitmapContainer`. -/
def toBitmap (W : Nat) : RoaringContainer → BitmapContainer
  | .array a => arrayToBitmap W a
  | .bitmap b => b
  | .run r => runToBitmap W r

/-- Convert any hybrid Roaring container into a `RunContainer`. -/
def toRun : RoaringContainer → RunContainer
  | .array a => arrayToRun a
  | .bitmap b => bitmapToRun b
  | .run r => r

theorem toArray_wf {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    ArrayWF W (toArray c) := by
  cases c with
  | array a => exact hc
  | bitmap b => exact bitmapToArray_wf hc
  | run r => exact runToArray_wf hc

theorem toBitmap_wf {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    BitmapWF W (toBitmap W c) := by
  cases c with
  | array a => exact arrayToBitmap_wf W a
  | bitmap b => exact hc
  | run r => exact runToBitmap_wf W r

theorem toRun_wf {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    RunWF W (toRun c) := by
  cases c with
  | array a => exact arrayToRun_wf hc
  | bitmap b => exact bitmapToRun_wf hc
  | run r => exact hc

theorem arrayMem_toArray (c : RoaringContainer) (x : Nat) :
    arrayMem (toArray c) x = mem c x := by
  cases c with
  | array a => rfl
  | bitmap b => exact arrayMem_bitmapToArray b x
  | run r => exact arrayMem_runToArray r x

theorem bitmapMem_toBitmap {W : Nat} {c : RoaringContainer}
    (hc : RoaringWF W c) (x : Nat) :
    bitmapMem (toBitmap W c) x = mem c x := by
  cases c with
  | array a => exact bitmapMem_arrayToBitmap hc x
  | bitmap b => rfl
  | run r => exact bitmapMem_runToBitmap hc x

theorem runMem_toRun (c : RoaringContainer) (x : Nat) :
    runMem (toRun c) x = mem c x := by
  cases c with
  | array a => exact runMem_arrayToRun a x
  | bitmap b => exact runMem_bitmapToRun b x
  | run r => rfl

/-- Empty Roaring container. -/
def empty : RoaringContainer := .array ⟨[]⟩

/-- Full Roaring container containing all bits in `[0, W * 64)`. -/
def full (W : Nat) : RoaringContainer :=
  match universeSize W with
  | 0 => .run ⟨[]⟩
  | n + 1 => .run ⟨[{ start := 0, len := n }]⟩

theorem empty_wf (W : Nat) : RoaringWF W empty :=
  ⟨StrictlySorted.nil, fun _ h => by cases h⟩

theorem full_wf (W : Nat) : RoaringWF W (full W) := by
  unfold full
  cases h : universeSize W with
  | zero => exact ⟨RunsCanonical.nil, fun _ hr => by cases hr⟩
  | succ n =>
    refine ⟨RunsCanonical.cons (RunsSeparatedFrom.nil _), ?_⟩
    intro r hr
    cases hr with
    | head => simp only [Run.endIdx]; omega
    | tail _ ht => cases ht

theorem mem_empty (x : Nat) : mem empty x = false := rfl

theorem mem_full (W : Nat) (x : Nat) :
    mem (full W) x = decide (x < universeSize W) := by
  unfold full
  cases h : universeSize W with
  | zero =>
    simp [mem, runMem, runsMem]
  | succ n =>
    simp only [mem, runMem, runsMem, Bool.or_false, runContains, Run.endIdx, Nat.zero_add]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem mem_out_of_bounds {W : Nat} {c : RoaringContainer}
    (hc : RoaringWF W c) {x : Nat} (hx : universeSize W ≤ x) :
    mem c x = false := by
  cases c with
  | array a => exact arrayMem_out_of_bounds hc hx
  | bitmap b => exact bitmapMem_out_of_bounds hc hx
  | run r => exact runMem_out_of_bounds hc hx

/-- Representation-aware Roaring container union (`c1 ∪ c2`). -/
def union (W : Nat) (c1 c2 : RoaringContainer) : RoaringContainer :=
  match c1, c2 with
  | .array a1, .array a2 => .array (arrayUnion a1 a2)
  | .bitmap b1, .bitmap b2 => .bitmap (bitmapUnion b1 b2)
  | _, _ => .bitmap (bitmapUnion (toBitmap W c1) (toBitmap W c2))

/-- Representation-aware Roaring container intersection (`c1 ∩ c2`). -/
def inter (_W : Nat) (c1 c2 : RoaringContainer) : RoaringContainer :=
  match c1, c2 with
  | .array a1, .array a2 => .array (arrayInter a1 a2)
  | .bitmap b1, .bitmap b2 => .bitmap (bitmapInter b1 b2)
  | _, _ => .array (arrayInter (toArray c1) (toArray c2))

/-- Representation-aware Roaring container difference (`c1 \ c2`). -/
def diff (W : Nat) (c1 c2 : RoaringContainer) : RoaringContainer :=
  match c1, c2 with
  | .array a1, .array a2 => .array (arrayDiff a1 a2)
  | .bitmap b1, .bitmap b2 => .bitmap (bitmapDiff b1 b2)
  | _, _ => .bitmap (bitmapDiff (toBitmap W c1) (toBitmap W c2))

/-- Representation-aware Roaring container symmetric difference (`c1 △ c2`). -/
def sym_diff (W : Nat) (c1 c2 : RoaringContainer) : RoaringContainer :=
  match c1, c2 with
  | .array a1, .array a2 => .array (arraySymDiff a1 a2)
  | .bitmap b1, .bitmap b2 => .bitmap (bitmapSymDiff b1 b2)
  | _, _ => .bitmap (bitmapSymDiff (toBitmap W c1) (toBitmap W c2))

/-- Universe-bounded complement (`[0, W * 64) \ c`). -/
def complement (W : Nat) (c : RoaringContainer) : RoaringContainer :=
  diff W (full W) c

/-- Threshold-guided container optimization selecting the most compact representation
    (run vs sparse array vs dense 64-bit bitmap) without altering set semantics. -/
def optimize (W : Nat) (c : RoaringContainer) : RoaringContainer :=
  let r := toRun c
  let card := cardinality c
  if r.runs.length * 2 < card && r.runs.length * 2 < W * 4 then
    .run r
  else if card > roaringThreshold then
    .bitmap (toBitmap W c)
  else
    .array (toArray c)

theorem union_wf {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) : RoaringWF W (union W c1 c2) := by
  cases c1 <;> cases c2 <;> simp only [union]
  · exact arrayUnion_wf h1 h2
  · exact bitmapUnion_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapUnion_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapUnion_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapUnion_wf h1 h2
  · exact bitmapUnion_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapUnion_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapUnion_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapUnion_wf (toBitmap_wf h1) (toBitmap_wf h2)

theorem inter_wf {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) : RoaringWF W (inter W c1 c2) := by
  cases c1 <;> cases c2 <;> simp only [inter]
  · exact arrayInter_wf h1 h2
  · exact arrayInter_wf (toArray_wf h1) (toArray_wf h2)
  · exact arrayInter_wf (toArray_wf h1) (toArray_wf h2)
  · exact arrayInter_wf (toArray_wf h1) (toArray_wf h2)
  · exact bitmapInter_wf h1 h2
  · exact arrayInter_wf (toArray_wf h1) (toArray_wf h2)
  · exact arrayInter_wf (toArray_wf h1) (toArray_wf h2)
  · exact arrayInter_wf (toArray_wf h1) (toArray_wf h2)
  · exact arrayInter_wf (toArray_wf h1) (toArray_wf h2)

theorem diff_wf {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) : RoaringWF W (diff W c1 c2) := by
  cases c1 <;> cases c2 <;> simp only [diff]
  · exact arrayDiff_wf h1 h2
  · exact bitmapDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapDiff_wf h1 h2
  · exact bitmapDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)

theorem sym_diff_wf {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) : RoaringWF W (sym_diff W c1 c2) := by
  cases c1 <;> cases c2 <;> simp only [sym_diff]
  · exact arraySymDiff_wf h1 h2
  · exact bitmapSymDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapSymDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapSymDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapSymDiff_wf h1 h2
  · exact bitmapSymDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapSymDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapSymDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)
  · exact bitmapSymDiff_wf (toBitmap_wf h1) (toBitmap_wf h2)

theorem complement_wf {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    RoaringWF W (complement W c) :=
  diff_wf (full_wf W) hc

theorem optimize_wf {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    RoaringWF W (optimize W c) := by
  unfold optimize
  dsimp only
  split
  · exact toRun_wf hc
  · split
    · exact toBitmap_wf hc
    · exact toArray_wf hc

theorem mem_union {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (x : Nat) :
    mem (union W c1 c2) x = (mem c1 x || mem c2 x) := by
  cases c1 <;> cases c2 <;> simp only [union, mem]
  · exact arrayMem_union h1 h2 x
  · rw [bitmapMem_union (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_union (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_union (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · exact bitmapMem_union h1 h2 x
  · rw [bitmapMem_union (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_union (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_union (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_union (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl

theorem mem_inter {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (x : Nat) :
    mem (inter W c1 c2) x = (mem c1 x && mem c2 x) := by
  cases c1 <;> cases c2 <;> simp only [inter, mem]
  · exact arrayMem_inter h1 h2 x
  · rw [arrayMem_inter (toArray_wf h1) (toArray_wf h2),
        arrayMem_toArray, arrayMem_toArray]; rfl
  · rw [arrayMem_inter (toArray_wf h1) (toArray_wf h2),
        arrayMem_toArray, arrayMem_toArray]; rfl
  · rw [arrayMem_inter (toArray_wf h1) (toArray_wf h2),
        arrayMem_toArray, arrayMem_toArray]; rfl
  · exact bitmapMem_inter h1 h2 x
  · rw [arrayMem_inter (toArray_wf h1) (toArray_wf h2),
        arrayMem_toArray, arrayMem_toArray]; rfl
  · rw [arrayMem_inter (toArray_wf h1) (toArray_wf h2),
        arrayMem_toArray, arrayMem_toArray]; rfl
  · rw [arrayMem_inter (toArray_wf h1) (toArray_wf h2),
        arrayMem_toArray, arrayMem_toArray]; rfl
  · rw [arrayMem_inter (toArray_wf h1) (toArray_wf h2),
        arrayMem_toArray, arrayMem_toArray]; rfl

theorem mem_diff {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (x : Nat) :
    mem (diff W c1 c2) x = (mem c1 x && !mem c2 x) := by
  cases c1 <;> cases c2 <;> simp only [diff, mem]
  · exact arrayMem_diff h1 h2 x
  · rw [bitmapMem_diff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_diff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_diff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · exact bitmapMem_diff h1 h2 x
  · rw [bitmapMem_diff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_diff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_diff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_diff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl

theorem mem_sym_diff {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (x : Nat) :
    mem (sym_diff W c1 c2) x = xor (mem c1 x) (mem c2 x) := by
  cases c1 <;> cases c2 <;> simp only [sym_diff, mem]
  · exact arrayMem_symDiff h1 h2 x
  · rw [bitmapMem_symDiff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_symDiff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_symDiff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · exact bitmapMem_symDiff h1 h2 x
  · rw [bitmapMem_symDiff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_symDiff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_symDiff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl
  · rw [bitmapMem_symDiff (toBitmap_wf h1) (toBitmap_wf h2),
        bitmapMem_toBitmap h1, bitmapMem_toBitmap h2]; rfl

theorem mem_complement {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) (x : Nat) :
    mem (complement W c) x = (decide (x < universeSize W) && !mem c x) := by
  unfold complement
  rw [mem_diff (full_wf W) hc, mem_full]

theorem mem_optimize {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) (x : Nat) :
    mem (optimize W c) x = mem c x := by
  unfold optimize
  dsimp only
  split
  · exact runMem_toRun c x
  · split
    · exact bitmapMem_toBitmap hc x
    · exact arrayMem_toArray c x

/-! ### Complete Boolean Set Algebra Laws -/

theorem union_comm {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (union W c1 c2) (union W c2 c1) := by
  intro x
  rw [mem_union h1 h2, mem_union h2 h1, Bool.or_comm]

theorem inter_comm {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (inter W c1 c2) (inter W c2 c1) := by
  intro x
  rw [mem_inter h1 h2, mem_inter h2 h1, Bool.and_comm]

theorem sym_diff_comm {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (sym_diff W c1 c2) (sym_diff W c2 c1) := by
  intro x
  rw [mem_sym_diff h1 h2, mem_sym_diff h2 h1, Bool.xor_comm]

theorem union_assoc {W : Nat} {c1 c2 c3 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (h3 : RoaringWF W c3) :
    Equiv (union W (union W c1 c2) c3) (union W c1 (union W c2 c3)) := by
  intro x
  rw [mem_union (union_wf h1 h2) h3, mem_union h1 h2,
      mem_union h1 (union_wf h2 h3), mem_union h2 h3, Bool.or_assoc]

theorem inter_assoc {W : Nat} {c1 c2 c3 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (h3 : RoaringWF W c3) :
    Equiv (inter W (inter W c1 c2) c3) (inter W c1 (inter W c2 c3)) := by
  intro x
  rw [mem_inter (inter_wf h1 h2) h3, mem_inter h1 h2,
      mem_inter h1 (inter_wf h2 h3), mem_inter h2 h3, Bool.and_assoc]

theorem sym_diff_assoc {W : Nat} {c1 c2 c3 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (h3 : RoaringWF W c3) :
    Equiv (sym_diff W (sym_diff W c1 c2) c3) (sym_diff W c1 (sym_diff W c2 c3)) := by
  intro x
  rw [mem_sym_diff (sym_diff_wf h1 h2) h3, mem_sym_diff h1 h2,
      mem_sym_diff h1 (sym_diff_wf h2 h3), mem_sym_diff h2 h3, Bool.xor_assoc]

theorem union_idem {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (union W c c) c := by
  intro x
  rw [mem_union hc hc, Bool.or_self]

theorem inter_idem {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (inter W c c) c := by
  intro x
  rw [mem_inter hc hc, Bool.and_self]

theorem union_empty {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (union W c empty) c := by
  intro x
  rw [mem_union hc (empty_wf W), mem_empty, Bool.or_false]

theorem inter_empty {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (inter W c empty) empty := by
  intro x
  rw [mem_inter hc (empty_wf W), mem_empty, Bool.and_false]

theorem inter_full {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (inter W c (full W)) c := by
  intro x
  rw [mem_inter hc (full_wf W), mem_full]
  by_cases h : x < universeSize W
  · simp [h]
  · have hf := mem_out_of_bounds hc (x := x) (by omega)
    simp [hf]

theorem union_full {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (union W c (full W)) (full W) := by
  intro x
  rw [mem_union hc (full_wf W), mem_full]
  by_cases h : x < universeSize W
  · simp [h]
  · have hf := mem_out_of_bounds hc (x := x) (by omega)
    simp [hf, h]

theorem diff_empty {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (diff W c empty) c := by
  intro x
  rw [mem_diff hc (empty_wf W), mem_empty]
  simp

theorem empty_diff {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (diff W empty c) empty := by
  intro x
  rw [mem_diff (empty_wf W) hc, mem_empty]
  rfl

theorem diff_self {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (diff W c c) empty := by
  intro x
  rw [mem_diff hc hc, mem_empty]
  cases mem c x <;> rfl

theorem sym_diff_empty {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (sym_diff W c empty) c := by
  intro x
  rw [mem_sym_diff hc (empty_wf W), mem_empty, Bool.xor_false]

theorem sym_diff_self {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (sym_diff W c c) empty := by
  intro x
  rw [mem_sym_diff hc hc, mem_empty, Bool.xor_self]

theorem union_inter_absorb {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (union W c1 (inter W c1 c2)) c1 := by
  intro x
  rw [mem_union h1 (inter_wf h1 h2), mem_inter h1 h2]
  cases mem c1 x <;> cases mem c2 x <;> rfl

theorem inter_union_absorb {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (inter W c1 (union W c1 c2)) c1 := by
  intro x
  rw [mem_inter h1 (union_wf h1 h2), mem_union h1 h2]
  cases mem c1 x <;> cases mem c2 x <;> rfl

theorem union_inter_distrib {W : Nat} {c1 c2 c3 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (h3 : RoaringWF W c3) :
    Equiv (union W c1 (inter W c2 c3)) (inter W (union W c1 c2) (union W c1 c3)) := by
  intro x
  rw [mem_union h1 (inter_wf h2 h3), mem_inter h2 h3,
      mem_inter (union_wf h1 h2) (union_wf h1 h3), mem_union h1 h2, mem_union h1 h3]
  cases mem c1 x <;> cases mem c2 x <;> cases mem c3 x <;> rfl

theorem inter_union_distrib {W : Nat} {c1 c2 c3 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (h3 : RoaringWF W c3) :
    Equiv (inter W c1 (union W c2 c3)) (union W (inter W c1 c2) (inter W c1 c3)) := by
  intro x
  rw [mem_inter h1 (union_wf h2 h3), mem_union h2 h3,
      mem_union (inter_wf h1 h2) (inter_wf h1 h3), mem_inter h1 h2, mem_inter h1 h3]
  cases mem c1 x <;> cases mem c2 x <;> cases mem c3 x <;> rfl

/-- Boolean ring distributivity: `c1 ∩ (c2 △ c3) = (c1 ∩ c2) △ (c1 ∩ c3)`. -/
theorem inter_sym_diff_distrib {W : Nat} {c1 c2 c3 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (h3 : RoaringWF W c3) :
    Equiv (inter W c1 (sym_diff W c2 c3)) (sym_diff W (inter W c1 c2) (inter W c1 c3)) := by
  intro x
  rw [mem_inter h1 (sym_diff_wf h2 h3), mem_sym_diff h2 h3,
      mem_sym_diff (inter_wf h1 h2) (inter_wf h1 h3), mem_inter h1 h2, mem_inter h1 h3]
  cases mem c1 x <;> cases mem c2 x <;> cases mem c3 x <;> rfl

theorem complement_involutive {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    Equiv (complement W (complement W c)) c := by
  intro x
  rw [mem_complement (complement_wf hc), mem_complement hc]
  by_cases h : x < universeSize W
  · simp [h]
  · have hf := mem_out_of_bounds hc (x := x) (by omega)
    simp [h, hf]

theorem demorgan_union {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (complement W (union W c1 c2)) (inter W (complement W c1) (complement W c2)) := by
  intro x
  rw [mem_complement (union_wf h1 h2), mem_union h1 h2,
      mem_inter (complement_wf h1) (complement_wf h2), mem_complement h1, mem_complement h2]
  cases decide (x < universeSize W) <;> cases mem c1 x <;> cases mem c2 x <;> rfl

theorem demorgan_inter {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (complement W (inter W c1 c2)) (union W (complement W c1) (complement W c2)) := by
  intro x
  rw [mem_complement (inter_wf h1 h2), mem_inter h1 h2,
      mem_union (complement_wf h1) (complement_wf h2), mem_complement h1, mem_complement h2]
  cases decide (x < universeSize W) <;> cases mem c1 x <;> cases mem c2 x <;> rfl

theorem diff_eq_inter_complement {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (diff W c1 c2) (inter W c1 (complement W c2)) := by
  intro x
  rw [mem_diff h1 h2, mem_inter h1 (complement_wf h2), mem_complement h2]
  by_cases h : x < universeSize W
  · simp [h]
  · have hf := mem_out_of_bounds h1 (x := x) (by omega)
    simp [h, hf]

theorem sym_diff_eq_union_diff {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (sym_diff W c1 c2) (union W (diff W c1 c2) (diff W c2 c1)) := by
  intro x
  rw [mem_sym_diff h1 h2, mem_union (diff_wf h1 h2) (diff_wf h2 h1),
      mem_diff h1 h2, mem_diff h2 h1]
  cases mem c1 x <;> cases mem c2 x <;> rfl

theorem sym_diff_eq_diff_union_inter {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    Equiv (sym_diff W c1 c2) (diff W (union W c1 c2) (inter W c1 c2)) := by
  intro x
  rw [mem_sym_diff h1 h2, mem_diff (union_wf h1 h2) (inter_wf h1 h2),
      mem_union h1 h2, mem_inter h1 h2]
  cases mem c1 x <;> cases mem c2 x <;> rfl

/-! ### Exact Cardinality Laws -/

theorem cardinality_eq_denotCard {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    cardinality c = denotCard W (mem c) := by
  cases c with
  | array a => exact arrayCard_eq_denotCard hc
  | bitmap b => exact bitmapCard_eq_denotCard hc
  | run r => exact runCard_eq_denotCard hc

theorem cardinality_congr {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) (heq : Equiv c1 c2) :
    cardinality c1 = cardinality c2 := by
  rw [cardinality_eq_denotCard h1, cardinality_eq_denotCard h2]
  exact denotCard_congr (fun x _ => heq x)

theorem cardinality_optimize {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    cardinality (optimize W c) = cardinality c :=
  cardinality_congr (optimize_wf hc) hc (mem_optimize hc)

theorem cardinality_empty : cardinality empty = 0 := rfl

theorem cardinality_full (W : Nat) : cardinality (full W) = universeSize W := by
  unfold full
  cases h : universeSize W with
  | zero => rfl
  | succ n => simp [cardinality, runCard, runsCard, Run.size]

theorem cardinality_le_universe {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    cardinality c ≤ universeSize W := by
  rw [cardinality_eq_denotCard hc]
  exact countRange_le (mem c) 0 (universeSize W)

theorem cardinality_inclusion_exclusion {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    cardinality (union W c1 c2) + cardinality (inter W c1 c2) =
    cardinality c1 + cardinality c2 := by
  rw [cardinality_eq_denotCard (union_wf h1 h2),
      cardinality_eq_denotCard (inter_wf h1 h2),
      cardinality_eq_denotCard h1,
      cardinality_eq_denotCard h2]
  unfold denotCard
  rw [countRange_congr (fun x _ _ => mem_union h1 h2 x),
      countRange_congr (fun x _ _ => mem_inter h1 h2 x)]
  exact countRange_incl_excl (mem c1) (mem c2) 0 (universeSize W)

theorem cardinality_diff {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    cardinality (diff W c1 c2) + cardinality (inter W c1 c2) = cardinality c1 := by
  rw [cardinality_eq_denotCard (diff_wf h1 h2),
      cardinality_eq_denotCard (inter_wf h1 h2),
      cardinality_eq_denotCard h1]
  unfold denotCard
  rw [countRange_congr (fun x _ _ => mem_diff h1 h2 x),
      countRange_congr (fun x _ _ => mem_inter h1 h2 x)]
  exact countRange_diff (mem c1) (mem c2) 0 (universeSize W)

theorem cardinality_sym_diff {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    cardinality (sym_diff W c1 c2) + 2 * cardinality (inter W c1 c2) =
    cardinality c1 + cardinality c2 := by
  rw [cardinality_eq_denotCard (sym_diff_wf h1 h2),
      cardinality_eq_denotCard (inter_wf h1 h2),
      cardinality_eq_denotCard h1,
      cardinality_eq_denotCard h2]
  unfold denotCard
  rw [countRange_congr (fun x _ _ => mem_sym_diff h1 h2 x),
      countRange_congr (fun x _ _ => mem_inter h1 h2 x)]
  exact countRange_sym_diff (mem c1) (mem c2) 0 (universeSize W)

theorem cardinality_complement {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    cardinality (complement W c) + cardinality c = universeSize W := by
  rw [cardinality_eq_denotCard (complement_wf hc), cardinality_eq_denotCard hc]
  unfold denotCard
  have hcongr : countRange (mem (complement W c)) 0 (universeSize W) =
                countRange (fun x => !mem c x) 0 (universeSize W) := by
    apply countRange_congr
    intro x _ hx2
    rw [mem_complement hc]
    have hlt : x < universeSize W := by omega
    simp [hlt]
  rw [hcongr]
  exact countRange_complement (mem c) 0 (universeSize W)

theorem cardinality_zero_iff_empty {W : Nat} {c : RoaringContainer} (hc : RoaringWF W c) :
    cardinality c = 0 ↔ Equiv c empty := by
  rw [cardinality_eq_denotCard hc]
  unfold denotCard
  rw [countRange_eq_zero_iff]
  constructor
  · intro hz x
    rw [mem_empty]
    by_cases h : x < universeSize W
    · exact hz x (Nat.zero_le _) (by simpa using h)
    · exact mem_out_of_bounds hc (by omega)
  · intro heq x _ _
    exact heq x

theorem cardinality_monotone_union {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    cardinality c1 ≤ cardinality (union W c1 c2) := by
  rw [cardinality_eq_denotCard h1, cardinality_eq_denotCard (union_wf h1 h2)]
  unfold denotCard
  apply countRange_mono
  intro x _ _ hm
  rw [mem_union h1 h2, hm]
  rfl

theorem cardinality_antitone_inter {W : Nat} {c1 c2 : RoaringContainer}
    (h1 : RoaringWF W c1) (h2 : RoaringWF W c2) :
    cardinality (inter W c1 c2) ≤ cardinality c1 := by
  rw [cardinality_eq_denotCard (inter_wf h1 h2), cardinality_eq_denotCard h1]
  unfold denotCard
  apply countRange_mono
  intro x _ _ hm
  rw [mem_inter h1 h2] at hm
  exact (Bool.and_eq_true ..).mp hm |>.1

/-! ============================================================================
    Part 6: Fail-Closed Negative Controls & Zero-Trust Axiom Certification
    ============================================================================ -/

/-- Negative control 1: An unsorted array breaks linear merge intersection
    (`mergeInter [5, 1] [1, 5]` drops `1`), proving `StrictlySorted` is required. -/
theorem neg_unsorted_array_breaks_merge_inter :
    let a : ArrayContainer := ⟨[5, 1]⟩
    let b : ArrayContainer := ⟨[1, 5]⟩
    arrayMem (arrayInter a b) 1 = false ∧ (arrayMem a 1 && arrayMem b 1) = true := by
  simp [arrayMem, arrayInter, mergeInter]

/-- Negative control 2: A duplicate element in an array container causes `arrayCard`
    to overcount relative to `denotCard`, proving strictness (`<` not `≤`) is required. -/
theorem neg_duplicate_array_breaks_cardinality :
    let a : ArrayContainer := ⟨[3, 3]⟩
    arrayCard a = 2 ∧ denotCard 1 (arrayMem a) = 1 := by
  decide

/-- Negative control 3: Overlapping runs cause `runCard` to overcount relative to
    `denotCard`, proving disjointness is required for run cardinality soundness. -/
theorem neg_overlapping_runs_break_cardinality :
    let rc : RunContainer := ⟨[{ start := 2, len := 3 }, { start := 4, len := 2 }]⟩
    runCard rc = 7 ∧ denotCard 1 (runMem rc) = 5 := by
  decide

/-- Negative control 4: Adjacent non-merged runs have identical membership to their
    merged counterpart yet are structurally distinct (`≠`), proving the gap invariant
    `r1.endIdx + 1 < r2.start` is required for canonical round-trip identity. -/
theorem neg_adjacent_runs_not_canonical :
    let rc1 : RunContainer := ⟨[{ start := 0, len := 1 }, { start := 2, len := 1 }]⟩
    let rc2 : RunContainer := ⟨[{ start := 0, len := 3 }]⟩
    (∀ x, runMem rc1 x = runMem rc2 x) ∧ rc1 ≠ rc2 := by
  refine ⟨?_, by decide⟩
  intro x
  simp only [runMem, runsMem, Bool.or_false, runContains, Run.endIdx]
  by_cases h0 : x ≤ 1
  · have h3 : x ≤ 3 := by omega
    simp [h0, h3]
  · by_cases h1 : x ≤ 3
    · have h2 : 2 ≤ x := by omega
      simp [h0, h1, h2]
    · simp [h0, h1]

/-- Negative control 5: An out-of-bounds array element (`64` in a `W = 1` container)
    is silently truncated by `arrayToBitmap 1`, proving the `< universeSize W` bound
    in `ArrayWF` is required for lossless conversion. -/
theorem neg_out_of_bounds_array_truncated_in_bitmap :
    let a : ArrayContainer := ⟨[64]⟩
    arrayMem a 64 = true ∧ bitmapMem (arrayToBitmap 1 a) 64 = false := by
  decide

/-! ### Zero-Trust Axiom Certification (`#print axioms`) -/

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.bitmapMem_arrayToBitmap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.bitmapMem_arrayToBitmap

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.arrayMem_bitmapToArray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.arrayMem_bitmapToArray

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.runMem_arrayToRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.runMem_arrayToRun

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.arrayMem_runToArray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.arrayMem_runToArray

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.runMem_bitmapToRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.runMem_bitmapToRun

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.bitmapMem_runToBitmap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.bitmapMem_runToBitmap

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.bitmapToArray_arrayToBitmap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.bitmapToArray_arrayToBitmap

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.arrayToBitmap_bitmapToArray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.arrayToBitmap_bitmapToArray

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.runToArray_arrayToRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.runToArray_arrayToRun

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.arrayToRun_runToArray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.arrayToRun_runToArray

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.runToBitmap_bitmapToRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.runToBitmap_bitmapToRun

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.bitmapToRun_runToBitmap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.bitmapToRun_runToBitmap

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.mem_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.mem_union

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.mem_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.mem_inter

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.mem_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.mem_diff

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.mem_sym_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.mem_sym_diff

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.demorgan_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.demorgan_union

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.demorgan_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.demorgan_inter

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.inter_sym_diff_distrib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.inter_sym_diff_distrib

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.cardinality_inclusion_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.cardinality_inclusion_exclusion

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.cardinality_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.cardinality_diff

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.cardinality_sym_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.cardinality_sym_diff

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.cardinality_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.cardinality_complement

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.cardinality_zero_iff_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.cardinality_zero_iff_empty

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.neg_unsorted_array_breaks_merge_inter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.neg_unsorted_array_breaks_merge_inter

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.neg_duplicate_array_breaks_cardinality' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.neg_duplicate_array_breaks_cardinality

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.neg_overlapping_runs_break_cardinality' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.neg_overlapping_runs_break_cardinality

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.neg_adjacent_runs_not_canonical' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.neg_adjacent_runs_not_canonical

/--
info: 'ZedVerify.BitsetRoaringAlgebraSound.neg_out_of_bounds_array_truncated_in_bitmap' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BitsetRoaringAlgebraSound.neg_out_of_bounds_array_truncated_in_bitmap

end ZedVerify.BitsetRoaringAlgebraSound
