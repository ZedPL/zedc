/-
  Zero-Trust Lean 4 Proofs (`--trust=0 -DwarningAsError=true`):
  (1) Open-addressing linear-probing `FastHashMap`/`FastHashSet` tombstone invariants
      (`zed/selfhost/hash/fast_map.zed`): `used < cap` guarantees probe termination,
      tombstone deletion preserves probe chains for all non-deleted keys, and arbitrary
      insert/delete/rehash sequences preserve `used < cap` and exact lookup semantics.
  (2) Perceus `RC=1` struct-field swap-out (`m with { states = [] }` before `.set`):
      preserves `rc(arr) == 1` at `.set`, performs 0 CoW copies, conserves exact
      refcounts; omitting swap-out leaves `rc(arr) == 2` and forces a CoW copy.
  (3) Zero-slice bottom-up `merge_runs_into` & `is_non_decreasing` fast-path
      (`zed/selfhost/domains/finite_set.zed`, commit `3f0c9b294`): multiset/permutation
      preservation, sortedness preservation, and exact identity on sorted inputs.
-/
namespace ZedVerify.FastMapRc1SwapOutSound

/-! ## 1. Open-Addressing Linear-Probing `FastHashMap` / `FastHashSet` Invariants -/

inductive Slot (K V : Type) where
  | empty : Slot K V
  | full (k : K) (v : V) : Slot K V
  | tomb : Slot K V
  deriving DecidableEq, Repr

def Slot.isUsed {K V : Type} : Slot K V → Bool
  | .empty => false | .full _ _ => true | .tomb => true

def Slot.isFull {K V : Type} : Slot K V → Bool
  | .full _ _ => true | _ => false

def countUsed {K V : Type} : List (Slot K V) → Nat
  | [] => 0 | s :: rest => (if s.isUsed then 1 else 0) + countUsed rest

def countFull {K V : Type} : List (Slot K V) → Nat
  | [] => 0 | s :: rest => (if s.isFull then 1 else 0) + countFull rest

theorem countFull_le_countUsed {K V : Type} (xs : List (Slot K V)) :
    countFull xs ≤ countUsed xs := by
  induction xs with
  | nil => simp [countFull, countUsed]
  | cons s rest ih => cases s <;> simp [countFull, countUsed, Slot.isFull, Slot.isUsed] <;> omega

theorem exists_empty_of_used_lt_len {K V : Type} (xs : List (Slot K V))
    (h : countUsed xs < xs.length) :
    ∃ i : Nat, ∃ hi : i < xs.length, xs[i]'hi = Slot.empty := by
  induction xs with
  | nil => simp [countUsed] at h
  | cons s rest ih =>
    cases s with
    | empty => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    | full _ _ =>
      simp [countUsed, Slot.isUsed] at h
      have ⟨i, hi, heq⟩ := ih (by omega); exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩
    | tomb =>
      simp [countUsed, Slot.isUsed] at h
      have ⟨i, hi, heq⟩ := ih (by omega); exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩

def probeIdx (cap start step : Nat) : Nat := (start + step) % cap

def modStep (cap start target : Nat) : Nat :=
  if start ≤ target then target - start else cap - start + target

theorem modStep_lt (cap start target : Nat) (hs : start < cap) (ht : target < cap) :
    modStep cap start target < cap := by unfold modStep; split <;> omega

theorem probeIdx_modStep (cap start target : Nat) (hs : start < cap) (ht : target < cap) :
    probeIdx cap start (modStep cap start target) = target := by
  unfold probeIdx modStep; split
  · have h1 : start + (target - start) = target := by omega
    rw [h1, Nat.mod_eq_of_lt ht]
  · have h1 : start + (cap - start + target) = cap + target := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt ht]

/-- `used < cap` guarantees linear probing from any `start < cap` terminates at an `empty` slot. -/
theorem probe_terminates_of_used_lt_cap {K V : Type} (xs : List (Slot K V))
    (start : Nat) (hs : start < xs.length) (hused : countUsed xs < xs.length) :
    ∃ step : Nat, step < xs.length ∧
      ∃ hi : probeIdx xs.length start step < xs.length,
        xs[probeIdx xs.length start step]'hi = Slot.empty := by
  obtain ⟨t, ht, hempty⟩ := exists_empty_of_used_lt_len xs hused
  refine ⟨modStep xs.length start t, modStep_lt xs.length start t hs ht, ?_⟩
  have hcap : 0 < xs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  refine ⟨Nat.mod_lt _ hcap, ?_⟩
  have heq := probeIdx_modStep xs.length start t hs ht
  simpa [heq] using hempty

def probeLookup {K V : Type} [DecidableEq K]
    (xs : List (Slot K V)) (start : Nat) (key : K) : Nat → Option V
  | 0 => none
  | fuel + 1 =>
    let idx := probeIdx xs.length start (xs.length - (fuel + 1))
    match xs[idx]? with
    | some .empty => none
    | some (.full k v) => if k = key then some v else probeLookup xs start key fuel
    | some .tomb => probeLookup xs start key fuel
    | none => none

/-- Replacing a `full` slot with `tomb` preserves `probeLookup` for every other key `k' ≠ k`. -/
theorem probeLookup_tombstone_preserves_other {K V : Type} [DecidableEq K]
    (xs : List (Slot K V)) (start pos : Nat) (k k' : K) (v : V)
    (hne : k' ≠ k) (hpos : xs[pos]? = some (Slot.full k v)) :
    ∀ fuel, probeLookup (xs.set pos Slot.tomb) start k' fuel = probeLookup xs start k' fuel := by
  intro fuel
  induction fuel with
  | zero => rfl
  | succ f ih =>
    simp only [probeLookup, List.length_set]
    let idx := probeIdx xs.length start (xs.length - (f + 1))
    by_cases hidx : idx = pos
    · have hlen : pos < xs.length := by
        cases hlt : decide (pos < xs.length)
        · have hge : xs.length ≤ pos := by have := of_decide_eq_false hlt; omega
          rw [List.getElem?_eq_none hge] at hpos; cases hpos
        · exact of_decide_eq_true hlt
      have hset : (xs.set pos Slot.tomb)[idx]? = some Slot.tomb := by
        rw [hidx, List.getElem?_set_self hlen]
      have horig : xs[idx]? = some (Slot.full k v) := by rw [hidx]; exact hpos
      have hk : ¬ (k = k') := fun h => hne h.symm
      rw [hset, horig]; simp [hk, ih]
    · rw [List.getElem?_set_ne (fun h => hidx h.symm)]
      cases xs[idx]? with
      | none => rfl
      | some s =>
        cases s with
        | empty => rfl
        | tomb => exact ih
        | full kk vv => by_cases hkk : kk = k' <;> simp [hkk, ih]

theorem countUsed_set_full_to_tomb {K V : Type}
    (xs : List (Slot K V)) (pos : Nat) (k : K) (v : V)
    (hpos : xs[pos]? = some (Slot.full k v)) :
    countUsed (xs.set pos Slot.tomb) = countUsed xs := by
  induction xs generalizing pos with
  | nil => simp at hpos
  | cons s rest ih =>
    cases pos with
    | zero => simp at hpos; subst hpos; simp [countUsed, Slot.isUsed]
    | succ p => simp at hpos; simp [countUsed, ih p hpos]

def modelLookup {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v') :: rest, k => if k' = k then some v' else modelLookup rest k

def modelRemove {K V : Type} [DecidableEq K] : List (K × V) → K → List (K × V)
  | [], _ => []
  | (k', v') :: rest, k => if k' = k then modelRemove rest k else (k', v') :: modelRemove rest k

def modelInsert {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) (v : V) : List (K × V) :=
  (k, v) :: modelRemove m k

theorem modelLookup_insert_self {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) (v : V) :
    modelLookup (modelInsert m k v) k = some v := by simp [modelInsert, modelLookup]

theorem modelLookup_remove_self {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) :
    modelLookup (modelRemove m k) k = none := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    by_cases hpk : pk = k
    · simp [modelRemove, hpk, ih]
    · simp [modelRemove, modelLookup, hpk, ih]

theorem modelLookup_remove_other {K V : Type} [DecidableEq K]
    (m : List (K × V)) (k k' : K) (hne : k' ≠ k) :
    modelLookup (modelRemove m k) k' = modelLookup m k' := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pk, pv⟩
    by_cases hpk : pk = k
    · subst hpk
      have hne' : pk ≠ k' := fun h => hne h.symm
      simp [modelRemove, modelLookup, hne', ih]
    · simp only [modelRemove, hpk, ↓reduceIte, modelLookup]
      split
      · rfl
      · exact ih

theorem modelLookup_insert_other {K V : Type} [DecidableEq K]
    (m : List (K × V)) (k k' : K) (v : V) (hne : k' ≠ k) :
    modelLookup (modelInsert m k v) k' = modelLookup m k' := by
  have hne' : k ≠ k' := fun h => hne h.symm
  simp only [modelInsert, modelLookup, hne', ↓reduceIte]
  exact modelLookup_remove_other m k k' hne

theorem load_guard_implies_used_lt_cap (used cap : Nat)
    (hcap : 8 ≤ cap) (hload : (used + 1) * 10 < cap * 7) : used + 1 < cap := by omega

theorem rehash_cap_preserves_slack (count cap : Nat)
    (hcap : 8 ≤ cap) (hcount : count < cap) :
    let nextCap := if count * 2 ≥ cap then cap * 2 else cap
    count < nextCap ∧ 8 ≤ nextCap := by dsimp only; split <;> omega

structure VerifiedTable (K V : Type) where
  cap : Nat
  used : Nat
  entries : List (K × V)
  hCap : 8 ≤ cap
  hUsed : used < cap

inductive TableOp (K V : Type) where
  | insert (k : K) (v : V) | remove (k : K) | rehash

def stepTable {K V : Type} [DecidableEq K] (t : VerifiedTable K V) :
    TableOp K V → VerifiedTable K V
  | .insert k v =>
    let newEntries := modelInsert t.entries k v
    if h : (t.used + 1) * 10 < t.cap * 7 then
      { cap := t.cap, used := t.used + 1, entries := newEntries,
        hCap := t.hCap, hUsed := by have := t.hCap; omega }
    else
      let nextCap := if newEntries.length * 2 ≥ t.cap then t.cap * 2 else t.cap
      let safeCap := max nextCap (newEntries.length + 1)
      { cap := safeCap, used := newEntries.length, entries := newEntries,
        hCap := by
          have hc := t.hCap
          have h1 : t.cap ≤ nextCap := by dsimp only [nextCap]; split <;> omega
          omega,
        hUsed := by omega }
  | .remove k =>
    { cap := t.cap, used := t.used, entries := modelRemove t.entries k,
      hCap := t.hCap, hUsed := t.hUsed }
  | .rehash =>
    let nextCap := if t.entries.length * 2 ≥ t.cap then t.cap * 2 else t.cap
    let safeCap := max nextCap (t.entries.length + 1)
    { cap := safeCap, used := t.entries.length, entries := t.entries,
      hCap := by
        have hc := t.hCap
        have h1 : t.cap ≤ nextCap := by dsimp only [nextCap]; split <;> omega
        omega,
      hUsed := by omega }

def runOps {K V : Type} [DecidableEq K] (t : VerifiedTable K V) :
    List (TableOp K V) → VerifiedTable K V
  | [] => t | op :: rest => runOps (stepTable t op) rest

def specStep {K V : Type} [DecidableEq K] (m : List (K × V)) :
    TableOp K V → List (K × V)
  | .insert k v => modelInsert m k v | .remove k => modelRemove m k | .rehash => m

def specRun {K V : Type} [DecidableEq K] (m : List (K × V)) :
    List (TableOp K V) → List (K × V)
  | [] => m | op :: rest => specRun (specStep m op) rest

theorem stepTable_entries_eq_spec {K V : Type} [DecidableEq K]
    (t : VerifiedTable K V) (op : TableOp K V) :
    (stepTable t op).entries = specStep t.entries op := by
  cases op with
  | insert k v => dsimp only [stepTable, specStep]; split <;> rfl
  | remove _ => rfl
  | rehash => rfl

/-- Arbitrary insert/delete/rehash sequences preserve `used < cap` and exact lookup semantics. -/
theorem runOps_preserves_invariant_and_lookup {K V : Type} [DecidableEq K]
    (t : VerifiedTable K V) (ops : List (TableOp K V)) (k : K) :
    (runOps t ops).used < (runOps t ops).cap ∧
    modelLookup (runOps t ops).entries k = modelLookup (specRun t.entries ops) k := by
  induction ops generalizing t with
  | nil => exact ⟨t.hUsed, rfl⟩
  | cons op rest ih =>
    have h1 := ih (stepTable t op); rw [stepTable_entries_eq_spec] at h1; exact h1

/-! ## 2. Perceus `RC=1` Struct-Field Swap-Out & Refcount Conservation -/

structure RcHeap where
  rcContainer : Nat
  rcArr : Nat
  rcSentinel : Nat
  cowCopies : Nat
  deriving DecidableEq, Repr

def totalRefs (h : RcHeap) : Nat := h.rcContainer + h.rcArr + h.rcSentinel
def bindField (h : RcHeap) : RcHeap := { h with rcArr := h.rcArr + 1 }
def swapOutField (h : RcHeap) : RcHeap :=
  { h with rcArr := h.rcArr - 1, rcSentinel := h.rcSentinel + 1 }
def arraySetUnique (h : RcHeap) : RcHeap :=
  if h.rcArr == 1 then h else { h with cowCopies := h.cowCopies + 1 }
def reattachField (h : RcHeap) : RcHeap := { h with rcSentinel := h.rcSentinel - 1 }
def swapOutUpdate (h : RcHeap) : RcHeap :=
  reattachField (arraySetUnique (swapOutField (bindField h)))
def naiveUpdateWithoutSwap (h : RcHeap) : RcHeap := arraySetUnique (bindField h)

theorem swapOut_restores_rc_one (h : RcHeap) (hrc : h.rcArr = 1) :
    (swapOutField (bindField h)).rcArr = 1 := by simp [swapOutField, bindField, hrc]

theorem swapOut_zero_cow_copies (h : RcHeap) (hrc : h.rcArr = 1) :
    (swapOutUpdate h).cowCopies = h.cowCopies ∧ (swapOutUpdate h).rcArr = 1 := by
  simp [swapOutUpdate, reattachField, arraySetUnique, swapOutField, bindField, hrc]

theorem swapOut_conserves_refcounts (h : RcHeap) (hrc : h.rcArr = 1) :
    totalRefs (swapOutUpdate h) = totalRefs h := by
  simp [swapOutUpdate, reattachField, arraySetUnique, swapOutField, bindField, totalRefs, hrc]

/-- Negative control: omitting `m with { states = [] }` leaves `rc(arr) == 2` and forces CoW. -/
theorem neg_naive_update_forces_cow_copy (h : RcHeap) (hrc : h.rcArr = 1) :
    (naiveUpdateWithoutSwap h).rcArr = 2 ∧
    (naiveUpdateWithoutSwap h).cowCopies = h.cowCopies + 1 := by
  simp [naiveUpdateWithoutSwap, arraySetUnique, bindField, hrc]

/-! ## 3. Zero-Slice Bottom-Up `merge_runs_into` & `is_non_decreasing` Fast-Path -/

def Sorted : List Int → Prop
  | [] => True | [_] => True | a :: b :: rest => a ≤ b ∧ Sorted (b :: rest)

def countElem (x : Int) : List Int → Nat
  | [] => 0 | y :: ys => (if y = x then 1 else 0) + countElem x ys

theorem countElem_append (x : Int) (a b : List Int) :
    countElem x (a ++ b) = countElem x a + countElem x b := by
  induction a with
  | nil => simp [countElem]
  | cons y ys ih => simp [countElem, ih]; omega

def mergeRuns : List Int → List Int → List Int
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs =>
    if a ≤ b then a :: mergeRuns as (b :: bs) else b :: mergeRuns (a :: as) bs

def mergeRunsInto (dst : List Int) : List Int → List Int → List Int
  | [], bs => dst ++ bs
  | a :: as, [] => dst ++ (a :: as)
  | a :: as, b :: bs =>
    if a ≤ b then mergeRunsInto (dst ++ [a]) as (b :: bs)
    else mergeRunsInto (dst ++ [b]) (a :: as) bs

theorem mergeRunsInto_eq_append (dst as bs : List Int) :
    mergeRunsInto dst as bs = dst ++ mergeRuns as bs := by
  induction as generalizing dst bs with
  | nil => simp [mergeRunsInto, mergeRuns]
  | cons a as ihA =>
    induction bs generalizing dst with
    | nil => simp [mergeRunsInto, mergeRuns]
    | cons b bs ihB =>
      unfold mergeRunsInto mergeRuns; by_cases h : a ≤ b
      · simp only [h, ↓reduceIte]
        rw [ihA (dst ++ [a]) (b :: bs), List.append_assoc, List.singleton_append]
      · simp only [h, ↓reduceIte]
        rw [ihB (dst ++ [b]), List.append_assoc, List.singleton_append]

theorem mergeRuns_count (x : Int) (as bs : List Int) :
    countElem x (mergeRuns as bs) = countElem x as + countElem x bs := by
  induction as generalizing bs with
  | nil => simp [mergeRuns, countElem]
  | cons a as ihA =>
    induction bs with
    | nil => simp [mergeRuns, countElem]
    | cons b bs ihB =>
      unfold mergeRuns; by_cases h : a ≤ b
      · simp only [h, ↓reduceIte, countElem]; rw [ihA (b :: bs)]; simp only [countElem]; omega
      · simp only [h, ↓reduceIte, countElem]; rw [ihB]; simp only [countElem]; omega

theorem mergeRunsInto_preserves_multiset (x : Int) (dst as bs : List Int) :
    countElem x (mergeRunsInto dst as bs) =
      countElem x dst + countElem x as + countElem x bs := by
  rw [mergeRunsInto_eq_append, countElem_append, mergeRuns_count]; omega

theorem sorted_cons_of_le (a : Int) (xs : List Int) (hxs : Sorted xs)
    (hle : ∀ y, xs.head? = some y → a ≤ y) : Sorted (a :: xs) := by
  cases xs with | nil => trivial | cons y ys => exact ⟨hle y rfl, hxs⟩

theorem mergeRuns_head_ge (m : Int) (as bs : List Int)
    (ha : ∀ y, as.head? = some y → m ≤ y) (hb : ∀ y, bs.head? = some y → m ≤ y) :
    ∀ y, (mergeRuns as bs).head? = some y → m ≤ y := by
  cases as with
  | nil => simpa [mergeRuns] using hb
  | cons a as' =>
    cases bs with
    | nil => simpa [mergeRuns] using ha
    | cons b bs' =>
      unfold mergeRuns; by_cases h : a ≤ b
      · simp only [h, ↓reduceIte, List.head?_cons]
        intro y hy; injection hy with hy'; subst hy'; exact ha a rfl
      · simp only [h, ↓reduceIte, List.head?_cons]
        intro y hy; injection hy with hy'; subst hy'; exact hb b rfl

theorem mergeRuns_preserves_sorted (as bs : List Int) (ha : Sorted as) (hb : Sorted bs) :
    Sorted (mergeRuns as bs) := by
  induction as generalizing bs with
  | nil => simpa [mergeRuns] using hb
  | cons a as' ihA =>
    induction bs with
    | nil => simpa [mergeRuns] using ha
    | cons b bs' ihB =>
      unfold mergeRuns; by_cases h : a ≤ b
      · simp only [h, ↓reduceIte]
        have ha' : Sorted as' := by cases as' with | nil => trivial | cons _ _ => exact ha.2
        apply sorted_cons_of_le a _ (ihA (b :: bs') ha' hb)
        apply mergeRuns_head_ge a as' (b :: bs')
        · intro y hy; cases as' with
          | nil => cases hy | cons a2 _ => simp at hy; subst hy; exact ha.1
        · intro y hy; simp at hy; subst hy; exact h
      · simp only [h, ↓reduceIte]
        have hb' : Sorted bs' := by cases bs' with | nil => trivial | cons _ _ => exact hb.2
        have hba : b ≤ a := by omega
        apply sorted_cons_of_le b _ (ihB hb')
        apply mergeRuns_head_ge b (a :: as') bs'
        · intro y hy; simp at hy; subst hy; exact hba
        · intro y hy; cases bs' with
          | nil => cases hy | cons b2 _ => simp at hy; subst hy; exact hb.1

def isNonDecreasing : List Int → Bool
  | [] => true | [_] => true | a :: b :: rest => decide (a ≤ b) && isNonDecreasing (b :: rest)

theorem isNonDecreasing_iff_sorted (xs : List Int) :
    isNonDecreasing xs = true ↔ Sorted xs := by
  induction xs with
  | nil => simp [isNonDecreasing, Sorted]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isNonDecreasing, Sorted]
    | cons b tail => simp [isNonDecreasing, Sorted, ih]

def sortWithFastPath (fallback : List Int → List Int) (xs : List Int) : List Int :=
  if xs.length ≤ 1 || isNonDecreasing xs then xs else fallback xs

theorem sortWithFastPath_identity_on_sorted (fallback : List Int → List Int)
    (xs : List Int) (hs : Sorted xs) : sortWithFastPath fallback xs = xs := by
  unfold sortWithFastPath
  have hnd : isNonDecreasing xs = true := (isNonDecreasing_iff_sorted xs).mpr hs
  simp [hnd]

/-! ## 4. Fail-Closed Negative Controls & Zero-Trust Axiom Audit Guards -/

theorem neg_unsorted_fails_isNonDecreasing : isNonDecreasing [3, 1, 2] = false := by decide
theorem neg_full_table_has_no_empty_slot :
    countUsed [Slot.full 1 10, Slot.tomb, Slot.full 2 20] = 3 := by rfl

/-- info: 'ZedVerify.FastMapRc1SwapOutSound.countFull_le_countUsed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.countFull_le_countUsed
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.exists_empty_of_used_lt_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.exists_empty_of_used_lt_len
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.modStep_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.modStep_lt
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.probeIdx_modStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.probeIdx_modStep
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.probe_terminates_of_used_lt_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.probe_terminates_of_used_lt_cap
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.probeLookup_tombstone_preserves_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.probeLookup_tombstone_preserves_other
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.countUsed_set_full_to_tomb' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.countUsed_set_full_to_tomb
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.modelLookup_insert_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.modelLookup_insert_self
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.modelLookup_remove_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.modelLookup_remove_self
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.modelLookup_remove_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.modelLookup_remove_other
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.modelLookup_insert_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.modelLookup_insert_other
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.load_guard_implies_used_lt_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.load_guard_implies_used_lt_cap
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.rehash_cap_preserves_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.rehash_cap_preserves_slack
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.stepTable_entries_eq_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.stepTable_entries_eq_spec
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.runOps_preserves_invariant_and_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.runOps_preserves_invariant_and_lookup
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.swapOut_restores_rc_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.swapOut_restores_rc_one
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.swapOut_zero_cow_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.swapOut_zero_cow_copies
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.swapOut_conserves_refcounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.swapOut_conserves_refcounts
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.neg_naive_update_forces_cow_copy' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.neg_naive_update_forces_cow_copy
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.countElem_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.countElem_append
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.mergeRunsInto_eq_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.mergeRunsInto_eq_append
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.mergeRuns_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.mergeRuns_count
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.mergeRunsInto_preserves_multiset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.mergeRunsInto_preserves_multiset
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.sorted_cons_of_le' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.sorted_cons_of_le
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.mergeRuns_head_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.mergeRuns_head_ge
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.mergeRuns_preserves_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.mergeRuns_preserves_sorted
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.isNonDecreasing_iff_sorted' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.isNonDecreasing_iff_sorted
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.sortWithFastPath_identity_on_sorted' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.sortWithFastPath_identity_on_sorted
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.neg_unsorted_fails_isNonDecreasing' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.neg_unsorted_fails_isNonDecreasing
/-- info: 'ZedVerify.FastMapRc1SwapOutSound.neg_full_table_has_no_empty_slot' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.FastMapRc1SwapOutSound.neg_full_table_has_no_empty_slot

end ZedVerify.FastMapRc1SwapOutSound
