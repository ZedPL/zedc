/-
  ZedVerify.ItemIncrementalOutline — Zero-trust Lean 4 soundness proofs for ZedPL
  item-level incremental outline hashing & dirty-cone invalidation:
  * Items `Item { id, sigHash, bodyHash, deps }` and pure `checkItem sem env item`
    depending ONLY on `item.sigHash`, `item.bodyHash`, and `env d` (`d ∈ item.deps`).
  * `outlineDirtyCone oldItems newItems`: items whose own outline changed OR whose
    transitive dependency had its `sigHash` change (exact fixpoint, cyclic-safe).
  * Proves `outlineDirtyCone_iff_spec`, `body_only_edit_preserves_dependents`,
    `sig_edit_invalidates_direct_dependents`, `sig_edit_invalidates_transitive_dependents`,
    `clean_item_cache_hit_exact`, `incremental_recheck_equiv_full_recheck`, and 3 negative controls.
-/

namespace ZedVerify.ItemIncrementalOutline

/-! ## 1. Module Items & Pure Deterministic Typecheck Semantics -/

abbrev ItemId := Nat
abbrev Hash := Nat
abbrev CheckResult := Nat
abbrev SigEnv := ItemId → Option Hash

/-- Top-level module item with outline signature hash, body hash, and dependencies. -/
structure Item where
  id : ItemId
  sigHash : Hash
  bodyHash : Hash
  deps : List ItemId
  deriving DecidableEq, Repr

/-- Pure deterministic item typechecker depending solely on `(sigHash, bodyHash, depSigHashes)`. -/
structure CheckSem where
  eval : Hash → Hash → List (Option Hash) → CheckResult

def findItem (items : List Item) (id : ItemId) : Option Item :=
  items.find? (fun it => decide (it.id = id))
def UniqueIds (items : List Item) : Prop :=
  ∀ it ∈ items, findItem items it.id = some it
def sigEnvOf (items : List Item) : SigEnv :=
  fun id => (findItem items id).map Item.sigHash
/-- Pure item typecheck semantics depending ONLY on `item.sigHash`, `item.bodyHash`,
    and the `sigHash` of each `d ∈ item.deps`. -/
def checkItem (sem : CheckSem) (env : SigEnv) (item : Item) : CheckResult :=
  sem.eval item.sigHash item.bodyHash (item.deps.map env)
def fullRecheck (sem : CheckSem) (items : List Item) : List (ItemId × CheckResult) :=
  items.map (fun it => (it.id, checkItem sem (sigEnvOf items) it))
def lookupCache (cache : List (ItemId × CheckResult)) (id : ItemId) : Option CheckResult :=
  (cache.find? (fun p => decide (p.1 = id))).map Prod.snd

/-- Recheck ONLY items in `dirty`; clean items reuse `oldCache` without calling `checkItem`. -/
def recheckWithDirtySet (sem : CheckSem) (dirty : List ItemId) (newItems : List Item)
    (oldCache : List (ItemId × CheckResult)) : List (ItemId × CheckResult) :=
  newItems.map (fun it =>
    if dirty.contains it.id then (it.id, checkItem sem (sigEnvOf newItems) it)
    else (it.id, (lookupCache oldCache it.id).getD 0))

/-! ## 2. Outline Hashing, Transitive Signature Propagation & `outlineDirtyCone` -/

def ownChanged (oldItems : List Item) (newIt : Item) : Bool :=
  match findItem oldItems newIt.id with
  | none => true
  | some oldIt =>
      decide (oldIt.sigHash ≠ newIt.sigHash) ||
      decide (oldIt.bodyHash ≠ newIt.bodyHash) ||
      decide (oldIt.deps ≠ newIt.deps)
def sigChanged (oldItems newItems : List Item) (id : ItemId) : Bool :=
  decide (sigEnvOf oldItems id ≠ sigEnvOf newItems id)

/-- Fuel-bounded reverse propagation of signature changes along `deps`. -/
def sigPropagateFuel (oldItems newItems : List Item) : Nat → List ItemId
  | 0 => []
  | fuel + 1 =>
      let prev := sigPropagateFuel oldItems newItems fuel
      (newItems.filter (fun it =>
        it.deps.any (fun d => sigChanged oldItems newItems d || prev.contains d))).map Item.id
def sigDirtyCone (oldItems newItems : List Item) : List ItemId :=
  sigPropagateFuel oldItems newItems newItems.length

/-- All items in `newItems` whose own `sigHash`/`bodyHash`/`deps` changed OR whose
    transitive dependency had its `sigHash` change. -/
def outlineDirtyCone (oldItems newItems : List Item) : List ItemId :=
  let sigDirty := sigDirtyCone oldItems newItems
  (newItems.filter (fun it => ownChanged oldItems it || sigDirty.contains it.id)).map Item.id
def incrementalRecheck (sem : CheckSem) (oldItems newItems : List Item)
    (oldCache : List (ItemId × CheckResult)) : List (ItemId × CheckResult) :=
  recheckWithDirtySet sem (outlineDirtyCone oldItems newItems) newItems oldCache
def DepEdge (items : List Item) (u v : ItemId) : Prop :=
  ∃ it ∈ items, it.id = u ∧ v ∈ it.deps

/-- Non-empty transitive dependency path: `u` directly or transitively depends on `v`. -/
inductive DepPath (items : List Item) : ItemId → ItemId → Prop where
  | direct {u v : ItemId} (h : DepEdge items u v) : DepPath items u v
  | step {u w v : ItemId} (h : DepEdge items u w) (rest : DepPath items w v) : DepPath items u v
def editBody (items : List Item) (k : ItemId) (newBodyHash : Hash) : List Item :=
  items.map (fun it => if it.id = k then { it with bodyHash := newBodyHash } else it)
def editSig (items : List Item) (k : ItemId) (newSigHash : Hash) : List Item :=
  items.map (fun it => if it.id = k then { it with sigHash := newSigHash } else it)

/-! ## 3. Core Structural & Fixed-Point Lemmas -/

/-- Constructive `List.contains` / membership equivalence for `Nat`. -/
theorem contains_iff_mem_nat (xs : List Nat) (x : Nat) : xs.contains x = true ↔ x ∈ xs := by
  induction xs with
  | nil => constructor <;> (intro h; cases h)
  | cons hd tl ih =>
      simp only [List.contains_cons, Bool.or_eq_true]; constructor
      · rintro (heq | htl)
        · rw [Nat.eq_of_beq_eq_true heq]; exact List.Mem.head _
        · exact List.Mem.tail _ (ih.mp htl)
      · intro h; cases h with
        | head => exact Or.inl (Nat.beq_refl x)
        | tail _ htl => exact Or.inr (ih.mpr htl)
/-- info: 'ZedVerify.ItemIncrementalOutline.contains_iff_mem_nat' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.contains_iff_mem_nat

/-- Cache lookup on mapped items commutes with `findItem`. -/
theorem lookupCache_map_items (sem : CheckSem) (env : SigEnv) (items : List Item) (id : ItemId) :
    lookupCache (items.map (fun it => (it.id, checkItem sem env it))) id =
      (findItem items id).map (checkItem sem env) := by
  unfold lookupCache findItem; induction items with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, List.find?_cons]
      cases decide (hd.id = id) with | true => rfl | false => exact ih
/-- info: 'ZedVerify.ItemIncrementalOutline.lookupCache_map_items' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.lookupCache_map_items

/-- Any `id`-preserving transformation commutes with `findItem`. -/
theorem findItem_map_id_preserving (items : List Item) (f : Item → Item)
    (hid : ∀ it, (f it).id = it.id) (id : ItemId) :
    findItem (items.map f) id = (findItem items id).map f := by
  unfold findItem; induction items with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, List.find?_cons, hid hd]
      cases decide (hd.id = id) with | true => rfl | false => exact ih
/-- info: 'ZedVerify.ItemIncrementalOutline.findItem_map_id_preserving' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.findItem_map_id_preserving

/-- `sigPropagateFuel` is monotone in fuel. -/
theorem sigPropagateFuel_mono (oldItems newItems : List Item) :
    ∀ (f : Nat) (u : ItemId),
      u ∈ sigPropagateFuel oldItems newItems f → u ∈ sigPropagateFuel oldItems newItems (f + 1) := by
  intro f; induction f with
  | zero => intro _ hu; cases hu
  | succ f' ih =>
      intro u hu
      have ⟨it, hfilt, hid⟩ := List.mem_map.mp hu
      have ⟨hit, hany⟩ := List.mem_filter.mp hfilt
      have ⟨d, hd, hcond⟩ := List.any_eq_true.mp hany
      refine List.mem_map.mpr ⟨it, List.mem_filter.mpr ⟨hit, List.any_eq_true.mpr ⟨d, hd, ?_⟩⟩, hid⟩
      cases Bool.or_eq_true_iff.mp hcond with
      | inl hsig => exact Bool.or_eq_true_iff.mpr (Or.inl hsig)
      | inr hprev =>
          exact Bool.or_eq_true_iff.mpr
            (Or.inr ((contains_iff_mem_nat _ d).mpr (ih d ((contains_iff_mem_nat _ d).mp hprev))))
/-- info: 'ZedVerify.ItemIncrementalOutline.sigPropagateFuel_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.sigPropagateFuel_mono

/-- Soundness of `sigPropagateFuel`: every marked item has a transitive `sigHash`-changed dep. -/
theorem sigPropagateFuel_sound (oldItems newItems : List Item) :
    ∀ (f : Nat) (u : ItemId), u ∈ sigPropagateFuel oldItems newItems f →
      ∃ d, DepPath newItems u d ∧ sigChanged oldItems newItems d = true := by
  intro f; induction f with
  | zero => intro _ hu; cases hu
  | succ f' ih =>
      intro u hu
      have ⟨it, hfilt, hid⟩ := List.mem_map.mp hu
      have ⟨hit, hany⟩ := List.mem_filter.mp hfilt
      have ⟨d, hd, hcond⟩ := List.any_eq_true.mp hany
      cases Bool.or_eq_true_iff.mp hcond with
      | inl hsig => exact ⟨d, DepPath.direct ⟨it, hit, hid, hd⟩, hsig⟩
      | inr hprev =>
          rcases ih d ((contains_iff_mem_nat _ d).mp hprev) with ⟨d', hpath, hsig'⟩
          exact ⟨d', DepPath.step ⟨it, hit, hid, hd⟩ hpath, hsig'⟩
/-- info: 'ZedVerify.ItemIncrementalOutline.sigPropagateFuel_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.sigPropagateFuel_sound

/-- Fixpoint convergence: `sigPropagateFuel` saturates within `newItems.length` steps
    on arbitrary (including cyclic) module dependency graphs. -/
theorem sigPropagateFuel_fixpoint (oldItems newItems : List Item) :
    ∀ x ∈ sigPropagateFuel oldItems newItems (newItems.length + 1),
      x ∈ sigPropagateFuel oldItems newItems newItems.length := by
  let S := sigPropagateFuel oldItems newItems
  have hFiltLe : ∀ (xs : List Item) (p q : Item → Bool),
      (∀ it ∈ xs, p it = true → q it = true) → (xs.filter p).length ≤ (xs.filter q).length := by
    intro xs p q himp; induction xs with
    | nil => exact Nat.le_refl 0
    | cons hd tl ih =>
        have htl := ih (fun it h => himp it (List.mem_cons_of_mem hd h))
        cases hp : p hd with
        | false => cases hq : q hd <;> simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        | true => have hq := himp hd (List.mem_cons_self ..) hp; simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]; omega
  have hFiltLt : ∀ (xs : List Item) (p q : Item → Bool),
      (∀ it ∈ xs, p it = true → q it = true) → (∃ w ∈ xs, p w = false ∧ q w = true) →
      (xs.filter p).length < (xs.filter q).length := by
    intro xs p q himp hw; induction xs with
    | nil => rcases hw with ⟨_, hm, _⟩; cases hm
    | cons hd tl ih =>
        have himpTl : ∀ it ∈ tl, p it = true → q it = true := fun it h => himp it (List.mem_cons_of_mem hd h)
        rcases hw with ⟨w, hwmem, hpw, hqw⟩; cases hwmem with
        | head => have := hFiltLe tl p q himpTl; simp only [List.filter_cons, hpw, hqw, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        | tail _ hwtl =>
            have := ih himpTl ⟨w, hwtl, hpw, hqw⟩
            cases hp : p hd with
            | false => cases hq : q hd <;> simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
            | true => have hq := himp hd (List.mem_cons_self ..) hp; simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]; omega
  have hFiltFull : ∀ (xs : List Item) (p : Item → Bool),
      (xs.filter p).length = xs.length → ∀ it ∈ xs, p it = true := by
    intro xs p hlen; induction xs with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
        cases hp : p hd with
        | false => simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen; have := List.length_filter_le p tl; omega
        | true =>
            simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons] at hlen
            intro it hit; cases hit with | head => exact hp | tail _ htl => exact ih (by omega) it htl
  have hAllFalse : ∀ (xs : List ItemId) (p : ItemId → Bool), xs.all p = false → ∃ w ∈ xs, p w = false := by
    intro xs p h; induction xs with
    | nil => cases h
    | cons hd tl ih =>
        simp only [List.all_cons, Bool.and_eq_false_iff] at h
        rcases h with hp | htl
        · exact ⟨hd, List.Mem.head _, hp⟩
        · rcases ih htl with ⟨w, hw, hpw⟩; exact ⟨w, List.Mem.tail _ hw, hpw⟩
  have hStable : ∀ j, (∀ x ∈ S (j + 1), x ∈ S j) → ∀ m x, x ∈ S (j + m) ↔ x ∈ S j := by
    intro j hfix m; induction m with
    | zero => intro _; exact Iff.rfl
    | succ m' ih =>
        have hcont : ∀ d, (S (j + m')).contains d = (S j).contains d := fun d =>
          Bool.eq_iff_iff.mpr (by rw [contains_iff_mem_nat, contains_iff_mem_nat]; exact ih d)
        have heq : S (j + m' + 1) = S (j + 1) := by simp only [S, sigPropagateFuel, hcont]
        intro x; rw [show j + (m' + 1) = j + m' + 1 from rfl, heq]
        exact ⟨hfix x, sigPropagateFuel_mono oldItems newItems j x⟩
  have hBound : ∀ t, (∃ j ≤ t, ∀ x ∈ S (j + 1), x ∈ S j) ∨
      t ≤ (newItems.filter (fun it => (S t).contains it.id)).length := by
    intro t; induction t with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ t' ih =>
        rcases ih with ⟨j, hj, hfix⟩ | hcnt
        · exact Or.inl ⟨j, Nat.le_succ_of_le hj, hfix⟩
        · cases hsub : (S (t' + 1)).all (fun x => (S t').contains x) with
          | true => exact Or.inl ⟨t', Nat.le_succ t', fun x hx => (contains_iff_mem_nat _ x).mp (List.all_eq_true.mp hsub x hx)⟩
          | false =>
              rcases hAllFalse _ _ hsub with ⟨w, hwIn, hwOut⟩
              have ⟨it0, hfilt0, hid0⟩ := List.mem_map.mp hwIn
              have := hFiltLt newItems (fun it => (S t').contains it.id) (fun it => (S (t' + 1)).contains it.id)
                (fun it _ h => (contains_iff_mem_nat _ it.id).mpr
                  (sigPropagateFuel_mono oldItems newItems t' it.id ((contains_iff_mem_nat _ it.id).mp h)))
                ⟨it0, (List.mem_filter.mp hfilt0).1, by rw [hid0]; exact hwOut,
                  (contains_iff_mem_nat _ it0.id).mpr (by rw [hid0]; exact hwIn)⟩
              exact Or.inr (by omega)
  rcases hBound newItems.length with ⟨j, hj, hfix⟩ | hcnt
  · intro x hx
    have h1 := (hStable j hfix (newItems.length - j + 1) x).mp
      (by rwa [show j + (newItems.length - j + 1) = newItems.length + 1 by omega])
    have h2 := (hStable j hfix (newItems.length - j) x).mpr h1
    rwa [show j + (newItems.length - j) = newItems.length by omega] at h2
  · have hall := hFiltFull newItems _ (Nat.le_antisymm (List.length_filter_le _ newItems) hcnt)
    intro x hx; have ⟨it, hfilt, hid⟩ := List.mem_map.mp hx
    rw [← hid]; exact (contains_iff_mem_nat _ it.id).mp (hall it (List.mem_filter.mp hfilt).1)
/-- info: 'ZedVerify.ItemIncrementalOutline.sigPropagateFuel_fixpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.sigPropagateFuel_fixpoint

/-- Completeness of `sigDirtyCone`: every item with a transitive `sigHash`-changed dep is marked. -/
theorem depPath_sigChanged_in_sigDirtyCone (oldItems newItems : List Item) {u d : ItemId}
    (hpath : DepPath newItems u d) (hsig : sigChanged oldItems newItems d = true) :
    u ∈ sigDirtyCone oldItems newItems := by
  induction hpath with
  | @direct u' d' hedge =>
      rcases hedge with ⟨it, hit, rfl, hd⟩; apply sigPropagateFuel_fixpoint oldItems newItems
      exact List.mem_map.mpr ⟨it, List.mem_filter.mpr
        ⟨hit, List.any_eq_true.mpr ⟨d', hd, Bool.or_eq_true_iff.mpr (Or.inl hsig)⟩⟩, rfl⟩
  | @step u' w' d' hedge _ ih =>
      rcases hedge with ⟨it, hit, rfl, hw⟩
      have hwIn := (contains_iff_mem_nat _ w').mpr (ih hsig); apply sigPropagateFuel_fixpoint oldItems newItems
      exact List.mem_map.mpr ⟨it, List.mem_filter.mpr
        ⟨hit, List.any_eq_true.mpr ⟨w', hw, Bool.or_eq_true_iff.mpr (Or.inr hwIn)⟩⟩, rfl⟩
/-- info: 'ZedVerify.ItemIncrementalOutline.depPath_sigChanged_in_sigDirtyCone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.depPath_sigChanged_in_sigDirtyCone

/-- Exact specification of `outlineDirtyCone`: an item ID `u` is dirty iff some `it ∈ newItems`
    with `it.id = u` had its own outline changed OR has a transitive `sigHash`-changed dep. -/
theorem outlineDirtyCone_iff_spec (oldItems newItems : List Item) (u : ItemId) :
    u ∈ outlineDirtyCone oldItems newItems ↔
      ∃ it ∈ newItems, it.id = u ∧
        (ownChanged oldItems it = true ∨
          ∃ d, DepPath newItems it.id d ∧ sigChanged oldItems newItems d = true) := by
  constructor
  · intro hu
    have ⟨it, hfilt, hid⟩ := List.mem_map.mp hu; have ⟨hit, hcond⟩ := List.mem_filter.mp hfilt
    cases Bool.or_eq_true_iff.mp hcond with
    | inl hown => exact ⟨it, hit, hid, Or.inl hown⟩
    | inr hsig => exact ⟨it, hit, hid, Or.inr
        (sigPropagateFuel_sound oldItems newItems newItems.length it.id ((contains_iff_mem_nat _ it.id).mp hsig))⟩
  · rintro ⟨it, hit, hid, hown | ⟨d, hpath, hsig⟩⟩
    · exact List.mem_map.mpr ⟨it, List.mem_filter.mpr ⟨hit, Bool.or_eq_true_iff.mpr (Or.inl hown)⟩, hid⟩
    · have hd := (contains_iff_mem_nat _ it.id).mpr (depPath_sigChanged_in_sigDirtyCone oldItems newItems hpath hsig)
      exact List.mem_map.mpr ⟨it, List.mem_filter.mpr ⟨hit, Bool.or_eq_true_iff.mpr (Or.inr hd)⟩, hid⟩
/-- info: 'ZedVerify.ItemIncrementalOutline.outlineDirtyCone_iff_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.outlineDirtyCone_iff_spec

/-! ## 4. Main Soundness Theorems -/

/-- Every clean item outside `outlineDirtyCone` hits `oldCache` with the exact fresh result. -/
theorem clean_item_cache_hit_exact (sem : CheckSem) (oldItems newItems : List Item) (it : Item)
    (hit : it ∈ newItems) (hclean : (outlineDirtyCone oldItems newItems).contains it.id = false) :
    lookupCache (fullRecheck sem oldItems) it.id = some (checkItem sem (sigEnvOf newItems) it) := by
  have hnotMem : it.id ∉ outlineDirtyCone oldItems newItems := fun hm => by
    rw [(contains_iff_mem_nat _ it.id).mpr hm] at hclean; cases hclean
  have hown : ownChanged oldItems it = false := by
    cases h : ownChanged oldItems it with
    | false => rfl
    | true => exact False.elim (hnotMem ((outlineDirtyCone_iff_spec oldItems newItems it.id).mpr ⟨it, hit, rfl, Or.inl h⟩))
  unfold ownChanged at hown
  cases hfind : findItem oldItems it.id with
  | none => rw [hfind] at hown; cases hown
  | some oldIt =>
      rw [hfind] at hown
      have hdecEq : ∀ {α : Type} [DecidableEq α] {a b : α}, decide (a ≠ b) = false → a = b := by
        intro α _ a b hd
        cases decEq a b with
        | isTrue heq => exact heq
        | isFalse hne => rw [decide_eq_true hne] at hd; cases hd
      simp only [Bool.or_eq_false_iff] at hown
      have hdepSigs : ∀ d ∈ it.deps, sigEnvOf oldItems d = sigEnvOf newItems d := fun d hd => by
        cases hsc : sigChanged oldItems newItems d with
        | false => exact hdecEq hsc
        | true => exact False.elim (hnotMem ((outlineDirtyCone_iff_spec oldItems newItems it.id).mpr
            ⟨it, hit, rfl, Or.inr ⟨d, DepPath.direct ⟨it, hit, rfl, hd⟩, hsc⟩⟩))
      rw [fullRecheck, lookupCache_map_items, hfind, Option.map_some]
      unfold checkItem; rw [hdecEq hown.1.1, hdecEq hown.1.2, hdecEq hown.2, List.map_congr_left hdepSigs]
/-- info: 'ZedVerify.ItemIncrementalOutline.clean_item_cache_hit_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.clean_item_cache_hit_exact

/-- Theorem 1 (`body_only_edit_preserves_dependents`): editing only `bodyHash` of item `k`
    with `sigHash` unchanged marks ONLY `k` dirty; every clean dependent `j ≠ k` produces
    the exact same check result directly from cache. -/
theorem body_only_edit_preserves_dependents
    (sem : CheckSem) (oldItems : List Item) (k : ItemId) (newBodyHash : Hash)
    (huniq : UniqueIds oldItems)
    (hk : ∃ orig ∈ oldItems, orig.id = k ∧ orig.bodyHash ≠ newBodyHash) :
    let newItems := editBody oldItems k newBodyHash
    let dirty := outlineDirtyCone oldItems newItems
    let oldCache := fullRecheck sem oldItems
    (∀ x, x ∈ dirty ↔ x = k) ∧
    (∀ it ∈ newItems, it.id ≠ k →
      dirty.contains it.id = false ∧
      lookupCache oldCache it.id = some (checkItem sem (sigEnvOf newItems) it)) := by
  let f : Item → Item := fun it => if it.id = k then { it with bodyHash := newBodyHash } else it
  have hfid : ∀ it, (f it).id = it.id := fun it => by simp only [f]; split <;> rfl
  have hfsig : ∀ it, (f it).sigHash = it.sigHash := fun it => by simp only [f]; split <;> rfl
  have hnoSig : ∀ d, sigChanged oldItems (editBody oldItems k newBodyHash) d = false := fun d => by
    unfold sigChanged sigEnvOf editBody; rw [findItem_map_id_preserving oldItems f hfid d]
    have hEq : (findItem oldItems d).map Item.sigHash = ((findItem oldItems d).map f).map Item.sigHash := by
      cases findItem oldItems d with | none => rfl | some it => simp only [Option.map_some, hfsig it]
    rw [← hEq]; exact decide_eq_false (fun h => h rfl)
  have hdirtyIff : ∀ x, x ∈ outlineDirtyCone oldItems (editBody oldItems k newBodyHash) ↔ x = k := by
    intro x; rw [outlineDirtyCone_iff_spec]; constructor
    · rintro ⟨it, hit, rfl, hown | ⟨d, _, hsc⟩⟩
      · rcases List.mem_map.mp hit with ⟨orig, horig, rfl⟩
        cases decEq orig.id k with
        | isTrue heq => simp only [heq, ↓reduceIte]
        | isFalse hne =>
            simp only [hne, ↓reduceIte] at hown; unfold ownChanged at hown; rw [huniq orig horig] at hown
            simp only [ne_eq, not_true_eq_false, decide_false, Bool.or_self] at hown; cases hown
      · rw [hnoSig d] at hsc; cases hsc
    · rintro rfl; rcases hk with ⟨orig, horig, horigId, hbodyNe⟩
      refine ⟨f orig, List.mem_map_of_mem horig, by rw [hfid, horigId], Or.inl ?_⟩
      unfold ownChanged; rw [hfid, huniq orig horig]
      simp only [f, horigId, ↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.or_false]
      exact decide_eq_true hbodyNe
  refine ⟨hdirtyIff, fun it hit hne => ?_⟩
  have hclean : (outlineDirtyCone oldItems (editBody oldItems k newBodyHash)).contains it.id = false := by
    cases hc : (outlineDirtyCone oldItems (editBody oldItems k newBodyHash)).contains it.id with
    | false => rfl
    | true => exact False.elim (hne ((hdirtyIff it.id).mp ((contains_iff_mem_nat _ it.id).mp hc)))
  exact ⟨hclean, clean_item_cache_hit_exact sem oldItems (editBody oldItems k newBodyHash) it hit hclean⟩
/-- info: 'ZedVerify.ItemIncrementalOutline.body_only_edit_preserves_dependents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.body_only_edit_preserves_dependents

/-- Theorem 2 (`sig_edit_invalidates_direct_dependents`): editing `sigHash` of `k`
    marks every item `j ∈ newItems` with `k ∈ j.deps` dirty in `outlineDirtyCone`. -/
theorem sig_edit_invalidates_direct_dependents (oldItems newItems : List Item) (k : ItemId) (j : Item)
    (hsig : sigEnvOf oldItems k ≠ sigEnvOf newItems k) (hj : j ∈ newItems) (hdep : k ∈ j.deps) :
    j.id ∈ outlineDirtyCone oldItems newItems := by
  rw [outlineDirtyCone_iff_spec]
  exact ⟨j, hj, rfl, Or.inr ⟨k, DepPath.direct ⟨j, hj, rfl, hdep⟩, decide_eq_true hsig⟩⟩
/-- info: 'ZedVerify.ItemIncrementalOutline.sig_edit_invalidates_direct_dependents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.sig_edit_invalidates_direct_dependents

/-- Transitive signature-edit invalidation: any item `u` transitively depending on `k`
    is marked dirty when `k`'s `sigHash` changes. -/
theorem sig_edit_invalidates_transitive_dependents (oldItems newItems : List Item) (u k : ItemId)
    (hsig : sigEnvOf oldItems k ≠ sigEnvOf newItems k) (hpath : DepPath newItems u k) :
    u ∈ outlineDirtyCone oldItems newItems := by
  have hfirst : ∃ it ∈ newItems, it.id = u := by
    cases hpath with
    | direct hedge => rcases hedge with ⟨it, hit, hid, _⟩; exact ⟨it, hit, hid⟩
    | step hedge _ => rcases hedge with ⟨it, hit, hid, _⟩; exact ⟨it, hit, hid⟩
  rcases hfirst with ⟨it, hit, hid⟩
  rw [outlineDirtyCone_iff_spec]
  exact ⟨it, hit, hid, Or.inr ⟨k, by rwa [hid], decide_eq_true hsig⟩⟩
/-- info: 'ZedVerify.ItemIncrementalOutline.sig_edit_invalidates_transitive_dependents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.sig_edit_invalidates_transitive_dependents

/-- Theorem 3 (`incremental_recheck_equiv_full_recheck`): rechecking ONLY `outlineDirtyCone`
    and reusing cached results for clean items yields bit-identical output to `fullRecheck`. -/
theorem incremental_recheck_equiv_full_recheck (sem : CheckSem) (oldItems newItems : List Item) :
    incrementalRecheck sem oldItems newItems (fullRecheck sem oldItems) = fullRecheck sem newItems := by
  unfold incrementalRecheck recheckWithDirtySet fullRecheck
  apply List.map_congr_left; intro it hit
  cases hdirty : (outlineDirtyCone oldItems newItems).contains it.id with
  | true => rfl
  | false =>
      have hhit := clean_item_cache_hit_exact sem oldItems newItems it hit hdirty
      unfold fullRecheck at hhit; rw [hhit]; rfl
/-- info: 'ZedVerify.ItemIncrementalOutline.incremental_recheck_equiv_full_recheck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.incremental_recheck_equiv_full_recheck

/-! ## 5. Fail-Closed Negative Controls -/

def concreteSem : CheckSem :=
  { eval := fun sigH bodyH depSigs =>
      sigH + bodyH * 100 + depSigs.foldl (fun acc o => acc + o.getD 0 * 10000) 0 }
def sampleModule : List Item :=
  [{ id := 1, sigHash := 10, bodyHash := 100, deps := [] },
   { id := 2, sigHash := 20, bodyHash := 200, deps := [1] }]
def chainModule : List Item :=
  [{ id := 1, sigHash := 10, bodyHash := 100, deps := [] },
   { id := 2, sigHash := 20, bodyHash := 200, deps := [1] },
   { id := 3, sigHash := 30, bodyHash := 300, deps := [2] }]
def buggyDirtySkipSigDependents (oldItems newItems : List Item) : List ItemId :=
  (newItems.filter (ownChanged oldItems)).map Item.id
def buggyDirtyOmitBodyHash (oldItems newItems : List Item) : List ItemId :=
  let ownNoBody (newIt : Item) : Bool :=
    match findItem oldItems newIt.id with
    | none => true
    | some oldIt => decide (oldIt.sigHash ≠ newIt.sigHash) || decide (oldIt.deps ≠ newIt.deps)
  let sigDirty := sigDirtyCone oldItems newItems
  (newItems.filter (fun it => ownNoBody it || sigDirty.contains it.id)).map Item.id

/-- Negative control 1: skipping signature-dependent invalidation leaves dependent `2`
    stale after editing `sigHash` of `1`, diverging from `fullRecheck`. -/
theorem neg_ctrl_skipping_sig_dependent_stale :
    let oldItems := sampleModule; let newItems := editSig oldItems 1 11
    let oldCache := fullRecheck concreteSem oldItems
    let buggyDirty := buggyDirtySkipSigDependents oldItems newItems
    buggyDirty.contains 2 = false ∧ (outlineDirtyCone oldItems newItems).contains 2 = true ∧
    recheckWithDirtySet concreteSem buggyDirty newItems oldCache ≠ fullRecheck concreteSem newItems ∧
    incrementalRecheck concreteSem oldItems newItems oldCache = fullRecheck concreteSem newItems := by
  decide
/-- info: 'ZedVerify.ItemIncrementalOutline.neg_ctrl_skipping_sig_dependent_stale' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.neg_ctrl_skipping_sig_dependent_stale

/-- Negative control 2: omitting `bodyHash` misses item `1` itself on a body-only edit,
    yielding a stale result diverging from `fullRecheck`. -/
theorem neg_ctrl_body_hash_omission_misses_self :
    let oldItems := sampleModule; let newItems := editBody oldItems 1 101
    let oldCache := fullRecheck concreteSem oldItems
    let buggyDirty := buggyDirtyOmitBodyHash oldItems newItems
    buggyDirty.contains 1 = false ∧
    recheckWithDirtySet concreteSem buggyDirty newItems oldCache ≠ fullRecheck concreteSem newItems ∧
    outlineDirtyCone oldItems newItems = [1] ∧
    incrementalRecheck concreteSem oldItems newItems oldCache = fullRecheck concreteSem newItems := by
  decide
/-- info: 'ZedVerify.ItemIncrementalOutline.neg_ctrl_body_hash_omission_misses_self' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.neg_ctrl_body_hash_omission_misses_self

/-- Negative control 3: 1-hop propagation misses 2-hop transitive dependent `3` in `3 → 2 → 1`
    when `1`'s `sigHash` changes, whereas `outlineDirtyCone` invalidates `[1, 2, 3]`. -/
theorem neg_ctrl_one_step_misses_transitive_dep :
    let oldItems := chainModule; let newItems := editSig oldItems 1 11
    let s1 := sigPropagateFuel oldItems newItems 1
    let oneHopDirty := (newItems.filter (fun it => ownChanged oldItems it || s1.contains it.id)).map Item.id
    oneHopDirty.contains 3 = false ∧ outlineDirtyCone oldItems newItems = [1, 2, 3] := by
  decide
/-- info: 'ZedVerify.ItemIncrementalOutline.neg_ctrl_one_step_misses_transitive_dep' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ItemIncrementalOutline.neg_ctrl_one_step_misses_transitive_dep

end ZedVerify.ItemIncrementalOutline
