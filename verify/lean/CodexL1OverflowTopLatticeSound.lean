/-
  Zero-Trust Lean 4.36 Proof: Codex L1 Bounded Set/Map Join-Semilattices with Explicit Overflow `#top`
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexL1OverflowTopLatticeSound.lean
  Source Reference: zed/lib/lattices/calm_lattices.zed (`SetUnionLattice`, `MapUnionLattice`, `LatticeVal`)

  Complete zero-trust formalization and machine-checked proofs covering:
    Part 1 — Strictly Sorted Integer Sets (`StrictSorted`, `listInsert`, `listUnion`)
      - Structurally recursive `listInsert` (modeling `sorted_insert`) and `listUnion`
      - Extensionality (`strictSorted_ext`), membership characterization (`mem_listUnion`)
      - Algebraic laws (`listUnion_comm`, `listUnion_assoc`, `listUnion_idem`)
      - Subset cardinality monotonicity & strictness (`strictSorted_length_le_of_subset`,
        `strictSorted_length_lt_of_ssubset`)

    Part 2 — Bounded Set Join-Semilattice with Explicit Overflow `#top` (`BoundedSet`)
      - Carrier parameter `maxCard : Nat`, fail-closed mismatch rejection (`#latticeMismatch`)
      - Join-semilattice axioms: commutativity, associativity, idempotence, upper-bound soundness
        (`a ≤ join a b`, `b ≤ join a b`), least upper bound, partial order (`refl`, `antisymm`,
        `trans`), bottom identity, overflow `#top` absorption, `leq ↔ join = b`
      - Monotone & strictly monotone height (`setRank_le_height`, `setRank_mono`,
        `setRank_strict_mono`, `set_strict_chain_length_le` bounded by `maxCard + 1`)
      - Monotone `setInsert` soundness and overflow-to-`#top`

    Part 3 — Strictly Key-Sorted Pointwise-Max Maps (`StrictKeySorted`, `ValuesInRange`, `mapMerge`)
      - Structurally recursive `mapInsert` and `mapMerge` with pointwise `max` merge
      - Lookup characterization (`mapLookup_mapMerge`), extensionality (`strictKeySorted_ext`)
      - Algebraic laws (`mapMerge_comm`, `mapMerge_assoc`, `mapMerge_idem`), value-range preservation
      - Monotone & strictly monotone rank (`entriesRank_le_mul`, `entriesRank_mono_and_strict`)

    Part 4 — Bounded Map Join-Semilattice with Pointwise `max` & Explicit Overflow `#top` (`BoundedMap`)
      - Carrier parameters `(maxKeys, minVal, maxVal)` with fail-closed mismatch rejection
      - Full join-semilattice axioms (commutativity, associativity, idempotence, upper-bound
        soundness, least upper bound, partial order, bottom, overflow `#top` absorption)
      - Monotone & strictly monotone height (`mapRank_le_height`, `mapRank_mono`,
        `mapRank_strict_mono`, `map_strict_chain_length_le` bounded by
        `maxKeys * ((maxVal - minVal).toNat + 1) + 1`)
      - Monotone `mapPut` with clamping to `[minVal, maxVal]` and overflow-to-`#top`

    Part 5 — Tagged `LatticeVal` Dispatch & Carrier-Parameter Mismatch Rejection
      - Cross-carrier and within-carrier parameter mismatch rejection (`latticeJoin_mismatch_iff`)
      - Unified commutativity, associativity, idempotence, upper-bound soundness, and
        monotone height across `LatticeVal`

    Part 6 — Executable `decide` Witness Theorems (Positive Invariants & Negative Controls)
      - Positive witnesses for `BoundedSet`, `BoundedMap`, overflow `#top`, strict height chains,
        and carrier-parameter mismatch rejection
      - Negative counterexamples proving raw truncation and unchecked carrier parameters violate
        commutativity and upper-bound soundness

  Check with:
    cd verify/lean && lean --trust=0 -DwarningAsError=true CodexL1OverflowTopLatticeSound.lean
-/

namespace ZedVerify.CodexL1OverflowTopLatticeSound

/-- Fail-closed error returned when two lattice values have incompatible carriers or parameters. -/
inductive LatticeErr where
  | latticeMismatch
  deriving DecidableEq, Repr

/-- Decidable equality on `Except` for executable kernel-checked `decide` witnesses. -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error e1, .error e2 =>
    match decEq e1 e2 with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .ok a1, .ok a2 =>
    match decEq a1 a2 with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-! ============================================================================
    Part 1: Strictly Sorted Integer Lists (`StrictSorted`, `listInsert`, `listUnion`)
    ============================================================================ -/

/-- A list of integers is strictly ascending (hence sorted and duplicate-free). -/
inductive StrictSorted : List Int → Prop where
  | nil : StrictSorted []
  | cons {x : Int} {xs : List Int} :
      (∀ y ∈ xs, x < y) → StrictSorted xs → StrictSorted (x :: xs)

theorem strictSorted_not_mem_head {x : Int} {xs : List Int}
    (h : StrictSorted (x :: xs)) : x ∉ xs := by
  cases h with
  | cons hlt _ =>
    intro hmem
    have := hlt x hmem
    omega

theorem strictSorted_tail {x : Int} {xs : List Int}
    (h : StrictSorted (x :: xs)) : StrictSorted xs := by
  cases h with
  | cons _ htail => exact htail

/-- Extensionality: two strictly sorted lists with identical elements are equal. -/
theorem strictSorted_ext :
    ∀ {xs ys : List Int},
      StrictSorted xs → StrictSorted ys → (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, heq => by
    have hmem : y ∈ ([] : List Int) := (heq y).mpr List.mem_cons_self
    cases hmem
  | x :: xs, [], _, _, heq => by
    have hmem : x ∈ ([] : List Int) := (heq x).mp List.mem_cons_self
    cases hmem
  | x :: xs, y :: ys, hx, hy, heq => by
    cases hx with
    | cons hltx hxs =>
      cases hy with
      | cons hlty hys =>
        have hxy : x = y := by
          have hx_in : x ∈ y :: ys := (heq x).mp List.mem_cons_self
          have hy_in : y ∈ x :: xs := (heq y).mpr List.mem_cons_self
          cases List.mem_cons.mp hx_in with
          | inl h => exact h
          | inr h =>
            have h1 : y < x := hlty x h
            cases List.mem_cons.mp hy_in with
            | inl h2 => exact h2.symm
            | inr h2 =>
              have h3 : x < y := hltx y h2
              omega
        subst hxy
        have htail : xs = ys := strictSorted_ext hxs hys (fun z => by
          constructor
          · intro hz
            have hlt : x < z := hltx z hz
            have hmem : z ∈ x :: ys := (heq z).mp (List.mem_cons_of_mem x hz)
            cases List.mem_cons.mp hmem with
            | inl h => omega
            | inr h => exact h
          · intro hz
            have hlt : x < z := hlty z hz
            have hmem : z ∈ x :: xs := (heq z).mpr (List.mem_cons_of_mem x hz)
            cases List.mem_cons.mp hmem with
            | inl h => omega
            | inr h => exact h)
        rw [htail]

/-- Structurally recursive sorted deduplicating insert (models `sorted_insert` in `calm_lattices.zed`). -/
def listInsert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if y < x then y :: listInsert x ys
    else y :: ys

theorem mem_listInsert (x : Int) :
    ∀ (xs : List Int) (z : Int), z ∈ listInsert x xs ↔ z = x ∨ z ∈ xs
  | [], z => by simp [listInsert]
  | y :: ys, z => by
    unfold listInsert
    split
    · simp only [List.mem_cons]
    · split
      · rw [List.mem_cons, mem_listInsert x ys z, List.mem_cons]
        constructor
        · intro h
          rcases h with rfl | rfl | hys
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hys)
        · intro h
          rcases h with rfl | rfl | hys
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hys)
      · next hge1 hge2 =>
        have hxy : x = y := by omega
        subst hxy
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h
          rcases h with rfl | h
          · exact Or.inl rfl
          · exact h

theorem listInsert_strictSorted {x : Int} :
    ∀ {xs : List Int}, StrictSorted xs → StrictSorted (listInsert x xs)
  | [], _ => StrictSorted.cons (fun _ h => by cases h) StrictSorted.nil
  | y :: ys, hxs => by
    cases hxs with
    | cons hlty hys =>
      unfold listInsert
      split
      · next hxy =>
        refine StrictSorted.cons ?_ (StrictSorted.cons hlty hys)
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => omega
        | inr h => have := hlty z h; omega
      · split
        · next hge1 hyx =>
          refine StrictSorted.cons ?_ (listInsert_strictSorted hys)
          intro z hz
          cases (mem_listInsert x ys z).mp hz with
          | inl hzx => omega
          | inr hzys => exact hlty z hzys
        · exact StrictSorted.cons hlty hys

/-- Structurally recursive sorted deduplicating union of two ascending integer lists. -/
def listUnion : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, ys => listInsert x (listUnion xs ys)

theorem mem_listUnion :
    ∀ (xs ys : List Int) (z : Int), z ∈ listUnion xs ys ↔ z ∈ xs ∨ z ∈ ys
  | [], ys, z => by simp [listUnion]
  | x :: xs, ys, z => by
    simp only [listUnion, mem_listInsert, mem_listUnion xs ys z, List.mem_cons, or_assoc]

theorem listUnion_strictSorted :
    ∀ {xs ys : List Int},
      StrictSorted xs → StrictSorted ys → StrictSorted (listUnion xs ys)
  | [], _, _, hys => hys
  | _ :: _, _, hxs, hys =>
    listInsert_strictSorted (listUnion_strictSorted (strictSorted_tail hxs) hys)

theorem listUnion_nil_left (ys : List Int) : listUnion [] ys = ys := rfl

theorem listUnion_nil_right {xs : List Int} (hx : StrictSorted xs) :
    listUnion xs [] = xs := by
  apply strictSorted_ext (listUnion_strictSorted hx StrictSorted.nil) hx
  intro z
  simp [mem_listUnion]

theorem listUnion_comm {xs ys : List Int}
    (hx : StrictSorted xs) (hy : StrictSorted ys) :
    listUnion xs ys = listUnion ys xs := by
  apply strictSorted_ext (listUnion_strictSorted hx hy) (listUnion_strictSorted hy hx)
  intro z
  rw [mem_listUnion, mem_listUnion, or_comm]

theorem listUnion_assoc {xs ys zs : List Int}
    (hx : StrictSorted xs) (hy : StrictSorted ys) (hz : StrictSorted zs) :
    listUnion (listUnion xs ys) zs = listUnion xs (listUnion ys zs) := by
  apply strictSorted_ext
    (listUnion_strictSorted (listUnion_strictSorted hx hy) hz)
    (listUnion_strictSorted hx (listUnion_strictSorted hy hz))
  intro w
  rw [mem_listUnion, mem_listUnion, mem_listUnion, mem_listUnion, or_assoc]

theorem listUnion_idem {xs : List Int} (hx : StrictSorted xs) :
    listUnion xs xs = xs := by
  apply strictSorted_ext (listUnion_strictSorted hx hx) hx
  intro z
  rw [mem_listUnion, or_self]

/-- Strictly sorted subset preserves `≤` on length and `<` on strict inequality. -/
theorem strictSorted_length_le_and_lt :
    ∀ {ys xs : List Int},
      StrictSorted xs → StrictSorted ys → (∀ z ∈ xs, z ∈ ys) →
      xs.length ≤ ys.length ∧ (xs ≠ ys → xs.length < ys.length)
  | [], [], _, _, _ => ⟨Nat.le_refl 0, fun h => absurd rfl h⟩
  | [], x :: xs, _, _, hsub => by
    have hmem : x ∈ ([] : List Int) := hsub x List.mem_cons_self
    cases hmem
  | y :: ys, [], _, _, _ =>
    ⟨Nat.zero_le _, fun _ => Nat.zero_lt_succ _⟩
  | y :: ys, x :: xs, hxs, hys, hsub => by
    cases hxs with
    | cons hltx hxs' =>
      cases hys with
      | cons hlty hys' =>
        have hx_in : x ∈ y :: ys := hsub x List.mem_cons_self
        cases List.mem_cons.mp hx_in with
        | inl hxy =>
          subst hxy
          have hsub' : ∀ z ∈ xs, z ∈ ys := by
            intro z hz
            have hlt : x < z := hltx z hz
            have hmem : z ∈ x :: ys := hsub z (List.mem_cons_of_mem x hz)
            cases List.mem_cons.mp hmem with
            | inl hzx => omega
            | inr hzy => exact hzy
          have ⟨hle, hlt⟩ := strictSorted_length_le_and_lt hxs' hys' hsub'
          refine ⟨Nat.succ_le_succ hle, fun hne => ?_⟩
          have hne' : xs ≠ ys := fun h => hne (by rw [h])
          exact Nat.succ_lt_succ (hlt hne')
        | inr hx_in_ys =>
          have hyx : y < x := hlty x hx_in_ys
          have hsub' : ∀ z ∈ x :: xs, z ∈ ys := by
            intro z hz
            have hmem : z ∈ y :: ys := hsub z hz
            cases List.mem_cons.mp hmem with
            | inl hzy =>
              cases List.mem_cons.mp hz with
              | inl hzx => omega
              | inr hzx =>
                have := hltx z hzx
                omega
            | inr hzy => exact hzy
          have ⟨hle, _⟩ := strictSorted_length_le_and_lt (StrictSorted.cons hltx hxs') hys' hsub'
          exact ⟨Nat.le_succ_of_le hle, fun _ => Nat.lt_succ_of_le hle⟩

theorem strictSorted_length_le_of_subset {xs ys : List Int}
    (hx : StrictSorted xs) (hy : StrictSorted ys) (hsub : ∀ z ∈ xs, z ∈ ys) :
    xs.length ≤ ys.length :=
  (strictSorted_length_le_and_lt hx hy hsub).1

theorem strictSorted_length_lt_of_ssubset {xs ys : List Int}
    (hx : StrictSorted xs) (hy : StrictSorted ys) (hsub : ∀ z ∈ xs, z ∈ ys) (hne : xs ≠ ys) :
    xs.length < ys.length :=
  (strictSorted_length_le_and_lt hx hy hsub).2 hne

theorem listUnion_length_ge_left {xs ys : List Int}
    (hx : StrictSorted xs) (hy : StrictSorted ys) :
    xs.length ≤ (listUnion xs ys).length :=
  strictSorted_length_le_of_subset hx (listUnion_strictSorted hx hy)
    (fun z hz => (mem_listUnion xs ys z).mpr (Or.inl hz))

theorem listUnion_length_ge_right {xs ys : List Int}
    (hx : StrictSorted xs) (hy : StrictSorted ys) :
    ys.length ≤ (listUnion xs ys).length :=
  strictSorted_length_le_of_subset hy (listUnion_strictSorted hx hy)
    (fun z hz => (mem_listUnion xs ys z).mpr (Or.inr hz))

/-- Executable membership check for `List Int`. -/
def listMem (x : Int) : List Int → Bool
  | [] => false
  | y :: ys => (x == y) || listMem x ys

theorem listMem_eq_true_iff (x : Int) : ∀ (ys : List Int), listMem x ys = true ↔ x ∈ ys
  | [] => by simp [listMem]
  | y :: ys => by
    simp only [listMem, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    rw [listMem_eq_true_iff x ys]

/-- Executable subset check for integer lists. -/
def listSubset (xs ys : List Int) : Bool :=
  xs.all fun x => listMem x ys

theorem listSubset_eq_true_iff (xs ys : List Int) :
    listSubset xs ys = true ↔ ∀ z ∈ xs, z ∈ ys := by
  simp only [listSubset, List.all_eq_true, listMem_eq_true_iff]

/-! ============================================================================
    Part 2: Bounded Set Join-Semilattice with Explicit Overflow `#top` (`BoundedSet`)
    ============================================================================ -/

/-- State of a bounded set lattice element: finite sorted list or explicit overflow `#top`. -/
inductive SetState where
  | finite (elems : List Int)
  | top
  deriving DecidableEq, Repr

/-- Bounded set lattice value carrying its capacity parameter `maxCard`. -/
structure BoundedSet where
  maxCard : Nat
  state : SetState
  deriving DecidableEq, Repr

/-- Well-formedness invariant for `BoundedSet`. -/
def BoundedSet.Valid (s : BoundedSet) : Prop :=
  match s.state with
  | .finite elems => StrictSorted elems ∧ elems.length ≤ s.maxCard
  | .top => True

/-- Bottom element of `BoundedSet` for capacity `cap`. -/
def setBot (cap : Nat) : BoundedSet :=
  { maxCard := cap, state := .finite [] }

/-- Explicit overflow `#top` element of `BoundedSet` for capacity `cap`. -/
def setTop (cap : Nat) : BoundedSet :=
  { maxCard := cap, state := .top }

theorem setBot_valid (cap : Nat) : (setBot cap).Valid :=
  ⟨StrictSorted.nil, Nat.zero_le cap⟩

theorem setTop_valid (cap : Nat) : (setTop cap).Valid :=
  trivial

/-- Symmetric join on `BoundedSet` with explicit overflow `#top` and carrier mismatch rejection. -/
def setJoin (a b : BoundedSet) : Except LatticeErr BoundedSet :=
  if a.maxCard ≠ b.maxCard then
    .error .latticeMismatch
  else
    match a.state, b.state with
    | .top, _ => .ok (setTop a.maxCard)
    | _, .top => .ok (setTop a.maxCard)
    | .finite xs, .finite ys =>
      let u := listUnion xs ys
      if u.length ≤ a.maxCard then
        .ok { maxCard := a.maxCard, state := .finite u }
      else
        .ok (setTop a.maxCard)

/-- Partial-order check (`a ≤ b`) on `BoundedSet`; rejects mismatched capacities with `false`. -/
def setLeq (a b : BoundedSet) : Bool :=
  if a.maxCard ≠ b.maxCard then
    false
  else
    match a.state, b.state with
    | _, .top => true
    | .top, .finite _ => false
    | .finite xs, .finite ys => listSubset xs ys

/-- Finite-height bound (`maxCard + 1`, matching `set_union_height` in `calm_lattices.zed`). -/
def setHeight (s : BoundedSet) : Nat :=
  s.maxCard + 1

/-- Monotone height rank of a `BoundedSet` element in `[0, maxCard + 1]`. -/
def setRank (s : BoundedSet) : Nat :=
  match s.state with
  | .finite elems => elems.length
  | .top => s.maxCard + 1

/-- Monotone single-element insertion overflowing to `#top` past `maxCard`. -/
def setInsert (s : BoundedSet) (x : Int) : BoundedSet :=
  match s.state with
  | .top => setTop s.maxCard
  | .finite xs =>
    let next := listInsert x xs
    if next.length ≤ s.maxCard then
      { maxCard := s.maxCard, state := .finite next }
    else
      setTop s.maxCard

/-! ### Carrier-Parameter Mismatch Rejection & Preservation (`BoundedSet`) -/

theorem setJoin_mismatch {a b : BoundedSet} (h : a.maxCard ≠ b.maxCard) :
    setJoin a b = .error .latticeMismatch := by
  simp [setJoin, h]

theorem setLeq_mismatch {a b : BoundedSet} (h : a.maxCard ≠ b.maxCard) :
    setLeq a b = false := by
  simp [setLeq, h]

theorem setJoin_mismatch_iff (a b : BoundedSet) :
    setJoin a b = .error .latticeMismatch ↔ a.maxCard ≠ b.maxCard := by
  unfold setJoin
  by_cases h : a.maxCard ≠ b.maxCard
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    cases a.state <;> cases b.state
    · dsimp only
      split <;> simp
    · simp
    · simp
    · simp

theorem setJoin_preserves_maxCard {a b c : BoundedSet} (h : setJoin a b = .ok c) :
    c.maxCard = a.maxCard ∧ c.maxCard = b.maxCard := by
  unfold setJoin at h
  by_cases hne : a.maxCard ≠ b.maxCard
  · simp [hne] at h
  · have heq : a.maxCard = b.maxCard := Decidable.not_not.mp hne
    simp only [hne, ↓reduceIte] at h
    cases ha : a.state <;> cases hb : b.state <;> simp [ha, hb] at h
    · split at h
      · cases h; exact ⟨rfl, heq⟩
      · cases h; exact ⟨rfl, heq⟩
    · cases h; exact ⟨rfl, heq⟩
    · cases h; exact ⟨rfl, heq⟩
    · cases h; exact ⟨rfl, heq⟩

theorem setJoin_valid {a b c : BoundedSet}
    (ha : a.Valid) (hb : b.Valid) (h : setJoin a b = .ok c) : c.Valid := by
  unfold setJoin at h
  by_cases hne : a.maxCard ≠ b.maxCard
  · simp [hne] at h
  · simp only [hne, ↓reduceIte] at h
    cases ha_s : a.state <;> cases hb_s : b.state <;> simp [ha_s, hb_s] at h
    · next xs ys =>
      rw [BoundedSet.Valid, ha_s] at ha
      rw [BoundedSet.Valid, hb_s] at hb
      split at h
      · next hle =>
        cases h
        exact ⟨listUnion_strictSorted ha.1 hb.1, hle⟩
      · cases h
        exact setTop_valid a.maxCard
    · cases h; exact setTop_valid a.maxCard
    · cases h; exact setTop_valid a.maxCard
    · cases h; exact setTop_valid a.maxCard

/-! ### Join-Semilattice Algebraic Laws (`BoundedSet`) -/

theorem setJoin_comm {a b : BoundedSet} (ha : a.Valid) (hb : b.Valid) :
    setJoin a b = setJoin b a := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold setJoin
  by_cases hne : ca ≠ cb
  · have hne' : cb ≠ ca := Ne.symm hne
    simp [hne, hne']
  · have heq : ca = cb := Decidable.not_not.mp hne
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases sa <;> cases sb
    · next xs ys =>
      rw [BoundedSet.Valid] at ha hb
      dsimp only at ha hb ⊢
      rw [listUnion_comm ha.1 hb.1]
    · rfl
    · rfl
    · rfl

theorem setJoin_idem {a : BoundedSet} (ha : a.Valid) :
    setJoin a a = .ok a := by
  cases a with
  | mk cap st =>
    unfold setJoin
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases st with
    | top => rfl
    | finite xs =>
      rw [BoundedSet.Valid] at ha
      simp only [listUnion_idem ha.1, ha.2, ↓reduceIte]

theorem setJoin_bot_left {a : BoundedSet} (ha : a.Valid) :
    setJoin (setBot a.maxCard) a = .ok a := by
  cases a with
  | mk cap st =>
    unfold setJoin setBot
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases st with
    | top => rfl
    | finite xs =>
      rw [BoundedSet.Valid] at ha
      simp only [listUnion_nil_left, ha.2, ↓reduceIte]

theorem setJoin_bot_right {a : BoundedSet} (ha : a.Valid) :
    setJoin a (setBot a.maxCard) = .ok a := by
  rw [setJoin_comm ha (setBot_valid a.maxCard)]
  exact setJoin_bot_left ha

theorem setJoin_top_left (a : BoundedSet) :
    setJoin (setTop a.maxCard) a = .ok (setTop a.maxCard) := by
  simp [setJoin, setTop]

theorem setJoin_top_right (a : BoundedSet) :
    setJoin a (setTop a.maxCard) = .ok (setTop a.maxCard) := by
  cases a with
  | mk cap st =>
    cases st <;> simp [setJoin, setTop]

theorem setJoin_assoc {a b c : BoundedSet}
    (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) :
    (setJoin a b >>= fun ab => setJoin ab c) =
    (setJoin b c >>= fun bc => setJoin a bc) := by
  by_cases hab : a.maxCard ≠ b.maxCard
  · rw [setJoin_mismatch hab]
    by_cases hbc : b.maxCard ≠ c.maxCard
    · rw [setJoin_mismatch hbc]; rfl
    · have hbc_eq : b.maxCard = c.maxCard := Decidable.not_not.mp hbc
      cases hres : setJoin b c with
      | error e =>
        have := (setJoin_mismatch_iff b c).mp (by cases e; exact hres)
        exact absurd hbc_eq this
      | ok bc =>
        have hbc_cap := (setJoin_preserves_maxCard hres).1
        have hac : a.maxCard ≠ bc.maxCard := by omega
        change Except.error LatticeErr.latticeMismatch = setJoin a bc
        rw [setJoin_mismatch hac]
  · have hab_eq : a.maxCard = b.maxCard := Decidable.not_not.mp hab
    by_cases hbc : b.maxCard ≠ c.maxCard
    · rw [setJoin_mismatch hbc]
      cases hres : setJoin a b with
      | error e =>
        have := (setJoin_mismatch_iff a b).mp (by cases e; exact hres)
        exact absurd hab_eq this
      | ok ab =>
        have hab_cap := (setJoin_preserves_maxCard hres).2
        have habc : ab.maxCard ≠ c.maxCard := by omega
        change setJoin ab c = Except.error LatticeErr.latticeMismatch
        rw [setJoin_mismatch habc]
    · have hbc_eq : b.maxCard = c.maxCard := Decidable.not_not.mp hbc
      cases a with
      | mk ca sa =>
      cases b with
      | mk cb sb =>
      cases c with
      | mk cc sc =>
      simp only at hab_eq hbc_eq
      subst hab_eq; subst hbc_eq
      cases sa <;> cases sb <;> cases sc
      · next xs ys zs =>
        rw [BoundedSet.Valid] at ha hb hc
        have hxy_s : StrictSorted (listUnion xs ys) := listUnion_strictSorted ha.1 hb.1
        have hyz_s : StrictSorted (listUnion ys zs) := listUnion_strictSorted hb.1 hc.1
        have hassoc : listUnion (listUnion xs ys) zs = listUnion xs (listUnion ys zs) :=
          listUnion_assoc ha.1 hb.1 hc.1
        have hle_xy : (listUnion xs ys).length ≤ (listUnion (listUnion xs ys) zs).length :=
          listUnion_length_ge_left hxy_s hc.1
        have hle_yz : (listUnion ys zs).length ≤ (listUnion xs (listUnion ys zs)).length :=
          listUnion_length_ge_right ha.1 hyz_s
        unfold setJoin
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases h1 : (listUnion xs ys).length ≤ ca
        · by_cases h2 : (listUnion ys zs).length ≤ ca
          · simp only [h1, h2, ↓reduceIte, bind, Except.bind, not_true_eq_false]
            rw [hassoc]
          · simp only [h1, h2, ↓reduceIte, bind, Except.bind, setTop, not_true_eq_false]
            have h3 : ¬((listUnion (listUnion xs ys) zs).length ≤ ca) := by
              rw [hassoc]; omega
            simp [h3]
        · by_cases h2 : (listUnion ys zs).length ≤ ca
          · simp only [h1, h2, ↓reduceIte, bind, Except.bind, setTop, not_true_eq_false]
            have h3 : ¬((listUnion xs (listUnion ys zs)).length ≤ ca) := by
              rw [← hassoc]; omega
            simp [h3]
          · simp [h1, h2, bind, Except.bind, setTop]
      · next xs ys =>
        unfold setJoin
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        split <;> simp [bind, Except.bind, setTop]
      · simp [bind, Except.bind, setJoin, setTop]
      · simp [bind, Except.bind, setJoin, setTop]
      · next ys zs =>
        unfold setJoin
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        split <;> simp [bind, Except.bind, setTop]
      · simp [bind, Except.bind, setJoin, setTop]
      · simp [bind, Except.bind, setJoin, setTop]
      · simp [bind, Except.bind, setJoin, setTop]

/-! ### Partial Order, Upper-Bound Soundness & Least Upper Bound (`BoundedSet`) -/

theorem setLeq_refl (a : BoundedSet) : setLeq a a = true := by
  cases a with
  | mk cap st =>
    cases st with
    | top => simp [setLeq]
    | finite xs =>
      simp [setLeq, listSubset_eq_true_iff]

theorem setLeq_antisymm {a b : BoundedSet}
    (ha : a.Valid) (hb : b.Valid)
    (hab : setLeq a b = true) (hba : setLeq b a = true) : a = b := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold setLeq at hab hba
  by_cases hne : ca ≠ cb
  · simp [hne] at hab
  · have heq : ca = cb := Decidable.not_not.mp hne
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hab hba
    cases sa <;> cases sb
    · next xs ys =>
      rw [BoundedSet.Valid] at ha hb
      rw [listSubset_eq_true_iff] at hab hba
      have hxy : xs = ys := strictSorted_ext ha.1 hb.1 (fun z => ⟨hab z, hba z⟩)
      rw [hxy]
    · simp at hba
    · simp at hab
    · rfl

theorem setLeq_trans {a b c : BoundedSet}
    (hab : setLeq a b = true) (hbc : setLeq b c = true) : setLeq a c = true := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  cases c with
  | mk cc sc =>
  unfold setLeq at hab hbc ⊢
  by_cases h1 : ca ≠ cb
  · simp [h1] at hab
  · by_cases h2 : cb ≠ cc
    · simp [h2] at hbc
    · have e1 : ca = cb := Decidable.not_not.mp h1
      have e2 : cb = cc := Decidable.not_not.mp h2
      subst e1; subst e2
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hab hbc ⊢
      cases sa <;> cases sb <;> cases sc <;> simp at hab hbc ⊢
      next xs ys zs =>
      rw [listSubset_eq_true_iff] at hab hbc ⊢
      intro z hz
      exact hbc z (hab z hz)

theorem setLeq_bot (a : BoundedSet) : setLeq (setBot a.maxCard) a = true := by
  cases a with
  | mk cap st =>
    cases st <;> simp [setLeq, setBot, listSubset]

theorem setLeq_top (a : BoundedSet) : setLeq a (setTop a.maxCard) = true := by
  simp [setLeq, setTop]

theorem setLeq_top_iff {a : BoundedSet} {cap : Nat} (hcap : a.maxCard = cap) :
    setLeq (setTop cap) a = true ↔ a = setTop cap := by
  cases a with
  | mk ca sa =>
    simp only at hcap
    subst hcap
    cases sa <;> simp [setLeq, setTop]

/-- Upper-bound soundness (left): whenever `join a b = ok ab`, `a ≤ ab`. -/
theorem setJoin_upper_left {a b ab : BoundedSet} (h : setJoin a b = .ok ab) :
    setLeq a ab = true := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold setJoin at h
  by_cases hne : ca ≠ cb
  · simp [hne] at h
  · have heq : ca = cb := Decidable.not_not.mp hne
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
    cases sa <;> cases sb <;> simp at h
    · next xs ys =>
      split at h
      · cases h
        simp only [setLeq, ne_eq, not_true_eq_false, ↓reduceIte, listSubset_eq_true_iff]
        intro z hz
        exact (mem_listUnion xs ys z).mpr (Or.inl hz)
      · cases h
        simp [setLeq, setTop]
    · cases h; simp [setLeq, setTop]
    · cases h; simp [setLeq, setTop]
    · cases h; simp [setLeq, setTop]

/-- Upper-bound soundness (right): whenever `join a b = ok ab`, `b ≤ ab`. -/
theorem setJoin_upper_right {a b ab : BoundedSet}
    (ha : a.Valid) (hb : b.Valid) (h : setJoin a b = .ok ab) :
    setLeq b ab = true := by
  rw [setJoin_comm ha hb] at h
  exact setJoin_upper_left h

/-- Least-upper-bound soundness: if `a ≤ c` and `b ≤ c`, then `join a b ≤ c`. -/
theorem setJoin_lub {a b c ab : BoundedSet}
    (ha : a.Valid) (hb : b.Valid) (hc : c.Valid)
    (hjoin : setJoin a b = .ok ab)
    (hac : setLeq a c = true) (hbc : setLeq b c = true) :
    setLeq ab c = true := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  cases c with
  | mk cc sc =>
  have hcap := setJoin_preserves_maxCard hjoin
  unfold setLeq at hac hbc
  by_cases h1 : ca ≠ cc
  · simp [h1] at hac
  · have e1 : ca = cc := Decidable.not_not.mp h1
    have e2 : cb = cc := by
      simp only at hcap; omega
    subst ca; subst cc
    unfold setJoin at hjoin
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hjoin hac hbc
    cases sc with
    | top =>
      have hab_cap : ab.maxCard = cb := hcap.1
      simp [setLeq, hab_cap]
    | finite zs =>
      cases sa with
      | top => simp at hac
      | finite xs =>
        cases sb with
        | top => simp at hbc
        | finite ys =>
          rw [BoundedSet.Valid] at ha hb hc
          rw [listSubset_eq_true_iff] at hac hbc
          have hsub : ∀ w ∈ listUnion xs ys, w ∈ zs := by
            intro w hw
            cases (mem_listUnion xs ys w).mp hw with
            | inl h => exact hac w h
            | inr h => exact hbc w h
          have hlen : (listUnion xs ys).length ≤ zs.length :=
            strictSorted_length_le_of_subset (listUnion_strictSorted ha.1 hb.1) hc.1 hsub
          have hle_cap : (listUnion xs ys).length ≤ cb := Nat.le_trans hlen hc.2
          simp only [hle_cap, ↓reduceIte, Except.ok.injEq] at hjoin
          subst hjoin
          simp only [setLeq, ne_eq, not_true_eq_false, ↓reduceIte, listSubset_eq_true_iff]
          exact hsub

/-- Order-join consistency: `a ≤ b ↔ join a b = ok b`. -/
theorem setLeq_iff_join_eq {a b : BoundedSet} (ha : a.Valid) (hb : b.Valid) :
    setLeq a b = true ↔ setJoin a b = .ok b := by
  constructor
  · intro hle
    have hcap : a.maxCard = b.maxCard := by
      by_cases h : a.maxCard = b.maxCard
      · exact h
      · rw [setLeq_mismatch h] at hle
        cases hle
    cases hjoin : setJoin a b with
    | error e =>
      have := (setJoin_mismatch_iff a b).mp (by cases e; exact hjoin)
      exact absurd hcap this
    | ok ab =>
      have hab_valid := setJoin_valid ha hb hjoin
      have h1 : setLeq ab b = true := setJoin_lub ha hb hb hjoin hle (setLeq_refl b)
      have h2 : setLeq b ab = true := setJoin_upper_right ha hb hjoin
      have heq : ab = b := setLeq_antisymm hab_valid hb h1 h2
      rw [heq]
  · intro hjoin
    exact setJoin_upper_left hjoin

/-! ### Monotone Height & Finite Ascending-Chain Bound (`BoundedSet`) -/

theorem setRank_le_height {a : BoundedSet} (ha : a.Valid) :
    setRank a ≤ setHeight a := by
  cases a with
  | mk cap st =>
    cases st with
    | top => exact Nat.le_refl _
    | finite xs =>
      rw [BoundedSet.Valid] at ha
      exact Nat.le_succ_of_le ha.2

theorem setRank_mono {a b : BoundedSet}
    (ha : a.Valid) (hb : b.Valid) (hle : setLeq a b = true) :
    setRank a ≤ setRank b := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold setLeq at hle
  by_cases hne : ca ≠ cb
  · simp [hne] at hle
  · have heq : ca = cb := Decidable.not_not.mp hne
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hle
    cases sa <;> cases sb
    · next xs ys =>
      rw [BoundedSet.Valid] at ha hb
      rw [listSubset_eq_true_iff] at hle
      exact strictSorted_length_le_of_subset ha.1 hb.1 hle
    · rw [BoundedSet.Valid] at ha
      exact Nat.le_succ_of_le ha.2
    · simp at hle
    · exact Nat.le_refl _

theorem setRank_strict_mono {a b : BoundedSet}
    (ha : a.Valid) (hb : b.Valid) (hle : setLeq a b = true) (hne : a ≠ b) :
    setRank a < setRank b := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold setLeq at hle
  by_cases hcap : ca ≠ cb
  · simp [hcap] at hle
  · have heq : ca = cb := Decidable.not_not.mp hcap
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hle
    cases sa <;> cases sb
    · next xs ys =>
      rw [BoundedSet.Valid] at ha hb
      rw [listSubset_eq_true_iff] at hle
      have hne_xs : xs ≠ ys := fun h => hne (by rw [h])
      exact strictSorted_length_lt_of_ssubset ha.1 hb.1 hle hne_xs
    · rw [BoundedSet.Valid] at ha
      exact Nat.lt_succ_of_le ha.2
    · simp at hle
    · exact absurd rfl hne

/-- Any strictly ascending chain of valid `BoundedSet`s of length `n` satisfies `n ≤ maxCard + 1`. -/
theorem set_strict_chain_length_le {n : Nat} (chain : Fin (n + 1) → BoundedSet)
    (hvalid : ∀ i, (chain i).Valid)
    (hstep : ∀ (i : Nat) (hi : i < n),
      setLeq (chain ⟨i, Nat.lt_succ_of_lt hi⟩) (chain ⟨i + 1, Nat.succ_lt_succ hi⟩) = true ∧
      chain ⟨i, Nat.lt_succ_of_lt hi⟩ ≠ chain ⟨i + 1, Nat.succ_lt_succ hi⟩) :
    n ≤ setHeight (chain ⟨n, Nat.lt_succ_self n⟩) := by
  suffices h : ∀ (k : Nat) (hk : k ≤ n), k ≤ setRank (chain ⟨k, Nat.lt_succ_of_le hk⟩) by
    exact Nat.le_trans (h n (Nat.le_refl n)) (setRank_le_height (hvalid ⟨n, Nat.lt_succ_self n⟩))
  intro k hk
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt_n : k < n := hk
    have ih' : k ≤ setRank (chain ⟨k, Nat.lt_succ_of_lt hlt_n⟩) := ih (Nat.le_of_lt hlt_n)
    have ⟨hle, hne⟩ := hstep k hlt_n
    have hstrict := setRank_strict_mono (hvalid _) (hvalid _) hle hne
    omega

/-! ### `setInsert` Soundness (`BoundedSet`) -/

theorem setInsert_valid {s : BoundedSet} (hs : s.Valid) (x : Int) :
    (setInsert s x).Valid := by
  cases s with
  | mk cap st =>
    cases st with
    | top => exact setTop_valid cap
    | finite xs =>
      rw [BoundedSet.Valid] at hs
      dsimp only [setInsert]
      split
      · next hle => exact ⟨listInsert_strictSorted hs.1, hle⟩
      · exact setTop_valid cap

theorem setInsert_monotone (s : BoundedSet) (x : Int) :
    setLeq s (setInsert s x) = true := by
  cases s with
  | mk cap st =>
    cases st with
    | top => simp [setInsert, setLeq, setTop]
    | finite xs =>
      dsimp only [setInsert]
      split
      · simp only [setLeq, ne_eq, not_true_eq_false, ↓reduceIte, listSubset_eq_true_iff]
        intro z hz
        exact (mem_listInsert x xs z).mpr (Or.inr hz)
      · simp [setLeq, setTop]

/-! ============================================================================
    Part 3: Strictly Key-Sorted Pointwise-Max Maps (`StrictKeySorted`, `mapMerge`)
    ============================================================================ -/

/-- Strictly ascending key invariant on key-value association lists. -/
inductive StrictKeySorted : List (Int × Int) → Prop where
  | nil : StrictKeySorted []
  | cons {k v : Int} {xs : List (Int × Int)} :
      (∀ p ∈ xs, k < p.1) → StrictKeySorted xs → StrictKeySorted ((k, v) :: xs)

theorem strictKeySorted_tail {p : Int × Int} {xs : List (Int × Int)}
    (h : StrictKeySorted (p :: xs)) : StrictKeySorted xs := by
  cases h with
  | cons _ htail => exact htail

/-- All values in an association list lie within `[lo, hi]`. -/
def ValuesInRange (lo hi : Int) (xs : List (Int × Int)) : Prop :=
  ∀ p ∈ xs, lo ≤ p.2 ∧ p.2 ≤ hi

/-- Key lookup in an association list. -/
def mapLookup (k : Int) : List (Int × Int) → Option Int
  | [] => none
  | (k', v') :: xs => if k == k' then some v' else mapLookup k xs

theorem mapLookup_eq_none_of_lt {k : Int} {xs : List (Int × Int)}
    (hlt : ∀ p ∈ xs, k < p.1) : mapLookup k xs = none := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk k' v' =>
      have hk : k < k' := hlt (k', v') List.mem_cons_self
      have hne : (k == k') = false := by
        simp only [beq_eq_false_iff_ne]
        omega
      simp only [mapLookup, hne]
      exact ih (fun q hq => hlt q (List.mem_cons_of_mem _ hq))

theorem mapLookup_eq_some_iff {k v : Int} :
    ∀ {xs : List (Int × Int)}, StrictKeySorted xs → (mapLookup k xs = some v ↔ (k, v) ∈ xs)
  | [], _ => by simp [mapLookup]
  | (k', v') :: xs, hxs => by
    cases hxs with
    | cons hlt hxs' =>
      unfold mapLookup
      by_cases hk : k = k'
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, List.mem_cons, Prod.mk.injEq,
          true_and]
        constructor
        · intro hv; exact Or.inl hv.symm
        · intro h
          cases h with
          | inl hv => exact hv.symm
          | inr hmem =>
            have := hlt (k, v) hmem
            omega
      · have hbeq : (k == k') = false := beq_false_of_ne hk
        simp only [hbeq, List.mem_cons, Prod.mk.injEq, hk, false_and, false_or]
        exact mapLookup_eq_some_iff hxs'

/-- Extensionality: two strictly key-sorted maps with identical lookups are equal. -/
theorem strictKeySorted_ext :
    ∀ {xs ys : List (Int × Int)},
      StrictKeySorted xs → StrictKeySorted ys →
      (∀ k, mapLookup k xs = mapLookup k ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], (k, v) :: ys, _, _, heq => by
    have h := heq k
    simp [mapLookup] at h
  | (k, v) :: xs, [], _, _, heq => by
    have h := heq k
    simp [mapLookup] at h
  | (kx, vx) :: xs, (ky, vy) :: ys, hxs, hys, heq => by
    cases hxs with
    | cons hltx hxs' =>
      cases hys with
      | cons hlty hys' =>
        have hkx : mapLookup kx ((kx, vx) :: xs) = some vx := by simp [mapLookup]
        have hky : mapLookup ky ((ky, vy) :: ys) = some vy := by simp [mapLookup]
        have hkx_in : (kx, vx) ∈ (ky, vy) :: ys :=
          (mapLookup_eq_some_iff (StrictKeySorted.cons hlty hys')).mp ((heq kx).symm.trans hkx)
        have hky_in : (ky, vy) ∈ (kx, vx) :: xs :=
          (mapLookup_eq_some_iff (StrictKeySorted.cons hltx hxs')).mp ((heq ky).trans hky)
        have hkeq : kx = ky := by
          cases List.mem_cons.mp hkx_in with
          | inl h => exact (Prod.mk.inj h).1
          | inr h =>
            have h1 : ky < kx := hlty (kx, vx) h
            cases List.mem_cons.mp hky_in with
            | inl h2 => exact (Prod.mk.inj h2).1.symm
            | inr h2 =>
              have h3 : kx < ky := hltx (ky, vy) h2
              omega
        subst hkeq
        have hveq : vx = vy := by
          have h := heq kx
          simp [mapLookup] at h
          exact h
        subst hveq
        have htail : xs = ys := strictKeySorted_ext hxs' hys' (fun k => by
          by_cases hk : k = kx
          · subst hk
            rw [mapLookup_eq_none_of_lt hltx, mapLookup_eq_none_of_lt hlty]
          · have h := heq k
            have hbeq : (k == kx) = false := beq_false_of_ne hk
            simpa [mapLookup, hbeq] using h)
        rw [htail]

/-- Pointwise `max` on optional integer values. -/
def optMax : Option Int → Option Int → Option Int
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

theorem optMax_comm (x y : Option Int) : optMax x y = optMax y x := by
  cases x <;> cases y <;> simp [optMax, Int.max_comm]

theorem optMax_assoc (x y z : Option Int) :
    optMax (optMax x y) z = optMax x (optMax y z) := by
  cases x <;> cases y <;> cases z <;> simp [optMax, Int.max_assoc]

theorem optMax_idem (x : Option Int) : optMax x x = x := by
  cases x <;> simp [optMax]

/-- Structurally recursive sorted key-insert with pointwise `max` merge on collision. -/
def mapInsert (k v : Int) : List (Int × Int) → List (Int × Int)
  | [] => [(k, v)]
  | (k', v') :: xs =>
    if k < k' then (k, v) :: (k', v') :: xs
    else if k' < k then (k', v') :: mapInsert k v xs
    else (k', max v v') :: xs

theorem mem_mapInsert_key (k v : Int) :
    ∀ (xs : List (Int × Int)) (p : Int × Int),
      p ∈ mapInsert k v xs → p.1 = k ∨ ∃ v0, (p.1, v0) ∈ xs
  | [], (pk, pv), hp => by
    simp [mapInsert] at hp
    exact Or.inl hp.1
  | (k', v') :: xs, (pk, pv), hp => by
    unfold mapInsert at hp
    split at hp
    · cases List.mem_cons.mp hp with
      | inl h => cases h; exact Or.inl rfl
      | inr h => exact Or.inr ⟨pv, h⟩
    · split at hp
      · cases List.mem_cons.mp hp with
        | inl h => cases h; exact Or.inr ⟨v', List.mem_cons_self⟩
        | inr h =>
          cases mem_mapInsert_key k v xs (pk, pv) h with
          | inl hk => exact Or.inl hk
          | inr h1 => exact Or.inr ⟨h1.choose, List.mem_cons_of_mem _ h1.choose_spec⟩
      · cases List.mem_cons.mp hp with
        | inl h => cases h; exact Or.inr ⟨v', List.mem_cons_self⟩
        | inr h => exact Or.inr ⟨pv, List.mem_cons_of_mem _ h⟩

theorem mapInsert_strictKeySorted {k v : Int} :
    ∀ {xs : List (Int × Int)}, StrictKeySorted xs → StrictKeySorted (mapInsert k v xs)
  | [], _ => StrictKeySorted.cons (fun _ h => by cases h) StrictKeySorted.nil
  | (k', v') :: xs, hxs => by
    cases hxs with
    | cons hlt hxs' =>
      unfold mapInsert
      split
      · next hk =>
        refine StrictKeySorted.cons ?_ (StrictKeySorted.cons hlt hxs')
        intro p hp
        cases List.mem_cons.mp hp with
        | inl h => subst h; exact hk
        | inr h => have := hlt p h; omega
      · split
        · next hge1 hk' =>
          refine StrictKeySorted.cons ?_ (mapInsert_strictKeySorted hxs')
          intro p hp
          cases mem_mapInsert_key k v xs p hp with
          | inl hpk => omega
          | inr h1 => exact hlt (p.1, h1.choose) h1.choose_spec
        · exact StrictKeySorted.cons hlt hxs'

theorem mapInsert_valuesInRange {lo hi k v : Int} (hv : lo ≤ v ∧ v ≤ hi) :
    ∀ {xs : List (Int × Int)}, ValuesInRange lo hi xs → ValuesInRange lo hi (mapInsert k v xs)
  | [], _ => by
    intro p hp
    simp [mapInsert] at hp
    subst hp; exact hv
  | (k', v') :: xs, hxs => by
    have hv' : lo ≤ v' ∧ v' ≤ hi := hxs (k', v') List.mem_cons_self
    have hxs' : ValuesInRange lo hi xs := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
    unfold mapInsert
    split
    · intro p hp
      cases List.mem_cons.mp hp with
      | inl h => subst h; exact hv
      | inr h => exact hxs p h
    · split
      · intro p hp
        cases List.mem_cons.mp hp with
        | inl h => subst h; exact hv'
        | inr h => exact mapInsert_valuesInRange hv hxs' p h
      · intro p hp
        cases List.mem_cons.mp hp with
        | inl h => subst h; exact ⟨by omega, by omega⟩
        | inr h => exact hxs' p h

theorem mapLookup_mapInsert (k v : Int) :
    ∀ {xs : List (Int × Int)}, StrictKeySorted xs →
      ∀ q, mapLookup q (mapInsert k v xs) =
        optMax (if q == k then some v else none) (mapLookup q xs)
  | [], _, q => by
    unfold mapInsert mapLookup
    by_cases hqk : q = k
    · subst hqk; simp [optMax]
    · have hbeq : (q == k) = false := beq_false_of_ne hqk
      simp [mapLookup, hbeq, optMax]
  | (k', v') :: xs, hxs, q => by
    cases hxs with
    | cons hlt hxs' =>
      unfold mapInsert
      split
      · next hk =>
        by_cases hqk : q = k
        · subst hqk
          have hnone : mapLookup q ((k', v') :: xs) = none :=
            mapLookup_eq_none_of_lt (fun p hp => by
              cases List.mem_cons.mp hp with
              | inl h => subst h; exact hk
              | inr h => have := hlt p h; omega)
          rw [hnone]
          simp [mapLookup, optMax]
        · have hbeq : (q == k) = false := beq_false_of_ne hqk
          simp [mapLookup, hbeq, optMax]
      · split
        · next hge1 hk' =>
          by_cases hqk' : q = k'
          · subst hqk'
            have hbeq : (q == k) = false := beq_false_of_ne (by omega)
            simp [mapLookup, hbeq, optMax]
          · have hbeq' : (q == k') = false := beq_false_of_ne hqk'
            simp only [mapLookup, hbeq']
            exact mapLookup_mapInsert k v hxs' q
        · next hge1 hge2 =>
          have hkeq : k = k' := by omega
          subst hkeq
          by_cases hqk : q = k
          · subst hqk
            simp [mapLookup, optMax]
          · have hbeq : (q == k) = false := beq_false_of_ne hqk
            simp [mapLookup, hbeq, optMax]

/-- Structurally recursive sorted key-union with pointwise `max` merge on shared keys. -/
def mapMerge : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], ys => ys
  | (k, v) :: xs, ys => mapInsert k v (mapMerge xs ys)

theorem mapMerge_nil_left (ys : List (Int × Int)) : mapMerge [] ys = ys := rfl

theorem mapMerge_strictKeySorted :
    ∀ {xs ys : List (Int × Int)},
      StrictKeySorted xs → StrictKeySorted ys → StrictKeySorted (mapMerge xs ys)
  | [], _, _, hys => hys
  | _ :: _, _, hxs, hys =>
    mapInsert_strictKeySorted (mapMerge_strictKeySorted (strictKeySorted_tail hxs) hys)

theorem mapMerge_valuesInRange {lo hi : Int} :
    ∀ {xs ys : List (Int × Int)},
      ValuesInRange lo hi xs → ValuesInRange lo hi ys →
      ValuesInRange lo hi (mapMerge xs ys)
  | [], _, _, hys => hys
  | (k, v) :: _, _, hxs, hys =>
    mapInsert_valuesInRange
      (hxs (k, v) List.mem_cons_self)
      (mapMerge_valuesInRange (fun p hp => hxs p (List.mem_cons_of_mem _ hp)) hys)

/-- Pointwise lookup characterization of `mapMerge`. -/
theorem mapLookup_mapMerge :
    ∀ {xs ys : List (Int × Int)},
      StrictKeySorted xs → StrictKeySorted ys →
      ∀ k, mapLookup k (mapMerge xs ys) = optMax (mapLookup k xs) (mapLookup k ys)
  | [], ys, _, _, k => by simp [mapMerge, mapLookup, optMax]
  | (k1, v1) :: xs, ys, hxs, hys, k => by
    cases hxs with
    | cons hlt hxs' =>
      have hms : StrictKeySorted (mapMerge xs ys) := mapMerge_strictKeySorted hxs' hys
      rw [mapMerge, mapLookup_mapInsert k1 v1 hms k, mapLookup_mapMerge hxs' hys k]
      have hlook : mapLookup k ((k1, v1) :: xs) = if k == k1 then some v1 else mapLookup k xs := rfl
      rw [hlook]
      by_cases hk : k = k1
      · subst hk
        have hnone : mapLookup k xs = none := mapLookup_eq_none_of_lt hlt
        rw [hnone]
        simp [optMax]
      · have hbeq : (k == k1) = false := beq_false_of_ne hk
        simp [hbeq, optMax]

theorem mapMerge_comm {xs ys : List (Int × Int)}
    (hx : StrictKeySorted xs) (hy : StrictKeySorted ys) :
    mapMerge xs ys = mapMerge ys xs := by
  apply strictKeySorted_ext (mapMerge_strictKeySorted hx hy) (mapMerge_strictKeySorted hy hx)
  intro k
  rw [mapLookup_mapMerge hx hy, mapLookup_mapMerge hy hx, optMax_comm]

theorem mapMerge_assoc {xs ys zs : List (Int × Int)}
    (hx : StrictKeySorted xs) (hy : StrictKeySorted ys) (hz : StrictKeySorted zs) :
    mapMerge (mapMerge xs ys) zs = mapMerge xs (mapMerge ys zs) := by
  apply strictKeySorted_ext
    (mapMerge_strictKeySorted (mapMerge_strictKeySorted hx hy) hz)
    (mapMerge_strictKeySorted hx (mapMerge_strictKeySorted hy hz))
  intro k
  rw [mapLookup_mapMerge (mapMerge_strictKeySorted hx hy) hz,
      mapLookup_mapMerge hx hy,
      mapLookup_mapMerge hx (mapMerge_strictKeySorted hy hz),
      mapLookup_mapMerge hy hz,
      optMax_assoc]

theorem mapMerge_idem {xs : List (Int × Int)} (hx : StrictKeySorted xs) :
    mapMerge xs xs = xs := by
  apply strictKeySorted_ext (mapMerge_strictKeySorted hx hx) hx
  intro k
  rw [mapLookup_mapMerge hx hx, optMax_idem]

/-- Pointwise order on optional integer values (`none ≤ anything`, `some a ≤ some b ↔ a ≤ b`). -/
def optLeq : Option Int → Option Int → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (a ≤ b)

/-- Executable partial order on finite map entry lists. -/
def mapEntriesLeq (xs ys : List (Int × Int)) : Bool :=
  xs.all fun p =>
    match mapLookup p.1 ys with
    | none => false
    | some v' => decide (p.2 ≤ v')

theorem mapEntriesLeq_iff {xs ys : List (Int × Int)}
    (hxs : StrictKeySorted xs) :
    mapEntriesLeq xs ys = true ↔ ∀ k, optLeq (mapLookup k xs) (mapLookup k ys) = true := by
  constructor
  · intro h k
    simp only [mapEntriesLeq, List.all_eq_true] at h
    cases hlook : mapLookup k xs with
    | none => rfl
    | some v =>
      have hmem : (k, v) ∈ xs := (mapLookup_eq_some_iff hxs).mp hlook
      have hp := h (k, v) hmem
      cases hlook_y : mapLookup k ys with
      | none => simp [hlook_y] at hp
      | some v' =>
        simp only [hlook_y, optLeq] at hp ⊢
        exact hp
  · intro h
    simp only [mapEntriesLeq, List.all_eq_true]
    intro p hp
    have hlook : mapLookup p.1 xs = some p.2 := (mapLookup_eq_some_iff hxs).mpr hp
    have hk := h p.1
    rw [hlook] at hk
    cases hlook_y : mapLookup p.1 ys with
    | none => simp [hlook_y, optLeq] at hk
    | some v' =>
      simp only [hlook_y, optLeq] at hk ⊢
      exact hk

/-- Length monotonicity for `mapEntriesLeq`: `xs ≤ ys → xs.length ≤ ys.length`. -/
theorem mapEntriesLeq_length_le :
    ∀ {ys xs : List (Int × Int)},
      StrictKeySorted xs → StrictKeySorted ys →
      mapEntriesLeq xs ys = true → xs.length ≤ ys.length
  | [], [], _, _, _ => Nat.le_refl 0
  | [], (k, v) :: xs, _, _, hle => by
    simp [mapEntriesLeq, mapLookup] at hle
  | (ky, vy) :: ys, [], _, _, _ => Nat.zero_le _
  | (ky, vy) :: ys, (kx, vx) :: xs, hxs, hys, hle => by
    cases hxs with
    | cons hltx hxs' =>
      cases hys with
      | cons hlty hys' =>
        have hforall := (mapEntriesLeq_iff (StrictKeySorted.cons hltx hxs')).mp hle
        have hkx_opt := hforall kx
        simp only [mapLookup, beq_self_eq_true, ↓reduceIte] at hkx_opt
        by_cases hkeq : kx = ky
        · subst hkeq
          have hle' : mapEntriesLeq xs ys = true :=
            (mapEntriesLeq_iff hxs').mpr (fun k => by
              cases hlk : mapLookup k xs with
              | none => rfl
              | some v =>
                have hmem : (k, v) ∈ xs := (mapLookup_eq_some_iff hxs').mp hlk
                have hgt : kx < k := hltx (k, v) hmem
                have hbeq : (k == kx) = false := beq_false_of_ne (by omega)
                have hk := hforall k
                simpa [mapLookup, hbeq, hlk] using hk)
          exact Nat.succ_le_succ (mapEntriesLeq_length_le hxs' hys' hle')
        · have hbeq : (kx == ky) = false := beq_false_of_ne hkeq
          rw [hbeq] at hkx_opt
          cases hlk_y : mapLookup kx ys with
          | none => simp [hlk_y, optLeq] at hkx_opt
          | some vy' =>
            have hmem_y : (kx, vy') ∈ ys := (mapLookup_eq_some_iff hys').mp hlk_y
            have hyx : ky < kx := hlty (kx, vy') hmem_y
            have hle' : mapEntriesLeq ((kx, vx) :: xs) ys = true :=
              (mapEntriesLeq_iff (StrictKeySorted.cons hltx hxs')).mpr (fun k => by
                cases hlk : mapLookup k ((kx, vx) :: xs) with
                | none => rfl
                | some v =>
                  have hmem : (k, v) ∈ (kx, vx) :: xs :=
                    (mapLookup_eq_some_iff (StrictKeySorted.cons hltx hxs')).mp hlk
                  have hgt : ky < k := by
                    cases List.mem_cons.mp hmem with
                    | inl h => have : k = kx := (Prod.mk.inj h).1; omega
                    | inr h => have := hltx (k, v) h; omega
                  have hbeq_k : (k == ky) = false := beq_false_of_ne (by omega)
                  have hk := hforall k
                  rw [hlk] at hk
                  have hy_eq : mapLookup k ((ky, vy) :: ys) = mapLookup k ys := by
                    simp [mapLookup, hbeq_k]
                  rw [hy_eq] at hk
                  exact hk)
            exact Nat.le_succ_of_le
              (mapEntriesLeq_length_le (StrictKeySorted.cons hltx hxs') hys' hle')

theorem mapEntriesLeq_merge_left {xs ys : List (Int × Int)}
    (hxs : StrictKeySorted xs) (hys : StrictKeySorted ys) :
    mapEntriesLeq xs (mapMerge xs ys) = true := by
  rw [mapEntriesLeq_iff hxs]
  intro k
  rw [mapLookup_mapMerge hxs hys k]
  cases mapLookup k xs <;> cases mapLookup k ys <;> simp [optMax, optLeq]
  omega

theorem mapEntriesLeq_merge_right {xs ys : List (Int × Int)}
    (hxs : StrictKeySorted xs) (hys : StrictKeySorted ys) :
    mapEntriesLeq ys (mapMerge xs ys) = true := by
  rw [mapMerge_comm hxs hys]
  exact mapEntriesLeq_merge_left hys hxs

theorem mapMerge_length_ge_left {xs ys : List (Int × Int)}
    (hxs : StrictKeySorted xs) (hys : StrictKeySorted ys) :
    xs.length ≤ (mapMerge xs ys).length :=
  mapEntriesLeq_length_le hxs (mapMerge_strictKeySorted hxs hys) (mapEntriesLeq_merge_left hxs hys)

theorem mapMerge_length_ge_right {xs ys : List (Int × Int)}
    (hxs : StrictKeySorted xs) (hys : StrictKeySorted ys) :
    ys.length ≤ (mapMerge xs ys).length :=
  mapEntriesLeq_length_le hys (mapMerge_strictKeySorted hxs hys) (mapEntriesLeq_merge_right hxs hys)

/-! ### Monotone Rank on Finite Map Entries -/

/-- Rank contribution of a single entry `(k, v)` relative to `lo`: `(v - lo).toNat + 1 ≥ 1`. -/
def entryRank (lo : Int) (p : Int × Int) : Nat :=
  (p.2 - lo).toNat + 1

/-- Total rank of a finite entry list relative to `lo`. -/
def entriesRank (lo : Int) : List (Int × Int) → Nat
  | [] => 0
  | p :: ps => entryRank lo p + entriesRank lo ps

theorem entriesRank_le_mul {lo hi : Int} (hlo : lo ≤ hi) :
    ∀ {xs : List (Int × Int)}, ValuesInRange lo hi xs →
      entriesRank lo xs ≤ xs.length * ((hi - lo).toNat + 1)
  | [], _ => by simp [entriesRank]
  | p :: ps, hvr => by
    have hp := hvr p List.mem_cons_self
    have hps : ValuesInRange lo hi ps := fun q hq => hvr q (List.mem_cons_of_mem _ hq)
    have ih := entriesRank_le_mul hlo hps
    have h1 : entryRank lo p ≤ (hi - lo).toNat + 1 := by
      unfold entryRank
      omega
    simp only [entriesRank, List.length_cons, Nat.succ_mul]
    omega

/-- Monotonicity and strict monotonicity of `entriesRank` under `mapEntriesLeq`. -/
theorem entriesRank_mono_and_strict {lo hi : Int} :
    ∀ {ys xs : List (Int × Int)},
      StrictKeySorted xs → StrictKeySorted ys →
      ValuesInRange lo hi xs → ValuesInRange lo hi ys →
      mapEntriesLeq xs ys = true →
      entriesRank lo xs ≤ entriesRank lo ys ∧
      (xs ≠ ys → entriesRank lo xs < entriesRank lo ys)
  | [], [], _, _, _, _, _ => ⟨Nat.le_refl 0, fun h => absurd rfl h⟩
  | [], (k, v) :: xs, _, _, _, _, hle => by
    simp [mapEntriesLeq, mapLookup] at hle
  | (ky, vy) :: ys, [], _, _, _, _, _ => by
    refine ⟨Nat.zero_le _, fun _ => ?_⟩
    simp only [entriesRank, entryRank]
    omega
  | (ky, vy) :: ys, (kx, vx) :: xs, hxs, hys, hvrx, hvry, hle => by
    cases hxs with
    | cons hltx hxs' =>
      cases hys with
      | cons hlty hys' =>
        have hvx : lo ≤ vx ∧ vx ≤ hi := hvrx (kx, vx) List.mem_cons_self
        have hvy : lo ≤ vy ∧ vy ≤ hi := hvry (ky, vy) List.mem_cons_self
        have hvrx' : ValuesInRange lo hi xs := fun q hq => hvrx q (List.mem_cons_of_mem _ hq)
        have hvry' : ValuesInRange lo hi ys := fun q hq => hvry q (List.mem_cons_of_mem _ hq)
        have hforall := (mapEntriesLeq_iff (StrictKeySorted.cons hltx hxs')).mp hle
        have hkx_opt := hforall kx
        simp only [mapLookup, beq_self_eq_true, ↓reduceIte] at hkx_opt
        by_cases hkeq : kx = ky
        · subst hkeq
          simp only [beq_self_eq_true, ↓reduceIte, optLeq, decide_eq_true_eq] at hkx_opt
          have hle' : mapEntriesLeq xs ys = true :=
            (mapEntriesLeq_iff hxs').mpr (fun k => by
              cases hlk : mapLookup k xs with
              | none => rfl
              | some v =>
                have hmem : (k, v) ∈ xs := (mapLookup_eq_some_iff hxs').mp hlk
                have hgt : kx < k := hltx (k, v) hmem
                have hbeq : (k == kx) = false := beq_false_of_ne (by omega)
                have hk := hforall k
                simpa [mapLookup, hbeq, hlk] using hk)
          have ⟨ih_le, ih_lt⟩ := entriesRank_mono_and_strict hxs' hys' hvrx' hvry' hle'
          have h_er_le : entryRank lo (kx, vx) ≤ entryRank lo (kx, vy) := by
            unfold entryRank; omega
          refine ⟨by simp only [entriesRank]; omega, fun hne => ?_⟩
          by_cases hveq : vx = vy
          · subst hveq
            have hne' : xs ≠ ys := fun h => hne (by rw [h])
            have hlt_tail := ih_lt hne'
            simp only [entriesRank]
            omega
          · have h_er_lt : entryRank lo (kx, vx) < entryRank lo (kx, vy) := by
              unfold entryRank; omega
            simp only [entriesRank]
            omega
        · have hbeq : (kx == ky) = false := beq_false_of_ne hkeq
          rw [hbeq] at hkx_opt
          cases hlk_y : mapLookup kx ys with
          | none => simp [hlk_y, optLeq] at hkx_opt
          | some vy' =>
            have hmem_y : (kx, vy') ∈ ys := (mapLookup_eq_some_iff hys').mp hlk_y
            have hyx : ky < kx := hlty (kx, vy') hmem_y
            have hle' : mapEntriesLeq ((kx, vx) :: xs) ys = true :=
              (mapEntriesLeq_iff (StrictKeySorted.cons hltx hxs')).mpr (fun k => by
                cases hlk : mapLookup k ((kx, vx) :: xs) with
                | none => rfl
                | some v =>
                  have hmem : (k, v) ∈ (kx, vx) :: xs :=
                    (mapLookup_eq_some_iff (StrictKeySorted.cons hltx hxs')).mp hlk
                  have hgt : ky < k := by
                    cases List.mem_cons.mp hmem with
                    | inl h => have : k = kx := (Prod.mk.inj h).1; omega
                    | inr h => have := hltx (k, v) h; omega
                  have hbeq_k : (k == ky) = false := beq_false_of_ne (by omega)
                  have hk := hforall k
                  rw [hlk] at hk
                  have hy_eq : mapLookup k ((ky, vy) :: ys) = mapLookup k ys := by
                    simp [mapLookup, hbeq_k]
                  rw [hy_eq] at hk
                  exact hk)
            have ⟨ih_le, _⟩ := entriesRank_mono_and_strict
              (StrictKeySorted.cons hltx hxs') hys' hvrx hvry' hle'
            have hpos : 0 < entryRank lo (ky, vy) := by unfold entryRank; omega
            have hstep : entriesRank lo ((kx, vx) :: xs) <
                entryRank lo (ky, vy) + entriesRank lo ys := by omega
            exact ⟨Nat.le_of_lt hstep, fun _ => hstep⟩

/-! ============================================================================
    Part 4: Bounded Map Join-Semilattice with Pointwise `max` & Overflow `#top` (`BoundedMap`)
    ============================================================================ -/

/-- Carrier parameters for `BoundedMap` (matching `MapUnionLattice` in `calm_lattices.zed`). -/
structure MapCarrier where
  maxKeys : Nat
  minVal : Int
  maxVal : Int
  deriving DecidableEq, Repr

/-- Valid carrier requires `minVal ≤ maxVal`. -/
def MapCarrier.Valid (c : MapCarrier) : Prop :=
  c.minVal ≤ c.maxVal

/-- State of a bounded map lattice element: finite sorted key-value list or explicit overflow `#top`. -/
inductive MapState where
  | finite (entries : List (Int × Int))
  | top
  deriving DecidableEq, Repr

/-- Bounded map lattice value carrying its carrier parameters `(maxKeys, minVal, maxVal)`. -/
structure BoundedMap where
  carrier : MapCarrier
  state : MapState
  deriving DecidableEq, Repr

/-- Well-formedness invariant for `BoundedMap`. -/
def BoundedMap.Valid (m : BoundedMap) : Prop :=
  m.carrier.Valid ∧
  match m.state with
  | .finite entries =>
      StrictKeySorted entries ∧
      ValuesInRange m.carrier.minVal m.carrier.maxVal entries ∧
      entries.length ≤ m.carrier.maxKeys
  | .top => True

/-- Bottom element of `BoundedMap` for carrier `c`. -/
def mapBot (c : MapCarrier) : BoundedMap :=
  { carrier := c, state := .finite [] }

/-- Explicit overflow `#top` element of `BoundedMap` for carrier `c`. -/
def mapTop (c : MapCarrier) : BoundedMap :=
  { carrier := c, state := .top }

theorem mapBot_valid {c : MapCarrier} (hc : c.Valid) : (mapBot c).Valid :=
  ⟨hc, StrictKeySorted.nil, (fun _ h => by cases h), Nat.zero_le c.maxKeys⟩

theorem mapTop_valid {c : MapCarrier} (hc : c.Valid) : (mapTop c).Valid :=
  ⟨hc, trivial⟩

/-- Clamping helper matching `clamp_int` in `calm_lattices.zed`. -/
def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

theorem clampInt_in_range {x lo hi : Int} (h : lo ≤ hi) :
    lo ≤ clampInt x lo hi ∧ clampInt x lo hi ≤ hi := by
  unfold clampInt
  split
  · exact ⟨Int.le_refl lo, h⟩
  · split
    · exact ⟨h, Int.le_refl hi⟩
    · omega

/-- Symmetric join on `BoundedMap` with pointwise `max`, overflow `#top`, and mismatch rejection. -/
def mapJoin (a b : BoundedMap) : Except LatticeErr BoundedMap :=
  if a.carrier ≠ b.carrier then
    .error .latticeMismatch
  else
    match a.state, b.state with
    | .top, _ => .ok (mapTop a.carrier)
    | _, .top => .ok (mapTop a.carrier)
    | .finite xs, .finite ys =>
      let m := mapMerge xs ys
      if m.length ≤ a.carrier.maxKeys then
        .ok { carrier := a.carrier, state := .finite m }
      else
        .ok (mapTop a.carrier)

/-- Partial-order check (`a ≤ b`) on `BoundedMap`; rejects mismatched carriers with `false`. -/
def mapLeq (a b : BoundedMap) : Bool :=
  if a.carrier ≠ b.carrier then
    false
  else
    match a.state, b.state with
    | _, .top => true
    | .top, .finite _ => false
    | .finite xs, .finite ys => mapEntriesLeq xs ys

/-- Finite-height bound (`maxKeys * (range + 1) + 1`, matching `map_union_height`). -/
def mapHeight (c : MapCarrier) : Nat :=
  c.maxKeys * ((c.maxVal - c.minVal).toNat + 1) + 1

/-- Monotone height rank of a `BoundedMap` element in `[0, mapHeight m.carrier]`. -/
def mapRank (m : BoundedMap) : Nat :=
  match m.state with
  | .finite entries => entriesRank m.carrier.minVal entries
  | .top => mapHeight m.carrier

/-- Monotone key-value put with clamping and overflow-to-`#top` past `maxKeys`. -/
def mapPut (m : BoundedMap) (k v : Int) : BoundedMap :=
  match m.state with
  | .top => mapTop m.carrier
  | .finite xs =>
    let cv := clampInt v m.carrier.minVal m.carrier.maxVal
    let merged := mapInsert k cv xs
    if merged.length ≤ m.carrier.maxKeys then
      { carrier := m.carrier, state := .finite merged }
    else
      mapTop m.carrier

/-! ### Carrier-Parameter Mismatch Rejection & Preservation (`BoundedMap`) -/

theorem mapJoin_mismatch {a b : BoundedMap} (h : a.carrier ≠ b.carrier) :
    mapJoin a b = .error .latticeMismatch := by
  simp [mapJoin, h]

theorem mapLeq_mismatch {a b : BoundedMap} (h : a.carrier ≠ b.carrier) :
    mapLeq a b = false := by
  simp [mapLeq, h]

theorem mapJoin_mismatch_iff (a b : BoundedMap) :
    mapJoin a b = .error .latticeMismatch ↔ a.carrier ≠ b.carrier := by
  unfold mapJoin
  by_cases h : a.carrier ≠ b.carrier
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    cases a.state <;> cases b.state
    · dsimp only
      split <;> simp
    · simp
    · simp
    · simp

theorem mapJoin_preserves_carrier {a b c : BoundedMap} (h : mapJoin a b = .ok c) :
    c.carrier = a.carrier ∧ c.carrier = b.carrier := by
  unfold mapJoin at h
  by_cases hne : a.carrier ≠ b.carrier
  · simp [hne] at h
  · have heq : a.carrier = b.carrier := Decidable.not_not.mp hne
    simp only [hne, ↓reduceIte] at h
    cases ha : a.state <;> cases hb : b.state <;> simp [ha, hb] at h
    · split at h
      · cases h; exact ⟨rfl, heq⟩
      · cases h; exact ⟨rfl, heq⟩
    · cases h; exact ⟨rfl, heq⟩
    · cases h; exact ⟨rfl, heq⟩
    · cases h; exact ⟨rfl, heq⟩

theorem mapJoin_valid {a b c : BoundedMap}
    (ha : a.Valid) (hb : b.Valid) (h : mapJoin a b = .ok c) : c.Valid := by
  unfold mapJoin at h
  by_cases hne : a.carrier ≠ b.carrier
  · simp [hne] at h
  · have heq : a.carrier = b.carrier := Decidable.not_not.mp hne
    simp only [hne, ↓reduceIte] at h
    cases ha_s : a.state <;> cases hb_s : b.state <;> simp [ha_s, hb_s] at h
    · next xs ys =>
      rcases ha with ⟨hca, ha'⟩
      rcases hb with ⟨hcb, hb'⟩
      rw [ha_s] at ha'
      rw [hb_s, ← heq] at hb'
      split at h
      · next hle =>
        cases h
        exact ⟨hca, mapMerge_strictKeySorted ha'.1 hb'.1,
          mapMerge_valuesInRange ha'.2.1 hb'.2.1, hle⟩
      · cases h
        exact mapTop_valid hca
    · cases h; exact mapTop_valid ha.1
    · cases h; exact mapTop_valid ha.1
    · cases h; exact mapTop_valid ha.1

/-! ### Join-Semilattice Algebraic Laws (`BoundedMap`) -/

theorem mapJoin_comm {a b : BoundedMap} (ha : a.Valid) (hb : b.Valid) :
    mapJoin a b = mapJoin b a := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold mapJoin
  by_cases hne : ca ≠ cb
  · have hne' : cb ≠ ca := Ne.symm hne
    simp [hne, hne']
  · have heq : ca = cb := Decidable.not_not.mp hne
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases sa <;> cases sb
    · next xs ys =>
      rcases ha with ⟨_, ha'⟩
      rcases hb with ⟨_, hb'⟩
      dsimp only at ha' hb' ⊢
      rw [mapMerge_comm ha'.1 hb'.1]
    · rfl
    · rfl
    · rfl

theorem mapJoin_idem {a : BoundedMap} (ha : a.Valid) :
    mapJoin a a = .ok a := by
  cases a with
  | mk c st =>
    unfold mapJoin
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases st with
    | top => rfl
    | finite xs =>
      rcases ha with ⟨_, ha'⟩
      simp only [mapMerge_idem ha'.1, ha'.2.2, ↓reduceIte]

theorem mapJoin_bot_left {a : BoundedMap} (ha : a.Valid) :
    mapJoin (mapBot a.carrier) a = .ok a := by
  cases a with
  | mk c st =>
    unfold mapJoin mapBot
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases st with
    | top => rfl
    | finite xs =>
      rcases ha with ⟨_, ha'⟩
      simp only [mapMerge_nil_left, ha'.2.2, ↓reduceIte]

theorem mapJoin_bot_right {a : BoundedMap} (ha : a.Valid) :
    mapJoin a (mapBot a.carrier) = .ok a := by
  rw [mapJoin_comm ha (mapBot_valid ha.1)]
  exact mapJoin_bot_left ha

theorem mapJoin_top_left (a : BoundedMap) :
    mapJoin (mapTop a.carrier) a = .ok (mapTop a.carrier) := by
  simp [mapJoin, mapTop]

theorem mapJoin_top_right (a : BoundedMap) :
    mapJoin a (mapTop a.carrier) = .ok (mapTop a.carrier) := by
  cases a with
  | mk c st =>
    cases st <;> simp [mapJoin, mapTop]

theorem mapJoin_assoc {a b c : BoundedMap}
    (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) :
    (mapJoin a b >>= fun ab => mapJoin ab c) =
    (mapJoin b c >>= fun bc => mapJoin a bc) := by
  by_cases hab : a.carrier ≠ b.carrier
  · rw [mapJoin_mismatch hab]
    by_cases hbc : b.carrier ≠ c.carrier
    · rw [mapJoin_mismatch hbc]; rfl
    · have hbc_eq : b.carrier = c.carrier := Decidable.not_not.mp hbc
      cases hres : mapJoin b c with
      | error e =>
        have := (mapJoin_mismatch_iff b c).mp (by cases e; exact hres)
        exact absurd hbc_eq this
      | ok bc =>
        have hbc_car := (mapJoin_preserves_carrier hres).1
        have hac : a.carrier ≠ bc.carrier := by rw [hbc_car]; exact hab
        change Except.error LatticeErr.latticeMismatch = mapJoin a bc
        rw [mapJoin_mismatch hac]
  · have hab_eq : a.carrier = b.carrier := Decidable.not_not.mp hab
    by_cases hbc : b.carrier ≠ c.carrier
    · rw [mapJoin_mismatch hbc]
      cases hres : mapJoin a b with
      | error e =>
        have := (mapJoin_mismatch_iff a b).mp (by cases e; exact hres)
        exact absurd hab_eq this
      | ok ab =>
        have hab_car := (mapJoin_preserves_carrier hres).2
        have habc : ab.carrier ≠ c.carrier := by rw [hab_car]; exact hbc
        change mapJoin ab c = Except.error LatticeErr.latticeMismatch
        rw [mapJoin_mismatch habc]
    · have hbc_eq : b.carrier = c.carrier := Decidable.not_not.mp hbc
      cases a with
      | mk ca sa =>
      cases b with
      | mk cb sb =>
      cases c with
      | mk cc sc =>
      simp only at hab_eq hbc_eq
      subst hab_eq; subst hbc_eq
      cases sa <;> cases sb <;> cases sc
      · next xs ys zs =>
        rcases ha with ⟨_, ha'⟩
        rcases hb with ⟨_, hb'⟩
        rcases hc with ⟨_, hc'⟩
        have hxy_s : StrictKeySorted (mapMerge xs ys) := mapMerge_strictKeySorted ha'.1 hb'.1
        have hyz_s : StrictKeySorted (mapMerge ys zs) := mapMerge_strictKeySorted hb'.1 hc'.1
        have hassoc : mapMerge (mapMerge xs ys) zs = mapMerge xs (mapMerge ys zs) :=
          mapMerge_assoc ha'.1 hb'.1 hc'.1
        have hle_xy : (mapMerge xs ys).length ≤ (mapMerge (mapMerge xs ys) zs).length :=
          mapMerge_length_ge_left hxy_s hc'.1
        have hle_yz : (mapMerge ys zs).length ≤ (mapMerge xs (mapMerge ys zs)).length :=
          mapMerge_length_ge_right ha'.1 hyz_s
        unfold mapJoin
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases h1 : (mapMerge xs ys).length ≤ ca.maxKeys
        · by_cases h2 : (mapMerge ys zs).length ≤ ca.maxKeys
          · simp only [h1, h2, ↓reduceIte, bind, Except.bind, not_true_eq_false]
            rw [hassoc]
          · simp only [h1, h2, ↓reduceIte, bind, Except.bind, mapTop, not_true_eq_false]
            have h3 : ¬((mapMerge (mapMerge xs ys) zs).length ≤ ca.maxKeys) := by
              rw [hassoc]; omega
            simp [h3]
        · by_cases h2 : (mapMerge ys zs).length ≤ ca.maxKeys
          · simp only [h1, h2, ↓reduceIte, bind, Except.bind, mapTop, not_true_eq_false]
            have h3 : ¬((mapMerge xs (mapMerge ys zs)).length ≤ ca.maxKeys) := by
              rw [← hassoc]; omega
            simp [h3]
          · simp [h1, h2, bind, Except.bind, mapTop]
      · next xs ys =>
        unfold mapJoin
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        split <;> simp [bind, Except.bind, mapTop]
      · simp [bind, Except.bind, mapJoin, mapTop]
      · simp [bind, Except.bind, mapJoin, mapTop]
      · next ys zs =>
        unfold mapJoin
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        split <;> simp [bind, Except.bind, mapTop]
      · simp [bind, Except.bind, mapJoin, mapTop]
      · simp [bind, Except.bind, mapJoin, mapTop]
      · simp [bind, Except.bind, mapJoin, mapTop]

/-! ### Partial Order, Upper-Bound Soundness & Least Upper Bound (`BoundedMap`) -/

theorem mapLeq_refl {a : BoundedMap} (ha : a.Valid) : mapLeq a a = true := by
  cases a with
  | mk c st =>
    cases st with
    | top => simp [mapLeq]
    | finite xs =>
      rcases ha with ⟨_, ha'⟩
      simp only [mapLeq, ne_eq, not_true_eq_false, ↓reduceIte, mapEntriesLeq_iff ha'.1]
      intro k
      cases mapLookup k xs <;> simp [optLeq]

theorem mapLeq_antisymm {a b : BoundedMap}
    (ha : a.Valid) (hb : b.Valid)
    (hab : mapLeq a b = true) (hba : mapLeq b a = true) : a = b := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold mapLeq at hab hba
  by_cases hne : ca ≠ cb
  · simp [hne] at hab
  · have heq : ca = cb := Decidable.not_not.mp hne
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hab hba
    cases sa <;> cases sb
    · next xs ys =>
      rcases ha with ⟨_, ha'⟩
      rcases hb with ⟨_, hb'⟩
      rw [mapEntriesLeq_iff ha'.1] at hab
      rw [mapEntriesLeq_iff hb'.1] at hba
      have hxy : xs = ys := strictKeySorted_ext ha'.1 hb'.1 (fun k => by
        have h1 := hab k
        have h2 := hba k
        cases hx : mapLookup k xs <;> cases hy : mapLookup k ys <;>
          simp [hx, hy, optLeq] at h1 h2 ⊢
        omega)
      rw [hxy]
    · simp at hba
    · simp at hab
    · rfl

theorem mapLeq_trans {a b c : BoundedMap}
    (ha : a.Valid) (hb : b.Valid)
    (hab : mapLeq a b = true) (hbc : mapLeq b c = true) : mapLeq a c = true := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  cases c with
  | mk cc sc =>
  unfold mapLeq at hab hbc ⊢
  by_cases h1 : ca ≠ cb
  · simp [h1] at hab
  · by_cases h2 : cb ≠ cc
    · simp [h2] at hbc
    · have e1 : ca = cb := Decidable.not_not.mp h1
      have e2 : cb = cc := Decidable.not_not.mp h2
      subst e1; subst e2
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hab hbc ⊢
      cases sa <;> cases sb <;> cases sc <;> try simp at hab hbc ⊢
      next xs ys zs =>
      rcases ha with ⟨_, ha'⟩
      rcases hb with ⟨_, hb'⟩
      rw [mapEntriesLeq_iff ha'.1] at hab ⊢
      rw [mapEntriesLeq_iff hb'.1] at hbc
      intro k
      have h1k := hab k
      have h2k := hbc k
      cases hx : mapLookup k xs <;> cases hy : mapLookup k ys <;> cases hz : mapLookup k zs <;>
        simp [hx, hy, hz, optLeq] at h1k h2k ⊢
      omega

theorem mapLeq_bot (a : BoundedMap) : mapLeq (mapBot a.carrier) a = true := by
  cases a with
  | mk c st =>
    cases st <;> simp [mapLeq, mapBot, mapEntriesLeq]

theorem mapLeq_top (a : BoundedMap) : mapLeq a (mapTop a.carrier) = true := by
  simp [mapLeq, mapTop]

/-- Upper-bound soundness (left): whenever `mapJoin a b = ok ab`, `a ≤ ab`. -/
theorem mapJoin_upper_left {a b ab : BoundedMap}
    (ha : a.Valid) (hb : b.Valid) (h : mapJoin a b = .ok ab) :
    mapLeq a ab = true := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold mapJoin at h
  by_cases hne : ca ≠ cb
  · simp [hne] at h
  · have heq : ca = cb := Decidable.not_not.mp hne
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
    cases sa <;> cases sb <;> simp at h
    · next xs ys =>
      rcases ha with ⟨_, ha'⟩
      rcases hb with ⟨_, hb'⟩
      split at h
      · cases h
        simp only [mapLeq, ne_eq, not_true_eq_false, ↓reduceIte]
        exact mapEntriesLeq_merge_left ha'.1 hb'.1
      · cases h
        simp [mapLeq, mapTop]
    · cases h; simp [mapLeq, mapTop]
    · cases h; simp [mapLeq, mapTop]
    · cases h; simp [mapLeq, mapTop]

/-- Upper-bound soundness (right): whenever `mapJoin a b = ok ab`, `b ≤ ab`. -/
theorem mapJoin_upper_right {a b ab : BoundedMap}
    (ha : a.Valid) (hb : b.Valid) (h : mapJoin a b = .ok ab) :
    mapLeq b ab = true := by
  rw [mapJoin_comm ha hb] at h
  exact mapJoin_upper_left hb ha h

/-- Least-upper-bound soundness: if `a ≤ c` and `b ≤ c`, then `mapJoin a b ≤ c`. -/
theorem mapJoin_lub {a b c ab : BoundedMap}
    (ha : a.Valid) (hb : b.Valid) (hc : c.Valid)
    (hjoin : mapJoin a b = .ok ab)
    (hac : mapLeq a c = true) (hbc : mapLeq b c = true) :
    mapLeq ab c = true := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  cases c with
  | mk cc sc =>
  have hcar := mapJoin_preserves_carrier hjoin
  unfold mapLeq at hac hbc
  by_cases h1 : ca ≠ cc
  · simp [h1] at hac
  · have e1 : ca = cc := Decidable.not_not.mp h1
    have e2 : cb = cc := by
      have hcb_ca : cb = ca := by
        simp only at hcar
        exact hcar.2.symm.trans hcar.1
      exact hcb_ca.trans e1
    subst ca; subst cc
    unfold mapJoin at hjoin
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hjoin hac hbc
    cases sc with
    | top =>
      have hab_car : ab.carrier = cb := hcar.1
      simp [mapLeq, hab_car]
    | finite zs =>
      cases sa with
      | top => simp at hac
      | finite xs =>
        cases sb with
        | top => simp at hbc
        | finite ys =>
          rcases ha with ⟨_, ha'⟩
          rcases hb with ⟨_, hb'⟩
          rcases hc with ⟨_, hc'⟩
          rw [mapEntriesLeq_iff ha'.1] at hac
          rw [mapEntriesLeq_iff hb'.1] at hbc
          have hmerge_s : StrictKeySorted (mapMerge xs ys) :=
            mapMerge_strictKeySorted ha'.1 hb'.1
          have hmerge_leq : mapEntriesLeq (mapMerge xs ys) zs = true := by
            rw [mapEntriesLeq_iff hmerge_s]
            intro k
            rw [mapLookup_mapMerge ha'.1 hb'.1 k]
            have h1k := hac k
            have h2k := hbc k
            cases hx : mapLookup k xs <;> cases hy : mapLookup k ys <;>
              cases hz : mapLookup k zs <;>
              simp [hx, hy, hz, optMax, optLeq] at h1k h2k ⊢ <;> omega
          have hlen : (mapMerge xs ys).length ≤ zs.length :=
            mapEntriesLeq_length_le hmerge_s hc'.1 hmerge_leq
          have hle_cap : (mapMerge xs ys).length ≤ cb.maxKeys := Nat.le_trans hlen hc'.2.2
          simp only [hle_cap, ↓reduceIte, Except.ok.injEq] at hjoin
          subst hjoin
          simp only [mapLeq, ne_eq, not_true_eq_false, ↓reduceIte]
          exact hmerge_leq

/-- Order-join consistency: `a ≤ b ↔ mapJoin a b = ok b`. -/
theorem mapLeq_iff_join_eq {a b : BoundedMap} (ha : a.Valid) (hb : b.Valid) :
    mapLeq a b = true ↔ mapJoin a b = .ok b := by
  constructor
  · intro hle
    have hcar : a.carrier = b.carrier := by
      by_cases h : a.carrier = b.carrier
      · exact h
      · rw [mapLeq_mismatch h] at hle
        cases hle
    cases hjoin : mapJoin a b with
    | error e =>
      have := (mapJoin_mismatch_iff a b).mp (by cases e; exact hjoin)
      exact absurd hcar this
    | ok ab =>
      have hab_valid := mapJoin_valid ha hb hjoin
      have h1 : mapLeq ab b = true := mapJoin_lub ha hb hb hjoin hle (mapLeq_refl hb)
      have h2 : mapLeq b ab = true := mapJoin_upper_right ha hb hjoin
      have heq : ab = b := mapLeq_antisymm hab_valid hb h1 h2
      rw [heq]
  · intro hjoin
    exact mapJoin_upper_left ha hb hjoin

/-! ### Monotone Height & Finite Ascending-Chain Bound (`BoundedMap`) -/

theorem mapRank_le_height {a : BoundedMap} (ha : a.Valid) :
    mapRank a ≤ mapHeight a.carrier := by
  cases a with
  | mk c st =>
    cases st with
    | top => exact Nat.le_refl _
    | finite xs =>
      rcases ha with ⟨hc, _, hvr, hlen⟩
      dsimp only at hc hvr hlen
      have h1 := entriesRank_le_mul hc hvr
      have h2 : xs.length * ((c.maxVal - c.minVal).toNat + 1) ≤
          c.maxKeys * ((c.maxVal - c.minVal).toNat + 1) :=
        Nat.mul_le_mul_right _ hlen
      dsimp only [mapRank, mapHeight]
      omega

theorem mapRank_mono {a b : BoundedMap}
    (ha : a.Valid) (hb : b.Valid) (hle : mapLeq a b = true) :
    mapRank a ≤ mapRank b := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold mapLeq at hle
  by_cases hne : ca ≠ cb
  · simp [hne] at hle
  · have heq : ca = cb := Decidable.not_not.mp hne
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hle
    cases sa <;> cases sb
    · next xs ys =>
      rcases ha with ⟨_, ha'⟩
      rcases hb with ⟨_, hb'⟩
      exact (entriesRank_mono_and_strict ha'.1 hb'.1 ha'.2.1 hb'.2.1 hle).1
    · exact mapRank_le_height ha
    · simp at hle
    · exact Nat.le_refl _

theorem mapRank_strict_mono {a b : BoundedMap}
    (ha : a.Valid) (hb : b.Valid) (hle : mapLeq a b = true) (hne : a ≠ b) :
    mapRank a < mapRank b := by
  cases a with
  | mk ca sa =>
  cases b with
  | mk cb sb =>
  unfold mapLeq at hle
  by_cases hcar : ca ≠ cb
  · simp [hcar] at hle
  · have heq : ca = cb := Decidable.not_not.mp hcar
    subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hle
    cases sa <;> cases sb
    · next xs ys =>
      rcases ha with ⟨_, ha'⟩
      rcases hb with ⟨_, hb'⟩
      have hne_xs : xs ≠ ys := fun h => hne (by rw [h])
      exact (entriesRank_mono_and_strict ha'.1 hb'.1 ha'.2.1 hb'.2.1 hle).2 hne_xs
    · next xs =>
      rcases ha with ⟨hc, _, hvr, hlen⟩
      dsimp only at hc hvr hlen
      have h1 := entriesRank_le_mul hc hvr
      have h2 : xs.length * ((ca.maxVal - ca.minVal).toNat + 1) ≤
          ca.maxKeys * ((ca.maxVal - ca.minVal).toNat + 1) :=
        Nat.mul_le_mul_right _ hlen
      dsimp only [mapRank, mapHeight]
      omega
    · simp at hle
    · exact absurd rfl hne

/-- Any strictly ascending chain of valid `BoundedMap`s of length `n` satisfies
    `n ≤ maxKeys * ((maxVal - minVal).toNat + 1) + 1`. -/
theorem map_strict_chain_length_le {n : Nat} (chain : Fin (n + 1) → BoundedMap)
    (hvalid : ∀ i, (chain i).Valid)
    (hstep : ∀ (i : Nat) (hi : i < n),
      mapLeq (chain ⟨i, Nat.lt_succ_of_lt hi⟩) (chain ⟨i + 1, Nat.succ_lt_succ hi⟩) = true ∧
      chain ⟨i, Nat.lt_succ_of_lt hi⟩ ≠ chain ⟨i + 1, Nat.succ_lt_succ hi⟩) :
    n ≤ mapHeight (chain ⟨n, Nat.lt_succ_self n⟩).carrier := by
  suffices h : ∀ (k : Nat) (hk : k ≤ n), k ≤ mapRank (chain ⟨k, Nat.lt_succ_of_le hk⟩) by
    exact Nat.le_trans (h n (Nat.le_refl n)) (mapRank_le_height (hvalid ⟨n, Nat.lt_succ_self n⟩))
  intro k hk
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt_n : k < n := hk
    have ih' : k ≤ mapRank (chain ⟨k, Nat.lt_succ_of_lt hlt_n⟩) := ih (Nat.le_of_lt hlt_n)
    have ⟨hle, hne⟩ := hstep k hlt_n
    have hstrict := mapRank_strict_mono (hvalid _) (hvalid _) hle hne
    omega

/-! ### `mapPut` Soundness (`BoundedMap`) -/

theorem mapPut_valid {m : BoundedMap} (hm : m.Valid) (k v : Int) :
    (mapPut m k v).Valid := by
  cases m with
  | mk c st =>
    cases st with
    | top => exact mapTop_valid hm.1
    | finite xs =>
      rcases hm with ⟨hc, hxs_s, hxs_vr, _⟩
      dsimp only [mapPut]
      split
      · next hle =>
        exact ⟨hc, mapInsert_strictKeySorted hxs_s,
          mapInsert_valuesInRange (clampInt_in_range hc) hxs_vr, hle⟩
      · exact mapTop_valid hc

theorem mapPut_monotone {m : BoundedMap} (hm : m.Valid) (k v : Int) :
    mapLeq m (mapPut m k v) = true := by
  cases m with
  | mk c st =>
    cases st with
    | top => simp [mapPut, mapLeq, mapTop]
    | finite xs =>
      rcases hm with ⟨_, hxs_s, _, _⟩
      dsimp only [mapPut]
      split
      · simp only [mapLeq, ne_eq, not_true_eq_false, ↓reduceIte, mapEntriesLeq_iff hxs_s]
        intro q
        rw [mapLookup_mapInsert k (clampInt v c.minVal c.maxVal) hxs_s q]
        cases mapLookup q xs <;>
          cases (if q == k then some (clampInt v c.minVal c.maxVal) else none) <;>
          simp [optMax, optLeq]
        omega
      · simp [mapLeq, mapTop]

/-! ============================================================================
    Part 5: Tagged `LatticeVal` Dispatch & Carrier-Parameter Mismatch Rejection
    ============================================================================ -/

/-- Closed tagged lattice value union across bounded Set and Map carriers. -/
inductive LatticeVal where
  | setUnion (s : BoundedSet)
  | mapUnion (m : BoundedMap)
  deriving DecidableEq, Repr

def LatticeVal.Valid : LatticeVal → Prop
  | .setUnion s => s.Valid
  | .mapUnion m => m.Valid

/-- Carrier-parameter compatibility predicate across tagged `LatticeVal`s. -/
def sameCarrier : LatticeVal → LatticeVal → Bool
  | .setUnion a, .setUnion b => decide (a.maxCard = b.maxCard)
  | .mapUnion a, .mapUnion b => decide (a.carrier = b.carrier)
  | _, _ => false

/-- Tagged lattice join dispatching across matching carriers and failing closed on mismatch. -/
def latticeJoin : LatticeVal → LatticeVal → Except LatticeErr LatticeVal
  | .setUnion a, .setUnion b => (setJoin a b).map .setUnion
  | .mapUnion a, .mapUnion b => (mapJoin a b).map .mapUnion
  | _, _ => .error .latticeMismatch

/-- Tagged lattice partial order failing closed with `#latticeMismatch` on carrier mismatch. -/
def latticeLeq : LatticeVal → LatticeVal → Except LatticeErr Bool
  | .setUnion a, .setUnion b =>
    if a.maxCard = b.maxCard then .ok (setLeq a b) else .error .latticeMismatch
  | .mapUnion a, .mapUnion b =>
    if a.carrier = b.carrier then .ok (mapLeq a b) else .error .latticeMismatch
  | _, _ => .error .latticeMismatch

def latticeHeight : LatticeVal → Nat
  | .setUnion s => setHeight s
  | .mapUnion m => mapHeight m.carrier

def latticeRank : LatticeVal → Nat
  | .setUnion s => setRank s
  | .mapUnion m => mapRank m

theorem latticeJoin_cross_carrier_set_map (s : BoundedSet) (m : BoundedMap) :
    latticeJoin (.setUnion s) (.mapUnion m) = .error .latticeMismatch := rfl

theorem latticeJoin_cross_carrier_map_set (m : BoundedMap) (s : BoundedSet) :
    latticeJoin (.mapUnion m) (.setUnion s) = .error .latticeMismatch := rfl

theorem latticeLeq_cross_carrier_set_map (s : BoundedSet) (m : BoundedMap) :
    latticeLeq (.setUnion s) (.mapUnion m) = .error .latticeMismatch := rfl

theorem latticeLeq_cross_carrier_map_set (m : BoundedMap) (s : BoundedSet) :
    latticeLeq (.mapUnion m) (.setUnion s) = .error .latticeMismatch := rfl

/-- Exact characterization of carrier-parameter mismatch rejection on `latticeJoin`. -/
theorem latticeJoin_mismatch_iff (a b : LatticeVal) :
    latticeJoin a b = .error .latticeMismatch ↔ sameCarrier a b = false := by
  cases a <;> cases b
  · next s1 s2 =>
    simp only [latticeJoin, sameCarrier, decide_eq_false_iff_not]
    cases h : setJoin s1 s2 with
    | error e =>
      cases e
      simp only [Except.map, true_iff]
      exact (setJoin_mismatch_iff s1 s2).mp h
    | ok s3 =>
      simp only [Except.map, reduceCtorEq, false_iff, Decidable.not_not]
      exact (setJoin_preserves_maxCard h).1.symm.trans (setJoin_preserves_maxCard h).2
  · simp [latticeJoin, sameCarrier]
  · simp [latticeJoin, sameCarrier]
  · next m1 m2 =>
    simp only [latticeJoin, sameCarrier, decide_eq_false_iff_not]
    cases h : mapJoin m1 m2 with
    | error e =>
      cases e
      simp only [Except.map, true_iff]
      exact (mapJoin_mismatch_iff m1 m2).mp h
    | ok m3 =>
      simp only [Except.map, reduceCtorEq, false_iff, Decidable.not_not]
      exact (mapJoin_preserves_carrier h).1.symm.trans (mapJoin_preserves_carrier h).2

theorem latticeJoin_comm {a b : LatticeVal} (ha : a.Valid) (hb : b.Valid) :
    latticeJoin a b = latticeJoin b a := by
  cases a <;> cases b <;> simp [latticeJoin]
  · rw [setJoin_comm ha hb]
  · rw [mapJoin_comm ha hb]

theorem latticeJoin_idem {a : LatticeVal} (ha : a.Valid) :
    latticeJoin a a = .ok a := by
  cases a with
  | setUnion s => simp [latticeJoin, setJoin_idem ha, Except.map]
  | mapUnion m => simp [latticeJoin, mapJoin_idem ha, Except.map]

theorem latticeJoin_assoc {a b c : LatticeVal}
    (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) :
    (latticeJoin a b >>= fun ab => latticeJoin ab c) =
    (latticeJoin b c >>= fun bc => latticeJoin a bc) := by
  cases a <;> cases b <;> cases c
  · next s1 s2 s3 =>
    have hL : (latticeJoin (.setUnion s1) (.setUnion s2) >>= fun ab => latticeJoin ab (.setUnion s3)) =
        (setJoin s1 s2 >>= fun ab => setJoin ab s3).map LatticeVal.setUnion := by
      dsimp only [latticeJoin, bind, Except.bind, Except.map]
      cases setJoin s1 s2 <;> rfl
    have hR : (latticeJoin (.setUnion s2) (.setUnion s3) >>= fun bc => latticeJoin (.setUnion s1) bc) =
        (setJoin s2 s3 >>= fun bc => setJoin s1 bc).map LatticeVal.setUnion := by
      dsimp only [latticeJoin, bind, Except.bind, Except.map]
      cases setJoin s2 s3 <;> rfl
    rw [hL, hR, setJoin_assoc ha hb hc]
  · next s1 s2 m3 =>
    dsimp only [latticeJoin, bind, Except.bind, Except.map]
    cases setJoin s1 s2 <;> rfl
  · rfl
  · next s1 m2 m3 =>
    dsimp only [latticeJoin, bind, Except.bind, Except.map]
    cases mapJoin m2 m3 <;> rfl
  · next m1 s2 s3 =>
    dsimp only [latticeJoin, bind, Except.bind, Except.map]
    cases setJoin s2 s3 <;> rfl
  · rfl
  · next m1 m2 s3 =>
    dsimp only [latticeJoin, bind, Except.bind, Except.map]
    cases mapJoin m1 m2 <;> rfl
  · next m1 m2 m3 =>
    have hL : (latticeJoin (.mapUnion m1) (.mapUnion m2) >>= fun ab => latticeJoin ab (.mapUnion m3)) =
        (mapJoin m1 m2 >>= fun ab => mapJoin ab m3).map LatticeVal.mapUnion := by
      dsimp only [latticeJoin, bind, Except.bind, Except.map]
      cases mapJoin m1 m2 <;> rfl
    have hR : (latticeJoin (.mapUnion m2) (.mapUnion m3) >>= fun bc => latticeJoin (.mapUnion m1) bc) =
        (mapJoin m2 m3 >>= fun bc => mapJoin m1 bc).map LatticeVal.mapUnion := by
      dsimp only [latticeJoin, bind, Except.bind, Except.map]
      cases mapJoin m2 m3 <;> rfl
    rw [hL, hR, mapJoin_assoc ha hb hc]

theorem latticeJoin_upper_left {a b ab : LatticeVal}
    (ha : a.Valid) (hb : b.Valid) (h : latticeJoin a b = .ok ab) :
    latticeLeq a ab = .ok true := by
  cases a <;> cases b <;> simp [latticeJoin] at h
  · next s1 s2 =>
    cases hjoin : setJoin s1 s2 with
    | error e => simp [hjoin, Except.map] at h
    | ok s3 =>
      simp [hjoin, Except.map] at h
      subst h
      have hcap := (setJoin_preserves_maxCard hjoin).1
      simp [latticeLeq, hcap, setJoin_upper_left hjoin]
  · next m1 m2 =>
    cases hjoin : mapJoin m1 m2 with
    | error e => simp [hjoin, Except.map] at h
    | ok m3 =>
      simp [hjoin, Except.map] at h
      subst h
      have hcar := (mapJoin_preserves_carrier hjoin).1
      simp [latticeLeq, hcar, mapJoin_upper_left ha hb hjoin]

theorem latticeJoin_upper_right {a b ab : LatticeVal}
    (ha : a.Valid) (hb : b.Valid) (h : latticeJoin a b = .ok ab) :
    latticeLeq b ab = .ok true := by
  rw [latticeJoin_comm ha hb] at h
  exact latticeJoin_upper_left hb ha h

theorem latticeRank_mono {a b : LatticeVal}
    (ha : a.Valid) (hb : b.Valid) (hle : latticeLeq a b = .ok true) :
    latticeRank a ≤ latticeRank b := by
  cases a <;> cases b <;> dsimp only [latticeLeq] at hle
  · split at hle
    · exact setRank_mono ha hb (Except.ok.inj hle)
    · cases hle
  · cases hle
  · cases hle
  · split at hle
    · exact mapRank_mono ha hb (Except.ok.inj hle)
    · cases hle

theorem latticeRank_strict_mono {a b : LatticeVal}
    (ha : a.Valid) (hb : b.Valid) (hle : latticeLeq a b = .ok true) (hne : a ≠ b) :
    latticeRank a < latticeRank b := by
  cases a <;> cases b <;> dsimp only [latticeLeq] at hle
  · split at hle
    · exact setRank_strict_mono ha hb (Except.ok.inj hle) (fun h => hne (by rw [h]))
    · cases hle
  · cases hle
  · cases hle
  · split at hle
    · exact mapRank_strict_mono ha hb (Except.ok.inj hle) (fun h => hne (by rw [h]))
    · cases hle

/-! ============================================================================
    Part 6: Executable `decide` Witnesses (Positive Invariants & Negative Controls)
    ============================================================================ -/

/-! ### Positive Executable Witnesses -/

private def sA : BoundedSet := { maxCard := 2, state := .finite [1, 3] }
private def sB : BoundedSet := { maxCard := 2, state := .finite [2, 3] }
private def sWrongCap : BoundedSet := { maxCard := 3, state := .finite [1, 3] }

/-- Overflowing join of `{1, 3}` and `{2, 3}` at `maxCard = 2` transitions cleanly to `#top`. -/
theorem witness_set_overflow_to_top :
    setJoin sA sB = .ok (setTop 2) ∧
    setJoin sB sA = .ok (setTop 2) ∧
    setLeq sA (setTop 2) = true ∧
    setLeq sB (setTop 2) = true ∧
    setLeq (setTop 2) sA = false := by
  decide

/-- Strictly ascending set chain from `bot` to `#top` of exact length `maxCard + 1 = 3`. -/
theorem witness_set_strict_height_chain :
    let s0 := setBot 2
    let s1 := setInsert s0 10
    let s2 := setInsert s1 20
    let s3 := setInsert s2 30
    setLeq s0 s1 = true ∧ setLeq s1 s2 = true ∧ setLeq s2 s3 = true ∧
    setRank s0 < setRank s1 ∧ setRank s1 < setRank s2 ∧ setRank s2 < setRank s3 ∧
    setRank s3 = setHeight s0 ∧ s3 = setTop 2 := by
  decide

/-- Capacity mismatch on `BoundedSet` fails closed with `#latticeMismatch`. -/
theorem witness_set_capacity_mismatch_rejected :
    setJoin sA sWrongCap = .error .latticeMismatch ∧
    setJoin sWrongCap sA = .error .latticeMismatch ∧
    setLeq sA sWrongCap = false := by
  decide

private def mcStd : MapCarrier := { maxKeys := 2, minVal := 0, maxVal := 3 }
private def mcDiffKeys : MapCarrier := { maxKeys := 3, minVal := 0, maxVal := 3 }
private def mcDiffMin : MapCarrier := { maxKeys := 2, minVal := -1, maxVal := 3 }
private def mcDiffMax : MapCarrier := { maxKeys := 2, minVal := 0, maxVal := 4 }

private def mA : BoundedMap := { carrier := mcStd, state := .finite [(1, 1), (2, 2)] }
private def mB : BoundedMap := { carrier := mcStd, state := .finite [(1, 3), (2, 0)] }
private def mC : BoundedMap := { carrier := mcStd, state := .finite [(3, 1)] }

/-- Pointwise `max` join on `BoundedMap` without overflow preserves upper-bound & commutativity. -/
theorem witness_map_pointwise_max_join :
    let expected : BoundedMap := { carrier := mcStd, state := .finite [(1, 3), (2, 2)] }
    mapJoin mA mB = .ok expected ∧
    mapJoin mB mA = .ok expected ∧
    mapLeq mA expected = true ∧
    mapLeq mB expected = true ∧
    mapRank mA < mapRank expected ∧
    mapRank mB < mapRank expected := by
  decide

/-- Key-count overflow on `BoundedMap` transitions cleanly to `#top` with exact height `9`. -/
theorem witness_map_overflow_to_top :
    mapJoin mA mC = .ok (mapTop mcStd) ∧
    mapJoin mC mA = .ok (mapTop mcStd) ∧
    mapLeq mA (mapTop mcStd) = true ∧
    mapLeq mC (mapTop mcStd) = true ∧
    mapLeq (mapTop mcStd) mA = false ∧
    mapHeight mcStd = 9 ∧
    mapRank (mapTop mcStd) = 9 := by
  decide

/-- All three `MapCarrier` parameter mismatches (`maxKeys`, `minVal`, `maxVal`) fail closed. -/
theorem witness_map_carrier_mismatches_rejected :
    mapJoin mA (mapBot mcDiffKeys) = .error .latticeMismatch ∧
    mapJoin mA (mapBot mcDiffMin) = .error .latticeMismatch ∧
    mapJoin mA (mapBot mcDiffMax) = .error .latticeMismatch ∧
    mapLeq mA (mapBot mcDiffKeys) = false ∧
    mapLeq mA (mapBot mcDiffMin) = false ∧
    mapLeq mA (mapBot mcDiffMax) = false := by
  decide

/-- Cross-carrier `LatticeVal` mismatches (`setUnion` vs `mapUnion`) fail closed. -/
theorem witness_cross_carrier_mismatch_rejected :
    latticeJoin (.setUnion sA) (.mapUnion mA) = .error .latticeMismatch ∧
    latticeJoin (.mapUnion mA) (.setUnion sA) = .error .latticeMismatch ∧
    latticeLeq (.setUnion sA) (.mapUnion mA) = .error .latticeMismatch ∧
    latticeLeq (.mapUnion mA) (.setUnion sA) = .error .latticeMismatch := by
  decide

/-! ### Negative Controls: Buggy Raw-Truncation & Unchecked-Carrier Counterexamples -/

/-- Buggy bounded set join that truncates to `maxCard` instead of overflowing to `#top`. -/
def buggyTruncateSetJoin (cap : Nat) (xs ys : List Int) : List Int :=
  (xs ++ ys).eraseDups.take cap

/-- Raw truncation violates commutativity: `join [1, 2] [3, 4] ≠ join [3, 4] [1, 2]`. -/
theorem neg_raw_truncation_set_not_commutative :
    buggyTruncateSetJoin 2 [1, 2] [3, 4] ≠ buggyTruncateSetJoin 2 [3, 4] [1, 2] := by
  decide

/-- Raw truncation violates upper-bound soundness: `[3, 4] ⊄ join [1, 2] [3, 4]`. -/
theorem neg_raw_truncation_set_violates_upper_bound :
    listSubset [3, 4] (buggyTruncateSetJoin 2 [1, 2] [3, 4]) = false := by
  decide

/-- Sorted truncation (taking the smallest `maxCard` elements) STILL violates upper-bound soundness. -/
def buggySortedTruncateSetJoin (cap : Nat) (xs ys : List Int) : List Int :=
  (listUnion xs ys).take cap

theorem neg_sorted_truncation_violates_upper_bound :
    listSubset [2, 3] (buggySortedTruncateSetJoin 2 [1, 3] [2, 3]) = false := by
  decide

/-- Buggy map join that truncates keys instead of overflowing to `#top` violates upper-bound soundness. -/
def buggySortedTruncateMapJoin (maxKeys : Nat) (xs ys : List (Int × Int)) : List (Int × Int) :=
  (mapMerge xs ys).take maxKeys

theorem neg_raw_truncation_map_violates_upper_bound :
    mapEntriesLeq [(3, 1)] (buggySortedTruncateMapJoin 2 [(1, 1), (2, 2)] [(3, 1)]) = false := by
  decide

/-- Buggy set join that ignores `maxCard` mismatch (silently using `a.maxCard`) violates commutativity. -/
def buggyUncheckedCapSetJoin (a b : BoundedSet) : BoundedSet :=
  match a.state, b.state with
  | .top, _ => setTop a.maxCard
  | _, .top => setTop a.maxCard
  | .finite xs, .finite ys =>
    let u := listUnion xs ys
    if u.length ≤ a.maxCard then { maxCard := a.maxCard, state := .finite u }
    else setTop a.maxCard

theorem neg_unchecked_cap_mismatch_not_commutative :
    let x : BoundedSet := { maxCard := 2, state := .finite [1, 2] }
    let y : BoundedSet := { maxCard := 3, state := .finite [3] }
    buggyUncheckedCapSetJoin x y ≠ buggyUncheckedCapSetJoin y x := by
  decide

end ZedVerify.CodexL1OverflowTopLatticeSound
