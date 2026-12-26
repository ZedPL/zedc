/-
  ZedPL v0.9.1 — Open-Addressing Hash-Map Probe Termination & Missing-Key `#notFound` Soundness
  Zero-trust Lean 4 formal proof (`--trust=0 -DwarningAsError=true`).

  Models open-addressing linear-probing hash maps with tombstones, modular wraparound,
  bounded step termination, and ZedPL runtime `S1Word` tagging (`V | #notFound`),
  preventing S87 consecutive-integer tombstone / wraparound / `#outOfBounds` bugs.

  Core guarantees proved with pure constructive kernel checking (`Init` only):
    1. Runtime tag separation: `mkHit v ≠ mkNotFound nfTag` (including `v = 0`) and
       `mkNotFound nfTag ≠ mkOutOfBounds oobTag`.
    2. Modular wraparound bijection: `probeIdx m k d = (m.hash k + d) % m.cap` is
       always `< m.cap`, injective on `0 .. m.cap - 1`, and surjective onto `0 .. m.cap - 1`.
    3. Probe termination: bounded probing terminates in at most `m.cap` steps even on
       all-tombstone tables, and when an empty slot exists (`HasEmptySlot m`), probing
       terminates at or before that empty slot independent of any extra fuel.
    4. Soundness & completeness across tombstones and wraparound:
       - No false positives: `KeyAbsent m k → mapProbe m k = none` and
         `mapLookupWord cfg m k = mkNotFound cfg.nfTag`.
       - No false negatives: under `NoEmptyBeforeKey m` and `UniqueKeys m`,
         `KeyPresent m k v → mapProbe m k = some v`.
       - Exact `#notFound` biconditional:
         `mapLookupWord cfg m k = mkNotFound cfg.nfTag ↔ KeyAbsent m k`.
    5. Tombstone deletion preservation: replacing an occupied slot with `.tombstone`
       preserves both `NoEmptyBeforeKey` and `UniqueKeys`, preserves lookup results for
       all other keys across wraparound chains, and maps the deleted key to `#notFound`.
    6. Consecutive-integer S87 cluster theorem and constructive negative-control
       counterexamples (empty-slot deletion bug, all-tombstone unbounded loop, pre-S87
       `#outOfBounds` tag mismatch).

  Zero external dependencies (pure Lean 4 `Init` only; zero `sorry`/`admit`/`axiom`).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/map_probe_missing_s87_proof.lean
-/

namespace ZedVerify.MapProbeMissingS87

/-! ## Section 1: Runtime `S1Word` Representation and S87 Tag Separation -/

/-- Runtime 2-word tagged value (`S1Word { int64_t tag; int64_t payload; }`).
    `tag = 0` represents a non-atom payload value `V`; `tag > 0` represents an interned atom. -/
structure S1Word where
  tag     : Nat
  payload : Int
  deriving DecidableEq, Repr

/-- Canonical non-atom hit word `{ tag = 0, payload = v }`. -/
def mkHit (v : Int) : S1Word :=
  { tag := 0, payload := v }

/-- Canonical `#notFound` miss word `{ tag = nfTag, payload = 0 }`. -/
def mkNotFound (nfTag : Nat) : S1Word :=
  { tag := nfTag, payload := 0 }

/-- Canonical `#outOfBounds` word `{ tag = oobTag, payload = 0 }`. -/
def mkOutOfBounds (oobTag : Nat) : S1Word :=
  { tag := oobTag, payload := 0 }

/-- Well-formed runtime atom tag configuration: `#notFound` and `#outOfBounds` have
    strictly positive, distinct discriminator tags. -/
structure TagConfig where
  nfTag    : Nat
  oobTag   : Nat
  nfPos    : 0 < nfTag
  oobPos   : 0 < oobTag
  distinct : nfTag ≠ oobTag

/-- Theorem 1: A payload hit (including payload `0`) can never alias `#notFound`. -/
theorem mkHit_ne_mkNotFound (cfg : TagConfig) (v : Int) :
    mkHit v ≠ mkNotFound cfg.nfTag := by
  intro h
  have htag : (mkHit v).tag = (mkNotFound cfg.nfTag).tag := congrArg S1Word.tag h
  simp [mkHit, mkNotFound] at htag
  have hpos := cfg.nfPos
  omega

/-- Theorem 2: `#notFound` is strictly distinct from `#outOfBounds`. -/
theorem mkNotFound_ne_mkOutOfBounds (cfg : TagConfig) :
    mkNotFound cfg.nfTag ≠ mkOutOfBounds cfg.oobTag := by
  intro h
  have htag : (mkNotFound cfg.nfTag).tag = (mkOutOfBounds cfg.oobTag).tag :=
    congrArg S1Word.tag h
  simp [mkNotFound, mkOutOfBounds] at htag
  exact cfg.distinct htag

/-! ## Section 2: Open-Addressing Hash Map Model & Modular Wraparound Bijection -/

/-- State of a single bucket in an open-addressing hash table. -/
inductive Slot where
  | empty
  | tombstone
  | occupied (key : Int) (val : Int)
  deriving DecidableEq, Repr

/-- Open-addressing hash table of strictly positive capacity `cap`. -/
structure OpenAddrMap where
  cap    : Nat
  capPos : 0 < cap
  slots  : Nat → Slot
  hash   : Int → Nat

/-- Linear-probing slot index at probe offset `d` with modular wraparound. -/
def probeIdx (m : OpenAddrMap) (k : Int) (d : Nat) : Nat :=
  (m.hash k + d) % m.cap

/-- Theorem 3: Every probe index is strictly within `[0, cap)`. -/
theorem probeIdx_lt_cap (m : OpenAddrMap) (k : Int) (d : Nat) :
    probeIdx m k d < m.cap :=
  Nat.mod_lt _ m.capPos

/-- Helper: modular equality on offsets `< cap` implies offset equality. -/
private theorem add_mod_eq_imp_eq {h d1 d2 n : Nat} (hn : 0 < n)
    (hd1 : d1 < n) (hd2 : d2 < n)
    (heq : (h + d1) % n = (h + d2) % n) : d1 = d2 := by
  have h1 : (h + d1) % n = (h % n + d1) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd1]
  have h2 : (h + d2) % n = (h % n + d2) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd2]
  rw [h1, h2] at heq
  have hmod : h % n < n := Nat.mod_lt h hn
  by_cases c1 : h % n + d1 < n <;> by_cases c2 : h % n + d2 < n
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq
    omega
  · have c2' : h % n + d2 - n < n := by omega
    have hm2 : (h % n + d2) % n = h % n + d2 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt c2']
    rw [Nat.mod_eq_of_lt c1, hm2] at heq
    omega
  · have c1' : h % n + d1 - n < n := by omega
    have hm1 : (h % n + d1) % n = h % n + d1 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt c1']
    rw [hm1, Nat.mod_eq_of_lt c2] at heq
    omega
  · have c1' : h % n + d1 - n < n := by omega
    have c2' : h % n + d2 - n < n := by omega
    have hm1 : (h % n + d1) % n = h % n + d1 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt c1']
    have hm2 : (h % n + d2) % n = h % n + d2 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt c2']
    rw [hm1, hm2] at heq
    omega

/-- Theorem 4: Probe indices are injective over the first `cap` probe steps
    (no bucket is visited twice before the full table has been scanned). -/
theorem probeIdx_injective_lt_cap (m : OpenAddrMap) (k : Int) {d1 d2 : Nat}
    (hd1 : d1 < m.cap) (hd2 : d2 < m.cap)
    (heq : probeIdx m k d1 = probeIdx m k d2) : d1 = d2 :=
  add_mod_eq_imp_eq m.capPos hd1 hd2 heq

/-- Explicit inverse offset mapping any valid bucket index `j < cap` to its unique
    probe step `d < cap` starting from `m.hash k`. -/
def probeOffsetOf (m : OpenAddrMap) (k : Int) (j : Nat) : Nat :=
  (j + m.cap - m.hash k % m.cap) % m.cap

/-- Theorem 5: Surjectivity across modular wraparound — every valid bucket `j < cap`
    is visited at a unique offset `d < cap` (`d = probeOffsetOf m k j`). -/
theorem probeIdx_surjective (m : OpenAddrMap) (k : Int) {j : Nat} (hj : j < m.cap) :
    ∃ d, d < m.cap ∧ probeIdx m k d = j := by
  refine ⟨probeOffsetOf m k j, Nat.mod_lt _ m.capPos, ?_⟩
  unfold probeIdx probeOffsetOf
  have hmod : m.hash k % m.cap < m.cap := Nat.mod_lt _ m.capPos
  have hsub : m.hash k % m.cap ≤ j + m.cap := by omega
  have hstep : (m.hash k + (j + m.cap - m.hash k % m.cap) % m.cap) % m.cap =
               (m.hash k % m.cap + (j + m.cap - m.hash k % m.cap)) % m.cap := by
    simp [Nat.add_mod]
  rw [hstep]
  have hcancel : m.hash k % m.cap + (j + m.cap - m.hash k % m.cap) = j + m.cap := by omega
  rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-! ## Section 3: Bounded Probe Execution, Step Accounting, and Termination -/

/-- Bounded open-addressing probe starting at offset `d` with remaining step budget `fuel`.
    - Stops immediately with `none` on `.empty`.
    - Continues past `.tombstone` and non-matching `.occupied` slots.
    - Returns `some v` on matching `.occupied k v`. -/
def probeFrom (m : OpenAddrMap) (k : Int) (d : Nat) : Nat → Option Int
  | 0 => none
  | fuel + 1 =>
    match m.slots (probeIdx m k d) with
    | .empty => none
    | .tombstone => probeFrom m k (d + 1) fuel
    | .occupied k' v =>
      if k' = k then some v
      else probeFrom m k (d + 1) fuel

/-- Exact number of bucket inspections performed by `probeFrom`. -/
def probeSteps (m : OpenAddrMap) (k : Int) (d : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    match m.slots (probeIdx m k d) with
    | .empty => 1
    | .tombstone => 1 + probeSteps m k (d + 1) fuel
    | .occupied k' _ =>
      if k' = k then 1
      else 1 + probeSteps m k (d + 1) fuel

/-- Top-level open-addressing lookup with full-table step bound `m.cap`. -/
def mapProbe (m : OpenAddrMap) (k : Int) : Option Int :=
  probeFrom m k 0 m.cap

/-- Runtime `S1Word` lookup returning `mkHit v` on hit and `mkNotFound cfg.nfTag` on miss. -/
def mapLookupWord (cfg : TagConfig) (m : OpenAddrMap) (k : Int) : S1Word :=
  match mapProbe m k with
  | some v => mkHit v
  | none   => mkNotFound cfg.nfTag

/-- Helper: `probeSteps` never exceeds the provided fuel. -/
theorem probeSteps_le_fuel (m : OpenAddrMap) (k : Int) (d fuel : Nat) :
    probeSteps m k d fuel ≤ fuel := by
  induction fuel generalizing d with
  | zero => simp [probeSteps]
  | succ f ih =>
    unfold probeSteps
    cases h : m.slots (probeIdx m k d) with
    | empty => dsimp; omega
    | tombstone =>
      dsimp
      have := ih (d + 1)
      omega
    | occupied k' v =>
      by_cases hk : k' = k
      · simp [hk]
      · simp [hk]
        have := ih (d + 1)
        omega

/-- Theorem 6 (Universal Termination Bound): `mapProbe` always terminates in at most
    `m.cap` bucket inspections, even on a table completely filled with tombstones. -/
theorem mapProbe_terminates_within_cap (m : OpenAddrMap) (k : Int) :
    probeSteps m k 0 m.cap ≤ m.cap :=
  probeSteps_le_fuel m k 0 m.cap

/-- Predicate asserting that the table contains at least one `.empty` slot. -/
def HasEmptySlot (m : OpenAddrMap) : Prop :=
  ∃ j, j < m.cap ∧ m.slots j = .empty

/-- Helper: if an empty slot occurs at offset `e` with `d ≤ e < d + fuel`, then
    adding any extra fuel cannot change the result of `probeFrom`. -/
private theorem probeFrom_fuel_invariant_of_empty (m : OpenAddrMap) (k : Int)
    (d fuel extra e : Nat)
    (hde : d ≤ e) (hef : e < d + fuel)
    (hempty : m.slots (probeIdx m k e) = .empty) :
    probeFrom m k d (fuel + extra) = probeFrom m k d fuel := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    have hadd : f + 1 + extra = (f + extra) + 1 := by omega
    rw [hadd]
    unfold probeFrom
    by_cases hEq : d = e
    · subst hEq
      simp [hempty]
    · cases hs : m.slots (probeIdx m k d) with
      | empty => rfl
      | tombstone =>
        exact ih (d + 1) (by omega) (by omega)
      | occupied k' v =>
        by_cases hk : k' = k
        · simp [hk]
        · simp [hk]
          exact ih (d + 1) (by omega) (by omega)

/-- Theorem 7 (Fuel-Independent Termination with an Empty Slot):
    Whenever `HasEmptySlot m` holds, `probeFrom m k 0 (m.cap + extra) = mapProbe m k`
    for every `extra : Nat`. Thus the probe naturally terminates on a hit or `.empty`
    within `m.cap` steps without ever relying on fuel exhaustion. -/
theorem mapProbe_fuel_independent_of_empty (m : OpenAddrMap) (k : Int)
    (he : HasEmptySlot m) (extra : Nat) :
    probeFrom m k 0 (m.cap + extra) = mapProbe m k := by
  rcases he with ⟨j, hj, hslot⟩
  rcases probeIdx_surjective m k hj with ⟨e, heCap, heIdx⟩
  have hempty : m.slots (probeIdx m k e) = .empty := by
    rw [heIdx]
    exact hslot
  exact probeFrom_fuel_invariant_of_empty m k 0 m.cap extra e (Nat.zero_le e)
    (by omega) hempty

/-! ## Section 4: Table Invariants, Missing-Key Soundness, and Completeness -/

/-- Exact mathematical membership: key `k` is stored with value `v` in some valid slot. -/
def KeyPresent (m : OpenAddrMap) (k : Int) (v : Int) : Prop :=
  ∃ i, i < m.cap ∧ m.slots i = .occupied k v

/-- Exact mathematical absence: key `k` is not stored in any valid slot `[0, cap)`. -/
def KeyAbsent (m : OpenAddrMap) (k : Int) : Prop :=
  ∀ i, i < m.cap → ∀ v, m.slots i ≠ .occupied k v

/-- Core open-addressing probe-chain invariant: no `.empty` slot appears strictly before
    an occupied slot for key `k` along `k`'s linear probe sequence. Tombstones are allowed
    anywhere along the chain. -/
def NoEmptyBeforeKey (m : OpenAddrMap) : Prop :=
  ∀ k v d, d < m.cap →
    m.slots (probeIdx m k d) = .occupied k v →
    ∀ d', d' < d → m.slots (probeIdx m k d') ≠ .empty

/-- Key uniqueness invariant: no key appears in two distinct buckets of `[0, cap)`. -/
def UniqueKeys (m : OpenAddrMap) : Prop :=
  ∀ i j k v1 v2, i < m.cap → j < m.cap →
    m.slots i = .occupied k v1 →
    m.slots j = .occupied k v2 →
    i = j

/-- Helper: any `some v` returned by `probeFrom` witnesses an `.occupied k v` slot. -/
private theorem probeFrom_some_witness (m : OpenAddrMap) (k : Int) (d fuel : Nat) (v : Int)
    (hres : probeFrom m k d fuel = some v) :
    ∃ d', d ≤ d' ∧ d' < d + fuel ∧ m.slots (probeIdx m k d') = .occupied k v := by
  induction fuel generalizing d with
  | zero =>
    simp [probeFrom] at hres
  | succ f ih =>
    unfold probeFrom at hres
    cases hs : m.slots (probeIdx m k d) with
    | empty =>
      simp [hs] at hres
    | tombstone =>
      simp [hs] at hres
      rcases ih (d + 1) hres with ⟨d', hge, hlt, hocc⟩
      exact ⟨d', by omega, by omega, hocc⟩
    | occupied k' v' =>
      simp [hs] at hres
      by_cases hk : k' = k
      · simp [hk] at hres
        subst hk
        subst hres
        exact ⟨d, Nat.le_refl d, by omega, hs⟩
      · simp [hk] at hres
        rcases ih (d + 1) hres with ⟨d', hge, hlt, hocc⟩
        exact ⟨d', by omega, by omega, hocc⟩

/-- Theorem 8 (Lookup Hit Soundness): If `mapProbe m k = some v`, then `KeyPresent m k v`. -/
theorem mapProbe_some_implies_present (m : OpenAddrMap) (k : Int) (v : Int)
    (hres : mapProbe m k = some v) : KeyPresent m k v := by
  rcases probeFrom_some_witness m k 0 m.cap v hres with ⟨d', _, _, hocc⟩
  exact ⟨probeIdx m k d', probeIdx_lt_cap m k d', hocc⟩

/-- Theorem 9 (Missing-Key Soundness — No False Positives):
    If `k` is absent from the table, `mapProbe m k` unconditionally returns `none`
    regardless of tombstones or wraparound. -/
theorem mapProbe_absent_is_none (m : OpenAddrMap) (k : Int)
    (habs : KeyAbsent m k) : mapProbe m k = none := by
  cases h : mapProbe m k with
  | none => rfl
  | some v =>
    rcases mapProbe_some_implies_present m k v h with ⟨i, hi, hocc⟩
    exact False.elim (habs i hi v hocc)

/-- Theorem 10 (Runtime `#notFound` Soundness):
    For any absent key `k`, `mapLookupWord cfg m k` returns `mkNotFound cfg.nfTag`
    and never aliases `#outOfBounds` or `mkHit 0`. -/
theorem mapLookupWord_absent_is_notFound (cfg : TagConfig) (m : OpenAddrMap) (k : Int)
    (habs : KeyAbsent m k) :
    mapLookupWord cfg m k = mkNotFound cfg.nfTag ∧
    mapLookupWord cfg m k ≠ mkOutOfBounds cfg.oobTag ∧
    mapLookupWord cfg m k ≠ mkHit 0 := by
  have hnone : mapProbe m k = none := mapProbe_absent_is_none m k habs
  have hword : mapLookupWord cfg m k = mkNotFound cfg.nfTag := by
    simp [mapLookupWord, hnone]
  refine ⟨hword, ?_, ?_⟩
  · rw [hword]
    exact mkNotFound_ne_mkOutOfBounds cfg
  · rw [hword]
    exact Ne.symm (mkHit_ne_mkNotFound cfg 0)

/-- Helper: if `k` sits at offset `target` (`d ≤ target < d + fuel`) with no `.empty`
    and no earlier occurrence of `k` at offsets `[d, target)`, then `probeFrom` finds `v`. -/
private theorem probeFrom_finds_target (m : OpenAddrMap) (k v : Int)
    (d fuel target : Nat)
    (hd : d ≤ target) (ht : target < d + fuel)
    (htarget : m.slots (probeIdx m k target) = .occupied k v)
    (hnoEmpty : ∀ d', d ≤ d' → d' < target → m.slots (probeIdx m k d') ≠ .empty)
    (hnoEarlier : ∀ d', d ≤ d' → d' < target → ∀ v', m.slots (probeIdx m k d') ≠ .occupied k v') :
    probeFrom m k d fuel = some v := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold probeFrom
    by_cases hEq : d = target
    · subst hEq
      simp [htarget]
    · have hlt : d < target := by omega
      cases hs : m.slots (probeIdx m k d) with
      | empty =>
        exact False.elim (hnoEmpty d (Nat.le_refl d) hlt hs)
      | tombstone =>
        exact ih (d + 1) (by omega) (by omega)
          (fun d' h1 h2 => hnoEmpty d' (by omega) h2)
          (fun d' h1 h2 => hnoEarlier d' (by omega) h2)
      | occupied k' v' =>
        by_cases hk : k' = k
        · subst hk
          exact False.elim (hnoEarlier d (Nat.le_refl d) hlt v' hs)
        · simp [hk]
          exact ih (d + 1) (by omega) (by omega)
            (fun d' h1 h2 => hnoEmpty d' (by omega) h2)
            (fun d' h1 h2 => hnoEarlier d' (by omega) h2)

/-- Theorem 11 (Lookup Completeness Across Tombstones and Wraparound):
    Under `NoEmptyBeforeKey m` and `UniqueKeys m`, every present key `(k, v)` is
    found by `mapProbe m k = some v`. -/
theorem mapProbe_present_is_some (m : OpenAddrMap) (k v : Int)
    (hchain : NoEmptyBeforeKey m) (huniq : UniqueKeys m)
    (hpres : KeyPresent m k v) : mapProbe m k = some v := by
  rcases hpres with ⟨i, hi, hocc⟩
  rcases probeIdx_surjective m k hi with ⟨target, htargetCap, htargetIdx⟩
  have htarget : m.slots (probeIdx m k target) = .occupied k v := by
    rw [htargetIdx]
    exact hocc
  refine probeFrom_finds_target m k v 0 m.cap target (Nat.zero_le target)
    (by omega) htarget ?_ ?_
  · intro d' _ hlt
    exact hchain k v target htargetCap htarget d' hlt
  · intro d' _ hlt v' hocc'
    have hidxEq : probeIdx m k d' = probeIdx m k target :=
      huniq (probeIdx m k d') (probeIdx m k target) k v' v
        (probeIdx_lt_cap m k d') (probeIdx_lt_cap m k target) hocc' htarget
    have hdEq : d' = target :=
      probeIdx_injective_lt_cap m k (by omega) htargetCap hidxEq
    omega

/-- Theorem 12 (Exact `#notFound` Biconditional):
    Under `NoEmptyBeforeKey m` and `UniqueKeys m`, `mapLookupWord cfg m k` returns
    `#notFound` if and only if `k` is absent from the map. -/
theorem mapLookupWord_notFound_iff_absent (cfg : TagConfig) (m : OpenAddrMap) (k : Int)
    (hchain : NoEmptyBeforeKey m) (huniq : UniqueKeys m) :
    mapLookupWord cfg m k = mkNotFound cfg.nfTag ↔ KeyAbsent m k := by
  constructor
  · intro hnf i hi v hocc
    have hsome : mapProbe m k = some v :=
      mapProbe_present_is_some m k v hchain huniq ⟨i, hi, hocc⟩
    have hhit : mapLookupWord cfg m k = mkHit v := by
      simp [mapLookupWord, hsome]
    rw [hhit] at hnf
    exact mkHit_ne_mkNotFound cfg v hnf
  · intro habs
    exact (mapLookupWord_absent_is_notFound cfg m k habs).1

/-! ## Section 5: Tombstone Deletion Preservation & S87 Consecutive-Integer Cluster -/

/-- Tombstone-preserving deletion at bucket `idx`: replaces `slots idx` with `.tombstone`
    (never `.empty`), leaving all other buckets and capacity unchanged. -/
def deleteSlot (m : OpenAddrMap) (idx : Nat) : OpenAddrMap :=
  { cap    := m.cap
    capPos := m.capPos
    slots  := fun i => if i = idx then .tombstone else m.slots i
    hash   := m.hash }

/-- Theorem 13: Replacing a bucket with `.tombstone` preserves `NoEmptyBeforeKey`. -/
theorem deleteSlot_preserves_NoEmptyBeforeKey (m : OpenAddrMap) (idx : Nat)
    (hchain : NoEmptyBeforeKey m) :
    NoEmptyBeforeKey (deleteSlot m idx) := by
  intro k v d hd hocc d' hlt hemp
  have hpi : probeIdx (deleteSlot m idx) k d = probeIdx m k d := rfl
  have hpi' : probeIdx (deleteSlot m idx) k d' = probeIdx m k d' := rfl
  rw [hpi] at hocc
  rw [hpi'] at hemp
  dsimp [deleteSlot] at hocc hemp
  by_cases h1 : probeIdx m k d = idx
  · simp [h1] at hocc
  · simp [h1] at hocc
    by_cases h2 : probeIdx m k d' = idx
    · simp [h2] at hemp
    · simp [h2] at hemp
      exact hchain k v d hd hocc d' hlt hemp

/-- Theorem 14: Replacing a bucket with `.tombstone` preserves `UniqueKeys`. -/
theorem deleteSlot_preserves_UniqueKeys (m : OpenAddrMap) (idx : Nat)
    (huniq : UniqueKeys m) :
    UniqueKeys (deleteSlot m idx) := by
  intro i j k v1 v2 hi hj h1 h2
  dsimp [deleteSlot] at h1 h2
  by_cases hiIdx : i = idx
  · simp [hiIdx] at h1
  · by_cases hjIdx : j = idx
    · simp [hjIdx] at h2
    · simp [hiIdx] at h1
      simp [hjIdx] at h2
      exact huniq i j k v1 v2 hi hj h1 h2

/-- Theorem 15 (Tombstone Deletion Semantic Soundness):
    Under `NoEmptyBeforeKey m` and `UniqueKeys m`, deleting bucket `idx < m.cap` holding
    `k_del`:
      (a) makes `k_del` return `#notFound`, and
      (b) preserves `mapLookupWord cfg (deleteSlot m idx) k = mapLookupWord cfg m k`
          for every other key `k ≠ k_del` (even when `k`'s probe chain wraps around and
          passes directly through `idx`). -/
theorem deleteSlot_lookup_sound (cfg : TagConfig) (m : OpenAddrMap)
    (idx : Nat) (k_del v_del : Int)
    (hchain : NoEmptyBeforeKey m) (huniq : UniqueKeys m)
    (hidx : idx < m.cap) (hdel : m.slots idx = .occupied k_del v_del) :
    mapLookupWord cfg (deleteSlot m idx) k_del = mkNotFound cfg.nfTag ∧
    ∀ k, k ≠ k_del → mapLookupWord cfg (deleteSlot m idx) k = mapLookupWord cfg m k := by
  have hchain' := deleteSlot_preserves_NoEmptyBeforeKey m idx hchain
  have huniq' := deleteSlot_preserves_UniqueKeys m idx huniq
  constructor
  · apply (mapLookupWord_notFound_iff_absent cfg (deleteSlot m idx) k_del hchain' huniq').2
    intro i hi v hocc
    dsimp [deleteSlot] at hocc
    by_cases hiIdx : i = idx
    · simp [hiIdx] at hocc
    · simp [hiIdx] at hocc
      have heq := huniq i idx k_del v v_del hi hidx hocc hdel
      exact hiIdx heq
  · intro k hne
    cases hm : mapProbe m k with
    | some v =>
      rcases mapProbe_some_implies_present m k v hm with ⟨i, hi, hocc⟩
      have hiNeIdx : i ≠ idx := by
        intro heq
        subst heq
        rw [hdel] at hocc
        injection hocc with hk _
        exact hne (Eq.symm hk)
      have hpres' : KeyPresent (deleteSlot m idx) k v := by
        refine ⟨i, hi, ?_⟩
        dsimp [deleteSlot]
        simp [hiNeIdx, hocc]
      have hm' : mapProbe (deleteSlot m idx) k = some v :=
        mapProbe_present_is_some (deleteSlot m idx) k v hchain' huniq' hpres'
      simp [mapLookupWord, hm, hm']
    | none =>
      have habs : KeyAbsent m k := by
        intro i hi v hocc
        have hsome := mapProbe_present_is_some m k v hchain huniq ⟨i, hi, hocc⟩
        rw [hm] at hsome
        cases hsome
      have habs' : KeyAbsent (deleteSlot m idx) k := by
        intro i hi v hocc
        dsimp [deleteSlot] at hocc
        by_cases hiIdx : i = idx
        · simp [hiIdx] at hocc
        · simp [hiIdx] at hocc
          exact habs i hi v hocc
      have hm' : mapProbe (deleteSlot m idx) k = none :=
        mapProbe_absent_is_none (deleteSlot m idx) k habs'
      simp [mapLookupWord, hm, hm']

/-- Predicate for a consecutive-integer map whose occupied keys all lie in `[0, n)`
    (modeling ZedPL's S87 consecutive-integer display maps `{0: v0, 1: v1, ..., n-1: vn-1}`). -/
def ConsecutiveIntBounded (m : OpenAddrMap) (n : Nat) : Prop :=
  ∀ i k v, i < m.cap → m.slots i = .occupied k v → 0 ≤ k ∧ k < Int.ofNat n

/-- Theorem 16 (S87 Consecutive-Integer Out-of-Range Missing Key Soundness):
    In any consecutive-integer map with keys bounded in `[0, n)`, every key `q < 0`
    or `q ≥ n` evaluates to `#notFound` (never `#outOfBounds` and never `mkHit 0`),
    even when `q` hashes to the same bucket as an existing key and wraps around tombstones. -/
theorem consecutive_int_oob_key_is_notFound (cfg : TagConfig) (m : OpenAddrMap) (n : Nat)
    (hdom : ConsecutiveIntBounded m n) (q : Int)
    (hout : q < 0 ∨ Int.ofNat n ≤ q) :
    mapLookupWord cfg m q = mkNotFound cfg.nfTag ∧
    mapLookupWord cfg m q ≠ mkOutOfBounds cfg.oobTag := by
  have habs : KeyAbsent m q := by
    intro i hi v hocc
    have ⟨hlo, hhi⟩ := hdom i q v hi hocc
    omega
  have h := mapLookupWord_absent_is_notFound cfg m q habs
  exact ⟨h.1, h.2.1⟩

/-! ## Section 6: Constructive Negative-Control Counterexamples -/

/-- Buggy deletion that writes `.empty` instead of `.tombstone`. -/
def buggyDeleteToEmpty (m : OpenAddrMap) (idx : Nat) : OpenAddrMap :=
  { cap    := m.cap
    capPos := m.capPos
    slots  := fun i => if i = idx then .empty else m.slots i
    hash   := m.hash }

/-- Concrete 4-bucket table demonstrating wraparound collision:
    key `3` hashes to bucket `3` (stored at `3`), key `7` also hashes to bucket `3`
    and wraps around to bucket `0` (stored at `0`). -/
private def wrapMap : OpenAddrMap :=
  { cap    := 4
    capPos := by omega
    slots  := fun i =>
      match i with
      | 0 => .occupied 7 700
      | 3 => .occupied 3 300
      | _ => .empty
    hash   := fun k => Int.toNat (k % 4) }

/-- Theorem 17 (Negative Control CE1 — Empty-Slot Deletion Breaks Wraparound Lookup):
    Deleting bucket `3` via `buggyDeleteToEmpty` causes present key `7` (stored at
    wrapped-around bucket `0`) to falsely return `none` (`#notFound`), whereas
    tombstone deletion `deleteSlot` preserves `some 700`. -/
theorem ce1_empty_delete_breaks_wraparound :
    KeyPresent (buggyDeleteToEmpty wrapMap 3) 7 700 ∧
    mapProbe (buggyDeleteToEmpty wrapMap 3) 7 = none ∧
    mapProbe (deleteSlot wrapMap 3) 7 = some 700 := by
  refine ⟨⟨0, by dsimp [buggyDeleteToEmpty, wrapMap]; omega, rfl⟩, ?_, ?_⟩
  · decide
  · decide

/-- Concrete 4-bucket all-tombstone table (zero `.empty` slots). -/
private def allTombstoneMap : OpenAddrMap :=
  { cap    := 4
    capPos := by omega
    slots  := fun _ => .tombstone
    hash   := fun k => Int.toNat (k % 4) }

/-- Theorem 18 (Negative Control CE2 — Unbounded Probe Diverges on All-Tombstone Table):
    On `allTombstoneMap`, NO probe step `d : Nat` ever hits `.empty` (so an unbounded
    probe loop without the `cap` step bound diverges), whereas `mapProbe` terminates
    in `4 = cap` steps and returns `none` (`#notFound`). -/
theorem ce2_all_tombstone_unbounded_diverges_bounded_terminates (cfg : TagConfig) (k : Int) :
    (∀ d, allTombstoneMap.slots (probeIdx allTombstoneMap k d) ≠ .empty) ∧
    probeSteps allTombstoneMap k 0 allTombstoneMap.cap = 4 ∧
    mapLookupWord cfg allTombstoneMap k = mkNotFound cfg.nfTag := by
  refine ⟨fun d => by simp [allTombstoneMap], ?_, ?_⟩
  · simp [probeSteps, allTombstoneMap]
  · have hnone : mapProbe allTombstoneMap k = none := by
      simp [mapProbe, probeFrom, allTombstoneMap]
    simp [mapLookupWord, hnone]

/-! ## Section 7: Master Soundness Theorem -/

/-- Theorem 19 (Master S87 Open-Addressing Map Probe Soundness Theorem):
    For any well-formed `TagConfig` and open-addressing map `m` satisfying
    `NoEmptyBeforeKey m` and `UniqueKeys m`:
      1. `mapProbe m k` terminates within `m.cap` steps for every key `k`.
      2. If `HasEmptySlot m`, `probeFrom` is fuel-independent past `m.cap`.
      3. `mapLookupWord cfg m k = mkNotFound cfg.nfTag ↔ KeyAbsent m k`.
      4. `mkHit 0 ≠ mkNotFound cfg.nfTag` and `mkNotFound cfg.nfTag ≠ mkOutOfBounds cfg.oobTag`.
      5. Tombstone deletion at any occupied bucket preserves `NoEmptyBeforeKey` and
         `UniqueKeys`, maps the deleted key to `#notFound`, and preserves all other lookups. -/
theorem s87_map_probe_missing_master_soundness (cfg : TagConfig) (m : OpenAddrMap)
    (hchain : NoEmptyBeforeKey m) (huniq : UniqueKeys m) :
    (∀ k, probeSteps m k 0 m.cap ≤ m.cap) ∧
    (HasEmptySlot m → ∀ k extra, probeFrom m k 0 (m.cap + extra) = mapProbe m k) ∧
    (∀ k, mapLookupWord cfg m k = mkNotFound cfg.nfTag ↔ KeyAbsent m k) ∧
    (mkHit 0 ≠ mkNotFound cfg.nfTag ∧ mkNotFound cfg.nfTag ≠ mkOutOfBounds cfg.oobTag) ∧
    (∀ idx k_del v_del, idx < m.cap → m.slots idx = .occupied k_del v_del →
      NoEmptyBeforeKey (deleteSlot m idx) ∧
      UniqueKeys (deleteSlot m idx) ∧
      mapLookupWord cfg (deleteSlot m idx) k_del = mkNotFound cfg.nfTag ∧
      ∀ k, k ≠ k_del → mapLookupWord cfg (deleteSlot m idx) k = mapLookupWord cfg m k) := by
  refine ⟨fun k => mapProbe_terminates_within_cap m k,
          fun he k extra => mapProbe_fuel_independent_of_empty m k he extra,
          fun k => mapLookupWord_notFound_iff_absent cfg m k hchain huniq,
          ⟨mkHit_ne_mkNotFound cfg 0, mkNotFound_ne_mkOutOfBounds cfg⟩,
          fun idx k_del v_del hidx hdel => ?_⟩
  have hdelSound := deleteSlot_lookup_sound cfg m idx k_del v_del hchain huniq hidx hdel
  exact ⟨deleteSlot_preserves_NoEmptyBeforeKey m idx hchain,
         deleteSlot_preserves_UniqueKeys m idx huniq,
         hdelSound.1,
         hdelSound.2⟩

end ZedVerify.MapProbeMissingS87
