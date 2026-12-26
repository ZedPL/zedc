/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  W101 Open-Addressing Linear & Robin-Hood Map Lookup with Tombstones
  over Consecutive Integer Keys
  Repository: ZedPL/zedc | Module: verify/lean/W101_MapRobinHoodLookup.lean
  Check: lean --trust=0 -DwarningAsError=true verify/lean/W101_MapRobinHoodLookup.lean
-/
namespace ZedVerify.W101MapRobinHoodLookup

/-! ### Part 1: Runtime Result Encoding (`#notFound` vs. `0` and Payload Values) -/
inductive LookupRes where | found (v : Int) | notFound deriving DecidableEq, Repr
structure S1Word where
  tag : Nat
  payload : Int
  deriving DecidableEq, Repr
def mkHit (v : Int) : S1Word := { tag := 0, payload := v }
def mkNotFound (nfTag : Nat) : S1Word := { tag := nfTag, payload := 0 }
def encodeRes (nfTag : Nat) : LookupRes → S1Word | .found v => mkHit v | .notFound => mkNotFound nfTag
theorem notFound_ne_any_hit (nfTag : Nat) (hPos : 0 < nfTag) (v : Int) :
    encodeRes nfTag .notFound ≠ mkHit v := fun h => by have : nfTag = 0 := congrArg S1Word.tag h; omega

/-! ### Part 2: Open-Addressing Table, Probe Arithmetic, and Empty-Slot Counting -/
inductive Slot where | empty | tombstone | occupied (k : Int) (v : Int) deriving DecidableEq, Repr
abbrev Table (cap : Nat) := Fin cap → Slot
def emptyTable (cap : Nat) : Table cap := fun _ => .empty
def setSlot {cap : Nat} (t : Table cap) (idx : Fin cap) (s : Slot) : Table cap := fun j => if j = idx then s else t j
def home (cap : Nat) (k : Int) : Nat := Int.toNat (k % (cap : Int))
def probeIdx (cap : Nat) (h d : Nat) : Nat := (h + d) % cap
def psl (cap : Nat) (k : Int) (i : Nat) : Nat := (i + cap - home cap k) % cap
theorem home_lt (cap : Nat) (hCap : 0 < cap) (k : Int) : home cap k < cap := by
  unfold home; have := Int.emod_nonneg k (show (cap : Int) ≠ 0 by omega)
  have := Int.emod_lt_of_pos k (show (0 : Int) < cap by omega); omega
theorem probeIdx_lt (cap : Nat) (hCap : 0 < cap) (h d : Nat) : probeIdx cap h d < cap := Nat.mod_lt _ hCap
theorem psl_lt (cap : Nat) (hCap : 0 < cap) (k : Int) (i : Nat) : psl cap k i < cap := Nat.mod_lt _ hCap
def pFin {cap : Nat} (hCap : 0 < cap) (k : Int) (d : Nat) : Fin cap := ⟨probeIdx cap (home cap k) d, probeIdx_lt cap hCap _ _⟩
private theorem mod_add_cap_eq (a b cap : Nat) (ha : a < cap) (hb : b < cap) :
    (a + b) % cap = if a + b < cap then a + b else a + b - cap := by
  by_cases hlt : a + b < cap
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · simp only [hlt, ↓reduceIte]; exact Eq.trans (by congr 1; omega : (a + b) % cap = ((a + b - cap) + cap) % cap) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
theorem probeIdx_home_psl (cap : Nat) (hCap : 0 < cap) (k : Int) (i : Nat) (hi : i < cap) :
    probeIdx cap (home cap k) (psl cap k i) = i := by
  unfold probeIdx psl; have hh := home_lt cap hCap k; by_cases hle : home cap k ≤ i
  · rw [show (i + cap - home cap k) % cap = i - home cap k by rw [show i + cap - home cap k = (i - home cap k) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)], show home cap k + (i - home cap k) = i by omega, Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_of_lt (show i + cap - home cap k < cap by omega), show home cap k + (i + cap - home cap k) = i + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
theorem pFin_psl {cap : Nat} (hCap : 0 < cap) (k : Int) (i : Fin cap) : pFin hCap k (psl cap k i.val) = i := Fin.ext (probeIdx_home_psl cap hCap k i.val i.isLt)
theorem psl_probeIdx (cap : Nat) (hCap : 0 < cap) (k : Int) (d : Nat) (hd : d < cap) :
    psl cap k (probeIdx cap (home cap k) d) = d := by
  unfold psl probeIdx; have hh := home_lt cap hCap k; rw [mod_add_cap_eq (home cap k) d cap hh hd]; split
  · rw [show home cap k + d + cap - home cap k = d + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · rw [show home cap k + d - cap + cap - home cap k = d by omega, Nat.mod_eq_of_lt hd]
theorem probeIdx_succ_eq (cap : Nat) (h1 h2 d1 d2 : Nat) (heq : probeIdx cap h1 d1 = probeIdx cap h2 d2) :
    probeIdx cap h1 (d1 + 1) = probeIdx cap h2 (d2 + 1) := by
  unfold probeIdx at *; rw [← Nat.add_assoc, Nat.add_mod, heq, ← Nat.add_mod, Nat.add_assoc]
theorem probeIdx_inj (cap : Nat) (hCap : 0 < cap) (h d1 d2 : Nat) (hd1 : d1 < cap) (hd2 : d2 < cap)
    (heq : probeIdx cap h d1 = probeIdx cap h d2) : d1 = d2 := by
  unfold probeIdx at heq; have hh := Nat.mod_lt h hCap
  have hm : (h % cap + d1) % cap = (h % cap + d2) % cap := by rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact heq
  rw [mod_add_cap_eq (h % cap) d1 cap hh hd1, mod_add_cap_eq (h % cap) d2 cap hh hd2] at hm
  split at hm <;> split at hm <;> omega
def countEmptyAux {cap : Nat} (t : Table cap) : (n : Nat) → n ≤ cap → Nat
  | 0, _ => 0 | n + 1, hn => countEmptyAux t n (by omega) + if t ⟨n, hn⟩ = .empty then 1 else 0
def numEmpty {cap : Nat} (t : Table cap) : Nat := countEmptyAux t cap (Nat.le_refl _)
theorem countEmptyAux_empty (cap : Nat) : ∀ n (hn : n ≤ cap), countEmptyAux (emptyTable cap) n hn = n
  | 0, _ => rfl | n + 1, hn => by unfold countEmptyAux; rw [countEmptyAux_empty cap n (by omega)]; simp [emptyTable]
theorem exists_empty_of_pos {cap : Nat} (t : Table cap) :
    ∀ n (hn : n ≤ cap), 0 < countEmptyAux t n hn → ∃ i : Fin cap, t i = .empty
  | 0, _, h => by simp [countEmptyAux] at h
  | n + 1, hn, h => by
    simp only [countEmptyAux] at h; by_cases he : t ⟨n, hn⟩ = .empty
    · exact ⟨⟨n, hn⟩, he⟩
    · simp only [he, ↓reduceIte, Nat.add_zero] at h; exact exists_empty_of_pos t n (by omega) h
theorem countEmptyAux_setSlot {cap : Nat} (t : Table cap) (idx : Fin cap) (s : Slot) :
    ∀ n (hn : n ≤ cap), countEmptyAux (setSlot t idx s) n hn + (if idx.val < n ∧ t idx = .empty then 1 else 0) =
      countEmptyAux t n hn + (if idx.val < n ∧ s = .empty then 1 else 0)
  | 0, _ => by simp [countEmptyAux]
  | n + 1, hn => by
    have ih := countEmptyAux_setSlot t idx s n (by omega); unfold countEmptyAux
    by_cases hEq : (⟨n, hn⟩ : Fin cap) = idx
    · subst hEq; simp only [Nat.lt_irrefl, false_and, ↓reduceIte, Nat.add_zero] at ih; simp only [Nat.lt_succ_self, true_and, setSlot, ↓reduceIte]; split <;> split <;> omega
    · have hNe : idx.val ≠ n := fun h => hEq (Fin.ext h.symm); have hIff : idx.val < n + 1 ↔ idx.val < n := (by omega); simp only [setSlot, hEq, ↓reduceIte, hIff]; split <;> omega

/-! ### Part 3: Linear & Robin-Hood Lookup, Invariants, and Soundness/Completeness -/
def findSlotAux {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int) : Nat → Nat → Option (Fin cap)
  | 0, _ => none
  | fuel + 1, d => match t (pFin hCap k d) with
    | .empty => none | .tombstone => findSlotAux hCap t k fuel (d + 1)
    | .occupied k' _ => if k' = k then some (pFin hCap k d) else findSlotAux hCap t k fuel (d + 1)
def findSlot {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int) : Option (Fin cap) := findSlotAux hCap t k cap 0
def lookupLinear {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int) : LookupRes :=
  match findSlot hCap t k with | none => .notFound | some idx => match t idx with | .occupied _ v => .found v | _ => .notFound
def lookupRHAux {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int) : Nat → Nat → LookupRes
  | 0, _ => .notFound
  | fuel + 1, d => match t (pFin hCap k d) with
    | .empty => .notFound | .tombstone => lookupRHAux hCap t k fuel (d + 1)
    | .occupied k' v => if k' = k then .found v
      else if psl cap k' (pFin hCap k d).val < d then .notFound else lookupRHAux hCap t k fuel (d + 1)
def lookupRH {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int) : LookupRes := lookupRHAux hCap t k cap 0
theorem findSlotAux_some {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int) :
    ∀ fuel d i, findSlotAux hCap t k fuel d = some i → ∃ v, t i = .occupied k v
  | 0, _, _, h => by cases h
  | fuel + 1, d, i, h => by
    simp only [findSlotAux] at h; cases hs : t (pFin hCap k d) with
    | empty => rw [hs] at h; cases h
    | tombstone => rw [hs] at h; exact findSlotAux_some hCap t k fuel (d + 1) i h
    | occupied k' v' =>
      rw [hs] at h; by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨v', hs⟩
      · simp only [hk, ↓reduceIte] at h; exact findSlotAux_some hCap t k fuel (d + 1) i h
/-- Unconditional missing-key soundness for linear probing (no table invariant needed). -/
theorem lookupLinear_missing {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int)
    (hMiss : ∀ i : Fin cap, ∀ v : Int, t i ≠ .occupied k v) : lookupLinear hCap t k = .notFound := by
  unfold lookupLinear; cases hf : findSlot hCap t k with
  | none => rfl | some idx => obtain ⟨v, hv⟩ := findSlotAux_some hCap t k cap 0 idx hf; exact absurd hv (hMiss idx v)
/-- Unconditional missing-key soundness for Robin-Hood probing (no table invariant needed). -/
theorem lookupRHAux_missing {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int)
    (hMiss : ∀ i : Fin cap, ∀ v : Int, t i ≠ .occupied k v) : ∀ fuel d, lookupRHAux hCap t k fuel d = .notFound
  | 0, _ => rfl
  | fuel + 1, d => by
    simp only [lookupRHAux]; cases hs : t (pFin hCap k d) with
    | empty => rfl | tombstone => exact lookupRHAux_missing hCap t k hMiss fuel (d + 1)
    | occupied k' v => have hne : k' ≠ k := fun h => hMiss _ v (h ▸ hs); simp only [hne, ↓reduceIte]; split; · rfl
                       exact lookupRHAux_missing hCap t k hMiss fuel (d + 1)
def KeyUnique {cap : Nat} (t : Table cap) : Prop :=
  ∀ (i j : Fin cap) (k v1 v2 : Int), t i = .occupied k v1 → t j = .occupied k v2 → i = j
def ChainInv {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int) (d : Nat) : Prop :=
  ∀ step < d, t (pFin hCap k step) ≠ .empty ∧ (∀ k' v', t (pFin hCap k step) = .occupied k' v' → step ≤ psl cap k' (pFin hCap k step).val)
structure RobinHoodTable {cap : Nat} (hCap : 0 < cap) (t : Table cap) : Prop where
  unique : KeyUnique t
  rhInv  : ∀ (i : Fin cap) (k v : Int), t i = .occupied k v → ChainInv hCap t k (psl cap k i.val)
theorem findSlotAux_present {cap : Nat} (hCap : 0 < cap) (t : Table cap) (hRH : RobinHoodTable hCap t)
    (i : Fin cap) (k v : Int) (hSlot : t i = .occupied k v) :
    ∀ fuel d, d ≤ psl cap k i.val → psl cap k i.val < d + fuel → findSlotAux hCap t k fuel d = some i
  | 0, _, _, hB => by omega
  | fuel + 1, d, hLe, hB => by
    simp only [findSlotAux]; by_cases hEq : d = psl cap k i.val
    · simp [hEq ▸ pFin_psl hCap k i, hSlot]
    · have ⟨hNe, _⟩ := hRH.rhInv i k v hSlot d (by omega); cases hs : t (pFin hCap k d) with
      | empty => exact absurd hs hNe
      | tombstone => exact findSlotAux_present hCap t hRH i k v hSlot fuel (d + 1) (by omega) (by omega)
      | occupied k' v' =>
        by_cases hk : k' = k
        · subst hk; simp [hRH.unique _ i k' v' v hs hSlot]
        · simp only [hk, ↓reduceIte]; exact findSlotAux_present hCap t hRH i k v hSlot fuel (d + 1) (by omega) (by omega)
theorem lookupRHAux_present {cap : Nat} (hCap : 0 < cap) (t : Table cap) (hRH : RobinHoodTable hCap t)
    (i : Fin cap) (k v : Int) (hSlot : t i = .occupied k v) :
    ∀ fuel d, d ≤ psl cap k i.val → psl cap k i.val < d + fuel → lookupRHAux hCap t k fuel d = .found v
  | 0, _, _, hB => by omega
  | fuel + 1, d, hLe, hB => by
    simp only [lookupRHAux]; by_cases hEq : d = psl cap k i.val
    · simp [hEq ▸ pFin_psl hCap k i, hSlot]
    · have ⟨hNe, hPsl⟩ := hRH.rhInv i k v hSlot d (by omega); cases hs : t (pFin hCap k d) with
      | empty => exact absurd hs hNe
      | tombstone => exact lookupRHAux_present hCap t hRH i k v hSlot fuel (d + 1) (by omega) (by omega)
      | occupied k' v' =>
        by_cases hk : k' = k
        · subst hk; have hji := hRH.unique _ i k' v' v hs hSlot; rw [hji, hSlot] at hs; injection hs with _ hv; simp [hv]
        · have hNotLt : ¬ psl cap k' (pFin hCap k d).val < d := by have := hPsl k' v' hs; omega
          simp only [hk, hNotLt, ↓reduceIte]; exact lookupRHAux_present hCap t hRH i k v hSlot fuel (d + 1) (by omega) (by omega)

/-! ### Part 4: Abstract Map Semantics, Tombstone Delete, and Robin-Hood Insert -/
inductive MapOp where | insert (k : Int) (v : Int) | delete (k : Int) deriving DecidableEq, Repr
def specStep (m : Int → LookupRes) : MapOp → Int → LookupRes
  | .insert k v, q => if q = k then .found v else m q | .delete k, q => if q = k then .notFound else m q
def specEval (ops : List MapOp) : Int → LookupRes := ops.foldl specStep (fun _ => .notFound)
def countInserts : List MapOp → Nat | [] => 0 | .insert _ _ :: r => 1 + countInserts r | .delete _ :: r => countInserts r
def Simulates {cap : Nat} (t : Table cap) (m : Int → LookupRes) : Prop :=
  ∀ k v, (∃ i : Fin cap, t i = .occupied k v) ↔ m k = .found v
theorem simulates_lookup_eq {cap : Nat} (hCap : 0 < cap) (t : Table cap) (m : Int → LookupRes)
    (hRH : RobinHoodTable hCap t) (hSim : Simulates t m) (q : Int) :
    lookupRH hCap t q = m q ∧ lookupLinear hCap t q = m q := by
  cases hm : m q with
  | found v =>
    obtain ⟨i, hi⟩ := (hSim q v).mpr hm
    have hF := findSlotAux_present hCap t hRH i q v hi cap 0 (Nat.zero_le _) (by rw [Nat.zero_add]; exact psl_lt cap hCap q i.val)
    exact ⟨lookupRHAux_present hCap t hRH i q v hi cap 0 (Nat.zero_le _) (by rw [Nat.zero_add]; exact psl_lt cap hCap q i.val), by unfold lookupLinear findSlot; rw [hF]; simp [hi]⟩
  | notFound =>
    have hMiss : ∀ i v, t i ≠ .occupied q v := fun i v hi => by have hEq := (hSim q v).mp ⟨i, hi⟩; rw [hm] at hEq; cases hEq
    exact ⟨lookupRHAux_missing hCap t q hMiss cap 0, lookupLinear_missing hCap t q hMiss⟩
private theorem rhTable_setSlot_fresh {cap : Nat} (hCap : 0 < cap) (t : Table cap) (curK curV : Int) (curD : Nat)
    (hRH : RobinHoodTable hCap t) (hMiss : ∀ i : Fin cap, ∀ v' : Int, t i ≠ .occupied curK v')
    (hChain : ChainInv hCap t curK curD) (hCurLt : curD < cap)
    (hSlotCond : t (pFin hCap curK curD) = .empty ∨
      ∃ k' v', t (pFin hCap curK curD) = .occupied k' v' ∧ psl cap k' (pFin hCap curK curD).val < curD) :
    RobinHoodTable hCap (setSlot t (pFin hCap curK curD) (.occupied curK curV)) := by
  refine ⟨?_, ?_⟩
  · intro i j k' v1 v2 h1 h2; simp only [setSlot] at h1 h2
    by_cases hi : i = pFin hCap curK curD <;> by_cases hj : j = pFin hCap curK curD
    · rw [hi, hj]
    · simp only [hi, hj, ↓reduceIte] at h1 h2; injection h1 with hk _; subst hk; exact absurd h2 (hMiss j v2)
    · simp only [hi, hj, ↓reduceIte] at h1 h2; injection h2 with hk _; subst hk; exact absurd h1 (hMiss i v1)
    · simp only [hi, hj, ↓reduceIte] at h1 h2; exact hRH.unique i j k' v1 v2 h1 h2
  · intro i k1 v1 hi step hStep; simp only [setSlot] at hi; by_cases hEq : i = pFin hCap curK curD
    · subst hEq; simp only [↓reduceIte] at hi; injection hi with hk _; subst hk
      rw [show psl cap curK (pFin hCap curK curD).val = curD from psl_probeIdx cap hCap curK curD hCurLt] at hStep
      have ⟨hNe, hP⟩ := hChain step hStep
      have hjNe : pFin hCap curK step ≠ pFin hCap curK curD := fun hji => by
        have := probeIdx_inj cap hCap (home cap curK) step curD (by omega) hCurLt (congrArg Fin.val hji); omega
      simp only [setSlot, hjNe, ↓reduceIte]; exact ⟨hNe, hP⟩
    · simp only [hEq, ↓reduceIte] at hi; have ⟨hNe, hP⟩ := hRH.rhInv i k1 v1 hi step hStep
      by_cases hj : pFin hCap k1 step = pFin hCap curK curD
      · simp only [setSlot, hj, ↓reduceIte]; rcases hSlotCond with hEmp | ⟨k', v', hOcc, hPslLt⟩
        · exact absurd (hj ▸ hEmp) hNe
        · refine ⟨(by intro h; cases h), fun k2 v2 h2 => ?_⟩; injection h2 with hk _; subst hk; have h1 := hP k' v' (hj ▸ hOcc); rw [hj] at h1; have : psl cap curK (pFin hCap curK curD).val = curD := psl_probeIdx cap hCap curK curD hCurLt; omega
      · simp only [setSlot, hj, ↓reduceIte]; exact ⟨hNe, hP⟩
private theorem simulates_setSlot {cap : Nat} (t : Table cap) (m' : Int → LookupRes) (idx : Fin cap) (s : Slot)
    (hHit : ∀ q v, s = .occupied q v → m' q = .found v)
    (hOther : ∀ q v, s ≠ .occupied q v → (m' q = .found v ↔ ∃ i, i ≠ idx ∧ t i = .occupied q v)) :
    Simulates (setSlot t idx s) m' := fun q v => by
  by_cases hs : s = .occupied q v
  · exact ⟨fun _ => hHit q v hs, fun _ => ⟨idx, by simp [setSlot, hs]⟩⟩
  · rw [hOther q v hs]; constructor
    · rintro ⟨i, hi⟩; simp only [setSlot] at hi; by_cases hEq : i = idx
      · simp only [hEq, ↓reduceIte] at hi; exact absurd hi hs
      · simp only [hEq, ↓reduceIte] at hi; exact ⟨i, hEq, hi⟩
    · rintro ⟨i, hne, hi⟩; exact ⟨i, by simp [setSlot, hne, hi]⟩
private theorem simulates_insert_at {cap : Nat} (t : Table cap) (m : Int → LookupRes) (idx : Fin cap) (k v : Int)
    (hSim : Simulates t m) (hNoDup : ∀ i v', i ≠ idx → t i ≠ .occupied k v')
    (hNoOther : ∀ q v', q ≠ k → t idx ≠ .occupied q v') :
    Simulates (setSlot t idx (.occupied k v)) (specStep m (.insert k v)) :=
  simulates_setSlot t _ idx (.occupied k v) (fun q v' h => by injection h with hk hv; subst hk hv; simp [specStep])
    (fun q v' hs => by
      simp only [specStep]; by_cases hq : q = k
      · subst hq; simp only [↓reduceIte]
        exact ⟨(fun h => by injection h with hv; exact absurd (by rw [hv]) hs), fun ⟨i, hne, hi⟩ => absurd hi (hNoDup i v' hne)⟩
      · simp only [hq, ↓reduceIte]; rw [← hSim q v']
        exact ⟨fun ⟨i, hi⟩ => ⟨i, (fun h => hNoOther q v' hq (h ▸ hi)), hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩)
def deleteKey {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int) : Table cap :=
  match findSlot hCap t k with | none => t | some idx => setSlot t idx .tombstone
theorem deleteKey_preserves {cap : Nat} (hCap : 0 < cap) (t : Table cap) (m : Int → LookupRes)
    (k : Int) (hRH : RobinHoodTable hCap t) (hSim : Simulates t m) :
    RobinHoodTable hCap (deleteKey hCap t k) ∧ Simulates (deleteKey hCap t k) (specStep m (.delete k)) ∧
    numEmpty (deleteKey hCap t k) = numEmpty t := by
  unfold deleteKey; cases hf : findSlot hCap t k with
  | none =>
    refine ⟨hRH, fun q v => ?_, rfl⟩; simp only [specStep]; by_cases hq : q = k
    · subst hq; simp only [↓reduceIte]; refine ⟨fun ⟨i, hi⟩ => ?_, fun h => by cases h⟩
      have hS := findSlotAux_present hCap t hRH i q v hi cap 0 (Nat.zero_le _) (by rw [Nat.zero_add]; exact psl_lt cap hCap q i.val)
      rw [findSlot, hS] at hf; cases hf
    · simp only [hq, ↓reduceIte]; exact hSim q v
  | some idx =>
    obtain ⟨v0, hv0⟩ := findSlotAux_some hCap t k cap 0 idx hf
    have hTombNe : Slot.tombstone ≠ .empty := by intro h; cases h
    have hCnt := countEmptyAux_setSlot t idx .tombstone cap (Nat.le_refl _)
    refine ⟨⟨?_, ?_⟩, simulates_setSlot t _ idx .tombstone (fun _ _ h => by cases h) ?_,
      by simp only [numEmpty]; simp [hv0, hTombNe] at hCnt; exact hCnt⟩
    · intro i j k' v1 v2 h1 h2; simp only [setSlot] at h1 h2; split at h1; · cases h1
      split at h2; · cases h2
      exact hRH.unique i j k' v1 v2 h1 h2
    · intro i k' v' hi step hStep; simp only [setSlot] at hi; split at hi; · cases hi
      have ⟨hNe, hPsl⟩ := hRH.rhInv i k' v' hi step hStep; simp only [setSlot]; split; · exact ⟨hTombNe, fun _ _ h => by cases h⟩
      exact ⟨hNe, hPsl⟩
    · intro q v _; simp only [specStep]; by_cases hq : q = k
      · subst hq; simp only [↓reduceIte]; exact ⟨(fun h => by cases h), fun ⟨i, hne, hi⟩ => absurd (hRH.unique i idx q v v0 hi hv0) hne⟩
      · simp only [hq, ↓reduceIte]; rw [← hSim q v]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, (fun h => by subst h; rw [hv0] at hi; injection hi with hk; exact hq hk.symm), hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
def insertRHAux {cap : Nat} (hCap : 0 < cap) (t : Table cap) : Nat → Int → Int → Nat → Table cap
  | 0, _, _, _ => t
  | fuel + 1, curK, curV, curD => match t (pFin hCap curK curD) with
    | .empty => setSlot t (pFin hCap curK curD) (.occupied curK curV)
    | .tombstone => insertRHAux hCap t fuel curK curV (curD + 1)
    | .occupied k' v' => let p' := psl cap k' (pFin hCap curK curD).val; if p' < curD then insertRHAux hCap (setSlot t (pFin hCap curK curD) (.occupied curK curV)) fuel k' v' (p' + 1) else insertRHAux hCap t fuel curK curV (curD + 1)
def insertRH {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k v : Int) : Table cap :=
  match findSlot hCap t k with | some idx => setSlot t idx (.occupied k v) | none => insertRHAux hCap t cap k v 0
private theorem next_curD_lt {cap : Nat} (hCap : 0 < cap) (t : Table cap) (curK : Int)
    (curD s : Nat) (hCurLt : curD < cap) (hChain' : ChainInv hCap t curK (curD + 1))
    (hEmpAt : t (pFin hCap curK (curD + s)) = .empty) : curD + 1 < cap :=
  match Nat.lt_or_ge (curD + 1) cap with
  | .inl h => h
  | .inr hGe => False.elim <| by
    have hMod : probeIdx cap (home cap curK) ((curD + s) % cap) = probeIdx cap (home cap curK) (curD + s) := by unfold probeIdx; rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
    have hCont := (hChain' ((curD + s) % cap) (by have := Nat.mod_lt (curD + s) hCap; omega)).1
    rw [show pFin hCap curK ((curD + s) % cap) = pFin hCap curK (curD + s) from Fin.ext hMod] at hCont; exact hCont hEmpAt
theorem insertRHAux_preserves {cap : Nat} (hCap : 0 < cap) (fuel : Nat) :
    ∀ (t : Table cap) (m : Int → LookupRes) (curK curV : Int) (curD : Nat),
      RobinHoodTable hCap t → Simulates t m → (∀ i : Fin cap, ∀ v : Int, t i ≠ .occupied curK v) →
      ChainInv hCap t curK curD → curD < cap → (∃ s < fuel, t (pFin hCap curK (curD + s)) = .empty) →
      let t' := insertRHAux hCap t fuel curK curV curD
      RobinHoodTable hCap t' ∧ Simulates t' (specStep m (.insert curK curV)) ∧ numEmpty t - 1 ≤ numEmpty t' := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ ⟨_, hs, _⟩; omega
  | succ fuel ih =>
    intro t m curK curV curD hRH hSim hMiss hChain hCurLt ⟨s, hsLt, hEmpAt⟩
    simp only [insertRHAux]; cases hSlot : t (pFin hCap curK curD) with
    | empty =>
      dsimp only; have hCnt := countEmptyAux_setSlot t (pFin hCap curK curD) (.occupied curK curV) cap (Nat.le_refl _)
      exact ⟨rhTable_setSlot_fresh hCap t curK curV curD hRH hMiss hChain hCurLt (Or.inl hSlot),
        simulates_insert_at t m (pFin hCap curK curD) curK curV hSim (fun i v' _ => hMiss i v') (fun _ _ _ h => by rw [hSlot] at h; cases h),
        by simp only [numEmpty]; split at hCnt <;> split at hCnt <;> omega⟩
    | tombstone =>
      dsimp only
      have hsPos : 0 < s := by cases s with | zero => rw [Nat.add_zero] at hEmpAt; rw [hEmpAt] at hSlot; cases hSlot | succ _ => exact Nat.succ_pos _
      have hChain' : ChainInv hCap t curK (curD + 1) := fun step hStep => by
        by_cases hEq : step = curD
        · subst hEq; rw [hSlot]; exact ⟨(by intro h; cases h), fun _ _ h => by cases h⟩
        · exact hChain step (by omega)
      exact ih t m curK curV (curD + 1) hRH hSim hMiss hChain' (next_curD_lt hCap t curK curD s hCurLt hChain' hEmpAt) ⟨s - 1, by omega, by rw [show curD + 1 + (s - 1) = curD + s by omega]; exact hEmpAt⟩
    | occupied k' v' =>
      dsimp only
      have hsPos : 0 < s := by cases s with | zero => rw [Nat.add_zero] at hEmpAt; rw [hEmpAt] at hSlot; cases hSlot | succ _ => exact Nat.succ_pos _
      by_cases hSwap : psl cap k' (pFin hCap curK curD).val < curD
      · simp only [hSwap, ↓reduceIte]
        let t1 := setSlot t (pFin hCap curK curD) (.occupied curK curV)
        have hKNe : curK ≠ k' := fun h => hMiss (pFin hCap curK curD) v' (h ▸ hSlot)
        have hRH1 := rhTable_setSlot_fresh hCap t curK curV curD hRH hMiss hChain hCurLt (Or.inr ⟨k', v', hSlot, hSwap⟩)
        have hMiss1 : ∀ i : Fin cap, ∀ v : Int, t1 i ≠ .occupied k' v := fun i v hi => by
          simp only [t1, setSlot] at hi; by_cases hEq : i = pFin hCap curK curD
          · simp only [hEq, ↓reduceIte] at hi; injection hi with hk _; exact hKNe hk
          · simp only [hEq, ↓reduceIte] at hi; exact hEq (hRH.unique i (pFin hCap curK curD) k' v v' hi hSlot)
        let m1 : Int → LookupRes := fun q => if q = k' then .notFound else if q = curK then .found curV else m q
        have hSim1 : Simulates t1 m1 := simulates_setSlot t m1 (pFin hCap curK curD) (.occupied curK curV)
          (fun q v h => by injection h with hk hv; subst hk hv; simp [m1, hKNe])
          (fun q v hs => by
            simp only [m1]; by_cases hqk' : q = k'
            · subst hqk'; simp only [↓reduceIte]
              exact ⟨(fun h => by cases h), fun ⟨i, hne, hi⟩ => absurd (hRH.unique i (pFin hCap curK curD) q v v' hi hSlot) hne⟩
            · simp only [hqk', ↓reduceIte]; by_cases hqK : q = curK
              · subst hqK; simp only [↓reduceIte]
                exact ⟨(fun h => by injection h with hv; exact absurd (by rw [hv]) hs), fun ⟨i, _, hi⟩ => absurd hi (hMiss i v)⟩
              · simp only [hqK, ↓reduceIte]; rw [← hSim q v]
                exact ⟨fun ⟨i, hi⟩ => ⟨i, (fun h => by subst h; rw [hSlot] at hi; injection hi with hk; exact hqk' hk.symm), hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩)
        have hChain1 : ChainInv hCap t1 k' (psl cap k' (pFin hCap curK curD).val + 1) := fun step hStep => by
          by_cases hEq : step = psl cap k' (pFin hCap curK curD).val
          · subst hEq; have hj := pFin_psl hCap k' (pFin hCap curK curD)
            simp only [t1, setSlot, hj, ↓reduceIte]; refine ⟨(by intro h; cases h), fun k2 v2 h2 => ?_⟩
            injection h2 with hk _; subst hk; have : psl cap curK (pFin hCap curK curD).val = curD := psl_probeIdx cap hCap curK curD hCurLt; omega
          · have ⟨hNe, hP⟩ := hRH.rhInv (pFin hCap curK curD) k' v' hSlot step (by omega)
            have hjNe : pFin hCap k' step ≠ pFin hCap curK curD := fun hji => by
              have hVal : probeIdx cap (home cap k') step = probeIdx cap (home cap k') (psl cap k' (pFin hCap curK curD).val) := by
                rw [probeIdx_home_psl cap hCap k' (pFin hCap curK curD).val (pFin hCap curK curD).isLt]; exact congrArg Fin.val hji
              have := probeIdx_inj cap hCap (home cap k') step (psl cap k' (pFin hCap curK curD).val) (by omega) (by omega) hVal; omega
            simp only [t1, setSlot, hjNe, ↓reduceIte]; exact ⟨hNe, hP⟩
        have hShift : ∀ d, probeIdx cap (home cap k') (psl cap k' (pFin hCap curK curD).val + d) = probeIdx cap (home cap curK) (curD + d) := fun d => by
          induction d with | zero => exact probeIdx_home_psl cap hCap k' (pFin hCap curK curD).val (pFin hCap curK curD).isLt | succ d ihd => exact probeIdx_succ_eq cap _ _ _ _ ihd
        have hEmp1 : ∃ s' < fuel, t1 (pFin hCap k' (psl cap k' (pFin hCap curK curD).val + 1 + s')) = .empty := ⟨s - 1, by omega, by
          rw [show pFin hCap k' (psl cap k' (pFin hCap curK curD).val + 1 + (s - 1)) = pFin hCap curK (curD + s) from
                Fin.ext (by rw [show psl cap k' (pFin hCap curK curD).val + 1 + (s - 1) = psl cap k' (pFin hCap curK curD).val + s by omega]; exact hShift s)]
          have hNeIdx : pFin hCap curK (curD + s) ≠ pFin hCap curK curD := fun h => by rw [h] at hEmpAt; rw [hSlot] at hEmpAt; cases hEmpAt
          simp [t1, setSlot, hNeIdx, hEmpAt]⟩
        have hCnt := countEmptyAux_setSlot t (pFin hCap curK curD) (.occupied curK curV) cap (Nat.le_refl _)
        have hNumEq : numEmpty t1 = numEmpty t := by simp only [numEmpty, t1]; simp [hSlot] at hCnt; exact hCnt
        have hRes := ih t1 m1 k' v' (psl cap k' (pFin hCap curK curD).val + 1) hRH1 hSim1 hMiss1 hChain1 (by omega) hEmp1
        have hSpecEq : specStep m1 (.insert k' v') = specStep m (.insert curK curV) := by
          funext q; simp only [specStep, m1]; by_cases hqk' : q = k'
          · subst hqk'; have hmk' := (hSim q v').mp ⟨pFin hCap curK curD, hSlot⟩; simp [Ne.symm hKNe, hmk']
          · simp [hqk']
        rw [hSpecEq, hNumEq] at hRes; exact hRes
      · simp only [hSwap, ↓reduceIte]
        have hChain' : ChainInv hCap t curK (curD + 1) := fun step hStep => by
          by_cases hEq : step = curD
          · subst hEq; rw [hSlot]; refine ⟨(by intro h; cases h), fun k2 v2 h2 => ?_⟩; injection h2 with hk _; subst hk; omega
          · exact hChain step (by omega)
        exact ih t m curK curV (curD + 1) hRH hSim hMiss hChain' (next_curD_lt hCap t curK curD s hCurLt hChain' hEmpAt) ⟨s - 1, by omega, by rw [show curD + 1 + (s - 1) = curD + s by omega]; exact hEmpAt⟩
theorem insertRH_preserves {cap : Nat} (hCap : 0 < cap) (t : Table cap) (m : Int → LookupRes)
    (k v : Int) (hRH : RobinHoodTable hCap t) (hSim : Simulates t m) (hEmpty : 0 < numEmpty t) :
    RobinHoodTable hCap (insertRH hCap t k v) ∧ Simulates (insertRH hCap t k v) (specStep m (.insert k v)) ∧
    numEmpty t - 1 ≤ numEmpty (insertRH hCap t k v) := by
  unfold insertRH; cases hf : findSlot hCap t k with
  | some idx =>
    dsimp only; obtain ⟨v0, hv0⟩ := findSlotAux_some hCap t k cap 0 idx hf
    have hNewNe : Slot.occupied k v ≠ .empty := by intro h; cases h
    have hCnt := countEmptyAux_setSlot t idx (.occupied k v) cap (Nat.le_refl _)
    have hNum : numEmpty (setSlot t idx (.occupied k v)) = numEmpty t := by simp only [numEmpty]; simp [hv0, hNewNe] at hCnt; exact hCnt
    refine ⟨⟨?_, ?_⟩, simulates_insert_at t m idx k v hSim (fun i v' hne hi => hne (hRH.unique i idx k v' v0 hi hv0))
      (fun q v' hq h => by rw [hv0] at h; injection h with hk; exact hq hk.symm), by omega⟩
    · intro i j k' v1 v2 h1 h2; simp only [setSlot] at h1 h2; by_cases hi : i = idx <;> by_cases hj : j = idx
      · rw [hi, hj]
      · simp only [hi, hj, ↓reduceIte] at h1 h2; injection h1 with hk _; subst hk; rw [hi]; exact hRH.unique idx j k v0 v2 hv0 h2
      · simp only [hi, hj, ↓reduceIte] at h1 h2; injection h2 with hk _; subst hk; rw [hj]; exact hRH.unique i idx k v1 v0 h1 hv0
      · simp only [hi, hj, ↓reduceIte] at h1 h2; exact hRH.unique i j k' v1 v2 h1 h2
    · intro i k' v' hi step hStep
      have ⟨vOld, hvOld⟩ : ∃ vOld, t i = .occupied k' vOld := by
        simp only [setSlot] at hi; by_cases hEq : i = idx
        · subst hEq; simp only [↓reduceIte] at hi; injection hi with hk _; subst hk; exact ⟨v0, hv0⟩
        · simp only [hEq, ↓reduceIte] at hi; exact ⟨v', hi⟩
      have ⟨hNe, hP⟩ := hRH.rhInv i k' vOld hvOld step hStep; by_cases hj : pFin hCap k' step = idx
      · simp only [setSlot, hj, ↓reduceIte]; refine ⟨hNewNe, fun k2 v2 h2 => ?_⟩
        injection h2 with hk _; subst hk; rw [← hj]; exact hP k v0 (hj ▸ hv0)
      · simp only [setSlot, hj, ↓reduceIte]; exact ⟨hNe, hP⟩
  | none =>
    dsimp only
    have hMiss : ∀ i : Fin cap, ∀ v' : Int, t i ≠ .occupied k v' := fun i v' hi => by
      have hS := findSlotAux_present hCap t hRH i k v' hi cap 0 (Nat.zero_le _) (by rw [Nat.zero_add]; exact psl_lt cap hCap k i.val)
      rw [findSlot, hS] at hf; cases hf
    obtain ⟨eIdx, heSlot⟩ := exists_empty_of_pos t cap (Nat.le_refl _) hEmpty
    exact insertRHAux_preserves hCap cap t m k v 0 hRH hSim hMiss (fun _ h => by omega) hCap
      ⟨psl cap k eIdx.val, psl_lt cap hCap k eIdx.val, by rw [Nat.zero_add, pFin_psl]; exact heSlot⟩

/-! ### Part 5: Arbitrary Insert/Delete Sequences & Consecutive-Key Master Theorems -/
def execOp {cap : Nat} (hCap : 0 < cap) (t : Table cap) : MapOp → Table cap
  | .insert k v => insertRH hCap t k v | .delete k => deleteKey hCap t k
def execOps {cap : Nat} (hCap : 0 < cap) (t : Table cap) (ops : List MapOp) : Table cap := ops.foldl (execOp hCap) t
theorem execOps_preserves {cap : Nat} (hCap : 0 < cap) (ops : List MapOp) :
    ∀ (t : Table cap) (m : Int → LookupRes), RobinHoodTable hCap t → Simulates t m → countInserts ops < numEmpty t →
      RobinHoodTable hCap (execOps hCap t ops) ∧ Simulates (execOps hCap t ops) (ops.foldl specStep m) := by
  induction ops with
  | nil => intro t m hRH hSim _; exact ⟨hRH, hSim⟩
  | cons op rest ih =>
    intro t m hRH hSim hFit; cases op with
    | insert k v =>
      simp only [countInserts] at hFit; have ⟨h1, h2, h3⟩ := insertRH_preserves hCap t m k v hRH hSim (by omega)
      exact ih (insertRH hCap t k v) (specStep m (.insert k v)) h1 h2 (by omega)
    | delete k =>
      simp only [countInserts] at hFit; have ⟨h1, h2, h3⟩ := deleteKey_preserves hCap t m k hRH hSim
      exact ih (deleteKey hCap t k) (specStep m (.delete k)) h1 h2 (by omega)
theorem master_ops_lookup_exact (cap : Nat) (hCap : 0 < cap) (ops : List MapOp) (hFit : countInserts ops < cap) (q : Int) :
    let t := execOps hCap (emptyTable cap) ops
    lookupRH hCap t q = specEval ops q ∧ lookupLinear hCap t q = specEval ops q := by
  have hEmp : countInserts ops < numEmpty (emptyTable cap) := by rw [numEmpty, countEmptyAux_empty]; exact hFit
  have ⟨hRH, hSim⟩ := execOps_preserves hCap ops (emptyTable cap) (fun _ => .notFound)
    ⟨fun _ _ _ _ _ h => by simp [emptyTable] at h, fun _ _ _ h => by simp [emptyTable] at h⟩
    (fun _ _ => ⟨fun ⟨_, h⟩ => by simp [emptyTable] at h, fun h => by cases h⟩) hEmp
  exact simulates_lookup_eq hCap _ _ hRH hSim q
theorem master_missing_key_always_notFound (cap : Nat) (hCap : 0 < cap) (nfTag : Nat) (hNfPos : 0 < nfTag)
    (ops : List MapOp) (hFit : countInserts ops < cap) (q : Int) (hMissing : specEval ops q = .notFound) :
    let t := execOps hCap (emptyTable cap) ops
    lookupRH hCap t q = .notFound ∧ lookupLinear hCap t q = .notFound ∧
    encodeRes nfTag (lookupRH hCap t q) = mkNotFound nfTag ∧ encodeRes nfTag (lookupRH hCap t q) ≠ mkHit 0 ∧
    (∀ neighborVal : Int, encodeRes nfTag (lookupRH hCap t q) ≠ mkHit neighborVal) := by
  have ⟨h1, h2⟩ := master_ops_lookup_exact cap hCap ops hFit q; rw [hMissing] at h1 h2
  exact ⟨h1, h2, by rw [h1]; rfl, by rw [h1]; exact notFound_ne_any_hit nfTag hNfPos 0,
    fun nv => by rw [h1]; exact notFound_ne_any_hit nfTag hNfPos nv⟩
def consecInsertOps (base : Int) : List Int → List MapOp
  | [] => [] | v :: vs => .insert base v :: consecInsertOps (base + 1) vs
theorem master_consecutive_keys_missing_and_holes (cap : Nat) (hCap : 0 < cap) (nfTag : Nat) (hNfPos : 0 < nfTag)
    (base : Int) (vals : List Int) (tailOps : List MapOp)
    (hFit : countInserts (consecInsertOps base vals ++ tailOps) < cap)
    (q : Int) (hMissing : specEval (consecInsertOps base vals ++ tailOps) q = .notFound) :
    let t := execOps hCap (emptyTable cap) (consecInsertOps base vals ++ tailOps)
    encodeRes nfTag (lookupRH hCap t q) = mkNotFound nfTag ∧ encodeRes nfTag (lookupRH hCap t q) ≠ mkHit 0 ∧
    (∀ vPrev vNext : Int, specEval (consecInsertOps base vals ++ tailOps) (q - 1) = .found vPrev →
      specEval (consecInsertOps base vals ++ tailOps) (q + 1) = .found vNext →
      encodeRes nfTag (lookupRH hCap t q) ≠ mkHit vPrev ∧ encodeRes nfTag (lookupRH hCap t q) ≠ mkHit vNext) := by
  have ⟨_, _, hEnc, hNeZero, hNeAny⟩ := master_missing_key_always_notFound cap hCap nfTag hNfPos (consecInsertOps base vals ++ tailOps) hFit q hMissing
  exact ⟨hEnc, hNeZero, fun vPrev vNext _ _ => ⟨hNeAny vPrev, hNeAny vNext⟩⟩

/-! ### Part 6: Negative-Control Counterexamples (`CE1`–`CE3`) & Axiom Audit -/
theorem ce1_zero_default_aliases_stored_zero :
    let t := insertRH (Nat.zero_lt_succ 3) (emptyTable 4) 1 0
    lookupRH (Nat.zero_lt_succ 3) t 1 = .found 0 ∧ lookupRH (Nat.zero_lt_succ 3) t 2 = .notFound ∧
    (match lookupRH (Nat.zero_lt_succ 3) t 2 with | .found v => v | .notFound => 0) = (match lookupRH (Nat.zero_lt_succ 3) t 1 with | .found v => v | .notFound => 0) := by decide
def buggyStopOnTombstone {cap : Nat} (hCap : 0 < cap) (t : Table cap) (k : Int) : Nat → Nat → LookupRes
  | 0, _ => .notFound
  | fuel + 1, d => match t (pFin hCap k d) with
    | .empty => .notFound | .tombstone => .notFound
    | .occupied k' v => if k' = k then .found v else buggyStopOnTombstone hCap t k fuel (d + 1)
theorem ce2_stopping_on_tombstone_loses_live_key :
    let t := execOps (Nat.zero_lt_succ 3) (emptyTable 4) [.insert 0 10, .insert 4 20, .delete 0]
    lookupRH (Nat.zero_lt_succ 3) t 4 = .found 20 ∧ buggyStopOnTombstone (Nat.zero_lt_succ 3) t 4 4 0 = .notFound := by decide
theorem ce3_naive_tombstone_reuse_breaks_robin_hood :
    let t0 := execOps (Nat.zero_lt_succ 3) (emptyTable 4) [.insert 0 10, .insert 4 20, .insert 8 30, .delete 4]
    let tBuggy := setSlot t0 ⟨1, by omega⟩ (.occupied 1 99)
    tBuggy ⟨2, by omega⟩ = .occupied 8 30 ∧ lookupRH (Nat.zero_lt_succ 3) tBuggy 8 = .notFound := by decide

/-- info: 'ZedVerify.W101MapRobinHoodLookup.master_ops_lookup_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.W101MapRobinHoodLookup.master_ops_lookup_exact
/-- info: 'ZedVerify.W101MapRobinHoodLookup.master_missing_key_always_notFound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.W101MapRobinHoodLookup.master_missing_key_always_notFound
/-- info: 'ZedVerify.W101MapRobinHoodLookup.master_consecutive_keys_missing_and_holes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.W101MapRobinHoodLookup.master_consecutive_keys_missing_and_holes
/-- info: 'ZedVerify.W101MapRobinHoodLookup.ce1_zero_default_aliases_stored_zero' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.W101MapRobinHoodLookup.ce1_zero_default_aliases_stored_zero
/-- info: 'ZedVerify.W101MapRobinHoodLookup.ce2_stopping_on_tombstone_loses_live_key' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.W101MapRobinHoodLookup.ce2_stopping_on_tombstone_loses_live_key
/-- info: 'ZedVerify.W101MapRobinHoodLookup.ce3_naive_tombstone_reuse_breaks_robin_hood' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.W101MapRobinHoodLookup.ce3_naive_tombstone_reuse_breaks_robin_hood
end ZedVerify.W101MapRobinHoodLookup
