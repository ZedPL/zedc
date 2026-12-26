/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  S87 Consecutive-Key & Sparse Map Missing-Key Lookup Totality and Completeness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/AuditS87ConsecutiveMapMissingKeySound.lean
  Grounded in:
    - zed/selfhost/stage1_driver/lower_display.zed (`finish_display_lit` -> `s1_map_mark_display(mp, 0)`)
    - zed/selfhost/stage1_driver/lower_surface.zed (`lower_map_index` -> `s1_map_index_get`, static `V | #notFound`)
    - zed/selfhost/stage1_driver/rt_shim.c (`S1MapNode`, `s1_map_mark_display`, `s1_map_find_node`,
      `s1_map_get`, `s1_map_index_get`)
    - zed/selfhost/stage1_driver/tests/audit_claude_s87_c56_c54_c57_codex_t12_rt_rtg_tests.zed (`test_s87_ir_and_runtime`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Runtime `S1Word`, Positive Discriminator Tags (`nfTag`, `oobTag`), and
             Display-Map Flag Metadata (`s1_map_mark_display`)
    Part 2 — Sparse Persistent BST Map (`S1MapNode`), Strict BST Invariant (`IsBST`),
             Domain Membership (`inDom`), and `s1_map_get` / `s1_map_index_get`
             Totality, Completeness, Zero-Value Non-Aliasing, and Neighbor Non-Aliasing
    Part 3 — Persistent BST Insertion (`mapSet`), Display-Map Literal Lowering
             (`finishDisplayLit`), and Consecutive-Key Display Map Completeness
    Part 4 — Dense / Consecutive-Key Direct-Index Map (`DenseMap`), Out-of-Range &
             Hole Handling, and Exact Lookup Bisimulation with Sparse BST Maps
    Part 5 — Static Type Soundness (`V | #notFound`) and Match / `else #notFound`
             Exhaustiveness & Completeness
    Part 6 — Constructive Negative-Control Counterexample Theorems (`CE1`–`CE6`) Proving
             Soundness Breaks When Preconditions Are Violated
    Part 7 — Master S87 Soundness Theorem & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/AuditS87ConsecutiveMapMissingKeySound.lean
-/

namespace ZedVerify.AuditS87ConsecutiveMapMissingKeySound

/-! ============================================================================
    Part 1: Runtime `S1Word`, Positive Discriminator Tags, and Display Flags
    ============================================================================ -/

/-- Runtime 2-word tagged value (`S1Word { int64_t tag; int64_t val; }`).
    `tag = 0` denotes a non-atom payload value `V`; `tag > 0` denotes an interned atom. -/
structure S1Word where
  tag     : Nat
  payload : Int
  deriving DecidableEq, Repr

/-- Canonical non-atom hit word `{ tag = 0, payload = v }`. -/
def mkHit (v : Int) : S1Word := { tag := 0, payload := v }

/-- Canonical `#notFound` miss word `{ tag = nfTag, payload = 0 }`. -/
def mkNotFound (nfTag : Nat) : S1Word := { tag := nfTag, payload := 0 }

/-- Canonical `#outOfBounds` miss word `{ tag = oobTag, payload = 0 }`. -/
def mkOutOfBounds (oobTag : Nat) : S1Word := { tag := oobTag, payload := 0 }

/-- Well-formed runtime atom tag configuration for map lookups:
    both `#notFound` and `#outOfBounds` have strictly positive, distinct tags. -/
structure TagConfig where
  nfTag  : Nat
  oobTag : Nat
  nfPos  : 0 < nfTag
  oobPos : 0 < oobTag
  distinct : nfTag ≠ oobTag

/-- Runtime map header flags (`S1MapNode` header aux bits in `rt_shim.c`).
    - `isDisplay` corresponds to `S1_MAP_FLAG_DISPLAY` (bit `8u`).
    - `isOobMode` models the forbidden pre-S87 bit `4u` that caused consecutive-int
      display maps to return `#outOfBounds` instead of `#notFound`. -/
structure MapFlags where
  kvRc      : Nat
  isDisplay : Bool
  isOobMode : Bool
  deriving DecidableEq, Repr

/-- Post-S87 `s1_map_mark_display(m_ptr, is_int_key)` in `rt_shim.c`:
    ignores `is_int_key`, sets `S1_MAP_FLAG_DISPLAY`, and NEVER sets `isOobMode`. -/
def s1MapMarkDisplay (f : MapFlags) (_isIntKey : Bool) : MapFlags :=
  { kvRc := f.kvRc, isDisplay := true, isOobMode := false }

theorem s1MapMarkDisplay_never_oob (f : MapFlags) (isIntKey : Bool) :
    (s1MapMarkDisplay f isIntKey).isOobMode = false := rfl

theorem mkHit_ne_mkNotFound {nfTag : Nat} (hpos : 0 < nfTag) (v : Int) :
    mkHit v ≠ mkNotFound nfTag := by
  intro h
  have htag : (mkHit v).tag = (mkNotFound nfTag).tag := congrArg S1Word.tag h
  simp [mkHit, mkNotFound] at htag
  omega

theorem mkHit_zero_ne_mkNotFound {nfTag : Nat} (hpos : 0 < nfTag) :
    mkHit 0 ≠ mkNotFound nfTag :=
  mkHit_ne_mkNotFound hpos 0

theorem mkNotFound_ne_mkOutOfBounds (cfg : TagConfig) :
    mkNotFound cfg.nfTag ≠ mkOutOfBounds cfg.oobTag := by
  intro h
  have htag : (mkNotFound cfg.nfTag).tag = (mkOutOfBounds cfg.oobTag).tag :=
    congrArg S1Word.tag h
  simp [mkNotFound, mkOutOfBounds] at htag
  exact cfg.distinct htag

theorem mkHit_ne_mkOutOfBounds (cfg : TagConfig) (v : Int) :
    mkHit v ≠ mkOutOfBounds cfg.oobTag := by
  intro h
  have htag : (mkHit v).tag = (mkOutOfBounds cfg.oobTag).tag := congrArg S1Word.tag h
  simp [mkHit, mkOutOfBounds] at htag
  have hpos := cfg.oobPos
  omega

/-! ============================================================================
    Part 2: Sparse Persistent BST Map (`S1MapNode`), `IsBST`, Domain, and Lookup
    ============================================================================ -/

/-- Persistent binary search tree modeling `S1MapNode` in `rt_shim.c`. -/
inductive MapTree where
  | empty : MapTree
  | node  : Int → Int → MapTree → MapTree → MapTree
  deriving DecidableEq, Repr

/-- Universal key predicate over all nodes of a `MapTree`. -/
def AllKeys (P : Int → Prop) : MapTree → Prop
  | .empty          => True
  | .node k _ l r   => P k ∧ AllKeys P l ∧ AllKeys P r

/-- Strict binary search tree ordering invariant maintained by `s1_map_set_rc` / AVL rotations. -/
def IsBST : MapTree → Prop
  | .empty          => True
  | .node k _ l r   =>
      AllKeys (fun x => x < k) l ∧
      AllKeys (fun x => k < x) r ∧
      IsBST l ∧
      IsBST r

/-- Exact mathematical domain membership `k ∈ dom(t)` (independent of search algorithm). -/
def inDom (t : MapTree) (q : Int) : Prop :=
  match t with
  | .empty        => False
  | .node k _ l r => q = k ∨ inDom l q ∨ inDom r q

/-- Binary search lookup modeling `s1_map_find_node` in `rt_shim.c`. -/
def treeLookup (t : MapTree) (q : Int) : Option Int :=
  match t with
  | .empty        => none
  | .node k v l r =>
      if q == k then some v
      else if q < k then treeLookup l q
      else treeLookup r q

/-- Runtime `s1_map_get(m_ptr, k, kkind, nf_tag)` semantics. -/
def s1MapGet (nfTag : Nat) (t : MapTree) (q : Int) : S1Word :=
  match treeLookup t q with
  | some v => mkHit v
  | none   => mkNotFound nfTag

/-- Post-S87 `s1_map_index_get(m_ptr, k, kkind, oob_tag, nf_tag)` in `rt_shim.c`:
    `(void)oob_tag; return s1_map_get(m_ptr, k, kkind, nf_tag);` -/
def s1MapIndexGet (_oobTag : Nat) (nfTag : Nat) (_flags : MapFlags) (t : MapTree) (q : Int) :
    S1Word :=
  s1MapGet nfTag t q

theorem allKeys_mono {P Q : Int → Prop} (himp : ∀ x, P x → Q x) :
    ∀ {t : MapTree}, AllKeys P t → AllKeys Q t
  | .empty, _ => trivial
  | .node _ _ _ _, ⟨hk, hl, hr⟩ =>
      ⟨himp _ hk, allKeys_mono himp hl, allKeys_mono himp hr⟩

theorem inDom_implies_allKeys {P : Int → Prop} :
    ∀ {t : MapTree} {q : Int}, AllKeys P t → inDom t q → P q
  | .empty, _, _, h => False.elim h
  | .node _ _ _ _, _, ⟨hk, hl, hr⟩, h =>
      match h with
      | Or.inl hq          => hq ▸ hk
      | Or.inr (Or.inl hL) => inDom_implies_allKeys hl hL
      | Or.inr (Or.inr hR) => inDom_implies_allKeys hr hR

/-- Fundamental BST lookup completeness & soundness:
    for any `IsBST t`, `treeLookup t q = none ↔ ¬ inDom t q`. -/
theorem treeLookup_eq_none_iff_not_inDom :
    ∀ {t : MapTree}, IsBST t → ∀ q : Int, treeLookup t q = none ↔ ¬ inDom t q
  | .empty, _, _ => by
      simp [treeLookup, inDom]
  | .node k v l r, ⟨hAllL, hAllR, hBstL, hBstR⟩, q => by
      constructor
      · intro hlook hin
        by_cases hEq : q = k
        · subst hEq
          simp [treeLookup] at hlook
        · have hbeq : (q == k) = false := by
            cases h : (q == k)
            · rfl
            · exact absurd (eq_of_beq h) hEq
          by_cases hLt : q < k
          · simp [treeLookup, hbeq, hLt] at hlook
            have hnotL : ¬ inDom l q := (treeLookup_eq_none_iff_not_inDom hBstL q).mp hlook
            rcases hin with hq | hL | hR
            · exact hEq hq
            · exact hnotL hL
            · have hkLt : k < q := inDom_implies_allKeys hAllR hR
              omega
          · simp [treeLookup, hbeq, hLt] at hlook
            have hnotR : ¬ inDom r q := (treeLookup_eq_none_iff_not_inDom hBstR q).mp hlook
            rcases hin with hq | hL | hR
            · exact hEq hq
            · have hqLt : q < k := inDom_implies_allKeys (P := fun x => x < k) hAllL hL
              exact hLt hqLt
            · exact hnotR hR
      · intro hnot
        have hEq : q ≠ k := fun h => hnot (Or.inl h)
        have hnotL : ¬ inDom l q := fun h => hnot (Or.inr (Or.inl h))
        have hnotR : ¬ inDom r q := fun h => hnot (Or.inr (Or.inr h))
        have hbeq : (q == k) = false := by
          cases h : (q == k)
          · rfl
          · exact absurd (eq_of_beq h) hEq
        by_cases hLt : q < k
        · simp [treeLookup, hbeq, hLt]
          exact (treeLookup_eq_none_iff_not_inDom hBstL q).mpr hnotL
        · simp [treeLookup, hbeq, hLt]
          exact (treeLookup_eq_none_iff_not_inDom hBstR q).mpr hnotR

theorem treeLookup_isSome_iff_inDom {t : MapTree} (hbst : IsBST t) (q : Int) :
    (∃ v, treeLookup t q = some v) ↔ inDom t q := by
  constructor
  · rintro ⟨v, hv⟩
    by_cases hin : inDom t q
    · exact hin
    · have hnone := (treeLookup_eq_none_iff_not_inDom hbst q).mpr hin
      rw [hnone] at hv
      cases hv
  · intro hin
    cases h : treeLookup t q with
    | none   => exact absurd hin ((treeLookup_eq_none_iff_not_inDom hbst q).mp h)
    | some v => exact ⟨v, rfl⟩

/-- Core S87 sparse-map theorem: for any `IsBST t` and `nfTag > 0`,
    `s1MapGet nfTag t q = #notFound` iff `q ∉ dom(t)`. -/
theorem s1MapGet_notFound_iff_not_inDom {t : MapTree} (hbst : IsBST t)
    {nfTag : Nat} (hpos : 0 < nfTag) (q : Int) :
    s1MapGet nfTag t q = mkNotFound nfTag ↔ ¬ inDom t q := by
  unfold s1MapGet
  cases h : treeLookup t q with
  | none =>
      constructor
      · intro _
        exact (treeLookup_eq_none_iff_not_inDom hbst q).mp h
      · intro _
        rfl
  | some v =>
      constructor
      · intro heq
        exact absurd heq (mkHit_ne_mkNotFound hpos v)
      · intro hnot
        have hnone := (treeLookup_eq_none_iff_not_inDom hbst q).mpr hnot
        rw [hnone] at h
        cases h

/-- Core S87 `M[k]` (`s1_map_index_get`) totality & completeness:
    regardless of `oobTag` or `MapFlags` (including display maps), `s1MapIndexGet` returns
    `#notFound` iff `q ∉ dom(t)`. -/
theorem s1MapIndexGet_notFound_iff_not_inDom {t : MapTree} (hbst : IsBST t)
    (cfg : TagConfig) (flags : MapFlags) (q : Int) :
    s1MapIndexGet cfg.oobTag cfg.nfTag flags t q = mkNotFound cfg.nfTag ↔ ¬ inDom t q :=
  s1MapGet_notFound_iff_not_inDom hbst cfg.nfPos q

/-- S87 `#outOfBounds` exclusion: neither `s1MapGet` nor `s1MapIndexGet` can EVER return `#outOfBounds`. -/
theorem s1MapIndexGet_never_oob (cfg : TagConfig) (flags : MapFlags) (t : MapTree) (q : Int) :
    s1MapIndexGet cfg.oobTag cfg.nfTag flags t q ≠ mkOutOfBounds cfg.oobTag := by
  unfold s1MapIndexGet s1MapGet
  cases treeLookup t q with
  | none   => exact mkNotFound_ne_mkOutOfBounds cfg
  | some v => exact mkHit_ne_mkOutOfBounds cfg v

/-- Zero-value non-aliasing (forward): a present key mapped to `0` returns `mkHit 0 ≠ #notFound`. -/
theorem s1MapIndexGet_hit_zero_ne_notFound (cfg : TagConfig) (flags : MapFlags)
    {t : MapTree} {q : Int} (hlook : treeLookup t q = some 0) :
    s1MapIndexGet cfg.oobTag cfg.nfTag flags t q = mkHit 0 ∧
    s1MapIndexGet cfg.oobTag cfg.nfTag flags t q ≠ mkNotFound cfg.nfTag := by
  simp [s1MapIndexGet, s1MapGet, hlook]
  exact mkHit_zero_ne_mkNotFound cfg.nfPos

/-- Zero-value non-aliasing (reverse): a missing key NEVER aliases `mkHit 0`. -/
theorem s1MapIndexGet_missing_ne_hit_zero {t : MapTree} (hbst : IsBST t)
    (cfg : TagConfig) (flags : MapFlags) {q : Int} (hmiss : ¬ inDom t q) :
    s1MapIndexGet cfg.oobTag cfg.nfTag flags t q ≠ mkHit 0 := by
  have hnf := (s1MapIndexGet_notFound_iff_not_inDom hbst cfg flags q).mpr hmiss
  rw [hnf]
  exact (mkHit_zero_ne_mkNotFound cfg.nfPos).symm

/-- Neighbor non-aliasing: if `q ∉ dom(t)` while its predecessor `q - 1` or successor `q + 1`
    IS in `dom(t)`, lookup at `q` returns `#notFound` and NEVER equals lookup at `q - 1` or `q + 1`. -/
theorem s1MapIndexGet_missing_never_aliases_neighbors {t : MapTree} (hbst : IsBST t)
    (cfg : TagConfig) (flags : MapFlags) {q : Int} (hmiss : ¬ inDom t q) :
    (inDom t (q - 1) →
      s1MapIndexGet cfg.oobTag cfg.nfTag flags t q ≠
      s1MapIndexGet cfg.oobTag cfg.nfTag flags t (q - 1)) ∧
    (inDom t (q + 1) →
      s1MapIndexGet cfg.oobTag cfg.nfTag flags t q ≠
      s1MapIndexGet cfg.oobTag cfg.nfTag flags t (q + 1)) := by
  have hnf := (s1MapIndexGet_notFound_iff_not_inDom hbst cfg flags q).mpr hmiss
  constructor
  · intro hinL heq
    rw [hnf] at heq
    have hmissL := (s1MapIndexGet_notFound_iff_not_inDom hbst cfg flags (q - 1)).mp heq.symm
    exact hmissL hinL
  · intro hinR heq
    rw [hnf] at heq
    have hmissR := (s1MapIndexGet_notFound_iff_not_inDom hbst cfg flags (q + 1)).mp heq.symm
    exact hmissR hinR

/-! ============================================================================
    Part 3: Persistent BST Insert, Display-Map Lowering, and Consecutive Keys
    ============================================================================ -/

/-- Persistent BST insert / overwrite modeling `s1_map_set_rc`. -/
def mapSet (t : MapTree) (k v : Int) : MapTree :=
  match t with
  | .empty          => .node k v .empty .empty
  | .node ck cv l r =>
      if k == ck then .node ck v l r
      else if k < ck then .node ck cv (mapSet l k v) r
      else .node ck cv l (mapSet r k v)

theorem allKeys_mapSet {P : Int → Prop} {k v : Int} (hPk : P k) :
    ∀ {t : MapTree}, AllKeys P t → AllKeys P (mapSet t k v)
  | .empty, _ => ⟨hPk, trivial, trivial⟩
  | .node ck cv l r, ⟨hPck, hPl, hPr⟩ => by
      unfold mapSet
      by_cases hEq : (k == ck)
      · simp [hEq, AllKeys, hPck, hPl, hPr]
      · by_cases hLt : k < ck
        · simp [hEq, hLt, AllKeys, hPck, hPr]
          exact allKeys_mapSet hPk hPl
        · simp [hEq, hLt, AllKeys, hPck, hPl]
          exact allKeys_mapSet hPk hPr

theorem mapSet_preserves_IsBST (k v : Int) :
    ∀ {t : MapTree}, IsBST t → IsBST (mapSet t k v)
  | .empty, _ => ⟨trivial, trivial, trivial, trivial⟩
  | .node ck cv l r, ⟨hAllL, hAllR, hBstL, hBstR⟩ => by
      unfold mapSet
      by_cases hEq : (k == ck)
      · simp [hEq, IsBST, hAllL, hAllR, hBstL, hBstR]
      · by_cases hLt : k < ck
        · simp [hEq, hLt, IsBST, hAllR, hBstR]
          exact ⟨allKeys_mapSet (P := fun x => x < ck) hLt hAllL, mapSet_preserves_IsBST k v hBstL⟩
        · have hNe : k ≠ ck := fun h => by
            have hb : (k == ck) = true := beq_iff_eq.mpr h
            exact hEq hb
          have hGt : ck < k := by omega
          simp [hEq, hLt, IsBST, hAllL, hBstL]
          exact ⟨allKeys_mapSet hGt hAllR, mapSet_preserves_IsBST k v hBstR⟩

theorem inDom_mapSet_iff (k v q : Int) :
    ∀ (t : MapTree), inDom (mapSet t k v) q ↔ q = k ∨ inDom t q
  | .empty => by
      simp [mapSet, inDom]
  | .node ck cv l r => by
      unfold mapSet
      by_cases hEq : (k == ck)
      · have hkck : k = ck := eq_of_beq hEq
        subst hkck
        simp [inDom]
      · by_cases hLt : k < ck
        · simp [hEq, hLt, inDom, inDom_mapSet_iff k v q l]
          constructor
          · rintro (h1 | (h2 | h3) | h4)
            · exact Or.inr (Or.inl h1)
            · exact Or.inl h2
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr h4))
          · rintro (h1 | h2 | h3 | h4)
            · exact Or.inr (Or.inl (Or.inl h1))
            · exact Or.inl h2
            · exact Or.inr (Or.inl (Or.inr h3))
            · exact Or.inr (Or.inr h4)
        · simp [hEq, hLt, inDom, inDom_mapSet_iff k v q r]
          constructor
          · rintro (h1 | h2 | (h3 | h4))
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inl h3
            · exact Or.inr (Or.inr (Or.inr h4))
          · rintro (h1 | h2 | h3 | h4)
            · exact Or.inr (Or.inr (Or.inl h1))
            · exact Or.inl h2
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (Or.inr h4))

/-- Models `finish_display_lit` folding a list of `(key, val)` pairs into a persistent map. -/
def mapFromEntries (entries : List (Int × Int)) : MapTree :=
  entries.foldl (fun acc kv => mapSet acc kv.1 kv.2) .empty

/-- Models `finish_display_lit` + `s1_map_mark_display(mp, 0)` in `lower_display.zed`. -/
def finishDisplayLit (entries : List (Int × Int)) : MapTree × MapFlags :=
  (mapFromEntries entries, s1MapMarkDisplay { kvRc := 0, isDisplay := false, isOobMode := false } false)

theorem foldl_mapSet_preserves_IsBST :
    ∀ (entries : List (Int × Int)) (acc : MapTree),
      IsBST acc → IsBST (entries.foldl (fun a kv => mapSet a kv.1 kv.2) acc)
  | [], _, hbst => hbst
  | (k, v) :: rest, acc, hbst =>
      foldl_mapSet_preserves_IsBST rest (mapSet acc k v) (mapSet_preserves_IsBST k v hbst)

theorem mapFromEntries_isBST (entries : List (Int × Int)) :
    IsBST (mapFromEntries entries) :=
  foldl_mapSet_preserves_IsBST entries .empty trivial

theorem inDom_foldl_mapSet_iff (q : Int) :
    ∀ (entries : List (Int × Int)) (acc : MapTree),
      inDom (entries.foldl (fun a kv => mapSet a kv.1 kv.2) acc) q ↔
      inDom acc q ∨ ∃ v, (q, v) ∈ entries
  | [], acc => by
      simp
  | (k, v) :: rest, acc => by
      simp only [List.foldl_cons, inDom_foldl_mapSet_iff q rest (mapSet acc k v),
        inDom_mapSet_iff k v q acc, List.mem_cons]
      constructor
      · rintro ((hqk | hacc) | ⟨w, hw⟩)
        · exact Or.inr ⟨v, Or.inl (by simp [hqk])⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨w, Or.inr hw⟩
      · rintro (hacc | ⟨w, hw | hrest⟩)
        · exact Or.inl (Or.inr hacc)
        · have hqk : q = k := congrArg Prod.fst hw
          exact Or.inl (Or.inl hqk)
        · exact Or.inr ⟨w, hrest⟩

theorem inDom_mapFromEntries_iff (entries : List (Int × Int)) (q : Int) :
    inDom (mapFromEntries entries) q ↔ ∃ v, (q, v) ∈ entries := by
  unfold mapFromEntries
  rw [inDom_foldl_mapSet_iff]
  simp [inDom]

/-- Build consecutive-key entries `[(base, v_0), (base+1, v_1), ..., (base+n-1, v_{n-1})]`. -/
def consecutiveEntries (base : Int) : List Int → List (Int × Int)
  | []      => []
  | v :: vs => (base, v) :: consecutiveEntries (base + 1) vs

theorem mem_consecutiveEntries_iff (q : Int) :
    ∀ (base : Int) (vs : List Int),
      (∃ v, (q, v) ∈ consecutiveEntries base vs) ↔
      base ≤ q ∧ q < base + (vs.length : Int)
  | base, [] => by
      simp [consecutiveEntries]
  | base, v :: vs => by
      simp only [consecutiveEntries, List.mem_cons, List.length_cons]
      constructor
      · rintro ⟨w, hw | hrest⟩
        · have hq : q = base := congrArg Prod.fst hw
          omega
        · have hsub := (mem_consecutiveEntries_iff q (base + 1) vs).mp ⟨w, hrest⟩
          omega
      · intro ⟨hlo, hhi⟩
        by_cases hEq : q = base
        · exact ⟨v, Or.inl (by simp [hEq])⟩
        · have hsub : base + 1 ≤ q ∧ q < (base + 1) + (vs.length : Int) := by omega
          rcases (mem_consecutiveEntries_iff q (base + 1) vs).mpr hsub with ⟨w, hw⟩
          exact ⟨w, Or.inr hw⟩

/-- S87 Consecutive-Key Display Map Completeness Theorem:
    For ANY consecutive-key display map `{ base -> v_0, ..., base+n-1 -> v_{n-1} }`
    lowered via `finishDisplayLit`, `s1MapIndexGet` returns `#notFound` iff `q < base ∨ q ≥ base + n`
    (never `#outOfBounds`, never `mkHit 0`, never aliasing `base` or `base + n - 1`). -/
theorem s87_consecutive_display_map_notFound_iff (cfg : TagConfig)
    (base : Int) (vs : List Int) (q : Int) :
    let (m, flags) := finishDisplayLit (consecutiveEntries base vs)
    s1MapIndexGet cfg.oobTag cfg.nfTag flags m q = mkNotFound cfg.nfTag ↔
    (q < base ∨ base + (vs.length : Int) ≤ q) := by
  dsimp only [finishDisplayLit]
  have hbst := mapFromEntries_isBST (consecutiveEntries base vs)
  rw [s1MapIndexGet_notFound_iff_not_inDom hbst cfg]
  rw [inDom_mapFromEntries_iff, mem_consecutiveEntries_iff]
  omega

/-! ============================================================================
    Part 4: Dense / Consecutive-Key Direct-Index Map & Bisimulation with BST
    ============================================================================ -/

/-- Direct-indexed dense map covering `[base, base + slots.length)` with optional sparse holes. -/
structure DenseMap where
  base  : Int
  slots : List (Option Int)
  deriving DecidableEq, Repr

/-- Raw optional lookup on `DenseMap` with strict two-sided bounds checking. -/
def denseRawLookup (d : DenseMap) (q : Int) : Option Int :=
  if d.base ≤ q then
    let idx := (q - d.base).toNat
    match d.slots[idx]? with
    | some (some v) => some v
    | _             => none
  else
    none

/-- Exact domain predicate `q ∈ dom(d)` for a `DenseMap`. -/
def denseDom (d : DenseMap) (q : Int) : Prop :=
  ∃ v, denseRawLookup d q = some v

/-- Runtime S87 tagged lookup on `DenseMap`. -/
def denseLookup (nfTag : Nat) (d : DenseMap) (q : Int) : S1Word :=
  match denseRawLookup d q with
  | some v => mkHit v
  | none   => mkNotFound nfTag

/-- Dense-map totality & completeness: `denseLookup nfTag d q = #notFound ↔ q ∉ dom(d)`. -/
theorem denseLookup_notFound_iff_not_dom (d : DenseMap) {nfTag : Nat} (hpos : 0 < nfTag) (q : Int) :
    denseLookup nfTag d q = mkNotFound nfTag ↔ ¬ denseDom d q := by
  unfold denseLookup denseDom
  cases h : denseRawLookup d q with
  | none =>
      constructor
      · rintro _ ⟨v, hv⟩
        cases hv
      · intro _
        rfl
  | some v =>
      constructor
      · intro heq
        exact absurd heq (mkHit_ne_mkNotFound hpos v)
      · intro hnot
        exact absurd ⟨v, rfl⟩ hnot

theorem denseRawLookup_low_oob (d : DenseMap) {q : Int} (hlo : q < d.base) :
    denseRawLookup d q = none := by
  unfold denseRawLookup
  have hnot : ¬ (d.base ≤ q) := by omega
  simp [hnot]

theorem denseRawLookup_high_oob (d : DenseMap) {q : Int} (hhi : d.base + (d.slots.length : Int) ≤ q) :
    denseRawLookup d q = none := by
  unfold denseRawLookup
  by_cases hle : d.base ≤ q
  · simp only [hle, ite_true]
    have hidx : d.slots.length ≤ (q - d.base).toNat := by omega
    have hnone : d.slots[(q - d.base).toNat]? = none := List.getElem?_eq_none hidx
    simp [hnone]
  · simp [hle]

/-- Out-of-range keys (`q < base` or `q ≥ base + len`) ALWAYS return `#notFound` on `DenseMap`. -/
theorem denseLookup_oob_returns_notFound (d : DenseMap) (nfTag : Nat) {q : Int}
    (hoob : q < d.base ∨ d.base + (d.slots.length : Int) ≤ q) :
    denseLookup nfTag d q = mkNotFound nfTag := by
  unfold denseLookup
  rcases hoob with hlo | hhi
  · rw [denseRawLookup_low_oob d hlo]
  · rw [denseRawLookup_high_oob d hhi]

/-- A sparse hole (`none` slot inside `[base, base + len)`) returns `#notFound`, never `mkHit 0`. -/
theorem denseLookup_hole_returns_notFound (d : DenseMap) {nfTag : Nat} (hpos : 0 < nfTag)
    {q : Int} (hle : d.base ≤ q) (hhole : d.slots[(q - d.base).toNat]? = some none) :
    denseLookup nfTag d q = mkNotFound nfTag ∧ denseLookup nfTag d q ≠ mkHit 0 := by
  have hraw : denseRawLookup d q = none := by
    unfold denseRawLookup
    simp [hle, hhole]
  simp only [denseLookup, hraw, true_and]
  exact (mkHit_zero_ne_mkNotFound hpos).symm

/-- Dense-map neighbor non-aliasing: missing key `q` never aliases `q - 1` or `q + 1`. -/
theorem denseLookup_missing_never_aliases_neighbors (d : DenseMap)
    {nfTag : Nat} (hpos : 0 < nfTag) {q : Int} (hmiss : ¬ denseDom d q) :
    (denseDom d (q - 1) → denseLookup nfTag d q ≠ denseLookup nfTag d (q - 1)) ∧
    (denseDom d (q + 1) → denseLookup nfTag d q ≠ denseLookup nfTag d (q + 1)) := by
  have hnf := (denseLookup_notFound_iff_not_dom d hpos q).mpr hmiss
  constructor
  · intro hinL heq
    rw [hnf] at heq
    exact (denseLookup_notFound_iff_not_dom d hpos (q - 1)).mp heq.symm hinL
  · intro hinR heq
    rw [hnf] at heq
    exact (denseLookup_notFound_iff_not_dom d hpos (q + 1)).mp heq.symm hinR

/-- Dense-to-Sparse exact bisimulation relation: `d` represents `t` iff `IsBST t` and
    every integer key yields the identical raw lookup outcome. -/
def DenseRepresentsTree (d : DenseMap) (t : MapTree) : Prop :=
  IsBST t ∧ ∀ q : Int, treeLookup t q = denseRawLookup d q

theorem dense_sparse_lookup_bisim {d : DenseMap} {t : MapTree}
    (hrep : DenseRepresentsTree d t) (cfg : TagConfig) (flags : MapFlags) (q : Int) :
    s1MapIndexGet cfg.oobTag cfg.nfTag flags t q = denseLookup cfg.nfTag d q := by
  unfold s1MapIndexGet s1MapGet denseLookup
  rw [hrep.2 q]

/-! ============================================================================
    Part 5: Static Type Soundness (`V | #notFound`) & Match Completeness
    ============================================================================ -/

/-- Runtime-to-static inhabitance of `V | #notFound` (`s1_union_merge(vty, #atom("notFound"))`). -/
def WordInhabitsValOrNotFound (nfTag : Nat) (w : S1Word) : Prop :=
  w.tag = 0 ∨ w.tag = nfTag

theorem s1MapIndexGet_inhabits_static_ty (cfg : TagConfig) (flags : MapFlags)
    (t : MapTree) (q : Int) :
    WordInhabitsValOrNotFound cfg.nfTag (s1MapIndexGet cfg.oobTag cfg.nfTag flags t q) := by
  unfold s1MapIndexGet s1MapGet WordInhabitsValOrNotFound
  cases treeLookup t q with
  | none   => exact Or.inr rfl
  | some _ => exact Or.inl rfl

theorem denseLookup_inhabits_static_ty (cfg : TagConfig) (d : DenseMap) (q : Int) :
    WordInhabitsValOrNotFound cfg.nfTag (denseLookup cfg.nfTag d q) := by
  unfold denseLookup WordInhabitsValOrNotFound
  cases denseRawLookup d q with
  | none   => exact Or.inr rfl
  | some _ => exact Or.inl rfl

/-- Models `m[k] else #notFound -> fallback` (or `match m[k] { #notFound -> fallback, v -> v }`). -/
def evalElseNotFound (nfTag : Nat) (w : S1Word) (fallback : Int) : Int :=
  if w.tag == nfTag then fallback else w.payload

theorem evalElseNotFound_complete {t : MapTree} (hbst : IsBST t)
    (cfg : TagConfig) (flags : MapFlags) (q fallback : Int) :
    (¬ inDom t q →
      evalElseNotFound cfg.nfTag (s1MapIndexGet cfg.oobTag cfg.nfTag flags t q) fallback = fallback) ∧
    (∀ v, treeLookup t q = some v →
      evalElseNotFound cfg.nfTag (s1MapIndexGet cfg.oobTag cfg.nfTag flags t q) fallback = v) := by
  constructor
  · intro hmiss
    have hnf := (s1MapIndexGet_notFound_iff_not_inDom hbst cfg flags q).mpr hmiss
    rw [hnf]
    simp [evalElseNotFound, mkNotFound]
  · intro v hv
    have hneq : (0 == cfg.nfTag) = false := by
      cases h : (0 == cfg.nfTag)
      · rfl
      · have h0 : 0 = cfg.nfTag := eq_of_beq h
        have hpos := cfg.nfPos
        omega
    simp [s1MapIndexGet, s1MapGet, hv, evalElseNotFound, mkHit, hneq]

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexamples (`CE1`–`CE6`)
    Proving Soundness Breaks Whenever Preconditions Are Violated
    ============================================================================ -/

/-- Canonical S87 test tag configuration (`#notFound = 17`, `#outOfBounds = 23`). -/
def exCfg : TagConfig where
  nfTag    := 17
  oobTag   := 23
  nfPos    := by omega
  oobPos   := by omega
  distinct := by omega

/-- Legacy pre-S87 buggy `s1_map_mark_display` that sets `isOobMode := isIntKey`. -/
def legacyMarkDisplay (f : MapFlags) (isIntKey : Bool) : MapFlags :=
  { kvRc := f.kvRc, isDisplay := true, isOobMode := isIntKey }

/-- Legacy pre-S87 buggy `s1_map_index_get` that returns `#outOfBounds` when `isOobMode = true`. -/
def legacyMapIndexGet (oobTag nfTag : Nat) (flags : MapFlags) (t : MapTree) (q : Int) : S1Word :=
  match treeLookup t q with
  | some v => mkHit v
  | none   => if flags.isOobMode then mkOutOfBounds oobTag else mkNotFound nfTag

/-- CE1 (Pre-S87 Legacy OOB Flag Bug):
    On consecutive display map `{ 1 -> 10, 2 -> 20 }` with `isOobMode = true`,
    missing key `k = 5` returns `#outOfBounds` instead of `#notFound`, violating BOTH
    the `#notFound` completeness biconditional AND static `V | #notFound` inhabitance! -/
theorem ce1_legacy_oob_flag_breaks_s87_soundness :
    let t := mapFromEntries (consecutiveEntries 1 [10, 20])
    let badFlags := legacyMarkDisplay { kvRc := 0, isDisplay := false, isOobMode := false } true
    let w := legacyMapIndexGet exCfg.oobTag exCfg.nfTag badFlags t 5
    (¬ inDom t 5) ∧
    (w ≠ mkNotFound exCfg.nfTag) ∧
    (¬ WordInhabitsValOrNotFound exCfg.nfTag w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hin
    have hmem := (inDom_mapFromEntries_iff (consecutiveEntries 1 [10, 20]) 5).mp hin
    have hbounds := (mem_consecutiveEntries_iff 5 1 [10, 20]).mp hmem
    simp at hbounds
  · decide
  · intro hinh
    rcases hinh with h0 | hnf
    · cases h0
    · cases hnf

/-- CE2 (Zero-Tag Sentinel Aliasing Bug):
    If `nfTag = 0` (violating `0 < nfTag`), then a present key mapped to `0` (`{ 1 -> 0 }[1]`)
    produces the exact same `S1Word` as a missing key (`{ 1 -> 0 }[99]`)! -/
theorem ce2_zero_nftag_aliases_zero_value :
    let t := mapFromEntries [(1, 0)]
    inDom t 1 ∧ ¬ inDom t 99 ∧ s1MapGet 0 t 1 = s1MapGet 0 t 99 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (inDom_mapFromEntries_iff [(1, 0)] 1).mpr ⟨0, by simp⟩
  · intro hin
    rcases (inDom_mapFromEntries_iff [(1, 0)] 99).mp hin with ⟨v, hv⟩
    simp at hv
  · decide

/-- Buggy dense lookup that clamps out-of-range keys to `[0, len - 1]`. -/
def buggyClampedDenseLookup (nfTag : Nat) (d : DenseMap) (q : Int) : S1Word :=
  if d.slots.isEmpty then
    mkNotFound nfTag
  else
    let rawIdx := if q < d.base then 0 else (q - d.base).toNat
    let idx := if rawIdx < d.slots.length then rawIdx else d.slots.length - 1
    match d.slots[idx]? with
    | some (some v) => mkHit v
    | _             => mkNotFound nfTag

/-- CE3 (Clamping Neighbor-Aliasing Bug):
    Clamping out-of-range keys on `{ 1 -> 10, 2 -> 20 }` makes missing key `k = 0` alias
    its neighbor `k = 1` (`mkHit 10`) and missing key `k = 3` alias its neighbor `k = 2` (`mkHit 20`)! -/
theorem ce3_clamped_dense_lookup_aliases_neighbors :
    let d : DenseMap := { base := 1, slots := [some 10, some 20] }
    (¬ denseDom d 0) ∧
    (¬ denseDom d 3) ∧
    (buggyClampedDenseLookup exCfg.nfTag d 0 = denseLookup exCfg.nfTag d 1) ∧
    (buggyClampedDenseLookup exCfg.nfTag d 3 = denseLookup exCfg.nfTag d 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    simp [denseRawLookup] at hv
  · rintro ⟨v, hv⟩
    simp [denseRawLookup] at hv
  · decide
  · decide

/-- Buggy dense lookup that wraps `(q - base) % len` without bounds checking. -/
def buggyWrappedDenseLookup (nfTag : Nat) (d : DenseMap) (q : Int) : S1Word :=
  if d.slots.isEmpty then
    mkNotFound nfTag
  else
    let idx := (q - d.base).toNat % d.slots.length
    match d.slots[idx]? with
    | some (some v) => mkHit v
    | _             => mkNotFound nfTag

/-- CE4 (Modular Wrap-Around Neighbor-Aliasing Bug):
    Wrapping without bounds checking on `{ 1 -> 10, 2 -> 20 }` causes missing key `k = 3`
    to silently alias entry `k = 1` (`mkHit 10`) instead of returning `#notFound`! -/
theorem ce4_wrapped_dense_lookup_aliases_entry :
    let d : DenseMap := { base := 1, slots := [some 10, some 20] }
    (¬ denseDom d 3) ∧
    (buggyWrappedDenseLookup exCfg.nfTag d 3 = mkHit 10) ∧
    (buggyWrappedDenseLookup exCfg.nfTag d 3 ≠ mkNotFound exCfg.nfTag) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    simp [denseRawLookup] at hv
  · decide
  · decide

/-- Buggy lookup returning untagged default `0` (`mkHit 0`) on miss. -/
def buggyZeroDefaultLookup (t : MapTree) (q : Int) : S1Word :=
  match treeLookup t q with
  | some v => mkHit v
  | none   => mkHit 0

/-- CE5 (Unchecked Default-Zero Return Bug):
    Returning `mkHit 0` on miss causes missing key `k = 5` in `{ 1 -> 10, 2 -> 20 }` to
    alias a zero hit and never return `#notFound`! -/
theorem ce5_zero_default_lookup_breaks_notFound :
    let t := mapFromEntries (consecutiveEntries 1 [10, 20])
    (¬ inDom t 5) ∧
    (buggyZeroDefaultLookup t 5 = mkHit 0) ∧
    (buggyZeroDefaultLookup t 5 ≠ mkNotFound exCfg.nfTag) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hin
    have hmem := (inDom_mapFromEntries_iff (consecutiveEntries 1 [10, 20]) 5).mp hin
    have hbounds := (mem_consecutiveEntries_iff 5 1 [10, 20]).mp hmem
    simp at hbounds
  · decide
  · decide

/-- CE6 (Broken BST Invariant Bug):
    If `IsBST` is violated (key `1` misplaced in right subtree of root `2`), then `1 ∈ dom(t)`
    yet `s1MapGet` falsely returns `#notFound`! -/
theorem ce6_broken_bst_returns_false_notFound :
    let badTree : MapTree := .node 2 20 .empty (.node 1 10 .empty .empty)
    (¬ IsBST badTree) ∧
    inDom badTree 1 ∧
    s1MapGet exCfg.nfTag badTree 1 = mkNotFound exCfg.nfTag := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbst
    rcases hbst with ⟨_, hAllR, _, _⟩
    have h2lt1 : (2 : Int) < 1 := hAllR.1
    omega
  · exact Or.inr (Or.inr (Or.inl rfl))
  · decide

/-! ============================================================================
    Part 7: Master S87 Soundness Theorem
    ============================================================================ -/

/-- Master S87 Map Missing-Key Soundness Theorem:
    Combines sparse BST totality/completeness, consecutive-key display map completeness,
    dense direct-index totality/completeness, `#outOfBounds` impossibility, zero-value
    non-aliasing, neighbor non-aliasing, and static `V | #notFound` inhabitance. -/
theorem master_s87_map_missing_key_soundness
    (cfg : TagConfig) (flags : MapFlags) (t : MapTree) (hbst : IsBST t)
    (d : DenseMap) (base : Int) (vs : List Int) (q : Int) :
    -- (1) Sparse BST `s1_map_index_get` completeness
    (s1MapIndexGet cfg.oobTag cfg.nfTag flags t q = mkNotFound cfg.nfTag ↔ ¬ inDom t q) ∧
    -- (2) Never returns `#outOfBounds`
    (s1MapIndexGet cfg.oobTag cfg.nfTag flags t q ≠ mkOutOfBounds cfg.oobTag) ∧
    -- (3) Inhabits static type `V | #notFound`
    WordInhabitsValOrNotFound cfg.nfTag (s1MapIndexGet cfg.oobTag cfg.nfTag flags t q) ∧
    -- (4) Missing key never aliases `mkHit 0`
    (¬ inDom t q → s1MapIndexGet cfg.oobTag cfg.nfTag flags t q ≠ mkHit 0) ∧
    -- (5) Missing key never aliases neighboring keys `q - 1` or `q + 1`
    (¬ inDom t q →
      (inDom t (q - 1) →
        s1MapIndexGet cfg.oobTag cfg.nfTag flags t q ≠
        s1MapIndexGet cfg.oobTag cfg.nfTag flags t (q - 1)) ∧
      (inDom t (q + 1) →
        s1MapIndexGet cfg.oobTag cfg.nfTag flags t q ≠
        s1MapIndexGet cfg.oobTag cfg.nfTag flags t (q + 1))) ∧
    -- (6) Consecutive-key display map completeness
    (let (m, df) := finishDisplayLit (consecutiveEntries base vs)
     s1MapIndexGet cfg.oobTag cfg.nfTag df m q = mkNotFound cfg.nfTag ↔
     (q < base ∨ base + (vs.length : Int) ≤ q)) ∧
    -- (7) Dense direct-index map completeness
    (denseLookup cfg.nfTag d q = mkNotFound cfg.nfTag ↔ ¬ denseDom d q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact s1MapIndexGet_notFound_iff_not_inDom hbst cfg flags q
  · exact s1MapIndexGet_never_oob cfg flags t q
  · exact s1MapIndexGet_inhabits_static_ty cfg flags t q
  · intro hmiss
    exact s1MapIndexGet_missing_ne_hit_zero hbst cfg flags hmiss
  · intro hmiss
    exact s1MapIndexGet_missing_never_aliases_neighbors hbst cfg flags hmiss
  · exact s87_consecutive_display_map_notFound_iff cfg base vs q
  · exact denseLookup_notFound_iff_not_dom d cfg.nfPos q

end ZedVerify.AuditS87ConsecutiveMapMissingKeySound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.s1MapIndexGet_notFound_iff_not_inDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.s1MapIndexGet_notFound_iff_not_inDom

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.s87_consecutive_display_map_notFound_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.s87_consecutive_display_map_notFound_iff

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.denseLookup_notFound_iff_not_dom' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.denseLookup_notFound_iff_not_dom

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.dense_sparse_lookup_bisim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.dense_sparse_lookup_bisim

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.master_s87_map_missing_key_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.master_s87_map_missing_key_soundness

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce1_legacy_oob_flag_breaks_s87_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce1_legacy_oob_flag_breaks_s87_soundness

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce2_zero_nftag_aliases_zero_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce2_zero_nftag_aliases_zero_value

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce3_clamped_dense_lookup_aliases_neighbors' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce3_clamped_dense_lookup_aliases_neighbors

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce4_wrapped_dense_lookup_aliases_entry' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce4_wrapped_dense_lookup_aliases_entry

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce5_zero_default_lookup_breaks_notFound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce5_zero_default_lookup_breaks_notFound

/-- info: 'ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce6_broken_bst_returns_false_notFound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.AuditS87ConsecutiveMapMissingKeySound.ce6_broken_bst_returns_false_notFound
