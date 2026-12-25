/-
  B15/D14 Workspace Linker Span-Preserving Rewrite & UFCS Hygiene Soundness
  Standalone zero-trust Lean 4.36 verification for `zedc_full/workspace_link*.zed`.
  Covers: (1) byte-span edit monotonicity & round-trip origin span attribution;
  (2) multi-module workspace linking & package-scoped D14 symbol isolation;
  (3) lexical scope shadowing, UFCS/safe-mut hygiene, & semantic preservation.
  Zero external imports; zero sorry/admit/axiom/native_decide/partial/unsafe/opaque.
-/

namespace ZedVerify.ZedcB15D14WorkspaceLinkHygieneSound

/-! === PART 1: BYTE-SPAN EDITS, MONOTONICITY & ROUND-TRIP ORIGIN ATTRIBUTION === -/

structure ByteSpan where
  start  : Nat
  endPos : Nat
deriving DecidableEq, Repr
structure SpanEdit where
  start   : Nat
  endPos  : Nat
  replLen : Nat
deriving DecidableEq, Repr
structure SpanDelta where
  linkedStart : Nat
  linkedEnd   : Nat
  origStart   : Nat
  origEnd     : Nat
deriving DecidableEq, Repr
def EditsValidFrom (origCur origLen : Nat) : List SpanEdit → Prop
  | [] => origCur ≤ origLen
  | e :: rest => origCur ≤ e.start ∧ e.start ≤ e.endPos ∧ EditsValidFrom e.endPos origLen rest
def DeltasValidFrom (origCur linkedCur : Nat) : List SpanDelta → Prop
  | [] => True
  | d :: rest =>
    origCur ≤ d.origStart ∧ d.origStart ≤ d.origEnd ∧
    d.linkedStart = linkedCur + (d.origStart - origCur) ∧
    d.linkedStart ≤ d.linkedEnd ∧ DeltasValidFrom d.origEnd d.linkedEnd rest
def buildDeltasAux (origCur linkedCur : Nat) : List SpanEdit → List SpanDelta × Nat
  | [] => ([], linkedCur)
  | e :: rest =>
    let lStart := linkedCur + (e.start - origCur)
    let lEnd := lStart + e.replLen
    let (ds, finalLinked) := buildDeltasAux e.endPos lEnd rest
    (⟨lStart, lEnd, e.start, e.endPos⟩ :: ds, finalLinked)
def lastOrigEnd (origCur : Nat) : List SpanEdit → Nat
  | [] => origCur
  | e :: rest => lastOrigEnd e.endPos rest
def applyEdits (origLen : Nat) (edits : List SpanEdit) : List SpanDelta × Nat :=
  let (ds, linkedAfter) := buildDeltasAux 0 0 edits
  (ds, linkedAfter + (origLen - lastOrigEnd 0 edits))
def sumOrigSpanLen : List SpanEdit → Nat
  | [] => 0
  | e :: rest => (e.endPos - e.start) + sumOrigSpanLen rest
def sumReplLen : List SpanEdit → Nat
  | [] => 0
  | e :: rest => e.replLen + sumReplLen rest
def origToLinkedAux (origCur linkedCur p : Nat) : List SpanDelta → Nat
  | [] => linkedCur + (p - origCur)
  | d :: rest =>
    if p < d.origStart then linkedCur + (p - origCur)
    else if p < d.origEnd then d.linkedStart
    else origToLinkedAux d.origEnd d.linkedEnd p rest
def origToLinked (ds : List SpanDelta) (p : Nat) : Nat := origToLinkedAux 0 0 p ds
def linkedToOrigStartAux (origCur linkedCur q : Nat) : List SpanDelta → Nat
  | [] => origCur + (q - linkedCur)
  | d :: rest =>
    if q < d.linkedStart then origCur + (q - linkedCur)
    else if q < d.linkedEnd then d.origStart
    else linkedToOrigStartAux d.origEnd d.linkedEnd q rest
def linkedToOrigStart (ds : List SpanDelta) (q : Nat) : Nat := linkedToOrigStartAux 0 0 q ds
def linkedToOrigEndAux (origCur linkedCur q : Nat) : List SpanDelta → Nat
  | [] => origCur + (q - linkedCur)
  | d :: rest =>
    if q ≤ d.linkedStart then origCur + (q - linkedCur)
    else if q ≤ d.linkedEnd then d.origEnd
    else linkedToOrigEndAux d.origEnd d.linkedEnd q rest
def linkedToOrigEnd (ds : List SpanDelta) (q : Nat) : Nat := linkedToOrigEndAux 0 0 q ds
def mapLinkedSpan (ds : List SpanDelta) (sp : ByteSpan) : ByteSpan :=
  ⟨linkedToOrigStart ds sp.start, linkedToOrigEnd ds sp.endPos⟩
def UneditedStart (p : Nat) : List SpanDelta → Prop
  | [] => True
  | d :: rest => ¬ (d.origStart ≤ p ∧ p < d.origEnd) ∧ UneditedStart p rest
def UneditedEnd (p : Nat) : List SpanDelta → Prop
  | [] => True
  | d :: rest => ¬ (d.origStart < p ∧ p ≤ d.origEnd) ∧ UneditedEnd p rest
private theorem lastOrigEnd_le (origCur origLen : Nat) (edits : List SpanEdit)
    (h : EditsValidFrom origCur origLen edits) : lastOrigEnd origCur edits ≤ origLen := by
  induction edits generalizing origCur with
  | nil => exact h
  | cons e rest ih => exact ih e.endPos h.2.2
private theorem buildDeltasAux_valid (origCur linkedCur origLen : Nat) (edits : List SpanEdit)
    (h : EditsValidFrom origCur origLen edits) :
    DeltasValidFrom origCur linkedCur (buildDeltasAux origCur linkedCur edits).1 := by
  induction edits generalizing origCur linkedCur with
  | nil => trivial
  | cons e rest ih =>
    rcases h with ⟨hcur, hle, hrest⟩
    exact ⟨hcur, hle, rfl, Nat.le_add_right _ _, ih e.endPos _ hrest⟩

/-- 1. Valid non-overlapping ascending edits yield a valid gap-preserving delta table. -/
theorem applyEdits_deltas_valid (origLen : Nat) (edits : List SpanEdit)
    (h : EditsValidFrom 0 origLen edits) :
    DeltasValidFrom 0 0 (applyEdits origLen edits).1 := by
  simpa [applyEdits] using buildDeltasAux_valid 0 0 origLen edits h
private theorem deltas_nonOverlap_aux (origCur linkedCur : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) :
    ∀ d ∈ ds, origCur ≤ d.origStart ∧ d.origStart ≤ d.origEnd ∧
              linkedCur ≤ d.linkedStart ∧ d.linkedStart ≤ d.linkedEnd := by
  induction ds generalizing origCur linkedCur with
  | nil => intro d hd; cases hd
  | cons d rest ih =>
    rcases h with ⟨ho, hole, hls, hlle, hrest⟩
    intro x hx
    cases hx with
    | head => exact ⟨ho, hole, by omega, hlle⟩
    | tail _ hmem => have hx' := ih d.origEnd d.linkedEnd hrest x hmem; omega

/-- 2. Consecutive deltas are pairwise non-overlapping in both original and linked space. -/
theorem deltas_consecutive_nonOverlapping (origCur linkedCur : Nat)
    (d₁ d₂ : SpanDelta) (rest : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur (d₁ :: d₂ :: rest)) :
    d₁.origEnd ≤ d₂.origStart ∧ d₁.linkedEnd ≤ d₂.linkedStart := by
  rcases h with ⟨_, _, _, _, ho2, _, hls2, _, _⟩
  exact ⟨ho2, by omega⟩

/-- 3. Unedited gap lengths between consecutive deltas are preserved identically. -/
theorem deltas_gap_preserved (origCur linkedCur : Nat)
    (d₁ d₂ : SpanDelta) (rest : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur (d₁ :: d₂ :: rest)) :
    d₂.linkedStart - d₁.linkedEnd = d₂.origStart - d₁.origEnd := by
  rcases h with ⟨_, _, _, _, _, _, hls2, _, _⟩; omega
private theorem buildDeltasAux_length_conservation (origCur linkedCur origLen : Nat)
    (edits : List SpanEdit) (h : EditsValidFrom origCur origLen edits) :
    (buildDeltasAux origCur linkedCur edits).2 + origCur + sumOrigSpanLen edits =
    linkedCur + lastOrigEnd origCur edits + sumReplLen edits := by
  induction edits generalizing origCur linkedCur with
  | nil => simp [buildDeltasAux, lastOrigEnd, sumOrigSpanLen, sumReplLen, Nat.add_comm]
  | cons e rest ih =>
    rcases h with ⟨hcur, hle, hrest⟩
    simp only [buildDeltasAux, lastOrigEnd, sumOrigSpanLen, sumReplLen]
    have hrec := ih e.endPos (linkedCur + (e.start - origCur) + e.replLen) hrest
    omega

/-- 4. Exact byte-length conservation across arbitrary non-overlapping edits. -/
theorem applyEdits_length_conservation (origLen : Nat) (edits : List SpanEdit)
    (h : EditsValidFrom 0 origLen edits) :
    (applyEdits origLen edits).2 + sumOrigSpanLen edits = origLen + sumReplLen edits := by
  have hcons := buildDeltasAux_length_conservation 0 0 origLen edits h
  have hle := lastOrigEnd_le 0 origLen edits h
  simp only [applyEdits]; omega
private theorem origToLinkedAux_ge (origCur linkedCur p : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) :
    linkedCur ≤ origToLinkedAux origCur linkedCur p ds := by
  induction ds generalizing origCur linkedCur with
  | nil => simp [origToLinkedAux]
  | cons d rest ih =>
    rcases h with ⟨_, _, hls, hlle, hrest⟩
    simp only [origToLinkedAux]
    split
    · omega
    · split
      · omega
      · have hrec := ih d.origEnd d.linkedEnd hrest; omega
private theorem origToLinkedAux_gt_of_gt (origCur linkedCur p : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) (hp : origCur < p) (hu : UneditedEnd p ds) :
    linkedCur < origToLinkedAux origCur linkedCur p ds := by
  induction ds generalizing origCur linkedCur with
  | nil => simp only [origToLinkedAux]; omega
  | cons d rest ih =>
    rcases h with ⟨ho, hole, hls, hlle, hrest⟩
    rcases hu with ⟨hnot, hurest⟩
    simp only [origToLinkedAux]
    split
    · omega
    · split
      · by_cases hpeq : p = d.origStart
        · omega
        · exfalso; exact hnot ⟨by omega, by omega⟩
      · by_cases hpeq : p = d.origEnd
        · by_cases hz : d.origStart = d.origEnd
          · have hge := origToLinkedAux_ge d.origEnd d.linkedEnd p rest hrest; omega
          · exfalso; exact hnot ⟨by omega, by omega⟩
        · have hrec := ih d.origEnd d.linkedEnd hrest (by omega) hurest; omega
private theorem origToLinkedAux_monotone (origCur linkedCur p₁ p₂ : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) (hp : p₁ ≤ p₂) :
    origToLinkedAux origCur linkedCur p₁ ds ≤ origToLinkedAux origCur linkedCur p₂ ds := by
  induction ds generalizing origCur linkedCur with
  | nil => simp only [origToLinkedAux]; omega
  | cons d rest ih =>
    rcases h with ⟨ho, hole, hls, hlle, hrest⟩
    simp only [origToLinkedAux]
    have hge := origToLinkedAux_ge d.origEnd d.linkedEnd p₂ rest hrest
    split
    · split
      · omega
      · split <;> omega
    · split
      · split
        · omega
        · split <;> omega
      · split
        · omega
        · split
          · omega
          · exact ih d.origEnd d.linkedEnd hrest

/-- 5. Forward coordinate mapping `origToLinked` is monotone across all edits. -/
theorem origToLinked_monotone (ds : List SpanDelta) (h : DeltasValidFrom 0 0 ds)
    {p₁ p₂ : Nat} (hp : p₁ ≤ p₂) : origToLinked ds p₁ ≤ origToLinked ds p₂ :=
  origToLinkedAux_monotone 0 0 p₁ p₂ ds h hp
private theorem linkedToOrigStartAux_ge (origCur linkedCur q : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) :
    origCur ≤ linkedToOrigStartAux origCur linkedCur q ds := by
  induction ds generalizing origCur linkedCur with
  | nil => simp [linkedToOrigStartAux]
  | cons d rest ih =>
    rcases h with ⟨ho, hole, _, _, hrest⟩
    simp only [linkedToOrigStartAux]
    split
    · omega
    · split
      · exact ho
      · have hrec := ih d.origEnd d.linkedEnd hrest; omega
private theorem linkedToOrigStartAux_monotone (origCur linkedCur q₁ q₂ : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) (hq : q₁ ≤ q₂) :
    linkedToOrigStartAux origCur linkedCur q₁ ds ≤ linkedToOrigStartAux origCur linkedCur q₂ ds := by
  induction ds generalizing origCur linkedCur with
  | nil => simp only [linkedToOrigStartAux]; omega
  | cons d rest ih =>
    rcases h with ⟨ho, hole, hls, hlle, hrest⟩
    simp only [linkedToOrigStartAux]
    have hge := linkedToOrigStartAux_ge d.origEnd d.linkedEnd q₂ rest hrest
    split
    · split
      · omega
      · split <;> omega
    · split
      · split
        · omega
        · split <;> omega
      · split
        · omega
        · split
          · omega
          · exact ih d.origEnd d.linkedEnd hrest

/-- 6. Reverse coordinate mapping `linkedToOrigStart` is monotone across all edits. -/
theorem linkedToOrigStart_monotone (ds : List SpanDelta) (h : DeltasValidFrom 0 0 ds)
    {q₁ q₂ : Nat} (hq : q₁ ≤ q₂) : linkedToOrigStart ds q₁ ≤ linkedToOrigStart ds q₂ :=
  linkedToOrigStartAux_monotone 0 0 q₁ q₂ ds h hq
private theorem linkedToOrigStart_origToLinked_aux (origCur linkedCur p : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) (hp : origCur ≤ p) (hu : UneditedStart p ds) :
    linkedToOrigStartAux origCur linkedCur (origToLinkedAux origCur linkedCur p ds) ds = p := by
  induction ds generalizing origCur linkedCur with
  | nil => simp only [origToLinkedAux, linkedToOrigStartAux]; omega
  | cons d rest ih =>
    rcases h with ⟨ho, hole, hls, hlle, hrest⟩
    rcases hu with ⟨hnot, hurest⟩
    simp only [origToLinkedAux]
    split
    · have hlt : linkedCur + (p - origCur) < d.linkedStart := by omega
      simp [linkedToOrigStartAux, hlt]; omega
    · split
      · exfalso; exact hnot ⟨by omega, by assumption⟩
      · have hge := origToLinkedAux_ge d.origEnd d.linkedEnd p rest hrest
        have hn1 : ¬ origToLinkedAux d.origEnd d.linkedEnd p rest < d.linkedStart := by omega
        have hn2 : ¬ origToLinkedAux d.origEnd d.linkedEnd p rest < d.linkedEnd := by omega
        simp only [linkedToOrigStartAux, hn1, hn2, ↓reduceIte]
        exact ih d.origEnd d.linkedEnd hrest (by omega) hurest

/-- 7. Exact point-wise round-trip inversion for any unedited byte position `p`. -/
theorem linkedToOrigStart_origToLinked_unedited (ds : List SpanDelta)
    (h : DeltasValidFrom 0 0 ds) (p : Nat) (hu : UneditedStart p ds) :
    linkedToOrigStart ds (origToLinked ds p) = p :=
  linkedToOrigStart_origToLinked_aux 0 0 p ds h (Nat.zero_le p) hu
private theorem linkedToOrigEnd_origToLinked_aux (origCur linkedCur p : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) (hp : origCur ≤ p) (hu : UneditedEnd p ds) :
    linkedToOrigEndAux origCur linkedCur (origToLinkedAux origCur linkedCur p ds) ds = p := by
  induction ds generalizing origCur linkedCur with
  | nil => simp only [origToLinkedAux, linkedToOrigEndAux]; omega
  | cons d rest ih =>
    rcases h with ⟨ho, hole, hls, hlle, hrest⟩
    rcases hu with ⟨hnot, hurest⟩
    simp only [origToLinkedAux]
    split
    · have hle : linkedCur + (p - origCur) ≤ d.linkedStart := by omega
      simp [linkedToOrigEndAux, hle]; omega
    · split
      · simp [linkedToOrigEndAux]; omega
      · by_cases hpeq : p = d.origEnd
        · have hge := origToLinkedAux_ge d.origEnd d.linkedEnd p rest hrest
          by_cases hle1 : origToLinkedAux d.origEnd d.linkedEnd p rest ≤ d.linkedStart
          · simp [linkedToOrigEndAux, hle1]; omega
          · by_cases hle2 : origToLinkedAux d.origEnd d.linkedEnd p rest ≤ d.linkedEnd
            · simp [linkedToOrigEndAux, hle1, hle2]; omega
            · simp only [linkedToOrigEndAux, hle1, hle2, ↓reduceIte]
              exact ih d.origEnd d.linkedEnd hrest (by omega) hurest
        · have hgt := origToLinkedAux_gt_of_gt d.origEnd d.linkedEnd p rest hrest (by omega) hurest
          have hn1 : ¬ origToLinkedAux d.origEnd d.linkedEnd p rest ≤ d.linkedStart := by omega
          have hn2 : ¬ origToLinkedAux d.origEnd d.linkedEnd p rest ≤ d.linkedEnd := by omega
          simp only [linkedToOrigEndAux, hn1, hn2, ↓reduceIte]
          exact ih d.origEnd d.linkedEnd hrest (by omega) hurest

/-- 8. Exact round-trip origin span attribution for any unedited span `[s, e)`. -/
theorem mapLinkedSpan_roundtrip_unedited (ds : List SpanDelta)
    (h : DeltasValidFrom 0 0 ds) (sp : ByteSpan)
    (hs : UneditedStart sp.start ds) (he : UneditedEnd sp.endPos ds) :
    mapLinkedSpan ds ⟨origToLinked ds sp.start, origToLinked ds sp.endPos⟩ = sp := by
  cases sp with
  | mk s e =>
    simp only [mapLinkedSpan, origToLinked, linkedToOrigStart, linkedToOrigEnd]
    rw [linkedToOrigStart_origToLinked_aux 0 0 s ds h (Nat.zero_le s) hs]
    rw [linkedToOrigEnd_origToLinked_aux 0 0 e ds h (Nat.zero_le e) he]
private theorem linkedToOrigStart_delta_aux (origCur linkedCur : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) (d : SpanDelta) (hmem : d ∈ ds)
    (hne : d.linkedStart < d.linkedEnd) :
    linkedToOrigStartAux origCur linkedCur d.linkedStart ds = d.origStart := by
  induction ds generalizing origCur linkedCur with
  | nil => cases hmem
  | cons d0 rest ih =>
    rcases h with ⟨ho0, hole0, hls0, hlle0, hrest⟩
    cases hmem with
    | head => simp [linkedToOrigStartAux, hne]
    | tail _ hmem' =>
      have hbd := deltas_nonOverlap_aux d0.origEnd d0.linkedEnd rest hrest d hmem'
      have hn1 : ¬ d.linkedStart < d0.linkedStart := by omega
      have hn2 : ¬ d.linkedStart < d0.linkedEnd := by omega
      simp only [linkedToOrigStartAux, hn1, hn2, ↓reduceIte]
      exact ih d0.origEnd d0.linkedEnd hrest hmem'
private theorem linkedToOrigEnd_delta_aux (origCur linkedCur : Nat) (ds : List SpanDelta)
    (h : DeltasValidFrom origCur linkedCur ds) (d : SpanDelta) (hmem : d ∈ ds)
    (hne : d.linkedStart < d.linkedEnd) :
    linkedToOrigEndAux origCur linkedCur d.linkedEnd ds = d.origEnd := by
  induction ds generalizing origCur linkedCur with
  | nil => cases hmem
  | cons d0 rest ih =>
    rcases h with ⟨ho0, hole0, hls0, hlle0, hrest⟩
    cases hmem with
    | head =>
      have hn1 : ¬ d.linkedEnd ≤ d.linkedStart := by omega
      simp [linkedToOrigEndAux, hn1]
    | tail _ hmem' =>
      have hbd := deltas_nonOverlap_aux d0.origEnd d0.linkedEnd rest hrest d hmem'
      have hn1 : ¬ d.linkedEnd ≤ d0.linkedStart := by omega
      have hn2 : ¬ d.linkedEnd ≤ d0.linkedEnd := by omega
      simp only [linkedToOrigEndAux, hn1, hn2, ↓reduceIte]
      exact ih d0.origEnd d0.linkedEnd hrest hmem'

/-- 9. Exact origin span recovery for any non-empty rewritten delta `d ∈ ds`. -/
theorem mapLinkedSpan_delta_exact (ds : List SpanDelta) (h : DeltasValidFrom 0 0 ds)
    (d : SpanDelta) (hmem : d ∈ ds) (hne : d.linkedStart < d.linkedEnd) :
    mapLinkedSpan ds ⟨d.linkedStart, d.linkedEnd⟩ = ⟨d.origStart, d.origEnd⟩ := by
  simp only [mapLinkedSpan, linkedToOrigStart, linkedToOrigEnd]
  rw [linkedToOrigStart_delta_aux 0 0 ds h d hmem hne, linkedToOrigEnd_delta_aux 0 0 ds h d hmem hne]

/-! === PART 2: MULTI-MODULE LINKED WORKSPACE CONCATENATION & ORIGIN LOOKUP === -/

structure PkgModKey where
  pkgId : Nat
  modId : Nat
deriving DecidableEq, Repr
structure OrigLocation where
  key  : PkgModKey
  span : ByteSpan
deriving DecidableEq, Repr
structure RawModuleInput where
  key     : PkgModKey
  origLen : Nat
  edits   : List SpanEdit
deriving DecidableEq, Repr
structure LinkedModuleMap where
  key         : PkgModKey
  linkedStart : Nat
  linkedEnd   : Nat
  origLen     : Nat
  deltas      : List SpanDelta
deriving DecidableEq, Repr
def linkModulesAux (cursor : Nat) : List RawModuleInput → List LinkedModuleMap
  | [] => []
  | m :: rest =>
    let (ds, linkedLen) := applyEdits m.origLen m.edits
    ⟨m.key, cursor, cursor + linkedLen, m.origLen, ds⟩ :: linkModulesAux (cursor + linkedLen + 1) rest
def linkWorkspace (mods : List RawModuleInput) : List LinkedModuleMap := linkModulesAux 0 mods
def SlicesSeparatedFrom (cursor : Nat) : List LinkedModuleMap → Prop
  | [] => True
  | m :: rest => cursor ≤ m.linkedStart ∧ m.linkedStart ≤ m.linkedEnd ∧ SlicesSeparatedFrom (m.linkedEnd + 1) rest
def findModule (mods : List LinkedModuleMap) (q : Nat) : Option LinkedModuleMap :=
  match mods with
  | [] => none
  | m :: rest => if m.linkedStart ≤ q ∧ q < m.linkedEnd then some m else findModule rest q
def mapWorkspaceSpan (mods : List LinkedModuleMap) (sp : ByteSpan) : Option OrigLocation :=
  match findModule mods sp.start with
  | none => none
  | some m => some ⟨m.key, mapLinkedSpan m.deltas ⟨sp.start - m.linkedStart, sp.endPos - m.linkedStart⟩⟩
private theorem linkModulesAux_separated (cursor : Nat) (mods : List RawModuleInput) :
    SlicesSeparatedFrom cursor (linkModulesAux cursor mods) := by
  induction mods generalizing cursor with
  | nil => trivial
  | cons m rest ih => exact ⟨Nat.le_refl _, Nat.le_add_right _ _, ih _⟩

/-- 10. Every `linkWorkspace` layout has strictly separated module slices. -/
theorem linkWorkspace_slices_separated (mods : List RawModuleInput) :
    SlicesSeparatedFrom 0 (linkWorkspace mods) := linkModulesAux_separated 0 mods
private theorem slices_lower_bound (cursor : Nat) (mods : List LinkedModuleMap)
    (h : SlicesSeparatedFrom cursor mods) :
    ∀ m ∈ mods, cursor ≤ m.linkedStart ∧ m.linkedStart ≤ m.linkedEnd := by
  induction mods generalizing cursor with
  | nil => intro m hm; cases hm
  | cons m0 rest ih =>
    rcases h with ⟨hc, hle, hrest⟩
    intro m hm
    cases hm with
    | head => exact ⟨hc, hle⟩
    | tail _ hmem => have h' := ih (m0.linkedEnd + 1) hrest m hmem; omega
private theorem findModule_none_of_lt (c q : Nat) (xs : List LinkedModuleMap)
    (hxs : SlicesSeparatedFrom c xs) (hlt : q < c) : findModule xs q = none := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs' ihx =>
    rcases hxs with ⟨hcx, _, hxs'⟩
    have hnx : ¬ (x.linkedStart ≤ q ∧ q < x.linkedEnd) := by omega
    simp only [findModule, hnx, ↓reduceIte]
    exact ihx (x.linkedEnd + 1) hxs' (by omega)

/-- 11. Consecutive linked modules are strictly disjoint with at least a 1-byte gap. -/
theorem linkedModules_consecutive_disjoint (cursor : Nat)
    (m₁ m₂ : LinkedModuleMap) (rest : List LinkedModuleMap)
    (h : SlicesSeparatedFrom cursor (m₁ :: m₂ :: rest)) : m₁.linkedEnd < m₂.linkedStart := by
  rcases h with ⟨_, _, hsep, _, _⟩; omega

/-- 12. A separator byte at `m.linkedEnd` belongs to no module (zero boundary bleed). -/
theorem findModule_separator_none (cursor : Nat) (mods : List LinkedModuleMap)
    (h : SlicesSeparatedFrom cursor mods) (m : LinkedModuleMap) (hmem : m ∈ mods) :
    findModule mods m.linkedEnd = none := by
  induction mods generalizing cursor with
  | nil => cases hmem
  | cons m0 rest ih =>
    rcases h with ⟨hc, hle, hrest⟩
    cases hmem with
    | head =>
      have hn : ¬ (m.linkedStart ≤ m.linkedEnd ∧ m.linkedEnd < m.linkedEnd) := by omega
      simp only [findModule, hn, ↓reduceIte]
      exact findModule_none_of_lt (m.linkedEnd + 1) m.linkedEnd rest hrest (by omega)
    | tail _ hmem' =>
      have hbd := slices_lower_bound (m0.linkedEnd + 1) rest hrest m hmem'
      have hn : ¬ (m0.linkedStart ≤ m.linkedEnd ∧ m.linkedEnd < m0.linkedEnd) := by omega
      simp only [findModule, hn, ↓reduceIte]
      exact ih (m0.linkedEnd + 1) hrest hmem'

/-- 13. Any byte offset inside `[m.linkedStart, m.linkedEnd)` uniquely resolves to `some m`. -/
theorem findModule_mem_unique (cursor : Nat) (mods : List LinkedModuleMap)
    (h : SlicesSeparatedFrom cursor mods) (m : LinkedModuleMap) (hmem : m ∈ mods)
    (q : Nat) (hq : m.linkedStart ≤ q ∧ q < m.linkedEnd) :
    findModule mods q = some m := by
  induction mods generalizing cursor with
  | nil => cases hmem
  | cons m0 rest ih =>
    rcases h with ⟨hc, hle, hrest⟩
    cases hmem with
    | head => simp [findModule, hq]
    | tail _ hmem' =>
      have hbd := slices_lower_bound (m0.linkedEnd + 1) rest hrest m hmem'
      have hn : ¬ (m0.linkedStart ≤ q ∧ q < m0.linkedEnd) := by omega
      simp only [findModule, hn, ↓reduceIte]
      exact ih (m0.linkedEnd + 1) hrest hmem'

/-- 14. Exact workspace-level round-trip origin attribution for any unedited span. -/
theorem mapWorkspaceSpan_roundtrip_unedited (mods : List LinkedModuleMap)
    (hsep : SlicesSeparatedFrom 0 mods) (m : LinkedModuleMap) (hmem : m ∈ mods)
    (hdv : DeltasValidFrom 0 0 m.deltas) (sp : ByteSpan)
    (hs : UneditedStart sp.start m.deltas) (he : UneditedEnd sp.endPos m.deltas)
    (hin : origToLinked m.deltas sp.start < m.linkedEnd - m.linkedStart) :
    mapWorkspaceSpan mods
      ⟨m.linkedStart + origToLinked m.deltas sp.start,
       m.linkedStart + origToLinked m.deltas sp.endPos⟩ = some ⟨m.key, sp⟩ := by
  have hfind := findModule_mem_unique 0 mods hsep m hmem
    (m.linkedStart + origToLinked m.deltas sp.start) ⟨Nat.le_add_right _ _, by omega⟩
  simp only [mapWorkspaceSpan, hfind, Nat.add_sub_cancel_left]
  rw [mapLinkedSpan_roundtrip_unedited m.deltas hdv sp hs he]

/-- 15. Exact workspace-level origin attribution for any non-empty rewritten delta. -/
theorem mapWorkspaceSpan_delta_exact (mods : List LinkedModuleMap)
    (hsep : SlicesSeparatedFrom 0 mods) (m : LinkedModuleMap) (hmem : m ∈ mods)
    (hdv : DeltasValidFrom 0 0 m.deltas) (d : SpanDelta) (hdmem : d ∈ m.deltas)
    (hne : d.linkedStart < d.linkedEnd) (hin : d.linkedStart < m.linkedEnd - m.linkedStart) :
    mapWorkspaceSpan mods ⟨m.linkedStart + d.linkedStart, m.linkedStart + d.linkedEnd⟩ =
    some ⟨m.key, ⟨d.origStart, d.origEnd⟩⟩ := by
  have hfind := findModule_mem_unique 0 mods hsep m hmem
    (m.linkedStart + d.linkedStart) ⟨Nat.le_add_right _ _, by omega⟩
  simp only [mapWorkspaceSpan, hfind, Nat.add_sub_cancel_left]
  rw [mapLinkedSpan_delta_exact m.deltas hdv d hdmem hne]

/-! === PART 3: PACKAGE-SCOPED SYMBOL MANGLING & VISIBILITY ISOLATION (D14) === -/

inductive SymName where
  | raw (name : String)
  | mangled (key : PkgModKey) (name : String)
deriving DecidableEq, Repr
inductive Visibility where | pub | priv deriving DecidableEq, Repr
structure ModDecl where
  name : String
  vis  : Visibility
deriving DecidableEq, Repr
def isBuiltinMember (name : String) : Bool :=
  name == "len" || name == "push" || name == "pop" || name == "map" ||
  name == "filter" || name == "fold" || name == "contains" || name == "get" ||
  name == "insert" || name == "remove" || name == "is_empty" || name == "keys" ||
  name == "first" || name == "last" || name == "reverse" || name == "concat"
def mangleDecl (entryKey modKey : PkgModKey) (d : ModDecl) : SymName :=
  if modKey == entryKey && d.vis == .pub && d.name == "main" then .raw "main"
  else .mangled modKey d.name
def resolveQualifiedMember (targetKey : PkgModKey) (decls : List ModDecl) (member : String) : Option SymName :=
  match decls with
  | [] => none
  | d :: rest =>
    if d.name == member then
      match d.vis with | .pub => some (.mangled targetKey member) | .priv => none
    else resolveQualifiedMember targetKey rest member
def resolveModuleName (ownLookup importLookup : String → Option SymName) (name : String) : Option SymName :=
  match ownLookup name with | some sym => some sym | none => importLookup name

/-- 16. Package-scoped mangling is globally injective on `(PkgModKey, String)`. -/
theorem mangle_injective (k₁ k₂ : PkgModKey) (s₁ s₂ : String)
    (h : SymName.mangled k₁ s₁ = SymName.mangled k₂ s₂) : k₁ = k₂ ∧ s₁ = s₂ := by
  injection h with hk hs; exact ⟨hk, hs⟩

/-- 17. Cross-package collision freedom for identical module IDs and symbol names. -/
theorem mangle_cross_package_disjoint (p₁ p₂ modId : Nat) (name : String) (hpkg : p₁ ≠ p₂) :
    SymName.mangled ⟨p₁, modId⟩ name ≠ SymName.mangled ⟨p₂, modId⟩ name := by
  intro h; injection h with hk _; injection hk with hp _; exact hpkg hp

/-- 18. No mangled symbol can collide with raw `main` or any raw builtin name. -/
theorem mangle_disjoint_from_raw (k : PkgModKey) (s rawName : String) :
    SymName.mangled k s ≠ SymName.raw rawName := by intro h; cases h

/-- 19. The entry module's public `main` entrypoint is preserved unmangled. -/
theorem mangleDecl_entry_main_preserved (entryKey : PkgModKey) :
    mangleDecl entryKey entryKey ⟨"main", .pub⟩ = .raw "main" := by simp [mangleDecl]

/-- 20. Private declarations are fail-closed isolated from cross-module qualified lookup. -/
theorem resolveQualifiedMember_private_rejected (targetKey : PkgModKey)
    (rest : List ModDecl) (member : String) :
    resolveQualifiedMember targetKey (⟨member, .priv⟩ :: rest) member = none := by
  simp [resolveQualifiedMember]

/-- 21. Own-declaration shadowing precedence over imported symbols. -/
theorem resolveModuleName_own_shadows_import (ownLookup importLookup : String → Option SymName)
    (name : String) (ownSym : SymName) (hown : ownLookup name = some ownSym) :
    resolveModuleName ownLookup importLookup name = some ownSym := by simp [resolveModuleName, hown]

/-! === PART 4: LEXICAL SCOPE SHADOWING & UFCS RECEIVER REWRITING HYGIENE === -/

inductive Expr where
  | lit (val : Nat)
  | var (name : SymName)
  | letBind (binder : String) (rhs : Expr) (body : Expr)
  | call (callee : SymName) (args : List Expr)
  | qualCall (aliasName : String) (member : String) (args : List Expr)
  | ufcsCall (recv : Expr) (method : SymName) (isSafeMut : Bool) (args : List Expr)
  | fieldAccess (recv : Expr) (field : String)
structure HygieneEnv where
  builtins     : String → Bool
  structFields : String → Bool
  visibleFns   : String → Option SymName
  qualResolve  : String → String → Option SymName
def inLocals (locals : List String) (name : String) : Bool := locals.contains name
def ufcsRewriteName (env : HygieneEnv) (locals : List String) : SymName → SymName
  | .mangled k s => .mangled k s
  | .raw m =>
    if env.builtins m || inLocals locals m || env.structFields m then .raw m
    else match env.visibleFns m with | some sym => sym | none => .raw m
def renameIdent (env : HygieneEnv) (locals : List String) : SymName → SymName
  | .mangled k s => .mangled k s
  | .raw x =>
    if inLocals locals x then .raw x
    else match env.visibleFns x with | some sym => sym | none => .raw x
mutual
  def rewriteExpr (env : HygieneEnv) (locals : List String) : Expr → Expr
    | .lit n => .lit n
    | .var s => .var (renameIdent env locals s)
    | .letBind x rhs body => .letBind x (rewriteExpr env locals rhs) (rewriteExpr env (x :: locals) body)
    | .call callee args => .call (renameIdent env locals callee) (rewriteArgs env locals args)
    | .qualCall a m args =>
      let args' := rewriteArgs env locals args
      if inLocals locals a then .qualCall a m args'
      else match env.qualResolve a m with | some sym => .call sym args' | none => .qualCall a m args'
    | .ufcsCall recv method sm args =>
      .ufcsCall (rewriteExpr env locals recv) (ufcsRewriteName env locals method) sm (rewriteArgs env locals args)
    | .fieldAccess recv f => .fieldAccess (rewriteExpr env locals recv) f
  def rewriteArgs (env : HygieneEnv) (locals : List String) : List Expr → List Expr
    | [] => []
    | a :: as => rewriteExpr env locals a :: rewriteArgs env locals as
end

/-- 22. Zero capture of local variables during identifier rewriting. -/
theorem rewriteExpr_var_local_no_capture (env : HygieneEnv) (locals : List String)
    (x : String) (hloc : inLocals locals x = true) :
    rewriteExpr env locals (.var (.raw x)) = .var (.raw x) := by simp [rewriteExpr, renameIdent, hloc]

/-- 23. Lexical `let`-shadowing preserves the binder and shields self-references. -/
theorem rewriteExpr_let_shadows_self (env : HygieneEnv) (locals : List String) (x : String) (rhs : Expr) :
    rewriteExpr env locals (.letBind x rhs (.var (.raw x))) =
    .letBind x (rewriteExpr env locals rhs) (.var (.raw x)) := by simp [rewriteExpr, renameIdent, inLocals]

/-- 24. Zero capture of locally shadowed module-alias names in `a.m(args)`. -/
theorem rewriteExpr_qualCall_local_alias_no_capture (env : HygieneEnv) (locals : List String)
    (a m : String) (args : List Expr) (hloc : inLocals locals a = true) :
    rewriteExpr env locals (.qualCall a m args) = .qualCall a m (rewriteArgs env locals args) := by
  simp [rewriteExpr, hloc]

/-- 25. Fail-closed qualified lookup when `env.qualResolve a m = none`. -/
theorem rewriteExpr_qualCall_private_fail_closed (env : HygieneEnv) (locals : List String)
    (a m : String) (args : List Expr) (hnone : env.qualResolve a m = none) :
    rewriteExpr env locals (.qualCall a m args) = .qualCall a m (rewriteArgs env locals args) := by
  simp only [rewriteExpr]; by_cases hloc : inLocals locals a = true <;> simp [hloc, hnone]

/-- 26. Zero capture of builtin member names during UFCS and safe-mut rewriting. -/
theorem rewriteExpr_ufcs_builtin_no_capture (env : HygieneEnv) (locals : List String)
    (recv : Expr) (m : String) (sm : Bool) (args : List Expr) (hbi : env.builtins m = true) :
    rewriteExpr env locals (.ufcsCall recv (.raw m) sm args) =
    .ufcsCall (rewriteExpr env locals recv) (.raw m) sm (rewriteArgs env locals args) := by
  simp [rewriteExpr, ufcsRewriteName, hbi]

/-- 27. Zero capture of locally shadowed names during UFCS rewriting. -/
theorem rewriteExpr_ufcs_local_no_capture (env : HygieneEnv) (locals : List String)
    (recv : Expr) (m : String) (sm : Bool) (args : List Expr) (hloc : inLocals locals m = true) :
    rewriteExpr env locals (.ufcsCall recv (.raw m) sm args) =
    .ufcsCall (rewriteExpr env locals recv) (.raw m) sm (rewriteArgs env locals args) := by
  simp [rewriteExpr, ufcsRewriteName, hloc]

/-- 28. Zero capture of struct/record field names during UFCS rewriting. -/
theorem rewriteExpr_ufcs_field_no_capture (env : HygieneEnv) (locals : List String)
    (recv : Expr) (m : String) (sm : Bool) (args : List Expr) (hfld : env.structFields m = true) :
    rewriteExpr env locals (.ufcsCall recv (.raw m) sm args) =
    .ufcsCall (rewriteExpr env locals recv) (.raw m) sm (rewriteArgs env locals args) := by
  simp [rewriteExpr, ufcsRewriteName, hfld]

/-- 29. Field access names (`recv.field`) are never captured or renamed. -/
theorem rewriteExpr_fieldAccess_no_capture (env : HygieneEnv) (locals : List String)
    (recv : Expr) (f : String) :
    rewriteExpr env locals (.fieldAccess recv f) = .fieldAccess (rewriteExpr env locals recv) f := rfl

/-- 30. Argument list rewriting preserves exact call arity. -/
theorem rewriteArgs_length (env : HygieneEnv) (locals : List String) (args : List Expr) :
    (rewriteArgs env locals args).length = args.length := by
  induction args with | nil => rfl | cons a rest ih => simp [rewriteArgs, ih]
def EnvTargetsMangled (env : HygieneEnv) : Prop :=
  (∀ x sym, env.visibleFns x = some sym → ∃ k s, sym = .mangled k s) ∧
  (∀ a m sym, env.qualResolve a m = some sym → ∃ k s, sym = .mangled k s)
private theorem renameIdent_idempotent (env : HygieneEnv) (locals : List String)
    (hm : EnvTargetsMangled env) (s : SymName) :
    renameIdent env locals (renameIdent env locals s) = renameIdent env locals s := by
  cases s with
  | mangled k n => rfl
  | raw x =>
    by_cases hloc : inLocals locals x = true
    · simp [renameIdent, hloc]
    · cases hvf : env.visibleFns x with
      | none => simp [renameIdent, hloc, hvf]
      | some sym => rcases hm.1 x sym hvf with ⟨k, n, rfl⟩; simp [renameIdent, hloc, hvf]
private theorem ufcsRewriteName_idempotent (env : HygieneEnv) (locals : List String)
    (hm : EnvTargetsMangled env) (s : SymName) :
    ufcsRewriteName env locals (ufcsRewriteName env locals s) = ufcsRewriteName env locals s := by
  cases s with
  | mangled k n => rfl
  | raw m =>
    by_cases hguard : (env.builtins m || inLocals locals m || env.structFields m) = true
    · simp [ufcsRewriteName, hguard]
    · cases hvf : env.visibleFns m with
      | none => simp [ufcsRewriteName, hguard, hvf]
      | some sym => rcases hm.1 m sym hvf with ⟨k, n, rfl⟩; simp [ufcsRewriteName, hguard, hvf]
mutual
  /-- 31. Rewrite idempotence on the mangled workspace namespace. -/
  theorem rewriteExpr_idempotent (env : HygieneEnv) (locals : List String)
      (hm : EnvTargetsMangled env) (e : Expr) :
      rewriteExpr env locals (rewriteExpr env locals e) = rewriteExpr env locals e := by
    cases e with
    | lit n => rfl
    | var s => simp [rewriteExpr, renameIdent_idempotent env locals hm s]
    | letBind x rhs body =>
      simp [rewriteExpr, rewriteExpr_idempotent env locals hm rhs, rewriteExpr_idempotent env (x :: locals) hm body]
    | call callee args =>
      simp [rewriteExpr, renameIdent_idempotent env locals hm callee, rewriteArgs_idempotent env locals hm args]
    | qualCall a m args =>
      by_cases hloc : inLocals locals a = true
      · simp [rewriteExpr, hloc, rewriteArgs_idempotent env locals hm args]
      · cases hqr : env.qualResolve a m with
        | none => simp [rewriteExpr, hloc, hqr, rewriteArgs_idempotent env locals hm args]
        | some sym =>
          rcases hm.2 a m sym hqr with ⟨k, n, rfl⟩
          simp [rewriteExpr, hloc, hqr, renameIdent, rewriteArgs_idempotent env locals hm args]
    | ufcsCall recv method sm args =>
      simp [rewriteExpr, rewriteExpr_idempotent env locals hm recv,
        ufcsRewriteName_idempotent env locals hm method, rewriteArgs_idempotent env locals hm args]
    | fieldAccess recv f => simp [rewriteExpr, rewriteExpr_idempotent env locals hm recv]
  theorem rewriteArgs_idempotent (env : HygieneEnv) (locals : List String)
      (hm : EnvTargetsMangled env) (args : List Expr) :
      rewriteArgs env locals (rewriteArgs env locals args) = rewriteArgs env locals args := by
    cases args with
    | nil => rfl
    | cons a rest => simp [rewriteArgs, rewriteExpr_idempotent env locals hm a, rewriteArgs_idempotent env locals hm rest]
end

/-! === PART 5: OPERATIONAL SEMANTIC PRESERVATION & COUNTEREXAMPLES === -/

structure SemModel where
  localVal   : String → Nat
  globalVal  : SymName → Nat
  fnSem      : SymName → List Nat → Nat
  builtinSem : String → Bool → Nat → List Nat → Nat
  fieldSem   : Nat → String → Nat
  qualSem    : String → String → List Nat → Nat
def SemModel.bindLocal (sem : SemModel) (x : String) (v : Nat) : SemModel :=
  { sem with localVal := fun y => if y == x then v else sem.localVal y }
def SemPreserved (env : HygieneEnv) (sem : SemModel) : Prop :=
  (∀ x sym, env.visibleFns x = some sym →
    sem.globalVal sym = sem.globalVal (.raw x) ∧ ∀ vs, sem.fnSem sym vs = sem.fnSem (.raw x) vs) ∧
  (∀ a m sym, env.qualResolve a m = some sym → ∀ vs, sem.fnSem sym vs = sem.qualSem a m vs)
mutual
  def evalExpr (env : HygieneEnv) (sem : SemModel) (locals : List String) : Expr → Nat
    | .lit n => n
    | .var (.raw x) => if inLocals locals x then sem.localVal x else sem.globalVal (.raw x)
    | .var (.mangled k s) => sem.globalVal (.mangled k s)
    | .letBind x rhs body => evalExpr env (sem.bindLocal x (evalExpr env sem locals rhs)) (x :: locals) body
    | .call callee args => sem.fnSem callee (evalArgs env sem locals args)
    | .qualCall a m args => sem.qualSem a m (evalArgs env sem locals args)
    | .ufcsCall recv method sm args =>
      let rv := evalExpr env sem locals recv
      let avs := evalArgs env sem locals args
      match method with
      | .mangled k s => sem.fnSem (.mangled k s) (rv :: avs)
      | .raw m =>
        if env.builtins m || inLocals locals m || env.structFields m then sem.builtinSem m sm rv avs
        else sem.fnSem (.raw m) (rv :: avs)
    | .fieldAccess recv f => sem.fieldSem (evalExpr env sem locals recv) f
  def evalArgs (env : HygieneEnv) (sem : SemModel) (locals : List String) : List Expr → List Nat
    | [] => []
    | a :: as => evalExpr env sem locals a :: evalArgs env sem locals as
end
mutual
  /-- 32. Full structural-induction operational semantic preservation across linked boundaries. -/
  theorem evalExpr_rewrite_sound (env : HygieneEnv) (sem : SemModel)
      (locals : List String) (hm : EnvTargetsMangled env) (hs : SemPreserved env sem)
      (e : Expr) :
      evalExpr env sem locals (rewriteExpr env locals e) = evalExpr env sem locals e := by
    cases e with
    | lit n => rfl
    | var s =>
      cases s with
      | mangled k n => rfl
      | raw x =>
        by_cases hloc : inLocals locals x = true
        · simp [rewriteExpr, renameIdent, evalExpr, hloc]
        · cases hvf : env.visibleFns x with
          | none => simp [rewriteExpr, renameIdent, evalExpr, hloc, hvf]
          | some sym =>
            rcases hm.1 x sym hvf with ⟨k, n, rfl⟩
            simp [rewriteExpr, renameIdent, evalExpr, hloc, hvf, (hs.1 x (.mangled k n) hvf).1]
    | letBind x rhs body =>
      simp only [rewriteExpr, evalExpr]
      rw [evalExpr_rewrite_sound env sem locals hm hs rhs]
      exact evalExpr_rewrite_sound env (sem.bindLocal x _) (x :: locals) hm hs body
    | call callee args =>
      simp only [rewriteExpr, evalExpr]; rw [evalArgs_rewrite_sound env sem locals hm hs args]
      cases callee with
      | mangled k n => rfl
      | raw x =>
        by_cases hloc : inLocals locals x = true
        · simp [renameIdent, hloc]
        · cases hvf : env.visibleFns x with
          | none => simp [renameIdent, hloc, hvf]
          | some sym => simp [renameIdent, hloc, hvf, (hs.1 x sym hvf).2]
    | qualCall a m args =>
      by_cases hloc : inLocals locals a = true
      · simp only [rewriteExpr, hloc, ↓reduceIte, evalExpr]; rw [evalArgs_rewrite_sound env sem locals hm hs args]
      · cases hqr : env.qualResolve a m with
        | none =>
          simp only [rewriteExpr, hloc, hqr, Bool.false_eq_true, ↓reduceIte, evalExpr]
          rw [evalArgs_rewrite_sound env sem locals hm hs args]
        | some sym =>
          simp only [rewriteExpr, hloc, hqr, Bool.false_eq_true, ↓reduceIte, evalExpr]
          rw [evalArgs_rewrite_sound env sem locals hm hs args]; exact hs.2 a m sym hqr _
    | ufcsCall recv method sm args =>
      simp only [rewriteExpr, evalExpr]
      rw [evalExpr_rewrite_sound env sem locals hm hs recv, evalArgs_rewrite_sound env sem locals hm hs args]
      cases method with
      | mangled k n => rfl
      | raw m =>
        by_cases hguard : (env.builtins m || inLocals locals m || env.structFields m) = true
        · simp [ufcsRewriteName, hguard]
        · cases hvf : env.visibleFns m with
          | none => simp [ufcsRewriteName, hguard, hvf]
          | some sym =>
            rcases hm.1 m sym hvf with ⟨k, n, rfl⟩
            simp [ufcsRewriteName, hguard, hvf, (hs.1 m (.mangled k n) hvf).2]
    | fieldAccess recv f =>
      simp only [rewriteExpr, evalExpr]; rw [evalExpr_rewrite_sound env sem locals hm hs recv]
  theorem evalArgs_rewrite_sound (env : HygieneEnv) (sem : SemModel)
      (locals : List String) (hm : EnvTargetsMangled env) (hs : SemPreserved env sem)
      (args : List Expr) :
      evalArgs env sem locals (rewriteArgs env locals args) = evalArgs env sem locals args := by
    cases args with
    | nil => rfl
    | cons a rest =>
      simp [rewriteArgs, evalArgs, evalExpr_rewrite_sound env sem locals hm hs a,
        evalArgs_rewrite_sound env sem locals hm hs rest]
end
def naiveUfcsRewrite (visibleFns : String → Option SymName) : Expr → Expr
  | .ufcsCall recv (.raw m) sm args =>
    match visibleFns m with | some sym => .ufcsCall recv sym sm args | none => .ufcsCall recv (.raw m) sm args
  | e => e

/-- 33. Counterexample: naive UFCS rewriting corrupts `xs*.push(42)`; hygienic rewrite preserves it. -/
theorem counterexample_naive_ufcs_corrupts_builtin :
    ∃ (env : HygieneEnv) (e : Expr),
      naiveUfcsRewrite env.visibleFns e ≠ e ∧ rewriteExpr env [] e = e := by
  let env : HygieneEnv := ⟨isBuiltinMember, fun _ => false,
    fun s => if s == "push" then some (.mangled ⟨0, 1⟩ "push") else none, fun _ _ => none⟩
  let e : Expr := .ufcsCall (.var (.raw "xs")) (.raw "push") true [.lit 42]
  exact ⟨env, e, by intro h; simp [env, e, naiveUfcsRewrite] at h, rfl⟩
def naiveQualRewrite (qualResolve : String → String → Option SymName) : Expr → Expr
  | .qualCall a m args =>
    match qualResolve a m with | some sym => .call sym args | none => .qualCall a m args
  | e => e

/-- 34. Counterexample: shadow-oblivious alias rewriting corrupts local `m.f(1)`. -/
theorem counterexample_naive_alias_corrupts_local :
    ∃ (env : HygieneEnv) (locals : List String) (e : Expr),
      naiveQualRewrite env.qualResolve e ≠ e ∧ rewriteExpr env locals e = e := by
  let env : HygieneEnv := ⟨isBuiltinMember, fun _ => false, fun _ => none,
    fun a m => if a == "m" && m == "f" then some (.mangled ⟨0, 2⟩ "f") else none⟩
  let e : Expr := .qualCall "m" "f" [.lit 1]
  exact ⟨env, ["m"], e, by intro h; simp [env, e, naiveQualRewrite] at h, rfl⟩

end ZedVerify.ZedcB15D14WorkspaceLinkHygieneSound
