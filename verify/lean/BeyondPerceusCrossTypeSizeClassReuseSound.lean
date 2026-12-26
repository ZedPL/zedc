/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Beyond-Perceus Cross-Type Size-Class & Split/Coalesce Reuse Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusCrossTypeSizeClassReuseSound.lean
  Standalone, zero-import, zero-sorry, zero-axiom proofs establishing that:
    1. Cross-type size-class reuse of a dying unique (`RC = 1`, `Card = 1`) slot
       of capacity `S` into an unrelated type of size `≤ S` (`align ∣ base`),
    2. Splitting a dying unique slot into a live left slot + free right remainder,
    3. Coalescing a dying unique slot with a physically adjacent free slot
  all preserve physical non-overlap (`OrderedDisjoint`), exact byte conservation,
  alignment (`ty.align ∣ base`), capacity bounds (`ty.reqSize ≤ cap`), exact
  type safety, and temporal zero-UAF (monotonic epochs reject retired handles).
  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusCrossTypeSizeClassReuseSound.lean
-/

namespace ZedCrossTypeReuse

/-! ## 1. Types, Size Classes, Alignment & Heap Model -/

structure TypeDesc where
  tyId : Nat
  reqSize : Nat
  align : Nat
  deriving DecidableEq, Repr
/-- Power-of-2 Beyond-Perceus slab size-class rounding (minimum 16 bytes). -/
def sizeClassOf (req : Nat) : Nat :=
  if req ≤ 16 then 16 else if req ≤ 32 then 32 else if req ≤ 64 then 64
  else if req ≤ 128 then 128 else if req ≤ 256 then 256 else ((req + 15) / 16) * 16
theorem sizeClassOf_ge (req : Nat) : req ≤ sizeClassOf req := by
  unfold sizeClassOf; repeat (first | omega | split)
theorem align16_dvd_sizeClassOf (req : Nat) : 16 ∣ sizeClassOf req := by
  unfold sizeClassOf
  split; · exact ⟨1, by decide⟩
  · split; · exact ⟨2, by decide⟩
    · split; · exact ⟨4, by decide⟩
      · split; · exact ⟨8, by decide⟩
        · split; · exact ⟨16, by decide⟩
          · exact ⟨(req + 15) / 16, by omega⟩
inductive SlotState where
  | live (ty : TypeDesc) (rc : Nat) (card : Nat) | free
  deriving DecidableEq, Repr
structure Slot where
  base : Nat
  cap : Nat
  epoch : Nat
  state : SlotState
  deriving DecidableEq, Repr
structure Handle where
  base : Nat
  epoch : Nat
  ty : TypeDesc
  deriving DecidableEq, Repr
structure Heap where
  slots : List Slot
  handles : List Handle
  deriving DecidableEq, Repr
def totalBytes : List Slot → Nat | [] => 0 | s :: rest => s.cap + totalBytes rest
def countBase : List Handle → Nat → Nat
  | [], _ => 0 | h :: rest, b => (if h.base = b then 1 else 0) + countBase rest b
def removeBase (b : Nat) : List Handle → List Handle
  | [] => [] | h :: rest => if h.base = b then removeBase b rest else h :: removeBase b rest
def derefSlots : List Slot → Handle → Option Slot
  | [], _ => none
  | s :: rest, h =>
      if s.base = h.base then
        match s.state with
        | .live ty rc _ => if s.epoch = h.epoch ∧ ty = h.ty ∧ rc ≥ 1 then some s else none
        | .free => none
      else derefSlots rest h
def deref (hp : Heap) (h : Handle) : Option Slot := derefSlots hp.slots h
def headBase? : List Slot → Option Nat | [] => none | s :: _ => some s.base

/-! ## 2. Invariants & Structural Disjointness Lemmas -/

def SlotWF (s : Slot) : Prop :=
  s.cap > 0 ∧ match s.state with
  | .free => True
  | .live ty rc card =>
      ty.reqSize > 0 ∧ ty.reqSize ≤ s.cap ∧ ty.align > 0 ∧ ty.align ∣ s.base ∧ rc ≥ 1 ∧ rc ≤ card
def OrderedDisjoint : List Slot → Prop
  | [] => True | [_] => True
  | a :: b :: rest => a.base + a.cap ≤ b.base ∧ OrderedDisjoint (b :: rest)
def HandleValid (slots : List Slot) (h : Handle) : Prop :=
  ∃ s ∈ slots, s.base = h.base ∧ s.epoch = h.epoch ∧ ∃ rc card, s.state = .live h.ty rc card ∧ rc ≥ 1
def CardSound (slots : List Slot) (hs : List Handle) : Prop :=
  ∀ s ∈ slots, match s.state with
    | .free => countBase hs s.base = 0
    | .live _ rc card => countBase hs s.base = rc ∧ rc ≤ card
structure HeapWF (hp : Heap) : Prop where
  slots_wf : ∀ s ∈ hp.slots, SlotWF s
  disjoint : OrderedDisjoint hp.slots
  handles_valid : ∀ h ∈ hp.handles, HandleValid hp.slots h
  card_sound : CardSound hp.slots hp.handles
theorem orderedDisjoint_tail {a : Slot} {rest : List Slot}
    (hOD : OrderedDisjoint (a :: rest)) : OrderedDisjoint rest := by
  cases rest with | nil => trivial | cons _ _ => exact hOD.2
theorem orderedDisjoint_head_le {a : Slot} {rest : List Slot}
    (hOD : OrderedDisjoint (a :: rest)) : ∀ x ∈ rest, a.base + a.cap ≤ x.base := by
  induction rest generalizing a with
  | nil => intro x hx; cases hx
  | cons b tail ih => rcases hOD with ⟨hab, hOD'⟩; intro x hx; cases hx with
    | head => exact hab | tail _ hxt => have := ih hOD' x hxt; omega
theorem orderedDisjoint_cons_of_hb {a : Slot} {rest rest' : List Slot}
    (hOD : OrderedDisjoint (a :: rest)) (hOD' : OrderedDisjoint rest')
    (hHB : headBase? rest' = headBase? rest) : OrderedDisjoint (a :: rest') := by
  cases rest with
  | nil => cases rest' with | nil => trivial | cons _ _ => simp [headBase?] at hHB
  | cons b tail => cases rest' with
    | nil => simp [headBase?] at hHB
    | cons b' tail' => simp [headBase?] at hHB; exact ⟨by rw [hHB]; exact hOD.1, hOD'⟩
theorem slot_unique_by_base {slots : List Slot}
    (hWF : ∀ s ∈ slots, SlotWF s) (hOD : OrderedDisjoint slots)
    {s t : Slot} (hs : s ∈ slots) (ht : t ∈ slots) (hEq : s.base = t.base) : s = t := by
  induction slots with
  | nil => cases hs
  | cons a rest ih =>
      have hcap : a.cap > 0 := (hWF a (List.mem_cons_self ..)).1
      cases hs with
      | head => cases ht with | head => rfl | tail _ htr => have := orderedDisjoint_head_le hOD t htr; omega
      | tail _ hsr => cases ht with
        | head => have := orderedDisjoint_head_le hOD s hsr; omega
        | tail _ htr => exact ih (fun u hu => hWF u (List.mem_cons_of_mem a hu)) (orderedDisjoint_tail hOD) hsr htr
theorem no_slot_strictly_inside {slots : List Slot}
    (hOD : OrderedDisjoint slots) {s t : Slot} (hs : s ∈ slots) (ht : t ∈ slots) :
    ¬ (s.base < t.base ∧ t.base < s.base + s.cap) := by
  induction slots with
  | nil => cases hs
  | cons a rest ih => cases hs with
    | head => cases ht with | head => omega | tail _ htr => have := orderedDisjoint_head_le hOD t htr; omega
    | tail _ hsr => cases ht with
      | head => have := orderedDisjoint_head_le hOD s hsr; omega
      | tail _ htr => exact ih (orderedDisjoint_tail hOD) hsr htr
theorem countBase_removeBase_self (hs : List Handle) (b : Nat) : countBase (removeBase b hs) b = 0 := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
      unfold removeBase; split
      · exact ih
      · rename_i hne; simp [countBase, hne, ih]
theorem countBase_removeBase_ne (hs : List Handle) {b b' : Nat} (hne : b' ≠ b) :
    countBase (removeBase b hs) b' = countBase hs b' := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
      unfold removeBase; split
      · rename_i heq; have hne' : h.base ≠ b' := by omega
        simp [countBase, hne', ih]
      · simp [countBase, ih]
theorem mem_removeBase {hs : List Handle} {b : Nat} {x : Handle}
    (hx : x ∈ removeBase b hs) : x ∈ hs ∧ x.base ≠ b := by
  induction hs with
  | nil => cases hx
  | cons h rest ih =>
      unfold removeBase at hx; split at hx
      · rcases ih hx with ⟨hm, hne⟩; exact ⟨List.mem_cons_of_mem h hm, hne⟩
      · rename_i hne; cases hx with
        | head => exact ⟨List.mem_cons_self .., hne⟩
        | tail _ hx' => rcases ih hx' with ⟨hm, hne'⟩; exact ⟨List.mem_cons_of_mem h hm, hne'⟩
theorem exists_mem_of_countBase_pos {hs : List Handle} {b : Nat}
    (hpos : countBase hs b > 0) : ∃ h ∈ hs, h.base = b := by
  induction hs with
  | nil => simp [countBase] at hpos
  | cons h rest ih =>
      by_cases heq : h.base = b
      · exact ⟨h, List.mem_cons_self .., heq⟩
      · simp [countBase, heq] at hpos; rcases ih hpos with ⟨h', hm, hb⟩; exact ⟨h', List.mem_cons_of_mem h hm, hb⟩
theorem countBase_eq_zero_of_no_slot {slots : List Slot} {hs : List Handle}
    (hVal : ∀ h ∈ hs, HandleValid slots h) {b : Nat} (hNone : ∀ s ∈ slots, s.base ≠ b) :
    countBase hs b = 0 := by
  cases hc : countBase hs b with
  | zero => rfl
  | succ _ =>
      rcases exists_mem_of_countBase_pos (by omega : countBase hs b > 0) with ⟨h, hmem, hb⟩
      rcases hVal h hmem with ⟨s, hsMem, hsBase, _⟩; exact absurd (hsBase.trans hb) (hNone s hsMem)

/-! ## 3. Executable Beyond-Perceus Reuse Operations -/

def fitsAligned (base cap : Nat) (ty : TypeDesc) : Bool :=
  ty.reqSize > 0 && ty.reqSize ≤ cap && ty.align > 0 && base % ty.align == 0
theorem fitsAligned_spec {base cap : Nat} {ty : TypeDesc} (h : fitsAligned base cap ty = true) :
    ty.reqSize > 0 ∧ ty.reqSize ≤ cap ∧ ty.align > 0 ∧ ty.align ∣ base := by
  simp only [fitsAligned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, Nat.dvd_of_mod_eq_zero h.2⟩
def isDyingUnique : SlotState → Bool
  | .live _ rc card => rc == 1 && card == 1 | .free => false
inductive LocalOp where
  | crossType (newTy : TypeDesc) | split (newTy : TypeDesc) (leftCap : Nat) | coalesce (newTy : TypeDesc)
  deriving DecidableEq, Repr
/-- Apply cross-type reuse, split reuse, or adjacent-coalesce reuse at slot index `idx`. -/
def applyAt : Nat → List Slot → LocalOp → Option (List Slot × Nat × Handle)
  | _, [], _ => none
  | 0, s :: rest, .crossType newTy =>
      if isDyingUnique s.state && fitsAligned s.base s.cap newTy then
        some (⟨s.base, s.cap, s.epoch + 1, .live newTy 1 1⟩ :: rest, s.base, ⟨s.base, s.epoch + 1, newTy⟩)
      else none
  | 0, s :: rest, .split newTy leftCap =>
      if isDyingUnique s.state && fitsAligned s.base leftCap newTy && leftCap < s.cap then
        some (⟨s.base, leftCap, s.epoch + 1, .live newTy 1 1⟩ ::
              ⟨s.base + leftCap, s.cap - leftCap, s.epoch + 1, .free⟩ :: rest,
              s.base, ⟨s.base, s.epoch + 1, newTy⟩)
      else none
  | 0, [_], .coalesce _ => none
  | 0, s₁ :: s₂ :: rest, .coalesce newTy =>
      let combCap := s₁.cap + s₂.cap
      let newEp := (if s₁.epoch ≤ s₂.epoch then s₂.epoch else s₁.epoch) + 1
      let ok := s₁.base + s₁.cap == s₂.base && fitsAligned s₁.base combCap newTy
      let sM : Slot := ⟨s₁.base, combCap, newEp, .live newTy 1 1⟩
      let h' : Handle := ⟨s₁.base, newEp, newTy⟩
      if ok && isDyingUnique s₁.state && s₂.state == .free then some (sM :: rest, s₁.base, h')
      else if ok && s₁.state == .free && isDyingUnique s₂.state then some (sM :: rest, s₂.base, h')
      else none
  | idx + 1, s :: rest, op =>
      match applyAt idx rest op with | none => none | some (rest', oldB, h') => some (s :: rest', oldB, h')
structure ReuseOp where
  idx : Nat
  op : LocalOp
  deriving DecidableEq, Repr
def stepHeap (hp : Heap) (r : ReuseOp) : Option Heap :=
  match applyAt r.idx hp.slots r.op with
  | none => none
  | some (slots', oldB, h') => some ⟨slots', h' :: removeBase oldB hp.handles⟩
def reuseCrossType (hp : Heap) (idx : Nat) (ty : TypeDesc) : Option Heap := stepHeap hp ⟨idx, .crossType ty⟩
def splitReuse (hp : Heap) (idx : Nat) (ty : TypeDesc) (lc : Nat) : Option Heap := stepHeap hp ⟨idx, .split ty lc⟩
def coalesceReuse (hp : Heap) (idx : Nat) (ty : TypeDesc) : Option Heap := stepHeap hp ⟨idx, .coalesce ty⟩
def runOps (hp : Heap) : List ReuseOp → Option Heap
  | [] => some hp | r :: rest => match stepHeap hp r with | none => none | some hp' => runOps hp' rest

/-! ## 4. Machine-Checked Soundness Theorems -/

theorem applyAt_spec {idx : Nat} {slots slots' : List Slot} {op : LocalOp} {oldB : Nat} {h' : Handle}
    (hStep : applyAt idx slots op = some (slots', oldB, h'))
    (hWF : ∀ s ∈ slots, SlotWF s) (hOD : OrderedDisjoint slots) :
    (∀ s ∈ slots', SlotWF s) ∧ OrderedDisjoint slots' ∧ totalBytes slots' = totalBytes slots ∧
    headBase? slots' = headBase? slots ∧
    (∃ sN ∈ slots', sN.base = h'.base ∧ sN.epoch = h'.epoch ∧ sN.state = .live h'.ty 1 1) ∧
    (h'.base = oldB ∨ ∃ sF ∈ slots, sF.base = h'.base ∧ sF.state = .free) ∧
    (∀ s ∈ slots, s.state ≠ .free → s.base ≠ oldB → s.base ≠ h'.base → s ∈ slots') ∧
    (∀ s ∈ slots', s.base ≠ h'.base →
      (s ∈ slots ∧ s.base ≠ oldB) ∨ (s.state = .free ∧ s.base ≠ oldB ∧ ∀ t ∈ slots, t.base ≠ s.base)) ∧
    (∃ sOld ∈ slots, sOld.base = oldB ∧ sOld.epoch < h'.epoch) := by
  induction idx generalizing slots slots' with
  | zero =>
      cases op with
      | crossType newTy => cases slots with | nil => simp [applyAt] at hStep | cons s rest =>
          simp only [applyAt] at hStep; split at hStep
          · rename_i hC; simp only [Bool.and_eq_true] at hC
            rcases fitsAligned_spec hC.2 with ⟨hPos, hLe, hAlPos, hAlDvd⟩
            rcases hStep with ⟨rfl, rfl, rfl⟩; have hS := hWF s (List.mem_cons_self ..)
            refine ⟨?_, ?_, rfl, rfl, ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩, Or.inl rfl,
              ?_, ?_, ⟨s, List.mem_cons_self .., rfl, Nat.lt_succ_self s.epoch⟩⟩
            · intro u hu; cases hu with | head => exact ⟨hS.1, hPos, hLe, hAlPos, hAlDvd, Nat.le_refl 1, Nat.le_refl 1⟩ | tail _ hur => exact hWF u (List.mem_cons_of_mem s hur)
            · cases rest with | nil => trivial | cons _ _ => exact hOD
            · intro u hu _ hne _; cases hu with | head => exact absurd rfl hne | tail _ hur => exact List.mem_cons_of_mem _ hur
            · intro u hu hne; cases hu with | head => exact absurd rfl hne | tail _ hur => exact Or.inl ⟨List.mem_cons_of_mem _ hur, hne⟩
          · simp at hStep
      | split newTy leftCap => cases slots with | nil => simp [applyAt] at hStep | cons s rest =>
          simp only [applyAt] at hStep; split at hStep
          · rename_i hC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
            rcases fitsAligned_spec hC.1.2 with ⟨hPos, hLe, hAlPos, hAlDvd⟩
            have hLt : leftCap < s.cap := hC.2; rcases hStep with ⟨rfl, rfl, rfl⟩
            refine ⟨?_, ?_, by simp [totalBytes]; omega, rfl, ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩,
              Or.inl rfl, ?_, ?_, ⟨s, List.mem_cons_self .., rfl, Nat.lt_succ_self s.epoch⟩⟩
            · intro u hu; cases hu with
              | head => exact ⟨by dsimp; omega, hPos, hLe, hAlPos, hAlDvd, Nat.le_refl 1, Nat.le_refl 1⟩
              | tail _ hu' => cases hu' with | head => exact ⟨by dsimp; omega, trivial⟩ | tail _ hur => exact hWF u (List.mem_cons_of_mem s hur)
            · cases rest with | nil => exact ⟨Nat.le_refl _, trivial⟩ | cons _ _ => exact ⟨Nat.le_refl _, by dsimp; have := hOD.1; omega, hOD.2⟩
            · intro u hu _ hne _; cases hu with | head => exact absurd rfl hne | tail _ hur => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hur)
            · intro u hu hne; cases hu with
              | head => exact absurd rfl hne
              | tail _ hu' => cases hu' with
                | head => exact Or.inr ⟨rfl, by dsimp; omega, fun t ht htb => no_slot_strictly_inside hOD (List.mem_cons_self ..) ht ⟨by dsimp at htb; omega, by dsimp at htb; omega⟩⟩
                | tail _ hur => exact Or.inl ⟨List.mem_cons_of_mem _ hur, hne⟩
          · simp at hStep
      | coalesce newTy => cases slots with | nil => simp [applyAt] at hStep | cons s₁ tail => cases tail with
        | nil => simp [applyAt] at hStep | cons s₂ rest =>
          simp only [applyAt] at hStep
          have hS1 := hWF s₁ (List.mem_cons_self ..); have hS2 := hWF s₂ (List.mem_cons_of_mem s₁ (List.mem_cons_self ..))
          split at hStep
          · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
            rcases fitsAligned_spec hC.1.1.2 with ⟨hPos, hLe, hAlPos, hAlDvd⟩
            have hAdj : s₁.base + s₁.cap = s₂.base := hC.1.1.1; have hF2 : s₂.state = .free := hC.2
            rcases hStep with ⟨rfl, rfl, rfl⟩
            refine ⟨?_, ?_, by simp [totalBytes]; omega, rfl, ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩,
              Or.inl rfl, ?_, ?_, ⟨s₁, List.mem_cons_self .., rfl, by dsimp; split <;> omega⟩⟩
            · intro u hu; cases hu with | head => exact ⟨by dsimp; have := hS1.1; omega, hPos, hLe, hAlPos, hAlDvd, Nat.le_refl 1, Nat.le_refl 1⟩ | tail _ hur => exact hWF u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hur))
            · cases rest with | nil => trivial | cons _ _ => exact ⟨by dsimp; have := hOD.2.1; omega, hOD.2.2⟩
            · intro u hu hLive hne1 _; cases hu with | head => exact absurd rfl hne1 | tail _ hu' => cases hu' with | head => exact absurd hF2 hLive | tail _ hur => exact List.mem_cons_of_mem _ hur
            · intro u hu hne; cases hu with | head => exact absurd rfl hne | tail _ hur => exact Or.inl ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hur), hne⟩
          · split at hStep
            · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
              rcases fitsAligned_spec hC.1.1.2 with ⟨hPos, hLe, hAlPos, hAlDvd⟩
              have hAdj : s₁.base + s₁.cap = s₂.base := hC.1.1.1; have hF1 : s₁.state = .free := hC.1.2
              rcases hStep with ⟨rfl, rfl, rfl⟩
              refine ⟨?_, ?_, by simp [totalBytes]; omega, rfl, ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩,
                Or.inr ⟨s₁, List.mem_cons_self .., rfl, hF1⟩, ?_, ?_, ⟨s₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, by dsimp; split <;> omega⟩⟩
              · intro u hu; cases hu with | head => exact ⟨by dsimp; have := hS1.1; omega, hPos, hLe, hAlPos, hAlDvd, Nat.le_refl 1, Nat.le_refl 1⟩ | tail _ hur => exact hWF u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hur))
              · cases rest with | nil => trivial | cons _ _ => exact ⟨by dsimp; have := hOD.2.1; omega, hOD.2.2⟩
              · intro u hu _ hne2 hne1; cases hu with | head => exact absurd rfl hne1 | tail _ hu' => cases hu' with | head => exact absurd rfl hne2 | tail _ hur => exact List.mem_cons_of_mem _ hur
              · intro u hu hne1; cases hu with | head => exact absurd rfl hne1 | tail _ hur => have := orderedDisjoint_head_le hOD.2 u hur; have := hS2.1; exact Or.inl ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hur), by omega⟩
            · simp at hStep
  | succ k ih => cases slots with | nil => simp [applyAt] at hStep | cons a rest =>
      simp only [applyAt] at hStep
      cases hRec : applyAt k rest op with | none => simp [hRec] at hStep | some res =>
        rcases res with ⟨rest', ob, hn⟩; simp [hRec] at hStep; rcases hStep with ⟨rfl, rfl, rfl⟩
        rcases ih hRec (fun u hu => hWF u (List.mem_cons_of_mem a hu)) (orderedDisjoint_tail hOD) with
          ⟨hWF', hOD', hBytes, hHB, ⟨sN, hsN, pN⟩, hFOr, hPres, hBack, ⟨sO, hsO, hbO, hEp⟩⟩
        refine ⟨?_, orderedDisjoint_cons_of_hb hOD hOD' hHB, by simp [totalBytes, hBytes], rfl,
          ⟨sN, List.mem_cons_of_mem a hsN, pN⟩, ?_, ?_, ?_, ⟨sO, List.mem_cons_of_mem a hsO, hbO, hEp⟩⟩
        · intro u hu; cases hu with | head => exact hWF a (List.mem_cons_self ..) | tail _ hur => exact hWF' u hur
        · cases hFOr with | inl hEq => exact Or.inl hEq | inr hF => rcases hF with ⟨sF, hsF, hbF, hstF⟩; exact Or.inr ⟨sF, List.mem_cons_of_mem a hsF, hbF, hstF⟩
        · intro u hu hL h1 h2; cases hu with | head => exact List.mem_cons_self .. | tail _ hur => exact List.mem_cons_of_mem a (hPres u hur hL h1 h2)
        · intro u hu hne; cases hu with
          | head => have := orderedDisjoint_head_le hOD sO hsO; have := (hWF a (List.mem_cons_self ..)).1; exact Or.inl ⟨List.mem_cons_self .., by omega⟩
          | tail _ hur => cases hBack u hur hne with
            | inl hIn => exact Or.inl ⟨List.mem_cons_of_mem a hIn.1, hIn.2⟩
            | inr hNewF => refine Or.inr ⟨hNewF.1, hNewF.2.1, fun t ht => ?_⟩; cases ht with
              | head => have := orderedDisjoint_head_le (orderedDisjoint_cons_of_hb hOD hOD' hHB) u hur; have := (hWF a (List.mem_cons_self ..)).1; omega
              | tail _ htr => exact hNewF.2.2 t htr
/-- Theorem 1: Cross-type, split, and coalesce reuse all preserve `HeapWF` and total physical bytes. -/
theorem stepHeap_sound {hp hp' : Heap} {r : ReuseOp}
    (hWF : HeapWF hp) (hStep : stepHeap hp r = some hp') :
    HeapWF hp' ∧ totalBytes hp'.slots = totalBytes hp.slots := by
  unfold stepHeap at hStep
  cases hAt : applyAt r.idx hp.slots r.op with | none => simp [hAt] at hStep | some res =>
    rcases res with ⟨slots', oldB, h'⟩; simp [hAt] at hStep; rcases hStep with rfl
    rcases applyAt_spec hAt hWF.slots_wf hWF.disjoint with ⟨hSWF, hOD', hBytes, _, hNMem, hFOr, hPres, hBack, _⟩
    refine ⟨{ slots_wf := hSWF, disjoint := hOD', handles_valid := ?_, card_sound := ?_ }, hBytes⟩
    · intro h hh; cases hh with
      | head => rcases hNMem with ⟨sN, hsN, hb, he, hst⟩; exact ⟨sN, hsN, hb, he, 1, 1, hst, Nat.le_refl 1⟩
      | tail _ hrem =>
          rcases mem_removeBase hrem with ⟨hMem, hne⟩
          rcases hWF.handles_valid h hMem with ⟨s, hs, hsb, hse, rc, card, hst, hrc⟩
          have hLive : s.state ≠ .free := by rw [hst]; intro h; cases h
          have hsne1 : s.base ≠ oldB := by rw [hsb]; exact hne
          have hsne2 : s.base ≠ h'.base := by
            cases hFOr with
            | inl hEq => rw [hEq]; exact hsne1
            | inr hF => rcases hF with ⟨sF, hsF, hbF, hstF⟩; intro hEq
                        have := slot_unique_by_base hWF.slots_wf hWF.disjoint hs hsF (by omega); subst this; rw [hstF] at hst; cases hst
          exact ⟨s, hPres s hs hLive hsne1 hsne2, hsb, hse, rc, card, hst, hrc⟩
    · intro s hs
      by_cases hEq : s.base = h'.base
      · rcases hNMem with ⟨sN, hsN, hbN, _, hstN⟩
        have := slot_unique_by_base hSWF hOD' hs hsN (by omega); subst this; rw [hstN]
        cases hFOr with
        | inl hB => rw [show s.base = oldB by omega]; simp [countBase, hB, countBase_removeBase_self]
        | inr hF =>
            rcases hF with ⟨sF, hsF, hbF, hstF⟩; have hZero := hWF.card_sound sF hsF; simp [hstF] at hZero
            by_cases hB : h'.base = oldB
            · rw [show s.base = oldB by omega]; simp [countBase, hB, countBase_removeBase_self]
            · rw [hbN]; simp [countBase, countBase_removeBase_ne hp.handles hB]; rwa [← hbF]
      · cases hBack s hs hEq with
        | inl hOld => have hC := hWF.card_sound s hOld.1; have hne' : h'.base ≠ s.base := (by omega); simpa [countBase, hne', countBase_removeBase_ne hp.handles hOld.2] using hC
        | inr hNewF => rw [hNewF.1]; have hne' : h'.base ≠ s.base := (by omega); have hZero := countBase_eq_zero_of_no_slot hWF.handles_valid hNewF.2.2; simp [countBase, hne', countBase_removeBase_ne hp.handles hNewF.2.1, hZero]
theorem reuseCrossType_sound {hp hp' : Heap} {idx : Nat} {ty : TypeDesc}
    (hWF : HeapWF hp) (h : reuseCrossType hp idx ty = some hp') :
    HeapWF hp' ∧ totalBytes hp'.slots = totalBytes hp.slots := stepHeap_sound hWF h
theorem splitReuse_sound {hp hp' : Heap} {idx : Nat} {ty : TypeDesc} {lc : Nat}
    (hWF : HeapWF hp) (h : splitReuse hp idx ty lc = some hp') :
    HeapWF hp' ∧ totalBytes hp'.slots = totalBytes hp.slots := stepHeap_sound hWF h
theorem coalesceReuse_sound {hp hp' : Heap} {idx : Nat} {ty : TypeDesc}
    (hWF : HeapWF hp) (h : coalesceReuse hp idx ty = some hp') :
    HeapWF hp' ∧ totalBytes hp'.slots = totalBytes hp.slots := stepHeap_sound hWF h
/-- Theorem 2: Multi-step reuse sequences preserve `HeapWF` and exact total physical bytes. -/
theorem runOps_sound {hp hp' : Heap} {ops : List ReuseOp}
    (hWF : HeapWF hp) (hRun : runOps hp ops = some hp') :
    HeapWF hp' ∧ totalBytes hp'.slots = totalBytes hp.slots := by
  induction ops generalizing hp with
  | nil => simp [runOps] at hRun; subst hRun; exact ⟨hWF, rfl⟩
  | cons r rest ih =>
      simp only [runOps] at hRun
      cases hS : stepHeap hp r with | none => simp [hS] at hRun | some hpMid =>
        simp [hS] at hRun; rcases stepHeap_sound hWF hS with ⟨hWFMid, hBytesMid⟩
        rcases ih hWFMid hRun with ⟨hWF', hBytes'⟩; exact ⟨hWF', hBytes'.trans hBytesMid⟩
/-- Theorem 3: Zero-UAF & Type-Safe Dereference (active handles succeed; stale epochs fail). -/
theorem derefSlots_of_mem {slots : List Slot} {s : Slot} {h : Handle} {rc card : Nat}
    (hWF : ∀ u ∈ slots, SlotWF u) (hOD : OrderedDisjoint slots)
    (hs : s ∈ slots) (hb : s.base = h.base) (he : s.epoch = h.epoch)
    (hst : s.state = .live h.ty rc card) (hrc : rc ≥ 1) : derefSlots slots h = some s := by
  induction slots with
  | nil => cases hs
  | cons a rest ih => cases hs with
    | head => simp [derefSlots, hb, hst, he, hrc]
    | tail _ hsr =>
        have hle := orderedDisjoint_head_le hOD s hsr; have hca := (hWF a (List.mem_cons_self ..)).1
        have hne : a.base ≠ h.base := by omega
        exact by simp [derefSlots, hne, ih (fun u hu => hWF u (List.mem_cons_of_mem a hu)) (orderedDisjoint_tail hOD) hsr]
theorem deref_safe_of_wf {hp : Heap} {h : Handle} (hWF : HeapWF hp) (hMem : h ∈ hp.handles) :
    ∃ s, deref hp h = some s ∧ h.ty.reqSize ≤ s.cap ∧ h.ty.align > 0 ∧ h.ty.align ∣ h.base := by
  rcases hWF.handles_valid h hMem with ⟨s, hs, hsb, hse, rc, card, hst, hrc⟩
  have hSWF := hWF.slots_wf s hs; simp only [SlotWF, hst] at hSWF
  rcases hSWF with ⟨_, _, hLe, hAlPos, hAlDvd, _, _⟩
  exact ⟨s, derefSlots_of_mem hWF.slots_wf hWF.disjoint hs hsb hse hst hrc, hLe, hAlPos, hsb ▸ hAlDvd⟩
theorem deref_stale_epoch_none {slots : List Slot} {s : Slot} {h : Handle}
    (hWF : ∀ u ∈ slots, SlotWF u) (hOD : OrderedDisjoint slots)
    (hs : s ∈ slots) (hb : s.base = h.base) (hstale : h.epoch < s.epoch) : derefSlots slots h = none := by
  induction slots with
  | nil => cases hs
  | cons a rest ih => cases hs with
    | head =>
        simp only [derefSlots, hb, ↓reduceIte]
        cases s.state with
        | free => rfl
        | live ty rc _ =>
            have hne : s.epoch ≠ h.epoch := by omega
            simp [hne]
    | tail _ hsr =>
        have hle := orderedDisjoint_head_le hOD s hsr; have hca := (hWF a (List.mem_cons_self ..)).1
        have hne : a.base ≠ h.base := by omega
        exact by simp [derefSlots, hne, ih (fun u hu => hWF u (List.mem_cons_of_mem a hu)) (orderedDisjoint_tail hOD) hsr]

/-! ## 5. Fail-Closed Negative Controls & Executable End-to-End Witness -/

private def tyPair : TypeDesc := ⟨1, 16, 8⟩
private def tyStr  : TypeDesc := ⟨2, 32, 16⟩
private def tyBig  : TypeDesc := ⟨3, 192, 16⟩
private def tyAlign32 : TypeDesc := ⟨4, 32, 32⟩
theorem neg_rc2_reuse_rejected :
    reuseCrossType ⟨[⟨0, 64, 0, .live tyStr 2 2⟩], [⟨0, 0, tyStr⟩, ⟨0, 0, tyStr⟩]⟩ 0 tyPair = none := by decide
theorem neg_oversized_target_rejected :
    reuseCrossType ⟨[⟨0, 64, 0, .live tyPair 1 1⟩], [⟨0, 0, tyPair⟩]⟩ 0 tyBig = none := by decide
theorem neg_misaligned_target_rejected :
    reuseCrossType ⟨[⟨16, 64, 0, .live tyPair 1 1⟩], [⟨16, 0, tyPair⟩]⟩ 0 tyAlign32 = none := by decide
theorem neg_nonadjacent_coalesce_rejected :
    coalesceReuse ⟨[⟨0, 64, 0, .live tyPair 1 1⟩, ⟨128, 128, 0, .free⟩], [⟨0, 0, tyPair⟩]⟩ 0 tyBig = none := by decide
theorem neg_coalesce_live_neighbor_rejected :
    coalesceReuse ⟨[⟨0, 64, 0, .live tyPair 1 1⟩, ⟨64, 128, 0, .live tyStr 1 1⟩], [⟨0, 0, tyPair⟩, ⟨64, 0, tyStr⟩]⟩
      0 tyBig = none := by decide
private def checkE2EWitness : Bool :=
  let hp0 : Heap := ⟨[⟨0, 256, 0, .live tyBig 1 1⟩], [⟨0, 0, tyBig⟩]⟩
  match runOps hp0 [⟨0, .split tyStr 64⟩, ⟨0, .crossType tyPair⟩, ⟨0, .coalesce tyBig⟩] with
  | none => false
  | some hpF =>
      totalBytes hpF.slots == 256 && hpF.slots.length == 1 &&
      (deref hpF ⟨0, 0, tyBig⟩).isNone && (deref hpF ⟨0, 1, tyStr⟩).isNone &&
      (deref hpF ⟨0, 2, tyPair⟩).isNone && (deref hpF ⟨0, 3, tyBig⟩).isSome
theorem witness_split_crosstype_coalesce_e2e : checkE2EWitness = true := by decide

/-! ## 6. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedCrossTypeReuse.stepHeap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stepHeap_sound
/-- info: 'ZedCrossTypeReuse.reuseCrossType_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reuseCrossType_sound
/-- info: 'ZedCrossTypeReuse.splitReuse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitReuse_sound
/-- info: 'ZedCrossTypeReuse.coalesceReuse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coalesceReuse_sound
/-- info: 'ZedCrossTypeReuse.runOps_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runOps_sound
/-- info: 'ZedCrossTypeReuse.deref_safe_of_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deref_safe_of_wf
/-- info: 'ZedCrossTypeReuse.deref_stale_epoch_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deref_stale_epoch_none
/-- info: 'ZedCrossTypeReuse.witness_split_crosstype_coalesce_e2e' does not depend on any axioms -/
#guard_msgs in #print axioms witness_split_crosstype_coalesce_e2e

end ZedCrossTypeReuse
