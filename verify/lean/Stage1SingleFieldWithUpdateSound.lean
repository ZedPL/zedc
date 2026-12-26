/-!
  Stage1SingleFieldWithUpdateSound.lean
  CLAUDE S52 Single-Field Record `with` Update Frame-Preservation Soundness

  Zero-trust Lean 4.36.0 proof (pure core + Init, zero external imports).

  Models Zed Stage 1 lowering (`lower_with.zed`) for nested record updates
  `root with { f0.f1...fk = v }` across both 1-field unboxed word-structs
  and multi-field heap-boxed structs (COW and unique in-place fast path).
-/

namespace ZedVerify.Stage1SingleFieldWithUpdateSound

/-! ## Part 1: Types, Struct Registry, and Layout Representation -/

abbrev StructId := Nat
abbrev FieldId := Nat
abbrev Addr := Nat
abbrev Word := Int

inductive FieldTy where
  | scalar : FieldTy
  | structRef : StructId → FieldTy
  deriving DecidableEq, Repr

structure StructDecl where
  fields : List (FieldId × FieldTy)
  deriving DecidableEq, Repr

abbrev StructEnv := StructId → Option StructDecl

/-- A struct is lowered as an unboxed 1-field word-struct iff it has exactly 1 field. -/
def StructDecl.isOneField (d : StructDecl) : Bool := d.fields.length == 1

def lookupFieldAux : List (FieldId × FieldTy) → FieldId → Nat → Option (Nat × FieldTy)
  | [], _, _ => none
  | (fid, fty) :: rest, target, idx =>
      if fid == target then some (idx, fty) else lookupFieldAux rest target (idx + 1)

def StructDecl.lookupField (d : StructDecl) (fid : FieldId) : Option (Nat × FieldTy) :=
  lookupFieldAux d.fields fid 0

theorem lookupFieldAux_lt {fs : List (FieldId × FieldTy)} {fid : FieldId}
    {base idx : Nat} {fty : FieldTy}
    (h : lookupFieldAux fs fid base = some (idx, fty)) :
    base ≤ idx ∧ idx < base + fs.length := by
  induction fs generalizing base with
  | nil => simp [lookupFieldAux] at h
  | cons hd tl ih =>
      rcases hd with ⟨f0, t0⟩
      simp only [lookupFieldAux] at h
      by_cases heq : (f0 == fid) = true
      · simp [heq] at h; rcases h with ⟨rfl, rfl⟩; simp only [List.length_cons]; omega
      · simp [heq] at h; have hrec := ih h; simp only [List.length_cons]; omega

theorem lookupField_lt {d : StructDecl} {fid : FieldId} {idx : Nat} {fty : FieldTy}
    (h : d.lookupField fid = some (idx, fty)) : idx < d.fields.length := by
  have haux := lookupFieldAux_lt h; omega

theorem lookupField_oneField_idx_zero {d : StructDecl} {fid : FieldId} {idx : Nat} {fty : FieldTy}
    (h1 : d.isOneField = true) (hl : d.lookupField fid = some (idx, fty)) : idx = 0 := by
  have hlt := lookupField_lt hl; simp [StructDecl.isOneField] at h1; omega

/-! ## Part 2: Heap Machine Model and Slot-Frame Primitives -/

structure BoxObj where
  rc : Nat
  slots : List Word
  deriving DecidableEq, Repr

abbrev Heap := List BoxObj

def wordToAddr? (w : Word) : Option Addr :=
  if w < 0 then none else some w.toNat

def addrToWord (a : Addr) : Word := Int.ofNat a

theorem wordToAddr?_addrToWord (a : Addr) : wordToAddr? (addrToWord a) = some a := by
  unfold wordToAddr? addrToWord
  split
  · exact absurd ‹_› (Int.not_lt.mpr (Int.natCast_nonneg a))
  · rfl

theorem lt_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

def Heap.readSlot (h : Heap) (a : Addr) (idx : Nat) : Option Word :=
  match h[a]? with
  | none => none | some obj => obj.slots[idx]?

def Heap.alloc (h : Heap) (slots : List Word) : Heap × Addr :=
  (h ++ [{ rc := 1, slots := slots }], h.length)

/-- Functional COW box update (`s1_box_set`): allocates a fresh box, leaving all existing boxes untouched. -/
def Heap.boxSetCow (h : Heap) (a : Addr) (idx : Nat) (w : Word) : Option (Heap × Addr) :=
  match h[a]? with
  | none => none | some obj => if idx < obj.slots.length then some (h.alloc (obj.slots.set idx w)) else none

/-- Unique in-place box update (`emit_box_set_fast`): succeeds only when `obj.rc == 1`. -/
def Heap.boxSetInPlace (h : Heap) (a : Addr) (idx : Nat) (w : Word) : Option (Heap × Addr) :=
  match h[a]? with
  | none => none
  | some obj =>
      if obj.rc == 1 && idx < obj.slots.length then
        some (h.set a { obj with slots := obj.slots.set idx w }, a)
      else none

def HeapExtends (h h' : Heap) : Prop :=
  h.length ≤ h'.length ∧ ∀ b : Addr, b < h.length → h'[b]? = h[b]?

def HeapPreservesExcept (h h' : Heap) (a : Addr) : Prop :=
  h'.length = h.length ∧ ∀ b : Addr, b ≠ a → h'[b]? = h[b]?

theorem HeapExtends.refl (h : Heap) : HeapExtends h h := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem HeapExtends.trans {h1 h2 h3 : Heap}
    (h12 : HeapExtends h1 h2) (h23 : HeapExtends h2 h3) : HeapExtends h1 h3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun b hb => by
    rw [h23.2 b (Nat.lt_of_lt_of_le hb h12.1), h12.2 b hb]⟩

theorem HeapExtends.readSlot_preserved {h h' : Heap} (hext : HeapExtends h h')
    {b : Addr} (hb : b < h.length) (idx : Nat) : h'.readSlot b idx = h.readSlot b idx := by
  simp [Heap.readSlot, hext.2 b hb]

theorem boxSetCow_addr_and_len {h h' : Heap} {a a' idx : Nat} {w : Word}
    (hset : h.boxSetCow a idx w = some (h', a')) :
    a' = h.length ∧ h'.length = h.length + 1 := by
  unfold Heap.boxSetCow at hset
  cases hget : h[a]? with
  | none => simp [hget] at hset
  | some obj =>
      simp only [hget, Heap.alloc] at hset
      split at hset
      · simp only [Option.some.injEq, Prod.mk.injEq] at hset
        rcases hset with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
      · cases hset

/-! ### Section A: Heap & Slot Primitive Theorems (Theorems 1–6) -/

/-- Theorem 1: Reading slot `i` of a freshly allocated box yields `slots[i]?`. -/
theorem alloc_read_fresh (h : Heap) (slots : List Word) (i : Nat) :
    (h.alloc slots).1.readSlot (h.alloc slots).2 i = slots[i]? := by
  simp [Heap.alloc, Heap.readSlot]

/-- Theorem 2: `Heap.alloc` monotonically extends the heap, preserving all prior boxes. -/
theorem alloc_preserves_old (h : Heap) (slots : List Word) :
    HeapExtends h (h.alloc slots).1 :=
  ⟨by simp [Heap.alloc], fun b hb => by simp [Heap.alloc, List.getElem?_append_left hb]⟩

/-- Theorem 3: `Heap.boxSetCow` writes `w` into target slot `idx` of the fresh box. -/
theorem boxSetCow_target_slot {h h' : Heap} {a a' idx : Nat} {w : Word}
    (hset : h.boxSetCow a idx w = some (h', a')) : h'.readSlot a' idx = some w := by
  unfold Heap.boxSetCow at hset
  cases hget : h[a]? with
  | none => simp [hget] at hset
  | some obj =>
      simp only [hget] at hset
      split at hset
      · rename_i hlt; cases hset; simp [Heap.readSlot, hlt]
      · cases hset

/-- Theorem 4: `Heap.boxSetCow` preserves every sibling slot `j ≠ idx` identically. -/
theorem boxSetCow_preserves_sibling_slot {h h' : Heap} {a a' idx j : Nat} {w : Word}
    (hset : h.boxSetCow a idx w = some (h', a')) (hne : j ≠ idx) :
    h'.readSlot a' j = h.readSlot a j := by
  unfold Heap.boxSetCow at hset
  cases hget : h[a]? with
  | none => simp [hget] at hset
  | some obj =>
      simp only [hget] at hset
      split at hset
      · cases hset; simp [Heap.readSlot, hget, List.getElem?_set_ne (Ne.symm hne)]
      · cases hset

/-- Theorem 5: `Heap.boxSetCow` extends the heap monotonically, leaving all existing boxes intact. -/
theorem boxSetCow_preserves_all_existing_boxes {h h' : Heap} {a a' idx : Nat} {w : Word}
    (hset : h.boxSetCow a idx w = some (h', a')) : HeapExtends h h' := by
  unfold Heap.boxSetCow at hset
  cases hget : h[a]? with
  | none => simp [hget] at hset
  | some obj =>
      simp only [hget] at hset
      split at hset
      · cases hset; exact alloc_preserves_old h (obj.slots.set idx w)
      · cases hset

/-- Theorem 6: `Heap.boxSetCow` returns a strictly fresh address `a' ≠ b` for all `b < h.length`. -/
theorem boxSetCow_fresh_addr_ne_existing {h h' : Heap} {a a' idx : Nat} {w : Word}
    (hset : h.boxSetCow a idx w = some (h', a')) {b : Addr} (hb : b < h.length) : a' ≠ b := by
  rcases boxSetCow_addr_and_len hset with ⟨rfl, _⟩
  exact Nat.ne_of_gt hb

/-! ### Section B: Unique In-Place Fast-Path Frame Preservation & Non-Aliasing (Theorems 7–10) -/

/-- Theorem 7: In-place fast-path update writes `w` to the target slot `idx`. -/
theorem boxSetInPlace_target_slot {h h' : Heap} {a a' idx : Nat} {w : Word}
    (hset : h.boxSetInPlace a idx w = some (h', a')) :
    a' = a ∧ h'.readSlot a' idx = some w := by
  unfold Heap.boxSetInPlace at hset
  cases hget : h[a]? with
  | none => simp [hget] at hset
  | some obj =>
      have ha : a < h.length := lt_of_getElem?_eq_some hget
      simp only [hget] at hset
      split at hset
      · rename_i hcond
        have hlt : idx < obj.slots.length := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
        cases hset
        exact ⟨rfl, by simp [Heap.readSlot, ha, hlt]⟩
      · cases hset

/-- Theorem 8: In-place fast-path update preserves every sibling slot `j ≠ idx` identically. -/
theorem boxSetInPlace_preserves_sibling_slot {h h' : Heap} {a a' idx j : Nat} {w : Word}
    (hset : h.boxSetInPlace a idx w = some (h', a')) (hne : j ≠ idx) :
    h'.readSlot a' j = h.readSlot a j := by
  unfold Heap.boxSetInPlace at hset
  cases hget : h[a]? with
  | none => simp [hget] at hset
  | some obj =>
      have ha : a < h.length := lt_of_getElem?_eq_some hget
      simp only [hget] at hset
      split at hset
      · cases hset
        simp only [Heap.readSlot, List.getElem?_set_self ha, hget, List.getElem?_set_ne (Ne.symm hne)]
      · cases hset

/-- Theorem 9: In-place fast-path update on address `a` preserves every other heap box `b ≠ a`. -/
theorem boxSetInPlace_preserves_other_boxes {h h' : Heap} {a a' idx : Nat} {w : Word}
    (hset : h.boxSetInPlace a idx w = some (h', a')) : HeapPreservesExcept h h' a := by
  unfold Heap.boxSetInPlace at hset
  cases hget : h[a]? with
  | none => simp [hget] at hset
  | some obj =>
      simp only [hget] at hset
      split at hset
      · cases hset
        exact ⟨by simp, fun b hne => by simp [List.getElem?_set_ne (Ne.symm hne)]⟩
      · cases hset

/-- Theorem 10: In-place fast-path update rejects any shared box (`rc ≠ 1`). -/
theorem boxSetInPlace_rejects_shared_box {h : Heap} {a idx : Nat} {w : Word} {obj : BoxObj}
    (hget : h[a]? = some obj) (hshared : obj.rc ≠ 1) :
    h.boxSetInPlace a idx w = none := by
  unfold Heap.boxSetInPlace; rw [hget]; simp [beq_false_of_ne hshared]

/-! ## Part 3: S52-Fixed vs. Pre-S52 Unfixed Nested `with` Lowering -/

structure WalkFrame where
  curWord : Word
  slotIdx : Nat
  isOneField : Bool
  deriving DecidableEq, Repr

/-- S52-FIXED path descent (`walk_with_boxed_path`): tracks `isOneField` per level. -/
def walkPath (env : StructEnv) (h : Heap) :
    Word → StructId → List FieldId → Option (List WalkFrame × FieldTy)
  | _, _, [] => none
  | curWord, sid, [fid] =>
      match env sid with
      | none => none | some d =>
          match d.lookupField fid with
          | none => none | some (idx, fty) => some ([{ curWord, slotIdx := idx, isOneField := d.isOneField }], fty)
  | curWord, sid, fid :: rest =>
      match env sid with
      | none => none | some d =>
          match d.lookupField fid with
          | none => none
          | some (_, .scalar) => none
          | some (idx, .structRef subSid) =>
              if d.isOneField then
                match walkPath env h curWord subSid rest with
                | none => none | some (subFrames, leafTy) =>
                    some ({ curWord, slotIdx := idx, isOneField := true } :: subFrames, leafTy)
              else
                match wordToAddr? curWord with
                | none => none | some a =>
                    match h.readSlot a idx with
                    | none => none | some childWord =>
                        match walkPath env h childWord subSid rest with
                        | none => none | some (subFrames, leafTy) =>
                            some ({ curWord, slotIdx := idx, isOneField := false } :: subFrames, leafTy)

/-- S52-FIXED bottom-up rebuild (`apply_with_boxed`): skips heap mutation on 1-field frames. -/
def rebuildFrames (h : Heap) : List WalkFrame → Word → Option (Heap × Word)
  | [], leafWord => some (h, leafWord)
  | f :: rest, leafWord =>
      match rebuildFrames h rest leafWord with
      | none => none | some (h1, childWord) =>
          if f.isOneField then some (h1, childWord)
          else
            match wordToAddr? f.curWord with
            | none => none | some a =>
                match h1.boxSetCow a f.slotIdx childWord with
                | none => none | some (h2, newAddr) => some (h2, addrToWord newAddr)

def lowerWith (env : StructEnv) (h : Heap) (rootWord : Word) (rootSid : StructId)
    (path : List FieldId) (leafWord : Word) : Option (Heap × Word) :=
  match walkPath env h rootWord rootSid path with
  | none => none | some (frames, _) => rebuildFrames h frames leafWord

/-- S52-FIXED depth-1 fast path (`emit_box_set_fast` gated on `!isOneField`). -/
def lowerWithFast (env : StructEnv) (h : Heap) (rootWord : Word) (rootSid : StructId)
    (fid : FieldId) (leafWord : Word) (knownUnique : Bool) : Option (Heap × Word) :=
  match env rootSid with
  | none => none | some d =>
      match d.lookupField fid with
      | none => none | some (idx, _) =>
          if d.isOneField then some (h, leafWord)
          else
            match wordToAddr? rootWord with
            | none => none | some a =>
                let res := if knownUnique then h.boxSetInPlace a idx leafWord
                           else h.boxSetCow a idx leafWord
                match res with
                | none => none | some (h', a') => some (h', addrToWord a')

/-- PRE-S52 UNFIXED path descent: unconditionally dereferences every struct level. -/
def walkPathUnfixed (env : StructEnv) (h : Heap) :
    Word → StructId → List FieldId → Option (List (Word × Nat))
  | _, _, [] => none
  | curWord, sid, [fid] =>
      match env sid with
      | none => none | some d =>
          match d.lookupField fid with
          | none => none | some (idx, _) => some [(curWord, idx)]
  | curWord, sid, fid :: rest =>
      match env sid with
      | none => none | some d =>
          match d.lookupField fid with
          | none => none
          | some (_, .scalar) => none
          | some (idx, .structRef subSid) =>
              match wordToAddr? curWord with
              | none => none | some a =>
                  match h.readSlot a idx with
                  | none => none | some childWord =>
                      match walkPathUnfixed env h childWord subSid rest with
                      | none => none | some subFrames => some ((curWord, idx) :: subFrames)

def rebuildUnfixedCow (h : Heap) : List (Word × Nat) → Word → Option (Heap × Word)
  | [], leafWord => some (h, leafWord)
  | (cw, idx) :: rest, leafWord =>
      match rebuildUnfixedCow h rest leafWord with
      | none => none | some (h1, childWord) =>
          match wordToAddr? cw with
          | none => none | some a =>
              match h1.boxSetCow a idx childWord with
              | none => none | some (h2, newAddr) => some (h2, addrToWord newAddr)

def rebuildUnfixedInPlace (h : Heap) : List (Word × Nat) → Word → Option (Heap × Word)
  | [], leafWord => some (h, leafWord)
  | (cw, idx) :: rest, leafWord =>
      match rebuildUnfixedInPlace h rest leafWord with
      | none => none | some (h1, childWord) =>
          match wordToAddr? cw with
          | none => none | some a =>
              match h1.boxSetInPlace a idx childWord with
              | none => none | some (h2, newAddr) => some (h2, addrToWord newAddr)

def lowerWithUnfixed (env : StructEnv) (h : Heap) (rootWord : Word) (rootSid : StructId)
    (path : List FieldId) (leafWord : Word) : Option (Heap × Word) :=
  match walkPathUnfixed env h rootWord rootSid path with
  | none => none | some frames => rebuildUnfixedCow h frames leafWord

def lowerWithUnfixedInPlace (env : StructEnv) (h : Heap) (rootWord : Word) (rootSid : StructId)
    (path : List FieldId) (leafWord : Word) : Option (Heap × Word) :=
  match walkPathUnfixed env h rootWord rootSid path with
  | none => none | some frames => rebuildUnfixedInPlace h frames leafWord

/-! ### Section C: 1-Field Word-Struct Zero-Allocation & Non-Aliasing Soundness (Theorems 11–16) -/

def AllOneField (frames : List WalkFrame) : Prop := ∀ f ∈ frames, f.isOneField = true

/-- Theorem 11: Updating a top-level 1-field struct returns `(h, leafWord)` directly
    with zero heap reads, zero heap writes, and zero allocations. -/
theorem lowerWith_single_field_depth1_exact {env : StructEnv} {h : Heap}
    {rootWord leafWord : Word} {sid : StructId} {d : StructDecl} {fid : FieldId}
    {idx : Nat} {fty : FieldTy}
    (henv : env sid = some d) (h1 : d.isOneField = true)
    (hf : d.lookupField fid = some (idx, fty)) :
    lowerWith env h rootWord sid [fid] leafWord = some (h, leafWord) := by
  simp [lowerWith, walkPath, henv, hf, h1, rebuildFrames]

/-- Theorem 12: Rebuilding any arbitrary-depth chain of 1-field word-structs allocates
    zero heap boxes and returns `(h, leafWord)` identically. -/
theorem rebuildFrames_all_oneField_zero_alloc (h : Heap) (frames : List WalkFrame)
    (leafWord : Word) (hall : AllOneField frames) :
    rebuildFrames h frames leafWord = some (h, leafWord) := by
  induction frames with
  | nil => simp [rebuildFrames]
  | cons f rest ih =>
      have hf : f.isOneField = true := hall f (by simp)
      have hrest : AllOneField rest := fun x hx => hall x (by simp [hx])
      simp [rebuildFrames, ih hrest, hf]

/-- Theorem 13: Updating a 1-field struct whose scalar payload coincides with a live heap
    address `a` never dereferences, aliases, or corrupts `h[a]`. -/
theorem lowerWith_single_field_never_aliases_heap {env : StructEnv} {h : Heap}
    {a : Addr} {leafWord : Word} {sid : StructId} {d : StructDecl} {fid : FieldId}
    {idx : Nat} {fty : FieldTy}
    (henv : env sid = some d) (h1 : d.isOneField = true)
    (hf : d.lookupField fid = some (idx, fty)) :
    lowerWith env h (addrToWord a) sid [fid] leafWord = some (h, leafWord) ∧ h[a]? = h[a]? :=
  ⟨lowerWith_single_field_depth1_exact henv h1 hf, rfl⟩

/-- Theorem 14: The depth-1 fast path on a 1-field struct bypasses `boxSetInPlace`
    regardless of `knownUnique`, returning `(h, leafWord)` without touching the heap. -/
theorem lowerWithFast_single_field_bypasses_box_mutation {env : StructEnv} {h : Heap}
    {rootWord leafWord : Word} {sid : StructId} {d : StructDecl} {fid : FieldId}
    {idx : Nat} {fty : FieldTy} (knownUnique : Bool)
    (henv : env sid = some d) (h1 : d.isOneField = true)
    (hf : d.lookupField fid = some (idx, fty)) :
    lowerWithFast env h rootWord sid fid leafWord knownUnique = some (h, leafWord) := by
  simp [lowerWithFast, henv, hf, h1]

/-- Theorem 15: A single `.isOneField = true` frame in `rebuildFrames` is an exact identity. -/
theorem rebuildFrames_oneField_frame_noop (h : Heap) (f : WalkFrame) (rest : List WalkFrame)
    (leafWord : Word) (hf : f.isOneField = true) :
    rebuildFrames h (f :: rest) leafWord = rebuildFrames h rest leafWord := by
  simp only [rebuildFrames]
  cases rebuildFrames h rest leafWord with
  | none => rfl
  | some _ => simp [hf]

/-- Theorem 16: `rebuildFrames` is monotonically heap-extending at every nesting depth;
    no pre-existing enclosing or sibling heap slot is ever overwritten. -/
theorem rebuildFrames_heap_monotone {h h' : Heap} {frames : List WalkFrame}
    {leafWord outWord : Word}
    (hreb : rebuildFrames h frames leafWord = some (h', outWord)) : HeapExtends h h' := by
  induction frames generalizing h' outWord with
  | nil =>
      simp [rebuildFrames] at hreb; rcases hreb with ⟨rfl, rfl⟩; exact HeapExtends.refl h
  | cons f rest ih =>
      simp only [rebuildFrames] at hreb
      cases hrec : rebuildFrames h rest leafWord with
      | none => simp [hrec] at hreb
      | some p =>
          rcases p with ⟨h1, cw⟩
          simp only [hrec] at hreb
          have hext1 : HeapExtends h h1 := ih hrec
          by_cases h1f : f.isOneField = true
          · simp [h1f] at hreb; rcases hreb with ⟨rfl, rfl⟩; exact hext1
          · simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hreb
            cases hw : wordToAddr? f.curWord with
            | none => simp [hw] at hreb
            | some a =>
                simp only [hw] at hreb
                cases hset : h1.boxSetCow a f.slotIdx cw with
                | none => simp [hset] at hreb
                | some p2 =>
                    rcases p2 with ⟨h2, na⟩
                    simp only [hset, Option.some.injEq, Prod.mk.injEq] at hreb
                    rcases hreb with ⟨rfl, rfl⟩
                    exact HeapExtends.trans hext1 (boxSetCow_preserves_all_existing_boxes hset)

/-! ### Section D: Multi-Field & Mixed Nested Struct Frame Preservation (Theorems 17–24) -/

/-- Theorem 17: Depth-1 update on a multi-field struct writes `leafWord` to target slot `idx`. -/
theorem lowerWith_multifield_depth1_target_updated {env : StructEnv} {h h' : Heap}
    {a : Addr} {leafWord outWord : Word} {sid : StructId} {d : StructDecl}
    {fid : FieldId} {idx : Nat} {fty : FieldTy}
    (henv : env sid = some d) (hm : d.isOneField = false)
    (hf : d.lookupField fid = some (idx, fty))
    (hlow : lowerWith env h (addrToWord a) sid [fid] leafWord = some (h', outWord)) :
    ∃ a' : Addr, outWord = addrToWord a' ∧ h'.readSlot a' idx = some leafWord := by
  simp only [lowerWith, walkPath, henv, hf, hm, rebuildFrames,
             wordToAddr?_addrToWord, Bool.false_eq_true, ↓reduceIte] at hlow
  cases hset : h.boxSetCow a idx leafWord with
  | none => simp [hset] at hlow
  | some p =>
      rcases p with ⟨h2, na⟩
      simp only [hset, Option.some.injEq, Prod.mk.injEq] at hlow
      rcases hlow with ⟨rfl, rfl⟩
      exact ⟨na, rfl, boxSetCow_target_slot hset⟩

/-- Theorem 18: Depth-1 update on a multi-field struct preserves every sibling slot `j ≠ idx`. -/
theorem lowerWith_multifield_depth1_siblings_preserved {env : StructEnv} {h h' : Heap}
    {a : Addr} {leafWord outWord : Word} {sid : StructId} {d : StructDecl}
    {fid : FieldId} {idx j : Nat} {fty : FieldTy}
    (henv : env sid = some d) (hm : d.isOneField = false)
    (hf : d.lookupField fid = some (idx, fty))
    (hlow : lowerWith env h (addrToWord a) sid [fid] leafWord = some (h', outWord))
    (hne : j ≠ idx) :
    ∃ a' : Addr, outWord = addrToWord a' ∧ h'.readSlot a' j = h.readSlot a j := by
  simp only [lowerWith, walkPath, henv, hf, hm, rebuildFrames,
             wordToAddr?_addrToWord, Bool.false_eq_true, ↓reduceIte] at hlow
  cases hset : h.boxSetCow a idx leafWord with
  | none => simp [hset] at hlow
  | some p =>
      rcases p with ⟨h2, na⟩
      simp only [hset, Option.some.injEq, Prod.mk.injEq] at hlow
      rcases hlow with ⟨rfl, rfl⟩
      exact ⟨na, rfl, boxSetCow_preserves_sibling_slot hset hne⟩

/-- Theorem 19: 2-level mixed update `Outer (multi-field) -> Inner (1-field) -> f`
    writes `leafWord` directly into `Outer`'s slot for `Inner`, allocating only 1 box. -/
theorem lowerWith_nested_multifield_inner_single_field_target
    {env : StructEnv} {h h' : Heap} {outerAddr : Addr} {leafWord outWord : Word}
    {outerSid innerSid : StructId} {dOuter dInner : StructDecl}
    {fOuter fInner : FieldId} {outerIdx innerIdx : Nat} {innerFty : FieldTy}
    (hOuter : env outerSid = some dOuter) (hMulti : dOuter.isOneField = false)
    (hlOuter : dOuter.lookupField fOuter = some (outerIdx, .structRef innerSid))
    (hInner : env innerSid = some dInner) (hOne : dInner.isOneField = true)
    (hlInner : dInner.lookupField fInner = some (innerIdx, innerFty))
    (hlow : lowerWith env h (addrToWord outerAddr) outerSid [fOuter, fInner] leafWord
              = some (h', outWord)) :
    ∃ newOuter : Addr, outWord = addrToWord newOuter ∧
      h'.readSlot newOuter outerIdx = some leafWord ∧ h'.length = h.length + 1 := by
  simp only [lowerWith, walkPath, hOuter, hlOuter, hMulti, wordToAddr?_addrToWord,
             Bool.false_eq_true, ↓reduceIte] at hlow
  cases hread : h.readSlot outerAddr outerIdx with
  | none => simp [hread] at hlow
  | some innerWord =>
      simp only [hread, hInner, hlInner, hOne, rebuildFrames, ↓reduceIte,
                 Bool.false_eq_true, wordToAddr?_addrToWord] at hlow
      cases hset : h.boxSetCow outerAddr outerIdx leafWord with
      | none => simp [hset] at hlow
      | some p =>
          rcases p with ⟨h2, na⟩
          simp only [hset, Option.some.injEq, Prod.mk.injEq] at hlow
          rcases hlow with ⟨rfl, rfl⟩
          exact ⟨na, rfl, boxSetCow_target_slot hset, (boxSetCow_addr_and_len hset).2⟩

/-- Theorem 20: In `Outer (multi-field) -> Inner (1-field) -> f`, every outer sibling slot
    `j ≠ outerIdx` is preserved identically in the rebuilt outer record. -/
theorem lowerWith_nested_multifield_inner_single_field_siblings_preserved
    {env : StructEnv} {h h' : Heap} {outerAddr : Addr} {leafWord outWord : Word}
    {outerSid innerSid : StructId} {dOuter dInner : StructDecl}
    {fOuter fInner : FieldId} {outerIdx innerIdx j : Nat} {innerFty : FieldTy}
    (hOuter : env outerSid = some dOuter) (hMulti : dOuter.isOneField = false)
    (hlOuter : dOuter.lookupField fOuter = some (outerIdx, .structRef innerSid))
    (hInner : env innerSid = some dInner) (hOne : dInner.isOneField = true)
    (hlInner : dInner.lookupField fInner = some (innerIdx, innerFty))
    (hlow : lowerWith env h (addrToWord outerAddr) outerSid [fOuter, fInner] leafWord
              = some (h', outWord))
    (hne : j ≠ outerIdx) :
    ∃ newOuter : Addr, outWord = addrToWord newOuter ∧
      h'.readSlot newOuter j = h.readSlot outerAddr j := by
  simp only [lowerWith, walkPath, hOuter, hlOuter, hMulti, wordToAddr?_addrToWord,
             Bool.false_eq_true, ↓reduceIte] at hlow
  cases hread : h.readSlot outerAddr outerIdx with
  | none => simp [hread] at hlow
  | some innerWord =>
      simp only [hread, hInner, hlInner, hOne, rebuildFrames, ↓reduceIte,
                 Bool.false_eq_true, wordToAddr?_addrToWord] at hlow
      cases hset : h.boxSetCow outerAddr outerIdx leafWord with
      | none => simp [hset] at hlow
      | some p =>
          rcases p with ⟨h2, na⟩
          simp only [hset, Option.some.injEq, Prod.mk.injEq] at hlow
          rcases hlow with ⟨rfl, rfl⟩
          exact ⟨na, rfl, boxSetCow_preserves_sibling_slot hset hne⟩

/-- Theorem 21: Non-aliasing & non-corruption of enclosing record slots when the inner
    1-field struct's old payload equals `Outer`'s own heap address `outerAddr`. -/
theorem lowerWith_nested_multifield_inner_single_field_no_enclosing_corruption
    {env : StructEnv} {h h' : Heap} {outerAddr : Addr} {leafWord outWord : Word}
    {outerSid innerSid : StructId} {dOuter dInner : StructDecl}
    {fOuter fInner : FieldId} {outerIdx innerIdx : Nat} {innerFty : FieldTy}
    (hOuter : env outerSid = some dOuter) (hMulti : dOuter.isOneField = false)
    (hlOuter : dOuter.lookupField fOuter = some (outerIdx, .structRef innerSid))
    (hInner : env innerSid = some dInner) (hOne : dInner.isOneField = true)
    (hlInner : dInner.lookupField fInner = some (innerIdx, innerFty))
    (hSelfPayload : h.readSlot outerAddr outerIdx = some (addrToWord outerAddr))
    (hOuterValid : outerAddr < h.length)
    (hlow : lowerWith env h (addrToWord outerAddr) outerSid [fOuter, fInner] leafWord
              = some (h', outWord)) :
    ∃ newOuter : Addr, outWord = addrToWord newOuter ∧
      newOuter ≠ outerAddr ∧ HeapExtends h h' ∧
      (∀ s : Nat, h'.readSlot outerAddr s = h.readSlot outerAddr s) := by
  simp only [lowerWith, walkPath, hOuter, hlOuter, hMulti, wordToAddr?_addrToWord,
             hSelfPayload, hInner, hlInner, hOne, rebuildFrames, ↓reduceIte,
             Bool.false_eq_true] at hlow
  cases hset : h.boxSetCow outerAddr outerIdx leafWord with
  | none => simp [hset] at hlow
  | some p =>
      rcases p with ⟨h2, na⟩
      simp only [hset, Option.some.injEq, Prod.mk.injEq] at hlow
      rcases hlow with ⟨rfl, rfl⟩
      have hext := boxSetCow_preserves_all_existing_boxes hset
      exact ⟨na, rfl, boxSetCow_fresh_addr_ne_existing hset hOuterValid, hext,
             fun s => hext.readSlot_preserved hOuterValid s⟩

/-- Theorem 22: 3-level mixed nesting `Top (multi) -> Mid (multi) -> Wrap (1-field) -> v`
    updates the leaf cleanly, preserves all sibling slots at both `Top` and `Mid`, and
    extends the heap monotonically. -/
theorem lowerWith_depth3_mixed_frame_preservation
    {env : StructEnv} {h h' : Heap} {topAddr midAddr : Addr} {leafWord outWord : Word}
    {topSid midSid wrapSid : StructId} {dTop dMid dWrap : StructDecl}
    {fTop fMid fWrap : FieldId} {topIdx midIdx wrapIdx : Nat} {wrapFty : FieldTy}
    (hTop : env topSid = some dTop) (hTopMulti : dTop.isOneField = false)
    (hlTop : dTop.lookupField fTop = some (topIdx, .structRef midSid))
    (hMid : env midSid = some dMid) (hMidMulti : dMid.isOneField = false)
    (hlMid : dMid.lookupField fMid = some (midIdx, .structRef wrapSid))
    (hWrap : env wrapSid = some dWrap) (hWrapOne : dWrap.isOneField = true)
    (hlWrap : dWrap.lookupField fWrap = some (wrapIdx, wrapFty))
    (hTopRead : h.readSlot topAddr topIdx = some (addrToWord midAddr))
    (hlow : lowerWith env h (addrToWord topAddr) topSid [fTop, fMid, fWrap] leafWord
              = some (h', outWord)) :
    ∃ newTop newMid : Addr,
      outWord = addrToWord newTop ∧
      h'.readSlot newTop topIdx = some (addrToWord newMid) ∧
      h'.readSlot newMid midIdx = some leafWord ∧
      (∀ j, j ≠ topIdx → h'.readSlot newTop j = h.readSlot topAddr j) ∧
      (∀ k, k ≠ midIdx → h'.readSlot newMid k = h.readSlot midAddr k) ∧
      HeapExtends h h' := by
  simp only [lowerWith, walkPath, hTop, hlTop, hTopMulti, wordToAddr?_addrToWord,
             hTopRead, hMid, hlMid, hMidMulti, Bool.false_eq_true, ↓reduceIte] at hlow
  cases hMidRead : h.readSlot midAddr midIdx with
  | none => simp [hMidRead] at hlow
  | some wrapWord =>
      simp only [hMidRead, hWrap, hlWrap, hWrapOne, rebuildFrames, ↓reduceIte,
                 Bool.false_eq_true, wordToAddr?_addrToWord] at hlow
      cases hsetMid : h.boxSetCow midAddr midIdx leafWord with
      | none => simp [hsetMid] at hlow
      | some pMid =>
          rcases pMid with ⟨h1, newMid⟩
          simp only [hsetMid] at hlow
          cases hsetTop : h1.boxSetCow topAddr topIdx (addrToWord newMid) with
          | none => simp [hsetTop] at hlow
          | some pTop =>
              rcases pTop with ⟨h2, newTop⟩
              simp only [hsetTop, Option.some.injEq, Prod.mk.injEq] at hlow
              rcases hlow with ⟨rfl, rfl⟩
              have hext1 := boxSetCow_preserves_all_existing_boxes hsetMid
              have hext2 := boxSetCow_preserves_all_existing_boxes hsetTop
              rcases boxSetCow_addr_and_len hsetMid with ⟨hMidAddr, hMidLen⟩
              have hNewMidLt : newMid < h1.length := by rw [hMidAddr, hMidLen]; exact Nat.lt_succ_self _
              have hTopLt : topAddr < h.length := by
                unfold Heap.readSlot at hTopRead
                cases hget : h[topAddr]? with
                | none => simp [hget] at hTopRead
                | some _ => exact lt_of_getElem?_eq_some hget
              refine ⟨newTop, newMid, rfl, boxSetCow_target_slot hsetTop, ?_, ?_, ?_,
                      HeapExtends.trans hext1 hext2⟩
              · rw [hext2.readSlot_preserved hNewMidLt midIdx]; exact boxSetCow_target_slot hsetMid
              · intro j hj; rw [boxSetCow_preserves_sibling_slot hsetTop hj]
                exact hext1.readSlot_preserved hTopLt j
              · intro k hk; rw [hext2.readSlot_preserved hNewMidLt k]
                exact boxSetCow_preserves_sibling_slot hsetMid hk

/-- Theorem 23: Any successful `lowerWith` at arbitrary depth preserves all slots of every
    unrelated pre-existing heap record `r < h.length`. -/
theorem lowerWith_preserves_unrelated_records {env : StructEnv} {h h' : Heap}
    {rootWord leafWord outWord : Word} {sid : StructId} {path : List FieldId}
    (hlow : lowerWith env h rootWord sid path leafWord = some (h', outWord))
    {r : Addr} (hr : r < h.length) (slot : Nat) :
    h'.readSlot r slot = h.readSlot r slot := by
  unfold lowerWith at hlow
  cases hwalk : walkPath env h rootWord sid path with
  | none => simp [hwalk] at hlow
  | some p =>
      rcases p with ⟨frames, _⟩; simp only [hwalk] at hlow
      exact (rebuildFrames_heap_monotone hlow).readSlot_preserved hr slot

/-- Theorem 24: Depth-1 fast path on a unique multi-field struct updates only the target slot,
    preserves every sibling slot `j ≠ idx`, and preserves every other heap record `b ≠ a`. -/
theorem lowerWithFast_multifield_unique_preserves_siblings_and_others
    {env : StructEnv} {h h' : Heap} {a : Addr} {leafWord outWord : Word}
    {sid : StructId} {d : StructDecl} {fid : FieldId} {idx : Nat} {fty : FieldTy}
    (henv : env sid = some d) (hm : d.isOneField = false)
    (hf : d.lookupField fid = some (idx, fty))
    (hlow : lowerWithFast env h (addrToWord a) sid fid leafWord true = some (h', outWord)) :
    outWord = addrToWord a ∧ h'.readSlot a idx = some leafWord ∧
    (∀ j, j ≠ idx → h'.readSlot a j = h.readSlot a j) ∧ HeapPreservesExcept h h' a := by
  simp only [lowerWithFast, henv, hf, hm, wordToAddr?_addrToWord,
             Bool.false_eq_true, ↓reduceIte] at hlow
  cases hset : h.boxSetInPlace a idx leafWord with
  | none => simp [hset] at hlow
  | some p =>
      rcases p with ⟨h2, na⟩
      simp only [hset, Option.some.injEq, Prod.mk.injEq] at hlow
      rcases hlow with ⟨rfl, rfl⟩
      rcases boxSetInPlace_target_slot hset with ⟨rfl, hval⟩
      exact ⟨rfl, hval, fun j hj => boxSetInPlace_preserves_sibling_slot hset hj,
             boxSetInPlace_preserves_other_boxes hset⟩

/-! ### Section E: Negative Counterexamples & Rejection Properties (Theorems 25–32) -/

/-- Concrete environment: Struct 0 (`Wrap`, 1-field), Struct 1 (`Outer`, `[scalar, Wrap]`),
    Struct 2 (`OuterFlip`, `[Wrap, scalar]`). -/
def exEnv : StructEnv
  | 0 => some { fields := [(0, .scalar)] }
  | 1 => some { fields := [(0, .scalar), (1, .structRef 0)] }
  | 2 => some { fields := [(0, .structRef 0), (1, .scalar)] }
  | _ => none

/-- Theorem 25 (Signature S52 Aliasing Corruption Counterexample):
    `Outer` at address `0` holds `[sibling = 555, wrap = Wrap(0)]`. Unfixed in-place lowering
    dereferences `Wrap(0)` as pointer `0` and corrupts `Outer`'s sibling slot 0 (`555 -> 99`);
    S52-fixed `lowerWith` preserves sibling slot 0 (`555`) and updates slot 1 to `99`. -/
theorem counterexample_unfixed_corrupts_sibling_slot_via_addr_collision :
    let h0 : Heap := [{ rc := 1, slots := [555, 0] }]
    (∃ hBug wBug,
      lowerWithUnfixedInPlace exEnv h0 (addrToWord 0) 1 [1, 0] 99 = some (hBug, wBug) ∧
      hBug.readSlot 0 0 = some 99) ∧
    (∃ hFix aFix,
      lowerWith exEnv h0 (addrToWord 0) 1 [1, 0] 99 = some (hFix, addrToWord aFix) ∧
      hFix.readSlot aFix 0 = some 555 ∧ hFix.readSlot aFix 1 = some 99 ∧
      hFix.readSlot 0 0 = some 555) := by
  refine ⟨⟨[{ rc := 1, slots := [99, 0] }], 0, by decide, by decide⟩,
          ⟨[{ rc := 1, slots := [555, 0] }, { rc := 1, slots := [555, 99] }], 1,
           by decide, by decide, by decide, by decide⟩⟩

/-- Theorem 26 (Cross-Record Aliasing Corruption Counterexample):
    Record 0 is unrelated unique box `[888, 777]`; record 1 is `OuterFlip` `[Wrap(0), 42]`.
    Unfixed in-place lowering corrupts record 0's slot 0 to `123`; S52-fixed leaves record 0 intact. -/
theorem counterexample_unfixed_aliases_and_corrupts_unrelated_record :
    let h0 : Heap := [{ rc := 1, slots := [888, 777] }, { rc := 1, slots := [0, 42] }]
    (∃ hBug wBug,
      lowerWithUnfixedInPlace exEnv h0 (addrToWord 1) 2 [0, 0] 123 = some (hBug, wBug) ∧
      hBug.readSlot 0 0 = some 123) ∧
    (∃ hFix aFix,
      lowerWith exEnv h0 (addrToWord 1) 2 [0, 0] 123 = some (hFix, addrToWord aFix) ∧
      hFix.readSlot 0 0 = some 888 ∧ hFix.readSlot 0 1 = some 777 ∧
      hFix.readSlot aFix 0 = some 123 ∧ hFix.readSlot aFix 1 = some 42) := by
  refine ⟨⟨[{ rc := 1, slots := [123, 777] }, { rc := 1, slots := [0, 42] }], 1,
           by decide, by decide⟩,
          ⟨[{ rc := 1, slots := [888, 777] }, { rc := 1, slots := [0, 42] },
            { rc := 1, slots := [123, 42] }], 2,
           by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Theorem 27 (Negative Scalar Word Fault Counterexample):
    Pre-S52 unfixed lowering faults on `Wrap(-42)`; S52-fixed `lowerWith` returns `(h0, 99)`. -/
theorem counterexample_unfixed_faults_on_negative_scalar_word :
    let h0 : Heap := []
    lowerWithUnfixed exEnv h0 (-42) 0 [0] 99 = none ∧
    lowerWith exEnv h0 (-42) 0 [0] 99 = some (h0, 99) := by
  constructor <;> decide

/-- Theorem 28 (Out-of-Bounds Scalar Word Fault Counterexample in Nested Struct):
    Pre-S52 unfixed lowering faults on `Outer([555, Wrap(1000)])`; S52-fixed succeeds. -/
theorem counterexample_unfixed_faults_on_oob_scalar_word :
    let h0 : Heap := [{ rc := 1, slots := [555, 1000] }]
    lowerWithUnfixed exEnv h0 (addrToWord 0) 1 [1, 0] 99 = none ∧
    (∃ hFix aFix,
      lowerWith exEnv h0 (addrToWord 0) 1 [1, 0] 99 = some (hFix, addrToWord aFix) ∧
      hFix.readSlot aFix 0 = some 555 ∧ hFix.readSlot aFix 1 = some 99) := by
  refine ⟨by decide,
          ⟨[{ rc := 1, slots := [555, 1000] }, { rc := 1, slots := [555, 99] }], 1,
           by decide, by decide, by decide⟩⟩

/-- Theorem 29 (Rejection): `lowerWith` rejects an empty field path `[]`. -/
theorem reject_empty_path (env : StructEnv) (h : Heap) (rootWord leafWord : Word)
    (sid : StructId) : lowerWith env h rootWord sid [] leafWord = none := by
  simp [lowerWith, walkPath]

/-- Theorem 30 (Rejection): `lowerWith` rejects an unknown field name. -/
theorem reject_unknown_field {env : StructEnv} {h : Heap} {rootWord leafWord : Word}
    {sid : StructId} {d : StructDecl} {fid : FieldId} {rest : List FieldId}
    (henv : env sid = some d) (hunk : d.lookupField fid = none) :
    lowerWith env h rootWord sid (fid :: rest) leafWord = none := by
  cases rest with
  | nil => simp [lowerWith, walkPath, henv, hunk]
  | cons _ _ => simp [lowerWith, walkPath, henv, hunk]

/-- Theorem 31 (Rejection): `lowerWith` rejects traversing through a `.scalar` field. -/
theorem reject_non_struct_intermediate_segment {env : StructEnv} {h : Heap}
    {rootWord leafWord : Word} {sid : StructId} {d : StructDecl}
    {fid fnext : FieldId} {rest : List FieldId} {idx : Nat}
    (henv : env sid = some d) (hscalar : d.lookupField fid = some (idx, .scalar)) :
    lowerWith env h rootWord sid (fid :: fnext :: rest) leafWord = none := by
  simp [lowerWith, walkPath, henv, hscalar]

/-- Theorem 32 (Rejection): `lowerWith` rejects a multi-field struct with a negative pointer word. -/
theorem reject_negative_multifield_addr {env : StructEnv} {h : Heap}
    {rootWord leafWord : Word} {sid : StructId} {d : StructDecl}
    {fid : FieldId} {idx : Nat} {fty : FieldTy}
    (henv : env sid = some d) (hm : d.isOneField = false)
    (hf : d.lookupField fid = some (idx, fty)) (hneg : rootWord < 0) :
    lowerWith env h rootWord sid [fid] leafWord = none := by
  have hwa : wordToAddr? rootWord = none := by simp [wordToAddr?, hneg]
  simp [lowerWith, walkPath, henv, hf, hm, rebuildFrames, hwa]

/-! ## Part 4: Master Soundness Theorem (Theorem 33) -/

/-- Theorem 33 (CLAUDE S52 Master Frame-Preservation & Non-Aliasing Soundness). -/
theorem stage1_single_field_with_update_master_soundness :
    (∀ (env : StructEnv) (h h' : Heap) (rw lw ow : Word) (sid : StructId) (path : List FieldId),
      lowerWith env h rw sid path lw = some (h', ow) →
      ∀ r : Addr, r < h.length → ∀ s : Nat, h'.readSlot r s = h.readSlot r s) ∧
    (∀ (env : StructEnv) (h : Heap) (rw lw : Word) (sid : StructId) (d : StructDecl)
       (fid : FieldId) (idx : Nat) (fty : FieldTy),
      env sid = some d → d.isOneField = true → d.lookupField fid = some (idx, fty) →
      lowerWith env h rw sid [fid] lw = some (h, lw)) ∧
    (∀ (env : StructEnv) (h h' : Heap) (outerAddr : Addr) (lw ow : Word)
       (outerSid innerSid : StructId) (dOuter dInner : StructDecl)
       (fOuter fInner : FieldId) (outerIdx innerIdx j : Nat) (innerFty : FieldTy),
      env outerSid = some dOuter → dOuter.isOneField = false →
      dOuter.lookupField fOuter = some (outerIdx, .structRef innerSid) →
      env innerSid = some dInner → dInner.isOneField = true →
      dInner.lookupField fInner = some (innerIdx, innerFty) →
      lowerWith env h (addrToWord outerAddr) outerSid [fOuter, fInner] lw = some (h', ow) →
      j ≠ outerIdx →
      ∃ newOuter : Addr, ow = addrToWord newOuter ∧
        h'.readSlot newOuter j = h.readSlot outerAddr j) ∧
    (∀ (env : StructEnv) (h h' : Heap) (a : Addr) (lw ow : Word)
       (sid : StructId) (d : StructDecl) (fid : FieldId) (idx : Nat) (fty : FieldTy),
      env sid = some d → d.isOneField = false → d.lookupField fid = some (idx, fty) →
      lowerWithFast env h (addrToWord a) sid fid lw true = some (h', ow) →
      ow = addrToWord a ∧ h'.readSlot a idx = some lw ∧
      (∀ j, j ≠ idx → h'.readSlot a j = h.readSlot a j) ∧ HeapPreservesExcept h h' a) ∧
    (let h0 : Heap := [{ rc := 1, slots := [555, 0] }]
     (∃ hBug wBug,
       lowerWithUnfixedInPlace exEnv h0 (addrToWord 0) 1 [1, 0] 99 = some (hBug, wBug) ∧
       hBug.readSlot 0 0 = some 99) ∧
     (∃ hFix aFix,
       lowerWith exEnv h0 (addrToWord 0) 1 [1, 0] 99 = some (hFix, addrToWord aFix) ∧
       hFix.readSlot aFix 0 = some 555 ∧ hFix.readSlot aFix 1 = some 99 ∧
       hFix.readSlot 0 0 = some 555)) :=
  ⟨fun _ _ _ _ _ _ _ _ hlow _ hr s => lowerWith_preserves_unrelated_records hlow hr s,
   fun _ _ _ _ _ _ _ _ _ henv h1 hf => lowerWith_single_field_depth1_exact henv h1 hf,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hO hM hlO hI h1 hlI hlow hne =>
     lowerWith_nested_multifield_inner_single_field_siblings_preserved hO hM hlO hI h1 hlI hlow hne,
   fun _ _ _ _ _ _ _ _ _ _ _ henv hm hf hlow =>
     lowerWithFast_multifield_unique_preserves_siblings_and_others henv hm hf hlow,
   counterexample_unfixed_corrupts_sibling_slot_via_addr_collision⟩

end ZedVerify.Stage1SingleFieldWithUpdateSound
