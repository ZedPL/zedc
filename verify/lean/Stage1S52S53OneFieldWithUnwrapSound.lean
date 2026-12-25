/-
  Stage1S52S53OneFieldWithUnwrapSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for CLAUDE_AUDIT S52 and S53:
    * S52: Per-level 1-field word-struct layout tracking in `walk_with_boxed_path` /
      `apply_with_boxed`, preventing raw-scalar pointer dereference on descent and
      `s1_box_set` / fast-slot memory corruption on bottom-up rebuild across arbitrary
      nesting depths of mixed heap-boxed and 1-field word-struct levels.
    * S53: Bounds-fact gated `unwrap_total_index_arg` / `unwrap_total_map_index_val`,
      proving that no unhandled `#outOfBounds` or `#notFound` failure can silently
      collapse to `0` across for-loops, container literals/display, `push`, `set`,
      `insert`, `contains`, or `get`, while proven-total guarded lookups unwrap cleanly.

  Standalone zero-trust Lean 4.36.0 proof (Core Init only, zero imports, zero axioms).
-/

namespace ZedVerify.Stage1S52S53OneFieldWithUnwrapSound

/-! ============================================================================
    PART 1: STAGE-1 TYPES, STRUCT LAYOUTS, AND 1-FIELD WORD-STRUCT CLASSIFICATION
    ============================================================================ -/

/-- Failure atoms produced by checked container indexing and map lookup. -/
inductive FailureAtom where
  | outOfBounds : FailureAtom
  | notFound    : FailureAtom
  deriving DecidableEq, Repr

/-- Stage-1 static type representation covering scalars, structs, containers, and unions. -/
inductive S1Type where
  | tInt    : S1Type
  | tBool   : S1Type
  | tF64    : S1Type
  | tStruct : String → S1Type
  | tAtom   : String → S1Type
  | tArray  : S1Type → S1Type
  | tMap    : S1Type → S1Type → S1Type
  | tSet    : S1Type → S1Type
  | tUnion  : List S1Type → S1Type
  | tAny    : S1Type

-- Structural decidable equality on `S1Type` (reduces definitionally by `rfl`).
mutual
  def S1Type.beq : S1Type → S1Type → Bool
    | .tInt, .tInt => true
    | .tBool, .tBool => true
    | .tF64, .tF64 => true
    | .tStruct a, .tStruct b => a == b
    | .tAtom a, .tAtom b => a == b
    | .tArray a, .tArray b => S1Type.beq a b
    | .tMap k1 v1, .tMap k2 v2 => S1Type.beq k1 k2 && S1Type.beq v1 v2
    | .tSet a, .tSet b => S1Type.beq a b
    | .tUnion xs, .tUnion ys => S1Type.beqList xs ys
    | .tAny, .tAny => true
    | _, _ => false

  def S1Type.beqList : List S1Type → List S1Type → Bool
    | [], [] => true
    | x :: xs, y :: ys => S1Type.beq x y && S1Type.beqList xs ys
    | _, _ => false
end

instance : BEq S1Type := ⟨S1Type.beq⟩

/-- Whether an `S1Type` is the wildcard `#any` type. -/
def S1Type.isAny : S1Type → Bool
  | .tAny => true
  | _     => false

/-- Whether an `S1Type` is represented at runtime as a tagged `(tag, payload)` pair. -/
def isTaggedType : S1Type → Bool
  | .tUnion _ => true
  | .tAtom _  => true
  | _         => false

/-- Pure scalar leaf type (no RC header, stored directly in one 64-bit word). -/
def isPureScalarType : S1Type → Bool
  | .tInt  => true
  | .tBool => true
  | .tF64  => true
  | _      => false

/-- Layout descriptor for a nominal Stage-1 struct (`StructLayout` in `lower_box.zed`). -/
structure StructLayout where
  name         : String
  fields       : List (String × S1Type)
  isScalarized : Bool
  hasDefault0  : Bool
  deriving BEq

/-- Nominal struct environment mapping struct names to their layouts. -/
abbrev StructEnv := String → Option StructLayout

/-- Per-level 1-field word-struct predicate (`sl.fields.length == 1 && sl.isScalarized`).
    Matches `lower_box.zed:194` and `lower_field.zed:57`: a 1-field scalarized struct
    is represented in a single 64-bit word directly as its sole field's word, NOT as
    a heap pointer to an allocated box. -/
def isOneFieldWordStruct (sl : StructLayout) : Bool :=
  (sl.fields.length == 1) && sl.isScalarized

/-- Complement predicate: struct stored as a heap-allocated box pointer. -/
def isHeapBoxedStruct (sl : StructLayout) : Bool :=
  !(isOneFieldWordStruct sl)

/-- Lookup field position and type by field name in a struct's field list. -/
def findFieldPosAux (fnm : String) : Nat → List (String × S1Type) → Option (Nat × S1Type)
  | _, [] => none
  | idx, (k, ty) :: rest =>
      if k == fnm then some (idx, ty) else findFieldPosAux fnm (idx + 1) rest

/-- Lookup field position and type in a `StructLayout`. -/
def findFieldPos (sl : StructLayout) (fnm : String) : Option (Nat × S1Type) :=
  findFieldPosAux fnm 0 sl.fields

theorem isOneFieldWordStruct_iff (sl : StructLayout) :
    isOneFieldWordStruct sl = true ↔ sl.fields.length = 1 ∧ sl.isScalarized = true := by
  unfold isOneFieldWordStruct
  simp [Bool.and_eq_true, beq_iff_eq]

theorem isHeapBoxedStruct_iff_not_word (sl : StructLayout) :
    isHeapBoxedStruct sl = true ↔ isOneFieldWordStruct sl = false := by
  unfold isHeapBoxedStruct
  cases isOneFieldWordStruct sl <;> simp

theorem word_and_boxed_mutually_exclusive (sl : StructLayout) :
    ¬ (isOneFieldWordStruct sl = true ∧ isHeapBoxedStruct sl = true) := by
  intro ⟨h1, h2⟩
  rw [isHeapBoxedStruct_iff_not_word] at h2
  rw [h1] at h2
  cases h2

theorem multiField_always_heapBoxed (sl : StructLayout) (h : sl.fields.length ≥ 2) :
    isHeapBoxedStruct sl = true := by
  rw [isHeapBoxedStruct_iff_not_word]
  unfold isOneFieldWordStruct
  have hne : (sl.fields.length == 1) = false := by
    cases hbeq : (sl.fields.length == 1) with
    | false => rfl
    | true =>
        have heq : sl.fields.length = 1 := beq_iff_eq.mp hbeq
        omega
  simp [hne]

theorem nonScalarized_always_heapBoxed (sl : StructLayout) (h : sl.isScalarized = false) :
    isHeapBoxedStruct sl = true := by
  rw [isHeapBoxedStruct_iff_not_word]
  unfold isOneFieldWordStruct
  simp [h]

theorem emptyStruct_always_heapBoxed (sl : StructLayout) (h : sl.fields.length = 0) :
    isHeapBoxedStruct sl = true := by
  rw [isHeapBoxedStruct_iff_not_word]
  unfold isOneFieldWordStruct
  simp [h]

theorem findFieldPosAux_bounds (fnm : String) (base : Nat) (fs : List (String × S1Type))
    (idx : Nat) (ty : S1Type)
    (h : findFieldPosAux fnm base fs = some (idx, ty)) :
    base ≤ idx ∧ idx < base + fs.length := by
  induction fs generalizing base with
  | nil => simp [findFieldPosAux] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, kty⟩
      simp only [findFieldPosAux] at h
      split at h
      · injection h with hpair
        injection hpair with hidx _
        subst hidx
        constructor
        · exact Nat.le_refl _
        · simp
      · have ⟨hlo, hhi⟩ := ih (base + 1) h
        constructor
        · omega
        · simp; omega

theorem findFieldPos_lt_length (sl : StructLayout) (fnm : String) (idx : Nat) (ty : S1Type)
    (h : findFieldPos sl fnm = some (idx, ty)) :
    idx < sl.fields.length := by
  have ⟨_, hhi⟩ := findFieldPosAux_bounds fnm 0 sl.fields idx ty h
  simpa using hhi

theorem findFieldPos_oneField_eq_zero (sl : StructLayout) (fnm : String) (idx : Nat) (ty : S1Type)
    (hw : isOneFieldWordStruct sl = true)
    (h : findFieldPos sl fnm = some (idx, ty)) :
    idx = 0 := by
  have hlen := (isOneFieldWordStruct_iff sl).mp hw |>.1
  have hlt := findFieldPos_lt_length sl fnm idx ty h
  omega

theorem findFieldPosAux_getElem? (fnm : String) (base : Nat) (fs : List (String × S1Type))
    (idx : Nat) (ty : S1Type)
    (h : findFieldPosAux fnm base fs = some (idx, ty)) :
    fs[idx - base]? = some (fnm, ty) := by
  induction fs generalizing base with
  | nil => simp [findFieldPosAux] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, kty⟩
      simp only [findFieldPosAux] at h
      by_cases hk : (k == fnm) = true
      · simp only [hk, ite_true] at h
        injection h with hp
        injection hp with hidx hty
        have hkeq : k = fnm := beq_iff_eq.mp hk
        subst hidx; subst hty; subst hkeq
        simp
      · simp only [hk] at h
        have ⟨hlo, _⟩ := findFieldPosAux_bounds fnm (base + 1) tl idx ty h
        have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
        rw [hsub]
        exact ih (base + 1) h

theorem findFieldPos_getElem? (sl : StructLayout) (fnm : String) (idx : Nat) (ty : S1Type)
    (h : findFieldPos sl fnm = some (idx, ty)) :
    sl.fields[idx]? = some (fnm, ty) := by
  simpa using findFieldPosAux_getElem? fnm 0 sl.fields idx ty h

/-! ============================================================================
    PART 2: HEAP MACHINE MODEL, WORD REPRESENTATION, AND SEMANTIC VALUES (S52)
    ============================================================================ -/

/-- 64-bit runtime word (modeled as `Int` for scalars and non-negative addresses). -/
abbrev Word := Int

/-- Heap box address. -/
abbrev Addr := Nat

/-- Heap-allocated struct box: reference count (`rc >= 1` when live) and field words. -/
structure HeapBox where
  rc    : Nat
  words : List Word
  deriving DecidableEq, Repr

/-- Functional heap state: association list of live boxes and monotonic next address. -/
structure Heap where
  boxes    : List (Addr × HeapBox)
  nextAddr : Addr
  deriving DecidableEq, Repr

/-- Lookup a box by address in the heap. -/
def Heap.lookupBoxAux (a : Addr) : List (Addr × HeapBox) → Option HeapBox
  | [] => none
  | (k, b) :: rest => if k == a then some b else Heap.lookupBoxAux a rest

/-- Lookup a box by address in `h`. -/
def Heap.lookupBox (h : Heap) (a : Addr) : Option HeapBox :=
  Heap.lookupBoxAux a h.boxes

/-- Well-formedness of a heap: every stored address is strictly below `nextAddr`
    and every live box has `rc >= 1`. -/
def Heap.WellFormed (h : Heap) : Prop :=
  ∀ a b, h.lookupBox a = some b → a < h.nextAddr ∧ b.rc ≥ 1

/-- Convert a runtime word to a heap address (fails closed on negative words). -/
def wordToAddr (w : Word) : Option Addr :=
  if w ≥ 0 then some w.toNat else none

/-- Checked heap field load (`irb_load_i64(ptr, fpos * 8)`). Returns `none` (fault)
    if `ptr` is not a valid live heap box or `fpos` is out of bounds. -/
def Heap.boxLoad (h : Heap) (ptr : Word) (fpos : Nat) : Option Word :=
  match wordToAddr ptr with
  | none => none
  | some a =>
      match h.lookupBox a with
      | none => none
      | some box =>
          if box.rc ≥ 1 then box.words[fpos]? else none

/-- Replace element `idx` in a list of words (pure functional helper). -/
def listSetWord : List Word → Nat → Word → List Word
  | [], _, _ => []
  | _ :: tl, 0, w => w :: tl
  | hd :: tl, n + 1, w => hd :: listSetWord tl n w

/-- Update an existing box at address `a` in place (used only when `rc == 1`). -/
def updateBoxInPlace (a : Addr) (nb : HeapBox) : List (Addr × HeapBox) → List (Addr × HeapBox)
  | [] => []
  | (k, b) :: rest =>
      if k == a then (k, nb) :: rest else (k, b) :: updateBoxInPlace a nb rest

/-- Checked `s1_box_set(ptr, nwords, fpos, newWord)`:
    - Faults (`none`) if `ptr` is not a live heap box, `box.words.length != nwords`,
      or `fpos >= nwords`.
    - Allocates a fresh CoW box with `rc = 1` and slot `fpos` updated to `newWord`,
      preserving all existing heap boxes untouched. -/
def Heap.boxSet (h : Heap) (ptr : Word) (nwords : Nat) (fpos : Nat) (newWord : Word) :
    Option (Heap × Word) :=
  match wordToAddr ptr with
  | none => none
  | some a =>
      match h.lookupBox a with
      | none => none
      | some box =>
          if box.rc ≥ 1 ∧ box.words.length = nwords ∧ fpos < nwords then
            let newWords := listSetWord box.words fpos newWord
            let freshAddr := h.nextAddr
            let h' : Heap := {
              boxes := (freshAddr, { rc := 1, words := newWords }) :: h.boxes
              nextAddr := freshAddr + 1
            }
            some (h', (freshAddr : Int))
          else
            none

/-- Checked `emit_box_set_fast(ptr, nwords, fpos, newWord, knownUnique)`:
    When `knownUnique = true` and `box.rc = 1`, updates in-place; otherwise delegates
    to CoW `Heap.boxSet`. Still faults (`none`) if `ptr` is not a live heap box! -/
def Heap.boxSetFast (h : Heap) (ptr : Word) (nwords : Nat) (fpos : Nat)
    (newWord : Word) (knownUnique : Bool) : Option (Heap × Word) :=
  match wordToAddr ptr with
  | none => none
  | some a =>
      match h.lookupBox a with
      | none => none
      | some box =>
          if box.rc ≥ 1 ∧ box.words.length = nwords ∧ fpos < nwords then
            if knownUnique && (box.rc == 1) then
              let newWords := listSetWord box.words fpos newWord
              let h' : Heap := {
                boxes := updateBoxInPlace a { rc := 1, words := newWords } h.boxes
                nextAddr := h.nextAddr
              }
              some (h', ptr)
            else
              h.boxSet ptr nwords fpos newWord
          else
            none

/-- Heap extension: every previously live box in `h` remains identically present in `h'`. -/
def HeapExtends (h h' : Heap) : Prop :=
  ∀ a b, h.lookupBox a = some b → h'.lookupBox a = some b

theorem HeapExtends.refl (h : Heap) : HeapExtends h h :=
  fun _ _ hb => hb

theorem HeapExtends.trans {h1 h2 h3 : Heap}
    (h12 : HeapExtends h1 h2) (h23 : HeapExtends h2 h3) :
    HeapExtends h1 h3 :=
  fun a b hb => h23 a b (h12 a b hb)

theorem listSetWord_length (ws : List Word) (idx : Nat) (w : Word) :
    (listSetWord ws idx w).length = ws.length := by
  induction ws generalizing idx with
  | nil => simp [listSetWord]
  | cons hd tl ih =>
      cases idx with
      | zero => simp [listSetWord]
      | succ n => simp [listSetWord, ih n]

theorem listSetWord_getElem?_eq (ws : List Word) (idx : Nat) (w : Word)
    (hlt : idx < ws.length) :
    (listSetWord ws idx w)[idx]? = some w := by
  induction ws generalizing idx with
  | nil => simp at hlt
  | cons hd tl ih =>
      cases idx with
      | zero => simp [listSetWord]
      | succ n =>
          simp only [listSetWord, List.getElem?_cons_succ]
          apply ih
          simp at hlt; omega

theorem listSetWord_getElem?_ne (ws : List Word) (idx j : Nat) (w : Word)
    (hne : j ≠ idx) :
    (listSetWord ws idx w)[j]? = ws[j]? := by
  induction ws generalizing idx j with
  | nil => simp [listSetWord]
  | cons hd tl ih =>
      cases idx with
      | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ m => simp [listSetWord]
      | succ n =>
          cases j with
          | zero => simp [listSetWord]
          | succ m =>
              simp only [listSetWord, List.getElem?_cons_succ]
              apply ih
              intro heq; apply hne; rw [heq]

theorem wordToAddr_ofNat (n : Nat) : wordToAddr (n : Int) = some n := by
  unfold wordToAddr
  have hge : ((n : Int) ≥ 0) := Int.natCast_nonneg n
  simp [hge]

theorem wordToAddr_neg (w : Word) (hneg : w < 0) : wordToAddr w = none := by
  unfold wordToAddr
  have hnot : ¬ (w ≥ 0) := Int.not_le.mpr hneg
  simp [hnot]

theorem Heap.boxSet_extends (h h' : Heap) (ptr newWord outPtr : Word)
    (nwords fpos : Nat) (hwf : h.WellFormed)
    (hset : h.boxSet ptr nwords fpos newWord = some (h', outPtr)) :
    HeapExtends h h' := by
  unfold Heap.boxSet at hset
  cases hw : wordToAddr ptr with
  | none => simp [hw] at hset
  | some a =>
      simp only [hw] at hset
      cases hl : h.lookupBox a with
      | none => simp [hl] at hset
      | some box =>
          simp only [hl] at hset
          split at hset
          · injection hset with hp
            injection hp with hh' _
            subst hh'
            intro a' b' hb'
            have hlt := (hwf a' b' hb').1
            have hne : (h.nextAddr == a') = false := by
              cases hbeq : (h.nextAddr == a') with
              | false => rfl
              | true =>
                  have heq : h.nextAddr = a' := beq_iff_eq.mp hbeq
                  exact absurd heq (Nat.ne_of_gt hlt)
            simp [Heap.lookupBox, Heap.lookupBoxAux, hne]
            exact hb'
          · cases hset

theorem Heap.boxSet_wellFormed (h h' : Heap) (ptr newWord outPtr : Word)
    (nwords fpos : Nat) (hwf : h.WellFormed)
    (hset : h.boxSet ptr nwords fpos newWord = some (h', outPtr)) :
    h'.WellFormed := by
  unfold Heap.boxSet at hset
  cases hw : wordToAddr ptr with
  | none => simp [hw] at hset
  | some a =>
      simp only [hw] at hset
      cases hl : h.lookupBox a with
      | none => simp [hl] at hset
      | some box =>
          simp only [hl] at hset
          split at hset
          · injection hset with hp
            injection hp with hh' _
            subst hh'
            intro a' b' hb'
            simp only [Heap.lookupBox, Heap.lookupBoxAux] at hb'
            by_cases heq : (h.nextAddr == a') = true
            · simp only [heq, ite_true] at hb'
              injection hb' with hb
              subst hb
              have ha' : h.nextAddr = a' := beq_iff_eq.mp heq
              subst ha'
              exact ⟨Nat.lt_succ_self _, Nat.le_refl 1⟩
            · simp only [heq] at hb'
              have ⟨hlt, hrc⟩ := hwf a' b' hb'
              exact ⟨Nat.lt_succ_of_lt hlt, hrc⟩
          · cases hset

theorem Heap.boxSet_result_box (h h' : Heap) (ptr newWord outPtr : Word)
    (nwords fpos : Nat) (a : Addr) (box : HeapBox)
    (hwa : wordToAddr ptr = some a)
    (hl : h.lookupBox a = some box)
    (hcond : box.rc ≥ 1 ∧ box.words.length = nwords ∧ fpos < nwords)
    (hset : h.boxSet ptr nwords fpos newWord = some (h', outPtr)) :
    ∃ a', wordToAddr outPtr = some a' ∧
      h'.lookupBox a' = some { rc := 1, words := listSetWord box.words fpos newWord } := by
  unfold Heap.boxSet at hset
  simp only [hwa, hl, hcond, and_self, ite_true] at hset
  injection hset with hp
  injection hp with hh' hout
  subst hh'; subst hout
  refine ⟨h.nextAddr, wordToAddr_ofNat h.nextAddr, ?_⟩
  simp [Heap.lookupBox, Heap.lookupBoxAux]

theorem Heap.boxLoad_neg_faults (h : Heap) (w : Word) (fpos : Nat) (hneg : w < 0) :
    h.boxLoad w fpos = none := by
  unfold Heap.boxLoad
  simp [wordToAddr_neg w hneg]

theorem Heap.boxSet_neg_faults (h : Heap) (w newWord : Word) (nwords fpos : Nat) (hneg : w < 0) :
    h.boxSet w nwords fpos newWord = none := by
  unfold Heap.boxSet
  simp [wordToAddr_neg w hneg]

/-- Semantic tree value for Stage-1 structs and scalars. -/
inductive SemVal where
  | vInt    : Int → SemVal
  | vBool   : Bool → SemVal
  | vStruct : String → List (String × SemVal) → SemVal

/-- Exact representation relation `HasRepr env h ty w v`:
    relates a single 64-bit runtime word `w` in heap `h` to its semantic value `v`
    at static type `ty`.
    - For a **1-field word-struct** (`isOneFieldWordStruct sl = true`), `w` directly
      represents the sole field's value (NO heap pointer, NO heap allocation required).
    - For a **heap-boxed struct** (`isHeapBoxedStruct sl = true`), `w` MUST be a live
      heap address in `h` whose `HeapBox` has `words.length = sl.fields.length`, and
      every slot `i` satisfies `HasRepr` for field `i`. -/
inductive HasRepr (env : StructEnv) (h : Heap) : S1Type → Word → SemVal → Prop where
  | rInt (n : Int) :
      HasRepr env h .tInt n (.vInt n)
  | rBool (b : Bool) :
      HasRepr env h .tBool (if b then 1 else 0) (.vBool b)
  | rOneFieldWord (sname fnm : String) (fty : S1Type) (sl : StructLayout)
      (w : Word) (fv : SemVal)
      (henv : env sname = some sl)
      (hw : isOneFieldWordStruct sl = true)
      (hfs : sl.fields = [(fnm, fty)])
      (hfield : HasRepr env h fty w fv) :
      HasRepr env h (.tStruct sname) w (.vStruct sname [(fnm, fv)])
  | rHeapBoxed (sname : String) (sl : StructLayout) (a : Addr) (box : HeapBox)
      (fvals : List (String × SemVal))
      (henv : env sname = some sl)
      (hb : isHeapBoxedStruct sl = true)
      (hl : h.lookupBox a = some box)
      (hrc : box.rc ≥ 1)
      (hlenW : box.words.length = sl.fields.length)
      (hlenV : fvals.length = sl.fields.length)
      (hfields : ∀ (i : Nat) (fnm : String) (fty : S1Type) (w : Word) (fv : SemVal),
        sl.fields[i]? = some (fnm, fty) →
        box.words[i]? = some w →
        fvals[i]? = some (fnm, fv) →
        HasRepr env h fty w fv)
      (hnames : ∀ (i : Nat) (fnm : String) (fty : S1Type),
        sl.fields[i]? = some (fnm, fty) →
        ∃ fv, fvals[i]? = some (fnm, fv)) :
      HasRepr env h (.tStruct sname) (a : Int) (.vStruct sname fvals)

theorem HasRepr.mono {env : StructEnv} {h h' : Heap} {ty : S1Type} {w : Word} {v : SemVal}
    (hext : HeapExtends h h') (hr : HasRepr env h ty w v) :
    HasRepr env h' ty w v := by
  induction hr with
  | rInt n => exact .rInt n
  | rBool b => exact .rBool b
  | rOneFieldWord sname fnm fty sl w fv henv hw hfs _ ih =>
      exact .rOneFieldWord sname fnm fty sl w fv henv hw hfs ih
  | rHeapBoxed sname sl a box fvals henv hb hl hrc hlenW hlenV _ hnames ih =>
      exact .rHeapBoxed sname sl a box fvals henv hb (hext a box hl) hrc hlenW hlenV ih hnames

/-- Update element `idx` in a field-value list (keeping the field name intact). -/
def listSetFieldVal : List (String × SemVal) → Nat → SemVal → List (String × SemVal)
  | [], _, _ => []
  | (k, _) :: tl, 0, v => (k, v) :: tl
  | hd :: tl, n + 1, v => hd :: listSetFieldVal tl n v

theorem listSetFieldVal_length (fs : List (String × SemVal)) (idx : Nat) (v : SemVal) :
    (listSetFieldVal fs idx v).length = fs.length := by
  induction fs generalizing idx with
  | nil => simp [listSetFieldVal]
  | cons hd tl ih =>
      cases idx with
      | zero => simp [listSetFieldVal]
      | succ n => simp [listSetFieldVal, ih n]

theorem listSetFieldVal_getElem?_eq (fs : List (String × SemVal)) (idx : Nat)
    (fnm : String) (oldV newV : SemVal)
    (hget : fs[idx]? = some (fnm, oldV)) :
    (listSetFieldVal fs idx newV)[idx]? = some (fnm, newV) := by
  induction fs generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
      rcases hd with ⟨k, kv⟩
      cases idx with
      | zero =>
          simp at hget
          rcases hget with ⟨hk, _⟩
          subst hk
          simp [listSetFieldVal]
      | succ n =>
          simp only [listSetFieldVal, List.getElem?_cons_succ]
          exact ih n (by simpa using hget)

theorem listSetFieldVal_getElem?_ne (fs : List (String × SemVal)) (idx j : Nat)
    (newV : SemVal) (hne : j ≠ idx) :
    (listSetFieldVal fs idx newV)[j]? = fs[j]? := by
  induction fs generalizing idx j with
  | nil => simp [listSetFieldVal]
  | cons hd tl ih =>
      rcases hd with ⟨k, kv⟩
      cases idx with
      | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ m => simp [listSetFieldVal]
      | succ n =>
          cases j with
          | zero => simp [listSetFieldVal]
          | succ m =>
              simp only [listSetFieldVal, List.getElem?_cons_succ]
              apply ih
              intro heq; apply hne; rw [heq]

/-! ============================================================================
    PART 3: S52 PER-LEVEL 1-FIELD WORD-STRUCT WALK & REBUILD SOUNDNESS
    ============================================================================ -/

/-- One recorded level in `BoxedPathWalk` (`lower_with.zed:47`) extended with S52's
    per-level `isWordStruct : Bool` flag. -/
structure PathStep where
  structName   : String
  fieldName    : String
  fpos         : Nat
  nwords       : Nat
  isWordStruct : Bool
  levelWord    : Word
  deriving DecidableEq, Repr

/-- S52-FIXED `walk_with_boxed_path`:
    Tracks `isWordStruct := isOneFieldWordStruct sl` at EVERY nesting level.
    - When `isWordStruct = true`: on descent to `k + 1`, forwards `curWord` directly
      with ZERO heap load / ZERO pointer dereference.
    - When `isWordStruct = false`: loads child word via `h.boxLoad curWord fpos`. -/
def walkWithBoxedPath (env : StructEnv) (h : Heap) :
    Word → String → List String → Option (List PathStep × S1Type)
  | _, _, [] => none
  | curWord, curSn, [fnm] =>
      match env curSn with
      | none => none
      | some sl =>
          match findFieldPos sl fnm with
          | none => none
          | some (fpos, fty) =>
              let step : PathStep := {
                structName   := curSn
                fieldName    := fnm
                fpos         := fpos
                nwords       := sl.fields.length
                isWordStruct := isOneFieldWordStruct sl
                levelWord    := curWord
              }
              some ([step], fty)
  | curWord, curSn, fnm :: rest@(_ :: _) =>
      match env curSn with
      | none => none
      | some sl =>
          match findFieldPos sl fnm with
          | none => none
          | some (fpos, fty) =>
              match fty with
              | .tStruct subSn =>
                  let isW := isOneFieldWordStruct sl
                  let step : PathStep := {
                    structName   := curSn
                    fieldName    := fnm
                    fpos         := fpos
                    nwords       := sl.fields.length
                    isWordStruct := isW
                    levelWord    := curWord
                  }
                  let childWordOpt : Option Word :=
                    if isW then some curWord else h.boxLoad curWord fpos
                  match childWordOpt with
                  | none => none
                  | some childWord =>
                      match walkWithBoxedPath env h childWord subSn rest with
                      | none => none
                      | some (tailSteps, leafTy) => some (step :: tailSteps, leafTy)
              | _ => none

/-- S52-FIXED bottom-up rebuild (`apply_with_boxed` rebuild loop):
    Walks from leaf back to root.
    - When `step.isWordStruct = true`: returns `(h, curWord)` directly with ZERO
      `s1_box_set` call and ZERO heap mutation.
    - When `step.isWordStruct = false`: invokes `h.boxSet step.levelWord step.nwords step.fpos curWord`. -/
def rebuildWithBoxedPath (h : Heap) : List PathStep → Word → Option (Heap × Word)
  | [], leafWord => some (h, leafWord)
  | step :: rest, leafWord =>
      match rebuildWithBoxedPath h rest leafWord with
      | none => none
      | some (h1, childNewWord) =>
          if step.isWordStruct then
            some (h1, childNewWord)
          else
            h1.boxSet step.levelWord step.nwords step.fpos childNewWord

/-- S52-FIXED full `apply_with_boxed` (walk + bottom-up rebuild). -/
def applyWithBoxed (env : StructEnv) (h : Heap) (rootWord : Word) (rootSn : String)
    (path : List String) (leafWord : Word) : Option (Heap × Word × S1Type) :=
  match walkWithBoxedPath env h rootWord rootSn path with
  | none => none
  | some (steps, leafTy) =>
      match rebuildWithBoxedPath h steps leafWord with
      | none => none
      | some (h', newRootWord) => some (h', newRootWord, leafTy)

/-- S52-FIXED depth-1 fast path (`emit_box_set_fast` gated on `!isOneFieldWordStruct`). -/
def applyWithBoxedSingleFast (env : StructEnv) (h : Heap) (rootWord : Word) (rootSn : String)
    (fnm : String) (leafWord : Word) (knownUnique : Bool) : Option (Heap × Word × S1Type) :=
  match env rootSn with
  | none => none
  | some sl =>
      match findFieldPos sl fnm with
      | none => none
      | some (fpos, fty) =>
          if isOneFieldWordStruct sl then
            some (h, leafWord, fty)
          else
            match h.boxSetFast rootWord sl.fields.length fpos leafWord knownUnique with
            | none => none
            | some (h', np) => some (h', np, fty)

/-- UNFIXED (pre-S52) `walk_with_boxed_path`: unconditionally calls `h.boxLoad` on descent,
    ignoring whether the current level is a 1-field word-struct! -/
def walkWithBoxedPathUnfixed (env : StructEnv) (h : Heap) :
    Word → String → List String → Option (List PathStep × S1Type)
  | _, _, [] => none
  | curWord, curSn, [fnm] =>
      match env curSn with
      | none => none
      | some sl =>
          match findFieldPos sl fnm with
          | none => none
          | some (fpos, fty) =>
              some ([{ structName := curSn, fieldName := fnm, fpos := fpos,
                       nwords := sl.fields.length, isWordStruct := false,
                       levelWord := curWord }], fty)
  | curWord, curSn, fnm :: rest@(_ :: _) =>
      match env curSn with
      | none => none
      | some sl =>
          match findFieldPos sl fnm with
          | none => none
          | some (fpos, fty) =>
              match fty with
              | .tStruct subSn =>
                  match h.boxLoad curWord fpos with
                  | none => none
                  | some childWord =>
                      match walkWithBoxedPathUnfixed env h childWord subSn rest with
                      | none => none
                      | some (tailSteps, leafTy) =>
                          some ({ structName := curSn, fieldName := fnm, fpos := fpos,
                                  nwords := sl.fields.length, isWordStruct := false,
                                  levelWord := curWord } :: tailSteps, leafTy)
              | _ => none

/-- UNFIXED (pre-S52) bottom-up rebuild: unconditionally calls `h.boxSet` at every level. -/
def rebuildWithBoxedPathUnfixed (h : Heap) : List PathStep → Word → Option (Heap × Word)
  | [], leafWord => some (h, leafWord)
  | step :: rest, leafWord =>
      match rebuildWithBoxedPathUnfixed h rest leafWord with
      | none => none
      | some (h1, childNewWord) =>
          h1.boxSet step.levelWord step.nwords step.fpos childNewWord

/-- UNFIXED (pre-S52) `apply_with_boxed`. -/
def applyWithBoxedUnfixed (env : StructEnv) (h : Heap) (rootWord : Word) (rootSn : String)
    (path : List String) (leafWord : Word) : Option (Heap × Word × S1Type) :=
  match walkWithBoxedPathUnfixed env h rootWord rootSn path with
  | none => none
  | some (steps, leafTy) =>
      match rebuildWithBoxedPathUnfixed h steps leafWord with
      | none => none
      | some (h', newRootWord) => some (h', newRootWord, leafTy)

/-- Valid path predicate: `ValidStructPath env sname path leafTy` holds iff `path` is a
    non-empty sequence of valid struct field names ending at leaf type `leafTy`. -/
inductive ValidStructPath (env : StructEnv) : String → List String → S1Type → Prop where
  | single (sname fnm : String) (sl : StructLayout) (fpos : Nat) (leafTy : S1Type)
      (henv : env sname = some sl)
      (hfind : findFieldPos sl fnm = some (fpos, leafTy)) :
      ValidStructPath env sname [fnm] leafTy
  | step (sname fnm subSn : String) (rest : List String) (sl : StructLayout)
      (fpos : Nat) (leafTy : S1Type)
      (hne : rest ≠ [])
      (henv : env sname = some sl)
      (hfind : findFieldPos sl fnm = some (fpos, .tStruct subSn))
      (htail : ValidStructPath env subSn rest leafTy) :
      ValidStructPath env sname (fnm :: rest) leafTy

/-- Semantic path update matching `findFieldPos` index positions. -/
inductive SemPathUpdated (env : StructEnv) :
    String → List String → SemVal → SemVal → SemVal → Prop where
  | oneWordSingle (sname fnm : String) (sl : StructLayout) (fty : S1Type)
      (oldFv newFv : SemVal)
      (henv : env sname = some sl)
      (hw : isOneFieldWordStruct sl = true)
      (hfs : sl.fields = [(fnm, fty)]) :
      SemPathUpdated env sname [fnm] newFv
        (.vStruct sname [(fnm, oldFv)])
        (.vStruct sname [(fnm, newFv)])
  | boxedSingle (sname fnm : String) (sl : StructLayout) (fpos : Nat) (fty : S1Type)
      (fvals : List (String × SemVal)) (newFv : SemVal)
      (henv : env sname = some sl)
      (hb : isHeapBoxedStruct sl = true)
      (hfind : findFieldPos sl fnm = some (fpos, fty)) :
      SemPathUpdated env sname [fnm] newFv
        (.vStruct sname fvals)
        (.vStruct sname (listSetFieldVal fvals fpos newFv))
  | oneWordStep (sname fnm subSn : String) (rest : List String) (sl : StructLayout)
      (oldChild newChild newLeaf : SemVal)
      (hne : rest ≠ [])
      (henv : env sname = some sl)
      (hw : isOneFieldWordStruct sl = true)
      (hfs : sl.fields = [(fnm, .tStruct subSn)])
      (htail : SemPathUpdated env subSn rest newLeaf oldChild newChild) :
      SemPathUpdated env sname (fnm :: rest) newLeaf
        (.vStruct sname [(fnm, oldChild)])
        (.vStruct sname [(fnm, newChild)])
  | boxedStep (sname fnm subSn : String) (rest : List String) (sl : StructLayout)
      (fpos : Nat) (fvals : List (String × SemVal))
      (oldChild newChild newLeaf : SemVal)
      (hne : rest ≠ [])
      (henv : env sname = some sl)
      (hb : isHeapBoxedStruct sl = true)
      (hfind : findFieldPos sl fnm = some (fpos, .tStruct subSn))
      (hget : fvals[fpos]? = some (fnm, oldChild))
      (htail : SemPathUpdated env subSn rest newLeaf oldChild newChild) :
      SemPathUpdated env sname (fnm :: rest) newLeaf
        (.vStruct sname fvals)
        (.vStruct sname (listSetFieldVal fvals fpos newChild))

/-- Helper: `findFieldPos` on a 1-field struct `[(fnm, fty)]` returns `some (0, fty)` iff names match. -/
theorem findFieldPos_singleton (sl : StructLayout) (fnm fnm' : String) (fty fty' : S1Type) (idx : Nat)
    (hfs : sl.fields = [(fnm, fty)])
    (hfind : findFieldPos sl fnm' = some (idx, fty')) :
    fnm' = fnm ∧ idx = 0 ∧ fty' = fty := by
  unfold findFieldPos at hfind
  rw [hfs] at hfind
  simp only [findFieldPosAux] at hfind
  split at hfind
  · rename_i hbeq
    injection hfind with hp
    injection hp with hidx hty
    exact ⟨(beq_iff_eq.mp hbeq).symm, hidx.symm, hty.symm⟩
  · cases hfind

/-- Helper: `boxLoad` on a live heap-boxed struct slot always succeeds and returns the slot word. -/
theorem boxLoad_of_live_box (h : Heap) (a : Addr) (box : HeapBox) (fpos : Nat) (w : Word)
    (hl : h.lookupBox a = some box)
    (hrc : box.rc ≥ 1)
    (hw : box.words[fpos]? = some w) :
    h.boxLoad (a : Int) fpos = some w := by
  unfold Heap.boxLoad
  simp [wordToAddr_ofNat, hl, hrc, hw]

/-- Helper: list element lookup succeeds whenever index < length. -/
theorem list_getElem?_some_of_lt {α : Type} (xs : List α) (i : Nat) (hlt : i < xs.length) :
    ∃ x, xs[i]? = some x :=
  ⟨xs[i], List.getElem?_eq_getElem hlt⟩

/-- **S52 CORE THEOREM 1 (Zero Fault & Exact Preservation Across Arbitrary Nesting Depths)**:
    For ANY well-formed heap `h`, ANY valid dotted path `path` of arbitrary length `≥ 1`
    with ANY interleaving of heap-boxed (`H`) and 1-field word-struct (`W`) levels,
    and ANY root word representing `v` at `tStruct rootSn`, if `leafWord` represents `newLeaf`
    at `leafTy`:
    1. `applyWithBoxed` NEVER faults (never dereferences a 1-field word-struct on descent,
       never calls `s1_box_set` on a 1-field word-struct on rebuild);
    2. It produces `(h', newRootWord, leafTy)` with `h'.WellFormed` and `HeapExtends h h'`;
    3. `newRootWord` faithfully represents the semantically updated struct `v'` in `h'`. -/
theorem applyWithBoxed_sound_arbitrary_depth
    (env : StructEnv) (h : Heap) (rootWord leafWord : Word)
    (rootSn : String) (path : List String) (leafTy : S1Type)
    (v newLeaf : SemVal)
    (hwf : h.WellFormed)
    (hpath : ValidStructPath env rootSn path leafTy)
    (hroot : HasRepr env h (.tStruct rootSn) rootWord v)
    (hleaf : HasRepr env h leafTy leafWord newLeaf) :
    ∃ h' newRootWord v',
      applyWithBoxed env h rootWord rootSn path leafWord = some (h', newRootWord, leafTy) ∧
      h'.WellFormed ∧
      HeapExtends h h' ∧
      SemPathUpdated env rootSn path newLeaf v v' ∧
      HasRepr env h' (.tStruct rootSn) newRootWord v' := by
  induction hpath generalizing rootWord v with
  | single sname fnm sl fpos leafTy henv hfind =>
      cases hroot with
      | rOneFieldWord _ fnm0 fty0 sl0 _ fv henv0 hw0 hfs0 hfv =>
          rw [henv] at henv0; injection henv0 with hsl; subst hsl
          have ⟨hnm, hidx, hty⟩ := findFieldPos_singleton sl fnm0 fnm fty0 leafTy fpos hfs0 hfind
          subst hnm; subst hidx; subst hty
          refine ⟨h, leafWord, .vStruct sname [(fnm, newLeaf)], ?_, hwf, HeapExtends.refl h, ?_, ?_⟩
          · unfold applyWithBoxed walkWithBoxedPath
            simp [henv, hfind, hw0, rebuildWithBoxedPath]
          · exact .oneWordSingle sname fnm sl leafTy fv newLeaf henv hw0 hfs0
          · exact .rOneFieldWord sname fnm leafTy sl leafWord newLeaf henv hw0 hfs0 hleaf
      | rHeapBoxed _ sl0 a box fvals henv0 hb0 hl0 hrc0 hlenW0 hlenV0 hfields0 hnames0 =>
          rw [henv] at henv0; injection henv0 with hsl; subst hsl
          have hlt : fpos < sl.fields.length := findFieldPos_lt_length sl fnm fpos leafTy hfind
          have hcond : box.rc ≥ 1 ∧ box.words.length = sl.fields.length ∧ fpos < sl.fields.length :=
            ⟨hrc0, hlenW0, hlt⟩
          have hw_false : isOneFieldWordStruct sl = false :=
            (isHeapBoxedStruct_iff_not_word sl).mp hb0
          let newWords := listSetWord box.words fpos leafWord
          let h' : Heap := {
            boxes := (h.nextAddr, { rc := 1, words := newWords }) :: h.boxes
            nextAddr := h.nextAddr + 1
          }
          have hset : h.boxSet (a : Int) sl.fields.length fpos leafWord = some (h', (h.nextAddr : Int)) := by
            unfold Heap.boxSet
            simp [wordToAddr_ofNat, hl0, hcond, h', newWords]
          have hwf' := Heap.boxSet_wellFormed h h' (a : Int) leafWord (h.nextAddr : Int)
            sl.fields.length fpos hwf hset
          have hext := Heap.boxSet_extends h h' (a : Int) leafWord (h.nextAddr : Int)
            sl.fields.length fpos hwf hset
          have hlookup' : h'.lookupBox h.nextAddr = some { rc := 1, words := newWords } := by
            simp [h', Heap.lookupBox, Heap.lookupBoxAux]
          refine ⟨h', (h.nextAddr : Int), .vStruct sname (listSetFieldVal fvals fpos newLeaf),
                  ?_, hwf', hext, ?_, ?_⟩
          · unfold applyWithBoxed walkWithBoxedPath
            simp [henv, hfind, hw_false, rebuildWithBoxedPath, hset]
          · exact .boxedSingle sname fnm sl fpos leafTy fvals newLeaf henv hb0 hfind
          · apply HasRepr.rHeapBoxed sname sl h.nextAddr { rc := 1, words := newWords }
              (listSetFieldVal fvals fpos newLeaf) henv hb0 hlookup' (Nat.le_refl 1)
              (by rw [listSetWord_length, hlenW0]) (by rw [listSetFieldVal_length, hlenV0])
            · intro i fnm' fty' wi fvi hsi hwi hvi
              by_cases hi : i = fpos
              · subst hi
                have hslot := findFieldPos_getElem? sl fnm i leafTy hfind
                rw [hslot] at hsi; injection hsi with hp; injection hp with _ htyeq
                subst htyeq
                have hwi' : newWords[i]? = some leafWord :=
                  listSetWord_getElem?_eq box.words i leafWord (by omega)
                rw [hwi'] at hwi; injection hwi with hweq; subst hweq
                have ⟨oldFv, holdFv⟩ := hnames0 i fnm leafTy hslot
                have hvi' : (listSetFieldVal fvals i newLeaf)[i]? = some (fnm, newLeaf) :=
                  listSetFieldVal_getElem?_eq fvals i fnm oldFv newLeaf holdFv
                rw [hvi'] at hvi; injection hvi with hpv; injection hpv with _ hfveq
                subst hfveq
                exact HasRepr.mono hext hleaf
              · have hwi' : newWords[i]? = box.words[i]? :=
                  listSetWord_getElem?_ne box.words fpos i leafWord hi
                rw [hwi'] at hwi
                have hvi' : (listSetFieldVal fvals fpos newLeaf)[i]? = fvals[i]? :=
                  listSetFieldVal_getElem?_ne fvals fpos i newLeaf hi
                rw [hvi'] at hvi
                exact HasRepr.mono hext (hfields0 i fnm' fty' wi fvi hsi hwi hvi)
            · intro i fnm' fty' hsi
              by_cases hi : i = fpos
              · subst hi
                have hslot := findFieldPos_getElem? sl fnm i leafTy hfind
                rw [hslot] at hsi; injection hsi with hp; injection hp with hfnm _
                subst hfnm
                have ⟨oldFv, holdFv⟩ := hnames0 i fnm leafTy hslot
                exact ⟨newLeaf, listSetFieldVal_getElem?_eq fvals i fnm oldFv newLeaf holdFv⟩
              · rw [listSetFieldVal_getElem?_ne fvals fpos i newLeaf hi]
                exact hnames0 i fnm' fty' hsi
  | step sname fnm subSn rest sl fpos leafTy hne henv hfind htail ih =>
      cases rest with
      | nil => exact absurd rfl hne
      | cons rhd rtl =>
          cases hroot with
          | rOneFieldWord _ fnm0 fty0 sl0 _ fv henv0 hw0 hfs0 hfv =>
              rw [henv] at henv0; injection henv0 with hsl; subst hsl
              have ⟨hnm, hidx, hty⟩ := findFieldPos_singleton sl fnm0 fnm fty0 (.tStruct subSn) fpos hfs0 hfind
              subst hnm; subst hidx; subst hty
              have ⟨h', newChildWord, childV', happChild, hwf', hext, hsemChild, hreprChild⟩ :=
                ih rootWord fv hfv hleaf
              unfold applyWithBoxed at happChild
              cases hwalkChild : walkWithBoxedPath env h rootWord subSn (rhd :: rtl) with
              | none => simp [hwalkChild] at happChild
              | some wp =>
                  rcases wp with ⟨tailSteps, leafTy'⟩
                  simp only [hwalkChild] at happChild
                  cases hrebChild : rebuildWithBoxedPath h tailSteps leafWord with
                  | none => simp [hrebChild] at happChild
                  | some rp =>
                      rcases rp with ⟨h1, nw1⟩
                      simp only [hrebChild] at happChild
                      injection happChild with hp
                      injection hp with hh1 hp2
                      injection hp2 with hnw1 hltEq
                      cases hh1; cases hnw1; cases hltEq
                      refine ⟨h', newChildWord, .vStruct sname [(fnm, childV')],
                              ?_, hwf', hext, ?_, ?_⟩
                      · unfold applyWithBoxed walkWithBoxedPath
                        simp only [henv, hfind, hw0, ite_true, hwalkChild]
                        unfold rebuildWithBoxedPath
                        simp [hrebChild]
                      · exact .oneWordStep sname fnm subSn (rhd :: rtl) sl fv childV' newLeaf
                          hne henv hw0 hfs0 hsemChild
                      · exact .rOneFieldWord sname fnm (.tStruct subSn) sl newChildWord childV'
                          henv hw0 hfs0 hreprChild
          | rHeapBoxed _ sl0 a box fvals henv0 hb0 hl0 hrc0 hlenW0 hlenV0 hfields0 hnames0 =>
              rw [henv] at henv0; injection henv0 with hsl; subst hsl
              have hlt : fpos < sl.fields.length :=
                findFieldPos_lt_length sl fnm fpos (.tStruct subSn) hfind
              have hslot := findFieldPos_getElem? sl fnm fpos (.tStruct subSn) hfind
              have ⟨childWord, hcw⟩ := list_getElem?_some_of_lt box.words fpos (by omega)
              have ⟨oldChild, hoc⟩ := hnames0 fpos fnm (.tStruct subSn) hslot
              have hreprChild0 : HasRepr env h (.tStruct subSn) childWord oldChild :=
                hfields0 fpos fnm (.tStruct subSn) childWord oldChild hslot hcw hoc
              have hload : h.boxLoad (a : Int) fpos = some childWord :=
                boxLoad_of_live_box h a box fpos childWord hl0 hrc0 hcw
              have hw_false : isOneFieldWordStruct sl = false :=
                (isHeapBoxedStruct_iff_not_word sl).mp hb0
              have ⟨h1, newChildWord, childV', happChild, hwf1, hext1, hsemChild, hreprChild1⟩ :=
                ih childWord oldChild hreprChild0 hleaf
              unfold applyWithBoxed at happChild
              cases hwalkChild : walkWithBoxedPath env h childWord subSn (rhd :: rtl) with
              | none => simp [hwalkChild] at happChild
              | some wp =>
                  rcases wp with ⟨tailSteps, leafTy'⟩
                  simp only [hwalkChild] at happChild
                  cases hrebChild : rebuildWithBoxedPath h tailSteps leafWord with
                  | none => simp [hrebChild] at happChild
                  | some rp =>
                      rcases rp with ⟨h1', nw1⟩
                      simp only [hrebChild] at happChild
                      injection happChild with hp
                      injection hp with hh1 hp2
                      injection hp2 with hnw1 hltEq
                      subst h1'; subst nw1; subst hltEq
                      have hl1 : h1.lookupBox a = some box := hext1 a box hl0
                      have hcond1 : box.rc ≥ 1 ∧ box.words.length = sl.fields.length ∧
                          fpos < sl.fields.length := ⟨hrc0, hlenW0, hlt⟩
                      let newWords := listSetWord box.words fpos newChildWord
                      let h2 : Heap := {
                        boxes := (h1.nextAddr, { rc := 1, words := newWords }) :: h1.boxes
                        nextAddr := h1.nextAddr + 1
                      }
                      have hset2 : h1.boxSet (a : Int) sl.fields.length fpos newChildWord =
                          some (h2, (h1.nextAddr : Int)) := by
                        unfold Heap.boxSet
                        simp [wordToAddr_ofNat, hl1, hcond1, h2, newWords]
                      have hwf2 := Heap.boxSet_wellFormed h1 h2 (a : Int) newChildWord
                        (h1.nextAddr : Int) sl.fields.length fpos hwf1 hset2
                      have hext12 := Heap.boxSet_extends h1 h2 (a : Int) newChildWord
                        (h1.nextAddr : Int) sl.fields.length fpos hwf1 hset2
                      have hext02 := HeapExtends.trans hext1 hext12
                      have hlookup2 : h2.lookupBox h1.nextAddr =
                          some { rc := 1, words := newWords } := by
                        simp [h2, Heap.lookupBox, Heap.lookupBoxAux]
                      refine ⟨h2, (h1.nextAddr : Int),
                              .vStruct sname (listSetFieldVal fvals fpos childV'),
                              ?_, hwf2, hext02, ?_, ?_⟩
                      · unfold applyWithBoxed walkWithBoxedPath
                        simp only [henv, hfind, hw_false, Bool.false_eq_true, ite_false, hload, hwalkChild]
                        unfold rebuildWithBoxedPath
                        simp [hrebChild, hset2]
                      · exact .boxedStep sname fnm subSn (rhd :: rtl) sl fpos fvals
                          oldChild childV' newLeaf hne henv hb0 hfind hoc hsemChild
                      · apply HasRepr.rHeapBoxed sname sl h1.nextAddr { rc := 1, words := newWords }
                          (listSetFieldVal fvals fpos childV') henv hb0 hlookup2 (Nat.le_refl 1)
                          (by rw [listSetWord_length, hlenW0]) (by rw [listSetFieldVal_length, hlenV0])
                        · intro i fnm' fty' wi fvi hsi hwi hvi
                          by_cases hi : i = fpos
                          · subst hi
                            rw [hslot] at hsi; injection hsi with hp; injection hp with _ htyeq
                            subst htyeq
                            have hwi' : newWords[i]? = some newChildWord :=
                              listSetWord_getElem?_eq box.words i newChildWord (by omega)
                            rw [hwi'] at hwi; injection hwi with hweq; subst hweq
                            have hvi' : (listSetFieldVal fvals i childV')[i]? = some (fnm, childV') :=
                              listSetFieldVal_getElem?_eq fvals i fnm oldChild childV' hoc
                            rw [hvi'] at hvi; injection hvi with hpv; injection hpv with _ hfveq
                            subst hfveq
                            exact HasRepr.mono hext12 hreprChild1
                          · have hwi' : newWords[i]? = box.words[i]? :=
                              listSetWord_getElem?_ne box.words fpos i newChildWord hi
                            rw [hwi'] at hwi
                            have hvi' : (listSetFieldVal fvals fpos childV')[i]? = fvals[i]? :=
                              listSetFieldVal_getElem?_ne fvals fpos i childV' hi
                            rw [hvi'] at hvi
                            exact HasRepr.mono hext02 (hfields0 i fnm' fty' wi fvi hsi hwi hvi)
                        · intro i fnm' fty' hsi
                          by_cases hi : i = fpos
                          · subst hi
                            rw [hslot] at hsi; injection hsi with hp; injection hp with hfnm _
                            subst hfnm
                            exact ⟨childV', listSetFieldVal_getElem?_eq fvals i fnm oldChild childV' hoc⟩
                          · rw [listSetFieldVal_getElem?_ne fvals fpos i childV' hi]
                            exact hnames0 i fnm' fty' hsi

/-- **S52 THEOREM 2 (Walk Records Exact Per-Level Layout Flag)**:
    Every step recorded by `walkWithBoxedPath` has `step.isWordStruct = isOneFieldWordStruct sl`
    for its struct layout `sl`. -/
theorem walk_records_exact_word_flag (env : StructEnv) (h : Heap)
    (rootWord : Word) (rootSn : String) (path : List String)
    (steps : List PathStep) (leafTy : S1Type)
    (hwalk : walkWithBoxedPath env h rootWord rootSn path = some (steps, leafTy)) :
    ∀ s ∈ steps, ∃ sl, env s.structName = some sl ∧ s.isWordStruct = isOneFieldWordStruct sl := by
  induction path generalizing rootWord rootSn steps leafTy with
  | nil => simp [walkWithBoxedPath] at hwalk
  | cons fnm rest ih =>
      cases rest with
      | nil =>
          simp only [walkWithBoxedPath] at hwalk
          cases henv : env rootSn with
          | none => simp [henv] at hwalk
          | some sl =>
              simp only [henv] at hwalk
              cases hfind : findFieldPos sl fnm with
              | none => simp [hfind] at hwalk
              | some fp =>
                  simp only [hfind] at hwalk
                  injection hwalk with hp
                  injection hp with hsteps _
                  subst hsteps
                  intro s hs
                  simp at hs; subst hs
                  exact ⟨sl, henv, rfl⟩
      | cons rhd rtl =>
          simp only [walkWithBoxedPath] at hwalk
          cases henv : env rootSn with
          | none => simp [henv] at hwalk
          | some sl =>
              simp only [henv] at hwalk
              cases hfind : findFieldPos sl fnm with
              | none => simp [hfind] at hwalk
              | some fp =>
                  rcases fp with ⟨fpos, fty⟩
                  simp only [hfind] at hwalk
                  cases fty with
                  | tStruct subSn =>
                      cases hcw : (if isOneFieldWordStruct sl = true then some rootWord
                                   else h.boxLoad rootWord fpos) with
                      | none => simp [hcw] at hwalk
                      | some childWord =>
                          simp only [hcw] at hwalk
                          cases htail : walkWithBoxedPath env h childWord subSn (rhd :: rtl) with
                          | none => simp [htail] at hwalk
                          | some wp =>
                              rcases wp with ⟨tailSteps, lt⟩
                              simp only [htail] at hwalk
                              injection hwalk with hp
                              injection hp with hsteps _
                              subst hsteps
                              intro s hs
                              simp only [List.mem_cons] at hs
                              rcases hs with rfl | hmem
                              · exact ⟨sl, henv, rfl⟩
                              · exact ih childWord subSn tailSteps lt htail s hmem
                  | _ => cases hwalk

/-- **S52 THEOREM 3 (All-Word Chain Allocates Zero Heap Boxes)**:
    When every struct along `path` is a 1-field word-struct, `rebuildWithBoxedPath`
    performs ZERO heap allocations, ZERO `s1_box_set` calls, and returns `(h, leafWord)` directly. -/
theorem rebuild_all_word_structs_zero_alloc (h : Heap) (steps : List PathStep) (leafWord : Word)
    (hall : ∀ s ∈ steps, s.isWordStruct = true) :
    rebuildWithBoxedPath h steps leafWord = some (h, leafWord) := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
      have hs : s.isWordStruct = true := hall s (List.Mem.head rest)
      have hrest : ∀ x ∈ rest, x.isWordStruct = true :=
        fun x hx => hall x (List.Mem.tail s hx)
      simp [rebuildWithBoxedPath, ih hrest, hs]

/-- **S52 THEOREM 4 (Depth-1 Fast Path Zero Allocation on 1-Field Word-Struct)**:
    On a 1-field word-struct at depth 1, `applyWithBoxedSingleFast` returns `(h, leafWord, fty)`
    directly with zero heap writes, regardless of `knownUnique`. -/
theorem singleFast_oneFieldWord_no_heap_write (env : StructEnv) (h : Heap)
    (rootWord leafWord : Word) (rootSn fnm : String) (sl : StructLayout)
    (fpos : Nat) (fty : S1Type) (knownUnique : Bool)
    (henv : env rootSn = some sl)
    (hw : isOneFieldWordStruct sl = true)
    (hfind : findFieldPos sl fnm = some (fpos, fty)) :
    applyWithBoxedSingleFast env h rootWord rootSn fnm leafWord knownUnique =
      some (h, leafWord, fty) := by
  unfold applyWithBoxedSingleFast
  simp [henv, hfind, hw]

/-- **S52 THEOREM 5 (Depth-1 Fast Path In-Place Safety on Unique Heap-Boxed Struct)**:
    On a uniquely owned (`rc = 1`) heap-boxed struct, `applyWithBoxedSingleFast` with
    `knownUnique = true` updates the slot in-place without allocating a new address. -/
theorem singleFast_unique_heapBoxed_inPlace (env : StructEnv) (h : Heap)
    (a : Addr) (box : HeapBox) (leafWord : Word) (rootSn fnm : String) (sl : StructLayout)
    (fpos : Nat) (fty : S1Type)
    (henv : env rootSn = some sl)
    (hb : isHeapBoxedStruct sl = true)
    (hfind : findFieldPos sl fnm = some (fpos, fty))
    (hl : h.lookupBox a = some box)
    (hrc1 : box.rc = 1)
    (hlen : box.words.length = sl.fields.length) :
    ∃ h', applyWithBoxedSingleFast env h (a : Int) rootSn fnm leafWord true =
            some (h', (a : Int), fty) ∧
          h'.nextAddr = h.nextAddr := by
  have hw_false : isOneFieldWordStruct sl = false :=
    (isHeapBoxedStruct_iff_not_word sl).mp hb
  have hlt : fpos < sl.fields.length := findFieldPos_lt_length sl fnm fpos fty hfind
  have hcond : box.rc ≥ 1 ∧ box.words.length = sl.fields.length ∧ fpos < sl.fields.length :=
    ⟨by omega, hlen, hlt⟩
  refine ⟨{ boxes := updateBoxInPlace a { rc := 1, words := listSetWord box.words fpos leafWord } h.boxes,
            nextAddr := h.nextAddr }, ?_, rfl⟩
  unfold applyWithBoxedSingleFast Heap.boxSetFast
  simp [henv, hfind, hw_false, wordToAddr_ofNat, hl, hcond, hrc1]

/-- **S52 THEOREM 6 (Sibling Fields Preserved at Every Heap-Boxed Level)**:
    When `SemPathUpdated` updates field `fpos` of a heap-boxed struct, every sibling
    field `j ≠ fpos` retains its exact original value. -/
theorem semPathUpdated_preserves_siblings (fvals : List (String × SemVal))
    (fpos j : Nat) (newVal : SemVal) (hne : j ≠ fpos) :
    (listSetFieldVal fvals fpos newVal)[j]? = fvals[j]? :=
  listSetFieldVal_getElem?_ne fvals fpos j newVal hne

/-! ### S52 Constructive Counterexamples Against Unfixed `walk_with_boxed_path` / `apply_with_boxed` -/

/-- Concrete 1-field word-struct `Wrap { v: int }`. -/
def layoutWrap : StructLayout :=
  { name := "Wrap", fields := [("v", .tInt)], isScalarized := true, hasDefault0 := false }

/-- Concrete 1-field word-struct `OuterWrap { w: Wrap }`. -/
def layoutOuterWrap : StructLayout :=
  { name := "OuterWrap", fields := [("w", .tStruct "Wrap")], isScalarized := true, hasDefault0 := false }

/-- Concrete 2-field heap-boxed struct `Holder { w: Wrap, tag: int }`. -/
def layoutHolder : StructLayout :=
  { name := "Holder", fields := [("w", .tStruct "Wrap"), ("tag", .tInt)],
    isScalarized := false, hasDefault0 := false }

/-- Concrete 2-field heap-boxed struct `Top { h: Holder, id: int }`. -/
def layoutTop : StructLayout :=
  { name := "Top", fields := [("h", .tStruct "Holder"), ("id", .tInt)],
    isScalarized := false, hasDefault0 := false }

def s52DemoEnv : StructEnv
  | "Wrap"      => some layoutWrap
  | "OuterWrap" => some layoutOuterWrap
  | "Holder"    => some layoutHolder
  | "Top"       => some layoutTop
  | _           => none

/-- **S52 COUNTEREXAMPLE 1 (Unfixed Descent Dereferences Scalar Word -> Fault)**:
    In `Holder -> Wrap -> v` where `Holder.w = 42` (raw scalar word, NOT a heap pointer!)
    and `Holder` is at address 0 in a 1-box heap, the UNFIXED `applyWithBoxedUnfixed`
    dereferences `42` as a pointer and FAULTS (`none`), whereas S52-fixed `applyWithBoxed`
    succeeds cleanly and updates `Holder.w` to `99` while preserving `Holder.tag = 7`! -/
theorem s52_counterexample_unfixed_descent_faults :
    let h0 : Heap := { boxes := [(0, { rc := 1, words := [42, 7] })], nextAddr := 1 }
    applyWithBoxedUnfixed s52DemoEnv h0 0 "Holder" ["w", "v"] 99 = none ∧
    ∃ h1 nw,
      applyWithBoxed s52DemoEnv h0 0 "Holder" ["w", "v"] 99 = some (h1, nw, .tInt) ∧
      h1.boxLoad nw 0 = some 99 ∧
      h1.boxLoad nw 1 = some 7 := by
  constructor
  · simp [applyWithBoxedUnfixed, walkWithBoxedPathUnfixed, rebuildWithBoxedPathUnfixed,
          s52DemoEnv, layoutHolder, layoutWrap, findFieldPos, findFieldPosAux,
          Heap.boxLoad, Heap.boxSet, Heap.lookupBox, Heap.lookupBoxAux, wordToAddr]
  · refine ⟨{ boxes := [(1, { rc := 1, words := [99, 7] }),
                        (0, { rc := 1, words := [42, 7] })], nextAddr := 2 }, 1, ?_, ?_, ?_⟩
    · simp [applyWithBoxed, walkWithBoxedPath, rebuildWithBoxedPath,
            s52DemoEnv, layoutHolder, layoutWrap, findFieldPos, findFieldPosAux,
            isOneFieldWordStruct, Heap.boxLoad, Heap.boxSet, Heap.lookupBox,
            Heap.lookupBoxAux, wordToAddr, listSetWord]
    · simp [Heap.boxLoad, Heap.lookupBox, Heap.lookupBoxAux, wordToAddr]
    · simp [Heap.boxLoad, Heap.lookupBox, Heap.lookupBoxAux, wordToAddr]

/-- **S52 COUNTEREXAMPLE 2 (Unfixed Depth-1 Rebuild Calls `s1_box_set` on Scalar -> Fault)**:
    Updating `Wrap { v: 42 }` with `{ v = 99 }` on an empty heap: the UNFIXED
    `applyWithBoxedUnfixed` calls `s1_box_set(42, 1, 0, 99)` and FAULTS (`none`),
    whereas S52-fixed `applyWithBoxed` returns `(h0, 99, .tInt)` directly! -/
theorem s52_counterexample_unfixed_depth1_boxset_faults :
    let h0 : Heap := { boxes := [], nextAddr := 0 }
    applyWithBoxedUnfixed s52DemoEnv h0 42 "Wrap" ["v"] 99 = none ∧
    applyWithBoxed s52DemoEnv h0 42 "Wrap" ["v"] 99 = some (h0, 99, .tInt) := by
  constructor
  · simp [applyWithBoxedUnfixed, walkWithBoxedPathUnfixed, rebuildWithBoxedPathUnfixed,
          s52DemoEnv, layoutWrap, findFieldPos, findFieldPosAux,
          Heap.boxSet, Heap.lookupBox, Heap.lookupBoxAux, wordToAddr]
  · simp [applyWithBoxed, walkWithBoxedPath, rebuildWithBoxedPath,
          s52DemoEnv, layoutWrap, findFieldPos, findFieldPosAux, isOneFieldWordStruct]

/-- **S52 COUNTEREXAMPLE 3 (Depth-3 Mixed Chain `Top (H) -> Holder (H) -> Wrap (W) -> v`)**:
    Unfixed `applyWithBoxedUnfixed` faults on the nested `Wrap` word `42`; S52-fixed
    `applyWithBoxed` succeeds across all 3 levels and preserves sibling `Holder.tag = 7`
    and `Top.id = 100`. -/
theorem s52_counterexample_depth3_mixed_chain :
    let h0 : Heap := {
      boxes := [(1, { rc := 1, words := [0, 100] }),
                (0, { rc := 1, words := [42, 7] })]
      nextAddr := 2
    }
    applyWithBoxedUnfixed s52DemoEnv h0 1 "Top" ["h", "w", "v"] 99 = none ∧
    ∃ h' nw childPtr,
      applyWithBoxed s52DemoEnv h0 1 "Top" ["h", "w", "v"] 99 = some (h', nw, .tInt) ∧
      h'.boxLoad nw 1 = some 100 ∧
      h'.boxLoad nw 0 = some childPtr ∧
      h'.boxLoad childPtr 0 = some 99 ∧
      h'.boxLoad childPtr 1 = some 7 := by
  constructor
  · simp [applyWithBoxedUnfixed, walkWithBoxedPathUnfixed, rebuildWithBoxedPathUnfixed,
          s52DemoEnv, layoutTop, layoutHolder, layoutWrap, findFieldPos, findFieldPosAux,
          Heap.boxLoad, Heap.boxSet, Heap.lookupBox, Heap.lookupBoxAux, wordToAddr]
  · refine ⟨{ boxes := [(3, { rc := 1, words := [2, 100] }),
                        (2, { rc := 1, words := [99, 7] }),
                        (1, { rc := 1, words := [0, 100] }),
                        (0, { rc := 1, words := [42, 7] })], nextAddr := 4 }, 3, 2,
            ?_, ?_, ?_, ?_, ?_⟩
    · simp [applyWithBoxed, walkWithBoxedPath, rebuildWithBoxedPath,
            s52DemoEnv, layoutTop, layoutHolder, layoutWrap, findFieldPos, findFieldPosAux,
            isOneFieldWordStruct, Heap.boxLoad, Heap.boxSet, Heap.lookupBox,
            Heap.lookupBoxAux, wordToAddr, listSetWord]
    · simp [Heap.boxLoad, Heap.lookupBox, Heap.lookupBoxAux, wordToAddr]
    · simp [Heap.boxLoad, Heap.lookupBox, Heap.lookupBoxAux, wordToAddr]
    · simp [Heap.boxLoad, Heap.lookupBox, Heap.lookupBoxAux, wordToAddr]
    · simp [Heap.boxLoad, Heap.lookupBox, Heap.lookupBoxAux, wordToAddr]

/-- **S52 COUNTEREXAMPLE 4 (Nested Word-in-Word Chain `OuterWrap (W) -> Wrap (W) -> v`)**:
    Unfixed `applyWithBoxedUnfixed` faults on negative scalar word `-5`; S52-fixed
    `applyWithBoxed` updates `-5` to `123` with zero heap allocations! -/
theorem s52_counterexample_word_in_word_negative_scalar :
    let h0 : Heap := { boxes := [], nextAddr := 0 }
    applyWithBoxedUnfixed s52DemoEnv h0 (-5) "OuterWrap" ["w", "v"] 123 = none ∧
    applyWithBoxed s52DemoEnv h0 (-5) "OuterWrap" ["w", "v"] 123 = some (h0, 123, .tInt) := by
  constructor
  · simp [applyWithBoxedUnfixed, walkWithBoxedPathUnfixed,
          s52DemoEnv, layoutOuterWrap, findFieldPos, findFieldPosAux,
          Heap.boxLoad, wordToAddr]
  · simp [applyWithBoxed, walkWithBoxedPath, rebuildWithBoxedPath,
          s52DemoEnv, layoutOuterWrap, layoutWrap, findFieldPos, findFieldPosAux,
          isOneFieldWordStruct]

/-! ============================================================================
    PART 4: S53 TAGGED VALUES, FAILURE ATOMS, AND BOUNDS-FACT ENVIRONMENT
    ============================================================================ -/

/-- Runtime tag identifier for a tagged union value `#tagged(tag, payload, ty)`. -/
inductive TagId where
  | tagPayload     : TagId
  | tagOutOfBounds : TagId
  | tagNotFound    : TagId
  | tagOther       : Nat → TagId
  deriving DecidableEq, Repr

/-- Runtime tagged value `(tag, payload, ty)`. By Stage-1 runtime convention,
    unit failure atoms (`#outOfBounds`, `#notFound`) always carry `payload = 0`. -/
structure TaggedVal where
  tag     : TagId
  payload : Word
  ty      : S1Type
  deriving BEq

/-- Lowered Stage-1 value (`LowerVal` in `lower_frames.zed`). -/
inductive LowerVal where
  | lvScalar : Word → S1Type → LowerVal
  | lvTagged : TaggedVal → LowerVal
  | lvBoxed  : Word → S1Type → LowerVal
  deriving BEq

/-- Extract static `S1Type` of a `LowerVal` (`val_type_of`). -/
def LowerVal.tyOf : LowerVal → S1Type
  | .lvScalar _ t => t
  | .lvTagged tv  => tv.ty
  | .lvBoxed _ t  => t

/-- Canonical runtime representation of `#outOfBounds` (payload word = `0`). -/
def mkOutOfBoundsVal (ty : S1Type) : TaggedVal :=
  { tag := .tagOutOfBounds, payload := 0, ty := ty }

/-- Canonical runtime representation of `#notFound` (payload word = `0`). -/
def mkNotFoundVal (ty : S1Type) : TaggedVal :=
  { tag := .tagNotFound, payload := 0, ty := ty }

/-- Canonical runtime representation of a valid payload word `w` inside union `ty`. -/
def mkPayloadVal (w : Word) (ty : S1Type) : TaggedVal :=
  { tag := .tagPayload, payload := w, ty := ty }

/-- Union decomposition matching `unwrap_total_map_index_val` (`lower_display.zed:112-132`). -/
structure UnionDecomp where
  hasNotFound    : Bool
  hasOutOfBounds : Bool
  payload        : Option S1Type
  others         : Nat
  deriving BEq

/-- Decompose union member list into failure atoms and non-failure payload count. -/
def decomposeUnionMembers : List S1Type → UnionDecomp
  | [] => { hasNotFound := false, hasOutOfBounds := false, payload := none, others := 0 }
  | m :: rest =>
      let st := decomposeUnionMembers rest
      match m with
      | .tAtom "notFound"    => { st with hasNotFound := true }
      | .tAtom "outOfBounds" => { st with hasOutOfBounds := true }
      | .tAtom _             => { st with others := st.others + 1 }
      | other                => { st with payload := some other, others := st.others + 1 }

/-- Decompose an `S1Type` if it is a `.tUnion`; otherwise empty decomposition. -/
def decomposeUnionType : S1Type → UnionDecomp
  | .tUnion ms => decomposeUnionMembers ms
  | _          => { hasNotFound := false, hasOutOfBounds := false, payload := none, others := 0 }

/-- Slot eligibility predicate matching `unwrap_total_index_arg` (`lower_display.zed:147`):
    `slot_ty is #any || !s1_type_is_tagged(slot_ty)`. -/
def slotAllowsUnwrap (slotTy : S1Type) : Bool :=
  slotTy.isAny || !(isTaggedType slotTy)

/-- Syntactic origin of an expression passed to `unwrap_total_index_arg`. -/
inductive IndexOrigin where
  | arrIndex  : String → String → IndexOrigin  -- `arr[idx]`
  | mapLookup : String → String → IndexOrigin  -- `map[key]`
  | unproven  : IndexOrigin                    -- arbitrary / shadowed / unguarded expr
  deriving DecidableEq, Repr

/-- Structured bounds & key-membership fact (`BceFactEnv`, CLAUDE_AUDIT Y5 & S53). -/
inductive BceFact where
  | arrInBounds : String → String → BceFact   -- `0 ≤ idx < arr.len`
  | mapHasKey   : String → String → BceFact   -- `map.contains(key)`
  deriving DecidableEq, Repr

/-- Bounds-fact environment carried during Stage-1 lowering. -/
abbrev BceFactEnv := List BceFact

/-- Check whether `env` contains an explicit `arrInBounds arr idx` fact. -/
def BceFactEnv.provesInBounds (env : BceFactEnv) (arr idx : String) : Bool :=
  env.contains (.arrInBounds arr idx)

/-- Check whether `env` contains an explicit `mapHasKey m k` fact. -/
def BceFactEnv.provesKeyPresent (env : BceFactEnv) (m k : String) : Bool :=
  env.contains (.mapHasKey m k)

/-- **S53 BOUNDS-FACT GATE (`factProvesTotal`)**:
    Returns `true` ONLY when `env` statically proves that EVERY failure atom present
    in the union decomposition `d` is unreachable for `origin`:
    - If `d.hasOutOfBounds = true`, `origin` MUST be `.arrIndex arr idx` with
      `env.provesInBounds arr idx = true` (and `d.hasNotFound = false`).
    - If `d.hasNotFound = true`, `origin` MUST be `.mapLookup m k` with
      `env.provesKeyPresent m k = true` (and `d.hasOutOfBounds = false`).
    - Any `.unproven` origin, or any union with an unproven failure atom, returns `false`! -/
def factProvesTotal (env : BceFactEnv) (origin : IndexOrigin) (d : UnionDecomp) : Bool :=
  match origin with
  | .unproven => false
  | .arrIndex arr idx =>
      d.hasOutOfBounds && (!d.hasNotFound) && env.provesInBounds arr idx
  | .mapLookup m k =>
      d.hasNotFound && (!d.hasOutOfBounds) && env.provesKeyPresent m k

/-- Runtime state mapping array names to word lists, scalar variable names to ints,
    and map names to key-value association lists. -/
structure RuntimeState where
  arrays : String → Option (List Word)
  ints   : String → Option Int
  maps   : String → Option (List (Word × Word))

/-- Lookup key in a runtime map. -/
def rtMapLookup (k : Word) : List (Word × Word) → Option Word
  | [] => none
  | (k', v) :: rest => if k' == k then some v else rtMapLookup k rest

/-- Semantic soundness of a `BceFactEnv` with respect to a `RuntimeState`:
    - Every `arrInBounds arr idx` fact holds at runtime (`0 ≤ i < xs.length`).
    - Every `mapHasKey m k` fact holds at runtime (`rtMapLookup kv entries ≠ none`). -/
def FactEnvSound (env : BceFactEnv) (st : RuntimeState) : Prop :=
  (∀ arr idx, env.provesInBounds arr idx = true →
    ∃ xs i, st.arrays arr = some xs ∧ st.ints idx = some i ∧
      0 ≤ i ∧ i.toNat < xs.length) ∧
  (∀ m k, env.provesKeyPresent m k = true →
    ∃ entries kv v, st.maps m = some entries ∧ st.ints k = some kv ∧
      rtMapLookup kv entries = some v)

/-- Checked runtime evaluation of an `IndexOrigin` producing a `TaggedVal` at type `ty`. -/
def evalOriginChecked (st : RuntimeState) (origin : IndexOrigin) (ty : S1Type) :
    Option TaggedVal :=
  match origin with
  | .arrIndex arr idx =>
      match st.arrays arr, st.ints idx with
      | some xs, some i =>
          if 0 ≤ i then
            match xs[i.toNat]? with
            | some w => some (mkPayloadVal w ty)
            | none   => some (mkOutOfBoundsVal ty)
          else
            some (mkOutOfBoundsVal ty)
      | _, _ => none
  | .mapLookup m k =>
      match st.maps m, st.ints k with
      | some entries, some kv =>
          match rtMapLookup kv entries with
          | some w => some (mkPayloadVal w ty)
          | none   => some (mkNotFoundVal ty)
      | _, _ => none
  | .unproven => none

/-- Runtime value consistency predicate: `ValMatchesOrigin st origin tv` holds when
    either `origin` evaluated to `tv`, or `origin = .unproven` (any runtime `tv` possible). -/
def ValMatchesOrigin (st : RuntimeState) (origin : IndexOrigin) (tv : TaggedVal) : Prop :=
  match origin with
  | .unproven => True
  | _         => evalOriginChecked st origin tv.ty = some tv

theorem evalOriginChecked_arrInBounds_is_payload (st : RuntimeState) (arr idx : String)
    (ty : S1Type) (xs : List Word) (i : Int)
    (harr : st.arrays arr = some xs)
    (hidx : st.ints idx = some i)
    (hge : 0 ≤ i)
    (hlt : i.toNat < xs.length) :
    ∃ w, evalOriginChecked st (.arrIndex arr idx) ty = some (mkPayloadVal w ty) := by
  have ⟨w, hw⟩ := list_getElem?_some_of_lt xs i.toNat hlt
  refine ⟨w, ?_⟩
  simp [evalOriginChecked, harr, hidx, hge, hw]

theorem evalOriginChecked_mapHasKey_is_payload (st : RuntimeState) (m k : String)
    (ty : S1Type) (entries : List (Word × Word)) (kv v : Word)
    (hmap : st.maps m = some entries)
    (hk : st.ints k = some kv)
    (hlook : rtMapLookup kv entries = some v) :
    evalOriginChecked st (.mapLookup m k) ty = some (mkPayloadVal v ty) := by
  simp [evalOriginChecked, hmap, hk, hlook]

theorem factProvesTotal_implies_payload (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (tv : TaggedVal) (d : UnionDecomp)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hgate : factProvesTotal env origin d = true) :
    tv.tag = .tagPayload := by
  cases origin with
  | unproven => simp [factProvesTotal] at hgate
  | arrIndex arr idx =>
      simp only [factProvesTotal, Bool.and_eq_true] at hgate
      have hib : env.provesInBounds arr idx = true := hgate.2
      have ⟨xs, i, harr, hidx, hge, hlt⟩ := hsound.1 arr idx hib
      have ⟨w, heval⟩ := evalOriginChecked_arrInBounds_is_payload st arr idx tv.ty xs i harr hidx hge hlt
      simp only [ValMatchesOrigin] at hmatch
      rw [heval] at hmatch
      injection hmatch with htv
      rw [← htv]; rfl
  | mapLookup m k =>
      simp only [factProvesTotal, Bool.and_eq_true] at hgate
      have hkp : env.provesKeyPresent m k = true := hgate.2
      have ⟨entries, kv, v, hmap, hk, hlook⟩ := hsound.2 m k hkp
      have heval := evalOriginChecked_mapHasKey_is_payload st m k tv.ty entries kv v hmap hk hlook
      simp only [ValMatchesOrigin] at hmatch
      rw [heval] at hmatch
      injection hmatch with htv
      rw [← htv]; rfl

theorem failure_tag_refutes_factProvesTotal (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (tv : TaggedVal) (d : UnionDecomp)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    factProvesTotal env origin d = false := by
  cases hg : factProvesTotal env origin d with
  | false => rfl
  | true =>
      have hpay := factProvesTotal_implies_payload env st origin tv d hsound hmatch hg
      rcases hfail with hoob | hnf
      · rw [hpay] at hoob; cases hoob
      · rw [hpay] at hnf; cases hnf

/-! ============================================================================
    PART 5: S53 BOUNDS-FACT GATED `unwrap_total_index_arg` SOUNDNESS
    ============================================================================ -/

/-- **S53-FIXED** bounds-fact gated `unwrap_total_map_index_val`:
    Unwraps `#tagged(_, pv, ty)` to `lvScalar pv pt` ONLY WHEN:
    1. `d.others == 1`, `d.payload = some pt`, and `!isTaggedType pt`, AND
    2. `factProvesTotal env origin d = true` (the S53 bounds-fact gate!).
    Otherwise returns `lv` completely unchanged! -/
def unwrapTotalMapIndexValGated (env : BceFactEnv) (origin : IndexOrigin)
    (lv : LowerVal) : LowerVal :=
  match lv with
  | .lvTagged tv =>
      let d := decomposeUnionType tv.ty
      if factProvesTotal env origin d && (d.others == 1) then
        match d.payload with
        | some pt => if !(isTaggedType pt) then .lvScalar tv.payload pt else lv
        | none    => lv
      else
        lv
  | _ => lv

/-- **S53-FIXED** bounds-fact gated `unwrap_total_index_arg`:
    Applies `unwrapTotalMapIndexValGated` when `slotAllowsUnwrap slotTy = true`. -/
def unwrapTotalIndexArgGated (env : BceFactEnv) (origin : IndexOrigin)
    (lv : LowerVal) (slotTy : S1Type) : LowerVal :=
  if slotAllowsUnwrap slotTy then
    unwrapTotalMapIndexValGated env origin lv
  else
    lv

/-- **UNFIXED (pre-S53)** `unwrap_total_map_index_val`:
    Matches the buggy `lower_display.zed:132`: unwraps whenever `isIdxExpr = true`
    and `(d.hasNotFound || d.hasOutOfBounds) && d.others == 1`, WITHOUT checking
    any bounds/key-membership fact in `BceFactEnv`! -/
def unwrapTotalMapIndexValUnfixed (lv : LowerVal) (isIdxExpr : Bool) : LowerVal :=
  match lv with
  | .lvTagged tv =>
      let d := decomposeUnionType tv.ty
      let canUnwrap :=
        ((d.hasNotFound && d.hasOutOfBounds) || (isIdxExpr && (d.hasNotFound || d.hasOutOfBounds)))
        && (d.others == 1)
      if canUnwrap then
        match d.payload with
        | some pt => if !(isTaggedType pt) then .lvScalar tv.payload pt else lv
        | none    => lv
      else
        lv
  | _ => lv

/-- **UNFIXED (pre-S53)** `unwrap_total_index_arg` (`lower_display.zed:144-149`). -/
def unwrapTotalIndexArgUnfixed (lv : LowerVal) (slotTy : S1Type) : LowerVal :=
  if slotAllowsUnwrap slotTy then
    unwrapTotalMapIndexValUnfixed lv true
  else
    lv

/-- Observable runtime meaning of a `LowerVal`: either a concrete scalar word,
    a boxed pointer, or a distinct failure atom (`#outOfBounds` / `#notFound`). -/
inductive ObsOutcome where
  | obsScalar      : Word → S1Type → ObsOutcome
  | obsBoxed       : Word → S1Type → ObsOutcome
  | obsOutOfBounds : ObsOutcome
  | obsNotFound    : ObsOutcome
  | obsOtherTag    : Nat → Word → ObsOutcome
  deriving BEq

/-- Project a `LowerVal` to its observable runtime outcome. -/
def observeLowerVal : LowerVal → ObsOutcome
  | .lvScalar w ty => .obsScalar w ty
  | .lvBoxed w ty  => .obsBoxed w ty
  | .lvTagged tv   =>
      match tv.tag with
      | .tagOutOfBounds => .obsOutOfBounds
      | .tagNotFound    => .obsNotFound
      | .tagOther n     => .obsOtherTag n tv.payload
      | .tagPayload     =>
          match (decomposeUnionType tv.ty).payload with
          | some pt => .obsScalar tv.payload pt
          | none    => .obsScalar tv.payload tv.ty

/-- **S53 CORE THEOREM 1 (Preservation of `#outOfBounds`)**:
    Under ANY sound `BceFactEnv`, an `#outOfBounds` tagged value is NEVER unwrapped
    by `unwrapTotalIndexArgGated` (returns `lvTagged tv` identically). -/
theorem gated_unwrap_preserves_oob (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (tv : TaggedVal) (slotTy : S1Type)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hoob : tv.tag = .tagOutOfBounds) :
    unwrapTotalIndexArgGated env origin (.lvTagged tv) slotTy = .lvTagged tv := by
  unfold unwrapTotalIndexArgGated
  split
  · unfold unwrapTotalMapIndexValGated
    have hf := failure_tag_refutes_factProvesTotal env st origin tv (decomposeUnionType tv.ty)
      hsound hmatch (Or.inl hoob)
    simp [hf]
  · rfl

/-- **S53 CORE THEOREM 2 (Preservation of `#notFound`)**:
    Under ANY sound `BceFactEnv`, a `#notFound` tagged value is NEVER unwrapped
    by `unwrapTotalIndexArgGated` (returns `lvTagged tv` identically). -/
theorem gated_unwrap_preserves_notfound (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (tv : TaggedVal) (slotTy : S1Type)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hnf : tv.tag = .tagNotFound) :
    unwrapTotalIndexArgGated env origin (.lvTagged tv) slotTy = .lvTagged tv := by
  unfold unwrapTotalIndexArgGated
  split
  · unfold unwrapTotalMapIndexValGated
    have hf := failure_tag_refutes_factProvesTotal env st origin tv (decomposeUnionType tv.ty)
      hsound hmatch (Or.inr hnf)
    simp [hf]
  · rfl

/-- **S53 CORE THEOREM 3 (No Silent Collapse to `0`)**:
    No unhandled `#outOfBounds` or `#notFound` failure (whose payload word is `0`)
    can EVER silently collapse to `lvScalar 0 _` under `unwrapTotalIndexArgGated`. -/
theorem gated_unwrap_no_silent_zero_collapse (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (tv : TaggedVal) (slotTy : S1Type)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    ∀ ty', unwrapTotalIndexArgGated env origin (.lvTagged tv) slotTy ≠ .lvScalar 0 ty' := by
  intro ty' heq
  rcases hfail with hoob | hnf
  · rw [gated_unwrap_preserves_oob env st origin tv slotTy hsound hmatch hoob] at heq
    cases heq
  · rw [gated_unwrap_preserves_notfound env st origin tv slotTy hsound hmatch hnf] at heq
    cases heq

/-- **S53 CORE THEOREM 4 (Exact Observable Semantics Preservation)**:
    For EVERY `lv` matching `origin` in a sound `BceFactEnv`, `unwrapTotalIndexArgGated`
    strictly preserves `observeLowerVal` — whether it unwraps (when proven total) or
    preserves the tag (when unproven or failure)! -/
theorem gated_unwrap_preserves_observable (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (lv : LowerVal) (slotTy : S1Type)
    (hsound : FactEnvSound env st)
    (hmatch : ∀ tv, lv = .lvTagged tv → ValMatchesOrigin st origin tv) :
    observeLowerVal (unwrapTotalIndexArgGated env origin lv slotTy) = observeLowerVal lv := by
  cases lv with
  | lvScalar w ty =>
      unfold unwrapTotalIndexArgGated unwrapTotalMapIndexValGated
      split <;> rfl
  | lvBoxed w ty =>
      unfold unwrapTotalIndexArgGated unwrapTotalMapIndexValGated
      split <;> rfl
  | lvTagged tv =>
      unfold unwrapTotalIndexArgGated
      split
      · unfold unwrapTotalMapIndexValGated
        cases hg : factProvesTotal env origin (decomposeUnionType tv.ty) with
        | false => simp [hg]
        | true =>
            have hpay := factProvesTotal_implies_payload env st origin tv
              (decomposeUnionType tv.ty) hsound (hmatch tv rfl) hg
            simp only [hg, Bool.true_and]
            split
            · cases hp : (decomposeUnionType tv.ty).payload with
              | none => simp
              | some pt =>
                  simp only
                  split
                  · simp [observeLowerVal, hpay, hp]
                  · rfl
            · rfl
      · rfl

/-- **S53 CORE THEOREM 5 (Unproven Origin Never Unwraps)**:
    Whenever `origin = .unproven` (no bounds/key proof, or shadowed variable),
    `unwrapTotalIndexArgGated` is the exact identity function. -/
theorem unproven_origin_never_unwraps (env : BceFactEnv) (lv : LowerVal) (slotTy : S1Type) :
    unwrapTotalIndexArgGated env .unproven lv slotTy = lv := by
  cases lv with
  | lvScalar w ty => unfold unwrapTotalIndexArgGated unwrapTotalMapIndexValGated; split <;> rfl
  | lvBoxed w ty  => unfold unwrapTotalIndexArgGated unwrapTotalMapIndexValGated; split <;> rfl
  | lvTagged tv   =>
      unfold unwrapTotalIndexArgGated unwrapTotalMapIndexValGated
      split
      · simp [factProvesTotal]
      · rfl

/-- **S53 CORE THEOREM 6 (Proven-Total Array Index Unwraps Cleanly)**:
    When `env.provesInBounds arr idx = true`, `arr[idx]` at type `T | #outOfBounds`
    (with non-tagged `T`) unwraps cleanly to `lvScalar w T` for any `#any` or non-tagged slot,
    preventing `S1_KIND_PAIR` poisoning on empty `Map()`/`Set()`/arrays. -/
theorem proven_total_arr_index_unwraps (env : BceFactEnv) (arr idx : String)
    (w : Word) (pt slotTy : S1Type)
    (hslot : slotAllowsUnwrap slotTy = true)
    (hnt : isTaggedType pt = false)
    (hib : env.provesInBounds arr idx = true) :
    let uty := S1Type.tUnion [pt, .tAtom "outOfBounds"]
    unwrapTotalIndexArgGated env (.arrIndex arr idx)
      (.lvTagged (mkPayloadVal w uty)) slotTy = .lvScalar w pt := by
  dsimp only
  unfold unwrapTotalIndexArgGated
  simp only [hslot, ite_true]
  unfold unwrapTotalMapIndexValGated
  cases pt with
  | tAtom _ => simp [isTaggedType] at hnt
  | tUnion _ => simp [isTaggedType] at hnt
  | tInt => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hib, isTaggedType, mkPayloadVal]
  | tBool => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hib, isTaggedType, mkPayloadVal]
  | tF64 => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hib, isTaggedType, mkPayloadVal]
  | tStruct _ => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hib, isTaggedType, mkPayloadVal]
  | tArray _ => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hib, isTaggedType, mkPayloadVal]
  | tMap _ _ => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hib, isTaggedType, mkPayloadVal]
  | tSet _ => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hib, isTaggedType, mkPayloadVal]
  | tAny => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hib, isTaggedType, mkPayloadVal]

/-- **S53 CORE THEOREM 7 (Proven-Total Map Lookup Unwraps Cleanly)**:
    When `env.provesKeyPresent m k = true`, `m[k]` at type `T | #notFound`
    (with non-tagged `T`) unwraps cleanly to `lvScalar w T`. -/
theorem proven_total_map_lookup_unwraps (env : BceFactEnv) (m k : String)
    (w : Word) (pt slotTy : S1Type)
    (hslot : slotAllowsUnwrap slotTy = true)
    (hnt : isTaggedType pt = false)
    (hkp : env.provesKeyPresent m k = true) :
    let uty := S1Type.tUnion [pt, .tAtom "notFound"]
    unwrapTotalIndexArgGated env (.mapLookup m k)
      (.lvTagged (mkPayloadVal w uty)) slotTy = .lvScalar w pt := by
  dsimp only
  unfold unwrapTotalIndexArgGated
  simp only [hslot, ite_true]
  unfold unwrapTotalMapIndexValGated
  cases pt with
  | tAtom _ => simp [isTaggedType] at hnt
  | tUnion _ => simp [isTaggedType] at hnt
  | tInt => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hkp, isTaggedType, mkPayloadVal]
  | tBool => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hkp, isTaggedType, mkPayloadVal]
  | tF64 => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hkp, isTaggedType, mkPayloadVal]
  | tStruct _ => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hkp, isTaggedType, mkPayloadVal]
  | tArray _ => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hkp, isTaggedType, mkPayloadVal]
  | tMap _ _ => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hkp, isTaggedType, mkPayloadVal]
  | tSet _ => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hkp, isTaggedType, mkPayloadVal]
  | tAny => simp [decomposeUnionType, decomposeUnionMembers, factProvesTotal, hkp, isTaggedType, mkPayloadVal]

/-- **S53 CORE THEOREM 8 (Tagged Slot Never Unwraps)**:
    When the target container slot `slotTy` is itself a tagged union or atom,
    `unwrapTotalIndexArgGated` preserves `lv` unchanged. -/
theorem tagged_slot_never_unwraps (env : BceFactEnv) (origin : IndexOrigin)
    (lv : LowerVal) (slotTy : S1Type) (ht : isTaggedType slotTy = true) :
    unwrapTotalIndexArgGated env origin lv slotTy = lv := by
  have hna : slotAllowsUnwrap slotTy = false := by
    cases slotTy <;> simp [isTaggedType, S1Type.isAny, slotAllowsUnwrap] at ht ⊢
  unfold unwrapTotalIndexArgGated
  simp [hna]

/-- **S53 CORE THEOREM 9 (Mixed Union `T | #outOfBounds | #notFound` Never Unwraps on Single Fact)**:
    If a union carries BOTH `#outOfBounds` and `#notFound`, neither a single array-bounds
    fact nor a single map-key fact suffices to prove totality, so `factProvesTotal` is `false`. -/
theorem dual_failure_union_never_unwraps_on_single_fact (env : BceFactEnv)
    (origin : IndexOrigin) (d : UnionDecomp)
    (hoob : d.hasOutOfBounds = true) (hnf : d.hasNotFound = true) :
    factProvesTotal env origin d = false := by
  cases origin <;> simp [factProvesTotal, hoob, hnf]

/-- **S53 CORE THEOREM 10 (Multi-Payload Union Never Unwraps)**:
    If a union has 2+ non-failure payloads (`d.others ≥ 2`), `unwrapTotalIndexArgGated`
    never unwraps it even if a bounds fact is present. -/
theorem multi_payload_union_never_unwraps (env : BceFactEnv) (origin : IndexOrigin)
    (tv : TaggedVal) (slotTy : S1Type)
    (hmulti : (decomposeUnionType tv.ty).others ≥ 2) :
    unwrapTotalIndexArgGated env origin (.lvTagged tv) slotTy = .lvTagged tv := by
  unfold unwrapTotalIndexArgGated
  split
  · unfold unwrapTotalMapIndexValGated
    have hne : ((decomposeUnionType tv.ty).others == 1) = false := by
      cases h : ((decomposeUnionType tv.ty).others == 1) with
      | false => rfl
      | true => have heq := beq_iff_eq.mp h; omega
    simp [hne]
  · rfl

/-! ============================================================================
    PART 6: S53 CALL-SITE SOUNDNESS ACROSS ALL 6 STAGE-1 CONTEXTS
    (For-Loops, Container Literals/Display, Push, Set, Insert, Contains/Get)
    ============================================================================ -/

/-- All 11 Stage-1 call sites across the 6 families audited in S53. -/
inductive UnwrapCallSite where
  | forLoopBody       : UnwrapCallSite   -- `lower_for.zed:391`
  | displayMapKey     : UnwrapCallSite   -- `lower_display.zed:193`
  | displayMapVal     : UnwrapCallSite   -- `lower_display.zed:203`
  | displaySetElem    : UnwrapCallSite   -- `lower_display.zed:193`
  | arrPush           : UnwrapCallSite   -- `lower_rt.zed:190`
  | arrSet            : UnwrapCallSite   -- `lower_rt.zed:145`
  | mapSetKey         : UnwrapCallSite   -- `lower_rt.zed:310`
  | mapSetVal         : UnwrapCallSite   -- `lower_rt.zed:311`
  | mapGetKey         : UnwrapCallSite   -- `lower_rt.zed:268`
  | setInsert         : UnwrapCallSite   -- `lower_rt.zed:366`
  | containerContains : UnwrapCallSite   -- `lower_coll_ext.zed` / `lower_rt_coll.zed`
  deriving DecidableEq, Repr

/-- Unified S53-gated argument lowering across every call site.
    For `forLoopBody`, `isWhereMatchSkip = true` also bypasses unwrapping (`lower_for.zed:391`). -/
def lowerSiteArgGated (site : UnwrapCallSite) (env : BceFactEnv) (origin : IndexOrigin)
    (lv : LowerVal) (slotTy : S1Type) (isWhereMatchSkip : Bool := false) : LowerVal :=
  match site with
  | .forLoopBody =>
      if isWhereMatchSkip then lv else unwrapTotalIndexArgGated env origin lv slotTy
  | .displayMapKey | .displayMapVal | .displaySetElem =>
      unwrapTotalMapIndexValGated env origin lv
  | .arrPush | .arrSet | .mapSetKey | .mapSetVal | .mapGetKey | .setInsert | .containerContains =>
      unwrapTotalIndexArgGated env origin lv slotTy

/-- Model of Stage-1 runtime containers (lists of lowered values). -/
abbrev RtArray := List LowerVal
abbrev RtMap   := List (LowerVal × LowerVal)
abbrev RtSet   := List LowerVal

/-- 1. For-loop comprehension body lowering (`lower_for.zed:391`). -/
def lowerForLoopStep (env : BceFactEnv) (origin : IndexOrigin)
    (acc : RtArray) (bodyLv : LowerVal) (elemTy : S1Type) (isWm : Bool) : RtArray :=
  let v := lowerSiteArgGated .forLoopBody env origin bodyLv elemTy isWm
  acc ++ [v]

/-- 2. Display container literal lowering (`lower_display.zed:193, 203`):
    map literal `Map(k => v)` and set literal `Set(e)`. -/
def lowerDisplayMapEntry (env : BceFactEnv) (kOrig vOrig : IndexOrigin)
    (kLv vLv : LowerVal) : LowerVal × LowerVal :=
  (lowerSiteArgGated .displayMapKey env kOrig kLv .tAny,
   lowerSiteArgGated .displayMapVal env vOrig vLv .tAny)

def lowerDisplaySetElem (env : BceFactEnv) (eOrig : IndexOrigin)
    (eLv : LowerVal) : LowerVal :=
  lowerSiteArgGated .displaySetElem env eOrig eLv .tAny

/-- 3. Array `push(x)` (`lower_rt.zed:190`). -/
def lowerArrPush (env : BceFactEnv) (origin : IndexOrigin)
    (arr : RtArray) (arg : LowerVal) (elemTy : S1Type) : RtArray :=
  arr ++ [lowerSiteArgGated .arrPush env origin arg elemTy]

/-- 4. Array `set(idx, x)` (`lower_rt.zed:145`). -/
def listSetLowerVal : List LowerVal → Nat → LowerVal → List LowerVal
  | [], _, _ => []
  | _ :: tl, 0, v => v :: tl
  | hd :: tl, n + 1, v => hd :: listSetLowerVal tl n v

def lowerArrSet (env : BceFactEnv) (origin : IndexOrigin)
    (arr : RtArray) (idx : Nat) (arg : LowerVal) (elemTy : S1Type) : RtArray :=
  listSetLowerVal arr idx (lowerSiteArgGated .arrSet env origin arg elemTy)

/-- 5. Map `set(k, v)` and Set `insert(x)` (`lower_rt.zed:310-311, 366`). -/
def lowerMapSet (env : BceFactEnv) (kOrig vOrig : IndexOrigin)
    (m : RtMap) (kLv vLv : LowerVal) (kTy vTy : S1Type) : RtMap :=
  (lowerSiteArgGated .mapSetKey env kOrig kLv kTy,
   lowerSiteArgGated .mapSetVal env vOrig vLv vTy) :: m

def lowerSetInsert (env : BceFactEnv) (origin : IndexOrigin)
    (s : RtSet) (arg : LowerVal) (elemTy : S1Type) : RtSet :=
  lowerSiteArgGated .setInsert env origin arg elemTy :: s

/-- 6. Container `contains(x)` (`arr.contains`, `m.contains`, `s.contains`). -/
def lowerContainerContains (env : BceFactEnv) (origin : IndexOrigin)
    (elems : List LowerVal) (arg : LowerVal) (elemTy : S1Type) : Bool :=
  let key := lowerSiteArgGated .containerContains env origin arg elemTy
  elems.any (fun e => observeLowerVal e == observeLowerVal key)

/-- **S53 CALL-SITE THEOREM 1 (Universal All-Sites Failure Preservation)**:
    Across EVERY SINGLE ONE of the 11 call sites in `UnwrapCallSite`, an unhandled
    `#outOfBounds` or `#notFound` tagged value is NEVER unwrapped and NEVER silently
    collapses to `0`. -/
theorem all_sites_preserve_unhandled_failure (site : UnwrapCallSite)
    (env : BceFactEnv) (st : RuntimeState) (origin : IndexOrigin)
    (tv : TaggedVal) (slotTy : S1Type) (isWm : Bool)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    lowerSiteArgGated site env origin (.lvTagged tv) slotTy isWm = .lvTagged tv := by
  have hf := failure_tag_refutes_factProvesTotal env st origin tv (decomposeUnionType tv.ty)
    hsound hmatch hfail
  cases site <;> simp [lowerSiteArgGated, unwrapTotalIndexArgGated, unwrapTotalMapIndexValGated, hf]

/-- **S53 CALL-SITE THEOREM 2 (Universal All-Sites Zero-Collapse Refutation)**:
    Across ALL 11 call sites, an unhandled `#outOfBounds` or `#notFound` failure
    NEVER produces `lvScalar 0 _`. -/
theorem all_sites_no_silent_zero (site : UnwrapCallSite)
    (env : BceFactEnv) (st : RuntimeState) (origin : IndexOrigin)
    (tv : TaggedVal) (slotTy : S1Type) (isWm : Bool)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    ∀ ty', lowerSiteArgGated site env origin (.lvTagged tv) slotTy isWm ≠ .lvScalar 0 ty' := by
  intro ty' heq
  rw [all_sites_preserve_unhandled_failure site env st origin tv slotTy isWm hsound hmatch hfail] at heq
  cases heq

/-- **S53 CALL-SITE THEOREM 3 (For-Loop Body Preserves Failure)**: -/
theorem forLoop_preserves_failure (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (acc : RtArray) (tv : TaggedVal) (elemTy : S1Type) (isWm : Bool)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    lowerForLoopStep env origin acc (.lvTagged tv) elemTy isWm = acc ++ [.lvTagged tv] := by
  unfold lowerForLoopStep
  rw [all_sites_preserve_unhandled_failure .forLoopBody env st origin tv elemTy isWm hsound hmatch hfail]

/-- **S53 CALL-SITE THEOREM 4 (Display Map Literal Preserves Failure in Value Slot)**: -/
theorem displayMap_preserves_failure (env : BceFactEnv) (st : RuntimeState)
    (kOrig vOrig : IndexOrigin) (kLv : LowerVal) (tv : TaggedVal)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st vOrig tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    (lowerDisplayMapEntry env kOrig vOrig kLv (.lvTagged tv)).2 = .lvTagged tv := by
  unfold lowerDisplayMapEntry
  simp [all_sites_preserve_unhandled_failure .displayMapVal env st vOrig tv .tAny false hsound hmatch hfail]

/-- **S53 CALL-SITE THEOREM 5 (Display Set Literal Preserves Failure)**: -/
theorem displaySet_preserves_failure (env : BceFactEnv) (st : RuntimeState)
    (eOrig : IndexOrigin) (tv : TaggedVal)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st eOrig tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    lowerDisplaySetElem env eOrig (.lvTagged tv) = .lvTagged tv :=
  all_sites_preserve_unhandled_failure .displaySetElem env st eOrig tv .tAny false hsound hmatch hfail

/-- **S53 CALL-SITE THEOREM 6 (Array `push` Preserves Failure)**: -/
theorem arrPush_preserves_failure (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (arr : RtArray) (tv : TaggedVal) (elemTy : S1Type)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    lowerArrPush env origin arr (.lvTagged tv) elemTy = arr ++ [.lvTagged tv] := by
  unfold lowerArrPush
  rw [all_sites_preserve_unhandled_failure .arrPush env st origin tv elemTy false hsound hmatch hfail]

/-- **S53 CALL-SITE THEOREM 7 (Array `set` Preserves Failure)**: -/
theorem arrSet_preserves_failure (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (arr : RtArray) (idx : Nat) (tv : TaggedVal) (elemTy : S1Type)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    lowerArrSet env origin arr idx (.lvTagged tv) elemTy =
      listSetLowerVal arr idx (.lvTagged tv) := by
  unfold lowerArrSet
  rw [all_sites_preserve_unhandled_failure .arrSet env st origin tv elemTy false hsound hmatch hfail]

/-- **S53 CALL-SITE THEOREM 8 (Map `set` Preserves Failure in Value Slot)**: -/
theorem mapSet_preserves_val_failure (env : BceFactEnv) (st : RuntimeState)
    (kOrig vOrig : IndexOrigin) (m : RtMap) (kLv : LowerVal) (tv : TaggedVal)
    (kTy vTy : S1Type)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st vOrig tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    (lowerMapSet env kOrig vOrig m kLv (.lvTagged tv) kTy vTy).head? =
      some (lowerSiteArgGated .mapSetKey env kOrig kLv kTy, .lvTagged tv) := by
  unfold lowerMapSet
  simp [all_sites_preserve_unhandled_failure .mapSetVal env st vOrig tv vTy false hsound hmatch hfail]

/-- **S53 CALL-SITE THEOREM 9 (Set `insert` Preserves Failure)**: -/
theorem setInsert_preserves_failure (env : BceFactEnv) (st : RuntimeState)
    (origin : IndexOrigin) (s : RtSet) (tv : TaggedVal) (elemTy : S1Type)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    lowerSetInsert env origin s (.lvTagged tv) elemTy = .lvTagged tv :: s := by
  unfold lowerSetInsert
  rw [all_sites_preserve_unhandled_failure .setInsert env st origin tv elemTy false hsound hmatch hfail]

/-- **S53 CALL-SITE THEOREM 10 (`contains` on Scalar Set Never False-Positives on `0`)**:
    Suppose a container `elems` contains ONLY scalar integers (including `0`!).
    Querying `contains` with an unhandled `#outOfBounds` or `#notFound` value ALWAYS
    returns `false` under S53-gated lowering — it NEVER silently collapses to `0` and
    falsely matches `0 ∈ elems`! -/
theorem contains_scalar_set_never_false_positive_on_failure
    (env : BceFactEnv) (st : RuntimeState) (origin : IndexOrigin)
    (elems : List LowerVal) (tv : TaggedVal) (elemTy : S1Type)
    (hsound : FactEnvSound env st)
    (hmatch : ValMatchesOrigin st origin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound)
    (hscalars : ∀ e ∈ elems, ∃ w ty, e = .lvScalar w ty) :
    lowerContainerContains env origin elems (.lvTagged tv) elemTy = false := by
  unfold lowerContainerContains
  rw [all_sites_preserve_unhandled_failure .containerContains env st origin tv elemTy false hsound hmatch hfail]
  induction elems with
  | nil => rfl
  | cons hd tl ih =>
      have ⟨w, ty, hhd⟩ := hscalars hd (List.Mem.head tl)
      have htl : ∀ e ∈ tl, ∃ w ty, e = .lvScalar w ty :=
        fun e he => hscalars e (List.Mem.tail hd he)
      simp only [List.any_cons, hhd]
      have hne : (observeLowerVal (.lvScalar w ty) == observeLowerVal (.lvTagged tv)) = false := by
        rcases hfail with hoob | hnf
        · simp only [observeLowerVal, hoob]; rfl
        · simp only [observeLowerVal, hnf]; rfl
      rw [hne, Bool.false_or]
      exact ih htl

/-! ### S53 Constructive Counterexamples Against Unfixed `unwrap_total_index_arg` -/

/-- Concrete union types `int | #outOfBounds` and `int | #notFound`. -/
def tyIntOrOob : S1Type := .tUnion [.tInt, .tAtom "outOfBounds"]
def tyIntOrNf  : S1Type := .tUnion [.tInt, .tAtom "notFound"]

/-- **S53 COUNTEREXAMPLE 1 (Unfixed `unwrap_total_index_arg` Collapses `#outOfBounds` to `0`)**:
    On an unhandled `#outOfBounds` value (payload = `0`), the UNFIXED
    `unwrapTotalIndexArgUnfixed` silently produces `lvScalar 0 .tInt`, whereas S53-gated
    `unwrapTotalIndexArgGated` preserves `#outOfBounds`! -/
theorem s53_counterexample_unfixed_oob_collapses_to_zero :
    let oobVal := LowerVal.lvTagged (mkOutOfBoundsVal tyIntOrOob)
    unwrapTotalIndexArgUnfixed oobVal .tAny = .lvScalar 0 .tInt ∧
    unwrapTotalIndexArgGated [] (.arrIndex "arr" "i") oobVal .tAny = oobVal := by
  constructor
  · simp [unwrapTotalIndexArgUnfixed, unwrapTotalMapIndexValUnfixed, slotAllowsUnwrap,
          S1Type.isAny, isTaggedType, mkOutOfBoundsVal, tyIntOrOob,
          decomposeUnionType, decomposeUnionMembers]
  · simp [unwrapTotalIndexArgGated, unwrapTotalMapIndexValGated, slotAllowsUnwrap,
          S1Type.isAny, isTaggedType, mkOutOfBoundsVal, tyIntOrOob,
          decomposeUnionType, decomposeUnionMembers, factProvesTotal, BceFactEnv.provesInBounds]

/-- **S53 COUNTEREXAMPLE 2 (Unfixed `unwrap_total_index_arg` Collapses `#notFound` to `0`)**:
    On an unhandled `#notFound` value (payload = `0`), the UNFIXED
    `unwrapTotalIndexArgUnfixed` silently produces `lvScalar 0 .tInt`, whereas S53-gated
    `unwrapTotalIndexArgGated` preserves `#notFound`! -/
theorem s53_counterexample_unfixed_notfound_collapses_to_zero :
    let nfVal := LowerVal.lvTagged (mkNotFoundVal tyIntOrNf)
    unwrapTotalIndexArgUnfixed nfVal .tInt = .lvScalar 0 .tInt ∧
    unwrapTotalIndexArgGated [] (.mapLookup "m" "k") nfVal .tInt = nfVal := by
  constructor
  · simp [unwrapTotalIndexArgUnfixed, unwrapTotalMapIndexValUnfixed, slotAllowsUnwrap,
          S1Type.isAny, isTaggedType, mkNotFoundVal, tyIntOrNf,
          decomposeUnionType, decomposeUnionMembers]
  · simp [unwrapTotalIndexArgGated, unwrapTotalMapIndexValGated, slotAllowsUnwrap,
          S1Type.isAny, isTaggedType, mkNotFoundVal, tyIntOrNf,
          decomposeUnionType, decomposeUnionMembers, factProvesTotal, BceFactEnv.provesKeyPresent]

/-- **S53 COUNTEREXAMPLE 3 (`contains` False Positive on `Set(0)` Under Unfixed Lowering)**:
    In `Set(0).contains(arr[99])` where `arr[99]` evaluates to `#outOfBounds` (payload `0`),
    unfixed unwrapping turns `arr[99]` into `0` and `contains` falsely returns `true`!
    S53-gated `lowerContainerContains` returns `false`! -/
theorem s53_counterexample_contains_false_positive :
    let s : RtSet := [.lvScalar 0 .tInt]
    let oobVal := LowerVal.lvTagged (mkOutOfBoundsVal tyIntOrOob)
    let unfixedContains :=
      s.any (fun e => observeLowerVal e == observeLowerVal (unwrapTotalIndexArgUnfixed oobVal .tInt))
    unfixedContains = true ∧
    lowerContainerContains [] (.arrIndex "arr" "idx") s oobVal .tInt = false := by
  constructor
  · simp [unwrapTotalIndexArgUnfixed, unwrapTotalMapIndexValUnfixed, slotAllowsUnwrap,
          S1Type.isAny, isTaggedType, mkOutOfBoundsVal, tyIntOrOob,
          decomposeUnionType, decomposeUnionMembers, observeLowerVal]; rfl
  · simp [lowerContainerContains, lowerSiteArgGated, unwrapTotalIndexArgGated,
          unwrapTotalMapIndexValGated, slotAllowsUnwrap, S1Type.isAny, isTaggedType,
          mkOutOfBoundsVal, tyIntOrOob, decomposeUnionType, decomposeUnionMembers,
          factProvesTotal, BceFactEnv.provesInBounds, observeLowerVal]; rfl

/-- **S53 COUNTEREXAMPLE 4 (For-Loop & Display Literal Silent `0` Injection Under Unfixed Lowering)**:
    In both `for`-loops (`[for i in 0..5 { arr[i] }]`) and display map literals
    (`Map("k" => arr[99])`), unfixed unwrapping silently injects `0`, while S53-gated
    lowering preserves `#outOfBounds`. -/
theorem s53_counterexample_for_and_display_silent_zero :
    let oobVal := LowerVal.lvTagged (mkOutOfBoundsVal tyIntOrOob)
    unwrapTotalMapIndexValUnfixed oobVal true = .lvScalar 0 .tInt ∧
    lowerForLoopStep [] (.arrIndex "arr" "i") [] oobVal .tAny false = [oobVal] ∧
    lowerDisplaySetElem [] (.arrIndex "arr" "i") oobVal = oobVal := by
  refine ⟨?_, ?_, ?_⟩
  · simp [unwrapTotalMapIndexValUnfixed, isTaggedType, mkOutOfBoundsVal, tyIntOrOob,
          decomposeUnionType, decomposeUnionMembers]
  · simp [lowerForLoopStep, lowerSiteArgGated, unwrapTotalIndexArgGated,
          unwrapTotalMapIndexValGated, slotAllowsUnwrap, S1Type.isAny, isTaggedType,
          mkOutOfBoundsVal, tyIntOrOob, decomposeUnionType, decomposeUnionMembers,
          factProvesTotal, BceFactEnv.provesInBounds]
  · simp [lowerDisplaySetElem, lowerSiteArgGated, unwrapTotalMapIndexValGated,
          mkOutOfBoundsVal, tyIntOrOob, decomposeUnionType, decomposeUnionMembers,
          factProvesTotal, BceFactEnv.provesInBounds]

/-! ============================================================================
    PART 7: LEXICAL SHADOWING & BOUNDS-FACT INVALIDATION INTERACTION (S53 + S37)
    ============================================================================ -/

/-- Invalidate all bounds facts referencing a rebound/shadowed variable `varName`
    (matching Stage-1 `BceFactEnv` shadowing hygiene). -/
def BceFactEnv.invalidateVar (env : BceFactEnv) (varName : String) : BceFactEnv :=
  env.filter fun f =>
    match f with
    | .arrInBounds arr idx => (arr != varName) && (idx != varName)
    | .mapHasKey m k       => (m != varName) && (k != varName)

theorem filter_contains_false {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (p : α → Bool) (x : α) (hp : p x = false) :
    (xs.filter p).contains x = false := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.filter]
      cases hphd : p hd with
      | false => exact ih
      | true =>
          simp only [List.contains_cons]
          have hne : (x == hd) = false := by
            cases hbeq : (x == hd) with
            | false => rfl
            | true =>
                have heq : x = hd := beq_iff_eq.mp hbeq
                subst heq; rw [hp] at hphd; cases hphd
          rw [hne, Bool.false_or]
          exact ih

/-- **S53 SHADOWING THEOREM 1 (Invalidating Index Variable Blocks Unwrapping)**:
    After shadowing/rebinding `idx`, `env.invalidateVar idx` no longer proves
    `arrInBounds arr idx`, so `unwrapTotalIndexArgGated` refuses to unwrap `arr[idx]`. -/
theorem invalidateVar_idx_blocks_unwrap (env : BceFactEnv) (arr idx : String)
    (tv : TaggedVal) (slotTy : S1Type) :
    unwrapTotalIndexArgGated (env.invalidateVar idx) (.arrIndex arr idx)
      (.lvTagged tv) slotTy = .lvTagged tv := by
  have hp : (fun f : BceFact =>
      match f with
      | .arrInBounds a i => (a != idx) && (i != idx)
      | .mapHasKey m k   => (m != idx) && (k != idx)) (.arrInBounds arr idx) = false := by
    simp
  have hnc : (env.invalidateVar idx).provesInBounds arr idx = false :=
    filter_contains_false env _ (.arrInBounds arr idx) hp
  unfold unwrapTotalIndexArgGated unwrapTotalMapIndexValGated
  split
  · simp [factProvesTotal, hnc]
  · rfl

/-- **S53 SHADOWING THEOREM 2 (Invalidating Array Variable Blocks Unwrapping)**:
    After shadowing/rebinding `arr`, `env.invalidateVar arr` no longer proves
    `arrInBounds arr idx`, so `unwrapTotalIndexArgGated` refuses to unwrap `arr[idx]`. -/
theorem invalidateVar_arr_blocks_unwrap (env : BceFactEnv) (arr idx : String)
    (tv : TaggedVal) (slotTy : S1Type) :
    unwrapTotalIndexArgGated (env.invalidateVar arr) (.arrIndex arr idx)
      (.lvTagged tv) slotTy = .lvTagged tv := by
  have hp : (fun f : BceFact =>
      match f with
      | .arrInBounds a i => (a != arr) && (i != arr)
      | .mapHasKey m k   => (m != arr) && (k != arr)) (.arrInBounds arr idx) = false := by
    simp
  have hnc : (env.invalidateVar arr).provesInBounds arr idx = false :=
    filter_contains_false env _ (.arrInBounds arr idx) hp
  unfold unwrapTotalIndexArgGated unwrapTotalMapIndexValGated
  split
  · simp [factProvesTotal, hnc]
  · rfl

/-- **S53 SHADOWING THEOREM 3 (Invalidating Map Key Variable Blocks Unwrapping)**: -/
theorem invalidateVar_key_blocks_unwrap (env : BceFactEnv) (m k : String)
    (tv : TaggedVal) (slotTy : S1Type) :
    unwrapTotalIndexArgGated (env.invalidateVar k) (.mapLookup m k)
      (.lvTagged tv) slotTy = .lvTagged tv := by
  have hp : (fun f : BceFact =>
      match f with
      | .arrInBounds a i => (a != k) && (i != k)
      | .mapHasKey m' k' => (m' != k) && (k' != k)) (.mapHasKey m k) = false := by
    simp
  have hnc : (env.invalidateVar k).provesKeyPresent m k = false :=
    filter_contains_false env _ (.mapHasKey m k) hp
  unfold unwrapTotalIndexArgGated unwrapTotalMapIndexValGated
  split
  · simp [factProvesTotal, hnc]
  · rfl

/-! ============================================================================
    PART 8: COMBINED S52 + S53 END-TO-END PIPELINE & MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- Outcome of lowering a `with` update whose RHS is an indexed expression
    (`root with { path = rhs }` where `rhs` passes through S53-gated unwrapping
    before S52 `applyWithBoxed`). -/
inductive CombinedWithResult where
  | updated   : Heap → Word → S1Type → CombinedWithResult
  | preserved : LowerVal → CombinedWithResult -- RHS remained tagged (unhandled failure)
  | fault     : CombinedWithResult            -- memory or type error
  deriving BEq

/-- Joint S52 + S53 lowering pipeline for `root with { path = rhs }`:
    1. Gate `rhs` through S53 `unwrapTotalIndexArgGated` against the target leaf slot type.
    2. If `rhs` unwrapped to a scalar word `w`, execute S52 `applyWithBoxed` with per-level
       1-field word-struct layout tracking.
    3. If `rhs` remained tagged (because totality was NOT proven by `BceFactEnv`),
       refuse to silently coerce `#outOfBounds`/`#notFound` to `0` and preserve the tagged value! -/
def lowerWithIndexedRhs (senv : StructEnv) (benv : BceFactEnv) (h : Heap)
    (rootWord : Word) (rootSn : String) (path : List String)
    (rhsOrigin : IndexOrigin) (rhsLv : LowerVal) (leafSlotTy : S1Type) :
    CombinedWithResult :=
  match unwrapTotalIndexArgGated benv rhsOrigin rhsLv leafSlotTy with
  | .lvScalar w _ =>
      match applyWithBoxed senv h rootWord rootSn path w with
      | some (h', nw, lty) => .updated h' nw lty
      | none               => .fault
  | .lvBoxed w _ =>
      match applyWithBoxed senv h rootWord rootSn path w with
      | some (h', nw, lty) => .updated h' nw lty
      | none               => .fault
  | .lvTagged tv =>
      .preserved (.lvTagged tv)

/-- **COMBINED S52 + S53 THEOREM 1 (Proven-Total RHS Updates Arbitrary-Depth Mixed Struct)**:
    When `benv` proves `arr[idx]` is in bounds (`0 ≤ idx < arr.len`), `root with { path = arr[idx] }`
    unwraps `arr[idx]` to `w` and updates `root` across arbitrary nested heap-boxed and
    1-field word-struct levels with zero memory corruption and exact semantic preservation! -/
theorem combined_proven_total_rhs_updates_struct
    (senv : StructEnv) (benv : BceFactEnv) (h : Heap)
    (rootWord w : Word) (rootSn arr idx : String) (path : List String)
    (v : SemVal)
    (hwf : h.WellFormed)
    (hpath : ValidStructPath senv rootSn path .tInt)
    (hroot : HasRepr senv h (.tStruct rootSn) rootWord v)
    (hib : benv.provesInBounds arr idx = true) :
    ∃ h' nw v',
      lowerWithIndexedRhs senv benv h rootWord rootSn path
        (.arrIndex arr idx) (.lvTagged (mkPayloadVal w tyIntOrOob)) .tInt =
        .updated h' nw .tInt ∧
      h'.WellFormed ∧
      HeapExtends h h' ∧
      SemPathUpdated senv rootSn path (.vInt w) v v' ∧
      HasRepr senv h' (.tStruct rootSn) nw v' := by
  have hunw : unwrapTotalIndexArgGated benv (.arrIndex arr idx)
      (.lvTagged (mkPayloadVal w tyIntOrOob)) .tInt = .lvScalar w .tInt :=
    proven_total_arr_index_unwraps benv arr idx w .tInt .tInt (by rfl) (by rfl) hib
  have ⟨h', nw, v', happ, hwf', hext, hsem, hrepr⟩ :=
    applyWithBoxed_sound_arbitrary_depth senv h rootWord w rootSn path .tInt v (.vInt w)
      hwf hpath hroot (.rInt w)
  refine ⟨h', nw, v', ?_, hwf', hext, hsem, hrepr⟩
  simp [lowerWithIndexedRhs, hunw, happ]

/-- **COMBINED S52 + S53 THEOREM 2 (Unhandled RHS Failure Never Corrupts Struct with `0`)**:
    When `rhs` is an unhandled `#outOfBounds` or `#notFound` failure under a sound `BceFactEnv`,
    `lowerWithIndexedRhs` NEVER unwraps it to `0` and NEVER writes `0` into any struct field —
    it preserves `.preserved (.lvTagged tv)` intact! -/
theorem combined_unhandled_rhs_never_writes_zero
    (senv : StructEnv) (benv : BceFactEnv) (st : RuntimeState) (h : Heap)
    (rootWord : Word) (rootSn : String) (path : List String)
    (rhsOrigin : IndexOrigin) (tv : TaggedVal) (leafSlotTy : S1Type)
    (hsound : FactEnvSound benv st)
    (hmatch : ValMatchesOrigin st rhsOrigin tv)
    (hfail : tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) :
    lowerWithIndexedRhs senv benv h rootWord rootSn path rhsOrigin (.lvTagged tv) leafSlotTy =
      .preserved (.lvTagged tv) := by
  unfold lowerWithIndexedRhs
  rw [gated_unwrap_preserves_oob_or_nf]
where
  gated_unwrap_preserves_oob_or_nf :
      unwrapTotalIndexArgGated benv rhsOrigin (.lvTagged tv) leafSlotTy = .lvTagged tv := by
    rcases hfail with hoob | hnf
    · exact gated_unwrap_preserves_oob benv st rhsOrigin tv leafSlotTy hsound hmatch hoob
    · exact gated_unwrap_preserves_notfound benv st rhsOrigin tv leafSlotTy hsound hmatch hnf

/-- **COMBINED S52 + S53 THEOREM 3 (Updated 1-Field Word-Struct Stored Safely in Container)**:
    Updating a 1-field word-struct at depth 1 and pushing it into an array preserves
    exact value representation without heap box allocation or silent failure collapse. -/
theorem combined_word_struct_with_then_push
    (senv : StructEnv) (benv : BceFactEnv) (h : Heap)
    (rootWord leafWord : Word) (rootSn fnm : String) (sl : StructLayout)
    (acc : RtArray)
    (henv : senv rootSn = some sl)
    (hw : isOneFieldWordStruct sl = true)
    (hfs : sl.fields = [(fnm, .tInt)]) :
    ∃ h' nw,
      applyWithBoxed senv h rootWord rootSn [fnm] leafWord = some (h', nw, .tInt) ∧
      h' = h ∧
      nw = leafWord ∧
      lowerArrPush benv .unproven acc (.lvScalar nw (.tStruct rootSn)) (.tStruct rootSn) =
        acc ++ [.lvScalar leafWord (.tStruct rootSn)] := by
  have hfind : findFieldPos sl fnm = some (0, .tInt) := by
    unfold findFieldPos; rw [hfs]; simp [findFieldPosAux]
  refine ⟨h, leafWord, ?_, rfl, rfl, ?_⟩
  · unfold applyWithBoxed walkWithBoxedPath
    simp [henv, hfind, hw, rebuildWithBoxedPath]
  · unfold lowerArrPush lowerSiteArgGated unwrapTotalIndexArgGated unwrapTotalMapIndexValGated
    simp

/-- **MASTER SOUNDNESS THEOREM (CLAUDE_AUDIT S52 + S53)**:
    Bundles the full zero-trust guarantees of S52 and S53:
    1. **S52 (Per-Level 1-Field Word-Struct `with` Soundness)**: For every well-formed heap,
       arbitrary-depth dotted path across any interleaving of heap-boxed and 1-field
       word-struct levels, `applyWithBoxed` succeeds with zero pointer dereference or
       `s1_box_set` corruption, preserves all untouched heap boxes, and yields an exact
       representation of the semantically updated struct.
    2. **S53 (Bounds-Fact Gated `unwrap_total_index_arg` Soundness)**: Across all 11
       Stage-1 call sites (for-loops, display map/set literals, array `push`/`set`, map
       `set`/`get`, set `insert`, and container `contains`), no unhandled `#outOfBounds`
       or `#notFound` failure can ever silently collapse to `0`, while observable semantics
       are strictly preserved for every proven-total and unproven value alike. -/
theorem master_s52_s53_soundness :
    (∀ (env : StructEnv) (h : Heap) (rootWord leafWord : Word)
       (rootSn : String) (path : List String) (leafTy : S1Type) (v newLeaf : SemVal),
       h.WellFormed →
       ValidStructPath env rootSn path leafTy →
       HasRepr env h (.tStruct rootSn) rootWord v →
       HasRepr env h leafTy leafWord newLeaf →
       ∃ h' nw v',
         applyWithBoxed env h rootWord rootSn path leafWord = some (h', nw, leafTy) ∧
         h'.WellFormed ∧
         HeapExtends h h' ∧
         SemPathUpdated env rootSn path newLeaf v v' ∧
         HasRepr env h' (.tStruct rootSn) nw v') ∧
    (∀ (site : UnwrapCallSite) (env : BceFactEnv) (st : RuntimeState) (origin : IndexOrigin)
       (tv : TaggedVal) (slotTy : S1Type) (isWm : Bool),
       FactEnvSound env st →
       ValMatchesOrigin st origin tv →
       (tv.tag = .tagOutOfBounds ∨ tv.tag = .tagNotFound) →
       lowerSiteArgGated site env origin (.lvTagged tv) slotTy isWm = .lvTagged tv ∧
       ∀ ty', lowerSiteArgGated site env origin (.lvTagged tv) slotTy isWm ≠ .lvScalar 0 ty') ∧
    (∀ (env : BceFactEnv) (st : RuntimeState) (origin : IndexOrigin)
       (lv : LowerVal) (slotTy : S1Type),
       FactEnvSound env st →
       (∀ tv, lv = .lvTagged tv → ValMatchesOrigin st origin tv) →
       observeLowerVal (unwrapTotalIndexArgGated env origin lv slotTy) = observeLowerVal lv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro env h rootWord leafWord rootSn path leafTy v newLeaf hwf hpath hroot hleaf
    exact applyWithBoxed_sound_arbitrary_depth env h rootWord leafWord rootSn path leafTy
      v newLeaf hwf hpath hroot hleaf
  · intro site env st origin tv slotTy isWm hsound hmatch hfail
    exact ⟨all_sites_preserve_unhandled_failure site env st origin tv slotTy isWm hsound hmatch hfail,
           all_sites_no_silent_zero site env st origin tv slotTy isWm hsound hmatch hfail⟩
  · intro env st origin lv slotTy hsound hmatch
    exact gated_unwrap_preserves_observable env st origin lv slotTy hsound hmatch

end ZedVerify.Stage1S52S53OneFieldWithUnwrapSound
