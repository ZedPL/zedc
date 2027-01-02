/-
  Wave 61 — Stage 1 S69 Loop Block-Record Representation Consistency &
  Fail-Closed `build_next_loop_vregs` Arity Soundness
  (`verify/lean/Stage1S69LoopRecordRepAritySound.lean`).

  NOTE ON SCOPE (CLAUDE_AUDIT L1):
  This file is a mechanized Lean 4.36 model proof of the compiler pass and
  representation invariant corresponding to `CLAUDE_AUDIT S69` (Loop
  Block-Record Representation Consistency & Fail-Closed `build_next_loop_vregs`
  Arity Soundness) in the Zed self-hosted Stage 1 lowering pipeline:
  - `zed/selfhost/stage1_driver/lower_frames.zed` (`AggVal`, `LowerVal`,
    `LoopBodyFrame`, `LowerSt`)
  - `zed/selfhost/stage1_driver/lower_util.zed` (`flatten_lower_val`,
    `unflatten_lower_val`, `assign_primed_var`, `lookup_loop_val`)
  - `zed/selfhost/stage1_driver/lower_box.zed` (`box_val_to_word_env`,
    `unbox_word_to_val`)
  - `zed/selfhost/stage1_driver/lower_loop_hist_f3.zed` (`norm_one_primed`,
    `normalize_loop_primed_shapes_f3`)
  - `zed/selfhost/stage1_driver/lower_loop_util.zed` (`build_next_loop_vregs`,
    `bind_loop_vals`, `emit_until_split`)
  - `zed/selfhost/stage1_driver/lower_loop_hist_exit.zed` (`wire_loop_exit_phis`)
  - `zed/selfhost/stage1_driver/lower_steps_loop.zed` (`open_loop_header`,
    `flatten_all_vals`, `step_loop_body_done`)
  - `zed/selfhost/stage1_driver/record_canon.zed` (`canon_record_slots`)

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: every theorem is constructively proved without
  unverified escape hatches and verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.

  Contents:
  1. Core types (`S1Type` with constructive `DecidableEq`), word-level slot
     representation classes (`SlotKind`), concrete runtime words (`RtWord`),
     heap, and SSA register file semantics.
  2. `AggVal`, `LowerVal`, `flattenLowerVal`, `unflattenLowerVal`,
     `flattenAllVals`, per-variable offset geometry (`varOffset`), and
     roundtrip / slice-isolation lemmas.
  3. Concrete lowering emission IR (`MiniOp`: `loadField`, `allocBox`,
     `stepAddOne`) and operational semantics (`execOp`, `execOps`) preserving
     heap & register well-typedness (`StateWellFormed`).
  4. S69 slot-order unboxing (`unboxBoxedToAggSlotOrder`), representation
     normalization (`normOnePrimedS69`, `assignPrimedVarS69`) covering
     `#record`, `#tuple`, and scalarized `#struct` in both `#agg <-> #boxed`
     directions, with semantic zero-pointer-leakage proof.
  5. Fail-closed `buildNextLoopVregsS69` enforcing exact per-variable slot-count
     equality (`flat.length == cnt`) and proving:
     - total back-edge arity equality (`nextVs.length = hdrVs.length`),
     - zero subsequent-variable shift (exact per-variable slice alignment),
     - exact unwritten carry-forward preservation,
     - fail-closed rejection on any arity mismatch,
     - zero heap-pointer leakage into scalar field slots across arbitrary
       loop iterations (inductive multi-iteration soundness).
  6. Pre-S69 vulnerable reference models (`normOnePrimedPreS69`,
     `buildNextLoopVregsPreS69`) and executable counterexample & refutation
     theorems proving all six S69 bug classes are ruled out.
-/

namespace ZedVerify.Stage1S69LoopRecordRepAritySound

/-! ## 1. Core Identifiers, `S1Type`, `SlotKind`, Runtime Words & Heap -/

abbrev VReg := Nat
abbrev HeapAddr := Nat
abbrev FieldName := String
abbrev VarName := String
abbrev StructName := String

/-- Static Stage 1 types mirroring `stage1_driver.s1_types.S1Type`. -/
inductive S1Type where
  | int
  | f64
  | bool
  | str
  | unit
  | any
  | array (elem : S1Type)
  | tuple (elems : List S1Type)
  | record (fieldNames : List FieldName) (fieldTypes : List S1Type)
  | structTy (name : StructName) (scalarized : Bool)
      (fieldNames : List FieldName) (fieldTypes : List S1Type)
  | taggedUnion (tagBits : Nat)

/- Constructive decidable equality for nested inductive `S1Type`. -/
mutual
  def S1Type.decEq : (a b : S1Type) → Decidable (a = b)
    | .int, .int => isTrue rfl
    | .f64, .f64 => isTrue rfl
    | .bool, .bool => isTrue rfl
    | .str, .str => isTrue rfl
    | .unit, .unit => isTrue rfl
    | .any, .any => isTrue rfl
    | .array e1, .array e2 =>
        match S1Type.decEq e1 e2 with
        | isTrue h  => isTrue (by rw [h])
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .tuple ts1, .tuple ts2 =>
        match S1Type.decEqList ts1 ts2 with
        | isTrue h  => isTrue (by rw [h])
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .record fn1 ft1, .record fn2 ft2 =>
        match _root_.decEq fn1 fn2, S1Type.decEqList ft1 ft2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h1, _ => isFalse (by intro heq; cases heq; exact h1 rfl)
        | _, isFalse h2 => isFalse (by intro heq; cases heq; exact h2 rfl)
    | .structTy n1 s1 fn1 ft1, .structTy n2 s2 fn2 ft2 =>
        match _root_.decEq n1 n2, _root_.decEq s1 s2, _root_.decEq fn1 fn2, S1Type.decEqList ft1 ft2 with
        | isTrue h1, isTrue h2, isTrue h3, isTrue h4 => isTrue (by rw [h1, h2, h3, h4])
        | isFalse h, _, _, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, isFalse h, _, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, isFalse h, _ => isFalse (by intro heq; cases heq; exact h rfl)
        | _, _, _, isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .taggedUnion t1, .taggedUnion t2 =>
        match _root_.decEq t1 t2 with
        | isTrue h  => isTrue (by rw [h])
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | .int, .f64 | .int, .bool | .int, .str | .int, .unit | .int, .any
    | .int, .array _ | .int, .tuple _ | .int, .record _ _ | .int, .structTy _ _ _ _ | .int, .taggedUnion _
    | .f64, .int | .f64, .bool | .f64, .str | .f64, .unit | .f64, .any
    | .f64, .array _ | .f64, .tuple _ | .f64, .record _ _ | .f64, .structTy _ _ _ _ | .f64, .taggedUnion _
    | .bool, .int | .bool, .f64 | .bool, .str | .bool, .unit | .bool, .any
    | .bool, .array _ | .bool, .tuple _ | .bool, .record _ _ | .bool, .structTy _ _ _ _ | .bool, .taggedUnion _
    | .str, .int | .str, .f64 | .str, .bool | .str, .unit | .str, .any
    | .str, .array _ | .str, .tuple _ | .str, .record _ _ | .str, .structTy _ _ _ _ | .str, .taggedUnion _
    | .unit, .int | .unit, .f64 | .unit, .bool | .unit, .str | .unit, .any
    | .unit, .array _ | .unit, .tuple _ | .unit, .record _ _ | .unit, .structTy _ _ _ _ | .unit, .taggedUnion _
    | .any, .int | .any, .f64 | .any, .bool | .any, .str | .any, .unit
    | .any, .array _ | .any, .tuple _ | .any, .record _ _ | .any, .structTy _ _ _ _ | .any, .taggedUnion _
    | .array _, .int | .array _, .f64 | .array _, .bool | .array _, .str | .array _, .unit | .array _, .any
    | .array _, .tuple _ | .array _, .record _ _ | .array _, .structTy _ _ _ _ | .array _, .taggedUnion _
    | .tuple _, .int | .tuple _, .f64 | .tuple _, .bool | .tuple _, .str | .tuple _, .unit | .tuple _, .any
    | .tuple _, .array _ | .tuple _, .record _ _ | .tuple _, .structTy _ _ _ _ | .tuple _, .taggedUnion _
    | .record _ _, .int | .record _ _, .f64 | .record _ _, .bool | .record _ _, .str | .record _ _, .unit | .record _ _, .any
    | .record _ _, .array _ | .record _ _, .tuple _ | .record _ _, .structTy _ _ _ _ | .record _ _, .taggedUnion _
    | .structTy _ _ _ _, .int | .structTy _ _ _ _, .f64 | .structTy _ _ _ _, .bool | .structTy _ _ _ _, .str | .structTy _ _ _ _, .unit | .structTy _ _ _ _, .any
    | .structTy _ _ _ _, .array _ | .structTy _ _ _ _, .tuple _ | .structTy _ _ _ _, .record _ _ | .structTy _ _ _ _, .taggedUnion _
    | .taggedUnion _, .int | .taggedUnion _, .f64 | .taggedUnion _, .bool | .taggedUnion _, .str | .taggedUnion _, .unit | .taggedUnion _, .any
    | .taggedUnion _, .array _ | .taggedUnion _, .tuple _ | .taggedUnion _, .record _ _ | .taggedUnion _, .structTy _ _ _ _ =>
        isFalse (by intro h; cases h)

  def S1Type.decEqList : (xs ys : List S1Type) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        match S1Type.decEq x y, S1Type.decEqList xs ys with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h1, _ => isFalse (by intro h; cases h; exact h1 rfl)
        | _, isFalse h2 => isFalse (by intro h; cases h; exact h2 rfl)
end

instance : DecidableEq S1Type := S1Type.decEq

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error e1, .error e2 =>
      match _root_.decEq e1 e2 with
      | isTrue h  => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .ok a1, .ok a2 =>
      match _root_.decEq a1 a2 with
      | isTrue h  => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-- Word-level SSA slot representation class. -/
inductive SlotKind where
  | scalarInt
  | scalarF64
  | heapPtr (ty : S1Type)
  | tagWord
  | payloadWord
  deriving DecidableEq

/-- Maps a 1-word `S1Type` to its SSA slot representation class. -/
def slotKindOfType : S1Type → SlotKind
  | .int            => .scalarInt
  | .bool           => .scalarInt
  | .unit           => .scalarInt
  | .f64            => .scalarF64
  | ty              => .heapPtr ty

/-- True iff a `SlotKind` represents an unboxed scalar word (`int`/`bool`/`unit`/`f64`). -/
def SlotKind.isScalar : SlotKind → Bool
  | .scalarInt => true
  | .scalarF64 => true
  | _          => false

/-- True iff a `SlotKind` represents a 1-word heap pointer. -/
def SlotKind.isHeapPtr : SlotKind → Bool
  | .heapPtr _ => true
  | _          => false

theorem slotKind_heapPtr_not_scalar (k : SlotKind) (h : k.isHeapPtr = true) :
    k.isScalar = false := by
  cases k <;> simp [SlotKind.isHeapPtr, SlotKind.isScalar] at h ⊢

theorem slotKind_scalar_not_heapPtr (k : SlotKind) (h : k.isScalar = true) :
    k.isHeapPtr = false := by
  cases k <;> simp [SlotKind.isHeapPtr, SlotKind.isScalar] at h ⊢

/-- Concrete 64-bit runtime word stored in an SSA vreg or heap object slot. -/
inductive RtWord where
  | wInt (n : Int)
  | wF64 (bits : Nat)
  | wPtr (addr : HeapAddr) (ty : S1Type)
  | wTag (tag : Nat)
  | wPayload (bits : Nat)
  deriving DecidableEq

/-- True iff a concrete runtime word is a heap pointer. -/
def RtWord.isHeapPtr : RtWord → Bool
  | .wPtr _ _ => true
  | _         => false

/-- True iff a concrete runtime word is an unboxed scalar (`wInt` or `wF64`). -/
def RtWord.isScalar : RtWord → Bool
  | .wInt _ => true
  | .wF64 _ => true
  | _       => false

/-- Semantic typing judgment relating a runtime word to its expected `SlotKind`. -/
def RtWord.matchesKind : RtWord → SlotKind → Prop
  | .wInt _,      .scalarInt   => True
  | .wF64 _,      .scalarF64   => True
  | .wPtr _ ty₁,  .heapPtr ty₂ => ty₁ = ty₂
  | .wTag _,      .tagWord     => True
  | .wPayload _,  .payloadWord => True
  | _,            _            => False

/-- A heap pointer word can never satisfy a scalar slot kind. -/
theorem rtWord_heapPtr_never_matches_scalar (addr : HeapAddr) (ty : S1Type)
    (k : SlotKind) (hk : k.isScalar = true) :
    ¬ (RtWord.wPtr addr ty).matchesKind k := by
  cases k <;> simp [SlotKind.isScalar, RtWord.matchesKind] at hk ⊢

/-- Any runtime word matching a scalar slot kind is never a heap pointer. -/
theorem rtWord_matches_scalar_not_heapPtr (w : RtWord) (k : SlotKind)
    (hk : k.isScalar = true) (hm : w.matchesKind k) :
    w.isHeapPtr = false := by
  cases w <;> cases k <;> simp [SlotKind.isScalar, RtWord.matchesKind, RtWord.isHeapPtr] at hk hm ⊢

/-- Any runtime word matching a scalar slot kind is guaranteed to be a scalar. -/
theorem rtWord_matches_scalar_is_scalar (w : RtWord) (k : SlotKind)
    (hk : k.isScalar = true) (hm : w.matchesKind k) :
    w.isScalar = true := by
  cases w <;> cases k <;> simp [SlotKind.isScalar, RtWord.matchesKind, RtWord.isScalar] at hk hm ⊢

/-- Any runtime word matching a heap-pointer slot kind is a heap pointer of that exact type. -/
theorem rtWord_matches_heapPtr_eq (w : RtWord) (ty : S1Type)
    (hm : w.matchesKind (.heapPtr ty)) :
    ∃ addr, w = .wPtr addr ty := by
  cases w with
  | wPtr addr ty' =>
      simp [RtWord.matchesKind] at hm
      exact ⟨addr, by rw [hm]⟩
  | wInt _ => simp [RtWord.matchesKind] at hm
  | wF64 _ => simp [RtWord.matchesKind] at hm
  | wTag _ => simp [RtWord.matchesKind] at hm
  | wPayload _ => simp [RtWord.matchesKind] at hm

/-- Concrete heap object payload: type tag plus ordered 64-bit word slots. -/
structure HeapObj where
  ty    : S1Type
  words : List RtWord
  deriving DecidableEq

/-- Concrete heap as a functional map indexed by `HeapAddr`. -/
structure Heap where
  nextAddr : HeapAddr
  objs     : HeapAddr → Option HeapObj

/-- Allocates a fresh heap object at `h.nextAddr`. -/
def Heap.alloc (h : Heap) (ty : S1Type) (words : List RtWord) : Heap × HeapAddr :=
  let addr := h.nextAddr
  let h' : Heap := {
    nextAddr := addr + 1
    objs := fun a => if a = addr then some ⟨ty, words⟩ else h.objs a
  }
  (h', addr)

/-- Concrete SSA virtual register file. -/
abbrev RegFile := VReg → Option RtWord

def RegFile.set (rf : RegFile) (v : VReg) (w : RtWord) : RegFile :=
  fun r => if r = v then some w else rf r

theorem regFile_set_self (rf : RegFile) (v : VReg) (w : RtWord) :
    (rf.set v w) v = some w := by
  simp [RegFile.set]

theorem regFile_set_other (rf : RegFile) (v r : VReg) (w : RtWord) (h : r ≠ v) :
    (rf.set v w) r = rf r := by
  simp [RegFile.set, h]

/-- Expected slot types of a heap-allocated aggregate (`#record`, `#tuple`, `#struct`). -/
def heapFieldTypesOf : S1Type → Option (List S1Type)
  | .record _ fts         => some fts
  | .tuple ts             => some ts
  | .structTy _ _ _ fts   => some fts
  | _                     => none

/-- Heap well-formedness: every allocated address `< nextAddr` has a valid
    object whose word slots match the declared field types of its `S1Type`,
    and any nested heap pointer stored inside a heap object points to a live
    heap object of the matching type. -/
structure HeapWellFormed (h : Heap) : Prop where
  fresh_none : ∀ a, h.nextAddr ≤ a → h.objs a = none
  obj_typed  : ∀ a obj fts,
    h.objs a = some obj →
    heapFieldTypesOf obj.ty = some fts →
    obj.words.length = fts.length ∧
    ∀ i (hi : i < fts.length),
      ∃ w, obj.words[i]? = some w ∧ w.matchesKind (slotKindOfType fts[i])
  nested_ptr_valid : ∀ a obj a' ty',
    h.objs a = some obj →
    (.wPtr a' ty') ∈ obj.words →
    ∃ obj', h.objs a' = some obj' ∧ obj'.ty = ty'

/-- Register-file well-typedness relative to an SSA type environment `vregTy`
    and a well-formed heap `h`. Every heap pointer in `rf` points to a live
    heap object of the matching `S1Type`. -/
structure StateWellFormed (h : Heap) (rf : RegFile) (vregTy : VReg → Option SlotKind)
    (nextVReg : VReg) : Prop where
  heap_wf     : HeapWellFormed h
  vreg_fresh  : ∀ v, nextVReg ≤ v → vregTy v = none
  reg_typed   : ∀ v k, vregTy v = some k →
    ∃ w, rf v = some w ∧ w.matchesKind k
  ptr_valid   : ∀ v addr ty, rf v = some (.wPtr addr ty) →
    ∃ obj, h.objs addr = some obj ∧ obj.ty = ty

/-! ## 2. `AggVal`, `LowerVal`, Flattening, Unflattening & Offset Geometry -/

/-- Scalarized aggregate value mirroring `stage1_driver.lower_frames.AggVal`. -/
structure AggVal where
  slotNames : List FieldName
  slots     : List VReg
  slotTypes : List S1Type
  ty        : S1Type
  deriving DecidableEq

/-- Lowered SSA value mirroring `stage1_driver.lower_frames.LowerVal`. -/
inductive LowerVal where
  | val    (v : VReg) (ty : S1Type)
  | tagged (tv : VReg) (pv : VReg) (ty : S1Type)
  | agg    (ag : AggVal)
  | boxed  (ptr : VReg) (ty : S1Type)
  | arr    (ptr : VReg) (elemTy : S1Type)
  | void
  | term
  deriving DecidableEq

/-- Exact mirror of `lower_util.zed:flatten_lower_val`. -/
def flattenLowerVal : LowerVal → List VReg
  | .val v _        => [v]
  | .tagged tv pv _ => [tv, pv]
  | .agg ag         => ag.slots
  | .boxed ptr _    => [ptr]
  | .arr ptr _      => [ptr]
  | .void           => []
  | .term           => []

/-- Exact per-slot `SlotKind` signature corresponding to `flattenLowerVal`. -/
def flattenSlotKinds : LowerVal → List SlotKind
  | .val _ ty       => [slotKindOfType ty]
  | .tagged _ _ _   => [.tagWord, .payloadWord]
  | .agg ag         => ag.slotTypes.map slotKindOfType
  | .boxed _ ty     => [.heapPtr ty]
  | .arr _ ety      => [.heapPtr (.array ety)]
  | .void           => []
  | .term           => []

/-- Structural well-formedness of an `AggVal`: parallel arrays agree in length
    and match the underlying aggregate `S1Type` when it is `#record`, `#tuple`,
    or scalarized `#struct`. -/
def AggWellFormed (ag : AggVal) : Prop :=
  ag.slots.length = ag.slotTypes.length ∧
  ag.slotNames.length = ag.slotTypes.length ∧
  match ag.ty with
  | .record fns fts          => ag.slotNames = fns ∧ ag.slotTypes = fts
  | .tuple ts                => ag.slotTypes = ts
  | .structTy _ true fns fts => ag.slotNames = fns ∧ ag.slotTypes = fts
  | _                        => True

/-- Structural well-formedness of a `LowerVal`. -/
def LowerValWellFormed : LowerVal → Prop
  | .agg ag => AggWellFormed ag
  | _       => True

/-- Every well-formed `LowerVal` flattens to the exact length of its `SlotKind` list. -/
theorem flattenLowerVal_length_eq_kinds (lv : LowerVal) (hwf : LowerValWellFormed lv) :
    (flattenLowerVal lv).length = (flattenSlotKinds lv).length := by
  cases lv with
  | val _ _ => rfl
  | tagged _ _ _ => rfl
  | agg ag =>
      simp only [flattenLowerVal, flattenSlotKinds, List.length_map]
      exact hwf.1
  | boxed _ _ => rfl
  | arr _ _ => rfl
  | void => rfl
  | term => rfl

/-- Safe slice helper `(xs.drop off).take n`. -/
def sliceList {α : Type} (xs : List α) (off n : Nat) : List α :=
  (xs.drop off).take n

theorem sliceList_length {α : Type} (xs : List α) (off n : Nat)
    (h : off + n ≤ xs.length) :
    (sliceList xs off n).length = n := by
  simp only [sliceList, List.length_take, List.length_drop]
  omega

/-- Exact mirror of `lower_util.zed:unflatten_lower_val`. -/
def unflattenLowerVal (tmpl : LowerVal) (vregs : List VReg) (off : Nat) : LowerVal × Nat :=
  match tmpl with
  | .val _ ty =>
      (.val ((vregs.drop off).headD 0) ty, off + 1)
  | .tagged _ _ ty =>
      (.tagged ((vregs.drop off).headD 0) ((vregs.drop (off + 1)).headD 0) ty, off + 2)
  | .arr _ ety =>
      (.arr ((vregs.drop off).headD 0) ety, off + 1)
  | .boxed _ ty =>
      (.boxed ((vregs.drop off).headD 0) ty, off + 1)
  | .agg ag =>
      let n := ag.slots.length
      let rebuilt := sliceList vregs off n
      (.agg { ag with slots := rebuilt }, off + n)
  | .void => (.void, off)
  | .term => (.term, off)

/-- `unflattenLowerVal` always advances `off` by `(flattenLowerVal tmpl).length`. -/
theorem unflattenLowerVal_offset (tmpl : LowerVal) (vregs : List VReg) (off : Nat) :
    (unflattenLowerVal tmpl vregs off).2 = off + (flattenLowerVal tmpl).length := by
  cases tmpl <;> simp [unflattenLowerVal, flattenLowerVal]

/-- `unflattenLowerVal` preserves the `flattenSlotKinds` signature of `tmpl`. -/
theorem unflattenLowerVal_preserves_slotKinds (tmpl : LowerVal) (vregs : List VReg) (off : Nat) :
    flattenSlotKinds (unflattenLowerVal tmpl vregs off).1 = flattenSlotKinds tmpl := by
  cases tmpl <;> simp [unflattenLowerVal, flattenSlotKinds]

/-- `unflattenLowerVal` preserves `LowerValWellFormed` when enough vregs remain. -/
theorem unflattenLowerVal_preserves_wf (tmpl : LowerVal) (vregs : List VReg) (off : Nat)
    (hwf : LowerValWellFormed tmpl)
    (hlen : off + (flattenLowerVal tmpl).length ≤ vregs.length) :
    LowerValWellFormed (unflattenLowerVal tmpl vregs off).1 := by
  cases tmpl with
  | agg ag =>
      simp only [unflattenLowerVal, LowerValWellFormed, AggWellFormed] at hwf ⊢
      simp only [flattenLowerVal] at hlen
      refine ⟨?_, hwf.2.1, hwf.2.2⟩
      rw [sliceList_length vregs off ag.slots.length hlen]
      exact hwf.1
  | val _ _ | tagged _ _ _ | boxed _ _ | arr _ _ | void | term =>
      trivial

private theorem headD_eq_take_one (xs : List VReg) (h : 1 ≤ xs.length) :
    [xs.headD 0] = xs.take 1 := by
  cases xs with
  | nil => simp at h
  | cons a rest => rfl

private theorem headD_pair_eq_take_two (xs : List VReg) (h : 2 ≤ xs.length) :
    [xs.headD 0, (xs.drop 1).headD 0] = xs.take 2 := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
      cases rest with
      | nil => simp at h
      | cons b rest' => rfl

/-- Flattening an unflattened `LowerVal` recovers the exact slice of `vregs`. -/
theorem flatten_unflatten_roundtrip (tmpl : LowerVal) (vregs : List VReg) (off : Nat)
    (hlen : off + (flattenLowerVal tmpl).length ≤ vregs.length) :
    flattenLowerVal (unflattenLowerVal tmpl vregs off).1 =
      sliceList vregs off (flattenLowerVal tmpl).length := by
  cases tmpl with
  | val _ _ =>
      simp only [unflattenLowerVal, flattenLowerVal, sliceList, List.length_singleton] at hlen ⊢
      exact headD_eq_take_one (vregs.drop off) (by simp; omega)
  | tagged _ _ _ =>
      simp only [unflattenLowerVal, flattenLowerVal, sliceList, List.length_cons,
        List.length_nil] at hlen ⊢
      have hdrop : vregs.drop (off + 1) = (vregs.drop off).drop 1 := by
        rw [List.drop_drop, Nat.add_comm]
      rw [hdrop]
      exact headD_pair_eq_take_two (vregs.drop off) (by simp; omega)
  | agg ag =>
      simp [unflattenLowerVal, flattenLowerVal]
  | boxed _ _ =>
      simp only [unflattenLowerVal, flattenLowerVal, sliceList, List.length_singleton] at hlen ⊢
      exact headD_eq_take_one (vregs.drop off) (by simp; omega)
  | arr _ _ =>
      simp only [unflattenLowerVal, flattenLowerVal, sliceList, List.length_singleton] at hlen ⊢
      exact headD_eq_take_one (vregs.drop off) (by simp; omega)
  | void =>
      simp [unflattenLowerVal, flattenLowerVal, sliceList]
  | term =>
      simp [unflattenLowerVal, flattenLowerVal, sliceList]

/-- Flattens a list of loop variable shapes into a single flat vreg list
    (mirroring `lower_steps_loop.zed:flatten_all_vals`). -/
def flattenAllVals (shapes : List LowerVal) : List VReg :=
  shapes.flatMap flattenLowerVal

/-- Flattens a list of loop variable shapes into their per-slot `SlotKind` list. -/
def flattenAllSlotKinds (shapes : List LowerVal) : List SlotKind :=
  shapes.flatMap flattenSlotKinds

theorem flattenAllVals_cons (sh : LowerVal) (rest : List LowerVal) :
    flattenAllVals (sh :: rest) = flattenLowerVal sh ++ flattenAllVals rest := rfl

theorem flattenAllSlotKinds_cons (sh : LowerVal) (rest : List LowerVal) :
    flattenAllSlotKinds (sh :: rest) = flattenSlotKinds sh ++ flattenAllSlotKinds rest := rfl

theorem flattenAllVals_length_eq_kinds (shapes : List LowerVal)
    (hwf : ∀ sh ∈ shapes, LowerValWellFormed sh) :
    (flattenAllVals shapes).length = (flattenAllSlotKinds shapes).length := by
  induction shapes with
  | nil => rfl
  | cons sh rest ih =>
      rw [flattenAllVals_cons, flattenAllSlotKinds_cons, List.length_append, List.length_append]
      rw [flattenLowerVal_length_eq_kinds sh (hwf sh (List.Mem.head _))]
      rw [ih (fun s hs => hwf s (List.Mem.tail _ hs))]

/-- Starting flat-slot offset of loop variable `k` in `hdr_vs`. -/
def varOffset (shapes : List LowerVal) (k : Nat) : Nat :=
  (flattenAllVals (shapes.take k)).length

theorem varOffset_zero (shapes : List LowerVal) :
    varOffset shapes 0 = 0 := rfl

theorem varOffset_succ (sh : LowerVal) (rest : List LowerVal) (k : Nat) :
    varOffset (sh :: rest) (k + 1) = (flattenLowerVal sh).length + varOffset rest k := by
  simp [varOffset, flattenAllVals]

theorem varOffset_add_le_total (shapes : List LowerVal) (k : Nat) (hk : k < shapes.length) :
    varOffset shapes k + (flattenLowerVal shapes[k]).length ≤ (flattenAllVals shapes).length := by
  induction shapes generalizing k with
  | nil => simp at hk
  | cons sh rest ih =>
      cases k with
      | zero =>
          simp only [varOffset_zero, Nat.zero_add, List.getElem_cons_zero,
            flattenAllVals_cons, List.length_append]
          exact Nat.le_add_right _ _
      | succ k' =>
          simp only [varOffset_succ, List.getElem_cons_succ,
            flattenAllVals_cons, List.length_append]
          have h := ih k' (Nat.lt_of_succ_lt_succ hk)
          omega

theorem sliceList_append_left {α : Type} (xs ys : List α) :
    sliceList (xs ++ ys) 0 xs.length = xs := by
  simp [sliceList]

theorem drop_append_add {α : Type} (xs ys : List α) (off : Nat) :
    (xs ++ ys).drop (xs.length + off) = ys.drop off := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.cons_append, List.length_cons, Nat.succ_add, List.drop_succ_cons]
      exact ih

theorem sliceList_append_right {α : Type} (xs ys : List α) (off n : Nat) :
    sliceList (xs ++ ys) (xs.length + off) n = sliceList ys off n := by
  simp only [sliceList, drop_append_add]

/-- Exact slice theorem: in `flattenAllVals shapes`, variable `k` occupies the
    exact slice `[varOffset shapes k .. varOffset shapes k + len(k))`. -/
theorem flattenAllVals_slice_at (shapes : List LowerVal) (k : Nat)
    (hk : k < shapes.length) :
    sliceList (flattenAllVals shapes) (varOffset shapes k)
      (flattenLowerVal shapes[k]).length = flattenLowerVal shapes[k] := by
  induction shapes generalizing k with
  | nil => simp at hk
  | cons sh rest ih =>
      cases k with
      | zero =>
          simp only [varOffset_zero, flattenAllVals_cons, List.getElem_cons_zero]
          exact sliceList_append_left (flattenLowerVal sh) (flattenAllVals rest)
      | succ k' =>
          simp only [varOffset_succ, flattenAllVals_cons, List.getElem_cons_succ]
          rw [sliceList_append_right]
          exact ih k' (Nat.lt_of_succ_lt_succ hk)

/-! ## 3. Concrete Lowering IR (`MiniOp`) & Operational Semantics -/

/-- Minimal lowering instructions emitted during loop-record unboxing, boxing,
    and counted step increment. -/
inductive MiniOp where
  | loadField  (dst : VReg) (ptr : VReg) (slotIdx : Nat) (ty : S1Type)
  | allocBox   (dst : VReg) (slots : List VReg) (ty : S1Type)
  | stepAddOne (dst : VReg) (src : VReg)
  deriving DecidableEq

/-- Lowering emission state tracking fresh vreg allocation, emitted ops, and
    static `SlotKind` typing of every allocated SSA vreg. -/
structure EmitSt where
  nextVReg : VReg
  ops      : List MiniOp
  vregTy   : VReg → Option SlotKind

/-- Allocates one fresh SSA vreg with static `SlotKind` `k` and appends `op`. -/
def EmitSt.emit (em : EmitSt) (k : SlotKind) (mkOp : VReg → MiniOp) : EmitSt × VReg :=
  let v := em.nextVReg
  let em' : EmitSt := {
    nextVReg := v + 1
    ops      := em.ops ++ [mkOp v]
    vregTy   := fun r => if r = v then some k else em.vregTy r
  }
  (em', v)

/-- Reads a list of vregs from `rf`, failing if any vreg is undefined. -/
def readVRegs (rf : RegFile) : List VReg → Option (List RtWord)
  | []      => some []
  | v :: vs =>
      match rf v, readVRegs rf vs with
      | some w, some ws => some (w :: ws)
      | _,      _       => none

theorem readVRegs_length (rf : RegFile) (vs : List VReg) (ws : List RtWord)
    (h : readVRegs rf vs = some ws) :
    ws.length = vs.length := by
  induction vs generalizing ws with
  | nil =>
      simp [readVRegs] at h
      subst h
      rfl
  | cons v rest ih =>
      simp only [readVRegs] at h
      cases hrv : rf v with
      | none => simp [hrv] at h
      | some w =>
          cases hrest : readVRegs rf rest with
          | none => simp [hrv, hrest] at h
          | some ws' =>
              simp [hrv, hrest] at h
              subst h
              simp [ih ws' hrest]

theorem readVRegs_mem (rf : RegFile) (vs : List VReg) (ws : List RtWord)
    (h : readVRegs rf vs = some ws) (w : RtWord) (hw : w ∈ ws) :
    ∃ v ∈ vs, rf v = some w := by
  induction vs generalizing ws with
  | nil =>
      simp [readVRegs] at h
      subst h
      cases hw
  | cons v rest ih =>
      simp only [readVRegs] at h
      cases hrv : rf v with
      | none => simp [hrv] at h
      | some w0 =>
          cases hrest : readVRegs rf rest with
          | none => simp [hrv, hrest] at h
          | some ws' =>
              simp [hrv, hrest] at h
              subst h
              cases hw with
              | head => exact ⟨v, List.Mem.head _, hrv⟩
              | tail _ hw' =>
                  obtain ⟨v', hv', hrfv'⟩ := ih ws' hrest hw'
                  exact ⟨v', List.Mem.tail _ hv', hrfv'⟩

/-- Operational semantics of one `MiniOp`. -/
def execOp (h : Heap) (rf : RegFile) : MiniOp → Option (Heap × RegFile)
  | .loadField dst ptr slotIdx _ty =>
      match rf ptr with
      | some (.wPtr addr _) =>
          match h.objs addr with
          | some obj =>
              match obj.words[slotIdx]? with
              | some w => some (h, rf.set dst w)
              | none   => none
          | none => none
      | _ => none
  | .allocBox dst slots ty =>
      match readVRegs rf slots with
      | some ws =>
          let (h', addr) := h.alloc ty ws
          some (h', rf.set dst (.wPtr addr ty))
      | none => none
  | .stepAddOne dst src =>
      match rf src with
      | some (.wInt n) => some (h, rf.set dst (.wInt (n + 1)))
      | _              => none

/-- Executes a list of `MiniOp`s in order. -/
def execOps (h : Heap) (rf : RegFile) : List MiniOp → Option (Heap × RegFile)
  | [] => some (h, rf)
  | op :: rest =>
      match execOp h rf op with
      | some (h', rf') => execOps h' rf' rest
      | none           => none

theorem execOps_append (h : Heap) (rf : RegFile) (ops₁ ops₂ : List MiniOp)
    (h₁ : Heap) (rf₁ : RegFile)
    (h1 : execOps h rf ops₁ = some (h₁, rf₁)) :
    execOps h rf (ops₁ ++ ops₂) = execOps h₁ rf₁ ops₂ := by
  induction ops₁ generalizing h rf with
  | nil =>
      simp [execOps] at h1
      rcases h1 with ⟨rfl, rfl⟩
      rfl
  | cons op rest ih =>
      simp only [List.cons_append, execOps] at h1 ⊢
      cases hop : execOp h rf op with
      | none => simp [hop] at h1
      | some st =>
          simp only [hop] at h1 ⊢
          exact ih st.1 st.2 h1

/-- Helper: element retrieved by `xs[i]? = some w` is a member of `xs`. -/
private theorem mem_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {w : α}
    (h : xs[i]? = some w) : w ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a rest ih =>
      cases i with
      | zero =>
          simp at h
          subst h
          exact List.Mem.head _
      | succ i' =>
          simp at h
          exact List.Mem.tail _ (ih h)

/-- Soundness of `loadField`: loading slot `slotIdx` from a well-typed heap
    pointer `ptr` of type `pty` (whose `slotIdx`-th field has type `fts[slotIdx]`)
    always succeeds, writes the exact stored word `obj.words[slotIdx]`,
    and preserves `StateWellFormed`. -/
theorem execOp_loadField_sound
    (h : Heap) (rf : RegFile) (vregTy : VReg → Option SlotKind) (nextVReg : VReg)
    (hwf : StateWellFormed h rf vregTy nextVReg)
    (ptr : VReg) (pty : S1Type) (fts : List S1Type) (slotIdx : Nat)
    (hptr : vregTy ptr = some (.heapPtr pty))
    (hfts : heapFieldTypesOf pty = some fts)
    (hidx : slotIdx < fts.length) :
    ∃ w,
      execOp h rf (.loadField nextVReg ptr slotIdx fts[slotIdx]) =
        some (h, rf.set nextVReg w) ∧
      w.matchesKind (slotKindOfType fts[slotIdx]) ∧
      StateWellFormed h (rf.set nextVReg w)
        (fun r => if r = nextVReg then some (slotKindOfType fts[slotIdx]) else vregTy r)
        (nextVReg + 1) := by
  obtain ⟨wptr, hrf_ptr, hm_ptr⟩ := hwf.reg_typed ptr (.heapPtr pty) hptr
  obtain ⟨addr, rfl⟩ := rtWord_matches_heapPtr_eq wptr pty hm_ptr
  obtain ⟨obj, hobj, hobj_ty⟩ := hwf.ptr_valid ptr addr pty hrf_ptr
  have hobj_fts : heapFieldTypesOf obj.ty = some fts := by rw [hobj_ty]; exact hfts
  obtain ⟨_hlen, hslot⟩ := hwf.heap_wf.obj_typed addr obj fts hobj hobj_fts
  obtain ⟨w, hw_get, hw_match⟩ := hslot slotIdx hidx
  refine ⟨w, ?_, hw_match, ?_⟩
  · simp [execOp, hrf_ptr, hobj, hw_get]
  · constructor
    · exact hwf.heap_wf
    · intro v hv
      have hne : v ≠ nextVReg := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv)
      simp only [hne, ite_false]
      exact hwf.vreg_fresh v (Nat.le_trans (Nat.le_succ _) hv)
    · intro v k hvk
      by_cases hveq : v = nextVReg
      · subst hveq
        simp only [ite_true, Option.some.injEq] at hvk
        subst hvk
        exact ⟨w, regFile_set_self rf v w, hw_match⟩
      · simp only [hveq, ite_false] at hvk
        obtain ⟨wv, hrfv, hmv⟩ := hwf.reg_typed v k hvk
        exact ⟨wv, by rw [regFile_set_other rf nextVReg v w hveq]; exact hrfv, hmv⟩
    · intro v a' ty' hrfv
      by_cases hveq : v = nextVReg
      · subst hveq
        rw [regFile_set_self] at hrfv
        injection hrfv with hw_eq
        subst hw_eq
        exact hwf.heap_wf.nested_ptr_valid addr obj a' ty' hobj (mem_of_getElem?_eq_some hw_get)
      · rw [regFile_set_other rf nextVReg v w hveq] at hrfv
        exact hwf.ptr_valid v a' ty' hrfv

/-- Soundness of `allocBox`: boxing a list of well-typed scalar/pointer slots
    matching `fts` into a heap object of type `ty` always succeeds and preserves
    `StateWellFormed`. -/
theorem execOp_allocBox_sound
    (h : Heap) (rf : RegFile) (vregTy : VReg → Option SlotKind) (nextVReg : VReg)
    (hwf : StateWellFormed h rf vregTy nextVReg)
    (slots : List VReg) (ty : S1Type) (fts : List S1Type)
    (hfts : heapFieldTypesOf ty = some fts)
    (hlen : slots.length = fts.length)
    (htyped : ∀ i (hi : i < slots.length) (hf : i < fts.length),
      vregTy slots[i] = some (slotKindOfType fts[i])) :
    ∃ ws,
      readVRegs rf slots = some ws ∧
      let (h', addr) := h.alloc ty ws
      execOp h rf (.allocBox nextVReg slots ty) =
        some (h', rf.set nextVReg (.wPtr addr ty)) ∧
      StateWellFormed h' (rf.set nextVReg (.wPtr addr ty))
        (fun r => if r = nextVReg then some (.heapPtr ty) else vregTy r)
        (nextVReg + 1) := by
  have hread : ∀ (ss : List VReg) (ts : List S1Type),
      ss.length = ts.length →
      (∀ i (hi : i < ss.length) (hf : i < ts.length), vregTy ss[i] = some (slotKindOfType ts[i])) →
      ∃ ws, readVRegs rf ss = some ws ∧ ws.length = ts.length ∧
        ∀ i (hi : i < ts.length),
          ∃ w, ws[i]? = some w ∧ w.matchesKind (slotKindOfType ts[i]) := by
    intro ss
    induction ss with
    | nil =>
        intro ts hlen' _
        cases ts with
        | nil => exact ⟨[], rfl, rfl, fun i hi => by simp at hi⟩
        | cons _ _ => simp at hlen'
    | cons s rest ih =>
        intro ts hlen' ht'
        cases ts with
        | nil => simp at hlen'
        | cons t trest =>
            have h0 : vregTy s = some (slotKindOfType t) := ht' 0 (by simp) (by simp)
            obtain ⟨w0, hrf0, hm0⟩ := hwf.reg_typed s (slotKindOfType t) h0
            have hrest_ty : ∀ i (hi : i < rest.length) (hf : i < trest.length),
                vregTy rest[i] = some (slotKindOfType trest[i]) := by
              intro i hi hf
              exact ht' (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hf)
            obtain ⟨ws', hread', hlen_ws', hslot'⟩ :=
              ih trest (by simp at hlen'; exact hlen') hrest_ty
            refine ⟨w0 :: ws', ?_, by simp [hlen_ws'], ?_⟩
            · simp [readVRegs, hrf0, hread']
            · intro i hi
              cases i with
              | zero => exact ⟨w0, rfl, hm0⟩
              | succ i' =>
                  simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
                  exact hslot' i' (Nat.lt_of_succ_lt_succ hi)
  obtain ⟨ws, hread_ws, hws_len, hws_typed⟩ := hread slots fts hlen htyped
  refine ⟨ws, hread_ws, ?_, ?_⟩
  · simp [execOp, hread_ws, Heap.alloc]
  · constructor
    · constructor
      · intro a ha
        have hne : a ≠ h.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ha)
        simp only [hne, ite_false]
        exact hwf.heap_wf.fresh_none a (Nat.le_trans (Nat.le_succ _) ha)
      · intro a obj fts' hobj hfts'
        by_cases ha : a = h.nextAddr
        · subst ha
          simp only [ite_true, Option.some.injEq] at hobj
          subst hobj
          simp only [hfts, Option.some.injEq] at hfts'
          subst hfts'
          exact ⟨hws_len, hws_typed⟩
        · simp only [ha, ite_false] at hobj
          exact hwf.heap_wf.obj_typed a obj fts' hobj hfts'
      · intro a obj a' ty' hobj hmem
        by_cases ha : a = h.nextAddr
        · subst ha
          simp only [ite_true, Option.some.injEq] at hobj
          subst hobj
          obtain ⟨v, _hv_mem, hrfv⟩ := readVRegs_mem rf slots ws hread_ws (.wPtr a' ty') hmem
          obtain ⟨obj', hobj', hty'⟩ := hwf.ptr_valid v a' ty' hrfv
          have ha'_ne : a' ≠ h.nextAddr := by
            intro heq
            subst heq
            have hnone := hwf.heap_wf.fresh_none h.nextAddr (Nat.le_refl _)
            rw [hnone] at hobj'
            cases hobj'
          exact ⟨obj', by simp [ha'_ne, hobj'], hty'⟩
        · simp only [ha, ite_false] at hobj
          obtain ⟨obj', hobj', hty'⟩ := hwf.heap_wf.nested_ptr_valid a obj a' ty' hobj hmem
          have ha'_ne : a' ≠ h.nextAddr := by
            intro heq
            subst heq
            have hnone := hwf.heap_wf.fresh_none h.nextAddr (Nat.le_refl _)
            rw [hnone] at hobj'
            cases hobj'
          exact ⟨obj', by simp [ha'_ne, hobj'], hty'⟩
    · intro v hv
      have hne : v ≠ nextVReg := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv)
      simp only [hne, ite_false]
      exact hwf.vreg_fresh v (Nat.le_trans (Nat.le_succ _) hv)
    · intro v k hvk
      by_cases hveq : v = nextVReg
      · subst hveq
        simp only [ite_true, Option.some.injEq] at hvk
        subst hvk
        exact ⟨.wPtr h.nextAddr ty, regFile_set_self rf v _, rfl⟩
      · simp only [hveq, ite_false] at hvk
        obtain ⟨wv, hrfv, hmv⟩ := hwf.reg_typed v k hvk
        exact ⟨wv, by rw [regFile_set_other rf nextVReg v _ hveq]; exact hrfv, hmv⟩
    · intro v a' ty' hrfv
      by_cases hveq : v = nextVReg
      · subst hveq
        rw [regFile_set_self] at hrfv
        injection hrfv with hw_eq
        injection hw_eq with ha_eq hty_eq
        subst ha_eq; subst hty_eq
        exact ⟨⟨ty, ws⟩, by simp, rfl⟩
      · rw [regFile_set_other rf nextVReg v _ hveq] at hrfv
        obtain ⟨obj', hobj', hty'⟩ := hwf.ptr_valid v a' ty' hrfv
        have ha'_ne : a' ≠ h.nextAddr := by
          intro heq
          subst heq
          have hnone := hwf.heap_wf.fresh_none h.nextAddr (Nat.le_refl _)
          rw [hnone] at hobj'
          cases hobj'
        exact ⟨obj', by simp [ha'_ne, hobj'], hty'⟩

/-! ## 4. S69 Slot-Order Unboxing, `norm_one_primed`, & `assign_primed_var` -/

/-- Fail-closed lowering error tags for S69 representation & arity enforcement. -/
inductive S69Error where
  | missingField (name : FieldName)
  | fieldTypeMismatch (name : FieldName) (want got : S1Type)
  | repMismatch (want got : S1Type)
  | arityMismatch (varName : VarName) (wantCnt gotCnt : Nat)
  | stepVarNonScalar (varName : VarName) (gotCnt : Nat)
  | headerBoundsError (varName : VarName) (off cnt hdrLen : Nat)
  | duplicatePrimedAssign (varName : VarName)
  | unknownLoopVar (varName : VarName)
  | stepVarImmutable (varName : VarName)
  deriving DecidableEq

/-- Finds the 0-based index of field `fnm` in `names`, or `none`. -/
def findFieldIdx (names : List FieldName) (fnm : FieldName) : Option Nat :=
  let rec go (idx : Nat) : List FieldName → Option Nat
    | []      => none
    | n :: ns => if n == fnm then some idx else go (idx + 1) ns
  go 0 names

theorem findFieldIdx_go_lt (names : List FieldName) (fnm : FieldName)
    (base idx : Nat) (h : findFieldIdx.go fnm base names = some idx) :
    base ≤ idx ∧ idx < base + names.length := by
  induction names generalizing base with
  | nil => simp [findFieldIdx.go] at h
  | cons n ns ih =>
      simp only [findFieldIdx.go] at h
      split at h
      · injection h with heq
        subst heq
        simp
      · obtain ⟨hlo, hhi⟩ := ih (base + 1) h
        simp only [List.length_cons]
        omega

theorem findFieldIdx_lt (names : List FieldName) (fnm : FieldName) (idx : Nat)
    (h : findFieldIdx names fnm = some idx) :
    idx < names.length := by
  have ⟨_, hhi⟩ := findFieldIdx_go_lt names fnm 0 idx h
  simpa using hhi

/-- Emits `loadField` instructions in target canonical slot order `(wfns, wtys)`
    from a boxed `#record(gfns, gtys)` pointer `ptr`, checking that every target
    field exists in `gfns` with an identical `S1Type` at that index. -/
def loadRecordSlotsInOrder
    (em : EmitSt) (ptr : VReg)
    (gfns : List FieldName) (gtys : List S1Type)
    (wfns : List FieldName) (wtys : List S1Type) :
    Except S69Error (EmitSt × List VReg) :=
  match wfns, wtys with
  | [], [] => .ok (em, [])
  | fnm :: frest, wty :: trest =>
      match findFieldIdx gfns fnm with
      | none => .error (.missingField fnm)
      | some srcIdx =>
          match gtys[srcIdx]? with
          | none => .error (.missingField fnm)
          | some gty =>
              if gty == wty then
                let (em1, v) := em.emit (slotKindOfType wty) (fun dst => .loadField dst ptr srcIdx wty)
                match loadRecordSlotsInOrder em1 ptr gfns gtys frest trest with
                | .error e => .error e
                | .ok (em2, vs) => .ok (em2, v :: vs)
              else
                .error (.fieldTypeMismatch fnm wty gty)
  | _, _ => .error (.repMismatch (.record wfns wtys) (.record gfns gtys))

/-- Emits positional `loadField` instructions `0 .. wtys.length - 1` from a
    boxed `#tuple(gtys)` or `#struct` pointer `ptr`. -/
def loadPositionalSlots
    (em : EmitSt) (ptr : VReg) (idx : Nat) (wtys : List S1Type) :
    EmitSt × List VReg :=
  match wtys with
  | [] => (em, [])
  | wty :: trest =>
      let (em1, v) := em.emit (slotKindOfType wty) (fun dst => .loadField dst ptr idx wty)
      let (em2, vs) := loadPositionalSlots em1 ptr (idx + 1) trest
      (em2, v :: vs)

theorem loadRecordSlotsInOrder_length
    (em : EmitSt) (ptr : VReg)
    (gfns : List FieldName) (gtys : List S1Type)
    (wfns : List FieldName) (wtys : List S1Type)
    (em' : EmitSt) (vs : List VReg)
    (h : loadRecordSlotsInOrder em ptr gfns gtys wfns wtys = .ok (em', vs)) :
    vs.length = wtys.length ∧ wfns.length = wtys.length := by
  induction wfns generalizing em wtys em' vs with
  | nil =>
      cases wtys with
      | nil =>
          simp [loadRecordSlotsInOrder] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
      | cons _ _ => simp [loadRecordSlotsInOrder] at h
  | cons fnm frest ih =>
      cases wtys with
      | nil => simp [loadRecordSlotsInOrder] at h
      | cons wty trest =>
          simp only [loadRecordSlotsInOrder] at h
          cases hfind : findFieldIdx gfns fnm with
          | none => simp [hfind] at h
          | some srcIdx =>
              simp only [hfind] at h
              cases hget : gtys[srcIdx]? with
              | none => simp [hget] at h
              | some gty =>
                  simp only [hget] at h
                  split at h
                  · cases hrec : loadRecordSlotsInOrder
                        (em.emit (slotKindOfType wty) (fun dst => .loadField dst ptr srcIdx wty)).1
                        ptr gfns gtys frest trest with
                    | error e => simp [hrec] at h
                    | ok pair =>
                        simp [hrec] at h
                        rcases h with ⟨rfl, rfl⟩
                        obtain ⟨h1, h2⟩ := ih _ trest pair.1 pair.2 hrec
                        exact ⟨by simp [h1], by simp [h2]⟩
                  · simp at h

theorem loadPositionalSlots_length
    (em : EmitSt) (ptr : VReg) (idx : Nat) (wtys : List S1Type) :
    (loadPositionalSlots em ptr idx wtys).2.length = wtys.length := by
  induction wtys generalizing em idx with
  | nil => rfl
  | cons wty trest ih =>
      simp [loadPositionalSlots, ih]

/-- S69 slot-order unboxing of `#boxed(ptr, aty)` into target `#agg(ag)`.
    Handles `#record` (canonical field-name slot order!), `#tuple`, and
    scalarized `#struct`, failing closed on any type/field mismatch. -/
def unboxBoxedToAggSlotOrder
    (em : EmitSt) (ag : AggVal) (ptr : VReg) (aty : S1Type) :
    Except S69Error (EmitSt × AggVal) :=
  match ag.ty, aty with
  | .record wfns wtys, .record gfns gtys =>
      if ag.slotNames == wfns && ag.slotTypes == wtys && ag.slots.length == wtys.length then
        match loadRecordSlotsInOrder em ptr gfns gtys wfns wtys with
        | .error e => .error e
        | .ok (em1, vs) => .ok (em1, { ag with slots := vs })
      else
        .error (.repMismatch ag.ty aty)
  | .tuple wtys, .tuple gtys =>
      if gtys == wtys && ag.slotTypes == wtys && ag.slots.length == wtys.length then
        let (em1, vs) := loadPositionalSlots em ptr 0 wtys
        .ok (em1, { ag with slots := vs })
      else
        .error (.repMismatch ag.ty aty)
  | .structTy sn1 true wfns wtys, .structTy sn2 _ _ gtys =>
      if sn1 == sn2 && gtys == wtys && ag.slotNames == wfns &&
         ag.slotTypes == wtys && ag.slots.length == wtys.length then
        let (em1, vs) := loadPositionalSlots em ptr 0 wtys
        .ok (em1, { ag with slots := vs })
      else
        .error (.repMismatch ag.ty aty)
  | _, _ => .error (.repMismatch ag.ty aty)

/-- Reorders an `#agg` record's existing SSA slots to match canonical field order `wfns`. -/
def reorderAggSlots
    (gfns : List FieldName) (gslots : List VReg) (gtys : List S1Type)
    (wfns : List FieldName) (wtys : List S1Type) :
    Except S69Error (List VReg) :=
  match wfns, wtys with
  | [], [] => .ok []
  | fnm :: frest, wty :: trest =>
      match findFieldIdx gfns fnm with
      | none => .error (.missingField fnm)
      | some srcIdx =>
          match gslots[srcIdx]?, gtys[srcIdx]? with
          | some v, some gty =>
              if gty == wty then
                match reorderAggSlots gfns gslots gtys frest trest with
                | .error e => .error e
                | .ok vs => .ok (v :: vs)
              else
                .error (.fieldTypeMismatch fnm wty gty)
          | _, _ => .error (.missingField fnm)
  | _, _ => .error (.repMismatch (.record wfns wtys) (.record gfns gtys))

theorem reorderAggSlots_length
    (gfns : List FieldName) (gslots : List VReg) (gtys : List S1Type)
    (wfns : List FieldName) (wtys : List S1Type) (vs : List VReg)
    (h : reorderAggSlots gfns gslots gtys wfns wtys = .ok vs) :
    vs.length = wtys.length := by
  induction wfns generalizing wtys vs with
  | nil =>
      cases wtys with
      | nil => simp [reorderAggSlots] at h; subst h; rfl
      | cons _ _ => simp [reorderAggSlots] at h
  | cons fnm frest ih =>
      cases wtys with
      | nil => simp [reorderAggSlots] at h
      | cons wty trest =>
          simp only [reorderAggSlots] at h
          cases hfind : findFieldIdx gfns fnm with
          | none => simp [hfind] at h
          | some srcIdx =>
              simp only [hfind] at h
              cases hgv : gslots[srcIdx]? with
              | none => simp [hgv] at h
              | some v =>
                  cases hgt : gtys[srcIdx]? with
                  | none => simp [hgv, hgt] at h
                  | some gty =>
                      simp only [hgv, hgt] at h
                      split at h
                      · cases hrec : reorderAggSlots gfns gslots gtys frest trest with
                        | error e => simp [hrec] at h
                        | ok restVs =>
                            simp [hrec] at h
                            subst h
                            simp [ih trest restVs hrec]
                      · simp at h

/-- S69 `norm_one_primed`: coerces one primed loop value `pv` to match loop
    header template `sh` whenever `#agg`/`#boxed` (or record field order)
    disagree, failing closed on any incompatible representation. -/
def normOnePrimedS69 (em : EmitSt) (sh pv : LowerVal) :
    Except S69Error (EmitSt × LowerVal) :=
  match sh, pv with
  | .agg ag, .boxed p aty =>
      match unboxBoxedToAggSlotOrder em ag p aty with
      | .error e => .error e
      | .ok (em1, ag') => .ok (em1, .agg ag')
  | .agg ag, .tagged _ p aty =>
      match unboxBoxedToAggSlotOrder em ag p aty with
      | .error e => .error e
      | .ok (em1, ag') => .ok (em1, .agg ag')
  | .boxed _ tty, .agg ag =>
      if ag.ty == tty && ag.slots.length == ag.slotTypes.length then
        let (em1, ptr) := em.emit (.heapPtr tty) (fun dst => .allocBox dst ag.slots tty)
        .ok (em1, .boxed ptr tty)
      else
        .error (.repMismatch tty ag.ty)
  | .agg ag, .agg ag' =>
      if ag'.slotNames == ag.slotNames && ag'.slotTypes == ag.slotTypes &&
         ag'.slots.length == ag.slots.length then
        .ok (em, .agg { ag with slots := ag'.slots })
      else
        match ag.ty, ag'.ty with
        | .record wfns wtys, .record gfns gtys =>
            if ag.slotNames == wfns && ag.slotTypes == wtys && ag.slots.length == wtys.length then
              match reorderAggSlots gfns ag'.slots gtys wfns wtys with
              | .error e => .error e
              | .ok vs => .ok (em, .agg { ag with slots := vs })
            else
              .error (.repMismatch ag.ty ag'.ty)
        | _, _ => .error (.repMismatch ag.ty ag'.ty)
  | _, _ =>
      if flattenSlotKinds pv == flattenSlotKinds sh &&
         (flattenLowerVal pv).length == (flattenLowerVal sh).length then
        .ok (em, pv)
      else
        .error (.arityMismatch "" (flattenLowerVal sh).length (flattenLowerVal pv).length)

/-- `unboxBoxedToAggSlotOrder` preserves exact slot count and `flattenSlotKinds`. -/
theorem unboxBoxedToAggSlotOrder_preserves_arity_and_kinds
    (em : EmitSt) (ag : AggVal) (ptr : VReg) (aty : S1Type)
    (em' : EmitSt) (ag' : AggVal)
    (h : unboxBoxedToAggSlotOrder em ag ptr aty = .ok (em', ag')) :
    ag'.slots.length = ag.slots.length ∧
    flattenSlotKinds (.agg ag') = flattenSlotKinds (.agg ag) := by
  unfold unboxBoxedToAggSlotOrder at h
  cases hty : ag.ty with
  | record wfns wtys =>
      cases haty : aty with
      | record gfns gtys =>
          simp only [hty, haty] at h
          split at h
          · rename_i hcond
            cases hload : loadRecordSlotsInOrder em ptr gfns gtys wfns wtys with
            | error e => simp [hload] at h
            | ok pair =>
                simp [hload] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨hlen, _⟩ :=
                  loadRecordSlotsInOrder_length em ptr gfns gtys wfns wtys pair.1 pair.2 hload
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                exact ⟨by simp only; omega, rfl⟩
          · cases h
      | int | f64 | bool | str | unit | any | array _ | tuple _ | structTy _ _ _ _ | taggedUnion _ =>
          simp [hty, haty] at h
  | tuple wtys =>
      cases haty : aty with
      | tuple gtys =>
          simp only [hty, haty] at h
          split at h
          · rename_i hcond
            injection h with hpair
            injection hpair with _ hag'
            subst hag'
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨by rw [loadPositionalSlots_length]; omega, rfl⟩
          · cases h
      | int | f64 | bool | str | unit | any | array _ | record _ _ | structTy _ _ _ _ | taggedUnion _ =>
          simp [hty, haty] at h
  | structTy sn1 sc1 wfns wtys =>
      cases sc1 with
      | false =>
          cases haty : aty <;> simp [hty, haty] at h
      | true =>
          cases haty : aty with
          | structTy sn2 sc2 gfns gtys =>
              simp only [hty, haty] at h
              split at h
              · rename_i hcond
                injection h with hpair
                injection hpair with _ hag'
                subst hag'
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                exact ⟨by rw [loadPositionalSlots_length]; omega, rfl⟩
              · cases h
          | int | f64 | bool | str | unit | any | array _ | tuple _ | record _ _ | taggedUnion _ =>
              simp [hty, haty] at h
  | int | f64 | bool | str | unit | any | array _ | taggedUnion _ =>
      cases haty : aty <;> simp [hty, haty] at h

/-- Core S69 Representation Theorem: whenever `normOnePrimedS69` succeeds,
    the normalized value `nv` has the exact same flattened slot count AND
    exact same per-slot `SlotKind` signature as header template `sh`. -/
theorem normOnePrimedS69_preserves_arity_and_kinds
    (em : EmitSt) (sh pv : LowerVal) (em' : EmitSt) (nv : LowerVal)
    (h : normOnePrimedS69 em sh pv = .ok (em', nv)) :
    (flattenLowerVal nv).length = (flattenLowerVal sh).length ∧
    flattenSlotKinds nv = flattenSlotKinds sh := by
  cases sh with
  | agg ag =>
      cases pv with
      | boxed p aty =>
          simp only [normOnePrimedS69] at h
          cases hu : unboxBoxedToAggSlotOrder em ag p aty with
          | error e => simp [hu] at h
          | ok pair =>
              simp [hu] at h
              rcases h with ⟨rfl, rfl⟩
              exact unboxBoxedToAggSlotOrder_preserves_arity_and_kinds em ag p aty pair.1 pair.2 hu
      | tagged _ p aty =>
          simp only [normOnePrimedS69] at h
          cases hu : unboxBoxedToAggSlotOrder em ag p aty with
          | error e => simp [hu] at h
          | ok pair =>
              simp [hu] at h
              rcases h with ⟨rfl, rfl⟩
              exact unboxBoxedToAggSlotOrder_preserves_arity_and_kinds em ag p aty pair.1 pair.2 hu
      | agg ag' =>
          simp only [normOnePrimedS69] at h
          split at h
          · rename_i hcond
            injection h with hpair
            injection hpair with _ hnv
            subst hnv
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨hcond.2, rfl⟩
          · cases hty1 : ag.ty with
            | record wfns wtys =>
                cases hty2 : ag'.ty with
                | record gfns gtys =>
                    simp only [hty1, hty2] at h
                    split at h
                    · rename_i hcond
                      cases hre : reorderAggSlots gfns ag'.slots gtys wfns wtys with
                      | error e => simp [hre] at h
                      | ok vs =>
                          simp [hre] at h
                          rcases h with ⟨rfl, rfl⟩
                          have hlen := reorderAggSlots_length gfns ag'.slots gtys wfns wtys vs hre
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                          exact ⟨by simp only [flattenLowerVal]; omega, rfl⟩
                    · cases h
                | int | f64 | bool | str | unit | any | array _ | tuple _ | structTy _ _ _ _ | taggedUnion _ =>
                    simp [hty1, hty2] at h
            | int | f64 | bool | str | unit | any | array _ | tuple _ | structTy _ _ _ _ | taggedUnion _ =>
                cases hty2 : ag'.ty <;> simp [hty1, hty2] at h
      | val _ _ | arr _ _ | void | term =>
          simp only [normOnePrimedS69] at h
          split at h
          · rename_i hcond
            injection h with hpair
            injection hpair with _ hnv
            subst hnv
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨hcond.2, hcond.1⟩
          · cases h
  | boxed _ tty =>
      cases pv with
      | agg ag =>
          simp only [normOnePrimedS69] at h
          split at h
          · injection h with hpair
            injection hpair with _ hnv
            subst hnv
            exact ⟨rfl, rfl⟩
          · cases h
      | val _ _ | tagged _ _ _ | boxed _ _ | arr _ _ | void | term =>
          simp only [normOnePrimedS69] at h
          split at h
          · rename_i hcond
            injection h with hpair
            injection hpair with _ hnv
            subst hnv
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨hcond.2, hcond.1⟩
          · cases h
  | val _ _ | tagged _ _ _ | arr _ _ | void | term =>
      simp only [normOnePrimedS69] at h
      split at h
      · rename_i hcond
        injection h with hpair
        injection hpair with _ hnv
        subst hnv
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨hcond.2, hcond.1⟩
      · cases h

/-- Semantic soundness of `loadRecordSlotsInOrder`: executing the newly emitted
    `loadField` operations against a well-formed heap and register file always
    succeeds, preserves `StateWellFormed`, and populates every returned vreg
    `vs[i]` with a runtime word matching `slotKindOfType wtys[i]` (never a heap
    pointer when `wtys[i]` is scalar!). -/
theorem loadRecordSlotsInOrder_exec_sound
    (h : Heap) (rf : RegFile) (em : EmitSt)
    (hwf : StateWellFormed h rf em.vregTy em.nextVReg)
    (ptr : VReg) (gfns : List FieldName) (gtys : List S1Type)
    (wfns : List FieldName) (wtys : List S1Type)
    (hptr : em.vregTy ptr = some (.heapPtr (.record gfns gtys)))
    (em' : EmitSt) (vs : List VReg)
    (hload : loadRecordSlotsInOrder em ptr gfns gtys wfns wtys = .ok (em', vs)) :
    ∃ newOps,
      em'.ops = em.ops ++ newOps ∧
      ∃ rf',
        execOps h rf newOps = some (h, rf') ∧
        StateWellFormed h rf' em'.vregTy em'.nextVReg ∧
        vs.length = wtys.length ∧
        ∀ i (hi : i < vs.length) (hwi : i < wtys.length),
          em'.vregTy vs[i] = some (slotKindOfType wtys[i]) ∧
          ∃ w, rf' vs[i] = some w ∧ w.matchesKind (slotKindOfType wtys[i]) := by
  induction wfns generalizing rf em wtys em' vs with
  | nil =>
      cases wtys with
      | nil =>
          simp [loadRecordSlotsInOrder] at hload
          rcases hload with ⟨rfl, rfl⟩
          refine ⟨[], by simp, rf, rfl, hwf, rfl, fun i hi _ => by simp at hi⟩
      | cons _ _ => simp [loadRecordSlotsInOrder] at hload
  | cons fnm frest ih =>
      cases wtys with
      | nil => simp [loadRecordSlotsInOrder] at hload
      | cons wty trest =>
          simp only [loadRecordSlotsInOrder] at hload
          cases hfind : findFieldIdx gfns fnm with
          | none => simp [hfind] at hload
          | some srcIdx =>
              simp only [hfind] at hload
              cases hget : gtys[srcIdx]? with
              | none => simp [hget] at hload
              | some gty =>
                  simp only [hget] at hload
                  split at hload
                  · rename_i htyeq
                    simp only [beq_iff_eq] at htyeq
                    subst htyeq
                    have hsrc_lt : srcIdx < gtys.length := by
                      cases Nat.lt_or_ge srcIdx gtys.length with
                      | inl hlt => exact hlt
                      | inr hge =>
                          rw [List.getElem?_eq_none hge] at hget
                          cases hget
                    have hgty_eq : gtys[srcIdx] = gty := by
                      rw [List.getElem?_eq_getElem hsrc_lt] at hget
                      injection hget
                    let em1 := (em.emit (slotKindOfType gty) (fun dst => .loadField dst ptr srcIdx gty)).1
                    let v0  := em.nextVReg
                    have hstep := execOp_loadField_sound h rf em.vregTy em.nextVReg hwf
                      ptr (.record gfns gtys) gtys srcIdx hptr rfl hsrc_lt
                    rw [hgty_eq] at hstep
                    obtain ⟨w0, hexec0, hm0, hwf1⟩ := hstep
                    have hptr_ne : ptr ≠ v0 := by
                      intro heq
                      subst heq
                      have hnone := hwf.vreg_fresh v0 (Nat.le_refl _)
                      rw [hnone] at hptr
                      cases hptr
                    have hptr1 : em1.vregTy ptr = some (.heapPtr (.record gfns gtys)) := by
                      simp [em1, EmitSt.emit, v0, hptr_ne, hptr]
                    change (match loadRecordSlotsInOrder em1 ptr gfns gtys frest trest with
                      | Except.error e => Except.error e
                      | Except.ok (em2, vs) => Except.ok (em2, v0 :: vs)) = Except.ok (em', vs) at hload
                    cases hrec : loadRecordSlotsInOrder em1 ptr gfns gtys frest trest with
                    | error e => rw [hrec] at hload; cases hload
                    | ok pair =>
                        rw [hrec] at hload
                        injection hload with hpair
                        injection hpair with hem' hvs
                        subst hem'; subst hvs
                        obtain ⟨restOps, hops_eq, rf', hexec_rest, hwf2, hlen_rest, hslots_rest⟩ :=
                          ih (rf.set v0 w0) em1 hwf1 trest hptr1 pair.1 pair.2 hrec
                        refine ⟨.loadField v0 ptr srcIdx gty :: restOps, ?_, rf', ?_, hwf2,
                          by simp [hlen_rest], ?_⟩
                        · simp only [hops_eq, em1, EmitSt.emit, v0, List.append_assoc,
                            List.singleton_append]
                        · simp only [execOps, v0, hexec0, hexec_rest]
                        · intro i hi hwi
                          cases i with
                          | zero =>
                              have hv0_ty : pair.1.vregTy v0 = some (slotKindOfType gty) := by
                                have hmono : ∀ (e_a : EmitSt) (wf : List FieldName) (wt : List S1Type)
                                    (e_b : EmitSt) (out : List VReg),
                                    loadRecordSlotsInOrder e_a ptr gfns gtys wf wt = .ok (e_b, out) →
                                    ∀ r, r < e_a.nextVReg → e_b.vregTy r = e_a.vregTy r := by
                                  intro e_a wf
                                  induction wf generalizing e_a with
                                  | nil =>
                                      intro wt e_b out hok r hr
                                      cases wt with
                                      | nil =>
                                          simp [loadRecordSlotsInOrder] at hok
                                          rcases hok with ⟨rfl, rfl⟩
                                          rfl
                                      | cons _ _ => simp [loadRecordSlotsInOrder] at hok
                                  | cons f1 fr1 ih_m =>
                                      intro wt e_b out hok r hr
                                      cases wt with
                                      | nil => simp [loadRecordSlotsInOrder] at hok
                                      | cons t1 tr1 =>
                                          simp only [loadRecordSlotsInOrder] at hok
                                          cases hf1 : findFieldIdx gfns f1 with
                                          | none => simp [hf1] at hok
                                          | some si1 =>
                                              simp only [hf1] at hok
                                              cases hg1 : gtys[si1]? with
                                              | none => simp [hg1] at hok
                                              | some gt1 =>
                                                  simp only [hg1] at hok
                                                  split at hok
                                                  · cases hr1 : loadRecordSlotsInOrder
                                                        (e_a.emit (slotKindOfType t1) (fun dst => .loadField dst ptr si1 t1)).1
                                                        ptr gfns gtys fr1 tr1 with
                                                    | error e => simp [hr1] at hok
                                                    | ok p1 =>
                                                        simp [hr1] at hok
                                                        rcases hok with ⟨rfl, rfl⟩
                                                        have h1 := ih_m _ tr1 p1.1 p1.2 hr1 r (Nat.lt_succ_of_lt hr)
                                                        rw [h1]
                                                        have hne : r ≠ e_a.nextVReg := Nat.ne_of_lt hr
                                                        simp [EmitSt.emit, hne]
                                                  · simp at hok
                                have hpres := hmono em1 frest trest pair.1 pair.2 hrec v0 (by simp [em1, EmitSt.emit, v0])
                                rw [hpres]
                                simp [em1, EmitSt.emit, v0]
                              refine ⟨hv0_ty, ?_⟩
                              exact hwf2.reg_typed v0 (slotKindOfType gty) hv0_ty
                          | succ i' =>
                              exact hslots_rest i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hwi)
                  · simp at hload

/-- Direct corollary of `loadRecordSlotsInOrder_exec_sound`: when unboxing a
    boxed record into `#agg` in canonical slot order, NO heap pointer can ever
    leak into any scalar field slot! -/
theorem unbox_record_no_heapPtr_in_scalar_slots
    (h : Heap) (rf : RegFile) (em : EmitSt)
    (hwf : StateWellFormed h rf em.vregTy em.nextVReg)
    (ptr : VReg) (gfns : List FieldName) (gtys : List S1Type)
    (wfns : List FieldName) (wtys : List S1Type)
    (hptr : em.vregTy ptr = some (.heapPtr (.record gfns gtys)))
    (em' : EmitSt) (vs : List VReg)
    (hload : loadRecordSlotsInOrder em ptr gfns gtys wfns wtys = .ok (em', vs)) :
    ∃ newOps rf',
      em'.ops = em.ops ++ newOps ∧
      execOps h rf newOps = some (h, rf') ∧
      ∀ i (hi : i < vs.length) (hwi : i < wtys.length),
        (slotKindOfType wtys[i]).isScalar = true →
        ∃ w, rf' vs[i] = some w ∧ w.isHeapPtr = false ∧ w.isScalar = true := by
  obtain ⟨newOps, hops, rf', hexec, _hwf', _hlen, hslots⟩ :=
    loadRecordSlotsInOrder_exec_sound h rf em hwf ptr gfns gtys wfns wtys hptr em' vs hload
  refine ⟨newOps, rf', hops, hexec, ?_⟩
  intro i hi hwi hsc
  obtain ⟨_hty, w, hrfw, hmw⟩ := hslots i hi hwi
  exact ⟨w, hrfw,
    rtWord_matches_scalar_not_heapPtr w (slotKindOfType wtys[i]) hsc hmw,
    rtWord_matches_scalar_is_scalar w (slotKindOfType wtys[i]) hsc hmw⟩

/-- Primed update environment: association list `VarName -> LowerVal`. -/
abbrev PrimedEnv := List (VarName × LowerVal)

def PrimedEnv.lookup (p : PrimedEnv) (nm : VarName) : Option LowerVal :=
  match p with
  | [] => none
  | (k, v) :: rest => if k == nm then some v else PrimedEnv.lookup rest nm

def PrimedEnv.set (p : PrimedEnv) (nm : VarName) (lv : LowerVal) : PrimedEnv :=
  (nm, lv) :: p

theorem primedEnv_lookup_set_self (p : PrimedEnv) (nm : VarName) (lv : LowerVal) :
    (p.set nm lv).lookup nm = some lv := by
  simp [PrimedEnv.set, PrimedEnv.lookup]

theorem primedEnv_lookup_set_other (p : PrimedEnv) (nm nm' : VarName) (lv : LowerVal)
    (h : nm ≠ nm') :
    (p.set nm lv).lookup nm' = p.lookup nm' := by
  simp [PrimedEnv.set, PrimedEnv.lookup, h]

/-- S69 `assign_primed_var`: enforces loop-variable existence, step-var
    immutability, single-mutation-per-iteration, AND invokes `normOnePrimedS69`
    so every recorded primed value matches the loop header shape immediately. -/
def assignPrimedVarS69
    (em : EmitSt)
    (loopVars : List VarName) (loopShapes : List LowerVal)
    (stepVar : Option VarName)
    (primed : PrimedEnv) (written : List VarName)
    (base : VarName) (val : LowerVal) :
    Except S69Error (EmitSt × PrimedEnv × List VarName) :=
  if stepVar == some base then
    .error (.stepVarImmutable base)
  else if written.contains base then
    .error (.duplicatePrimedAssign base)
  else
    match findFieldIdx loopVars base with
    | none => .error (.unknownLoopVar base)
    | some idx =>
        match loopShapes[idx]? with
        | none => .error (.unknownLoopVar base)
        | some tmpl =>
            match normOnePrimedS69 em tmpl val with
            | .error e => .error e
            | .ok (em', nv) => .ok (em', primed.set base nv, base :: written)

/-- Every value stored by `assignPrimedVarS69` matches its header shape's arity
    and `flattenSlotKinds`. -/
theorem assignPrimedVarS69_preserves_shape
    (em : EmitSt) (loopVars : List VarName) (loopShapes : List LowerVal)
    (stepVar : Option VarName) (primed : PrimedEnv) (written : List VarName)
    (base : VarName) (val : LowerVal)
    (em' : EmitSt) (primed' : PrimedEnv) (written' : List VarName)
    (h : assignPrimedVarS69 em loopVars loopShapes stepVar primed written base val =
      .ok (em', primed', written')) :
    ∃ idx tmpl nv,
      findFieldIdx loopVars base = some idx ∧
      loopShapes[idx]? = some tmpl ∧
      primed'.lookup base = some nv ∧
      (flattenLowerVal nv).length = (flattenLowerVal tmpl).length ∧
      flattenSlotKinds nv = flattenSlotKinds tmpl := by
  unfold assignPrimedVarS69 at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hfind : findFieldIdx loopVars base with
      | none => simp [hfind] at h
      | some idx =>
          simp only [hfind] at h
          cases hsh : loopShapes[idx]? with
          | none => simp [hsh] at h
          | some tmpl =>
              simp only [hsh] at h
              cases hnorm : normOnePrimedS69 em tmpl val with
              | error e => simp [hnorm] at h
              | ok pair =>
                  simp only [hnorm] at h
                  injection h with hpair
                  injection hpair with hem' hrest
                  injection hrest with hpr' hwr'
                  subst hem'; subst hpr'; subst hwr'
                  obtain ⟨hlen, hkinds⟩ :=
                    normOnePrimedS69_preserves_arity_and_kinds em tmpl val pair.1 pair.2 hnorm
                  exact ⟨idx, tmpl, pair.2, rfl, hsh, primedEnv_lookup_set_self _ _ _, hlen, hkinds⟩

/-! ## 5. Fail-Closed `build_next_loop_vregs` Arity Soundness -/

/-- Computes the flat next-iteration vregs for one loop variable `k` at header
    offset `off` with exact fail-closed slot-count checking (`flat.length == cnt`). -/
def buildOneVarNextS69
    (nm : VarName) (sh : LowerVal) (hdrVs : List VReg) (off : Nat)
    (isStep : Bool) (stepNext : VReg) (primed : PrimedEnv) :
    Except S69Error (List VReg) :=
  let cnt := (flattenLowerVal sh).length
  if isStep then
    if cnt == 1 then
      .ok [stepNext]
    else
      .error (.stepVarNonScalar nm cnt)
  else
    match primed.lookup nm with
    | none =>
        if off + cnt ≤ hdrVs.length then
          .ok (sliceList hdrVs off cnt)
        else
          .error (.headerBoundsError nm off cnt hdrVs.length)
    | some lv =>
        let flat := flattenLowerVal lv
        if flat.length == cnt then
          .ok flat
        else
          .error (.arityMismatch nm cnt flat.length)

/-- Structural recursion over parallel `(names, shapes)` for S69 fail-closed
    `build_next_loop_vregs`. -/
def buildNextLoopVregsGoS69
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (off : Nat)
    (firstIsStep : Bool) (stepNext : VReg) (primed : PrimedEnv) :
    Except S69Error (List VReg) :=
  match names, shapes with
  | [], [] => .ok []
  | nm :: nrest, sh :: srest =>
      let cnt := (flattenLowerVal sh).length
      match buildOneVarNextS69 nm sh hdrVs off firstIsStep stepNext primed with
      | .error e => .error e
      | .ok flat =>
          match buildNextLoopVregsGoS69 nrest srest hdrVs (off + cnt) false stepNext primed with
          | .error e => .error e
          | .ok restFlat => .ok (flat ++ restFlat)
  | _, _ => .error (.arityMismatch "" shapes.length names.length)

/-- Top-level S69 fail-closed `build_next_loop_vregs` mirroring
    `lower_loop_util.zed:build_next_loop_vregs` with strict slot-count equality. -/
def buildNextLoopVregsS69
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (hasStep : Bool) (stepNext : VReg)
    (primed : PrimedEnv) : Except S69Error (List VReg) :=
  buildNextLoopVregsGoS69 names shapes hdrVs 0 hasStep stepNext primed

/-- Helper: every successful `buildOneVarNextS69` returns exactly
    `(flattenLowerVal sh).length` vregs. -/
theorem buildOneVarNextS69_length
    (nm : VarName) (sh : LowerVal) (hdrVs : List VReg) (off : Nat)
    (isStep : Bool) (stepNext : VReg) (primed : PrimedEnv) (flat : List VReg)
    (h : buildOneVarNextS69 nm sh hdrVs off isStep stepNext primed = .ok flat) :
    flat.length = (flattenLowerVal sh).length := by
  unfold buildOneVarNextS69 at h
  dsimp only at h
  cases isStep with
  | true =>
      simp only [↓reduceIte] at h
      split at h
      · rename_i hcnt
        injection h with hflat
        subst hflat
        simp only [beq_iff_eq] at hcnt
        simp [hcnt]
      · cases h
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hlu : primed.lookup nm with
      | none =>
          simp only [hlu] at h
          split at h
          · rename_i hle
            injection h with hflat
            subst hflat
            exact sliceList_length hdrVs off (flattenLowerVal sh).length hle
          · cases h
      | some lv =>
          simp only [hlu] at h
          split at h
          · rename_i hlen
            injection h with hflat
            subst hflat
            simp only [beq_iff_eq] at hlen
            exact hlen
          · cases h

/-- Total Arity Soundness Theorem: whenever `buildNextLoopVregsGoS69` succeeds,
    the output flat vreg list has length equal to `(flattenAllVals shapes).length`. -/
theorem buildNextLoopVregsGoS69_length
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (off : Nat)
    (firstIsStep : Bool) (stepNext : VReg) (primed : PrimedEnv)
    (nextVs : List VReg)
    (h : buildNextLoopVregsGoS69 names shapes hdrVs off firstIsStep stepNext primed = .ok nextVs) :
    nextVs.length = (flattenAllVals shapes).length := by
  induction names generalizing shapes off firstIsStep nextVs with
  | nil =>
      cases shapes with
      | nil =>
          simp [buildNextLoopVregsGoS69] at h
          subst h
          rfl
      | cons _ _ => simp [buildNextLoopVregsGoS69] at h
  | cons nm nrest ih =>
      cases shapes with
      | nil => simp [buildNextLoopVregsGoS69] at h
      | cons sh srest =>
          simp only [buildNextLoopVregsGoS69] at h
          cases h1 : buildOneVarNextS69 nm sh hdrVs off firstIsStep stepNext primed with
          | error e => simp [h1] at h
          | ok flat =>
              simp only [h1] at h
              cases h2 : buildNextLoopVregsGoS69 nrest srest hdrVs
                  (off + (flattenLowerVal sh).length) false stepNext primed with
              | error e => simp [h2] at h
              | ok restFlat =>
                  simp only [h2] at h
                  injection h with heq
                  subst heq
                  rw [List.length_append, flattenAllVals_cons, List.length_append]
                  rw [buildOneVarNextS69_length nm sh hdrVs off firstIsStep stepNext primed flat h1]
                  rw [ih srest (off + (flattenLowerVal sh).length) false restFlat h2]

/-- Top-level Total Back-Edge Arity Equality: `nextVs.length = hdrVs.length`. -/
theorem buildNextLoopVregsS69_total_arity
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (hasStep : Bool) (stepNext : VReg)
    (primed : PrimedEnv) (nextVs : List VReg)
    (hhdr : hdrVs.length = (flattenAllVals shapes).length)
    (h : buildNextLoopVregsS69 names shapes hdrVs hasStep stepNext primed = .ok nextVs) :
    nextVs.length = hdrVs.length := by
  rw [hhdr]
  exact buildNextLoopVregsGoS69_length names shapes hdrVs 0 hasStep stepNext primed nextVs h

/-- Zero Variable Shifting Theorem: for EVERY loop variable index
    `k < shapes.length`, the slice of `nextVs` starting at `varOffset shapes k`
    of length `(flattenLowerVal shapes[k]).length` is EXACTLY the flat vregs
    produced for variable `k` — subsequent loop variables can NEVER shift! -/
theorem buildNextLoopVregsGoS69_slice_exact
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (off : Nat)
    (firstIsStep : Bool) (stepNext : VReg) (primed : PrimedEnv)
    (nextVs : List VReg)
    (h : buildNextLoopVregsGoS69 names shapes hdrVs off firstIsStep stepNext primed = .ok nextVs)
    (k : Nat) (hk_n : k < names.length) (hk_s : k < shapes.length) :
    ∃ flat,
      buildOneVarNextS69 names[k] shapes[k] hdrVs (off + varOffset shapes k)
        (firstIsStep && (k == 0)) stepNext primed = .ok flat ∧
      sliceList nextVs (varOffset shapes k) (flattenLowerVal shapes[k]).length = flat := by
  induction names generalizing shapes off firstIsStep nextVs k with
  | nil => simp at hk_n
  | cons nm nrest ih =>
      cases shapes with
      | nil => simp at hk_s
      | cons sh srest =>
          simp only [buildNextLoopVregsGoS69] at h
          cases h1 : buildOneVarNextS69 nm sh hdrVs off firstIsStep stepNext primed with
          | error e => simp [h1] at h
          | ok flat0 =>
              simp only [h1] at h
              cases h2 : buildNextLoopVregsGoS69 nrest srest hdrVs
                  (off + (flattenLowerVal sh).length) false stepNext primed with
              | error e => simp [h2] at h
              | ok restFlat =>
                  simp only [h2] at h
                  injection h with heq
                  subst heq
                  have hlen0 := buildOneVarNextS69_length nm sh hdrVs off firstIsStep stepNext primed flat0 h1
                  cases k with
                  | zero =>
                      refine ⟨flat0, ?_, ?_⟩
                      · simpa [varOffset_zero] using h1
                      · simp only [varOffset_zero, List.getElem_cons_zero]
                        rw [← hlen0]
                        exact sliceList_append_left flat0 restFlat
                  | succ k' =>
                      have hrec := ih srest (off + (flattenLowerVal sh).length) false restFlat h2
                        k' (Nat.lt_of_succ_lt_succ hk_n) (Nat.lt_of_succ_lt_succ hk_s)
                      obtain ⟨flatK, hokK, hsliceK⟩ := hrec
                      refine ⟨flatK, ?_, ?_⟩
                      · simp only [List.getElem_cons_succ, varOffset_succ,
                          Nat.add_assoc] at hokK ⊢
                        simpa using hokK
                      · simp only [List.getElem_cons_succ, varOffset_succ]
                        rw [← hlen0, sliceList_append_right]
                        exact hsliceK

/-- Top-level Zero Variable Shifting Corollary: for every variable `k`,
    `nextVs` at `varOffset shapes k` holds exclusively variable `k`'s flat vregs. -/
theorem buildNextLoopVregsS69_no_variable_shift
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (hasStep : Bool) (stepNext : VReg)
    (primed : PrimedEnv) (nextVs : List VReg)
    (h : buildNextLoopVregsS69 names shapes hdrVs hasStep stepNext primed = .ok nextVs)
    (k : Nat) (hk_n : k < names.length) (hk_s : k < shapes.length) :
    ∃ flat,
      buildOneVarNextS69 names[k] shapes[k] hdrVs (varOffset shapes k)
        (hasStep && (k == 0)) stepNext primed = .ok flat ∧
      sliceList nextVs (varOffset shapes k) (flattenLowerVal shapes[k]).length = flat := by
  simpa using buildNextLoopVregsGoS69_slice_exact names shapes hdrVs 0 hasStep stepNext primed nextVs h k hk_n hk_s

/-- Carry-Forward Exactness Corollary: any unwritten non-step loop variable `k`
    carries forward its exact header slice `sliceList hdrVs (varOffset shapes k) cnt`. -/
theorem buildNextLoopVregsS69_unwritten_carry_forward
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (hasStep : Bool) (stepNext : VReg)
    (primed : PrimedEnv) (nextVs : List VReg)
    (h : buildNextLoopVregsS69 names shapes hdrVs hasStep stepNext primed = .ok nextVs)
    (k : Nat) (hk_n : k < names.length) (hk_s : k < shapes.length)
    (hnotStep : (hasStep && (k == 0)) = false)
    (hunwritten : primed.lookup names[k] = none) :
    sliceList nextVs (varOffset shapes k) (flattenLowerVal shapes[k]).length =
      sliceList hdrVs (varOffset shapes k) (flattenLowerVal shapes[k]).length := by
  obtain ⟨flat, hok, hslice⟩ :=
    buildNextLoopVregsS69_no_variable_shift names shapes hdrVs hasStep stepNext primed nextVs h k hk_n hk_s
  rw [hslice]
  unfold buildOneVarNextS69 at hok
  simp only [hnotStep, Bool.false_eq_true, ↓reduceIte, hunwritten] at hok
  split at hok
  · injection hok with heq
    exact heq.symm
  · cases hok

/-- Fail-Closed Rejection Theorem: if ANY non-step loop variable `k` has a
    primed value `lv` whose flattened length disagrees with `shapes[k]`,
    `buildNextLoopVregsS69` MUST return `.error` (it can NEVER succeed!). -/
theorem buildNextLoopVregsS69_fail_closed_on_arity_mismatch
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (hasStep : Bool) (stepNext : VReg)
    (primed : PrimedEnv)
    (k : Nat) (hk_n : k < names.length) (hk_s : k < shapes.length)
    (hnotStep : (hasStep && (k == 0)) = false)
    (lv : LowerVal) (hlv : primed.lookup names[k] = some lv)
    (hmis : (flattenLowerVal lv).length ≠ (flattenLowerVal shapes[k]).length) :
    ∀ nextVs, buildNextLoopVregsS69 names shapes hdrVs hasStep stepNext primed ≠ .ok nextVs := by
  intro nextVs hok
  obtain ⟨flat, h1, _⟩ :=
    buildNextLoopVregsS69_no_variable_shift names shapes hdrVs hasStep stepNext primed nextVs hok k hk_n hk_s
  unfold buildOneVarNextS69 at h1
  simp only [hnotStep, Bool.false_eq_true, ↓reduceIte, hlv] at h1
  have hbeq : ((flattenLowerVal lv).length == (flattenLowerVal shapes[k]).length) = false := by
    simp [hmis]
  simp [hbeq] at h1

/-- Static SSA typing agreement between a flat vreg list `vs` and a flat
    `SlotKind` list `ks`. -/
structure VRegsMatchKinds (vregTy : VReg → Option SlotKind) (vs : List VReg)
    (ks : List SlotKind) : Prop where
  len_eq : vs.length = ks.length
  typed  : ∀ i (hi : i < vs.length) (hk : i < ks.length), vregTy vs[i] = some ks[i]

theorem vRegsMatchKinds_append
    (vregTy : VReg → Option SlotKind)
    (vs₁ vs₂ : List VReg) (ks₁ ks₂ : List SlotKind)
    (h1 : VRegsMatchKinds vregTy vs₁ ks₁)
    (h2 : VRegsMatchKinds vregTy vs₂ ks₂) :
    VRegsMatchKinds vregTy (vs₁ ++ vs₂) (ks₁ ++ ks₂) := by
  have hl1 := h1.len_eq
  have hl2 := h2.len_eq
  refine ⟨by simp [hl1, hl2], ?_⟩
  intro i hi hk
  by_cases hlt : i < vs₁.length
  · have hlt_k : i < ks₁.length := by omega
    simp only [List.getElem_append_left hlt, List.getElem_append_left hlt_k]
    exact h1.typed i hlt hlt_k
  · have hge : vs₁.length ≤ i := Nat.le_of_not_lt hlt
    have hge_k : ks₁.length ≤ i := by omega
    simp only [List.getElem_append_right hge, List.getElem_append_right hge_k]
    have hi2 : i - vs₁.length < vs₂.length := by simp at hi; omega
    have hk2 : i - ks₁.length < ks₂.length := by simp at hk; omega
    have hidx : i - ks₁.length = i - vs₁.length := by omega
    simp only [hidx]
    exact h2.typed (i - vs₁.length) hi2 (by omega)

theorem vRegsMatchKinds_slice
    (vregTy : VReg → Option SlotKind)
    (vs : List VReg) (ks : List SlotKind) (off n : Nat)
    (hm : VRegsMatchKinds vregTy vs ks)
    (hle : off + n ≤ vs.length) :
    VRegsMatchKinds vregTy (sliceList vs off n) (sliceList ks off n) := by
  have hlen_eq := hm.len_eq
  have hle_k : off + n ≤ ks.length := by omega
  refine ⟨by rw [sliceList_length vs off n hle, sliceList_length ks off n hle_k], ?_⟩
  intro i hi hk
  have hi_n : i < n := by rw [sliceList_length vs off n hle] at hi; exact hi
  simp only [sliceList, List.getElem_take, List.getElem_drop]
  exact hm.typed (off + i) (by omega) (by omega)

theorem buildNextLoopVregsGoS69_complete_and_typed
    (vregTy : VReg → Option SlotKind)
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (allKinds : List SlotKind) (off : Nat)
    (firstIsStep : Bool) (stepNext : VReg) (primed : PrimedEnv)
    (hlen_ns : names.length = shapes.length)
    (hwf_sh : ∀ sh ∈ shapes, LowerValWellFormed sh)
    (hhdr_typed : VRegsMatchKinds vregTy hdrVs allKinds)
    (hslice_k : sliceList allKinds off (flattenAllSlotKinds shapes).length =
      flattenAllSlotKinds shapes)
    (hoff_le : off + (flattenAllVals shapes).length ≤ hdrVs.length)
    (hstep_ok : firstIsStep = true →
      ∀ sh rest, shapes = sh :: rest →
        flattenSlotKinds sh = [.scalarInt] ∧ vregTy stepNext = some .scalarInt)
    (hprimed_ok : ∀ k (hk_n : k < names.length) (hk_s : k < shapes.length) lv,
      primed.lookup names[k] = some lv →
      (flattenLowerVal lv).length = (flattenLowerVal shapes[k]).length ∧
      flattenSlotKinds lv = flattenSlotKinds shapes[k] ∧
      VRegsMatchKinds vregTy (flattenLowerVal lv) (flattenSlotKinds lv)) :
    ∃ nextVs,
      buildNextLoopVregsGoS69 names shapes hdrVs off firstIsStep stepNext primed = .ok nextVs ∧
      VRegsMatchKinds vregTy nextVs (flattenAllSlotKinds shapes) := by
  induction names generalizing shapes off firstIsStep with
  | nil =>
      cases shapes with
      | nil =>
          exact ⟨[], rfl, ⟨rfl, fun i hi _ => by simp at hi⟩⟩
      | cons _ _ => simp at hlen_ns
  | cons nm nrest ih =>
      cases shapes with
      | nil => simp at hlen_ns
      | cons sh srest =>
          have hwf0 : LowerValWellFormed sh := hwf_sh sh (List.Mem.head _)
          have hcnt_eq : (flattenLowerVal sh).length = (flattenSlotKinds sh).length :=
            flattenLowerVal_length_eq_kinds sh hwf0
          have hoff0 : off + (flattenLowerVal sh).length ≤ hdrVs.length := by
            rw [flattenAllVals_cons, List.length_append] at hoff_le
            omega
          have hfirst : ∃ flat0,
              buildOneVarNextS69 nm sh hdrVs off firstIsStep stepNext primed = .ok flat0 ∧
              VRegsMatchKinds vregTy flat0 (flattenSlotKinds sh) := by
            unfold buildOneVarNextS69
            cases hf : firstIsStep with
            | true =>
                simp only [↓reduceIte]
                obtain ⟨hsk0, hst0⟩ := hstep_ok hf sh srest rfl
                have hlen1 : (flattenLowerVal sh).length = 1 := by
                  rw [hcnt_eq, hsk0]; rfl
                refine ⟨[stepNext], by simp [hlen1], ?_⟩
                rw [hsk0]
                refine ⟨rfl, ?_⟩
                intro i hi _
                cases i with
                | zero => exact hst0
                | succ _ => simp at hi
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hlu : primed.lookup nm with
                | none =>
                    refine ⟨sliceList hdrVs off (flattenLowerVal sh).length, by simp [hoff0], ?_⟩
                    have hsk_slice : sliceList allKinds off (flattenLowerVal sh).length =
                        flattenSlotKinds sh := by
                      have htake : (sliceList allKinds off (flattenAllSlotKinds (sh :: srest)).length).take
                          (flattenSlotKinds sh).length =
                          (flattenAllSlotKinds (sh :: srest)).take (flattenSlotKinds sh).length :=
                        congrArg (List.take (flattenSlotKinds sh).length) hslice_k
                      simp only [sliceList, List.take_take, flattenAllSlotKinds_cons,
                        List.length_append] at htake
                      have hmin : min (flattenSlotKinds sh).length
                          ((flattenSlotKinds sh).length + (flattenAllSlotKinds srest).length) =
                          (flattenSlotKinds sh).length := Nat.min_eq_left (Nat.le_add_right _ _)
                      rw [hmin] at htake
                      simp only [List.take_left] at htake
                      rw [hcnt_eq]
                      exact htake
                    rw [← hsk_slice]
                    exact vRegsMatchKinds_slice vregTy hdrVs allKinds off (flattenLowerVal sh).length
                      hhdr_typed hoff0
                | some lv =>
                    obtain ⟨hlen_lv, hsk_lv, hty_lv⟩ := hprimed_ok 0 (by simp) (by simp) lv hlu
                    simp only [List.getElem_cons_zero] at hlen_lv hsk_lv
                    refine ⟨flattenLowerVal lv, by simp [hlen_lv], ?_⟩
                    rw [← hsk_lv]
                    exact hty_lv
          obtain ⟨flat0, hok0, hty0⟩ := hfirst
          have hslice_rest :
              sliceList allKinds (off + (flattenLowerVal sh).length)
                (flattenAllSlotKinds srest).length = flattenAllSlotKinds srest := by
            have hdrop : (sliceList allKinds off (flattenAllSlotKinds (sh :: srest)).length).drop
                (flattenSlotKinds sh).length =
                (flattenAllSlotKinds (sh :: srest)).drop (flattenSlotKinds sh).length :=
              congrArg (List.drop (flattenSlotKinds sh).length) hslice_k
            simp only [flattenAllSlotKinds_cons, List.drop_left] at hdrop
            simp only [sliceList, List.drop_take, List.drop_drop, List.length_append] at hdrop
            rw [Nat.add_sub_cancel_left] at hdrop
            rw [hcnt_eq]
            simpa [sliceList, Nat.add_comm] using hdrop
          have hoff_rest :
              off + (flattenLowerVal sh).length + (flattenAllVals srest).length ≤ hdrVs.length := by
            rw [flattenAllVals_cons, List.length_append] at hoff_le
            omega
          have hprimed_rest : ∀ k (hk_n : k < nrest.length) (hk_s : k < srest.length) lv,
              primed.lookup nrest[k] = some lv →
              (flattenLowerVal lv).length = (flattenLowerVal srest[k]).length ∧
              flattenSlotKinds lv = flattenSlotKinds srest[k] ∧
              VRegsMatchKinds vregTy (flattenLowerVal lv) (flattenSlotKinds lv) := by
            intro k hk_n hk_s lv hlu
            exact hprimed_ok (k + 1) (Nat.succ_lt_succ hk_n) (Nat.succ_lt_succ hk_s) lv hlu
          obtain ⟨restVs, hok_rest, hty_rest⟩ :=
            ih srest (off + (flattenLowerVal sh).length) false
              (by simp at hlen_ns; exact hlen_ns)
              (fun s hs => hwf_sh s (List.Mem.tail _ hs))
              hslice_rest hoff_rest
              (fun hfalse => by cases hfalse)
              hprimed_rest
          refine ⟨flat0 ++ restVs, ?_, ?_⟩
          · simp only [buildNextLoopVregsGoS69, hok0, hok_rest]
          · rw [flattenAllSlotKinds_cons]
            exact vRegsMatchKinds_append vregTy flat0 restVs
              (flattenSlotKinds sh) (flattenAllSlotKinds srest) hty0 hty_rest

/-- Top-level Completeness & Slot-Kind Soundness Theorem for `buildNextLoopVregsS69`. -/
theorem buildNextLoopVregsS69_complete_and_typed
    (vregTy : VReg → Option SlotKind)
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (hasStep : Bool) (stepNext : VReg) (primed : PrimedEnv)
    (hlen_ns : names.length = shapes.length)
    (hwf_sh : ∀ sh ∈ shapes, LowerValWellFormed sh)
    (hhdr_typed : VRegsMatchKinds vregTy hdrVs (flattenAllSlotKinds shapes))
    (hstep_ok : hasStep = true →
      ∀ sh rest, shapes = sh :: rest →
        flattenSlotKinds sh = [.scalarInt] ∧ vregTy stepNext = some .scalarInt)
    (hprimed_ok : ∀ k (hk_n : k < names.length) (hk_s : k < shapes.length) lv,
      primed.lookup names[k] = some lv →
      (flattenLowerVal lv).length = (flattenLowerVal shapes[k]).length ∧
      flattenSlotKinds lv = flattenSlotKinds shapes[k] ∧
      VRegsMatchKinds vregTy (flattenLowerVal lv) (flattenSlotKinds lv)) :
    ∃ nextVs,
      buildNextLoopVregsS69 names shapes hdrVs hasStep stepNext primed = .ok nextVs ∧
      nextVs.length = hdrVs.length ∧
      VRegsMatchKinds vregTy nextVs (flattenAllSlotKinds shapes) := by
  have hlen_all : (flattenAllVals shapes).length = (flattenAllSlotKinds shapes).length :=
    flattenAllVals_length_eq_kinds shapes hwf_sh
  have hoff_le : 0 + (flattenAllVals shapes).length ≤ hdrVs.length := by
    rw [Nat.zero_add, hlen_all, hhdr_typed.len_eq]; exact Nat.le_refl _
  have hslice_k : sliceList (flattenAllSlotKinds shapes) 0
      (flattenAllSlotKinds shapes).length = flattenAllSlotKinds shapes := by
    simp [sliceList]
  obtain ⟨nextVs, hok, hty⟩ :=
    buildNextLoopVregsGoS69_complete_and_typed vregTy names shapes hdrVs
      (flattenAllSlotKinds shapes) 0 hasStep stepNext primed
      hlen_ns hwf_sh hhdr_typed hslice_k hoff_le hstep_ok hprimed_ok
  exact ⟨nextVs, hok, by rw [hty.len_eq, hhdr_typed.len_eq], hty⟩

/-- Runtime well-typedness of a loop header's flat `hdrVs` against
    `flattenAllSlotKinds shapes`. -/
structure RuntimePhiWellTyped (rf : RegFile) (hdrVs : List VReg)
    (ks : List SlotKind) : Prop where
  len_eq : hdrVs.length = ks.length
  typed  : ∀ i (hi : i < hdrVs.length) (hk : i < ks.length),
    ∃ w, rf hdrVs[i] = some w ∧ w.matchesKind ks[i]

theorem runtimePhiWellTyped_of_stateWF
    (h : Heap) (rf : RegFile) (vregTy : VReg → Option SlotKind) (nextVReg : VReg)
    (hwf : StateWellFormed h rf vregTy nextVReg)
    (vs : List VReg) (ks : List SlotKind)
    (hmatch : VRegsMatchKinds vregTy vs ks) :
    RuntimePhiWellTyped rf vs ks := by
  refine ⟨hmatch.len_eq, ?_⟩
  intro i hi hk
  exact hwf.reg_typed vs[i] ks[i] (hmatch.typed i hi hk)

/-- In any `RuntimePhiWellTyped` loop header, NO heap pointer can ever occupy
    any scalar field slot of any `#agg` (or scalar `#val`) loop variable! -/
theorem loop_header_no_heapPtr_in_scalar_slot
    (rf : RegFile) (hdrVs : List VReg) (shapes : List LowerVal)
    (hrt : RuntimePhiWellTyped rf hdrVs (flattenAllSlotKinds shapes))
    (idx : Nat) (hidx : idx < hdrVs.length) (hk : idx < (flattenAllSlotKinds shapes).length)
    (hscalar : (flattenAllSlotKinds shapes)[idx].isScalar = true) :
    ∃ w, rf hdrVs[idx] = some w ∧ w.isHeapPtr = false ∧ w.isScalar = true := by
  obtain ⟨w, hrfw, hmw⟩ := hrt.typed idx hidx hk
  exact ⟨w, hrfw,
    rtWord_matches_scalar_not_heapPtr w _ hscalar hmw,
    rtWord_matches_scalar_is_scalar w _ hscalar hmw⟩

/-- Inductive multi-iteration loop soundness: across an arbitrary number of
    loop iterations `n : Nat`, `RuntimePhiWellTyped` and zero-heap-pointer
    leakage into scalar field slots hold at EVERY iteration. -/
theorem loop_backedge_inductive_soundness
    (shapes : List LowerVal)
    (hdrVs : List VReg)
    (stepIter : Nat → RegFile)
    (hinit : RuntimePhiWellTyped (stepIter 0) hdrVs (flattenAllSlotKinds shapes))
    (hstep : ∀ t,
      RuntimePhiWellTyped (stepIter t) hdrVs (flattenAllSlotKinds shapes) →
      RuntimePhiWellTyped (stepIter (t + 1)) hdrVs (flattenAllSlotKinds shapes)) :
    ∀ n : Nat,
      RuntimePhiWellTyped (stepIter n) hdrVs (flattenAllSlotKinds shapes) ∧
      ∀ idx (hidx : idx < hdrVs.length) (hk : idx < (flattenAllSlotKinds shapes).length),
        (flattenAllSlotKinds shapes)[idx].isScalar = true →
        ∃ w, (stepIter n) hdrVs[idx] = some w ∧ w.isHeapPtr = false := by
  intro n
  have hrt : RuntimePhiWellTyped (stepIter n) hdrVs (flattenAllSlotKinds shapes) := by
    induction n with
    | zero => exact hinit
    | succ t ih => exact hstep t ih
  refine ⟨hrt, ?_⟩
  intro idx hidx hk hsc
  obtain ⟨w, hrfw, hnoptr, _⟩ :=
    loop_header_no_heapPtr_in_scalar_slot (stepIter n) hdrVs shapes hrt idx hidx hk hsc
  exact ⟨w, hrfw, hnoptr⟩

/-! ## 6. Pre-S69 Vulnerable Models & Concrete Counterexample Refutation Theorems -/

/-- Pre-S69 `norm_one_primed` (mirrors `lower_expr.zed:140-160` BEFORE S69):
    only unboxes `#tuple` when `sh = #agg(ag)` and `pv = #boxed(p, aty)`,
    leaving `#record` as `#boxed` (1 slot instead of `ag.slots.length` slots!). -/
def normOnePrimedPreS69 (em : EmitSt) (sh pv : LowerVal) : EmitSt × LowerVal :=
  match sh, pv with
  | .agg ag, .boxed p _aty =>
      match ag.ty with
      | .tuple ts =>
          let (em1, vs) := loadPositionalSlots em p 0 ts
          (em1, .agg { ag with slots := vs })
      | _ => (em, pv)
  | .boxed _ tty, .agg ag =>
      let (em1, ptr) := em.emit (.heapPtr tty) (fun dst => .allocBox dst ag.slots tty)
      (em1, .boxed ptr tty)
  | _, _ => (em, pv)

/-- Pre-S69 `build_next_loop_vregs` (mirrors `lower_loop_util.zed:126-162`
    BEFORE S69): omits the fail-closed `flat.length == cnt` check and blindly
    appends `flattenLowerVal lv`! -/
def buildNextLoopVregsPreS69
    (names : List VarName) (shapes : List LowerVal)
    (hdrVs : List VReg) (hasStep : Bool) (stepNext : VReg)
    (primed : PrimedEnv) : List VReg :=
  let rec go (ns : List VarName) (shs : List LowerVal) (off : Nat) (isStep : Bool) : List VReg :=
    match ns, shs with
    | nm :: nrest, sh :: srest =>
        let cnt := (flattenLowerVal sh).length
        let flat :=
          if isStep then [stepNext]
          else
            match primed.lookup nm with
            | none    => sliceList hdrVs off cnt
            | some lv => flattenLowerVal lv
        flat ++ go nrest srest (off + cnt) false
    | _, _ => []
  go names shapes 0 hasStep

/-- Empty emission state starting at vreg `start`. -/
def emptyEmit (start : VReg) : EmitSt :=
  { nextVReg := start, ops := [], vregTy := fun _ => none }

/-! ### Bug Class 1: `#agg` Record Header vs. `#boxed` Record Primed Update
    (Heap Pointer Leak into Scalar Field Slot + Subsequent Variable Shift) -/

private def recABTy : S1Type := .record ["a", "b"] [.int, .int]

private def hdrRecAB : LowerVal :=
  .agg { slotNames := ["a", "b"], slots := [10, 11], slotTypes := [.int, .int], ty := recABTy }

private def hdrAcc : LowerVal := .val 12 .int

private def boxedRecAB : LowerVal := .boxed 20 recABTy

private def nextAccVal : LowerVal := .val 21 .int

/-- Pre-S69 Counterexample 1: `normOnePrimedPreS69` fails to unbox `#boxed`
    record `r'`, so `buildNextLoopVregsPreS69` emits `[20, 21]` (length 2 ≠ 3):
    - Slot 0 (`r.a : int`) receives heap pointer `20` (HEAP POINTER LEAK!),
    - Slot 1 (`r.b : int`) receives `acc'` = `21` (SUBSEQUENT VARIABLE SHIFT!),
    - Slot 2 (`acc : int`) is completely dropped! -/
theorem counterexample_bug1_preS69_ptr_leak_and_shift :
    let shapes := [hdrRecAB, hdrAcc]
    let names  := ["r", "acc"]
    let hdrVs  := [10, 11, 12]
    let (_em1, rNormPre) := normOnePrimedPreS69 (emptyEmit 30) hdrRecAB boxedRecAB
    let primedPre : PrimedEnv := [("r", rNormPre), ("acc", nextAccVal)]
    let nextPre := buildNextLoopVregsPreS69 names shapes hdrVs false 0 primedPre
    rNormPre = boxedRecAB ∧
    nextPre = [20, 21] ∧
    nextPre.length ≠ hdrVs.length ∧
    nextPre[0]? = some 20 ∧
    nextPre[1]? = some 21 ∧
    nextPre[2]? = none := by
  decide

/-- S69 Fix for Bug Class 1: `normOnePrimedS69` unboxes `#boxed` record `20`
    in canonical slot order into `#agg` with fresh scalar vregs `[30, 31]`,
    emitting `loadField 30 20 0 int` and `loadField 31 20 1 int`. Then
    `buildNextLoopVregsS69` produces `[30, 31, 21]` (exact length 3 = 3),
    no heap pointer leaks into slots `0..1`, and `acc` stays at offset `2`! -/
theorem fix_bug1_s69_unboxes_record_and_preserves_acc_offset :
    let shapes := [hdrRecAB, hdrAcc]
    let names  := ["r", "acc"]
    let hdrVs  := [10, 11, 12]
    match normOnePrimedS69 (emptyEmit 30) hdrRecAB boxedRecAB with
    | .ok (em1, rNorm) =>
        let primed : PrimedEnv := [("r", rNorm), ("acc", nextAccVal)]
        em1.ops = [.loadField 30 20 0 .int, .loadField 31 20 1 .int] ∧
        buildNextLoopVregsS69 names shapes hdrVs false 0 primed = .ok [30, 31, 21] ∧
        varOffset shapes 1 = 2
    | .error _ => False :=
  ⟨rfl, rfl, rfl⟩

/-- S69 Defense-in-Depth for Bug Class 1: even if an unnormalized `#boxed`
    record somehow reached `buildNextLoopVregsS69`, it FAILS CLOSED with
    `.error (.arityMismatch "r" 2 1)` instead of emitting a shifted back-edge! -/
theorem defense_bug1_s69_fail_closed_unnormalized_boxed :
    let shapes := [hdrRecAB, hdrAcc]
    let names  := ["r", "acc"]
    let hdrVs  := [10, 11, 12]
    let primedBad : PrimedEnv := [("r", boxedRecAB), ("acc", nextAccVal)]
    buildNextLoopVregsS69 names shapes hdrVs false 0 primedBad =
      .error (.arityMismatch "r" 2 1) := by
  decide

/-! ### Bug Class 2: `#boxed` Record Header vs. `#agg` Record Primed Update
    (Rightward Variable Shift + Back-Edge Arity Overflow) -/

private def hdrBoxedRec : LowerVal := .boxed 10 recABTy
private def hdrAccAt1   : LowerVal := .val 11 .int
private def aggRecAB    : LowerVal :=
  .agg { slotNames := ["a", "b"], slots := [20, 21], slotTypes := [.int, .int], ty := recABTy }

/-- Pre-S69 Counterexample 2: passing unnormalized `#agg` (2 slots) into a
    `#boxed` header (1 slot) overflows `nextVs` to length 3 ≠ 2 and shifts
    `acc'` from offset 1 to offset 2! -/
theorem counterexample_bug2_preS69_rightward_shift :
    let shapes := [hdrBoxedRec, hdrAccAt1]
    let names  := ["r", "acc"]
    let hdrVs  := [10, 11]
    let primedBad : PrimedEnv := [("r", aggRecAB), ("acc", .val 22 .int)]
    let nextPre := buildNextLoopVregsPreS69 names shapes hdrVs false 0 primedBad
    nextPre = [20, 21, 22] ∧ nextPre.length ≠ hdrVs.length := by
  decide

/-- S69 Fix + Defense for Bug Class 2: `normOnePrimedS69` boxes `#agg` into
    `#boxed 30 recABTy` (1 slot) so `buildNextLoopVregsS69` returns `.ok [30, 22]`,
    and unnormalized `#agg` is rejected fail-closed with `.arityMismatch "r" 1 2`. -/
theorem fix_bug2_s69_boxes_agg_and_fail_closed :
    let shapes := [hdrBoxedRec, hdrAccAt1]
    let names  := ["r", "acc"]
    let hdrVs  := [10, 11]
    let primedBad : PrimedEnv := [("r", aggRecAB), ("acc", .val 22 .int)]
    buildNextLoopVregsS69 names shapes hdrVs false 0 primedBad =
      .error (.arityMismatch "r" 1 2) ∧
    match normOnePrimedS69 (emptyEmit 30) hdrBoxedRec aggRecAB with
    | .ok (em1, rNorm) =>
        em1.ops = [.allocBox 30 [20, 21] recABTy] ∧
        buildNextLoopVregsS69 names shapes hdrVs false 0 [("r", rNorm), ("acc", .val 22 .int)] =
          .ok [30, 22]
    | .error _ => False :=
  ⟨rfl, ⟨rfl, rfl⟩⟩

/-! ### Bug Class 3: Permuted / Non-Canonical Record Field Order Unboxing -/

private def recIntF64Canon : S1Type := .record ["a", "b"] [.int, .f64]
private def recIntF64Perm  : S1Type := .record ["b", "a"] [.f64, .int]

private def hdrCanonRec : LowerVal :=
  .agg { slotNames := ["a", "b"], slots := [10, 11], slotTypes := [.int, .f64], ty := recIntF64Canon }

/-- S69 Slot-Order Unboxing maps canonical target field `"a" : int` to source
    slot `1` and `"b" : f64` to source slot `0` — preventing `f64`/`int` slot
    type corruption on permuted records! -/
theorem fix_bug3_s69_permuted_record_slot_order_unbox :
    match normOnePrimedS69 (emptyEmit 40) hdrCanonRec (.boxed 25 recIntF64Perm) with
    | .ok (em1, .agg ag') =>
        em1.ops = [.loadField 40 25 1 .int, .loadField 41 25 0 .f64] ∧
        ag'.slots = [40, 41] ∧
        ag'.slotNames = ["a", "b"] ∧
        ag'.slotTypes = [.int, .f64]
    | _ => False :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Bug Class 4: Missing Field / Incompatible Record Type Fail-Closed Rejection -/

private def recOnlyATy : S1Type := .record ["a"] [.int]

theorem fix_bug4_s69_missing_field_fail_closed :
    match normOnePrimedS69 (emptyEmit 40) hdrCanonRec (.boxed 25 recOnlyATy) with
    | .error (.missingField "b") => True
    | _ => False :=
  trivial

/-! ### Bug Class 5: 3-Field `#agg` Record + Unwritten Carry-Forward + Trailing Var -/

private def recABCTy : S1Type := .record ["a", "b", "c"] [.int, .int, .int]
private def hdrRecABC : LowerVal :=
  .agg { slotNames := ["a", "b", "c"], slots := [1, 2, 3],
         slotTypes := [.int, .int, .int], ty := recABCTy }

/-- Verifies that when 3-field `#agg` record `r` is updated from `#boxed`,
    unwritten variable `k` carries forward `hdrVs[3] = 4` at exact offset 3,
    and trailing variable `flag` stays at exact offset 4 (whereas pre-S69
    shifts `k` to offset 1 and `flag` to offset 2!). -/
theorem fix_bug5_s69_3field_carry_forward_no_shift :
    let shapes := [hdrRecABC, .val 4 .int, .val 5 .bool]
    let names  := ["r", "k", "flag"]
    let hdrVs  := [1, 2, 3, 4, 5]
    let preBad := buildNextLoopVregsPreS69 names shapes hdrVs false 0
      [("r", .boxed 50 recABCTy), ("flag", .val 51 .bool)]
    preBad = [50, 4, 51] ∧
    preBad.length = 3 ∧
    match normOnePrimedS69 (emptyEmit 60) hdrRecABC (.boxed 50 recABCTy) with
    | .ok (_em1, rNorm) =>
        buildNextLoopVregsS69 names shapes hdrVs false 0
          [("r", rNorm), ("flag", .val 51 .bool)] = .ok [60, 61, 62, 4, 51]
    | .error _ => False :=
  ⟨rfl, rfl, rfl⟩

/-! ### Bug Class 6: Non-Scalar Step Variable Fail-Closed Rejection -/

theorem fix_bug6_s69_non_scalar_step_var_fail_closed :
    let shapes := [hdrRecAB, hdrAcc]
    let names  := ["i", "acc"]
    let hdrVs  := [10, 11, 12]
    buildNextLoopVregsS69 names shapes hdrVs true 99 [("acc", nextAccVal)] =
      .error (.stepVarNonScalar "i" 2) := by
  decide

end ZedVerify.Stage1S69LoopRecordRepAritySound
