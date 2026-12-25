/-
  Wave 39 — Stage 1 S29/S30 Lambda Body-Driven Result Type, Failure-Atom Inference,
  & `#any` Pair-Payload Load Refusal Soundness Proofs.

  Models:
  1. `zed/selfhost/stage1_driver/lower_closure.zed`, `lower_expr.zed`, and `lower_is_ranges.zed`
     (Audit S29 — Body-Driven Lambda Result Type & Failure-Atom Inference):
     - Closure compilation computes the exact return `S1Type` from the lowered lambda body
       (including RC payload tags `#tag(val)` -> `#atomVal(tag, exactPayloadTy)` and failure
       atoms `#outOfBounds` from array indexing and `#notFound` from map lookup) rather than
       pre-lowering syntactic `#any` guessing (`infer_lambda_ret_ty`).
     - Proves body-driven return types are `#any`-payload-free for well-formed bodies, preserve
       taggedness for `#tag(val)`, `T | #outOfBounds`, and `T | #notFound`, and eliminate raw
       `S1_KIND_PAIR*` heap-address leaks at indirect call sites.
  2. `zed/selfhost/stage1_driver/rc_lower.zed` (`emit_load_tagged_pair`, `emit_box_pair_for_ty`)
     and `rc_meta.zed` (`s1_tagged_rc_info`, `s1_type_word_is_rc`)
     (Audit S30 — Refusing `#any` Pair-Payload Loads):
     - Models Perceus heap cells (`S1_KIND_PAIR` + RC payload objects), `rc_inc`, and `rc_drop`.
     - Proves `emitLoadTaggedPairChecked` strictly refuses `#any` or any tagged union containing
       an `#any` payload (`#atomVal(tag, #any)` or `#union([..., #any, ...])`).
     - Proves that for every concrete tagged type, unboxing a boxed `S1_KIND_PAIR` and dropping
       the temporary transport pair guarantees zero payload Use-After-Free (UAF), zero raw
       pair-address leaks, and clean deallocation of the transport pair.
  3. Constructive Negative-Control Counterexamples:
     - Proves what breaks under syntactic `#any` guessing or when the S30 guard is omitted:
       payload UAF on `#ok(str)`, raw pair-address leak on `xs[i]` (`#outOfBounds`) and
       `m.get(k)` (`#notFound`), and UAF on mixed `#ok(str) | #notFound` branches.

  Standalone zero-trust Lean 4 proof (zero imports, zero custom axioms).
-/

namespace ZedVerify.Stage1S29S30LambdaBodyTypeSound

/-! ============================================================================
    PART 1: STAGE 1 TYPE SYSTEM (`S1Type`), FAILURE ATOMS, & RC CLASSIFICATION
    ============================================================================ -/

/-- Interned atom identifier (mirrors `atom_tag_id` in `s1_types.zed`). -/
abbrev AtomId := Nat

/-- Distinguished failure atom `#outOfBounds`. -/
def ATOM_OUT_OF_BOUNDS : AtomId := 1

/-- Distinguished failure atom `#notFound`. -/
def ATOM_NOT_FOUND : AtomId := 2

/-- Representative user-defined payload/sentinel atoms used in examples and counterexamples. -/
def ATOM_OK : AtomId := 10
def ATOM_ERR : AtomId := 11
def ATOM_SOME : AtomId := 12
def ATOM_NONE : AtomId := 13

/-- Runtime tag word `0` reserved for the non-atom hit arm of `T | #outOfBounds` / `T | #notFound`
    (mirrors `RC_KIND[#tagZero]` in `rc_meta.zed` and `rc_lower.zed`). -/
def TAG_NON_ATOM : Nat := 0

/-- Runtime tag word for atom `a`. Always strictly positive (`≥ 1`), so disjoint from `TAG_NON_ATOM`. -/
def atomTagId (a : AtomId) : Nat := a + 1

theorem atomTagId_ne_non_atom (a : AtomId) : atomTagId a ≠ TAG_NON_ATOM := by
  simp [atomTagId, TAG_NON_ATOM]

theorem atomTagId_injective {a b : AtomId} (h : atomTagId a = atomTagId b) : a = b := by
  simp [atomTagId] at h
  exact h

/-- Stage 1 static type subset relevant to closure return types, tagged unions, and Perceus RC. -/
inductive S1Type where
  | anyTy
  | intTy
  | boolTy
  | f64Ty
  | unitTy
  | strTy
  | arrayTy (elem : S1Type)
  | mapTy (key : S1Type) (val : S1Type)
  | structTy (sid : Nat)
  | atomTy (a : AtomId)
  | atomValTy (a : AtomId) (payload : S1Type)
  | unionTy (members : List S1Type)
  | fnTy (params : List S1Type) (ret : S1Type)
  deriving Repr

/-- Structural decidable equality for `S1Type` (explicitly defined for nested `List S1Type`). -/
def beqS1Type : S1Type → S1Type → Bool
  | .anyTy, .anyTy => true
  | .intTy, .intTy => true
  | .boolTy, .boolTy => true
  | .f64Ty, .f64Ty => true
  | .unitTy, .unitTy => true
  | .strTy, .strTy => true
  | .arrayTy e1, .arrayTy e2 => beqS1Type e1 e2
  | .mapTy k1 v1, .mapTy k2 v2 => beqS1Type k1 k2 && beqS1Type v1 v2
  | .structTy s1, .structTy s2 => s1 == s2
  | .atomTy a1, .atomTy a2 => a1 == a2
  | .atomValTy a1 p1, .atomValTy a2 p2 => a1 == a2 && beqS1Type p1 p2
  | .unionTy ms1, .unionTy ms2 => beqS1TypeList ms1 ms2
  | .fnTy ps1 r1, .fnTy ps2 r2 => beqS1TypeList ps1 ps2 && beqS1Type r1 r2
  | _, _ => false
where
  beqS1TypeList : List S1Type → List S1Type → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqS1Type x y && beqS1TypeList xs ys
    | _, _ => false

instance : BEq S1Type where
  beq := beqS1Type

/-- Returns `true` iff `ty` has a 2-word tagged representation (`#tagged(tv, pv, ty)`),
    which is heap-boxed into an `S1_KIND_PAIR` when passed across a 1-word ABI boundary
    (matches `s1_type_is_tagged` in `s1_types.zed`). Note: `#any` is NOT tagged! -/
def isTagged : S1Type → Bool
  | .atomTy _ => true
  | .atomValTy _ _ => true
  | .unionTy _ => true
  | _ => false

/-- Returns `true` iff a single 64-bit boxed word of static type `ty` holds a Perceus RC pointer
    (matches `s1_type_word_is_rc` in `rc_meta.zed:159-183`).
    Crucially, `wordIsRc .anyTy = false` — which is why `#atomVal(tag, #any)` causes RC omission! -/
def wordIsRc : S1Type → Bool
  | .strTy => true
  | .arrayTy _ => true
  | .mapTy _ _ => true
  | .structTy _ => true
  | .fnTy _ _ => true
  | .atomTy _ => true
  | .atomValTy _ _ => true
  | .unionTy _ => true
  | _ => false

/-- Returns `true` iff `ty` is `#any` or contains `#any` in a tagged payload or union member
    (the exact condition refused by S30 for `S1_KIND_PAIR` payload loads). -/
def hasAnyPayload : S1Type → Bool
  | .anyTy => true
  | .atomValTy _ p => hasAnyPayload p
  | .unionTy ms => hasAnyPayloadList ms
  | _ => false
where
  hasAnyPayloadList : List S1Type → Bool
    | [] => false
    | m :: ms => hasAnyPayload m || hasAnyPayloadList ms

/-- S30 admissibility predicate: a type is admissible for `emit_load_tagged_pair` iff it is
    tagged AND contains no `#any` in any member or `#atomVal` payload. -/
def isConcretePairType (ty : S1Type) : Bool :=
  isTagged ty && !hasAnyPayload ty

/-- Flattens a type into its top-level union member list (matches `s1_union_members_env`). -/
def unionMembers : S1Type → List S1Type
  | .unionTy ms => ms
  | t => [t]

/-- Returns `true` iff `ty` is the top-level `#any` type. -/
def isAnyTy : S1Type → Bool
  | .anyTy => true
  | _ => false

theorem isAnyTy_false_of_ne {t : S1Type} (h : t ≠ .anyTy) : isAnyTy t = false := by
  cases t with
  | anyTy => exact absurd rfl h
  | _ => rfl

theorem isAnyTy_false_of_hasAnyPayload_false {t : S1Type} (h : hasAnyPayload t = false) :
    isAnyTy t = false := by
  cases t with
  | anyTy => simp [hasAnyPayload] at h
  | _ => rfl

/-- Merges two types into a flat union (matches `s1_union_merge` in `s1_types.zed`).
    If either side is `#any`, merges conservatively to `#any`. -/
def unionMerge (t1 t2 : S1Type) : S1Type :=
  if isAnyTy t1 || isAnyTy t2 then .anyTy
  else if t1 == t2 then t1
  else .unionTy (unionMembers t1 ++ unionMembers t2)

theorem hasAnyPayloadList_append (xs ys : List S1Type) :
    hasAnyPayload.hasAnyPayloadList (xs ++ ys) =
      (hasAnyPayload.hasAnyPayloadList xs || hasAnyPayload.hasAnyPayloadList ys) := by
  induction xs with
  | nil => simp [hasAnyPayload.hasAnyPayloadList]
  | cons x xs ih =>
    simp [hasAnyPayload.hasAnyPayloadList, ih, Bool.or_assoc]

theorem hasAnyPayloadList_unionMembers (t : S1Type) :
    hasAnyPayload.hasAnyPayloadList (unionMembers t) = hasAnyPayload t := by
  cases t with
  | unionTy ms => rfl
  | _ => simp [unionMembers, hasAnyPayload.hasAnyPayloadList]

theorem unionMerge_preserves_no_any_payload {t1 t2 : S1Type}
    (h1 : hasAnyPayload t1 = false) (h2 : hasAnyPayload t2 = false) :
    hasAnyPayload (unionMerge t1 t2) = false := by
  have ha1 := isAnyTy_false_of_hasAnyPayload_false h1
  have ha2 := isAnyTy_false_of_hasAnyPayload_false h2
  unfold unionMerge
  simp only [ha1, ha2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · exact h1
  · simp [hasAnyPayload, hasAnyPayloadList_append, hasAnyPayloadList_unionMembers, h1, h2]

theorem isTagged_of_beq_atom {t : S1Type} {a : AtomId} (h : (t == .atomTy a) = true) :
    isTagged t = true := by
  cases t <;> simp [BEq.beq, beqS1Type] at h <;> rfl

theorem unionMerge_isTagged_of_right_atom (t : S1Type) (a : AtomId)
    (ht : t ≠ .anyTy) :
    isTagged (unionMerge t (.atomTy a)) = true := by
  have ha := isAnyTy_false_of_ne ht
  unfold unionMerge
  rw [ha]
  simp only [isAnyTy, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hEq
    exact isTagged_of_beq_atom hEq
  · rfl

theorem unionMerge_isTagged_of_left_tagged {t1 t2 : S1Type}
    (h1 : isTagged t1 = true) (h2 : t2 ≠ .anyTy) :
    isTagged (unionMerge t1 t2) = true := by
  have ha1 : isAnyTy t1 = false := by cases t1 <;> simp [isTagged] at h1 <;> rfl
  have ha2 := isAnyTy_false_of_ne h2
  unfold unionMerge
  simp only [ha1, ha2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · exact h1
  · rfl

/-! ============================================================================
    PART 2: PERCEUS `TaggedRcInfo` PREDICATE & EXACTNESS
    ============================================================================ -/

/-- Exact Perceus RC predicate for the payload word of a tagged union `ty` given runtime tag `tv`
    (models `s1_tagged_rc_info` + `s1_pair_enc_from_tagged` in `rc_meta.zed:212-275`).
    - For `tv == TAG_NON_ATOM` (`0`), returns `true` iff some non-atom member in `unionMembers ty`
      has `wordIsRc m = true`.
    - For `tv == atomTagId a`, returns `true` iff some `atomValTy a p` in `unionMembers ty` has
      `wordIsRc p = true`.
    - Bare `atomTy a` always carries payload `0` (NULL), so returns `false`. -/
def memberTagIsRc (tv : Nat) : S1Type → Bool
  | .atomTy _ => false
  | .atomValTy a p => (tv == atomTagId a) && wordIsRc p
  | .unionTy _ => false
  | m => (tv == TAG_NON_ATOM) && wordIsRc m

def taggedRcPredicate (ty : S1Type) (tv : Nat) : Bool :=
  (unionMembers ty).any (memberTagIsRc tv)

theorem taggedRcPredicate_any_false (tv : Nat) :
    taggedRcPredicate .anyTy tv = false := by
  simp [taggedRcPredicate, unionMembers, memberTagIsRc, wordIsRc]

theorem taggedRcPredicate_atomVal_any_false (a : AtomId) (tv : Nat) :
    taggedRcPredicate (.atomValTy a .anyTy) tv = false := by
  simp [taggedRcPredicate, unionMembers, memberTagIsRc, wordIsRc]

theorem taggedRcPredicate_atomVal_rc_true (a : AtomId) (p : S1Type)
    (hp : wordIsRc p = true) :
    taggedRcPredicate (.atomValTy a p) (atomTagId a) = true := by
  simp [taggedRcPredicate, unionMembers, memberTagIsRc, hp]

theorem taggedRcPredicate_bare_atom_false (a : AtomId) (tv : Nat) :
    taggedRcPredicate (.atomTy a) tv = false := by
  simp [taggedRcPredicate, unionMembers, memberTagIsRc]

/-- Exactness for `T | #outOfBounds` and `T | #notFound` unions:
    - On hit (`tv = TAG_NON_ATOM`), `taggedRcPredicate` equals `wordIsRc t`.
    - On miss (`tv = atomTagId failAtom`), `taggedRcPredicate` is `false` (when `t` is non-tagged). -/
theorem taggedRcPredicate_fallible_hit (t : S1Type) (failAtom : AtomId)
    (hNonTagged : isTagged t = false) (hNotAny : t ≠ .anyTy) :
    taggedRcPredicate (unionMerge t (.atomTy failAtom)) TAG_NON_ATOM = wordIsRc t := by
  cases t with
  | anyTy => contradiction
  | atomTy _ => simp [isTagged] at hNonTagged
  | atomValTy _ _ => simp [isTagged] at hNonTagged
  | unionTy _ => simp [isTagged] at hNonTagged
  | intTy | boolTy | f64Ty | unitTy | strTy | arrayTy _ | mapTy _ _ | structTy _ | fnTy _ _ =>
    simp [unionMerge, isAnyTy, BEq.beq, beqS1Type, taggedRcPredicate, unionMembers, memberTagIsRc,
      wordIsRc, TAG_NON_ATOM]

theorem taggedRcPredicate_fallible_miss (t : S1Type) (failAtom : AtomId)
    (hNonTagged : isTagged t = false) (hNotAny : t ≠ .anyTy) :
    taggedRcPredicate (unionMerge t (.atomTy failAtom)) (atomTagId failAtom) = false := by
  cases t with
  | anyTy => contradiction
  | atomTy _ => simp [isTagged] at hNonTagged
  | atomValTy _ _ => simp [isTagged] at hNonTagged
  | unionTy _ => simp [isTagged] at hNonTagged
  | intTy | boolTy | f64Ty | unitTy | strTy | arrayTy _ | mapTy _ _ | structTy _ | fnTy _ _ =>
    simp [unionMerge, isAnyTy, BEq.beq, beqS1Type, taggedRcPredicate, unionMembers, memberTagIsRc,
      atomTagId, TAG_NON_ATOM]

/-- Exactness for `#tag(rc_val) | #failAtom` (e.g., `#ok(str) | #notFound`):
    - On `#tag(rc_val)` (`tv = atomTagId a`), `taggedRcPredicate` equals `wordIsRc p`.
    - On `#failAtom` (`tv = atomTagId f`, `f ≠ a`), `taggedRcPredicate` is `false`. -/
theorem taggedRcPredicate_atomVal_union_hit (a f : AtomId) (p : S1Type) :
    taggedRcPredicate (unionMerge (.atomValTy a p) (.atomTy f)) (atomTagId a) = wordIsRc p := by
  simp [unionMerge, isAnyTy, BEq.beq, beqS1Type, taggedRcPredicate, unionMembers, memberTagIsRc]

theorem taggedRcPredicate_atomVal_union_miss (a f : AtomId) (p : S1Type) (hne : f ≠ a) :
    taggedRcPredicate (unionMerge (.atomValTy a p) (.atomTy f)) (atomTagId f) = false := by
  simp [unionMerge, isAnyTy, BEq.beq, beqS1Type, taggedRcPredicate, unionMembers, memberTagIsRc,
    atomTagId, hne]

/-! ============================================================================
    PART 3: PERCEUS HEAP MODEL (`S1_KIND_PAIR`, `rc_inc`, `rc_drop`, UAF)
    ============================================================================ -/

/-- Heap address identifier. -/
abbrev Addr := Nat

/-- Single 64-bit SSA word value at runtime. -/
inductive WordVal where
  | wScalar (n : Int)
  | wPayloadPtr (addr : Addr)
  | wPairPtr (addr : Addr)
  deriving DecidableEq, Repr

/-- Perceus-managed heap object kinds (`S1_KIND_BOX`/`#str`/`#array` vs `S1_KIND_PAIR`). -/
inductive HeapObj where
  | payloadObj (kindTag : Nat) (val : Int)
  | pairObj (tagWord : Nat) (payWord : WordVal) (payRcPred : Nat → Bool)

/-- Reference-counted heap cell (`rc = 0` means freed; `rc > 0` means live). -/
structure HeapCell where
  rc : Nat
  obj : HeapObj

/-- Heap memory mapping addresses to optional RC cells. -/
abbrev Heap := Addr → Option HeapCell

/-- Address `a` is live in heap `h` iff it maps to a cell with `rc > 0`. -/
def isLive (h : Heap) (a : Addr) : Prop :=
  ∃ c, h a = some c ∧ c.rc > 0

/-- Exact reference count of address `a` in heap `h` (`0` if unallocated or freed). -/
def refCount (h : Heap) (a : Addr) : Nat :=
  match h a with
  | some c => c.rc
  | none => 0

theorem isLive_iff_refCount_pos (h : Heap) (a : Addr) :
    isLive h a ↔ refCount h a > 0 := by
  unfold isLive refCount
  cases h a with
  | none => simp
  | some c => simp

/-- Functional heap update at address `a`. -/
def heapSet (h : Heap) (a : Addr) (cell : HeapCell) : Heap :=
  fun x => if x == a then some cell else h x

theorem heapSet_same (h : Heap) (a : Addr) (c : HeapCell) :
    heapSet h a c a = some c := by
  simp [heapSet]

theorem heapSet_other (h : Heap) (a x : Addr) (c : HeapCell) (hne : x ≠ a) :
    heapSet h a c x = h x := by
  simp [heapSet, hne]

/-- Perceus `s1_rc_dup` on a single heap address (increments `rc` by 1 if allocated and live). -/
def rcIncAddr (h : Heap) (a : Addr) : Heap :=
  match h a with
  | some c => if c.rc > 0 then heapSet h a { c with rc := c.rc + 1 } else h
  | none => h

/-- Perceus `s1_rc_dup` on a runtime word. -/
def rcIncWord (h : Heap) : WordVal → Heap
  | .wScalar _ => h
  | .wPayloadPtr a => rcIncAddr h a
  | .wPairPtr a => rcIncAddr h a

/-- Perceus `s1_rc_drop` on a payload address (decrements `rc` by 1; frees at `0`). -/
def rcDropAddr (h : Heap) (a : Addr) : Heap :=
  match h a with
  | some c => heapSet h a { c with rc := c.rc - 1 }
  | none => h

/-- Perceus `s1_rc_drop` on a word. -/
def rcDropWord (h : Heap) : WordVal → Heap
  | .wScalar _ => h
  | .wPayloadPtr a => rcDropAddr h a
  | .wPairPtr a => rcDropAddr h a

/-- Perceus `s1_rc_drop` on an `S1_KIND_PAIR` heap object at `pairAddr`:
    decrements `pairAddr.rc`; when `pairAddr.rc` reaches `0` (freed), if `payRcPred tagWord`
    is `true`, drops the owned payload word `payWord` as well! -/
def rcDropPair (h : Heap) (pairAddr : Addr) : Heap :=
  match h pairAddr with
  | some c =>
    let newRc := c.rc - 1
    let h1 := heapSet h pairAddr { c with rc := newRc }
    if newRc == 0 then
      match c.obj with
      | .pairObj tv pv payRcPred =>
        if payRcPred tv then rcDropWord h1 pv else h1
      | .payloadObj _ _ => h1
    else
      h1
  | none => h

/-- Boxes a 2-word `#tagged(tv, pv, ty)` into a fresh `S1_KIND_PAIR` heap object at `freshAddr`
    with `rc = 1` and exact Perceus payload predicate `taggedRcPredicate ty`
    (models `emit_box_pair_for_ty` / `s1_box_pair_rc` in `rc_lower.zed:111-126`). -/
def boxTaggedPair (h : Heap) (freshAddr : Addr) (tv : Nat) (pv : WordVal) (ty : S1Type) : Heap :=
  heapSet h freshAddr { rc := 1, obj := .pairObj tv pv (taggedRcPredicate ty) }

theorem rcIncAddr_refCount_same (h : Heap) (a : Addr) (c : HeapCell)
    (ha : h a = some c) (hLive : c.rc > 0) :
    refCount (rcIncAddr h a) a = c.rc + 1 := by
  simp [rcIncAddr, ha, hLive, refCount, heapSet]

theorem rcIncAddr_other (h : Heap) (a x : Addr) (hne : x ≠ a) :
    rcIncAddr h a x = h x := by
  unfold rcIncAddr
  cases h a with
  | none => rfl
  | some c =>
    dsimp only
    split
    · exact heapSet_other h a x { c with rc := c.rc + 1 } hne
    · rfl

theorem rcDropAddr_refCount_same (h : Heap) (a : Addr) (c : HeapCell)
    (ha : h a = some c) :
    refCount (rcDropAddr h a) a = c.rc - 1 := by
  simp [rcDropAddr, ha, refCount, heapSet]

theorem rcDropAddr_other (h : Heap) (a x : Addr) (hne : x ≠ a) :
    rcDropAddr h a x = h x := by
  unfold rcDropAddr
  cases h a with
  | none => rfl
  | some c => exact heapSet_other h a x { c with rc := c.rc - 1 } hne

/-! ============================================================================
    PART 4: S30 CHECKED PAIR-PAYLOAD LOAD (`emitLoadTaggedPairChecked`)
    ============================================================================ -/

/-- Compile/runtime error kinds for pair-payload loading. -/
inductive PairLoadErr where
  | anyPairPayloadLoadRefused
  | invalidPairPointer
  deriving DecidableEq, Repr

/-- **S30 Checked Pair-Payload Load (`emitLoadTaggedPairChecked`)**:
    Strictly refuses `#any` or any tagged type containing an `#any` payload (`!isConcretePairType ty`).
    For concrete tagged types, loads `(tv, pv)` from the live `S1_KIND_PAIR` at `pairAddr` and
    emits `rc_inc` on `pv` iff `taggedRcPredicate ty tv = true`. -/
def emitLoadTaggedPairChecked (h : Heap) (pairAddr : Addr) (ty : S1Type) :
    Except PairLoadErr (Heap × Nat × WordVal) :=
  if !isConcretePairType ty then
    .error .anyPairPayloadLoadRefused
  else
    match h pairAddr with
    | some c =>
      if c.rc == 0 then
        .error .invalidPairPointer
      else
        match c.obj with
        | .pairObj tv pv _ =>
          let h' := if taggedRcPredicate ty tv then rcIncWord h pv else h
          .ok (h', tv, pv)
        | .payloadObj _ _ => .error .invalidPairPointer
    | none => .error .invalidPairPointer

/-- **Unsound Unchecked Pair-Payload Load (`emitLoadTaggedPairUnchecked`)** (for negative controls):
    Omits the S30 `!isConcretePairType ty` guard and blindly applies `taggedRcPredicate ty tv`. -/
def emitLoadTaggedPairUnchecked (h : Heap) (pairAddr : Addr) (ty : S1Type) :
    Except PairLoadErr (Heap × Nat × WordVal) :=
  match h pairAddr with
  | some c =>
    if c.rc == 0 then
      .error .invalidPairPointer
    else
      match c.obj with
      | .pairObj tv pv _ =>
        let h' := if taggedRcPredicate ty tv then rcIncWord h pv else h
        .ok (h', tv, pv)
      | .payloadObj _ _ => .error .invalidPairPointer
  | none => .error .invalidPairPointer

/-- **Master Theorem S30-A (`s30_refuses_any_pair_payload_load`)**:
    `emitLoadTaggedPairChecked` strictly refuses `#any` and every type containing an `#any`
    payload (`hasAnyPayload ty = true`). -/
theorem s30_refuses_any_pair_payload_load (h : Heap) (pairAddr : Addr) (ty : S1Type)
    (hBad : ty = .anyTy ∨ hasAnyPayload ty = true) :
    emitLoadTaggedPairChecked h pairAddr ty = .error .anyPairPayloadLoadRefused := by
  have hAny : hasAnyPayload ty = true := by
    cases hBad with
    | inl hEq => rw [hEq]; rfl
    | inr hP => exact hP
  simp [emitLoadTaggedPairChecked, isConcretePairType, hAny]

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.s30_refuses_any_pair_payload_load' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.s30_refuses_any_pair_payload_load

/-- **Master Theorem S30-B (`s30_checked_pair_load_zero_uaf`)**:
    For any live `S1_KIND_PAIR` (`rc = 1`) holding `(tv, wPayloadPtr payloadAddr)` with a live
    RC payload (`payloadAddr ≠ pairAddr`, `refCount h payloadAddr = r ≥ 1`) and concrete tagged
    type `ty` whose `taggedRcPredicate ty tv = true`:
    1. `emitLoadTaggedPairChecked h pairAddr ty` succeeds with `(h1, tv, wPayloadPtr payloadAddr)`.
    2. After dropping the temporary transport pair `h2 := rcDropPair h1 pairAddr`:
       - `refCount h2 payloadAddr = r` (exact RC preservation: `rc + 1 - 1 = rc ≥ 1`, **ZERO UAF!**),
       - `isLive h2 payloadAddr` holds, AND
       - `refCount h2 pairAddr = 0` (transport pair cleanly freed, zero pair leak!). -/
theorem s30_checked_pair_load_zero_uaf
    (h : Heap) (pairAddr payloadAddr : Addr) (tv : Nat) (ty : S1Type)
    (payCell : HeapCell) (pairPred : Nat → Bool)
    (hConcrete : isConcretePairType ty = true)
    (hRcTag : taggedRcPredicate ty tv = true)
    (hPairPred : pairPred tv = true)
    (hNe : payloadAddr ≠ pairAddr)
    (hPair : h pairAddr = some { rc := 1, obj := .pairObj tv (.wPayloadPtr payloadAddr) pairPred })
    (hPay : h payloadAddr = some payCell)
    (hPayLive : payCell.rc > 0) :
    ∃ h1,
      emitLoadTaggedPairChecked h pairAddr ty = .ok (h1, tv, .wPayloadPtr payloadAddr) ∧
      let h2 := rcDropPair h1 pairAddr
      refCount h2 payloadAddr = payCell.rc ∧
      isLive h2 payloadAddr ∧
      refCount h2 pairAddr = 0 := by
  refine ⟨rcIncAddr h payloadAddr, ?_, ?_, ?_, ?_⟩
  · simp [emitLoadTaggedPairChecked, hConcrete, hPair, hRcTag, rcIncWord]
  · -- After rcIncAddr on payloadAddr, pairAddr is unchanged (`rc = 1`), payloadAddr has `rc + 1`.
    have hPair1 : rcIncAddr h payloadAddr pairAddr =
        some { rc := 1, obj := .pairObj tv (.wPayloadPtr payloadAddr) pairPred } := by
      rw [rcIncAddr_other h payloadAddr pairAddr (Ne.symm hNe), hPair]
    have hPay1 : rcIncAddr h payloadAddr payloadAddr =
        some { payCell with rc := payCell.rc + 1 } := by
      simp [rcIncAddr, hPay, hPayLive, heapSet]
    -- Dropping pairAddr sets pairAddr.rc = 0 and calls rcDropAddr on payloadAddr.
    simp only [rcDropPair, hPair1, Nat.sub_self, beq_self_eq_true, ↓reduceIte, hPairPred,
      rcDropWord, rcDropAddr]
    rw [heapSet_other (rcIncAddr h payloadAddr) pairAddr payloadAddr _ hNe, hPay1]
    simp [refCount, heapSet]
  · have hPair1 : rcIncAddr h payloadAddr pairAddr =
        some { rc := 1, obj := .pairObj tv (.wPayloadPtr payloadAddr) pairPred } := by
      rw [rcIncAddr_other h payloadAddr pairAddr (Ne.symm hNe), hPair]
    have hPay1 : rcIncAddr h payloadAddr payloadAddr =
        some { payCell with rc := payCell.rc + 1 } := by
      simp [rcIncAddr, hPay, hPayLive, heapSet]
    rw [isLive_iff_refCount_pos]
    simp only [rcDropPair, hPair1, Nat.sub_self, beq_self_eq_true, ↓reduceIte, hPairPred,
      rcDropWord, rcDropAddr]
    rw [heapSet_other (rcIncAddr h payloadAddr) pairAddr payloadAddr _ hNe, hPay1]
    simp [refCount, heapSet, hPayLive]
  · have hPair1 : rcIncAddr h payloadAddr pairAddr =
        some { rc := 1, obj := .pairObj tv (.wPayloadPtr payloadAddr) pairPred } := by
      rw [rcIncAddr_other h payloadAddr pairAddr (Ne.symm hNe), hPair]
    have hPay1 : rcIncAddr h payloadAddr payloadAddr =
        some { payCell with rc := payCell.rc + 1 } := by
      simp [rcIncAddr, hPay, hPayLive, heapSet]
    simp only [rcDropPair, hPair1, Nat.sub_self, beq_self_eq_true, ↓reduceIte, hPairPred,
      rcDropWord, rcDropAddr]
    rw [heapSet_other (rcIncAddr h payloadAddr) pairAddr payloadAddr _ hNe, hPay1]
    simp [refCount, heapSet, Ne.symm hNe]

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.s30_checked_pair_load_zero_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.s30_checked_pair_load_zero_uaf

/-- **Theorem S30-C (`s30_checked_pair_load_scalar_or_failure_atom_safe`)**:
    When a live `S1_KIND_PAIR` (`rc = 1`) carries a scalar or bare failure atom (`#outOfBounds` /
    `#notFound` with `pv = wScalar n`) and `taggedRcPredicate ty tv = false` and `pairPred tv = false`,
    `emitLoadTaggedPairChecked` succeeds without touching any other heap cell, and `rcDropPair`
    cleanly frees `pairAddr` while leaving all other heap addresses untouched. -/
theorem s30_checked_pair_load_scalar_or_failure_atom_safe
    (h : Heap) (pairAddr : Addr) (tv : Nat) (n : Int) (ty : S1Type)
    (pairPred : Nat → Bool)
    (hConcrete : isConcretePairType ty = true)
    (hNotRcTag : taggedRcPredicate ty tv = false)
    (hPairPred : pairPred tv = false)
    (hPair : h pairAddr = some { rc := 1, obj := .pairObj tv (.wScalar n) pairPred }) :
    emitLoadTaggedPairChecked h pairAddr ty = .ok (h, tv, .wScalar n) ∧
    refCount (rcDropPair h pairAddr) pairAddr = 0 ∧
    (∀ x, x ≠ pairAddr → rcDropPair h pairAddr x = h x) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [emitLoadTaggedPairChecked, hConcrete, hPair, hNotRcTag]
  · simp [rcDropPair, hPair, hPairPred, refCount, heapSet]
  · intro x hne
    simp [rcDropPair, hPair, hPairPred, heapSet, hne]

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.s30_checked_pair_load_scalar_or_failure_atom_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.s30_checked_pair_load_scalar_or_failure_atom_safe

/-! ============================================================================
    PART 5: S29 LAMBDA BODY-DRIVEN RESULT TYPE & FAILURE-ATOM INFERENCE
    ============================================================================ -/

/-- Lambda body AST subset covering scalars, RC payloads, `#tag(val)` constructors, bare atoms,
    fallible array indexing (`#outOfBounds`), fallible map lookup (`#notFound`), and branches. -/
inductive LamBody where
  | litInt (n : Int)
  | litBool (b : Bool)
  | litStr (addr : Addr)
  | param (idx : Nat)
  | bareAtom (a : AtomId)
  | tagCtor (a : AtomId) (payload : LamBody)
  | arrIndex (arr : LamBody) (inBounds : Bool) (hitVal : WordVal)
  | mapGet (mp : LamBody) (found : Bool) (hitVal : WordVal)
  | ifElse (cond : Bool) (thenB : LamBody) (elseB : LamBody)
  deriving Repr

/-- Lookup parameter type in `paramTys` (defaults to `.anyTy` if out of range). -/
def lookupParamTy (paramTys : List S1Type) (idx : Nat) : S1Type :=
  match paramTys[idx]? with
  | some t => t
  | none => .anyTy

/-- **S29 Body-Driven Closure Return Type Inference (`inferBodyDrivenRetTy`)**:
    Computes the exact `S1Type` from the lowered lambda body under resolved parameter types
    `paramTys`, preserving:
    - exact RC payload types in `#tag(val)` -> `atomValTy a (inferBodyDrivenRetTy paramTys e)`,
    - exact `#outOfBounds` failure atom on array indexing `xs[i]` -> `unionMerge elemTy (.atomTy ATOM_OUT_OF_BOUNDS)`,
    - exact `#notFound` failure atom on map lookup `m.get(k)` -> `unionMerge valTy (.atomTy ATOM_NOT_FOUND)`,
    - exact union merge across `if`/`else` branches. -/
def inferBodyDrivenRetTy (paramTys : List S1Type) : LamBody → S1Type
  | .litInt _ => .intTy
  | .litBool _ => .boolTy
  | .litStr _ => .strTy
  | .param idx => lookupParamTy paramTys idx
  | .bareAtom a => .atomTy a
  | .tagCtor a payload => .atomValTy a (inferBodyDrivenRetTy paramTys payload)
  | .arrIndex arr _ _ =>
    match inferBodyDrivenRetTy paramTys arr with
    | .arrayTy elem => unionMerge elem (.atomTy ATOM_OUT_OF_BOUNDS)
    | _ => .anyTy
  | .mapGet mp _ _ =>
    match inferBodyDrivenRetTy paramTys mp with
    | .mapTy _ val => unionMerge val (.atomTy ATOM_NOT_FOUND)
    | _ => .anyTy
  | .ifElse _ thenB elseB =>
    unionMerge (inferBodyDrivenRetTy paramTys thenB) (inferBodyDrivenRetTy paramTys elseB)

/-- **Legacy Pre-S29 Syntactic `#any` Guessing (`inferSyntacticGuessRetTy`)**:
    Faithfully models the buggy pre-S29 `infer_lambda_ret_ty` in `lower_is_ranges.zed`:
    - `#tag(val)` guesses `#atomVal(a, #any)` (lines 279 & 399 of `lower_is_ranges.zed`!),
    - `arrIndex` and `mapGet` are unhandled and abort to `#any`! -/
def inferSyntacticGuessRetTy (paramTys : List S1Type) : LamBody → S1Type
  | .litInt _ => .intTy
  | .litBool _ => .boolTy
  | .litStr _ => .strTy
  | .param idx => lookupParamTy paramTys idx
  | .bareAtom a => .atomTy a
  | .tagCtor a _ => .atomValTy a .anyTy
  | .arrIndex _ _ _ => .anyTy
  | .mapGet _ _ _ => .anyTy
  | .ifElse _ thenB elseB =>
    unionMerge (inferSyntacticGuessRetTy paramTys thenB) (inferSyntacticGuessRetTy paramTys elseB)

/-- Well-typedness predicate on `LamBody` ensuring every parameter is `#any`-free and every
    `arrIndex`/`mapGet` operates on a concrete non-tagged `arrayTy`/`mapTy` with `#any`-free
    element/value types (and `tagCtor` payloads are non-`#any`). -/
inductive WellTypedBody (paramTys : List S1Type) : LamBody → Prop where
  | litInt (n : Int) : WellTypedBody paramTys (.litInt n)
  | litBool (b : Bool) : WellTypedBody paramTys (.litBool b)
  | litStr (a : Addr) : WellTypedBody paramTys (.litStr a)
  | param (idx : Nat) (hNoAny : hasAnyPayload (lookupParamTy paramTys idx) = false) :
      WellTypedBody paramTys (.param idx)
  | bareAtom (a : AtomId) : WellTypedBody paramTys (.bareAtom a)
  | tagCtor (a : AtomId) (e : LamBody) (he : WellTypedBody paramTys e) :
      WellTypedBody paramTys (.tagCtor a e)
  | arrIndex (arr : LamBody) (inBounds : Bool) (hitVal : WordVal) (elem : S1Type)
      (hArr : inferBodyDrivenRetTy paramTys arr = .arrayTy elem)
      (hElemNoAny : hasAnyPayload elem = false) :
      WellTypedBody paramTys (.arrIndex arr inBounds hitVal)
  | mapGet (mp : LamBody) (found : Bool) (hitVal : WordVal) (k v : S1Type)
      (hMap : inferBodyDrivenRetTy paramTys mp = .mapTy k v)
      (hValNoAny : hasAnyPayload v = false) :
      WellTypedBody paramTys (.mapGet mp found hitVal)
  | ifElse (c : Bool) (t e : LamBody)
      (ht : WellTypedBody paramTys t) (he : WellTypedBody paramTys e) :
      WellTypedBody paramTys (.ifElse c t e)

/-- **Master Theorem S29-A (`s29_body_driven_no_any_payload`)**:
    For every well-typed lambda body `b`, S29 body-driven result type inference NEVER produces
    `#any` or any `#atomVal(_, #any)` / union containing `#any`! -/
theorem s29_body_driven_no_any_payload (paramTys : List S1Type) (b : LamBody)
    (hwt : WellTypedBody paramTys b) :
    hasAnyPayload (inferBodyDrivenRetTy paramTys b) = false := by
  induction hwt with
  | litInt _ => rfl
  | litBool _ => rfl
  | litStr _ => rfl
  | param _ hNoAny => exact hNoAny
  | bareAtom _ => rfl
  | tagCtor _ _ _ ih => exact ih
  | arrIndex _ _ _ elem hArr hElemNoAny =>
    simp only [inferBodyDrivenRetTy, hArr]
    exact unionMerge_preserves_no_any_payload hElemNoAny rfl
  | mapGet _ _ _ k v hMap hValNoAny =>
    simp only [inferBodyDrivenRetTy, hMap]
    exact unionMerge_preserves_no_any_payload hValNoAny rfl
  | ifElse _ _ _ _ _ ihT ihE =>
    simp only [inferBodyDrivenRetTy]
    exact unionMerge_preserves_no_any_payload ihT ihE

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_body_driven_no_any_payload' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_body_driven_no_any_payload

/-- **Master Theorem S29-B (`s29_body_driven_tagged_forms_admissible`)**:
    S29 body-driven inference guarantees `isConcretePairType = true` (both `isTagged = true` and
    `hasAnyPayload = false`) for:
    1. Every `#tag(val)` constructor with a well-typed payload.
    2. Every fallible array index `arr[i]` on `[elem]` (carrying `#outOfBounds`).
    3. Every fallible map lookup `mp.get(k)` on `Map(k, v)` (carrying `#notFound`). -/
theorem s29_body_driven_tagCtor_admissible (paramTys : List S1Type) (a : AtomId) (e : LamBody)
    (he : WellTypedBody paramTys e) :
    isConcretePairType (inferBodyDrivenRetTy paramTys (.tagCtor a e)) = true := by
  have hNoAny := s29_body_driven_no_any_payload paramTys e he
  simp [isConcretePairType, isTagged, hasAnyPayload, inferBodyDrivenRetTy, hNoAny]

theorem s29_body_driven_arrIndex_admissible (paramTys : List S1Type)
    (arr : LamBody) (inBounds : Bool) (hitVal : WordVal) (elem : S1Type)
    (hArr : inferBodyDrivenRetTy paramTys arr = .arrayTy elem)
    (hElemNoAny : hasAnyPayload elem = false) :
    isConcretePairType (inferBodyDrivenRetTy paramTys (.arrIndex arr inBounds hitVal)) = true := by
  have hNeAny : elem ≠ .anyTy := by
    intro hEq; rw [hEq] at hElemNoAny; simp [hasAnyPayload] at hElemNoAny
  have hNoAny : hasAnyPayload (unionMerge elem (.atomTy ATOM_OUT_OF_BOUNDS)) = false :=
    unionMerge_preserves_no_any_payload hElemNoAny rfl
  have hTag : isTagged (unionMerge elem (.atomTy ATOM_OUT_OF_BOUNDS)) = true :=
    unionMerge_isTagged_of_right_atom elem ATOM_OUT_OF_BOUNDS hNeAny
  simp [isConcretePairType, inferBodyDrivenRetTy, hArr, hTag, hNoAny]

theorem s29_body_driven_mapGet_admissible (paramTys : List S1Type)
    (mp : LamBody) (found : Bool) (hitVal : WordVal) (k v : S1Type)
    (hMap : inferBodyDrivenRetTy paramTys mp = .mapTy k v)
    (hValNoAny : hasAnyPayload v = false) :
    isConcretePairType (inferBodyDrivenRetTy paramTys (.mapGet mp found hitVal)) = true := by
  have hNeAny : v ≠ .anyTy := by
    intro hEq; rw [hEq] at hValNoAny; simp [hasAnyPayload] at hValNoAny
  have hNoAny : hasAnyPayload (unionMerge v (.atomTy ATOM_NOT_FOUND)) = false :=
    unionMerge_preserves_no_any_payload hValNoAny rfl
  have hTag : isTagged (unionMerge v (.atomTy ATOM_NOT_FOUND)) = true :=
    unionMerge_isTagged_of_right_atom v ATOM_NOT_FOUND hNeAny
  simp [isConcretePairType, inferBodyDrivenRetTy, hMap, hTag, hNoAny]

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_body_driven_tagCtor_admissible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_body_driven_tagCtor_admissible

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_body_driven_arrIndex_admissible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_body_driven_arrIndex_admissible

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_body_driven_mapGet_admissible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_body_driven_mapGet_admissible

/-! ============================================================================
    PART 6: END-TO-END CLOSURE LOWERING, BOXING, & CALL-SITE UNBOXING
    ============================================================================ -/

/-- Lowered value representation at the closure return / call-site boundary.
    `lvRawPairAddrLeak` explicitly records the unsound state where a raw `S1_KIND_PAIR*`
    heap address escapes unboxed into a caller expecting a non-tagged type (such as `#any`). -/
inductive LowerVal where
  | lvScalar (n : Int) (ty : S1Type)
  | lvRcPtr (addr : Addr) (ty : S1Type)
  | lvTagged (tv : Nat) (pv : WordVal) (ty : S1Type)
  | lvRawPairAddrLeak (pairAddr : Addr) (declTy : S1Type)
  deriving Repr

/-- Returns `true` iff `lv` is a raw `S1_KIND_PAIR*` heap-address leak. -/
def isRawPairLeak : LowerVal → Bool
  | .lvRawPairAddrLeak _ _ => true
  | _ => false

/-- Extracts the static `S1Type` of a `LowerVal`. -/
def LowerVal.ty : LowerVal → S1Type
  | .lvScalar _ t => t
  | .lvRcPtr _ t => t
  | .lvTagged _ _ t => t
  | .lvRawPairAddrLeak _ t => t

/-- Converts a lowered value to its single-word ABI payload (scalars, RC pointers, or
    boxed `S1_KIND_PAIR*` when `lv` is `#tagged`). -/
def lowerValToWord (h : Heap) (freshPairAddr : Addr) : LowerVal → Heap × WordVal
  | .lvScalar n _ => (h, .wScalar n)
  | .lvRcPtr a _ => (h, .wPayloadPtr a)
  | .lvTagged tv pv ty => (boxTaggedPair h freshPairAddr tv pv ty, .wPairPtr freshPairAddr)
  | .lvRawPairAddrLeak a _ => (h, .wPairPtr a)

/-- Evaluates a `LamBody` into a `LowerVal` carrying its exact body-driven `S1Type`
    (models lowering the closure body in `lower_expr.zed` before `emit_closure_return_em`). -/
def evalLamBody (paramTys : List S1Type) (paramVals : Nat → WordVal) : LamBody → LowerVal
  | .litInt n => .lvScalar n .intTy
  | .litBool b => .lvScalar (if b then 1 else 0) .boolTy
  | .litStr a => .lvRcPtr a .strTy
  | .param idx =>
    let pt := lookupParamTy paramTys idx
    match paramVals idx with
    | .wScalar n => .lvScalar n pt
    | .wPayloadPtr a => .lvRcPtr a pt
    | .wPairPtr a => .lvRcPtr a pt
  | .bareAtom a => .lvTagged (atomTagId a) (.wScalar 0) (.atomTy a)
  | .tagCtor a payload =>
    let inner := evalLamBody paramTys paramVals payload
    let pw := match inner with
      | .lvScalar n _ => .wScalar n
      | .lvRcPtr addr _ => .wPayloadPtr addr
      | .lvTagged _ pv _ => pv
      | .lvRawPairAddrLeak addr _ => .wPairPtr addr
    .lvTagged (atomTagId a) pw (.atomValTy a inner.ty)
  | .arrIndex arr inBounds hitVal =>
    match inferBodyDrivenRetTy paramTys arr with
    | .arrayTy elem =>
      let resTy := unionMerge elem (.atomTy ATOM_OUT_OF_BOUNDS)
      if inBounds then
        .lvTagged TAG_NON_ATOM hitVal resTy
      else
        .lvTagged (atomTagId ATOM_OUT_OF_BOUNDS) (.wScalar 0) resTy
    | _ => .lvScalar 0 .anyTy
  | .mapGet mp found hitVal =>
    match inferBodyDrivenRetTy paramTys mp with
    | .mapTy _ val =>
      let resTy := unionMerge val (.atomTy ATOM_NOT_FOUND)
      if found then
        .lvTagged TAG_NON_ATOM hitVal resTy
      else
        .lvTagged (atomTagId ATOM_NOT_FOUND) (.wScalar 0) resTy
    | _ => .lvScalar 0 .anyTy
  | .ifElse cond thenB elseB =>
    let tyT := inferBodyDrivenRetTy paramTys thenB
    let tyE := inferBodyDrivenRetTy paramTys elseB
    let resTy := unionMerge tyT tyE
    let chosen := if cond then evalLamBody paramTys paramVals thenB
                  else evalLamBody paramTys paramVals elseB
    match chosen with
    | .lvTagged tv pv _ => .lvTagged tv pv resTy
    | .lvScalar n _ =>
      if isTagged resTy then .lvTagged TAG_NON_ATOM (.wScalar n) resTy
      else .lvScalar n resTy
    | .lvRcPtr a _ =>
      if isTagged resTy then .lvTagged TAG_NON_ATOM (.wPayloadPtr a) resTy
      else .lvRcPtr a resTy
    | .lvRawPairAddrLeak a _ => .lvRawPairAddrLeak a resTy

/-- Exact type agreement between `evalLamBody` and `inferBodyDrivenRetTy`. -/
theorem evalLamBody_ty_eq_infer (paramTys : List S1Type) (paramVals : Nat → WordVal) (b : LamBody) :
    (evalLamBody paramTys paramVals b).ty = inferBodyDrivenRetTy paramTys b := by
  induction b with
  | litInt _ => rfl
  | litBool _ => rfl
  | litStr _ => rfl
  | param idx =>
    simp only [evalLamBody, inferBodyDrivenRetTy]
    cases paramVals idx <;> rfl
  | bareAtom _ => rfl
  | tagCtor a payload ih =>
    simp only [evalLamBody, inferBodyDrivenRetTy, LowerVal.ty]
    exact congrArg (S1Type.atomValTy a) ih
  | arrIndex arr inBounds hitVal _ =>
    simp only [evalLamBody, inferBodyDrivenRetTy]
    cases inferBodyDrivenRetTy paramTys arr with
    | arrayTy elem =>
      cases inBounds <;> rfl
    | _ => rfl
  | mapGet mp found hitVal _ =>
    simp only [evalLamBody, inferBodyDrivenRetTy]
    cases inferBodyDrivenRetTy paramTys mp with
    | mapTy k v =>
      cases found <;> rfl
    | _ => rfl
  | ifElse cond thenB elseB _ _ =>
    simp only [evalLamBody, inferBodyDrivenRetTy]
    cases (if cond then evalLamBody paramTys paramVals thenB
           else evalLamBody paramTys paramVals elseB) with
    | lvTagged _ _ _ => rfl
    | lvScalar _ _ =>
      dsimp only
      cases isTagged (unionMerge (inferBodyDrivenRetTy paramTys thenB) (inferBodyDrivenRetTy paramTys elseB)) <;> rfl
    | lvRcPtr _ _ =>
      dsimp only
      cases isTagged (unionMerge (inferBodyDrivenRetTy paramTys thenB) (inferBodyDrivenRetTy paramTys elseB)) <;> rfl
    | lvRawPairAddrLeak _ _ => rfl

/-- Call-site unboxing of a closure's single-word return value `retWord` under declared return
    type `declRetTy`, parameterized by whether the S30 guard (`checked = true`) is enabled
    (models `unbox_word_to_val` in `lower_box.zed:173-212` + `rc_drop` of the temporary pair). -/
def unboxClosureResult (checked : Bool) (h : Heap) (retWord : WordVal) (declRetTy : S1Type) :
    Except PairLoadErr (Heap × LowerVal) :=
  if isTagged declRetTy then
    match retWord with
    | .wPairPtr pairAddr =>
      let loadRes := if checked then emitLoadTaggedPairChecked h pairAddr declRetTy
                     else emitLoadTaggedPairUnchecked h pairAddr declRetTy
      match loadRes with
      | .error e => .error e
      | .ok (h1, tv, pv) =>
        let h2 := rcDropPair h1 pairAddr
        .ok (h2, .lvTagged tv pv declRetTy)
    | .wScalar n => .ok (h, .lvScalar n declRetTy)
    | .wPayloadPtr a => .ok (h, .lvRcPtr a declRetTy)
  else
    -- Non-tagged declared return type (including `#any`!): does NOT unbox `S1_KIND_PAIR*`!
    match retWord with
    | .wPairPtr pairAddr => .ok (h, .lvRawPairAddrLeak pairAddr declRetTy)
    | .wPayloadPtr a => .ok (h, .lvRcPtr a declRetTy)
    | .wScalar n => .ok (h, .lvScalar n declRetTy)

/-- Full closure compile + return-box + call-site unbox pipeline. -/
def compileAndCallClosure
    (checked : Bool)
    (h : Heap) (freshPairAddr : Addr)
    (paramTys : List S1Type) (paramVals : Nat → WordVal)
    (body : LamBody) (declRetTy : S1Type) :
    Except PairLoadErr (Heap × LowerVal) :=
  let lvBody := evalLamBody paramTys paramVals body
  let (hBoxed, retWord) := lowerValToWord h freshPairAddr lvBody
  unboxClosureResult checked hBoxed retWord declRetTy

/-- **Master Theorem S29+S30-1 (`s29_s30_tagged_closure_zero_raw_pair_leak`)**:
    When a well-typed closure body evaluates to a tagged value `lvTagged tv pv bodyTy`
    (covering `#tag(val)`, `T | #outOfBounds`, `T | #notFound`, and tagged `if`/`else` unions),
    compiling with S29 body-driven `declRetTy = inferBodyDrivenRetTy paramTys body` and S30
    checked pair-payload loading (`checked = true`):
    1. Always succeeds (never fails with `anyPairPayloadLoadRefused`),
    2. Returns `lvTagged tv pv bodyTy` (exact tag, payload, and type), and
    3. Produces **ZERO raw pair-address leaks** (`isRawPairLeak lvOut = false`)! -/
theorem s29_s30_tagged_closure_zero_raw_pair_leak
    (h : Heap) (freshPairAddr : Addr)
    (paramTys : List S1Type) (paramVals : Nat → WordVal)
    (body : LamBody) (tv : Nat) (pv : WordVal) (bodyTy : S1Type)
    (hwt : WellTypedBody paramTys body)
    (hEval : evalLamBody paramTys paramVals body = .lvTagged tv pv bodyTy)
    (hTagged : isTagged bodyTy = true) :
    ∃ hFinal,
      compileAndCallClosure true h freshPairAddr paramTys paramVals body
        (inferBodyDrivenRetTy paramTys body) = .ok (hFinal, .lvTagged tv pv bodyTy) ∧
      isRawPairLeak (.lvTagged tv pv bodyTy) = false := by
  have hTyEq : bodyTy = inferBodyDrivenRetTy paramTys body := by
    have h := evalLamBody_ty_eq_infer paramTys paramVals body
    rw [hEval] at h
    exact h
  have hNoAny : hasAnyPayload bodyTy = false := by
    rw [hTyEq]
    exact s29_body_driven_no_any_payload paramTys body hwt
  have hConcrete : isConcretePairType bodyTy = true := by
    simp [isConcretePairType, hTagged, hNoAny]
  rw [← hTyEq]
  unfold compileAndCallClosure
  rw [hEval]
  simp only [lowerValToWord, unboxClosureResult, hTagged, ↓reduceIte,
    emitLoadTaggedPairChecked, hConcrete, Bool.not_true, Bool.false_eq_true,
    boxTaggedPair, heapSet_same, Nat.one_ne_zero, beq_iff_eq]
  exact ⟨_, rfl, rfl⟩

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_s30_tagged_closure_zero_raw_pair_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_s30_tagged_closure_zero_raw_pair_leak

/-- **Master Theorem S29+S30-2 (`s29_s30_rc_payload_closure_zero_uaf`)**:
    When a well-typed closure body evaluates to `lvTagged tv (wPayloadPtr payloadAddr) bodyTy`
    with a live RC payload object (`payloadAddr ≠ freshPairAddr`, `payCell.rc > 0`) and
    `taggedRcPredicate bodyTy tv = true`, the full S29+S30 `compileAndCallClosure` pipeline:
    1. Unboxes cleanly into `lvTagged tv (wPayloadPtr payloadAddr) bodyTy` (zero raw pair leak),
    2. Preserves the exact refcount `refCount hFinal payloadAddr = payCell.rc` and
       `isLive hFinal payloadAddr` (**ZERO PAYLOAD UAF!**), and
    3. Cleanly frees the temporary `S1_KIND_PAIR` (`refCount hFinal freshPairAddr = 0`). -/
theorem s29_s30_rc_payload_closure_zero_uaf
    (h : Heap) (freshPairAddr payloadAddr : Addr)
    (paramTys : List S1Type) (paramVals : Nat → WordVal)
    (body : LamBody) (tv : Nat) (bodyTy : S1Type) (payCell : HeapCell)
    (hwt : WellTypedBody paramTys body)
    (hEval : evalLamBody paramTys paramVals body = .lvTagged tv (.wPayloadPtr payloadAddr) bodyTy)
    (hTagged : isTagged bodyTy = true)
    (hRcTag : taggedRcPredicate bodyTy tv = true)
    (hNe : payloadAddr ≠ freshPairAddr)
    (hPay : h payloadAddr = some payCell)
    (hPayLive : payCell.rc > 0) :
    ∃ hFinal,
      compileAndCallClosure true h freshPairAddr paramTys paramVals body
        (inferBodyDrivenRetTy paramTys body) =
          .ok (hFinal, .lvTagged tv (.wPayloadPtr payloadAddr) bodyTy) ∧
      refCount hFinal payloadAddr = payCell.rc ∧
      isLive hFinal payloadAddr ∧
      refCount hFinal freshPairAddr = 0 := by
  have hTyEq : bodyTy = inferBodyDrivenRetTy paramTys body := by
    have h := evalLamBody_ty_eq_infer paramTys paramVals body
    rw [hEval] at h
    exact h
  have hNoAny : hasAnyPayload bodyTy = false := by
    rw [hTyEq]
    exact s29_body_driven_no_any_payload paramTys body hwt
  have hConcrete : isConcretePairType bodyTy = true := by
    simp [isConcretePairType, hTagged, hNoAny]
  have hBoxedPair :
      boxTaggedPair h freshPairAddr tv (.wPayloadPtr payloadAddr) bodyTy freshPairAddr =
        some { rc := 1, obj := .pairObj tv (.wPayloadPtr payloadAddr) (taggedRcPredicate bodyTy) } :=
    heapSet_same h freshPairAddr _
  have hBoxedPay :
      boxTaggedPair h freshPairAddr tv (.wPayloadPtr payloadAddr) bodyTy payloadAddr =
        some payCell := by
    rw [boxTaggedPair, heapSet_other h freshPairAddr payloadAddr _ hNe, hPay]
  obtain ⟨h1, hLoad, hRcEq, hLive, hPairZero⟩ :=
    s30_checked_pair_load_zero_uaf
      (boxTaggedPair h freshPairAddr tv (.wPayloadPtr payloadAddr) bodyTy)
      freshPairAddr payloadAddr tv bodyTy payCell (taggedRcPredicate bodyTy)
      hConcrete hRcTag hRcTag hNe hBoxedPair hBoxedPay hPayLive
  refine ⟨rcDropPair h1 freshPairAddr, ?_, hRcEq, hLive, hPairZero⟩
  rw [← hTyEq]
  unfold compileAndCallClosure
  rw [hEval]
  simp only [lowerValToWord, unboxClosureResult, hTagged, ↓reduceIte, hLoad]

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_s30_rc_payload_closure_zero_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.s29_s30_rc_payload_closure_zero_uaf

/-! ============================================================================
    PART 7: EXECUTABLE / CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Helper heap with a single live RC string payload object (`rc = 1`) at address `a`. -/
def mkSingleLivePayloadHeap (a : Addr) : Heap :=
  fun x => if x == a then some { rc := 1, obj := .payloadObj 1 42 } else none

/-- **Negative Control 1 (`neg_syntactic_any_tag_payload_causes_uaf`)**:
    For lambda body `#ok("hello")` (`tagCtor ATOM_OK (litStr 100)`):
    1. Legacy syntactic guessing produces `#atomVal(ATOM_OK, #any)`.
    2. S30 checked loading REFUSES this `#any` payload (`error .anyPairPayloadLoadRefused`).
    3. If the S30 guard is omitted (`checked = false`), `compileAndCallClosure` succeeds WITHOUT
       `rc_inc` on string `100`, and `rcDropPair` drops string `100`'s refcount to `0` (**PAYLOAD UAF!**).
    4. With S29 body-driven inference (`#atomVal(ATOM_OK, #str)`) + S30 guard (`checked = true`),
       string `100` remains LIVE (`refCount = 1`) and transport pair `500` is freed (`refCount = 0`)! -/
theorem neg_syntactic_any_tag_payload_causes_uaf :
    let h0 := mkSingleLivePayloadHeap 100
    let body := LamBody.tagCtor ATOM_OK (.litStr 100)
    let paramVals : Nat → WordVal := fun _ => .wScalar 0
    let guessTy := inferSyntacticGuessRetTy [] body
    let bodyTy := inferBodyDrivenRetTy [] body
    -- (1) Syntactic guessing produces `#atomVal(ATOM_OK, #any)`
    guessTy = .atomValTy ATOM_OK .anyTy ∧
    -- (2) S30 strictly refuses loading under the syntactic `#any` guess
    compileAndCallClosure true h0 500 [] paramVals body guessTy =
      .error .anyPairPayloadLoadRefused ∧
    -- (3) Omitting S30 under syntactic `#any` guessing causes PAYLOAD UAF (`refCount 100 = 0`)!
    (match compileAndCallClosure false h0 500 [] paramVals body guessTy with
     | .ok (hUaf, lv) =>
       lv = .lvTagged (atomTagId ATOM_OK) (.wPayloadPtr 100) guessTy ∧
       refCount hUaf 100 = 0
     | .error _ => False) ∧
    -- (4) S29 + S30 keeps payload `100` LIVE (`refCount = 1`) and frees transport pair `500`!
    (match compileAndCallClosure true h0 500 [] paramVals body bodyTy with
     | .ok (hSafe, lv) =>
       lv = .lvTagged (atomTagId ATOM_OK) (.wPayloadPtr 100) (.atomValTy ATOM_OK .strTy) ∧
       refCount hSafe 100 = 1 ∧
       refCount hSafe 500 = 0
     | .error _ => False) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.neg_syntactic_any_tag_payload_causes_uaf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.neg_syntactic_any_tag_payload_causes_uaf

/-- **Negative Control 2 (`neg_syntactic_any_out_of_bounds_leaks_raw_pair_addr`)**:
    For lambda body `xs[i]` on `xs : [int]` taking the `#outOfBounds` path:
    1. Legacy syntactic guessing returns `#any` (`isTagged #any = false`).
    2. Call-site unboxing under `#any` returns `lvRawPairAddrLeak 600 #any`
       (**RAW `S1_KIND_PAIR*` HEAP-ADDRESS LEAK!**).
    3. S29 body-driven inference returns `#int | #outOfBounds` (`isConcretePairType = true`),
       unboxes cleanly to `lvTagged (atomTagId ATOM_OUT_OF_BOUNDS) (wScalar 0) ...` with
       zero raw pair-address leak, and frees transport pair `600`! -/
theorem neg_syntactic_any_out_of_bounds_leaks_raw_pair_addr :
    let h0 : Heap := fun _ => none
    let paramTys := [S1Type.arrayTy .intTy]
    let paramVals : Nat → WordVal := fun _ => .wPayloadPtr 10
    let body := LamBody.arrIndex (.param 0) false (.wScalar 0)
    let guessTy := inferSyntacticGuessRetTy paramTys body
    let bodyTy := inferBodyDrivenRetTy paramTys body
    -- (1) Syntactic guessing produces `#any`
    guessTy = .anyTy ∧
    -- (2) Calling under `#any` leaks the raw `S1_KIND_PAIR*` address `600`!
    (match compileAndCallClosure true h0 600 paramTys paramVals body guessTy with
     | .ok (_, lv) => lv = .lvRawPairAddrLeak 600 .anyTy ∧ isRawPairLeak lv = true
     | .error _ => False) ∧
    -- (3) S29 + S30 unboxes `#outOfBounds` cleanly with zero raw pair-address leak!
    (match compileAndCallClosure true h0 600 paramTys paramVals body bodyTy with
     | .ok (hSafe, lv) =>
       lv = .lvTagged (atomTagId ATOM_OUT_OF_BOUNDS) (.wScalar 0)
              (.unionTy [.intTy, .atomTy ATOM_OUT_OF_BOUNDS]) ∧
       isRawPairLeak lv = false ∧
       refCount hSafe 600 = 0
     | .error _ => False) := by
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.neg_syntactic_any_out_of_bounds_leaks_raw_pair_addr' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.neg_syntactic_any_out_of_bounds_leaks_raw_pair_addr

/-- **Negative Control 3 (`neg_syntactic_any_not_found_leaks_raw_pair_addr`)**:
    For lambda body `m.get(k)` on `m : Map(int, str)` hitting live string `200`:
    1. Legacy syntactic guessing returns `#any` and leaks `lvRawPairAddrLeak 700 #any`!
    2. S29 + S30 infers `#str | #notFound`, unboxes `(TAG_NON_ATOM, wPayloadPtr 200)` with
       zero raw pair-address leak, preserves string `200` LIVE (`refCount = 1`, zero UAF),
       and frees transport pair `700` (`refCount = 0`)! -/
theorem neg_syntactic_any_not_found_leaks_raw_pair_addr :
    let h0 := mkSingleLivePayloadHeap 200
    let paramTys := [S1Type.mapTy .intTy .strTy]
    let paramVals : Nat → WordVal := fun _ => .wPayloadPtr 20
    let body := LamBody.mapGet (.param 0) true (.wPayloadPtr 200)
    let guessTy := inferSyntacticGuessRetTy paramTys body
    let bodyTy := inferBodyDrivenRetTy paramTys body
    guessTy = .anyTy ∧
    (match compileAndCallClosure true h0 700 paramTys paramVals body guessTy with
     | .ok (_, lv) => lv = .lvRawPairAddrLeak 700 .anyTy ∧ isRawPairLeak lv = true
     | .error _ => False) ∧
    (match compileAndCallClosure true h0 700 paramTys paramVals body bodyTy with
     | .ok (hSafe, lv) =>
       lv = .lvTagged TAG_NON_ATOM (.wPayloadPtr 200)
              (.unionTy [.strTy, .atomTy ATOM_NOT_FOUND]) ∧
       isRawPairLeak lv = false ∧
       refCount hSafe 200 = 1 ∧
       refCount hSafe 700 = 0
     | .error _ => False) := by
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.neg_syntactic_any_not_found_leaks_raw_pair_addr' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.neg_syntactic_any_not_found_leaks_raw_pair_addr

/-- **Negative Control 4 (`neg_syntactic_any_mixed_branch_uaf_and_s30_refusal`)**:
    For lambda body `if cond then #ok(str_300) else #notFound`:
    1. Syntactic guessing produces `#ok(#any) | #notFound` (`hasAnyPayload = true`).
    2. S30 refuses pair-payload load under `#ok(#any) | #notFound`.
    3. Omitting S30 causes PAYLOAD UAF on string `300` (`refCount = 0`) when `cond = true`!
    4. S29 + S30 infers `#ok(#str) | #notFound`, preserves string `300` LIVE (`refCount = 1`)
       when `cond = true`, and cleanly unboxes `#notFound` when `cond = false`! -/
theorem neg_syntactic_any_mixed_branch_uaf_and_s30_refusal :
    let h0 := mkSingleLivePayloadHeap 300
    let bodyTrue := LamBody.ifElse true (.tagCtor ATOM_OK (.litStr 300)) (.bareAtom ATOM_NOT_FOUND)
    let bodyFalse := LamBody.ifElse false (.tagCtor ATOM_OK (.litStr 300)) (.bareAtom ATOM_NOT_FOUND)
    let paramVals : Nat → WordVal := fun _ => .wScalar 0
    let guessTy := inferSyntacticGuessRetTy [] bodyTrue
    let bodyTy := inferBodyDrivenRetTy [] bodyTrue
    guessTy = .unionTy [.atomValTy ATOM_OK .anyTy, .atomTy ATOM_NOT_FOUND] ∧
    hasAnyPayload guessTy = true ∧
    compileAndCallClosure true h0 800 [] paramVals bodyTrue guessTy =
      .error .anyPairPayloadLoadRefused ∧
    (match compileAndCallClosure false h0 800 [] paramVals bodyTrue guessTy with
     | .ok (hUaf, _) => refCount hUaf 300 = 0
     | .error _ => False) ∧
    (match compileAndCallClosure true h0 800 [] paramVals bodyTrue bodyTy with
     | .ok (hSafeT, lvT) =>
       lvT = .lvTagged (atomTagId ATOM_OK) (.wPayloadPtr 300)
               (.unionTy [.atomValTy ATOM_OK .strTy, .atomTy ATOM_NOT_FOUND]) ∧
       refCount hSafeT 300 = 1 ∧
       refCount hSafeT 800 = 0
     | .error _ => False) ∧
    (match compileAndCallClosure true h0 801 [] paramVals bodyFalse bodyTy with
     | .ok (hSafeF, lvF) =>
       lvF = .lvTagged (atomTagId ATOM_NOT_FOUND) (.wScalar 0)
               (.unionTy [.atomValTy ATOM_OK .strTy, .atomTy ATOM_NOT_FOUND]) ∧
       refCount hSafeF 300 = 1 ∧
       refCount hSafeF 801 = 0
     | .error _ => False) := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/--
info: 'ZedVerify.Stage1S29S30LambdaBodyTypeSound.neg_syntactic_any_mixed_branch_uaf_and_s30_refusal' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S29S30LambdaBodyTypeSound.neg_syntactic_any_mixed_branch_uaf_and_s30_refusal

end ZedVerify.Stage1S29S30LambdaBodyTypeSound
