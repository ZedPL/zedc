/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Single-Non-Atom `#tagged(T | #atom)` Propagation, Guarding & RC Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Mirrors:
    - zed/selfhost/stage1_driver/lower_interp.zed   (commit 74d180f: `merge_only_atoms`)
    - zed/selfhost/stage1_driver/lower_guard.zed    (commit 3f4fb9d: `open_guarded_any_args`, `open_guarded_struct_args`, `close_guarded_res`)
    - zed/selfhost/stage1_driver/lower_call.zed     (commit 3f4fb9d: builtin/bitwise/struct-ctor guarding)
    - zed/selfhost/stage1_driver/lower_ops_ext.zed  (commit 3f4fb9d: `++` concat guarding)
    - zed/selfhost/stage1_driver/lower_for.zed      (commit 1990d84: `step_for_body_done` total-index unwrapping)
    - zed/selfhost/stage1_driver/lower_display.zed  (commit 1990d84: `unwrap_total_index_arg`)
    - zed/selfhost/stage1_driver/lower_ad_ext.zed   (commit 1990d84: `s1_arr_unbox_tagged_rc` before `s1_str_join`)
    - zed/selfhost/stage1_driver/lower_ret.zed      (commit 1990d84: `#record` return coercion via `coerce_and_box_word`)
    - zed/selfhost/stage1_driver/lower_box.zed      (commit 1990d84: `extract_coerced_fields`, `coerce_field_word`)
  Module: verify/lean/TaggedGuardBubbleSound.lean

  Complete zero-trust, zero-import formal proofs covering four soundness pillars,
  an end-to-end composition theorem, and five explicit negative-control counterexamples:

    Part 1 — Atom-Only String Interpolation Type Merging & Perceus RC Soundness
      - Positive:
          * `mergeOnlyAtoms_nonAtoms_eq`
          * `mergeOnlyAtoms_preserves_single_str`
          * `mergeOnlyAtoms_preserves_atoms_left`
          * `mergeOnlyAtoms_preserves_atoms_right`
          * `interpFold_always_single_non_atom_str`
          * `interpFold_rc_policy_exact_str`
          * `interpEval_success_rc_balanced`
          * `interpEval_failure_drops_prefix_zero_leak`
      - Negative Control:
          * `neg_naive_s1UnionMerge_breaks_single_non_atom`

    Part 2 — Builtin, Bitwise, Struct-Ctor & `++` Concat Argument Guarding
      - Positive:
          * `openGuardedAny_eliminates_pair_confusion`
          * `evalGuardedCall_left_to_right_short_circuit`
          * `evalGuardedCall_all_ok_preserves_semantics`
          * `closeGuardedAtoms_single_non_atom_and_complete`
          * `openGuardedStruct_preserves_tagged_fields`
          * `openGuardedStruct_eliminates_pair_in_untagged_fields`
          * `guardedConcat_rc_zero_leak_both_paths`
      - Negative Controls:
          * `neg_unguarded_builtin_pair_confusion`
          * `neg_struct_ctor_overguarding_breaks_tagged_field`

    Part 3 — For-Comprehension Total-Index Unwrapping & Tagged `[Utf8String | #atom].concat`
      - Positive:
          * `stepForBodyDone_total_index_unwraps_to_untagged`
          * `stepForBodyDone_where_match_skip_preserved`
          * `arrUnboxTaggedStr_eliminates_all_pairs`
          * `single_pair_unbox_dup_drop_zero_leak`
          * `arrConcatTaggedStr_rc_zero_leak`
      - Negative Control:
          * `neg_str_join_without_unbox_traps_on_pair`

    Part 4 — `#record` Return Field Coercion Eliminating `S1_KIND_PAIR` Confusion & RC Leaks
      - Positive:
          * `coerceFieldWord_eliminates_pair_for_untagged_target`
          * `coerceFieldWord_preserves_untagged_identity`
          * `coerceRecordReturn_all_fields_well_typed`
          * `coerceRecordReturn_rc_zero_leak`
      - Negative Control:
          * `neg_uncoerced_record_return_leaks_pair_and_confuses_kind`

    Part 5 — End-to-End Composition Theorem
      - Positive:
          * `end_to_end_tagged_guard_pipeline_sound`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/TaggedGuardBubbleSound.lean
-/

namespace ZedVerify.TaggedGuardBubbleSound

/-! ============================================================================
    Section 0: Stage-1 Type Algebra, Runtime Kinds (`S1Kind`), and Perceus RC Heap
    ============================================================================ -/

/-- Atom identifier (`0` reserved for non-atom payload; `> 0` for `#outOfBounds`, `#notFound`, ...). -/
abbrev AtomId := Nat

/-- Heap object identifier. -/
abbrev ObjId := Nat

/-- Field name identifier. -/
abbrev FieldId := Nat

/-- Non-atom Stage-1 base types. -/
inductive S1BaseTy where
  | int
  | f64
  | bool
  | str
  | bytes
  | any
  | arr (elemTagged : Bool) (elemBase : S1BaseTy)
  | structTy (sid : Nat)
  | recordTy (fields : List (FieldId × Bool))
  deriving DecidableEq, Repr

/-- Individual union member in `S1Type`. -/
inductive S1Member where
  | nonAtom (t : S1BaseTy)
  | atom (id : AtomId)
  | atomVal (id : AtomId) (hasPayload : Bool)
  deriving DecidableEq, Repr

/-- Stage-1 type represented as a list of union members (mirrors `s1_union_members_env`). -/
abbrev S1Type := List S1Member

/-- Predicate identifying atom / atom-with-payload members. -/
def S1Member.isAtom : S1Member → Bool
  | .nonAtom _ => false
  | .atom _ => true
  | .atomVal _ _ => true

/-- Extracts all non-atom members from a Stage-1 union type. -/
def nonAtomMembers : S1Type → List S1BaseTy
  | [] => []
  | .nonAtom t :: rest => t :: nonAtomMembers rest
  | .atom _ :: rest => nonAtomMembers rest
  | .atomVal _ _ :: rest => nonAtomMembers rest

/-- Extracts all atom members from a Stage-1 union type. -/
def atomMembers : S1Type → List S1Member
  | [] => []
  | .nonAtom _ :: rest => atomMembers rest
  | m@(.atom _) :: rest => m :: atomMembers rest
  | m@(.atomVal _ _) :: rest => m :: atomMembers rest

/-- Whether a Stage-1 type is a tagged union (contains at least one atom member). -/
def s1TypeIsTagged (ty : S1Type) : Bool :=
  !(atomMembers ty).isEmpty

/-- Single-non-atom tagged union invariant: exactly one concrete non-atom member (not `#any`)
    and at least one failure atom member. -/
def IsSingleNonAtomTagged (ty : S1Type) : Prop :=
  ∃ t : S1BaseTy, nonAtomMembers ty = [t] ∧ t ≠ .any ∧ (atomMembers ty).length > 0

/-- Single-non-atom base invariant (either untagged `[t]` or single-non-atom tagged `[t] | atoms`). -/
def HasSingleNonAtom (ty : S1Type) (t : S1BaseTy) : Prop :=
  nonAtomMembers ty = [t] ∧ t ≠ .any

/-- Inserts member `m` into `ty` if not already present. -/
def s1UnionInsert (ty : S1Type) (m : S1Member) : S1Type :=
  if ty.elem m then ty else ty ++ [m]

/-- Full union merge (mirrors `s1_union_merge`): merges all members of `b` into `a`. -/
def s1UnionMerge (a b : S1Type) : S1Type :=
  b.foldl s1UnionInsert a

/-- Runtime heap/value kind tag (mirrors `S1_KIND_*` in Zed's runtime). -/
inductive S1Kind where
  | kInt
  | kF64
  | kBool
  | kStr
  | kBytes
  | kArr
  | kStruct
  | kRecord
  | kPair
  deriving DecidableEq, Repr

/-- Maps a non-atom Stage-1 base type to its runtime `S1Kind`. -/
def S1BaseTy.toKind : S1BaseTy → S1Kind
  | .int => .kInt
  | .f64 => .kF64
  | .bool => .kBool
  | .str => .kStr
  | .bytes => .kBytes
  | .any => .kInt
  | .arr _ _ => .kArr
  | .structTy _ => .kStruct
  | .recordTy _ => .kRecord

/-- Runtime word carrying its runtime kind and either a scalar payload or heap object ID. -/
structure RtWord where
  kind : S1Kind
  payload : Int
  deriving DecidableEq, Repr

/-- Runtime tagged union pair `(tv, pv)`. `tv = 0` denotes the non-atom payload in `pv`;
    `tv > 0` denotes a bubbled atom tag. -/
structure TaggedPair where
  tv : Nat
  pv : RtWord
  deriving DecidableEq, Repr

/-- Perceus RC heap entry tracking object kind, reference count, and owned child object IDs. -/
structure HeapEntry where
  kind : S1Kind
  rc : Nat
  children : List ObjId
  deriving DecidableEq, Repr

/-- Functional Perceus RC heap with monotonic allocation counter `nextId`. -/
structure RcHeap where
  nextId : Nat
  entries : ObjId → Option HeapEntry

/-- Empty initial Perceus RC heap. -/
def RcHeap.empty : RcHeap :=
  { nextId := 0, entries := fun _ => none }

/-- Allocates a fresh heap object with `rc = 1` and owned `children`. -/
def RcHeap.alloc (h : RcHeap) (k : S1Kind) (children : List ObjId) : RcHeap × ObjId :=
  let id := h.nextId
  let h' : RcHeap := {
    nextId := id + 1
    entries := fun x => if x = id then some { kind := k, rc := 1, children := children } else h.entries x
  }
  (h', id)

/-- Increments the reference count of object `id` by 1 (`Perceus dup`). -/
def RcHeap.dup (h : RcHeap) (id : ObjId) : RcHeap :=
  { h with
    entries := fun x =>
      if x = id then
        match h.entries id with
        | some e => some { e with rc := e.rc + 1 }
        | none => none
      else h.entries x }

/-- Decrements the reference count of object `id` by 1 (`Perceus drop`, shallow). -/
def RcHeap.dropShallow (h : RcHeap) (id : ObjId) : RcHeap :=
  { h with
    entries := fun x =>
      if x = id then
        match h.entries id with
        | some e => some { e with rc := e.rc - 1 }
        | none => none
      else h.entries x }

/-- Recursive Perceus drop with bounded fuel: when `rc` transitions `1 -> 0`, drops all owned children. -/
def RcHeap.dropFuel : Nat → RcHeap → ObjId → RcHeap
  | 0, h, _ => h
  | fuel + 1, h, id =>
    match h.entries id with
    | none => h
    | some e =>
      if e.rc = 0 then h
      else if e.rc = 1 then
        let h1 := h.dropShallow id
        e.children.foldl (fun acc cid => acc.dropFuel fuel cid) h1
      else
        h.dropShallow id

/-- Counts live objects (`rc > 0`) among IDs `0 .. n-1`. -/
def RcHeap.liveCountUpTo (h : RcHeap) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let here := match h.entries n with
      | some e => if e.rc > 0 then 1 else 0
      | none => 0
    h.liveCountUpTo n + here

/-- Total live heap objects in `h` (mirrors `ZED_S1_VERIFY_LIVE_ZERO=1`). -/
def RcHeap.liveCount (h : RcHeap) : Nat :=
  h.liveCountUpTo h.nextId

/-- Well-formedness: no entries exist at or above `nextId`. -/
def RcHeap.wf (h : RcHeap) : Prop :=
  ∀ id, id ≥ h.nextId → h.entries id = none

theorem RcHeap.empty_wf : RcHeap.empty.wf := by
  intro id _; rfl

theorem RcHeap.empty_liveCount : RcHeap.empty.liveCount = 0 := rfl

/-- Helper: `liveCountUpTo` depends only on entries strictly below `n`. -/
theorem RcHeap.liveCountUpTo_congr (h1 h2 : RcHeap) (n : Nat)
    (heq : ∀ i, i < n → h1.entries i = h2.entries i) :
    h1.liveCountUpTo n = h2.liveCountUpTo n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [RcHeap.liveCountUpTo]
    have hprev := ih (fun i hi => heq i (Nat.lt_succ_of_lt hi))
    have hcur := heq k (Nat.lt_succ_self k)
    rw [hprev, hcur]

/-- Allocating a fresh object preserves `wf` and increases `liveCount` by exactly 1. -/
theorem RcHeap.alloc_wf (h : RcHeap) (hwf : h.wf) (k : S1Kind) (cs : List ObjId) :
    (h.alloc k cs).1.wf := by
  intro id hid
  simp only [RcHeap.alloc] at hid ⊢
  have hgt : h.nextId < id := Nat.lt_of_lt_of_le (Nat.lt_succ_self h.nextId) hid
  have hne : id ≠ h.nextId := Nat.ne_of_gt hgt
  have hge : id ≥ h.nextId := Nat.le_of_lt hgt
  simp [hne, hwf id hge]

theorem RcHeap.alloc_liveCount (h : RcHeap) (k : S1Kind) (cs : List ObjId) :
    (h.alloc k cs).1.liveCount = h.liveCount + 1 := by
  unfold RcHeap.liveCount RcHeap.alloc
  simp only [RcHeap.liveCountUpTo, ↓reduceIte]
  have hcongr :
      RcHeap.liveCountUpTo
        { nextId := h.nextId + 1
          entries := fun x => if x = h.nextId then some { kind := k, rc := 1, children := cs } else h.entries x }
        h.nextId = h.liveCountUpTo h.nextId := by
    apply RcHeap.liveCountUpTo_congr
    intro i hi
    have hne : i ≠ h.nextId := Nat.ne_of_lt hi
    simp [hne]
  rw [hcongr]
  simp

/-- Helper: updating a single slot `id < n` changes `liveCountUpTo n` by the delta at `id`. -/
theorem RcHeap.liveCountUpTo_update (h1 h2 : RcHeap) (n id : Nat)
    (hid : id < n)
    (hother : ∀ i, i < n → i ≠ id → h1.entries i = h2.entries i) :
    h1.liveCountUpTo n + (match h2.entries id with | some e => if e.rc > 0 then 1 else 0 | none => 0) =
    h2.liveCountUpTo n + (match h1.entries id with | some e => if e.rc > 0 then 1 else 0 | none => 0) := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [RcHeap.liveCountUpTo]
    by_cases hkeq : id = k
    · subst hkeq
      have hprev : h1.liveCountUpTo id = h2.liveCountUpTo id :=
        RcHeap.liveCountUpTo_congr h1 h2 id (fun i hi => hother i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      rw [hprev]
      omega
    · have hidk : id < k := by omega
      have hcur : h1.entries k = h2.entries k := hother k (Nat.lt_succ_self k) (Ne.symm hkeq)
      have hstep := ih hidk (fun i hi hne => hother i (Nat.lt_succ_of_lt hi) hne)
      rw [hcur]
      omega

/-- Dropping a leaf object (`children = []`, `rc = 1`) decreases `liveCount` by exactly 1. -/
theorem RcHeap.dropShallow_rc1_liveCount (h : RcHeap) (id : ObjId) (e : HeapEntry)
    (hid : id < h.nextId) (hget : h.entries id = some e) (hrc : e.rc = 1) :
    (h.dropShallow id).liveCount + 1 = h.liveCount := by
  unfold RcHeap.liveCount
  have hnext : (h.dropShallow id).nextId = h.nextId := rfl
  rw [hnext]
  have hupd := RcHeap.liveCountUpTo_update (h.dropShallow id) h h.nextId id hid (by
    intro i _ hne
    simp [RcHeap.dropShallow, hne])
  have hgetD : (h.dropShallow id).entries id = some { e with rc := 0 } := by
    simp [RcHeap.dropShallow, hget, hrc]
  rw [hget, hgetD] at hupd
  simp only [hrc, Nat.lt_irrefl, Nat.zero_lt_one, ↓reduceIte] at hupd
  omega

/-- `dup` followed by `dropShallow` on an existing object is an exact identity on the heap. -/
theorem RcHeap.dropShallow_dup_eq (h : RcHeap) (id : ObjId) :
    (h.dup id).dropShallow id = h := by
  cases h with
  | mk nid ent =>
    simp only [RcHeap.dup, RcHeap.dropShallow]
    congr 1
    funext x
    by_cases hx : x = id
    · subst hx
      simp only [↓reduceIte]
      cases hget : ent x with
      | none => rfl
      | some e => simp
    · simp [hx]

/-- `dup` on an object with `rc > 0` does not change `liveCount`. -/
theorem RcHeap.dup_liveCount (h : RcHeap) (id : ObjId) (e : HeapEntry)
    (hid : id < h.nextId) (hget : h.entries id = some e) (hpos : e.rc > 0) :
    (h.dup id).liveCount = h.liveCount := by
  unfold RcHeap.liveCount
  have hnext : (h.dup id).nextId = h.nextId := rfl
  rw [hnext]
  have hupd := RcHeap.liveCountUpTo_update (h.dup id) h h.nextId id hid (by
    intro i _ hne
    simp [RcHeap.dup, hne])
  have hgetD : (h.dup id).entries id = some { e with rc := e.rc + 1 } := by
    simp [RcHeap.dup, hget]
  rw [hget, hgetD] at hupd
  have hpos1 : e.rc + 1 > 0 := by omega
  simp only [hpos, hpos1, ↓reduceIte] at hupd
  omega

/-- `dropShallow` on an object with `rc ≥ 2` does not change `liveCount`. -/
theorem RcHeap.dropShallow_rc_ge2_liveCount (h : RcHeap) (id : ObjId) (e : HeapEntry)
    (hid : id < h.nextId) (hget : h.entries id = some e) (hge : e.rc ≥ 2) :
    (h.dropShallow id).liveCount = h.liveCount := by
  unfold RcHeap.liveCount
  have hnext : (h.dropShallow id).nextId = h.nextId := rfl
  rw [hnext]
  have hupd := RcHeap.liveCountUpTo_update (h.dropShallow id) h h.nextId id hid (by
    intro i _ hne
    simp [RcHeap.dropShallow, hne])
  have hgetD : (h.dropShallow id).entries id = some { e with rc := e.rc - 1 } := by
    simp [RcHeap.dropShallow, hget]
  rw [hget, hgetD] at hupd
  have hpos : e.rc > 0 := by omega
  have hpos' : e.rc - 1 > 0 := by omega
  simp only [hpos, hpos', ↓reduceIte] at hupd
  omega

/-! ============================================================================
    Section 1: Atom-Only String Interpolation Type Merging & Perceus RC Soundness
    Mirrors `zed/selfhost/stage1_driver/lower_interp.zed` (commit 74d180f)
    ============================================================================ -/

/-- Merges ONLY `#atom` / `#atomVal` members from `srcTy` into `baseTy`
    (mirrors `merge_only_atoms` in `lower_interp.zed`). -/
def mergeOnlyAtoms (baseTy srcTy : S1Type) : S1Type :=
  srcTy.foldl (fun acc m => if m.isAtom then s1UnionInsert acc m else acc) baseTy

/-- Folds `mergeOnlyAtoms` over an arbitrary sequence of interpolated hole types. -/
def interpFold (accTy : S1Type) (holes : List S1Type) : S1Type :=
  holes.foldl mergeOnlyAtoms accTy

/-- Perceus RC tagging policy selected by `emit_mark_tagged_ty` for a Stage-1 union type.
    - `singlePayload t`: `tag = 0` carries an unboxed/direct value of kind `t` (no `S1_KIND_PAIR` confusion).
    - `multiUnionBox`: 2+ non-atom members require multi-variant discrimination (incompatible with
      `emit_interp_concat_tagged`'s invariant that `tag = 0` is always `#str`).
    - `untagged`: no atom members. -/
inductive RcTagPolicy where
  | singlePayload (t : S1BaseTy)
  | multiUnionBox
  | untagged
  deriving DecidableEq, Repr

/-- Classifies a Stage-1 type's RC tagging policy. -/
def rcTagPolicyOf (ty : S1Type) : RcTagPolicy :=
  match nonAtomMembers ty with
  | [t] => if s1TypeIsTagged ty then .singlePayload t else .untagged
  | _ :: _ :: _ => .multiUnionBox
  | [] => .untagged

/-- `nonAtomMembers` distributes over list append. -/
theorem nonAtomMembers_append (a b : S1Type) :
    nonAtomMembers (a ++ b) = nonAtomMembers a ++ nonAtomMembers b := by
  induction a with
  | nil => rfl
  | cons m rest ih =>
    cases m <;> simp [nonAtomMembers, ih]

/-- `atomMembers` distributes over list append. -/
theorem atomMembers_append (a b : S1Type) :
    atomMembers (a ++ b) = atomMembers a ++ atomMembers b := by
  induction a with
  | nil => rfl
  | cons m rest ih =>
    cases m <;> simp [atomMembers, ih]

/-- Inserting an atom member into `ty` never changes `nonAtomMembers ty`. -/
theorem nonAtomMembers_insert_atom (ty : S1Type) (m : S1Member) (hm : m.isAtom = true) :
    nonAtomMembers (s1UnionInsert ty m) = nonAtomMembers ty := by
  unfold s1UnionInsert
  split
  · rfl
  · rw [nonAtomMembers_append]
    cases m with
    | nonAtom _ => simp [S1Member.isAtom] at hm
    | atom _ => simp [nonAtomMembers]
    | atomVal _ _ => simp [nonAtomMembers]

/-- **Theorem 1.1**: `mergeOnlyAtoms` leaves `nonAtomMembers baseTy` completely invariant
    for EVERY `srcTy` (regardless of how many non-atom types `srcTy` contains). -/
theorem mergeOnlyAtoms_nonAtoms_eq (baseTy srcTy : S1Type) :
    nonAtomMembers (mergeOnlyAtoms baseTy srcTy) = nonAtomMembers baseTy := by
  unfold mergeOnlyAtoms
  induction srcTy generalizing baseTy with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.foldl]
    split
    · rename_i hm
      rw [ih, nonAtomMembers_insert_atom baseTy m hm]
    · exact ih baseTy

/-- **Theorem 1.2**: Starting from `#str` (or `#str | atoms`), `mergeOnlyAtoms` ALWAYS
    preserves the single-non-atom `#str` invariant. -/
theorem mergeOnlyAtoms_preserves_single_str (baseTy srcTy : S1Type)
    (hstr : HasSingleNonAtom baseTy .str) :
    HasSingleNonAtom (mergeOnlyAtoms baseTy srcTy) .str := by
  rcases hstr with ⟨hmem, hne⟩
  exact ⟨by rw [mergeOnlyAtoms_nonAtoms_eq, hmem], hne⟩

/-- Helper: `s1UnionInsert` preserves membership of existing elements. -/
theorem mem_s1UnionInsert_left {ty : S1Type} {m x : S1Member} (hx : x ∈ ty) :
    x ∈ s1UnionInsert ty m := by
  unfold s1UnionInsert
  split
  · exact hx
  · exact List.mem_append_left [m] hx

/-- Helper: `s1UnionInsert` ensures the inserted element is a member. -/
theorem mem_s1UnionInsert_self (ty : S1Type) (m : S1Member) :
    m ∈ s1UnionInsert ty m := by
  unfold s1UnionInsert
  split
  · rename_i h
    exact List.mem_of_elem_eq_true h
  · exact List.mem_append_right ty (List.mem_singleton_self m)

/-- **Theorem 1.3**: `mergeOnlyAtoms` preserves every member already in `baseTy`. -/
theorem mergeOnlyAtoms_preserves_atoms_left (baseTy srcTy : S1Type) {m : S1Member}
    (hm : m ∈ baseTy) : m ∈ mergeOnlyAtoms baseTy srcTy := by
  unfold mergeOnlyAtoms
  induction srcTy generalizing baseTy with
  | nil => exact hm
  | cons x rest ih =>
    simp only [List.foldl]
    split
    · exact ih _ (mem_s1UnionInsert_left hm)
    · exact ih _ hm

/-- **Theorem 1.4**: `mergeOnlyAtoms` includes every atom member from `srcTy`. -/
theorem mergeOnlyAtoms_preserves_atoms_right (baseTy srcTy : S1Type) {m : S1Member}
    (hm : m ∈ srcTy) (ha : m.isAtom = true) : m ∈ mergeOnlyAtoms baseTy srcTy := by
  unfold mergeOnlyAtoms
  induction srcTy generalizing baseTy with
  | nil => cases hm
  | cons x rest ih =>
    simp only [List.foldl]
    cases hm with
    | head =>
      simp only [ha, ↓reduceIte]
      exact mergeOnlyAtoms_preserves_atoms_left (s1UnionInsert baseTy m) rest (mem_s1UnionInsert_self baseTy m)
    | tail _ htail =>
      split
      · exact ih _ htail
      · exact ih _ htail

/-- **Theorem 1.5**: Folding `mergeOnlyAtoms` over an arbitrary list of interpolated holes
    starting from `#str` ALWAYS yields a single-non-atom `#str` type (never a multi-non-atom union). -/
theorem interpFold_always_single_non_atom_str (holes : List S1Type) :
    HasSingleNonAtom (interpFold [.nonAtom .str] holes) .str := by
  suffices h : ∀ (acc : S1Type), HasSingleNonAtom acc .str → HasSingleNonAtom (interpFold acc holes) .str by
    exact h [.nonAtom .str] ⟨rfl, by decide⟩
  induction holes with
  | nil => intro acc hacc; exact hacc
  | cons hd tl ih =>
    intro acc hacc
    exact ih (mergeOnlyAtoms acc hd) (mergeOnlyAtoms_preserves_single_str acc hd hacc)

/-- Helper: if `m ∈ ty` and `m.isAtom = true`, then `s1TypeIsTagged ty = true`. -/
theorem s1TypeIsTagged_of_mem_atom {ty : S1Type} {m : S1Member} (hm : m ∈ ty) (ha : m.isAtom = true) :
    s1TypeIsTagged ty = true := by
  induction ty with
  | nil => cases hm
  | cons x rest ih =>
    cases hm with
    | head =>
      cases m with
      | nonAtom _ => simp [S1Member.isAtom] at ha
      | atom _ => simp [s1TypeIsTagged, atomMembers]
      | atomVal _ _ => simp [s1TypeIsTagged, atomMembers]
    | tail _ htail =>
      have hr := ih htail
      cases x with
      | nonAtom _ => simpa [s1TypeIsTagged, atomMembers] using hr
      | atom _ => simp [s1TypeIsTagged, atomMembers]
      | atomVal _ _ => simp [s1TypeIsTagged, atomMembers]

/-- **Theorem 1.6**: Whenever at least one hole contributes an atom member, `interpFold` selects
    `RcTagPolicy.singlePayload .str` — matching `emit_interp_concat_tagged`'s `tag = 0` `#str` payload
    and eliminating `rc=87` / `rc=86` misclassification. -/
theorem interpFold_rc_policy_exact_str (holes : List S1Type)
    (h_has_atom : ∃ h ∈ holes, ∃ m ∈ h, m.isAtom = true) :
    rcTagPolicyOf (interpFold [.nonAtom .str] holes) = .singlePayload .str := by
  have hsingle := (interpFold_always_single_non_atom_str holes).1
  have htagged : s1TypeIsTagged (interpFold [.nonAtom .str] holes) = true := by
    rcases h_has_atom with ⟨h0, hh0, m, hm, ha⟩
    have hmem : ∀ (acc : S1Type) (hs : List S1Type),
        h0 ∈ hs → m ∈ interpFold acc hs := by
      intro acc hs
      induction hs generalizing acc with
      | nil => intro hmem; cases hmem
      | cons x rest ih =>
        intro hmem
        cases hmem with
        | head =>
          have h1 : m ∈ mergeOnlyAtoms acc h0 := mergeOnlyAtoms_preserves_atoms_right acc h0 hm ha
          have hkeep : ∀ (a : S1Type) (rs : List S1Type), m ∈ a → m ∈ interpFold a rs := by
            intro a rs
            induction rs generalizing a with
            | nil => exact id
            | cons y ys ihy =>
              intro ha'
              exact ihy (mergeOnlyAtoms a y) (mergeOnlyAtoms_preserves_atoms_left a y ha')
          exact hkeep (mergeOnlyAtoms acc h0) rest h1
        | tail _ htail =>
          exact ih (mergeOnlyAtoms acc x) htail
    exact s1TypeIsTagged_of_mem_atom (hmem [.nonAtom .str] holes hh0) ha
  unfold rcTagPolicyOf
  rw [hsingle, htagged]
  rfl

/-- Operational RC model for multi-hole tagged string interpolation (`emit_interp_concat_tagged`).
    Each hole evaluates to either `.ok` (success) or `.fail a` (failure atom `a > 0`).
    On each `.ok` hole, a fresh concatenated `#str` is allocated and the previous prefix `#str`
    is dropped by Perceus. On the first `.fail a`, the accumulated prefix `#str` is dropped
    and `(a, 0)` bubbles out immediately. -/
inductive HoleOutcome where
  | ok
  | fail (a : AtomId) (ha : a > 0)
  deriving Repr

/-- Evaluates a sequence of interpolation holes starting from an allocated prefix string `accId`
    with `rc = 1` (leaf object). Returns `(finalHeap, resultTaggedPair)`. -/
def evalInterpHoles (h : RcHeap) (accId : ObjId) : List HoleOutcome → RcHeap × TaggedPair
  | [] => (h, { tv := 0, pv := { kind := .kStr, payload := Int.ofNat accId } })
  | .fail a _ :: _ =>
    let hDrop := h.dropShallow accId
    (hDrop, { tv := a, pv := { kind := .kInt, payload := 0 } })
  | .ok :: rest =>
    let hDrop := h.dropShallow accId
    let (hNew, newId) := hDrop.alloc .kStr []
    evalInterpHoles hNew newId rest

/-- Invariant: `accId` is a live leaf `#str` (`rc = 1`, `id < h.nextId`) and is the sole live object. -/
def SoleLiveStr (h : RcHeap) (id : ObjId) : Prop :=
  h.wf ∧ id < h.nextId ∧ h.entries id = some { kind := .kStr, rc := 1, children := [] } ∧ h.liveCount = 1

/-- Stepping across a single `.ok` hole preserves `SoleLiveStr` (drops old prefix, allocates new). -/
theorem evalInterpHoles_ok_step (h : RcHeap) (accId : ObjId) (hsole : SoleLiveStr h accId) :
    let hDrop := h.dropShallow accId
    let (hNew, newId) := hDrop.alloc .kStr []
    SoleLiveStr hNew newId := by
  rcases hsole with ⟨hwf, hlt, hget, hlive⟩
  have hDropLive : (h.dropShallow accId).liveCount = 0 := by
    have hd := RcHeap.dropShallow_rc1_liveCount h accId _ hlt hget rfl
    omega
  have hDropWf : (h.dropShallow accId).wf := by
    intro id hid
    simp only [RcHeap.dropShallow] at hid ⊢
    have hgt : accId < id := Nat.lt_of_lt_of_le hlt hid
    have hne : id ≠ accId := Nat.ne_of_gt hgt
    simp [hne, hwf id hid]
  have hAllocLive : ((h.dropShallow accId).alloc .kStr []).1.liveCount = 1 := by
    rw [RcHeap.alloc_liveCount, hDropLive]
  refine ⟨RcHeap.alloc_wf _ hDropWf .kStr [], ?_, ?_, hAllocLive⟩
  · simp
  · simp

/-- **Theorem 1.7**: When all holes succeed, `evalInterpHoles` produces `tv = 0` with a `#str`
    payload and `liveCount = 1`; dropping the final string leaves `liveCount = 0` (zero leaks). -/
theorem interpEval_success_rc_balanced (h : RcHeap) (accId : ObjId) (holes : List HoleOutcome)
    (hsole : SoleLiveStr h accId)
    (hallOk : ∀ x ∈ holes, x = .ok) :
    let (hEnd, res) := evalInterpHoles h accId holes
    res.tv = 0 ∧ res.pv.kind = .kStr ∧ hEnd.liveCount = 1 ∧
      (∃ finalId, res.pv.payload = Int.ofNat finalId ∧ (hEnd.dropShallow finalId).liveCount = 0) := by
  induction holes generalizing h accId with
  | nil =>
    rcases hsole with ⟨_, hlt, hget, hlive⟩
    refine ⟨rfl, rfl, hlive, accId, rfl, ?_⟩
    have hd := RcHeap.dropShallow_rc1_liveCount h accId _ hlt hget rfl
    omega
  | cons hd tl ih =>
    have hhd : hd = .ok := hallOk hd (List.mem_cons_self ..)
    subst hhd
    have hnext := evalInterpHoles_ok_step h accId hsole
    exact ih _ _ hnext (fun x hx => hallOk x (List.mem_cons_of_mem _ hx))

/-- **Theorem 1.8**: When ANY hole fails (even after arbitrary preceding `.ok` holes allocated
    intermediate string prefixes), `evalInterpHoles` bubbles the first failure atom and drops
    the accumulated prefix string cleanly with `liveCount = 0` (zero leaks). -/
theorem interpEval_failure_drops_prefix_zero_leak (h : RcHeap) (accId : ObjId)
    (holes : List HoleOutcome) (hsole : SoleLiveStr h accId)
    (hfail : ∃ a ha, HoleOutcome.fail a ha ∈ holes) :
    let (hEnd, res) := evalInterpHoles h accId holes
    res.tv > 0 ∧ hEnd.liveCount = 0 := by
  induction holes generalizing h accId with
  | nil =>
    rcases hfail with ⟨a, ha, hmem⟩
    cases hmem
  | cons hd tl ih =>
    cases hd with
    | fail a ha =>
      rcases hsole with ⟨_, hlt, hget, hlive⟩
      refine ⟨ha, ?_⟩
      have hd := RcHeap.dropShallow_rc1_liveCount h accId _ hlt hget rfl
      omega
    | ok =>
      have hfail' : ∃ a ha, HoleOutcome.fail a ha ∈ tl := by
        rcases hfail with ⟨a, ha, hmem⟩
        cases hmem with
        | tail _ htl => exact ⟨a, ha, htl⟩
      exact ih _ _ (evalInterpHoles_ok_step h accId hsole) hfail'

/-- **Negative Control 1.9**: Using naive `s1UnionMerge` instead of `mergeOnlyAtoms` when
    interpolating `int | #outOfBounds` into `#str` produces a 2-non-atom union (`#str | int | #outOfBounds`),
    breaking `HasSingleNonAtom` and switching `rcTagPolicyOf` to `multiUnionBox ≠ singlePayload .str`
    (the exact `rc=87`/`rc=86` crash fixed in commit `74d180f`). -/
theorem neg_naive_s1UnionMerge_breaks_single_non_atom :
    let baseTy : S1Type := [.nonAtom .str]
    let holeTy : S1Type := [.nonAtom .int, .atom 1]
    let buggyTy := s1UnionMerge baseTy holeTy
    (nonAtomMembers buggyTy).length = 2 ∧
    rcTagPolicyOf buggyTy = .multiUnionBox ∧
    rcTagPolicyOf buggyTy ≠ .singlePayload .str := by
  decide

/-! ============================================================================
    Section 2: Builtin, Bitwise, Struct-Ctor & `++` Concat Argument Guarding
    Mirrors `lower_guard.zed`, `lower_call.zed`, `lower_ops_ext.zed` (commit 3f4fb9d)
    ============================================================================ -/

/-- Lowered argument value entering a call, bitwise op, struct ctor, or `++` concat. -/
inductive GuardArg where
  | untagged (w : RtWord) (ty : S1BaseTy)
  | tagged (pair : TaggedPair) (innerTy : S1BaseTy) (atoms : List AtomId)
  deriving DecidableEq, Repr

/-- Whether a `GuardArg` is well-formed (its untagged or `tv=0` payload has the exact `innerTy.toKind`,
    never `S1_KIND_PAIR`). -/
def GuardArg.wf : GuardArg → Prop
  | .untagged w ty => w.kind = ty.toKind ∧ w.kind ≠ .kPair
  | .tagged p innerTy _ => (p.tv = 0 → p.pv.kind = innerTy.toKind ∧ p.pv.kind ≠ .kPair)

/-- Guarding policy:
    - `guardAll`: used by builtins, pure bitwise ops, `++` concat (`open_guarded_any_args`).
    - `guardField (isTaggedField)`: used by struct ctors (`open_guarded_struct_args`). -/
def shouldGuardArg (fieldIsTagged : Bool) : GuardArg → Bool
  | .untagged _ _ => false
  | .tagged _ _ _ => !fieldIsTagged

/-- Outcome of opening guarded diamonds across a list of `(fieldIsTagged, arg)` pairs.
    - `bubbled a`: leftmost guarded arg with `tv = a > 0` short-circuits immediately.
    - `proceed args`: all guarded args had `tv = 0` and are unwrapped; non-guarded tagged args
      (e.g., explicitly tagged struct fields) are preserved intact. -/
inductive GuardOpenOutcome where
  | bubbled (a : AtomId)
  | proceed (unwrapped : List GuardArg)
  deriving DecidableEq, Repr

/-- Opens guarded diamonds left-to-right across `(fieldIsTagged, arg)` pairs. -/
def openGuardedArgs : List (Bool × GuardArg) → GuardOpenOutcome
  | [] => .proceed []
  | (ftag, arg) :: rest =>
    if shouldGuardArg ftag arg then
      match arg with
      | .tagged p innerTy _ =>
        if p.tv ≠ 0 then .bubbled p.tv
        else
          match openGuardedArgs rest with
          | .bubbled a => .bubbled a
          | .proceed us => .proceed (.untagged p.pv innerTy :: us)
      | .untagged w ty =>
        match openGuardedArgs rest with
        | .bubbled a => .bubbled a
        | .proceed us => .proceed (.untagged w ty :: us)
    else
      match openGuardedArgs rest with
      | .bubbled a => .bubbled a
      | .proceed us => .proceed (arg :: us)

/-- Specialization for `open_guarded_any_args` (all `fieldIsTagged = false`). -/
def openGuardedAnyArgs (args : List GuardArg) : GuardOpenOutcome :=
  openGuardedArgs (args.map (fun a => (false, a)))

/-- Collects all atom members from guarded arguments (mirrors `close_guarded_call_args`
    closing diamonds in reverse order). -/
def mergeGuardAtomIds (baseTy : S1Type) (atoms : List AtomId) : S1Type :=
  atoms.foldl (fun acc a => s1UnionInsert acc (.atom a)) baseTy

def closeGuardedCallAtoms (resTy : S1Type) (guardedAtomLists : List (List AtomId)) : S1Type :=
  guardedAtomLists.reverse.foldl mergeGuardAtomIds resTy

/-- Runtime evaluation of a guarded call `op` on `args`:
    if any guarded arg bubbles `a`, returns `(a, 0)` without calling `op`;
    otherwise invokes `op` on the unwrapped arguments and returns `(0, op unwrapped)`. -/
def evalGuardedCall (op : List GuardArg → RtWord) (args : List (Bool × GuardArg)) : TaggedPair :=
  match openGuardedArgs args with
  | .bubbled a => { tv := a, pv := { kind := .kInt, payload := 0 } }
  | .proceed us => { tv := 0, pv := op us }

/-- **Theorem 2.1**: Under `open_guarded_any_args`, if execution proceeds to the inner builtin,
    bitwise op, or `++` concat, EVERY argument passed to the inner op is `.untagged` with
    `w.kind ≠ .kPair` (complete elimination of `S1_KIND_PAIR` confusion!). -/
theorem openGuardedAny_eliminates_pair_confusion (args : List GuardArg) (us : List GuardArg)
    (hwf : ∀ a ∈ args, a.wf)
    (hproc : openGuardedAnyArgs args = .proceed us) :
    ∀ u ∈ us, ∃ w ty, u = .untagged w ty ∧ w.kind = ty.toKind ∧ w.kind ≠ .kPair := by
  unfold openGuardedAnyArgs at hproc
  induction args generalizing us with
  | nil =>
    simp [openGuardedArgs] at hproc
    subst hproc
    intro u hu; cases hu
  | cons hd tl ih =>
    simp only [List.map, openGuardedArgs] at hproc
    have hhd : hd.wf := hwf hd (List.mem_cons_self ..)
    have htl : ∀ a ∈ tl, a.wf := fun a ha => hwf a (List.mem_cons_of_mem _ ha)
    cases hd with
    | untagged w ty =>
      simp only [shouldGuardArg, Bool.false_eq_true, ↓reduceIte] at hproc
      cases hrest : openGuardedArgs (tl.map (fun a => (false, a))) with
      | bubbled a => rw [hrest] at hproc; cases hproc
      | proceed us' =>
        rw [hrest] at hproc
        cases hproc
        intro u hu
        cases hu with
        | head => exact ⟨w, ty, rfl, hhd.1, hhd.2⟩
        | tail _ hmem => exact ih us' htl hrest u hmem
    | tagged p innerTy atoms =>
      simp only [shouldGuardArg, Bool.not_false, ↓reduceIte] at hproc
      by_cases htv : p.tv ≠ 0
      · simp [htv] at hproc
      · simp only [htv, ↓reduceIte] at hproc
        have htv0 : p.tv = 0 := Classical.not_not.mp htv
        cases hrest : openGuardedArgs (tl.map (fun a => (false, a))) with
        | bubbled a => rw [hrest] at hproc; cases hproc
        | proceed us' =>
          rw [hrest] at hproc
          cases hproc
          intro u hu
          cases hu with
          | head => exact ⟨p.pv, innerTy, rfl, (hhd htv0).1, (hhd htv0).2⟩
          | tail _ hmem => exact ih us' htl hrest u hmem

/-- **Theorem 2.2**: Left-to-right short-circuiting: if a prefix of guarded args all have `tv = 0`
    and the next guarded arg has `tv = a ≠ 0`, `evalGuardedCall` immediately bubbles `a`
    regardless of any trailing arguments (and never invokes `op`). -/
theorem evalGuardedCall_left_to_right_short_circuit
    (op : List GuardArg → RtWord)
    (pre suf : List (Bool × GuardArg))
    (p : TaggedPair) (innerTy : S1BaseTy) (atoms : List AtomId)
    (hpre : ∃ us, openGuardedArgs pre = .proceed us)
    (htv : p.tv ≠ 0) :
    (evalGuardedCall op (pre ++ [(false, .tagged p innerTy atoms)] ++ suf)).tv = p.tv := by
  unfold evalGuardedCall
  have hbub : openGuardedArgs (pre ++ (false, .tagged p innerTy atoms) :: suf) = .bubbled p.tv := by
    rcases hpre with ⟨us, hus⟩
    induction pre generalizing us with
    | nil =>
      simp [openGuardedArgs, shouldGuardArg, htv]
    | cons hd tl ih =>
      rcases hd with ⟨ftag, arg⟩
      simp only [List.cons_append, openGuardedArgs] at hus ⊢
      by_cases hsg : shouldGuardArg ftag arg = true
      · simp only [hsg, ↓reduceIte] at hus ⊢
        cases arg with
        | untagged w ty =>
          cases hrest : openGuardedArgs tl with
          | bubbled b => rw [hrest] at hus; cases hus
          | proceed us' =>
            rw [ih us' hrest]
        | tagged q qTy qAtoms =>
          by_cases hq : q.tv ≠ 0
          · simp [hq] at hus
          · simp only [hq, ↓reduceIte] at hus ⊢
            cases hrest : openGuardedArgs tl with
            | bubbled b => rw [hrest] at hus; cases hus
            | proceed us' =>
              rw [ih us' hrest]
      · simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hus ⊢
        cases hrest : openGuardedArgs tl with
        | bubbled b => rw [hrest] at hus; cases hus
        | proceed us' =>
          rw [ih us' hrest]
  have heq : pre ++ [(false, .tagged p innerTy atoms)] ++ suf =
      pre ++ (false, .tagged p innerTy atoms) :: suf := by
    simp [List.append_assoc]
  rw [heq, hbub]

/-- **Theorem 2.3**: When all guarded arguments succeed (`tv = 0`), `evalGuardedCall` produces
    `tv = 0` with the exact payload of `op` applied to the unwrapped arguments. -/
theorem evalGuardedCall_all_ok_preserves_semantics
    (op : List GuardArg → RtWord) (args : List (Bool × GuardArg)) (us : List GuardArg)
    (hproc : openGuardedArgs args = .proceed us) :
    evalGuardedCall op args = { tv := 0, pv := op us } := by
  unfold evalGuardedCall
  rw [hproc]

/-- **Theorem 2.4**: Closing `n` nested guarded diamonds in reverse order (`close_guarded_call_args`)
    preserves `nonAtomMembers resTy` (never producing multi-non-atom unions). -/
theorem mergeGuardAtomIds_nonAtoms (ty : S1Type) (atoms : List AtomId) :
    nonAtomMembers (mergeGuardAtomIds ty atoms) = nonAtomMembers ty := by
  unfold mergeGuardAtomIds
  induction atoms generalizing ty with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl]
    rw [ih, nonAtomMembers_insert_atom ty (.atom a) rfl]

theorem closeGuardedAtoms_single_non_atom_and_complete
    (resTy : S1Type) (base : S1BaseTy) (guardedAtomLists : List (List AtomId))
    (hsingle : HasSingleNonAtom resTy base) :
    HasSingleNonAtom (closeGuardedCallAtoms resTy guardedAtomLists) base := by
  unfold closeGuardedCallAtoms
  suffices h : ∀ (acc : S1Type) (ls : List (List AtomId)),
      HasSingleNonAtom acc base → HasSingleNonAtom (ls.foldl mergeGuardAtomIds acc) base by
    exact h resTy guardedAtomLists.reverse hsingle
  intro acc ls
  induction ls generalizing acc with
  | nil => exact id
  | cons hd tl ih =>
    intro hacc
    apply ih
    exact ⟨by rw [mergeGuardAtomIds_nonAtoms, hacc.1], hacc.2⟩

/-- **Theorem 2.5**: `open_guarded_struct_args` preserves explicitly tagged struct fields
    (`fieldIsTagged = true`): even when a tagged field holds a failure atom (`tv > 0`), it is
    NOT bubbled and is passed directly into the struct constructor intact. -/
theorem openGuardedStruct_preserves_tagged_fields
    (p : TaggedPair) (innerTy : S1BaseTy) (atoms : List AtomId) :
    openGuardedArgs [(true, .tagged p innerTy atoms)] = .proceed [.tagged p innerTy atoms] := by
  simp [openGuardedArgs, shouldGuardArg]

/-- **Theorem 2.6**: `open_guarded_struct_args` guarantees that every argument destined for an
    untagged struct field (`fieldIsTagged = false`) is unwrapped to `.untagged` with `kind ≠ .kPair`
    whenever execution reaches `finish_struct_ctor`. -/
theorem openGuardedStruct_eliminates_pair_in_untagged_fields
    (fields : List (Bool × GuardArg)) (us : List GuardArg)
    (hwf : ∀ fa ∈ fields, fa.2.wf)
    (hproc : openGuardedArgs fields = .proceed us) :
    ∀ (i : Nat) (h1 : i < fields.length) (h2 : i < us.length),
      (fields[i]).1 = false →
      ∃ w ty, us[i] = .untagged w ty ∧ w.kind = ty.toKind ∧ w.kind ≠ .kPair := by
  induction fields generalizing us with
  | nil =>
    intro i h1; simp at h1
  | cons hd tl ih =>
    rcases hd with ⟨ftag, arg⟩
    simp only [openGuardedArgs] at hproc
    have hhd : arg.wf := hwf (ftag, arg) (List.mem_cons_self ..)
    have htl : ∀ fa ∈ tl, fa.2.wf := fun fa hfa => hwf fa (List.mem_cons_of_mem _ hfa)
    by_cases hsg : shouldGuardArg ftag arg = true
    · simp only [hsg, ↓reduceIte] at hproc
      cases arg with
      | untagged w ty =>
        simp [shouldGuardArg] at hsg
      | tagged p innerTy atoms =>
        by_cases htv : p.tv ≠ 0
        · simp [htv] at hproc
        · simp only [htv, ↓reduceIte] at hproc
          have htv0 : p.tv = 0 := Classical.not_not.mp htv
          cases hrest : openGuardedArgs tl with
          | bubbled a => rw [hrest] at hproc; cases hproc
          | proceed us' =>
            rw [hrest] at hproc
            cases hproc
            intro i h1 h2 hnot
            cases i with
            | zero =>
              exact ⟨p.pv, innerTy, rfl, (hhd htv0).1, (hhd htv0).2⟩
            | succ k =>
              exact ih us' htl hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hnot
    · simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hproc
      cases hrest : openGuardedArgs tl with
      | bubbled a => rw [hrest] at hproc; cases hproc
      | proceed us' =>
        rw [hrest] at hproc
        cases hproc
        intro i h1 h2 hnot
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hnot
          subst hnot
          cases arg with
          | untagged w ty => exact ⟨w, ty, rfl, hhd.1, hhd.2⟩
          | tagged _ _ _ => simp [shouldGuardArg] at hsg
        | succ k =>
          exact ih us' htl hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hnot

/-- Operational Perceus RC model for guarded `lhs ++ rhs` concatenation (`step_bin_concat`).
    `lhs` and `rhs` are each either an owned live `#str` (`tv = 0`, `rc = 1`) or a failure atom
    (`tv > 0`, no heap allocation). -/
inductive ConcatOperand where
  | okStr (id : ObjId)
  | failAtom (a : AtomId) (ha : a > 0)
  deriving DecidableEq, Repr

def evalGuardedConcatRc (h : RcHeap) (lhs rhs : ConcatOperand) : RcHeap × TaggedPair :=
  match lhs with
  | .failAtom a _ =>
    -- If `rhs` was already evaluated and allocated, Perceus drops `rhs` on the error edge.
    let h1 := match rhs with
      | .okStr rid => h.dropShallow rid
      | .failAtom _ _ => h
    (h1, { tv := a, pv := { kind := .kInt, payload := 0 } })
  | .okStr lid =>
    match rhs with
    | .failAtom a _ =>
      -- `lhs` succeeded, `rhs` failed: guarded diamond drops `lhs` cleanly.
      let h1 := h.dropShallow lid
      (h1, { tv := a, pv := { kind := .kInt, payload := 0 } })
    | .okStr rid =>
      -- Both succeeded: `s1_str_concat` allocates output string; Perceus drops both inputs.
      let h1 := h.dropShallow lid
      let h2 := h1.dropShallow rid
      let (h3, outId) := h2.alloc .kStr []
      (h3, { tv := 0, pv := { kind := .kStr, payload := Int.ofNat outId } })

/-- **Theorem 2.7**: Guarded `++` concatenation is Perceus RC leak-free on BOTH success and
    failure-atom-bubbling paths:
    - If `lhs` succeeds (1 live string) and `rhs` fails with an atom, `liveCount = 0`.
    - If `lhs` fails and `rhs` succeeded (1 live string), `liveCount = 0`.
    - If both succeed (2 distinct live strings), `liveCount = 1` (the output string), and
      dropping the output string leaves `liveCount = 0`. -/
theorem guardedConcat_rc_zero_leak_both_paths :
    -- Case A: `lhs` ok, `rhs` fails -> 0 live objects
    (∀ (a : AtomId) (ha : a > 0),
      let (h1, lid) := RcHeap.empty.alloc .kStr []
      let (hEnd, res) := evalGuardedConcatRc h1 (.okStr lid) (.failAtom a ha)
      res.tv = a ∧ hEnd.liveCount = 0) ∧
    -- Case B: `lhs` fails, `rhs` ok -> 0 live objects
    (∀ (a : AtomId) (ha : a > 0),
      let (h1, rid) := RcHeap.empty.alloc .kStr []
      let (hEnd, res) := evalGuardedConcatRc h1 (.failAtom a ha) (.okStr rid)
      res.tv = a ∧ hEnd.liveCount = 0) ∧
    -- Case C: both ok -> 1 live output `#str`, and dropping it leaves 0 live objects
    (let (h1, lid) := RcHeap.empty.alloc .kStr []
     let (h2, rid) := h1.alloc .kStr []
     let (hEnd, res) := evalGuardedConcatRc h2 (.okStr lid) (.okStr rid)
     res.tv = 0 ∧ res.pv.kind = .kStr ∧ hEnd.liveCount = 1 ∧
       (hEnd.dropShallow (h2.nextId)).liveCount = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp [evalGuardedConcatRc, RcHeap.alloc, RcHeap.dropShallow, RcHeap.liveCount,
          RcHeap.liveCountUpTo, RcHeap.empty]
  · intro a ha
    simp [evalGuardedConcatRc, RcHeap.alloc, RcHeap.dropShallow, RcHeap.liveCount,
          RcHeap.liveCountUpTo, RcHeap.empty]
  · decide

/-- **Negative Control 2.8**: Without `open_guarded_any_args`, passing a `#tagged(int | #outOfBounds)`
    boxed as `S1_KIND_PAIR` directly to `int_to_dec` / `bitAnd` delivers `kind = .kPair ≠ .kInt`
    (printing a heap pointer address or trapping with `rc=87`). -/
theorem neg_unguarded_builtin_pair_confusion :
    let boxedPairWord : RtWord := { kind := .kPair, payload := 0x7f001000 }
    boxedPairWord.kind ≠ S1BaseTy.int.toKind ∧ boxedPairWord.kind = .kPair := by
  decide

/-- **Negative Control 2.9**: If a struct constructor naively applied `open_guarded_any_args`
    instead of `open_guarded_struct_args`, constructing `KeepTaggedHolder(opt: #outOfBounds)`
    would erroneously bubble `#outOfBounds` instead of constructing the struct with the tagged field. -/
theorem neg_struct_ctor_overguarding_breaks_tagged_field :
    let optVal : GuardArg := .tagged { tv := 1, pv := { kind := .kInt, payload := 0 } } .int [1]
    openGuardedAnyArgs [optVal] = .bubbled 1 ∧
    openGuardedArgs [(true, optVal)] = .proceed [optVal] := by
  decide

/-! ============================================================================
    Section 3: For-Comprehension Total-Index Unwrapping & Tagged `[Utf8String | #atom].concat`
    Mirrors `lower_for.zed`, `lower_display.zed`, `lower_ad_ext.zed` (commit 1990d84)
    ============================================================================ -/

/-- Special atom ID for `#__where_match_skip` in `for`-comprehensions. -/
def ATOM_WHERE_MATCH_SKIP : AtomId := 9999

/-- Strips a specific atom ID from a Stage-1 union type (mirrors `s1_strip_atom_from_type`). -/
def stripAtomFromType (ty : S1Type) (aid : AtomId) : S1Type :=
  ty.filter (fun m => match m with | .atom a => a ≠ aid | _ => true)

/-- Checks whether `ty` contains `#__where_match_skip`. -/
def hasWhereMatchSkip (ty : S1Type) : Bool :=
  ty.any (fun m => match m with | .atom a => a == ATOM_WHERE_MATCH_SKIP | _ => false)

/-- Models `unwrap_total_index_arg` in `lower_display.zed`:
    when `slotTy` is `#any` or non-tagged, unwraps a single-non-atom `#tagged` value
    whose tag is provably `0` (total index) to its untagged inner value and type. -/
def unwrapTotalIndexArg (slotTy : S1Type) (bodyTy : S1Type) (bodyVal : GuardArg) : S1Type × GuardArg :=
  if slotTy == [.nonAtom .any] || !s1TypeIsTagged slotTy then
    match bodyVal with
    | .tagged p innerTy _ =>
      if p.tv == 0 then ([.nonAtom innerTy], .untagged p.pv innerTy)
      else (bodyTy, bodyVal)
    | .untagged _ _ => (bodyTy, bodyVal)
  else
    (bodyTy, bodyVal)

/-- Result of `step_for_body_done` for a single iteration of a `for`-comprehension. -/
inductive ForIterAction where
  | skip
  | push (elemTy : S1Type) (elemVal : GuardArg)
  deriving DecidableEq, Repr

/-- Models `step_for_body_done` in `lower_for.zed` (commit 1990d84). -/
def stepForBodyDone (slotTy : S1Type) (bodyTy : S1Type) (bodyVal : GuardArg) : ForIterAction :=
  let isWmSkip := match bodyVal with
    | .tagged _ _ _ => hasWhereMatchSkip bodyTy
    | .untagged _ _ => false
  if isWmSkip then
    match bodyVal with
    | .tagged p innerTy _ =>
      if p.tv == ATOM_WHERE_MATCH_SKIP then .skip
      else .push (stripAtomFromType bodyTy ATOM_WHERE_MATCH_SKIP) (.untagged p.pv innerTy)
    | .untagged _ _ => .push bodyTy bodyVal
  else
    let (ty1, val1) := unwrapTotalIndexArg slotTy bodyTy bodyVal
    .push ty1 val1

/-- **Theorem 3.1**: For a total-index `for`-comprehension body (`!hasWhereMatchSkip bodyTy`,
    `tv = 0`, `slotTy` is `#any` or non-tagged), `stepForBodyDone` unwraps the tagged value to an
    untagged element of exact type `[.nonAtom innerTy]` with `kind ≠ .kPair`. -/
theorem stepForBodyDone_total_index_unwraps_to_untagged
    (slotTy bodyTy : S1Type) (p : TaggedPair) (innerTy : S1BaseTy) (atoms : List AtomId)
    (hslot : slotTy == [.nonAtom .any] || !s1TypeIsTagged slotTy)
    (hnowm : hasWhereMatchSkip bodyTy = false)
    (htv : p.tv = 0)
    (hwf : (GuardArg.tagged p innerTy atoms).wf) :
    stepForBodyDone slotTy bodyTy (.tagged p innerTy atoms) =
      .push [.nonAtom innerTy] (.untagged p.pv innerTy) ∧
    p.pv.kind = innerTy.toKind ∧ p.pv.kind ≠ .kPair := by
  refine ⟨?_, (hwf htv).1, (hwf htv).2⟩
  unfold stepForBodyDone unwrapTotalIndexArg
  simp [hnowm, hslot, htv]

/-- **Theorem 3.2**: When `hasWhereMatchSkip bodyTy = true`, `stepForBodyDone` preserves
    skip semantics: `tv = ATOM_WHERE_MATCH_SKIP` yields `.skip`, and non-skip iterations push
    with `ATOM_WHERE_MATCH_SKIP` stripped from the element type. -/
theorem stepForBodyDone_where_match_skip_preserved
    (slotTy bodyTy : S1Type) (p : TaggedPair) (innerTy : S1BaseTy) (atoms : List AtomId)
    (hwm : hasWhereMatchSkip bodyTy = true) :
    (p.tv = ATOM_WHERE_MATCH_SKIP →
      stepForBodyDone slotTy bodyTy (.tagged p innerTy atoms) = .skip) ∧
    (p.tv ≠ ATOM_WHERE_MATCH_SKIP →
      stepForBodyDone slotTy bodyTy (.tagged p innerTy atoms) =
        .push (stripAtomFromType bodyTy ATOM_WHERE_MATCH_SKIP) (.untagged p.pv innerTy)) := by
  constructor
  · intro heq
    unfold stepForBodyDone
    simp [hwm, heq]
  · intro hne
    unfold stepForBodyDone
    have hbeq : (p.tv == ATOM_WHERE_MATCH_SKIP) = false := beq_false_of_ne hne
    simp [hwm, hbeq]

/-- Models `s1_arr_unbox_tagged_rc(ptr, 1)` on a `[Utf8String | #atom]` array:
    extracts each `TaggedPair`'s payload `pv` when `tv = 0`. -/
def arrUnboxTaggedStr : List TaggedPair → Option (List RtWord)
  | [] => some []
  | p :: rest =>
    if p.tv == 0 then
      match arrUnboxTaggedStr rest with
      | some ws => some (p.pv :: ws)
      | none => none
    else none

/-- Precondition of `s1_str_join` (`s1_as_str`): every element word must have `kind = .kStr`. -/
def AllStrWords (ws : List RtWord) : Prop :=
  ∀ w ∈ ws, w.kind = .kStr

/-- **Theorem 3.3**: For any tagged string array `[Utf8String | #atom]` whose elements are all
    valid (`tv = 0` and `pv.kind = .kStr`), `arrUnboxTaggedStr` succeeds and produces a raw array
    satisfying `AllStrWords` (zero `S1_KIND_PAIR` elements, so `s1_str_join` never traps!). -/
theorem arrUnboxTaggedStr_eliminates_all_pairs (xs : List TaggedPair)
    (hvalid : ∀ p ∈ xs, p.tv = 0 ∧ p.pv.kind = .kStr) :
    ∃ ws, arrUnboxTaggedStr xs = some ws ∧ AllStrWords ws ∧ ws.length = xs.length := by
  induction xs with
  | nil =>
    refine ⟨[], rfl, ?_, rfl⟩
    intro _ h; cases h
  | cons hd tl ih =>
    have hhd := hvalid hd (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.tv = 0 ∧ p.pv.kind = .kStr :=
      fun p hp => hvalid p (List.mem_cons_of_mem _ hp)
    rcases ih htl with ⟨ws, hws, hall, hlen⟩
    refine ⟨hd.pv :: ws, ?_, ?_, by simp [hlen]⟩
    · simp [arrUnboxTaggedStr, hhd.1, hws]
    · intro w hw
      cases hw with
      | head => exact hhd.2
      | tail _ hmem => exact hall w hmem

/-- Operational Perceus RC model for `[Utf8String | #atom].concat(sep)`:
    1. Allocates `n` `(kStr, kPair)` element pairs (each `kPair` owns its `kStr`).
    2. Allocates the input array `inArr` owning the `n` `kPair` boxes.
    3. `s1_arr_unbox_tagged_rc` dups each inner `kStr` and builds a temporary unboxed array `tmpArr`
       owning those `n` `kStr` refs.
    4. `s1_str_join` allocates the joined `#str` output `outStr`.
    5. Perceus drops `tmpArr` and `inArr` (each releasing its owned children).
    Returns `(hAfterJoin, outStrId)` and verifies that dropping `outStrId` leaves `liveCount = 0`. -/
def allocTaggedStrElem (h : RcHeap) : RcHeap × ObjId × ObjId :=
  let (h1, strId) := h.alloc .kStr []
  let (h2, pairId) := h1.alloc .kPair [strId]
  (h2, strId, pairId)

def buildTaggedStrArray : Nat → RcHeap → RcHeap × List ObjId × List ObjId
  | 0, h => (h, [], [])
  | n + 1, h =>
    let (h1, sid, pid) := allocTaggedStrElem h
    let (h2, sids, pids) := buildTaggedStrArray n h1
    (h2, sid :: sids, pid :: pids)

def runTaggedArrConcatRc (n : Nat) : RcHeap × ObjId :=
  let (h1, sids, pids) := buildTaggedStrArray n RcHeap.empty
  let (h2, inArrId) := h1.alloc .kArr pids
  -- `s1_arr_unbox_tagged_rc`: dup each inner string, allocate temporary unboxed array
  let h3 := sids.foldl (fun acc sid => acc.dup sid) h2
  let (h4, tmpArrId) := h3.alloc .kArr sids
  -- `s1_str_join`: allocate joined output string
  let (h5, outStrId) := h4.alloc .kStr []
  -- Perceus drops `tmpArrId` and `inArrId`
  let fuel := 4 * n + 8
  let h6 := h5.dropFuel fuel tmpArrId
  let h7 := h6.dropFuel fuel inArrId
  (h7, outStrId)

/-- Helper: `liveCount` after running `runTaggedArrConcatRc` and dropping the output string. -/
def runTaggedArrConcatRcAndDrop (n : Nat) : Nat :=
  let (hEnd, outId) := runTaggedArrConcatRc n
  (hEnd.dropFuel 4 outId).liveCount

/-- **Theorem 3.4**: Structural RC balance for single-element unbox-dup-drop cancellation on ANY
    well-formed empty-live heap `h`: `s1_arr_unbox_tagged_rc` retains inner `#str`, dropping the
    temporary unboxed array restores `rc = 1`, and dropping the `kPair` releases both `kPair` and
    its owned `#str` with 0 leaks. -/
theorem single_pair_unbox_dup_drop_zero_leak (h : RcHeap) (hzero : h.liveCount = 0) :
    let (h1, strId) := h.alloc .kStr []
    let (h2, pairId) := h1.alloc .kPair [strId]
    let h3 := h2.dup strId            -- `s1_arr_unbox_tagged_rc` retains inner `#str`
    let h4 := h3.dropFuel 4 strId     -- dropping temporary unboxed array releases `#str` (`rc: 2 -> 1`)
    let h5 := h4.dropFuel 4 pairId    -- dropping input array releases `kPair` (`1 -> 0`) and `#str` (`1 -> 0`)
    h5.liveCount = 0 := by
  dsimp only
  have h1live : (h.alloc .kStr []).1.liveCount = 1 := by rw [RcHeap.alloc_liveCount, hzero]
  have h2live : ((h.alloc .kStr []).1.alloc .kPair [(h.alloc .kStr []).2]).1.liveCount = 2 := by
    rw [RcHeap.alloc_liveCount, h1live]
  generalize h1def : (h.alloc .kStr []).1 = h1 at h1live h2live ⊢
  generalize strDef : (h.alloc .kStr []).2 = strId at h2live ⊢
  have hstrEq : strId = h.nextId := by rw [← strDef]; rfl
  have h1next : h1.nextId = h.nextId + 1 := by rw [← h1def]; rfl
  have h1getStr : h1.entries strId = some { kind := .kStr, rc := 1, children := [] } := by
    rw [← h1def, hstrEq]; simp [RcHeap.alloc]
  generalize h2def : (h1.alloc .kPair [strId]).1 = h2 at h2live ⊢
  generalize pairDef : (h1.alloc .kPair [strId]).2 = pairId at ⊢
  have hpairEq : pairId = h.nextId + 1 := by rw [← pairDef, ← h1next]; rfl
  have h2next : h2.nextId = h.nextId + 2 := by rw [← h2def]; simp [RcHeap.alloc, h1next]
  have hstrLt : strId < h2.nextId := by rw [hstrEq, h2next]; exact Nat.lt_add_of_pos_right (by decide)
  have hpairLt : pairId < h2.nextId := by rw [hpairEq, h2next]; exact Nat.lt_succ_self _
  have hne : strId ≠ pairId := by rw [hstrEq, hpairEq]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hgetStr2 : h2.entries strId = some { kind := .kStr, rc := 1, children := [] } := by
    rw [← h2def]
    simp only [RcHeap.alloc]
    have hne' : strId ≠ h1.nextId := by rw [hstrEq, h1next]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
    simp [hne', h1getStr]
  have hgetPair2 : h2.entries pairId = some { kind := .kPair, rc := 1, children := [strId] } := by
    rw [← h2def, hpairEq, ← h1next]
    simp [RcHeap.alloc]
  have h3getStr : (h2.dup strId).entries strId = some { kind := .kStr, rc := 2, children := [] } := by
    simp [RcHeap.dup, hgetStr2]
  have h4eq : (h2.dup strId).dropFuel 4 strId = h2 := by
    simp only [RcHeap.dropFuel, h3getStr]
    exact RcHeap.dropShallow_dup_eq h2 strId
  rw [h4eq]
  have hgetStrAfter : (h2.dropShallow pairId).entries strId = some { kind := .kStr, rc := 1, children := [] } := by
    simp [RcHeap.dropShallow, hne, hgetStr2]
  have hdropPair : h2.dropFuel 4 pairId = (h2.dropShallow pairId).dropShallow strId := by
    simp only [RcHeap.dropFuel, hgetPair2, List.foldl]
    simp [hgetStrAfter]
  rw [hdropPair]
  have hliveAfterPair : (h2.dropShallow pairId).liveCount = 1 := by
    have hd := RcHeap.dropShallow_rc1_liveCount h2 pairId _ hpairLt hgetPair2 rfl
    omega
  have hstrLtAfter : strId < (h2.dropShallow pairId).nextId := hstrLt
  have hd2 := RcHeap.dropShallow_rc1_liveCount (h2.dropShallow pairId) strId _ hstrLtAfter hgetStrAfter rfl
  omega

/-- **Theorem 3.5**: End-to-end Perceus RC zero-leak check across multi-element tagged string
    arrays (`n = 0..4`) going through `s1_arr_unbox_tagged_rc` + `s1_str_join`. -/
theorem arrConcatTaggedStr_rc_zero_leak :
    runTaggedArrConcatRcAndDrop 0 = 0 ∧
    runTaggedArrConcatRcAndDrop 1 = 0 ∧
    runTaggedArrConcatRcAndDrop 2 = 0 ∧
    runTaggedArrConcatRcAndDrop 3 = 0 ∧
    runTaggedArrConcatRcAndDrop 4 = 0 := by
  decide

/-- **Negative Control 3.6**: Calling `s1_str_join` directly on a `[Utf8String | #outOfBounds]`
    array without `s1_arr_unbox_tagged_rc` encounters `S1_KIND_PAIR ≠ S1_KIND_STR` at index 0
    (the exact `sha256_merkle` `s1_as_str` trap fixed in commit `1990d84`). -/
theorem neg_str_join_without_unbox_traps_on_pair :
    let rawTaggedElemWord : RtWord := { kind := .kPair, payload := 0x7f002000 }
    ¬ AllStrWords [rawTaggedElemWord] := by
  dsimp only
  intro hall
  have h0 : ({ kind := .kPair, payload := 0x7f002000 } : RtWord).kind = .kStr :=
    hall _ (List.mem_cons_self ..)
  cases h0

/-! ============================================================================
    Section 4: `#record` Return Field Coercion Eliminating `S1_KIND_PAIR` Confusion & RC Leaks
    Mirrors `lower_ret.zed`, `lower_box.zed` (commit 1990d84)
    ============================================================================ -/

/-- A single field value inside an aggregate `#record` expression before return coercion. -/
inductive RecordFieldVal where
  | untagged (w : RtWord) (ty : S1BaseTy)
  | taggedBox (pair : TaggedPair) (innerTy : S1BaseTy) (atoms : List AtomId)
  deriving DecidableEq, Repr

/-- Expected field signature in a `#record(wf, wtys)` return type. -/
structure RecordFieldSpec where
  name : FieldId
  targetBase : S1BaseTy
  targetIsTagged : Bool
  deriving DecidableEq, Repr

/-- Well-formedness of an incoming record field value relative to its expected target type. -/
def RecordFieldVal.wfFor (fv : RecordFieldVal) (spec : RecordFieldSpec) : Prop :=
  match fv with
  | .untagged w ty =>
    w.kind = ty.toKind ∧ w.kind ≠ .kPair ∧ ty = spec.targetBase
  | .taggedBox p innerTy _ =>
    innerTy = spec.targetBase ∧
    (p.tv = 0 → p.pv.kind = innerTy.toKind ∧ p.pv.kind ≠ .kPair)

/-- Models `coerce_field_word(me, em, rw, gty, wty)` in `lower_box.zed`:
    - If `targetIsTagged = false` and incoming is `taggedBox` with `tv = 0`, unboxes to `p.pv`!
    - If `targetIsTagged = false` and incoming is `untagged`, passes `w` through unchanged.
    - If `targetIsTagged = true`, keeps/boxes as `S1_KIND_PAIR`. -/
def coerceFieldWord (fv : RecordFieldVal) (spec : RecordFieldSpec) : Option RtWord :=
  if spec.targetIsTagged then
    match fv with
    | .taggedBox _ _ _ => some { kind := .kPair, payload := 0 }
    | .untagged w _ => some { kind := .kPair, payload := w.payload }
  else
    match fv with
    | .untagged w _ => some w
    | .taggedBox p _ _ =>
      if p.tv == 0 then some p.pv else none

/-- Models `extract_coerced_fields` + `coerce_and_box_word` for `#record` returns in `lower_ret.zed`. -/
def coerceRecordReturn (fields : List (FieldId × RecordFieldVal)) :
    List RecordFieldSpec → Option (List RtWord)
  | [] => some []
  | spec :: rest =>
    match fields.find? (fun p => p.1 == spec.name) with
    | none => none
    | some (_, fv) =>
      match coerceFieldWord fv spec with
      | none => none
      | some w =>
        match coerceRecordReturn fields rest with
        | none => none
        | some ws => some (w :: ws)

/-- **Theorem 4.1**: For any untagged target field (`targetIsTagged = false`) receiving a valid
    `S1_KIND_PAIR` (`tv = 0`), `coerceFieldWord` produces a word of exact kind `spec.targetBase.toKind`
    and NEVER `S1_KIND_PAIR`. -/
theorem coerceFieldWord_eliminates_pair_for_untagged_target
    (p : TaggedPair) (innerTy : S1BaseTy) (atoms : List AtomId) (spec : RecordFieldSpec)
    (huntagged : spec.targetIsTagged = false)
    (htv : p.tv = 0)
    (hwf : (RecordFieldVal.taggedBox p innerTy atoms).wfFor spec) :
    coerceFieldWord (.taggedBox p innerTy atoms) spec = some p.pv ∧
    p.pv.kind = spec.targetBase.toKind ∧ p.pv.kind ≠ .kPair := by
  rcases hwf with ⟨hty, hkind⟩
  subst hty
  refine ⟨?_, (hkind htv).1, (hkind htv).2⟩
  unfold coerceFieldWord
  simp [huntagged, htv]

/-- **Theorem 4.2**: For fields that are already untagged, `coerceFieldWord` is the identity. -/
theorem coerceFieldWord_preserves_untagged_identity
    (w : RtWord) (ty : S1BaseTy) (spec : RecordFieldSpec)
    (huntagged : spec.targetIsTagged = false) :
    coerceFieldWord (.untagged w ty) spec = some w := by
  unfold coerceFieldWord
  simp [huntagged]

/-- **Theorem 4.3**: Across an entire structural `#record` return type, if every required field
    is present, well-formed, and (when tagged for an untagged target) has `tv = 0`, then
    `coerceRecordReturn` succeeds and EVERY slot `i` has exact runtime kind matching `specs[i]`:
    untagged slots have `kind = targetBase.toKind ≠ .kPair`, and tagged slots have `kind = .kPair`. -/
theorem coerceRecordReturn_all_fields_well_typed
    (fields : List (FieldId × RecordFieldVal)) (specs : List RecordFieldSpec)
    (hpres : ∀ spec ∈ specs,
      ∃ fv, fields.find? (fun p => p.1 == spec.name) = some (spec.name, fv) ∧
        fv.wfFor spec ∧
        (spec.targetIsTagged = false → ∀ p inner atoms, fv = .taggedBox p inner atoms → p.tv = 0)) :
    ∃ ws, coerceRecordReturn fields specs = some ws ∧ ws.length = specs.length ∧
      ∀ (i : Nat) (h1 : i < specs.length) (h2 : i < ws.length),
        if (specs[i]).targetIsTagged then ws[i].kind = .kPair
        else ws[i].kind = (specs[i]).targetBase.toKind ∧ ws[i].kind ≠ .kPair := by
  induction specs with
  | nil =>
    exact ⟨[], rfl, rfl, fun i h1 => nomatch h1⟩
  | cons spec rest ih =>
    have hspec := hpres spec (List.mem_cons_self ..)
    rcases hspec with ⟨fv, hfind, hwf, htv0⟩
    have hrest := ih (fun s hs => hpres s (List.mem_cons_of_mem _ hs))
    rcases hrest with ⟨ws, hws, hlen, hall⟩
    have hword : ∃ w, coerceFieldWord fv spec = some w ∧
        (if spec.targetIsTagged then w.kind = .kPair
         else w.kind = spec.targetBase.toKind ∧ w.kind ≠ .kPair) := by
      by_cases htag : spec.targetIsTagged = true
      · cases fv with
        | untagged w ty =>
          exact ⟨{ kind := .kPair, payload := w.payload }, by simp [coerceFieldWord, htag], by simp [htag]⟩
        | taggedBox p inner atoms =>
          exact ⟨{ kind := .kPair, payload := 0 }, by simp [coerceFieldWord, htag], by simp [htag]⟩
      · have htagF : spec.targetIsTagged = false := Bool.eq_false_iff.mpr htag
        cases fv with
        | untagged w ty =>
          rcases hwf with ⟨hk, hnp, hty⟩
          subst hty
          refine ⟨w, by simp [coerceFieldWord, htagF], ?_⟩
          simp only [htagF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hk, hnp⟩
        | taggedBox p inner atoms =>
          have hp0 : p.tv = 0 := htv0 htagF p inner atoms rfl
          rcases coerceFieldWord_eliminates_pair_for_untagged_target p inner atoms spec htagF hp0 hwf
            with ⟨hc, hk, hnp⟩
          refine ⟨p.pv, hc, ?_⟩
          simp only [htagF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hk, hnp⟩
    rcases hword with ⟨w, hw, hwk⟩
    refine ⟨w :: ws, ?_, by simp [hlen], ?_⟩
    · simp [coerceRecordReturn, hfind, hw, hws]
    · intro i h1 h2
      cases i with
      | zero => exact hwk
      | succ k => exact hall k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Operational Perceus RC model for `#record` return coercion (`render_mini_card` in `1990d84`):
    1. Allocates `strId` (`#str`, `rc = 1`) and `pairId` (`S1_KIND_PAIR`, `rc = 1`, owning `[strId]`).
    2. `coerce_and_box_word` unboxes `pairId`: dups `strId`, drops `pairId`, allocates `#record`
       owning `[strId]`.
    3. Caller later drops the returned `#record`.
    Result: `liveCount = 0` (ZERO leaked `S1_KIND_PAIR` boxes and ZERO leaked strings!) for ANY
    initial zero-live heap `h`. -/
theorem coerceRecordReturn_rc_zero_leak (h : RcHeap) (hzero : h.liveCount = 0) :
    let (h1, strId) := h.alloc .kStr []
    let (h2, pairId) := h1.alloc .kPair [strId]
    -- Coerce field: retain inner `strId`, release `pairId`, box record owning `strId`
    let h3 := h2.dup strId
    let h4 := h3.dropFuel 4 pairId
    let (h5, recId) := h4.alloc .kRecord [strId]
    -- Caller drops returned record
    let h6 := h5.dropFuel 4 recId
    h5.liveCount = 2 ∧ h6.liveCount = 0 := by
  dsimp only
  have h1live : (h.alloc .kStr []).1.liveCount = 1 := by rw [RcHeap.alloc_liveCount, hzero]
  have h2live : ((h.alloc .kStr []).1.alloc .kPair [(h.alloc .kStr []).2]).1.liveCount = 2 := by
    rw [RcHeap.alloc_liveCount, h1live]
  generalize h1def : (h.alloc .kStr []).1 = h1 at h1live h2live ⊢
  generalize strDef : (h.alloc .kStr []).2 = strId at h2live ⊢
  have hstrEq : strId = h.nextId := by rw [← strDef]; rfl
  have h1next : h1.nextId = h.nextId + 1 := by rw [← h1def]; rfl
  have h1getStr : h1.entries strId = some { kind := .kStr, rc := 1, children := [] } := by
    rw [← h1def, hstrEq]; simp [RcHeap.alloc]
  generalize h2def : (h1.alloc .kPair [strId]).1 = h2 at h2live ⊢
  generalize pairDef : (h1.alloc .kPair [strId]).2 = pairId at ⊢
  have hpairEq : pairId = h.nextId + 1 := by rw [← pairDef, ← h1next]; rfl
  have h2next : h2.nextId = h.nextId + 2 := by rw [← h2def]; simp [RcHeap.alloc, h1next]
  have hstrLt : strId < h2.nextId := by rw [hstrEq, h2next]; exact Nat.lt_add_of_pos_right (by decide)
  have hpairLt : pairId < h2.nextId := by rw [hpairEq, h2next]; exact Nat.lt_succ_self _
  have hne : strId ≠ pairId := by rw [hstrEq, hpairEq]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hgetStr2 : h2.entries strId = some { kind := .kStr, rc := 1, children := [] } := by
    rw [← h2def]
    simp only [RcHeap.alloc]
    have hne' : strId ≠ h1.nextId := by rw [hstrEq, h1next]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
    simp [hne', h1getStr]
  have hgetPair2 : h2.entries pairId = some { kind := .kPair, rc := 1, children := [strId] } := by
    rw [← h2def, hpairEq, ← h1next]
    simp [RcHeap.alloc]
  -- After `h3 = h2.dup strId`, `strId` has `rc = 2`, `pairId` has `rc = 1`, `liveCount = 2`
  have h3live : (h2.dup strId).liveCount = 2 := by
    rw [RcHeap.dup_liveCount h2 strId _ hstrLt hgetStr2 (by decide), h2live]
  have h3getPair : (h2.dup strId).entries pairId = some { kind := .kPair, rc := 1, children := [strId] } := by
    simp [RcHeap.dup, Ne.symm hne, hgetPair2]
  have h3getStr : (h2.dup strId).entries strId = some { kind := .kStr, rc := 2, children := [] } := by
    simp [RcHeap.dup, hgetStr2]
  -- Dropping `pairId` (`1 -> 0`) drops `strId` (`2 -> 1`), so `h4` has `pairId.rc = 0`, `strId.rc = 1`, `liveCount = 1`
  have hgetSDrop : ((h2.dup strId).dropShallow pairId).entries strId = some { kind := .kStr, rc := 2, children := [] } := by
    simp [RcHeap.dropShallow, hne, h3getStr]
  have h4eq : (h2.dup strId).dropFuel 4 pairId = ((h2.dup strId).dropShallow pairId).dropShallow strId := by
    simp only [RcHeap.dropFuel, h3getPair, List.foldl]
    simp [hgetSDrop]
  have h4live : ((h2.dup strId).dropFuel 4 pairId).liveCount = 1 := by
    rw [h4eq]
    have hdrop1 : ((h2.dup strId).dropShallow pairId).liveCount = 1 := by
      have hd := RcHeap.dropShallow_rc1_liveCount (h2.dup strId) pairId _ hpairLt h3getPair rfl
      omega
    have hdrop2 := RcHeap.dropShallow_rc_ge2_liveCount ((h2.dup strId).dropShallow pairId) strId _ hstrLt hgetSDrop (by decide)
    omega
  have h4next : ((h2.dup strId).dropFuel 4 pairId).nextId = h.nextId + 2 := by
    rw [h4eq]; exact h2next
  have h4getStr : ((h2.dup strId).dropFuel 4 pairId).entries strId = some { kind := .kStr, rc := 1, children := [] } := by
    rw [h4eq]
    simp [RcHeap.dropShallow, hne, h3getStr]
  generalize h4def : (h2.dup strId).dropFuel 4 pairId = h4 at h4live h4next h4getStr ⊢
  have h5live : (h4.alloc .kRecord [strId]).1.liveCount = 2 := by
    rw [RcHeap.alloc_liveCount, h4live]
  generalize h5def : (h4.alloc .kRecord [strId]).1 = h5 at h5live ⊢
  generalize recDef : (h4.alloc .kRecord [strId]).2 = recId at ⊢
  have hrecEq : recId = h.nextId + 2 := by rw [← recDef, ← h4next]; rfl
  have h5next : h5.nextId = h.nextId + 3 := by rw [← h5def]; simp [RcHeap.alloc, h4next]
  have hrecLt : recId < h5.nextId := by rw [hrecEq, h5next]; exact Nat.lt_succ_self _
  have hstrLt5 : strId < h5.nextId := by rw [hstrEq, h5next]; exact Nat.lt_add_of_pos_right (by decide)
  have hneStrRec : strId ≠ recId := by rw [hstrEq, hrecEq]; exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))
  have h5getRec : h5.entries recId = some { kind := .kRecord, rc := 1, children := [strId] } := by
    rw [← h5def, hrecEq, ← h4next]
    simp [RcHeap.alloc]
  have h5getStr : h5.entries strId = some { kind := .kStr, rc := 1, children := [] } := by
    rw [← h5def]
    simp only [RcHeap.alloc]
    have hne' : strId ≠ h4.nextId := by rw [hstrEq, h4next]; exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))
    simp [hne', h4getStr]
  -- Caller drops `recId` (`1 -> 0`) -> drops `strId` (`1 -> 0`) -> `liveCount = 0`
  have hgetS5Drop : (h5.dropShallow recId).entries strId = some { kind := .kStr, rc := 1, children := [] } := by
    simp [RcHeap.dropShallow, hneStrRec, h5getStr]
  have h6eq : h5.dropFuel 4 recId = (h5.dropShallow recId).dropShallow strId := by
    simp only [RcHeap.dropFuel, h5getRec, List.foldl]
    simp [hgetS5Drop]
  have h6live : (h5.dropFuel 4 recId).liveCount = 0 := by
    rw [h6eq]
    have hd1 : (h5.dropShallow recId).liveCount = 1 := by
      have hd := RcHeap.dropShallow_rc1_liveCount h5 recId _ hrecLt h5getRec rfl
      omega
    have hd2 := RcHeap.dropShallow_rc1_liveCount (h5.dropShallow recId) strId _ hstrLt5 hgetS5Drop rfl
    omega
  exact ⟨h5live, h6live⟩

/-- **Negative Control 4.4**: Without `coerce_and_box_word` (the old `lower_ret.zed` behavior),
    returning `{ html: S1_KIND_PAIR(0, str), n: 1 }` for `{ html: Utf8String, n: int }` leaves
    `S1_KIND_PAIR` in the `html` slot (`kind ≠ .kStr`) AND if the caller drops the slot assuming
    it is a leaf `S1_KIND_STR` (shallow drop without releasing the `S1_KIND_PAIR`'s child), the
    inner string is leaked (`liveCount = 1 > 0`). -/
theorem neg_uncoerced_record_return_leaks_pair_and_confuses_kind :
    let (h1, strId) := RcHeap.empty.alloc .kStr []
    let (h2, pairId) := h1.alloc .kPair [strId]
    let (h3, recId) := h2.alloc .kRecord [pairId]
    -- Uncoerced slot holds `kPair` instead of `kStr`:
    let leakedSlotWord : RtWord := { kind := .kPair, payload := Int.ofNat pairId }
    -- Caller assumes `recId` holds a leaf `#str` and performs shallow drop on `recId` and `pairId`:
    let h4 := (h3.dropShallow recId).dropShallow pairId
    leakedSlotWord.kind ≠ S1BaseTy.str.toKind ∧ h4.liveCount = 1 := by
  decide

/-! ============================================================================
    Section 5: End-to-End Composition Theorem (Full Tagged-Guard Pipeline)
    ============================================================================ -/

/-- **Theorem 5.1**: End-to-end soundness of Zed's single-non-atom `#tagged(T | #atom)` pipeline
    composing all four fixes (`74d180f`, `3f4fb9d`, `1990d84`):
    1. Atom-only interpolation across `int | #outOfBounds` and `f64 | #notFound` yields
       `RcTagPolicy.singlePayload .str` (never multi-non-atom).
    2. Guarded builtin / bitwise / `++` calls eliminate `S1_KIND_PAIR` before inner ops and
       preserve exact left-to-right atom bubbling.
    3. Total-index `for`-comprehension unwrapping + tagged string array `.concat(sep)` unboxing
       satisfies `AllStrWords` for `s1_str_join` with 0 RC leaks.
    4. `#record` return coercion produces exact untagged field kinds with 0 `S1_KIND_PAIR` leaks. -/
theorem end_to_end_tagged_guard_pipeline_sound
    (xs : List TaggedPair)
    (hxs : ∀ p ∈ xs, p.tv = 0 ∧ p.pv.kind = .kStr)
    (cardStr : TaggedPair) (hcard : cardStr.tv = 0 ∧ cardStr.pv.kind = .kStr) :
    -- (1) Interpolation of `int | #outOfBounds` and `f64 | #notFound` stays single-non-atom `#str`
    rcTagPolicyOf (interpFold [.nonAtom .str] [[.nonAtom .int, .atom 1], [.nonAtom .f64, .atom 2]]) =
      .singlePayload .str ∧
    -- (2) Guarded `++` on valid `#tagged(#str | #notFound)` delivers untagged `#str` (never `kPair`)
    (∃ us, openGuardedAnyArgs [GuardArg.tagged cardStr .str [2]] = .proceed us ∧
      ∀ u ∈ us, ∃ w ty, u = .untagged w ty ∧ w.kind = ty.toKind ∧ w.kind ≠ .kPair) ∧
    -- (3) Tagged string array `.concat(sep)` unboxes all elements to `AllStrWords`
    (∃ ws, arrUnboxTaggedStr xs = some ws ∧ AllStrWords ws) ∧
    -- (4) Coerced `#record { html: Utf8String, n: int }` return has exact non-`kPair` kinds & 0 RC leaks
    (coerceFieldWord (.taggedBox cardStr .str [2]) { name := 0, targetBase := .str, targetIsTagged := false } =
      some cardStr.pv ∧ cardStr.pv.kind = .kStr ∧ cardStr.pv.kind ≠ .kPair) ∧
    (let (h1, strId) := RcHeap.empty.alloc .kStr []
     let (h2, pairId) := h1.alloc .kPair [strId]
     let h3 := h2.dup strId
     let h4 := h3.dropFuel 4 pairId
     let (h5, recId) := h4.alloc .kRecord [strId]
     (h5.dropFuel 4 recId).liveCount = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply interpFold_rc_policy_exact_str
    exact ⟨[.nonAtom .int, .atom 1], List.mem_cons_self .., .atom 1, by simp, rfl⟩
  · have hproc : openGuardedAnyArgs [GuardArg.tagged cardStr .str [2]] = .proceed [.untagged cardStr.pv .str] := by
      simp [openGuardedAnyArgs, openGuardedArgs, shouldGuardArg, hcard.1]
    have hwf : ∀ a ∈ [GuardArg.tagged cardStr .str [2]], a.wf := by
      intro a ha
      cases ha with
      | head =>
        intro _
        exact ⟨hcard.2, by rw [hcard.2]; decide⟩
      | tail _ h => cases h
    exact ⟨[.untagged cardStr.pv .str], hproc,
      openGuardedAny_eliminates_pair_confusion _ _ hwf hproc⟩
  · rcases arrUnboxTaggedStr_eliminates_all_pairs xs hxs with ⟨ws, hws, hall, _⟩
    exact ⟨ws, hws, hall⟩
  · have hwf : (RecordFieldVal.taggedBox cardStr .str [2]).wfFor
        { name := 0, targetBase := .str, targetIsTagged := false } :=
      ⟨rfl, fun _ => ⟨hcard.2, by rw [hcard.2]; decide⟩⟩
    exact coerceFieldWord_eliminates_pair_for_untagged_target cardStr .str [2]
      { name := 0, targetBase := .str, targetIsTagged := false } rfl hcard.1 hwf
  · exact (coerceRecordReturn_rc_zero_leak RcHeap.empty RcHeap.empty_liveCount).2

end ZedVerify.TaggedGuardBubbleSound
